use serde::Deserialize;
use std::num::NonZeroU64;
use std::time::Instant;

// The scene words go to the GPU as raw bytes; the WGSL reads them as little-endian.
#[cfg(not(target_endian = "little"))]
compile_error!("the lean-svg-v1 scene upload assumes a little-endian target");

use crate::engine::{DeviceLimits, Engine};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Deserialize)]
pub struct Scene {
    pub abi: String,
    pub width: u32,
    pub height: u32,
    pub data: Vec<f32>,
    pub tiles: Vec<u32>,
    pub wgsl: String,
}

#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Plan {
    abi: String,
    mode: String,
    format: String,
    width: u32,
    height: u32,
    uniform: Params,
    pipeline: Pipeline,
    bind_group: Binding,
    pass: Pass,
    draw: Draw,
    surface: Target,
    commands: Vec<Command>,
}

#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Params {
    float_count: u32,
    bytes: u64,
    offset: u64,
    binding_type: String,
    usage: Vec<String>,
}

#[derive(Clone, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
struct Pipeline {
    layout: String,
    vertex_entry: String,
    fragment_entry: String,
    topology: String,
}

#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Binding {
    index: u32,
    layout_index: u32,
    binding: u32,
}

#[derive(Clone, Deserialize)]
struct Pass {
    clear: [f64; 4],
    load: String,
    store: String,
}

#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Draw {
    vertex_count: u32,
    instance_count: u32,
    first_vertex: u32,
    first_instance: u32,
}

#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Target {
    alpha_mode: String,
    usage: Vec<String>,
}

#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
enum Command {
    BeginPass,
    SetPipeline,
    SetBindGroup,
    Draw,
    EndPass,
    Submit,
    Present,
}

/// A storage buffer kept from frame to frame. It grows when a scene needs more
/// bytes and never shrinks. Only the first `bytes` of the frame are bound, so
/// `arrayLength` in the shader sees the scene's own length, not the capacity.
struct KeptBuffer {
    buffer: wgpu::Buffer,
    capacity: u64,
}

/// The bind group of the last frame, with the byte lengths it binds. It is
/// valid only for the current pipeline and the current kept buffers.
struct KeptGroup {
    data_bytes: u64,
    tile_bytes: u64,
    group: wgpu::BindGroup,
}

/// The inputs of `RenderPlan.request` that change between frames. The mode,
/// format and device limits are fixed for one `Gpu`.
#[derive(Clone, Copy, PartialEq, Eq)]
struct PlanKey {
    width: u32,
    height: u32,
    floats: u32,
}

struct CompiledPipeline {
    descriptor: Pipeline,
    wgsl: String,
    handle: wgpu::RenderPipeline,
}

/// The time split of the last `Gpu::present` call, in milliseconds, and the
/// bytes it wrote. A stage that the call did not reach (an early return, for
/// example an outdated surface) stays 0.
///
/// - `plan_ms`: the scene check (`is_finite` over every data word), the plan
///   lookup or the engine call that makes a new plan, the surface configure and
///   pipeline creation when they run, and the pop of the validation error scope
///   at the end (`pollster::block_on`, which waits for the device).
/// - `upload_ms`: buffer growth (`keep_buffer`), the two `queue.write_buffer`
///   calls and bind group creation when it runs.
/// - `acquire_ms`: `surface.get_current_texture()`. On Metal this waits for a
///   free drawable, so it holds the wait for the display.
/// - `encode_ms`: the texture view, the command encoder and the plan's commands,
///   without the time of submit and present.
/// - `submit_ms`: `queue.submit`.
/// - `present_ms`: `texture.present()`.
/// - `data_bytes`, `tile_bytes`: the bytes of the two `write_buffer` calls.
///
/// No path skips the upload: both buffers are written on every drawn frame.
#[derive(Clone, Copy, Default)]
pub struct FrameTiming {
    pub plan_ms: f64,
    pub upload_ms: f64,
    pub acquire_ms: f64,
    pub encode_ms: f64,
    pub submit_ms: f64,
    pub present_ms: f64,
    pub data_bytes: f64,
    pub tile_bytes: f64,
}

fn ms_since(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.0
}

pub struct Gpu<'window> {
    surface: wgpu::Surface<'window>,
    device: wgpu::Device,
    queue: wgpu::Queue,
    format: wgpu::TextureFormat,
    config: Option<wgpu::SurfaceConfiguration>,
    pipeline: Option<CompiledPipeline>,
    /// The last plan from Lean and the inputs it was made for. `RenderPlan.request`
    /// is a pure function of those inputs, so a frame with the same inputs uses it
    /// without another engine call.
    plan: Option<(PlanKey, Plan)>,
    data: Option<KeptBuffer>,
    tiles: Option<KeptBuffer>,
    group: Option<KeptGroup>,
    trace: bool,
    /// The time split of the last `present` call.
    pub last_timing: FrameTiming,
}

impl<'window> Gpu<'window> {
    pub fn from_surface(
        instance: wgpu::Instance,
        surface: wgpu::Surface<'window>,
    ) -> Result<Self> {
        let trace = std::env::var_os("FOAFNAUT_NATIVE_GPU_TRACE").is_some();
        if trace {
            eprintln!("native GPU: opening surface");
        }
        let adapter = pollster::block_on(instance.request_adapter(&wgpu::RequestAdapterOptions {
            compatible_surface: Some(&surface),
            power_preference: wgpu::PowerPreference::HighPerformance,
            ..Default::default()
        }))?;
        #[cfg(target_os = "ios")]
        {
            let info = adapter.get_info();
            eprintln!("BubblePopView WebGPU adapter: {} ({:?}, {:?})", info.name, info.backend, info.device_type);
        }
        if trace {
            let info = adapter.get_info();
            eprintln!("native GPU: adapter {} ({:?})", info.name, info.backend);
        }
        let caps = surface.get_capabilities(&adapter);
        let format = [
            wgpu::TextureFormat::Bgra8Unorm,
            wgpu::TextureFormat::Rgba8Unorm,
        ]
        .into_iter()
        .find(|format| caps.formats.contains(format))
        .ok_or("native surface has no compatible RGBA8 format")?;
        if !caps.alpha_modes.contains(&wgpu::CompositeAlphaMode::Opaque) {
            return Err("native surface cannot present opaque frames".into());
        }
        let (device, queue) =
            pollster::block_on(adapter.request_device(&wgpu::DeviceDescriptor {
                required_limits: adapter.limits(),
                ..Default::default()
            }))?;
        Ok(Self {
            surface,
            device,
            queue,
            format,
            config: None,
            pipeline: None,
            plan: None,
            data: None,
            tiles: None,
            group: None,
            trace,
            last_timing: FrameTiming::default(),
        })
    }

    /// Makes sure `slot` holds a buffer of at least `bytes`. A new buffer has
    /// half again the size asked for, within the device limit, so a scene that
    /// grows a little does not reallocate on each frame. True when it made one.
    fn keep_buffer(device: &wgpu::Device, slot: &mut Option<KeptBuffer>, bytes: u64) -> Result<bool> {
        if slot.as_ref().is_some_and(|kept| kept.capacity >= bytes) {
            return Ok(false);
        }
        let limit = device.limits().max_buffer_size;
        if bytes == 0 || bytes % 4 != 0 || bytes > limit {
            return Err("scene buffer size outside the device limits".into());
        }
        let capacity = bytes.saturating_add(bytes / 2).min(limit) & !3;
        let buffer = device.create_buffer(&wgpu::BufferDescriptor {
            label: None,
            size: capacity,
            usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        *slot = Some(KeptBuffer { buffer, capacity });
        Ok(true)
    }

    fn trace(&self, stage: &str) {
        if self.trace {
            eprintln!("native GPU: {stage}");
        }
    }

    pub fn present(&mut self, engine: &Engine, scene: Scene) -> Result<bool> {
        self.last_timing = FrameTiming::default();
        let plan_start = Instant::now();
        self.trace("checking frame plan");
        if scene.abi != "lean-svg-v1" || scene.data.iter().any(|x| !x.is_finite()) {
            return Err("invalid native scene payload".into());
        }
        let size = [scene.width, scene.height];
        let format = if self.format == wgpu::TextureFormat::Bgra8Unorm {
            c"bgra8unorm"
        } else {
            c"rgba8unorm"
        };
        let limits = self.device.limits();
        let floats = u32::try_from(scene.data.len())?;
        let key = PlanKey { width: size[0], height: size[1], floats };
        let plan = match &self.plan {
            Some((kept, plan)) if *kept == key => plan.clone(),
            _ => {
                self.trace("requesting frame plan from the engine");
                let plan: Plan = serde_json::from_value(engine.render_plan(
                    c"svg-window",
                    format,
                    size,
                    floats,
                    &DeviceLimits {
                        uniform_bytes:
                            u32::try_from(limits.max_uniform_buffer_binding_size).unwrap_or(u32::MAX),
                        texture_dimension: limits.max_texture_dimension_2d,
                        storage_bytes:
                            u32::try_from(limits.max_storage_buffer_binding_size).unwrap_or(u32::MAX),
                        buffer_bytes: u32::try_from(limits.max_buffer_size).unwrap_or(u32::MAX),
                    },
                )?)?;
                if plan.abi != "lean-render-plan-v1"
                    || plan.mode != "svg-window"
                    || [plan.width, plan.height] != size
                    || plan.format.as_bytes() != format.to_bytes()
                    || plan.uniform.float_count != floats
                    || plan.uniform.bytes != u64::from(floats) * 4
                    || plan.uniform.offset != 0
                    || plan.uniform.binding_type != "read-only-storage"
                    || plan.uniform.usage != ["storage", "copy-dst"]
                    || plan.surface.usage != ["render-attachment"]
                    || plan.surface.alpha_mode != "opaque"
                    || plan.pipeline.layout != "auto"
                    || plan.pipeline.topology != "triangle-list"
                    || plan.pass.load != "clear"
                    || plan.pass.store != "store"
                {
                    return Err("unsupported or inconsistent native render plan".into());
                }
                self.plan = Some((key, plan.clone()));
                plan
            }
        };

        let tile_bytes = u64::try_from(scene.tiles.len())?
            .checked_mul(4)
            .ok_or("tile data overflow")?;
        if tile_bytes == 0
            || tile_bytes > limits.max_buffer_size
            || tile_bytes > limits.max_storage_buffer_binding_size
            || plan.uniform.bytes == 0
        {
            return Err("unsupported or inconsistent native render plan".into());
        }
        let error_scope = self.device.push_error_scope(wgpu::ErrorFilter::Validation);
        self.last_timing.plan_ms = ms_since(plan_start);
        let result = self.draw(scene, plan);
        self.trace("checking frame validation");
        let pop_start = Instant::now();
        let popped = pollster::block_on(error_scope.pop());
        self.last_timing.plan_ms += ms_since(pop_start);
        if let Some(error) = popped {
            return Err(error.into());
        }
        result
    }

    fn draw(&mut self, scene: Scene, plan: Plan) -> Result<bool> {
        let setup_start = Instant::now();
        if self
            .config
            .as_ref()
            .is_none_or(|c| c.width != plan.width || c.height != plan.height)
        {
            let config = wgpu::SurfaceConfiguration {
                usage: wgpu::TextureUsages::RENDER_ATTACHMENT,
                format: self.format,
                width: plan.width,
                height: plan.height,
                present_mode: wgpu::PresentMode::Fifo,
                desired_maximum_frame_latency: 1,
                alpha_mode: wgpu::CompositeAlphaMode::Opaque,
                view_formats: vec![],
            };
            self.trace("configuring surface");
            self.surface.configure(&self.device, &config);
            self.config = Some(config);
        }

        // Reuse only the exact shader and descriptor supplied by the engine.
        // The surface format and device are fixed for this window.
        if self
            .pipeline
            .as_ref()
            .is_none_or(|cached| cached.descriptor != plan.pipeline || cached.wgsl != scene.wgsl)
        {
            self.trace("creating frame pipeline");
            let shader = self
                .device
                .create_shader_module(wgpu::ShaderModuleDescriptor {
                    label: None,
                    source: wgpu::ShaderSource::Wgsl(scene.wgsl.as_str().into()),
                });
            let pipeline = self
                .device
                .create_render_pipeline(&wgpu::RenderPipelineDescriptor {
                    label: None,
                    layout: None,
                    vertex: wgpu::VertexState {
                        module: &shader,
                        entry_point: Some(&plan.pipeline.vertex_entry),
                        buffers: &[],
                        compilation_options: Default::default(),
                    },
                    fragment: Some(wgpu::FragmentState {
                        module: &shader,
                        entry_point: Some(&plan.pipeline.fragment_entry),
                        targets: &[Some(self.format.into())],
                        compilation_options: Default::default(),
                    }),
                    primitive: wgpu::PrimitiveState::default(),
                    depth_stencil: None,
                    multisample: wgpu::MultisampleState::default(),
                    multiview_mask: None,
                    cache: None,
                });
            // A bind group belongs to the layout of the pipeline that made it.
            self.group = None;
            self.pipeline = Some(CompiledPipeline {
                descriptor: plan.pipeline,
                wgsl: scene.wgsl,
                handle: pipeline,
            });
        }
        self.last_timing.plan_ms += ms_since(setup_start);
        let upload_start = Instant::now();
        let data_bytes = plan.uniform.bytes;
        let tile_bytes = u64::try_from(scene.tiles.len())? * 4;
        self.last_timing.data_bytes = data_bytes as f64;
        self.last_timing.tile_bytes = tile_bytes as f64;
        let data_grew = Self::keep_buffer(&self.device, &mut self.data, data_bytes)?;
        let tiles_grew = Self::keep_buffer(&self.device, &mut self.tiles, tile_bytes)?;
        let data = &self.data.as_ref().expect("data buffer kept").buffer;
        let tiles = &self.tiles.as_ref().expect("tile buffer kept").buffer;
        // Writes are ordered before the next submit and do not change work
        // already submitted for an earlier frame.
        self.queue.write_buffer(data, 0, bytemuck::cast_slice(scene.data.as_slice()));
        self.queue.write_buffer(tiles, 0, bytemuck::cast_slice(scene.tiles.as_slice()));
        let pipeline = &self.pipeline.as_ref().expect("pipeline initialised").handle;
        if data_grew
            || tiles_grew
            || self
                .group
                .as_ref()
                .is_none_or(|kept| kept.data_bytes != data_bytes || kept.tile_bytes != tile_bytes)
        {
            // The lean-svg-v1 shader ABI puts the tile words immediately after the
            // parameter binding. The existing host binds the same two byte streams.
            let tile_binding = plan
                .bind_group
                .binding
                .checked_add(1)
                .ok_or("tile binding overflow")?;
            let group = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
                label: None,
                layout: &pipeline.get_bind_group_layout(plan.bind_group.layout_index),
                entries: &[
                    wgpu::BindGroupEntry {
                        binding: plan.bind_group.binding,
                        resource: wgpu::BindingResource::Buffer(wgpu::BufferBinding {
                            buffer: data,
                            offset: 0,
                            size: NonZeroU64::new(data_bytes),
                        }),
                    },
                    wgpu::BindGroupEntry {
                        binding: tile_binding,
                        resource: wgpu::BindingResource::Buffer(wgpu::BufferBinding {
                            buffer: tiles,
                            offset: 0,
                            size: NonZeroU64::new(tile_bytes),
                        }),
                    },
                ],
            });
            self.group = Some(KeptGroup { data_bytes, tile_bytes, group });
        }
        let group = &self.group.as_ref().expect("bind group kept").group;
        self.last_timing.upload_ms = ms_since(upload_start);
        self.trace("acquiring surface texture");
        let acquire_start = Instant::now();
        let acquired = self.surface.get_current_texture();
        self.last_timing.acquire_ms = ms_since(acquire_start);
        let mut texture = Some(match acquired {
            wgpu::CurrentSurfaceTexture::Success(texture) => texture,
            wgpu::CurrentSurfaceTexture::Suboptimal(texture) => {
                self.config = None;
                texture
            }
            wgpu::CurrentSurfaceTexture::Outdated => {
                self.config = None;
                return Ok(false);
            }
            wgpu::CurrentSurfaceTexture::Occluded | wgpu::CurrentSurfaceTexture::Timeout => {
                return Ok(false);
            }
            status => return Err(format!("native surface acquisition failed: {status:?}").into()),
        });
        let encode_start = Instant::now();
        let view = texture
            .as_ref()
            .unwrap()
            .texture
            .create_view(&wgpu::TextureViewDescriptor::default());
        let mut encoder = Some(
            self.device
                .create_command_encoder(&wgpu::CommandEncoderDescriptor::default()),
        );
        let mut pass: Option<wgpu::RenderPass<'static>> = None;
        for command in plan.commands {
            match command {
                Command::BeginPass if pass.is_none() => {
                    let [r, g, b, a] = plan.pass.clear;
                    let attachment = Some(wgpu::RenderPassColorAttachment {
                        view: &view,
                        depth_slice: None,
                        resolve_target: None,
                        ops: wgpu::Operations {
                            load: wgpu::LoadOp::Clear(wgpu::Color { r, g, b, a }),
                            store: wgpu::StoreOp::Store,
                        },
                    });
                    pass = Some(
                        encoder
                            .as_mut()
                            .ok_or("beginPass after submit")?
                            .begin_render_pass(&wgpu::RenderPassDescriptor {
                                color_attachments: &[attachment],
                                ..Default::default()
                            })
                            .forget_lifetime(),
                    );
                }
                Command::SetPipeline => pass
                    .as_mut()
                    .ok_or("setPipeline outside pass")?
                    .set_pipeline(pipeline),
                Command::SetBindGroup => pass
                    .as_mut()
                    .ok_or("setBindGroup outside pass")?
                    .set_bind_group(plan.bind_group.index, group, &[]),
                Command::Draw => {
                    let draw = &plan.draw;
                    let end_vertex = draw
                        .first_vertex
                        .checked_add(draw.vertex_count)
                        .ok_or("vertex range overflow")?;
                    let end_instance = draw
                        .first_instance
                        .checked_add(draw.instance_count)
                        .ok_or("instance range overflow")?;
                    pass.as_mut().ok_or("draw outside pass")?.draw(
                        draw.first_vertex..end_vertex,
                        draw.first_instance..end_instance,
                    );
                }
                Command::EndPass => drop(pass.take().ok_or("endPass outside pass")?),
                Command::Submit if pass.is_none() => {
                    self.trace("submitting frame");
                    let commands = encoder.take().ok_or("duplicate submit")?.finish();
                    let submit_start = Instant::now();
                    self.queue.submit([commands]);
                    self.last_timing.submit_ms += ms_since(submit_start);
                }
                Command::Present if encoder.is_none() => {
                    self.trace("presenting frame");
                    let frame = texture.take().ok_or("duplicate present")?;
                    let present_start = Instant::now();
                    frame.present();
                    self.last_timing.present_ms += ms_since(present_start);
                    self.trace("frame presented");
                }
                _ => return Err("out-of-order native GPU command".into()),
            }
        }
        self.last_timing.encode_ms = (ms_since(encode_start)
            - self.last_timing.submit_ms
            - self.last_timing.present_ms)
            .max(0.0);
        if texture.is_some() {
            return Err("native plan did not present its frame".into());
        }
        Ok(true)
    }
}
