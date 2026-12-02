use serde::Deserialize;
use wgpu::util::DeviceExt;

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

#[derive(Deserialize)]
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

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Params {
    float_count: u32,
    bytes: u64,
    offset: u64,
    binding_type: String,
    usage: Vec<String>,
}

#[derive(Deserialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
struct Pipeline {
    layout: String,
    vertex_entry: String,
    fragment_entry: String,
    topology: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Binding {
    index: u32,
    layout_index: u32,
    binding: u32,
}

#[derive(Deserialize)]
struct Pass {
    clear: [f64; 4],
    load: String,
    store: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Draw {
    vertex_count: u32,
    instance_count: u32,
    first_vertex: u32,
    first_instance: u32,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Target {
    alpha_mode: String,
    usage: Vec<String>,
}

#[derive(Deserialize)]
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

struct CompiledPipeline {
    descriptor: Pipeline,
    wgsl: String,
    handle: wgpu::RenderPipeline,
}

pub struct Gpu<'window> {
    surface: wgpu::Surface<'window>,
    device: wgpu::Device,
    queue: wgpu::Queue,
    format: wgpu::TextureFormat,
    config: Option<wgpu::SurfaceConfiguration>,
    pipeline: Option<CompiledPipeline>,
    trace: bool,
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
            trace,
        })
    }

    fn trace(&self, stage: &str) {
        if self.trace {
            eprintln!("native GPU: {stage}");
        }
    }

    pub fn present(&mut self, engine: &Engine, scene: Scene) -> Result<bool> {
        self.trace("requesting frame plan");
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

        let tile_bytes = u64::try_from(scene.tiles.len())?
            .checked_mul(4)
            .ok_or("tile data overflow")?;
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
            || tile_bytes == 0
            || tile_bytes > limits.max_buffer_size
            || tile_bytes > limits.max_storage_buffer_binding_size
        {
            return Err("unsupported or inconsistent native render plan".into());
        }
        let error_scope = self.device.push_error_scope(wgpu::ErrorFilter::Validation);
        let result = self.draw(scene, plan);
        self.trace("checking frame validation");
        if let Some(error) = pollster::block_on(error_scope.pop()) {
            return Err(error.into());
        }
        result
    }

    fn draw(&mut self, scene: Scene, plan: Plan) -> Result<bool> {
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
            self.pipeline = Some(CompiledPipeline {
                descriptor: plan.pipeline,
                wgsl: scene.wgsl,
                handle: pipeline,
            });
        }
        let pipeline = &self.pipeline.as_ref().expect("pipeline initialised").handle;
        let data = self
            .device
            .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                label: None,
                contents: &scene
                    .data
                    .into_iter()
                    .flat_map(f32::to_le_bytes)
                    .collect::<Vec<_>>(),
                usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_DST,
            });
        let tiles = self
            .device
            .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                label: None,
                contents: &scene
                    .tiles
                    .into_iter()
                    .flat_map(u32::to_le_bytes)
                    .collect::<Vec<_>>(),
                usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_DST,
            });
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
                    resource: data.as_entire_binding(),
                },
                wgpu::BindGroupEntry {
                    binding: tile_binding,
                    resource: tiles.as_entire_binding(),
                },
            ],
        });
        self.trace("acquiring surface texture");
        let mut texture = Some(match self.surface.get_current_texture() {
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
                    .set_bind_group(plan.bind_group.index, &group, &[]),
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
                    self.queue
                        .submit([encoder.take().ok_or("duplicate submit")?.finish()]);
                }
                Command::Present if encoder.is_none() => {
                    self.trace("presenting frame");
                    texture.take().ok_or("duplicate present")?.present();
                    self.trace("frame presented");
                }
                _ => return Err("out-of-order native GPU command".into()),
            }
        }
        if texture.is_some() {
            return Err("native plan did not present its frame".into());
        }
        Ok(true)
    }
}
