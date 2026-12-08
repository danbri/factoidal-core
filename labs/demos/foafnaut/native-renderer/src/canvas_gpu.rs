//! Canvas 2D ops drawn into a page canvas texture (contract 9.12 of the layers record,
//! issue https://github.com/danbri/factoidal-core/issues/1502).
//!
//! The engine (Lean, `L4Factoidal.PageCanvas.Gpu`) decides every value: the op words, the edges,
//! the gradient tables, the images and the WGSL text. This module checks the sizes, keeps the
//! images and the pipelines, and runs one render pass for each canvas: for op `i`, the pipeline of
//! its blend (word 1), the bind group of its image (word 6) when its paint is an image (word 5 is
//! 3), and one draw of 6 vertices with instance `i`. It reads no other value.

use std::collections::HashMap;
use std::num::NonZeroU64;

use serde_json::Value;

/// Words of one op record (`Gpu.opWords`).
pub const OP_WORDS: usize = 48;
/// Words of one edge.
pub const EDGE_WORDS: usize = 5;
/// The blends of word 1, in order: source-over, lighter, destination-out, source-atop,
/// destination-over, xor (`Op.gpuBlend?`; Compositing and Blending §9.1, the source
/// premultiplied and scaled by coverage, clip and alpha).
pub const BLENDS: usize = 6;
/// The most images the host keeps; past it the ones used least recently go (the engine sends an
/// image again when the next request does not name it in `canvasImages`).
pub const MAX_IMAGES: usize = 256;

/// The draws of one canvas texture in one frame.
#[derive(Clone, Debug, PartialEq)]
pub struct CanvasDraw {
    /// The raster id of the canvas texture.
    pub id: u32,
    /// Clear the texture to transparent black before the ops.
    pub clear: bool,
    pub ops: Vec<u32>,
    pub edges: Vec<f32>,
    /// Premultiplied RGBA entries.
    pub tables: Vec<f32>,
}

impl CanvasDraw {
    pub fn count(&self) -> usize {
        self.ops.len() / OP_WORDS
    }
}

/// An image that ops of this and later frames name by id (premultiplied RGBA8).
#[derive(Clone, Debug, PartialEq)]
pub struct CanvasImage {
    pub id: u32,
    pub width: u32,
    pub height: u32,
    pub bytes: Vec<u8>,
}

fn words_u32(bytes: &[u8]) -> Vec<u32> {
    bytes.chunks_exact(4).map(|w| u32::from_le_bytes([w[0], w[1], w[2], w[3]])).collect()
}

fn section<'a>(sections: &[&'a [u8]], value: &Value, what: &str) -> Result<&'a [u8], String> {
    let index = value
        .as_u64()
        .ok_or_else(|| format!("{what} is not a section index"))? as usize;
    let bytes = sections.get(index).ok_or_else(|| format!("{what} {index} is not a section"))?;
    if bytes.len() % 4 != 0 {
        return Err(format!("{what} {index} is not word aligned"));
    }
    Ok(bytes)
}

/// Decodes `canvasDraws` and `canvasImages` of a composite frame head.
pub fn decode(head: &Value, sections: &[&[u8]]) -> Result<(Vec<CanvasDraw>, Vec<CanvasImage>), String> {
    let mut draws = Vec::new();
    for (index, d) in head["canvasDraws"].as_array().map(Vec::as_slice).unwrap_or(&[]).iter().enumerate() {
        let what = |f: &str| format!("canvasDraws[{index}].{f}");
        let id = d["id"].as_u64().filter(|&v| v > 0 && v < 1 << 31).ok_or_else(|| what("id") + " is not a raster id")? as u32;
        let count = d["ops"].as_u64().ok_or_else(|| what("ops") + " is not a count")? as usize;
        let ops = words_u32(section(sections, &d["opsSection"], &what("opsSection"))?);
        let edges: Vec<f32> = words_u32(section(sections, &d["edgesSection"], &what("edgesSection"))?)
            .into_iter()
            .map(f32::from_bits)
            .collect();
        let tables: Vec<f32> = words_u32(section(sections, &d["tablesSection"], &what("tablesSection"))?)
            .into_iter()
            .map(f32::from_bits)
            .collect();
        if ops.len() != count * OP_WORDS || edges.len() % EDGE_WORDS != 0 || tables.len() % 4 != 0 {
            return Err(format!("canvasDraws[{index}]: {} op words for {count} ops", ops.len()));
        }
        let edge_count = edges.len() / EDGE_WORDS;
        let table_count = tables.len() / 4;
        for i in 0..count {
            let w = &ops[i * OP_WORDS..(i + 1) * OP_WORDS];
            if w[1] as usize >= BLENDS {
                return Err(format!("canvasDraws[{index}] op {i}: blend {}", w[1]));
            }
            if (w[3] as usize).checked_add(w[4] as usize).is_none_or(|e| e > edge_count) {
                return Err(format!("canvasDraws[{index}] op {i}: edges outside the section"));
            }
            if (w[5] == 1 || w[5] == 2) && (w[34] as usize).checked_add(1024).is_none_or(|e| e > table_count) {
                return Err(format!("canvasDraws[{index}] op {i}: gradient table outside the section"));
            }
        }
        let clear = d["clear"].as_bool().unwrap_or(false);
        draws.push(CanvasDraw { id, clear, ops, edges, tables });
    }
    let mut images = Vec::new();
    for (index, m) in head["canvasImages"].as_array().map(Vec::as_slice).unwrap_or(&[]).iter().enumerate() {
        let what = |f: &str| format!("canvasImages[{index}].{f}");
        let id = m["id"].as_u64().filter(|&v| v > 0 && v <= u64::from(u32::MAX)).ok_or_else(|| what("id"))? as u32;
        let width = m["width"].as_u64().filter(|&v| v > 0 && v <= 16384).ok_or_else(|| what("width"))? as u32;
        let height = m["height"].as_u64().filter(|&v| v > 0 && v <= 16384).ok_or_else(|| what("height"))? as u32;
        let bytes = section(sections, &m["bytesSection"], &what("bytesSection"))?;
        if bytes.len() as u64 != u64::from(width) * u64::from(height) * 4 {
            return Err(format!("canvasImages[{index}]: {} bytes for {width}x{height}", bytes.len()));
        }
        images.push(CanvasImage { id, width, height, bytes: bytes.to_vec() });
    }
    Ok((draws, images))
}

struct Image {
    group: wgpu::BindGroup,
    used: u64,
    _texture: wgpu::Texture,
}

/// The pipelines, images and shader text of the canvas ops of one compositor.
#[derive(Default)]
pub struct CanvasGpu {
    wgsl: Option<(u32, String)>,
    pipelines: Option<(String, Vec<wgpu::RenderPipeline>, wgpu::BindGroupLayout, wgpu::BindGroupLayout)>,
    images: HashMap<u32, Image>,
    blank: Option<wgpu::BindGroup>,
    frame: u64,
    /// Ops drawn, for the stats line.
    pub ops_drawn: u64,
}

impl CanvasGpu {
    /// The shader version held (0: none), for `canvasShaders` of the next request.
    pub fn shader_version(&self) -> u32 {
        self.wgsl.as_ref().map_or(0, |(v, _)| *v)
    }

    /// The image ids held, for `canvasImages` of the next request.
    pub fn images(&self) -> Vec<u32> {
        let mut ids: Vec<u32> = self.images.keys().copied().collect();
        ids.sort_unstable();
        ids
    }

    /// Forgets every image (a lost device, or a frame the host refused).
    pub fn forget(&mut self) {
        self.images.clear();
        self.blank = None;
        self.pipelines = None;
    }

    pub fn set_shader(&mut self, version: u32, text: Option<&str>) {
        if let Some(text) = text {
            self.wgsl = Some((version, text.to_owned()));
        }
    }

    fn layouts(device: &wgpu::Device) -> (wgpu::BindGroupLayout, wgpu::BindGroupLayout) {
        let storage = |binding: u32| wgpu::BindGroupLayoutEntry {
            binding,
            visibility: wgpu::ShaderStages::VERTEX | wgpu::ShaderStages::FRAGMENT,
            ty: wgpu::BindingType::Buffer {
                ty: wgpu::BufferBindingType::Storage { read_only: true },
                has_dynamic_offset: false,
                min_binding_size: None,
            },
            count: None,
        };
        let data = device.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
            label: Some("canvas ops"),
            entries: &[
                storage(0),
                storage(1),
                storage(2),
                wgpu::BindGroupLayoutEntry {
                    binding: 3,
                    visibility: wgpu::ShaderStages::VERTEX | wgpu::ShaderStages::FRAGMENT,
                    ty: wgpu::BindingType::Buffer {
                        ty: wgpu::BufferBindingType::Uniform,
                        has_dynamic_offset: false,
                        min_binding_size: NonZeroU64::new(16),
                    },
                    count: None,
                },
            ],
        });
        let image = device.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
            label: Some("canvas image"),
            entries: &[wgpu::BindGroupLayoutEntry {
                binding: 0,
                visibility: wgpu::ShaderStages::FRAGMENT,
                ty: wgpu::BindingType::Texture {
                    sample_type: wgpu::TextureSampleType::Float { filterable: true },
                    view_dimension: wgpu::TextureViewDimension::D2,
                    multisampled: false,
                },
                count: None,
            }],
        });
        (data, image)
    }

    fn blend(index: usize) -> wgpu::BlendState {
        use wgpu::BlendFactor as F;
        let (src, dst) = match index {
            0 => (F::One, F::OneMinusSrcAlpha),
            1 => (F::One, F::One),
            2 => (F::Zero, F::OneMinusSrcAlpha),
            3 => (F::DstAlpha, F::OneMinusSrcAlpha),
            4 => (F::OneMinusDstAlpha, F::One),
            _ => (F::OneMinusDstAlpha, F::OneMinusSrcAlpha),
        };
        let c = wgpu::BlendComponent { src_factor: src, dst_factor: dst, operation: wgpu::BlendOperation::Add };
        wgpu::BlendState { color: c, alpha: c }
    }

    fn ensure_pipelines(&mut self, device: &wgpu::Device, format: wgpu::TextureFormat) -> Result<(), String> {
        let (_, text) = self.wgsl.as_ref().ok_or("canvas ops with no canvas shader held")?;
        if self.pipelines.as_ref().is_some_and(|(t, ..)| t == text) {
            return Ok(());
        }
        let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("canvas ops"),
            source: wgpu::ShaderSource::Wgsl(text.as_str().into()),
        });
        let (data, image) = Self::layouts(device);
        let layout = device.create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
            label: Some("canvas ops"),
            bind_group_layouts: &[Some(&data), Some(&image)],
            immediate_size: 0,
        });
        let pipelines = (0..BLENDS)
            .map(|b| {
                device.create_render_pipeline(&wgpu::RenderPipelineDescriptor {
                    label: Some("canvas ops"),
                    layout: Some(&layout),
                    vertex: wgpu::VertexState {
                        module: &module,
                        entry_point: Some("vs_canvas"),
                        compilation_options: Default::default(),
                        buffers: &[],
                    },
                    fragment: Some(wgpu::FragmentState {
                        module: &module,
                        entry_point: Some("fs_canvas"),
                        compilation_options: Default::default(),
                        targets: &[Some(wgpu::ColorTargetState {
                            format,
                            blend: Some(Self::blend(b)),
                            write_mask: wgpu::ColorWrites::ALL,
                        })],
                    }),
                    primitive: wgpu::PrimitiveState::default(),
                    depth_stencil: None,
                    multisample: wgpu::MultisampleState::default(),
                    multiview_mask: None,
                    cache: None,
                })
            })
            .collect();
        self.blank = None;
        self.images.clear();
        self.pipelines = Some((text.clone(), pipelines, data, image));
        Ok(())
    }

    fn image_group(device: &wgpu::Device, queue: &wgpu::Queue, layout: &wgpu::BindGroupLayout, width: u32, height: u32, bytes: &[u8]) -> (wgpu::Texture, wgpu::BindGroup) {
        let texture = device.create_texture(&wgpu::TextureDescriptor {
            label: Some("canvas image"),
            size: wgpu::Extent3d { width, height, depth_or_array_layers: 1 },
            mip_level_count: 1,
            sample_count: 1,
            dimension: wgpu::TextureDimension::D2,
            format: wgpu::TextureFormat::Rgba8Unorm,
            usage: wgpu::TextureUsages::TEXTURE_BINDING | wgpu::TextureUsages::COPY_DST,
            view_formats: &[],
        });
        queue.write_texture(
            wgpu::TexelCopyTextureInfo { texture: &texture, mip_level: 0, origin: wgpu::Origin3d::ZERO, aspect: wgpu::TextureAspect::All },
            bytes,
            wgpu::TexelCopyBufferLayout { offset: 0, bytes_per_row: Some(width * 4), rows_per_image: Some(height) },
            wgpu::Extent3d { width, height, depth_or_array_layers: 1 },
        );
        let view = texture.create_view(&wgpu::TextureViewDescriptor::default());
        let group = device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: Some("canvas image"),
            layout,
            entries: &[wgpu::BindGroupEntry { binding: 0, resource: wgpu::BindingResource::TextureView(&view) }],
        });
        (texture, group)
    }

    /// Takes the images of a frame (before its draws).
    pub fn take_images(&mut self, device: &wgpu::Device, queue: &wgpu::Queue, format: wgpu::TextureFormat, images: &[CanvasImage]) -> Result<(), String> {
        if images.is_empty() {
            return Ok(());
        }
        self.ensure_pipelines(device, format)?;
        self.frame += 1;
        let layout = &self.pipelines.as_ref().expect("pipelines").3;
        for m in images {
            let (texture, group) = Self::image_group(device, queue, layout, m.width, m.height, &m.bytes);
            self.images.insert(m.id, Image { group, used: self.frame, _texture: texture });
        }
        Ok(())
    }

    /// Encodes the render pass of one canvas into `target` (the canvas texture, `width x height`).
    #[allow(clippy::too_many_arguments)]
    pub fn encode(
        &mut self,
        device: &wgpu::Device,
        queue: &wgpu::Queue,
        encoder: &mut wgpu::CommandEncoder,
        target: &wgpu::TextureView,
        format: wgpu::TextureFormat,
        size: [u32; 2],
        draw: &CanvasDraw,
    ) -> Result<(), String> {
        self.ensure_pipelines(device, format)?;
        self.frame += 1;
        let frame = self.frame;
        let (_, pipelines, data_layout, image_layout) = self.pipelines.as_ref().expect("pipelines");
        if self.blank.is_none() {
            // the bind group keeps its texture alive
            self.blank = Some(Self::image_group(device, queue, image_layout, 1, 1, &[0, 0, 0, 0]).1);
        }
        let count = draw.count();
        for i in 0..count {
            let w = &draw.ops[i * OP_WORDS..];
            if w[5] == 3 {
                match self.images.get_mut(&w[6]) {
                    Some(m) => m.used = frame,
                    None => return Err(format!("canvas op {i} names image {} that is not held", w[6])),
                }
            }
        }
        let storage = |words: &[u8], label: &str| {
            let size = (words.len() as u64).max(16);
            let buffer = device.create_buffer(&wgpu::BufferDescriptor {
                label: Some(label),
                size,
                usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_DST,
                mapped_at_creation: false,
            });
            if !words.is_empty() {
                queue.write_buffer(&buffer, 0, words);
            }
            buffer
        };
        let ops = storage(bytemuck::cast_slice(&draw.ops), "canvas ops");
        let edges = storage(bytemuck::cast_slice(&draw.edges), "canvas edges");
        let tables = storage(bytemuck::cast_slice(&draw.tables), "canvas tables");
        let uniform = device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("canvas size"),
            size: 16,
            usage: wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        queue.write_buffer(&uniform, 0, bytemuck::cast_slice(&[size[0] as f32, size[1] as f32, 0.0f32, 0.0f32]));
        let group = device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: Some("canvas ops"),
            layout: data_layout,
            entries: &[
                wgpu::BindGroupEntry { binding: 0, resource: ops.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 1, resource: edges.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 2, resource: tables.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 3, resource: uniform.as_entire_binding() },
            ],
        });
        let blank = self.blank.as_ref().expect("blank image");
        let mut pass = encoder.begin_render_pass(&wgpu::RenderPassDescriptor {
            label: Some("canvas ops"),
            color_attachments: &[Some(wgpu::RenderPassColorAttachment {
                view: target,
                depth_slice: None,
                resolve_target: None,
                ops: wgpu::Operations {
                    load: if draw.clear { wgpu::LoadOp::Clear(wgpu::Color::TRANSPARENT) } else { wgpu::LoadOp::Load },
                    store: wgpu::StoreOp::Store,
                },
            })],
            ..Default::default()
        });
        pass.set_bind_group(0, &group, &[]);
        let mut last_blend = usize::MAX;
        for i in 0..count {
            let w = &draw.ops[i * OP_WORDS..];
            let blend = w[1] as usize;
            if blend != last_blend {
                pass.set_pipeline(&pipelines[blend]);
                last_blend = blend;
            }
            let image = if w[5] == 3 { &self.images[&w[6]].group } else { blank };
            pass.set_bind_group(1, image, &[]);
            pass.draw(0..6, i as u32..i as u32 + 1);
        }
        drop(pass);
        self.ops_drawn += count as u64;
        Ok(())
    }

    /// Drops the images used least recently past `MAX_IMAGES` (between frames).
    pub fn trim(&mut self) {
        if self.images.len() <= MAX_IMAGES {
            return;
        }
        let mut used: Vec<(u64, u32)> = self.images.iter().map(|(id, m)| (m.used, *id)).collect();
        used.sort_unstable();
        for (_, id) in used.iter().take(self.images.len() - MAX_IMAGES) {
            self.images.remove(id);
        }
    }
}
