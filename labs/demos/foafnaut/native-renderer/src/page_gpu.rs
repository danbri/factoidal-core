//! Page WebGPU and WebGL commands, replayed on the host's device (issue
//! https://github.com/danbri/factoidal-core/issues/1311; record
//! `docs/designissues/2026-11-08-page-gpu.md`). The same replay as `page-gpu.mjs` of the Deno
//! host and the Hub, for the native hosts that share this crate: the Rust desktop host and the
//! iOS and Android view host.
//!
//! Lean (`L4Factoidal.PageGpu`) parses, validates and plans every command of a page script and
//! gives the host commands of a script turn (`gpu`, `gpuPage`). Every id, size, offset, usage,
//! vertex layout, topology, shader text and clear colour here is Lean's. The theorems of
//! `PageGpu/Theorems.lean` and `PageGpu/Isolation.lean` are about those commands; this replay
//! decides nothing. It keeps one object table for each page session of each engine session
//! (a tab's engine session numbers its pages from 1, so the engine session is part of the key)
//! and looks up a command's objects only in the table of that page, so a command of one page
//! cannot reach an object of another page, of another tab, or of the browser (layer textures,
//! the chrome): those are not in any table.
//! A command whose object is absent (a host compile error made none) is skipped and counted.
//!
//! The page canvas textures are drawn into the pixel rasters that the engine names in a
//! composite frame (`pageGpuCanvases`), with the blit WGSL that the engine gives
//! (`pageGpuWgsl`). Byte transfer only: base64 to bytes, bytes to the GPU, readback bytes back.

use std::collections::HashMap;

use bubblepop_native_core::SessionId;
use serde_json::{Value, json};

/// The format of every page canvas texture (`PageGpu.Command.configure`).
pub const CANVAS_FORMAT: wgpu::TextureFormat = wgpu::TextureFormat::Rgba8Unorm;
/// The most page tables held; past it the one used least recently goes.
pub const MAX_PAGES: usize = 8;

/// Counts for the stats line and the tests.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PageGpuStats {
    pub commands: u64,
    pub passes: u64,
    pub compute_passes: u64,
    pub reads: u64,
    /// Commands not replayed: malformed, of another page, or naming an absent object.
    pub skipped: u64,
    /// Validation errors that the device reported for a replay.
    pub errors: u64,
    pub blits: u64,
}

enum Obj {
    Canvas { texture: wgpu::Texture, node: u64 },
    Buffer(wgpu::Buffer),
    Shader(wgpu::ShaderModule),
    Pipeline(wgpu::RenderPipeline),
    Bind(wgpu::BindGroup),
    ComputePipeline(wgpu::ComputePipeline, wgpu::BindGroupLayout),
}

impl Obj {
    fn destroy(&self) {
        match self {
            Obj::Canvas { texture, .. } => texture.destroy(),
            Obj::Buffer(b) => b.destroy(),
            _ => {}
        }
    }
}

#[derive(Default)]
struct Table {
    objs: HashMap<u64, Obj>,
    /// DOM node of a canvas element to its object id.
    canvases: HashMap<u64, u64>,
    used: u64,
}

impl Table {
    fn clear(&mut self) {
        for o in self.objs.values() {
            o.destroy();
        }
        self.objs.clear();
        self.canvases.clear();
    }
}

/// The page GPU objects of one host device: one table for each (engine session, page session).
#[derive(Default)]
pub struct PageGpu {
    tables: Vec<(SessionId, u64, Table)>,
    /// The engine session of the replay in progress.
    current: Option<SessionId>,
    clock: u64,
    blit: Option<(String, wgpu::RenderPipeline, wgpu::Sampler)>,
    pub stats: PageGpuStats,
}

/// A readback answer for Lean (`scriptSession` action `gpuRead`, field `results`).
pub type ReadResult = Value;

fn gid(v: &Value, page: u64) -> Option<u64> {
    let a = v.as_array()?;
    if a.len() != 2 || a[0].as_u64()? != page {
        return None;
    }
    a[1].as_u64()
}

fn num(v: &Value) -> Option<u64> {
    v.as_u64()
}

fn num32(v: &Value) -> Option<u32> {
    v.as_u64().and_then(|n| u32::try_from(n).ok())
}

/// Standard base64 (RFC 4648 section 4, with padding) to bytes.
pub fn base64_decode(text: &str) -> Option<Vec<u8>> {
    let b = text.as_bytes();
    if !b.len().is_multiple_of(4) {
        return None;
    }
    let val = |c: u8| -> Option<u32> {
        Some(match c {
            b'A'..=b'Z' => c - b'A',
            b'a'..=b'z' => c - b'a' + 26,
            b'0'..=b'9' => c - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            _ => return None,
        } as u32)
    };
    let mut out = Vec::with_capacity(b.len() / 4 * 3);
    for (i, q) in b.chunks_exact(4).enumerate() {
        let last = i + 1 == b.len() / 4;
        let pad = q.iter().rev().take_while(|&&c| c == b'=').count();
        if pad > 2 || (pad > 0 && !last) {
            return None;
        }
        let mut w = 0u32;
        for &c in &q[..4 - pad] {
            w = w << 6 | val(c)?;
        }
        w <<= 6 * pad as u32;
        out.push((w >> 16) as u8);
        if pad < 2 {
            out.push((w >> 8) as u8);
        }
        if pad < 1 {
            out.push(w as u8);
        }
    }
    Some(out)
}

/// Standard base64 with padding.
pub fn base64_encode(bytes: &[u8]) -> String {
    const T: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut s = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for c in bytes.chunks(3) {
        let w = u32::from(c[0]) << 16 | u32::from(*c.get(1).unwrap_or(&0)) << 8 | u32::from(*c.get(2).unwrap_or(&0));
        s.push(T[(w >> 18) as usize & 63] as char);
        s.push(T[(w >> 12) as usize & 63] as char);
        s.push(if c.len() > 1 { T[(w >> 6) as usize & 63] as char } else { '=' });
        s.push(if c.len() > 2 { T[w as usize & 63] as char } else { '=' });
    }
    s
}

fn vertex_format(name: &str) -> Option<wgpu::VertexFormat> {
    Some(match name {
        "float32" => wgpu::VertexFormat::Float32,
        "float32x2" => wgpu::VertexFormat::Float32x2,
        "float32x3" => wgpu::VertexFormat::Float32x3,
        "float32x4" => wgpu::VertexFormat::Float32x4,
        _ => return None,
    })
}

fn topology(name: &str) -> Option<wgpu::PrimitiveTopology> {
    Some(match name {
        "triangle-list" => wgpu::PrimitiveTopology::TriangleList,
        "triangle-strip" => wgpu::PrimitiveTopology::TriangleStrip,
        "line-list" => wgpu::PrimitiveTopology::LineList,
        "point-list" => wgpu::PrimitiveTopology::PointList,
        _ => return None,
    })
}

/// The vertex layouts of a `pipeline` command (`Wire.layoutJson`).
fn layouts(v: &Value) -> Option<Vec<(u64, Vec<wgpu::VertexAttribute>)>> {
    v.as_array()?
        .iter()
        .map(|l| {
            let stride = num(&l["arrayStride"])?;
            let attrs = l["attributes"]
                .as_array()?
                .iter()
                .map(|a| {
                    Some(wgpu::VertexAttribute {
                        format: vertex_format(a["format"].as_str()?)?,
                        offset: num(&a["offset"])?,
                        shader_location: num32(&a["shaderLocation"])?,
                    })
                })
                .collect::<Option<Vec<_>>>()?;
            Some((stride, attrs))
        })
        .collect()
}

impl PageGpu {
    /// The number of page tables held.
    pub fn table_count(&self) -> usize {
        self.tables.len()
    }

    fn find(&self, owner: &SessionId, page: u64) -> Option<&Table> {
        self.tables.iter().find(|(o, p, _)| o == owner && *p == page).map(|(_, _, t)| t)
    }

    /// Drops the table of page `page` of engine session `owner` and its GPU objects.
    pub fn forget_page(&mut self, owner: &SessionId, page: u64) {
        self.tables.retain_mut(|(o, p, t)| {
            let gone = o == owner && *p == page;
            if gone {
                t.clear();
            }
            !gone
        });
    }

    /// Drops every table of engine session `owner` (its tab closed or its document went).
    pub fn forget_owner(&mut self, owner: &SessionId) {
        self.tables.retain_mut(|(o, _, t)| {
            let gone = o == owner;
            if gone {
                t.clear();
            }
            !gone
        });
    }

    /// Drops every table (a lost device).
    pub fn forget(&mut self) {
        for (_, _, t) in &mut self.tables {
            t.clear();
        }
        self.tables.clear();
        self.blit = None;
    }

    /// True when page `page` of engine session `owner` has a canvas texture for DOM node `node`.
    pub fn has_canvas(&self, owner: &SessionId, page: u64, node: u64) -> bool {
        self.find(owner, page).is_some_and(|t| t.canvases.contains_key(&node))
    }

    /// The table of `page` of the replay's engine session, made if absent.
    fn table(&mut self, page: u64) -> &mut Table {
        self.clock += 1;
        let owner = self.current.clone().expect("a replay sets its engine session");
        let at = match self.tables.iter().position(|(o, p, _)| *o == owner && *p == page) {
            Some(at) => at,
            None => {
                if self.tables.len() >= MAX_PAGES
                    && let Some(oldest) = (0..self.tables.len()).min_by_key(|&i| self.tables[i].2.used)
                {
                    let (_, _, mut t) = self.tables.remove(oldest);
                    t.clear();
                }
                self.tables.push((owner, page, Table::default()));
                self.tables.len() - 1
            }
        };
        let t = &mut self.tables[at].2;
        t.used = self.clock;
        t
    }

    /// Replays the host commands of one script turn of page session `page`, in order. The
    /// answer is the readbacks the commands asked for, for Lean (`gpuRead` `results`): each
    /// `{ticket, dataBase64}`, or `{ticket, error:true}`.
    pub fn replay(&mut self, device: &wgpu::Device, queue: &wgpu::Queue, owner: &SessionId, page: u64, commands: &[Value]) -> Vec<ReadResult> {
        self.current = Some(owner.clone());
        let scope = device.push_error_scope(wgpu::ErrorFilter::Validation);
        let mut reads: Vec<(u64, u64, u64)> = Vec::new();
        for c in commands {
            if self.one(device, queue, page, c, &mut reads).is_some() {
                self.stats.commands += 1;
            } else {
                self.stats.skipped += 1;
            }
        }
        if pollster::block_on(scope.pop()).is_some() {
            self.stats.errors += 1;
        }
        let mut out = Vec::new();
        for (ticket, id, size) in reads {
            let buffer = match self.find(owner, page).and_then(|t| t.objs.get(&id)) {
                Some(Obj::Buffer(b)) => b.clone(),
                _ => {
                    out.push(json!({"ticket": ticket, "error": true}));
                    continue;
                }
            };
            let (tx, rx) = std::sync::mpsc::channel();
            buffer.slice(..size).map_async(wgpu::MapMode::Read, move |r| {
                let _ = tx.send(r.is_ok());
            });
            let _ = device.poll(wgpu::PollType::wait_indefinitely());
            if rx.recv().unwrap_or(false) {
                let bytes = buffer.slice(..size).get_mapped_range().to_vec();
                buffer.unmap();
                self.stats.reads += 1;
                out.push(json!({"ticket": ticket, "dataBase64": base64_encode(&bytes)}));
            } else {
                out.push(json!({"ticket": ticket, "error": true}));
            }
        }
        out
    }

    fn one(&mut self, device: &wgpu::Device, queue: &wgpu::Queue, page: u64, c: &Value, reads: &mut Vec<(u64, u64, u64)>) -> Option<()> {
        let kind = c["k"].as_str()?;
        let g = || gid(&c["g"], page);
        match kind {
            "canvas" => {
                let (id, node, w, h) = (g()?, num(&c["node"])?, num32(&c["w"])?, num32(&c["h"])?);
                if w == 0 || h == 0 || w > 8192 || h > 8192 {
                    return None;
                }
                let usage = wgpu::TextureUsages::from_bits(num32(&c["usage"])?)?;
                let texture = device.create_texture(&wgpu::TextureDescriptor {
                    label: Some("page canvas"),
                    size: wgpu::Extent3d { width: w, height: h, depth_or_array_layers: 1 },
                    mip_level_count: 1,
                    sample_count: 1,
                    dimension: wgpu::TextureDimension::D2,
                    format: CANVAS_FORMAT,
                    usage,
                    view_formats: &[],
                });
                let t = self.table(page);
                if let Some(old) = t.objs.insert(id, Obj::Canvas { texture, node }) {
                    old.destroy();
                }
                t.canvases.insert(node, id);
            }
            "buffer" => {
                let id = g()?;
                let usage = wgpu::BufferUsages::from_bits(num32(&c["usage"])?)?;
                let buffer = device.create_buffer(&wgpu::BufferDescriptor {
                    label: Some("page buffer"),
                    size: num(&c["size"])?,
                    usage,
                    mapped_at_creation: false,
                });
                if let Some(old) = self.table(page).objs.insert(id, Obj::Buffer(buffer)) {
                    old.destroy();
                }
            }
            "clear" => {
                let size = num(&c["size"])?;
                let Some(Obj::Buffer(b)) = self.table(page).objs.get(&g()?) else { return None };
                let mut encoder = device.create_command_encoder(&Default::default());
                encoder.clear_buffer(b, 0, Some(size));
                queue.submit([encoder.finish()]);
            }
            "write" => {
                let offset = num(&c["offset"])?;
                let bytes = base64_decode(c["data"].as_str()?)?;
                let Some(Obj::Buffer(b)) = self.table(page).objs.get(&g()?) else { return None };
                if offset.checked_add(bytes.len() as u64)? > b.size() {
                    return None;
                }
                queue.write_buffer(b, offset, &bytes);
            }
            "shader" => {
                let id = g()?;
                let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
                    label: Some("page shader"),
                    source: wgpu::ShaderSource::Wgsl(c["code"].as_str()?.into()),
                });
                self.table(page).objs.insert(id, Obj::Shader(module));
            }
            "pipeline" => {
                let id = g()?;
                let ls = layouts(&c["buffers"])?;
                let topology = topology(c["topology"].as_str()?)?;
                let (vs, fs) = (c["vs"].as_str()?, c["fs"].as_str()?);
                let t = self.table(page);
                let Some(Obj::Shader(module)) = t.objs.get(&gid(&c["shader"], page)?) else { return None };
                let buffers: Vec<wgpu::VertexBufferLayout> = ls
                    .iter()
                    .map(|(stride, attrs)| wgpu::VertexBufferLayout {
                        array_stride: *stride,
                        step_mode: wgpu::VertexStepMode::Vertex,
                        attributes: attrs,
                    })
                    .collect();
                let pipeline = device.create_render_pipeline(&wgpu::RenderPipelineDescriptor {
                    label: Some("page pipeline"),
                    layout: None,
                    vertex: wgpu::VertexState {
                        module,
                        entry_point: Some(vs),
                        compilation_options: Default::default(),
                        buffers: &buffers,
                    },
                    fragment: Some(wgpu::FragmentState {
                        module,
                        entry_point: Some(fs),
                        compilation_options: Default::default(),
                        targets: &[Some(CANVAS_FORMAT.into())],
                    }),
                    primitive: wgpu::PrimitiveState { topology, ..Default::default() },
                    depth_stencil: None,
                    multisample: wgpu::MultisampleState::default(),
                    multiview_mask: None,
                    cache: None,
                });
                t.objs.insert(id, Obj::Pipeline(pipeline));
            }
            "bind" => {
                let id = g()?;
                let size = num(&c["size"])?;
                let t = self.table(page);
                let Some(Obj::Pipeline(p)) = t.objs.get(&gid(&c["pipeline"], page)?) else { return None };
                let Some(Obj::Buffer(b)) = t.objs.get(&gid(&c["buffer"], page)?) else { return None };
                let group = device.create_bind_group(&wgpu::BindGroupDescriptor {
                    label: Some("page bind group"),
                    layout: &p.get_bind_group_layout(0),
                    entries: &[wgpu::BindGroupEntry {
                        binding: 0,
                        resource: wgpu::BindingResource::Buffer(wgpu::BufferBinding {
                            buffer: b,
                            offset: 0,
                            size: wgpu::BufferSize::new(size),
                        }),
                    }],
                });
                t.objs.insert(id, Obj::Bind(group));
            }
            "pass" => {
                let clear = c["clear"].as_array()?;
                if clear.len() != 4 {
                    return None;
                }
                let ch = |i: usize| clear[i].as_u64().map(|v| v.min(255) as f64 / 255.0);
                let color = wgpu::Color { r: ch(0)?, g: ch(1)?, b: ch(2)?, a: ch(3)? };
                let t = self.table(page);
                let Some(Obj::Canvas { texture, .. }) = t.objs.get(&gid(&c["canvas"], page)?) else { return None };
                let view = texture.create_view(&Default::default());
                // Every object of every draw first: a draw that names an absent object skips the pass.
                let mut draws = Vec::new();
                for d in c["draws"].as_array()? {
                    let Some(Obj::Pipeline(p)) = t.objs.get(&gid(&d["pipeline"], page)?) else { return None };
                    let bind = if d["bind"].is_null() {
                        None
                    } else {
                        let Some(Obj::Bind(b)) = t.objs.get(&gid(&d["bind"], page)?) else { return None };
                        Some(b)
                    };
                    let vbufs = d["vbufs"]
                        .as_array()?
                        .iter()
                        .map(|v| match t.objs.get(&gid(v, page)?) {
                            Some(Obj::Buffer(b)) => Some(b),
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()?;
                    let (count, instances, first, first_instance) =
                        (num32(&d["count"])?, num32(&d["instances"])?, num32(&d["first"])?, num32(&d["firstInstance"])?);
                    draws.push((p, bind, vbufs, count, instances, first, first_instance));
                }
                let mut encoder = device.create_command_encoder(&Default::default());
                {
                    let mut pass = encoder.begin_render_pass(&wgpu::RenderPassDescriptor {
                        label: Some("page pass"),
                        color_attachments: &[Some(wgpu::RenderPassColorAttachment {
                            view: &view,
                            depth_slice: None,
                            resolve_target: None,
                            ops: wgpu::Operations { load: wgpu::LoadOp::Clear(color), store: wgpu::StoreOp::Store },
                        })],
                        depth_stencil_attachment: None,
                        timestamp_writes: None,
                        occlusion_query_set: None,
                        multiview_mask: None,
                    });
                    for (p, bind, vbufs, count, instances, first, first_instance) in &draws {
                        pass.set_pipeline(p);
                        if let Some(b) = bind {
                            pass.set_bind_group(0, Some(*b), &[]);
                        }
                        for (i, b) in vbufs.iter().enumerate() {
                            pass.set_vertex_buffer(i as u32, b.slice(..));
                        }
                        pass.draw(*first..first + count, *first_instance..first_instance + instances);
                    }
                }
                queue.submit([encoder.finish()]);
                self.stats.passes += 1;
            }
            "cpipeline" => {
                let id = g()?;
                let entry = c["entry"].as_str()?;
                let entries = c["layout"]
                    .as_array()?
                    .iter()
                    .map(|e| {
                        let ty = match e[1].as_str()? {
                            "uniform" => wgpu::BufferBindingType::Uniform,
                            "read-only-storage" => wgpu::BufferBindingType::Storage { read_only: true },
                            "storage" => wgpu::BufferBindingType::Storage { read_only: false },
                            _ => return None,
                        };
                        Some(wgpu::BindGroupLayoutEntry {
                            binding: num32(&e[0])?,
                            visibility: wgpu::ShaderStages::COMPUTE,
                            ty: wgpu::BindingType::Buffer { ty, has_dynamic_offset: false, min_binding_size: None },
                            count: None,
                        })
                    })
                    .collect::<Option<Vec<_>>>()?;
                let t = self.table(page);
                let Some(Obj::Shader(module)) = t.objs.get(&gid(&c["shader"], page)?) else { return None };
                let layout = device.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor { label: Some("page compute"), entries: &entries });
                let pl = device.create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
                    label: Some("page compute"),
                    bind_group_layouts: &[Some(&layout)],
                    immediate_size: 0,
                });
                let pipeline = device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                    label: Some("page compute"),
                    layout: Some(&pl),
                    module,
                    entry_point: if entry.is_empty() { None } else { Some(entry) },
                    compilation_options: Default::default(),
                    cache: None,
                });
                t.objs.insert(id, Obj::ComputePipeline(pipeline, layout));
            }
            "cbind" => {
                let id = g()?;
                let t = self.table(page);
                let Some(Obj::ComputePipeline(_, layout)) = t.objs.get(&gid(&c["pipeline"], page)?) else { return None };
                let mut bound = Vec::new();
                for e in c["entries"].as_array()? {
                    let Some(Obj::Buffer(b)) = t.objs.get(&gid(&e[1], page)?) else { return None };
                    bound.push((num32(&e[0])?, b, num(&e[2])?));
                }
                let entries: Vec<wgpu::BindGroupEntry> = bound
                    .iter()
                    .map(|(binding, b, size)| wgpu::BindGroupEntry {
                        binding: *binding,
                        resource: wgpu::BindingResource::Buffer(wgpu::BufferBinding { buffer: b, offset: 0, size: wgpu::BufferSize::new(*size) }),
                    })
                    .collect();
                let group = device.create_bind_group(&wgpu::BindGroupDescriptor { label: Some("page compute"), layout, entries: &entries });
                t.objs.insert(id, Obj::Bind(group));
            }
            "cpass" => {
                let t = self.table(page);
                let mut ds = Vec::new();
                for d in c["dispatches"].as_array()? {
                    let Some(Obj::ComputePipeline(p, _)) = t.objs.get(&gid(&d["pipeline"], page)?) else { return None };
                    let bind = if d["bind"].is_null() {
                        None
                    } else {
                        let Some(Obj::Bind(b)) = t.objs.get(&gid(&d["bind"], page)?) else { return None };
                        Some(b)
                    };
                    ds.push((p, bind, num32(&d["x"])?, num32(&d["y"])?, num32(&d["z"])?));
                }
                let mut encoder = device.create_command_encoder(&Default::default());
                {
                    let mut pass = encoder.begin_compute_pass(&Default::default());
                    for (p, bind, x, y, z) in &ds {
                        pass.set_pipeline(p);
                        if let Some(b) = bind {
                            pass.set_bind_group(0, Some(*b), &[]);
                        }
                        pass.dispatch_workgroups(*x, *y, *z);
                    }
                }
                queue.submit([encoder.finish()]);
                self.stats.compute_passes += 1;
            }
            "copy" => {
                let t = self.table(page);
                let Some(Obj::Buffer(src)) = t.objs.get(&gid(&c["src"], page)?) else { return None };
                let Some(Obj::Buffer(dst)) = t.objs.get(&gid(&c["dst"], page)?) else { return None };
                let mut encoder = device.create_command_encoder(&Default::default());
                encoder.copy_buffer_to_buffer(src, num(&c["srcOffset"])?, dst, num(&c["dstOffset"])?, num(&c["size"])?);
                queue.submit([encoder.finish()]);
            }
            "read" => {
                let id = g()?;
                let Some(Obj::Buffer(b)) = self.table(page).objs.get(&id) else { return None };
                let size = num(&c["size"])?;
                if size > b.size() {
                    return None;
                }
                reads.push((num(&c["ticket"])?, id, size));
            }
            "destroy" => {
                let id = g()?;
                let t = self.table(page);
                let old = t.objs.remove(&id)?;
                t.canvases.retain(|_, v| *v != id);
                old.destroy();
            }
            _ => return None,
        }
        Some(())
    }

    /// Draws the canvas texture of DOM node `node` of page `page` of engine session `owner` into `target` (a pixel
    /// raster, premultiplied), scaled to the whole target, with the engine's blit WGSL
    /// (entry points `vertex` and `fragment`, group 0: binding 0 the texture). False when the
    /// page has no texture for that node (the raster keeps its pixels).
    #[allow(clippy::too_many_arguments)]
    pub fn blit(
        &mut self,
        device: &wgpu::Device,
        encoder: &mut wgpu::CommandEncoder,
        owner: &SessionId,
        page: u64,
        node: u64,
        target: &wgpu::TextureView,
        format: wgpu::TextureFormat,
        wgsl: &str,
    ) -> bool {
        let Some(texture) = self.find(owner, page).and_then(|t| {
            let id = t.canvases.get(&node)?;
            match t.objs.get(id) {
                Some(Obj::Canvas { texture, node: n }) if *n == node => Some(texture.clone()),
                _ => None,
            }
        }) else {
            return false;
        };
        if self.blit.as_ref().is_none_or(|(text, ..)| text != wgsl) {
            let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
                label: Some("page canvas blit"),
                source: wgpu::ShaderSource::Wgsl(wgsl.into()),
            });
            let pipeline = device.create_render_pipeline(&wgpu::RenderPipelineDescriptor {
                label: Some("page canvas blit"),
                layout: None,
                vertex: wgpu::VertexState { module: &module, entry_point: Some("vertex"), compilation_options: Default::default(), buffers: &[] },
                fragment: Some(wgpu::FragmentState {
                    module: &module,
                    entry_point: Some("fragment"),
                    compilation_options: Default::default(),
                    targets: &[Some(format.into())],
                }),
                primitive: wgpu::PrimitiveState::default(),
                depth_stencil: None,
                multisample: wgpu::MultisampleState::default(),
                multiview_mask: None,
                cache: None,
            });
            let sampler = device.create_sampler(&wgpu::SamplerDescriptor::default());
            self.blit = Some((wgsl.to_owned(), pipeline, sampler));
        }
        let (_, pipeline, _) = self.blit.as_ref().expect("blit pipeline");
        let view = texture.create_view(&Default::default());
        let group = device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: Some("page canvas blit"),
            layout: &pipeline.get_bind_group_layout(0),
            entries: &[wgpu::BindGroupEntry { binding: 0, resource: wgpu::BindingResource::TextureView(&view) }],
        });
        {
            let mut pass = encoder.begin_render_pass(&wgpu::RenderPassDescriptor {
                label: Some("page canvas blit"),
                color_attachments: &[Some(wgpu::RenderPassColorAttachment {
                    view: target,
                    depth_slice: None,
                    resolve_target: None,
                    ops: wgpu::Operations { load: wgpu::LoadOp::Clear(wgpu::Color::TRANSPARENT), store: wgpu::StoreOp::Store },
                })],
                depth_stencil_attachment: None,
                timestamp_writes: None,
                occlusion_query_set: None,
                multiview_mask: None,
            });
            pass.set_pipeline(pipeline);
            pass.set_bind_group(0, Some(&group), &[]);
            pass.draw(0..3, 0..1);
        }
        self.stats.blits += 1;
        true
    }
}

#[cfg(test)]
pub(crate) mod tests;
