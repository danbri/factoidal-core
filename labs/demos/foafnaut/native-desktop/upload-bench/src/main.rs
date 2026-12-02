// Compare two ways to upload the per-frame scene words: new buffers and a new
// bind group on each frame (old gpu.rs), and kept buffers written with
// write_buffer (new gpu.rs). Same draw, same offscreen target.
use std::num::NonZeroU64;
use std::time::Instant;
use wgpu::util::DeviceExt;

const WGSL: &str = r#"
@group(0) @binding(0) var<storage, read> params: array<f32>;
@group(0) @binding(1) var<storage, read> tiles: array<u32>;
@vertex fn vs(@builtin(vertex_index) i: u32) -> @builtin(position) vec4f {
  let p = array(vec2f(-1.,-1.), vec2f(3.,-1.), vec2f(-1.,3.));
  return vec4f(p[i], 0., 1.);
}
@fragment fn fs(@builtin(position) q: vec4f) -> @location(0) vec4f {
  let n = arrayLength(&tiles); let m = arrayLength(&params);
  let t = tiles[u32(q.x) % n]; let a = params[u32(q.y) % m];
  return vec4f(f32(t & 255u) / 255., a, f32(n % 7u) / 7., 1.);
}"#;

fn main() {
    let inst = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle());
    let adapter = pollster::block_on(inst.request_adapter(&Default::default())).unwrap();
    eprintln!("adapter: {}", adapter.get_info().name);
    let (device, queue) = pollster::block_on(adapter.request_device(&wgpu::DeviceDescriptor {
        required_limits: adapter.limits(), ..Default::default() })).unwrap();
    let (w, h) = (402u32, 874u32); // iPhone 17 Pro points at 1x, to keep lavapipe fill cost low
    let target = device.create_texture(&wgpu::TextureDescriptor { label: None,
        size: wgpu::Extent3d { width: w, height: h, depth_or_array_layers: 1 }, mip_level_count: 1,
        sample_count: 1, dimension: wgpu::TextureDimension::D2, format: wgpu::TextureFormat::Bgra8Unorm,
        usage: wgpu::TextureUsages::RENDER_ATTACHMENT, view_formats: &[] });
    let view = target.create_view(&Default::default());
    let shader = device.create_shader_module(wgpu::ShaderModuleDescriptor { label: None,
        source: wgpu::ShaderSource::Wgsl(WGSL.into()) });
    let pipe = device.create_render_pipeline(&wgpu::RenderPipelineDescriptor { label: None, layout: None,
        vertex: wgpu::VertexState { module: &shader, entry_point: Some("vs"), buffers: &[], compilation_options: Default::default() },
        fragment: Some(wgpu::FragmentState { module: &shader, entry_point: Some("fs"),
            targets: &[Some(wgpu::TextureFormat::Bgra8Unorm.into())], compilation_options: Default::default() }),
        primitive: Default::default(), depth_stencil: None, multisample: Default::default(), multiview_mask: None, cache: None });
    let draw = |group: &wgpu::BindGroup| {
        let mut enc = device.create_command_encoder(&Default::default());
        { let mut pass = enc.begin_render_pass(&wgpu::RenderPassDescriptor {
            color_attachments: &[Some(wgpu::RenderPassColorAttachment { view: &view, depth_slice: None, resolve_target: None,
                ops: wgpu::Operations { load: wgpu::LoadOp::Clear(wgpu::Color::WHITE), store: wgpu::StoreOp::Store } })],
            ..Default::default() });
          pass.set_pipeline(&pipe); pass.set_bind_group(0, group, &[]); pass.draw(0..3, 0..1); }
        queue.submit([enc.finish()]);
    };
    let frames = 200;
    for (floats, words) in [(16_384usize, 65_536usize), (262_144, 524_288), (2_097_152, 2_097_152)] {
        // vary the length a little per frame, as an animation does
        let scene = |i: usize| -> (Vec<f32>, Vec<u32>) {
            let f = floats - (i % 17) * 4; let t = words - (i % 13) * 4;
            ((0..f).map(|k| (k + i) as f32 * 1e-6).collect(), (0..t).map(|k| (k ^ i) as u32).collect())
        };
        // old path
        let mut cpu_old = 0f64;
        let start = Instant::now();
        for i in 0..frames {
            let (d, t) = scene(i);
            let c = Instant::now();
            let db = device.create_buffer_init(&wgpu::util::BufferInitDescriptor { label: None,
                contents: &d.into_iter().flat_map(f32::to_le_bytes).collect::<Vec<_>>(),
                usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_DST });
            let tb = device.create_buffer_init(&wgpu::util::BufferInitDescriptor { label: None,
                contents: &t.into_iter().flat_map(u32::to_le_bytes).collect::<Vec<_>>(),
                usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_DST });
            let g = device.create_bind_group(&wgpu::BindGroupDescriptor { label: None,
                layout: &pipe.get_bind_group_layout(0), entries: &[
                wgpu::BindGroupEntry { binding: 0, resource: db.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 1, resource: tb.as_entire_binding() }] });
            draw(&g);
            cpu_old += c.elapsed().as_secs_f64();
            device.poll(wgpu::PollType::wait_indefinitely()).unwrap();
        }
        let wall_old = start.elapsed().as_secs_f64();
        // new path
        let mut cpu_new = 0f64;
        let mut kept: Option<(wgpu::Buffer, wgpu::Buffer, u64, u64, wgpu::BindGroup)> = None;
        let mut cap = (0u64, 0u64);
        let mut bufs: Option<(wgpu::Buffer, wgpu::Buffer)> = None;
        let start = Instant::now();
        for i in 0..frames {
            let (d, t) = scene(i);
            let c = Instant::now();
            let (db_len, tb_len) = (d.len() as u64 * 4, t.len() as u64 * 4);
            let grew = db_len > cap.0 || tb_len > cap.1;
            if grew {
                let mk = |n: u64| device.create_buffer(&wgpu::BufferDescriptor { label: None, size: (n + n / 2) & !3,
                    usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_DST, mapped_at_creation: false });
                bufs = Some((mk(db_len), mk(tb_len))); cap = ((db_len + db_len / 2) & !3, (tb_len + tb_len / 2) & !3);
            }
            let (db, tb) = bufs.as_ref().unwrap();
            queue.write_buffer(db, 0, bytemuck::cast_slice(d.as_slice()));
            queue.write_buffer(tb, 0, bytemuck::cast_slice(t.as_slice()));
            if grew || kept.as_ref().is_none_or(|k| k.2 != db_len || k.3 != tb_len) {
                let g = device.create_bind_group(&wgpu::BindGroupDescriptor { label: None,
                    layout: &pipe.get_bind_group_layout(0), entries: &[
                    wgpu::BindGroupEntry { binding: 0, resource: wgpu::BindingResource::Buffer(wgpu::BufferBinding { buffer: db, offset: 0, size: NonZeroU64::new(db_len) }) },
                    wgpu::BindGroupEntry { binding: 1, resource: wgpu::BindingResource::Buffer(wgpu::BufferBinding { buffer: tb, offset: 0, size: NonZeroU64::new(tb_len) }) }] });
                kept = Some((db.clone(), tb.clone(), db_len, tb_len, g));
            }
            draw(&kept.as_ref().unwrap().4);
            cpu_new += c.elapsed().as_secs_f64();
            device.poll(wgpu::PollType::wait_indefinitely()).unwrap();
        }
        let wall_new = start.elapsed().as_secs_f64();
        let mb = (floats + words) as f64 * 4.0 / 1e6;
        println!("{mb:6.2} MB/frame: upload+encode per frame old {:7.3} ms new {:7.3} ms; wall per frame old {:7.3} new {:7.3}",
            cpu_old * 1e3 / frames as f64, cpu_new * 1e3 / frames as f64,
            wall_old * 1e3 / frames as f64, wall_new * 1e3 / frames as f64);
    }
}
