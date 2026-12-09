//! Replay tests on the default adapter (Mesa lavapipe on a Linux machine with no GPU). The
//! commands are in the form of `PageGpu.Wire.HostCmd.json`; the end-to-end test with the
//! engine's own commands is `native-desktop` `page_gpu_engine` (issue 1311).

use super::*;

fn owner() -> SessionId {
    SessionId::new()
}

/// The blit of `WebLayers.pageGpuWgsl`, copied here so the crate's test needs no engine.
pub const BLIT: &str = "@group(0) @binding(0) var src:texture_2d<f32>;\n@vertex fn vertex(@builtin(vertex_index) i:u32)->@builtin(position) vec4f {let v=array<vec2f,3>(vec2f(-1,-1),vec2f(3,-1),vec2f(-1,3));return vec4f(v[min(i,2u)],0,1);}\n@fragment fn fragment(@builtin(position) p:vec4f)->@location(0) vec4f {let size=vec2f(textureDimensions(src));let t=vec2u(clamp(p.xy,vec2f(0.0),size-vec2f(1.0)));let c=textureLoad(src,t,0);return vec4f(c.rgb*c.a,c.a);}\n";

const TRIANGLE: &str = "@vertex fn vs(@location(0) p:vec2f)->@builtin(position) vec4f {return vec4f(p,0.0,1.0);}\n@fragment fn fs()->@location(0) vec4f {return vec4f(1.0,0.0,0.0,1.0);}\n";

fn device() -> Option<(wgpu::Device, wgpu::Queue)> {
    let instance = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle());
    let adapter = pollster::block_on(instance.request_adapter(&wgpu::RequestAdapterOptions::default())).ok()?;
    eprintln!("page gpu test adapter: {}", adapter.get_info().name);
    pollster::block_on(adapter.request_device(&Default::default())).ok()
}

fn b64(floats: &[f32]) -> String {
    base64_encode(bytemuck::cast_slice(floats))
}

/// Host commands of a page that draws one red triangle over the centre of a 16x16 canvas
/// cleared to `clear` (canvas usage 20 = RENDER_ATTACHMENT | TEXTURE_BINDING, `canvasUsage`).
fn triangle_page(page: u64, node: u64, clear: [u8; 4]) -> Vec<Value> {
    let verts = [-0.5f32, -0.5, 0.5, -0.5, 0.0, 0.5];
    vec![
        json!({"k":"canvas","g":[page,1],"node":node,"w":16,"h":16,"usage":20}),
        json!({"k":"buffer","g":[page,2],"size":24,"usage":40}),
        json!({"k":"clear","g":[page,2],"size":24}),
        json!({"k":"write","g":[page,2],"offset":0,"data":b64(&verts)}),
        json!({"k":"shader","g":[page,3],"code":TRIANGLE}),
        json!({"k":"pipeline","g":[page,4],"shader":[page,3],"vs":"vs","fs":"fs","topology":"triangle-list",
               "buffers":[{"arrayStride":8,"attributes":[{"format":"float32x2","offset":0,"shaderLocation":0}]}]}),
        json!({"k":"pass","canvas":[page,1],"clear":clear,"draws":[{"pipeline":[page,4],"bind":null,"vbufs":[[page,2]],
               "count":3,"instances":1,"first":0,"firstInstance":0}]}),
    ]
}

/// Blits the canvas of `node` into a new 16x16 raster and reads its bytes.
fn blit_bytes(gpu: &mut PageGpu, device: &wgpu::Device, queue: &wgpu::Queue, tab: &SessionId, page: u64, node: u64) -> Option<Vec<u8>> {
    let target = device.create_texture(&wgpu::TextureDescriptor {
        label: None,
        size: wgpu::Extent3d { width: 16, height: 16, depth_or_array_layers: 1 },
        mip_level_count: 1,
        sample_count: 1,
        dimension: wgpu::TextureDimension::D2,
        format: wgpu::TextureFormat::Rgba8Unorm,
        usage: wgpu::TextureUsages::RENDER_ATTACHMENT | wgpu::TextureUsages::COPY_SRC,
        view_formats: &[],
    });
    let view = target.create_view(&Default::default());
    let mut encoder = device.create_command_encoder(&Default::default());
    if !gpu.blit(device, &mut encoder, tab, page, node, &view, wgpu::TextureFormat::Rgba8Unorm, BLIT) {
        return None;
    }
    let out = device.create_buffer(&wgpu::BufferDescriptor {
        label: None,
        size: 256 * 16,
        usage: wgpu::BufferUsages::COPY_DST | wgpu::BufferUsages::MAP_READ,
        mapped_at_creation: false,
    });
    encoder.copy_texture_to_buffer(
        target.as_image_copy(),
        wgpu::TexelCopyBufferInfo { buffer: &out, layout: wgpu::TexelCopyBufferLayout { offset: 0, bytes_per_row: Some(256), rows_per_image: Some(16) } },
        wgpu::Extent3d { width: 16, height: 16, depth_or_array_layers: 1 },
    );
    queue.submit([encoder.finish()]);
    out.slice(..).map_async(wgpu::MapMode::Read, |_| {});
    device.poll(wgpu::PollType::wait_indefinitely()).ok()?;
    let data = out.slice(..).get_mapped_range();
    let mut px = Vec::with_capacity(16 * 16 * 4);
    for row in 0..16 {
        px.extend_from_slice(&data[row * 256..row * 256 + 64]);
    }
    Some(px)
}

fn at(px: &[u8], x: usize, y: usize) -> [u8; 4] {
    let i = (y * 16 + x) * 4;
    [px[i], px[i + 1], px[i + 2], px[i + 3]]
}

#[test]
fn base64_round_trip() {
    for n in 0..20u8 {
        let bytes: Vec<u8> = (0..n).map(|i| i.wrapping_mul(37)).collect();
        assert_eq!(base64_decode(&base64_encode(&bytes)).as_deref(), Some(bytes.as_slice()));
    }
    assert_eq!(base64_decode("AAAA="), None);
    assert_eq!(base64_decode("A=AA"), None);
}

/// Two pages draw into canvases of the same DOM node number: each blit shows its own page's
/// picture (red triangle over the centre, the page's clear colour at the corner).
#[test]
fn two_pages_draw_apart() {
    let Some((device, queue)) = device() else {
        eprintln!("NOT RUN: no adapter");
        return;
    };
    let mut gpu = PageGpu::default();
    let tab = owner();
    assert!(gpu.replay(&device, &queue, &tab, 1, &triangle_page(1, 7, [0, 0, 255, 255])).is_empty());
    assert!(gpu.replay(&device, &queue, &tab, 2, &triangle_page(2, 7, [0, 255, 0, 255])).is_empty());
    assert_eq!(gpu.stats.passes, 2);
    assert_eq!(gpu.stats.skipped, 0, "{:?}", gpu.stats);
    let one = blit_bytes(&mut gpu, &device, &queue, &tab, 1, 7).expect("page 1 canvas");
    let two = blit_bytes(&mut gpu, &device, &queue, &tab, 2, 7).expect("page 2 canvas");
    assert_eq!(at(&one, 8, 9), [255, 0, 0, 255], "triangle of page 1");
    assert_eq!(at(&one, 0, 0), [0, 0, 255, 255], "clear of page 1");
    assert_eq!(at(&two, 8, 9), [255, 0, 0, 255], "triangle of page 2");
    assert_eq!(at(&two, 0, 0), [0, 255, 0, 255], "clear of page 2");
}

/// A command of page 2 that names an object of page 1 is skipped; page 1 keeps its picture.
#[test]
fn a_command_of_another_page_is_skipped() {
    let Some((device, queue)) = device() else {
        eprintln!("NOT RUN: no adapter");
        return;
    };
    let mut gpu = PageGpu::default();
    let tab = owner();
    gpu.replay(&device, &queue, &tab, 1, &triangle_page(1, 3, [0, 0, 255, 255]));
    let before = gpu.stats.skipped;
    // a pass of page 2 on page 1's canvas, and a destroy of page 1's canvas from page 2
    gpu.replay(&device, &queue, &tab, 2, &[
        json!({"k":"pass","canvas":[1,1],"clear":[255,255,255,255],"draws":[]}),
        json!({"k":"destroy","g":[1,1]}),
        json!({"k":"pass","canvas":[2,1],"clear":[255,255,255,255],"draws":[]}),
    ]);
    assert_eq!(gpu.stats.skipped, before + 3);
    let one = blit_bytes(&mut gpu, &device, &queue, &tab, 1, 3).expect("page 1 canvas");
    assert_eq!(at(&one, 0, 0), [0, 0, 255, 255]);
    assert!(blit_bytes(&mut gpu, &device, &queue, &tab, 2, 3).is_none(), "page 2 has no canvas");
}

/// After a destroy the canvas is gone and a later pass on it is skipped.
#[test]
fn a_destroyed_canvas_is_not_drawn() {
    let Some((device, queue)) = device() else {
        eprintln!("NOT RUN: no adapter");
        return;
    };
    let mut gpu = PageGpu::default();
    let tab = owner();
    gpu.replay(&device, &queue, &tab, 4, &triangle_page(4, 5, [0, 0, 0, 255]));
    gpu.replay(&device, &queue, &tab, 4, &[json!({"k":"destroy","g":[4,1]}),
        json!({"k":"pass","canvas":[4,1],"clear":[0,0,0,0],"draws":[]})]);
    assert_eq!(gpu.stats.skipped, 1);
    assert!(!gpu.has_canvas(&tab, 4, 5));
}

/// A readback of a MAP_READ buffer after a copy returns the bytes written.
#[test]
fn readback_returns_the_page_bytes() {
    let Some((device, queue)) = device() else {
        eprintln!("NOT RUN: no adapter");
        return;
    };
    let mut gpu = PageGpu::default();
    let tab = owner();
    let data = [1.0f32, 2.0, 3.0, 4.0];
    let answers = gpu.replay(&device, &queue, &tab, 9, &[
        json!({"k":"buffer","g":[9,1],"size":16,"usage":(128|4|8)}),
        json!({"k":"write","g":[9,1],"offset":0,"data":b64(&data)}),
        json!({"k":"buffer","g":[9,2],"size":16,"usage":(1|8)}),
        json!({"k":"copy","src":[9,1],"srcOffset":0,"dst":[9,2],"dstOffset":0,"size":16}),
        json!({"k":"read","g":[9,2],"size":16,"ticket":77}),
    ]);
    assert_eq!(answers, vec![json!({"ticket":77,"dataBase64":b64(&data)})]);
}

/// Two tabs (two engine sessions) both number their first page 1: each blit shows its own tab's
/// canvas, and closing one tab drops only its table.
#[test]
fn two_tabs_with_the_same_page_number_draw_apart() {
    let Some((device, queue)) = device() else {
        eprintln!("NOT RUN: no adapter");
        return;
    };
    let mut gpu = PageGpu::default();
    let (a, b) = (owner(), owner());
    gpu.replay(&device, &queue, &a, 1, &triangle_page(1, 7, [0, 0, 255, 255]));
    gpu.replay(&device, &queue, &b, 1, &triangle_page(1, 7, [0, 255, 0, 255]));
    assert_eq!(gpu.table_count(), 2);
    assert_eq!(at(&blit_bytes(&mut gpu, &device, &queue, &a, 1, 7).unwrap(), 0, 0), [0, 0, 255, 255]);
    assert_eq!(at(&blit_bytes(&mut gpu, &device, &queue, &b, 1, 7).unwrap(), 0, 0), [0, 255, 0, 255]);
    gpu.forget_owner(&a);
    assert!(!gpu.has_canvas(&a, 1, 7));
    assert!(gpu.has_canvas(&b, 1, 7));
}
