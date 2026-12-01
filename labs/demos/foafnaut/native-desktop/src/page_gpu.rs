//! A headless device replay for the bounded buffer subset of Lean's page GPU
//! wire. The window renderer and the ordinary page adapter do not use it yet.
use std::collections::HashMap;
use std::error::Error;
use std::path::Path;
use std::sync::mpsc;
use std::time::{Duration, Instant};

use base64::{Engine as _, engine::general_purpose::STANDARD};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::engine::Engine;

type Result<T> = std::result::Result<T, Box<dyn Error>>;
type Id = [u64; 2];

const MAX_BUFFER: u64 = 16 * 1024 * 1024;
const MAX_BATCH: usize = 4096;
const MAX_OBJECTS: usize = 1024;
const MAX_PAGE_BYTES: u64 = 64 * 1024 * 1024;
const MAP_TIMEOUT: Duration = Duration::from_secs(2);
const SIZE: [u32; 2] = [320, 240];

#[derive(Deserialize)]
#[serde(tag = "k", rename_all = "lowercase", rename_all_fields = "camelCase")]
enum Command {
    Buffer {
        g: Id,
        size: u64,
        usage: u32,
    },
    Clear {
        g: Id,
        size: u64,
    },
    Write {
        g: Id,
        offset: u64,
        data: String,
    },
    Copy {
        src: Id,
        src_offset: u64,
        dst: Id,
        dst_offset: u64,
        size: u64,
    },
    Read {
        g: Id,
        size: u64,
        ticket: u64,
    },
    Destroy {
        g: Id,
    },
}

struct Buffers {
    device: wgpu::Device,
    queue: wgpu::Queue,
    objects: HashMap<Id, wgpu::Buffer>,
    page: u64,
}

impl Buffers {
    async fn open(page: u64) -> Result<(Self, wgpu::Backend)> {
        let instance = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle());
        let adapter = instance
            .request_adapter(&wgpu::RequestAdapterOptions::default())
            .await?;
        let backend = adapter.get_info().backend;
        let (device, queue) = adapter
            .request_device(&wgpu::DeviceDescriptor::default())
            .await?;
        Ok((
            Self {
                device,
                queue,
                objects: HashMap::new(),
                page,
            },
            backend,
        ))
    }

    fn owns(&self, id: Id) -> Result<()> {
        if id[0] != self.page {
            return Err("GPU command id belongs to another page".into());
        }
        Ok(())
    }

    fn buffer(&self, id: Id) -> Result<&wgpu::Buffer> {
        self.owns(id)?;
        self.objects
            .get(&id)
            .ok_or_else(|| "missing page GPU buffer".into())
    }

    fn replay(&mut self, turn: &Value) -> Result<Vec<Value>> {
        let Some(commands) = turn.get("gpu") else {
            return Ok(Vec::new());
        };
        if turn["gpuPage"].as_u64() != Some(self.page)
            || turn["session"].as_u64() != Some(self.page)
        {
            return Err("GPU turn belongs to another page".into());
        }
        if commands
            .as_array()
            .is_none_or(|batch| batch.len() > MAX_BATCH)
        {
            return Err("invalid page GPU command batch".into());
        }
        let commands: Vec<Command> = serde_json::from_value(commands.clone())?;
        let memory = self.device.push_error_scope(wgpu::ErrorFilter::OutOfMemory);
        let internal = self.device.push_error_scope(wgpu::ErrorFilter::Internal);
        let validation = self.device.push_error_scope(wgpu::ErrorFilter::Validation);
        let result = self.replay_batch(commands);
        let validation = pollster::block_on(validation.pop());
        let internal = pollster::block_on(internal.pop());
        let memory = pollster::block_on(memory.pop());
        if let Some(error) = validation.or(internal).or(memory) {
            return Err(error.into());
        }
        result
    }

    fn replay_batch(&mut self, commands: Vec<Command>) -> Result<Vec<Value>> {
        let mut reads = Vec::new();
        for command in commands {
            match command {
                Command::Buffer { g, size, usage } => {
                    self.owns(g)?;
                    let allocated: u64 = self.objects.values().map(wgpu::Buffer::size).sum();
                    if size > MAX_BUFFER
                        || allocated + size > MAX_PAGE_BYTES
                        || self.objects.len() >= MAX_OBJECTS
                        || self.objects.contains_key(&g)
                    {
                        return Err("invalid page GPU buffer allocation".into());
                    }
                    let usage = wgpu::BufferUsages::from_bits(usage)
                        .ok_or("unknown buffer usage in GPU wire")?;
                    let buffer = self.device.create_buffer(&wgpu::BufferDescriptor {
                        label: None,
                        size,
                        usage,
                        mapped_at_creation: false,
                    });
                    self.objects.insert(g, buffer);
                }
                Command::Clear { g, size } => {
                    let buffer = self.buffer(g)?;
                    if size == 0 {
                        continue;
                    }
                    let mut encoder = self.device.create_command_encoder(&Default::default());
                    encoder.clear_buffer(buffer, 0, Some(size));
                    self.queue.submit([encoder.finish()]);
                }
                Command::Write { g, offset, data } => {
                    if data.len() > (MAX_BUFFER as usize).div_ceil(3) * 4 {
                        return Err("page GPU write exceeds the wire bound".into());
                    }
                    self.queue
                        .write_buffer(self.buffer(g)?, offset, &STANDARD.decode(data)?);
                }
                Command::Copy {
                    src,
                    src_offset,
                    dst,
                    dst_offset,
                    size,
                } => {
                    let mut encoder = self.device.create_command_encoder(&Default::default());
                    encoder.copy_buffer_to_buffer(
                        self.buffer(src)?,
                        src_offset,
                        self.buffer(dst)?,
                        dst_offset,
                        size,
                    );
                    self.queue.submit([encoder.finish()]);
                }
                Command::Read { g, size, ticket } => {
                    self.owns(g)?;
                    reads.push((g, size, ticket));
                }
                Command::Destroy { g } => {
                    self.owns(g)?;
                    self.objects
                        .remove(&g)
                        .ok_or("missing page GPU buffer")?
                        .destroy();
                }
            }
        }
        let deadline = Instant::now() + MAP_TIMEOUT;
        Ok(reads
            .into_iter()
            .map(|(g, size, ticket)| match self.read(g, size, deadline) {
                Ok(bytes) => json!({"ticket":ticket,"dataBase64":STANDARD.encode(bytes)}),
                Err(_) => json!({"ticket":ticket,"error":true}),
            })
            .collect())
    }

    fn read(&self, id: Id, size: u64, deadline: Instant) -> Result<Vec<u8>> {
        let timeout = deadline.saturating_duration_since(Instant::now());
        if timeout.is_zero() {
            return Err("page GPU readback timed out".into());
        }
        let buffer = self.buffer(id)?;
        if size == 0 || size > MAX_BUFFER || size > buffer.size() {
            return Err("invalid page GPU map span".into());
        }
        let range = buffer.slice(..size);
        let (tx, rx) = mpsc::channel();
        range.map_async(wgpu::MapMode::Read, move |result| {
            let _ = tx.send(result);
        });
        let result = self.device.poll(wgpu::PollType::Wait {
            submission_index: None,
            timeout: Some(timeout),
        });
        if let Err(error) = result {
            buffer.unmap();
            return Err(error.into());
        }
        rx.try_recv()??;
        let bytes = range.get_mapped_range().to_vec();
        buffer.unmap();
        Ok(bytes)
    }
}

const SOFTWARE: &str = r#"<!doctype html><canvas></canvas><script>
const gl = document.querySelector('canvas').getContext('webgl');
const tex = gl.createTexture();
gl.bindTexture(gl.TEXTURE_2D, tex);
gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, 2, 1, 0, gl.RGBA, gl.UNSIGNED_BYTE,
              new Uint8Array([1, 2, 3, 4, 255, 0, 128, 64]));
const frame = gl.createFramebuffer();
gl.bindFramebuffer(gl.FRAMEBUFFER, frame);
gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, tex, 0);
const pixels = new Uint8Array(8);
gl.readPixels(0, 0, 2, 1, gl.RGBA, gl.UNSIGNED_BYTE, pixels);
console.log('webgl:' + gl.checkFramebufferStatus(gl.FRAMEBUFFER) + ':' +
            gl.getError() + ':' + Array.from(pixels).join(','));
</script>"#;

const READBACK: &str = r#"<!doctype html><script>
(async () => {
  const adapter = await navigator.gpu.requestAdapter();
  const device = await adapter.requestDevice();
  const size = 16;
  const from = device.createBuffer({size, usage: GPUBufferUsage.COPY_SRC | GPUBufferUsage.COPY_DST});
  const to = device.createBuffer({size, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ});
  device.queue.writeBuffer(from, 4, new Uint8Array([0, 255, 128, 42, 13, 37, 0, 249]));
  const commands = device.createCommandEncoder();
  commands.copyBufferToBuffer(from, 0, to, 0, size);
  device.queue.submit([commands.finish()]);
  await to.mapAsync(GPUMapMode.READ);
  console.log('webgpu:' + Array.from(new Uint8Array(to.getMappedRange())).join(','));
  to.unmap();
  from.destroy();
  to.destroy();
})().catch(error => console.log('webgpu error:' + error));
</script>"#;

fn start(page: &mut crate::engine::Session<'_>, html: &str, replay: bool) -> Result<Value> {
    page.call(
        html,
        &json!({
            "op":"scriptSession", "action":"start", "url":"file:///page-gpu-probe.html",
            "engine":"bubblepop", "resources":[], "gpuReplay":replay
        }),
        SIZE,
    )
}

pub(crate) fn check_webgl(library: &Path) -> Result<()> {
    let engine = Engine::open(library)?;
    let mut software = engine.session()?;
    let result = start(&mut software, SOFTWARE, false)?;
    crate::check_turn(&result)?;
    let webgl = "webgl:36053:0:1,2,3,4,255,0,128,64";
    let only_canvas = result.get("gpu").is_none_or(|commands| {
        commands
            .as_array()
            .is_some_and(|batch| batch.iter().all(|c| c["k"] == "canvas"))
    });
    if result["logs"] != json!([webgl]) || !only_canvas {
        return Err(
            format!("WebGL software probe did not return its framebuffer bytes: {result}").into(),
        );
    }
    println!("{}", json!({"webglSoftware":webgl,"gpuReadback":false}));
    Ok(())
}

fn check_scope(gpu: &mut Buffers) -> Result<()> {
    let page = gpu.page;
    let other = page.checked_add(1).ok_or("GPU page id cannot advance")?;
    let foreign = json!({"k":"buffer","g":[other,1],"size":4,"usage":8});
    let own = json!({"k":"buffer","g":[page,1],"size":4,"usage":8});
    let canvas = json!({"k":"canvas","g":[page,1],"w":1,"h":1,"node":0,"usage":20});
    for (session, cmd) in [(page, foreign), (other, own), (page, canvas)] {
        let turn = json!({"session":session,"gpuPage":page,"gpu":[cmd]});
        if gpu.replay(&turn).is_ok() || !gpu.objects.is_empty() {
            return Err("page GPU probe accepted a foreign or unsupported effect".into());
        }
    }
    Ok(())
}

pub(crate) fn check(library: &Path) -> Result<()> {
    let engine = Engine::open(library)?;
    let mut page = engine.session()?;
    let mut turn = start(&mut page, READBACK, true)?;
    let session = turn["session"].as_u64().ok_or("GPU probe has no page id")?;
    let (mut gpu, backend) = pollster::block_on(Buffers::open(session))?;
    check_scope(&mut gpu)?;
    let mut received = false;
    let webgpu = "webgpu:0,0,0,0,0,255,128,42,13,37,0,249,0,0,0,0";
    for _ in 0..8 {
        crate::check_turn(&turn)?;
        let reads = gpu.replay(&turn)?;
        received |= reads.iter().any(|a| a["dataBase64"].is_string());
        if turn["logs"] == json!([webgpu]) && received && gpu.objects.is_empty() {
            println!(
                "{}",
                json!({"webgpuBuffer":webgpu,"backend":format!("{backend:?}"),"gpuObjectsReleased":true,"rejectedForeignEffects":true})
            );
            return Ok(());
        }
        if turn["logs"].as_array().is_some_and(|logs| !logs.is_empty()) {
            return Err(format!("unexpected page GPU response: {turn}").into());
        }
        let request = if reads.is_empty() {
            json!({"op":"scriptSession","action":"turn","session":session})
        } else {
            json!({"op":"scriptSession","action":"gpuRead","session":session,"results":reads})
        };
        turn = page.call("", &request, SIZE)?;
    }
    Err("page GPU probe did not complete".into())
}
