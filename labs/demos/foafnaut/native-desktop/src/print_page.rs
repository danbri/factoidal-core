use crate::document::Document;
use crate::engine::{Engine, Library, Session};
use crate::{Viewport, prepare_fonts};
use serde::Deserialize;
use serde_json::{Value, json};
use std::ffi::{CString, c_char, c_void};
use std::path::Path;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type ReadPaper = unsafe extern "C" fn(*mut f64);
type Print =
    unsafe extern "C" fn(*const u8, u32, u32, u32, f64, f64, *const c_char, *const c_char) -> i32;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Raster {
    width: u32,
    height: u32,
    point_width: f64,
    point_height: f64,
    text_scale_percent: u64,
}

#[derive(Deserialize)]
struct Layout {
    pages: Vec<[u32; 2]>,
}

pub(crate) fn print(
    library: &Library,
    page: &mut Session<'_>,
    document: &Document,
    commands: &Value,
    title: &str,
    pdf: Option<&Path>,
) -> Result<i32> {
    let read_paper = library.symbol(c"ng_print_paper")?;
    let print = library.symbol(c"ng_print")?;
    let mut paper = [0.0_f64; 6];
    // SAFETY: the main-thread OS bridge writes six doubles to this live array.
    unsafe {
        std::mem::transmute::<*mut c_void, ReadPaper>(read_paper.as_ptr())(paper.as_mut_ptr());
    }
    let raster: Raster = serde_json::from_value(page.call(
        "",
        &json!({"op":"nativePrintPaper","paper":paper}),
        [1, 1],
    )?)?;
    let viewport = Viewport {
        size: [raster.width, raster.height],
        backing_scale: 1,
        text_scale: Some(raster.text_scale_percent),
    };
    prepare_fonts(page, document, commands, viewport, None)?;
    let mut request = document.layout_options().unwrap_or_else(|| json!({}));
    request["url"] = json!(document.url);
    request["commands"] = commands.clone();
    request["op"] = json!("printLayout");
    request["media"] = json!("print");
    request["nativePrint"] = json!(true);
    viewport.apply_scale(&mut request);
    let layout: Layout =
        serde_json::from_value(page.call(&document.html, &request, viewport.size)?)?;
    let count = u32::try_from(layout.pages.len())?;
    let capacity = (raster.width as usize)
        .checked_mul(raster.height as usize)
        .and_then(|area| area.checked_mul(4))
        .and_then(|bytes| bytes.checked_mul(count as usize))
        .ok_or("invalid native print buffer size")?;
    let mut images = Vec::new();
    images.try_reserve_exact(capacity)?;
    request["op"] = json!("render");
    request["checks"] = json!(false);
    request["cpu"] = json!(true);
    for slice in layout.pages {
        request["printPage"] = json!(slice);
        page.append_render_pixels(&document.html, &request, viewport.size, &mut images)?;
    }
    if images.len() != capacity || count == 0 {
        return Err("incomplete native print job".into());
    }
    let title = CString::new(title.replace('\0', ""))?;
    let path = CString::new(match pdf {
        Some(path) => path.to_str().ok_or("PDF destination must be UTF-8")?,
        None => "",
    })?;
    // SAFETY: the checked buffer contains exactly count consecutive RGBA images.
    // AppKit copies them before returning and both strings remain live.
    let sent = unsafe {
        std::mem::transmute::<*mut c_void, Print>(print.as_ptr())(
            images.as_ptr(),
            count,
            raster.width,
            raster.height,
            raster.point_width,
            raster.point_height,
            title.as_ptr(),
            path.as_ptr(),
        )
    };
    if sent < 0 {
        return Err("the system print operation failed".into());
    }
    Ok(sent)
}

pub(crate) fn check_pdf(engine: &Path, bridge: &Path, html: &Path, pdf: &Path) -> Result<()> {
    let engine = Engine::open(engine)?;
    let mut page = engine.session()?;
    let document = Document::open(&engine, html)?;
    let library = Library::open(bridge)?;
    let symbol = library.symbol(c"ng_app_start")?;
    // SAFETY: the process starts AppKit on its main thread before calling the print bridge.
    unsafe { std::mem::transmute::<*mut c_void, unsafe extern "C" fn()>(symbol.as_ptr())() };
    let count = print(
        &library,
        &mut page,
        &document,
        &json!([]),
        &document.url,
        Some(pdf),
    )?;
    if count == 0 {
        return Err("the system did not write the PDF".into());
    }
    println!("{}", json!({"printedPages":count}));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged renderer with Lean print pagination"]
    fn installed_print_readback_moves_distinct_lean_page_rasters() -> Result<()> {
        let engine = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing packaged renderer")?;
        let engine = Engine::open(Path::new(&engine))?;
        let mut page = engine.session()?;
        let html = "<!doctype html><style>body{margin:0}p{height:30px}p+p{break-before:page}</style>\
                    <p style='background:red'>first</p><p style='background:blue'>second</p>";
        let size = [128, 96];
        let mut request = json!({"op":"printLayout","media":"print","textScalePercent":150});
        let layout: Layout = serde_json::from_value(page.call(html, &request, size)?)?;
        assert_eq!(layout.pages.len(), 2);
        request["op"] = json!("render");
        request["checks"] = json!(false);
        request["cpu"] = json!(true);
        let mut pixels = Vec::new();
        for slice in layout.pages {
            request["printPage"] = json!(slice);
            page.append_render_pixels(html, &request, size, &mut pixels)?;
        }
        let page_bytes = (size[0] * size[1] * 4) as usize;
        assert_eq!(pixels.len(), 2 * page_bytes);
        assert_ne!(pixels[..page_bytes], pixels[page_bytes..]);
        Ok(())
    }
}
