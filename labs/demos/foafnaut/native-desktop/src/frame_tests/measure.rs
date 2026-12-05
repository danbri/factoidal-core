//! Opt-in transport measurements. Run this ignored test alone on an idle host.
//! Times are observations, with no timing threshold or device-rate claim.
use super::*;

#[test]
#[ignore = "measurement only: matching FOAFNAUT_TEST_ENGINE, idle host, --exact --nocapture --test-threads=1"]
fn measure_binary_browser_layout_transport() -> Result<(), Box<dyn Error>> {
    const HTML: &str = include_str!("../../../../../../tools/ios/fixtures/long-text.html");
    let engine = Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
    let document = Document::embedded(HTML, "https://example.test/long-text");
    let phases = [
        ("initial", [800, 600], false),
        ("repeat", [800, 600], false),
        ("chrome-only", [800, 600], true),
        ("repeat-chrome", [800, 600], true),
        ("new-layout", [640, 600], true),
        ("repeat-new-layout", [640, 600], true),
    ];
    let mut rows = Vec::new();
    for trial in 0..3 {
        // Alternate the ordering to avoid giving one transport every warmed run.
        let modes = if trial % 2 == 0 {
            [false, true]
        } else {
            [true, false]
        };
        for layout_sections in modes {
            let mut page = engine.session()?;
            let browser = navigation::Browser::open(&mut page, &document.url, Some(1))?;
            let mut token = 0;
            for (phase, size, loading) in phases {
                let viewport = Viewport::unscaled(size);
                let mut shell = browser.shell().unwrap();
                shell["loading"] = json!(loading);
                // Font installation and browser request construction are outside
                // the timed call. Document preparation and FFI marshalling remain
                // in callMs; decodeMs is packet parsing plus normal scene decoding.
                let mut request = frame_request(
                    &mut page,
                    &document,
                    &json!([]),
                    viewport,
                    Some(shell),
                    None,
                    FrameDetails {
                        link_frame: Some(token),
                        ..FrameDetails::default()
                    },
                )?;
                request["layoutSections"] = json!(layout_sections);
                page.call("", &json!({"op":"frameWork","reset":true}), [1, 1])?;
                let call_start = Instant::now();
                let (next_token, mut row) =
                    document.with_frame(&mut page, &request, size, |packet| {
                        let call_ms = call_start.elapsed().as_secs_f64() * 1000.0;
                        let decode_start = Instant::now();
                        let (header, sections) = frame_packet::decode_packet(packet)?;
                        let scene = frame_packet::scene_from_frame(&header, &sections)?;
                        let decode_ms = decode_start.elapsed().as_secs_f64() * 1000.0;
                        let header_bytes = u32::from_le_bytes(packet[4..8].try_into()?);
                        let section_bytes: usize =
                            sections.iter().map(|section| section.len()).sum();
                        let native_token = header["nativeLinkFrame"]
                            .as_u64()
                            .ok_or("measurement has no native token")?;
                        let web = &header["webRender"];
                        if layout_sections {
                            assert_eq!(web["layoutSections"], true);
                            for name in ["boxes", "glyphRuns", "links"] {
                                assert!(
                                    web.get(name).is_none(),
                                    "measurement still serialised {name}"
                                );
                            }
                        } else {
                            assert!(
                                web["boxes"].is_array()
                                    && web["glyphRuns"].is_array()
                                    && web["links"].is_array()
                            );
                        }
                        Ok((
                            native_token,
                            json!({
                                "trial":trial, "phase":phase, "layoutSections":layout_sections,
                                "headerBytesPadded":header_bytes, "sectionBytes":section_bytes,
                                "packetBytes":packet.len(), "sectionCount":sections.len(),
                                "sceneWords":scene.data.len(), "tileWords":scene.tiles.len(),
                                "callMs":call_ms, "decodeMs":decode_ms,
                            }),
                        ))
                    })?;
                token = next_token;
                row["work"] = page.call("", &json!({"op":"frameWork"}), [1, 1])?;
                rows.push(row);
            }
        }
    }
    // Structural checks are independent of machine speed: the opted-in path
    // actually removed the large layout JSON and retained identical-frame reuse.
    for trial in 0..3 {
        for (phase, _, _) in phases {
            let find = |mode| {
                rows.iter()
                    .find(|row| {
                        row["trial"] == trial
                            && row["phase"] == phase
                            && row["layoutSections"] == mode
                    })
                    .unwrap()
            };
            let decimal = find(false);
            let binary = find(true);
            assert!(
                binary["headerBytesPadded"].as_u64() < decimal["headerBytesPadded"].as_u64(),
                "{phase}: no header reduction"
            );
            assert_eq!(binary["sceneWords"], decimal["sceneWords"]);
            assert_eq!(binary["tileWords"], decimal["tileWords"]);
            if phase.starts_with("repeat") {
                assert!(
                    binary["work"]["framesKept"]
                        .as_u64()
                        .is_some_and(|count| count > 0),
                    "{phase}: whole answer was not reused"
                );
                assert_eq!(binary["work"]["layouts"], 0);
            }
        }
    }
    for row in rows {
        println!("layout-transport {row}");
    }
    Ok(())
}
