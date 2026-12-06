//! Exact document inputs shared by native JSON and binary transports.
//!
//! The adapter owns decoded source and loaded resources. This borrowed view
//! copies their existing wire fields; Lean still owns parsing, layout, runtime
//! admission and the meaning of the retained startup render receipt. There is
//! no file, network, image/font installation or platform viewport type here.

use std::borrow::Cow;

use serde_json::{Map, Value, json};

use crate::{Result, query::EngineQuery};

/// A view of one document's already prepared inputs. Creating the view neither
/// clones its resources nor retains a session. Hosts keep resource limits and
/// capabilities in the owning loader, and pass the same view to both frame ABIs.
#[derive(Clone, Copy, Debug, Default)]
pub struct DocumentInputs<'a> {
    pub source: &'a str,
    pub url: &'a str,
    pub syntax: Option<&'a str>,
    pub remote: bool,
    pub stylesheets: &'a [Value],
    pub stylesheet_failures: &'a [Value],
    pub imported_stylesheets: &'a [Value],
    pub held_images: &'a [Value],
    pub web_fonts: &'a [Value],
    /// Image discovery width, height and backing scale; not the current frame
    /// viewport or the text scale used by a later layout request.
    pub image_viewport: Option<[u32; 3]>,
    /// Opaque `ScriptPlan.render` from this document's committed startup. `Some`
    /// of an empty map still denotes a retained startup receipt.
    pub runtime_render: Option<&'a Map<String, Value>>,
}

impl DocumentInputs<'_> {
    /// Layout inputs carried inside session starts, resizes and presentation
    /// turns. A local document without a startup receipt has no layout object.
    pub fn layout_options(&self) -> Option<Value> {
        if !self.remote && self.runtime_render.is_none() {
            return None;
        }
        let mut options = if self.remote {
            let mut fields = json!({
                "url":self.url, "resources":self.stylesheets,
                "heldImages":self.held_images,
                "resourceFailures":self.stylesheet_failures, "liberal":true
            });
            self.add_imported_stylesheets(&mut fields);
            self.add_web_fonts(&mut fields);
            self.add_image_viewport(&mut fields);
            fields
        } else {
            json!({})
        };
        self.add_runtime_render(&mut options);
        Some(options)
    }

    /// Resource and syntax fields are identical on the JSON and binary ABIs.
    /// The returned borrow refers only to `request`, never to this view. Raw
    /// inspection and default-input admission keep seeing the original author
    /// source; outer session requests receive resources through their layout.
    /// Browser requests are JSON objects, as required by the existing callers;
    /// this transport does not add a separate request-schema validator.
    pub fn prepared_request<'request>(&self, request: &'request Value) -> Cow<'request, Value> {
        self.prepare(Cow::Borrowed(request))
    }

    /// Apply the same fields to a request the caller already owns, without
    /// cloning the values it carries, such as its command array.
    pub fn prepare_owned_request(&self, request: Value) -> Value {
        self.prepare(Cow::Owned(request)).into_owned()
    }

    fn prepare<'request>(&self, mut request: Cow<'request, Value>) -> Cow<'request, Value> {
        if let Some(syntax) = self.syntax {
            request.to_mut()["syntax"] = json!(syntax);
        }
        if self.remote && request["op"] != "scriptSession" {
            let fields = request.to_mut();
            fields["liberal"] = json!(true);
            fields["resources"] = json!(self.stylesheets);
            if !self.stylesheet_failures.is_empty() {
                fields["resourceFailures"] = json!(self.stylesheet_failures);
            }
            if !self.held_images.is_empty() {
                fields["heldImages"] = json!(self.held_images);
            }
            self.add_imported_stylesheets(fields);
            self.add_web_fonts(fields);
            self.add_image_viewport(fields);
        }
        if self.runtime_render.is_some()
            && !matches!(
                request["op"].as_str(),
                Some("inspect" | "defaultInputSessionPlan" | "scriptSession")
            )
        {
            self.add_runtime_render(request.to_mut());
        }
        request
    }

    /// JSON transport through either a statically or dynamically linked engine.
    /// Binary adapters use `source` and `prepared_request` with their frame ABI.
    pub fn request<Q: EngineQuery + ?Sized>(
        &self,
        page: &mut Q,
        request: &Value,
        size: [u32; 2],
    ) -> Result<Value> {
        page.call(self.source, &self.prepared_request(request), size)
    }

    fn add_runtime_render(&self, request: &mut Value) {
        if let Some(render) = self.runtime_render {
            request
                .as_object_mut()
                .expect("document request fields")
                .extend(render.clone());
        }
    }

    fn add_image_viewport(&self, request: &mut Value) {
        if let Some(viewport) = self.image_viewport {
            request["imageViewport"] = json!(viewport);
        }
    }

    fn add_imported_stylesheets(&self, request: &mut Value) {
        if !self.imported_stylesheets.is_empty() {
            request["imported"] = json!(self.imported_stylesheets);
        }
    }

    fn add_web_fonts(&self, request: &mut Value) {
        if !self.web_fonts.is_empty() {
            request["webFonts"] = json!(self.web_fonts);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn local_inputs_borrow_the_request_and_only_explicit_syntax_copies_it() {
        let request = json!({"op":"render","url":"file:///selected.svg","checks":false});
        let mut inputs = DocumentInputs {
            source: "<svg/>",
            url: "file:///selected.svg",
            ..DocumentInputs::default()
        };
        assert!(matches!(
            inputs.prepared_request(&request),
            Cow::Borrowed(_)
        ));
        assert_eq!(inputs.layout_options(), None);
        inputs.syntax = Some("xml");
        let prepared = inputs.prepared_request(&request);
        assert!(matches!(prepared, Cow::Owned(_)));
        assert_eq!(prepared["syntax"], "xml");
        assert!(request.get("syntax").is_none());
        assert_eq!(inputs.layout_options(), None);
    }

    #[test]
    fn owned_preparation_reuses_command_storage_and_matches_the_borrowed_wire() {
        let styles = [json!({"nodeId":3,"url":"https://example.test/style.css","source":"p{}"})];
        let imports = [json!({"url":"https://example.test/import.css","source":"p{margin:0}"})];
        let render = Map::from_iter([
            ("scripting".to_owned(), json!(false)),
            ("scriptNotice".to_owned(), json!("Runtime unavailable")),
        ]);
        let inputs = DocumentInputs {
            syntax: Some("html"),
            remote: true,
            stylesheets: &styles,
            imported_stylesheets: &imports,
            image_viewport: Some([800, 600, 1]),
            runtime_render: Some(&render),
            ..DocumentInputs::default()
        };
        for op in [
            "render",
            "inspect",
            "defaultInputSessionPlan",
            "scriptSession",
        ] {
            let request = json!({
                "op":op, "syntax":"old", "scripting":true, "resources":["caller resource"],
                "zoomUnit":200, "textScalePercent":125,
                "commands":[{"op":"text","node":3,"text":"retained"}]
            });
            let commands = request["commands"].as_array().unwrap().as_ptr();
            let borrowed_wire = inputs.prepared_request(&request).into_owned();
            let prepared = inputs.prepare_owned_request(request);
            assert_eq!(
                prepared["commands"].as_array().unwrap().as_ptr(),
                commands,
                "{op}"
            );
            assert_eq!(prepared, borrowed_wire, "{op}");
            assert_eq!(prepared["syntax"], "html", "{op}");
            assert_eq!(prepared["zoomUnit"], 200, "{op}");
            assert_eq!(prepared["textScalePercent"], 125, "{op}");
            assert_eq!(prepared["scripting"], op != "render", "{op}");
            assert_eq!(
                prepared.get("scriptNotice").is_some(),
                op == "render",
                "{op}"
            );
            if op == "scriptSession" {
                assert_eq!(prepared["resources"], json!(["caller resource"]));
                assert!(prepared.get("imported").is_none());
                assert!(prepared.get("imageViewport").is_none());
            } else {
                assert_eq!(prepared["resources"], json!(styles), "{op}");
                assert_eq!(prepared["imported"], json!(imports), "{op}");
                assert_eq!(prepared["imageViewport"], json!([800, 600, 1]), "{op}");
            }
        }
    }

    #[test]
    fn resources_share_exact_fields_without_replacing_route_or_frame_inputs() {
        let styles =
            [json!({"nodeId":4,"url":"https://example.test/style.css","source":"p{color:blue}"})];
        let failures = [json!({"url":"https://example.test/missing.css","error":"refused"})];
        let imports = [json!({"url":"https://example.test/import.css","source":"p{margin:0}"})];
        let images = [json!({"url":"https://example.test/image.png","key":"image-1"})];
        let fonts = [json!({"url":"https://example.test/font.ttf","sha256":"font-digest"})];
        let inputs = DocumentInputs {
            source: "<p>Resources</p>",
            url: "https://example.test/document",
            syntax: Some("html"),
            remote: true,
            stylesheets: &styles,
            stylesheet_failures: &failures,
            imported_stylesheets: &imports,
            held_images: &images,
            web_fonts: &fonts,
            image_viewport: Some([800, 600, 2]),
            runtime_render: None,
        };
        let request = json!({
            "op":"render", "url":"https://example.test/caller",
            "nativeLinkFrame":7, "nativeScroll":true, "shell":{"scroll":120},
            "commands":[], "checks":false, "layoutSections":true
        });
        let prepared = inputs.prepared_request(&request);
        assert_eq!(
            *prepared,
            json!({
                "op":"render", "url":"https://example.test/caller",
                "nativeLinkFrame":7, "nativeScroll":true, "shell":{"scroll":120},
                "commands":[], "checks":false, "layoutSections":true,
                "syntax":"html", "liberal":true, "resources":styles,
                "resourceFailures":failures, "heldImages":images, "imported":imports,
                "webFonts":fonts, "imageViewport":[800,600,2]
            })
        );
        assert_eq!(
            inputs.layout_options(),
            Some(json!({
                "url":"https://example.test/document", "liberal":true,
                "resources":styles, "resourceFailures":failures, "heldImages":images,
                "imported":imports, "webFonts":fonts, "imageViewport":[800,600,2]
            }))
        );
        assert!(request.get("resources").is_none());
    }

    #[test]
    fn empty_optional_resources_preserve_existing_caller_fields() {
        let inputs = DocumentInputs {
            remote: true,
            url: "https://example.test/empty",
            ..DocumentInputs::default()
        };
        let request = json!({
            "op":"nodeAt", "x":3, "y":5, "liberal":false,
            "resources":["caller"], "resourceFailures":["caller-failure"],
            "heldImages":["caller-image"], "imported":["caller-import"],
            "webFonts":["caller-font"], "imageViewport":[320,240,1]
        });
        let prepared = inputs.prepared_request(&request);
        assert_eq!(prepared["resources"], json!([]));
        assert_eq!(prepared["liberal"], true);
        assert!(prepared.get("url").is_none());
        for field in [
            "op",
            "x",
            "y",
            "resourceFailures",
            "heldImages",
            "imported",
            "webFonts",
            "imageViewport",
        ] {
            assert_eq!(prepared[field], request[field], "{field}");
        }
        assert_eq!(
            inputs.layout_options(),
            Some(json!({
                "url":"https://example.test/empty", "resources":[],
                "resourceFailures":[], "heldImages":[], "liberal":true
            }))
        );
    }

    #[test]
    fn skipped_script_receipt_reaches_presentation_but_not_source_admission() {
        let render = json!({
            "scripting":false, "scriptDisposition":"skipped",
            "scriptNotice":"Runtime unavailable"
        })
        .as_object()
        .unwrap()
        .clone();
        let styles = [json!({"nodeId":2,"source":"p{color:blue}"})];
        let inputs = DocumentInputs {
            source: "<script>author()</script><input onfocus='author()'>",
            remote: true,
            stylesheets: &styles,
            runtime_render: Some(&render),
            ..DocumentInputs::default()
        };
        for op in [
            "render",
            "nodeAt",
            "selectedText",
            "bundledFonts",
            "documentRuntimePlan",
        ] {
            let request = json!({"op":op,"scripting":true,"scriptNotice":"old"});
            let prepared = inputs.prepared_request(&request);
            assert_eq!(prepared["scripting"], false, "{op}");
            assert_eq!(prepared["scriptDisposition"], "skipped", "{op}");
            assert_eq!(prepared["scriptNotice"], "Runtime unavailable", "{op}");
            assert_eq!(prepared["resources"], json!(styles), "{op}");
            assert_eq!(request["scripting"], true);
        }
        let event = crate::input::Event {
            kind: 2,
            ..crate::input::Event::default()
        };
        for op in ["inspect", "defaultInputSessionPlan"] {
            let request = json!({"op":op,"event":event,"presentedLink":false});
            let prepared = inputs.prepared_request(&request);
            for field in ["scripting", "scriptDisposition", "scriptNotice"] {
                assert!(prepared.get(field).is_none(), "{op}: {field}");
            }
            assert_eq!(prepared["resources"], json!(styles));
        }
        assert_eq!(
            inputs.source,
            "<script>author()</script><input onfocus='author()'>"
        );
        assert_eq!(
            inputs.layout_options().unwrap()["scriptNotice"],
            "Runtime unavailable"
        );
        let raw = DocumentInputs::default();
        let caller = json!({"op":"render","scripting":false});
        assert_eq!(*raw.prepared_request(&caller), caller);
        assert!(
            raw.prepared_request(&caller)
                .get("scriptDisposition")
                .is_none()
        );
    }

    #[test]
    fn session_outer_fields_are_distinct_from_its_layout() {
        let render = json!({"scripting":false,"scriptDisposition":"skipped"})
            .as_object()
            .unwrap()
            .clone();
        let images = [json!({"key":"held-image"})];
        let inputs = DocumentInputs {
            source: "<svg/>",
            url: "https://example.test/document.svg",
            syntax: Some("xml"),
            remote: true,
            held_images: &images,
            runtime_render: Some(&render),
            ..DocumentInputs::default()
        };
        let request = json!({
            "op":"scriptSession", "action":"presentation", "session":5,
            "ms":0, "layout":inputs.layout_options()
        });
        let prepared = inputs.prepared_request(&request);
        assert_eq!(prepared["syntax"], "xml");
        assert_eq!(prepared["layout"], request["layout"]);
        for field in [
            "liberal",
            "resources",
            "heldImages",
            "scripting",
            "scriptDisposition",
        ] {
            assert!(prepared.get(field).is_none(), "{field}");
        }
        assert_eq!(prepared["layout"]["heldImages"], json!(images));
        assert_eq!(prepared["layout"]["scriptDisposition"], "skipped");
    }

    #[test]
    fn an_empty_retained_startup_receipt_is_not_an_absent_receipt() {
        let render = Map::new();
        let request = json!({"op":"render"});
        let inputs = DocumentInputs {
            runtime_render: Some(&render),
            ..DocumentInputs::default()
        };
        assert!(matches!(inputs.prepared_request(&request), Cow::Owned(_)));
        assert_eq!(*inputs.prepared_request(&request), request);
        assert_eq!(inputs.layout_options(), Some(json!({})));
        let session = json!({"op":"scriptSession","action":"info"});
        assert!(matches!(
            inputs.prepared_request(&session),
            Cow::Borrowed(_)
        ));
    }

    #[test]
    fn portable_query_forwards_source_viewport_answer_and_errors() -> Result<()> {
        struct Query {
            calls: Vec<(String, Value, [u32; 2])>,
            fail: bool,
        }
        impl EngineQuery for Query {
            fn call(&mut self, source: &str, request: &Value, size: [u32; 2]) -> Result<Value> {
                self.calls.push((source.to_owned(), request.clone(), size));
                if self.fail {
                    Err("engine refusal".into())
                } else {
                    Ok(json!({"startSession":false,"diagnostics":[]}))
                }
            }
        }
        let inputs = DocumentInputs {
            source: "<script>author()</script><input>",
            syntax: Some("html"),
            ..DocumentInputs::default()
        };
        let event = crate::input::Event {
            kind: 2,
            ..crate::input::Event::default()
        };
        let request = json!({"op":"defaultInputSessionPlan","event":event,"presentedLink":false});
        let size = [960, 720];
        let mut query = Query {
            calls: Vec::new(),
            fail: false,
        };
        assert_eq!(
            inputs.request(&mut query, &request, size)?,
            json!({"startSession":false,"diagnostics":[]})
        );
        assert_eq!(
            query.calls,
            vec![(
                inputs.source.to_owned(),
                json!({"op":"defaultInputSessionPlan","syntax":"html","presentedLink":false,
                    "event":{"kind":2,"a":0,"b":0,"time":0,"flags":0}}),
                size
            )]
        );
        query.fail = true;
        assert_eq!(
            inputs
                .request(&mut query, &request, size)
                .unwrap_err()
                .to_string(),
            "engine refusal"
        );
        assert_eq!(query.calls.len(), 2);
        Ok(())
    }
}
