use crate::document::Document;
use crate::engine::{Engine, Session};
use serde_json::{Value, json};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Default)]
pub struct Console<'a> {
    state: Value,
    pub view: Option<View<'a>>,
    pub inspected: bool,
}

pub struct View<'a> {
    pub page: Session<'a>,
    pub document: Document,
    pub scroll: u64,
}

#[derive(Clone, Copy)]
pub struct Context<'a> {
    pub url: &'a str,
    pub title: &'a str,
}

impl<'a> Console<'a> {
    pub fn record(
        &mut self,
        engine: &'a Engine,
        page: &mut Session<'_>,
        context: Context<'_>,
        entries: &Value,
    ) -> Result<bool> {
        if !["logs", "errors", "diagnostics"]
            .iter()
            .any(|key| entries[key].as_array().is_some_and(|list| !list.is_empty()))
        {
            return Ok(false);
        }
        self.update(
            engine,
            page,
            context,
            json!({
                "action":"record","logs":entries["logs"],"errors":entries["errors"],
                "diagnostics":entries["diagnostics"]
            }),
        )?;
        Ok(self.view.is_some())
    }

    pub fn show(
        &mut self,
        engine: &'a Engine,
        page: &mut Session<'_>,
        context: Context<'_>,
        action: &str,
    ) -> Result<()> {
        self.update(engine, page, context, json!({"action":action}))
    }

    pub fn record_download(
        &mut self,
        engine: &'a Engine,
        page: &mut Session<'_>,
        context: Context<'_>,
        name: &str,
        url: &str,
        failure: Option<&str>,
    ) -> Result<()> {
        self.update(
            engine,
            page,
            context,
            json!({"action":"download","name":name,"downloadURL":url,"failure":failure}),
        )
    }

    fn update(
        &mut self,
        engine: &'a Engine,
        page: &mut Session<'_>,
        context: Context<'_>,
        mut request: Value,
    ) -> Result<()> {
        request["op"] = json!("consolePage");
        request["state"] = std::mem::take(&mut self.state);
        request["url"] = json!(context.url);
        request["title"] = json!(context.title);
        let mut reply = page.call("", &request, [1, 1])?;
        let open = reply["state"]["open"]
            .as_bool()
            .ok_or("invalid console state")?;
        if !reply["state"]["entries"].is_array() {
            return Err("invalid console entries".into());
        }
        if open {
            let source = reply["source"].as_str().ok_or("missing console document")?;
            if let Some(view) = &mut self.view {
                view.document.html = source.to_owned().into();
            } else {
                let mut document = Document::embedded("", "foafnaut://console");
                document.html = source.to_owned().into();
                self.view = Some(View {
                    page: engine.session()?,
                    document,
                    scroll: 0,
                });
            }
        } else {
            self.view = None;
        }
        self.state = reply["state"].take();
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the branch's matching libweb-render"]
    fn console_deduplicates_system_diagnostics_and_retains_per_tab_page_logs() -> Result<()> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let mut other_page = engine.session()?;
        let mut console = Console::default();
        let mut other = Console::default();
        let context = Context {
            url: "https://example.test/one",
            title: "First tab",
        };
        let other_context = Context {
            url: "https://example.test/two",
            title: "Second tab",
        };
        let entries = json!({
            "logs":["repeated page log"], "errors":["repeated page error"],
            "diagnostics":[
                {"message":"unsupported paint", "feature":"paint"},
                {"message":"unsupported paint", "feature":"paint"}
            ]
        });
        for _ in 0..2 {
            assert!(!console.record(&engine, &mut page, context, &entries)?);
        }
        let recorded = console.state["entries"]
            .as_array()
            .ok_or("missing entries")?;
        assert_eq!(recorded.len(), 5);
        let diagnostics: Vec<_> = recorded
            .iter()
            .filter(|entry| entry["source"] == "System")
            .collect();
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(diagnostics[0]["severity"], "warning");
        assert_eq!(diagnostics[0]["feature"], "paint");
        assert!(diagnostics[0].get("where").is_none());
        assert_eq!(
            recorded
                .iter()
                .filter(|entry| entry["source"] == "page")
                .count(),
            4
        );

        other.record(
            &engine,
            &mut other_page,
            other_context,
            &json!({"logs":["second tab only"]}),
        )?;
        console.show(&engine, &mut page, context, "open")?;
        other.show(&engine, &mut other_page, other_context, "open")?;
        let source = &console
            .view
            .as_ref()
            .ok_or("Console did not open")?
            .document
            .html;
        assert!(source.contains("Console (1 System, 4 page)"));
        assert!(source.contains("First tab"));
        assert!(!source.contains("second tab only"));
        let other_source = &other
            .view
            .as_ref()
            .ok_or("other Console did not open")?
            .document
            .html;
        assert!(other_source.contains("second tab only"));
        assert!(!other_source.contains("unsupported paint"));

        // The native menu/toolbar closes the open Console with Lean's toggle
        // action; "close" is not part of the native state-reducer contract.
        console.show(&engine, &mut page, context, "toggle")?;
        assert!(console.view.is_none());
        assert_eq!(console.state["entries"].as_array().map(Vec::len), Some(5));
        console.show(&engine, &mut page, context, "open")?;
        assert!(console.view.is_some());
        assert_eq!(other.state["entries"].as_array().map(Vec::len), Some(1));
        Ok(())
    }
}
