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
                let mut document = Document::embedded("", "foafnaut:console");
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
