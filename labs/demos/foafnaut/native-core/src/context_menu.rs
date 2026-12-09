//! The native popup displays only engine-provided labels and returns an index.
use crate::navigation::TabChange;
use serde::Deserialize;
use serde_json::Value;

#[derive(Default, Deserialize)]
pub struct Menu {
    pub handled: bool,
    items: Vec<Item>,
}

#[derive(Deserialize)]
struct Item {
    label: String,
    #[serde(flatten)]
    action: Action,
}

#[derive(Deserialize)]
#[serde(tag = "action", rename_all = "camelCase")]
pub enum Action {
    Copy {
        text: String,
    },
    CopySelection,
    ViewSource,
    /// A row of the edit menu of the page's focused text control (issue 1578,
    /// `WebShell.nativePageEditItems`): `text` is "paste" or "selectAll".
    PageTextEdit {
        text: String,
    },
    /// Open the link in this tab (the touch menu's first item, `WebShell.touchPopupItems`).
    Open {
        destination: Value,
    },
    OpenTab {
        destination: Value,
        #[serde(rename = "tabChange")]
        change: TabChange,
    },
}

impl Menu {
    pub fn from_reply(reply: Value) -> Result<Self, serde_json::Error> {
        serde_json::from_value(reply)
    }

    pub fn labels(&self) -> Vec<&str> {
        self.items.iter().map(|item| item.label.as_str()).collect()
    }

    pub fn choose(self, selected: Option<usize>) -> Option<Action> {
        if !self.handled {
            return None;
        }
        self.items
            .into_iter()
            .nth(selected?)
            .map(|item| item.action)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn popup_dismissal_and_unknown_indices_do_not_choose() -> Result<(), Box<dyn std::error::Error>>
    {
        let menu = || {
            Menu::from_reply(json!({
                "handled":true,
                "items":[{"label":"Copy address","action":"copy","text":"https://example.test/"}]
            }))
        };
        assert!(menu()?.handled);
        assert_eq!(menu()?.labels(), ["Copy address"]);
        assert!(menu()?.choose(None).is_none());
        assert!(menu()?.choose(Some(1)).is_none());
        assert!(
            matches!(menu()?.choose(Some(0)), Some(Action::Copy { text })
            if text == "https://example.test/")
        );
        Ok(())
    }
    #[test]
    fn the_touch_open_item_is_a_destination_in_this_tab() -> Result<(), Box<dyn std::error::Error>> {
        let menu = Menu::from_reply(json!({"handled":true,"items":[{"label":"Open link","action":"open",
            "destination":{"route":"navigate","url":"https://example.test/next"}}]}))?;
        let Some(Action::Open { destination }) = menu.choose(Some(0)) else {
            return Err("missing open action".into());
        };
        let to = crate::navigation::popup_open::<()>(&destination, "https://example.test/")?;
        assert_eq!((to.url.as_str(), to.initiator.as_str()), ("https://example.test/next", "https://example.test/"));
        Ok(())
    }

    #[test]
    fn popup_chosen_tab_uses_the_engine_effect() -> Result<(), Box<dyn std::error::Error>> {
        let menu = Menu::from_reply(json!({
            "handled":true,
            "items":[{
                "label":"Open link in new tab","action":"openTab",
                "destination":{"route":"navigate","url":"https://example.test/next"},
                "tabChange":{"action":"open","active":1}
            }]
        }))?;
        let Some(Action::OpenTab {
            destination,
            change,
        }) = menu.choose(Some(0))
        else {
            return Err("missing Lean tab effect".into());
        };
        let intent =
            crate::navigation::popup_tab::<()>(change, &destination, "https://example.test/")?;
        assert!(matches!(
            intent.change,
            TabChange::Open {
                active: 1,
                bundled: false
            }
        ));
        let destination = intent.destination.ok_or("tab has no destination")?;
        assert_eq!(destination.url, "https://example.test/next");
        assert_eq!(destination.initiator, "https://example.test/");
        Ok(())
    }
}
