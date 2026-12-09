//! Frame navigations of a script session (`navigations:true` at `start`): the transport
//! between the engine's `navigations` list and its `frame` action.
//!
//! Lean decides which frame navigates, to which URL, with which method, body bytes and
//! `Content-Type` (`WebScripts.hostNavigations`: a script that sets `iframe.src`, a form
//! submitted into a frame, a `_blank` navigable of the session). Lean also decides the request
//! of each navigation step (the `navigation` operation: headers, cookies, redirects) and the
//! frame document (the `frame` action: decoding, origin, scripts). A host only fetches the bytes
//! and gives them back unchanged, with the response type and the final URL. This is the request
//! contract of the WPT runner (`tests/browser-wpt/testharness-run.ts`, `answerFrames`)
//! (https://github.com/danbri/factoidal-core/issues/1537).
//!
//! Lean lists every navigation that waits in each complete turn, and removes one when its
//! `frame` answer comes; a turn with no `navigations` field has none that waits.

use base64::{Engine as _, engine::general_purpose::STANDARD};
use serde_json::{Value, json};

use crate::Result;
use crate::loading::{Fetched, NavigationRequest};
use crate::navigation::FormPost;

/// The `frame` answers that one document may give (the WPT runner's bound): a page that
/// navigates a frame again and again stops here, not in a host that never ends.
pub const MAX_FRAME_LOADS: usize = 256;

/// One frame navigation of a turn: the `iframe` node, its URL and, for a form POST, the
/// body bytes and type that Lean encoded.
pub struct FrameNavigation {
    pub node: u64,
    pub url: String,
    pub post: Option<FormPost>,
}

impl FrameNavigation {
    /// The navigations of a complete turn. A malformed entry is a protocol error.
    pub fn of_turn(turn: &Value) -> Result<Vec<Self>> {
        let Some(list) = turn.get("navigations") else {
            return Ok(Vec::new());
        };
        let list = list
            .as_array()
            .ok_or("the engine's navigations is not a list")?;
        list.iter().map(Self::of_entry).collect()
    }

    fn of_entry(entry: &Value) -> Result<Self> {
        let node = entry["nodeId"]
            .as_u64()
            .ok_or("a frame navigation has no node")?;
        let url = entry["url"]
            .as_str()
            .filter(|url| !url.is_empty())
            .ok_or("a frame navigation has no URL")?
            .to_owned();
        let post = match entry.get("method").map(|method| method.as_str()) {
            None => None,
            Some(Some(method)) if method.eq_ignore_ascii_case("post") => {
                let body = entry["bodyBase64"]
                    .as_str()
                    .ok_or("a frame POST has no body")?;
                // The bytes stay as Lean encoded them; only their Base64 form is checked.
                STANDARD.decode(body)?;
                let body_type = entry["contentType"]
                    .as_str()
                    .ok_or("a frame POST has no content type")?;
                Some(serde_json::from_value(
                    json!({"bodyBase64":body,"bodyType":body_type}),
                )?)
            }
            Some(_) => return Err("a frame navigation has an unknown method".into()),
        };
        Ok(Self { node, url, post })
    }

    /// The engine's `navigation` start for this frame. `initiator` is the URL of the
    /// document whose turn asked for it.
    pub fn request<'a>(&'a self, initiator: &'a str) -> NavigationRequest<'a> {
        NavigationRequest {
            url: &self.url,
            initiator,
            post: self.post.as_ref(),
        }
    }

    fn same(&self, other: &Self) -> bool {
        self.node == other.node
            && self.url == other.url
            && self.post.as_ref().map(|p| (p.body_base64(), p.body_type()))
                == other
                    .post
                    .as_ref()
                    .map(|p| (p.body_base64(), p.body_type()))
    }
}

/// The `frame` turn request that gives a fetched document (or a failure: `None`) to the
/// engine. The bytes go unchanged in `bytesBase64` with the response type; Lean decodes them.
/// `responseUrl` is the URL after redirects, when it differs; `referrerPolicy` is the
/// response's `Referrer-Policy` fields, joined with commas.
pub fn frame_turn(
    session: &Value,
    navigation: &FrameNavigation,
    loaded: Option<&Fetched>,
) -> Value {
    let mut request = json!({"op":"scriptSession","action":"frame","session":session,
        "node":navigation.node,"url":navigation.url});
    match loaded {
        None => request["failed"] = json!(true),
        Some(fetched) => {
            request["bytesBase64"] = json!(STANDARD.encode(&fetched.bytes));
            request["contentType"] = json!(fetched.content_type);
            if fetched.url != navigation.url {
                request["responseUrl"] = json!(fetched.url);
            }
            let policy: Vec<&str> = fetched
                .headers
                .iter()
                .filter(|(name, _)| name.eq_ignore_ascii_case("referrer-policy"))
                .map(|(_, value)| value.as_str())
                .collect();
            if !policy.is_empty() {
                request["referrerPolicy"] = json!(policy.join(","));
            }
        }
    }
    request
}

/// The frame navigations of one script session that wait for the host, and the one that the
/// host fetches. One fetch at a time, in the engine's order.
#[derive(Default)]
pub struct FrameLoads {
    waiting: Vec<FrameNavigation>,
    active: Option<usize>,
    answered: usize,
}

impl FrameLoads {
    /// Takes the navigations of a complete turn. Returns true when the navigation that the
    /// host fetches is no longer wanted (the frame was removed or navigated again): the host
    /// drops that fetch.
    pub fn observe(&mut self, turn: &Value) -> Result<bool> {
        let wanted = FrameNavigation::of_turn(turn)?;
        let active = self.active.take().map(|index| &self.waiting[index]);
        let kept = active.and_then(|active| wanted.iter().position(|nav| nav.same(active)));
        let dropped = active.is_some() && kept.is_none();
        self.waiting = wanted;
        self.active = kept;
        Ok(dropped)
    }

    /// True when a navigation waits and the bound is not reached.
    pub fn pending(&self) -> bool {
        self.answered < MAX_FRAME_LOADS && (self.active.is_some() || !self.waiting.is_empty())
    }

    /// The next navigation to fetch, when none is active.
    pub fn next(&mut self) -> Option<&FrameNavigation> {
        if self.active.is_some() || self.answered >= MAX_FRAME_LOADS || self.waiting.is_empty() {
            return None;
        }
        self.active = Some(0);
        self.waiting.first()
    }

    /// The navigation that the host fetches.
    pub fn active(&self) -> Option<&FrameNavigation> {
        self.active.map(|index| &self.waiting[index])
    }

    /// The `frame` request for the active navigation, with the fetched document or a failure.
    /// The navigation leaves the list; the next turn says what still waits.
    pub fn finish(&mut self, session: &Value, loaded: Option<&Fetched>) -> Option<Value> {
        let index = self.active.take()?;
        let navigation = self.waiting.remove(index);
        self.answered += 1;
        Some(frame_turn(session, &navigation, loaded))
    }

    /// Forgets every navigation (the document was replaced).
    pub fn clear(&mut self) {
        *self = Self::default();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fetched(url: &str, bytes: &[u8], content_type: &str) -> Fetched {
        Fetched {
            url: url.to_owned(),
            content_type: content_type.to_owned(),
            headers: vec![("Referrer-Policy".to_owned(), "no-referrer".to_owned())],
            bytes: bytes.to_vec(),
        }
    }

    #[test]
    fn a_script_set_src_is_fetched_by_get_and_its_bytes_go_back_unchanged() -> Result<()> {
        let turn = json!({"session":4,"navigations":[{"nodeId":9,"url":"http://a.test/f.html"}]});
        let mut loads = FrameLoads::default();
        assert!(!loads.observe(&turn)?);
        let navigation = loads.next().ok_or("no frame navigation")?;
        let start = navigation.request("http://a.test/p.html").start();
        assert_eq!(
            start,
            json!({"op":"navigation","action":"start","url":"http://a.test/f.html",
                "method":"GET","initiator":"http://a.test/p.html"})
        );
        // one fetch at a time; the same list again keeps it active
        assert!(loads.next().is_none());
        assert!(!loads.observe(&turn)?);
        assert!(loads.active().is_some());
        let body = b"<p>FRAME \xc3\xa9</p>";
        let request = loads
            .finish(
                &json!(4),
                Some(&fetched("http://a.test/g.html", body, "text/html")),
            )
            .ok_or("no frame request")?;
        assert_eq!(
            request,
            json!({"op":"scriptSession","action":"frame","session":4,"node":9,
                "url":"http://a.test/f.html","bytesBase64":STANDARD.encode(body),
                "contentType":"text/html","responseUrl":"http://a.test/g.html",
                "referrerPolicy":"no-referrer"})
        );
        assert!(!loads.pending());
        Ok(())
    }

    #[test]
    fn a_form_post_into_a_frame_carries_lean_s_bytes_and_type_to_the_navigation() -> Result<()> {
        // C3 A9 and FF: bytes above 0x7F stay as Lean encoded them.
        let body = STANDARD.encode(b"a=\xc3\xa9&b=\xff");
        let turn = json!({"session":1,"navigations":[{"nodeId":3,"url":"http://a.test/echo",
            "method":"post","bodyBase64":body,"contentType":"application/x-www-form-urlencoded"}]});
        let mut loads = FrameLoads::default();
        loads.observe(&turn)?;
        let start = loads
            .next()
            .ok_or("no frame navigation")?
            .request("http://a.test/")
            .start();
        assert_eq!(start["method"], "POST");
        assert_eq!(start["bodyBase64"], body);
        assert_eq!(start["bodyType"], "application/x-www-form-urlencoded");
        let failed = loads.finish(&json!(1), None).ok_or("no frame request")?;
        assert_eq!(
            failed,
            json!({"op":"scriptSession","action":"frame","session":1,"node":3,
                "url":"http://a.test/echo","failed":true})
        );
        Ok(())
    }

    #[test]
    fn a_frame_navigated_again_or_removed_drops_the_fetch() -> Result<()> {
        let mut loads = FrameLoads::default();
        loads.observe(&json!({"navigations":[{"nodeId":3,"url":"http://a.test/1"},
            {"nodeId":4,"url":"http://a.test/2"}]}))?;
        assert_eq!(loads.next().map(|nav| nav.node), Some(3));
        // node 3 navigated to another URL: the old fetch is dropped
        assert!(
            loads.observe(&json!({"navigations":[{"nodeId":4,"url":"http://a.test/2"},
            {"nodeId":3,"url":"http://a.test/3"}]}))?
        );
        assert!(loads.active().is_none());
        assert_eq!(loads.next().map(|nav| nav.node), Some(4));
        // no navigations field: nothing waits
        assert!(loads.observe(&json!({"session":1}))?);
        assert!(!loads.pending());
        Ok(())
    }

    #[test]
    fn malformed_navigations_are_refused() {
        for bad in [
            json!({"navigations":{}}),
            json!({"navigations":[{"url":"http://a.test/"}]}),
            json!({"navigations":[{"nodeId":1,"url":""}]}),
            json!({"navigations":[{"nodeId":1,"url":"x","method":"put"}]}),
            json!({"navigations":[{"nodeId":1,"url":"x","method":"post","contentType":"t"}]}),
            json!({"navigations":[{"nodeId":1,"url":"x","method":"post","bodyBase64":"%%","contentType":"t"}]}),
        ] {
            assert!(FrameLoads::default().observe(&bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn the_answers_of_one_document_are_bounded() -> Result<()> {
        let turn = json!({"navigations":[{"nodeId":1,"url":"http://a.test/"}]});
        let mut loads = FrameLoads::default();
        for _ in 0..MAX_FRAME_LOADS {
            loads.observe(&turn)?;
            loads.next().ok_or("no frame navigation")?;
            loads.finish(&json!(1), None);
        }
        loads.observe(&turn)?;
        assert!(!loads.pending());
        assert!(loads.next().is_none());
        Ok(())
    }
}
