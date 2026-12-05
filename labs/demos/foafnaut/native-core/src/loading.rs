//! Engine-directed loading continuations, independent of the host byte transport.
//!
//! Lean owns requests, redirects, address admission, cookies and download decisions.
//! This module retains their opaque records and enforces reply ownership and the
//! existing host bounds. A wire ticket contains no engine borrow, codec or socket.
//! The host performs I/O and returns its owned reply on the session's owner lane.

use std::sync::Arc;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::navigation::FormPost;
use crate::query::EngineQuery;
use crate::{Result, SessionId};

pub const MAX_STEPS: usize = 64;

/// The adapter must retain its existing cookie envelope here. In particular,
/// a shared browser jar must be read at each accepted step, not captured when a
/// job starts. Cookie persistence and wall-clock facts remain host inputs.
pub trait NetworkSession: EngineQuery {
    fn session_id(&self) -> SessionId;
    fn call_network(&mut self, request: Value) -> Result<Value>;
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocumentOwner {
    session: SessionId,
    generation: u64,
}

impl DocumentOwner {
    pub fn new(session: &impl NetworkSession, generation: u64) -> Self {
        Self {
            session: session.session_id(),
            generation,
        }
    }

    pub fn matches(&self, session: &impl NetworkSession, generation: u64) -> bool {
        self.session == session.session_id() && self.generation == generation
    }
}

/// Navigation and subresource tables can issue equal numeric IDs. Keeping a
/// distinct allocation alive for each job also separates cancelled/restarted
/// jobs even if an engine later reuses its own continuation ID.
#[derive(Clone, Debug)]
struct JobId(Arc<()>);

impl PartialEq for JobId {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for JobId {}

#[derive(Clone, Debug, PartialEq, Eq)]
struct WireKey {
    owner: DocumentOwner,
    job: JobId,
    id: u64,
    step: usize,
}

/// An owned, one-step request issued by the engine. Consuming this ticket is
/// the only public way to construct a reply with its corresponding identity.
pub struct WireRequest {
    key: WireKey,
    wire: Value,
    body_limit: usize,
}

impl WireRequest {
    pub fn wire(&self) -> &Value {
        &self.wire
    }

    pub fn body_limit(&self) -> usize {
        self.body_limit
    }

    pub fn reply(self, head: Value, bytes: Vec<u8>) -> WireReply {
        WireReply {
            key: self.key,
            head,
            bytes,
        }
    }

    /// Report the same failed DNS/HTTP effects as the existing native adapter.
    /// The engine still decides what failure means for the original operation.
    pub fn failed(self) -> WireReply {
        let head = if self.wire["resolve"] == true {
            json!({"id":self.key.id,"addresses":[]})
        } else {
            json!({"id":self.key.id,"status":0})
        };
        self.reply(head, Vec::new())
    }
}

/// Owned network bytes and metadata. Clones can model duplicate callbacks, but
/// production adapters move this value; the controller never clones its body.
#[derive(Clone)]
pub struct WireReply {
    key: WireKey,
    head: Value,
    bytes: Vec<u8>,
}

pub struct Fetched {
    pub url: String,
    pub content_type: String,
    pub headers: Vec<(String, String)>,
    pub bytes: Vec<u8>,
}

pub struct Transfer {
    pub fetched: Fetched,
    pub done: Value,
}

/// Header-level completion does not claim that a streamed body has been read.
/// The host retains its stream until it drains, saves or rejects that body.
pub struct TransferHead {
    pub url: String,
    pub content_type: String,
    pub headers: Vec<(String, String)>,
    pub done: Value,
}

#[derive(Deserialize)]
#[serde(tag = "action", rename_all = "camelCase")]
pub enum DownloadDecision {
    Show,
    Save { name: String },
    Refuse { reason: String },
}

pub fn download_decision(done: &Value) -> Result<DownloadDecision> {
    let effect = done
        .get("download")
        .ok_or("navigation reply has no download effect")?;
    Ok(DownloadDecision::deserialize(effect)?)
}

pub struct NavigationRequest<'a> {
    pub url: &'a str,
    pub initiator: &'a str,
    pub post: Option<&'a FormPost>,
}

impl<'a> NavigationRequest<'a> {
    pub fn get(url: &'a str, initiator: &'a str) -> Self {
        Self {
            url,
            initiator,
            post: None,
        }
    }

    pub fn start(self) -> Value {
        let mut start = json!({"op":"navigation","action":"start",
            "url":self.url,"method":"GET","initiator":self.initiator});
        if let Some(post) = self.post {
            start["method"] = json!("POST");
            start["bodyBase64"] = json!(post.body_base64());
            start["bodyType"] = json!(post.body_type());
        }
        start
    }
}

pub fn transfer_answer(
    session: &mut impl NetworkSession,
    operation: &str,
    id: u64,
    head: &Value,
) -> Result<Value> {
    let mut request = json!({"op":operation,"action":"answer","id":id,"answer":head});
    if operation == "navigation" {
        request["nativeDownload"] = json!(true);
    }
    session.call_network(request)
}

/// A completed control exchange. Buffered callers consume its body; streaming
/// callers consume only its final metadata while keeping their own body stream.
pub struct CompletedTransfer {
    done: Value,
    head: Value,
    bytes: Vec<u8>,
    body_limit: usize,
}

impl CompletedTransfer {
    /// The streaming host's no-stream result must contain an inline body,
    /// matching the existing inline-document boundary rather than accepting a
    /// malformed terminal URL as a successful empty page.
    pub fn into_inline(self) -> Result<Transfer> {
        if self.done["bodyBase64"].as_str().is_none() {
            return Err("inline navigation has no body".into());
        }
        self.into_buffered()
    }

    pub fn into_buffered(mut self) -> Result<Transfer> {
        let mut bytes = std::mem::take(&mut self.bytes);
        if let Some(encoded) = self.done["bodyBase64"].as_str() {
            if encoded.len() > self.body_limit.div_ceil(3).saturating_mul(4) {
                return Err("inline resource exceeds the byte limit".into());
            }
            bytes = STANDARD.decode(encoded)?;
            if bytes.len() > self.body_limit {
                return Err("inline resource exceeds the byte limit".into());
            }
        }
        let metadata = self.into_stream_head()?;
        Ok(Transfer {
            fetched: Fetched {
                url: metadata.url,
                content_type: metadata.content_type,
                headers: metadata.headers,
                bytes,
            },
            done: metadata.done,
        })
    }

    /// This is for a host that has supplied a response head while retaining the
    /// body stream. It does not buffer, decode or drain that stream.
    pub fn into_stream_head(mut self) -> Result<TransferHead> {
        if !self.bytes.is_empty() {
            return Err("a streamed completion already contains buffered body bytes".into());
        }
        let url = self.done["url"]
            .as_str()
            .ok_or("transfer result has no URL")?
            .to_owned();
        let content_type = self.done["type"].as_str().unwrap_or_default().to_owned();
        let headers = self
            .head
            .get_mut("headers")
            .map(Value::take)
            .map(serde_json::from_value)
            .transpose()?
            .unwrap_or_default();
        Ok(TransferHead {
            url,
            content_type,
            headers,
            done: self.done,
        })
    }
}

pub enum TransferStep {
    Wire(WireRequest),
    Done(CompletedTransfer),
}

pub struct TransferJob {
    owner: DocumentOwner,
    job: JobId,
    operation: &'static str,
    body_limit: usize,
    answer: Value,
    head: Value,
    bytes: Vec<u8>,
    pending: Option<WireKey>,
    steps: usize,
    live_id: Option<u64>,
    terminal: bool,
}

impl TransferJob {
    pub fn start(
        session: &mut impl NetworkSession,
        generation: u64,
        operation: &'static str,
        mut start: Value,
        body_limit: usize,
    ) -> Result<Self> {
        start["op"] = json!(operation);
        start["action"] = json!("start");
        let owner = DocumentOwner::new(session, generation);
        let answer = session.call_network(start)?;
        Ok(Self {
            owner,
            job: JobId(Arc::new(())),
            operation,
            body_limit,
            live_id: answer["id"].as_u64(),
            answer,
            head: Value::Null,
            bytes: Vec::new(),
            pending: None,
            steps: 0,
            terminal: false,
        })
    }

    pub fn check_owner(&self, session: &impl NetworkSession, generation: u64) -> Result<()> {
        if !self.owner.matches(session, generation) {
            return Err("transfer belongs to a different document generation".into());
        }
        Ok(())
    }

    fn check_active(&self) -> Result<()> {
        if self.terminal {
            return Err("transfer is no longer active".into());
        }
        Ok(())
    }

    /// The host supplies the monotonic deadline fact. Neither a timer nor an
    /// engine borrow is retained across the returned request's I/O wait.
    pub fn next(
        &mut self,
        session: &mut impl NetworkSession,
        generation: u64,
        before_deadline: bool,
    ) -> Result<TransferStep> {
        self.check_owner(session, generation)?;
        self.check_active()?;
        if self.pending.is_some() {
            return Err("transfer is waiting for a wire reply".into());
        }
        if self.steps < MAX_STEPS {
            if let Some(done) = self.take_completed(session, generation)? {
                return Ok(TransferStep::Done(done));
            }
            if let Some(reason) = self.answer["fail"].as_str() {
                let reason = reason.to_owned();
                self.terminal = true;
                self.live_id = None;
                return Err(reason.into());
            }
            let Some(id) = self.answer["id"].as_u64() else {
                self.terminal = true;
                return Err("transfer result has no ID".into());
            };
            if before_deadline {
                if !self.answer["wire"].is_object() {
                    self.terminal = true;
                    return Err("transfer result has no wire request".into());
                }
                self.steps += 1;
                let key = WireKey {
                    owner: self.owner.clone(),
                    job: self.job.clone(),
                    id,
                    step: self.steps,
                };
                self.pending = Some(key.clone());
                return Ok(TransferStep::Wire(WireRequest {
                    key,
                    wire: self.answer["wire"].take(),
                    body_limit: self.body_limit,
                }));
            }
        }
        self.cancel(session, generation)?;
        Err("transfer exceeded the host time or step limit".into())
    }

    pub fn answer(
        &mut self,
        session: &mut impl NetworkSession,
        generation: u64,
        reply: WireReply,
    ) -> Result<()> {
        self.check_owner(session, generation)?;
        self.check_active()?;
        if self.pending.as_ref() != Some(&reply.key) {
            return Err("wire reply does not match the outstanding transfer".into());
        }
        self.pending = None;
        if reply.bytes.len() > self.body_limit {
            self.terminal = true;
            return Err("resource exceeds the byte limit".into());
        }
        // A transport/ABI failure cannot replay this partially consumed step.
        // Retain live_id so the caller can still cancel on the original session.
        self.answer = match transfer_answer(session, self.operation, reply.key.id, &reply.head) {
            Ok(answer) => answer,
            Err(error) => {
                self.terminal = true;
                return Err(error);
            }
        };
        // A malformed control reply cannot erase the prior cleanup identity.
        // Successful completion/refusal explicitly releases it below.
        self.live_id = self.answer["id"].as_u64().or(self.live_id);
        if self.answer.get("done").is_some() {
            self.head = reply.head;
            self.bytes = reply.bytes;
        }
        Ok(())
    }

    /// Streaming callers inspect terminal metadata immediately after a head,
    /// preserving their existing last-step boundary without materialising a
    /// fake empty Fetched body. This consumes completion exactly once.
    pub fn take_completed(
        &mut self,
        session: &impl NetworkSession,
        generation: u64,
    ) -> Result<Option<CompletedTransfer>> {
        self.check_owner(session, generation)?;
        self.check_active()?;
        if self.pending.is_some() {
            return Err("transfer is waiting for a wire reply".into());
        }
        let Some(done) = self.answer.get_mut("done") else {
            return Ok(None);
        };
        if !done.is_object() {
            self.terminal = true;
            return Err("invalid transfer completion".into());
        }
        let done = done.take();
        self.answer = Value::Null;
        self.terminal = true;
        self.live_id = None;
        Ok(Some(CompletedTransfer {
            done,
            head: self.head.take(),
            bytes: std::mem::take(&mut self.bytes),
            body_limit: self.body_limit,
        }))
    }

    /// Drop/abort the host's outstanding I/O first. Invalidate local replies
    /// before attempting the engine cancellation, even if that query fails.
    /// A failed cancellation may be retried on this same live owner; no new
    /// wire or answer can be accepted. Dropping the whole session releases its
    /// continuations instead. Drop never invents an engine borrow or call.
    pub fn cancel(&mut self, session: &mut impl NetworkSession, generation: u64) -> Result<()> {
        self.check_owner(session, generation)?;
        self.pending = None;
        self.answer = Value::Null;
        self.bytes = Vec::new();
        self.head = Value::Null;
        self.terminal = true;
        if let Some(id) = self.live_id {
            session.call(
                "",
                &json!({"op":self.operation,"action":"cancel","id":id}),
                [1, 1],
            )?;
            self.live_id = None;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::VecDeque;

    struct Network {
        id: SessionId,
        replies: VecDeque<std::result::Result<Value, &'static str>>,
        network_calls: Vec<Value>,
        cancellations: Vec<Value>,
        cancel_error: bool,
    }

    impl Network {
        fn new(replies: impl IntoIterator<Item = Value>) -> Self {
            Self {
                id: SessionId::new(),
                replies: replies.into_iter().map(Ok).collect(),
                network_calls: Vec::new(),
                cancellations: Vec::new(),
                cancel_error: false,
            }
        }
    }

    impl EngineQuery for Network {
        fn call(&mut self, _html: &str, request: &Value, _size: [u32; 2]) -> Result<Value> {
            self.cancellations.push(request.clone());
            if self.cancel_error {
                Err("cancel transport failed".into())
            } else {
                Ok(json!({}))
            }
        }
    }

    impl NetworkSession for Network {
        fn session_id(&self) -> SessionId {
            self.id.clone()
        }

        fn call_network(&mut self, request: Value) -> Result<Value> {
            self.network_calls.push(request);
            self.replies
                .pop_front()
                .ok_or("unexpected network query")?
                .map_err(Into::into)
        }
    }

    fn wire(url: &str) -> Value {
        json!({"id":1,"wire":{"id":1,"url":url,"method":"GET","headers":[]}})
    }

    fn done(url: &str) -> Value {
        json!({"done":{"url":url,"type":"text/plain","download":{"action":"show"}}})
    }

    fn ticket(job: &mut TransferJob, network: &mut Network) -> Result<WireRequest> {
        match job.next(network, 7, true)? {
            TransferStep::Wire(ticket) => Ok(ticket),
            TransferStep::Done(_) => Err("expected an owned wire ticket".into()),
        }
    }

    #[test]
    fn equal_numeric_ids_from_different_operations_cannot_exchange_replies() -> Result<()> {
        let mut network = Network::new([
            wire("https://example.test/page"),
            wire("https://example.test/image"),
            done("https://example.test/image"),
        ]);
        let mut navigation = TransferJob::start(&mut network, 7, "navigation", json!({}), 8)?;
        let mut image = TransferJob::start(&mut network, 7, "subresource", json!({}), 8)?;
        let page_ticket = ticket(&mut navigation, &mut network)?;
        let image_ticket = ticket(&mut image, &mut network)?;
        assert_eq!(page_ticket.key.owner, image_ticket.key.owner);
        assert_eq!(page_ticket.key.id, image_ticket.key.id);
        assert_eq!(page_ticket.key.step, image_ticket.key.step);
        let before = network.network_calls.len();
        assert!(image.answer(&mut network, 7, page_ticket.failed()).is_err());
        assert_eq!(
            network.network_calls.len(),
            before,
            "a wrong job reached cookie handling"
        );
        image.answer(
            &mut network,
            7,
            image_ticket.reply(json!({"status":200}), vec![42]),
        )?;
        let completed = image.take_completed(&network, 7)?.ok_or("missing image")?;
        assert_eq!(completed.into_buffered()?.fetched.bytes, [42]);
        navigation.cancel(&mut network, 7)?;
        Ok(())
    }

    #[test]
    fn cancelled_restarted_and_duplicate_callbacks_are_rejected_before_network_queries()
    -> Result<()> {
        let mut network = Network::new([
            wire("https://example.test/old"),
            wire("https://example.test/new"),
            done("https://example.test/new"),
        ]);
        let mut old = TransferJob::start(&mut network, 7, "navigation", json!({}), 8)?;
        let old_ticket = ticket(&mut old, &mut network)?;
        let late = old_ticket.reply(json!({"status":200}), vec![1]);
        old.cancel(&mut network, 7)?;
        let mut current = TransferJob::start(&mut network, 7, "navigation", json!({}), 8)?;
        let current_ticket = ticket(&mut current, &mut network)?;
        assert_eq!(late.key.id, current_ticket.key.id);
        assert_eq!(late.key.step, current_ticket.key.step);
        let before = network.network_calls.len();
        assert!(old.answer(&mut network, 7, late.clone()).is_err());
        assert!(current.answer(&mut network, 7, late).is_err());
        assert_eq!(network.network_calls.len(), before);
        let reply = current_ticket.reply(json!({"status":200}), vec![2]);
        let duplicate = reply.clone();
        current.answer(&mut network, 7, reply)?;
        let completed = current
            .take_completed(&network, 7)?
            .ok_or("missing replacement")?;
        assert_eq!(completed.into_buffered()?.fetched.bytes, [2]);
        let before = network.network_calls.len();
        assert!(current.answer(&mut network, 7, duplicate).is_err());
        assert!(current.next(&mut network, 7, true).is_err());
        assert!(current.take_completed(&network, 7).is_err());
        assert_eq!(network.network_calls.len(), before);
        Ok(())
    }

    #[test]
    fn rejected_owner_generation_and_old_step_never_reach_the_cookie_envelope() -> Result<()> {
        let mut network = Network::new([
            wire("https://example.test/first"),
            wire("https://example.test/second"),
            done("https://example.test/second"),
        ]);
        let mut other = Network::new([]);
        let mut job = TransferJob::start(&mut network, 7, "subresource", json!({}), 8)?;
        let first = ticket(&mut job, &mut network)?.reply(json!({"status":302}), Vec::new());
        assert!(job.answer(&mut other, 7, first.clone()).is_err());
        assert!(job.answer(&mut network, 8, first.clone()).is_err());
        assert!(other.network_calls.is_empty());
        assert_eq!(network.network_calls.len(), 1);
        job.answer(&mut network, 7, first.clone())?;
        let second = ticket(&mut job, &mut network)?;
        assert_eq!(first.key.id, second.key.id);
        assert_ne!(first.key.step, second.key.step);
        assert!(job.answer(&mut network, 7, first).is_err());
        assert_eq!(network.network_calls.len(), 2);
        job.answer(
            &mut network,
            7,
            second.reply(json!({"status":200}), Vec::new()),
        )?;
        Ok(())
    }

    #[test]
    fn query_and_cancellation_errors_leave_no_locally_admissible_late_reply() -> Result<()> {
        let mut network = Network::new([wire("https://example.test/page")]);
        network.replies.push_back(Err("network query failed"));
        let mut job = TransferJob::start(&mut network, 7, "navigation", json!({}), 8)?;
        let reply = ticket(&mut job, &mut network)?.failed();
        let late = reply.clone();
        assert_eq!(
            job.answer(&mut network, 7, reply)
                .err()
                .unwrap()
                .to_string(),
            "network query failed"
        );
        assert!(job.next(&mut network, 7, true).is_err());
        assert!(job.answer(&mut network, 7, late.clone()).is_err());
        assert_eq!(network.network_calls.len(), 2);
        network.cancel_error = true;
        assert_eq!(
            job.cancel(&mut network, 7).err().unwrap().to_string(),
            "cancel transport failed"
        );
        assert_eq!(
            network.cancellations,
            [json!({"op":"navigation","action":"cancel","id":1})]
        );
        assert!(job.answer(&mut network, 7, late).is_err());
        assert_eq!(network.network_calls.len(), 2);
        network.cancel_error = false;
        job.cancel(&mut network, 7)?;
        assert_eq!(
            network.cancellations.len(),
            2,
            "failed cleanup must retain its exact ID"
        );

        // Cancellation itself must revoke a live ticket before a failing ABI
        // call, independently of the earlier query-error case above.
        network
            .replies
            .push_back(Ok(wire("https://example.test/pending")));
        let mut pending = TransferJob::start(&mut network, 7, "subresource", json!({}), 8)?;
        let reply = ticket(&mut pending, &mut network)?.failed();
        network.cancel_error = true;
        assert!(pending.cancel(&mut network, 7).is_err());
        let before = network.network_calls.len();
        assert!(pending.answer(&mut network, 7, reply).is_err());
        assert_eq!(network.network_calls.len(), before);
        Ok(())
    }

    #[test]
    fn buffered_limits_precede_queries_and_inline_limits_cover_encoded_and_decoded_sizes()
    -> Result<()> {
        let mut network = Network::new([wire("https://example.test/large")]);
        let mut job = TransferJob::start(&mut network, 7, "subresource", json!({}), 2)?;
        let request = ticket(&mut job, &mut network)?;
        assert_eq!(request.body_limit(), 2);
        assert!(
            job.answer(
                &mut network,
                7,
                request.reply(json!({"status":200}), vec![1, 2, 3])
            )
            .is_err()
        );
        assert_eq!(network.network_calls.len(), 1);
        assert!(job.next(&mut network, 7, true).is_err());
        job.cancel(&mut network, 7)?;
        for (encoded, succeeds) in [
            ("AQI=", true),
            ("AQID", false),
            ("AQIDBA==", false),
            ("****", false),
        ] {
            let mut response = done("data:application/octet-stream;base64,fixture");
            response["done"]["bodyBase64"] = json!(encoded);
            let mut network = Network::new([response]);
            let mut job = TransferJob::start(&mut network, 7, "navigation", json!({}), 2)?;
            let TransferStep::Done(completed) = job.next(&mut network, 7, false)? else {
                return Err("inline body unexpectedly requested I/O".into());
            };
            let result = completed.into_inline();
            assert_eq!(result.is_ok(), succeeds, "inline {encoded}");
            if let Ok(transfer) = result {
                assert_eq!(transfer.fetched.bytes, [1, 2]);
            }
            assert_eq!(network.network_calls.len(), 1);
            assert!(job.next(&mut network, 7, true).is_err());
        }
        Ok(())
    }

    #[test]
    fn redirects_discard_old_bodies_and_move_final_bytes_and_duplicate_headers_exactly()
    -> Result<()> {
        let final_url = "https://example.test/final";
        let mut network = Network::new([
            wire("https://example.test/first"),
            wire(final_url),
            done(final_url),
        ]);
        let mut job = TransferJob::start(&mut network, 7, "navigation", json!({}), 16)?;
        let request = ticket(&mut job, &mut network)?;
        job.answer(
            &mut network,
            7,
            request.reply(
                json!({"status":302,"headers":[["Location",final_url],["Set-Cookie","old=1"]]}),
                vec![99],
            ),
        )?;
        let final_body = vec![0, 255, 42];
        let allocation = final_body.as_ptr();
        let headers = json!([
            ["Set-Cookie", "a=1"],
            ["Set-Cookie", "b=2"],
            ["Content-Security-Policy", "a"],
            ["Content-Security-Policy", "b"]
        ]);
        let request = ticket(&mut job, &mut network)?;
        let head = json!({"status":200,"headers":headers});
        // The worker owns only the ticket and response bytes, never the engine.
        let reply = std::thread::spawn(move || request.reply(head, final_body))
            .join()
            .map_err(|_| "owned reply worker panicked")?;
        job.answer(&mut network, 7, reply)?;
        let completed = job
            .take_completed(&network, 7)?
            .ok_or("missing final result")?;
        let transfer = completed.into_buffered()?;
        assert_eq!(transfer.fetched.url, final_url);
        assert_eq!(transfer.fetched.bytes, [0, 255, 42]);
        assert_eq!(
            transfer.fetched.bytes.as_ptr(),
            allocation,
            "body storage was copied"
        );
        assert_eq!(serde_json::to_value(transfer.fetched.headers)?, headers);
        for answer in &network.network_calls[1..] {
            assert_eq!(answer["nativeDownload"], true);
        }
        Ok(())
    }

    #[test]
    fn streamed_header_completion_preserves_the_lean_download_effect_without_a_buffered_body()
    -> Result<()> {
        let url = "https://example.test/archive";
        let effect = json!({"action":"save","name":"archive.bin"});
        let mut response = done(url);
        response["done"]["download"] = effect.clone();
        let mut network = Network::new([wire(url), response]);
        let mut job = TransferJob::start(&mut network, 7, "navigation", json!({}), 16)?;
        let request = ticket(&mut job, &mut network)?;
        job.answer(
            &mut network,
            7,
            request.reply(
                json!({"status":200,"headers":[["Content-Type","application/octet-stream"]]}),
                Vec::new(),
            ),
        )?;
        let completed = job
            .take_completed(&network, 7)?
            .ok_or("missing stream head")?;
        let metadata = completed.into_stream_head()?;
        assert_eq!(metadata.url, url);
        assert_eq!(metadata.done["download"], effect);
        assert_eq!(
            metadata.headers,
            [(
                "Content-Type".to_owned(),
                "application/octet-stream".to_owned()
            )]
        );
        assert!(
            matches!(download_decision(&metadata.done)?, DownloadDecision::Save { name } if name == "archive.bin")
        );
        assert!(job.take_completed(&network, 7).is_err());
        Ok(())
    }

    #[test]
    fn malformed_inline_and_control_replies_cannot_be_retried_as_successful_transfers() -> Result<()>
    {
        let url = "https://example.test/malformed";
        let mut inline = Network::new([done(url)]);
        let mut job = TransferJob::start(&mut inline, 7, "navigation", json!({}), 8)?;
        let TransferStep::Done(completed) = job.next(&mut inline, 7, true)? else {
            return Err("expected the malformed inline completion".into());
        };
        assert_eq!(
            completed.into_inline().err().unwrap().to_string(),
            "inline navigation has no body"
        );
        assert!(job.next(&mut inline, 7, true).is_err());

        for malformed in [
            json!({"wire":{}}),
            json!({"id":"1","wire":{}}),
            json!({"id":1}),
            json!({"id":1,"wire":null}),
            json!({"done":null}),
        ] {
            let mut network = Network::new([wire(url), malformed]);
            let mut job = TransferJob::start(&mut network, 7, "subresource", json!({}), 8)?;
            let reply = ticket(&mut job, &mut network)?.failed();
            job.answer(&mut network, 7, reply)?;
            assert!(job.next(&mut network, 7, true).is_err());
            assert!(job.next(&mut network, 7, true).is_err());
            assert_eq!(network.network_calls.len(), 2);
            job.cancel(&mut network, 7)?;
            assert_eq!(
                network.cancellations,
                [json!({"op":"subresource","action":"cancel","id":1})]
            );
        }
        Ok(())
    }

    #[test]
    fn deadline_and_step_caps_cancel_the_exact_continuation_without_an_extra_wire() -> Result<()> {
        let url = "https://example.test/bounded";
        let mut expired = Network::new([wire(url)]);
        let mut job = TransferJob::start(&mut expired, 7, "subresource", json!({}), 4)?;
        assert!(job.next(&mut expired, 7, false).is_err());
        assert_eq!(expired.network_calls.len(), 1);
        assert_eq!(
            expired.cancellations,
            [json!({"op":"subresource","action":"cancel","id":1})]
        );
        assert!(job.next(&mut expired, 7, true).is_err());

        let mut network = Network::new((0..=MAX_STEPS).map(|_| wire(url)));
        let mut job = TransferJob::start(&mut network, 7, "navigation", json!({}), 4)?;
        for _ in 0..MAX_STEPS {
            let request = ticket(&mut job, &mut network)?;
            job.answer(
                &mut network,
                7,
                request.reply(json!({"addresses":[]}), Vec::new()),
            )?;
        }
        assert!(job.next(&mut network, 7, true).is_err());
        assert_eq!(network.network_calls.len(), MAX_STEPS + 1);
        assert_eq!(
            network.cancellations,
            [json!({"op":"navigation","action":"cancel","id":1})]
        );
        Ok(())
    }
}
