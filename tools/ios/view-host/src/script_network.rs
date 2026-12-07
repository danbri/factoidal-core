//! Script network requests of a network document on iOS (`fetch`, XMLHttpRequest;
//! https://github.com/danbri/factoidal-core/issues/1473). The engine decides each request,
//! CORS, credentials, redirects and cookies (Fetch) and gives the host wires: a DNS lookup or
//! one HTTP exchange. This module keeps the desktop's queue and limits
//! (`bubblepop_native_core::script_network`: 64 waiting wires, 32 MiB of waiting wire bytes,
//! 10 s from the request) and runs each wire on its own thread, off the main thread, through the
//! transport that `network::script_answer` gives (the socket worker and TLS stream of the
//! navigation path). The main thread takes the replies on display-link ticks and gives them to
//! the engine in a `net` turn, as the desktop's `ScriptWake::turn` does.
//!
//! A cancel of the engine (`netCancels`) forgets the wire, its queued place and its reply; a
//! thread that already runs ends at the wire's deadline and its reply is dropped. A new document
//! has a new `DocumentRuntime`, so a navigation drops this value and every pending request.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, mpsc};
use std::time::Instant;

use bubblepop_native_core::script_network::{Requests, failure};
use serde_json::Value;

/// The byte transport of one wire: blocks until the reply or the deadline. Answers the reply
/// (`exchange_reply` form) or the `failure` reply.
pub(crate) type Answer = Arc<dyn Fn(&Value, Instant) -> Value + Send + Sync>;

/// Threads that carry wires of one document at the same time, cancelled ones included.
pub(crate) const MAX_LIVE_TRANSFERS: usize = 4;

pub(crate) struct ScriptNetwork {
    answer: Answer,
    requests: Requests,
    /// The ids of the wires that run now and whose replies the engine still wants.
    active: Vec<u64>,
    sender: mpsc::Sender<(u64, Value)>,
    receiver: mpsc::Receiver<(u64, Value)>,
    live: Arc<AtomicUsize>,
}

/// Counts a live transfer thread until it ends, also when the transport panics.
struct Live(Arc<AtomicUsize>);

impl Drop for Live {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::AcqRel);
    }
}

impl ScriptNetwork {
    pub fn new(answer: Answer) -> Self {
        let (sender, receiver) = mpsc::channel();
        Self {
            answer,
            requests: Requests::default(),
            active: Vec::new(),
            sender,
            receiver,
            live: Arc::new(AtomicUsize::new(0)),
        }
    }

    /// The synchronous answer of one wire (`netSync`), on the calling thread.
    pub fn answer_now(&self, wire: &Value, deadline: Instant) -> Value {
        (self.answer)(wire, deadline)
    }

    /// True while a wire waits or runs, or a reply is not yet given to the engine: the display
    /// link must run (trap 7 of `skills/foafnaut-ios/SKILL.md`).
    pub fn pending(&self) -> bool {
        !self.active.is_empty() || self.requests.pending()
    }

    /// Takes the `netCancels` and `netRequests` of a script turn.
    pub fn observe(&mut self, turn: &Value) {
        let cancelled = self.requests.observe(turn);
        self.active.retain(|id| !cancelled.contains(id));
    }

    /// Forgets every request (the document was replaced).
    pub fn clear(&mut self) {
        self.requests.clear();
        self.active.clear();
    }

    /// Takes the finished replies, fails the expired wires, starts waiting wires, and answers
    /// the replies for the next `net` turn (empty: no turn).
    pub fn collect(&mut self) -> Vec<Value> {
        while let Ok((id, reply)) = self.receiver.try_recv() {
            if let Some(position) = self.active.iter().position(|active| *active == id) {
                self.active.swap_remove(position);
                self.requests.replies.push(reply);
            }
        }
        self.requests.expire(Instant::now());
        while self.live.load(Ordering::Acquire) < MAX_LIVE_TRANSFERS
            && let Some(item) = self.requests.queue.pop_front()
        {
            self.live.fetch_add(1, Ordering::AcqRel);
            let live = Live(self.live.clone());
            let answer = self.answer.clone();
            let sender = self.sender.clone();
            let (id, deadline) = (item.id, item.deadline);
            let wire = item.wire.clone();
            let spawned = std::thread::Builder::new()
                .name("bubblepop-script-net".into())
                .spawn(move || {
                    let _live = live;
                    let reply = catch_unwind(AssertUnwindSafe(|| answer(&item.wire, deadline)))
                        .unwrap_or_else(|_| failure(&item.wire));
                    // The receiver is gone when the document was replaced.
                    let _ = sender.send((id, reply));
                });
            match spawned {
                Ok(_) => self.active.push(id),
                Err(_) => self.requests.replies.push(failure(&wire)),
            }
        }
        std::mem::take(&mut self.requests.replies)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::sync::Mutex;
    use std::time::Duration;

    fn wait_for(network: &mut ScriptNetwork, count: usize) -> Vec<Value> {
        let mut replies = Vec::new();
        let end = Instant::now() + Duration::from_secs(5);
        while replies.len() < count && Instant::now() < end {
            replies.extend(network.collect());
            std::thread::sleep(Duration::from_millis(2));
        }
        replies
    }

    #[test]
    fn a_wire_reaches_the_transport_on_another_thread_and_its_reply_comes_back() {
        let main = std::thread::current().id();
        let seen = Arc::new(Mutex::new(Vec::new()));
        let record = seen.clone();
        let mut network = ScriptNetwork::new(Arc::new(move |wire: &Value, _| {
            record.lock().unwrap().push((wire.clone(), std::thread::current().id()));
            json!({"id":wire["id"],"status":200,"bodyBase64":"aGk="})
        }));
        network.observe(&json!({"netRequests":[{"id":5,"method":"GET","url":"https://example.org/a"}]}));
        assert!(network.pending());
        let replies = wait_for(&mut network, 1);
        assert_eq!(replies, [json!({"id":5,"status":200,"bodyBase64":"aGk="})]);
        let seen = seen.lock().unwrap();
        assert_eq!(seen[0].0["url"], "https://example.org/a");
        assert_ne!(seen[0].1, main);
        assert!(!network.pending());
    }

    #[test]
    fn a_cancelled_running_wire_gives_no_reply() {
        let (release, wait) = mpsc::channel::<()>();
        let wait = Mutex::new(wait);
        let mut network = ScriptNetwork::new(Arc::new(move |wire: &Value, _| {
            let _ = wait.lock().unwrap().recv_timeout(Duration::from_secs(5));
            json!({"id":wire["id"],"status":200})
        }));
        network.observe(&json!({"netRequests":[{"id":1,"method":"GET","url":"https://e/"}]}));
        assert!(network.collect().is_empty());
        network.observe(&json!({"netCancels":[1]}));
        release.send(()).unwrap();
        std::thread::sleep(Duration::from_millis(50));
        assert!(network.collect().is_empty());
        assert!(!network.pending());
    }

    #[test]
    fn a_panic_of_the_transport_gives_the_failure_reply() {
        let mut network = ScriptNetwork::new(Arc::new(|_: &Value, _| panic!("transport")));
        network.observe(&json!({"netRequests":[{"id":3,"resolve":true,"url":"https://e/"}]}));
        assert_eq!(wait_for(&mut network, 1), [json!({"id":3,"addresses":[]})]);
    }

    #[test]
    fn no_more_than_the_live_limit_of_threads_run_at_once() {
        let (release, wait) = mpsc::channel::<()>();
        let wait = Mutex::new(wait);
        let mut network = ScriptNetwork::new(Arc::new(move |wire: &Value, _| {
            let _ = wait.lock().unwrap().recv_timeout(Duration::from_secs(5));
            json!({"id":wire["id"],"status":204})
        }));
        let wires: Vec<_> = (0..6).map(|id| json!({"id":id,"method":"GET","url":"https://e/"})).collect();
        network.observe(&json!({"netRequests":wires}));
        assert!(network.collect().is_empty());
        assert_eq!(network.active.len(), MAX_LIVE_TRANSFERS);
        assert_eq!(network.requests.queue.len(), 6 - MAX_LIVE_TRANSFERS);
        for _ in 0..6 {
            release.send(()).unwrap();
        }
        assert_eq!(wait_for(&mut network, 6).len(), 6);
    }
}
