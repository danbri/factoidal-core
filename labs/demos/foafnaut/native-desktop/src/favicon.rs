//! A tab holds the icon selected and prepared by Lean for its current document.

use std::error::Error;
use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll};
use std::time::{Duration, Instant};

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD;
use serde_json::{Value, json};

use crate::engine::{Engine, Session};
use crate::network;

type Fetch<'a> = Pin<Box<dyn Future<Output = Result<Vec<u8>, Box<dyn Error>>> + 'a>>;

pub enum Favicon<'a> {
    Selected(String),
    Loading(Fetch<'a>),
    Ready {
        bytes: Vec<u8>,
        scale: u32,
        prepared: Value,
    },
    Unavailable,
}

impl<'a> Favicon<'a> {
    pub fn selected(url: Option<String>, tabs: bool) -> Option<Self> {
        if tabs { url.map(Self::Selected) } else { None }
    }

    /// Start only after the owning tab's page has been presented.
    pub fn shown(&mut self, engine: &'a Engine, document: &str) {
        let Self::Selected(url) = self else {
            return;
        };
        let url = std::mem::take(url);
        let document = document.to_owned();
        *self = Self::Loading(Box::pin(async move {
            // The image effect belongs to this short-lived transfer session.
            // The engine's browser-wide cookie jar still serves its requests.
            let mut transfer = engine.session()?;
            let deadline = Instant::now() + Duration::from_secs(5);
            network::icon(&mut transfer, &url, &document, deadline).await
        }));
    }

    pub fn loading(&self) -> bool {
        matches!(self, Self::Loading(_))
    }

    pub fn prepared(&self) -> Option<&Value> {
        match self {
            Self::Ready { prepared, .. } => Some(prepared),
            _ => None,
        }
    }

    /// Apply the reply to the owner and reprepare for a new backing scale
    /// using the same admitted bytes. Dropping this state cancels its work.
    pub fn advance(
        &mut self,
        owner: &mut Session<'_>,
        scale: u32,
        context: &mut Context<'_>,
    ) -> bool {
        let (bytes, was_ready) = match self {
            Self::Loading(job) => match job.as_mut().poll(context) {
                Poll::Pending => return false,
                Poll::Ready(Ok(bytes)) => (bytes, false),
                Poll::Ready(Err(_)) => {
                    *self = Self::Unavailable;
                    return false;
                }
            },
            Self::Ready {
                bytes,
                scale: old_scale,
                ..
            } if scale != *old_scale => (std::mem::take(bytes), true),
            _ => return false,
        };
        let prepared = owner.call(
            "",
            &json!({"op":"iconPrepare","base64":STANDARD.encode(&bytes),"scale":scale}),
            [1, 1],
        );
        if let Ok(prepared) = prepared {
            *self = Self::Ready {
                bytes,
                scale,
                prepared,
            };
            true
        } else {
            *self = Self::Unavailable;
            was_ready
        }
    }
}
