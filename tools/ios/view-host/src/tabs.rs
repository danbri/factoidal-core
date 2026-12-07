//! The tabs of one BubblePopView (issue 1473): one engine session for each tab, as on the
//! desktop. The engine decides each tab change (`tabControl`, `shellHit`, the link menu); this
//! module only keeps the tabs that are not shown. The shown tab's state stays in the view host.
//!
//! A tab opened in the background holds its destination until it is selected: it loads then.

/// A tab that is not shown: its kept state, or a destination that has not loaded.
pub(crate) enum Slot<T, D> {
    /// The tab shown now: its state is in the view host.
    Shown,
    Kept(T),
    /// Not loaded; None: the new tab page.
    Waiting(Option<D>),
}

pub(crate) struct Tabs<T, D> {
    slots: Vec<Slot<T, D>>,
    titles: Vec<String>,
    active: usize,
}

impl<T, D> Tabs<T, D> {
    pub(crate) fn new(title: &str) -> Self {
        Self { slots: vec![Slot::Shown], titles: vec![title.to_owned()], active: 0 }
    }

    pub(crate) fn active(&self) -> usize {
        self.active
    }

    pub(crate) fn count(&self) -> usize {
        self.slots.len()
    }

    /// The shell's `tabs` field: one object with a `title` for each tab.
    pub(crate) fn json(&self) -> serde_json::Value {
        serde_json::Value::Array(self.titles.iter().map(|title| serde_json::json!({"title":title})).collect())
    }

    pub(crate) fn titles(&self) -> &[String] {
        &self.titles
    }

    pub(crate) fn set_title(&mut self, title: &str) {
        title.clone_into(&mut self.titles[self.active]);
    }

    /// A new tab at the end, not shown, with `destination` (None: the new tab page).
    /// Answers its index.
    pub(crate) fn push(&mut self, destination: Option<D>, title: &str) -> usize {
        self.slots.push(Slot::Waiting(destination));
        self.titles.push(title.to_owned());
        self.slots.len() - 1
    }

    /// Takes the slot of tab `index` to show it. None for a bad index or the shown tab. The
    /// caller then gives the state of the tab shown until now to `keep_shown`.
    pub(crate) fn take(&mut self, index: usize) -> Option<Slot<T, D>> {
        if index >= self.slots.len() || index == self.active {
            return None;
        }
        Some(std::mem::replace(&mut self.slots[index], Slot::Shown))
    }

    /// Keeps `previous`, the state of the tab shown until now, and makes `index` (taken with
    /// `take`) the shown tab.
    pub(crate) fn keep_shown(&mut self, previous: T, index: usize) {
        self.slots[self.active] = Slot::Kept(previous);
        self.active = index;
    }

    /// Removes tab `index`, which is not the shown tab. Answers false for a bad index or the
    /// shown tab.
    pub(crate) fn remove(&mut self, index: usize) -> bool {
        if index >= self.slots.len() || index == self.active {
            return false;
        }
        self.slots.remove(index);
        self.titles.remove(index);
        if index < self.active {
            self.active -= 1;
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tabs_keep_the_hidden_state_and_remove_by_index() {
        let mut tabs: Tabs<&str, &str> = Tabs::new("a");
        assert_eq!(tabs.push(Some("https://b.test/"), "b"), 1);
        assert_eq!(tabs.push(None, "c"), 2);
        assert_eq!(tabs.count(), 3);
        assert!(tabs.take(0).is_none(), "the shown tab is not taken again");
        assert!(matches!(tabs.take(1), Some(Slot::Waiting(Some("https://b.test/")))));
        tabs.keep_shown("state a", 1);
        assert_eq!(tabs.active(), 1);
        tabs.set_title("b loaded");
        assert!(matches!(tabs.take(0), Some(Slot::Kept("state a"))));
        tabs.keep_shown("state b", 0);
        assert!(!tabs.remove(0), "the shown tab is not removed");
        assert!(tabs.remove(1));
        assert_eq!((tabs.active(), tabs.count()), (0, 2));
        assert!(tabs.take(1).is_some());
        tabs.keep_shown("state a2", 1);
        assert!(tabs.remove(0));
        assert_eq!(tabs.active(), 0);
        assert_eq!(tabs.titles(), ["c"]);
        assert_eq!(tabs.json(), serde_json::json!([{"title":"c"}]));
        assert!(tabs.take(7).is_none());
    }
}
