import L4Factoidal.Net.NativeHttpCookies

/-!
# Web-use theorems of the transfer path: redirects, credentials, cookies, local addresses

Issue: https://github.com/danbri/factoidal-core/issues/1480 (section "Web use"). Every
navigation and subresource hop of the native browser is decided by `Net.PageFetch.onAnswer`
and `plan` (`Net.Navigation`, `Net.Subresource`); the native HTTP boundary adds the `Cookie`
field (`Net.NativeHttpCookies`). The host moves the bytes. These theorems are about those Lean
decisions; the host's transport is a tested assumption.

* Redirect limit (Fetch §4.4 "HTTP-redirect fetch", redirect count 20): `onAnswer_redirects`.
* Credentials on a redirect (Fetch §4.4): `afterRedirect_authorization` (an `Authorization`
  field leaves the request when the redirect leaves the origin) and `afterRedirect_method`
  (`POST` becomes `GET` on 301 and 302, any method but `GET` and `HEAD` on 303, with no body).
* Cookies (RFC 6265bis §5.8.3): `sent_matches`, `cookieValue_matches` and
  `navigationWire_cookies`: a cookie goes only to its own host, on a path that path-matches
  its path, and a `Secure` cookie never over `http`.
* Local and private addresses: `plan_public_target`, `onAnswer_public_address`.
-/

namespace L4Factoidal.Net.WebFetchTheorems

open L4Factoidal.WHATWG
open L4Factoidal.Net.PageFetch

/-! ## Redirect limit -/

private theorem emit_redirects {t t' : Transfer} {w w' : Wire} (h : emit t w = .send t' w') :
    t'.redirects = t.redirects := by
  rcases emit_cases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl

/-- Kind: lemma. Says: planning a hop does not change the redirect count. -/
theorem plan_redirects {t t' : Transfer} {w : Wire} (h : plan t = .send t' w) :
    t'.redirects = t.redirects := by
  replace h := plan_send_net h
  unfold planNet at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · dsimp only at h; have := emit_redirects h; exact this
        · dsimp only at h; have := emit_redirects h; exact this

/-- Kind: lemma. Says: following a redirect adds one to the redirect count. -/
theorem afterRedirect_redirects (t : Transfer) (status : Nat) (next : URL.Url) :
    (afterRedirect t status next).redirects = t.redirects + 1 := rfl

/-- Kind: policy theorem (Fetch §4.4 step 5: more than 20 redirects is a network error). Says:
every request that `onAnswer` sends keeps the redirect count of the transfer, or adds one to a
count that was below `maxRedirects` (20). So a transfer that starts at 0 never has a count above
20, and the request after a 20th redirect is the last one: the 21st redirect fails.
Does not say: that the count goes up on each redirect that is followed (it does,
`afterRedirect_redirects`, on the path the `#guard` in `Net.Navigation` runs), nor anything of
the Hub, where the browser that runs it follows redirects. -/
theorem onAnswer_redirects (t t' : Transfer) (a : Answer) (w : Wire) (h : onAnswer t a = .send t' w) :
    t'.redirects = t.redirects ∨ (t'.redirects = t.redirects + 1 ∧ t.redirects < maxRedirects) := by
  unfold onAnswer at h
  split at h
  · split at h
    · have := plan_redirects h; exact Or.inl this
    · split at h
      · have := plan_redirects h; exact Or.inl this
      · simp at h
  · split at h
    · simp at h
    · split at h
      · dsimp only at h; have := emit_redirects h; exact Or.inl this
      · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · split at h
                · simp at h
                · split at h
                  · simp at h
                  · rename_i hlimit
                    split at h
                    · simp at h
                    · split at h
                      · simp at h
                      · right
                        have := plan_redirects h
                        refine ⟨this, ?_⟩
                        simpa [Nat.not_le] using hlimit
          · simp at h

/-! ## Credentials and method on a redirect -/

/-- Kind: security theorem (Fetch §4.4 step 13: on a redirect to another origin, remove
`Authorization`). Says: when the redirect's target is not of the current URL's origin (or the
current URL does not parse), no field of the next hop's request list is named `Authorization`
in any letter case.
Does not say: anything of a redirect within one origin, where the field stays, nor of fields that
the host adds (it adds none in this path). -/
theorem afterRedirect_authorization (t : Transfer) (status : Nat) (next : URL.Url)
    (leaves : ∀ cur, URL.parseUrl t.url = some cur → cur.origin ≠ next.origin) :
    ∀ f ∈ (afterRedirect t status next).headers, lower f.1 ≠ "authorization" := by
  intro f hf
  unfold afterRedirect at hf
  dsimp only at hf
  cases hp : URL.parseUrl t.url with
  | none =>
    simp only [hp, if_true] at hf
    simpa using (List.mem_filter.mp hf).2
  | some cur =>
    have hne : (cur.origin != next.origin) = true := by simpa using leaves cur hp
    simp only [hp, hne, if_true] at hf
    simpa using (List.mem_filter.mp hf).2

/-- Kind: correctness theorem (Fetch §4.4 step 12). Says: after a redirect the method is `GET`
with no body when the status is 301 or 302 and the method was `POST`, or the status is 303 and
the method was neither `GET` nor `HEAD`; otherwise the method and body are kept.
Does not say: that the body-describing fields are removed (they are, `bodyHeader`). -/
theorem afterRedirect_method (t : Transfer) (status : Nat) (next : URL.Url) :
    let toGet := ((status == 301 || status == 302) && t.method == "POST") ||
      (status == 303 && !(t.method == "GET" || t.method == "HEAD"))
    (afterRedirect t status next).method = (if toGet then "GET" else t.method) ∧
      (afterRedirect t status next).body = (if toGet then none else t.body) := by
  exact ⟨rfl, rfl⟩

/-! ## Cookies -/

/-- Kind: privacy theorem (RFC 6265bis §5.8.3 step 1). Says: a cookie that a request to `site`
carries is stored for exactly `site`'s host (no `Domain` widening: narrower than the RFC), its
path path-matches the request path, it has not expired, and it is `Secure` only when the site is
secure.
Does not say: that the jar holds what a server set (`setFromHeader_keeps_host`). -/
theorem sent_matches (jar : Cookies.Jar) (site : Cookies.Site) (now : Nat) (ss : Bool) (c : Cookies.Cookie)
    (h : c ∈ Cookies.sentCookies jar site now ss) :
    c.host = site.host ∧ Cookies.pathMatch site.path c.path = true ∧
      Cookies.expired c now = false ∧ (c.secure = true → site.secure = true) := by
  unfold Cookies.sentCookies at h
  have h' := (List.mem_filter.mp ((List.mem_mergeSort).mp h)).2
  unfold Cookies.sent at h'
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h'
  obtain ⟨⟨⟨⟨hh, hp⟩, hs⟩, he⟩, -⟩ := h'
  refine ⟨hh, hp, he, fun hc => ?_⟩
  simpa [hc] using hs

/-- Kind: lemma. Says: the cookie site of a URL is secure exactly when the URL is `https`. -/
theorem cookieSite_secure (u : URL.Url) (site : Cookies.Site) (h : cookieSite u = some site) :
    site.secure = (u.scheme == "https") := by
  unfold cookieSite Cookies.siteOf at h
  split at h
  · dsimp only at h
    repeat' split at h
    all_goals first | (simp only [Option.some.injEq] at h; rw [← h]) | simp at h
  · simp at h

/-- Kind: privacy theorem (the `Cookie` field of a page-script or subresource hop). Says: the
`Cookie` value of a hop is built from cookies that `sent_matches` describes for the site of the
hop's URL; so over `http` it holds no `Secure` cookie.
Does not say: anything of the navigation path (`navigationWire_cookies`). -/
theorem cookieValue_matches (t : Transfer) (h : t.cookieValue ≠ "") :
    ∃ u site, URL.parseUrl t.url = some u ∧ cookieSite u = some site ∧
      site.secure = (u.scheme == "https") ∧
      t.cookieValue = Cookies.forRequest t.jar site t.now (t.site ≤ 1) := by
  unfold Transfer.cookieValue at h ⊢
  split
  · simp_all
  · cases hp : URL.parseUrl t.url with
    | none => simp [hp] at h
    | some u =>
      cases hs : cookieSite u with
      | none => simp [hp, hs] at h
      | some site =>
        refine ⟨u, site, rfl, hs, cookieSite_secure u site hs, ?_⟩
        simp [hs, Option.bind]

/-- Kind: lemma. Says: the site of a navigation URL is secure exactly when the URL is `https`,
and its path is the URL's path. -/
theorem siteOfUrl_spec (url : String) (site : Cookies.Site) (h : Cookies.siteOfUrl url = some site) :
    ∃ u, URL.parseUrl url none = some u ∧ site.secure = (u.scheme == "https") ∧ site.path = u.pathname := by
  unfold Cookies.siteOfUrl at h
  split at h
  · simp at h
  · rename_i u hu
    split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [Option.some.injEq] at h
        exact ⟨u, hu, by rw [← h], by rw [← h]⟩

/-- Kind: privacy theorem (the `Cookie` field of a native navigation hop; RFC 6265bis §5.8.3).
Says: the wire that the native HTTP boundary sends for a navigation hop is the policy's wire,
or that wire with one `Cookie` field added whose cookies are each for the hop URL's own host,
path-match its path, have not expired, and are `Secure` only when the URL is `https`.
Does not say: which same-site judgement the hop uses (`navigationSameSite`), nor that the host
sends the wire it is given. -/
theorem navigationWire_cookies (tab : Navigation.Table) (state : NativeHttpCookies.State) (id : Nat)
    (w : Wire) (out : Navigation.Out) (h : NativeHttpCookies.navigationWire tab state (.wire id w) = out) :
    out = .wire id w ∨
      ∃ site cookies, Cookies.siteOfUrl w.url = some site ∧
        out = .wire id { w with headers := w.headers ++ [("Cookie", Cookies.navHeader cookies)] } ∧
        ∀ c ∈ cookies, c.host = site.host ∧ Cookies.pathMatch site.path c.path = true ∧
          Cookies.expired c state.now = false ∧ (c.secure = true → site.secure = true) := by
  subst h
  simp only [NativeHttpCookies.navigationWire]
  split
  · exact Or.inl rfl
  · split
    · rename_i site _ hsite
      unfold NativeHttpCookies.cookieWire
      split
      · exact Or.inl rfl
      · refine Or.inr ⟨site, _, hsite, rfl, fun c hc => ?_⟩
        have hs := (List.mem_filter.mp (List.mem_mergeSort.mp hc)).2
        unfold Cookies.sentNav at hs
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs
        obtain ⟨⟨⟨⟨hh, hp⟩, hsec⟩, he⟩, -⟩ := hs
        exact ⟨hh, hp, he, fun hc => by simpa [hc] using hsec⟩
    · exact Or.inl rfl

/-! ## Local and private addresses -/

/-- The address rule of a wire for a page that is not local, as a proposition: the URL parses,
and the socket goes to its IP literal, or else to the wire's address, which is not
special-purpose. -/
def PublicAddress (w : Wire) (u : URL.Url) : Prop :=
  match addr? (lower u.hostname) with
  | some a => specialPurpose a = false
  | none => ∃ a, addr? w.address = some a ∧ specialPurpose a = false

private theorem reach_public (p : Page) (w : Wire) (hreach : wireReach p w = true)
    (hl : p.isLocal = false) (hc : p.hostCors = false) (ht : p.tor = false) (hr : w.resolve = false) :
    ∃ u, URL.parseUrl w.url = some u ∧ PublicAddress w u := by
  unfold wireReach directReach at hreach
  simp only [ht, Bool.false_eq_true, if_false, hr, hl, hc, Bool.false_or, Bool.and_eq_true] at hreach
  have hm := hreach.2
  cases hp : URL.parseUrl w.url with
  | none => simp [hp] at hm
  | some u =>
    refine ⟨u, rfl, ?_⟩
    simp only [hp] at hm
    unfold PublicAddress
    split
    · rename_i a ha
      simp only [ha, Bool.not_eq_true'] at hm
      exact hm
    · rename_i ha
      simp only [ha] at hm
      split at hm
      · rename_i a hw
        exact ⟨a, hw, by simpa using hm⟩
      · simp at hm

/-- Kind: security theorem (local and private addresses; the policy of `Net.PageFetch`). Says:
for a page that is not local, in direct mode, on a native host, every request that `onAnswer`
sends (a redirect hop, the request after a preflight or after name resolution) and that is not
resolve-only connects to an address that is not special-purpose (loopback, private, link-local
and the other IANA special-purpose ranges, `Egress.specialPurpose`): the URL's own IP literal, or
else the address the wire names.
Does not say: that the host connects to that address and no other (tested, not proved), nor
anything of a local page, which may reach local addresses by the policy. -/
theorem onAnswer_public_address (t t' : Transfer) (a : Answer) (w : Wire) (h : onAnswer t a = .send t' w)
    (hl : t.page.isLocal = false) (hc : t.page.hostCors = false) (ht : t.page.tor = false)
    (hr : w.resolve = false) :
    ∃ u, URL.parseUrl w.url = some u ∧ PublicAddress w u :=
  reach_public t.page w (onAnswer_reach t t' a w h) hl hc ht hr

/-- Kind: security theorem (local and private addresses, the first request). Says: for a page
that is not local, in direct mode, on a native host, every request that `plan` sends and that is
not resolve-only goes to a URL whose host is not local by its name (`localhost`, a `.localhost`
name or a special-purpose IP literal), and connects to an address that is not special-purpose.
Does not say: that the host connects to that address and no other (tested, not proved). -/
theorem plan_public_target (t t' : Transfer) (w : Wire) (h : plan t = .send t' w)
    (hl : t.page.isLocal = false) (hc : t.page.hostCors = false) (ht : t.page.tor = false)
    (hr : w.resolve = false) :
    ∃ u, URL.parseUrl w.url = some u ∧ privateHost u = false ∧ PublicAddress w u := by
  obtain ⟨hallowed, hurl, hreach, -⟩ := plan_send_allowed t t' w h
  obtain ⟨u, hu, hpub⟩ := reach_public t.page w hreach hl hc ht hr
  refine ⟨u, hu, ?_, hpub⟩
  unfold Transfer.allowed at hallowed
  rw [← hurl, hu] at hallowed
  unfold mayConnect at hallowed
  simp only [hl, Bool.false_and, Bool.or_false, Bool.and_eq_true, Bool.not_eq_true'] at hallowed
  exact hallowed.1.1.2

#print axioms onAnswer_redirects
#print axioms afterRedirect_authorization
#print axioms afterRedirect_method
#print axioms sent_matches
#print axioms cookieValue_matches
#print axioms navigationWire_cookies
#print axioms plan_public_target
#print axioms onAnswer_public_address

end L4Factoidal.Net.WebFetchTheorems
