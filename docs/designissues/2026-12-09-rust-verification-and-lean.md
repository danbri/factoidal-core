# Rust verification and its connection to Lean and Rocq (2026-12-09)

Owner, 2026-12-09, verbatim: "Meanwhile, add some links regarding Rust verification and how to
integrate such into Lean and Rocq code. To what extent is it second class citizen, black box etc.,
vs doing everything in Lean (or Rocq)?"

This record is the coordinator's survey, not an owner decision. Sources were read on 2026-12-09;
items marked "not checked" come from search summaries only.

## 1. Three kinds of tool

| Kind | Tools | Where the proof lives | What Lean or Rocq sees |
|---|---|---|---|
| Translation to a proof assistant | Aeneas (with Charon), hax, coq-of-rust / rocq-of-rust | Lean, Rocq, F*, HOL4 | A functional model of the Rust code, made by an unverified translator |
| Foundational semantics of Rust in Rocq | RustBelt, RefinedRust (Iris) | Rocq | A model of Rust, safe and `unsafe`, with separation logic |
| Verifiers inside Rust | Verus (SMT), Creusot (Why3), Prusti (Viper), Kani (bounded model checking) | Rust source annotations | Nothing: a black box to Lean and Rocq |

### Translation tools

- Aeneas: Rust MIR, extracted by Charon to LLBC, then translated to a pure lambda calculus and
  written as Lean (also F*, Coq/Rocq, HOL4). Generated Lean files import the Aeneas library.
  Covers safe Rust (borrows become functional updates); `unsafe` is outside its subset. The Lean
  backend is less mature than the F* backend (arXiv 2605.30106, May 2026).
  https://github.com/AeneasVerif/aeneas
- hax (Cryspen): Rust to F* (stable), Rocq (experimental), ProVerif, SSProve, EasyCrypt; for Lean
  it uses Charon and Aeneas (`cargo hax into lean`). The May 2026 report names semantic gaps
  between hax output and Rust for some patterns. https://github.com/cryspen/hax,
  https://hax.cryspen.com/manual/, paper https://eprint.iacr.org/2025/142
- coq-of-rust (Formal Land; a `rocq-of-rust` repository now exists, relation not checked): a deep
  embedding of Rust THIR in Rocq; translates much code, output is verbose; AGPL translator, MIT
  Rocq library. https://github.com/formal-land
- leanfran (crate): `#[leanfran::model]` binds a Rust function to Lean specifications and checks
  them through Charon and Aeneas (not checked beyond its page). https://docs.rs/crate/leanfran/0.6.0
- Experience report: "A Rust-to-Lean Verification Pipeline with AI Provers" (arXiv 2605.30106):
  limits its work to pure functions with bounded loops; reports Lean toolchain drift between
  tools. https://arxiv.org/abs/2605.30106

### Foundational Rocq work

- RustBelt: the soundness of Rust's type system and of `unsafe` libraries, in Iris (Rocq).
  https://plv.mpi-sws.org/rustbelt/
- RefinedRust (PLDI 2024; OOPSLA 2026 follow-up): a refinement type system, proved sound in Rocq,
  for safe and `unsafe` Rust; verified a variant of `Vec`. Less automation than SMT tools.
  https://plv.mpi-sws.org/refinedrust, https://iris-project.org/pdfs/2024-pldi-refinedrust.pdf,
  https://iris-project.org/pdfs/2026-oopsla-refinedrust2.pdf
- VerusBelt (PLDI 2026): a foundation for Verus in Iris. https://iris-project.org/pdfs/2026-pldi-verusbelt.pdf

### Verifiers inside Rust

- Verus https://github.com/verus-lang/verus, Creusot https://github.com/creusot-rs/creusot,
  Prusti https://github.com/viperproject/prusti-dev, Kani https://github.com/model-checking/kani.

## 2. How a result reaches Lean code

There are two separate links, and each has its own trust.

1. Proof link: is the property proved of the code that runs? With a translation tool, the proof
   is about the model. The model is correct only if rustc's MIR, Charon and the translator keep
   the meaning; these are not verified end to end. The compiled binary also rests on rustc and
   LLVM. With Verus, Creusot, Prusti or Kani, the proof rests on the tool's encoding and its SMT
   solver or model checker, and Lean cannot see it.
2. Run-time link: how does Lean code call the Rust code? Through the C ABI: a Lean `@[extern]`
   declaration over a Rust `extern "C"` function. To the Lean kernel this function is opaque. The
   statement "this extern function behaves as the Aeneas model" is an assumption in Lean (an
   axiom, an `implemented_by`, or a named risk), never a theorem. This is the same position as
   HACL* (F* to C) in this repository today: the contract is stated in Lean and checked by
   differential tests (rule for C primitives: a Lean reference body and a differential test on
   every target, CLAUDE.md, owner 2026-10-12).

So with Aeneas, verified Rust is a first-class citizen for proofs (Lean theorems over the model,
which can use Lean specifications and lemmas), and a second-class citizen at run time (an opaque
foreign function joined to its model by an assumption). With an SMT verifier it is a black box to
Lean in both respects. With RefinedRust, Rocq has the strongest model, `unsafe` included, but the
run-time link to Rocq code is still a foreign call (Rocq extraction runs OCaml or, with CertiCoq,
C).

## 3. Against doing everything in Lean (or Rocq)

Everything in Lean: the code that runs and the code that the theorems are about are the same Lean
terms. The trusted base is the Lean kernel, the Lean compiler (Lean to C, not verified), the C
compiler and the Lean runtime, plus every `@[extern]` and `implemented_by`. There is no
translator between the proof and the code. The cost is speed and the size of the ecosystem: the
code that Lean generates is slower than tuned Rust for some work, and there are fewer libraries.

Rust plus Aeneas: Rust's speed and libraries; proofs in Lean; but two unverified links (the
translator, and the foreign call), and only safe Rust in the subset.

Rocq: RefinedRust and RustBelt cover `unsafe` Rust with mechanized foundations, which nothing in
Lean has today. Iris has a Lean port in progress (not checked).

## 4. For this repository

- Today's rule stands: protocol and browser logic in Lean; external code only as test oracles
  (Sophia: https://github.com/danbri/factoidal-core/issues/1563) or as approved primitives
  (HACL*, libcrux), each with a Lean contract and differential tests.
- The Rust host code (BubbleWrap, the iOS and Android view host) is not verified. Aeneas could
  give Lean models of its pure parts (frame policy, input bit handling) if a theorem is wanted
  there; the frame loop defect of 2026-12-09 (commit 35406141ea, a dropped flag) is the kind of
  property such a model could state. This is a proposal only.
