# mltl-learn

Learning MLTL formulas from example traces: given traces labelled good and
bad, find a small formula that is true on the good ones and false on the
bad ones. It replaces the older Python and C++ learner in the separate
`MLTL_Inference` project.

## Search

[`src/search.rs`](src/search.rs) builds formulas smallest first and keeps
only one formula per distinct behaviour on the sample traces (its truth on
every suffix of every trace), so it never builds on two formulas the data
can't tell apart. The first formula it finds that is true on every good
trace and false on every bad one is a smallest such formula. The search
itself is ordinary Rust; the answer is rechecked with the verified
evaluator before it is returned.

```
cargo run --release -p mltl-learn --example bench -- --max-size 6 DIR...
```

runs it on the `MLTL_Inference` benchmark folders.

## Monotonicity lemmas

[`src/monotone.rs`](src/monotone.rs): monotonicity lemmas the planned
search uses to skip interval choices it can rule out without checking.

- **Intervals.** `F[a,b] φ` gets weaker as its interval grows, and
  `G[a,b] φ` as its interval shrinks. `φ U[a,b] ψ` gets weaker as its upper
  bound grows and `φ R[a,b] ψ` as its upper bound shrinks. Until and release
  are not monotone in the lower bound.
- **Operands.** Each temporal operator preserves implication between its
  operands.
- **Whole formulas.** `weaker(f, g, true)` says `g` is `f` with every
  interval moved in a weakening direction (directions flip under negation).
  `weaker_sound` proves that then every trace satisfying `f` satisfies `g`.

These are new results (not in the Isabelle sources), stated over the AFP
semantics [`semantics_mltl`](../mltl-core/src/mltl.rs#L166). Verus checks
them (nothing assumed).

Agent context: [agent-docs/modules/mltl-learn.md](../../agent-docs/modules/mltl-learn.md).
