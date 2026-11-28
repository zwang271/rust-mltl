# rust-mltl

Verified, executable Rust for Mission-time Linear Temporal Logic (MLTL),
built with [Verus](https://github.com/verus-lang/verus).

## Why

Our MLTL algorithms are proved correct in Isabelle/HOL, but running them has
meant extracting SML/Haskell code, writing an unverified parser to feed it,
and conformance-testing against the real tools. This project instead puts the
proofs directly on fast Rust code — including, later, the real R2U2
monitor — so the code that runs is the code that is verified.

## Quick start

```rust
let mut cx = mltl::Context::new();
let f = cx.parse_formula("G[0,2] (request -> F[0,1] grant)")?;
let trace = cx.parse_trace("[{request}, {grant}, {}]")?;
let g = cx.parse_formula("F[0,2] grant")?;

mltl::eval(&f, &trace);                                    // true
cx.display(&mltl::nnf(&mltl::progress(&f, &trace[..1])));  // F[0,0] grant & G[0,1] (!request | F[0,1] grant)
mltl::partition(&g, 1, 1)?;                                // F[0,0] grant, G[0,0] !grant & F[1,1] grant, ...
cx.west(&g)?;                                              // "# grant\ns,s,1\ns,1,s\n1,s,s\n"
mltl::monitor(&f, &trace)?;                                // R2U2's verdicts, each proved right
mltl::sat(&f)?;                                            // Sat(a trace), Unsat or Unknown (needs CaDiCaL)
```

A longer tour, as a separate project would use the library:
[`example/`](example/) (`cd example && cargo run`).

## What's covered

| Component | Isabelle source | Crate | State |
|---|---|---|---|
| MLTL syntax & semantics (shared core) | AFP `Mission_Time_LTL` | [`src/mltl-core`](src/mltl-core/README.md) | done |
| Verified evaluators | (new) | [`src/mltl-eval`](src/mltl-eval/README.md) | done |
| Verified parser and printer for MLTL formulas | (new) | [`src/mltl-parse`](src/mltl-parse/README.md) | done |
| Formula progression | AFP `Mission_Time_LTL_Formula_Progression` | [`src/formula_progression`](src/formula_progression/README.md) | done |
| Language partitioning | AFP `Mission_Time_LTL_Language_Partition` | [`src/language_partitioning`](src/language_partitioning/README.md) | done |
| WEST (MLTL → regular expressions) | AFP `Mission_Time_LTL_to_Regular_Expression` | [`src/west`](src/west/README.md) | done: faithful port, plus a fast version proved equivalent |
| MLTL SAT solver | verified, unpublished | [`src/mltl-sat`](src/mltl-sat/README.md), [`src/propositional`](src/propositional/README.md) | verified translation; CaDiCaL answers checked (LRAT for UNSAT) |
| R2U2 runtime monitor | `MLTL_R2U2-` repo, `isabelle/` (in progress) | [`src/r2u2`](src/r2u2/README.md) | done for R2U2's algorithm: verdicts proved correct and on time, with bounded queues; found a case where `r2u2_core` is wrong. The real `r2u2_core` source is not verified yet |

[`src/mltl`](src/mltl/README.md) is the one crate to import for text-level
use (formulas and traces as text in, results as text out); it covers
every algorithm above.

## Layout

- [`src/`](src/) — Rust code and Verus proofs. Each module folder has a short
  `README.md` explaining what it does and which Isabelle theory it follows.
- [`agent-docs/`](agent-docs/) — working notes maintained by AI coding agents. Not intended
  for human reading.
- [`example/`](example/) — a small project that uses the library from outside.
- [`scripts/`](scripts/) — proof and link checks.
- [`external/`](external/) — other tools we benchmark against, as git submodules.
- [`AGENTS.md`](AGENTS.md) — rules for AI agents working in this folder.

## Building and checking

`cargo test --workspace --release` runs the tests with stable Rust.
[`scripts/verify.sh`](scripts/verify.sh) checks every proof (about
ten minutes; needs Verus 0.2026.09.27 and Rust 1.98.1).
[`scripts/check.sh`](scripts/check.sh) runs both and the link check.
Satisfiability also needs the SAT solver CaDiCaL on the `PATH`.

## Status

Everything above is proved in Verus, and nothing is assumed without proof
(for R2U2: our implementation of its algorithm, not `r2u2_core` itself).
Not verified, but not trusted either: CaDiCaL and its glue (verified code
checks every answer) and the text wrappers in [`src/mltl`](src/mltl/).
To check the proofs: [`scripts/verify.sh`](scripts/verify.sh).
