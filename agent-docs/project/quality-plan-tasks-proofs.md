# Quality plan: proof-touching tasks, docs, closing

Continues `quality-plan-tasks.md` (its header rules apply here unchanged:
order, in-flight files, GATED, and the stop rule for proof tasks). Do
sections A and B first.

## C. Proof-touching refactors (one Verus run each; stop rule applies)

**C1. One trace view (F4, D34).** (a) `git mv` `src/mltl-eval/src/
trace.rs` to `src/mltl-core/src/trace.rs`; add `pub mod trace;` to
mltl-core; in mltl-eval replace the file by `pub mod trace { pub use
mltl_core::trace::*; }` so `mltl_eval::trace::*` and `mltl_eval::Trace`
still resolve. `VERUS(mltl-core, mltl-eval, formula_progression,
mltl-sat)`. (b) mltl-parse: delete `numbered_trace`
(`src/mltl-parse/src/atoms.rs:47-50`), use `trace_view` at its uses
(`grep -rn numbered_trace src`). `VERUS(mltl-parse)`. (c) r2u2: replace
the four inline `trace@.map_values(|s: HashSet<usize>| s@)` at
`src/r2u2/src/exec_engine.rs:742-756` by `trace_view(trace@)`.
`VERUS(r2u2)`. Each step is its own checkpoint; (b) and (c) are
independent. Docs: `modules/mltl-eval.md`, `modules/mltl-core.md`,
`trusted-base.md` (mltl-core now also names vstd's `HashSet` specs: same
trust, new location), D34 entry. `LINKS --fix`, and re-point by hand the
two links to `src/trace.rs` in `src/mltl-eval/README.md` (lines 41,
58). Risk: medium (spec text in `ensures` changes spelling, not
meaning). Proofs: yes.

**C2. Slices instead of `&Vec` at two entry points (F9).**
`monitor_trace(phi, trace: &Vec<HashSet<usize>>)`
(`src/r2u2/src/exec_engine.rs:738`) and `Atoms::print_trace(&self, t:
&Vec<HashSet<usize>>, n)` (`src/mltl-parse/src/atoms.rs:699`) take
`&[HashSet<usize>]` (`mltl_core::trace::Trace` after C1); then drop the
two `trace.to_vec()` copies at `src/mltl/src/lib.rs:309, 581`. `ensures`
unchanged (`trace@` is the same `Seq`). `VERUS(r2u2)`, `VERUS(mltl-parse)`
separately; `PLAIN`. Risk: medium; do the two functions independently.
Proofs: yes (signatures; bodies may need `trace.len()`/index lemmas).

**C3. One `max_nat`/`min_nat` (F1).** Move `min_nat`
(`src/r2u2/src/operators.rs:63-65`) next to `max_nat` in
`src/mltl-core/src/properties.rs:51`; delete both from `operators.rs`
(`:63-69`); add `use mltl_core::properties::*;` to `operators.rs`; replace
the 21 qualified `crate::operators::max_nat(`/`min_nat(` in r2u2
(`engine.rs`, `half.rs`, `until.rs`, `promptness.rs`, `ring_engine.rs`)
by the bare names. `VERUS(mltl-core, r2u2)`: r2u2 count 244 − 2 minus
B1's. Docs: `correspondence/r2u2.md:56`, `mission-time-ltl.md:67`.
Risk: medium (r2u2 has rlimit-sensitive lemmas). Proofs: yes.

**C4. `_ex` → `_exec` in r2u2 (F11, D20).** Rename, whole word, in
`src/r2u2/**`, `src/mltl/src/lib.rs`, `src/r2u2/tests/monitor.rs`:
`and_ex bpd_ex child_slots_ex convert_r2u2_form_ex init_ex load_ex not_ex
operands_wpd_ex step_ex until_ex update_ex wpd_ex` (not
`intervals_welldef_ex`, gone in B1; not `src/mltl-eval/src/bottom_up.rs`,
whose `_ex` hits are unrelated). `VERUS(r2u2)` count unchanged; `PLAIN`.
Docs: `modules/r2u2.md`, `correspondence/r2u2.md`, D20 gets "exec-only
twins of a spec that keeps its Isabelle name use the suffix `_exec`".
Risk: low-medium (mechanical, large diff). Proofs: names only.

**C5. Split `properties.rs` by Isabelle theory (F14).** `git mv`-style
split of `src/mltl-core/src/properties.rs` (2,854 lines): lines 1–999
(`MLTL_Properties.thy`) stay; lines 1000–2729
(`MLTL_Properties_Extended.thy`) and the executable conversions
(2730–end, plus B1/B2's functions) go to new
`src/mltl-core/src/properties_extended.rs` with the same `use` header.
End `properties.rs` with `pub use crate::properties_extended::*;` so all
43 files importing `mltl_core::properties::*` keep compiling; if the glob
re-export fails in a plain build, add the second `use` line to those
files instead. `VERUS()` all crates, counts = pre-task. Then fix the
links into `properties.rs` whose target moved (file part by hand, then
`LINKS --fix`): `src/mltl-core/README.md` (5), `src/mltl/README.md` (3),
`src/mltl-sat/README.md`, `src/mltl-eval/README.md`,
`src/mltl-parse/README.md` (1 each). Docs: `modules/mltl-core.md`,
`correspondence/mission-time-ltl.md` file column. Risk: medium-high
(solver context changes; two `spinoff_prover` proofs live in part 1). Do
last; skip under the stop rule without regret. Proofs: yes (moved).

## H. Human-facing docs (owner's prose; do last, as one reviewable diff)

**H1.** Apply exactly the edits in `quality-plan.md` "Human-facing docs",
nothing else; run `LINKS`; show the owner `git diff -- '*.md' ':!agent-docs'`
before anything is committed. Empty `human-doc-backlog.md` entries that
were applied. Risk: prose the owner cares about; hence the fixed list.

## Closing

Run `scripts/check.sh --fresh`; put the final per-crate counts beside the
baseline in `status.md`; record the deliberate API changes (B1, B2, C1b,
C4) in `decisions.md` as one entry; update `trusted-base.md` check date;
mark each task here done in one line (or failed, with the Verus output).

## Progress (2026-11-17)

- A1–A8 done. B1, B2, B3 done (old public names kept as `pub use`); B4 not done (GATED, root `Cargo.toml` in flight).
- C1a, C1c done; C1b not done (Q17). C2 done (one added `assert` in `atoms.rs`). C3 done. C4 not done (Q17). C5 done (`properties_extended.rs`, re-exported).
- H1 done without the learner row.
- Closing: `check.sh --fresh` all Verus crates 0 errors; counts and caveats in `status.md`; D58 in `decisions.md`.
