# Quality plan: tasks A and B

Ordered tasks for `quality-plan.md` (read that first: findings F1–F16,
invariants, the check blocks `PLAIN`, `VERUS(..)`, `LINKS`, `TRUST`, the
baseline). Do them in order, one at a time. After each: run its checks,
update the agent-docs pages it names, list it under "Uncommitted work" in
`status.md`. No commits unless the owner asks. Paths are relative to the
repo root; line numbers are as of 2026-11-16 (commit `6baa614` plus the
in-flight work) and move as you go, so find items by name.

**Never edit** `src/mltl-learn/**`, `agent-docs/modules/mltl-learn.md`,
`Cargo.lock` by hand, or reformat/revert anything in the in-flight files
(`quality-plan.md` "In-flight work"); in the in-flight agent-docs pages
(`status.md`, `decisions.md`, `INDEX.md`) append only. Tasks marked
**GATED** touch root `Cargo.toml` (and so `Cargo.lock`): do them only
after the learner work is committed or its owner agrees, and then change
only the lines named.

**Stop rule for proof tasks.** If Verus reports an error or rlimit after
a change: try once the fixes in `verification/verus-notes.md`
(`spinoff_prover`, small helper lemma, explicit `assert`). Never raise
`rlimit`, add `assume`/`admit`/`external_body`, or weaken a `requires`/
`ensures`. If it still fails, revert the task's edits (`git checkout --
<its files>`; none of them is an in-flight file), record the failure and
Verus output in this page under the task, and go on to the next task.

## A. Plain Rust and tooling (no proof text changes)

**A1. One check script (F12).** New `scripts/check.sh`: runs, in order,
`scripts/verify.sh "$@"`, `cargo build --workspace --all-targets`,
`cargo test --workspace --release`, `python3 scripts/readme_links.py`,
then the `TRUST` grep and fails unless it prints exactly the two
`solve.rs` lines. `set -euo pipefail`; with `--fresh` as first argument it
exports `CARGO_TARGET_DIR="$(mktemp -d)"` first so Verus prints every
crate's count. Checks: `bash -n scripts/check.sh`; `scripts/check.sh
--fresh` exits 0 with the baseline counts. Risk: none. Proofs: no.
Docs: `verus-notes.md` "Verify command" gets one line.

**A2. One CaDiCaL locator (F5).** `src/mltl-sat/src/cadical.rs` (outside
`verus!`): add `pub fn cadical_bin() -> String` (the `$CADICAL`-or-
`"cadical"` expression now at line 48) and `pub fn cadical_available() ->
bool` (`Command::new(cadical_bin()).arg("--version").output().is_ok()`).
Use them at `cadical.rs:48`, `src/mltl/src/lib.rs:561-564`,
`src/mltl-sat/tests/solve.rs:5-10`, `src/mltl/tests/sat.rs:4-7` (delete
both `have_cadical`). Checks: `PLAIN`; `VERUS(mltl-sat)` = 75. Risk: low.
Proofs: no (file is unverified glue behind TB1; ledger unchanged).

**A3. Front-door internals (F6).** `src/mltl/src/lib.rs`: add private
`fn atom_bound(trace: &[HashSet<usize>]) -> usize` for the expression
duplicated at lines 307 and 469; add private `fn ascii(bytes: Vec<u8>,
what: &str) -> String` for the three `String::from_utf8(..).expect(..)`
at 309, 336, 364. No public change. Checks: `PLAIN` (doc tests are the
regression test). Risk: none. Proofs: no.

**A4. Crate-root re-exports (F7).** Add `pub use` lines for **exec items
and types only** (a named `pub use` of a spec fn breaks `cargo build`,
verus-notes) to each `lib.rs`:
mltl-core `mltl::{Mltl, clone_mltl, eq_mltl}`, `properties::{convert_nnf,
convert_bnf}`; formula_progression `extended::{prog, prog_owned}`,
`algorithm::formula_progression`; language_partitioning `exec::{LP_mltl,
MltlExtExec}`, `splits::{with_width, with_compositions}`; west
`api::{fast_reg_checked, trace_to_text}`, `fast::Packed`; mltl-sat
`solve::{solve, Answer}`; r2u2 `exec_engine::{Monitor, monitor_trace}`,
`exec::ExVerdict`; propositional `lrat::check_lrat`. Then shorten the
paths in `src/mltl/src/lib.rs` and in each crate's `lib.rs` doc example.
Old paths keep working. Checks: `PLAIN`; `VERUS()` (all crates
re-verify, counts = baseline). Risk: low (name clash at a crate root
shows as a build error; drop that one re-export). Proofs: no.

**A5. Doc line on every public item (F10).** For each `pub` fn without a
`///` line (mltl-core 78, r2u2 70, mltl-parse 42, language_partitioning
31, west 25, mltl-sat 24, formula_progression 18, propositional 13; find
with the awk in `quality-plan.md` F10) add one line: the Isabelle name and
theory **copied from the crate's `correspondence/` table**, or "Helper,
not in Isabelle: <what it states>". Do not guess a correspondence; if the
table has no row, write the helper form and add the row. One crate per
sitting. Checks per crate: `VERUS(<crate>)` = baseline; `LINKS` with
`--fix` (lines shift). Risk: none to proofs (comments only); a wrong
Isabelle name is the real risk, hence the table rule. Proofs: no.

**A6. Warnings in plain-Rust files (F13).** Fix the 14 `cargo build
--workspace --all-targets` warnings (all in tests/benchmarks: unused
`decode` in `src/west/benchmarks/{proto.rs,ablation/*.rs}`, three unused
`mut`, two dead assignments) and the clippy warnings located in files
outside `verus!` (about 15: `*/tests`, `*/benchmarks/*.rs`,
`src/mltl-parse/src/report.rs`). Leave the roughly 290 clippy warnings
inside verified code alone: they are Verus idioms (`i = i + 1`, `&Vec`,
explicit derefs) seen after erasure. Add nothing to `[workspace.lints]`
(root `Cargo.toml` is in-flight). Checks: `PLAIN` with 0 build warnings
outside `src/mltl-learn`; benchmark output unchanged in kind (do not
change what is timed). Risk: low. Proofs: no.

**A7. Rustdoc links to erased items (F13).** `cargo doc --workspace
--no-deps` gives 68 warnings; 63 are intra-doc links such as
``[`cov_ub`]`` whose target is a spec/proof fn, erased in plain builds
(r2u2 54, mltl-parse 8, mltl-learn 3). In r2u2 and mltl-parse rewrite
each such link as plain code (`` `cov_ub` ``), or as a path link if the
target is an exec item; fix the one unclosed HTML tag and the one
public-to-private link. Checks: `cargo doc --workspace --no-deps` warns
only for `mltl-learn` (3); `VERUS(r2u2)`, `VERUS(mltl-parse)` = baseline.
Risk: none (comments). Proofs: no.

**A8. Real architecture page and new-crate checklist (F16).** Rewrite
`agent-docs/project/architecture.md` (now headed "PROPOSED — nothing
built yet") to the layout that exists: the crate dependency graph from
the manifests, what each crate exports at its root (after A4), and a
checklist for adding an algorithm crate: manifest block (`vstd.workspace`,
`[package.metadata.verus] verify = true`, `[lints] workspace = true`), the
`cfg_attr(not(verus_only), ..)` line, `lib.rs` doc example through the
front door, root `members`, front-door wrapper + its table row, crate
README (D37), `modules/` and `correspondence/` pages, root README row
(via the backlog). Keep under 80 lines. Checks: every path named exists.
Risk: none. Proofs: no.

## B. Verbatim moves of verified helpers (proof text moves, not changes)

**B1. `intervals_welldef_exec` in mltl-core (F1).** Add to the end of
`src/mltl-core/src/properties.rs` ("Executable" section) the function now
at `src/west/src/fast_reg.rs:815-829`, unchanged. Delete it there, delete
`intervals_welldef_ex` (`src/r2u2/src/exec_engine.rs:532-546`) and
`check_welldef` (`src/mltl-sat/src/table.rs:410-423`). Call sites:
`fast_reg.rs:780`, `exec_engine.rs:597`, `mltl-sat/src/encode.rs:1357`,
`src/mltl/src/lib.rs:328, 558, 578, 591` (now `mltl_core::properties::
intervals_welldef_exec`; an exec fn may be imported by name). Checks:
`VERUS(mltl-core, west, r2u2, mltl-sat)`: 0 errors; counts mltl-core +1,
the other three −1 each (record the real numbers); `PLAIN`; `LINKS --fix`.
Docs: `modules/mltl-core.md`, `modules/west.md:22`, `modules/mltl.md:47`,
`correspondence/mltl-sat.md:56`. Risk: low. Proofs: moved only.

**B2. `complen_exec` in mltl-core, `mltl::complen` (F2).** Move
`complen_exec` (`src/mltl-sat/src/table.rs:382-408`) unchanged to
`properties.rs` next to B1's function; fix `encode.rs:1361`. Add to the
front door `pub fn complen(f: &Formula) -> Result<usize, Error>`
(`TooLarge` on `None`) with a doc line and a doc test (`F[0,3] (p U[0,2]
q)` is 6). West's own `complen` (`src/west/src/exec.rs:1295`, different
contract: `requires bound_sum < usize::MAX`) stays; give it a doc line
pointing at the core one. Checks: `VERUS(mltl-core, mltl-sat)`, counts
+1/−1; `PLAIN`; `LINKS --fix`. Docs: as B1 plus `modules/mltl.md`.
Risk: low. Proofs: moved only.

**B3. Byte/usize vector copies (F8).** `src/mltl-parse/src/parser.rs:82`
`copy_vec`: replace the loop body by `v.clone()` (the private twin at
`src/mltl-parse/src/trace.rs:242` already verifies that way), delete the
twin and import `crate::parser::copy_vec` in `trace.rs`.
`src/language_partitioning/src/exec.rs:84` `clone_vec_usize`: body
`v.clone()`. Signatures and `ensures r@ == v@` unchanged. Checks:
`VERUS(mltl-parse)` (226 − 1), `VERUS(language_partitioning)` (220).
Risk: low; if `Vec<usize>::clone` does not give `r@ == v@`, keep that
loop. Proofs: yes, two bodies.

**B4. Shared test kit (F3). GATED.** New plain crate `src/mltl-testkit`
(`publish = false`, no `[package.metadata.verus]`, dependency: mltl-core
only; `README.md` per AGENTS §3.3, under 20 lines). Root `Cargo.toml`:
append `"src/mltl-testkit"` to `members`, nothing else. Contents, moved
from the tests: `Rng` (xorshift, `next`/`below`), `Lcg` (both `next`
shapes), `bx`, `p`, `tr`, `random_trace`, `complen` (calls
`complen_exec(..).unwrap()` from B2), `num_vars`. Replace the copies in
`src/mltl-eval/tests/eval_agree.rs:7-38`,
`src/formula_progression/tests/progression.rs:10-62`,
`src/west/tests/{west,fast,proto}.rs`, `src/r2u2/tests/monitor.rs:8-17`,
`src/language_partitioning/tests/partition.rs:9,121-130`,
`src/mltl-parse/tests/{errors,parse_examples}.rs` (`Rng` only), adding
`mltl-testkit = { path = "../mltl-testkit" }` under each crate's
`[dev-dependencies]`. **Keep every `random_formula`/`formula` generator
where it is** unless two are identical token for token
(`west/tests/fast.rs:56` and `west/tests/proto.rs:57` are): they draw
different distributions on purpose, and seeds must keep producing the
same inputs. Checks: `PLAIN` with the same test names and counts as the
baseline. Risk: low. Proofs: no.

Next: sections C (proof-touching refactors), H (human docs) and the
closing step are in `quality-plan-tasks-proofs.md`.
