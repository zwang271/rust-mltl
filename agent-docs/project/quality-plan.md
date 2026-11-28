# Quality plan (whole repo)

PLANNED, 2026-11-16. Owner's request: improve readability, duplication,
code quality, presentation and extensibility across the workspace; a
separate agent implements. Tasks: `quality-plan-tasks.md` (A, B) and
`quality-plan-tasks-proofs.md` (C, H, closing). Surveyed: all 11 crates,
`example/`, `scripts/`, tests, benchmarks, READMEs (44,567 lines of Rust).

## In-flight work (someone else's; do not disturb)
Uncommitted on 2026-11-16: `src/mltl-learn/` (untracked),
`agent-docs/modules/mltl-learn.md`, `project/martee-comparison.md`, and
modified `Cargo.toml`, `Cargo.lock`, `INDEX.md`, `decisions.md`,
`status.md`, `ideas.md`, `human-doc-backlog.md`. The implementer edits
nothing under `src/mltl-learn`, never reverts or reformats these files,
appends only (status lines, decision entries), and does the tasks marked
GATED (root `Cargo.toml`) only after that work is committed or its owner
agrees. `decisions.md` says "next: D56" while D57 exists: tell that
session, don't fix it silently.

## Baseline (run 2026-11-16, fresh target directory, tree as above)
| Check | Result |
|---|---|
| `scripts/verify.sh` (Verus 0.2026.09.27.3cf1832) | exit 0 in 9 min, 0 errors. Verified: propositional 44, mltl-core 162, mltl-eval 66, west 297, mltl-parse 226, formula_progression 90, mltl-sat 75, language_partitioning 220, r2u2 244, mltl-learn 10 (sum 1,434; vstd 2,059) |
| `cargo build --workspace --all-targets` | exit 0; 14 warnings, all in tests/benchmarks |
| `cargo test --workspace --release` | exit 0; 79 passed, 0 failed, 39 result lines. **CaDiCaL is not installed here, so the SAT end-to-end tests ran as "skipped"** |
| `cargo clippy --workspace --all-targets` | exit 0; 306 warning lines, about 290 inside erased verified code |
| `cargo fmt --all -- --check` | **fails**: 531 hunks in every crate (rustfmt was never applied) |
| `cargo doc --workspace --no-deps` | exit 0; 68 warnings (63 unresolved links) |
| `cd example && cargo run --release` | exit 0 (SAT step prints "CaDiCaL not found") |
| `python3 scripts/readme_links.py` | exit 0 |
| `TRUST` grep (below) | exactly 2 lines: `src/mltl-sat/src/solve.rs:263, 270` (TB1, TB2) |

`agent-docs/local-paths.md` (git-ignored) is missing on this machine;
recreate it with the Verus install directory before starting.

## Check blocks (referenced by the tasks)
`cargo-verus` must be on `PATH` (Rust 1.98.1 installed; verus-notes).
- `VERUS(c1, c2)`: `scripts/verify.sh -p c1 -p c2`; `VERUS()` =
  `scripts/verify.sh`. Pass = exit 0 and every printed line reads
  `verification results:: N verified, 0 errors` with N equal to the
  baseline, or to the number the task predicts. A cached crate prints
  only `Finished`; an edited crate and its dependents always re-verify.
  For proof of the whole state use a fresh directory:
  `CARGO_TARGET_DIR=$(mktemp -d) scripts/verify.sh` (9 min).
- `PLAIN`: `cargo build --workspace --all-targets && cargo test
  --workspace --release` (79 passed, 0 failed, plus any tests the task
  adds) and `cd example && cargo run --release` exits 0.
- `LINKS`: `python3 scripts/readme_links.py` exits 0 (`--fix` first
  after any edit to a linked `.rs` file; D37).
- `TRUST`: `grep -rnE 'assume\(|admit\(|external_body|verifier::external|assume_specification|uninterp' src --include=*.rs`
  prints exactly the two `solve.rs` lines.
Report only what was run (AGENTS §4); a count that differs from the
prediction is recorded with its reason, never smoothed over.

## Invariants
1. **Isabelle correspondence.** No spec definition or Isabelle-named
   lemma changes its body or statement. Moves and renames update the
   file/item columns of `correspondence/*.md` in the same task. Two
   look-alikes are different Isabelle definitions and stay separate:
   `wpd` (`src/r2u2/src/engine.rs:147`, base 0) and `wpd_mltl`
   (`src/language_partitioning/src/ext.rs:349`, base 1).
2. **Verified stays verified.** Every function verified at baseline is
   verified after each task (`VERUS` counts; deleted duplicates are the
   only decreases and are named in the task). No `requires`/`ensures`
   is weakened; `rlimit` is never raised.
3. **Trusted base does not grow** (`TRUST`; ledger TB1, TB2 only).
4. **Public API.** Stable: everything `src/mltl` exports and every item a
   README links. Other public items may move or be renamed when a task
   says so; the breaks (B1, B2, C1b, C4) are recorded in `decisions.md`
   at closing. Old module paths keep working where a re-export is cheap.
5. **Decisions that constrain this:** D1 and D37 (human docs, line links,
   `readme_links.py`), D2 (no machine paths), D15/D16/D19 (one `Mltl`,
   finite-set traces, `usize` atoms), D20 (spec/exec naming, Isabelle
   names kept, hence `#![allow(non_snake_case)]`), D22 (AFP semantics),
   D30 (page budget, plain words), D31/D32 (benchmark prototypes kept),
   D34 (trace type moves to mltl-core once shared; crate names kept),
   D35 (no derives on `Mltl`), D36 (owned variants), D45 (solver glue
   untrusted), D47/D51/D54 (front door shape and names), D48 (r2u2 proofs
   stay Isabelle-portable: named invariants, small lemmas), D57 (learner).

## Findings (ranked: payoff against risk)
- **F1 Verified helpers re-implemented per crate.** Executable
  `intervals_welldef` exists three times under three names:
  `src/r2u2/src/exec_engine.rs:533`, `src/west/src/fast_reg.rs:816`,
  `src/mltl-sat/src/table.rs:411`; the front door borrows r2u2's for WEST
  and SAT (`src/mltl/src/lib.rs:328, 558`). `max_nat` is defined in
  `src/mltl-core/src/properties.rs:52` and again in
  `src/r2u2/src/operators.rs:67`, so r2u2 writes
  `crate::operators::max_nat` 21 times (`engine.rs:154`).
- **F2 Computation length has no shared executable.** Verified copies at
  `src/west/src/exec.rs:1295` and `src/mltl-sat/src/table.rs:383`;
  unverified copies in `src/west/tests/{west.rs:56,fast.rs:27,proto.rs:18}`,
  `src/formula_progression/tests/progression.rs:20`,
  `src/west/benchmarks/{proto.rs:200,ablation/*.rs}`; none in mltl-core or
  the front door, although its docs promise "`complen(f)` long".
- **F3 Test scaffolding copied between crates.** The same generators in 8
  files (`Rng`: `src/mltl-eval/tests/eval_agree.rs:29`,
  `src/formula_progression/tests/progression.rs:53`,
  `src/mltl-parse/tests/errors.rs:88`; `Lcg`: `src/west/tests/fast.rs:46`,
  `src/r2u2/tests/monitor.rs:8`), `bx` 6 times, `num_vars` 6 times.
- **F4 One trace view, three spellings.** `trace_view`
  (`src/mltl-eval/src/trace.rs:16`), `numbered_trace`
  (`src/mltl-parse/src/atoms.rs:48`), and the closure written out four
  times in `src/r2u2/src/exec_engine.rs:742-756`. D34 already says where
  it belongs.
- **F5 CaDiCaL lookup written four times:** `src/mltl-sat/src/cadical.rs:48`,
  `src/mltl/src/lib.rs:561`, `src/mltl-sat/tests/solve.rs:5`,
  `src/mltl/tests/sat.rs:4`.
- **F6 Front-door repeats:** atom bound at `src/mltl/src/lib.rs:307, 469`;
  ASCII conversion at `:309, 336, 364`.
- **F7 Entry points sit at uneven depths.** Only mltl-eval re-exports its
  API (`src/mltl-eval/src/lib.rs:70-73`); users otherwise write
  `west::api::fast_reg_checked`, `r2u2::exec_engine::Monitor`,
  `formula_progression::extended::prog`, `mltl_sat::solve::solve`.
- **F8 Hand-written vector copies** where `v.clone()` verifies:
  `src/mltl-parse/src/parser.rs:82` (its twin `trace.rs:242` is already
  `v.clone()`), `src/language_partitioning/src/exec.rs:84`.
- **F9 `&Vec` parameters force whole-trace copies** in the front door:
  `src/r2u2/src/exec_engine.rs:738` and `src/mltl-parse/src/atoms.rs:699`
  cause `trace.to_vec()` at `src/mltl/src/lib.rs:581, 309`.
- **F10 Public items without a doc line:** mltl-core 78 of 167, r2u2 70
  of 285, mltl-parse 42 of 157, language_partitioning 31 of 216, west 25
  of 225, mltl-sat 24 of 70, formula_progression 18 of 77, propositional
  13 of 52. Count: `awk '/^\s*pub (open |closed )?(spec |proof )?fn /{t++;
  if (prev !~ /^\s*(\/\/\/|#\[)/) u++} NF{prev=$0} END{print u"/"t}'
  src/<crate>/src/*.rs`.
- **F11 Suffix drift for executable twins:** `_ex` (13, r2u2 only, e.g.
  `exec_engine.rs:363`), `_exec` (9: language_partitioning, west,
  mltl-sat), `check_welldef`; D20 names neither.
- **F12 No single "is everything still fine" command;** counts vanish on
  cached Verus runs; the trust ledger is checked by hand.
- **F13 Warning noise hides real ones:** see baseline (14 build warnings,
  63 dead doc links to erased spec items, e.g. `src/r2u2/src/ring_sim.rs`).
- **F14 `src/mltl-core/src/properties.rs` is 2,854 lines** holding two
  Isabelle theories (`MLTL_Properties.thy` to line 999,
  `MLTL_Properties_Extended.thy` from 1000) and the executable code (2730).
- **F15 Root README has no quick start, no build/test commands, no link
  to `example/`, no learner row** (`README.md:14-45`).
- **F16 Adding an algorithm has no map.** `project/architecture.md:1`
  still says "PROPOSED — nothing built yet"; the per-crate boilerplate
  (e.g. `src/mltl-core/src/lib.rs:15`, ten copies) is recorded nowhere.

## Task order (18 tasks and a closing run)
A1 check script, A2 CaDiCaL lookup, A3 front-door internals, A4 crate
roots, A5 doc lines, A6 warnings, A7 doc links, A8 architecture page;
B1 `intervals_welldef_exec`, B2 `complen_exec` + `mltl::complen`, B3
vector copies, B4 test kit (GATED); C1 trace view, C2 slices, C3
`max_nat`, C4 `_exec` suffix, C5 split `properties.rs`; H1 human docs;
closing run. A touches no proof text; B moves proof text unchanged; C
changes it and each task has its own Verus run and a revert rule.

## Human-facing docs (task H1; the owner sees the diff before any commit)
Root `README.md`:
1. New section "Quick start" after "Why": the eight-line code block of
   `src/mltl/README.md` (already a tested doc example), then one
   sentence: "A longer tour, as a separate project would use the library:
   [`example/`](example/) (`cd example && cargo run`)."
2. New section "Building and checking" before "Status": "`cargo test
   --workspace --release` runs the tests with stable Rust.
   [`scripts/verify.sh`](scripts/verify.sh) checks every proof (about
   ten minutes; needs Verus 0.2026.09.27 and Rust 1.98.1).
   [`scripts/check.sh`](scripts/check.sh) runs both and the link check.
   Satisfiability also needs the SAT solver CaDiCaL on the `PATH`."
3. "What's covered": add the learner row from `human-doc-backlog.md`
   (2026-11-08 entry), only once the learner is committed.
4. "Layout": add bullets for [`example/`](example/) ("a small project
   that uses the library from outside"), [`scripts/`](scripts/)
   ("proof and link checks") and `external/` ("other tools we benchmark
   against, as git submodules").
Crate READMEs (no prose rewrites):
5. `src/mltl/README.md`: one table row after `nnf`/`bnf`:
   "[`complen`] | [`complen_exec`]: the trace length after which nothing
   more can change the formula's truth" (after B2).
6. Link targets only, where code moved: line numbers by
   `readme_links.py --fix` after every task; file parts by hand after C1
   (two links in `src/mltl-eval/README.md`, lines 41 and 58) and C5 (11
   `properties.rs` links, listed in the task). Link text changes only
   for renamed items (C4: none are linked today; recheck).
7. New `src/mltl-testkit/README.md` (B4, AGENTS §3.2 exception).
Not proposed: shortening READMEs to §3.3's 40 lines (9 of 11 are longer,
`src/mltl-parse/README.md` is 184); the owner wrote them at that length.

## Out of scope or deferred
- **rustfmt/verusfmt over the tree** (531 hunks, proof files included):
  huge diff, collides with in-flight work; owner decision (Q14).
- **Licence and Cargo metadata** (`license`, `repository`, `publish`):
  no `LICENSE` file exists; owner decision (Q15).
- **CI** (build, tests, links; Verus needs a pinned toolchain): outside
  the repo's files, owner decision (Q16).
- **One error type for verified entry points** (today `Option`/`bool`
  with several causes, e.g. `src/west/src/api.rs:40`,
  `src/r2u2/src/exec_engine.rs:591, 619`): changes many `ensures`; the
  front door already maps them. Revisit with D44's stable entry points.
- **Merging west's `complen`** (precondition form, `exec.rs:1295`) into
  the core one: needs a "`None` means overflow" proof; small gain.
- **WEST ablation copies** (`src/west/benchmarks/ablation/*.rs`, three
  220-line variants of `proto.rs`): kept verbatim so committed benchmark
  numbers stay comparable (D31).
- **Benchmark drivers' ad-hoc parsers**
  (`src/mltl-eval/benchmarks/driver.rs:72`,
  `src/west/differential/driver.rs:9`): they read other tools' formats
  (D10: libmltl's unspaced `p0U[0,2]` is not our grammar).
- **Workspace-level path dependencies and lint tables:** root
  `Cargo.toml` is in-flight and the gain is small.
- **r2u2 public fields** (`exec_engine.rs:556`, "public so that specs can
  name them") → closed spec accessors: research-grade proof rework.
- **`src/mltl-learn`:** in-flight. Afterwards: its `complen` copies
  (`tests/signature.rs:116`) can use B2, its 3 doc-link warnings A7.
- **Crate names** `formula_progression`, `language_partitioning`: owner
  kept them (D34). **Housekeeping** of over-budget pages (`decisions.md`,
  `verus-notes.md`, `modules/r2u2.md`): its own pass (`status.md`).
