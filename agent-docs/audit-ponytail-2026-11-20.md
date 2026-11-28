# Architecture audit (ponytail method), 2026-11-20

**Summary**
1. Verdict: the architecture is sound. 11 crates is about right for Verus (each crate is a separate verification and caching unit), there is one formula type, one parser and one trace view, and the "duplicate" evaluators and WEST versions are deliberate (each is a recorded decision). No big restructuring pays off.
2. Top simplification 1: merge the three WEST ablation prototypes into `benchmarks/proto.rs` behind one switch (about 550 lines).
3. Top simplification 2: one shared test kit in place of 8 copied random generators and formula helpers (about 300 lines; this is the quality plan's gated B4).
4. Top simplification 3: drop formula_progression's leftover normal dependency on mltl-eval (one dependency edge, 3 lines). Plus one real defect: the front-door `Monitor` panics on the call after an error, although its docs say it "stops".
5. Estimated total: about 890 lines removable (almost all in benchmarks and tests), and 1 dependency edge. Verified code shrinks by fewer than 40 lines.

What this repo does: it gives verified Rust (Verus) versions of the Isabelle MLTL algorithms (evaluation, progression, partitioning, WEST, SAT, R2U2 monitoring, learning), with a plain-Rust front door `src/mltl` for text in and text out. Assumed load: one researcher running scripts, tests and benchmarks on one machine, with traces of up to millions of steps. No server and no concurrent users.

Respected, not re-raised: the decisions about one `Mltl` type, the top-down and bottom-up evaluators, keeping benchmark prototypes, the faithful and fast WEST, no derives on `Mltl`, and the front-door shape. Also respected: the quality pass of 2026-11-17 (uncommitted). The decisions waiting on the owner about renames are listed at the end, not raised again.

## Map (as built, checked with `cargo metadata --no-deps`)
- Normal dependencies: core → {eval, parse, partitioning, west, r2u2, sat}; eval → {progression, sat}; propositional → sat; front door `mltl` → all of them except propositional; learner → core and mltl.
- Every algorithm crate dev-depends on `mltl`, the front door, for its doc examples. That is a dev-dependency cycle, which Cargo allows. The cost is that building any crate's tests builds the whole workspace. This was decided on purpose (text-based doc examples), so it is not a finding.
- Rust lines: 44.8k in total. The largest crates are west (8.4k, about 1.4k of it benchmark prototypes), mltl-parse (7.6k), r2u2 (7.4k) and language_partitioning (5.6k). Most of this is proof.
- The crate split holds up:
  - propositional could fold into mltl-sat, its only user. But it has no MLTL dependency and its LRAT checker can be reused, so merging would save only a manifest and a README.
  - mltl-eval stays its own crate by a recorded decision.
  - Merging crates would make Verus re-verify more code on every edit. So the split should stay.

## Must fix

1. **Front-door `Monitor` panics on the step after an error** (`src/r2u2/src/exec_engine.rs:629,670`; caller `src/mltl/src/lib.rs:603-607`)
   - **What this is:** `Monitor::step` takes the node tree out (`self.tree.take().unwrap()`) and puts it back only on success.
   - **Problem:** When `step_ex` fails (an overflow, line 670), the tree stays `None`. The verified contract then no longer promises the invariant, so a Verus caller cannot step again. But the plain-Rust front door says "After an error the monitor stops". If a user calls `step` again after an `Err(TooLarge)`, the unwrap at line 629 panics. This needs an overflowing formula or time step, so it is rare, but the front door promises a clean error and gives a crash.
   - **Fix:** In the front door, keep a `failed: bool` in `mltl::Monitor`. Set it on the first `Err` and return `Err(TooLarge)` without calling r2u2 again. About 4 lines; no proof changes.
   - **If we skip it:** A long-running monitor crashes the host program, where the docs promise an error value.

## Should fix

2. **Three near-copies of the WEST prototype** (`src/west/benchmarks/ablation/{restart,quad,toplen}.rs`, 216 to 226 lines each, against `benchmarks/proto.rs`)
   - **What this is:** Each ablation copies the whole unverified prototype to change one design choice. `diff` shows only 23, 30 and 54 changed lines. `driver.rs:10-21` pulls in all four with `#[path]`.
   - **Problem:** The four files have to change together: `num_vars`, `complen`, `reg_nnf` and `decode` exist four times, and a fix in one silently leaves the other three wrong.
   - **Fix:** Keep one `proto.rs` with `struct Variant { restart: bool, toplen: bool, quad: bool }` checked at the three changed spots. The driver maps `proto_restart` and the others to a `Variant`. This keeps the prototypes (decisions D31 and D32), only not in four copies. About **-550 lines**.
   - **If we skip it:** Rerunning the ablations means maintaining four copies.

3. **Random generators and formula helpers copied across test files** (`Rng`/`Lcg` in 8 files, e.g. `src/mltl-eval/tests/eval_agree.rs:29`, `src/west/tests/fast.rs:46`, `src/r2u2/tests/monitor.rs:8`; `random_formula` ×6; `bx` ×6; `complen` ×5, e.g. `src/formula_progression/tests/progression.rs:20`, `src/west/tests/west.rs:56`; hand-written formula printers `fmt`/`show` in `src/west/tests/{west,proto}.rs`, `src/language_partitioning/tests/partition.rs:21`)
   - **What this is:** The quality plan's test-kit task (B4, gated on the learner work being committed).
   - **Problem:** The copies have already drifted (`depth: usize` against `u32`, `Rng` against `Lcg`). A wrong `complen` copy in a test would quietly make a property test weaker.
   - **Fix:** No new crate. Add one `#[doc(hidden)] pub mod testkit` to `src/mltl`, which every crate already dev-depends on, holding `Rng`, `random_formula`, `random_trace` and `bx`. Tests call `mltl::complen`, which exists now, and print with `Context::display` in place of their own printers. About **-300 lines**.
   - **If we skip it:** Every new property test copies the scaffolding again.

4. **formula_progression's normal dependency on mltl-eval is now only an alias** (`src/formula_progression/Cargo.toml:10`; uses at `src/formula_progression/src/algorithm.rs:9` and `src/formula_progression/src/extended.rs:14`)
   - **What this is:** Since the trace view moved to mltl-core (2026-11-17), the only thing progression's library takes from mltl-eval is `mltl_eval::trace::*`, which is a glob re-export of `mltl_core::trace`.
   - **Problem:** Because of this edge, any edit to mltl-eval makes Verus re-verify progression (90 functions), and the dependency graph overstates the coupling.
   - **Fix:** Import `mltl_core::trace::*` in the two files and move `mltl-eval` to `[dev-dependencies]`, since `tests/progression.rs` uses `mltl_eval`. 3 lines. It needs one Verus run of formula_progression. mltl-sat still needs mltl-eval for real (`solve.rs:13`, the model check), but its `use mltl_eval::trace::*` (`solve.rs:12`) can point at core too.
   - **If we skip it:** Only slower incremental verification; nothing breaks.

5. **CaDiCaL temp directory can be taken over on a shared machine** (`src/mltl-sat/src/cadical.rs:35-48`)
   - **What this is:** The CNF file goes into `/tmp/mltl-sat-<pid>-<n>`. That name is easy to guess, and `create_dir_all` succeeds when the directory already exists.
   - **Problem:** Another user on the machine can create the directory first with `in.cnf` as a symlink, and `File::create` then overwrites the file the link points at. The answers stay sound, because they are rechecked, so this is a safety risk only on multi-user hosts. Also, nothing limits how long CaDiCaL runs: a hard formula makes `mltl::sat` wait forever.
   - **Fix:** Use `std::fs::create_dir` (it fails if the directory exists) and return `Unknown` on failure. One word. Timeout: optional, `Command` plus a `wait_timeout` loop. Record it as a `shortcut:` if skipped.
   - **If we skip it:** Low risk on a single-user laptop.

## Nice to have

6. **A pass-through wrapper: `clone_vec_usize`** (`src/language_partitioning/src/exec.rs:85-90`, 36 call sites). Its body is just `v.clone()`, so it is a wrapper that only passes the call through. Write `d.clone()` at each site. About -8 lines, and `clone_ext` (`:104-123`) gets easier to read. Needs one Verus run.
7. **Element-by-element copy loops in r2u2's `Monitor`** (`src/r2u2/src/exec_engine.rs:639-652`: verdicts pushed one at a time; `:768-776`: the output copied one at a time). Like the quality plan's task B3: `self.out.append(&mut new_out)` and `out.clone()` both verify with vstd's `Vec` specs. About -20 lines; needs one Verus run of r2u2.
8. **`value_at` scans the verdicts linearly** (`src/mltl/src/lib.rs:623`). Verdict times increase, so `v.partition_point(|x| x.time < t)` gives the same answer in O(log n). A monitor that calls `value_at` every step does O(n²) work in total. One line.
9. **The monitor keeps every verdict forever** (`Monitor.out`, `src/r2u2/src/exec_engine.rs:550`). The internal queues are bounded, as proved, but the output list grows with the stream: one entry per value change, so up to 16 bytes per step. That is fine for benchmarks. For a monitor on an unbounded stream, a verified `drain_verdicts` with a ghost offset would be needed. Do not build it until someone actually runs an unbounded stream; record it as a known limit.
10. **Two separate `r2u2_core` benchmark drivers with two build methods** (`src/mltl-eval/benchmarks/r2u2_driver/`, a standing Cargo project, and `src/r2u2/benchmarks/r2u2_core_driver/main.rs`, which `run.py:64-76` copies into a project it generates). They measure different things (evaluation against monitoring), so keep both. But one build method, the standing project with two binaries, would remove the generated project and about 15 lines of `run.py`.

Left out: 4 smaller items (the benchmark-only infix parser in `src/mltl-eval/benchmarks/driver.rs:25-78`, which must accept libmltl's unspaced `p0U[0,2]` that the verified grammar reads as one name, so it is justified; the learner's own trace reader `src/mltl-learn/src/data.rs:9`, in-flight work for the learner session; the cleanup `run_cadical` skips when `File::create` fails; doc wording).

## Checked and found justified (no finding)
- **Formula types:** `Mltl<A>` is the only formula type. `MltlParseTree` (mltl-core) is the AFP's `mltl_ext`, which language partitioning and r2u2 need. propositional's `Formula` is propositional logic, not MLTL.
- **Parsers:** one verified lexer is shared by the formula parser and the trace parser. CSV is a different format and has its own verified reader. `numbering::number` and `Atoms::number` share `assign`. Prefix-notation parsers in `formula_progression/benchmarks/driver.rs` and `west/differential/driver.rs` read the Isabelle-Haskell export format for differential tests.
- **Evaluators:** top-down (the faithful one, used for the SAT model check and tests), bottom-up on sets, and bottom-up on bit rows. One generic `mltl_eval_bottom_up_on<T: AtomRead>` serves both bottom-up variants. All three are recorded decisions.
- **WEST:** the faithful `exec.rs` is needed for the Isabelle correspondence. The fast path (`fast`, `fast_reg`, `packed`, `packed_ops`, `bits`, `api`) is layered with no dead module. West's unchecked `complen` (`exec.rs:1302`) is correct under the `bound_sum` precondition it already has; switching to the checked `complen_exec` would add an unwrap proof, not remove code.
- **r2u2:** 17 modules form the refinement chain (history model, ring, executable). Every module is imported by at least one other. This is the decided structure that stays portable to Isabelle.
- **Front door:** the sealed `Show` trait and `Displayed` follow the decided `display` API. Its error mapping is consistent: every entry point checks intervals first.

## Waiting on the owner (noted, not new)
- The renames under question Q17: delete `numbered_trace` (`src/mltl-parse/src/atoms.rs:48`), and rename r2u2's `_ex` suffix to `_exec`.
- A related point for the same decision: the compatibility aliases from decision D58 have **no callers in this repo**. These are `r2u2::exec_engine::intervals_welldef_ex` (`:788`), `mltl_sat::table::check_welldef` (`:389`), `mltl_sat::table::complen_exec` (`:392`, which `encode.rs` reaches through the glob import), `west::fast_reg::intervals_welldef_exec` (`:819`) and `mltl_eval::trace` (`lib.rs:65`, 3 uses that items 4 and 5 would remove). They exist only for outside tools that may call the crates directly, which is the question Q17 asks. If the owner says no such tools exist, about 5 lines go.

## How useful codegraph was
Limited. The index has 429 functions out of several thousand, because tree-sitter does not look inside `verus! { ... }`, and that macro holds almost all of the code. `codegraph callers fast_reg_checked` answered "not found", and `query intervals_welldef_exec` found only `use` lines. It did help on plain Rust: the front door, benchmark drivers, tests and the learner. `explore` gave their source and callers in one call. `cycles` reported a cycle core → parse → mltl that is false: it comes from `mltl::` paths inside a doc block marked as text in `src/mltl-core/src/lib.rs:8`. Grep, `cargo metadata` and reading the files did most of the work. Teaching codegraph to parse `verus!` bodies as Rust would make it useful here.

Verdict: healthy. Fix item 1 first (4 lines), then items 4 and 2.
Lean: about -890 lines and -1 dependency edge possible; no external dependency to drop.
Not checked:
- Nothing was built, tested or verified (no builds were allowed). Line numbers are from the uncommitted tree of 2026-11-20.
- I did not read the proof bodies of mltl-parse, language_partitioning, west, r2u2 or mltl-sat beyond their entry points and module headers.
- Not read: `example/`, the Python benchmark scripts, the inside of the learner's search, and the external submodules.
- I did not test whether a real formula can trigger the overflow in item 1. The failure path itself is certain from the code.
