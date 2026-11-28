# Status

Current state only. History is in git.

- **Verified:** `scripts/verify.sh` → mltl-core 162, mltl-eval 66,
  formula_progression 90, mltl-parse 226, language_partitioning 220,
  propositional 44, mltl-sat 75, west 297, r2u2 244, mltl-learn 10; 0 errors
  (Verus 0.2026.09.27.3cf1832, 2026-11-08, exit 0, ~7 min; mltl-core and
  mltl-learn from the cache of a `-p mltl-learn` run minutes earlier that
  same day). Runtime tests: `cargo test --workspace --release`
  (all pass 2026-11-11: 79 passed, 0 failed, with the uncommitted learner crate).
- **Toolchains:** Verus as above (needs rustup `1.98.1`); `1.85.1` for
  R2U2's pinned code; `stable` for everything else.
- **Last housekeeping:** 2026-10-03 (first pass). **Due now**: milestones 3
  (parser) and 5 (language partitioning) finished 2026-10-03, and
  `decisions.md` / `verus-notes.md` are over the size budget. Deferred so as
  not to collide with the parser session's commits.

| Component | State |
|---|---|
| mltl-core | All of `MLTL_Encoding`, `MLTL_Properties`, and the non-R2U2 parts of `MLTL_Properties_Extended` (incl. parse trees) verified; executable `convert_nnf`, `convert_bnf`, `clone_mltl`, `eq_mltl`. |
| mltl-eval | Top-down, bottom-up, and bit-row-trace bottom-up evaluators verified; benchmark suite. |
| formula progression | Done (D33–D36): AFP theory and the Extended theory's simplified `prog` fully verified, exec + runtime tests; benchmarked vs the Haskell export (about equal; faster with mimalloc; 66×+ vs the deployed API binary). |
| parser | Done: lexer, grammar, parser (sound + complete), printer (round trip), numbering (injective, truth-preserving), AFP binding examples, cargo-style error reports from the verified parser's stopping point (positions proved in bounds, wording tested); 142 verified. Shared atom table `Atoms` (2026-10-04). Traces (2026-10-05, D52): sets syntax and R2U2 CSV readers (sound + complete), printer with round trip, `Atoms` numbers new trace names; 226 verified. |
| language partitioning | Done (D38–D40): whole AFP entry verified (union, disjointness for all-ones compositions and for `k = 1`), exec `LP_mltl` with the theorems in its `ensures`, Isabelle examples as runtime tests; mltl_ext = core parse tree (now ported). Printing (`Codegen.thy`) waits for the verified printer. |
| SAT solver | VERIFIED 2026-10-04 (Verus 0.2026.09.27.3cf1832): `src/propositional` (44: AFP formulas/CNF, DIMACS model check, LRAT checker) and `src/mltl-sat` (75: fast translation + `soundness_fast_mltl_to_sat_root_complen`, hash-consed encoder, CNF ⟺ MLTL equisatisfiable, verified `solve` whose `ensures` is the end-to-end guarantee; a real CNF model always gives SAT). CaDiCaL runs through `run_solver` (empty contract, ledger TB1). 100 REU benchmark formulas: 5.5 s total, all agree with Z3. Open: slow translation and other theories (`correspondence/mltl-sat.md`). |
| WEST | VERIFIED 2026-10-04 (D43; Verus 0.2026.09.27.3cf1832): `src/west`, 297 verified, nothing trusted. Spec of `WEST_Algorithms`, `WEST_correct(_v2/_pad)`; faithful exec equal to the spec (identical to Isabelle's Haskell export on 1200 random formulas); fast packed `fast_reg` proved equivalent (matching traces, not Isabelle's list), as fast as the unverified prototype. Benchmarks (upstream's hard sets): finishes the most formulas in every set; 2–5× faster than upstream Rust/C++ and 5–12× than the faithful port by geometric mean, far more by total time on the heaviest sets. `modules/west.md`. |
| R2U2 | VERIFIED 2026-10-04 (D48, D49, D50; Verus 0.2026.09.27.3cf1832); queue sizes halved 2026-10-05 (D55, `half.rs`): crate `src/r2u2`, 244 verified, nothing trusted beyond vstd Vec/HashSet specs. The R2U2 algorithm as in Isabelle (history model, ring model with read pointers, executable `Monitor`), each proved equal to the next; soundness for every MLTL formula with a ≤ b and promptness within `wpd` (`Monitor::step` ensures); child queues `⌈(x + y)/2⌉ + 1` (D55: C2PO's size plus half of the extra a slower child needs; ≈ 1.19× C2PO's total, was 1.38× with D50's `max(wpd(operands) − bpd(child), 0) + 1`), NOT child and root 1. C2PO's own sizes are wrong (80/20000 random runs; far more with large intervals, spike `r2u2-sizing`). ~6.5× slower than `r2u2_core`, which is wrong on some formulas. `modules/r2u2.md`. Next: Isabelle port (`project/m8-isabelle-port.md`). |
| front door `src/mltl` | 2026-10-04 (D47): text-level API (plain Rust wrappers); split helpers `language_partitioning::splits` verified (220 total); parser-based doc examples in the first five crates' `lib.rs`. 2026-10-05: traces as text (`parse_trace`, `parse_csv`, `trace` from names, `unused` warning); WEST, SAT, R2U2 wrappers; `Context` API (D54: `parse_*`, `display`, `Parsed` keeps the typed text); `eval` uses the bit-row evaluator; text-based doc examples in every algorithm crate. Outside-user example: `example/`, a tour of every algorithm (own `[workspace]`, path dep on `src/mltl`; `cd example && cargo run`). |
| batched evaluator | Designed, shelved (D28). |
| learner `src/mltl-learn` | Started 2026-11-08 (D57): monotonicity lemmas and `weaker_sound` VERIFIED 2026-11-08 (Verus 0.2026.09.27.3cf1832, 10 verified, nothing trusted). Bottom-up search with root interval solving (plain Rust, answers rechecked by the verified evaluator; 7 tests pass), bench + gridworld + oracle examples (oracle: stdin line protocol exposing verified eval/progression to Python). `scripts/verify.sh -p mltl-learn` re-run after adding the search: 10 verified, 0 errors (exit 0, 2026-11-08); the search itself is outside `verus!`. `modules/mltl-learn.md`. |

## Uncommitted work

Agents commit only when asked, so list finished-but-uncommitted work here and
clear it on commit.

- 2026-10-15: agent context only: [Martee reference boundary](project/martee-comparison.md) and index entry. Selected crates compiled through an external adapter; evaluator/streaming comparison passed, no fresh Verus run or source changes. Full audit is in workspace context. Git status before these context edits was clean; the old README-uncommitted entry is superseded.
- 2026-11-08: new crate `src/mltl-learn` (Cargo.toml, lib.rs, monotone.rs, README.md), workspace member added in root `Cargo.toml`, agent-docs D57, `modules/mltl-learn.md`, INDEX, backlog entry. Verified 2026-11-08 (see module page). Later the same day: `sig.rs`, `search.rs`, `data.rs`, `tests/signature.rs`, `examples/{bench,gridworld}.rs`, `mltl` dependency in the crate's Cargo.toml, README search section. 2026-11-09: `examples/oracle.rs`; bench flags `--no-complen-cap`, `--ops`.
- 2026-11-17: quality plan (A1–A8, B1–B3, C1a, C1c, C2, C3, C5, H1; B4, C1b, C4 not done) uncommitted across `src/`, `scripts/`, `README.md`, the crate READMEs and agent-docs; tally in `project/quality-plan-tasks-proofs.md` "Progress". `scripts/check.sh --fresh` 2026-11-17 (Verus 0.2026.09.27.3cf1832): propositional 44, mltl-core 166 (baseline 162), mltl-eval 64 (66), west 296 (297), mltl-parse 224 (226), formula_progression 90, mltl-sat 73 (75), language_partitioning 219 (220), r2u2 243 (244), mltl-learn 10; 0 errors; moved items counted once, in mltl-core, and two loops became `v.clone()`. 80 tests passed (baseline 79); plain build warnings 0 (14); `cargo doc` warnings 3, all mltl-learn (68). check.sh stops at the link step only on `src/mltl-learn/README.md` (`semantics_mltl` L164 should be L166), left for the learner session.
- 2026-11-20: front-door `mltl::Monitor` (`src/mltl/src/lib.rs`) gets a `failed` flag: after the first `Err(TooLarge)` further `step` calls return the same error without calling r2u2 (audit finding 1; unverified code only). Unit test `monitor_failed_tests::step_after_error_returns_err`; `cargo test -p mltl`.
