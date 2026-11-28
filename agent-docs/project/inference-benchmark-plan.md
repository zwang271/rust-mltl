# Inference benchmark plan (DEFERRED, owner Nov 27 2026)

Owner: "defer it, but record the plan for me later." Nothing built or run.
Goal: one plot for the prelim/paper comparing genetic search (DSGE, MLTL_Inference
`src/dsge`), beam search (MLTL_Inference `src/search`, C++) and bottom-up
enumeration (`src/mltl-learn`) on the same data, scored by the verified evaluator.

## Findings that shaped it
- No head-to-head exists yet (paper `research/Rust-MLTL-paper/main.tex:631` todo).
- Old comparison `MLTL_Inference/experiments/dsge_v2_vs_search.json` is NOT a fair
  held-out comparison: beam search "paper" mode orders its kept formulas by TEST
  accuracy (`src/search/src/main.cc:1176-1250`, JSON key `best_test_accuracy`, ~:458)
  and `experiments/benchmark_v2.py:78-79` takes the first as best. DSGE's selection
  not checked. Both scored with libmltl (end-of-trace bug, D22).
- Owner: beam search is not ours to fix. Run it as published in **deploy** mode
  (ranks by train accuracy) and score its answer ourselves.

## Targets (~110)
| tier | source | count |
|---|---|---|
| 0 | existing 15 `MLTL_Inference/src/dataset/bench_*` targets | 15 |
| 1 | real specs: WEST `experiments/verification/r2u2/benchmarks/` utm (28 distinct temporal shapes, e.g. `G[0,n](a∧b)`, `a→F[0,n]b`, `a→G[0,n]¬b`) + small fmsd17/rv14; bound constants instantiated at n∈{3 or 5, 10}; atoms renamed | ~60 |
| 2 | specification patterns (absence, existence, universality, response, precedence) × global/interval scopes, 2–4 atoms, size 3–9 (Flie-style) | ~25 |
| 3 | stress: boeing-wbs / nasa-atc specs with ≤3 atoms and ≤5 operators, bounds scaled ~1000→10 | ~10 |
Specs are c2po format: needs a c2po→MLTL converter. FRET requirement corpus (the
-36% operator result) would be a good extra source; not found on disk.

## Traces per target (same recipe for all)
- lengths uniform in [complen(target), 2·complen(target)]
- train 50 pos / 50 neg, test 500 / 500
- negatives: half random, half near-miss (one bit flip of a positive that then
  violates the target) so trivial formulas (e.g. `p1` for global_until) fail
- one distractor atom unused by the target

## Protocol
- same operators (¬ ∧ ∨ → F G U R), interval bound, 5 min per run, same machine
- beam: deploy mode; DSGE: 3 seeds, median; bottom-up: 1 run
- every returned formula re-scored with the verified evaluator
- solved = returned formula equivalent to the target, checked with the verified
  SAT crate (φ∧¬t and t∧¬φ both UNSAT). Caveat: SAT checks traces of one fixed
  length, so state "equivalent on traces of mission length".
- cost ≈ 110 targets × 5 runs × 5 min ≈ 46 CPU-h (~6 h on 8 cores)

## Plot (owner wants exactly one)
Cactus plot: x = time limit (log), y = targets solved (equivalent to target), one
line per method. Rejected alternative: bottom-up vs DSGE test-accuracy scatter.

## Where to build (proposed)
generator + equivalence checker in `src/mltl-learn` (Rust); run script in
`MLTL_Inference/experiments`.
