# mltl-learn

Formula learning from labelled traces (D57). Owner direction 2026-11-08:
bottom-up enumeration with observational equivalence (as in the LTLf
learners of Valizadeh–Fijalkow–Berger and Bolt), but with interval
monotonicity instead of enumerating every interval; contribution framed as
"discrete-time MLTL, proved in Verus" on top of prior parametric-STL/MTL
techniques. Owner also wants the lemmas in Isabelle later (PLANNED).
Workspace-level context (related work, motivation): workspace
`agent_docs/projects/MLTL_Inference.md`.

## State
- `src/monotone.rs`: **VERIFIED 2026-11-08** — `scripts/verify.sh -p mltl-learn`
  → 10 verified, 0 errors (Verus 0.2026.09.27.3cf1832, rustup 1.98.1; put
  `~/.local/verus/verus-x86-linux` on PATH). Passed as first written: no
  proof or spec changes were needed. Full `scripts/verify.sh` also exit 0
  the same day. Nothing trusted (grep: no assume/admit/external/uninterp).
- `src/sig.rs`, `src/search.rs`, `src/data.rs` (2026-11-08): bottom-up
  search, plain Rust, NOT verified (see "Search" below). `cargo test
  --release -p mltl-learn`: 4 tests pass 2026-11-08 (`tests/signature.rs`).

## Contents of `monotone.rs`
- Interval lemmas, per trace `pi`: `future_widen` (c ≤ a, b ≤ d),
  `global_narrow` (a ≤ c ≤ d ≤ b), `until_extend` (b ≤ d, same a),
  `release_shrink` (a ≤ d ≤ b, same a).
- Operand lemmas with hypothesis `suffix_implies(pi, p, q)` (p ⟹ q on every
  `drop(pi, i)`): `future_operand`, `global_operand`, `until_operand`,
  `release_operand`.
- `weaker(f, g, pos)`: same shape; leaves equal; Not flips `pos`; per
  operator the interval relation above (reversed when `!pos`); until and
  release require equal lower bounds. `weaker_sound(f, g, pos, pi)`, by
  induction on `f`: pos ⟹ (π ⊨ f ⟹ π ⊨ g); !pos ⟹ (π ⊨ g ⟹ π ⊨ f).
  Temporal cases: IH on every suffix via `assert forall ... by`, then the
  operand lemma, then the interval lemma.

## Semantic notes
- Until is not monotone in its lower bound either way. Raising: `true U[0,0] p`
  holds on `[{p}]`, `true U[1,1] p` does not. Lowering: on `[{}, {p}]`,
  `q U[1,1] p` holds (empty φ-range) but `q U[0,1] p` does not. Release is
  dual. Counterexamples not yet in Verus (would need concrete-trace proofs).
- Past-end suffixes (AFP `drop` gives `[]`) need no special care: every
  lemma quantifies over all `i`, including past the end.
- F's `pi.len() > a` guard and G's `pi.len() <= a` escape both move the
  right way when a moves in the weakening direction.

## Proof style choices (worked first time)
- Triggers on `drop(pi, i)`, never on `semantics_mltl(...)` (verus-notes
  gotcha). Witnesses via `choose` with the same shape as the spec body.
- Polarity flag instead of swapping arguments under Not, so `decreases f`
  suffices.

## Search (2026-11-08, plain Rust)
- **Signature** (`sig.rs`): for a formula, its truth on `drop(π, m)` for
  every sample trace π and `m < |π|`, plus one bit for `[]` (the same for
  every trace, since all past-end suffixes are `[]` in AFP semantics). One
  flat bit vector over all traces' positions + a final word for the empty
  bit. Exactness argument: every operator at `drop(π, m)` reads operands
  only at `drop(π, m+i)`, so equal signatures ⇒ interchangeable in any
  context on this sample. NOT proved in Verus (candidate future work: spec
  `sig_ok` like `bottom_up.rs`'s `sat_ok`).
- **Operators as word ops.** `rem_gt[k]` = positions with suffix length > k;
  `shift(v, i)` = value i steps later, empty bit past the end. For fixed
  operand(s) and lower bound `a`, all `b = a..=bound` incrementally:
  F accumulates OR of shifts; G AND; U keeps `pre` = φ on `[a,b)` and ORs
  `pre & ψ_b`; R keeps `q` = ψ on `[a,b]` and `ex` (j ≤ b-1). F/U guard
  `rem_gt[a]`, G/R escape `!rem_gt[a]`. Release `b-1` uses AFP's truncated
  `nat_sub`; the R[0,0] j=0 case is implied by the ψ part (checked by tests).
- **Search** (`search.rs`): sizes 1.. (node count); leaves True, False,
  atoms; unary Not/F/G of size n-1; binary And/Or (one order) and U/R (both
  orders) over size splits. Keep one formula per signature (FxHash-style
  hash + chained ids, signatures compared exactly). Stop at the first kept
  formula with 0 training errors (= a smallest consistent formula, given
  the operator set and interval bound), else return the fewest-errors
  formula seen. Interval bound defaults to the longest trace length: larger
  `b` or `a` changes nothing on the sample (exact saturation, not a
  heuristic). Limits: `max_size`, `max_formulas` (memory ≈ (positions/64+1)
  words per kept formula).
- **Trust:** `learn` rechecks the returned formula with `mltl::eval`
  (verified `mltl_eval_bottom_up_bits`) and errors out if the search's
  count differs. So the reported train errors are verified; minimality and
  completeness are NOT (they rest on the unverified signature code and
  enumeration). `data.rs` reader is unverified.
- **Tests** (`tests/signature.rs`): every kept formula's signature vs
  `mltl::eval` on every suffix and on `[]`, random 2-atom traces of length
  0..6 (incl. empty traces), sizes 3 / 4 (bound 3) / 3 (bound 9 > trace
  length); plus learning `G[0,2](p0 -> F[0,1]p1)` back from 80 labelled
  traces.
- **Bench runner:** `cargo run --release -p mltl-learn --example bench --
  --max-size N DIR...` on `research/MLTL_Inference/src/dataset/bench_*`
  (train on *_train, report test accuracy, and the verified error count of
  the dataset's `formula_scaled` on its own labels).
- **Root solving** (`Config::root_solve`, default on; 2026-11-08). Before
  storing size n, `root_level(n)` checks every size-n formula as the whole
  answer, from stored operands, without storing it; the largest size is
  never stored (store holds sizes < max). Temporal roots: per trace and
  lower bound a, one threshold on b (`Layout::th_*`; F,U true iff th ≤ b;
  G,R true iff b < th), so all b at once in O(traces) with early exit on the
  first failing positive (`solve_grow`/`solve_shrink`). This is where the
  interval monotonicity is used: thresholds exist because of `future_widen`,
  `global_narrow`, `until_extend`, `release_shrink` at position 0. Until:
  only the first ψ at/after a can witness (later ones need φ on a longer
  range); release: with g = first ¬ψ, h = first φ, always true if h < g,
  else true iff b < g. Past-end positions via `next_val` (returns L when the
  empty-suffix value matches). Not/And/Or roots via per-formula root
  vectors (truth on each whole trace, T bits). Effect on bench_g_simple
  (size 4): 13.1 s → 0.42 s, store 234k → 18k formulas, same answer.
  The verified lemmas are about the semantics; the threshold code itself
  is NOT verified (tested, and answers rechecked).
- Cross-check test `root_solving_matches_plain_search`: 11 targets × 4
  seeds, 120 random traces (len 0..7): root solving and store-everything
  agree on found/not-found and on the smallest size (17 cases at sizes 3–4,
  8 not found within 5; passed 2026-11-08).
- Store limit hit at size n with root solving: still root-checks n+1 over
  the partial store (sound, not guaranteed smallest; noted in `stopped`).
- Benchmarks before root solving (2026-11-08, max size 6, 4M store limit):
  bench_3var_future and bench_4var_impl hit the store limit at size 5
  after ~160 s each (55/58 train errors). Interval combinations explode
  with 3+ atoms.
- Not done yet: monotone pruning below the root (dominance between stored
  formulas), Boolean set cover, parallelism, interval cost in the size
  measure.

## Benchmarks, root solving (2026-11-08, max size 6, 15 min cap, 4M store)
Solved (0 train errors): f_simple `F[0,9](p0&p1)` 0.5 s; g_simple
`G[0,10](p0|p1)` 0.5 s; global_until `p1` (!, test acc 1.000: dataset
doesn't identify the target); neg_global `G[0,5]!p0`; nested `G[0,6]p1`;
nested_until `p0 U[0,3](p1 U[0,4]p2)` 318 s; release_disj
`!p0 R[0,7](p1|p2)` 328 s; temp_disj `F[0,6]p0`; triple_nest
`G[3,12]F[0,4]G[0,2]p0` 1 s; until `p0 U[0,5]p1`. Test acc 0.987–1.000.
Timed out: 3var_future, 4var_impl, bidir_response, implication,
tight_intervals. All targets have 0 label errors under the verified
evaluator. Raw table: rerun the bench example (not saved in repo).
- Since then: `Config::time_limit` (bench `--time-limit`), and `level`
  stores Boolean combinations before temporal ones. With a 60 s limit,
  3var_future returns a 55-error formula, implication `G[0,8]F[0,4]p1`
  (3 errors, test 0.960).
- Planned next (owner agreed 2026-11-08): complen ≤ shortest trace
  (`complen_property` guarantee) as pruning; U/R with b = 0 lowers complen
  of φ by 1 but is then ≡ ψ.

## Gridworld case study (`examples/gridworld.rs`, 2026-11-08)
Owner direction: learn temporal specs from successful vs failed RL runs,
starting easy (discrete) and moving to continuous envs; no real R2U2
telemetry exists. Slippery 7×7 grid (slip 20%), lava wall row 3 with a gap
at column 5, goal (6,6), horizon 40, tabular Q-learning with decaying ε,
3000 episodes. Early-warning task: first k steps (episodes ending within k
dropped), label = eventually reached goal. Atoms near_lava, progress,
bumped, crossed (outcome atoms deliberately excluded to avoid relearning
the label definition). Even/odd train/test split. Seed 1, max size 5,
60 s:
- k = 6: `G[2,4] F[0,1] near_lava`, train 0.735, test 0.712, majority 0.621.
- k = 10: `G[6,6] progress U[2,7] near_lava`, train 0.789, test 0.767,
  majority 0.528.
Reading: hugging the lava wall early = heading for the gap = success.
Limits: noisy labels, so no perfect formula exists; the fallback returns
the fewest-errors *stored* formula (root solving only looks for perfect
ones), so the largest size is never a candidate in this mode. Needed:
error-minimising root solving (thresholds already allow choosing the b with
fewest errors), and comparison against non-temporal baselines (e.g.
logistic regression on per-step counts) before claiming usefulness.

## Fewest-errors roots + complen cap (2026-11-08)
- `root_level` now keeps the fewest-errors candidate (`best_root`), not only
  perfect ones: `solve_min` = difference array of errors over b ∈ [a, hi],
  budget = best errors so far (exit every 16 traces when the lower bound
  reaches it), traces interleaved pos/neg (`Search::order`). Ties → smallest
  b; strict improvement only, so smaller formulas win ties.
- `Config::complen_cap` (default true): cap = shortest sample trace length;
  `emit` drops complen > cap; interval loops use hi = min(bound, cap −
  complen(operand)) (U/R operand complen = max(c(φ)−1, c(ψ))). Empty sample
  trace ⇒ cap 0 ⇒ nothing; `learn` errors out with that message. Tests with
  empty random traces set `complen_cap: false`.
- New tests (7 total, pass 2026-11-08): `complen_cap_respected` (fast/slow
  agree, answers' complen ≤ shortest), `noisy_min_errors_match_plain_search`
  (labels flipped every 7th/13th; fast and store-everything reach the same
  minimum errors at size 4).
- Speed: bench_g_simple 0.53 s → 0.05 s (cap prunes intervals).

## Existing-framework RL datasets (2026-11-08)
Owner: use existing frameworks, not hand-written envs; Python lives in
`research/MLTL_Inference/rl/` (`rollouts.py`, venv `~/.venvs/mltl-rl`
outside the repo because the Dockerfile `COPY . /app`s the repo and
`.dockerignore` only excludes a top-level `.venv`). gymnasium 1.4.0,
minigrid 3.2.0, sklearn 1.9.1. Tabular Q-learning, 4000 episodes, fixed
layout, early-warning prefix k, even/odd split; bench `--max-size 6
--time-limit 300`:

| env | k | learned | test | majority | logreg counts / flat |
|---|---|---|---|---|---|
| FrozenLake 4x4 slippery | 6 | `G[1,4] progress & G[2,5] bottom_half` | 0.754 | 0.753 | 0.751 / 0.752 |
| LavaCrossingS9N1 (max 60 steps) | 10 | `F[3,4] (G[0,2] progress \| G[4,5] progress)` | 0.828 | 0.606 | 0.843 / 0.839 |
| DoorKey-6x6 (max 120 steps) | 10 | `F[0,9] near_key \| F[3,3] bumped` | 0.857 | 0.820 | 0.863 / 0.861 |

FrozenLake 8x8: Q-learning never succeeded (0 positives), switched to 4x4.
Reading: formulas are readable and near the logistic-regression baselines,
but not better; FrozenLake outcomes are slip noise. DoorKey with k = 10 is
mostly before the key/door order matters (82% success). Lava/DoorKey hit
the 300 s limit at size 6.

## Using learned formulas to help RL (2026-11-09)
Owner asked: do all three (early termination, shield, transfer shaping),
install what is needed (SB3 2.9.2 + torch 2.15 CPU + box2d into
`~/.venvs/mltl-rl` via uv), try continuous envs. Code in
`research/MLTL_Inference/rl/` (README lists scripts). New here:
`examples/oracle.rs` (stdin protocol: `atoms`, `load`, `eval` = verified
`mltl::eval`, `start`/`step` = `mltl::progress` one step, T/F/? verdict);
bench `--no-complen-cap`, `--ops not,and,or,F,G,U,R`. Python `rl/bridge.py`
wraps both. Results are single runs of the stated seeds (no CIs).

- Shield (LavaCrossing): decision windows newest-first (lava_ahead/left/right,
  wall_ahead, action), 1454 fatal vs 5816 safe from 5 S9N1 layouts. Learned
  `lava_ahead & forward`, 0 errors, 0.01 s (exactly the true rule; MiniGrid
  is deterministic, so this is easy). Unseen layouts 100–105, 1500 eps,
  max 100 steps, means over 6: deaths 689/1286/1493 → 0 (S9N1/S9N3/S11N5);
  training success 0.47→0.82, 0.13→0.61, 0.00→0.24; greedy 1.00→1.00,
  0.33→0.83, 0.00→0.33.
- Early termination (DoorKey-8x8, max 300, k=30, 2000 eps): reference
  layouts 0–3 → `F[16,29] (has_key | near_key)` test 0.829 vs logreg-flat
  0.820, majority 0.731. Layouts 100–105, env steps to first greedy success,
  median over the 5 runs that succeeded: none 94k, formula 54k, logreg 56k,
  random 76k — SUPERSEDED (review): that median dropped layout 102, where
  the formula cut 88% and never learned; censored (never = ∞) medians are
  none 93.7k, formula 78.2k, logreg 56.1k, random 76.3k, and the "same
  rate" random control used the reference-set rate 0.32, not the realised
  0.04–0.88. Formula ≈ random cutting, worse than logreg. See controls.
- Shaping transfer (DoorKey 6x6 → 8x8/16x16): source episodes padded to 151
  steps with their last step (unpadded, learner found `G[150,150] false` =
  "episode shorter than the timeout"). Backward chain, size ≤ 3, ops
  `and,or,F` (with negation it picked `!F[114,149] bumped`; without F-only it
  picked `G[135,147] past_door`), accept if ≥ majority + 0.05: past_door ←
  door_open ← near_door; has_key was 0.910 vs 0.888 majority (rejected).
  Transfer rewrites every F interval to [0, max_steps]. Potential 0.2 ×
  subgoals reached (progression verdict T), monitor state in the Q key.
  4 layouts, 8x8 1000 eps / 16x16 1500 eps (max 1000 steps). 16x16 training
  success none 0.011 (greedy 0/4) vs learned 0.597 (4/4) vs hand
  (key, door, past door) 0.664 (4/4). 8x8 median env steps to 50% rolling
  success 87k / 57k / 50k (one layout, 103, slower with learned).
- Continuous (PPO, 10 chunks × 150 stochastic-policy episodes + 150 random):
  CartPole k=20 `G[2,17] !(falling_left R[0,2] push_right)` 0.622 (majority
  0.563, logreg atoms 0.669, gboost raw 0.640); Acrobot k=30
  `F[15,26] (swing_neg | G[0,3] torque_pos)` 0.742 (0.582 / 0.762 / 0.737);
  LunarLander k=50 `!F[0,12] main_engine` 0.664 (0.610 / 0.701 / 0.790).
  All three hit the 2M-formula store limit at size 3–4 (600 s): long
  prefixes are where the learner is now the bottleneck.

## Scaling to long prefixes (2026-11-09)
Owner: lift the store limit for long prefixes. Two `Config` additions:
- `prefix_merge` (default on, needs `complen_cap`): `emit` clears signature
  bits at positions > cap − complen(φ) before dedup. Argument (doc comment on
  `Store::emit`): inside any formula with complen ≤ cap, a subformula of
  complen c is only evaluated at offsets ≤ cap − c (F/G/U/R add b, or b − 1
  for U/R left operands, to complen exactly as to the offset), and every
  sample trace is ≥ cap long. Exact; masks precomputed (cap × stride words,
  skipped if > 64M words). Test `prefix_merge_matches_unmerged` (5 targets ×
  clean/noisy, size 5): same min errors and size as unmerged store-everything,
  never more kept formulas. 8 tests pass 2026-11-09.
  Review 2026-11-09: dedup compared signatures across complens; fixed so a
  kept formula only absorbs a new one if its complen is ≤ the new one's
  (masks depend on complen). New test `prefix_merge_fixed_length_few_traces`
  (fixed-length, few traces); 9 tests pass. Exactness argument now covers
  this case (reviewer re-derived the per-operator offsets).
  Effect on continuous datasets (600 s, heavily loaded machine, pre-fix): LunarLander
  previously hit 2M kept at size 3; merged kept 222k in 600 s (time-bound,
  same formula `!F[0,12] main_engine`). CartPole 1.13M, Acrobot 1.98M kept;
  same formulas as before.
- `coarse` (default 1 = complete): stored temporal subformulas only with
  a ≡ 0 and (b + 1) ≡ 0 mod coarse (or b = hi); root intervals still exact.
  Incomplete, opt-in speed lever. Bench `--coarse N`, `--no-prefix-merge`;
  bench prints `kept_by_size`.
- Later 2026-11-09 (full runs, loaded machine): `--coarse 5`, size 6:
  CartPole grid-exhausted (every grid formula ≤ 6; not a complete search)
  in 229 s, `G[12,18] !(pole_left | pole_right)` 0.641; Acrobot
  grid-exhausted in 443 s, 0.732; LunarLander 1800 s (size-5 grid exhausted,
  1.35M kept) `G[0,4] !(G[10,14] drifting U[0,19] main_engine)` 0.696 vs
  logreg 0.701 / gboost 0.790. Reading: more search helps only LunarLander;
  single small formulas plateau near logreg. (Pre-dedup-fix runs; outputs
  saved locally, untracked, in `MLTL_Inference/rl/data/learner_scaling/`.)

## Seeds and confidence intervals (2026-11-09)
`rl/stats.py`: bootstrap 95% CI over layouts, paired differences vs `none`.
Seed s ≠ 1 uses source layouts 1000s+500.. and targets 1000s.. (seed 1 kept
its original layouts; `layouts()` in shaping.py).
- Shield, 5 seeds × 6 layouts: every seed learned `lava_ahead & forward`.
  Deaths 0 everywhere (none: 724 / 1410 / 1480 mean). Training success
  diff +0.39 [0.29, 0.50] S9N1, +0.57 [0.47, 0.67] S9N3, +0.20 [0.10, 0.31]
  S11N5; greedy solve 0.77→1.00, 0.17→0.83, 0→0.37.
- Review caveats: 8x8 learned +0.075 has bootstrap CI excluding 0 but paired
  permutation p = 0.06 (marginal). 2 of 3 learned subgoals are hand subgoals;
  seed 2 learned 2 subgoals (max Φ 0.4 vs 0.6). Shaped conditions also put
  the monitor in the Q key — controls in `rl/shaping_controls.py`. Seed 2
  layouts much easier (16x16 none 0.35 vs 0.01/0.08). Stage intervals like
  `F[136,136] past_door` are artefacts of last-step padding (only the event
  matters; widened to [0, H]). Shield: deaths → 0 is by construction (exact
  propositional rule, deterministic env; window adds nothing temporal);
  shielded runs use 2–5× more env steps, and greedy was measured with the
  shield on — rerun with `greedy_no_shield` and success timing. Early-warning
  accuracies everywhere are in-distribution (episodes of the same runs);
  continuous datasets mix checkpoints (confound check added).
- DoorKey shaping, 3 seeds × 4 layouts. Chains: s1 near_door→door_open→
  past_door; s2 door_open→past_door; s3 = s1. 8x8 success 0.754 → learned
  0.830 (+0.075 [0.008, 0.141]) ≈ hand 0.829. 16x16 0.148 → learned 0.684
  (+0.536 [0.436, 0.634], permutation p = 0.0005); hand 0.694 — learned vs
  hand indistinguishable at n = 12 (not shown equal); greedy solved 4/12 → 11/12 (hand
  12/12). Seed 2 layouts easier (none 0.35 on 16x16).
- KeyCorridor (`rl/keycorridor.py`, seed 1, 4 layouts; source S3R1 2000
  eps/layout max 270, padded; chain size 4, coarse 5, 1500-trace subsample
  — the unsubsampled stage-0 learner was OOM-killed at 22 GB). Chain kept
  only `F[222,222] in_ball_room`; stage 1 `F[233,234] near_key` 0.971 vs
  majority 0.921 missed the +0.05 bar by 0.0003 (absolute margin is too
  strict at high majority; relative error reduction would accept it — not
  rerun, to avoid post-hoc tuning; owner decision). Training success
  none / learned / hand: S3R2 0.08 / 0.32 / 0.78; S3R3 0.12 / 0.32 / 0.79;
  S4R3 0.000 / 0.001 / 0.64. Hand = F has_key, F locked_open,
  F (near_ball & hands_empty). One subgoal is not enough on the big map.

## Review follow-up results (2026-11-09)
- Continuous checkpoint confound (`rl/data/cont2_*`, post-dedup-fix learner,
  `--coarse 5`): CartPole formula `G[15,17] !(pole_left | pole_right)` 0.653,
  logreg atoms 0.670, gboost raw 0.662, **chunk id alone 0.935**; last 3
  chunks: majority 1.00, formula 0.717, logreg 0.689. Acrobot
  `F[20,29] swing_pos | F[10,25] G[0,4] torque_pos` 0.733, logreg 0.748,
  **chunk id 0.909**; last 3 chunks majority 0.974, formula 0.892, logreg
  0.931. Conclusion: the mixed-checkpoint continuous datasets mostly encode
  which policy ran, not a within-episode early warning; earlier continuous
  numbers should not be read as early-warning evidence. A valid version
  needs a fixed (stochastic) policy with a non-trivial failure rate.
- Early-stop controls (`rl/data/early_stop/controls.json`). Censored medians
  (never = ∞, even n → mean of middle two): none 91.0k (6/6), formula 66.2k
  (5/6), logreg 46.1k (6/6), random@0.32 64.7k (6/6), random matched to the
  formula's realised per-layout cut rate 59.7k (5/6; also never learned on
  layout 102 at 88% cutting). So: cutting helps vs none, the formula adds
  nothing over equally-frequent random cuts, and 102's collapse is the cut
  rate, not the formula. Leave-one-layout-out (train 3 reference layouts,
  test the 4th): formula 0.755/0.900/0.840/0.758 vs logreg 0.734/0.854/
  0.818/0.739 vs majority 0.685/0.667/0.755/0.814 — formula ≥ logreg on all
  4 folds, > majority on 3/4 (formula re-learned per fold, mostly
  `F[16,29] (has_key | near_key)`).
- Shield v2 (`rl/data/shield_v2_s{1,2}`, 12 layouts/difficulty, logs each
  success's env step and greedy with the shield off). At equal env-step
  budget (min of the pair's totals) shielded runs get FEWER successes on
  S9N1 (mean 660 vs 705; fewer on 8/12 layouts) and S9N3 (79 vs 147; but
  5 more / 3 fewer / 4 tie), more on S11N5 (1 vs 0; 7/12). Unshielded
  episodes die fast and restart, so per-episode success overstated the
  benefit. Greedy with the shield removed at test time equals greedy with
  it (1.00 / 0.67 / 0.33 vs none 0.92 / 0.25 / 0.00) — the policy itself
  learned to avoid lava; but those are after equal *episodes*, not steps.
  Supported claim: zero training deaths + better final policy per episode
  budget; NOT faster learning per env step.
- Shaping controls, 16x16, seeds 1 and 3 (8 layouts, `rl/data/
  shaping_controls`): none 0.047, learned 0.605, hand 0.690, keyonly 0.047
  (monitor in Q key, no reward = none), potonly 0.012 (reward without
  monitor in the key fails), irrelevant (3 × `F bumped` subgoals) 0.098,
  learned with Φ unit 0.5 0.102 (collapses; 0.2 works). All controls vs
  learned p = 0.008 (exact sign-flip, n = 8). hand − learned +0.085
  [0.012, 0.172], p = 0.07. Reading: the effect needs both the right events
  and the monitor state in the Q key (product MDP, as for reward machines);
  it is sensitive to the potential scale (sweep 0.05/0.1 running).
- Fixed-policy continuous (`rl/data/cont_fixed_*`, 1600 episodes of one
  PPO checkpoint with 25–75% success): CartPole (40% success, k=20) formula
  `G[0,5] (!pole_left & F[0,14] pole_left)` 0.576 vs majority 0.578, logreg
  0.561, gboost 0.575; Acrobot (57%, k=30) `G[14,15] (!torque_pos |
  F[0,14] swing_neg)` 0.588 vs majority 0.554, logreg 0.553, gboost 0.576.
  Within one policy the first k steps carry almost no outcome signal for any
  method (formula +3 points on Acrobot only). `success_rate` in cont2_*/
  cont_fixed_* meta.json was wrong (read the chunk id; fixed in code).
- Potential sweep (`rl/data/shaping_phi`, same 8 layouts): learned subgoals
  with Φ unit 0.05 → 0.805, 0.1 → 0.771, 0.2 (main) → 0.605, 0.5 → 0.102
  training success (none 0.047); 0.05 and 0.1 beat 0.2 on all 8 layouts
  (p = 0.008), greedy 8/8. Hand subgoals were only run at 0.2 (0.690), so
  learned vs hand is not compared at a tuned scale — sweep hand too before
  claiming either way. The 0.2 in all main runs was an untuned choice.
- LunarLander rerun on the post-fix learner (`--coarse 5`, 1800 s,
  `rl/data/learner_scaling/coarse5_lunar_postfix.tsv`):
  `!(G[15,49] drifting | F[0,4] main_engine)` 0.708 (logreg atoms 0.701,
  gboost raw 0.790) — but this dataset has the checkpoint confound above.

### DoorKey shaping: tuned and held-out confirmation (2026-11-10)

Focus chosen by an opus subagent as the single most presentable result.
Design rule: terminal Φ = 0, so reaching the goal pays back Φ_max; keep
(#subgoals × unit) below the goal reward (≤ 1), else shaping collapses.

- Dev sweep (seeds 1, 3; 8 layouts each point; `rl/data/shaping_phi*`):
  learned 0.02/0.05/0.1/0.2/0.5 → 0.821/0.805/0.771/0.605/0.102; hand
  0.02/0.05/0.1/0.2 → 0.865/0.851/0.833/0.690; none 0.047. Pre-stated rule
  (argmax dev mean) picked Φ* = 0.02 for both — the grid edge, so the
  optimum may be lower. Irrelevant got learned's Φ* (0.02).
- Held-out (seeds 4–6, 12 new 16x16 layouts, chain relearned per seed,
  1500 episodes; `rl/data/confirm_s{4,5,6}/results_{none,shaped}.json`,
  `rl/data/confirm_stats.json`). Chains: s4 has_key → door_open →
  past_door; s5 near_key → has_key → door_open → past_door; s6 door_open →
  past_door. Training success: none 0.178 [0.06, 0.31]; learned 0.868
  [0.838, 0.889]; hand 0.881 [0.868, 0.893]; irrelevant 0.730 [0.668,
  0.789]. learned − none +0.69 [0.56, 0.81]; learned − hand −0.013
  [−0.034, −0.001], p = 0.11; learned − irrelevant +0.138 [0.093, 0.184]
  (all p = 0.0005 exact sign-flip, n = 12, unless stated). Greedy success
  1.0 for every shaped run, none 0.42. Steps to 50% (censored median):
  none ∞ (6/12 reached), irrelevant 367k, learned 170k, hand 154k.
- New caveat: the irrelevant control is far stronger at Φ 0.02 (0.73) than
  it was at 0.2 in dev (0.098), so most of the gain over none is generic
  shaping, not the right events. Likely mechanism (untested): after any
  event each step pays −(1−γ)Φ, which with Q init 0 acts as optimism-driven
  exploration, and the monitor bits enlarge the Q key. The subgoal-specific
  part is the +0.14 success and ~2.2× fewer steps to 50% over irrelevant.
  Cheap untested control: a constant per-step penalty, no monitor.
- Figures: `rl/figures/fig_phi.{png,pdf}` (dev sweep) and
  `rl/figures/fig_curves.{png,pdf}` (held-out success vs env steps, up to
  the shortest run ≈ 260k steps), made by `rl/fig_shaping.py`.

## Deferred: head-to-head benchmark (owner Nov 27)
Plan for comparing DSGE, beam search and bottom-up on ~110 targets with one cactus plot: [inference-benchmark-plan](../project/inference-benchmark-plan.md). Not started. Records that the old beam-vs-DSGE numbers select by test accuracy.
