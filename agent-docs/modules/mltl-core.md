# Module: mltl-core (`src/mltl-core`)

Shared MLTL foundation: syntax, semantics, properties. Isabelle mapping:
`../correspondence/mission-time-ltl.md`. Evaluators moved to `mltl-eval`
(`mltl-eval.md`, D31).

## Files
- `src/mltl.rs`: syntax (`Mltl<A>`, `implies_mltl`, `iff_mltl`,
  `atoms_mltl`), Isabelle-style helpers (`drop`, `nat_sub` and the drop
  lemmas), `semantics_mltl`, the `MLTL_Encoding.thy` examples.
- `src/properties.rs` (~1020 lines): all of `MLTL_Properties.thy`;
  `spinoff_prover` on `release_until_dual2` and
  `convert_nnf_preserves_semantics`. It ends with `pub use
  crate::properties_extended::*`, so `mltl_core::properties::*` still names
  everything below.
- `src/properties_extended.rs` (~1980 lines, split off 2026-11-17): the
  non-R2U2 parts of `MLTL_Properties_Extended.thy` (D17), including
  `mltl_eval_spec` + `mltl_eval_correct`, executable `convert_nnf` /
  `convert_bnf`, and the shared exec checks.
- `src/mltl.rs` also has exec `clone_mltl`, `eq_mltl` and spec `take` (D35).
- `src/mltl.rs` also has `size_mltl` (Isabelle's datatype `size`; D39).
- `src/trace.rs` (moved from mltl-eval 2026-11-17, D34): exec `Trace =
  [HashSet<usize>]`, spec `trace_view`, `lemma_suffix_clamp`, `clamp_pos`.
  mltl-eval re-exports it as `mltl_eval::trace`.
- `src/parse_tree.rs`: `MltlParseTree<A, B>` (formula with data at every
  node) and its section of `MLTL_Properties_Extended.thy` (D39). Used by
  language partitioning (data = compositions); meant for R2U2 state too.
- Shared exec checks at the end of `properties_extended.rs` (2026-11-17, D35):
  `intervals_welldef_exec` (was in west, r2u2 as `intervals_welldef_ex`, and
  mltl-sat as `check_welldef`) and `complen_exec` (was in mltl-sat). The old
  paths stay as `pub use` re-exports, so no caller broke.
- Exec `convert_nnf` / `convert_bnf` state their guarantees in `ensures`
  (normal form, same meaning, …; D37) and delegate the recursion to private
  `convert_nnf_unchecked` / `convert_bnf_unchecked`. `is_nnf` +
  `convert_nnf_is_nnf` added for this (not in Isabelle).
- `complen_property_via_atomics`: AFP's progression corollary, proved from
  `atomics_agree_semantics` (no progression).
- Crate: 154 VERIFIED (2026-10-03).

## Design
- One `Mltl<A>` for spec and exec, `usize` bounds (D15); spec traces
  `Seq<Set<A>>` (D16). No derives; verified `clone_mltl` / `eq_mltl`
  instead (D35).

## Proof patterns that worked
- Concrete examples: `reveal_with_fuel(semantics_mltl, depth)`; assert the
  witness instance before an existential.
- Quantifiers over suffixes: trigger on `drop(pi, k)`, never on
  `semantics_mltl(..)` (see verus-notes).
- Minimal witnesses: `lemma_first_failure` with a closure, instantiated via
  `assert forall .. by { assert(p(k)); }`.
- Induction with rewrites (NNF): `decreases depth_mltl(f)` + fuel 2;
  temporal cases prove the hypothesis on every suffix inside `assert forall`.
- Big case splits: one `assert(goal) by { .. }` per arm (avoids rlimit).
