# Architecture (as built)

VERIFIED against the manifests 2026-11-17. Decisions behind it: D15–D20,
D31, D34, D35, D46, D47. Per-crate detail: `../modules/`.

## Crates and dependencies
Cargo workspace, root `Cargo.toml`, members `src/<crate>`. Normal
dependencies only (dev-dependencies: every algorithm crate uses `mltl`
for doc examples, some use `mltl-eval`/`mltl-parse` in tests):

```
mltl-core ─┬─ mltl-eval ── formula_progression
           ├─ mltl-parse
           ├─ language_partitioning
           ├─ west
           ├─ r2u2
           └─ mltl-sat ── (also propositional, mltl-eval)
(mltl-core also holds the trace view; mltl-eval::trace re-exports it)
propositional (no MLTL dependency)
mltl (front door, plain Rust) ── every crate above but propositional
mltl-learn ── mltl-core, mltl          (in-flight, D57)
```
`example/` is outside the workspace (own `[workspace]`, path dependency
on `src/mltl`), so it builds the way an outside project would.

## What each crate exports at its root
Exec items and types only; spec/proof fns stay in their modules (a named
`pub use` of a spec fn breaks `cargo build`, `verification/verus-notes.md`).
Module paths keep working.

| Crate | Root re-exports |
|---|---|
| mltl-core | `Mltl`, `clone_mltl`, `eq_mltl`, `convert_nnf`, `convert_bnf` |
| mltl-eval | `mltl_eval`, `mltl_eval_bottom_up`, `mltl_eval_bottom_up_bits`, `BitTrace`, `Trace` |
| formula_progression | `prog`, `prog_owned`, `formula_progression` |
| language_partitioning | `LP_mltl`, `MltlExtExec`, `with_width`, `with_compositions` |
| west | `fast_reg_checked`, `trace_to_text`, `Packed` |
| mltl-sat | `solve`, `Answer` |
| r2u2 | `Monitor`, `monitor_trace`, `ExVerdict` |
| propositional | `check_lrat` |
| mltl | the user API (`Context`, `eval`, `progress`, `partition`, `sat`, `monitor`, …) |

## Checklist: adding an algorithm crate
1. `src/<name>/Cargo.toml`: `version.workspace`, `edition.workspace`,
   `vstd.workspace = true`, `mltl-core = { path = "../mltl-core" }`,
   `[package.metadata.verus] verify = true`, `[lints] workspace = true`,
   dev-dependency `mltl = { path = "../mltl" }` for doc examples.
2. `src/<name>/src/lib.rs`: crate doc with a text-level example through
   the front door; the line
   `#![cfg_attr(not(verus_only), allow(unused_imports, unused_variables,
   dead_code, while_true, non_shorthand_field_patterns))]` (erased proof
   code looks unused); `#![allow(non_snake_case)]` if Isabelle names are
   kept (D20); `pub use` of the main exec entry points.
3. Root `Cargo.toml`: add `"src/<name>"` to `members`.
4. Reuse mltl-core: `Mltl`, `semantics_mltl`, `intervals_welldef`,
   `complen_mltl`, the trace view; do not copy helpers into the crate.
5. Front door `src/mltl/src/lib.rs`: one plain wrapper per verified entry
   point (text in, text out, D47), plus its row in `src/mltl/README.md`.
6. `src/<name>/README.md` (AGENTS §3.3; D37: link the main exec fn whose
   `ensures` states the guarantee); run `scripts/readme_links.py`.
7. agent-docs: `modules/<name>.md`, `correspondence/<theory>.md`,
   `status.md` row, `INDEX.md` module list, any trust in
   `verification/trusted-base.md`.
8. Root `README.md` "What's covered" row: via `human-doc-backlog.md`
   (owner edits human docs).
9. `scripts/check.sh` passes; record the new verified count in `status.md`.

## Cross-cutting design points (settled)
- Atoms: spec generic in `A`; exec `usize` (D19).
- Bounds: `usize`, read as `nat` in specs (D15).
- Traces: spec `Seq<Set<A>>`, exec `Vec<HashSet<usize>>` (D16, D19).
- Spec/exec pairs: `<name>_spec` plus exec `<name>` (D20).
- Shared exec helpers live in mltl-core (D35): `intervals_welldef_exec`,
  `complen_exec` (`properties_extended.rs`), and the trace view
  `trace_view` / `Trace` (`trace.rs`, moved from mltl-eval 2026-11-17, D34;
  `mltl_eval::trace` re-exports it). Old names stay as `pub use` aliases
  (D58).
