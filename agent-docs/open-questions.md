# Open questions

Ask the owner when a question blocks work; move answered items to
`decisions.md` (and delete here).

- **Q8 — Is C2PO (compiler) in scope**, e.g. its rewrite rules
  (in `passes.py`; `Rewrite_Rules_and_Proofs.thy` is not about them)? Owner 2026-10-04: interested, look at it
  only after R2U2 (`ideas.md`).
- **Q10 — Fork URLs** (D9). Owner to create forks of `R2U2/r2u2` and (if a
  fork rather than a branch is wanted for an owner-owned repo)
  `zwang271/WEST`, and give URLs. WEST no longer needs it (D43); R2U2
  needs it only for stage 2 (D48). Deferred by the owner (2026-10-02).
  Related: `ROOT/C_RUST_DIRECT_TEMPORAL_BUG.md` says `mltl.rs` was patched,
  but the submodule is clean at `f4ae1358` — ask where the patch went
  before stage 2.
- **Q14 — Run rustfmt (and verusfmt for proof code) over the tree?**
  `cargo fmt --check` differs in 531 places, in every crate (2026-11-16).
  One mechanical commit would fix it, but it rewrites most files, proof
  files included, and collides with any uncommitted work. Not part of the
  quality plan (`project/quality-plan.md`) unless the owner says so.
- **Q15 — Licence and Cargo metadata.** The repo has no `LICENSE` file and
  the manifests have no `license`/`repository`/`publish` fields. Which
  licence, and should crates be marked unpublishable for now?
- **Q16 — Continuous integration.** Want GitHub Actions for build, tests
  and the link check (and Verus, with its pinned toolchain)? Needs the
  owner's repository settings; `scripts/check.sh` is the local stand-in.
- **Q17 — Which names are stable?** The quality plan assumes: the `mltl`
  front door and every item a README links are stable; other public
  items may be moved or renamed with a recorded note (four such changes
  are planned: `quality-plan.md`, invariant 4). Object if deployed tools
  (D44) already call the algorithm crates directly.
