# Martee comparison reference boundary

PARTIAL runtime/source observation (2026-10-15): owner selected this repo's
`src/r2u2` as the reference for an REU Martee audit, correcting an initial
selection of the patched upstream ROOT monitor. This repo was pulled and
already current at `6baa6141f6d5534ba5a4d3abaa6c2af2f134f16b`.

`exec_engine::Monitor` has no EOF/finalization method. Its guarantee is
correct emitted verdicts and worst-delay coverage, not final verdicts for
every finite suffix. For short traces, compare Martee's final acceptance to
`mltl-eval`'s finite-trace evaluators; distinguish a pending monitor root
from an incorrect verdict. The AFP equations evaluate subformulas on empty
suffixes beyond EOF and use classical negation (`!p` holds on empty).

A standalone adapter built the unchanged `mltl-parse`, `mltl-eval`, and
`r2u2` path dependencies with their pinned vstd. Across 245,651 input pairs,
both evaluators and an independent Python equation evaluator agreed; all
557,549 emitted suffix verdicts agreed too. These are runtime observations,
not a fresh Verus proof run. No crate source or proof assumptions changed.

Detailed audit and scripts live in the workspace agent context:
`agent_docs/projects/REU2026-martee-audit.md` and its linked resources.
The REU `automata-variants` implementation at `2e07d01…` was tested in all
four modes. It still differs at EOF, even after several TA bugs on main
were fixed. Shared-clock failures for repeated owners are outside the
paper's stated single-instance TA theorem restriction.

Follow-up runtime observation (2026-10-15): workspace report
`agent_docs/projects/REU2026-martee-nuxmv.md` records direct nuXmv 2.2.0
checks, including 1,186,094 finite-word outcomes and all supplied benchmark
formulas. The expanded generated corpus's 622,488 emitted monitor suffix
verdicts agree with both evaluators. Every supplied-corpus SAT witness was
also evaluator-checked. Benchmark `~` spelling required normalization to
`!` for this parser; other text was preserved for witness checks. No source
changes or fresh Verus run; standalone harnesses remain outside this repo.
