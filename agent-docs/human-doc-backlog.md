# Human-doc backlog

Human-facing docs (anything outside `agent-docs/` except `AGENTS.md`) that an
agent believes are stale or wrong. Agents may not fix these without a human
request (AGENTS.md §3.2). List: file, what's wrong, proposed text, date found.
Remove an entry once a human has had it applied.

(empty — all entries applied 2026-10-04 at the owner's request: README.md,
AGENTS.md goal 4, PLAN.md, line anchors, front-door pointers, `Atoms`.
The SAT crate's anchors in `src/mltl-sat/README.md` move while that crate
is edited; rerun `scripts/readme_links.py --fix`.)

- 2026-11-08, `README.md` "What's covered" table: add a row once the learner
  is verified, e.g. "Formula learning from labelled traces | (new) |
  [`src/mltl-learn`](src/mltl-learn/README.md) | started: monotonicity lemmas".
