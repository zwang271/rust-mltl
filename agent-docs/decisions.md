# Decisions

What is currently decided, grouped by topic, with the reason. This is a
register, not a log: when a decision changes, edit the entry; delete entries
that no longer matter (git keeps the history). Each entry is a few lines:
the decision, why, and what it means for future work. IDs are stable anchors
for cross-references; give new entries the next free number (next: D56).

## Repository, docs and process

- **D1 — Who owns which docs.** `agent-docs/` belongs to agents. Every other
  Markdown file is for humans and is edited only when the owner asks; stale
  ones go to `human-doc-backlog.md`. `src/**/README.md` are short human
  pages that point into `agent-docs/`. `AGENTS.md` (rules) and `agent-docs/`
  are committed; `CLAUDE.md` (a one-line `@AGENTS.md` shim) and `PLAN.md`
  (the owner annotates it inline: read the comments, never overwrite them)
  are git-ignored. Agents maintain `.gitignore`.
- **D2 — Where agents may write.** Only inside this repo. Everything outside
  (the `MLTL_R2U2-` repo, AFP, the REU repo) is read-only reference.
  Third-party code we build against lives as git submodules under
  `external/`, also read-only. No machine-specific facts in anything committed (owner, 2026-10-03):
  no paths, user names or hardware. Use the `REPO`/`ROOT`/`AFP`/`REU`
  placeholders from `project/sources.md`; where they point on this machine,
  and other local facts, go in the git-ignored `local-paths.md`.
- **D7 — History lives in git.** No changelogs or conversation logs anywhere.
  Commit messages say what changed and why. Write dates only for decisions,
  observations of external state, and verification results (with the Verus
  version).
- **D8 — Commit identity.** Agent commits: author `Claude Code (agent)
  <noreply@anthropic.com>`, trailer `Agent: Claude Code (<model id>)`,
  committer = the owner (agents commit only when asked). Find them with
  `git log --author='(agent)'`.
- **D37 — READMEs lead to the guarantee** (owner, 2026-10-03). Each crate
  README links (file#Lline) to the main exec function, whose `ensures`
  states the correctness property itself, not just `r == <name>_spec(..)`.
  Beyond that it links only the definitions and lemmas needed to read that
  guarantee (semantics, terms in the statement, the main theorems). Line
  anchors rot: after editing any linked file run `scripts/readme_links.py`
  (`--fix` repairs line numbers). Done for formula_progression, mltl-core
  and mltl-eval (2026-10-03).
  **Every file reference is a link** (owner: "basic courtesy"): in every
  human doc (all `*.md` outside agent-docs/, plus `AGENTS.md`, `PLAN.md`),
  any mention of a file or directory in the repo is a relative link,
  including "Agent context" lines; a directory needs one link per doc.
  `scripts/readme_links.py` (no args) checks line links, dead relative
  links and unlinked file references. Run it before finishing any task that
  touches docs or linked code.
- **D30 — Keep agent-docs small, plain and current; talk to the owner in
  plain words.** Owner's attention is the bottleneck. agent-docs records only
  what a future agent needs: current state, decisions with reasons, hard-won
  technical knowledge. It does not record conversations or who said what.
  No private jargon: plain words, plus the IDs above as cross-references
  only. Never use IDs or agent-docs terms when talking to the owner or in
  human docs. Housekeeping runs on a fixed cadence (see `INDEX.md`
  "Housekeeping").
- **D47 — Usability: one front-door crate; splits by helpers, not syntax**
  (owner, 2026-10-04). `src/mltl` (plain Rust) is the one crate users
  import: text in, text out, each fn wrapping one verified fn. The
  algorithm crates stay parser-free and use it only as a dev-dependency for
  doc examples. Verified glue lives where the proofs are: `Atoms` in
  mltl-parse (shared numbering, trace from names, printing numbered
  formulas), `splits.rs` in language_partitioning. No composition syntax
  (`F[0,9]<3,3,3>`) in the grammar: owner doesn't want other tools to
  accept it; revisit (maybe a separate grammar) after using the helpers.
  Also the natural base for the website (D44) and Python (D41).
- **D51 — Front door wraps everything, SAT included by default** (owner,
  2026-10-05). WEST, SAT and R2U2 get front-door wrappers. SAT is a normal
  dependency (no cargo feature); without CaDiCaL the front door returns a
  clear "CaDiCaL not found" error, never a panic (today the glue silently
  maps a failed spawn to `Unknown`).
- **D52 — Trace text syntax: sets of names, plus R2U2 CSV** (owner,
  2026-10-05). Main syntax: one set of true atom names per step,
  `{request}, {grant}, {}`; `{}` means every atom false. Files may also use
  R2U2's CSV (`# a,b` header, then one `0,1` row per step). Both go in
  `src/mltl-parse/GRAMMAR.md` §6 (agreed 2026-10-05; GRAMMAR.md trimmed to
  ~200 lines the same day at the owner's request, keeping the Crafting
  Interpreters link) and get verified parsers (built 2026-10-05) into the same numbered trace, so no
  untrusted parser returns. Owner's details: brackets around the whole
  trace (`[{a}, {}]`; may revert later), empty trace is exactly `[]`,
  repeated names in a step allowed, no trailing commas; printer writes the
  sets form with a proved round trip. Names no formula uses are numbered
  (§5 rules), not rejected: checking a formula then gives a *warning*
  listing them ("not used in the formula and don't affect the result"), so
  one trace can serve many formulas; backed by a lemma that semantics
  depends only on `atoms_mltl` (`lemma_semantics_own_atoms`, proved).
  `Atoms::trace` now numbers unknown names instead of rejecting them.
- **D54 — Front door: `Context`, methods named for what they read** (owner,
  2026-10-05). `mltl::Atoms` → `mltl::Context`; `parse` → `formula`,
  `parse_trace` → `trace`, `parse_csv` → `csv`, old `trace` (name lists) →
  `trace_from_names`; examples use `cx`. Reason: `atoms.parse(..)` read as if
  atoms parse. The name table stays an explicit object (owner: the
  name↔number map is widely used, so users should hold it). Rejected for
  now: hiding the table (formulas/traces carry names, `eval` aligns them),
  which needs new verified renumbering glue. The verified
  `mltl_parse::Atoms` keeps its name and methods.
  Same day: `print` / `print_trace` → one `display(&x)` returning a
  `fmt::Display` value (Rust's `Path::display` idiom; `print` suggested
  writing to stdout). Rejected: `formula_text`/`trace_text`, `text`, `show`.
  Same day: parsed formulas keep their text (`Parsed`), so `display` shows
  what the user typed. Rejected: printing `!a | b` as `a -> b` (can't tell
  typed `!a | b` apart), a richer verified surface AST (real Verus work,
  still normalizes spacing), adding `->` to `Mltl` (every algorithm and
  proof changes, diverges from AFP).
  Same day, reversed in part: text readers are `parse_formula`,
  `parse_trace`, `parse_csv`; plain `trace` builds from name lists (owner:
  `trace` should take data, text input says `parse`). Rejected:
  `trace_from_str` / `trace_from_csv`.
- **D53 — WEST output: raw WEST format with a column header** (owner,
  2026-10-05). `# request,grant` then WEST's `0s,s1,...` lines, one column
  per atom number (unused `pN` columns included). Rejected: a named form
  where `{}` means "anything": owner, "HIGHLY confusing", since in a trace
  `{}` means nothing is true. Never reuse trace notation with a different
  meaning.

## Scope and order

- **D57 — Formula learning lives in `src/mltl-learn`** (owner, 2026-11-08).
  Rebuild of the owner's MLTL_Inference learner inside this workspace,
  starting with bottom-up enumeration plus interval monotonicity (not a
  port of the old beam search or genetic algorithm). Search is plain Rust;
  every answer is rechecked by a verified evaluator; the monotonicity
  lemmas that justify pruning are proved (Verus now, Isabelle later).

- **D9 — Toolchain and in-place verification.** Latest Verus release for this
  repo. R2U2 and WEST will be verified in place as forks added as git
  submodules; the fork URLs are deferred by the owner (open question Q10).
  For R2U2, first reproduce upstream's pinned verification setup (vstd
  2025-08-12, Rust 1.85.1). WEST upstream: https://github.com/zwang271/WEST.
- **D10 — Parser syntax** (owner, 2026-10-02/03). The spec is
  `src/mltl-parse/GRAMMAR.md` (owner reviews it line by line; it is the only
  definition of "correct parser", so keep code and spec in lockstep).
  AFP-style formulas, plus `->`, `<->` (AFP `Implies_mltl`/`Iff_mltl`) and
  `^` (xor, libmltl; meaning `(a & !b) | (!a & b)`), all desugared to core
  constructors. Constants `true`/`false`; `t`/`tt`/`f`/`ff` are reserved
  keywords meaning the same (so libmltl formulas never silently read them
  as atom names). `&`, `^`, `|`
  chain left-associatively; `U`/`R` and `->`/`<->` chains need parentheses.
  Ill-formed intervals (`a > b`) are rejected by the parser. Identifiers:
  ASCII letter or `_` then letters/digits/`_`, case-sensitive; keywords
  `F G U R true false` are never names. `p<N>` names keep the libmltl/WEST
  meaning (atom N). C2PO's input language is out of scope. The parser
  returns names; a verified numbering step maps them to `usize` atoms plus a
  table (D19): `p<N>` (no leading zeros) is atom N; other names get the next
  free number in order of first appearance, after the largest `p<N>`.
  Tokens use longest match with no exceptions: libmltl's unspaced
  `p0U[0,2]` is the name `p0U` (owner, 2026-10-03; libmltl input needs a
  space before `U`/`R`).
- **D11 — R2U2 target theorem.** `r2u2_core`'s output equals `semantics_mltl`.
  Known bugs may falsify it; handle them when reached (precondition or fix in
  the fork). The Isabelle R2U2 theories guide invariants, not the statement.
  (2026-10-04: now the goal of the later in-place stage, D48; the first
  stage proves the same statement for the idealized algorithm.)
- **D48 — R2U2: idealized algorithm first, in this repo** (owner,
  2026-10-04; facts in `project/m8-r2u2-assessment.md`). Stage 1: formalize
  and verify an idealized R2U2 algorithm (SCQs, observers, compressed
  verdict streams, reloop to fixpoint) inside this repo over `Mltl`,
  proved against `semantics_mltl`. That idealized algorithm is itself the
  research question the Isabelle development is chasing. Allowed to diverge
  from how C2PO compiles formulas (own instruction layout and queue sizing)
  and need not meet R2U2's memory bounds yet, **but** every divergence must
  leave a feasible, recorded path to (a) R2U2's memory guarantees and
  (b) the real `r2u2_core`, both Verus-verified later (stage 2, in place,
  needs the fork, Q10). Closed proofs will later be ported back to
  Isabelle by the owner's group, so keep proofs structured the way an
  Isabelle proof could follow (named invariants, small lemmas). Proof
  strategy (owner): queues and aggregated (compressed) verdicts are the
  core algorithm and are formalized in full, but proofs first reason over
  the **full unbounded history** of each queue; bounded circular queues
  come later by lifting those invariants (the Isabelle development hit
  the pain of reasoning about rings directly and fell back to histories
  anyway; keep the layers modular). Order: LOAD (props, true, false) and
  NOT first, to match what Isabelle has; then AND and UNTIL. Upstream
  `r2u2_core` Verus specs are not built on (Q5 answered: operator-local only).
- **D49 — R2U2 promptness = `wpd` deadline** (owner, 2026-10-04). Promptness
  means: after time step `n`, every node has verdicts for all `t` with
  `t + wpd(φ_node) ≤ n` (Isabelle's `wpd`). Not Isabelle's
  formula-progression statement (`r2u2_promptness`): it demands verdicts as
  soon as the outcome is semantically fixed, which R2U2 does not do (e.g.
  `F[0,5](p & !p)`) and which hides a satisfiability problem (owner). Proved
  for the algorithm as Isabelle/Rust define it (UNTIL's skip reports no
  progress); a variant reporting progress was considered and proved too, but
  is not needed and was dropped (it only emits some verdicts earlier).
- **D55 — R2U2 queue sizes: C2PO's term plus half of the extra** (owner
  asked 2026-10-05 "go ahead and prove the rule"; proved the same day,
  supersedes D50). Child `c` of AND/UNTIL with sibling `s`:
  `⌈(x + y)/2⌉ + 1`, `x = max(wpd(operands) − bpd(c), 0)` (D50's slack),
  `y = max(wpd(s) − bpd(c), 0)` (C2PO's). Child of NOT and root: 1. Equal to
  D50 unless `c` is the slower child. Found by the sizing spike
  (`verification/spikes/r2u2-sizing/`: never beaten, reached exactly,
  `⌊⌋` beaten); ≈ 1.19× C2PO's total there vs D50's 1.38×. Proof:
  `half.rs` (potential `psi`, invariant `half_inv`). Mutation `⌊⌋` → 2 errors.
- **D50 — R2U2 queue sizes: per-child `max(wpd(operands) − bpd(c), 0) + 1`**
  (superseded by D55 2026-10-05)
  (owner asked 2026-10-04 "how aggressively can we optimize our bounds down
  to as close as R2U2's as possible without being wrong"; proved the same
  day). Child of a NOT: 1 slot. Child `c` of AND/UNTIL: that formula, with
  `wpd(operands)` the larger `wpd` of the node's two children. Root: 1.
  Chosen over C2PO/Isabelle's `max(wpd(sibling) − bpd(c), 0) + 1` because
  that one is wrong (80/20000 random runs (value errors; 92 raw-list differences, 12 of them only regrouping); `R2U2_Bugs.thy`): it bounds the
  skew between siblings but not how far the *reader* lags. Totals (20k runs):
  C2PO 1.00×, this rule 1.24×, the previous uniform `wpd(operands) + 1`
  1.56×. The two new ingredients are `tight.rs : cov_ub` (a node has covered
  at most `b − bpd`) and `not_caught` (a NOT has read everything its child
  wrote). Mutation: one slot fewer per binary child → 5 errors. A further
  sibling-based tightening (#5 in `modules/r2u2.md`, 1.12×) was tried
  2026-10-05 and refuted by counterexample; D50 stays.

- **D12 — Milestone order.** (Progression moved before the parser: D33.) Toolchain → mltl-core → parser → formula
  progression → language partitioning → SAT solver; WEST and R2U2 once their
  forks exist. Reason: the core is shared; the parser makes test formulas
  easy; formula progression is the smallest algorithm.
- **D17 — Extra properties belong in mltl-core.** The non-R2U2 parts of
  `REU/isabelle/MLTL_Properties_Extended.thy` are ported into
  `properties.rs`. The r2u2-form section waits for the R2U2 milestone. The
  parse tree with auxiliary data is ported (`mltl-core/src/parse_tree.rs`,
  D39), since language partitioning needs it.
- **D38 — Language partitioning before the parser** (owner, 2026-10-03).
  Like D33, supersedes D12's order for this step; the parser is being done
  in parallel by another session. Scope: the whole AFP entry (algorithm,
  union and both disjointness theorems); `Codegen.thy` waits for the
  verified printer (T5.6).
- **D33 — Formula progression before the parser** (owner, 2026-10-03).
  Supersedes the parser-first order in D12 for this one step. Scope: the
  AFP theory and the unpublished `Formula_Progression_Extended.thy`
  (simplifier, `prog`, `prog_early_eval`); owner: "definitely want it
  integrated with the simplifier". Reason: plain progression grows the
  formula without bound, so only `prog` is useful in practice.
- **D18 — SAT solver source.** The MLTL SAT solver formalization is in
  `REU/isabelle/` (`MLTL_SAT_Solver.thy`, `Fast_MLTL_To_SAT*.thy`, CNF and
  SAT-solver theories). Unpublished, read-only; surveyed 2026-10-03
  (`project/m7-sat.md`). Owner: it goes to the AFP soon; re-sync then.
- **D45 — SAT solving = untrusted solver + verified checks** (owner approved
  the plan, 2026-10-04). No verified fast SAT solver exists, so CaDiCaL
  (unverified) solves; a SAT answer is trusted only after the decoded trace
  passes the verified evaluator, an UNSAT answer only after a Verus LRAT
  checker accepts CaDiCaL's proof against our own in-memory CNF. Results are
  sat / unsat / unknown; a genuine model is always accepted (proved), but
  the solver itself may fail. The solver call is one `external_body` fn
  with an empty contract (`run_solver`, ledger TB1); output parsing is
  unverified and needs no trust. LRAT only, no DRAT checker. CaDiCaL runs
  as a subprocess (owner, 2026-10-04) until WASM matters.
- **D46 — SAT crates** (2026-10-04). `src/propositional` (package
  `propositional`): AFP `Propositional_Proof_Systems` formulas, semantics,
  CNF, plus the DIMACS-integer CNF, model check and LRAT checker; no MLTL
  dependency. The MLTL translation is crate `src/mltl-sat` on top
  (subprocess CaDiCaL glue in `cadical.rs`). Scope first: fast translation + its direct soundness proof; slow translation,
  fast = slow, encoding-length theorems later. The LRAT checker has no
  Isabelle source, so it has no `_spec` twin (D20): its `ensures` states
  soundness directly.

- **D43 — WEST is ported afresh, not verified in place** (owner,
  2026-10-03; supersedes the WEST half of D9 and goal 4's "in place").
  Upstream `west_rust` diverges from AFP in ways that make in-place proof a
  rewrite (`project/sources.md`, WEST section). Crate `src/west`: spec port
  of `WEST_Algorithms` + `WEST_correct`, a faithful exec `WEST_reg` equal
  to the spec, then a fast packed-bit version proved only *equivalent*
  (same matching traces; owner: "don't need AFP's output"). Upstream WEST
  repo stays as is; Q10 no longer blocks WEST.
- **D44 — Deployed tools move to this repo's crates** (owner, 2026-10-03).
  Everything deployed at mltl.temporallogic.org (incl. the WEST website)
  will switch to crates here. Implication: crates need stable entry points
  and output formats a front end (likely WASM) can call; design when asked.

## Semantics and representation

- **D34 — Formula progression crate layout** (owner chose the directory,
  2026-10-03). Crate `src/formula_progression` (package `formula_progression`,
  not `mltl-*`: the owner kept the existing directory). It depends on
  `mltl-eval` only for the executable `Trace` / `trace_view` (and uses
  `mltl_eval` in tests). If more crates need traces, move `trace.rs` into
  `mltl-core` instead of depending on the evaluators.
- **D39 — `mltl_ext` is the parse tree** (owner's idea, 2026-10-03).
  Isabelle's `'a mltl_ext` (compositions on F/G/U/R) is
  `MltlParseTree<A, Seq<usize>>` (spec) / `MltlParseTree<usize, Vec<usize>>`
  (exec, viewed by `ext_view`), not a separate datatype. Reason: one
  formula-with-data type for language partitioning and, later, R2U2 monitor
  state. Consequences: data off temporal nodes is ignored (theorems hold for
  any), new nodes get `[]`; `convert_nnf_ext` must say whose data a rewritten
  node keeps (the replaced node's). Spec data is `Seq` so proofs never
  compare `Vec`s. Crate `src/language_partitioning` (package
  `language_partitioning`, the existing directory, as D34); `size_mltl`
  moved from formula_progression into `mltl-core/src/mltl.rs`, since the
  parse-tree size lemma needs it.
- **D40 — No differential test against Isabelle for language partitioning**
  (owner, 2026-10-03). Exec is proved equal to the spec, and the Isabelle
  `value` examples are runtime tests; no Haskell export, no benchmark.
- **D35 — Shared exec helpers live in mltl-core.** `take` (total, Isabelle
  `take`), `clone_mltl` (verified deep copy) and `eq_mltl` (verified
  structural equality) are in `mltl-core/src/mltl.rs`, since any algorithm
  that returns subformulas or compares formulas needs them. No `derive`s on
  `Mltl` (Verus's handling of derived impls unchecked).

- **D15 — One formula type.** `Mltl<A>` (in `mltl.rs`) serves spec and exec
  code; variants named after the Isabelle constructors. Bounds are `usize`
  (specs read them as `nat`), so formulas with bounds above `usize::MAX` are
  not covered. Accepted, since executable code can't hold them anyway.
- **D16 — Trace states are finite sets.** Spec traces are `Seq<Set<A>>`
  (finite), whereas Isabelle allows infinite states. Owner: MLTL is a finite
  logic; Isabelle's infinite states are a shortcoming. Every Isabelle theorem
  still ports (we state it for a subset of traces), but Isabelle definitions
  that *build* infinite states need a finite replacement. Record each in the
  correspondence page.
- **D19 — Executable atoms and traces.** Atoms are `usize`. Traces are
  `Vec<HashSet<usize>>`, whose vstd view is exactly `Seq<Set<usize>>`.
  `HashSet` rather than `BTreeSet`, because vstd specifies only
  `HashSet::contains`. Spec definitions stay generic in `A`.
- **D20 — Spec/exec pairs and naming.** A definition meant to run has a spec
  version, the Isabelle definition named `<name>_spec`, plus an exec
  version named `<name>` with `ensures result == <name>_spec(..)`, so every
  lemma about the spec applies to the exec output. Downstream specs refer to
  the spec version. Lemmas keep their Isabelle names. Definitions without an
  exec version keep the plain Isabelle name. Exec loops over intervals
  instead of recursing per time step (stack depth).
- **D22 — Strictly AFP semantics.** Every evaluator implements the AFP
  semantics exactly, including evaluating subformulas on the empty suffix
  past the end of the trace. Tools that stop at the trace end (libmltl) are
  wrong on short traces; we don't model them.

## Evaluators and benchmarks

- **D36 — Exec code that rebuilds formulas takes ownership.** Functions
  whose result reuses parts of the input (progression, simplifiers) take
  `Mltl<usize>` by value, move subformulas and reuse boxes (`*b = f(*b)`);
  borrowed wrappers (`prog(&f)`) copy once at the entry. Reason: measured
  2026-10-03, copying made the verified `prog` 3–5× slower than the
  Isabelle-exported Haskell, 75% of the time in malloc/free; moving fixed it.

- **D23 — Two verified evaluators.** `mltl-eval` has `mltl_eval` (top-down) and
  `mltl_eval_bottom_up` (tables per subformula over the positions that
  matter, plus next-true/next-false arrays). Both are proved equal to
  `semantics_mltl`. The owner-requested human doc `src/mltl-eval/EVAL_MLTL.md`
  explains both briefly, with one worked example each, and compares them
  with R2U2. Owner wants it short (about 100 lines). Depth (cost
  recurrences, R2U2 memory analysis) lives in agent-docs:
  `modules/mltl-eval.md`, `project/sources.md`, `project/m10-batched-eval.md`.
- **D24 — Benchmark suite.** `src/mltl-eval/benchmarks/` compares both
  evaluators with libmltl and R2U2's Rust monitor (submodules
  `external/libmltl`, `external/r2u2`) on identical input files.
  Python deps live in a local `.venv`. Results and plots are committed;
  workloads are regenerated. Method: only evaluation is timed. Formulas
  are parsed, or for R2U2 compiled with C2PO, beforehand, and R2U2's monitor
  re-initialisation is excluded. R2U2 is not run on libmltl's workload,
  because most of those formulas trigger its constant-operand hang. Heavy
  workloads (traces up to 2M steps, formulas up to ~1,400 nodes) are built
  so every clause holds everywhere, preventing early exits.
- **D31 — Evaluation is its own crate; optimise first, prove second.**
  `src/mltl-eval` holds the evaluators (top-down, bottom-up, and the
  planned bit-row bottom-up), the benchmark suite, and the human docs on
  algorithms and trace formats. It depends on `mltl-core`. Performance work
  goes: unverified prototype → benchmark → iterate until clearly faster and
  stable → prove. Reason (owner): don't spend proof effort on something that
  turns out slower or still improvable. Each iteration's lessons are kept in
  `modules/mltl-eval.md`, so that if a proof forces a change we know which
  fix costs the least speed.
- **D32 — Only the trace representation changes; no bitwise-over-time
  evaluation.** The next optimisation replaces how atoms are read from the
  trace (bit row per atom instead of a hash set per step). It does not
  change how tables or intervals are computed: no bit-packed tables, no
  shift-and-combine windows. Reason (owner): SABRe (R2U2 group, "Stream
  Analyzer via Bitwise Reasoning", `ROOT/sabre`) already evaluates MLTL with
  bitwise operations over words of time steps. We must not reproduce it,
  and we want to measure what the representation change alone buys.
- **D28 — Batched evaluator shelved.** The bit-parallel, many-traces-at-once
  evaluator is designed but shelved by the owner. Everything needed to
  resume is in `project/m10-batched-eval.md`. On resume, offer an unverified
  prototype first, to measure before proving.
- **D41 — Python bindings: wanted, deferred** (owner, 2026-10-03; answers
  Q13). Python is to become an alternate interface to everything the
  project provides (parser, evaluators, progression, partitioning, …), not
  just the GA project's needs. Not now; design when the owner asks.
- **D42 — Parser error positions are required** (owner, 2026-10-03:
  "mandatory for a useful parser"; cargo's messages are the model). Done
  2026-10-03: `parse` returns `Result<_, ParseError>`; first error only;
  proved: an error means no formula, and every position is inside the
  text; wording and position tested, not proved (owner chose "basic now,
  location later"). Expect iteration driven by the owner's use.

## Quality plan API changes (appended 2026-11-17)

- **D58 — Shared helpers moved to mltl-core; old names kept** (quality plan
  B1, B2, C1, C3, C5; owner request 2026-11-16). Numbered D58, not D56,
  because the header's "next: D56" is out of step with D57 (left to the
  learner session). `intervals_welldef_exec` and `complen_exec` now live in
  mltl-core (`properties_extended.rs`); west, r2u2 (`intervals_welldef_ex`)
  and mltl-sat (`check_welldef`, `complen_exec`) keep their old public
  names as `pub use` re-exports. New front-door `mltl::complen`. The trace
  view (`trace.rs`) moved from mltl-eval to mltl-core, completing D34;
  `mltl_eval::trace` is a glob re-export. `min_nat` joined `max_nat` in
  mltl-core. `properties.rs` is split, with `properties_extended.rs`
  re-exported, so `mltl_core::properties::*` is unchanged. `monitor_trace`
  and `Atoms::print_trace` take slices. Not done, waiting on the owner
  (Q17): deleting `numbered_trace` (C1b) and renaming r2u2 `_ex` → `_exec`
  (C4).
