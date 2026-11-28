//! Bottom-up enumeration with observational equivalence.
//!
//! Plain Rust (not verified); every answer is rechecked by the verified
//! evaluator before it is returned (`learn`).
//!
//! Formulas are built by size (number of operators and leaves), smallest
//! first. A new formula is kept only if its signature (`sig.rs`) differs
//! from every kept one, so the search keeps one formula per behaviour on the
//! sample, the smallest. The first kept formula that is true on every
//! positive trace and false on every negative one is a smallest such formula
//! (among the operators and intervals searched). Intervals: every `[a,b]`
//! with `a ≤ b ≤ bound`, where `bound` defaults to the longest trace length
//! (larger bounds change nothing on the sample). For each operand and `a`,
//! all `b` are computed incrementally, one word operation per position word.

use std::collections::{HashMap, HashSet};
use std::time::Instant;

use mltl::Formula;
use mltl_core::mltl::Mltl;

use crate::sig::{self, Layout, Sig};

/// Labelled sample traces.
pub struct Sample<'a> {
    pub pos: Vec<&'a [HashSet<usize>]>,
    pub neg: Vec<&'a [HashSet<usize>]>,
}

/// Which operators the search may use.
#[derive(Clone, Debug)]
pub struct Ops {
    pub not: bool,
    pub and: bool,
    pub or: bool,
    pub future: bool,
    pub global: bool,
    pub until: bool,
    pub release: bool,
}

impl Default for Ops {
    fn default() -> Self {
        Ops { not: true, and: true, or: true, future: true, global: true, until: true, release: true }
    }
}

#[derive(Clone, Debug)]
pub struct Config {
    /// Largest formula size to try.
    pub max_size: usize,
    /// Largest interval bound; `None` = longest trace length.
    pub max_bound: Option<usize>,
    /// Stop after keeping this many distinct formulas (memory bound: each
    /// costs one signature, about total trace length / 8 bytes).
    pub max_formulas: usize,
    pub ops: Ops,
    /// Check each size as a root before storing it, solving root intervals
    /// by thresholds instead of enumerating them (see `root_level`). The
    /// largest size is then never stored. `false` = store every size and
    /// check formulas as they are stored (slower; kept for cross-checking).
    pub root_solve: bool,
    /// Give up after this many seconds and return the best formula seen.
    pub time_limit: Option<f64>,
    /// Only formulas whose `complen` is at most the shortest sample trace's
    /// length. Then every sample trace is long enough for the verified
    /// `complen_property` (truth on the trace = truth on every extension),
    /// so verdicts never depend on the past-end convention. Also prunes: a
    /// formula's complen is at least its operands' (up to the U/R b = 0
    /// corner, where the formula is equivalent to its right operand).
    pub complen_cap: bool,
    /// With `complen_cap`: compare a formula of complen c only on positions
    /// `<= cap - c` (see `Store::emit`), merging formulas that differ only
    /// where no capped formula can look. Exact; `false` for cross-checking.
    pub prefix_merge: bool,
    /// Store temporal subformulas only with lower bounds that are multiples
    /// of `coarse` and upper bounds `b` with `b + 1` a multiple (or `b` the
    /// largest allowed). Root intervals are still solved exactly. 1 = every
    /// interval (complete); larger values trade completeness for speed on
    /// long traces.
    pub coarse: usize,
}

impl Default for Config {
    fn default() -> Self {
        Config { max_size: 7, max_bound: None, max_formulas: 2_000_000, ops: Ops::default(), root_solve: true, time_limit: None, complen_cap: true, prefix_merge: true, coarse: 1 }
    }
}

#[derive(Clone, Copy, Debug)]
enum Node {
    True,
    False,
    Prop(usize),
    Not(u32),
    And(u32, u32),
    Or(u32, u32),
    Future(usize, usize, u32),
    Global(usize, usize, u32),
    Until(u32, usize, usize, u32),
    Release(u32, usize, usize, u32),
}

#[derive(Clone, Debug, Default)]
pub struct Stats {
    /// Distinct formulas kept, by size (index = size).
    pub kept_by_size: Vec<usize>,
    /// Candidate formulas built for storing (kept or not).
    pub built: u64,
    /// Root checks: one per Not/And/Or candidate, one per (operands, lower
    /// bound) for temporal candidates (all upper bounds at once).
    pub root_checks: u64,
    /// Sizes fully enumerated.
    pub complete_sizes: usize,
    pub seconds: f64,
    /// Why the search stopped without a perfect answer, if it did.
    pub stopped: Option<String>,
}

/// Result of a search.
pub struct Outcome {
    /// The formula found: perfect if `errors == 0`, otherwise the best seen.
    pub formula: Formula,
    pub size: usize,
    /// Misclassified sample traces (rechecked by the verified evaluator).
    pub errors: usize,
    pub stats: Stats,
}

/// The kept formulas, one per signature.
struct Store<'s> {
    nodes: Vec<Node>,
    sizes: Vec<u32>,
    /// Signatures, `stride` words each.
    sigs: Vec<u64>,
    stride: usize,
    /// Signature hash → last kept id with that hash; `chain` links the rest.
    table: HashMap<u64, u32>,
    chain: Vec<u32>,
    levels: Vec<Vec<u32>>,
    /// Per trace: bit index of position 0, or `None` for an empty trace.
    first: Vec<Option<usize>>,
    /// Root vectors (truth on each whole trace), `rw` words each.
    roots: Vec<u64>,
    rw: usize,
    /// The root vector a perfect formula has: positives 1, negatives 0.
    want: Vec<u64>,
    /// Traces `0..npos` are positive.
    npos: usize,
    /// Keep going after a perfect formula (for `enumerate_all`).
    exhaustive: bool,
    cfg: &'s Config,
    stats: Stats,
    best: Option<(usize, u32)>,
    found: Option<u32>,
    /// A perfect formula found by `root_level` (not stored), and its size.
    found_root: Option<(Node, usize)>,
    /// Fewest-errors root candidate seen by `root_level`: (errors, node, size).
    best_root: Option<(usize, Node, usize)>,
    /// `complen` of each kept formula.
    complens: Vec<u32>,
    /// Largest allowed complen (`usize::MAX` = no cap).
    cap: usize,
    /// `masks[k]`: positions `<= k` (see `emit`); empty = no prefix merging.
    masks: Vec<Sig>,
    deadline: Option<Instant>,
}

struct Search<'s> {
    lay: Layout,
    st: Store<'s>,
    bound: usize,
    /// Trace indices, positives and negatives interleaved (for `solve_min`).
    order: Vec<usize>,
}

const NONE: u32 = u32::MAX;

fn hash(s: &[u64]) -> u64 {
    // FxHash-style mixing; collisions are resolved by comparing signatures.
    let mut h: u64 = 0;
    for &w in s {
        h = (h.rotate_left(5) ^ w).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    h
}

impl<'s> Store<'s> {
    /// Past the time limit? Records the stop reason.
    fn late(&mut self) -> bool {
        if self.deadline.map_or(false, |d| Instant::now() >= d) {
            if self.stats.stopped.is_none() {
                self.stats.stopped = Some(format!("time limit {:?} s", self.cfg.time_limit.unwrap_or(0.0)));
            }
            return true;
        }
        false
    }

    fn sig(&self, id: u32) -> &[u64] {
        let s = id as usize * self.stride;
        &self.sigs[s..s + self.stride]
    }

    fn root(&self, id: u32) -> &[u64] {
        let s = id as usize * self.rw;
        &self.roots[s..s + self.rw]
    }

    /// Truth on each whole trace, as bits.
    fn root_of(&self, s: &[u64]) -> Vec<u64> {
        let mut r = vec![0u64; self.rw];
        for (t, &f) in self.first.iter().enumerate() {
            if f.map_or(sig::empty(s), |k| sig::get(s, k)) {
                r[t / 64] |= 1 << (t % 64);
            }
        }
        r
    }

    /// Misclassified traces for a root vector.
    fn errors(&self, r: &[u64]) -> usize {
        r.iter().zip(&self.want).map(|(x, y)| (x ^ y).count_ones() as usize).sum()
    }

    /// `complen_mltl` of a node over kept operands.
    fn complen(&self, node: Node) -> usize {
        let c = |i: u32| self.complens[i as usize] as usize;
        match node {
            Node::True | Node::False | Node::Prop(_) => 1,
            Node::Not(x) => c(x),
            Node::And(l, r) | Node::Or(l, r) => c(l).max(c(r)),
            Node::Future(_, b, x) | Node::Global(_, b, x) => b + c(x),
            Node::Until(l, _, b, r) | Node::Release(l, _, b, r) => b + c(l).saturating_sub(1).max(c(r)),
        }
    }

    /// Fewest errors seen so far (stored or root).
    fn best_errors(&self) -> usize {
        let a = self.best.map_or(usize::MAX, |(e, _)| e);
        let b = self.best_root.map_or(usize::MAX, |(e, _, _)| e);
        a.min(b)
    }

    /// Keep `node` if its signature is new. Returns false to stop the search.
    ///
    /// Prefix merging. In a formula of complen at most `cap`, a subformula
    /// of complen `c` is only ever evaluated at positions `<= cap - c` (each
    /// operator adds its offset to complen: F/G/U/R evaluate operands at
    /// offsets up to `b` (U/R left: `b - 1`) and add `b` (`b - 1`), And/Or/Not
    /// add nothing). Every sample trace is at least `cap` long, so those
    /// positions exist and the past-end value is never read. So the bits
    /// beyond `cap - c` are cleared before deduplication: two formulas that
    /// agree on the rest, and the kept one has complen no larger, are
    /// interchangeable in every capped formula. Bits
    /// an operator computes from cleared bits are themselves beyond its
    /// result's limit, and cleared again here. (Answers are still rechecked
    /// by the verified evaluator in `learn`.)
    fn emit(&mut self, node: Node, size: usize, mut s: Sig) -> bool {
        self.stats.built += 1;
        let cl = self.complen(node);
        if cl > self.cap {
            return true;
        }
        if let Some(m) = self.masks.get(self.cap.wrapping_sub(cl)) {
            for (w, k) in s.iter_mut().zip(m) {
                *w &= k;
            }
        }
        if self.stats.built % 4096 == 0 && self.late() {
            return false;
        }
        let h = hash(&s);
        let first = self.table.get(&h).copied().unwrap_or(NONE);
        let mut cur = first;
        while cur != NONE {
            // With prefix merging, the masks depend on complen: a kept
            // formula stands in for the new one only if it fits wherever the
            // new one does (complen no larger). Otherwise keep both.
            if self.sig(cur) == &s[..] && (self.masks.is_empty() || self.complens[cur as usize] as usize <= cl) {
                return true;
            }
            cur = self.chain[cur as usize];
        }
        let id = self.nodes.len() as u32;
        self.nodes.push(node);
        self.sizes.push(size as u32);
        self.complens.push(cl as u32);
        self.sigs.extend_from_slice(&s);
        self.chain.push(first);
        self.table.insert(h, id);
        self.levels[size].push(id);
        self.stats.kept_by_size[size] += 1;
        let r = self.root_of(&s);
        let e = self.errors(&r);
        self.roots.extend_from_slice(&r);
        if self.best.map_or(true, |(be, _)| e < be) {
            self.best = Some((e, id));
        }
        if e == 0 && !self.exhaustive {
            self.found = Some(id);
            return false;
        }
        if self.nodes.len() >= self.cfg.max_formulas {
            self.stats.stopped = Some(format!("formula limit {} reached at size {}", self.cfg.max_formulas, size));
            return false;
        }
        true
    }

    fn formula(&self, id: u32) -> Formula {
        self.formula_of(self.nodes[id as usize])
    }

    fn formula_of(&self, node: Node) -> Formula {
        let b = |i: u32| Box::new(self.formula(i));
        match node {
            Node::True => Mltl::True,
            Node::False => Mltl::False,
            Node::Prop(p) => Mltl::Prop(p),
            Node::Not(c) => Mltl::Not(b(c)),
            Node::And(l, r) => Mltl::And(b(l), b(r)),
            Node::Or(l, r) => Mltl::Or(b(l), b(r)),
            Node::Future(a, z, c) => Mltl::Future(a, z, b(c)),
            Node::Global(a, z, c) => Mltl::Global(a, z, b(c)),
            Node::Until(l, a, z, r) => Mltl::Until(b(l), a, z, b(r)),
            Node::Release(l, a, z, r) => Mltl::Release(b(l), a, z, b(r)),
        }
    }
}

/// The upper bound `b` in `[a, hi]` with the fewest misclassified traces,
/// if fewer than `budget`; ties go to the smallest `b`. `th(t)` is trace
/// t's threshold (`Layout::th_*`): for growing operators (F, U) the trace is
/// true iff `th(t) <= b`, for shrinking ones (G, R) iff `b < th(t)`. Errors
/// per `b` are kept as a difference array; every 16 traces, if even the
/// best `b` already has `budget` errors, give up (errors only grow).
/// `order` interleaves positives and negatives so the bound bites early.
fn solve_min(
    th: impl Fn(usize) -> usize,
    grow: bool,
    a: usize,
    hi: usize,
    order: &[usize],
    npos: usize,
    budget: usize,
    diff: &mut Vec<i64>,
) -> Option<(usize, usize)> {
    if hi < a || budget == 0 {
        return None;
    }
    let m = hi - a + 1;
    diff.clear();
    diff.resize(m + 1, 0);
    let low = |diff: &[i64]| {
        let (mut run, mut best, mut arg) = (0i64, i64::MAX, 0);
        for k in 0..m {
            run += diff[k];
            if run < best {
                (best, arg) = (run, k);
            }
        }
        (best as usize, arg)
    };
    for (idx, &t) in order.iter().enumerate() {
        let x = th(t);
        // Index k = b - a. Growing: true for k >= cut; shrinking: true for k < cut.
        let cut = if x <= a { 0 } else { (x - a).min(m) };
        let positive = t < npos;
        let (lo, up) = match (grow, positive) {
            (true, true) | (false, false) => (0, cut), // wrongly false / wrongly true
            (true, false) | (false, true) => (cut, m),
        };
        if lo < up {
            diff[lo] += 1;
            diff[up] -= 1;
        }
        if idx % 16 == 15 && low(diff).0 >= budget {
            return None;
        }
    }
    let (e, k) = low(diff);
    (e < budget).then_some((a + k, e))
}

impl<'s> Search<'s> {
    /// Check every formula of size `n ≥ 2` as a whole answer, without
    /// storing any. Operands come from the stored smaller sizes; a temporal
    /// root's upper bound is solved from per-trace thresholds (`solve_min`),
    /// justified by the monotonicity lemmas, instead of trying each `b`.
    /// Keeps the fewest-errors candidate in `best_root`; returns true if it
    /// is perfect.
    fn root_level(&mut self, n: usize) -> bool {
        let ops = self.st.cfg.ops.clone();
        let bound = self.bound;
        let deadline = self.st.deadline;
        let late = || deadline.map_or(false, |d| Instant::now() >= d);
        let mut timed_out = false;
        let (lay, st, order) = (&self.lay, &self.st, &self.order);
        let npos = st.npos;
        let nt = lay.lens.len();
        let cap = st.cap;
        let mut checks = 0u64;
        let mut budget = st.best_errors();
        let mut hit: Option<(usize, Node)> = None;
        let mut diff = Vec::new();
        let cl = |i: u32| st.complens[i as usize] as usize;
        // Upper-bound limit for operand complen `c` (None: none allowed).
        let hi_for = |c: usize| (c <= cap).then(|| bound.min(cap - c));
        // Record a candidate with `e` errors; true if it is perfect.
        macro_rules! offer {
            ($e:expr, $node:expr) => {{
                let e = $e;
                if e < budget {
                    budget = e;
                    hit = Some((e, $node));
                }
                e == 0
            }};
        }
        'search: {
            for (ci, &c) in st.levels[n - 1].iter().enumerate() {
                if ci % 256 == 0 && late() {
                    timed_out = true;
                    break 'search;
                }
                let cs = st.sig(c);
                checks += 1;
                if ops.not {
                    if offer!(nt - st.errors(st.root(c)), Node::Not(c)) {
break 'search;
}
                }
                let Some(hi) = hi_for(cl(c)) else { continue };
                for a in 0..=hi {
                    checks += 2;
                    if ops.future {
                        if let Some((b, e)) = solve_min(|t| lay.th_future(cs, t, a), true, a, hi, order, npos, budget, &mut diff) {
                            if offer!(e, Node::Future(a, b, c)) {
break 'search;
}
                        }
                    }
                    if ops.global {
                        if let Some((b, e)) = solve_min(|t| lay.th_global(cs, t, a), false, a, hi, order, npos, budget, &mut diff) {
                            if offer!(e, Node::Global(a, b, c)) {
break 'search;
}
                        }
                    }
                }
            }
            for i in 1..n - 1 {
                let j = n - 1 - i;
                for (x, &l) in st.levels[i].iter().enumerate() {
                    let (ls, lr) = (st.sig(l), st.root(l));
                    for (y, &r) in st.levels[j].iter().enumerate() {
                        if y % 1024 == 0 && late() {
                            timed_out = true;
                            break 'search;
                        }
                        let rs = st.sig(r);
                        if i < j || (i == j && x < y) {
                            checks += 1;
                            let rr = st.root(r);
                            if ops.and {
                                let and: Vec<u64> = lr.iter().zip(rr).map(|(p, q)| p & q).collect();
                                if offer!(st.errors(&and), Node::And(l, r)) {
break 'search;
}
                            }
                            if ops.or {
                                let or: Vec<u64> = lr.iter().zip(rr).map(|(p, q)| p | q).collect();
                                if offer!(st.errors(&or), Node::Or(l, r)) {
break 'search;
}
                            }
                        }
                        let Some(hi) = hi_for(cl(l).saturating_sub(1).max(cl(r))) else { continue };
                        for a in 0..=hi {
                            checks += 2;
                            if ops.until {
                                if let Some((b, e)) = solve_min(|t| lay.th_until(ls, rs, t, a), true, a, hi, order, npos, budget, &mut diff) {
                                    if offer!(e, Node::Until(l, a, b, r)) {
break 'search;
}
                                }
                            }
                            if ops.release {
                                if let Some((b, e)) = solve_min(|t| lay.th_release(ls, rs, t, a), false, a, hi, order, npos, budget, &mut diff) {
                                    if offer!(e, Node::Release(l, a, b, r)) {
break 'search;
}
                                }
                            }
                        }
                    }
                }
            }
        }
        self.st.stats.root_checks += checks;
        if timed_out {
            self.st.late();
        }
        if let Some((e, node)) = hit {
            self.st.best_root = Some((e, node, n));
            if e == 0 {
                self.st.found_root = Some((node, n));
                return true;
            }
        }
        false
    }

    fn leaves(&mut self) -> bool {
        let (lay, st) = (&self.lay, &mut self.st);
        st.emit(Node::True, 1, lay.constant(true))
            && st.emit(Node::False, 1, lay.constant(false))
            && (0..lay.num_atoms).all(|p| st.emit(Node::Prop(p), 1, lay.prop(p)))
    }

    /// All formulas of size `n ≥ 2`. Returns false to stop the search.
    /// Boolean combinations first, then temporal ones, so that if the store
    /// limit is hit, the few Boolean formulas are kept rather than lost
    /// behind the many interval choices.
    fn level(&mut self, n: usize) -> bool {
        let ops = self.st.cfg.ops.clone();
        let bound = self.bound;
        let (lay, st) = (&self.lay, &mut self.st);
        let kids = st.levels[n - 1].clone();
        // Boolean: Not of size n-1; And/Or over operand sizes i + j = n - 1,
        // one order only (commutative).
        if ops.not {
            for &c in &kids {
                let cs = st.sig(c).to_vec();
                if !st.emit(Node::Not(c), n, lay.not(&cs)) {
                    return false;
                }
            }
        }
        if ops.and || ops.or {
            for i in 1..=(n - 1) / 2 {
                let j = n - 1 - i;
                let left = st.levels[i].clone();
                let right = st.levels[j].clone();
                for (x, &l) in left.iter().enumerate() {
                    let ls = st.sig(l).to_vec();
                    let from = if i == j { x + 1 } else { 0 };
                    for &r in &right[from.min(right.len())..] {
                        let rs = st.sig(r).to_vec();
                        if ops.and && !st.emit(Node::And(l, r), n, lay.and(&ls, &rs)) {
                            return false;
                        }
                        if ops.or && !st.emit(Node::Or(l, r), n, lay.or(&ls, &rs)) {
                            return false;
                        }
                    }
                }
            }
        }
        // Temporal: F/G of size n-1, every interval (or the coarse grid).
        let step = st.cfg.coarse.max(1);
        let cap = st.cap;
        let hi_for = |c: usize| (c <= cap).then(|| bound.min(cap - c));
        if ops.future || ops.global {
            for &c in &kids {
                let Some(hi) = hi_for(st.complens[c as usize] as usize) else { continue };
                let sh = lay.shifts(st.sig(c), hi);
                for a in (0..=hi).step_by(step) {
                    let keep = |b: usize| (b + 1) % step == 0 || b == hi;
                    if ops.future
                        && !lay.future_run(&sh, a, hi, |b, s| !keep(b) || st.emit(Node::Future(a, b, c), n, s))
                    {
                        return false;
                    }
                    if ops.global
                        && !lay.global_run(&sh, a, hi, |b, s| !keep(b) || st.emit(Node::Global(a, b, c), n, s))
                    {
                        return false;
                    }
                }
            }
        }
        // U/R over operand sizes i + j = n - 1, both orders, every interval.
        if ops.until || ops.release {
            for i in 1..n - 1 {
                let j = n - 1 - i;
                let left = st.levels[i].clone();
                let right = st.levels[j].clone();
                for &l in &left {
                    let cl = st.complens[l as usize] as usize;
                    // Shifts up to the largest hi any right operand allows.
                    let Some(lhi) = hi_for(cl.saturating_sub(1).max(1)) else { continue };
                    let lsh = lay.shifts(st.sig(l), lhi);
                    for &r in &right {
                        let Some(hi) = hi_for(cl.saturating_sub(1).max(st.complens[r as usize] as usize)) else { continue };
                        let rsh = lay.shifts(st.sig(r), hi);
                        for a in (0..=hi).step_by(step) {
                            let keep = |b: usize| (b + 1) % step == 0 || b == hi;
                            if ops.until
                                && !lay.until_run(&lsh, &rsh, a, hi, |b, s| {
                                    !keep(b) || st.emit(Node::Until(l, a, b, r), n, s)
                                })
                            {
                                return false;
                            }
                            if ops.release
                                && !lay.release_run(&lsh, &rsh, a, hi, |b, s| {
                                    !keep(b) || st.emit(Node::Release(l, a, b, r), n, s)
                                })
                            {
                                return false;
                            }
                        }
                    }
                }
            }
        }
        true
    }
}

/// Every distinct formula up to `max_size`, each with its signature, plus
/// the layout (for tests: signatures against the verified evaluator).
pub fn enumerate_all(traces: &[&[HashSet<usize>]], num_atoms: usize, cfg: &Config) -> (Layout, Vec<(Formula, Sig)>) {
    let mut s = new_search(traces, 0, num_atoms, cfg);
    s.st.exhaustive = true;
    run(&mut s);
    let st = &s.st;
    let out = (0..st.nodes.len() as u32).map(|id| (st.formula(id), st.sig(id).to_vec())).collect();
    (s.lay, out)
}

fn new_search<'s>(traces: &[&[HashSet<usize>]], npos: usize, num_atoms: usize, cfg: &'s Config) -> Search<'s> {
    let lay = Layout::new(traces, num_atoms);
    let bound = cfg.max_bound.unwrap_or(lay.max_len);
    let first = (0..traces.len()).map(|t| (lay.lens[t] > 0).then(|| lay.offs[t])).collect();
    let rw = (traces.len() + 63) / 64;
    let mut want = vec![0u64; rw];
    for t in 0..npos.min(traces.len()) {
        want[t / 64] |= 1 << (t % 64);
    }
    let cap = if cfg.complen_cap { lay.lens.iter().copied().min().unwrap_or(0) } else { usize::MAX };
    // Masks cost cap signatures; skip them when that would be large.
    let masks = if cfg.complen_cap && cfg.prefix_merge && cap.saturating_mul(lay.words + 1) <= 64 << 20 {
        (0..cap).map(|k| lay.prefix_mask(k)).collect()
    } else {
        Vec::new()
    };
    let st = Store {
        nodes: Vec::new(),
        sizes: Vec::new(),
        sigs: Vec::new(),
        stride: lay.words + 1,
        table: HashMap::new(),
        chain: Vec::new(),
        levels: vec![Vec::new(); cfg.max_size + 1],
        first,
        roots: Vec::new(),
        rw,
        want,
        npos,
        exhaustive: false,
        cfg,
        stats: Stats { kept_by_size: vec![0; cfg.max_size + 1], ..Stats::default() },
        best: None,
        found: None,
        found_root: None,
        best_root: None,
        complens: Vec::new(),
        cap,
        masks,
        deadline: cfg.time_limit.map(|t| Instant::now() + std::time::Duration::from_secs_f64(t)),
    };
    let (p, q): (Vec<usize>, Vec<usize>) = (0..traces.len()).partition(|&t| t < npos);
    let mut order = Vec::with_capacity(traces.len());
    for k in 0..p.len().max(q.len()) {
        order.extend(p.get(k));
        order.extend(q.get(k));
    }
    Search { lay, st, bound, order }
}

fn run(s: &mut Search) {
    let start = Instant::now();
    let max = s.st.cfg.max_size;
    let roots = s.st.cfg.root_solve && !s.st.exhaustive;
    let mut go = max >= 1 && s.leaves();
    if go {
        s.st.stats.complete_sizes = 1;
    }
    let mut n = 2;
    while go && n <= max {
        if roots && s.root_level(n) {
            go = false;
            break;
        }
        if s.st.late() {
            go = false;
            break;
        }
        if roots && n == max {
            s.st.stats.complete_sizes = n;
            break;
        }
        go = s.level(n);
        if go {
            s.st.stats.complete_sizes = n;
        } else if roots && s.st.found.is_none() && n < max {
            // Store limit hit: still try the next size as roots over what
            // was stored (sound, but no longer guaranteed smallest).
            if s.root_level(n + 1) {
                s.st.stats.stopped = Some(format!(
                    "{}; answer found as a size-{} root over a partial store (may not be smallest)",
                    s.st.stats.stopped.take().unwrap_or_default(),
                    n + 1
                ));
            }
        }
        n += 1;
    }
    let found = s.st.found.is_some() || s.st.found_root.is_some();
    if go && !found && !s.st.exhaustive {
        s.st.stats.stopped = Some(format!("no consistent formula up to size {max}"));
    }
    s.st.stats.seconds = start.elapsed().as_secs_f64();
}

/// Errors the verified evaluator finds for `f` on the sample.
pub fn check(f: &Formula, sample: &Sample) -> usize {
    sample.pos.iter().filter(|t| !mltl::eval(f, t)).count() + sample.neg.iter().filter(|t| mltl::eval(f, t)).count()
}

/// Find a smallest formula true on every positive trace and false on every
/// negative one; if there is none within the limits, the formula with the
/// fewest errors seen. The returned `errors` is computed by the verified
/// evaluator (`mltl::eval`), not by the search. Atoms are `0..num_atoms`.
pub fn learn(sample: &Sample, num_atoms: usize, cfg: &Config) -> Result<Outcome, String> {
    let traces: Vec<&[HashSet<usize>]> = sample.pos.iter().chain(&sample.neg).copied().collect();
    let mut s = new_search(&traces, sample.pos.len(), num_atoms, cfg);
    run(&mut s);
    let st = s.st;
    let stored = st.found.map(|id| (0, id)).or(st.best);
    let (search_errors, formula, size) = match (stored, st.best_root) {
        (Some((e, id)), Some((re, _, _))) if e <= re => (e, st.formula(id), st.sizes[id as usize] as usize),
        (_, Some((re, node, size))) => (re, st.formula_of(node), size),
        (Some((e, id)), None) => (e, st.formula(id), st.sizes[id as usize] as usize),
        (None, None) => {
            return Err(if st.cap == 0 && st.cfg.complen_cap {
                "a sample trace is empty, so no formula meets the complen cap (complen ≥ 1)".into()
            } else {
                "empty search".into()
            })
        }
    };
    let errors = check(&formula, sample);
    if errors != search_errors {
        return Err(format!(
            "internal error: search counted {search_errors} errors, verified evaluator {errors} (signature bug)"
        ));
    }
    Ok(Outcome { formula, size, errors, stats: st.stats })
}
