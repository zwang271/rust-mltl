//! Signatures: what a formula says about every suffix of every sample trace.
//!
//! Plain Rust (not verified). Correctness argument, used by the search:
//! by `semantics_mltl`, the truth of an operator on `drop(π, m)` depends only
//! on its operands' truth on the suffixes `drop(π, m + i)`, and every suffix
//! starting at or past the end of `π` is the empty trace `[]`. So the table
//! "truth on `drop(π, m)` for each trace `π` and `m < |π|`, plus truth on
//! `[]`" determines the same table for every formula built on top. Two
//! formulas with the same table are interchangeable for the whole search
//! (observational equivalence), and the table is computed from the operands'
//! tables alone. Tested against the verified evaluator (`tests/signature.rs`).
//!
//! Layout: all traces' positions in one bit vector (trace after trace), then
//! one extra word holding the empty-suffix value (0 or 1). Bits beyond the
//! last position are always zero.

use std::collections::HashSet;

/// "Never" for thresholds.
pub const INF: usize = usize::MAX;

/// A signature: `words` position words followed by the empty-suffix word.
pub type Sig = Vec<u64>;

/// The sample traces and the masks the operators need.
pub struct Layout {
    /// Number of position words (a signature has one more).
    pub words: usize,
    /// Length of each trace.
    pub lens: Vec<usize>,
    /// Index of each trace's first position in the bit vector.
    pub offs: Vec<usize>,
    /// Longest trace length.
    pub max_len: usize,
    /// `rem_gt[k]`: positions whose suffix is longer than `k`
    /// (`k = 0..=max_len`; `rem_gt[0]` = every position, `rem_gt[max_len]` = none).
    rem_gt: Vec<Vec<u64>>,
    /// Number of atoms (atoms are `0..num_atoms`).
    pub num_atoms: usize,
    /// Atom rows: `atoms[p]` has the bit of every position where `p` holds.
    atoms: Vec<Vec<u64>>,
}

fn set(v: &mut [u64], k: usize) {
    v[k / 64] |= 1u64 << (k % 64);
}

pub fn get(v: &[u64], k: usize) -> bool {
    (v[k / 64] >> (k % 64)) & 1 == 1
}

impl Layout {
    /// Lay out `traces`; atoms are `0..num_atoms` (atoms at or above the
    /// bound are ignored).
    pub fn new(traces: &[&[HashSet<usize>]], num_atoms: usize) -> Layout {
        let lens: Vec<usize> = traces.iter().map(|t| t.len()).collect();
        let mut offs = Vec::with_capacity(lens.len());
        let mut total = 0;
        for &l in &lens {
            offs.push(total);
            total += l;
        }
        let words = (total + 63) / 64;
        let max_len = lens.iter().copied().max().unwrap_or(0);
        let mut rem_gt = vec![vec![0u64; words]; max_len + 1];
        let mut atoms = vec![vec![0u64; words]; num_atoms];
        for (t, tr) in traces.iter().enumerate() {
            let l = lens[t];
            for m in 0..l {
                let k = offs[t] + m;
                for r in rem_gt.iter_mut().take(l - m) {
                    set(r, k);
                }
                for &p in &tr[m] {
                    if p < num_atoms {
                        set(&mut atoms[p], k);
                    }
                }
            }
        }
        Layout { words, lens, offs, max_len, rem_gt, num_atoms, atoms }
    }

    fn rem(&self, k: usize) -> &[u64] {
        &self.rem_gt[k.min(self.max_len)]
    }

    /// Truth of the formula with signature `s` on whole trace `t` (position 0,
    /// or the empty-suffix value if the trace is empty).
    /// Bits of the positions `m <= keep` of every trace (empty-suffix word 0),
    /// a signature-sized mask.
    pub fn prefix_mask(&self, keep: usize) -> Sig {
        let mut v = vec![0u64; self.words + 1];
        for (t, &l) in self.lens.iter().enumerate() {
            for m in 0..l.min(keep + 1) {
                set(&mut v, self.offs[t] + m);
            }
        }
        v
    }

    pub fn verdict(&self, s: &[u64], t: usize) -> bool {
        if self.lens[t] == 0 { empty(s) } else { get(s, self.offs[t]) }
    }

    /// Truth on suffix `m` of trace `t` (`m ≥ len` means the empty suffix).
    pub fn at(&self, s: &[u64], t: usize, m: usize) -> bool {
        if m >= self.lens[t] { empty(s) } else { get(s, self.offs[t] + m) }
    }

    fn with_empty(&self, mut v: Vec<u64>, e: bool) -> Sig {
        v.push(e as u64);
        v
    }

    pub fn constant(&self, b: bool) -> Sig {
        let v = if b { self.rem_gt[0].clone() } else { vec![0; self.words] };
        self.with_empty(v, b)
    }

    pub fn prop(&self, p: usize) -> Sig {
        let v = if p < self.num_atoms { self.atoms[p].clone() } else { vec![0; self.words] };
        self.with_empty(v, false)
    }

    pub fn not(&self, a: &[u64]) -> Sig {
        let v = (0..self.words).map(|k| !a[k] & self.rem_gt[0][k]).collect();
        self.with_empty(v, !empty(a))
    }

    pub fn and(&self, a: &[u64], b: &[u64]) -> Sig {
        a.iter().zip(b).map(|(x, y)| x & y).collect()
    }

    pub fn or(&self, a: &[u64], b: &[u64]) -> Sig {
        a.iter().zip(b).map(|(x, y)| x | y).collect()
    }

    /// The operand's value `i` steps later, at every position: bit `k` is the
    /// value at position `k + i` of the same trace, or the empty-suffix value
    /// when that is past the end. (Position words only.)
    pub fn shift(&self, a: &[u64], i: usize) -> Vec<u64> {
        let (q, r) = (i / 64, i % 64);
        let w = self.words;
        let word = |k: usize| if k < w { a[k] } else { 0 };
        let inside = self.rem(i);
        let e = empty(a);
        (0..w)
            .map(|k| {
                let mut x = word(k + q) >> r;
                if r > 0 {
                    x |= word(k + q + 1) << (64 - r);
                }
                let x = x & inside[k];
                if e { x | (self.rem_gt[0][k] & !inside[k]) } else { x }
            })
            .collect()
    }

    /// All shifts `0..=hi` of an operand.
    pub fn shifts(&self, a: &[u64], hi: usize) -> Vec<Vec<u64>> {
        (0..=hi).map(|i| self.shift(a, i)).collect()
    }

    /// `F[a,b] φ` for `b = a..=hi`, given the shifts of `φ` (`sh.len() > hi`).
    /// Calls `out(b, sig)` for each; stops early when `out` returns false.
    pub fn future_run(&self, sh: &[Vec<u64>], a: usize, hi: usize, mut out: impl FnMut(usize, Sig) -> bool) -> bool {
        // Position m: suffix longer than a, and φ at some m+i, a ≤ i ≤ b.
        let guard = self.rem(a);
        let mut acc = vec![0u64; self.words];
        for b in a..=hi {
            for k in 0..self.words {
                acc[k] |= sh[b][k];
            }
            let v = (0..self.words).map(|k| acc[k] & guard[k]).collect();
            if !out(b, self.with_empty(v, false)) {
                return false;
            }
        }
        true
    }

    /// `G[a,b] φ` for `b = a..=hi`.
    pub fn global_run(&self, sh: &[Vec<u64>], a: usize, hi: usize, mut out: impl FnMut(usize, Sig) -> bool) -> bool {
        // Position m: suffix at most a long, or φ at every m+i, a ≤ i ≤ b.
        let guard = self.rem(a);
        let all = &self.rem_gt[0];
        let mut acc = all.clone();
        for b in a..=hi {
            for k in 0..self.words {
                acc[k] &= sh[b][k];
            }
            let v = (0..self.words).map(|k| (acc[k] | !guard[k]) & all[k]).collect();
            if !out(b, self.with_empty(v, true)) {
                return false;
            }
        }
        true
    }

    /// `φ U[a,b] ψ` for `b = a..=hi`, given shifts of both operands.
    pub fn until_run(&self, shp: &[Vec<u64>], shq: &[Vec<u64>], a: usize, hi: usize, mut out: impl FnMut(usize, Sig) -> bool) -> bool {
        // Position m: suffix longer than a, and some i in [a,b] with ψ at m+i
        // and φ at every m+j, a ≤ j < i.
        let guard = self.rem(a);
        let mut pre = self.rem_gt[0].clone(); // φ on [a, b)
        let mut acc = vec![0u64; self.words];
        for b in a..=hi {
            for k in 0..self.words {
                acc[k] |= pre[k] & shq[b][k];
                pre[k] &= shp[b][k];
            }
            let v = (0..self.words).map(|k| acc[k] & guard[k]).collect();
            if !out(b, self.with_empty(v, false)) {
                return false;
            }
        }
        true
    }

    /// `φ R[a,b] ψ` for `b = a..=hi`.
    pub fn release_run(&self, shp: &[Vec<u64>], shq: &[Vec<u64>], a: usize, hi: usize, mut out: impl FnMut(usize, Sig) -> bool) -> bool {
        // Position m: suffix at most a long, or ψ at every m+i in [a,b], or
        // some j in [a, b-1] with φ at m+j and ψ at every m+k, a ≤ k ≤ j.
        // (AFP uses `b - 1` truncated at 0; the j = 0 case of R[0,0] is
        // implied by the ψ-everywhere case, so this matches.)
        let guard = self.rem(a);
        let all = &self.rem_gt[0];
        let mut q = all.clone(); // ψ on [a, b]
        let mut ex = vec![0u64; self.words]; // the exists-j part, j ≤ b-1
        for b in a..=hi {
            for k in 0..self.words {
                if b > a {
                    // j = b-1 joins; q is still ψ on [a, b-1].
                    ex[k] |= shp[b - 1][k] & q[k];
                }
                q[k] &= shq[b][k];
            }
            let v = (0..self.words).map(|k| (q[k] | ex[k] | !guard[k]) & all[k]).collect();
            if !out(b, self.with_empty(v, true)) {
                return false;
            }
        }
        true
    }

    /// First suffix index `i ≥ from` of trace `t` where the formula's value
    /// is `want`: a position below the length, else the length if the
    /// empty-suffix value is `want` (all later suffixes are `[]`), else `INF`.
    pub fn next_val(&self, s: &[u64], t: usize, from: usize, want: bool) -> usize {
        let (off, len) = (self.offs[t], self.lens[t]);
        if from >= len {
            return if empty(s) == want { from } else { INF };
        }
        let (mut k, end) = (off + from, off + len);
        while k < end {
            let word = if want { s[k / 64] } else { !s[k / 64] };
            let w = word >> (k % 64);
            if w != 0 {
                let i = k + w.trailing_zeros() as usize;
                if i < end {
                    return i - off;
                }
                break;
            }
            k = (k / 64 + 1) * 64;
        }
        if empty(s) == want { len } else { INF }
    }

    // Root thresholds. On trace t with lower bound a, each operator's truth
    // at position 0 is monotone in the upper bound b (lemmas in monotone.rs:
    // future_widen, global_narrow, until_extend, release_shrink), so it is
    // described by one threshold `th`:
    //   F, U (grow with b):   true iff th <= b;
    //   G, R (shrink with b): true iff b < th.
    // `INF` = never true (F, U) / always true (G, R).

    pub fn th_future(&self, c: &[u64], t: usize, a: usize) -> usize {
        if self.lens[t] <= a { INF } else { self.next_val(c, t, a, true) }
    }

    pub fn th_global(&self, c: &[u64], t: usize, a: usize) -> usize {
        if self.lens[t] <= a { INF } else { self.next_val(c, t, a, false) }
    }

    pub fn th_until(&self, p: &[u64], q: &[u64], t: usize, a: usize) -> usize {
        if self.lens[t] <= a {
            return INF;
        }
        // The first ψ at or after a is the only witness that can work: a
        // later one needs φ on a longer range.
        let i = self.next_val(q, t, a, true);
        if i == INF || self.next_val(p, t, a, false) < i { INF } else { i }
    }

    pub fn th_release(&self, p: &[u64], q: &[u64], t: usize, a: usize) -> usize {
        if self.lens[t] <= a {
            return INF;
        }
        // True iff b < g (ψ on [a,b]) or h + 1 <= b with h < g (φ at h, ψ on
        // [a,h]). If h < g the two cover every b ≥ a.
        let g = self.next_val(q, t, a, false);
        let h = self.next_val(p, t, a, true);
        if h < g { INF } else { g }
    }
}

/// The empty-suffix value.
pub fn empty(s: &[u64]) -> bool {
    s[s.len() - 1] & 1 == 1
}
