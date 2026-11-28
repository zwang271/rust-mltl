//! Monotonicity of MLTL in interval bounds and in operands.
//!
//! Not in the Isabelle sources (new for the learner). Semantics:
//! `mltl_core::mltl::semantics_mltl` (AFP `semantics_mltl`).
//!
//! Interval lemmas (one per temporal operator):
//! - `F[a,b] φ` gets weaker as the interval grows (`c ≤ a`, `b ≤ d`).
//! - `G[a,b] φ` gets weaker as the interval shrinks (`a ≤ c ≤ d ≤ b`).
//! - `φ U[a,b] ψ` gets weaker as the upper bound grows. Not monotone in
//!   the lower bound: moving it changes how long `φ` must hold first.
//! - `φ R[a,b] ψ` gets weaker as the upper bound shrinks (dual of until).
//!
//! Operand lemmas: each temporal operator is monotone in every operand.
//!
//! Top level: [`weaker`] is a syntactic order (same shape, intervals and
//! leaves related as above, polarity flipped under `Not`), and
//! [`weaker_sound`] proves `weaker(f, g, true)` implies `f ⟹ g` on every
//! trace.
use vstd::prelude::*;
use mltl_core::mltl::*;

verus! {

// ---------------------------------------------------------------------------
// Interval monotonicity
// ---------------------------------------------------------------------------

/// `c ≤ a`, `b ≤ d`:  `π ⊨ F[a,b] φ  ⟹  π ⊨ F[c,d] φ`
pub proof fn future_widen<A>(pi: Seq<Set<A>>, a: usize, b: usize, c: usize, d: usize, phi: Mltl<A>)
    requires
        c <= a,
        b <= d,
        semantics_mltl(pi, Mltl::Future(a, b, Box::new(phi))),
    ensures
        semantics_mltl(pi, Mltl::Future(c, d, Box::new(phi))),
{
    let i = choose|i: nat| (a <= i && i <= b) && semantics_mltl(#[trigger] drop(pi, i), phi);
    assert((c <= i && i <= d) && semantics_mltl(drop(pi, i), phi));
}

/// `a ≤ c ≤ d ≤ b`:  `π ⊨ G[a,b] φ  ⟹  π ⊨ G[c,d] φ`
pub proof fn global_narrow<A>(pi: Seq<Set<A>>, a: usize, b: usize, c: usize, d: usize, phi: Mltl<A>)
    requires
        a <= c,
        c <= d,
        d <= b,
        semantics_mltl(pi, Mltl::Global(a, b, Box::new(phi))),
    ensures
        semantics_mltl(pi, Mltl::Global(c, d, Box::new(phi))),
{
    if pi.len() > c {
        assert forall|i: nat| (c <= i && i <= d) implies semantics_mltl(#[trigger] drop(pi, i), phi) by {
            assert(a <= i && i <= b);
        }
    }
}

/// `b ≤ d`:  `π ⊨ φ U[a,b] ψ  ⟹  π ⊨ φ U[a,d] ψ`
pub proof fn until_extend<A>(pi: Seq<Set<A>>, a: usize, b: usize, d: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        b <= d,
        semantics_mltl(pi, Mltl::Until(Box::new(phi), a, b, Box::new(psi))),
    ensures
        semantics_mltl(pi, Mltl::Until(Box::new(phi), a, d, Box::new(psi))),
{
    let i = choose|i: nat| (a <= i && i <= b) && (semantics_mltl(#[trigger] drop(pi, i), psi)
        && forall|j: nat| (j >= a && j < i) ==> semantics_mltl(#[trigger] drop(pi, j), phi));
    assert((a <= i && i <= d) && (semantics_mltl(drop(pi, i), psi)
        && forall|j: nat| (j >= a && j < i) ==> semantics_mltl(#[trigger] drop(pi, j), phi)));
}

/// `a ≤ d ≤ b`:  `π ⊨ φ R[a,b] ψ  ⟹  π ⊨ φ R[a,d] ψ`
pub proof fn release_shrink<A>(pi: Seq<Set<A>>, a: usize, b: usize, d: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        a <= d,
        d <= b,
        semantics_mltl(pi, Mltl::Release(Box::new(phi), a, b, Box::new(psi))),
    ensures
        semantics_mltl(pi, Mltl::Release(Box::new(phi), a, d, Box::new(psi))),
{
    if pi.len() <= a {
    } else if forall|i: nat| (a <= i && i <= b) ==> semantics_mltl(#[trigger] drop(pi, i), psi) {
        assert forall|i: nat| (a <= i && i <= d) implies semantics_mltl(#[trigger] drop(pi, i), psi) by {
            assert(a <= i && i <= b);
        }
    } else {
        let j = choose|j: nat| (j >= a && j <= nat_sub(b as nat, 1)) && semantics_mltl(#[trigger] drop(pi, j), phi)
            && forall|k: nat| (a <= k && k <= j) ==> semantics_mltl(#[trigger] drop(pi, k), psi);
        if j <= nat_sub(d as nat, 1) {
            assert((j >= a && j <= nat_sub(d as nat, 1)) && semantics_mltl(drop(pi, j), phi)
                && forall|k: nat| (a <= k && k <= j) ==> semantics_mltl(#[trigger] drop(pi, k), psi));
        } else {
            // The φ-witness lies at or past d, so ψ already holds on all of [a, d].
            assert(j >= d);
            assert forall|i: nat| (a <= i && i <= d) implies semantics_mltl(#[trigger] drop(pi, i), psi) by {
                assert(a <= i && i <= j);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Operand monotonicity: if p ⟹ q on every suffix, the operator carries it.
// ---------------------------------------------------------------------------

pub open spec fn suffix_implies<A>(pi: Seq<Set<A>>, p: Mltl<A>, q: Mltl<A>) -> bool {
    forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), p) ==> semantics_mltl(drop(pi, i), q)
}

pub proof fn future_operand<A>(pi: Seq<Set<A>>, a: usize, b: usize, p: Mltl<A>, q: Mltl<A>)
    requires
        suffix_implies(pi, p, q),
        semantics_mltl(pi, Mltl::Future(a, b, Box::new(p))),
    ensures
        semantics_mltl(pi, Mltl::Future(a, b, Box::new(q))),
{
    let i = choose|i: nat| (a <= i && i <= b) && semantics_mltl(#[trigger] drop(pi, i), p);
    assert((a <= i && i <= b) && semantics_mltl(drop(pi, i), q));
}

pub proof fn global_operand<A>(pi: Seq<Set<A>>, a: usize, b: usize, p: Mltl<A>, q: Mltl<A>)
    requires
        suffix_implies(pi, p, q),
        semantics_mltl(pi, Mltl::Global(a, b, Box::new(p))),
    ensures
        semantics_mltl(pi, Mltl::Global(a, b, Box::new(q))),
{
    if pi.len() > a {
        assert forall|i: nat| (a <= i && i <= b) implies semantics_mltl(#[trigger] drop(pi, i), q) by {
            assert(semantics_mltl(drop(pi, i), p));
        }
    }
}

pub proof fn until_operand<A>(pi: Seq<Set<A>>, a: usize, b: usize, p1: Mltl<A>, p2: Mltl<A>, q1: Mltl<A>, q2: Mltl<A>)
    requires
        suffix_implies(pi, p1, q1),
        suffix_implies(pi, p2, q2),
        semantics_mltl(pi, Mltl::Until(Box::new(p1), a, b, Box::new(p2))),
    ensures
        semantics_mltl(pi, Mltl::Until(Box::new(q1), a, b, Box::new(q2))),
{
    let i = choose|i: nat| (a <= i && i <= b) && (semantics_mltl(#[trigger] drop(pi, i), p2)
        && forall|j: nat| (j >= a && j < i) ==> semantics_mltl(#[trigger] drop(pi, j), p1));
    assert forall|j: nat| (j >= a && j < i) implies semantics_mltl(#[trigger] drop(pi, j), q1) by {
        assert(semantics_mltl(drop(pi, j), p1));
    }
    assert(semantics_mltl(drop(pi, i), q2));
    assert((a <= i && i <= b) && (semantics_mltl(drop(pi, i), q2)
        && forall|j: nat| (j >= a && j < i) ==> semantics_mltl(#[trigger] drop(pi, j), q1)));
}

pub proof fn release_operand<A>(pi: Seq<Set<A>>, a: usize, b: usize, p1: Mltl<A>, p2: Mltl<A>, q1: Mltl<A>, q2: Mltl<A>)
    requires
        suffix_implies(pi, p1, q1),
        suffix_implies(pi, p2, q2),
        semantics_mltl(pi, Mltl::Release(Box::new(p1), a, b, Box::new(p2))),
    ensures
        semantics_mltl(pi, Mltl::Release(Box::new(q1), a, b, Box::new(q2))),
{
    if pi.len() <= a {
    } else if forall|i: nat| (a <= i && i <= b) ==> semantics_mltl(#[trigger] drop(pi, i), p2) {
        assert forall|i: nat| (a <= i && i <= b) implies semantics_mltl(#[trigger] drop(pi, i), q2) by {
            assert(semantics_mltl(drop(pi, i), p2));
        }
    } else {
        let j = choose|j: nat| (j >= a && j <= nat_sub(b as nat, 1)) && semantics_mltl(#[trigger] drop(pi, j), p1)
            && forall|k: nat| (a <= k && k <= j) ==> semantics_mltl(#[trigger] drop(pi, k), p2);
        assert(semantics_mltl(drop(pi, j), q1));
        assert forall|k: nat| (a <= k && k <= j) implies semantics_mltl(#[trigger] drop(pi, k), q2) by {
            assert(semantics_mltl(drop(pi, k), p2));
        }
        assert((j >= a && j <= nat_sub(b as nat, 1)) && semantics_mltl(drop(pi, j), q1)
            && forall|k: nat| (a <= k && k <= j) ==> semantics_mltl(#[trigger] drop(pi, k), q2));
    }
}

// ---------------------------------------------------------------------------
// Top level: the weakening order is sound
// ---------------------------------------------------------------------------

/// `weaker(f, g, pos)`: `g` has the same shape as `f`, with intervals moved
/// in the direction that weakens a positive occurrence (`pos`) or
/// strengthens a negative one (`!pos`); `Not` flips the polarity.
/// Until and release keep their lower bound.
pub open spec fn weaker<A>(f: Mltl<A>, g: Mltl<A>, pos: bool) -> bool
    decreases f,
{
    match f {
        Mltl::True => g == Mltl::<A>::True,
        Mltl::False => g == Mltl::<A>::False,
        Mltl::Prop(p) => g == Mltl::Prop(p),
        Mltl::Not(f1) => match g {
            Mltl::Not(g1) => weaker(*f1, *g1, !pos),
            _ => false,
        },
        Mltl::And(f1, f2) => match g {
            Mltl::And(g1, g2) => weaker(*f1, *g1, pos) && weaker(*f2, *g2, pos),
            _ => false,
        },
        Mltl::Or(f1, f2) => match g {
            Mltl::Or(g1, g2) => weaker(*f1, *g1, pos) && weaker(*f2, *g2, pos),
            _ => false,
        },
        Mltl::Future(a, b, f1) => match g {
            Mltl::Future(c, d, g1) => weaker(*f1, *g1, pos)
                && (if pos { c <= a && b <= d } else { a <= c && d <= b }),
            _ => false,
        },
        Mltl::Global(a, b, f1) => match g {
            Mltl::Global(c, d, g1) => weaker(*f1, *g1, pos)
                && (if pos { a <= c && c <= d && d <= b } else { c <= a && a <= b && b <= d }),
            _ => false,
        },
        Mltl::Until(f1, a, b, f2) => match g {
            Mltl::Until(g1, c, d, g2) => weaker(*f1, *g1, pos) && weaker(*f2, *g2, pos)
                && a == c && (if pos { b <= d } else { d <= b }),
            _ => false,
        },
        Mltl::Release(f1, a, b, f2) => match g {
            Mltl::Release(g1, c, d, g2) => weaker(*f1, *g1, pos) && weaker(*f2, *g2, pos)
                && a == c && (if pos { c <= d && d <= b } else { a <= b && b <= d }),
            _ => false,
        },
    }
}

/// Main theorem: `weaker(f, g, true)` gives `π ⊨ f ⟹ π ⊨ g` on every trace
/// (and `weaker(f, g, false)` the converse).
pub proof fn weaker_sound<A>(f: Mltl<A>, g: Mltl<A>, pos: bool, pi: Seq<Set<A>>)
    requires
        weaker(f, g, pos),
    ensures
        pos ==> (semantics_mltl(pi, f) ==> semantics_mltl(pi, g)),
        !pos ==> (semantics_mltl(pi, g) ==> semantics_mltl(pi, f)),
    decreases f,
{
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => {},
        Mltl::Not(f1) => match g {
            Mltl::Not(g1) => { weaker_sound(*f1, *g1, !pos, pi); },
            _ => {},
        },
        Mltl::And(f1, f2) => match g {
            Mltl::And(g1, g2) => { weaker_sound(*f1, *g1, pos, pi); weaker_sound(*f2, *g2, pos, pi); },
            _ => {},
        },
        Mltl::Or(f1, f2) => match g {
            Mltl::Or(g1, g2) => { weaker_sound(*f1, *g1, pos, pi); weaker_sound(*f2, *g2, pos, pi); },
            _ => {},
        },
        Mltl::Future(a, b, f1) => match g {
            Mltl::Future(c, d, g1) => {
                if pos {
                    assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), *f1) implies semantics_mltl(drop(pi, i), *g1) by {
                        weaker_sound(*f1, *g1, pos, drop(pi, i));
                    }
                    if semantics_mltl(pi, f) {
                        future_operand(pi, a, b, *f1, *g1);
                        future_widen(pi, a, b, c, d, *g1);
                    }
                } else {
                    assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), *g1) implies semantics_mltl(drop(pi, i), *f1) by {
                        weaker_sound(*f1, *g1, pos, drop(pi, i));
                    }
                    if semantics_mltl(pi, g) {
                        future_operand(pi, c, d, *g1, *f1);
                        future_widen(pi, c, d, a, b, *f1);
                    }
                }
            },
            _ => {},
        },
        Mltl::Global(a, b, f1) => match g {
            Mltl::Global(c, d, g1) => {
                if pos {
                    assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), *f1) implies semantics_mltl(drop(pi, i), *g1) by {
                        weaker_sound(*f1, *g1, pos, drop(pi, i));
                    }
                    if semantics_mltl(pi, f) {
                        global_operand(pi, a, b, *f1, *g1);
                        global_narrow(pi, a, b, c, d, *g1);
                    }
                } else {
                    assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), *g1) implies semantics_mltl(drop(pi, i), *f1) by {
                        weaker_sound(*f1, *g1, pos, drop(pi, i));
                    }
                    if semantics_mltl(pi, g) {
                        global_operand(pi, c, d, *g1, *f1);
                        global_narrow(pi, c, d, a, b, *f1);
                    }
                }
            },
            _ => {},
        },
        Mltl::Until(f1, a, b, f2) => match g {
            Mltl::Until(g1, c, d, g2) => {
                if pos {
                    assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), *f1) implies semantics_mltl(drop(pi, i), *g1) by {
                        weaker_sound(*f1, *g1, pos, drop(pi, i));
                    }
                    assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), *f2) implies semantics_mltl(drop(pi, i), *g2) by {
                        weaker_sound(*f2, *g2, pos, drop(pi, i));
                    }
                    if semantics_mltl(pi, f) {
                        until_operand(pi, a, b, *f1, *f2, *g1, *g2);
                        until_extend(pi, a, b, d, *g1, *g2);
                    }
                } else {
                    assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), *g1) implies semantics_mltl(drop(pi, i), *f1) by {
                        weaker_sound(*f1, *g1, pos, drop(pi, i));
                    }
                    assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), *g2) implies semantics_mltl(drop(pi, i), *f2) by {
                        weaker_sound(*f2, *g2, pos, drop(pi, i));
                    }
                    if semantics_mltl(pi, g) {
                        until_operand(pi, a, d, *g1, *g2, *f1, *f2);
                        until_extend(pi, a, d, b, *f1, *f2);
                    }
                }
            },
            _ => {},
        },
        Mltl::Release(f1, a, b, f2) => match g {
            Mltl::Release(g1, c, d, g2) => {
                if pos {
                    assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), *f1) implies semantics_mltl(drop(pi, i), *g1) by {
                        weaker_sound(*f1, *g1, pos, drop(pi, i));
                    }
                    assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), *f2) implies semantics_mltl(drop(pi, i), *g2) by {
                        weaker_sound(*f2, *g2, pos, drop(pi, i));
                    }
                    if semantics_mltl(pi, f) {
                        release_operand(pi, a, b, *f1, *f2, *g1, *g2);
                        release_shrink(pi, a, b, d, *g1, *g2);
                    }
                } else {
                    assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), *g1) implies semantics_mltl(drop(pi, i), *f1) by {
                        weaker_sound(*f1, *g1, pos, drop(pi, i));
                    }
                    assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), *g2) implies semantics_mltl(drop(pi, i), *f2) by {
                        weaker_sound(*f2, *g2, pos, drop(pi, i));
                    }
                    if semantics_mltl(pi, g) {
                        release_operand(pi, a, d, *g1, *g2, *f1, *f2);
                        release_shrink(pi, a, d, b, *f1, *f2);
                    }
                }
            },
            _ => {},
        },
    }
}

} // verus!
