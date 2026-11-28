//! Properties of MLTL, continued: `MLTL_Properties_Extended.thy` (REU2026
//! isabelle-group; R2U2-specific parts omitted) and the executable
//! conversions and checks. Split from `properties.rs` 2026-11-17; everything
//! here is also reachable as `mltl_core::properties::*`.
//! Correspondence table: agent-docs/correspondence/mission-time-ltl.md.
use vstd::prelude::*;
use crate::mltl::*;
use crate::properties::*;

verus! {

broadcast use vstd::set::group_set_lemmas;

// ===========================================================================
// MLTL_Properties_Extended.thy (REU2026 isabelle-group; R2U2-specific parts
// omitted, see agent-docs/correspondence/mission-time-ltl.md)
// ===========================================================================

// ---------------------------------------------------------------------------
// Additional equivalence properties
// ---------------------------------------------------------------------------

/// Isabelle `globally_true` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn globally_true<A>(a: usize, b: usize)
    requires
        a <= b,
    ensures
        semantic_equiv(Mltl::<A>::Global(a, b, Box::new(Mltl::True)), Mltl::True),
{
    reveal_with_fuel(semantics_mltl, 2);
}

/// Isabelle `future_false` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn future_false<A>(a: usize, b: usize)
    ensures
        semantic_equiv(Mltl::<A>::Future(a, b, Box::new(Mltl::False)), Mltl::False),
{
    reveal_with_fuel(semantics_mltl, 2);
}

/// Isabelle `false_until` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn false_until<A>(a: usize, b: usize, phi: Mltl<A>)
    requires
        a <= b,
    ensures
        semantic_equiv(Mltl::Until(Box::new(Mltl::False), a, b, Box::new(phi)), Mltl::Future(a, a, Box::new(phi))),
{
    reveal_with_fuel(semantics_mltl, 2);
    assert forall|pi: Seq<Set<A>>|
        #[trigger] semantics_mltl(pi, Mltl::Until(Box::new(Mltl::False), a, b, Box::new(phi)))
        == semantics_mltl(pi, Mltl::Future(a, a, Box::new(phi))) by {
        if semantics_mltl(pi, Mltl::Until(Box::new(Mltl::False), a, b, Box::new(phi))) {
            let i = choose|i: nat| (a <= i && i <= b) && (semantics_mltl(drop(pi, i), phi)
                && forall|j: nat| (j >= a && j < i) ==> semantics_mltl(#[trigger] drop(pi, j), Mltl::<A>::False));
            if i > a {
                assert(semantics_mltl(drop(pi, a as nat), Mltl::<A>::False));
            }
        }
    }
}

/// Isabelle `until_false` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn until_false<A>(a: usize, b: usize, phi: Mltl<A>)
    ensures
        semantic_equiv(Mltl::Until(Box::new(phi), a, b, Box::new(Mltl::False)), Mltl::False),
{
    reveal_with_fuel(semantics_mltl, 2);
}

/// Isabelle `true_release` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn true_release<A>(a: usize, b: usize, psi: Mltl<A>)
    requires
        a <= b,
    ensures
        semantic_equiv(Mltl::Release(Box::new(Mltl::True), a, b, Box::new(psi)), Mltl::Global(a, a, Box::new(psi))),
{
    reveal_with_fuel(semantics_mltl, 2);
    assert forall|pi: Seq<Set<A>>|
        #[trigger] semantics_mltl(pi, Mltl::Release(Box::new(Mltl::True), a, b, Box::new(psi)))
        == semantics_mltl(pi, Mltl::Global(a, a, Box::new(psi))) by {
        if pi.len() > a && semantics_mltl(drop(pi, a as nat), psi) && a < b {
            // witness j = a for the third disjunct
            assert(semantics_mltl(drop(pi, a as nat), Mltl::<A>::True));
            assert(forall|k: nat| (a <= k && k <= a) ==> semantics_mltl(#[trigger] drop(pi, k), psi));
        }
        if pi.len() > a && semantics_mltl(drop(pi, a as nat), psi) && a == b {
            assert(forall|i: nat| (a <= i && i <= b) ==> semantics_mltl(#[trigger] drop(pi, i), psi));
        }
        if semantics_mltl(pi, Mltl::Release(Box::new(Mltl::True), a, b, Box::new(psi))) && pi.len() > a {
            assert(semantics_mltl(drop(pi, a as nat), psi));
        }
    }
}

/// Isabelle `release_true` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn release_true<A>(a: usize, b: usize, phi: Mltl<A>)
    requires
        a <= b,
    ensures
        semantic_equiv(Mltl::Release(Box::new(phi), a, b, Box::new(Mltl::True)), Mltl::True),
{
    reveal_with_fuel(semantics_mltl, 2);
}

// Common equivalence pitfalls (the empty trace is the counterexample)

/// Isabelle `globally_false_is_not_false` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn globally_false_is_not_false<A>(a: usize, b: usize)
    requires
        a <= b,
    ensures
        !semantic_equiv(Mltl::<A>::Global(a, b, Box::new(Mltl::False)), Mltl::False),
{
    assert(semantics_mltl(Seq::<Set<A>>::empty(), Mltl::<A>::Global(a, b, Box::new(Mltl::False))));
}

/// Isabelle `future_true_is_not_true` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn future_true_is_not_true<A>(a: usize, b: usize)
    requires
        a <= b,
    ensures
        !semantic_equiv(Mltl::<A>::Future(a, b, Box::new(Mltl::True)), Mltl::True),
{
    assert(!semantics_mltl(Seq::<Set<A>>::empty(), Mltl::<A>::Future(a, b, Box::new(Mltl::True))));
}

/// Isabelle `until_true_is_not_true` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn until_true_is_not_true<A>(a: usize, b: usize, phi: Mltl<A>)
    requires
        a <= b,
    ensures
        !semantic_equiv(Mltl::Until(Box::new(phi), a, b, Box::new(Mltl::True)), Mltl::True),
{
    assert(!semantics_mltl(Seq::<Set<A>>::empty(), Mltl::Until(Box::new(phi), a, b, Box::new(Mltl::True))));
}

/// Isabelle `release_false_is_not_false` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn release_false_is_not_false<A>(a: usize, b: usize, phi: Mltl<A>)
    requires
        a <= b,
    ensures
        !semantic_equiv(Mltl::Release(Box::new(phi), a, b, Box::new(Mltl::False)), Mltl::False),
{
    assert(semantics_mltl(Seq::<Set<A>>::empty(), Mltl::Release(Box::new(phi), a, b, Box::new(Mltl::False))));
}

// ---------------------------------------------------------------------------
// Contextual equivalence (CE) lemmas
// ---------------------------------------------------------------------------

/// Isabelle `semantic_equiv_reflexive` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn semantic_equiv_reflexive<A>(phi: Mltl<A>)
    ensures
        semantic_equiv(phi, phi),
{
}

/// Isabelle `semantic_equiv_symmetric` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn semantic_equiv_symmetric<A>(phi: Mltl<A>, psi: Mltl<A>)
    requires
        semantic_equiv(phi, psi),
    ensures
        semantic_equiv(psi, phi),
{
    assert forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, psi) == semantics_mltl(pi, phi) by {
        assert(semantics_mltl(pi, phi) == semantics_mltl(pi, psi));
    }
}

/// Isabelle `semantic_equiv_transitive` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn semantic_equiv_transitive<A>(phi: Mltl<A>, psi: Mltl<A>, xi: Mltl<A>)
    requires
        semantic_equiv(phi, psi),
        semantic_equiv(psi, xi),
    ensures
        semantic_equiv(phi, xi),
{
    assert forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, phi) == semantics_mltl(pi, xi) by {
        assert(semantics_mltl(pi, psi) == semantics_mltl(pi, xi));
    }
}

/// Helper: equivalent formulas agree on every suffix (instantiates
/// `semantic_equiv` at `drop(pi, i)` with the trigger used by `semantics_mltl`).
pub proof fn lemma_equiv_suffixes<A>(pi: Seq<Set<A>>, phi: Mltl<A>, phi2: Mltl<A>)
    requires
        semantic_equiv(phi, phi2),
    ensures
        forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), phi) == semantics_mltl(drop(pi, i), phi2),
{
    assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), phi) == semantics_mltl(drop(pi, i), phi2) by {
        assert(semantics_mltl(drop(pi, i), phi) == semantics_mltl(drop(pi, i), phi2));
    }
}

/// Isabelle `not_CE` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn not_ce<A>(phi: Mltl<A>, phi2: Mltl<A>)
    requires
        semantic_equiv(phi, phi2),
    ensures
        semantic_equiv(Mltl::Not(Box::new(phi)), Mltl::Not(Box::new(phi2))),
{
    assert forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, Mltl::Not(Box::new(phi)))
        == semantics_mltl(pi, Mltl::Not(Box::new(phi2))) by {
        assert(semantics_mltl(pi, phi) == semantics_mltl(pi, phi2));
    }
}

/// Isabelle `and_CE_left` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn and_ce_left<A>(phi: Mltl<A>, phi2: Mltl<A>, psi: Mltl<A>)
    requires
        semantic_equiv(phi, phi2),
    ensures
        semantic_equiv(Mltl::And(Box::new(phi), Box::new(psi)), Mltl::And(Box::new(phi2), Box::new(psi))),
{
    assert forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, Mltl::And(Box::new(phi), Box::new(psi)))
        == semantics_mltl(pi, Mltl::And(Box::new(phi2), Box::new(psi))) by {
        assert(semantics_mltl(pi, phi) == semantics_mltl(pi, phi2));
    }
}

/// Isabelle `and_CE_right` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn and_ce_right<A>(phi: Mltl<A>, psi: Mltl<A>, psi2: Mltl<A>)
    requires
        semantic_equiv(psi, psi2),
    ensures
        semantic_equiv(Mltl::And(Box::new(phi), Box::new(psi)), Mltl::And(Box::new(phi), Box::new(psi2))),
{
    assert forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, Mltl::And(Box::new(phi), Box::new(psi)))
        == semantics_mltl(pi, Mltl::And(Box::new(phi), Box::new(psi2))) by {
        assert(semantics_mltl(pi, psi) == semantics_mltl(pi, psi2));
    }
}

/// Isabelle `or_CE_left` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn or_ce_left<A>(phi: Mltl<A>, phi2: Mltl<A>, psi: Mltl<A>)
    requires
        semantic_equiv(phi, phi2),
    ensures
        semantic_equiv(Mltl::Or(Box::new(phi), Box::new(psi)), Mltl::Or(Box::new(phi2), Box::new(psi))),
{
    assert forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, Mltl::Or(Box::new(phi), Box::new(psi)))
        == semantics_mltl(pi, Mltl::Or(Box::new(phi2), Box::new(psi))) by {
        assert(semantics_mltl(pi, phi) == semantics_mltl(pi, phi2));
    }
}

/// Isabelle `or_CE_right` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn or_ce_right<A>(phi: Mltl<A>, psi: Mltl<A>, psi2: Mltl<A>)
    requires
        semantic_equiv(psi, psi2),
    ensures
        semantic_equiv(Mltl::Or(Box::new(phi), Box::new(psi)), Mltl::Or(Box::new(phi), Box::new(psi2))),
{
    assert forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, Mltl::Or(Box::new(phi), Box::new(psi)))
        == semantics_mltl(pi, Mltl::Or(Box::new(phi), Box::new(psi2))) by {
        assert(semantics_mltl(pi, psi) == semantics_mltl(pi, psi2));
    }
}

/// Isabelle `globally_CE` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn globally_ce<A>(a: usize, b: usize, phi: Mltl<A>, phi2: Mltl<A>)
    requires
        semantic_equiv(phi, phi2),
    ensures
        semantic_equiv(Mltl::Global(a, b, Box::new(phi)), Mltl::Global(a, b, Box::new(phi2))),
{
    assert forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, Mltl::Global(a, b, Box::new(phi)))
        == semantics_mltl(pi, Mltl::Global(a, b, Box::new(phi2))) by {
        lemma_equiv_suffixes(pi, phi, phi2);
    }
}

/// Isabelle `future_CE` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn future_ce<A>(a: usize, b: usize, phi: Mltl<A>, phi2: Mltl<A>)
    requires
        semantic_equiv(phi, phi2),
    ensures
        semantic_equiv(Mltl::Future(a, b, Box::new(phi)), Mltl::Future(a, b, Box::new(phi2))),
{
    assert forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, Mltl::Future(a, b, Box::new(phi)))
        == semantics_mltl(pi, Mltl::Future(a, b, Box::new(phi2))) by {
        lemma_equiv_suffixes(pi, phi, phi2);
    }
}

/// Isabelle `until_CE_left` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn until_ce_left<A>(a: usize, b: usize, phi: Mltl<A>, phi2: Mltl<A>, psi: Mltl<A>)
    requires
        semantic_equiv(phi, phi2),
    ensures
        semantic_equiv(Mltl::Until(Box::new(phi), a, b, Box::new(psi)), Mltl::Until(Box::new(phi2), a, b, Box::new(psi))),
{
    assert forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, Mltl::Until(Box::new(phi), a, b, Box::new(psi)))
        == semantics_mltl(pi, Mltl::Until(Box::new(phi2), a, b, Box::new(psi))) by {
        lemma_equiv_suffixes(pi, phi, phi2);
    }
}

/// Isabelle `until_CE_right` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn until_ce_right<A>(a: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>, psi2: Mltl<A>)
    requires
        semantic_equiv(psi, psi2),
    ensures
        semantic_equiv(Mltl::Until(Box::new(phi), a, b, Box::new(psi)), Mltl::Until(Box::new(phi), a, b, Box::new(psi2))),
{
    assert forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, Mltl::Until(Box::new(phi), a, b, Box::new(psi)))
        == semantics_mltl(pi, Mltl::Until(Box::new(phi), a, b, Box::new(psi2))) by {
        lemma_equiv_suffixes(pi, psi, psi2);
    }
}

/// Isabelle `release_CE_left` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn release_ce_left<A>(a: usize, b: usize, phi: Mltl<A>, phi2: Mltl<A>, psi: Mltl<A>)
    requires
        semantic_equiv(phi, phi2),
    ensures
        semantic_equiv(Mltl::Release(Box::new(phi), a, b, Box::new(psi)), Mltl::Release(Box::new(phi2), a, b, Box::new(psi))),
{
    assert forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, Mltl::Release(Box::new(phi), a, b, Box::new(psi)))
        == semantics_mltl(pi, Mltl::Release(Box::new(phi2), a, b, Box::new(psi))) by {
        lemma_equiv_suffixes(pi, phi, phi2);
    }
}

/// Isabelle `release_CE_right` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn release_ce_right<A>(a: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>, psi2: Mltl<A>)
    requires
        semantic_equiv(psi, psi2),
    ensures
        semantic_equiv(Mltl::Release(Box::new(phi), a, b, Box::new(psi)), Mltl::Release(Box::new(phi), a, b, Box::new(psi2))),
{
    assert forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, Mltl::Release(Box::new(phi), a, b, Box::new(psi)))
        == semantics_mltl(pi, Mltl::Release(Box::new(phi), a, b, Box::new(psi2))) by {
        lemma_equiv_suffixes(pi, psi, psi2);
    }
}

// ---------------------------------------------------------------------------
// Boolean normal form (BNF): only True, Prop, Not, And, Until
// ---------------------------------------------------------------------------

/// `is_bnf` (Isabelle: `inductive`). Encoded as the recursive predicate given
/// by Isabelle's `inductive_simps`; the induction rule is `is_bnf_induct`.
pub open spec fn is_bnf<A>(f: Mltl<A>) -> bool
    decreases f,
{
    match f {
        Mltl::True | Mltl::Prop(_) => true,
        Mltl::Not(phi) => is_bnf(*phi),
        Mltl::And(phi, psi) | Mltl::Until(phi, _, _, psi) => is_bnf(*phi) && is_bnf(*psi),
        Mltl::False | Mltl::Or(_, _) | Mltl::Future(_, _, _) | Mltl::Global(_, _, _)
        | Mltl::Release(_, _, _, _) => false,
    }
}

/// `is_bnf.induct`
pub proof fn is_bnf_induct<A>(p: spec_fn(Mltl<A>) -> bool, f: Mltl<A>)
    requires
        is_bnf(f),
        p(Mltl::True),
        forall|q: A| #[trigger] p(Mltl::Prop(q)),
        forall|phi: Mltl<A>| is_bnf(phi) && p(phi) ==> #[trigger] p(Mltl::Not(Box::new(phi))),
        forall|phi: Mltl<A>, psi: Mltl<A>| is_bnf(phi) && p(phi) && is_bnf(psi) && p(psi)
            ==> #[trigger] p(Mltl::And(Box::new(phi), Box::new(psi))),
        forall|phi: Mltl<A>, psi: Mltl<A>, a: usize, b: usize| is_bnf(phi) && p(phi) && is_bnf(psi) && p(psi)
            ==> #[trigger] p(Mltl::Until(Box::new(phi), a, b, Box::new(psi))),
    ensures
        p(f),
    decreases f,
{
    match f {
        Mltl::True => {},
        Mltl::Prop(q) => { assert(p(Mltl::Prop(q))); },
        Mltl::Not(phi) => {
            is_bnf_induct(p, *phi);
            assert(p(Mltl::Not(Box::new(*phi))));
        },
        Mltl::And(phi, psi) => {
            is_bnf_induct(p, *phi);
            is_bnf_induct(p, *psi);
            assert(p(Mltl::And(Box::new(*phi), Box::new(*psi))));
        },
        Mltl::Until(phi, a, b, psi) => {
            is_bnf_induct(p, *phi);
            is_bnf_induct(p, *psi);
            assert(p(Mltl::Until(Box::new(*phi), a, b, Box::new(*psi))));
        },
        _ => {},
    }
}

/// `convert_bnf`: rewrite into BNF using the standard dualities.
pub open spec fn convert_bnf_spec<A>(f: Mltl<A>) -> Mltl<A>
    decreases f,
{
    match f {
        Mltl::True => Mltl::True,
        Mltl::False => Mltl::Not(Box::new(Mltl::True)),
        Mltl::Prop(p) => Mltl::Prop(p),
        Mltl::Not(phi) => Mltl::Not(Box::new(convert_bnf_spec(*phi))),
        Mltl::And(phi, psi) => Mltl::And(Box::new(convert_bnf_spec(*phi)), Box::new(convert_bnf_spec(*psi))),
        Mltl::Or(phi, psi) => Mltl::Not(Box::new(Mltl::And(
            Box::new(Mltl::Not(Box::new(convert_bnf_spec(*phi)))),
            Box::new(Mltl::Not(Box::new(convert_bnf_spec(*psi)))),
        ))),
        Mltl::Future(a, b, phi) => Mltl::Until(Box::new(Mltl::True), a, b, Box::new(convert_bnf_spec(*phi))),
        Mltl::Global(a, b, phi) => Mltl::Not(Box::new(Mltl::Until(
            Box::new(Mltl::True), a, b, Box::new(Mltl::Not(Box::new(convert_bnf_spec(*phi)))),
        ))),
        Mltl::Until(phi, a, b, psi) => Mltl::Until(Box::new(convert_bnf_spec(*phi)), a, b, Box::new(convert_bnf_spec(*psi))),
        Mltl::Release(phi, a, b, psi) => Mltl::Not(Box::new(Mltl::Until(
            Box::new(Mltl::Not(Box::new(convert_bnf_spec(*phi)))), a, b,
            Box::new(Mltl::Not(Box::new(convert_bnf_spec(*psi)))),
        ))),
    }
}

/// Isabelle `convert_bnf_is_bnf` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn convert_bnf_is_bnf<A>(f: Mltl<A>)
    ensures
        is_bnf(convert_bnf_spec(f)),
    decreases f,
{
    reveal_with_fuel(is_bnf, 4);
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => {},
        Mltl::Not(phi) | Mltl::Future(_, _, phi) | Mltl::Global(_, _, phi) => convert_bnf_is_bnf(*phi),
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) | Mltl::Until(phi, _, _, psi) | Mltl::Release(phi, _, _, psi) => {
            convert_bnf_is_bnf(*phi);
            convert_bnf_is_bnf(*psi);
        },
    }
}

/// Isabelle `convert_bnf_welldef` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn convert_bnf_welldef<A>(f: Mltl<A>)
    requires
        intervals_welldef(f),
    ensures
        intervals_welldef(convert_bnf_spec(f)),
    decreases f,
{
    reveal_with_fuel(intervals_welldef, 4);
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => {},
        Mltl::Not(phi) | Mltl::Future(_, _, phi) | Mltl::Global(_, _, phi) => convert_bnf_welldef(*phi),
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) | Mltl::Until(phi, _, _, psi) | Mltl::Release(phi, _, _, psi) => {
            convert_bnf_welldef(*phi);
            convert_bnf_welldef(*psi);
        },
    }
}

/// `intervals_welldef φ ⟹ φ ≡_m convert_bnf φ`
pub proof fn convert_bnf_equiv<A>(f: Mltl<A>)
    requires
        intervals_welldef(f),
    ensures
        semantic_equiv(f, convert_bnf_spec(f)),
    decreases f,
{
    match f {
        Mltl::True | Mltl::Prop(_) => {},
        Mltl::False => {
            assert(semantic_equiv(f, convert_bnf_spec(f))) by { reveal_with_fuel(semantics_mltl, 2); }
        },
        Mltl::Not(phi) => {
            convert_bnf_equiv(*phi);
            not_ce(*phi, convert_bnf_spec(*phi));
        },
        Mltl::And(phi, psi) => {
            convert_bnf_equiv(*phi);
            convert_bnf_equiv(*psi);
            and_ce_left(*phi, convert_bnf_spec(*phi), *psi);
            and_ce_right(convert_bnf_spec(*phi), *psi, convert_bnf_spec(*psi));
            semantic_equiv_transitive(f, Mltl::And(Box::new(convert_bnf_spec(*phi)), psi), convert_bnf_spec(f));
        },
        Mltl::Or(phi, psi) => {
            convert_bnf_equiv(*phi);
            convert_bnf_equiv(*psi);
            let (c1, c2) = (convert_bnf_spec(*phi), convert_bnf_spec(*psi));
            assert forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, f) == semantics_mltl(pi, convert_bnf_spec(f)) by {
                reveal_with_fuel(semantics_mltl, 3);
                assert(semantics_mltl(pi, *phi) == semantics_mltl(pi, c1));
                assert(semantics_mltl(pi, *psi) == semantics_mltl(pi, c2));
            }
        },
        Mltl::Future(a, b, phi) => {
            convert_bnf_equiv(*phi);
            future_ce(a, b, *phi, convert_bnf_spec(*phi));
            future_as_until(a, b, convert_bnf_spec(*phi));
            semantic_equiv_transitive(f, Mltl::Future(a, b, Box::new(convert_bnf_spec(*phi))), convert_bnf_spec(f));
        },
        Mltl::Global(a, b, phi) => {
            convert_bnf_equiv(*phi);
            let c = convert_bnf_spec(*phi);
            globally_ce(a, b, *phi, c);
            globally_future_dual(a, b, c);
            future_as_until(a, b, Mltl::Not(Box::new(c)));
            let fut = Mltl::Future(a, b, Box::new(Mltl::Not(Box::new(c))));
            let unt = Mltl::Until(Box::new(Mltl::True), a, b, Box::new(Mltl::Not(Box::new(c))));
            not_ce(fut, unt);
            semantic_equiv_transitive(f, Mltl::Global(a, b, Box::new(c)), Mltl::Not(Box::new(fut)));
            semantic_equiv_transitive(f, Mltl::Not(Box::new(fut)), convert_bnf_spec(f));
        },
        Mltl::Until(phi, a, b, psi) => {
            convert_bnf_equiv(*phi);
            convert_bnf_equiv(*psi);
            until_ce_left(a, b, *phi, convert_bnf_spec(*phi), *psi);
            until_ce_right(a, b, convert_bnf_spec(*phi), *psi, convert_bnf_spec(*psi));
            semantic_equiv_transitive(f, Mltl::Until(Box::new(convert_bnf_spec(*phi)), a, b, psi), convert_bnf_spec(f));
        },
        Mltl::Release(phi, a, b, psi) => {
            convert_bnf_equiv(*phi);
            convert_bnf_equiv(*psi);
            let (c1, c2) = (convert_bnf_spec(*phi), convert_bnf_spec(*psi));
            release_ce_left(a, b, *phi, c1, *psi);
            release_ce_right(a, b, c1, *psi, c2);
            semantic_equiv_transitive(f, Mltl::Release(Box::new(c1), a, b, psi), Mltl::Release(Box::new(c1), a, b, Box::new(c2)));
            release_until_dual(a, b, c1, c2);
            semantic_equiv_transitive(f, Mltl::Release(Box::new(c1), a, b, Box::new(c2)), convert_bnf_spec(f));
        },
    }
}

/// Isabelle `convert_bnf_complen` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn convert_bnf_complen<A>(f: Mltl<A>)
    ensures
        complen_mltl(f) == complen_mltl(convert_bnf_spec(f)),
    decreases f,
{
    reveal_with_fuel(complen_mltl, 4);
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => {},
        Mltl::Not(phi) | Mltl::Future(_, _, phi) | Mltl::Global(_, _, phi) => convert_bnf_complen(*phi),
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) | Mltl::Until(phi, _, _, psi) | Mltl::Release(phi, _, _, psi) => {
            convert_bnf_complen(*phi);
            convert_bnf_complen(*psi);
        },
    }
}

// ---------------------------------------------------------------------------
// r2u2 form  (MLTL_Properties_Extended.thy, section "r2u2 Form"; ROOT copy)
// ---------------------------------------------------------------------------

/// `is_r2u2_form` (Isabelle: `inductive`): BNF plus `False`. These are the
/// formulas the R2U2 engine model evaluates directly.
pub open spec fn is_r2u2_form<A>(f: Mltl<A>) -> bool
    decreases f,
{
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => true,
        Mltl::Not(phi) => is_r2u2_form(*phi),
        Mltl::And(phi, psi) | Mltl::Until(phi, _, _, psi) => is_r2u2_form(*phi) && is_r2u2_form(*psi),
        Mltl::Or(_, _) | Mltl::Future(_, _, _) | Mltl::Global(_, _, _) | Mltl::Release(_, _, _, _) => false,
    }
}

/// `convert_r2u2_form`: as `convert_bnf`, but `False` stays `False`.
pub open spec fn convert_r2u2_form<A>(f: Mltl<A>) -> Mltl<A>
    decreases f,
{
    match f {
        Mltl::True => Mltl::True,
        Mltl::False => Mltl::False,
        Mltl::Prop(p) => Mltl::Prop(p),
        Mltl::Not(phi) => Mltl::Not(Box::new(convert_r2u2_form(*phi))),
        Mltl::And(phi, psi) => Mltl::And(Box::new(convert_r2u2_form(*phi)), Box::new(convert_r2u2_form(*psi))),
        Mltl::Or(phi, psi) => Mltl::Not(Box::new(Mltl::And(
            Box::new(Mltl::Not(Box::new(convert_r2u2_form(*phi)))),
            Box::new(Mltl::Not(Box::new(convert_r2u2_form(*psi)))),
        ))),
        Mltl::Future(a, b, phi) => Mltl::Until(Box::new(Mltl::True), a, b, Box::new(convert_r2u2_form(*phi))),
        Mltl::Global(a, b, phi) => Mltl::Not(Box::new(Mltl::Until(
            Box::new(Mltl::True), a, b, Box::new(Mltl::Not(Box::new(convert_r2u2_form(*phi)))),
        ))),
        Mltl::Until(phi, a, b, psi) => Mltl::Until(Box::new(convert_r2u2_form(*phi)), a, b, Box::new(convert_r2u2_form(*psi))),
        Mltl::Release(phi, a, b, psi) => Mltl::Not(Box::new(Mltl::Until(
            Box::new(Mltl::Not(Box::new(convert_r2u2_form(*phi)))), a, b,
            Box::new(Mltl::Not(Box::new(convert_r2u2_form(*psi)))),
        ))),
    }
}

/// `convert_r2u2_form_is_r2u2_form`
pub proof fn convert_r2u2_form_is_r2u2_form<A>(f: Mltl<A>)
    ensures
        is_r2u2_form(convert_r2u2_form(f)),
    decreases f,
{
    reveal_with_fuel(is_r2u2_form, 4);
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => {},
        Mltl::Not(phi) | Mltl::Future(_, _, phi) | Mltl::Global(_, _, phi) => convert_r2u2_form_is_r2u2_form(*phi),
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) | Mltl::Until(phi, _, _, psi) | Mltl::Release(phi, _, _, psi) => {
            convert_r2u2_form_is_r2u2_form(*phi);
            convert_r2u2_form_is_r2u2_form(*psi);
        },
    }
}

/// `convert_r2u2_form_welldef_intervals`
pub proof fn convert_r2u2_form_welldef_intervals<A>(f: Mltl<A>)
    requires
        intervals_welldef(f),
    ensures
        intervals_welldef(convert_r2u2_form(f)),
    decreases f,
{
    reveal_with_fuel(intervals_welldef, 4);
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => {},
        Mltl::Not(phi) | Mltl::Future(_, _, phi) | Mltl::Global(_, _, phi) => convert_r2u2_form_welldef_intervals(*phi),
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) | Mltl::Until(phi, _, _, psi) | Mltl::Release(phi, _, _, psi) => {
            convert_r2u2_form_welldef_intervals(*phi);
            convert_r2u2_form_welldef_intervals(*psi);
        },
    }
}

/// Formulas already in r2u2 form are left unchanged.
pub proof fn convert_r2u2_form_id<A>(f: Mltl<A>)
    requires
        is_r2u2_form(f),
    ensures
        convert_r2u2_form(f) == f,
    decreases f,
{
    match f {
        Mltl::Not(phi) => convert_r2u2_form_id(*phi),
        Mltl::And(phi, psi) | Mltl::Until(phi, _, _, psi) => {
            convert_r2u2_form_id(*phi);
            convert_r2u2_form_id(*psi);
        },
        _ => {},
    }
}

/// `convert_r2u2_form_equiv`: `intervals_welldef φ ⟹ φ ≡_m convert_r2u2_form φ`
pub proof fn convert_r2u2_form_equiv<A>(f: Mltl<A>)
    requires
        intervals_welldef(f),
    ensures
        semantic_equiv(f, convert_r2u2_form(f)),
    decreases f,
{
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => {},
        Mltl::Not(phi) => {
            convert_r2u2_form_equiv(*phi);
            not_ce(*phi, convert_r2u2_form(*phi));
        },
        Mltl::And(phi, psi) => {
            convert_r2u2_form_equiv(*phi);
            convert_r2u2_form_equiv(*psi);
            and_ce_left(*phi, convert_r2u2_form(*phi), *psi);
            and_ce_right(convert_r2u2_form(*phi), *psi, convert_r2u2_form(*psi));
            semantic_equiv_transitive(f, Mltl::And(Box::new(convert_r2u2_form(*phi)), psi), convert_r2u2_form(f));
        },
        Mltl::Or(phi, psi) => {
            convert_r2u2_form_equiv(*phi);
            convert_r2u2_form_equiv(*psi);
            let (c1, c2) = (convert_r2u2_form(*phi), convert_r2u2_form(*psi));
            assert forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, f) == semantics_mltl(pi, convert_r2u2_form(f)) by {
                reveal_with_fuel(semantics_mltl, 3);
                assert(semantics_mltl(pi, *phi) == semantics_mltl(pi, c1));
                assert(semantics_mltl(pi, *psi) == semantics_mltl(pi, c2));
            }
        },
        Mltl::Future(a, b, phi) => {
            convert_r2u2_form_equiv(*phi);
            future_ce(a, b, *phi, convert_r2u2_form(*phi));
            future_as_until(a, b, convert_r2u2_form(*phi));
            semantic_equiv_transitive(f, Mltl::Future(a, b, Box::new(convert_r2u2_form(*phi))), convert_r2u2_form(f));
        },
        Mltl::Global(a, b, phi) => {
            convert_r2u2_form_equiv(*phi);
            let c = convert_r2u2_form(*phi);
            globally_ce(a, b, *phi, c);
            globally_future_dual(a, b, c);
            future_as_until(a, b, Mltl::Not(Box::new(c)));
            let fut = Mltl::Future(a, b, Box::new(Mltl::Not(Box::new(c))));
            let unt = Mltl::Until(Box::new(Mltl::True), a, b, Box::new(Mltl::Not(Box::new(c))));
            not_ce(fut, unt);
            semantic_equiv_transitive(f, Mltl::Global(a, b, Box::new(c)), Mltl::Not(Box::new(fut)));
            semantic_equiv_transitive(f, Mltl::Not(Box::new(fut)), convert_r2u2_form(f));
        },
        Mltl::Until(phi, a, b, psi) => {
            convert_r2u2_form_equiv(*phi);
            convert_r2u2_form_equiv(*psi);
            until_ce_left(a, b, *phi, convert_r2u2_form(*phi), *psi);
            until_ce_right(a, b, convert_r2u2_form(*phi), *psi, convert_r2u2_form(*psi));
            semantic_equiv_transitive(f, Mltl::Until(Box::new(convert_r2u2_form(*phi)), a, b, psi), convert_r2u2_form(f));
        },
        Mltl::Release(phi, a, b, psi) => {
            convert_r2u2_form_equiv(*phi);
            convert_r2u2_form_equiv(*psi);
            let (c1, c2) = (convert_r2u2_form(*phi), convert_r2u2_form(*psi));
            release_ce_left(a, b, *phi, c1, *psi);
            release_ce_right(a, b, c1, *psi, c2);
            semantic_equiv_transitive(f, Mltl::Release(Box::new(c1), a, b, psi), Mltl::Release(Box::new(c1), a, b, Box::new(c2)));
            release_until_dual(a, b, c1, c2);
            semantic_equiv_transitive(f, Mltl::Release(Box::new(c1), a, b, Box::new(c2)), convert_r2u2_form(f));
        },
    }
}

/// Isabelle `bnf_convert_bnf` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn bnf_convert_bnf<A>(f: Mltl<A>)
    requires
        is_bnf(f),
    ensures
        convert_bnf_spec(f) == f,
    decreases f,
{
    match f {
        Mltl::Not(phi) => bnf_convert_bnf(*phi),
        Mltl::And(phi, psi) | Mltl::Until(phi, _, _, psi) => {
            bnf_convert_bnf(*phi);
            bnf_convert_bnf(*psi);
        },
        _ => {},
    }
}

/// Isabelle `convert_bnf_convert_bnf` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn convert_bnf_convert_bnf<A>(f: Mltl<A>)
    ensures
        convert_bnf_spec(convert_bnf_spec(f)) == convert_bnf_spec(f),
{
    convert_bnf_is_bnf(f);
    bnf_convert_bnf(convert_bnf_spec(f));
}

// ---------------------------------------------------------------------------
// Semantic unrolling lemmas (cases a = b and a < b)
// ---------------------------------------------------------------------------

/// `complen φ ≤ length π` for a temporal operator with upper bound `b`
/// implies `b < length π` (helper used by every unrolling lemma).
proof fn lemma_complen_bound<A>(pi: Seq<Set<A>>, f: Mltl<A>)
    requires
        pi.len() >= complen_mltl(f),
    ensures
        f is Future ==> f->Future_1 < pi.len(),
        f is Global ==> f->Global_1 < pi.len(),
        f is Until ==> f->Until_2 < pi.len(),
        f is Release ==> f->Release_2 < pi.len(),
{
    match f {
        Mltl::Future(_, _, phi) | Mltl::Global(_, _, phi) => complen_geq_one(*phi),
        Mltl::Until(_, _, _, psi) | Mltl::Release(_, _, _, psi) => complen_geq_one(*psi),
        _ => {},
    }
}

/// Isabelle `until_base_mltl_semantics` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn until_base_mltl_semantics<A>(pi: Seq<Set<A>>, a: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        pi.len() > a,
    ensures
        semantics_mltl(pi, Mltl::Until(Box::new(phi), a, a, Box::new(psi))) == semantics_mltl(drop(pi, a as nat), psi),
{
}

/// Isabelle `until_unrolling_mltl_semantics` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn until_unrolling_mltl_semantics<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        a < b,
        pi.len() >= complen_mltl(Mltl::Until(Box::new(phi), a, b, Box::new(psi))),
    ensures
        semantics_mltl(pi, Mltl::Until(Box::new(phi), a, b, Box::new(psi))) == (
            semantics_mltl(drop(pi, a as nat), psi) || (semantics_mltl(drop(pi, a as nat), phi)
                && semantics_mltl(pi, Mltl::Until(Box::new(phi), (a + 1) as usize, b, Box::new(psi))))),
{
    lemma_complen_bound(pi, Mltl::Until(Box::new(phi), a, b, Box::new(psi)));
    let lhs = semantics_mltl(pi, Mltl::Until(Box::new(phi), a, b, Box::new(psi)));
    let rest = semantics_mltl(pi, Mltl::Until(Box::new(phi), (a + 1) as usize, b, Box::new(psi)));
    if lhs {
        let i = choose|i: nat| (a <= i && i <= b) && (semantics_mltl(drop(pi, i), psi)
            && forall|j: nat| (j >= a && j < i) ==> semantics_mltl(#[trigger] drop(pi, j), phi));
        if i > a {
            assert(semantics_mltl(drop(pi, a as nat), phi));
            assert(forall|j: nat| (j >= a + 1 && j < i) ==> semantics_mltl(#[trigger] drop(pi, j), phi));
            assert(rest);
        }
    }
    if semantics_mltl(drop(pi, a as nat), psi) {
        assert(forall|j: nat| (j >= a && j < a) ==> semantics_mltl(#[trigger] drop(pi, j), phi));
        assert(lhs);
    }
    if semantics_mltl(drop(pi, a as nat), phi) && rest {
        let i = choose|i: nat| (a + 1 <= i && i <= b) && (semantics_mltl(drop(pi, i), psi)
            && forall|j: nat| (j >= a + 1 && j < i) ==> semantics_mltl(#[trigger] drop(pi, j), phi));
        assert(forall|j: nat| (j >= a && j < i) ==> semantics_mltl(#[trigger] drop(pi, j), phi));
        assert(lhs);
    }
}

/// Isabelle `future_base_mltl_semantics` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn future_base_mltl_semantics<A>(pi: Seq<Set<A>>, a: usize, psi: Mltl<A>)
    requires
        pi.len() > a,
    ensures
        semantics_mltl(pi, Mltl::Future(a, a, Box::new(psi))) == semantics_mltl(drop(pi, a as nat), psi),
{
}

/// Isabelle `future_unrolling_mltl_semantics` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn future_unrolling_mltl_semantics<A>(pi: Seq<Set<A>>, a: usize, b: usize, psi: Mltl<A>)
    requires
        a < b,
        pi.len() >= complen_mltl(Mltl::Future(a, b, Box::new(psi))),
    ensures
        semantics_mltl(pi, Mltl::Future(a, b, Box::new(psi))) == (
            semantics_mltl(drop(pi, a as nat), psi)
                || semantics_mltl(pi, Mltl::Future((a + 1) as usize, b, Box::new(psi)))),
{
    lemma_complen_bound(pi, Mltl::Future(a, b, Box::new(psi)));
    if semantics_mltl(pi, Mltl::Future(a, b, Box::new(psi))) {
        let i = choose|i: nat| (a <= i && i <= b) && semantics_mltl(drop(pi, i), psi);
        if i > a {
            assert(semantics_mltl(pi, Mltl::Future((a + 1) as usize, b, Box::new(psi))));
        }
    }
}

/// Isabelle `global_base_mltl_semantics` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn global_base_mltl_semantics<A>(pi: Seq<Set<A>>, a: usize, psi: Mltl<A>)
    requires
        pi.len() > a,
    ensures
        semantics_mltl(pi, Mltl::Global(a, a, Box::new(psi))) == semantics_mltl(drop(pi, a as nat), psi),
{
    if semantics_mltl(drop(pi, a as nat), psi) {
        assert(forall|i: nat| (a <= i && i <= a) ==> semantics_mltl(#[trigger] drop(pi, i), psi));
    }
}

/// Isabelle `global_unrolling_mltl_semantics` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn global_unrolling_mltl_semantics<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>)
    requires
        a < b,
        pi.len() >= complen_mltl(Mltl::Global(a, b, Box::new(phi))),
    ensures
        semantics_mltl(pi, Mltl::Global(a, b, Box::new(phi))) == (
            semantics_mltl(drop(pi, a as nat), phi)
                && semantics_mltl(pi, Mltl::Global((a + 1) as usize, b, Box::new(phi)))),
{
    lemma_complen_bound(pi, Mltl::Global(a, b, Box::new(phi)));
    if semantics_mltl(drop(pi, a as nat), phi) && semantics_mltl(pi, Mltl::Global((a + 1) as usize, b, Box::new(phi))) {
        assert(forall|i: nat| (a <= i && i <= b) ==> semantics_mltl(#[trigger] drop(pi, i), phi));
    }
}

/// Isabelle `release_base_mltl_semantics` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn release_base_mltl_semantics<A>(pi: Seq<Set<A>>, a: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        pi.len() > a,
    ensures
        semantics_mltl(pi, Mltl::Release(Box::new(phi), a, a, Box::new(psi))) == semantics_mltl(drop(pi, a as nat), psi),
{
    if semantics_mltl(drop(pi, a as nat), psi) {
        assert(forall|i: nat| (a <= i && i <= a) ==> semantics_mltl(#[trigger] drop(pi, i), psi));
    }
}

/// Isabelle `release_unrolling_mltl_semantics` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn release_unrolling_mltl_semantics<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        a < b,
        pi.len() >= complen_mltl(Mltl::Release(Box::new(phi), a, b, Box::new(psi))),
    ensures
        semantics_mltl(pi, Mltl::Release(Box::new(phi), a, b, Box::new(psi))) == (
            semantics_mltl(drop(pi, a as nat), psi) && (semantics_mltl(drop(pi, a as nat), phi)
                || semantics_mltl(pi, Mltl::Release(Box::new(phi), (a + 1) as usize, b, Box::new(psi))))),
{
    lemma_complen_bound(pi, Mltl::Release(Box::new(phi), a, b, Box::new(psi)));
    let lhs = semantics_mltl(pi, Mltl::Release(Box::new(phi), a, b, Box::new(psi)));
    let rest = semantics_mltl(pi, Mltl::Release(Box::new(phi), (a + 1) as usize, b, Box::new(psi)));
    let pa = semantics_mltl(drop(pi, a as nat), phi);
    let qa = semantics_mltl(drop(pi, a as nat), psi);
    if lhs {
        if forall|i: nat| (a <= i && i <= b) ==> semantics_mltl(#[trigger] drop(pi, i), psi) {
            assert(qa);
            assert(forall|i: nat| (a + 1 <= i && i <= b) ==> semantics_mltl(#[trigger] drop(pi, i), psi));
        } else {
            let j = choose|j: nat| (j >= a && j <= nat_sub(b as nat, 1)) && semantics_mltl(drop(pi, j), phi)
                && forall|k: nat| (a <= k && k <= j) ==> semantics_mltl(#[trigger] drop(pi, k), psi);
            assert(qa);
            if j > a {
                assert(forall|k: nat| (a + 1 <= k && k <= j) ==> semantics_mltl(#[trigger] drop(pi, k), psi));
                assert(rest);
            }
        }
    }
    if qa && pa {
        assert(forall|k: nat| (a <= k && k <= a) ==> semantics_mltl(#[trigger] drop(pi, k), psi));
        assert(lhs);
    }
    if qa && rest {
        if forall|i: nat| (a + 1 <= i && i <= b) ==> semantics_mltl(#[trigger] drop(pi, i), psi) {
            assert(forall|i: nat| (a <= i && i <= b) ==> semantics_mltl(#[trigger] drop(pi, i), psi));
        } else {
            let j = choose|j: nat| (j >= a + 1 && j <= nat_sub(b as nat, 1)) && semantics_mltl(drop(pi, j), phi)
                && forall|k: nat| (a + 1 <= k && k <= j) ==> semantics_mltl(#[trigger] drop(pi, k), psi);
            assert(forall|k: nat| (a <= k && k <= j) ==> semantics_mltl(#[trigger] drop(pi, k), psi));
        }
        assert(lhs);
    }
}

// ---------------------------------------------------------------------------
// Normalized shifted-trace semantic unrolling
// ---------------------------------------------------------------------------

/// Isabelle `bounded_exists_shift` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn bounded_exists_shift(p: spec_fn(nat) -> bool, k: nat, b: nat)
    requires
        k <= b,
    ensures
        (exists|i: nat| k <= i && i <= b && #[trigger] p(i))
            == (exists|j: nat| j <= b - k && #[trigger] p(j + k)),
{
    if exists|i: nat| k <= i && i <= b && #[trigger] p(i) {
        let i = choose|i: nat| k <= i && i <= b && #[trigger] p(i);
        assert(p((i - k) as nat + k));
    }
    if exists|j: nat| j <= b - k && #[trigger] p(j + k) {
        let j = choose|j: nat| j <= b - k && #[trigger] p(j + k);
        assert(p(j + k));
    }
}

/// Isabelle `bounded_forall_shift` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn bounded_forall_shift(p: spec_fn(nat) -> bool, k: nat, b: nat)
    requires
        k <= b,
    ensures
        (forall|i: nat| k <= i && i <= b ==> #[trigger] p(i))
            == (forall|j: nat| j <= b - k ==> #[trigger] p(j + k)),
{
    if forall|j: nat| j <= b - k ==> #[trigger] p(j + k) {
        assert forall|i: nat| k <= i && i <= b implies #[trigger] p(i) by {
            assert(p((i - k) as nat + k));
        }
    }
}

/// Isabelle `bounded_until_shift` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn bounded_until_shift(q: spec_fn(nat) -> bool, p: spec_fn(nat) -> bool, k: nat, b: nat)
    requires
        k <= b,
    ensures
        (exists|i: nat| k <= i && i <= b && #[trigger] q(i) && (forall|m: nat| k <= m && m < i ==> #[trigger] p(m)))
            == (exists|j: nat| j <= b - k && #[trigger] q(j + k) && (forall|n: nat| n < j ==> #[trigger] p(n + k))),
{
    if exists|i: nat| k <= i && i <= b && #[trigger] q(i) && (forall|m: nat| k <= m && m < i ==> #[trigger] p(m)) {
        let i = choose|i: nat| k <= i && i <= b && #[trigger] q(i) && (forall|m: nat| k <= m && m < i ==> #[trigger] p(m));
        let j = (i - k) as nat;
        assert(q(j + k));
        assert forall|n: nat| n < j implies #[trigger] p(n + k) by {}
    }
    if exists|j: nat| j <= b - k && #[trigger] q(j + k) && (forall|n: nat| n < j ==> #[trigger] p(n + k)) {
        let j = choose|j: nat| j <= b - k && #[trigger] q(j + k) && (forall|n: nat| n < j ==> #[trigger] p(n + k));
        assert forall|m: nat| k <= m && m < j + k implies #[trigger] p(m) by {
            assert(p((m - k) as nat + k));
        }
        assert(q(j + k));
    }
}

/// `k ≤ b ⟹ (π ⊨ F[k,b] φ) = (drop k π ⊨ F[0,b-k] φ)`
pub proof fn semantic_shift_f<A>(pi: Seq<Set<A>>, k: usize, b: usize, phi: Mltl<A>)
    requires
        k <= b,
    ensures
        semantics_mltl(pi, Mltl::Future(k, b, Box::new(phi)))
            == semantics_mltl(drop(pi, k as nat), Mltl::Future(0, (b - k) as usize, Box::new(phi))),
{
    let d = drop(pi, k as nat);
    lemma_drop_len(pi, k as nat);
    assert forall|j: nat| #[trigger] drop(d, j) == drop(pi, (k + j) as nat) by { lemma_drop_drop(pi, k as nat, j); }
    if semantics_mltl(pi, Mltl::Future(k, b, Box::new(phi))) {
        let i = choose|i: nat| (k <= i && i <= b) && semantics_mltl(drop(pi, i), phi);
        assert(drop(d, (i - k) as nat) == drop(pi, i));
    }
}

/// `k ≤ b ⟹ (π ⊨ φ U[k,b] ψ) = (drop k π ⊨ φ U[0,b-k] ψ)`
pub proof fn semantic_shift_u<A>(pi: Seq<Set<A>>, k: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        k <= b,
    ensures
        semantics_mltl(pi, Mltl::Until(Box::new(phi), k, b, Box::new(psi)))
            == semantics_mltl(drop(pi, k as nat), Mltl::Until(Box::new(phi), 0, (b - k) as usize, Box::new(psi))),
{
    let d = drop(pi, k as nat);
    lemma_drop_len(pi, k as nat);
    assert forall|j: nat| #[trigger] drop(d, j) == drop(pi, (k + j) as nat) by { lemma_drop_drop(pi, k as nat, j); }
    if semantics_mltl(pi, Mltl::Until(Box::new(phi), k, b, Box::new(psi))) {
        let i = choose|i: nat| (k <= i && i <= b) && (semantics_mltl(drop(pi, i), psi)
            && forall|j: nat| (j >= k && j < i) ==> semantics_mltl(#[trigger] drop(pi, j), phi));
        let i2 = (i - k) as nat;
        assert(drop(d, i2) == drop(pi, i));
        assert forall|j: nat| (j >= 0 && j < i2) implies semantics_mltl(#[trigger] drop(d, j), phi) by {
            assert(drop(d, j) == drop(pi, (k + j) as nat));
        }
    }
    if semantics_mltl(d, Mltl::Until(Box::new(phi), 0, (b - k) as usize, Box::new(psi))) {
        let i2 = choose|i: nat| (0 <= i && i <= b - k) && (semantics_mltl(drop(d, i), psi)
            && forall|j: nat| (j >= 0 && j < i) ==> semantics_mltl(#[trigger] drop(d, j), phi));
        assert(drop(d, i2) == drop(pi, (k + i2) as nat));
        assert forall|j: nat| (j >= k && j < k + i2) implies semantics_mltl(#[trigger] drop(pi, j), phi) by {
            assert(drop(d, (j - k) as nat) == drop(pi, j));
        }
    }
}

/// `k ≤ b ⟹ (π ⊨ G[k,b] φ) = (drop k π ⊨ G[0,b-k] φ)`
pub proof fn semantic_shift_g<A>(pi: Seq<Set<A>>, k: usize, b: usize, phi: Mltl<A>)
    requires
        k <= b,
    ensures
        semantics_mltl(pi, Mltl::Global(k, b, Box::new(phi)))
            == semantics_mltl(drop(pi, k as nat), Mltl::Global(0, (b - k) as usize, Box::new(phi))),
{
    let d = drop(pi, k as nat);
    lemma_drop_len(pi, k as nat);
    assert forall|j: nat| #[trigger] drop(d, j) == drop(pi, (k + j) as nat) by { lemma_drop_drop(pi, k as nat, j); }
    if semantics_mltl(d, Mltl::Global(0, (b - k) as usize, Box::new(phi))) && pi.len() > k {
        assert forall|i: nat| (k <= i && i <= b) implies semantics_mltl(#[trigger] drop(pi, i), phi) by {
            assert(drop(d, (i - k) as nat) == drop(pi, i));
        }
    }
}

/// `k ≤ b ⟹ (π ⊨ φ R[k,b] ψ) = (drop k π ⊨ φ R[0,b-k] ψ)` (via the duals)
pub proof fn semantic_shift_r<A>(pi: Seq<Set<A>>, k: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        k <= b,
    ensures
        semantics_mltl(pi, Mltl::Release(Box::new(phi), k, b, Box::new(psi)))
            == semantics_mltl(drop(pi, k as nat), Mltl::Release(Box::new(phi), 0, (b - k) as usize, Box::new(psi))),
{
    let nphi = Mltl::Not(Box::new(phi));
    let npsi = Mltl::Not(Box::new(psi));
    release_until_dual(k, b, phi, psi);
    release_until_dual(0, (b - k) as usize, phi, psi);
    semantic_shift_u(pi, k, b, nphi, npsi);
    assert(semantics_mltl(pi, Mltl::Release(Box::new(phi), k, b, Box::new(psi)))
        == !semantics_mltl(pi, Mltl::Until(Box::new(nphi), k, b, Box::new(npsi))));
    assert(semantics_mltl(drop(pi, k as nat), Mltl::Release(Box::new(phi), 0, (b - k) as usize, Box::new(psi)))
        == !semantics_mltl(drop(pi, k as nat), Mltl::Until(Box::new(nphi), 0, (b - k) as usize, Box::new(npsi))));
}

/// Isabelle `semantic_unroll_F` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn semantic_unroll_f<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>)
    requires
        a < b,
        complen_mltl(Mltl::Future(a, b, Box::new(phi))) <= pi.len(),
    ensures
        semantics_mltl(pi, Mltl::Future(a, b, Box::new(phi))) == (semantics_mltl(drop(pi, a as nat), phi)
            || semantics_mltl(drop(pi, (a + 1) as nat), Mltl::Future(0, (b - a - 1) as usize, Box::new(phi)))),
{
    future_unrolling_mltl_semantics(pi, a, b, phi);
    semantic_shift_f(pi, (a + 1) as usize, b, phi);
}

/// Isabelle `semantic_unroll_U` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn semantic_unroll_u<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        a < b,
        complen_mltl(Mltl::Until(Box::new(phi), a, b, Box::new(psi))) <= pi.len(),
    ensures
        semantics_mltl(pi, Mltl::Until(Box::new(phi), a, b, Box::new(psi))) == (semantics_mltl(drop(pi, a as nat), psi)
            || (semantics_mltl(drop(pi, a as nat), phi)
                && semantics_mltl(drop(pi, (a + 1) as nat), Mltl::Until(Box::new(phi), 0, (b - a - 1) as usize, Box::new(psi))))),
{
    until_unrolling_mltl_semantics(pi, a, b, phi, psi);
    semantic_shift_u(pi, (a + 1) as usize, b, phi, psi);
}

/// Isabelle `semantic_unroll_G` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn semantic_unroll_g<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>)
    requires
        a < b,
        complen_mltl(Mltl::Global(a, b, Box::new(phi))) <= pi.len(),
    ensures
        semantics_mltl(pi, Mltl::Global(a, b, Box::new(phi))) == (semantics_mltl(drop(pi, a as nat), phi)
            && semantics_mltl(drop(pi, (a + 1) as nat), Mltl::Global(0, (b - a - 1) as usize, Box::new(phi)))),
{
    global_unrolling_mltl_semantics(pi, a, b, phi);
    semantic_shift_g(pi, (a + 1) as usize, b, phi);
}

/// Isabelle `semantic_unroll_R` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn semantic_unroll_r<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        a < b,
        complen_mltl(Mltl::Release(Box::new(phi), a, b, Box::new(psi))) <= pi.len(),
    ensures
        semantics_mltl(pi, Mltl::Release(Box::new(phi), a, b, Box::new(psi))) == (semantics_mltl(drop(pi, a as nat), psi)
            && (semantics_mltl(drop(pi, a as nat), phi)
                || semantics_mltl(drop(pi, (a + 1) as nat), Mltl::Release(Box::new(phi), 0, (b - a - 1) as usize, Box::new(psi))))),
{
    release_unrolling_mltl_semantics(pi, a, b, phi, psi);
    semantic_shift_r(pi, (a + 1) as usize, b, phi, psi);
}

// ---------------------------------------------------------------------------
// Executable semantic evaluation (spec-level; exec counterpart is T2.7)
// ---------------------------------------------------------------------------
// The checked evaluator `mltl_eval` does the interval and end-of-trace checks
// once when entering a temporal operator; `mltl_eval_unchecked` then follows
// the base/recursive cases of the unrolling lemmas. Nested subformulas go back
// through `mltl_eval` on the new suffix.

/// Isabelle `mltl_eval_interval_width` (`MLTL_Properties_Extended.thy`, unpublished).
pub open spec fn mltl_eval_interval_width<A>(f: Mltl<A>) -> nat {
    match f {
        Mltl::Future(a, b, _) | Mltl::Global(a, b, _) => nat_sub(b as nat, a as nat),
        Mltl::Until(_, a, b, _) | Mltl::Release(_, a, b, _) => nat_sub(b as nat, a as nat),
        _ => 0,
    }
}

/// `mltl_eval` (Isabelle: `function`, mutually recursive with
/// `mltl_eval_unchecked`; termination by lexicographic `size φ`, interval
/// width, checked-before-unchecked. Here `depth_mltl` replaces `size`.)
pub open spec fn mltl_eval_spec<A>(f: Mltl<A>, pi: Seq<Set<A>>) -> bool
    decreases depth_mltl(f), mltl_eval_interval_width(f), 1nat,
    via mltl_eval_spec_decreases::<A>
{
    match f {
        Mltl::True => true,
        Mltl::False => false,
        Mltl::Prop(q) => pi.len() != 0 && pi[0].contains(q),
        Mltl::Not(phi) => !mltl_eval_spec(*phi, pi),
        Mltl::And(phi, psi) => mltl_eval_spec(*phi, pi) && mltl_eval_spec(*psi, pi),
        Mltl::Or(phi, psi) => mltl_eval_spec(*phi, pi) || mltl_eval_spec(*psi, pi),
        Mltl::Future(a, b, _) | Mltl::Until(_, a, b, _) =>
            if b < a { false } else if a >= pi.len() { false } else { mltl_eval_unchecked_spec(f, pi) },
        Mltl::Global(a, b, _) | Mltl::Release(_, a, b, _) =>
            if b < a { false } else if a >= pi.len() { true } else { mltl_eval_unchecked_spec(f, pi) },
    }
}

/// Isabelle `mltl_eval_unchecked` (mutual with `mltl_eval`) (`MLTL_Properties_Extended.thy`, unpublished).
pub open spec fn mltl_eval_unchecked_spec<A>(f: Mltl<A>, pi: Seq<Set<A>>) -> bool
    decreases depth_mltl(f), mltl_eval_interval_width(f), 0nat,
    via mltl_eval_unchecked_spec_decreases::<A>
{
    match f {
        Mltl::True => true,
        Mltl::False => false,
        Mltl::Prop(q) => pi.len() != 0 && pi[0].contains(q),
        Mltl::Not(phi) => !mltl_eval_spec(*phi, pi),
        Mltl::And(phi, psi) => mltl_eval_spec(*phi, pi) && mltl_eval_spec(*psi, pi),
        Mltl::Or(phi, psi) => mltl_eval_spec(*phi, pi) || mltl_eval_spec(*psi, pi),
        Mltl::Future(a, b, phi) =>
            if b < a { false }
            else if mltl_eval_spec(*phi, drop(pi, a as nat)) { true }
            else if a == b { false }
            else { mltl_eval_unchecked_spec(Mltl::Future((a + 1) as usize, b, phi), pi) },
        Mltl::Global(a, b, phi) =>
            if b < a { false }
            else if !mltl_eval_spec(*phi, drop(pi, a as nat)) { false }
            else if a == b { true }
            else { mltl_eval_unchecked_spec(Mltl::Global((a + 1) as usize, b, phi), pi) },
        Mltl::Until(phi, a, b, psi) =>
            if b < a { false }
            else if mltl_eval_spec(*psi, drop(pi, a as nat)) { true }
            else if a == b { false }
            else if mltl_eval_spec(*phi, drop(pi, a as nat)) {
                mltl_eval_unchecked_spec(Mltl::Until(phi, (a + 1) as usize, b, psi), pi)
            } else { false },
        Mltl::Release(phi, a, b, psi) =>
            if b < a { false }
            else if !mltl_eval_spec(*psi, drop(pi, a as nat)) { false }
            else if a == b { true }
            else if mltl_eval_spec(*phi, drop(pi, a as nat)) { true }
            else { mltl_eval_unchecked_spec(Mltl::Release(phi, (a + 1) as usize, b, psi), pi) },
    }
}

#[via_fn]
proof fn mltl_eval_spec_decreases<A>(f: Mltl<A>, pi: Seq<Set<A>>) {
    reveal_with_fuel(depth_mltl, 2);
}

#[via_fn]
proof fn mltl_eval_unchecked_spec_decreases<A>(f: Mltl<A>, pi: Seq<Set<A>>) {
    reveal_with_fuel(depth_mltl, 2);
}

/// Isabelle `mltl_eval_future_base` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn mltl_eval_future_base<A>(pi: Seq<Set<A>>, a: usize, phi: Mltl<A>)
    requires
        a < pi.len(),
    ensures
        mltl_eval_spec(Mltl::Future(a, a, Box::new(phi)), pi) == mltl_eval_spec(phi, drop(pi, a as nat)),
{
    reveal_with_fuel(mltl_eval_spec, 2);
    reveal_with_fuel(mltl_eval_unchecked_spec, 2);
}

/// Isabelle `mltl_eval_global_base` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn mltl_eval_global_base<A>(pi: Seq<Set<A>>, a: usize, phi: Mltl<A>)
    requires
        a < pi.len(),
    ensures
        mltl_eval_spec(Mltl::Global(a, a, Box::new(phi)), pi) == mltl_eval_spec(phi, drop(pi, a as nat)),
{
    reveal_with_fuel(mltl_eval_spec, 2);
    reveal_with_fuel(mltl_eval_unchecked_spec, 2);
}

/// Isabelle `mltl_eval_until_base` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn mltl_eval_until_base<A>(pi: Seq<Set<A>>, a: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        a < pi.len(),
    ensures
        mltl_eval_spec(Mltl::Until(Box::new(phi), a, a, Box::new(psi)), pi) == mltl_eval_spec(psi, drop(pi, a as nat)),
{
    reveal_with_fuel(mltl_eval_spec, 2);
    reveal_with_fuel(mltl_eval_unchecked_spec, 2);
}

/// Isabelle `mltl_eval_release_base` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn mltl_eval_release_base<A>(pi: Seq<Set<A>>, a: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        a < pi.len(),
    ensures
        mltl_eval_spec(Mltl::Release(Box::new(phi), a, a, Box::new(psi)), pi) == mltl_eval_spec(psi, drop(pi, a as nat)),
{
    reveal_with_fuel(mltl_eval_spec, 2);
    reveal_with_fuel(mltl_eval_unchecked_spec, 2);
}

/// Isabelle `mltl_eval_future_unrolling` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn mltl_eval_future_unrolling<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>)
    requires
        a < b,
        complen_mltl(Mltl::Future(a, b, Box::new(phi))) <= pi.len(),
    ensures
        mltl_eval_spec(Mltl::Future(a, b, Box::new(phi)), pi) == (mltl_eval_spec(phi, drop(pi, a as nat))
            || mltl_eval_spec(Mltl::Future((a + 1) as usize, b, Box::new(phi)), pi)),
{
    reveal_with_fuel(mltl_eval_spec, 2);
    reveal_with_fuel(mltl_eval_unchecked_spec, 2);
    lemma_complen_bound(pi, Mltl::Future(a, b, Box::new(phi)));
}

/// Isabelle `mltl_eval_global_unrolling` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn mltl_eval_global_unrolling<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>)
    requires
        a < b,
        complen_mltl(Mltl::Global(a, b, Box::new(phi))) <= pi.len(),
    ensures
        mltl_eval_spec(Mltl::Global(a, b, Box::new(phi)), pi) == (mltl_eval_spec(phi, drop(pi, a as nat))
            && mltl_eval_spec(Mltl::Global((a + 1) as usize, b, Box::new(phi)), pi)),
{
    reveal_with_fuel(mltl_eval_spec, 2);
    reveal_with_fuel(mltl_eval_unchecked_spec, 2);
    lemma_complen_bound(pi, Mltl::Global(a, b, Box::new(phi)));
}

/// Isabelle `mltl_eval_until_unrolling` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn mltl_eval_until_unrolling<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        a < b,
        complen_mltl(Mltl::Until(Box::new(phi), a, b, Box::new(psi))) <= pi.len(),
    ensures
        mltl_eval_spec(Mltl::Until(Box::new(phi), a, b, Box::new(psi)), pi) == (mltl_eval_spec(psi, drop(pi, a as nat))
            || (mltl_eval_spec(phi, drop(pi, a as nat))
                && mltl_eval_spec(Mltl::Until(Box::new(phi), (a + 1) as usize, b, Box::new(psi)), pi))),
{
    reveal_with_fuel(mltl_eval_spec, 2);
    reveal_with_fuel(mltl_eval_unchecked_spec, 2);
    lemma_complen_bound(pi, Mltl::Until(Box::new(phi), a, b, Box::new(psi)));
}

/// Isabelle `mltl_eval_release_unrolling` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn mltl_eval_release_unrolling<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        a < b,
        complen_mltl(Mltl::Release(Box::new(phi), a, b, Box::new(psi))) <= pi.len(),
    ensures
        mltl_eval_spec(Mltl::Release(Box::new(phi), a, b, Box::new(psi)), pi) == (mltl_eval_spec(psi, drop(pi, a as nat))
            && (mltl_eval_spec(phi, drop(pi, a as nat))
                || mltl_eval_spec(Mltl::Release(Box::new(phi), (a + 1) as usize, b, Box::new(psi)), pi))),
{
    reveal_with_fuel(mltl_eval_spec, 2);
    reveal_with_fuel(mltl_eval_unchecked_spec, 2);
    lemma_complen_bound(pi, Mltl::Release(Box::new(phi), a, b, Box::new(psi)));
}

/// Isabelle `mltl_eval_unchecked_future_interval` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn mltl_eval_unchecked_future_interval<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>)
    requires
        a <= b,
    ensures
        mltl_eval_unchecked_spec(Mltl::Future(a, b, Box::new(phi)), pi)
            == exists|i: nat| a <= i && i <= b && mltl_eval_spec(phi, #[trigger] drop(pi, i)),
    decreases b - a,
{
    if a < b {
        mltl_eval_unchecked_future_interval(pi, (a + 1) as usize, b, phi);
        if exists|i: nat| a <= i && i <= b && mltl_eval_spec(phi, #[trigger] drop(pi, i)) {
            let i = choose|i: nat| a <= i && i <= b && mltl_eval_spec(phi, #[trigger] drop(pi, i));
            if i > a { assert(mltl_eval_spec(phi, drop(pi, i))); }
        }
    } else {
        if exists|i: nat| a <= i && i <= b && mltl_eval_spec(phi, #[trigger] drop(pi, i)) {
            let i = choose|i: nat| a <= i && i <= b && mltl_eval_spec(phi, #[trigger] drop(pi, i));
            assert(i == a);
        }
    }
}

/// Isabelle `bounded_forall_unroll` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn bounded_forall_unroll(p: spec_fn(nat) -> bool, a: nat, b: nat)
    requires
        a < b,
    ensures
        (forall|i: nat| a <= i && i <= b ==> #[trigger] p(i))
            == (p(a) && forall|i: nat| a + 1 <= i && i <= b ==> #[trigger] p(i)),
{
    if p(a) && forall|i: nat| a + 1 <= i && i <= b ==> #[trigger] p(i) {
        assert forall|i: nat| a <= i && i <= b implies #[trigger] p(i) by {
            if i > a {}
        }
    }
}

/// Isabelle `mltl_eval_unchecked_global_interval` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn mltl_eval_unchecked_global_interval<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>)
    requires
        a <= b,
    ensures
        mltl_eval_unchecked_spec(Mltl::Global(a, b, Box::new(phi)), pi)
            == forall|i: nat| a <= i && i <= b ==> mltl_eval_spec(phi, #[trigger] drop(pi, i)),
    decreases b - a,
{
    if a < b {
        mltl_eval_unchecked_global_interval(pi, (a + 1) as usize, b, phi);
        if mltl_eval_spec(phi, drop(pi, a as nat))
            && forall|i: nat| a + 1 <= i && i <= b ==> mltl_eval_spec(phi, #[trigger] drop(pi, i)) {
            assert forall|i: nat| a <= i && i <= b implies mltl_eval_spec(phi, #[trigger] drop(pi, i)) by {
                if i > a {}
            }
        }
    } else {
        if mltl_eval_spec(phi, drop(pi, a as nat)) {
            assert forall|i: nat| a <= i && i <= b implies mltl_eval_spec(phi, #[trigger] drop(pi, i)) by {
                assert(i == a);
            }
        }
    }
}

/// Isabelle `bounded_until_unroll` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn bounded_until_unroll(q: spec_fn(nat) -> bool, p: spec_fn(nat) -> bool, a: nat, b: nat)
    requires
        a < b,
    ensures
        (exists|i: nat| a <= i && i <= b && #[trigger] q(i) && (forall|j: nat| a <= j && j < i ==> #[trigger] p(j)))
            == (q(a) || (p(a) && exists|i: nat| a + 1 <= i && i <= b && #[trigger] q(i)
                && (forall|j: nat| a + 1 <= j && j < i ==> #[trigger] p(j)))),
{
    if exists|i: nat| a <= i && i <= b && #[trigger] q(i) && (forall|j: nat| a <= j && j < i ==> #[trigger] p(j)) {
        let i = choose|i: nat| a <= i && i <= b && #[trigger] q(i) && (forall|j: nat| a <= j && j < i ==> #[trigger] p(j));
        if i > a {
            assert(p(a));
            assert(q(i));
        }
    }
    if q(a) {
        assert(forall|j: nat| a <= j && j < a ==> #[trigger] p(j));
    }
    if p(a) && exists|i: nat| a + 1 <= i && i <= b && #[trigger] q(i) && (forall|j: nat| a + 1 <= j && j < i ==> #[trigger] p(j)) {
        let i = choose|i: nat| a + 1 <= i && i <= b && #[trigger] q(i) && (forall|j: nat| a + 1 <= j && j < i ==> #[trigger] p(j));
        assert forall|j: nat| a <= j && j < i implies #[trigger] p(j) by {
            if j > a {}
        }
        assert(q(i));
    }
}

/// Isabelle `mltl_eval_unchecked_until_interval` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn mltl_eval_unchecked_until_interval<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        a <= b,
    ensures
        mltl_eval_unchecked_spec(Mltl::Until(Box::new(phi), a, b, Box::new(psi)), pi)
            == exists|i: nat| a <= i && i <= b && mltl_eval_spec(psi, #[trigger] drop(pi, i))
                && forall|j: nat| a <= j && j < i ==> mltl_eval_spec(phi, #[trigger] drop(pi, j)),
    decreases b - a,
{
    let q = |i: nat| mltl_eval_spec(psi, drop(pi, i));
    let p = |j: nat| mltl_eval_spec(phi, drop(pi, j));
    let lhs = exists|i: nat| a <= i && i <= b && mltl_eval_spec(psi, #[trigger] drop(pi, i))
        && forall|j: nat| a <= j && j < i ==> mltl_eval_spec(phi, #[trigger] drop(pi, j));
    if a < b {
        mltl_eval_unchecked_until_interval(pi, (a + 1) as usize, b, phi, psi);
        let rest = exists|i: nat| a + 1 <= i && i <= b && mltl_eval_spec(psi, #[trigger] drop(pi, i))
            && forall|j: nat| a + 1 <= j && j < i ==> mltl_eval_spec(phi, #[trigger] drop(pi, j));
        if lhs {
            let i = choose|i: nat| a <= i && i <= b && mltl_eval_spec(psi, #[trigger] drop(pi, i))
                && forall|j: nat| a <= j && j < i ==> mltl_eval_spec(phi, #[trigger] drop(pi, j));
            if i > a {
                assert(mltl_eval_spec(phi, drop(pi, a as nat)));
                assert(forall|j: nat| a + 1 <= j && j < i ==> mltl_eval_spec(phi, #[trigger] drop(pi, j)));
                assert(rest);
            }
        }
        if mltl_eval_spec(psi, drop(pi, a as nat)) {
            assert(forall|j: nat| a <= j && j < a ==> mltl_eval_spec(phi, #[trigger] drop(pi, j)));
            assert(lhs);
        }
        if mltl_eval_spec(phi, drop(pi, a as nat)) && rest {
            let i = choose|i: nat| a + 1 <= i && i <= b && mltl_eval_spec(psi, #[trigger] drop(pi, i))
                && forall|j: nat| a + 1 <= j && j < i ==> mltl_eval_spec(phi, #[trigger] drop(pi, j));
            assert forall|j: nat| a <= j && j < i implies mltl_eval_spec(phi, #[trigger] drop(pi, j)) by {
                if j > a {}
            }
            assert(lhs);
        }
    } else {
        if mltl_eval_spec(psi, drop(pi, a as nat)) {
            assert(forall|j: nat| a <= j && j < a ==> mltl_eval_spec(phi, #[trigger] drop(pi, j)));
        }
    }
}

/// Isabelle `mltl_eval_unchecked_release_dual` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn mltl_eval_unchecked_release_dual<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        a <= b,
    ensures
        mltl_eval_unchecked_spec(Mltl::Release(Box::new(phi), a, b, Box::new(psi)), pi)
            == !mltl_eval_unchecked_spec(
                Mltl::Until(Box::new(Mltl::Not(Box::new(phi))), a, b, Box::new(Mltl::Not(Box::new(psi)))), pi),
    decreases b - a,
{
    reveal_with_fuel(mltl_eval_spec, 2);
    reveal_with_fuel(mltl_eval_unchecked_spec, 2);
    if a < b {
        mltl_eval_unchecked_release_dual(pi, (a + 1) as usize, b, phi, psi);
    }
}

/// IH shape used by the `mltl_eval_correct` case lemmas.
pub open spec fn eval_agrees_on_suffixes<A>(pi: Seq<Set<A>>, phi: Mltl<A>) -> bool {
    forall|i: nat| mltl_eval_spec(phi, #[trigger] drop(pi, i)) == semantics_mltl(drop(pi, i), phi)
}

proof fn mltl_eval_correct_future<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>)
    requires
        eval_agrees_on_suffixes(pi, phi),
    ensures
        mltl_eval_spec(Mltl::Future(a, b, Box::new(phi)), pi) == semantics_mltl(pi, Mltl::Future(a, b, Box::new(phi))),
{
    if a <= b && a < pi.len() {
        mltl_eval_unchecked_future_interval(pi, a, b, phi);
    }
}

proof fn mltl_eval_correct_global<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>)
    requires
        eval_agrees_on_suffixes(pi, phi),
    ensures
        mltl_eval_spec(Mltl::Global(a, b, Box::new(phi)), pi) == semantics_mltl(pi, Mltl::Global(a, b, Box::new(phi))),
{
    if a <= b && a < pi.len() {
        mltl_eval_unchecked_global_interval(pi, a, b, phi);
    }
}

proof fn mltl_eval_correct_until<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        eval_agrees_on_suffixes(pi, phi),
        eval_agrees_on_suffixes(pi, psi),
    ensures
        mltl_eval_spec(Mltl::Until(Box::new(phi), a, b, Box::new(psi)), pi)
            == semantics_mltl(pi, Mltl::Until(Box::new(phi), a, b, Box::new(psi))),
{
    if a <= b && a < pi.len() {
        mltl_eval_unchecked_until_interval(pi, a, b, phi, psi);
    }
}

proof fn mltl_eval_correct_release<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        eval_agrees_on_suffixes(pi, Mltl::Not(Box::new(phi))),
        eval_agrees_on_suffixes(pi, Mltl::Not(Box::new(psi))),
    ensures
        mltl_eval_spec(Mltl::Release(Box::new(phi), a, b, Box::new(psi)), pi)
            == semantics_mltl(pi, Mltl::Release(Box::new(phi), a, b, Box::new(psi))),
{
    if a <= b && a < pi.len() {
        let nphi = Mltl::Not(Box::new(phi));
        let npsi = Mltl::Not(Box::new(psi));
        mltl_eval_unchecked_release_dual(pi, a, b, phi, psi);
        mltl_eval_correct_until(pi, a, b, nphi, npsi);
        release_until_dual(a, b, phi, psi);
        let u = Mltl::Until(Box::new(nphi), a, b, Box::new(npsi));
        assert(mltl_eval_spec(u, pi) == mltl_eval_unchecked_spec(u, pi));
        assert(semantics_mltl(pi, Mltl::Release(Box::new(phi), a, b, Box::new(psi))) == !semantics_mltl(pi, u));
    }
}

/// `mltl_eval φ π = semantics_mltl π φ`
pub proof fn mltl_eval_correct<A>(f: Mltl<A>, pi: Seq<Set<A>>)
    ensures
        mltl_eval_spec(f, pi) == semantics_mltl(pi, f),
    decreases f,
{
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => {},
        Mltl::Not(phi) => mltl_eval_correct(*phi, pi),
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) => {
            mltl_eval_correct(*phi, pi);
            mltl_eval_correct(*psi, pi);
        },
        Mltl::Future(a, b, phi) => {
            assert forall|i: nat| mltl_eval_spec(*phi, #[trigger] drop(pi, i)) == semantics_mltl(drop(pi, i), *phi) by {
                mltl_eval_correct(*phi, drop(pi, i));
            }
            mltl_eval_correct_future(pi, a, b, *phi);
        },
        Mltl::Global(a, b, phi) => {
            assert forall|i: nat| mltl_eval_spec(*phi, #[trigger] drop(pi, i)) == semantics_mltl(drop(pi, i), *phi) by {
                mltl_eval_correct(*phi, drop(pi, i));
            }
            mltl_eval_correct_global(pi, a, b, *phi);
        },
        Mltl::Until(phi, a, b, psi) => {
            assert forall|i: nat| mltl_eval_spec(*phi, #[trigger] drop(pi, i)) == semantics_mltl(drop(pi, i), *phi) by {
                mltl_eval_correct(*phi, drop(pi, i));
            }
            assert forall|i: nat| mltl_eval_spec(*psi, #[trigger] drop(pi, i)) == semantics_mltl(drop(pi, i), *psi) by {
                mltl_eval_correct(*psi, drop(pi, i));
            }
            mltl_eval_correct_until(pi, a, b, *phi, *psi);
        },
        Mltl::Release(phi, a, b, psi) => {
            assert forall|i: nat| mltl_eval_spec(Mltl::Not(phi), #[trigger] drop(pi, i))
                == semantics_mltl(drop(pi, i), Mltl::Not(phi)) by {
                mltl_eval_correct(*phi, drop(pi, i));
            }
            assert forall|i: nat| mltl_eval_spec(Mltl::Not(psi), #[trigger] drop(pi, i))
                == semantics_mltl(drop(pi, i), Mltl::Not(psi)) by {
                mltl_eval_correct(*psi, drop(pi, i));
            }
            mltl_eval_correct_release(pi, a, b, *phi, *psi);
        },
    }
}

// ---------------------------------------------------------------------------
// MLTL satisfiability
// ---------------------------------------------------------------------------

/// `MLTL_SAT φ = (∃π. π ⊨_m φ)` (finite-state traces, D16)
pub open spec fn mltl_sat<A>(phi: Mltl<A>) -> bool {
    exists|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, phi)
}

/// `MLTL_SAT_LEN φ n = (∃π. length π ≥ n ∧ π ⊨_m φ)`
pub open spec fn mltl_sat_len<A>(phi: Mltl<A>, n: nat) -> bool {
    exists|pi: Seq<Set<A>>| pi.len() >= n && #[trigger] semantics_mltl(pi, phi)
}

/// Isabelle `unsat_is_false` (`MLTL_Properties_Extended.thy`, unpublished).
pub proof fn unsat_is_false<A>(phi: Mltl<A>)
    ensures
        !mltl_sat(phi) == semantic_equiv(phi, Mltl::False),
{
    if !mltl_sat(phi) {
        assert forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, phi) == semantics_mltl(pi, Mltl::<A>::False) by {
            if semantics_mltl(pi, phi) { assert(mltl_sat(phi)); }
        }
    }
    if mltl_sat(phi) {
        let pi = choose|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, phi);
        assert(semantics_mltl(pi, phi) != semantics_mltl(pi, Mltl::<A>::False));
    }
}

// ---------------------------------------------------------------------------
// MLTL atoms
// ---------------------------------------------------------------------------

/// `atomic_props φ`: atoms of `φ` (same as `mltl.rs : atoms_mltl`, which
/// mirrors the datatype-generated `atoms_mltl`; see `atomic_props_eq_atoms_mltl`).
pub open spec fn atomic_props<A>(f: Mltl<A>) -> Set<A>
    decreases f,
{
    match f {
        Mltl::True | Mltl::False => Set::empty(),
        Mltl::Prop(p) => Set::empty().insert(p),
        Mltl::Not(phi) | Mltl::Future(_, _, phi) | Mltl::Global(_, _, phi) => atomic_props(*phi),
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) | Mltl::Until(phi, _, _, psi) | Mltl::Release(phi, _, _, psi) =>
            atomic_props(*phi).union(atomic_props(*psi)),
    }
}

/// Helper, not in Isabelle: `atomic_props` equals `atoms_mltl`.
pub proof fn atomic_props_eq_atoms_mltl<A>(f: Mltl<A>)
    ensures
        atomic_props(f) == atoms_mltl(f),
    decreases f,
{
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => {},
        Mltl::Not(phi) | Mltl::Future(_, _, phi) | Mltl::Global(_, _, phi) => atomic_props_eq_atoms_mltl(*phi),
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) | Mltl::Until(phi, _, _, psi) | Mltl::Release(phi, _, _, psi) => {
            atomic_props_eq_atoms_mltl(*phi);
            atomic_props_eq_atoms_mltl(*psi);
        },
    }
}

/// `atomics_agree π π' AP t`: both traces have length ≥ t and agree on the
/// atoms in `AP` at every time before `t`.
pub open spec fn atomics_agree<A>(pi: Seq<Set<A>>, pi2: Seq<Set<A>>, ap: Set<A>, t: nat) -> bool {
    pi.len() >= t && pi2.len() >= t
        && forall|i: nat, p: A| i < t && ap.contains(p) ==> (#[trigger] pi[i as int].contains(p) <==> pi2[i as int].contains(p))
}

/// Helper: agreement restricts to a subset of atoms, a shorter horizon, and suffixes.
proof fn lemma_atomics_agree_drop<A>(pi: Seq<Set<A>>, pi2: Seq<Set<A>>, ap: Set<A>, ap2: Set<A>, t: nat, i: nat, t2: nat)
    requires
        atomics_agree(pi, pi2, ap, t),
        ap2.subset_of(ap),
        i + t2 <= t,
    ensures
        atomics_agree(drop(pi, i), drop(pi2, i), ap2, t2),
{
    assert forall|j: nat, p: A| j < t2 && ap2.contains(p) implies
        (#[trigger] drop(pi, i)[j as int].contains(p) <==> drop(pi2, i)[j as int].contains(p)) by {
        assert(drop(pi, i)[j as int] == pi[(i + j) as int]);
        assert(drop(pi2, i)[j as int] == pi2[(i + j) as int]);
        assert(pi[(i + j) as int].contains(p) <==> pi2[(i + j) as int].contains(p));
    }
}

/// `atomics_agree π π' (atomic_props φ) (complen_mltl φ) ⟹ intervals_welldef φ ⟹ (π ⊨ φ) = (π' ⊨ φ)`
pub proof fn atomics_agree_semantics<A>(pi: Seq<Set<A>>, pi2: Seq<Set<A>>, f: Mltl<A>)
    requires
        atomics_agree(pi, pi2, atomic_props(f), complen_mltl(f)),
        intervals_welldef(f),
    ensures
        semantics_mltl(pi, f) == semantics_mltl(pi2, f),
    decreases f,
{
    let t = complen_mltl(f);
    match f {
        Mltl::True | Mltl::False => {},
        Mltl::Prop(p) => {
            assert(pi[0].contains(p) <==> pi2[0].contains(p));
        },
        Mltl::Not(phi) => atomics_agree_semantics(pi, pi2, *phi),
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) => {
            lemma_atomics_agree_drop(pi, pi2, atomic_props(f), atomic_props(*phi), t, 0, complen_mltl(*phi));
            lemma_atomics_agree_drop(pi, pi2, atomic_props(f), atomic_props(*psi), t, 0, complen_mltl(*psi));
            lemma_drop_zero(pi);
            lemma_drop_zero(pi2);
            atomics_agree_semantics(pi, pi2, *phi);
            atomics_agree_semantics(pi, pi2, *psi);
        },
        Mltl::Future(a, b, phi) | Mltl::Global(a, b, phi) => {
            complen_geq_one(*phi);
            assert(pi.len() > b && pi2.len() > b);
            assert forall|i: nat| #![trigger drop(pi, i)] #![trigger drop(pi2, i)] i <= b implies
                semantics_mltl(drop(pi, i), *phi) == semantics_mltl(drop(pi2, i), *phi) by {
                lemma_atomics_agree_drop(pi, pi2, atomic_props(f), atomic_props(*phi), t, i, complen_mltl(*phi));
                atomics_agree_semantics(drop(pi, i), drop(pi2, i), *phi);
            }
            assert(semantics_mltl(pi, f) == semantics_mltl(pi2, f));
        },
        Mltl::Until(phi, a, b, psi) | Mltl::Release(phi, a, b, psi) => {
            complen_geq_one(*phi);
            complen_geq_one(*psi);
            assert(pi.len() > b && pi2.len() > b);
            assert forall|i: nat| #![trigger drop(pi, i)] #![trigger drop(pi2, i)] i <= b implies
                semantics_mltl(drop(pi, i), *psi) == semantics_mltl(drop(pi2, i), *psi) by {
                lemma_atomics_agree_drop(pi, pi2, atomic_props(f), atomic_props(*psi), t, i, complen_mltl(*psi));
                atomics_agree_semantics(drop(pi, i), drop(pi2, i), *psi);
            }
            assert forall|j: nat| #![trigger drop(pi, j)] #![trigger drop(pi2, j)] j < b implies
                semantics_mltl(drop(pi, j), *phi) == semantics_mltl(drop(pi2, j), *phi) by {
                lemma_atomics_agree_drop(pi, pi2, atomic_props(f), atomic_props(*phi), t, j, complen_mltl(*phi));
                atomics_agree_semantics(drop(pi, j), drop(pi2, j), *phi);
            }
            assert(semantics_mltl(pi, f) == semantics_mltl(pi2, f));
        },
    }
}

// ---------------------------------------------------------------------------
// Only a formula's own atoms matter (no Isabelle counterpart; the AFP's
// `atomics_agree_semantics` above needs well-defined intervals and traces of
// length `complen`)
// ---------------------------------------------------------------------------

/// Same length, and at every step the same truth value for each atom in `ap`.
pub open spec fn same_on_atoms<A>(pi: Seq<Set<A>>, pi2: Seq<Set<A>>, ap: Set<A>) -> bool {
    pi.len() == pi2.len()
    && forall|i: int, p: A| 0 <= i < pi.len() && ap.contains(p) ==> (#[trigger] pi[i].contains(p) <==> pi2[i].contains(p))
}

proof fn lemma_same_on_atoms_drop<A>(pi: Seq<Set<A>>, pi2: Seq<Set<A>>, ap: Set<A>, sub: Set<A>, k: nat)
    requires
        same_on_atoms(pi, pi2, ap),
        sub.subset_of(ap),
    ensures
        same_on_atoms(drop(pi, k), drop(pi2, k), sub),
{
    lemma_drop_len(pi, k);
    lemma_drop_len(pi2, k);
    assert forall|i: int, p: A| 0 <= i < drop(pi, k).len() && sub.contains(p)
        implies (#[trigger] drop(pi, k)[i].contains(p) <==> drop(pi2, k)[i].contains(p)) by {
        assert(drop(pi, k)[i] == pi[i + k]);
        assert(drop(pi2, k)[i] == pi2[i + k]);
        assert(pi[i + k].contains(p) <==> pi2[i + k].contains(p));
    }
}

/// **Only a formula's own atoms matter.** On two traces of the same length
/// that agree on the atoms of `f` at every step, `f` has the same truth value.
/// So atoms of a trace that `f` doesn't use can't change the result.
pub proof fn lemma_semantics_own_atoms<A>(pi: Seq<Set<A>>, pi2: Seq<Set<A>>, f: Mltl<A>)
    requires
        same_on_atoms(pi, pi2, atoms_mltl(f)),
    ensures
        semantics_mltl(pi, f) == semantics_mltl(pi2, f),
    decreases f,
{
    match f {
        Mltl::True | Mltl::False => {},
        Mltl::Prop(p) => {
            if pi.len() > 0 {
                assert(pi[0].contains(p) <==> pi2[0].contains(p));
            }
        },
        Mltl::Not(a) => {
            lemma_semantics_own_atoms(pi, pi2, *a);
        },
        Mltl::And(a, b) | Mltl::Or(a, b) => {
            lemma_same_on_atoms_drop(pi, pi2, atoms_mltl(f), atoms_mltl(*a), 0);
            lemma_same_on_atoms_drop(pi, pi2, atoms_mltl(f), atoms_mltl(*b), 0);
            lemma_drop_zero(pi);
            lemma_drop_zero(pi2);
            lemma_semantics_own_atoms(pi, pi2, *a);
            lemma_semantics_own_atoms(pi, pi2, *b);
        },
        Mltl::Future(x, y, a) | Mltl::Global(x, y, a) => {
            assert forall|k: nat| #![trigger drop(pi, k)] #![trigger drop(pi2, k)] semantics_mltl(drop(pi, k), *a) == semantics_mltl(drop(pi2, k), *a) by {
                lemma_same_on_atoms_drop(pi, pi2, atoms_mltl(f), atoms_mltl(*a), k);
                lemma_semantics_own_atoms(drop(pi, k), drop(pi2, k), *a);
            }
            assert(semantics_mltl(pi, f) == semantics_mltl(pi2, f));
        },
        Mltl::Until(a, x, y, b) | Mltl::Release(a, x, y, b) => {
            assert forall|k: nat| #![trigger drop(pi, k)] #![trigger drop(pi2, k)] semantics_mltl(drop(pi, k), *a) == semantics_mltl(drop(pi2, k), *a)
                && semantics_mltl(drop(pi, k), *b) == semantics_mltl(drop(pi2, k), *b) by {
                lemma_same_on_atoms_drop(pi, pi2, atoms_mltl(f), atoms_mltl(*a), k);
                lemma_same_on_atoms_drop(pi, pi2, atoms_mltl(f), atoms_mltl(*b), k);
                lemma_semantics_own_atoms(drop(pi, k), drop(pi2, k), *a);
                lemma_semantics_own_atoms(drop(pi, k), drop(pi2, k), *b);
            }
            assert(semantics_mltl(pi, f) == semantics_mltl(pi2, f));
        },
    }
}

/// AFP's `complen_property` (Mission_Time_LTL_Formula_Progression), proved
/// here directly from `atomics_agree_semantics` instead of via formula
/// progression: states after the computation length never change whether
/// a trace satisfies `φ`. (`π` and `π @ ζ` agree on every atom for the
/// first `|π| ≥ complen φ` steps.) The progression crate keeps its own port
/// of the AFP proof under the AFP name.
pub proof fn complen_property_via_atomics<A>(phi: Mltl<A>, pi: Seq<Set<A>>)
    requires
        intervals_welldef(phi),
        pi.len() >= complen_mltl(phi),
    ensures
        semantics_mltl(pi, phi) == forall|zeta: Seq<Set<A>>| #[trigger] semantics_mltl(pi + zeta, phi),
{
    assert forall|zeta: Seq<Set<A>>| #[trigger] semantics_mltl(pi + zeta, phi) == semantics_mltl(pi, phi) by {
        assert forall|i: nat, p: A| i < complen_mltl(phi) && atomic_props(phi).contains(p) implies
            (#[trigger] pi[i as int].contains(p) <==> (pi + zeta)[i as int].contains(p)) by {
            assert((pi + zeta)[i as int] == pi[i as int]);
        }
        atomics_agree_semantics(pi, pi + zeta, phi);
    }
    assert(pi + Seq::empty() =~= pi);
}

// ---------------------------------------------------------------------------
// Executable normal-form conversions (D20, D20): exec `convert_nnf` /
// `convert_bnf` return exactly the spec result, so every lemma about
// `convert_nnf_spec` / `convert_bnf_spec` applies to their output.
// ---------------------------------------------------------------------------

/// Executable `convert_nnf`: push negations down to the atoms.
pub fn convert_nnf(f: &Mltl<usize>) -> (r: Mltl<usize>)
    ensures
        // Computes exactly Isabelle's `convert_nnf f` ...
        r == convert_nnf_spec(*f),
        // ... which is in negation normal form ...
        is_nnf(r),
        // ... and, for well-defined intervals, means the same as `f` on every
        // trace (`convert_nnf_preserves_semantics`).
        intervals_welldef(*f) ==> semantic_equiv(r, *f),
{
    let r = convert_nnf_unchecked(f);
    proof {
        convert_nnf_is_nnf(*f);
        if intervals_welldef(*f) {
            assert forall|pi: Seq<Set<usize>>| #[trigger] semantics_mltl(pi, r) == semantics_mltl(pi, *f) by {
                convert_nnf_preserves_semantics(pi, *f);
            }
        }
    }
    r
}

/// The recursion behind `convert_nnf`: `result == convert_nnf_spec(*f)`.
fn convert_nnf_unchecked(f: &Mltl<usize>) -> (r: Mltl<usize>)
    ensures
        r == convert_nnf_spec(*f),
    decreases f,
{
    match f {
        Mltl::True => Mltl::True,
        Mltl::False => Mltl::False,
        Mltl::Prop(p) => Mltl::Prop(*p),
        Mltl::Not(g) => convert_nnf_not(g),
        Mltl::And(phi, psi) => Mltl::And(Box::new(convert_nnf_unchecked(phi)), Box::new(convert_nnf_unchecked(psi))),
        Mltl::Or(phi, psi) => Mltl::Or(Box::new(convert_nnf_unchecked(phi)), Box::new(convert_nnf_unchecked(psi))),
        Mltl::Future(a, b, phi) => Mltl::Future(*a, *b, Box::new(convert_nnf_unchecked(phi))),
        Mltl::Global(a, b, phi) => Mltl::Global(*a, *b, Box::new(convert_nnf_unchecked(phi))),
        Mltl::Until(phi, a, b, psi) => Mltl::Until(Box::new(convert_nnf_unchecked(phi)), *a, *b, Box::new(convert_nnf_unchecked(psi))),
        Mltl::Release(phi, a, b, psi) =>
            Mltl::Release(Box::new(convert_nnf_unchecked(phi)), *a, *b, Box::new(convert_nnf_unchecked(psi))),
    }
}

/// `convert_nnf (Not g)` without building `Not g` first (avoids cloning `g`).
fn convert_nnf_not(g: &Mltl<usize>) -> (r: Mltl<usize>)
    ensures
        r == convert_nnf_spec(Mltl::Not(Box::new(*g))),
    decreases g,
{
    match g {
        Mltl::True => Mltl::False,
        Mltl::False => Mltl::True,
        Mltl::Prop(p) => Mltl::Not(Box::new(Mltl::Prop(*p))),
        Mltl::Not(phi) => convert_nnf_unchecked(phi),
        Mltl::And(phi, psi) => Mltl::Or(Box::new(convert_nnf_not(phi)), Box::new(convert_nnf_not(psi))),
        Mltl::Or(phi, psi) => Mltl::And(Box::new(convert_nnf_not(phi)), Box::new(convert_nnf_not(psi))),
        Mltl::Future(a, b, phi) => Mltl::Global(*a, *b, Box::new(convert_nnf_not(phi))),
        Mltl::Global(a, b, phi) => Mltl::Future(*a, *b, Box::new(convert_nnf_not(phi))),
        Mltl::Until(phi, a, b, psi) =>
            Mltl::Release(Box::new(convert_nnf_not(phi)), *a, *b, Box::new(convert_nnf_not(psi))),
        Mltl::Release(phi, a, b, psi) =>
            Mltl::Until(Box::new(convert_nnf_not(phi)), *a, *b, Box::new(convert_nnf_not(psi))),
    }
}

/// Executable `convert_bnf`: rewrite into True/Prop/Not/And/Until only.
pub fn convert_bnf(f: &Mltl<usize>) -> (r: Mltl<usize>)
    ensures
        // Computes exactly Isabelle's `convert_bnf f` ...
        r == convert_bnf_spec(*f),
        // ... which is in boolean normal form (`convert_bnf_is_bnf`) ...
        is_bnf(r),
        // ... has the same computation length (`convert_bnf_complen`) ...
        complen_mltl(r) == complen_mltl(*f),
        // ... and, for well-defined intervals, stays well-defined and means
        // the same as `f` on every trace (`convert_bnf_welldef`, `convert_bnf_equiv`).
        intervals_welldef(*f) ==> intervals_welldef(r) && semantic_equiv(*f, r),
{
    let r = convert_bnf_unchecked(f);
    proof {
        convert_bnf_is_bnf(*f);
        convert_bnf_complen(*f);
        if intervals_welldef(*f) {
            convert_bnf_welldef(*f);
            convert_bnf_equiv(*f);
        }
    }
    r
}

/// The recursion behind `convert_bnf`: `result == convert_bnf_spec(*f)`.
fn convert_bnf_unchecked(f: &Mltl<usize>) -> (r: Mltl<usize>)
    ensures
        r == convert_bnf_spec(*f),
    decreases f,
{
    match f {
        Mltl::True => Mltl::True,
        Mltl::False => Mltl::Not(Box::new(Mltl::True)),
        Mltl::Prop(p) => Mltl::Prop(*p),
        Mltl::Not(phi) => Mltl::Not(Box::new(convert_bnf_unchecked(phi))),
        Mltl::And(phi, psi) => Mltl::And(Box::new(convert_bnf_unchecked(phi)), Box::new(convert_bnf_unchecked(psi))),
        Mltl::Or(phi, psi) => Mltl::Not(Box::new(Mltl::And(
            Box::new(Mltl::Not(Box::new(convert_bnf_unchecked(phi)))),
            Box::new(Mltl::Not(Box::new(convert_bnf_unchecked(psi)))),
        ))),
        Mltl::Future(a, b, phi) => Mltl::Until(Box::new(Mltl::True), *a, *b, Box::new(convert_bnf_unchecked(phi))),
        Mltl::Global(a, b, phi) => Mltl::Not(Box::new(Mltl::Until(
            Box::new(Mltl::True), *a, *b, Box::new(Mltl::Not(Box::new(convert_bnf_unchecked(phi)))),
        ))),
        Mltl::Until(phi, a, b, psi) => Mltl::Until(Box::new(convert_bnf_unchecked(phi)), *a, *b, Box::new(convert_bnf_unchecked(psi))),
        Mltl::Release(phi, a, b, psi) => Mltl::Not(Box::new(Mltl::Until(
            Box::new(Mltl::Not(Box::new(convert_bnf_unchecked(phi)))), *a, *b,
            Box::new(Mltl::Not(Box::new(convert_bnf_unchecked(psi)))),
        ))),
    }
}

// ---------------------------------------------------------------------------
// Executable interval check (shared by west, r2u2, mltl-sat and the front door)
// ---------------------------------------------------------------------------

/// `intervals_welldef`, executable.
pub fn intervals_welldef_exec(f: &Mltl<usize>) -> (r: bool)
    ensures
        r == intervals_welldef(*f),
    decreases f,
{
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => true,
        Mltl::Not(g) => intervals_welldef_exec(g),
        Mltl::And(g, h) | Mltl::Or(g, h) => intervals_welldef_exec(g) && intervals_welldef_exec(h),
        Mltl::Future(a, b, g) | Mltl::Global(a, b, g) => *a <= *b && intervals_welldef_exec(g),
        Mltl::Until(g, a, b, h) | Mltl::Release(g, a, b, h) =>
            *a <= *b && intervals_welldef_exec(g) && intervals_welldef_exec(h),
    }
}

/// Executable `complen_mltl` (`None` on overflow).
pub fn complen_exec(f: &Mltl<usize>) -> (r: Option<usize>)
    ensures
        r is Some ==> r->0 as nat == complen_mltl(*f),
    decreases *f,
{
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => Some(1),
        Mltl::Not(g) => complen_exec(g),
        Mltl::And(g, h) | Mltl::Or(g, h) => {
            let x = complen_exec(g)?;
            let y = complen_exec(h)?;
            Some(if x >= y { x } else { y })
        },
        Mltl::Future(_, b, g) | Mltl::Global(_, b, g) => {
            let x = complen_exec(g)?;
            b.checked_add(x)
        },
        Mltl::Until(g, _, b, h) | Mltl::Release(g, _, b, h) => {
            let x = complen_exec(g)?;
            let y = complen_exec(h)?;
            let x1 = if x >= 1 { x - 1 } else { 0 };
            let m = if x1 >= y { x1 } else { y };
            b.checked_add(m)
        },
    }
}

} // verus!
