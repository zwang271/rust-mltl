//! Properties of MLTL.
//!
//! Mirrors AFP `Mission_Time_LTL`, theory `MLTL_Properties.thy`.
//! Correspondence table: agent-docs/correspondence/mission-time-ltl.md.
use vstd::prelude::*;
use crate::mltl::*;

verus! {

broadcast use vstd::set::group_set_lemmas;

// ---------------------------------------------------------------------------
// Useful functions
// ---------------------------------------------------------------------------

/// `intervals_welldef φ`: every interval `[a,b]` in `φ` has `a ≤ b`.
pub open spec fn intervals_welldef<A>(f: Mltl<A>) -> bool
    decreases f,
{
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => true,
        Mltl::Not(phi) => intervals_welldef(*phi),
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) => intervals_welldef(*phi) && intervals_welldef(*psi),
        Mltl::Future(a, b, phi) | Mltl::Global(a, b, phi) => a <= b && intervals_welldef(*phi),
        Mltl::Until(phi, a, b, psi) | Mltl::Release(phi, a, b, psi) =>
            a <= b && intervals_welldef(*phi) && intervals_welldef(*psi),
    }
}

// ---------------------------------------------------------------------------
// Semantic equivalence
// ---------------------------------------------------------------------------

/// `φ ≡_m ψ`: same truth value on every trace (finite-state traces, D16).
pub open spec fn semantic_equiv<A>(phi: Mltl<A>, psi: Mltl<A>) -> bool {
    forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, phi) == semantics_mltl(pi, psi)
}

/// `depth_mltl φ`: nesting depth of operators.
pub open spec fn depth_mltl<A>(f: Mltl<A>) -> nat
    decreases f,
{
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => 0,
        Mltl::Not(phi) | Mltl::Global(_, _, phi) | Mltl::Future(_, _, phi) => 1 + depth_mltl(*phi),
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) | Mltl::Until(phi, _, _, psi)
        | Mltl::Release(phi, _, _, psi) => 1 + max_nat(depth_mltl(*phi), depth_mltl(*psi)),
    }
}

/// Isabelle `max` on `nat`.
pub open spec fn max_nat(x: nat, y: nat) -> nat {
    if x >= y { x } else { y }
}

/// Isabelle `min` on `nat`.
pub open spec fn min_nat(x: nat, y: nat) -> nat {
    if x <= y { x } else { y }
}

/// `subformulas φ`: proper subformulas of `φ` (not including `φ` itself).
pub open spec fn subformulas<A>(f: Mltl<A>) -> Set<Mltl<A>>
    decreases f,
{
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => Set::empty(),
        Mltl::Not(phi) | Mltl::Global(_, _, phi) | Mltl::Future(_, _, phi) =>
            Set::empty().insert(*phi).union(subformulas(*phi)),
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) | Mltl::Until(phi, _, _, psi)
        | Mltl::Release(phi, _, _, psi) =>
            Set::empty().insert(*phi).insert(*psi).union(subformulas(*phi)).union(subformulas(*psi)),
    }
}

// ---------------------------------------------------------------------------
// Basic properties
// ---------------------------------------------------------------------------

/// Isabelle `future_or_distribute` (`MLTL_Properties.thy`).
pub proof fn future_or_distribute<A>(a: usize, b: usize, phi1: Mltl<A>, phi2: Mltl<A>)
    ensures
        semantic_equiv(
            Mltl::Future(a, b, Box::new(Mltl::Or(Box::new(phi1), Box::new(phi2)))),
            Mltl::Or(Box::new(Mltl::Future(a, b, Box::new(phi1))), Box::new(Mltl::Future(a, b, Box::new(phi2)))),
        ),
{
    reveal_with_fuel(semantics_mltl, 2);
}

/// Isabelle `global_and_distribute` (`MLTL_Properties.thy`).
pub proof fn global_and_distribute<A>(a: usize, b: usize, phi1: Mltl<A>, phi2: Mltl<A>)
    ensures
        semantic_equiv(
            Mltl::Global(a, b, Box::new(Mltl::And(Box::new(phi1), Box::new(phi2)))),
            Mltl::And(Box::new(Mltl::Global(a, b, Box::new(phi1))), Box::new(Mltl::Global(a, b, Box::new(phi2)))),
        ),
{
    reveal_with_fuel(semantics_mltl, 2);
}

/// Isabelle `not_not_equiv` (`MLTL_Properties.thy`).
pub proof fn not_not_equiv<A>(phi: Mltl<A>)
    ensures
        semantic_equiv(phi, Mltl::Not(Box::new(Mltl::Not(Box::new(phi))))),
{
    reveal_with_fuel(semantics_mltl, 2);
}

/// Isabelle `demorgan_and_or` (`MLTL_Properties.thy`).
pub proof fn demorgan_and_or<A>(phi: Mltl<A>, psi: Mltl<A>)
    ensures
        semantic_equiv(
            Mltl::Not(Box::new(Mltl::And(Box::new(phi), Box::new(psi)))),
            Mltl::Or(Box::new(Mltl::Not(Box::new(phi))), Box::new(Mltl::Not(Box::new(psi)))),
        ),
{
    reveal_with_fuel(semantics_mltl, 2);
}

/// Isabelle `demorgan_or_and` (`MLTL_Properties.thy`).
pub proof fn demorgan_or_and<A>(phi: Mltl<A>, psi: Mltl<A>)
    ensures
        semantic_equiv(
            Mltl::Not(Box::new(Mltl::Or(Box::new(phi), Box::new(psi)))),
            Mltl::And(Box::new(Mltl::Not(Box::new(phi))), Box::new(Mltl::Not(Box::new(psi)))),
        ),
{
    reveal_with_fuel(semantics_mltl, 2);
}

/// Isabelle `future_as_until` (`MLTL_Properties.thy`).
pub proof fn future_as_until<A>(a: usize, b: usize, phi: Mltl<A>)
    requires
        a <= b,
    ensures
        semantic_equiv(Mltl::Future(a, b, Box::new(phi)), Mltl::Until(Box::new(Mltl::True), a, b, Box::new(phi))),
{
    reveal_with_fuel(semantics_mltl, 2);
}

/// Isabelle `globally_as_release` (`MLTL_Properties.thy`).
pub proof fn globally_as_release<A>(a: usize, b: usize, phi: Mltl<A>)
    requires
        a <= b,
    ensures
        semantic_equiv(Mltl::Global(a, b, Box::new(phi)), Mltl::Release(Box::new(Mltl::False), a, b, Box::new(phi))),
{
    reveal_with_fuel(semantics_mltl, 2);
}

/// Isabelle `until_or_distribute` (`MLTL_Properties.thy`).
pub proof fn until_or_distribute<A>(a: usize, b: usize, phi: Mltl<A>, alpha: Mltl<A>, beta: Mltl<A>)
    requires
        a <= b,
    ensures
        semantic_equiv(
            Mltl::Until(Box::new(phi), a, b, Box::new(Mltl::Or(Box::new(alpha), Box::new(beta)))),
            Mltl::Or(
                Box::new(Mltl::Until(Box::new(phi), a, b, Box::new(alpha))),
                Box::new(Mltl::Until(Box::new(phi), a, b, Box::new(beta))),
            ),
        ),
{
    reveal_with_fuel(semantics_mltl, 2);
}

/// Isabelle `until_and_distribute` (`MLTL_Properties.thy`).
pub proof fn until_and_distribute<A>(a: usize, b: usize, alpha: Mltl<A>, beta: Mltl<A>, phi: Mltl<A>)
    requires
        a <= b,
    ensures
        semantic_equiv(
            Mltl::Until(Box::new(Mltl::And(Box::new(alpha), Box::new(beta))), a, b, Box::new(phi)),
            Mltl::And(
                Box::new(Mltl::Until(Box::new(alpha), a, b, Box::new(phi))),
                Box::new(Mltl::Until(Box::new(beta), a, b, Box::new(phi))),
            ),
        ),
{
    reveal_with_fuel(semantics_mltl, 2);
    let lhs = Mltl::Until(Box::new(Mltl::And(Box::new(alpha), Box::new(beta))), a, b, Box::new(phi));
    let ua = Mltl::Until(Box::new(alpha), a, b, Box::new(phi));
    let ub = Mltl::Until(Box::new(beta), a, b, Box::new(phi));
    assert forall|pi: Seq<Set<A>>|
        #[trigger] semantics_mltl(pi, lhs) == (semantics_mltl(pi, ua) && semantics_mltl(pi, ub)) by {
        if semantics_mltl(pi, ua) && semantics_mltl(pi, ub) {
            // Take the earlier of the two witnesses.
            let i1 = choose|i: nat| (a <= i && i <= b) && (semantics_mltl(drop(pi, i), phi)
                && forall|j: nat| (j >= a && j < i) ==> semantics_mltl(#[trigger] drop(pi, j), alpha));
            let i2 = choose|i: nat| (a <= i && i <= b) && (semantics_mltl(drop(pi, i), phi)
                && forall|j: nat| (j >= a && j < i) ==> semantics_mltl(#[trigger] drop(pi, j), beta));
            let i = if i1 <= i2 { i1 } else { i2 };
            assert(semantics_mltl(drop(pi, i), phi));
            assert(forall|j: nat| (j >= a && j < i) ==>
                semantics_mltl(#[trigger] drop(pi, j), Mltl::And(Box::new(alpha), Box::new(beta))));
        }
    }
}

/// Isabelle `release_or_distribute` (`MLTL_Properties.thy`).
pub proof fn release_or_distribute<A>(a: usize, b: usize, alpha: Mltl<A>, beta: Mltl<A>, phi: Mltl<A>)
    requires
        a <= b,
    ensures
        semantic_equiv(
            Mltl::Release(Box::new(Mltl::Or(Box::new(alpha), Box::new(beta))), a, b, Box::new(phi)),
            Mltl::Or(
                Box::new(Mltl::Release(Box::new(alpha), a, b, Box::new(phi))),
                Box::new(Mltl::Release(Box::new(beta), a, b, Box::new(phi))),
            ),
        ),
{
    reveal_with_fuel(semantics_mltl, 2);
}

/// `¬ (G[1,1] φ ≡_m F[1,1] φ)` — witnessed by the empty trace.
pub proof fn different_next_operators<A>(phi: Mltl<A>)
    ensures
        !semantic_equiv(Mltl::Global(1, 1, Box::new(phi)), Mltl::Future(1, 1, Box::new(phi))),
{
    let e = Seq::<Set<A>>::empty();
    assert(semantics_mltl(e, Mltl::Global(1, 1, Box::new(phi))));
    assert(!semantics_mltl(e, Mltl::Future(1, 1, Box::new(phi))));
}

// ---------------------------------------------------------------------------
// Duality properties
// ---------------------------------------------------------------------------

/// Isabelle `globally_future_dual` (`MLTL_Properties.thy`).
pub proof fn globally_future_dual<A>(a: usize, b: usize, phi: Mltl<A>)
    requires
        a <= b,
    ensures
        semantic_equiv(
            Mltl::Global(a, b, Box::new(phi)),
            Mltl::Not(Box::new(Mltl::Future(a, b, Box::new(Mltl::Not(Box::new(phi)))))),
        ),
{
    reveal_with_fuel(semantics_mltl, 3);
}

/// Isabelle `future_globally_dual` (`MLTL_Properties.thy`).
pub proof fn future_globally_dual<A>(a: usize, b: usize, phi: Mltl<A>)
    requires
        a <= b,
    ensures
        semantic_equiv(
            Mltl::Future(a, b, Box::new(phi)),
            Mltl::Not(Box::new(Mltl::Global(a, b, Box::new(Mltl::Not(Box::new(phi)))))),
        ),
{
    reveal_with_fuel(semantics_mltl, 3);
}

/// Helper (not in Isabelle, which uses `linorder` reasoning): if `p` fails
/// somewhere in `[a, i0]`, it fails at a first index `i` in that range.
pub proof fn lemma_first_failure(p: spec_fn(nat) -> bool, a: nat, i0: nat) -> (i: nat)
    requires
        a <= i0,
        !p(i0),
    ensures
        a <= i <= i0,
        !p(i),
        forall|k: nat| a <= k < i ==> #[trigger] p(k),
    decreases i0,
{
    if forall|k: nat| a <= k < i0 ==> #[trigger] p(k) {
        i0
    } else {
        let k = choose|k: nat| a <= k < i0 && !#[trigger] p(k);
        lemma_first_failure(p, a, k)
    }
}

/// `π ⊨ φ R[a,b] ψ  ⟹  π ⊨ Not ((Not φ) U[a,b] (Not ψ))`
pub proof fn release_until_dual1<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        semantics_mltl(pi, Mltl::Release(Box::new(phi), a, b, Box::new(psi))),
    ensures
        semantics_mltl(
            pi,
            Mltl::Not(Box::new(Mltl::Until(Box::new(Mltl::Not(Box::new(phi))), a, b, Box::new(Mltl::Not(Box::new(psi)))))),
        ),
{
    reveal_with_fuel(semantics_mltl, 3);
}

/// Unfolding of `π ⊨ Not ((Not φ) U[a,b] (Not ψ))` (helper; Isabelle's
/// `not_until_not_unfold` inside `release_until_dual2`).
proof fn not_until_not_unfold<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        a <= b,
        pi.len() > a,
        semantics_mltl(
            pi,
            Mltl::Not(Box::new(Mltl::Until(Box::new(Mltl::Not(Box::new(phi))), a, b, Box::new(Mltl::Not(Box::new(psi)))))),
        ),
    ensures
        forall|i: nat| (a <= i && i <= b) && !semantics_mltl(#[trigger] drop(pi, i), psi) ==>
            exists|j: nat| (j >= a && j < i) && semantics_mltl(#[trigger] drop(pi, j), phi),
{
    reveal_with_fuel(semantics_mltl, 3);
}

/// `a ≤ b ⟹ π ⊨ Not ((Not φ) U[a,b] (Not ψ))  ⟹  π ⊨ φ R[a,b] ψ`
#[verifier::spinoff_prover]
pub proof fn release_until_dual2<A>(pi: Seq<Set<A>>, a: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        a <= b,
        semantics_mltl(
            pi,
            Mltl::Not(Box::new(Mltl::Until(Box::new(Mltl::Not(Box::new(phi))), a, b, Box::new(Mltl::Not(Box::new(psi)))))),
        ),
    ensures
        semantics_mltl(pi, Mltl::Release(Box::new(phi), a, b, Box::new(psi))),
{
    if pi.len() > a && !(forall|i: nat| (a <= i && i <= b) ==> semantics_mltl(#[trigger] drop(pi, i), psi)) {
        not_until_not_unfold(pi, a, b, phi, psi);
        let i0 = choose|i: nat| (a <= i && i <= b) && !semantics_mltl(#[trigger] drop(pi, i), psi);
        let p = |k: nat| semantics_mltl(drop(pi, k), psi);
        let i = lemma_first_failure(p, a as nat, i0);
        assert forall|k: nat| a <= k < i implies semantics_mltl(#[trigger] drop(pi, k), psi) by {
            assert(p(k));
        }
        // ¬U at the first failure i: some j in [a, i) satisfies φ.
        assert(!semantics_mltl(drop(pi, i), psi));
        let j = choose|j: nat| (j >= a && j < i) && semantics_mltl(#[trigger] drop(pi, j), phi);
        assert(j <= nat_sub(b as nat, 1));
        assert(forall|k: nat| (a <= k && k <= j) ==> semantics_mltl(#[trigger] drop(pi, k), psi));
    }
}

/// `a ≤ b ⟹ φ R[a,b] ψ ≡_m Not ((Not φ) U[a,b] (Not ψ))`
pub proof fn release_until_dual<A>(a: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        a <= b,
    ensures
        semantic_equiv(
            Mltl::Release(Box::new(phi), a, b, Box::new(psi)),
            Mltl::Not(Box::new(Mltl::Until(Box::new(Mltl::Not(Box::new(phi))), a, b, Box::new(Mltl::Not(Box::new(psi)))))),
        ),
{
    assert forall|pi: Seq<Set<A>>|
        #[trigger] semantics_mltl(pi, Mltl::Release(Box::new(phi), a, b, Box::new(psi)))
        == semantics_mltl(
            pi,
            Mltl::Not(Box::new(Mltl::Until(Box::new(Mltl::Not(Box::new(phi))), a, b, Box::new(Mltl::Not(Box::new(psi)))))),
        ) by {
        if semantics_mltl(pi, Mltl::Release(Box::new(phi), a, b, Box::new(psi))) {
            release_until_dual1(pi, a, b, phi, psi);
        } else if semantics_mltl(
            pi,
            Mltl::Not(Box::new(Mltl::Until(Box::new(Mltl::Not(Box::new(phi))), a, b, Box::new(Mltl::Not(Box::new(psi)))))),
        ) {
            release_until_dual2(pi, a, b, phi, psi);
        }
    }
}

/// `a ≤ b ⟹ φ U[a,b] ψ ≡_m Not ((Not φ) R[a,b] (Not ψ))`
pub proof fn until_release_dual<A>(a: usize, b: usize, phi: Mltl<A>, psi: Mltl<A>)
    requires
        a <= b,
    ensures
        semantic_equiv(
            Mltl::Until(Box::new(phi), a, b, Box::new(psi)),
            Mltl::Not(Box::new(Mltl::Release(Box::new(Mltl::Not(Box::new(phi))), a, b, Box::new(Mltl::Not(Box::new(psi)))))),
        ),
{
    let nphi = Mltl::Not(Box::new(phi));
    let npsi = Mltl::Not(Box::new(psi));
    release_until_dual(a, b, nphi, npsi);
    reveal_with_fuel(semantics_mltl, 3);
    // Not Not cancels inside U pointwise; then use the dual on (Not φ, Not ψ).
    assert forall|pi: Seq<Set<A>>|
        #[trigger] semantics_mltl(pi, Mltl::Until(Box::new(phi), a, b, Box::new(psi)))
        == semantics_mltl(pi, Mltl::Until(
            Box::new(Mltl::Not(Box::new(nphi))), a, b, Box::new(Mltl::Not(Box::new(npsi))))) by {}
    assert forall|pi: Seq<Set<A>>|
        #[trigger] semantics_mltl(pi, Mltl::Until(Box::new(phi), a, b, Box::new(psi)))
        == semantics_mltl(pi, Mltl::Not(Box::new(Mltl::Release(Box::new(nphi), a, b, Box::new(npsi))))) by {
        assert(semantics_mltl(pi, Mltl::Release(Box::new(nphi), a, b, Box::new(npsi)))
            == semantics_mltl(pi, Mltl::Not(Box::new(Mltl::Until(
                Box::new(Mltl::Not(Box::new(nphi))), a, b, Box::new(Mltl::Not(Box::new(npsi))))))));
    }
}

// ---------------------------------------------------------------------------
// Additional basic properties
// ---------------------------------------------------------------------------

/// `a ≤ b ⟹ φ R[a,b] (α And β) ≡_m (φ R[a,b] α) And (φ R[a,b] β)`
pub proof fn release_and_distribute<A>(a: usize, b: usize, phi: Mltl<A>, alpha: Mltl<A>, beta: Mltl<A>)
    requires
        a <= b,
    ensures
        semantic_equiv(
            Mltl::Release(Box::new(phi), a, b, Box::new(Mltl::And(Box::new(alpha), Box::new(beta)))),
            Mltl::And(
                Box::new(Mltl::Release(Box::new(phi), a, b, Box::new(alpha))),
                Box::new(Mltl::Release(Box::new(phi), a, b, Box::new(beta))),
            ),
        ),
{
    let ab = Mltl::And(Box::new(alpha), Box::new(beta));
    release_until_dual(a, b, phi, ab);
    release_until_dual(a, b, phi, alpha);
    release_until_dual(a, b, phi, beta);
    reveal_with_fuel(semantics_mltl, 3);
    let nphi = Mltl::Not(Box::new(phi));
    let lhs = Mltl::Release(Box::new(phi), a, b, Box::new(ab));
    let ra = Mltl::Release(Box::new(phi), a, b, Box::new(alpha));
    let rb = Mltl::Release(Box::new(phi), a, b, Box::new(beta));
    let u_ab = Mltl::Until(Box::new(nphi), a, b, Box::new(Mltl::Not(Box::new(ab))));
    let u_a = Mltl::Until(Box::new(nphi), a, b, Box::new(Mltl::Not(Box::new(alpha))));
    let u_b = Mltl::Until(Box::new(nphi), a, b, Box::new(Mltl::Not(Box::new(beta))));
    assert forall|pi: Seq<Set<A>>|
        #[trigger] semantics_mltl(pi, lhs) == (semantics_mltl(pi, ra) && semantics_mltl(pi, rb)) by {
        // ¬(α ∧ β) ≡ ¬α ∨ ¬β pointwise, then until_or_distribute.
        until_or_distribute(a, b, nphi, Mltl::Not(Box::new(alpha)), Mltl::Not(Box::new(beta)));
        let u_or = Mltl::Until(Box::new(nphi), a, b, Box::new(Mltl::Or(
            Box::new(Mltl::Not(Box::new(alpha))), Box::new(Mltl::Not(Box::new(beta))))));
        assert(semantics_mltl(pi, u_ab) == semantics_mltl(pi, u_or));
        assert(semantics_mltl(pi, u_or) == (semantics_mltl(pi, u_a) || semantics_mltl(pi, u_b)));
        assert(semantics_mltl(pi, lhs) == !semantics_mltl(pi, u_ab));
        assert(semantics_mltl(pi, ra) == !semantics_mltl(pi, u_a));
        assert(semantics_mltl(pi, rb) == !semantics_mltl(pi, u_b));
    }
}

// ---------------------------------------------------------------------------
// NNF transformation and properties
// ---------------------------------------------------------------------------

/// `convert_nnf φ`: push negations down to atoms using the dualities.
///
/// Isabelle proves termination of this `fun` automatically (size measure);
/// here the measure is `depth_mltl`, checked by `convert_nnf_decreases`.
pub open spec fn convert_nnf_spec<A>(f: Mltl<A>) -> Mltl<A>
    decreases depth_mltl(f),
    via convert_nnf_spec_decreases::<A>
{
    match f {
        Mltl::True => Mltl::True,
        Mltl::False => Mltl::False,
        Mltl::Prop(p) => Mltl::Prop(p),
        Mltl::And(phi, psi) => Mltl::And(Box::new(convert_nnf_spec(*phi)), Box::new(convert_nnf_spec(*psi))),
        Mltl::Or(phi, psi) => Mltl::Or(Box::new(convert_nnf_spec(*phi)), Box::new(convert_nnf_spec(*psi))),
        Mltl::Future(a, b, phi) => Mltl::Future(a, b, Box::new(convert_nnf_spec(*phi))),
        Mltl::Global(a, b, phi) => Mltl::Global(a, b, Box::new(convert_nnf_spec(*phi))),
        Mltl::Until(phi, a, b, psi) =>
            Mltl::Until(Box::new(convert_nnf_spec(*phi)), a, b, Box::new(convert_nnf_spec(*psi))),
        Mltl::Release(phi, a, b, psi) =>
            Mltl::Release(Box::new(convert_nnf_spec(*phi)), a, b, Box::new(convert_nnf_spec(*psi))),
        // Rewriting with logical duals
        Mltl::Not(g) => match *g {
            Mltl::True => Mltl::False,
            Mltl::False => Mltl::True,
            Mltl::Prop(p) => Mltl::Not(Box::new(Mltl::Prop(p))),
            Mltl::Not(phi) => convert_nnf_spec(*phi),
            Mltl::And(phi, psi) => Mltl::Or(
                Box::new(convert_nnf_spec(Mltl::Not(phi))),
                Box::new(convert_nnf_spec(Mltl::Not(psi))),
            ),
            Mltl::Or(phi, psi) => Mltl::And(
                Box::new(convert_nnf_spec(Mltl::Not(phi))),
                Box::new(convert_nnf_spec(Mltl::Not(psi))),
            ),
            Mltl::Future(a, b, phi) => Mltl::Global(a, b, Box::new(convert_nnf_spec(Mltl::Not(phi)))),
            Mltl::Global(a, b, phi) => Mltl::Future(a, b, Box::new(convert_nnf_spec(Mltl::Not(phi)))),
            Mltl::Until(phi, a, b, psi) => Mltl::Release(
                Box::new(convert_nnf_spec(Mltl::Not(phi))), a, b,
                Box::new(convert_nnf_spec(Mltl::Not(psi))),
            ),
            Mltl::Release(phi, a, b, psi) => Mltl::Until(
                Box::new(convert_nnf_spec(Mltl::Not(phi))), a, b,
                Box::new(convert_nnf_spec(Mltl::Not(psi))),
            ),
        },
    }
}

#[via_fn]
proof fn convert_nnf_spec_decreases<A>(f: Mltl<A>) {
    reveal_with_fuel(depth_mltl, 2);
    match f {
        Mltl::Not(g) => match *g {
            Mltl::And(phi, psi) | Mltl::Or(phi, psi) | Mltl::Until(phi, _, _, psi)
            | Mltl::Release(phi, _, _, psi) => {
                assert(depth_mltl(Mltl::Not(phi)) == 1 + depth_mltl(*phi));
                assert(depth_mltl(Mltl::Not(psi)) == 1 + depth_mltl(*psi));
            },
            Mltl::Future(_, _, phi) | Mltl::Global(_, _, phi) => {
                assert(depth_mltl(Mltl::Not(phi)) == 1 + depth_mltl(*phi));
            },
            _ => {},
        },
        _ => {},
    }
}

/// `intervals_welldef φ ⟹ (π ⊨ convert_nnf φ) = (π ⊨ φ)`
///
/// Isabelle inducts on `depth_mltl φ` (`less_induct`); same here via
/// `decreases`. Temporal cases apply the hypothesis on every suffix
/// `drop(pi, i)`. Each case is a separate `assert ... by` query to keep the
/// solver context small.
#[verifier::spinoff_prover]
pub proof fn convert_nnf_preserves_semantics<A>(pi: Seq<Set<A>>, f: Mltl<A>)
    requires
        intervals_welldef(f),
    ensures
        semantics_mltl(pi, convert_nnf_spec(f)) == semantics_mltl(pi, f),
    decreases depth_mltl(f),
{
    reveal_with_fuel(depth_mltl, 2);
    reveal_with_fuel(intervals_welldef, 2);
    let goal = semantics_mltl(pi, convert_nnf_spec(f)) == semantics_mltl(pi, f);
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => {},
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) => {
            convert_nnf_preserves_semantics(pi, *phi);
            convert_nnf_preserves_semantics(pi, *psi);
        },
        Mltl::Future(a, b, phi) | Mltl::Global(a, b, phi) => {
            assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), convert_nnf_spec(*phi))
                == semantics_mltl(drop(pi, i), *phi) by {
                convert_nnf_preserves_semantics(drop(pi, i), *phi);
            }
        },
        Mltl::Until(phi, a, b, psi) | Mltl::Release(phi, a, b, psi) => {
            assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), convert_nnf_spec(*phi))
                == semantics_mltl(drop(pi, i), *phi)
                && semantics_mltl(drop(pi, i), convert_nnf_spec(*psi)) == semantics_mltl(drop(pi, i), *psi) by {
                convert_nnf_preserves_semantics(drop(pi, i), *phi);
                convert_nnf_preserves_semantics(drop(pi, i), *psi);
            }
        },
        Mltl::Not(g) => match *g {
            Mltl::True | Mltl::False | Mltl::Prop(_) => {
                assert(goal) by { reveal_with_fuel(semantics_mltl, 2); }
            },
            Mltl::Not(phi) => {
                assert(goal) by {
                    reveal_with_fuel(semantics_mltl, 2);
                    convert_nnf_preserves_semantics(pi, *phi);
                }
            },
            Mltl::And(phi, psi) | Mltl::Or(phi, psi) => {
                assert(goal) by {
                    reveal_with_fuel(semantics_mltl, 2);
                    convert_nnf_preserves_semantics(pi, Mltl::Not(phi));
                    convert_nnf_preserves_semantics(pi, Mltl::Not(psi));
                }
            },
            Mltl::Future(a, b, phi) | Mltl::Global(a, b, phi) => {
                assert(goal) by {
                    assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), convert_nnf_spec(Mltl::Not(phi)))
                        == !semantics_mltl(drop(pi, i), *phi) by {
                        convert_nnf_preserves_semantics(drop(pi, i), Mltl::Not(phi));
                    }
                    reveal_with_fuel(semantics_mltl, 2);
                }
            },
            Mltl::Until(phi, a, b, psi) => {
                // Not (φ U ψ) ≡ (Not φ) R (Not ψ)
                let nphi = convert_nnf_spec(Mltl::Not(phi));
                let npsi = convert_nnf_spec(Mltl::Not(psi));
                let r = Mltl::Release(Box::new(Mltl::Not(phi)), a, b, Box::new(Mltl::Not(psi)));
                assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), nphi)
                    == semantics_mltl(drop(pi, i), Mltl::Not(phi))
                    && semantics_mltl(drop(pi, i), npsi) == semantics_mltl(drop(pi, i), Mltl::Not(psi)) by {
                    convert_nnf_preserves_semantics(drop(pi, i), Mltl::Not(phi));
                    convert_nnf_preserves_semantics(drop(pi, i), Mltl::Not(psi));
                }
                assert(semantics_mltl(pi, Mltl::Release(Box::new(nphi), a, b, Box::new(npsi)))
                    == semantics_mltl(pi, r));
                assert(semantics_mltl(pi, Mltl::Until(phi, a, b, psi)) == !semantics_mltl(pi, r)) by {
                    until_release_dual(a, b, *phi, *psi);
                }
            },
            Mltl::Release(phi, a, b, psi) => {
                // Not (φ R ψ) ≡ (Not φ) U (Not ψ)
                let nphi = convert_nnf_spec(Mltl::Not(phi));
                let npsi = convert_nnf_spec(Mltl::Not(psi));
                let u = Mltl::Until(Box::new(Mltl::Not(phi)), a, b, Box::new(Mltl::Not(psi)));
                assert forall|i: nat| semantics_mltl(#[trigger] drop(pi, i), nphi)
                    == semantics_mltl(drop(pi, i), Mltl::Not(phi))
                    && semantics_mltl(drop(pi, i), npsi) == semantics_mltl(drop(pi, i), Mltl::Not(psi)) by {
                    convert_nnf_preserves_semantics(drop(pi, i), Mltl::Not(phi));
                    convert_nnf_preserves_semantics(drop(pi, i), Mltl::Not(psi));
                }
                assert(semantics_mltl(pi, Mltl::Until(Box::new(nphi), a, b, Box::new(npsi)))
                    == semantics_mltl(pi, u));
                assert(semantics_mltl(pi, Mltl::Release(phi, a, b, psi)) == !semantics_mltl(pi, u)) by {
                    release_until_dual(a, b, *phi, *psi);
                }
            },
        },
    }
}

/// `Not F = convert_nnf init_F ⟹ ∃p. F = Prop p`
pub proof fn convert_nnf_form_not_implies_prop<A>(big_f: Mltl<A>, init_f: Mltl<A>)
    requires
        Mltl::Not(Box::new(big_f)) == convert_nnf_spec(init_f),
    ensures
        exists|p: A| big_f == Mltl::Prop(p),
    decreases depth_mltl(init_f),
{
    reveal_with_fuel(depth_mltl, 2);
    match init_f {
        Mltl::Not(g) => match *g {
            Mltl::Prop(p) => {
                assert(big_f == Mltl::<A>::Prop(p));
            },
            Mltl::Not(phi) => convert_nnf_form_not_implies_prop(big_f, *phi),
            _ => {},
        },
        _ => {},
    }
}

/// `convert_nnf (convert_nnf F) = convert_nnf F`
pub proof fn convert_nnf_convert_nnf<A>(f: Mltl<A>)
    ensures
        convert_nnf_spec(convert_nnf_spec(f)) == convert_nnf_spec(f),
    decreases depth_mltl(f),
{
    reveal_with_fuel(depth_mltl, 2);
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => {},
        Mltl::Not(g) => match *g {
            Mltl::True | Mltl::False | Mltl::Prop(_) => {},
            Mltl::Not(phi) => convert_nnf_convert_nnf(*phi),
            Mltl::And(phi, psi) | Mltl::Or(phi, psi) | Mltl::Until(phi, _, _, psi)
            | Mltl::Release(phi, _, _, psi) => {
                convert_nnf_convert_nnf(Mltl::Not(phi));
                convert_nnf_convert_nnf(Mltl::Not(psi));
            },
            Mltl::Future(_, _, phi) | Mltl::Global(_, _, phi) => {
                convert_nnf_convert_nnf(Mltl::Not(phi));
            },
        },
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) | Mltl::Until(phi, _, _, psi)
        | Mltl::Release(phi, _, _, psi) => {
            convert_nnf_convert_nnf(*phi);
            convert_nnf_convert_nnf(*psi);
        },
        Mltl::Future(_, _, phi) | Mltl::Global(_, _, phi) => {
            convert_nnf_convert_nnf(*phi);
        },
    }
}

/// Not in Isabelle: negation normal form, i.e. `Not` is applied only to atoms.
/// (Isabelle states the shape piecewise, e.g. `convert_nnf_form_Not_Implies_Prop`.)
pub open spec fn is_nnf<A>(f: Mltl<A>) -> bool
    decreases f,
{
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => true,
        Mltl::Not(g) => *g is Prop,
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) | Mltl::Until(phi, _, _, psi)
        | Mltl::Release(phi, _, _, psi) => is_nnf(*phi) && is_nnf(*psi),
        Mltl::Future(_, _, phi) | Mltl::Global(_, _, phi) => is_nnf(*phi),
    }
}

/// Not in Isabelle: `convert_nnf` produces negation normal form.
pub proof fn convert_nnf_is_nnf<A>(f: Mltl<A>)
    ensures
        is_nnf(convert_nnf_spec(f)),
    decreases depth_mltl(f),
{
    reveal_with_fuel(depth_mltl, 2);
    match f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => {},
        Mltl::Not(g) => match *g {
            Mltl::True | Mltl::False | Mltl::Prop(_) => {},
            Mltl::Not(phi) => convert_nnf_is_nnf(*phi),
            Mltl::And(phi, psi) | Mltl::Or(phi, psi) | Mltl::Until(phi, _, _, psi)
            | Mltl::Release(phi, _, _, psi) => {
                convert_nnf_is_nnf(Mltl::Not(phi));
                convert_nnf_is_nnf(Mltl::Not(psi));
            },
            Mltl::Future(_, _, phi) | Mltl::Global(_, _, phi) => {
                convert_nnf_is_nnf(Mltl::Not(phi));
            },
        },
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) | Mltl::Until(phi, _, _, psi)
        | Mltl::Release(phi, _, _, psi) => {
            convert_nnf_is_nnf(*phi);
            convert_nnf_is_nnf(*psi);
        },
        Mltl::Future(_, _, phi) | Mltl::Global(_, _, phi) => {
            convert_nnf_is_nnf(*phi);
        },
    }
}

/// `F = convert_nnf init_F ⟹ G ∈ subformulas F ⟹ ∃init_G. G = convert_nnf init_G`
///
/// Returns the witness `init_G` (stronger form of Isabelle's `∃`).
pub proof fn nnf_subformulas<A>(init_f: Mltl<A>, g: Mltl<A>) -> (init_g: Mltl<A>)
    requires
        subformulas(convert_nnf_spec(init_f)).contains(g),
    ensures
        g == convert_nnf_spec(init_g),
    decreases depth_mltl(init_f),
{
    reveal_with_fuel(depth_mltl, 2);
    reveal_with_fuel(subformulas, 2);
    match init_f {
        Mltl::True | Mltl::False | Mltl::Prop(_) => { assert(false); arbitrary() },
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) | Mltl::Until(phi, _, _, psi)
        | Mltl::Release(phi, _, _, psi) => {
            if g == convert_nnf_spec(*phi) {
                *phi
            } else if g == convert_nnf_spec(*psi) {
                *psi
            } else if subformulas(convert_nnf_spec(*phi)).contains(g) {
                nnf_subformulas(*phi, g)
            } else {
                nnf_subformulas(*psi, g)
            }
        },
        Mltl::Future(_, _, phi) | Mltl::Global(_, _, phi) => {
            if g == convert_nnf_spec(*phi) {
                *phi
            } else {
                nnf_subformulas(*phi, g)
            }
        },
        Mltl::Not(h) => match *h {
            Mltl::True | Mltl::False => { assert(false); arbitrary() },
            Mltl::Prop(p) => {
                assert(convert_nnf_spec(init_f) == Mltl::Not(Box::new(Mltl::Prop(p))));
                assert(subformulas(Mltl::Not(Box::new(Mltl::Prop(p)))) =~= Set::empty().insert(Mltl::Prop(p)));
                Mltl::Prop(p)
            },
            Mltl::Not(phi) => {
                assert(convert_nnf_spec(init_f) == convert_nnf_spec(*phi));
                nnf_subformulas(*phi, g)
            },
            Mltl::And(phi, psi) | Mltl::Or(phi, psi) | Mltl::Until(phi, _, _, psi)
            | Mltl::Release(phi, _, _, psi) => {
                if g == convert_nnf_spec(Mltl::Not(phi)) {
                    Mltl::Not(phi)
                } else if g == convert_nnf_spec(Mltl::Not(psi)) {
                    Mltl::Not(psi)
                } else if subformulas(convert_nnf_spec(Mltl::Not(phi))).contains(g) {
                    nnf_subformulas(Mltl::Not(phi), g)
                } else {
                    nnf_subformulas(Mltl::Not(psi), g)
                }
            },
            Mltl::Future(_, _, phi) | Mltl::Global(_, _, phi) => {
                if g == convert_nnf_spec(Mltl::Not(phi)) {
                    Mltl::Not(phi)
                } else {
                    nnf_subformulas(Mltl::Not(phi), g)
                }
            },
        },
    }
}

// ---------------------------------------------------------------------------
// Computation length
// ---------------------------------------------------------------------------

/// `complen_mltl φ`: trace length needed to evaluate `φ`.
pub open spec fn complen_mltl<A>(f: Mltl<A>) -> nat
    decreases f,
{
    match f {
        Mltl::False | Mltl::True | Mltl::Prop(_) => 1,
        Mltl::Not(phi) => complen_mltl(*phi),
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) => max_nat(complen_mltl(*phi), complen_mltl(*psi)),
        Mltl::Global(_, b, phi) | Mltl::Future(_, b, phi) => (b + complen_mltl(*phi)) as nat,
        Mltl::Release(phi, _, b, psi) | Mltl::Until(phi, _, b, psi) =>
            (b + max_nat(nat_sub(complen_mltl(*phi), 1), complen_mltl(*psi))) as nat,
    }
}

/// Isabelle `complen_geq_one` (`MLTL_Properties.thy`).
pub proof fn complen_geq_one<A>(f: Mltl<A>)
    ensures
        complen_mltl(f) >= 1,
    decreases f,
{
    match f {
        Mltl::False | Mltl::True | Mltl::Prop(_) => {},
        Mltl::Not(phi) => complen_geq_one(*phi),
        Mltl::And(phi, psi) | Mltl::Or(phi, psi) => complen_geq_one(*phi),
        Mltl::Global(_, _, phi) | Mltl::Future(_, _, phi) => complen_geq_one(*phi),
        Mltl::Release(_, _, _, psi) | Mltl::Until(_, _, _, psi) => complen_geq_one(*psi),
    }
}

/// `make_empty_trace n`: `n` empty states.
pub open spec fn make_empty_trace<A>(n: nat) -> Seq<Set<A>>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        seq![Set::empty()] + make_empty_trace((n - 1) as nat)
    }
}

/// Isabelle `length_make_empty_trace` (`MLTL_Properties.thy`).
pub proof fn length_make_empty_trace<A>(n: nat)
    ensures
        make_empty_trace::<A>(n).len() == n,
    decreases n,
{
    if n > 0 {
        length_make_empty_trace::<A>((n - 1) as nat);
    }
}

/// `make_empty_trace (a+1) ⊨_m G[a,b] True = (a ≤ b)`
pub proof fn semantics_of_not_a_lteq_b<A>(a: usize, b: usize)
    ensures
        semantics_mltl(make_empty_trace::<A>((a + 1) as nat), Mltl::Global(a, b, Box::new(Mltl::True))) == (a <= b),
{
    reveal_with_fuel(semantics_mltl, 2);
    length_make_empty_trace::<A>((a + 1) as nat);
}

/// `make_empty_trace (a+1) ⊨_m Not (G[a,b] True) = ¬(a ≤ b)`
pub proof fn semantics_of_not_a_lteq_b2<A>(a: usize, b: usize)
    ensures
        semantics_mltl(
            make_empty_trace::<A>((a + 1) as nat),
            Mltl::Not(Box::new(Mltl::Global(a, b, Box::new(Mltl::True)))),
        ) == !(a <= b),
{
    semantics_of_not_a_lteq_b::<A>(a, b);
}

// ---------------------------------------------------------------------------
// Custom induction rules
// ---------------------------------------------------------------------------
// Isabelle states these as induction rules with named cases; here they are
// lemmas over a predicate `p: spec_fn(Mltl<A>) -> bool`, each case a
// quantified precondition.

/// `MLTL_induct`: for well-defined formulas, a semantics-invariant property
/// holds if it holds for True, False, Prop and is preserved by Not, And, Until.
pub proof fn mltl_induct<A>(p: spec_fn(Mltl<A>) -> bool, f: Mltl<A>)
    requires
        intervals_welldef(f),
        // PProp
        forall|f1: Mltl<A>, g1: Mltl<A>| #[trigger] semantic_equiv(f1, g1) ==> p(f1) == p(g1),
        p(Mltl::True),
        p(Mltl::False),
        forall|q: A| #[trigger] p(Mltl::Prop(q)),
        forall|g1: Mltl<A>| p(g1) ==> #[trigger] p(Mltl::Not(Box::new(g1))),
        forall|f1: Mltl<A>, f2: Mltl<A>| p(f1) && p(f2) ==> #[trigger] p(Mltl::And(Box::new(f1), Box::new(f2))),
        forall|f1: Mltl<A>, f2: Mltl<A>, a: usize, b: usize|
            p(f1) && p(f2) ==> #[trigger] p(Mltl::Until(Box::new(f1), a, b, Box::new(f2))),
    ensures
        p(f),
    decreases f,
{
    match f {
        Mltl::True | Mltl::False => {},
        Mltl::Prop(q) => { assert(p(Mltl::Prop(q))); },
        Mltl::Not(g) => {
            mltl_induct(p, *g);
            assert(p(Mltl::Not(Box::new(*g))));
            assert(p(f));
        },
        Mltl::And(f1, f2) => {
            mltl_induct(p, *f1);
            mltl_induct(p, *f2);
            assert(p(Mltl::And(Box::new(*f1), Box::new(*f2))));
            assert(p(f));
        },
        Mltl::Or(f1, f2) => {
            mltl_induct(p, *f1);
            mltl_induct(p, *f2);
            // F1 Or F2 ≡ Not ((Not F1) And (Not F2))
            let nf1 = Mltl::Not(f1);
            let nf2 = Mltl::Not(f2);
            let rhs = Mltl::Not(Box::new(Mltl::And(Box::new(nf1), Box::new(nf2))));
            assert(p(rhs));
            assert(semantic_equiv(f, rhs)) by { reveal_with_fuel(semantics_mltl, 3); }
            assert(p(f));
        },
        Mltl::Future(a, b, g) => {
            mltl_induct(p, *g);
            let u = Mltl::Until(Box::new(Mltl::True), a, b, g);
            assert(p(u));
            future_as_until(a, b, *g);
            assert(semantic_equiv(f, u));
            assert(p(f));
        },
        Mltl::Global(a, b, g) => {
            mltl_induct(p, *g);
            // G φ ≡ Not (F (Not φ)) ≡ Not (True U (Not φ))
            let ng = Mltl::Not(g);
            let rhs = Mltl::Not(Box::new(Mltl::Until(Box::new(Mltl::True), a, b, Box::new(ng))));
            assert(p(rhs));
            globally_future_dual(a, b, *g);
            future_as_until(a, b, ng);
            let fut = Mltl::Future(a, b, Box::new(ng));
            let unt = Mltl::Until(Box::new(Mltl::True), a, b, Box::new(ng));
            assert forall|pi: Seq<Set<A>>| #[trigger] semantics_mltl(pi, f) == semantics_mltl(pi, rhs) by {
                assert(semantics_mltl(pi, f) == semantics_mltl(pi, Mltl::Not(Box::new(fut))));
                assert(semantics_mltl(pi, fut) == semantics_mltl(pi, unt));
            }
            assert(p(f));
        },
        Mltl::Until(f1, a, b, f2) => {
            mltl_induct(p, *f1);
            mltl_induct(p, *f2);
            assert(p(Mltl::Until(Box::new(*f1), a, b, Box::new(*f2))));
            assert(p(f));
        },
        Mltl::Release(f1, a, b, f2) => {
            mltl_induct(p, *f1);
            mltl_induct(p, *f2);
            let rhs = Mltl::Not(Box::new(Mltl::Until(Box::new(Mltl::Not(f1)), a, b, Box::new(Mltl::Not(f2)))));
            assert(p(rhs));
            release_until_dual(a, b, *f1, *f2);
            assert(semantic_equiv(f, rhs));
            assert(p(f));
        },
    }
}

/// `nnf_induct`: a property of NNF formulas (`F = convert_nnf init_F`) holds
/// if it holds for True, False, Prop, Not Prop and is preserved by the
/// remaining constructors.
pub proof fn nnf_induct<A>(p: spec_fn(Mltl<A>) -> bool, f: Mltl<A>, init_f: Mltl<A>)
    requires
        f == convert_nnf_spec(init_f),
        p(Mltl::True),
        p(Mltl::False),
        forall|q: A| #[trigger] p(Mltl::Prop(q)),
        forall|f1: Mltl<A>, f2: Mltl<A>| p(f1) && p(f2) ==> #[trigger] p(Mltl::And(Box::new(f1), Box::new(f2))),
        forall|f1: Mltl<A>, f2: Mltl<A>| p(f1) && p(f2) ==> #[trigger] p(Mltl::Or(Box::new(f1), Box::new(f2))),
        forall|f1: Mltl<A>, a: usize, b: usize| p(f1) ==> #[trigger] p(Mltl::Future(a, b, Box::new(f1))),
        forall|f1: Mltl<A>, a: usize, b: usize| p(f1) ==> #[trigger] p(Mltl::Global(a, b, Box::new(f1))),
        forall|f1: Mltl<A>, f2: Mltl<A>, a: usize, b: usize|
            p(f1) && p(f2) ==> #[trigger] p(Mltl::Until(Box::new(f1), a, b, Box::new(f2))),
        forall|f1: Mltl<A>, f2: Mltl<A>, a: usize, b: usize|
            p(f1) && p(f2) ==> #[trigger] p(Mltl::Release(Box::new(f1), a, b, Box::new(f2))),
        forall|q: A| #[trigger] p(Mltl::Not(Box::new(Mltl::Prop(q)))),
    ensures
        p(f),
    decreases f,
{
    reveal_with_fuel(subformulas, 1);
    match f {
        Mltl::True | Mltl::False => {},
        Mltl::Prop(q) => { assert(p(Mltl::Prop(q))); },
        Mltl::Not(g) => {
            convert_nnf_form_not_implies_prop(*g, init_f);
            let q = choose|q: A| *g == Mltl::Prop(q);
            assert(f == Mltl::Not(Box::new(Mltl::Prop(q))));
        },
        Mltl::And(f1, f2) => {
            assert(subformulas(f).contains(*f1));
            assert(subformulas(f).contains(*f2));
            let i1 = nnf_subformulas(init_f, *f1);
            let i2 = nnf_subformulas(init_f, *f2);
            nnf_induct(p, *f1, i1);
            nnf_induct(p, *f2, i2);
            assert(p(Mltl::And(Box::new(*f1), Box::new(*f2))));
        },
        Mltl::Or(f1, f2) => {
            assert(subformulas(f).contains(*f1));
            assert(subformulas(f).contains(*f2));
            let i1 = nnf_subformulas(init_f, *f1);
            let i2 = nnf_subformulas(init_f, *f2);
            nnf_induct(p, *f1, i1);
            nnf_induct(p, *f2, i2);
            assert(p(Mltl::Or(Box::new(*f1), Box::new(*f2))));
        },
        Mltl::Until(f1, a, b, f2) => {
            assert(subformulas(f).contains(*f1));
            assert(subformulas(f).contains(*f2));
            let i1 = nnf_subformulas(init_f, *f1);
            let i2 = nnf_subformulas(init_f, *f2);
            nnf_induct(p, *f1, i1);
            nnf_induct(p, *f2, i2);
            assert(p(Mltl::Until(Box::new(*f1), a, b, Box::new(*f2))));
        },
        Mltl::Release(f1, a, b, f2) => {
            assert(subformulas(f).contains(*f1));
            assert(subformulas(f).contains(*f2));
            let i1 = nnf_subformulas(init_f, *f1);
            let i2 = nnf_subformulas(init_f, *f2);
            nnf_induct(p, *f1, i1);
            nnf_induct(p, *f2, i2);
            assert(p(Mltl::Release(Box::new(*f1), a, b, Box::new(*f2))));
        },
        Mltl::Future(a, b, f1) => {
            assert(subformulas(f).contains(*f1));
            let i1 = nnf_subformulas(init_f, *f1);
            nnf_induct(p, *f1, i1);
            assert(p(Mltl::Future(a, b, Box::new(*f1))));
        },
        Mltl::Global(a, b, f1) => {
            assert(subformulas(f).contains(*f1));
            let i1 = nnf_subformulas(init_f, *f1);
            nnf_induct(p, *f1, i1);
            assert(p(Mltl::Global(a, b, Box::new(*f1))));
        },
    }
}

} // verus!

// The `MLTL_Properties_Extended.thy` part and the executable conversions live
// in `properties_extended.rs`; this keeps `mltl_core::properties::*` complete.
pub use crate::properties_extended::*;
