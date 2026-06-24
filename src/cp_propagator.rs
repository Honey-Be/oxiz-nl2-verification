//! **선검증** — soundness of a CP (constraint-propagation) propagator on adsmt's
//! shared `TheoryHooks` trail
//! (`external/oxiz/oxiz-sat/src/solver/theory_hooks.rs`, the §4.2 bus).
//!
//! This is the constraint-programming analog of the ASP `answer_set_gate`
//! keystone and of `nia`'s bounded-search lemma — the load-bearing invariant for
//! turning the `fdlcg` prototype (oxiz-nl2) into a *citizen of the one trail*
//! rather than a private solver. A CP propagator keeps a **domain box**: a sound
//! OVER-APPROXIMATION of the feasible set of the currently asserted atoms. It
//! answers the trail with two `TheoryStep`s:
//!
//!   * `Conflict{explanation}` when the box becomes EMPTY, and
//!   * `Propagate{lit, reason}` when every point of the box forces a literal.
//!
//! The whole `FALSE_UNSAT = 0` / no-false-propagation obligation reduces to ONE
//! invariant — the box over-approximates the feasible set — plus the soundness of
//! each individual tightening rule. This file proves the three facts the bus
//! adapter rests on:
//!
//!   1. [`empty_box_is_sound_conflict`] — under the invariant an EMPTY box is a
//!      sound `Conflict` (no false UNSAT). The CP core of `FALSE_UNSAT = 0`.
//!   2. [`tightening_preserves_over_approx`] — a *sound* tightening keeps the
//!      invariant, so the whole `propagate()` fixpoint of tightenings stays sound
//!      down to the (possibly empty) final box lemma 1 reads.
//!   3. [`box_forced_lit_is_valid_propagation`] — a box-forced literal yields a
//!      `Propagate` whose reason clause is theory-valid (no false propagation).
//!
//! Interval arithmetic's over-approximation property — the analytic part — is the
//! explicit hypothesis, exactly as Cauchy-bound completeness is in `nia`; it is
//! runtime-guarded by the G-UNSAT reverify, so a buggy tightening rule can only
//! ever downgrade to `Unknown`, never to a false `Unsat`/propagation.
//!
//! Run with `verus src/cp_propagator.rs`.

use vstd::prelude::*;

verus! {

/// The asserted atom-conjunction is satisfiable at some point of the space `P`.
pub open spec fn feasible_sat<P>(feasible: spec_fn(P) -> bool) -> bool {
    exists|p: P| #[trigger] feasible(p)
}

/// **Over-approximation invariant**: every feasible point lies in the box. The one
/// fact every CP-propagator `TheoryStep` is trusted against.
pub open spec fn over_approx<P>(
    feasible: spec_fn(P) -> bool,
    in_box: spec_fn(P) -> bool,
) -> bool {
    forall|p: P| #[trigger] feasible(p) ==> in_box(p)
}

/// (1) **Empty box ⟹ sound conflict.** If the box over-approximates the feasible
/// set and the box is empty, the asserted conjunction is UNSAT — so the
/// propagator's `Conflict` is never false. This is the CP propagator's
/// `FALSE_UNSAT = 0` core (the analog of `bounded_search_sound`).
pub proof fn empty_box_is_sound_conflict<P>(
    feasible: spec_fn(P) -> bool,
    in_box: spec_fn(P) -> bool,
)
    requires
        over_approx(feasible, in_box),
        forall|p: P| !(#[trigger] in_box(p)),
    ensures
        !feasible_sat(feasible),
{
    assert(!feasible_sat(feasible)) by {
        if feasible_sat(feasible) {
            let p = choose|p: P| #[trigger] feasible(p);
            assert(feasible(p));
            assert(in_box(p));   // over-approximation
            assert(!in_box(p));  // emptiness
            assert(false);
        }
    }
}

/// (2) **Sound tightening preserves the invariant.** A propagation step replaces
/// `in_box` by a tighter `in_box2`. It is *sound* when no feasible in-box point is
/// dropped (`feasible ∧ in_box ⟹ in_box2`). Then `in_box2` still over-approximates
/// the feasible set — so a `propagate()` fixpoint of sound tightenings keeps the
/// invariant all the way down to the (possibly empty) final box lemma (1) reads.
pub proof fn tightening_preserves_over_approx<P>(
    feasible: spec_fn(P) -> bool,
    in_box: spec_fn(P) -> bool,
    in_box2: spec_fn(P) -> bool,
)
    requires
        over_approx(feasible, in_box),
        forall|p: P| (#[trigger] feasible(p)) && in_box(p) ==> in_box2(p),
    ensures
        over_approx(feasible, in_box2),
{
    assert forall|p: P| #[trigger] feasible(p) implies in_box2(p) by {
        assert(in_box(p));   // over_approx(feasible, in_box)
        assert(in_box2(p));  // soundness of the tightening
    }
}

/// (3) **Box-forced literal ⟹ valid propagation.** The `Propagate` path: if every
/// point of the box makes `lit` true (the propagator read a forced bound) and the
/// box over-approximates the feasible set, then `lit` holds at every feasible point
/// — i.e. the asserted conjunction entails `lit`, so the reason clause
/// `lit ∨ ¬asserted` is theory-valid. No false propagation.
pub proof fn box_forced_lit_is_valid_propagation<P>(
    feasible: spec_fn(P) -> bool,
    in_box: spec_fn(P) -> bool,
    lit: spec_fn(P) -> bool,
)
    requires
        over_approx(feasible, in_box),
        forall|p: P| #[trigger] in_box(p) ==> lit(p),
    ensures
        forall|p: P| #[trigger] feasible(p) ==> lit(p),
{
    assert forall|p: P| #[trigger] feasible(p) implies lit(p) by {
        assert(in_box(p));  // over-approximation
        assert(lit(p));     // box forces lit
    }
}

fn main() {}

}
