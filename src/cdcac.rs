//! M4 **후검증** — the soundness of CDCAC's cell-sampling decision, formalised.
//!
//! The implementation (`oxiz-nl2/src/cdcac.rs`) decides UNSAT by sampling **one
//! representative point per cell** of the projection-induced decomposition and
//! checking that the conjunction is infeasible at each. This is sound *given*
//! the McCallum **cell-invariance** property: the conjunction's truth value is
//! constant on each cell. Cell-invariance itself is NOT proven here — it is the
//! McCallum/delineability assumption, runtime/differential-guarded (and the
//! implementation bails to `Unknown` on the degenerate, non-well-oriented cases
//! where it can fail, e.g. a non-square-free input). This lemma proves that,
//! granting cell-invariance, the implementation's logic — "every cell
//! representative is infeasible ⟹ UNSAT" — is correct.
//!
//! Together with `covering.rs` (G-UNSAT bookkeeping) and `gates.rs` (G-SAT),
//! this pins the exact formal trust boundary of the CDCAC tier. Run with
//! `verus src/cdcac.rs`.

use vstd::prelude::*;

verus! {

/// `cell_of` assigns each point to a cell index; `rep` gives each cell its
/// representative point; `c` is the conjunction (true iff the point satisfies
/// every constraint). **Cell-invariance** is the hypothesis that `c` agrees at
/// a point and at its cell's representative.
pub open spec fn cell_invariant<P>(
    c: spec_fn(P) -> bool,
    cell_of: spec_fn(P) -> int,
    rep: spec_fn(int) -> P,
) -> bool {
    forall|p: P| #[trigger] c(p) == c(rep(cell_of(p)))
}

/// The conjunction `c` is unsatisfiable.
pub open spec fn unsat<P>(c: spec_fn(P) -> bool) -> bool {
    forall|p: P| !(#[trigger] c(p))
}

/// The conjunction `c` is satisfiable.
pub open spec fn sat<P>(c: spec_fn(P) -> bool) -> bool {
    exists|p: P| #[trigger] c(p)
}

/// **CDCAC cell-sampling soundness**: under cell-invariance, if every cell's
/// representative is infeasible then *no* point is feasible — i.e. the
/// conjunction is UNSAT. This is exactly the inference the implementation makes
/// after finding every sampled cell representative infeasible.
pub proof fn all_reps_infeasible_implies_unsat<P>(
    c: spec_fn(P) -> bool,
    cell_of: spec_fn(P) -> int,
    rep: spec_fn(int) -> P,
)
    requires
        cell_invariant(c, cell_of, rep),
        forall|i: int| !#[trigger] c(rep(i)),
    ensures
        unsat(c),
{
    assert forall|p: P| !(#[trigger] c(p)) by {
        // cell-invariance: c(p) == c(rep(cell_of(p)))
        assert(c(p) == c(rep(cell_of(p))));
        // every representative is infeasible
        assert(!c(rep(cell_of(p))));
    }
}

/// Dual, for completeness of the picture: a feasible representative is a genuine
/// model (the CDCAC `Sat` path — which the implementation additionally re-checks
/// through G-SAT). No cell-invariance needed: the representative *is* a witness.
pub proof fn feasible_rep_implies_sat<P>(c: spec_fn(P) -> bool, witness: P)
    requires
        c(witness),
    ensures
        sat(c),
{
    assert(c(witness));
}

fn main() {}

}
