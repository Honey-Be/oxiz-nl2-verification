//! CDCAC recursive (cylindrical) covering soundness — the 선검증 for replacing
//! the full-CAD `decide_nvar` with the model-driven **Conflict-Driven Cylindrical
//! Algebraic Covering** engine (Ábrahám–Davenport–England–Kremer 2020,
//! Algorithm 2 `get_unsat_cover`). Discharged in Verus BEFORE the engine lands
//! in oxiz-nl2 ([선검증 → 구현 → 후검증], from M4 onward).
//!
//! Where [`covering.rs`] proves the *flat* G-UNSAT covering lemma (cells over the
//! whole space ⟹ unsat), this proves the **per-dimension step** the CDCAC
//! recursion actually performs: at dimension `i`, given a fixed partial sample
//! `s ∈ ℝ^{i-1}`, the algorithm produces unsat *intervals* on the `x_i` axis and
//! concludes `s` cannot be extended once those intervals cover all of ℝ. The
//! soundness of that step is:
//!
//!   If the covering intervals cover the `x_i` axis, and each interval is
//!   certified infeasible (no `x_i` in it admits a feasible completion), then NO
//!   value of `x_i` admits a feasible completion — i.e. `s` is infeasible.
//!
//! `infeasible_at(r)` is the abstract inductive content: at the deepest level
//! (`i = n`, Algorithm 3) it is "the point `s × r` falsifies some constraint";
//! at a shallower level it is exactly the UNSAT result the recursive
//! `get_unsat_cover(s × r)` returned. Chaining this lemma down the dimensions —
//! each interval's infeasibility supplied by the level below, the deepest by a
//! falsified constraint — yields global UNSAT, the same compositional pattern as
//! [`covering.rs`]. The runtime/differential only ever has to re-check the two
//! hypotheses (cover + per-interval infeasibility); the McCallum characterisation
//! that *generalises* a sample to an interval is never trusted for soundness
//! (a wrong generalisation can only fail to cover ℝ ⟹ `Unknown`, never a false
//! `Unsat`), exactly as in the flat case.
//!
//! Run with: `verus src/cdcac_covering.rs` (see `justfile`).

use vstd::prelude::*;

verus! {

/// `r` (a value for `x_i`) lies in some covering interval.
pub open spec fn in_some_interval<R>(intervals: Seq<spec_fn(R) -> bool>, r: R) -> bool {
    exists|j: int| 0 <= j < intervals.len() && (#[trigger] (intervals[j])(r))
}

/// Hypothesis re-checked at runtime (covering): the unsat intervals cover the
/// whole `x_i` axis — every value lies in some interval.
pub open spec fn intervals_cover<R>(intervals: Seq<spec_fn(R) -> bool>) -> bool {
    forall|r: R| #[trigger] in_some_interval(intervals, r)
}

/// Interval `j` is certified infeasible: every `x_i` value in it admits no
/// feasible completion of the partial sample.
pub open spec fn interval_infeasible<R>(
    intervals: Seq<spec_fn(R) -> bool>,
    infeasible_at: spec_fn(R) -> bool,
    j: int,
) -> bool {
    forall|r: R| (#[trigger] (intervals[j])(r)) ==> infeasible_at(r)
}

/// Hypothesis re-checked at runtime (per-interval certification): every covering
/// interval is infeasible. At `i = n` this is Algorithm 3 (the interval's
/// defining constraint is false on it); at `i < n` it is the UNSAT result of the
/// recursive `get_unsat_cover` over the interval.
pub open spec fn each_interval_infeasible<R>(
    intervals: Seq<spec_fn(R) -> bool>,
    infeasible_at: spec_fn(R) -> bool,
) -> bool {
    forall|j: int|
        0 <= j < intervals.len() ==> #[trigger] interval_infeasible(intervals, infeasible_at, j)
}

/// **CDCAC per-level soundness** (Algorithm 2, the UNSAT branch): if the unsat
/// intervals cover the `x_i` axis and each is certified infeasible, then no value
/// of `x_i` admits a feasible completion — the partial sample is infeasible and
/// the algorithm soundly returns UNSAT (then projects to dimension `i-1`).
pub proof fn interval_covering_refutes<R>(
    intervals: Seq<spec_fn(R) -> bool>,
    infeasible_at: spec_fn(R) -> bool,
)
    requires
        intervals_cover(intervals),
        each_interval_infeasible(intervals, infeasible_at),
    ensures
        forall|r: R| #[trigger] infeasible_at(r),
{
    assert forall|r: R| #[trigger] infeasible_at(r) by {
        // covering: `r` lies in some interval (instantiate `intervals_cover` at `r`)
        assert(in_some_interval(intervals, r));
        let j = choose|j: int| 0 <= j < intervals.len() && (intervals[j])(r);
        assert(0 <= j < intervals.len() && (intervals[j])(r));
        // that interval is certified infeasible (instantiate at `j`)
        assert(interval_infeasible(intervals, infeasible_at, j));
        // and `r` is in it, so the completion through `r` is infeasible
        assert(infeasible_at(r));
    }
}

/// **SAT direction** (Algorithm 2, the early `i = n` return): if some `x_i` value
/// `r0` is NOT in any covering interval and admits a feasible completion, then
/// `s` is extensible — feasibility is witnessed by construction, so the `Sat`
/// the algorithm reports (a concrete sample, G-SAT-checked) is sound. Here we
/// just record that an uncovered feasible point refutes the infeasibility claim.
pub proof fn uncovered_feasible_point_is_witness<R>(
    intervals: Seq<spec_fn(R) -> bool>,
    feasible_at: spec_fn(R) -> bool,
    r0: R,
)
    requires
        feasible_at(r0),
        !in_some_interval(intervals, r0),
    ensures
        exists|r: R| feasible_at(r) && !in_some_interval(intervals, r),
{
    assert(feasible_at(r0) && !in_some_interval(intervals, r0));
}

fn main() {}

}
