//! M5 **선검증** — soundness of the bounded integer search (NIA, single
//! variable).
//!
//! For a single integer variable, the real feasible set is bounded by the
//! polynomial's Cauchy root bound `B`: beyond `±B` no root lies, so the sign
//! structure — and hence (in)feasibility — is constant, and the integer just
//! past `±B` represents each unbounded tail. So every *integer* point of the
//! feasible set lies in a finite range `[lo, hi]` (the analytic Cauchy-bound
//! fact, made an explicit hypothesis here — it is the runtime/differential-
//! guarded part, mirroring M4's cell-invariance). This lemma proves the
//! implementation's inference: search that finite range exhaustively; if no
//! integer in it satisfies the conjunction, it is integer-UNSAT.
//!
//! Run with `verus src/nia.rs`.

use vstd::prelude::*;

verus! {

/// The conjunction `c` (over integers) has an integer solution.
pub open spec fn int_sat(c: spec_fn(int) -> bool) -> bool {
    exists|n: int| #[trigger] c(n)
}

/// **Bounded integer-search soundness**: if every integer solution lies in
/// `[lo, hi]` (search-bound completeness) and no integer in `[lo, hi]` is a
/// solution, then there is no integer solution at all.
pub proof fn bounded_search_sound(c: spec_fn(int) -> bool, lo: int, hi: int)
    requires
        forall|n: int| #[trigger] c(n) ==> lo <= n <= hi,
        forall|n: int| lo <= n <= hi ==> !(#[trigger] c(n)),
    ensures
        !int_sat(c),
{
    assert(!int_sat(c)) by {
        if int_sat(c) {
            let n = choose|n: int| #[trigger] c(n);
            assert(c(n));
            assert(lo <= n <= hi); // by completeness
            assert(!c(n)); // by the in-range check
            assert(false);
        }
    }
}

/// Real-relaxation soundness (the other NIA pillar the implementation uses):
/// if no *real* point satisfies the conjunction, then no integer does either —
/// integers are reals. (`cr` is the conjunction over ℝ; `embed` maps an integer
/// to its real point; the hypothesis is that `cr` agrees with the integer
/// conjunction `c` on embedded integers.)
pub proof fn real_unsat_implies_int_unsat<R>(
    c: spec_fn(int) -> bool,
    cr: spec_fn(R) -> bool,
    embed: spec_fn(int) -> R,
)
    requires
        forall|r: R| !(#[trigger] cr(r)),
        forall|n: int| #[trigger] c(n) == cr(embed(n)),
    ensures
        !int_sat(c),
{
    assert(!int_sat(c)) by {
        if int_sat(c) {
            let n = choose|n: int| #[trigger] c(n);
            assert(c(n) == cr(embed(n)));
            assert(!cr(embed(n)));
            assert(false);
        }
    }
}

fn main() {}

}
