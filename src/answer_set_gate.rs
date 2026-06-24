//! 선검증 **keystone** for the multi-paradigm *Unified Verification Gate*
//! (`AD1/docs/design/UNIFIED_VERIFICATION_GATE.md`): the **answer-set analog of
//! `covering::covering_implies_unsat`** — it proves the *model-side ASP gate* is
//! sound on the **same soundness spine** as oxiz-nl2's G-SAT / G-UNSAT, so
//! "every paradigm explains itself" extends to ASP for free.
//!
//! The gate's model-side check for *"a theory answer set exists"* is the ordered
//! pipeline **θ ⊳ M**:
//!   1. *(G-SAT, reused)* `θ` is a model of the classical / `open` theory part.
//!   2. *(stability)* `M` is the **least model of the program reduct relative to
//!      `θ` and `M`** (Gelfond–Lifschitz). The reduct depends on `M` (negative
//!      bodies) **and** on `θ` (theory atoms), so the composition is **not** a
//!      naive `AND` — the reduct operator reads the very interpretation being
//!      checked. Getting that order wrong (checking the theory with `θ` but the
//!      reduct with a different `θ'`) is unsound; here it is made *structural*:
//!      `theory_ok` and `red` are applied to the **same** `m`.
//!
//! We abstract over uninterpreted atoms (as in `covering.rs`): the program's
//! reduct is an opaque immediate-consequence relation `red(m, i, a)` — "relative
//! to interpretation `m`, atom `a` is derivable from body-interpretation `i`" —
//! and the theory part is an opaque predicate `theory_ok`. Soundness then rests
//! **only on the bookkeeping**, independent of how the reduct / least model are
//! computed: exactly the firewall the runtime gate re-checks. A buggy
//! grounder / propagator / coupling can only fail the check ⇒ `Unknown`, never a
//! false `Sat`.
//!
//! Run with: `verus src/answer_set_gate.rs`.

use vstd::prelude::*;
use vstd::set::Set;

verus! {

/// `i` is a **model of the reduct relative to `m`**: every atom derivable under
/// `i` is already true in `i` (the rules are satisfied / supported).
pub open spec fn closed_under<A>(
    red: spec_fn(Set<A>, Set<A>, A) -> bool,
    m: Set<A>,
    i: Set<A>,
) -> bool {
    forall|a: A| #[trigger] red(m, i, a) ==> i.contains(a)
}

/// `l` is **the least model** of `m`'s reduct: closed, and contained in every
/// closed model (minimality / foundedness). The least model is unique; the gate
/// recomputes it and checks it equals `m`.
pub open spec fn is_least_model<A>(
    red: spec_fn(Set<A>, Set<A>, A) -> bool,
    m: Set<A>,
    l: Set<A>,
) -> bool {
    &&& closed_under(red, m, l)
    &&& forall|i: Set<A>| #[trigger] closed_under(red, m, i) ==> l.subset_of(i)
}

/// The **stability** condition: `m` is the least model of *its own* reduct
/// (Gelfond–Lifschitz stable model, relative to `m`'s theory atoms).
pub open spec fn stable<A>(red: spec_fn(Set<A>, Set<A>, A) -> bool, m: Set<A>) -> bool {
    is_least_model(red, m, m)
}

/// A **theory answer set** (ASPMT): the theory part holds on `m` *and* `m` is
/// stable. `theory_ok` reads `m`'s `open`/θ atoms; `red` reads its `def` atoms
/// and θ — both on the **same** `m`, which is the formal content of θ ⊳ M.
pub open spec fn theory_answer_set<A>(
    theory_ok: spec_fn(Set<A>) -> bool,
    red: spec_fn(Set<A>, Set<A>, A) -> bool,
    m: Set<A>,
) -> bool {
    &&& theory_ok(m)
    &&& stable(red, m)
}

/// What the **runtime gate** checks: the verified theory model (G-SAT) *and* the
/// recomputed-least-model stability check — i.e. there exists a least model `l`
/// of `m`'s reduct and it equals `m` — over the **same** interpretation `m`.
pub open spec fn gate_accept<A>(
    theory_ok: spec_fn(Set<A>) -> bool,
    red: spec_fn(Set<A>, Set<A>, A) -> bool,
    m: Set<A>,
) -> bool {
    &&& theory_ok(m)
    &&& exists|l: Set<A>| #[trigger] is_least_model(red, m, l) && l == m
}

/// **Gate soundness (the spine).** If the model-side gate accepts `m`, then `m`
/// is a theory answer set — the verdict *"a solution exists"* is correct,
/// independent of how the least model was computed.
pub proof fn gate_sound<A>(
    theory_ok: spec_fn(Set<A>) -> bool,
    red: spec_fn(Set<A>, Set<A>, A) -> bool,
    m: Set<A>,
)
    requires
        gate_accept(theory_ok, red, m),
    ensures
        theory_answer_set(theory_ok, red, m),
{
    let l = choose|l: Set<A>| is_least_model(red, m, l) && l == m;
    assert(is_least_model(red, m, l) && l == m);
    assert(is_least_model(red, m, m)); // l == m
}

/// **Gate tightness (model-side completeness).** The gate accepts *every* theory
/// answer set — a genuine solution is never downgraded. With `gate_sound`, the
/// gate decides the model side **exactly** (sound ∧ complete on the `∃`-side).
pub proof fn gate_tight<A>(
    theory_ok: spec_fn(Set<A>) -> bool,
    red: spec_fn(Set<A>, Set<A>, A) -> bool,
    m: Set<A>,
)
    requires
        theory_answer_set(theory_ok, red, m),
    ensures
        gate_accept(theory_ok, red, m),
{
    assert(is_least_model(red, m, m)); // = stable(red, m)
    assert(is_least_model(red, m, m) && m == m); // witness l := m for the ∃
}

/// **Foundedness ⇒ every true atom is load-bearing** — the property that
/// separates an *answer set* from a mere *model*, and the reason the gate is
/// stronger than plain G-SAT for the `def` part. In a stable `m`, no true atom
/// `a` can be dropped while the rest stays closed: an *unsupported* atom is
/// impossible. (Proof: stability gives `m ⊆ i` for every closed `i`; instantiate
/// `i := m \ {a}`, closed by hypothesis, to get `a ∈ m \ {a}` — absurd.)
pub proof fn stable_atoms_are_supported<A>(
    red: spec_fn(Set<A>, Set<A>, A) -> bool,
    m: Set<A>,
    a: A,
)
    requires
        stable(red, m),
        m.contains(a),
        closed_under(red, m, m.remove(a)),
    ensures
        false,
{
    // stability's leastness, instantiated at the closed set `m.remove(a)`:
    assert(m.subset_of(m.remove(a)));
    // subset + `a ∈ m` gives `a ∈ m.remove(a)`, contradicting `Set::remove`.
    assert(m.remove(a).contains(a));
    assert(!m.remove(a).contains(a));
}

fn main() {}

}
