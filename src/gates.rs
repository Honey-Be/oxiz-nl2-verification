//! The two runtime soundness gates, formally. `covering.rs` proves G-UNSAT;
//! this proves the (dual, near-trivial but load-bearing) **G-SAT** direction:
//! an exhibited model that satisfies every atom is a genuine SAT witness, so a
//! `Sat` backed by `Model::checks` is never wrong.
//!
//! Together they are the whole soundness contract of the explainer ladder: a
//! verdict is trusted only when one of these gates re-verifies its certificate,
//! so a buggy explainer/projection downgrades to `Unknown`, never to a false
//! `Sat`/`Unsat`.
//!
//! Run with: `verus src/gates.rs`.

use vstd::prelude::*;

verus! {

/// The conjunction of `atoms` holds at point `p` iff every atom holds at `p`.
/// (Mirrors `covering::conjunction_holds`.)
pub open spec fn conjunction_holds<P>(atoms: Seq<spec_fn(P) -> bool>, p: P) -> bool {
    forall|k: int| 0 <= k < atoms.len() ==> #[trigger] (atoms[k])(p)
}

/// The conjunction is satisfiable iff some point satisfies every atom.
pub open spec fn satisfiable<P>(atoms: Seq<spec_fn(P) -> bool>) -> bool {
    exists|p: P| #[trigger] conjunction_holds(atoms, p)
}

/// **G-SAT soundness**: a `witness` at which every atom holds proves the
/// conjunction is satisfiable. (This is what `Model::checks` certifies before a
/// `Sat` verdict is trusted — an exact re-evaluation of every atom at the
/// model.)
pub proof fn checked_model_implies_sat<P>(atoms: Seq<spec_fn(P) -> bool>, witness: P)
    requires
        conjunction_holds(atoms, witness),
    ensures
        satisfiable(atoms),
{
    assert(conjunction_holds(atoms, witness)); // `witness` is the existential
}

/// Contrapositive bridge to G-UNSAT: if no point satisfies the conjunction
/// (what `covering::covering_implies_unsat` establishes), then it is not
/// satisfiable — i.e. the two gates partition the verdict space soundly.
pub proof fn no_model_implies_unsat<P>(atoms: Seq<spec_fn(P) -> bool>)
    requires
        forall|p: P| !conjunction_holds(atoms, p),
    ensures
        !satisfiable(atoms),
{
    assert(!satisfiable(atoms)) by {
        if satisfiable(atoms) {
            let p = choose|p: P| conjunction_holds(atoms, p);
            assert(conjunction_holds(atoms, p));
            assert(false);
        }
    }
}

fn main() {}

}
