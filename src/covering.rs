//! G-UNSAT covering-soundness — the load-bearing M4 (CDCAC) soundness invariant,
//! pre-verified in Verus BEFORE the McCallum/CDCAC implementation lands in
//! oxiz-nl2 (the [선검증 → 구현 → 후검증] discipline, from M4 onward).
//!
//! The claim CDCAC's `Unsat` rests on, stated abstractly over uninterpreted
//! points and spec-predicate atoms/cells (so it holds *independently* of how the
//! projection actually computes the covering — exactly why the runtime G-UNSAT
//! gate only has to re-check the hypotheses, never trust the projection):
//!
//!   If a finite covering of cells, each tagged with an atom it falsifies
//!   everywhere on that cell, together covers the whole space, then the
//!   conjunction of the atoms is unsatisfiable.
//!
//! Run with: `verus src/covering.rs` (see `justfile`).

use vstd::prelude::*;

verus! {

/// The conjunction of `atoms` holds at point `p` iff every atom holds at `p`.
pub open spec fn conjunction_holds<P>(atoms: Seq<spec_fn(P) -> bool>, p: P) -> bool {
    forall|k: int| 0 <= k < atoms.len() ==> #[trigger] (atoms[k])(p)
}

/// Hypothesis re-checked by the runtime G-UNSAT gate (cell-certification): the
/// covering has one cell per tag, every tag indexes a real atom, and on each
/// cell the tagged atom is false everywhere.
pub open spec fn each_cell_falsifies_its_atom<P>(
    atoms: Seq<spec_fn(P) -> bool>,
    cells: Seq<spec_fn(P) -> bool>,
    tags: Seq<int>,
) -> bool {
    &&& cells.len() == tags.len()
    &&& forall|i: int| 0 <= i < cells.len() ==> (#[trigger] cell_falsifies(atoms, cells, tags, i))
}

/// Cell `i` falsifies its tagged atom everywhere on it (and the tag is in range).
pub open spec fn cell_falsifies<P>(
    atoms: Seq<spec_fn(P) -> bool>,
    cells: Seq<spec_fn(P) -> bool>,
    tags: Seq<int>,
    i: int,
) -> bool {
    &&& 0 <= tags[i] < atoms.len()
    &&& forall|p: P| (#[trigger] (cells[i])(p)) ==> !(atoms[tags[i]])(p)
}

/// `p` lies in some cell of the covering.
pub open spec fn in_some_cell<P>(cells: Seq<spec_fn(P) -> bool>, p: P) -> bool {
    exists|i: int| 0 <= i < cells.len() && (#[trigger] (cells[i])(p))
}

/// Hypothesis re-checked by the runtime G-UNSAT gate (covering): the cells cover
/// the whole space — every point lies in some cell.
pub open spec fn cells_cover<P>(cells: Seq<spec_fn(P) -> bool>) -> bool {
    forall|p: P| #[trigger] in_some_cell(cells, p)
}

/// **G-UNSAT soundness**: a verified covering ⟹ the conjunction is UNSAT (no
/// point satisfies it). This is what makes a CDCAC `Unsat` sound regardless of
/// projection correctness.
pub proof fn covering_implies_unsat<P>(
    atoms: Seq<spec_fn(P) -> bool>,
    cells: Seq<spec_fn(P) -> bool>,
    tags: Seq<int>,
)
    requires
        each_cell_falsifies_its_atom(atoms, cells, tags),
        cells_cover(cells),
    ensures
        forall|p: P| !conjunction_holds(atoms, p),
{
    assert forall|p: P| !conjunction_holds(atoms, p) by {
        // covering: `p` lies in some cell (instantiate `cells_cover` at `p`)
        assert(in_some_cell(cells, p));
        let i = choose|i: int| 0 <= i < cells.len() && (cells[i])(p);
        assert(0 <= i < cells.len() && (cells[i])(p));
        // that cell falsifies its tagged atom everywhere on it (instantiate at `i`)
        assert(cell_falsifies(atoms, cells, tags, i));
        let k = tags[i];
        // instantiate the cell's "false everywhere" at the point `p`
        assert(!(atoms[k])(p));
        // atom `k` is in range and fails at `p`, so the conjunction fails at `p`
        assert(0 <= k < atoms.len() && !(atoms[k])(p));
    }
}

fn main() {}

}
