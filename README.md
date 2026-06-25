# oxiz-nl2-verification

Upstream-**Verus** soundness proofs for [`oxiz-nl2`](../oxiz-nl2), the clean-room
nonlinear-arithmetic solver.

From **M4 onward**, every milestone follows **[선검증 → 구현 → 후검증]**: the
load-bearing soundness invariants are stated and discharged in Verus here
*before* the corresponding algorithm is implemented in `oxiz-nl2`, and
re-verified *after*. This is the same discipline used for the OxiZ SAT-core
redesign, and it sits *alongside* the z3-differential (formal proof of the
invariant + empirical cross-check of the implementation).

> The multi-paradigm **Unified Verification Gate** (ASP ⊕ SMT ⊕ CP on one trail)
> has its own 선검증 in [`../unified-gate-verification`](../unified-gate-verification):
> its scope is the whole substrate, not oxiz-nl2's nonlinear leaf, so the
> model-side ASP keystone and the §7/§10 obligations live there. This repo stays
> focused on oxiz-nl2's nonlinear-arithmetic gates.

## Proven

| module | invariant | status |
|---|---|---|
| `src/covering.rs` | **G-UNSAT covering soundness** — a verified covering of cells, each falsifying a tagged atom, that together cover the whole space ⟹ the conjunction is UNSAT. The claim CDCAC's `Unsat` rests on, *independent of projection correctness* (so the runtime G-UNSAT gate only re-checks the hypotheses). | ✅ `2 verified, 0 errors` |
| `src/gates.rs` | **G-SAT model soundness** — a checked model (every atom holds at the witness) ⟹ satisfiable; plus the `no-model ⟹ unsat` bridge. The two gates partition the verdict space soundly. | ✅ `3 verified, 0 errors` |
| `src/cdcac.rs` | **M4 후검증 — CDCAC cell-sampling soundness** — under McCallum **cell-invariance** (the conjunction is constant on each cell, made an explicit hypothesis since it is the runtime/differential-guarded delineability assumption), every cell representative being infeasible ⟹ UNSAT. Pins the exact formal trust boundary of the implemented CDCAC tier. | ✅ `3 verified, 0 errors` |
| `src/cdcac_covering.rs` | **선검증 — CDCAC recursive (cylindrical) covering soundness** — the per-dimension step of the model-driven Conflict-Driven Cylindrical Algebraic Covering engine (Ábrahám–Davenport–England–Kremer 2020, Alg. 2 `get_unsat_cover`): if the unsat intervals cover the `xᵢ` axis and each is certified infeasible (leaf: falsifies a constraint; recursive: the cylinder over it is UNSAT), then the partial sample cannot be extended. Chains down the dimensions to global UNSAT; only the cover + per-interval-infeasibility hypotheses are runtime-checked, never the McCallum generalisation. | ✅ `3 verified, 0 errors` |
| `src/nia.rs` | **M5 선검증 — bounded integer search** — under search-bound completeness (every integer solution lies in the Cauchy-bounded range — the analytic hypothesis), no in-range integer satisfying ⟹ integer-UNSAT; plus real-relaxation soundness (no real solution ⟹ no integer solution). | ✅ `3 verified, 0 errors` |
| `src/cp_propagator.rs` | **선검증 — CP propagator on the shared `TheoryHooks` bus** (the constraint-programming keystone for porting the `fdlcg` prototype up to adsmt's §4.2 trail, `external/oxiz/oxiz-sat/src/solver/theory_hooks.rs`): a CP propagator keeps a **domain box** that over-approximates the feasible set, and the whole `FALSE_UNSAT = 0`/no-false-propagation obligation reduces to that one invariant. Proves the three facts the bus adapter rests on — `empty_box_is_sound_conflict` (an empty box is a sound `Conflict`), `tightening_preserves_over_approx` (a sound tightening keeps the invariant, so the whole `propagate()` fixpoint is sound), and `box_forced_lit_is_valid_propagation` (a box-forced literal yields a theory-valid `Propagate` reason). The interval over-approximation property is the explicit hypothesis, runtime-guarded by the G-UNSAT reverify — a buggy tightening downgrades to `Unknown`, never a false verdict. | ✅ `4 verified, 0 errors` |

```sh
just verify          # all modules
just one covering    # a single module
```

Verus 0.2026.06.07 (`/usr/bin/verus`).

## Why abstract points / spec-predicate atoms?

The covering lemma is stated over *uninterpreted* points and atoms-as-predicates.
That is deliberate: it proves the **bookkeeping** ("certified-unsat cells
covering the space ⟹ unsat") with **no dependency on how the McCallum/CDCAC
projection computes the cells**. The projection's delineability is *not* proven
here — it is runtime-guarded by the G-UNSAT re-check (sample each cell, confirm
the union). So a projection bug can only ever downgrade to `Unknown`, never to a
false `Unsat`.
