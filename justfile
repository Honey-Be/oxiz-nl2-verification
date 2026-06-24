# oxiz-nl2-verification — run the Verus proofs.
#
# The [선검증 → 구현 → 후검증] companion to ~/oxiz-nl2: each M4+ milestone's
# soundness invariants are discharged here in Verus BEFORE (선검증) and AFTER
# (후검증) the corresponding implementation lands in oxiz-nl2.

# verify every proof module
verify:
    verus src/covering.rs
    verus src/gates.rs
    verus src/cdcac.rs
    verus src/cdcac_covering.rs
    verus src/answer_set_gate.rs
    verus src/nia.rs
    verus src/cp_propagator.rs

# verify one module: `just one covering`
one MOD:
    verus src/{{MOD}}.rs
