# Statement Check: `kanakubo-crystal-monomial-polyhedral`

## 1. Original Conjecture Reference
- Target: Kanakubo Conjecture 4.1 on crystal monomial and polyhedral realizations (coincidence of the Kashiwara embedding image / polyhedral realization with the monomial realization cone for symmetrizable generalized Cartan matrices and adapted index sequences).
- Formalized across 8 Lean 4 files: `Kanakubo/Cartan.lean`, `Kanakubo/Adapted.lean`, `Kanakubo/MeshQuiver.lean`, `Kanakubo/SymmetricOrbit.lean`, `Kanakubo/Folding.lean`, `Kanakubo/PolyhedralCone.lean`, `Kanakubo/MonomialCrystal.lean`, and `Kanakubo.lean`.

## 2. Headline Theorems (Verbatim Identifiers)
- Main conjecture and realization theorems:
  - `Kanakubo.kanakubo_conjecture_4_1`
  - `Kanakubo.kanakubo_conjecture_4_1_embedding`
  - `Kanakubo.imKashiwara_eq_sigmaPrime`
  - `Kanakubo.range_kashiwara_embedding_eq`
- Cartan matrices and adapted sequences:
  - `Kanakubo.GCM.hasNatSymmetrizer_of_field`
  - `Kanakubo.betaSingle_eq_betaDouble`, `Kanakubo.betaDouble_sum_eq_zero_iff`
  - `Kanakubo.nzOp_eq_iterate_unitAction`
  - `Kanakubo.kanakubo_lemma_3_2_1`, `Kanakubo.kanakubo_lemma_3_2_2`, `Kanakubo.kanakubo_lemma_3_2_3`
- Symmetric mesh-quiver orbit and folding reduction:
  - `Kanakubo.lemma3_orbit_eq`, `Kanakubo.R_P_comp_L_P_succ`, `Kanakubo.ker_R_P_zero`, `Kanakubo.ker_R_P_succ`
  - `Kanakubo.range_R_P_ne`, `Kanakubo.finrank_coker_R_P`, `Kanakubo.symmetric_proposition4`, `Kanakubo.symmetric_orbit_summary`
  - `Kanakubo.foldForm_beta`, `Kanakubo.symmetrizable_criterion_21_nat`, `Kanakubo.kanakubo_criterion_21`
- Crystal operators and linear forms:
  - `Kanakubo.evalForm_betaSingle`, `Kanakubo.fTildeZ_eTildeZ`

## 3. Exact Formalization Scope & Hypotheses to Inspect
- Generalized Cartan matrix (`GCM`): fields `entry`, `diag`, `off_diag_nonpos`, and `zero_symm`; symmetrizability hypothesis `IsSymmetrizableOver ℚ` (positive rational symmetrizer).
- Index sequence (`IsValidSeq`, `IsAdapted`): `adj_ne` (adjacent entries distinct), `inf_many` (every index occurs infinitely often), and `alt` (strict alternation between indices with negative Cartan entry), bundled with `valid`.
- Conclusion shape: `Kanakubo.kanakubo_conjecture_4_1` yields set equality between `{a | ImKashiwara ... a}` and `MonomialCone ...` in its `.1` component (see exact witness types below). Specialists should inspect `ImKashiwara`, `MonomialCone`, and the crystal operators in `Kanakubo/PolyhedralCone.lean` and `Kanakubo/MonomialCrystal.lean` to confirm standard conventions.

## 4. Axioms Used
- All 24 headline declarations in `Kanakubo` and all 3 witness theorems in `AuditWitnesses` are checked with `#print axioms`.
- Axiom footprint is strictly standard Lean 4 / Mathlib: `[propext, Classical.choice, Quot.sound]` (no sorry, no custom axioms).

## 5. Non-Vacuity Check
- `AuditWitnesses` instantiates `kanakubo_conjecture_4_1` on `rank2GCM` (`rank2GCM_symm`) with `altSeq` (`altSeq_valid`, `altSeq_adapted`) across all three non-symmetric Kac-Moody regimes:
  - Finite `B₂` (`[[2, -2], [-1, 2]]`):
    `AuditWitnesses.witness_finite_B2 :`
    `{a | ImKashiwara (rank2GCM 2 1 (by decide) (by decide)) altSeq altSeq_valid a} = MonomialCone (rank2GCM 2 1 (by decide) (by decide)) altSeq altSeq_valid`
  - Twisted affine `A₂⁽²⁾` (`[[2, -4], [-1, 2]]`):
    `AuditWitnesses.witness_twisted_affine_A2_2 :`
    `{a | ImKashiwara (rank2GCM 4 1 (by decide) (by decide)) altSeq altSeq_valid a} = MonomialCone (rank2GCM 4 1 (by decide) (by decide)) altSeq altSeq_valid`
  - Hyperbolic / indefinite (`[[2, -3], [-2, 2]]`):
    `AuditWitnesses.witness_indefinite_hyperbolic :`
    `{a | ImKashiwara (rank2GCM 3 2 (by decide) (by decide)) altSeq altSeq_valid a} = MonomialCone (rank2GCM 3 2 (by decide) (by decide)) altSeq altSeq_valid`

## 6. One-Command Local Verification
Run from the repository root to build the library and verify axioms on the headline theorems:
```bash
lake build Kanakubo && printf 'import Kanakubo\n#print axioms Kanakubo.kanakubo_conjecture_4_1\n#print axioms Kanakubo.kanakubo_conjecture_4_1_embedding\n' | lake env lean --stdin
```
Expected output: clean build and only `[propext, Classical.choice, Quot.sound]` for both theorems.
