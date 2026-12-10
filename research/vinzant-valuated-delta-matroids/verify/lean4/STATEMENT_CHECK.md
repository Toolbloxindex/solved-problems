# Statement Check: `vinzant-valuated-delta-matroids`

## 1. Original Conjectures & Formalization Scope
This Lean 4 library (`VinzantDeltaMatroids.lean`) proves a rank-at-most-one
criterion for valuated delta-matroids and resolves Vinzant's Conjectures 6.14,
6.17, and 7.3 for `AddValuation` into `WithTop ℝ` with involution (`conjTransposeσ`).

- **Theorem 1 & Corollary 2 (`VinzantDeltaMatroids/Theorem1AndCor2.lean`)**:
  - `VinzantDeltaMatroids.theorem1_rank_le_one_valuated_delta_matroid`:
    proves `IsValuatedDeltaMatroid` for `principalMinorVal` under the
    rank-at-most-one condition (`rank_le_one_iff_two_by_two_minors_eq_zero`).
  - `VinzantDeltaMatroids.corollary2_part1_conj_6_14` (Conjecture 6.14):
    proves `IsValuatedDeltaMatroid` for `principalMinorVal` of `B + C` with
    skew `B` and rank-at-most-one Hermitian/symmetric `C` (via `conjTransposeσ`).
  - `VinzantDeltaMatroids.corollary2_part2_conj_6_17` and
    `VinzantDeltaMatroids.corollary2_part2_conj_6_17_artinSchreier` (Conj. 6.17):
    characteristic-2 / Artin-Schreier involution case.
- **Corollary 3 (`VinzantDeltaMatroids/Corollary3.lean`)**:
  - `VinzantDeltaMatroids.corollary3_odd_hermitian_isotropic_FE`,
    `VinzantDeltaMatroids.corollary3_conj_7_3_odd_hermitian_isotropic`, and
    `VinzantDeltaMatroids.corollary3_conj_7_3_any_col_order` (Conjecture 7.3):
    proves `IsValuatedDeltaMatroid` for valuations of `(transversalMatrixEF B S).det`
    from a maximal isotropic subspace `L` for `wittHermitianForm` (`WittCoord`,
    `wittHermitianForm_hermitian`, `wittHermitianForm_nondegenerate`).
- **Supporting modules**: `VinzantDeltaMatroids/Defs.lean`
  (`det_one_sub_proj_add_proj_mul`), `VinzantDeltaMatroids/PivotAndResidue.lean`
  (`lemma4_principalMinor`, `lemma4_defect_congruence`, `lemma4_rank_le_one`,
  `lemma5_entries_integral`, `lemma5_residue_rank_le_one`,
  `lemma5_residue_minor_ne_zero_iff`, `lemma6_residue_exchange`), and
  `VinzantDeltaMatroids/GaussExtension.lean` (`gaussVal`, `gaussVal_embed`,
  `gaussVal_var`, `gaussInvolution_involutive`, `gaussVal_comp_gaussInvolution`).

## 2. Specialist Review Checklist (< 5 min)
1. Check `VinzantDeltaMatroids/Defs.lean` to verify `IsValuatedDeltaMatroid`,
   `principalMinorVal`, and `conjTransposeσ` match standard definitions.
2. Check `VinzantDeltaMatroids/Theorem1AndCor2.lean` and
   `VinzantDeltaMatroids/Corollary3.lean` to verify valuation, involution,
   rank, and isotropy hypotheses (`WittCoord`, `xCoord`, `yCoord`, `zCoord`,
   `wittHermitianForm`, `transversalMatrixEF`) match Conjectures 6.14, 6.17, 7.3.

## 3. Axioms & Non-Vacuity
- **Axioms**: Every audited declaration depends exclusively on
  `[propext, Classical.choice, Quot.sound]` (no sorry or custom axioms).
- **Non-vacuity witnesses** (using `trivialAddVal ℚ` and `RingEquiv.refl ℚ`):
  - Theorem 1: `A = !![1, 1; -1, 0]` (`n = 2` over `ℚ`).
  - Conjecture 6.14: `B = !![0, 1; -1, 0]` and `C = !![1, 0; 0, 0]` over `ℚ`.
  - Conjecture 7.3: `n = 1`, `L = Submodule.span ℚ {e0}` in `WittCoord 1 → ℚ`
    with `e0 = Pi.single (xCoord (0 : Fin 1)) 1` and `α = 1`.
  - Conjecture 6.17: concrete `F4` model (`𝔽_4 = 𝔽_2[ω] / (ω^2 + ω + 1)`) in
    characteristic 2 with nontrivial involution `σ(ω) = ω + 1`.

## 4. Local Verification
```sh
lake build VinzantDeltaMatroids
```
