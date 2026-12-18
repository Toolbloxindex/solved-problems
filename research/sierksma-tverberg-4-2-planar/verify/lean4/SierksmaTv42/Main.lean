module

public import SierksmaTv42.Defs
public import SierksmaTv42.LocalCertificate
public import SierksmaTv42.SharpWitness
public import SierksmaTv42.PlanarWords
public import SierksmaTv42.SegmentCancellation
public import SierksmaTv42.PlanarMain
public import SierksmaTv42.F4Field
public import SierksmaTv42.HomologyRank
public import SierksmaTv42.ParityReplacement
public import SierksmaTv42.HighDimMain

/-!
# End-to-End Formalization of `Tv_4(2) = 36` and All-Dimensional Bounds for `r = 4`

This summary module packages all main theorems, lemmas, remarks, and exact finite
certificates from the paper:

- **Theorem 1 (`thm:planar`)**: `theorem_planar_lower` and `theorem_planar` (`Tv 4 2 = 36`).
- **Theorem 2 (`thm:highdim`)**: `theorem_highdim`, `theorem_highdim_Tv`, and
  `theorem_highdim_liminf` (`liminf Tv_4(d)^(1/d) ≥ √8`).
- **Remark 1.3 (`rem:sharp`)**: `tverbergCount_simplexBarycenter` (`6^d`),
  `Tv_four_le`, and `Tv_four_two_le`.
- **Section 2 & Lemma 2.1 (`lem:cancel`)**: `generic_tverbergCount_eq_sum_triPartCount`,
  `triPartCount_eq_birch`, and `lemma_segment_cancellation`.
- **Section 3 & Lemma 3.1 (`lem:local`)**: `seedOrbits_consistent`, `potP_nonzero_count`,
  `potQ_nonzero_count`, `lemma_local_point`, `lemma_local_crossing`, all 6 histograms,
  `lemma_local_illustration`, and `rounding_exclusion` (Eq. 3.3).
- **Section 4 & Lemma 4.1 (`lem:replace`)**: `card_qualifyingWords_liftConfig`,
  `lemma_parity_replacement`, `formB_eq_of_isRegular`, and
  `rank_formBMap_le_six_mul_tverbergCount`.
- **Section 5 & Lemma 5.1 (`lem:homology`)**: `exists_regular_simplex_words`,
  `tp_translate`, `single_triple_gram`, `rank_formBMap_D_inter_kerL`,
  `lemma_homology_rank_eq`, `lemma_homology_dim`, and `L_op_ranks_1_to_8`.
-/

@[expose] public section

namespace SierksmaTv42

/-- Combined master theorem packaging Theorem 1, Theorem 2, Remark 1.3, and Lemma 5.1. -/
theorem sierksma_tv42_master :
    (∀ a : Fin 10 → (Fin 2 → ℝ), 36 ≤ tverbergCount 4 a) ∧
    (Tv 4 2 = 36) ∧
    (∀ d : ℕ, tverbergCount 4 (simplexBarycenterConfig d) = 6 ^ d) ∧
    (∀ d : ℕ, Tv 4 d ≤ 6 ^ d) ∧
    (∀ d : ℕ, ∀ a : Fin (3 * (d + 1) + 1) → (Fin d → ℝ),
      2 ^ ((d + 1) + ((d + 1) + 1) / 2) ≤ 6 * tverbergCount 4 a) ∧
    (∀ d : ℕ, 2 ^ ((d + 1) + ((d + 1) + 1) / 2) ≤ 6 * Tv 4 d) ∧
    (Real.sqrt 8 ≤ Filter.liminf (fun d : ℕ => (Tv 4 d : ℝ) ^ (1 / (d : ℝ))) Filter.atTop) ∧
    (∀ m : ℕ, Module.finrank F4 (MLPoly m) - 2 * Module.finrank F4 (LinearMap.range (L_op m)) =
      2 ^ ((m + 1) / 2)) :=
  ⟨theorem_planar_lower,
   theorem_planar,
   tverbergCount_simplexBarycenter,
   Tv_four_le,
   theorem_highdim_all,
   theorem_highdim_Tv,
   theorem_highdim_liminf,
   lemma_homology_dim⟩

end SierksmaTv42
