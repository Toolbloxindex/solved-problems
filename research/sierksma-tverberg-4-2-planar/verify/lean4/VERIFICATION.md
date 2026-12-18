# Lean 4 Verification Report: `sierksma-tverberg-4-2-planar` (`Tv_4(2) = 36` & All-Dimensional `sqrt(8)` Base)

- **Toolchain:** `leanprover/lean4:v4.37.0-rc1` with Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
- **Compiler Flags:** `-DwarningAsError=true`, `autoImplicit = false`, `relaxedAutoImplicit = false`
- **Build Result:** Clean from-scratch `lake build` (`4,689` jobs, `0` errors, `0` warnings)
- **Hygiene:** `14,121` lines across `13` Lean files; `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` `unsafe`, `0` `Lean.ofReduceBool`.

## Declaration Mapping to Paper

- **Theorem 1 (`Tv_4(2) = 36`, arbitrary 10 points in `R^2`):** `SierksmaTv42.theorem_planar_lower`, `SierksmaTv42.theorem_planar`, `SierksmaTv42.generic_tverbergCount_ge_36`, `SierksmaTv42.dense_isGeneric` (`PlanarMain.lean`, `Defs.lean`).
- **Theorem 2 (`6 T >= 2^{m + ceil(m/2)}`, `liminf Tv_4(d)^{1/d} >= sqrt(8)`):** `SierksmaTv42.theorem_highdim_all`, `SierksmaTv42.theorem_highdim`, `SierksmaTv42.theorem_highdim_Tv`, `SierksmaTv42.theorem_highdim_liminf` (`HighDimMain.lean`).
- **Remark 1.1 (Sharp `6^d` simplex-and-barycenter witness):** `SierksmaTv42.tverbergCount_simplexBarycenter`, `SierksmaTv42.Tv_four_le`, `SierksmaTv42.Tv_four_two_le` (`SharpWitness.lean`).
- **Section 2 & Lemma 2.1 (Angular words, Birch formula, 45-segment cancellation):** `SierksmaTv42.generic_tverbergCount_eq_sum_triPartCount`, `SierksmaTv42.triPartCount_eq_birch`, `SierksmaTv42.lemma_segment_cancellation` (`PlanarWords.lean`, `SegmentCancellation.lean`).
- **Section 3 & Lemma 3.1 (Table 1 seeds, 960-case local certificate, 6 histograms, Eq. (3.3)):** `SierksmaTv42.seedOrbits_consistent`, `SierksmaTv42.potP_nonzero_count`, `SierksmaTv42.potQ_nonzero_count`, `SierksmaTv42.lemma_local_point`, `SierksmaTv42.lemma_local_crossing`, all 6 histograms, `SierksmaTv42.lemma_local_illustration`, `SierksmaTv42.rounding_exclusion` (`LocalCertificate.lean`).
- **Section 4 & Lemma 4.1 (`F_4` lift, parity replacement, invariant form `B_u`):** `SierksmaTv42.card_qualifyingWords_liftConfig`, `SierksmaTv42.lemma_parity_replacement`, `SierksmaTv42.formB_eq_of_isRegular`, `SierksmaTv42.rank_formBMap_le_six_mul_tverbergCount` (`F4Field.lean`, `ParityReplacement.lean`).
- **Section 5 & Lemma 5.1 (Triple subspace, Eq. (5.3), homology dimension, ranks `m = 1..8`):** `SierksmaTv42.exists_regular_simplex_words`, `SierksmaTv42.tp_translate`, `SierksmaTv42.single_triple_gram`, `SierksmaTv42.rank_formBMap_D_inter_kerL`, `SierksmaTv42.lemma_homology_rank_eq`, `SierksmaTv42.lemma_homology_dim`, `SierksmaTv42.L_op_ranks_1_to_8` (`HomologyRank.lean`, `HighDimMain.lean`).
- **Master Bundled Theorem:** `SierksmaTv42.sierksma_tv42_master` (`Main.lean`).

## Axiom Audit

Running `lake env lean SierksmaTv42/Audit.lean` confirms that all `39` audited declarations depend solely on `[propext, Classical.choice, Quot.sound]`.
