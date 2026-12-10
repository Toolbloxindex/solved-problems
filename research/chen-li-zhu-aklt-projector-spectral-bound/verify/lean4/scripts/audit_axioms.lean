import AKLT

/-!
# Independent Audit Script: Exact Rational Spectrum of Adjacent Maximal-Spin AKLT Projectors

Verifies exact theorem signatures, concrete spin-triple non-vacuity controls, and Lean 4
kernel axiom dependencies across every major exported theorem in all 9 library modules.
Every checked declaration must depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace AKLT.Audit

-- ============================================================================
-- 1. Headline Theorems & Concrete Non-Vacuity Controls
-- ============================================================================

#print axioms AKLT.maxSpinProj_eq_dickeProj
#print axioms AKLT.maxSpinProj_isSymmetric
#print axioms AKLT.maxSpinProj_idempotent
#print axioms AKLT.maxSpinProj_range_eq_casimir_eigenspace
#print axioms AKLT.theorem1_part_i_spectrum
#print axioms AKLT.theorem1_part_ii_strict_mono_and_s2
#print axioms AKLT.chen_li_zhu_conjecture_1
#print axioms AKLT.combinatorial_trace_identity
#print axioms AKLT.halmos_two_bond_aklt_gap
#print axioms AKLT.finrank_eigenspace_one_twoBondHamiltonian

#print axioms AKLT.control_1_1_1
#print axioms AKLT.control_1_2_1
#print axioms AKLT.control_1_2_2
#print axioms AKLT.control_2_2_2
#print axioms AKLT.control_4_4_4
#print axioms AKLT.control_octant_and_off_diagonal

-- ============================================================================
-- 2. Core Supporting Theorems Across All Library Modules
-- ============================================================================

-- Combinatorics
#print axioms AKLT.dual_chu_vandermonde
#print axioms AKLT.dual_chu_vandermonde_antidiagonal
#print axioms AKLT.signed_chu_vandermonde
#print axioms AKLT.signed_triple_chu_vandermonde
#print axioms AKLT.norm_sum_eq
#print axioms AKLT.partial_trace_sum_fin
#print axioms AKLT.sum_sector_dims
#print axioms AKLT.sum_shared_dims
#print axioms AKLT.lambda_eq_prod
#print axioms AKLT.lambda_strictAnti
#print axioms AKLT.conjecture1_rational_bound
#print axioms AKLT.graph_degree_bound

-- SpinSpace & TwoSpin
#print axioms AKLT.spinCasimir_eq_scalar
#print axioms AKLT.norm_sq_hwVec
#print axioms AKLT.cgVec_zero_eq_dickeEmbed

-- ThreeSpin & RecouplingOverlap
#print axioms AKLT.P12_isSymmetric
#print axioms AKLT.P23_isSymmetric
#print axioms AKLT.P12_idempotent
#print axioms AKLT.P23_idempotent
#print axioms AKLT.trace_P12_mul_P23
#print axioms AKLT.inner_embed12_embed23_hwVec
#print axioms AKLT.inner_u12_u23
#print axioms AKLT.P12_P23_P12_apply_u12
#print axioms AKLT.u12_zero_eq_u23_zero

-- ============================================================================
-- 3. Explicit Headline Signature Checks
-- ============================================================================

/-- Exact signature check: Eq. (1) Casimir projector equals orthogonal Dicke projector. -/
example (a b : ℕ) :
    maxSpinProj a b =
      (dickeEmbed a b).toLinearMap ∘ₗ LinearMap.adjoint (dickeEmbed a b).toLinearMap :=
  maxSpinProj_eq_dickeProj a b

/-- Exact signature check: range of Eq. (1) projector equals maximal-spin Casimir eigenspace. -/
example (a b : ℕ) :
    LinearMap.range (maxSpinProj a b) =
      (twoSpinCasimir a b).eigenspace (((a + b : ℂ) / 2) * (((a + b : ℂ) / 2) + 1)) :=
  maxSpinProj_range_eq_casimir_eigenspace a b

/-- Exact signature check: Theorem 1(i) full spectrum, multiplicities, rank, kernel, and trace. -/
example (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let T := P12 a b c * P23 a b c * P12 a b c
    let m := min a c
    (∀ k ≤ m,
      lambda k a b c =
        ∏ j ∈ Finset.range k,
          (((a - j : ℕ) * (c - j : ℕ) : ℚ) / (((a + b - j : ℕ) * (b + c - j : ℕ)) : ℚ)) ∧
      0 < lambda k a b c ∧ lambda k a b c ≤ 1 ∧
      Module.finrank ℂ (T.eigenspace ((lambda k a b c : ℝ) : ℂ)) = a + b + c - 2 * k + 1) ∧
    (∀ μ : ℂ, μ ≠ 0 → T.HasEigenvalue μ → ∃ k ≤ m, μ = ((lambda k a b c : ℝ) : ℂ)) ∧
    Module.finrank ℂ (LinearMap.range T) =
      min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) ∧
    Module.finrank ℂ (T.eigenspace 0) =
      (a + 1) * (b + 1) * (c + 1) - min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) ∧
    LinearMap.trace ℂ (ThreeSpinSpace a b c) (P12 a b c * P23 a b c) =
      ∑ k ∈ Finset.range (m + 1),
        ((a + b + c - 2 * k + 1 : ℂ) * ((lambda k a b c : ℝ) : ℂ)) ∧
    LinearMap.trace ℂ (ThreeSpinSpace a b c) (P12 a b c * P23 a b c) =
      (((a + b + 1) * (b + c + 1) : ℕ) : ℂ) / ((b + 1 : ℕ) : ℂ) :=
  theorem1_part_i_spectrum a b c ha hb hc

/-- Exact signature check: Theorem 1(ii) strict monotonicity and `s^2(P12 P23)`. -/
example (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let T := P12 a b c * P23 a b c * P12 a b c
    let m := min a c
    lambda 0 a b c = 1 ∧
    (∀ k < m, lambda (k + 1) a b c < lambda k a b c) ∧
    0 < lambda m a b c ∧
    lambda 1 a b c = ((a * c : ℕ) : ℚ) / (((a + b) * (b + c) : ℕ) : ℚ) ∧
    IsGreatest (realEigenvalues T ∩ Set.Iio 1) (lambda 1 a b c : ℝ) :=
  theorem1_part_ii_strict_mono_and_s2 a b c ha hb hc

/-- Exact signature check: Chen-Li-Zhu Conjecture 1 and full-octant threshold. -/
example (S₁ S₂ S₃ : ℚ) (h1 : IsHalfIntPos S₁) (h2 : IsHalfIntPos S₂) (h3 : IsHalfIntPos S₃) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      S₁ = (a : ℚ) / 2 ∧ S₂ = (b : ℚ) / 2 ∧ S₃ = (c : ℚ) / 2 ∧
      let s2 : ℚ := S₁ * S₃ / ((S₁ + S₂) * (S₂ + S₃))
      IsGreatest
        (realEigenvalues (P12 a b c * P23 a b c * P12 a b c) ∩ Set.Iio 1)
        (s2 : ℝ) ∧
      (s2 ≤ 1 / 4 ↔ 3 * S₁ * S₃ ≤ S₂ * (S₁ + S₂ + S₃)) ∧
      (s2 ≤ 1 / 4 ↔ (3 * S₁ - S₂) * (3 * S₃ - S₂) ≤ 4 * S₂ ^ 2) ∧
      (s2 = 1 / 4 ↔ (3 * S₁ - S₂) * (3 * S₃ - S₂) = 4 * S₂ ^ 2) ∧
      (S₁ ≤ S₂ → S₃ ≤ S₂ → s2 ≤ 1 / 4 ∧ (s2 = 1 / 4 ↔ S₁ = S₂ ∧ S₂ = S₃)) :=
  chen_li_zhu_conjecture_1 S₁ S₂ S₃ h1 h2 h3

/-- Exact signature check: Halmos two-bond AKLT spectral gap and full spectrum. -/
example (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let H := twoBondHamiltonian a b c
    let m := min a c
    let gap : ℝ := 1 - Real.sqrt (lambda 1 a b c : ℝ)
    Module.finrank ℂ (LinearMap.ker H) = a * c * (b - 1) ∧
    (H.HasEigenvalue 0 ↔ 2 ≤ b) ∧
    Module.finrank ℂ (H.eigenspace 2) = a + b + c + 1 ∧
    (∀ k ∈ Finset.Icc 1 m,
      Module.finrank ℂ (H.eigenspace ((1 + Real.sqrt (lambda k a b c : ℝ) : ℝ) : ℂ)) =
        a + b + c - 2 * k + 1 ∧
      Module.finrank ℂ (H.eigenspace ((1 - Real.sqrt (lambda k a b c : ℝ) : ℝ) : ℂ)) =
        a + b + c - 2 * k + 1) ∧
    IsLeast (realEigenvalues H ∩ Set.Ioi 0) gap ∧
    (2 ≤ b → IsLeast {μ : ℝ | μ ∈ realEigenvalues H ∧ 0 < μ} gap ∧ (0 : ℝ) ∈ realEigenvalues H) :=
  halmos_two_bond_aklt_gap a b c ha hb hc

-- ============================================================================
-- 4. Concrete Non-Vacuity Control Checks
-- ============================================================================

example :
    let T := P12 1 1 1 * P23 1 1 1 * P12 1 1 1
    let H := twoBondHamiltonian 1 1 1
    lambda 0 1 1 1 = 1 ∧ lambda 1 1 1 1 = 1 / 4 ∧
    Module.finrank ℂ (T.eigenspace 1) = 4 ∧
    Module.finrank ℂ (T.eigenspace (1 / 4 : ℂ)) = 2 ∧
    Module.finrank ℂ (LinearMap.range T) = 6 ∧
    Module.finrank ℂ (T.eigenspace 0) = 2 ∧
    LinearMap.trace ℂ (ThreeSpinSpace 1 1 1) (P12 1 1 1 * P23 1 1 1) = (9 : ℂ) / 2 ∧
    IsGreatest (realEigenvalues T ∩ Set.Iio 1) (1 / 4 : ℝ) ∧
    Module.finrank ℂ (LinearMap.ker H) = 0 ∧
    ¬ H.HasEigenvalue 0 :=
  control_1_1_1

example :
    let T := P12 1 2 1 * P23 1 2 1 * P12 1 2 1
    let H := twoBondHamiltonian 1 2 1
    lambda 0 1 2 1 = 1 ∧ lambda 1 1 2 1 = 1 / 9 ∧
    Module.finrank ℂ (T.eigenspace 1) = 5 ∧
    Module.finrank ℂ (T.eigenspace (1 / 9 : ℂ)) = 3 ∧
    Module.finrank ℂ (LinearMap.range T) = 8 ∧
    Module.finrank ℂ (T.eigenspace 0) = 4 ∧
    LinearMap.trace ℂ (ThreeSpinSpace 1 2 1) (P12 1 2 1 * P23 1 2 1) = (16 : ℂ) / 3 ∧
    IsGreatest (realEigenvalues T ∩ Set.Iio 1) (1 / 9 : ℝ) ∧
    Module.finrank ℂ (LinearMap.ker H) = 1 ∧
    H.HasEigenvalue 0 ∧
    IsLeast (realEigenvalues H ∩ Set.Ioi 0) (2 / 3 : ℝ) :=
  control_1_2_1

example :
    let T := P12 1 2 2 * P23 1 2 2 * P12 1 2 2
    let H := twoBondHamiltonian 1 2 2
    lambda 0 1 2 2 = 1 ∧ lambda 1 1 2 2 = 1 / 6 ∧ lambda 1 1 2 2 < 1 / 4 ∧
    Module.finrank ℂ (T.eigenspace 1) = 6 ∧
    Module.finrank ℂ (T.eigenspace (1 / 6 : ℂ)) = 4 ∧
    Module.finrank ℂ (LinearMap.range T) = 10 ∧
    Module.finrank ℂ (T.eigenspace 0) = 8 ∧
    LinearMap.trace ℂ (ThreeSpinSpace 1 2 2) (P12 1 2 2 * P23 1 2 2) = (20 : ℂ) / 3 ∧
    IsGreatest (realEigenvalues T ∩ Set.Iio 1) (1 / 6 : ℝ) ∧
    Module.finrank ℂ (LinearMap.ker H) = 2 ∧
    Module.finrank ℂ (H.eigenspace 1) = 2 ∧
    IsLeast (realEigenvalues H ∩ Set.Ioi 0) (1 - Real.sqrt (1 / 6 : ℝ)) :=
  control_1_2_2

example :
    let T := P12 2 2 2 * P23 2 2 2 * P12 2 2 2
    let H := twoBondHamiltonian 2 2 2
    lambda 0 2 2 2 = 1 ∧ lambda 1 2 2 2 = 1 / 4 ∧ lambda 2 2 2 2 = 1 / 36 ∧
    Module.finrank ℂ (T.eigenspace 1) = 7 ∧
    Module.finrank ℂ (T.eigenspace (1 / 4 : ℂ)) = 5 ∧
    Module.finrank ℂ (T.eigenspace (1 / 36 : ℂ)) = 3 ∧
    Module.finrank ℂ (LinearMap.range T) = 15 ∧
    Module.finrank ℂ (T.eigenspace 0) = 12 ∧
    LinearMap.trace ℂ (ThreeSpinSpace 2 2 2) (P12 2 2 2 * P23 2 2 2) = (25 : ℂ) / 3 ∧
    IsGreatest (realEigenvalues T ∩ Set.Iio 1) (1 / 4 : ℝ) ∧
    Module.finrank ℂ (LinearMap.ker H) = 4 ∧
    IsLeast (realEigenvalues H ∩ Set.Ioi 0) (1 / 2 : ℝ) :=
  control_2_2_2

example :
    let T := P12 4 4 4 * P23 4 4 4 * P12 4 4 4
    let H := twoBondHamiltonian 4 4 4
    lambda 0 4 4 4 = 1 ∧ lambda 1 4 4 4 = 1 / 4 ∧
    lambda 2 4 4 4 = 9 / 196 ∧ lambda 3 4 4 4 = 1 / 196 ∧ lambda 4 4 4 4 = 1 / 4900 ∧
    Module.finrank ℂ (T.eigenspace 1) = 13 ∧
    Module.finrank ℂ (T.eigenspace (1 / 4 : ℂ)) = 11 ∧
    Module.finrank ℂ (T.eigenspace (9 / 196 : ℂ)) = 9 ∧
    Module.finrank ℂ (T.eigenspace (1 / 196 : ℂ)) = 7 ∧
    Module.finrank ℂ (T.eigenspace (1 / 4900 : ℂ)) = 5 ∧
    Module.finrank ℂ (LinearMap.range T) = 45 ∧
    Module.finrank ℂ (T.eigenspace 0) = 80 ∧
    LinearMap.trace ℂ (ThreeSpinSpace 4 4 4) (P12 4 4 4 * P23 4 4 4) = (81 : ℂ) / 5 ∧
    Module.finrank ℂ (LinearMap.ker H) = 48 ∧
    IsLeast (realEigenvalues H ∩ Set.Ioi 0) (1 / 2 : ℝ) :=
  control_4_4_4

example :
    lambda 1 1 2 6 = 1 / 4 ∧
    IsGreatest (realEigenvalues (P12 1 2 6 * P23 1 2 6 * P12 1 2 6) ∩ Set.Iio 1) (1 / 4 : ℝ) ∧
    lambda 1 2 3 5 = 1 / 4 ∧
    IsGreatest (realEigenvalues (P12 2 3 5 * P23 2 3 5 * P12 2 3 5) ∩ Set.Iio 1) (1 / 4 : ℝ) ∧
    lambda 1 1 2 5 = 5 / 21 ∧ lambda 1 1 2 5 < 1 / 4 ∧
    lambda 1 2 1 2 = 4 / 9 ∧ (1 / 4 : ℚ) < lambda 1 2 1 2 ∧
    lambda 1 3 2 3 = 9 / 25 ∧
    Module.finrank ℂ (LinearMap.ker (twoBondHamiltonian 3 2 3)) = 9 ∧
    IsLeast (realEigenvalues (twoBondHamiltonian 3 2 3) ∩ Set.Ioi 0) (2 / 5 : ℝ) :=
  control_octant_and_off_diagonal

end AKLT.Audit
