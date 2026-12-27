module

public import AKLT

/-!
# Exact Rational Spectrum of Adjacent Maximal-Spin AKLT Projectors and Chen-Li-Zhu Conjecture 1

Complete proofs of the five exported results from Zenodo DOI 10.5281/zenodo.25056978,
delegating to the `AKLT` library.
-/

@[expose] public section

open AKLT

/-- Theorem 1(i): Exact full rational spectrum, multiplicities, rank, kernel multiplicity,
and trace of `P_{12} P_{23} P_{12}`. -/
theorem aklt_theorem1_spectrum (a b c : ℕ) (_ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) :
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
  theorem1_part_i_spectrum a b c _ha hb _hc

/-- Theorem 1(ii): Strict monotonicity of `lambda_k` and exact closed form for `s^2(P_{12} P_{23})`. -/
theorem aklt_theorem1_strict_mono_and_s2 (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let T := P12 a b c * P23 a b c * P12 a b c
    let m := min a c
    lambda 0 a b c = 1 ∧
    (∀ k < m, lambda (k + 1) a b c < lambda k a b c) ∧
    0 < lambda m a b c ∧
    lambda 1 a b c = ((a * c : ℕ) : ℚ) / (((a + b) * (b + c) : ℕ) : ℚ) ∧
    IsGreatest (realEigenvalues T ∩ Set.Iio 1) (lambda 1 a b c : ℝ) :=
  theorem1_part_ii_strict_mono_and_s2 a b c ha hb hc

/-- Theorem 1(iii) and Chen-Li-Zhu Conjecture 1 in half-integer spins `S₁, S₂, S₃`, including
the full-octant threshold characterization `(3 S₁ - S₂)(3 S₃ - S₂) ≤ 4 S₂^2`. -/
theorem aklt_chen_li_zhu_conjecture_1
    (S₁ S₂ S₃ : ℚ) (h1 : IsHalfIntPos S₁) (h2 : IsHalfIntPos S₂) (h3 : IsHalfIntPos S₃) :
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

/-- Halmos two-bond AKLT spectral gap and exact full spectrum of `H_{123} = P_{12} + P_{23}`. -/
theorem aklt_halmos_two_bond_gap (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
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

/-- Combinatorial trace identity equating the spectral and reduced-trace evaluations of
`Tr(P_{12} P_{23})`. -/
theorem aklt_combinatorial_trace_identity (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∑ k ∈ Finset.range (min a c + 1),
      (((a + b + c - 2 * k + 1 : ℕ) : ℚ) * lambda k a b c) =
    (((a + b + 1) * (b + c + 1) : ℕ) : ℚ) / ((b + 1 : ℕ) : ℚ) :=
  combinatorial_trace_identity a b c ha hb hc

#print axioms aklt_theorem1_spectrum
#print axioms aklt_theorem1_strict_mono_and_s2
#print axioms aklt_chen_li_zhu_conjecture_1
#print axioms aklt_halmos_two_bond_gap
#print axioms aklt_combinatorial_trace_identity
