# Statement Check: Chen, Li, and Zhu (Phys. Rev. A 107, 022616, 2023) Conjecture 1

Target: Theorem 1 and Conjecture 1 of Chen, Li, and Zhu (*Phys. Rev. A* 107, 022616, 2023, Eq. (80); `arXiv:2206.15307v1`, Sec. V.B, p. 10), plus the two-bond AKLT Hamiltonian gap.

## Verbatim Lean 4 Declarations (`AKLT`, standard axioms only)

```lean
abbrev SpinSpace (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))
abbrev TwoSpinSpace (m n : ℕ) := EuclideanSpace ℂ (Fin (m + 1) × Fin (n + 1))
abbrev ThreeSpinSpace (a b c : ℕ) := EuclideanSpace ℂ (Fin (a + 1) × Fin (b + 1) × Fin (c + 1))

noncomputable def maxSpinProj (a b : ℕ) : Module.End ℂ (TwoSpinSpace a b) :=
  let Se : ℂ := ((a + b : ℕ) : ℂ) / 2
  ((List.range' 1 (min a b)).map fun (k : ℕ) => let l : ℂ := Se - (k : ℂ)
    ((Se * (Se + 1) - l * (l + 1))⁻¹ •
      (twoSpinCasimir a b - (l * (l + 1)) • (1 : Module.End ℂ (TwoSpinSpace a b))))).prod

noncomputable def P12 (a b c : ℕ) : Module.End ℂ (ThreeSpinSpace a b c) := lift12 a b c (maxSpinProj a b)
noncomputable def P23 (a b c : ℕ) : Module.End ℂ (ThreeSpinSpace a b c) := lift23 a b c (maxSpinProj b c)
def lambda (k a b c : ℕ) : ℚ := ((a.choose k * c.choose k : ℕ) : ℚ) / (((a + b).choose k * (b + c).choose k : ℕ) : ℚ)

theorem theorem1_part_i_spectrum (a b c : ℕ) (_ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) :
    let T := P12 a b c * P23 a b c * P12 a b c; let m := min a c
    (∀ k ≤ m, lambda k a b c = ∏ j ∈ Finset.range k,
        (((a - j : ℕ) * (c - j : ℕ) : ℚ) / (((a + b - j : ℕ) * (b + c - j : ℕ)) : ℚ)) ∧
      0 < lambda k a b c ∧ lambda k a b c ≤ 1 ∧
      Module.finrank ℂ (T.eigenspace ((lambda k a b c : ℝ) : ℂ)) = a + b + c - 2 * k + 1) ∧
    (∀ μ : ℂ, μ ≠ 0 → T.HasEigenvalue μ → ∃ k ≤ m, μ = ((lambda k a b c : ℝ) : ℂ)) ∧
    Module.finrank ℂ (LinearMap.range T) = min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) ∧
    Module.finrank ℂ (T.eigenspace 0) = (a + 1) * (b + 1) * (c + 1) - min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) ∧
    LinearMap.trace ℂ (ThreeSpinSpace a b c) (P12 a b c * P23 a b c) =
      ∑ k ∈ Finset.range (m + 1), ((a + b + c - 2 * k + 1 : ℂ) * ((lambda k a b c : ℝ) : ℂ)) ∧
    LinearMap.trace ℂ (ThreeSpinSpace a b c) (P12 a b c * P23 a b c) = (((a + b + 1) * (b + c + 1) : ℕ) : ℂ) / ((b + 1 : ℕ) : ℂ)

theorem chen_li_zhu_conjecture_1 (S₁ S₂ S₃ : ℚ) (h1 : IsHalfIntPos S₁) (h2 : IsHalfIntPos S₂) (h3 : IsHalfIntPos S₃) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ S₁ = (a : ℚ) / 2 ∧ S₂ = (b : ℚ) / 2 ∧ S₃ = (c : ℚ) / 2 ∧
      let s2 : ℚ := S₁ * S₃ / ((S₁ + S₂) * (S₂ + S₃))
      IsGreatest (realEigenvalues (P12 a b c * P23 a b c * P12 a b c) ∩ Set.Iio 1) (s2 : ℝ) ∧
      (s2 ≤ 1 / 4 ↔ 3 * S₁ * S₃ ≤ S₂ * (S₁ + S₂ + S₃)) ∧
      (s2 ≤ 1 / 4 ↔ (3 * S₁ - S₂) * (3 * S₃ - S₂) ≤ 4 * S₂ ^ 2) ∧
      (s2 = 1 / 4 ↔ (3 * S₁ - S₂) * (3 * S₃ - S₂) = 4 * S₂ ^ 2) ∧
      (S₁ ≤ S₂ → S₃ ≤ S₂ → s2 ≤ 1 / 4 ∧ (s2 = 1 / 4 ↔ S₁ = S₂ ∧ S₂ = S₃))

theorem halmos_two_bond_aklt_gap (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let H := twoBondHamiltonian a b c; let m := min a c; let gap : ℝ := 1 - Real.sqrt (lambda 1 a b c : ℝ)
    Module.finrank ℂ (LinearMap.ker H) = a * c * (b - 1) ∧ (H.HasEigenvalue 0 ↔ 2 ≤ b) ∧
    Module.finrank ℂ (H.eigenspace 2) = a + b + c + 1 ∧
    (∀ k ∈ Finset.Icc 1 m,
      Module.finrank ℂ (H.eigenspace ((1 + Real.sqrt (lambda k a b c : ℝ) : ℝ) : ℂ)) = a + b + c - 2 * k + 1 ∧
      Module.finrank ℂ (H.eigenspace ((1 - Real.sqrt (lambda k a b c : ℝ) : ℝ) : ℂ)) = a + b + c - 2 * k + 1) ∧
    IsLeast (realEigenvalues H ∩ Set.Ioi 0) gap ∧
    (2 ≤ b → IsLeast {μ : ℝ | μ ∈ realEigenvalues H ∧ 0 < μ} gap ∧ (0 : ℝ) ∈ realEigenvalues H)
```

## Fidelity Map to Published Conjecture

- **Literal maximal-spin projectors:** `maxSpinProj` implements Eq. (1) verbatim as the Casimir Lagrange-interpolation product over `l = (a+b)/2 - k`; `maxSpinProj_eq_dickeProj` proves exact equality with `dickeEmbed ∘ dickeEmbed†`, and `SpinSpace.lean` certifies the full `su(2)` algebra and Casimir eigenvalue `S(S+1)`.
- **Zero-loophole extremality:** `IsGreatest (realEigenvalues T ∩ Set.Iio 1)` and `IsLeast (realEigenvalues H ∩ Set.Ioi 0)` jointly assert eigenvalue existence, strict inequality, and extremality, eliminating vacuous `sSup`/`sInf` artifacts.
- **Non-vacuity controls:** `control_1_1_1`, `control_1_2_1` (`P_3`), `control_1_2_2` (`P_4`), `control_2_2_2`, `control_4_4_4` (`λ_2 = 9/196, λ_3 = 1/196`), and `control_octant_and_off_diagonal` (`(1,2,6)`, `(2,3,5)`, `(1,2,5)`, `(2,1,2)`, `(3,2,3)`) exercise every regime and boundary case.
