module

public import AKLT.HalmosGap

/-!
# Concrete Spin-Triple Non-Vacuity Controls

This module exercises `theorem1_part_i_spectrum`, `theorem1_part_ii_strict_mono_and_s2`,
`chen_li_zhu_conjecture_1`, `halmos_two_bond_aklt_gap`, and
`finrank_eigenspace_one_twoBondHamiltonian` on all canonical spin-triple controls from
Table II and Table III of the manuscript (pure kernel arithmetic, no boolean reflection):

* `(1, 1, 1)`: spin-`1/2` frustrated boundary (`s^2 = 1/4`, `ker H = 0`)
* `(1, 2, 1)`: open chain `P_3` (`s^2 = 1/9`, unique AKLT ground state, gap `2/3`)
* `(1, 2, 2)`: open chain `P_4` (`s^2 = 1/6 < 1/4`, two-fold ground state, gap `1 - √(1/6)`)
* `(2, 2, 2)`: uniform spin-`1` AKLT chain (`λ = 1, 1/4, 1/36`, mult `7, 5, 3`, rank `15`,
  trace `25/3`, four-fold ground state, gap `1/2`)
* `(4, 4, 4)`: uniform spin-`2` square lattice (`λ_2 = 9/196, λ_3 = 1/196, λ_4 = 1/4900`,
  rank `45`, trace `81/5`, `48`-fold ground state, gap `1/2`)
* Off-diagonal `1/4` solutions `(1, 2, 6)` and `(2, 3, 5)`, plus full-octant `< 1/4` and `> 1/4`
  controls `(1, 2, 5)`, `(2, 1, 2)`, and `K_4 - e` (`(3, 2, 3)`).
-/

@[expose] public section

namespace AKLT

private lemma eigenspace_finrank_cast {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : Module.End ℂ E) {q : ℚ} {μ : ℂ} {d : ℕ}
    (hq : (((q : ℝ) : ℂ)) = μ) (hd : Module.finrank ℂ (T.eigenspace ((q : ℝ) : ℂ)) = d) :
    Module.finrank ℂ (T.eigenspace μ) = d := by
  rwa [← hq]

/-- Control 1: Spin-`1/2` frustrated boundary `(a, b, c) = (1, 1, 1)`. -/
theorem control_1_1_1 :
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
    ¬ H.HasEigenvalue 0 := by
  have h1 := theorem1_part_i_spectrum 1 1 1 (by omega) (by omega) (by omega)
  have h2 := theorem1_part_ii_strict_mono_and_s2 1 1 1 (by omega) (by omega) (by omega)
  have h3 := halmos_two_bond_aklt_gap 1 1 1 (by omega) (by omega) (by omega)
  have hl0 : lambda 0 1 1 1 = 1 := by simp [lambda]
  have hl1 : lambda 1 1 1 1 = 1 / 4 := by norm_num [lambda]
  have hm0 := (h1.1 0 (by omega)).2.2.2
  have hm1 := (h1.1 1 (by omega)).2.2.2
  rw [hl0] at hm0; rw [hl1] at hm1
  have hs2 := h2.2.2.2.2; rw [hl1] at hs2
  refine ⟨hl0, hl1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eigenspace_finrank_cast _ (by norm_num) hm0
  · exact eigenspace_finrank_cast _ (by norm_num) hm1
  · simpa using h1.2.2.1
  · simpa using h1.2.2.2.1
  · simpa using h1.2.2.2.2.2
  · simpa using hs2
  · simpa using h3.1
  · rw [h3.2.1]; omega

/-- Control 2: Open chain `P_3`, `(a, b, c) = (1, 2, 1)`. -/
theorem control_1_2_1 :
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
    IsLeast (realEigenvalues H ∩ Set.Ioi 0) (2 / 3 : ℝ) := by
  have h1 := theorem1_part_i_spectrum 1 2 1 (by omega) (by omega) (by omega)
  have h2 := theorem1_part_ii_strict_mono_and_s2 1 2 1 (by omega) (by omega) (by omega)
  have h3 := halmos_two_bond_aklt_gap 1 2 1 (by omega) (by omega) (by omega)
  have hl0 : lambda 0 1 2 1 = 1 := by simp [lambda]
  have hl1 : lambda 1 1 2 1 = 1 / 9 := by norm_num [lambda]
  have hm0 := (h1.1 0 (by omega)).2.2.2
  have hm1 := (h1.1 1 (by omega)).2.2.2
  rw [hl0] at hm0; rw [hl1] at hm1
  have hs2 := h2.2.2.2.2; rw [hl1] at hs2
  have hgap := h3.2.2.2.2.1
  have hsqrt : Real.sqrt ((lambda 1 1 2 1 : ℚ) : ℝ) = 1 / 3 := by
    rw [hl1]
    have : ((1 / 9 : ℚ) : ℝ) = (1 / 3 : ℝ) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hgap_val : 1 - Real.sqrt ((lambda 1 1 2 1 : ℚ) : ℝ) = 2 / 3 := by rw [hsqrt]; norm_num
  rw [hgap_val] at hgap
  refine ⟨hl0, hl1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hgap⟩
  · exact eigenspace_finrank_cast _ (by norm_num) hm0
  · exact eigenspace_finrank_cast _ (by norm_num) hm1
  · simpa using h1.2.2.1
  · simpa using h1.2.2.2.1
  · simpa using h1.2.2.2.2.2
  · simpa using hs2
  · simpa using h3.1
  · exact h3.2.1.mpr (by omega)

/-- Control 3: Open chain `P_4`, `(a, b, c) = (1, 2, 2)` (strict `< 1/4` under Conjecture 1). -/
theorem control_1_2_2 :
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
    IsLeast (realEigenvalues H ∩ Set.Ioi 0) (1 - Real.sqrt (1 / 6 : ℝ)) := by
  have h1 := theorem1_part_i_spectrum 1 2 2 (by omega) (by omega) (by omega)
  have h2 := theorem1_part_ii_strict_mono_and_s2 1 2 2 (by omega) (by omega) (by omega)
  have h3 := halmos_two_bond_aklt_gap 1 2 2 (by omega) (by omega) (by omega)
  have h1eig := finrank_eigenspace_one_twoBondHamiltonian 1 2 2 (by omega)
  have hl0 : lambda 0 1 2 2 = 1 := by simp [lambda]
  have hl1 : lambda 1 1 2 2 = 1 / 6 := by norm_num [lambda]
  have hm0 := (h1.1 0 (by omega)).2.2.2
  have hm1 := (h1.1 1 (by omega)).2.2.2
  rw [hl0] at hm0; rw [hl1] at hm1
  have hs2 := h2.2.2.2.2; rw [hl1] at hs2
  have hgap := h3.2.2.2.2.1; rw [hl1] at hgap
  refine ⟨hl0, hl1, by rw [hl1]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eigenspace_finrank_cast _ (by norm_num) hm0
  · exact eigenspace_finrank_cast _ (by norm_num) hm1
  · simpa using h1.2.2.1
  · simpa using h1.2.2.2.1
  · simpa using h1.2.2.2.2.2
  · simpa using hs2
  · simpa using h3.1
  · simpa using h1eig
  · simpa using hgap

/-- Control 4: Uniform spin-`1` AKLT chain `(a, b, c) = (2, 2, 2)`. -/
theorem control_2_2_2 :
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
    IsLeast (realEigenvalues H ∩ Set.Ioi 0) (1 / 2 : ℝ) := by
  have h1 := theorem1_part_i_spectrum 2 2 2 (by omega) (by omega) (by omega)
  have h2 := theorem1_part_ii_strict_mono_and_s2 2 2 2 (by omega) (by omega) (by omega)
  have h3 := halmos_two_bond_aklt_gap 2 2 2 (by omega) (by omega) (by omega)
  have hl0 : lambda 0 2 2 2 = 1 := by simp [lambda]
  have hl1 : lambda 1 2 2 2 = 1 / 4 := by norm_num [lambda]
  have hl2 : lambda 2 2 2 2 = 1 / 36 := by norm_num [lambda, Nat.choose]
  have hm0 := (h1.1 0 (by omega)).2.2.2
  have hm1 := (h1.1 1 (by omega)).2.2.2
  have hm2 := (h1.1 2 (by omega)).2.2.2
  rw [hl0] at hm0; rw [hl1] at hm1; rw [hl2] at hm2
  have hs2 := h2.2.2.2.2; rw [hl1] at hs2
  have hgap := h3.2.2.2.2.1
  have hsqrt : Real.sqrt ((lambda 1 2 2 2 : ℚ) : ℝ) = 1 / 2 := by
    rw [hl1]
    have : ((1 / 4 : ℚ) : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hgap_val : 1 - Real.sqrt ((lambda 1 2 2 2 : ℚ) : ℝ) = 1 / 2 := by rw [hsqrt]; norm_num
  rw [hgap_val] at hgap
  refine ⟨hl0, hl1, hl2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hgap⟩
  · exact eigenspace_finrank_cast _ (by norm_num) hm0
  · exact eigenspace_finrank_cast _ (by norm_num) hm1
  · exact eigenspace_finrank_cast _ (by norm_num) hm2
  · simpa using h1.2.2.1
  · simpa using h1.2.2.2.1
  · simpa using h1.2.2.2.2.2
  · simpa using hs2
  · simpa using h3.1

/-- Control 5: Uniform spin-`2` square lattice `(a, b, c) = (4, 4, 4)`. -/
theorem control_4_4_4 :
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
    IsLeast (realEigenvalues H ∩ Set.Ioi 0) (1 / 2 : ℝ) := by
  have h1 := theorem1_part_i_spectrum 4 4 4 (by omega) (by omega) (by omega)
  have h3 := halmos_two_bond_aklt_gap 4 4 4 (by omega) (by omega) (by omega)
  have hl0 : lambda 0 4 4 4 = 1 := by simp [lambda]
  have hl1 : lambda 1 4 4 4 = 1 / 4 := by norm_num [lambda]
  have hl2 : lambda 2 4 4 4 = 9 / 196 := by norm_num [lambda, Nat.choose]
  have hl3 : lambda 3 4 4 4 = 1 / 196 := by norm_num [lambda, Nat.choose]
  have hl4 : lambda 4 4 4 4 = 1 / 4900 := by norm_num [lambda, Nat.choose]
  have hm0 := (h1.1 0 (by omega)).2.2.2
  have hm1 := (h1.1 1 (by omega)).2.2.2
  have hm2 := (h1.1 2 (by omega)).2.2.2
  have hm3 := (h1.1 3 (by omega)).2.2.2
  have hm4 := (h1.1 4 (by omega)).2.2.2
  rw [hl0] at hm0; rw [hl1] at hm1; rw [hl2] at hm2; rw [hl3] at hm3; rw [hl4] at hm4
  have hgap := h3.2.2.2.2.1
  have hsqrt : Real.sqrt ((lambda 1 4 4 4 : ℚ) : ℝ) = 1 / 2 := by
    rw [hl1]
    have : ((1 / 4 : ℚ) : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hgap_val : 1 - Real.sqrt ((lambda 1 4 4 4 : ℚ) : ℝ) = 1 / 2 := by rw [hsqrt]; norm_num
  rw [hgap_val] at hgap
  refine ⟨hl0, hl1, hl2, hl3, hl4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hgap⟩
  · exact eigenspace_finrank_cast _ (by norm_num) hm0
  · exact eigenspace_finrank_cast _ (by norm_num) hm1
  · exact eigenspace_finrank_cast _ (by norm_num) hm2
  · exact eigenspace_finrank_cast _ (by norm_num) hm3
  · exact eigenspace_finrank_cast _ (by norm_num) hm4
  · simpa using h1.2.2.1
  · simpa using h1.2.2.2.1
  · simpa using h1.2.2.2.2.2
  · simpa using h3.1

/-- Control 6: Off-diagonal `1/4` solutions `(1, 2, 6)` and `(2, 3, 5)`, plus full-octant
    threshold witnesses `(1, 2, 5)` (`< 1/4` with `S₃ > S₂`), `(2, 1, 2)` (`> 1/4`), and
    diamond graph `K_4 - e` (`(3, 2, 3)`). -/
theorem control_octant_and_off_diagonal :
    lambda 1 1 2 6 = 1 / 4 ∧
    IsGreatest (realEigenvalues (P12 1 2 6 * P23 1 2 6 * P12 1 2 6) ∩ Set.Iio 1) (1 / 4 : ℝ) ∧
    lambda 1 2 3 5 = 1 / 4 ∧
    IsGreatest (realEigenvalues (P12 2 3 5 * P23 2 3 5 * P12 2 3 5) ∩ Set.Iio 1) (1 / 4 : ℝ) ∧
    lambda 1 1 2 5 = 5 / 21 ∧ lambda 1 1 2 5 < 1 / 4 ∧
    lambda 1 2 1 2 = 4 / 9 ∧ (1 / 4 : ℚ) < lambda 1 2 1 2 ∧
    lambda 1 3 2 3 = 9 / 25 ∧
    Module.finrank ℂ (LinearMap.ker (twoBondHamiltonian 3 2 3)) = 9 ∧
    IsLeast (realEigenvalues (twoBondHamiltonian 3 2 3) ∩ Set.Ioi 0) (2 / 5 : ℝ) := by
  have h126 := (theorem1_part_ii_strict_mono_and_s2 1 2 6 (by omega) (by omega) (by omega)).2.2.2.2
  have h235 := (theorem1_part_ii_strict_mono_and_s2 2 3 5 (by omega) (by omega) (by omega)).2.2.2.2
  have h323 := halmos_two_bond_aklt_gap 3 2 3 (by omega) (by omega) (by omega)
  have hl126 : lambda 1 1 2 6 = 1 / 4 := by norm_num [lambda]
  have hl235 : lambda 1 2 3 5 = 1 / 4 := by norm_num [lambda]
  have hl125 : lambda 1 1 2 5 = 5 / 21 := by norm_num [lambda]
  have hl212 : lambda 1 2 1 2 = 4 / 9 := by norm_num [lambda]
  have hl323 : lambda 1 3 2 3 = 9 / 25 := by norm_num [lambda]
  rw [hl126] at h126
  rw [hl235] at h235
  have hgap323 := h323.2.2.2.2.1
  have hsqrt323 : Real.sqrt ((lambda 1 3 2 3 : ℚ) : ℝ) = 3 / 5 := by
    rw [hl323]
    have : ((9 / 25 : ℚ) : ℝ) = (3 / 5 : ℝ) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hgap_val : 1 - Real.sqrt ((lambda 1 3 2 3 : ℚ) : ℝ) = 2 / 5 := by rw [hsqrt323]; norm_num
  rw [hgap_val] at hgap323
  refine ⟨hl126, by simpa using h126, hl235, by simpa using h235,
    hl125, by rw [hl125]; norm_num, hl212, by rw [hl212]; norm_num,
    hl323, by simpa using h323.1, hgap323⟩

end AKLT
