import Heilbronn.Goldberg
import Heilbronn.Direct
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

namespace Heilbronn

/-- Dehbi and Zeng, Theorem 1.1, p. 2453 (10.1007/s11424-022-1220-7),
upper-bound direction only. -/
def DehbiZengTheorem : Prop := SmallSquareUpper 8 ((Real.sqrt 13 - 1) / 36)

theorem DehbiZengTheorem.coarse (h : DehbiZengTheorem) : DehbiZengEight := by
  intro p hp hsq
  obtain ⟨i, j, k, hij, hjk, hsmall⟩ := h p hp hsq
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hc : Real.sqrt 13 ≤ 1 + 36 * (181 / 2500) := by
    by_contra! hbad
    have hpos : 0 < Real.sqrt 13 + (1 + 36 * (181 / 2500)) := by
      have := Real.sqrt_nonneg (13 : ℝ)
      linarith
    have h := mul_pos (sub_pos.mpr hbad) hpos
    nlinarith
  exact ⟨i, j, k, hij, hjk, hsmall.trans (by linarith)⟩

noncomputable def zengPoly (z : ℝ) : ℝ := z ^ 3 + 5 * z ^ 2 - 5 * z + 1

/-- Zeng and Chen, pp. 196–197 (10.1007/978-3-642-21046-4_11),
upper-bound direction at their least positive root. -/
def ZengChenTheorem : Prop :=
  ∃ z : ℝ, 0 < z ∧ zengPoly z = 0 ∧
    (∀ y : ℝ, 0 < y → zengPoly y = 0 → z ≤ y) ∧ SmallSquareUpper 7 ((2*z^2+14*z-1)/38)

theorem ZengChenTheorem.coarse (h : ZengChenTheorem) : ZengChenSeven := by
  obtain ⟨z, hz, -, hleast, hsmall⟩ := h
  have hchange : (0 : ℝ) ∈ Set.Icc (zengPoly (14363/50000)) (zengPoly 0) := by
    norm_num [Set.mem_Icc, zengPoly]
  have hcont : Continuous zengPoly := by unfold zengPoly; fun_prop
  obtain ⟨y, hy, hyroot⟩ := intermediate_value_Icc' (a := 0) (b := 14363/50000)
    (by norm_num) hcont.continuousOn hchange
  have hypos : 0 < y := by
    have hy0 := hy.1
    by_contra! h
    have hzero : y = 0 := le_antisymm h hy0
    norm_num [hzero, zengPoly] at hyroot
  have hzle : z ≤ 14363 / 50000 := (hleast y hypos hyroot).trans hy.2
  have hc : (2*z^2+14*z-1)/38 ≤ 4193/50000 := by
    have hs := mul_nonneg (sub_nonneg.mpr hzle) (by linarith : 0 ≤ (14363/50000 : ℝ) + z)
    nlinarith
  intro p hp hsq
  obtain ⟨i, j, k, hij, hjk, harea⟩ := hsmall p hp hsq
  exact ⟨i, j, k, hij, hjk, harea.trans hc⟩

/-- Corrected ten-point comparison from Panorias v1.1, Theorem 1.1 and (3),
with a rational bracket selecting the cited root. It is not used in the eleven-point proof. -/
def PanoriasTenPointComparison : Prop :=
  ∃ a : ℝ, 4653741958254177 / 10^17 < a ∧ a < 4653741958254178 / 10^17 ∧
    3456 * a^3 - 1764 * a^2 + 268 * a - 9 = 0 ∧ SmallSquareUpper 10 a

def NearGoldberg (r : ℝ) (p : Fin 11 → Point ℝ) : Prop :=
  ∀ i, |(p i).1 - (goldberg i).1| ≤ r ∧ |(p i).2 - (goldberg i).2| ≤ r

/-- Shen, Online Resource 1, Part C, pp. 8–9 (10.5281/zenodo.24471446).
The strict local statement uses his 1/120 radius. The paper's stronger 1/85
certificate and box-wide contact aggregates are separate verification tasks. -/
def ShenIsolation : Prop :=
  ∀ p : Fin 11 → Point ℝ, (∀ i, InSquare (p i)) → NearGoldberg (1/120) p →
    p ≠ goldberg → ∃ i j k, i < j ∧ j < k ∧ area (p i) (p j) (p k) < threshold

theorem shen_neighborhood_excludes (shen : ShenIsolation) {p : Fin 11 → Point ℝ}
    (square : ∀ i, InSquare (p i)) (near : NearGoldberg (1/120) p) : ¬Strict p := by
  intro hs
  by_cases same : p = goldberg
  · subst p
    have h := hs 0 1 2 (by decide) (by decide)
    exact (lt_irrefl threshold) (by simpa only [goldberg_equality] using h)
  · obtain ⟨i, j, k, hij, hjk, ha⟩ := shen p square near same
    exact (lt_asymm ha) (hs i j k hij hjk)

#print axioms ZengChenTheorem.coarse
#print axioms DehbiZengTheorem.coarse
#print axioms shen_neighborhood_excludes

end Heilbronn
