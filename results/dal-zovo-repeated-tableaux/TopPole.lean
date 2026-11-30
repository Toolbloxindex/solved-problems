/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import FirstDiscovery
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Positivity

namespace RepeatedTableaux
open Finset
variable {α : Type*} [DecidableEq α] [PartialOrder α] [Fintype α]

noncomputable def cornerRates : List α → List ℕ
  | [] => []
  | x :: l => (corners (x :: l).toFinset).card :: cornerRates l

noncomputable def linearFactor (a : ℕ) : Polynomial ℚ := 1 - Polynomial.X * Polynomial.C (a : ℚ)

noncomputable def lowerDen (w : ℕ) : List ℕ → Polynomial ℚ
  | [] => 1
  | a :: as => (if a = w then 1 else linearFactor a) * lowerDen w as

private theorem branch_clear (w : ℕ) (l : List α) :
    discoveryTerm l * (↑(linearFactor w ^ ((cornerRates l).count w) * lowerDen w (cornerRates l)) :
      PowerSeries ℚ) = PowerSeries.X ^ l.length := by
  induction l with
  | nil => simp [discoveryTerm, cornerRates, lowerDen]
  | cons x l ih =>
    let a := (corners (x :: l).toFinset).card
    have hc : (↑(linearFactor a) : PowerSeries ℚ) * repeatSeries a = 1 := by
      simpa only [linearFactor, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_X, Polynomial.coe_C] using repeatSeries_inverse a
    change ((PowerSeries.X * repeatSeries a) * discoveryTerm l) *
      (↑(linearFactor w ^ ((a :: cornerRates l).count w) * lowerDen w (a :: cornerRates l)) :
        PowerSeries ℚ) = PowerSeries.X ^ (l.length+1)
    have hden : linearFactor w ^ ((a :: cornerRates l).count w) * lowerDen w (a :: cornerRates l) =
        linearFactor a * (linearFactor w ^ ((cornerRates l).count w) * lowerDen w (cornerRates l)) := by
      by_cases h : a = w
      · subst w
        simp [lowerDen, pow_succ, mul_assoc, mul_comm]
      · simp [lowerDen, h, mul_left_comm]
    rw [hden, Polynomial.coe_mul, pow_succ]
    calc
      _ = ((↑(linearFactor a) : PowerSeries ℚ) * repeatSeries a) *
        (discoveryTerm l * (↑(linearFactor w ^ ((cornerRates l).count w) * lowerDen w (cornerRates l)) :
          PowerSeries ℚ)) * PowerSeries.X := by ac_rfl
      _ = _ := by rw [hc, one_mul, ih]

private theorem lower_pos {w : ℕ} (hw : 0 < w) (rates : List ℕ)
    (h : ∀ a ∈ rates, a ≤ w) : 0 < (lowerDen w rates).eval (w : ℚ)⁻¹ := by
  induction rates with
  | nil => simp [lowerDen]
  | cons a as ih =>
    rw [lowerDen, Polynomial.eval_mul]
    apply mul_pos _ (ih (fun b hb => h b (by simp [hb])))
    split_ifs with ha
    · simp
    · have hlt : (a : ℚ) < w := by exact_mod_cast lt_of_le_of_ne (h _ (by simp)) ha
      have hw' : 0 < (w : ℚ) := by exact_mod_cast hw
      simp only [linearFactor, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, sub_pos]
      rw [mul_comm, ← div_eq_mul_inv, div_lt_one hw']
      exact hlt

noncomputable def poleNumerator (e : Finset (List α)) (w h : ℕ) : Polynomial ℚ :=
  ∑ l ∈ e, Polynomial.X ^ l.length * linearFactor w ^ (h - (cornerRates l).count w) *
    ∏ k ∈ e.erase l, lowerDen w (cornerRates k)

noncomputable def poleRest (e : Finset (List α)) (w : ℕ) : Polynomial ℚ :=
  ∏ k ∈ e, lowerDen w (cornerRates k)

/-- Explicit common denominator. The uniform exponent bounds the visits along every extension. -/
theorem clear_top_pole (s : Finset α) (w h : ℕ)
    (hb : ∀ l ∈ extensions s, (cornerRates l).count w ≤ h) :
    ordinarySeries s * (↑(linearFactor w ^ h * poleRest (extensions s) w) : PowerSeries ℚ) =
      ↑(poleNumerator (extensions s) w h) := by
  classical
  let e := extensions s
  rw [ordinarySeries_first_discovery, Finset.sum_mul]
  change _ = Polynomial.coeToPowerSeries.ringHom (∑ l ∈ e, _)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  let j := (cornerRates l).count w
  let B := lowerDen w (cornerRates l)
  let D := ∏ k ∈ e.erase l, lowerDen w (cornerRates k)
  have he : poleRest e w = B * D := (Finset.mul_prod_erase _ _ hl).symm
  have hh : j + (h-j) = h := Nat.add_sub_of_le (hb l hl)
  have split : linearFactor w ^ h * poleRest e w =
      (linearFactor w ^ j * B) * (linearFactor w ^ (h-j) * D) := by
    rw [he, ← hh, pow_add]
    simp only [Nat.add_sub_cancel_left]
    ac_rfl
  change discoveryTerm l * (↑(linearFactor w ^ h * poleRest e w) : PowerSeries ℚ) =
    ((Polynomial.X ^ l.length * linearFactor w ^ (h-j) * D : Polynomial ℚ) : PowerSeries ℚ)
  rw [split, Polynomial.coe_mul, ← mul_assoc, branch_clear]
  simp [mul_assoc]

theorem top_pole_positive {e : Finset (List α)} {w h : ℕ} (hw : 0 < w)
    (hb : ∀ l ∈ e, ∀ a ∈ cornerRates l, a ≤ w)
    (hit : ∃ l ∈ e, (cornerRates l).count w = h) :
    0 < (poleRest e w).eval (w : ℚ)⁻¹ ∧ 0 < (poleNumerator e w h).eval (w : ℚ)⁻¹ := by
  classical
  have base : (linearFactor w).eval (w : ℚ)⁻¹ = 0 := by
    simp [linearFactor, show (w : ℚ) ≠ 0 by exact_mod_cast hw.ne']
  have low (l) (hl : l ∈ e) := lower_pos hw (cornerRates l) (hb l hl)
  have hwq : (0 : ℚ) < (w : ℚ)⁻¹ := by positivity
  constructor
  · simpa [poleRest, Polynomial.eval_prod] using Finset.prod_pos low
  · simp only [poleNumerator, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_prod, base]
    apply Finset.sum_pos'
    · intro l hl
      exact mul_nonneg (mul_nonneg (pow_nonneg hwq.le _) (pow_nonneg (by rfl) _))
        (Finset.prod_nonneg fun k hk => (low k (Finset.mem_of_mem_erase hk)).le)
    · obtain ⟨l,hl,hh⟩ := hit
      refine ⟨l,hl,?_⟩
      simp only [hh, Nat.sub_self, pow_zero, mul_one]
      exact mul_pos (pow_pos hwq _) (Finset.prod_pos fun k hk => low k (Finset.mem_of_mem_erase hk))

end RepeatedTableaux
#print axioms RepeatedTableaux.clear_top_pole
#print axioms RepeatedTableaux.top_pole_positive
