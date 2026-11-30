/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import PrintedHook

namespace RepeatedTableaux
open Finset PowerSeries
namespace ExpFormula

def Capped (w h : ℕ) : ExpFormula → Prop
  | .term b j => b < w ∨ b = w ∧ j < h
  | .difference u v _ => Capped w h u ∧ Capped w h v

theorem capped_mono {w h t : ℕ} (ht : h ≤ t) (e : ExpFormula) (he : Capped w h e) : Capped w t e := by
  induction e with
  | term b j => exact he.imp_right fun hh => ⟨hh.1,hh.2.trans_le ht⟩
  | difference u v c ih jh => exact ⟨ih he.1,jh he.2⟩

private theorem capped_term {a w h b : ℕ} (ha : a ≤ w) (j : ℕ) (hb : b < w ∨ b = w ∧ j < h) :
    Capped w (h + if a = w then 1 else 0) (integrateTerm a b j) := by
  induction j with
  | zero =>
    by_cases hab : a=b <;> by_cases hw : a=w <;>
      simp_all [integrateTerm,Capped] <;> omega
  | succ j ih =>
    have hh := ih (by omega)
    by_cases hab : a=b <;> by_cases hw : a=w <;>
      simp_all [integrateTerm,Capped] <;> omega

theorem capped_integrate {a w h : ℕ} (ha : a ≤ w) (e : ExpFormula) (he : Capped w h e) :
    Capped w (h + if a=w then 1 else 0) (integrate a e) := by
  induction e with
  | term b j => exact capped_term ha j he
  | difference u v c ih jh => exact ⟨ih he.1,jh he.2⟩

-- Numerator identity before evaluation.
open private weight_step from DiscoveryExponential in
theorem weight_clear (b j : ℕ) : (mk (weight b j)) * (linearFactor b : PowerSeries ℚ)^(j+1) = X^j := by
  let L : PowerSeries ℚ := linearFactor b
  induction j with
  | zero =>
    have h : mk (weight b 0) = repeatSeries b := by ext n; simp [weight,repeatSeries]
    rw [h,pow_one,pow_zero,mul_comm]
    simpa only [linearFactor,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_X,Polynomial.coe_C] using repeatSeries_inverse b
  | succ j ih =>
    have step : mk (weight b (j+1)) * L = X * mk (weight b j) := by
      change _ * (↑(linearFactor b) : PowerSeries ℚ) = _
      simp only [linearFactor,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,
        mul_sub,mul_one,sub_eq_iff_eq_add]
      rw [mul_comm (PowerSeries.mk _),mul_assoc,add_comm,← mul_add]
      apply PowerSeries.ext
      intro n
      cases n with
      | zero => simp [Nat.add_comm 1 j,weight,coeff_zero_eq_constantCoeff]
      | succ n => simp only [coeff_succ_X_mul,map_add,coeff_C_mul,coeff_mk]; rw [Nat.add_comm 1 j,weight_step,add_comm]
    change PowerSeries.mk _ * L^(j+1+1) = _
    rw [pow_succ',← mul_assoc,step,mul_assoc]
    change X * (PowerSeries.mk _ * (linearFactor b : PowerSeries ℚ)^(j+1)) = _
    rw [ih,pow_succ']

-- A normalized term at the dominant singularity.
open private regular_poly regular_mul regular_quot from DeletionResidue in
theorem weight_regular {b j w k : ℕ} (hw : 0 < w) (hb : Capped w (k+1) (.term b j)) :
    RegularValue (w : ℚ)⁻¹ (mk (weight b j) * (linearFactor w : PowerSeries ℚ)^(k+1))
      (if b=w ∧ j=k then ((w : ℚ)⁻¹)^j else 0) := by
  let u := (w : ℚ)⁻¹
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
  have hz : (linearFactor w).eval u = 0 := by simp [linearFactor,u,hwq]
  by_cases he : b=w
  · subst b
    have hj : j ≤ k := by change w < w ∨ w = w ∧ j < k+1 at hb; omega
    have h : mk (weight w j) * (linearFactor w : PowerSeries ℚ)^(k+1) =
        ((Polynomial.X^j * linearFactor w^(k-j) : Polynomial ℚ) : PowerSeries ℚ) := by
      nth_rw 1 [show k+1 = (j+1)+(k-j) by omega]
      rw [pow_add,← mul_assoc,weight_clear]
      simp
    rw [h]
    have hp := regular_poly u (Polynomial.X^j * linearFactor w^(k-j))
    by_cases hh : j=k
    · simpa [hh,u] using hp
    · simpa [hh,hz,zero_pow (by omega : k-j ≠ 0)] using hp
  · have hd : (linearFactor b).eval u ≠ 0 := by
      simp only [linearFactor,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_X,
        Polynomial.eval_C,u,sub_ne_zero]
      rw [mul_comm,← div_eq_mul_inv]
      intro hh
      exact he (by exact_mod_cast (show (b : ℚ) = w by simpa using (div_eq_iff hwq).mp hh.symm))
    have hr : RegularValue u (mk (weight b j) * ((linearFactor b^(j+1) : Polynomial ℚ) : PowerSeries ℚ)) (u^j) := by
      rw [Polynomial.coe_pow,weight_clear]
      simpa using regular_poly u (Polynomial.X^j)
    have hh := regular_mul (regular_quot _ (by simpa using pow_ne_zero (j+1) hd) hr) (regular_poly u (linearFactor w^(k+1)))
    simpa [he,hz] using hh

def principal (w k : ℕ) : ExpFormula → ℚ
  | .term b j => if b=w ∧ j=k then ((w : ℚ)⁻¹)^j else 0
  | .difference v z c => c * (principal w k v - principal w k z)

open private regular_mul regular_add regular_poly from DeletionResidue in
theorem principal_regular {w k : ℕ} (hw : 0 < w) (e : ExpFormula) (he : Capped w (k+1) e) :
    RegularValue (w : ℚ)⁻¹ (PowerSeries.mk e.value * (linearFactor w : PowerSeries ℚ)^(k+1))
      (principal w k e) := by
  induction e with
  | term b j => exact weight_regular hw he
  | difference v z c ih jh =>
    have hv := ih he.1
    have hz := jh he.2
    have hl := regular_add hv (regular_mul (regular_poly (w : ℚ)⁻¹ (Polynomial.C (-1))) hz)
    have h := regular_mul (regular_poly (w : ℚ)⁻¹ (Polynomial.C c)) hl
    have hh : PowerSeries.mk (ExpFormula.value (.difference v z c)) =
        PowerSeries.C c * (PowerSeries.mk v.value - PowerSeries.mk z.value) := by
      ext n
      simp [value]
    rw [hh]
    simpa [principal,sub_eq_add_neg,add_mul,mul_assoc] using h

end ExpFormula
variable {α : Type*} [DecidableEq α] [PartialOrder α] [Fintype α]

theorem discovery_capped (l : List α) (w : ℕ) (hw : 0 < w) (h : ∀ a ∈ cornerRates l, a ≤ w) :
    ExpFormula.Capped w ((cornerRates l).count w) (discoveryFormula l) := by
  induction l with
  | nil => exact Or.inl hw
  | cons x l ih =>
    let a := (corners (x::l).toFinset).card
    have ha := h a (List.mem_cons_self ..)
    have hh := ExpFormula.capped_integrate ha _ (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
    change ExpFormula.Capped w ((a :: cornerRates l).count w) (ExpFormula.integrate a (discoveryFormula l))
    by_cases e : a=w <;> simpa [e] using hh

namespace Strip
open private rates_le from DominantPole in
open private count_rate_bound cell_card from StripHeight in
theorem strip_discovery_capped {r N : ℕ} (hr : 0 < r) (l : List (Cell r N))
    (hl : l ∈ extensions univ) : ExpFormula.Capped r (r*N+1) (discoveryFormula l) := by
  have hw := rates_le univ r (fun a _ hi => card_le_rows (a := a) hi) hl
  have hm := (mem_extensions _ _).mp hl
  have he := List.toFinset_card_of_nodup hm.1
  rw [hm.2.1,Finset.card_univ,cell_card,Nat.mul_add,Nat.mul_one] at he
  have hb := count_rate_bound l r
  exact ExpFormula.capped_mono (by omega) _ (discovery_capped l r hr hw)

open private regular_sum from DeletionResidue in
open private discovery_value from DiscoveryExponential in
theorem rectangular_top_terms (r N : ℕ) (hr : 0 < r) :
    (∑ l ∈ extensions (univ : Finset (Cell r N)), ExpFormula.principal r (r*N) (discoveryFormula l)) =
    ((r*N).factorial : ℚ) * ((∏ i : Fin r, (i.val.factorial : ℚ)) /
      ∏ i : Fin r, ((N+i.val).factorial : ℚ)) / r^(r*N) := by
  apply regularValue_unique _ (rectangular_hook_residue r N hr)
  rw [ordinarySeries_first_discovery,Finset.sum_mul]
  simp only [discovery_value]
  apply regular_sum
  intro l hl
  exact ExpFormula.principal_regular hr _ (strip_discovery_capped hr l hl)

end Strip
end RepeatedTableaux
#print axioms RepeatedTableaux.Strip.rectangular_top_terms
