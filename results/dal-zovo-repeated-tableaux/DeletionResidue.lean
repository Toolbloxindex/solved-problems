/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import StripDeletion
import Mathlib.Tactic.FieldSimp

namespace RepeatedTableaux
open Finset
variable {α : Type*} [DecidableEq α] [PartialOrder α] [Fintype α]

/-- A rational series regular at u, together with the value of its rational continuation. -/
def RegularValue (u : ℚ) (S : PowerSeries ℚ) (v : ℚ) : Prop :=
  ∃ P Q : Polynomial ℚ, Q.eval u ≠ 0 ∧ S * (Q : PowerSeries ℚ) = (P : PowerSeries ℚ) ∧
    P.eval u = v * Q.eval u

private theorem regular_poly (u : ℚ) (P : Polynomial ℚ) : RegularValue u P (P.eval u) :=
  ⟨P,1,by simp,by simp,by simp⟩

private theorem regular_add {u a b : ℚ} {S T : PowerSeries ℚ}
    (hs : RegularValue u S a) (ht : RegularValue u T b) : RegularValue u (S+T) (a+b) := by
  obtain ⟨P,Q,hq,hs,hp⟩ := hs
  obtain ⟨R,D,hd,ht,hr⟩ := ht
  refine ⟨P*D+R*Q,Q*D,by simp [hq,hd],?_,?_⟩
  · simp only [Polynomial.coe_mul,Polynomial.coe_add]
    rw [add_mul,← mul_assoc,hs,mul_comm (Q : PowerSeries ℚ) (D : PowerSeries ℚ),← mul_assoc,ht]
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,hp,hr]
    ring

private theorem regular_mul {u a b : ℚ} {S T : PowerSeries ℚ}
    (hs : RegularValue u S a) (ht : RegularValue u T b) : RegularValue u (S*T) (a*b) := by
  obtain ⟨P,Q,hq,hs,hp⟩ := hs
  obtain ⟨R,D,hd,ht,hr⟩ := ht
  refine ⟨P*R,Q*D,by simp [hq,hd],?_,?_⟩
  · simp only [Polynomial.coe_mul,← hs,← ht]
    ac_rfl
  · simp only [Polynomial.eval_mul,hp,hr]
    ring

private theorem regular_sum {ι : Type*} (e : Finset ι) (V : ι → PowerSeries ℚ) (c : ι → ℚ)
    (u : ℚ) (h : ∀ i ∈ e, RegularValue u (V i) (c i)) : RegularValue u (∑ i ∈ e,V i) (∑ i ∈ e,c i) := by
  classical
  induction e using Finset.induction_on with
  | empty => simpa using regular_poly u 0
  | insert x s hx ih =>
    rw [Finset.sum_insert hx,Finset.sum_insert hx]
    exact regular_add (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))

private theorem regular_remove_factor {u : ℚ} {S : PowerSeries ℚ} (P : Polynomial ℚ)
    (hp : P.eval u ≠ 0) (h : RegularValue u (S * P) 0) : RegularValue u S 0 := by
  obtain ⟨A,B,hb,hs,ha⟩ := h
  exact ⟨A,P*B,by simp [hp,hb],by rwa [Polynomial.coe_mul,← mul_assoc],by simpa using ha⟩

theorem regularValue_unique {u a b : ℚ} {S : PowerSeries ℚ}
    (hs : RegularValue u S a) (ht : RegularValue u S b) : a = b := by
  obtain ⟨P,Q,hq,hs,hp⟩ := hs
  obtain ⟨R,D,hd,ht,hr⟩ := ht
  have he : P*D = R*Q := by
    apply Polynomial.coe_injective (R := ℚ)
    simp only [Polynomial.coe_mul,← hs,← ht]
    ac_rfl
  have hv := congrArg (Polynomial.eval u) he
  simp only [Polynomial.eval_mul,hp,hr] at hv
  exact mul_right_cancel₀ (mul_ne_zero hq hd) (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hv)

open private ordinary_step from FirstDiscovery in
private theorem ordinary_delete (s : Finset α) (hs : s.Nonempty) :
    ordinarySeries s * (linearFactor (corners s).card : PowerSeries ℚ) =
      PowerSeries.X * ∑ x ∈ corners s, ordinarySeries (s.erase x) := by
  rw [linearFactor,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,
    mul_sub,mul_one,sub_eq_iff_eq_add]
  simpa only [mul_add,mul_assoc,mul_comm,mul_left_comm,add_comm] using ordinary_step hs

/-- At the next possible pole order, only a full-width frontier contributes.
The coefficient is the sum of the preceding coefficients divided by the width. -/
theorem deletion_residue_step (s : Finset α) (hs : s.Nonempty) (w h : ℕ) (hw : 0 < w)
    (c : α → ℚ) (hc : ∀ x ∈ corners s, RegularValue (w : ℚ)⁻¹
      (ordinarySeries (s.erase x) * (linearFactor w : PowerSeries ℚ)^h) (c x)) :
    RegularValue (w : ℚ)⁻¹ (ordinarySeries s * (linearFactor w : PowerSeries ℚ)^(h+1))
      (if (corners s).card = w then (w : ℚ)⁻¹ * ∑ x ∈ corners s,c x else 0) := by
  let u := (w : ℚ)⁻¹
  let A := ordinarySeries s
  let L : PowerSeries ℚ := linearFactor w
  let D : PowerSeries ℚ := linearFactor (corners s).card
  have hv : RegularValue u (PowerSeries.X * ∑ x ∈ corners s, ordinarySeries (s.erase x) * L^h)
      (u * ∑ x ∈ corners s,c x) := by
    simpa using regular_mul (regular_poly u Polynomial.X) (regular_sum _ _ _ u hc)
  have he : A * D * L^h = PowerSeries.X * ∑ x ∈ corners s, ordinarySeries (s.erase x) * L^h := by
    rw [← Finset.sum_mul,← mul_assoc,← ordinary_delete s hs]
  rw [← he] at hv
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw.ne'
  have hz : (linearFactor w).eval u = 0 := by simp [linearFactor,u,hwq]
  by_cases eq : (corners s).card = w
  · rw [if_pos eq]
    have hD : D = L := by simp [D,L,eq]
    rw [hD] at hv
    simpa only [pow_succ',mul_assoc] using hv
  · rw [if_neg eq]
    have hd : (linearFactor (corners s).card).eval u ≠ 0 := by
      simp only [linearFactor,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_X,
        Polynomial.eval_C,u,sub_ne_zero]
      intro hh
      apply eq
      exact_mod_cast (show ((corners s).card : ℚ) = w by
        rw [mul_comm,← div_eq_mul_inv] at hh
        simpa using (div_eq_iff hwq).mp hh.symm)
    apply regular_remove_factor (linearFactor (corners s).card) hd
    have rz := regular_mul hv (regular_poly u (linearFactor w))
    rw [hz,mul_zero] at rz
    convert rz using 1
    dsimp [A,L,D,u]
    rw [pow_succ]
    ac_rfl

private theorem corners_of_incomparable (s : Finset α) (hi : Incomparable s) : corners s = s := by
  classical
  ext x
  exact ⟨fun h => (Finset.mem_filter.mp (show x ∈ s.filter _ from h)).1,
    fun h => Finset.mem_filter.mpr ⟨h,hi x h⟩⟩

private theorem regular_quot {u a : ℚ} {S : PowerSeries ℚ} (P : Polynomial ℚ) (hp : P.eval u ≠ 0)
    (h : RegularValue u (S*P) a) : RegularValue u S (a / P.eval u) := by
  obtain ⟨A,B,hb,hs,ha⟩ := h
  refine ⟨A,P*B,by simp [hp,hb],by rwa [Polynomial.coe_mul,← mul_assoc],?_⟩
  rw [ha,Polynomial.eval_mul,← mul_assoc,div_mul_cancel₀ _ hp]

open private ordinary_empty from FirstDiscovery in
private theorem small_antichain (s : Finset α) (w : ℕ) (hi : Incomparable s) (hk : s.card < w) :
    RegularValue (w : ℚ)⁻¹ (ordinarySeries s)
      ((s.card.factorial : ℚ) * (w-1-s.card).factorial / (w-1).factorial) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa [ordinary_empty,Nat.factorial_ne_zero] using regular_poly (w : ℚ)⁻¹ 1
    let k := s.card
    have hc : 0 < k := hs.card_pos
    have hw : (w : ℚ) ≠ 0 := by exact_mod_cast (show w ≠ 0 by omega)
    let v : ℚ := ((k-1).factorial : ℚ) * (w-k).factorial / (w-1).factorial
    have hx (x) (hx : x ∈ s) : RegularValue (w : ℚ)⁻¹ (ordinarySeries (s.erase x)) v := by
      have hh := Finset.card_erase_of_mem hx
      have hn : w-1-(k-1) = w-k := by dsimp [k] at *; omega
      have h := ih _ (Finset.erase_ssubset hx) (fun a ha b hb => hi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
        (by omega)
      simpa only [hh,← show k = s.card from rfl,hn,v] using h
    have step := ordinary_delete s hs
    rw [corners_of_incomparable s hi] at step
    have he : (linearFactor k).eval (w : ℚ)⁻¹ = 1-(w : ℚ)⁻¹*k := by simp [linearFactor]
    have hn : (linearFactor k).eval (w : ℚ)⁻¹ ≠ 0 := by
      rw [he,sub_ne_zero,mul_comm,← div_eq_mul_inv]
      intro h
      have hv := (div_eq_iff hw).mp h.symm
      simp only [one_mul] at hv
      exact (ne_of_lt hk) (by exact_mod_cast hv)
    have hsum := regular_mul (regular_poly (w : ℚ)⁻¹ Polynomial.X)
      (regular_sum s _ (fun _ => v) _ hx)
    simp only [Polynomial.coe_X,Polynomial.eval_X,Finset.sum_const,nsmul_eq_mul,← step] at hsum
    have h := regular_quot (linearFactor k) hn hsum
    convert h using 1
    rw [he]
    change (k.factorial : ℚ) * (w-1-k).factorial / (w-1).factorial =
      (w : ℚ)⁻¹ * (k*v) / (1-(w : ℚ)⁻¹*k)
    have h1 : k.factorial = k * (k-1).factorial := by
      have ee : k = (k-1)+1 := by omega
      conv_lhs => rw [ee,Nat.factorial_succ,← ee]
    have h2 : (w-k).factorial = (w-k) * (w-1-k).factorial := by
      have ee : w-k = (w-1-k)+1 := by dsimp [k]; omega
      conv_lhs => rw [ee,Nat.factorial_succ,← ee]
    have hkw : (w : ℚ) - k ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hk))
    dsimp [v]
    rw [h1,h2]
    push_cast [Nat.sub_eq_iff_eq_add, Nat.cast_sub (show k ≤ w from hk.le)]
    field_simp

/-- All orders of the initial r discoveries give total principal coefficient one. -/
theorem antichain_residue (s : Finset α) (hi : Incomparable s) (hs : s.Nonempty) :
    RegularValue (s.card : ℚ)⁻¹ (ordinarySeries s * (linearFactor s.card : PowerSeries ℚ)) 1 := by
  classical
  have hh (x) (hx : x ∈ s) : RegularValue (s.card : ℚ)⁻¹ (ordinarySeries (s.erase x)) 1 := by
    have he := Finset.card_erase_of_mem hx
    simpa [he,Nat.factorial_ne_zero] using small_antichain (s.erase x) s.card
      (fun a ha b hb => hi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
      (by have := hs.card_pos; omega)
  have st := ordinary_delete s hs
  rw [corners_of_incomparable s hi] at st
  rw [st]
  have hn : (s.card : ℚ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simpa [hn] using regular_mul (regular_poly (s.card : ℚ)⁻¹ Polynomial.X)
    (regular_sum s _ (fun _ => 1) _ hh)

end RepeatedTableaux
#print axioms RepeatedTableaux.regularValue_unique
#print axioms RepeatedTableaux.deletion_residue_step
#print axioms RepeatedTableaux.antichain_residue
