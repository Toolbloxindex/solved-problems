/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import DeletionResidue

namespace RepeatedTableaux
open Finset
variable {α : Type*} [DecidableEq α] [PartialOrder α] [Fintype α]

/-- Number of deletion histories that retain a frontier of size w down to the base. -/
noncomputable def topHistories (w : ℕ) (s : Finset α) : ℕ → ℕ
  | 0 => if (corners s).card = w then 1 else 0
  | k+1 => if (corners s).card = w then ∑ x ∈ corners s, topHistories w (s.erase x) k else 0

open private regular_sum regular_poly regular_mul regular_quot ordinary_delete from DeletionResidue in
open private ordinary_empty from FirstDiscovery in
private theorem small_regular (s : Finset α) (w : ℕ) (h : s.card < w) :
    ∃ c, RegularValue (w : ℚ)⁻¹ (ordinarySeries s) c := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨1,by simpa [ordinary_empty] using regular_poly (w : ℚ)⁻¹ 1⟩
    have hex (x : α) : ∃ c, x ∈ corners s → RegularValue (w : ℚ)⁻¹ (ordinarySeries (s.erase x)) c := by
      by_cases hx : x ∈ corners s
      · have hm := Finset.mem_filter.mp (show x ∈ s.filter _ from hx)
        obtain ⟨c,hc⟩ := ih _ (Finset.erase_ssubset hm.1) (lt_trans (Finset.card_erase_lt_of_mem hm.1) h)
        exact ⟨c,fun _ => hc⟩
      · exact ⟨0,fun h => False.elim (hx h)⟩
    choose c hc using hex
    have hz := regular_mul (regular_poly (w : ℚ)⁻¹ Polynomial.X)
      (regular_sum (corners s) _ c _ hc)
    simp only [Polynomial.coe_X,← ordinary_delete s hs] at hz
    have hl : (corners s).card < w := lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _)) h
    have hw : (w : ℚ) ≠ 0 := by exact_mod_cast (show w ≠ 0 by omega)
    have hd : (linearFactor (corners s).card).eval (w : ℚ)⁻¹ ≠ 0 := by
      simp only [linearFactor,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_X,
        Polynomial.eval_C,sub_ne_zero]
      rw [mul_comm,← div_eq_mul_inv]
      intro hh
      have hh' := (div_eq_iff hw).mp hh.symm
      simp only [one_mul] at hh'
      exact hl.ne (by exact_mod_cast hh')
    exact ⟨_,regular_quot _ hd hz⟩

theorem topHistories_residue (w k : ℕ) (hw : 0 < w) (s : Finset α) (hs : s.card = w+k) :
    RegularValue (w : ℚ)⁻¹ (ordinarySeries s * (linearFactor w : PowerSeries ℚ)^(k+1))
      ((topHistories w s k : ℚ) / w^k) := by
  classical
  have hn : s.Nonempty := Finset.card_pos.mp (by omega)
  induction k generalizing s with
  | zero =>
    simp only [Nat.add_zero] at hs
    by_cases h : (corners s).card = w
    · have eq := Finset.eq_of_subset_of_card_le (show corners s ⊆ s from Finset.filter_subset _ _)
        (by omega)
      have hi : Incomparable s := by
        intro x hx y hy
        have hx' : x ∈ corners s := by rwa [eq]
        exact (Finset.mem_filter.mp (show x ∈ s.filter _ from hx')).2 y hy
      simpa [hs,topHistories,h] using antichain_residue s hi hn
    · have hex (x : α) : ∃ c, x ∈ corners s → RegularValue (w : ℚ)⁻¹ (ordinarySeries (s.erase x)) c := by
        by_cases hx : x ∈ corners s
        · have hm := Finset.mem_filter.mp (show x ∈ s.filter _ from hx)
          obtain ⟨c,hc⟩ := small_regular (s.erase x) w (hs ▸ Finset.card_erase_lt_of_mem hm.1)
          exact ⟨c,fun _ => hc⟩
        · exact ⟨0,fun h => False.elim (hx h)⟩
      choose c hc using hex
      simpa [h,topHistories] using deletion_residue_step s hn w 0 hw c (by simpa using hc)
  | succ k ih =>
    have hh (x) (hx : x ∈ corners s) :=
      Finset.card_erase_of_mem (Finset.mem_filter.mp (show x ∈ s.filter _ from hx)).1
    let c (x : α) : ℚ := (topHistories w (s.erase x) k : ℚ) / w^k
    have h := deletion_residue_step s hn w (k+1) hw c (fun x hx =>
      ih _ (by have := hh x hx; omega) (Finset.card_pos.mp (by have := hh x hx; omega)))
    convert h using 1
    by_cases he : (corners s).card = w
    · simp [he,topHistories,c,pow_succ,div_eq_mul_inv,mul_comm,mul_assoc,
        Finset.mul_sum]
    · simp [he,topHistories]

theorem narrow_residue_zero (w k : ℕ) (hw : 0 < w) (s : Finset α) (hs : s.card = w+k)
    (hn : (corners s).card ≠ w) :
    RegularValue (w : ℚ)⁻¹ (ordinarySeries s * (linearFactor w : PowerSeries ℚ)^(k+1)) 0 := by
  have h := topHistories_residue w k hw s hs
  cases k <;> simpa [topHistories,hn] using h

namespace Strip
theorem failed_deletion_zero {r N k : ℕ} (hr : 0 < r) {f : Fin r → Fin (N+1)} (hf : Antitone f)
    (i : Fin r) (hk : ((rowIdeal f).erase ⟨i,f i⟩).card = r+k)
    (bad : (f i).val = 0 ∨ ¬ Antitone (removeBox f i)) :
    RegularValue (r : ℚ)⁻¹ (ordinarySeries ((rowIdeal f).erase ⟨i,f i⟩) *
      (linearFactor r : PowerSeries ℚ)^(k+1)) 0 := by
  apply narrow_residue_zero _ _ hr _ hk
  intro hc
  obtain ⟨hp,ha⟩ := (wide_deletion_iff hf i).mp hc
  rcases bad with h | h
  · omega
  · exact h ha

end Strip
end RepeatedTableaux
#print axioms RepeatedTableaux.topHistories_residue
#print axioms RepeatedTableaux.Strip.failed_deletion_zero
