module

public import ErdosSzekeresFourthRoot.Width

/-!
# One random partition coordinate

A single uniform shift controls the split and the rounding. We add the two
ambiguity counts, so the two tests need no independence from each other.
-/

@[expose] public section
noncomputable section
namespace ES
open Finset
open scoped Classical
variable {h m D z l : ℕ} {u : Node} {w v : Signal}

def roundAt (h z : ℕ) (u : Node) (x : ℤ) := if u.1 = 0 then x else (x+z)/h

def spread (h : ℕ) (u : Node) (w : Signal) := osc w (Node.left h u) (Node.right h u)

def tag (h z : ℕ) (u : Node) (w : Signal) : Option ℤ :=
  if 2 * spread h u w ≤ h + z then none else some (roundAt h z u (w (Node.mid h u)))

theorem tag_match (hh : 0 < h) (hz : z < h) (he : tag h z u w = tag h z u v) :
    Match h u.1 (Node.left h u) w v := by
  unfold tag at he
  split at he <;> split at he
  · left
    unfold spread Node.right at *
    omega
  · contradiction
  · contradiction
  right
  have heq := Option.some.inj he
  unfold roundAt Node.mid at heq
  split
  · rename_i h0
    simpa [h0] using heq
  rename_i h0
  rw [ite_eq_right h0,ite_eq_right h0] at heq
  have hpos : 0 < (h : ℤ) := by omega
  have h1 := Int.ediv_mul_le (w (Node.left h u + width h u.1) + z) hpos.ne'
  have h2 := Int.ediv_mul_le (v (Node.left h u + width h u.1) + z) hpos.ne'
  have h3 := Int.lt_ediv_add_one_mul_self (w (Node.left h u + width h u.1) + z) hpos
  have h4 := Int.lt_ediv_add_one_mul_self (v (Node.left h u + width h u.1) + z) hpos
  rw [add_mul,one_mul,heq] at h3
  rw [add_mul,one_mul] at h4
  rw [heq] at h1
  omega

theorem floor_sum (hh : 0 < h) (x : ℤ) (n : ℕ) :
    ∑ z ∈ range h, ((x + n + z) / h - (x + z) / h) = (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := sum_range_sub (fun z : ℕ => (x + n + z) / (h : ℤ)) h
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero] at he
    rw [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self (by omega : (h : ℤ) ≠ 0)] at he
    rw [sum_sub_distrib] at ih he ⊢
    simp only [Nat.cast_succ,← add_assoc,add_right_comm (x + n) (1 : ℤ)] at he ⊢
    omega

def labelsAt (h z D : ℕ) (u : Node) (w : Signal) :=
  let x := w (Node.mid h u)
  (Icc (roundAt h z u (x - 2*D)) (roundAt h z u (x + 2*D))).image some

def menuAt (h z D : ℕ) (u : Node) (w : Signal) : Finset (Option ℤ) :=
  if 2 * spread h u w + 8*D ≤ h+z then {none}
  else if h+z+8*D < 2*spread h u w then labelsAt h z D u w
  else insert none (labelsAt h z D u w)

def OnNode (h D : ℕ) (u : Node) (w v : Signal) :=
  ∀ t, Node.left h u ≤ t → t ≤ Node.right h u → (w t - v t).natAbs ≤ 2*D

theorem OnNode.spread_le (hc : OnNode h D u w v) :
    spread h u w ≤ spread h u v + 4*D := by
  apply Finset.sup_le
  intro z hz
  obtain ⟨hl,hr⟩ := mem_product.mp hz
  obtain ⟨h1,h2⟩ := mem_Icc.mp hl
  obtain ⟨h3,h4⟩ := mem_Icc.mp hr
  have := hc _ h1 h2
  have := hc _ h3 h4
  have := osc_bound v h1 h2 h3 h4
  unfold spread
  omega

theorem menu_mem (hh : 0 < h) (hc : OnNode h D u w v) :
    tag h z u v ∈ menuAt h z D u w := by
  have hrev : OnNode h D u v w := by
    intro t ht ht'
    have := hc t ht ht'
    omega
  have h1 := hc.spread_le
  have h2 := hrev.spread_le
  have hl : some (roundAt h z u (v (Node.mid h u))) ∈ labelsAt h z D u w := by
    have hu := hc (Node.mid h u) (Nat.le_add_right _ _)
      (by unfold Node.mid Node.right; rw [width_succ]; omega)
    apply mem_image.mpr
    refine ⟨_,mem_Icc.mpr ?_,rfl⟩
    unfold roundAt
    split
    · omega
    exact ⟨Int.ediv_le_ediv (by omega) (by omega),Int.ediv_le_ediv (by omega) (by omega)⟩
  unfold menuAt
  by_cases he : 2 * spread h u v ≤ h+z
  · rw [tag,ite_eq_left he]
    split
    · exact mem_singleton_self _
    rw [ite_eq_right (by omega)]
    exact mem_insert_self _ _
  rw [tag,ite_eq_right he,ite_eq_right (show ¬ 2 * spread h u w + 8*D ≤ h+z by omega)]
  split
  · exact hl
  exact mem_insert_of_mem hl

theorem label_cost (hh : 0 < h) (hu : u.1 ≠ 0) :
    ∑ z ∈ range h, ((labelsAt h z D u w).card : ℤ) = h + 4 * (D : ℤ) := by
  let x := w (Node.mid h u)
  have he (z : ℕ) : ((labelsAt h z D u w).card : ℤ) =
      1 + (((x - 2*D) + ↑(4*D : ℕ) + z) / h - ((x - 2*D) + z) / h) := by
    simp only [labelsAt,roundAt,hu,ite_false,card_image_of_injective _ (Option.some_injective ℤ),
      Int.card_Icc]
    have hn : (x - 2*D + z) / h ≤ (x + 2*D + z) / h := Int.ediv_le_ediv (by omega) (by omega)
    rw [show (x - 2*D) + ↑(4*D : ℕ) = x + 2*D by omega]
    unfold x at *
    omega
  simp_rw [he]
  rw [sum_add_distrib,floor_sum hh]
  simp

def ambiguous (h D : ℕ) (u : Node) (w : Signal) (z : ℕ) :=
  h+z < 2*spread h u w + 8*D ∧ 2*spread h u w ≤ h+z+8*D

theorem amb_cost (h D : ℕ) (u : Node) (w : Signal) :
    ((range h).filter (ambiguous h D u w)).card ≤ 16*D := by
  let b := 2*spread h u w
  have hs : (range h).filter (ambiguous h D u w) ⊆ Ico (b - (h+8*D)) (b+8*D-h) := by
    intro z hz
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hz
    apply mem_Ico.mpr
    unfold b
    omega
  refine (card_le_card hs).trans ?_
  rw [Nat.card_Ico]
  omega

theorem menu_cost (hh : 0 < h) (hu : u.1 ≠ 0) :
    ∑ z ∈ range h, (menuAt h z D u w).card ≤ h + 20*D := by
  have he : ∑ z ∈ range h, (labelsAt h z D u w).card = h + 4*D := by
    exact_mod_cast label_cost (D := D) (w := w) hh hu
  have hle (z : ℕ) : (menuAt h z D u w).card ≤ (labelsAt h z D u w).card +
      (if ambiguous h D u w z then 1 else 0) := by
    have hn : 0 < (labelsAt h z D u w).card := by
      apply card_pos.mpr
      refine Nonempty.image ?_ _
      apply nonempty_Icc.mpr
      unfold roundAt
      rw [ite_eq_right hu,ite_eq_right hu]
      exact Int.ediv_le_ediv (by omega) (by omega)
    unfold menuAt
    split
    · rw [card_singleton]; omega
    split
    · omega
    rw [ite_eq_left (by unfold ambiguous; omega)]
    exact card_insert_le _ _
  apply (sum_le_sum (s := range h) (fun z _ => hle z)).trans
  rw [sum_add_distrib,he,sum_boole,Nat.cast_id]
  exact (Nat.add_le_add_left (amb_cost h D u w) _).trans (by omega)

def factor (h l D : ℕ) (u : Node) (w : Signal) : ℝ :=
  if 2*spread h u w + 8*D ≤ h then 1
  else if u.1 = 0 then (2:ℝ)^l else Real.exp (20*D/h)

theorem factor_one (h l D : ℕ) (u : Node) (w : Signal) : 1 ≤ factor h l D u w := by
  unfold factor
  split
  · exact le_rfl
  split
  · exact one_le_pow₀ (by norm_num)
  exact Real.one_le_exp_iff.mpr (by positivity)

theorem average_cost (hh : 0 < h) (hl : 4*D + 2 ≤ 2^l) :
    ∑ z ∈ range h, ((menuAt h z D u w).card : ℝ) ≤ h * factor h l D u w := by
  unfold factor
  split
  · rename_i h0
    have hu (z : ℕ) : menuAt h z D u w = {none} := by
      unfold menuAt
      rw [ite_eq_left (by omega)]
    simp [hu]
  split
  · rename_i hu
    have he (z : ℕ) : (menuAt h z D u w).card ≤ 2^l := by
      have ht : (labelsAt h z D u w).card ≤ 4*D+1 := by
        apply card_image_le.trans
        simp only [Int.card_Icc,roundAt,hu,ite_true]
        omega
      apply le_trans _ hl
      unfold menuAt
      split
      · simp
      split
      · omega
      exact (card_insert_le _ _).trans (by omega)
    simpa using sum_le_sum (s := range h)
      (fun z _ => show ((menuAt h z D u w).card : ℝ) ≤ 2^l by exact_mod_cast he z)
  rename_i hu
  calc
    _ ≤ (h:ℝ) + 20*D := by exact_mod_cast menu_cost (D := D) (w := w) hh hu
    _ ≤ _ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg h))
      rw [mul_add,mul_one,mul_div_cancel₀ _ (by positivity : (h:ℝ) ≠ 0),add_comm]

end ES
