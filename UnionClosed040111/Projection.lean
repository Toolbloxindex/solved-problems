module

public import UnionClosed040111.Posterior
public import UnionClosed040111.Decoupling

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma joint_cond (X : Dist (α × β)) :
    Dist.jointOfCond X.snd X.condFst = X := by
  ext ⟨a,b⟩
  exact X.mul_condFst_p a b

lemma avg_cond (X : Dist (α × β)) (f : α × β → ℝ) :
    avg X f = avg X.snd (fun b => avg (X.condFst b) (fun a => f (a,b))) := by
  simpa only [joint_cond] using avg_joint X.snd X.condFst f

lemma avg_mono_supp (X : Dist α) {f g : α → ℝ} (h : ∀ a, 0 < X.p a → f a ≤ g a) :
    avg X f ≤ avg X g := by
  apply sum_le_sum
  intro i _
  rcases (X.nonneg i).eq_or_lt with he|ha
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (h i ha) ha.le

lemma AbsCont.snd {X Y : Dist (α × β)} (h : AbsCont X Y) : AbsCont X.snd Y.snd := by
  simpa only [Dist.map_snd_eq_snd] using h.push Prod.snd

lemma AbsCont.cond {X Y : Dist (α × β)} (h : AbsCont X Y) {b : β} (hb : 0 < X.snd.p b) :
    AbsCont (X.condFst b) (Y.condFst b) := by
  intro a ha
  have hp := mul_pos hb ha
  rw [Dist.mul_condFst_p] at hp
  rw [Dist.condFst_p_of_pos (h.snd b hb)]
  exact div_pos (h _ hp) (h.snd b hb)

theorem kl_chain {X Y : Dist (α × β)} (h : AbsCont X Y) :
    kl X Y = kl X.snd Y.snd + avg X.snd (fun b => kl (X.condFst b) (Y.condFst b)) := by
  rw [kl,avg_cond,kl,← avg_add]
  apply avg_congr
  intro b hb
  rw [kl,← avg_const (X.condFst b) (log (X.snd.p b / Y.snd.p b)),← avg_add]
  apply avg_congr
  intro a ha
  rw [← X.mul_condFst_p a b,← Y.mul_condFst_p a b,mul_div_mul_comm,
    log_mul (div_ne_zero hb.ne' (h.snd b hb).ne') (div_ne_zero ha.ne' (h.cond hb a ha).ne')]

theorem concave_entropy (X : Dist α) (Y : α → Dist β) :
    avg X (fun a => entropy (Y a)) ≤ entropy (Dist.mix X Y) := by
  simp only [avg,entropy,← mul_assoc,← sum_mul]
  exact mul_le_mul_of_nonneg_right (H_mix_ge X Y) (log_nonneg (by norm_num))

lemma fixed_mix (X : Dist (Outcome × β)) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (j : Fin 4) :
    avg X.snd (fun b => binEntropy (t+(1-t)*(X.condFst b).p (some j))) ≤
      binEntropy (t+(1-t)*X.fst.p (some j)) := by
  let d := fun b => (mixture t ht (X.condFst b)).map (bit j)
  have he (b) : (d b).p true = t+(1-t)*(X.condFst b).p (some j) := bit_prob _ _
  have hm : (Dist.mix X.snd d).p true = t+(1-t)*X.fst.p (some j) := by
    change avg X.snd (fun b => (d b).p true) = _
    simp only [he,avg_add,avg_const,avg_mul]
    rw [avg,Dist.sum_condFst_p]
  have h := concave_entropy X.snd d
  simp only [entropy_bool,he,hm] at h
  exact h

lemma avg_sum (X : Dist α) (f : α → β → ℝ) :
    avg X (fun a => ∑ i, f a i) = ∑ i, avg X (fun a => f a i) := by
  simp only [avg,mul_sum]
  exact sum_comm

/-- Eliminate private nodes while keeping the union mixing parameter fixed.
Only the reference conditional laws are specified. The actual law may correlate
the two nodes with the shared label. -/
theorem conditional_post (X Y : Dist (Outcome × β)) (h : AbsCont X Y)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (B : β → ℝ)
    (hp : ∀ b, 0 < Y.snd.p b → ∀ r, AbsCont r (Y.condFst b) → post t r (Y.condFst b) (B b)) :
    4*(1-t)*avg X.snd B ≤ (∑ j : Fin 4, binEntropy (t+(1-t)*X.fst.p (some j))) -
      3*binEntropy t + 3*(1-t)*kl X Y := by
  unfold post at hp
  have hh := avg_mono_supp X.snd fun b hb => hp b (h.snd b hb) _ (h.cond hb)
  rw [avg_mul,avg_add,avg_sub,avg_sum,avg_const,avg_mul] at hh
  rw [kl_chain h]
  exact hh.trans (add_le_add (sub_le_sub (sum_le_sum fun j _ => fixed_mix X t ht j) le_rfl)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (kl_nonneg h.snd))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2))))

end
end UnionClosed040111
