module

public import UnionClosed040111.Projection

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma mass_avg (X : Dist α) (f : α → β) [DecidableEq β] (b : β) :
    (X.map f).p b = avg X (fun a => if f a = b then 1 else 0) := by
  have hh := avg_map X f (fun a => if a = b then 1 else 0)
  rw [← hh]
  simp [avg]

def omitBit (F : α → Outcome × β) (j : Fin 4) (p : α × Bool) :=
  if p.2 then decide ((F p.1).1 = some j) else true

lemma omitted_prob (X : Dist (α × Bool)) (F : α → Outcome × β) (j : Fin 4) :
    (X.map (omitBit F j)).p true =
      X.snd.p false + (1-X.snd.p false)*((X.condFst true).map F).fst.p (some j) := by
  have he : 1-X.snd.p false = X.snd.p true := by rw [bool_complement]; ring
  rw [mass_avg,avg_cond,← Dist.map_fst_eq_fst,Dist.map_comp,mass_avg,he]
  rw [avg,Fintype.sum_bool]
  simp only [omitBit,Function.comp_apply,Bool.false_eq_true,↓reduceIte,
    decide_eq_true_eq,avg_const,mul_one,add_comm]

def reward (F : α → Outcome × β) (B : β → ℝ) (p : α × Bool) :=
  if p.2 then B (F p.1).2 else 0

lemma reward_eq (X : Dist (α × Bool)) (F : α → Outcome × β) (B : β → ℝ) :
    avg X (reward F B) = X.snd.p true * avg ((X.condFst true).map F).snd B := by
  rw [avg_cond,avg_snd ((X.condFst true).map F) B,avg_map,avg,Fintype.sum_bool]
  simp only [reward,Bool.false_eq_true,↓reduceIte,avg_const,mul_zero,add_zero]

theorem local_posterior (X : Dist (α × Bool)) (Y : Bool → Dist α)
    (F : α → Outcome × β) (B : β → ℝ)
    (h : ∀ a, 0 < X.snd.p a → AbsCont (X.condFst a) (Y a))
    (hp : ∀ b, 0 < ((Y true).map F).snd.p b → ∀ r,
      AbsCont r (((Y true).map F).condFst b) → ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 →
      post t r (((Y true).map F).condFst b) (B b)) :
    3*entropy X.snd + 4*avg X (reward F B) ≤
      (∑ j, entropy (X.map (omitBit F j))) +
        3*avg X.snd (fun a => kl (X.condFst a) (Y a)) := by
  let t := X.snd.p false
  have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨X.snd.nonneg _,X.snd.p_le_one _⟩
  have he : X.snd.p true = 1-t := by unfold t; rw [bool_complement]; ring
  have hm : entropy X.snd = binEntropy t := by
    rw [entropy_bool,he,binEntropy_one_sub]
  have hn : 0 ≤ X.snd.p false * kl (X.condFst false) (Y false) := by
    rcases (X.snd.nonneg false).eq_or_lt with hh|hh
    · rw [← hh,zero_mul]
    exact mul_nonneg hh.le (kl_nonneg (h false hh))
  rw [hm,reward_eq]
  conv_rhs => rhs; rhs; rw [avg,Fintype.sum_bool]
  simp only [entropy_bool,omitted_prob]
  change 3*binEntropy t + 4*(X.snd.p true * _) ≤
    (∑ j, binEntropy (t+(1-t)*((X.condFst true).map F).fst.p (some j))) + _
  rw [he]
  rcases ht.2.eq_or_lt with h1|h1
  · simp only [h1,sub_self,zero_mul,add_zero,binEntropy_one,mul_zero,sum_const_zero,zero_add]
    linarith
  have hac := h true (by rw [he]; exact sub_pos.mpr h1)
  have hc := conditional_post _ _ (hac.push F) t ht B (fun b hb r hr => hp b hb r hr t ht)
  have hk := mul_le_mul_of_nonneg_left (kl_project hac F) (sub_nonneg.mpr ht.2)
  linarith only [hn,hc,hk]

end
end UnionClosed040111
