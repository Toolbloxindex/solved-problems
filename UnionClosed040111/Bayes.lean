module

public import UnionClosed040111.Projection

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α β γ ι : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]

lemma avg_ext {X Y : Dist α} (h : ∀ f, avg X f = avg Y f) : X = Y := by
  classical
  ext i
  simpa [avg] using h (fun j => if j = i then 1 else 0)

lemma map_joint_base (X : Dist α) (f : α → β) (Y : β → Dist γ) :
    (Dist.jointOfCond X (fun a => Y (f a))).map (fun p => (p.1,f p.2)) =
      Dist.jointOfCond (X.map f) Y := by
  apply avg_ext
  intro g
  rw [avg_map,avg_joint,avg_joint,avg_map]

lemma map_joint_fibre (X : Dist α) (Y : α → Dist β) (f : β → γ) :
    (Dist.jointOfCond X Y).map (fun p => (f p.1,p.2)) =
      Dist.jointOfCond X (fun a => (Y a).map f) := by
  apply avg_ext
  intro g
  rw [avg_map,avg_joint,avg_joint]
  simp only [avg_map]

lemma entropy_joint (X : Dist α) (p : α → Dist β) :
    entropy (Dist.jointOfCond X p) = entropy X + avg X (fun i => entropy (p i)) := by
  rw [entropy,H_chain_rule,Dist.jointOfCond_snd,add_mul]
  congr 1
  unfold H_cond
  rw [Dist.jointOfCond_snd]
  simp only [sum_mul,avg,entropy,mul_assoc]
  refine sum_congr rfl fun i _ => ?_
  rcases (X.nonneg i).eq_or_lt with he|hi
  · rw [← he,zero_mul,zero_mul]
  rw [Dist.jointOfCond_condFst_of_pos _ _ hi]

lemma entropy_chain (X : Dist (α × β)) :
    entropy X = entropy X.snd + avg X.snd (fun b => entropy (X.condFst b)) := by
  simpa only [joint_cond] using entropy_joint X.snd X.condFst

lemma resample_eq (X : Dist (α × β)) :
    X.condIndepCopy = Dist.jointOfCond X.snd (fun b => (X.condFst b).prod (X.condFst b)) := by
  ext ⟨⟨a,c⟩,b⟩
  exact mul_assoc _ _ _

/-- Only the second component is shared. Erasing private information before
conditional sampling gives the same law as erasing it from each sampled copy. -/
theorem private_resample (X : Dist (α × β)) (f : α → γ) :
    X.condIndepCopy.map (fun p => ((f p.1.1,f p.1.2),p.2)) =
      (X.map (fun p => (f p.1,p.2))).condIndepCopy := by
  have hh : (X.map (fun p => (f p.1,p.2))).snd = X.snd := by
    rw [← Dist.map_snd_eq_snd,Dist.map_comp,← Dist.map_snd_eq_snd X]
    rfl
  rw [resample_eq,resample_eq,hh]
  rw [map_joint_fibre _ _ (fun p : α × α => (f p.1,f p.2))]
  simp only [Dist.prod_map,Dist.condFst_map_left]

variable [DecidableEq ι]

def attach (X : Dist α) (t : ι → α → β) (Y : ι → Dist (γ × β)) :=
  Dist.jointOfCond X (fun a => Dist.pi (fun i => (Y i).condFst (t i a)))

theorem simultaneous (X : Dist α) (t : ι → α → β) (Y : ι → Dist (γ × β))
    (h : ∀ i, (Y i).snd = X.map (t i)) :
    (attach X t Y).snd = X ∧
    (∀ i, (attach X t Y).map (fun p => (p.1 i,t i p.2)) = Y i) ∧
    entropy (attach X t Y) = entropy X + ∑ i, (entropy (Y i)-entropy (X.map (t i))) := by
  refine ⟨Dist.jointOfCond_snd _ _,?_,?_⟩
  · intro i
    have hh := congrArg (fun Z : Dist (γ × α) => Z.map (fun p => (p.1,t i p.2)))
      (joint_auxiliary X (fun a j => (Y j).condFst (t j a)) i)
    simp only [Dist.map_comp,Function.comp_def] at hh
    rw [attach,hh,map_joint_base X (t i) (Y i).condFst,← h,joint_cond]
  · have he (i) : entropy (Y i)-entropy (X.map (t i)) =
        avg X (fun a => entropy ((Y i).condFst (t i a))) := by
      rw [entropy_chain (Y i),h,avg_map]
      ring
    rw [attach,entropy_joint]
    simp only [he]
    simp only [entropy,H_pi,sum_mul,avg_sum]

end
end UnionClosed040111

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α β γ δ ι : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ι]

def conditional (X : Dist α) (f : α → β) (g : α → γ) :=
  H_cond (X.map (fun x => (f x,g x))) * log 2

lemma conditional_eq (X : Dist α) (f : α → β) (g : α → γ) :
    conditional X f g = entropy (X.map (fun x => (f x,g x))) - entropy (X.map g) := by
  rw [conditional,H_cond_eq_sub,← Dist.map_snd_eq_snd,Dist.map_comp,sub_mul]
  rfl

lemma conditional_avg (X : Dist α) (f : α → β) (g : α → γ) :
    conditional X f g = avg (X.map g)
      (fun i => entropy ((X.map (fun x => (f x,g x))).condFst i)) := by
  rw [conditional,H_cond,← Dist.map_snd_eq_snd,Dist.map_comp,sum_mul]
  simp only [Function.comp_def,avg,entropy,mul_assoc]

lemma conditional_le {X : Dist α} {f : α → β} {g : α → γ} {h : α → δ}
    (m : γ → δ) (hf : ∀ a, 0 < X.p a → m (g a) = h a) :
    conditional X f g ≤ conditional X f h :=
  mul_le_mul_of_nonneg_right (H_cond_le_of_factor_on_supp ⟨m,hf⟩) (log_nonneg (by norm_num))

lemma entropy_const (X : Dist α) (b : β) : entropy (X.map (fun _ => b)) = 0 := by
  have he : X.map (fun _ => b) = Dist.dirac b := by
    classical
    ext x
    by_cases h : b = x
    · subst x
      simp [Dist.map_p,Dist.dirac,X.sum_eq_one]
    · simp [Dist.map_p,Dist.dirac,h,Ne.symm h]
  rw [he,entropy,H_dirac,zero_mul]

variable [DecidableEq ι] {n : ℕ}

def mask (e : ι ≃ Fin n) (d : β) (k : ℕ) (w : ι → β) : ι → β :=
  fun i => if (e i).val < k then w i else d

def past (e : ι ≃ Fin n) (d : β) (i : ι) (w : ι → β) := mask e d (e i).val w

lemma mask_step (X : Dist α) (e : ι ≃ Fin n) (d : β) (f : α → ι → β) (i : ι) :
    entropy (X.map (fun a => mask e d ((e i).val+1) (f a))) =
      entropy (X.map (fun a => (f a i,past e d i (f a)))) := by
  unfold entropy
  congr 1
  apply H_map_eq_of_determine_on_supp
  · refine ⟨fun w => (w i,past e d i w), fun a _ => ?_⟩
    refine Prod.ext (by simp [mask]) ?_
    funext j
    by_cases h : (e j).val < (e i).val
    · simp [past,mask,h,show (e j).val < (e i).val+1 by omega]
    · simp [past,mask,h]
  · refine ⟨fun p j => if j=i then p.1 else p.2 j,fun a _ => ?_⟩
    funext j
    by_cases h : j=i
    · simp [h,mask]
    have hn : (e j).val ≠ (e i).val := fun he => h (e.injective (Fin.ext he))
    simp [past,mask,h,show (e j).val < (e i).val+1 ↔ (e j).val < (e i).val by omega]

/-- Chain rule along any enumeration, using full-length masked prefixes. -/
theorem word_chain (X : Dist α) (e : ι ≃ Fin n) (d : β) (f : α → ι → β) :
    entropy (X.map f) = ∑ i, conditional X (fun a => f a i) (fun a => past e d i (f a)) := by
  let G := fun k => entropy (X.map (fun a => mask e d k (f a)))
  have hz : G 0 = 0 := by
    have hh : (fun a => mask e d 0 (f a)) = fun _ => fun _ => d := by
      funext a i
      simp [mask]
    unfold G
    rw [hh,entropy_const]
  have hn : G n = entropy (X.map f) := by
    have hh : (fun a => mask e d n (f a)) = f := by
      funext a i
      simp [mask,(e i).isLt]
    unfold G
    rw [hh]
  have ht : ∑ j : Fin n, (G (j.val+1)-G j.val) = G n - G 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => G (j+1)-G j),sum_range_sub]
  rw [← hn,← sub_zero (G n),← hz,← ht,← Equiv.sum_comp e]
  apply sum_congr rfl
  intro i _
  unfold G
  rw [mask_step,conditional_eq]
  rfl

end
end UnionClosed040111
