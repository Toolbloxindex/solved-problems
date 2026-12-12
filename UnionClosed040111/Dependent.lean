module

public import UnionClosed040111.Bayes

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι] [DecidableEq ι]
variable {A : ι → Type} [∀ i, Fintype (A i)] {n : ℕ}

lemma entropy_map_eq (X : Dist α) (f : α → β) (g : β → α)
    (h : ∀ a, 0 < X.p a → g (f a) = a) :
    entropy (X.map f) = entropy X := by
  have hh : H (X.map f) = H (X.map id) := H_map_eq_of_determine_on_supp
    ⟨g,h⟩ ⟨f,fun _ _ => rfl⟩
  rw [Dist.map_id] at hh
  rw [entropy,hh,entropy]

lemma map_almost {X : Dist α} {Y : Dist β} {f : α → β} (hm : X.map f = Y)
    {p : β → Prop} (hp : ∀ b, 0 < Y.p b → p b) (a : α) (ha : 0 < X.p a) : p (f a) :=
  hp _ (hm ▸ map_pos_at X f a ha)

def link (X : Dist α) (t : ι → α → β) (Y : ∀ i, Dist (A i × β)) :=
  Dist.jointOfCond X (fun a => Dist.pi (fun i => (Y i).condFst (t i a)))

theorem link_law (X : Dist α) (t : ι → α → β) (Y : ∀ i, Dist (A i × β))
    (h : ∀ i, (Y i).snd = X.map (t i)) :
    (link X t Y).snd = X ∧
    (∀ i, (link X t Y).map (fun p => (p.1 i,t i p.2)) = Y i) ∧
    entropy (link X t Y) = entropy X + ∑ i, (entropy (Y i)-entropy (X.map (t i))) := by
  refine ⟨Dist.jointOfCond_snd _ _,?_,?_⟩
  · intro i
    have hh := map_joint_fibre X (fun a => Dist.pi (fun j => (Y j).condFst (t j a)))
      (fun z => z i)
    simp only [Dist.pi_map_eval] at hh
    have he := congrArg (fun Z : Dist (A i × α) => Z.map (fun p => (p.1,t i p.2))) hh
    simp only [Dist.map_comp,Function.comp_def] at he
    rw [link,he,map_joint_base X (t i) (Y i).condFst,← h,joint_cond]
  · have he (i) : entropy (Y i)-entropy (X.map (t i)) =
        avg X (fun a => entropy ((Y i).condFst (t i a))) := by
      rw [entropy_chain (Y i),h,avg_map]
      ring
    rw [link,entropy_joint]
    simp only [he]
    simp only [entropy,H_pi,sum_mul,avg_sum]

def cut (e : ι ≃ Fin n) (d : ∀ i, A i) (k : ℕ) (w : ∀ i, A i) : ∀ i, A i :=
  fun i => if (e i).val < k then w i else d i

lemma cut_step (X : Dist α) (e : ι ≃ Fin n) (d : ∀ i, A i) (f : α → ∀ i, A i) (i : ι) :
    entropy (X.map (fun a => cut e d ((e i).val+1) (f a))) =
      entropy (X.map (fun a => (f a i,cut e d (e i).val (f a)))) := by
  unfold entropy
  congr 1
  apply H_map_eq_of_determine_on_supp
  · refine ⟨fun w => (w i,cut e d (e i).val w), fun a _ => ?_⟩
    refine Prod.ext (by simp [cut]) ?_
    funext j
    by_cases h : (e j).val < (e i).val
    · simp [cut,h,show (e j).val < (e i).val+1 by omega]
    · simp [cut,h]
  · refine ⟨fun p => Function.update p.2 i p.1,fun a _ => ?_⟩
    funext j
    by_cases h : j=i
    · subst j; simp [cut]
    have hn : (e j).val ≠ (e i).val := fun he => h (e.injective (Fin.ext he))
    simp [cut,h,show (e j).val < (e i).val+1 ↔ (e j).val < (e i).val by omega]

theorem cut_chain (X : Dist α) (e : ι ≃ Fin n) (d : ∀ i, A i) (f : α → ∀ i, A i) :
    entropy (X.map f) = ∑ i, conditional X (fun a => f a i)
      (fun a => cut e d (e i).val (f a)) := by
  let G := fun k => entropy (X.map (fun a => cut e d k (f a)))
  have hz : G 0 = 0 := by
    have hh : (fun a => cut e d 0 (f a)) = fun _ => d := by
      funext a i
      simp [cut]
    unfold G
    rw [hh,entropy_const]
  have hn : G n = entropy (X.map f) := by
    have hh : (fun a => cut e d n (f a)) = f := by
      funext a i
      simp [cut,(e i).isLt]
    unfold G
    rw [hh]
  have ht : ∑ j : Fin n, (G (j.val+1)-G j.val) = G n - G 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => G (j+1)-G j),sum_range_sub]
  rw [← hn,← sub_zero (G n),← hz,← ht,← Equiv.sum_comp e]
  apply sum_congr rfl
  intro i _
  unfold G
  rw [cut_step,conditional_eq]

end
end UnionClosed040111
