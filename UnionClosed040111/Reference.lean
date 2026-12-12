module

public import UnionClosed040111.Lifting

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

variable {α β γ ι : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]

theorem avg_joint (w : Dist ι) (p : ι → Dist α) (f : α × ι → ℝ) :
    avg (Dist.jointOfCond w p) f = avg w (fun i => avg (p i) (fun x => f (x,i))) := by
  simp only [avg, Fintype.sum_prod_type_right, Dist.jointOfCond, mul_assoc, mul_sum]

lemma avg_fst (X : Dist (α × β)) (f : α → ℝ) :
    avg X.fst f = avg X (fun x => f x.1) := by
  rw [← Dist.map_fst_eq_fst, avg_map]

lemma avg_snd (X : Dist (α × β)) (f : β → ℝ) :
    avg X.snd f = avg X (fun x => f x.2) := by
  rw [← Dist.map_snd_eq_snd, avg_map]

lemma avg_const (X : Dist α) (c : ℝ) : avg X (fun _ => c) = c := by
  rw [avg,← sum_mul,X.sum_eq_one,one_mul]

/-- Attaching the same kernel to both laws preserves divergence even when it has zeros. -/
theorem kl_attach (X Y : Dist ι) (p : ι → Dist α) :
    kl (Dist.jointOfCond X p) (Dist.jointOfCond Y p) = kl X Y := by
  unfold kl
  rw [avg_joint]
  apply avg_congr
  intro i _
  rw [← avg_const (p i) (log (X.p i / Y.p i))]
  apply avg_congr
  intro a ha
  change log ((X.p i * (p i).p a) / (Y.p i * (p i).p a)) = _
  rw [mul_div_mul_right _ _ ha.ne']

def twoCopyRef (base : Dist β) (i j : β → ι) (p : ι → Dist α) :=
  Dist.jointOfCond base (fun b => (p (i b)).prod (p (j b)))

/-- The state b can include the past, union bit, shared label and both private nodes.
The indices i b and j b select the two local reference rows. -/
theorem augmented_change (base : Dist β) (i j : β → ι) (p ρ : ι → Dist α)
    (w : Dist ι) (X : Dist ((α × α) × β))
    (h1 : X.map (fun x => (x.1.1,i x.2)) = Dist.jointOfCond w p)
    (h2 : X.map (fun x => (x.1.2,j x.2)) = Dist.jointOfCond w p)
    (h : AbsCont X (twoCopyRef base i j p)) (hρ : AbsCont X (twoCopyRef base i j ρ)) :
    kl X (twoCopyRef base i j ρ) =
      kl X (twoCopyRef base i j p) + 2 * avg w (fun a => kl (p a) (ρ a)) := by
  let f := fun a : α × ι => log ((p a.2).p a.1 / (ρ a.2).p a.1)
  have he : avg (Dist.jointOfCond w p) f = avg w (fun a => kl (p a) (ρ a)) :=
    avg_joint w p f
  rw [kl_change h hρ]
  congr 1
  calc
    _ = avg X (fun x => f (x.1.1,i x.2) + f (x.1.2,j x.2)) := by
      apply avg_congr
      rintro ⟨⟨a,c⟩,b⟩ hx
      have hp := (h _ hx).ne'
      have hq := (hρ _ hx).ne'
      change base.p b * ((p (i b)).p a * (p (j b)).p c) ≠ 0 at hp
      change base.p b * ((ρ (i b)).p a * (ρ (j b)).p c) ≠ 0 at hq
      have hb := left_ne_zero_of_mul hp
      have hm := right_ne_zero_of_mul hp
      have hn := right_ne_zero_of_mul hq
      change log (base.p b * ((p (i b)).p a * (p (j b)).p c) /
        (base.p b * ((ρ (i b)).p a * (ρ (j b)).p c))) =
        log ((p (i b)).p a / (ρ (i b)).p a) + log ((p (j b)).p c / (ρ (j b)).p c)
      rw [mul_div_mul_left _ _ hb, mul_div_mul_comm,
        log_mul (div_ne_zero (left_ne_zero_of_mul hm) (left_ne_zero_of_mul hn))
          (div_ne_zero (right_ne_zero_of_mul hm) (right_ne_zero_of_mul hn))]
    _ = _ := by
      rw [avg_add, ← avg_map X (fun x => (x.1.1,i x.2)) f,
        ← avg_map X (fun x => (x.1.2,j x.2)) f, h1, h2, he, two_mul]

/-- One step in the simultaneous attachment of independent auxiliary data given a word. -/
theorem joint_auxiliary (X : Dist α) (p : α → ι → Dist β) [DecidableEq ι] (i : ι) :
    (Dist.jointOfCond X (fun a => Dist.pi (p a))).map
      (fun z => (z.1 i, z.2)) = Dist.jointOfCond X (fun a => p a i) := by
  classical
  ext ⟨b,a⟩
  rw [Dist.map_p, sum_filter, Fintype.sum_prod_type_right, sum_eq_single a]
  · have hh := congrArg (fun d : Dist β => d.p b) (Dist.pi_map_eval (p a) i)
    simp only [Dist.map_p, sum_filter] at hh
    change _ = X.p a * (p a i).p b
    rw [← hh, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    simp [Dist.jointOfCond]
  · intro a' _ ha'
    simp [ha']
  · simp

theorem shared_information (μ : Dist (α × β)) :
    2 * entropy μ - entropy μ.condIndepCopy = entropy μ.snd := by
  unfold entropy
  rw [H_condIndepCopy]
  ring

theorem shared_chain {n : ℕ} (μ : Dist (α × (β × γ)))
    (u v l σ r : Fin n → ℝ)
    (hs : entropy μ = ∑ i, (u i + l i + σ i))
    (hj : entropy μ.condIndepCopy = ∑ i, (v i + l i + 2*σ i - r i))
    (hl : entropy μ.snd.snd ≤ ∑ i, l i) :
    entropy μ.snd = ∑ i, (2*u i - v i + l i + r i) ∧
    (∑ i, (2*u i - v i + r i)) ≤ entropy μ.snd.fst := by
  have he : entropy μ.snd = ∑ i, (2*u i - v i + l i + r i) := by
    rw [← shared_information, hs, hj, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  refine ⟨he,?_⟩
  have hh : entropy μ.snd ≤ entropy μ.snd.fst + entropy μ.snd.snd := by
    unfold entropy
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (H_le_fst_add_snd _) (log_pos (by norm_num)).le
  simp only [sum_add_distrib] at he ⊢
  linarith

end
end UnionClosed040111
