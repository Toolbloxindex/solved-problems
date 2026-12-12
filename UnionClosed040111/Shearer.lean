module

public import UnionClosed040111.Lifting

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

def cross (X Y : Dist α) := -avg X fun x => log (Y.p x)

lemma kl_cross {X Y : Dist α} (h : AbsCont X Y) :
    kl X Y = cross X Y - entropy X := by
  rw [kl_eq h, cross]
  ring

lemma cross_prod {X : Dist (α × β)} {A : Dist α} {B : Dist β}
    (h : AbsCont X (A.prod B)) :
    cross X (A.prod B) = cross X.fst A + cross X.snd B := by
  unfold cross
  rw [← Dist.map_fst_eq_fst, ← Dist.map_snd_eq_snd, avg_map, avg_map, ← neg_add, ← avg_add]
  congr 1
  apply avg_congr
  intro p hp
  have ha : 0 < A.p p.1 := by
    simpa using (h p hp).trans_le ((A.prod B).p_le_fst p.1 p.2)
  have hb : 0 < B.p p.2 := by
    simpa using (h p hp).trans_le ((A.prod B).p_le_snd p.1 p.2)
  exact Real.log_mul ha.ne' hb.ne'

lemma AbsCont.left {X : Dist (α × β)} {A : Dist α} {B : Dist β}
    (h : AbsCont X (A.prod B)) : AbsCont X.fst A := by
  simpa only [Dist.map_fst_eq_fst, Dist.prod_fst] using h.push Prod.fst

lemma AbsCont.right {X : Dist (α × β)} {A : Dist α} {B : Dist β}
    (h : AbsCont X (A.prod B)) : AbsCont X.snd B := by
  simpa only [Dist.map_snd_eq_snd, Dist.prod_snd] using h.push Prod.snd

lemma kl_prod_lower {X : Dist (α × β)} {A : Dist α} {B : Dist β}
    (h : AbsCont X (A.prod B)) : kl X.fst A + kl X.snd B ≤ kl X (A.prod B) := by
  rw [kl_cross h, kl_cross h.left, kl_cross h.right, cross_prod h]
  unfold entropy
  linarith [mul_le_mul_of_nonneg_right (H_le_fst_add_snd X)
    (log_pos (by norm_num : (1:ℝ) < 2)).le]

def firstThird (p : (α × β) × γ) := (p.1.1,p.2)
def secondThird (p : (α × β) × γ) := (p.1.2,p.2)

lemma fst_three (A : Dist α) (B : Dist β) (C : Dist γ) :
    ((A.prod B).prod C).map firstThird = A.prod C := by
  simpa only [Dist.map_fst_eq_fst, Dist.prod_fst, Dist.map_id] using!
    (A.prod B).prod_map C Prod.fst id

lemma snd_three (A : Dist α) (B : Dist β) (C : Dist γ) :
    ((A.prod B).prod C).map secondThird = B.prod C := by
  simpa only [Dist.map_snd_eq_snd, Dist.prod_snd, Dist.map_id] using!
    (A.prod B).prod_map C Prod.snd id

lemma kl_submodular {X : Dist ((α × β) × γ)} {A : Dist α} {B : Dist β} {C : Dist γ}
    (h : AbsCont X ((A.prod B).prod C)) :
    kl (X.map firstThird) (A.prod C) + kl (X.map secondThird) (B.prod C) ≤
    kl X ((A.prod B).prod C) + kl X.snd C := by
  have h1 := h.push firstThird
  have h2 := h.push secondThird
  rw [fst_three] at h1
  rw [snd_three] at h2
  rw [kl_cross h1, kl_cross h2, kl_cross h, kl_cross h.right, cross_prod h1, cross_prod h2,
    cross_prod h, cross_prod h.left]
  have e1 : (X.map firstThird).fst = X.fst.fst := by
    simp only [← Dist.map_fst_eq_fst, Dist.map_comp]
    rfl
  have e2 : (X.map secondThird).fst = X.fst.snd := by
    simp only [← Dist.map_fst_eq_fst, ← Dist.map_snd_eq_snd, Dist.map_comp]
    rfl
  have e3 : (X.map firstThird).snd = X.snd := by
    simp only [← Dist.map_snd_eq_snd, Dist.map_comp]
    rfl
  have e4 : (X.map secondThird).snd = X.snd := by
    simp only [← Dist.map_snd_eq_snd, Dist.map_comp]
    rfl
  rw [e1,e2,e3,e4]
  have hs : H X + H X.snd ≤ H (X.map firstThird) + H (X.map secondThird) :=
    H_submodularity X
  unfold entropy
  linarith [mul_le_mul_of_nonneg_right hs (log_pos (by norm_num : (1:ℝ) < 2)).le]

lemma kl_swap {X : Dist (α × β)} {A : Dist α} {B : Dist β}
    (h : AbsCont X (A.prod B)) : kl X.swap (B.prod A) = kl X (A.prod B) := by
  have h' := h.push Prod.swap
  rw [Dist.map_swap_eq_swap, Dist.map_swap_eq_swap, Dist.prod_swap] at h'
  rw [kl_cross h',kl_cross h,cross_prod h',cross_prod h,Dist.swap_fst,Dist.swap_snd,
    add_comm,entropy, H_swap]
  rfl

/-- Shearer's divergence inequality for the four triples omitting each coordinate in turn. -/
theorem shearer_four {X : Dist ((α × β) × (γ × δ))}
    {A : Dist α} {B : Dist β} {C : Dist γ} {D : Dist δ}
    (h : AbsCont X ((A.prod B).prod (C.prod D))) :
    kl (X.map secondThird) (B.prod (C.prod D)) +
    kl (X.map firstThird) (A.prod (C.prod D)) +
    kl (X.swap.map secondThird) (D.prod (A.prod B)) +
    kl (X.swap.map firstThird) (C.prod (A.prod B)) ≤
      3 * kl X ((A.prod B).prod (C.prod D)) := by
  have h' := h.push Prod.swap
  rw [Dist.map_swap_eq_swap, Dist.map_swap_eq_swap, Dist.prod_swap] at h'
  have k := kl_submodular h'
  rw [Dist.swap_snd,kl_swap h] at k
  linarith [kl_submodular h, kl_prod_lower h]

abbrev Trial := (Bool × Bool) × (Bool × Bool)
abbrev Triple := Bool × (Bool × Bool)

def indicators (x : Trial) : Fin 4 → Bool :=
  fun i => match i.val with
  | 0 => x.1.2 && x.2.1 && x.2.2
  | 1 => x.1.1 && x.2.1 && x.2.2
  | 2 => x.2.2 && x.1.1 && x.1.2
  | _ => x.2.1 && x.1.1 && x.1.2

def and3 (x : Triple) := x.1 && x.2.1 && x.2.2

/-- Project each triple to its all-success bit. -/
theorem four_indicators {X : Dist Trial} {A B C D : Dist Bool}
    (h : AbsCont X ((A.prod B).prod (C.prod D))) :
    (∑ j : Fin 4, kl (X.map fun x => indicators x j)
      (((A.prod B).prod (C.prod D)).map fun x => indicators x j)) ≤
    3 * kl X ((A.prod B).prod (C.prod D)) := by
  have h1 := h.push secondThird
  have h2 := h.push firstThird
  have h' := h.push Prod.swap
  rw [Dist.map_swap_eq_swap, Dist.map_swap_eq_swap, Dist.prod_swap] at h'
  have h3 := h'.push secondThird
  have h4 := h'.push firstThird
  rw [snd_three] at h1 h3
  rw [fst_three] at h2 h4
  have k1 := kl_project h1 and3
  have k2 := kl_project h2 and3
  have k3 := kl_project h3 and3
  have k4 := kl_project h4 and3
  have hsum : (∑ j : Fin 4, kl (X.map fun x => indicators x j)
      (((A.prod B).prod (C.prod D)).map fun x => indicators x j)) =
      kl ((X.map secondThird).map and3) ((B.prod (C.prod D)).map and3) +
      kl ((X.map firstThird).map and3) ((A.prod (C.prod D)).map and3) +
      kl ((X.swap.map secondThird).map and3) ((D.prod (A.prod B)).map and3) +
      kl ((X.swap.map firstThird).map and3) ((C.prod (A.prod B)).map and3) := by
    rw [← snd_three A B (C.prod D), ← fst_three A B (C.prod D),
      ← snd_three C D (A.prod B), ← fst_three C D (A.prod B)]
    rw [← Dist.prod_swap (A.prod B) (C.prod D)]
    simp only [← Dist.map_swap_eq_swap, Dist.map_comp, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, add_assoc]
    rfl
  rw [hsum]
  linarith [shearer_four h]

end
end UnionClosed040111
