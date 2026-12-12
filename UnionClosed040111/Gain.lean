module

public import UnionClosed040111.Bayes

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

theorem gain_from_sites (X : Dist (Word ι)) (μ : Dist (Pair ι × Word ι))
    (hμ : μ.fst = X.prod X) (W : Dist (α × Pair ι)) (pair : α → Pair ι)
    (hw : W.map (fun p => (pair p.1,p.2)) = shared μ)
    (e s d l b : ι → ℝ)
    (he : entropy X = ∑ i, e i)
    (hs : entropy W = ∑ i, s i)
    (hd : entropy W.condIndepCopy ≤ ∑ i, d i)
    (hl : entropy W.snd.snd ≤ ∑ i, l i)
    (hb : (∑ i, b i) ≤ ∑ j : Bool, ∑ k : Bool,
      entropy (W.condIndepCopy.map (fun p => join (arm j (pair p.1.1),arm k (pair p.1.2)))))
    (local_gain : ∀ i, 7*(1+1/10000000)*e i ≤ 3*(2*s i-d i-l i) + b i) :
    labelledGain X := by
  have hW : W.snd.fst = (X.prod X).map join := by
    have hh := congrArg (fun Z : Dist (Pair ι × Pair ι) => Z.snd.fst) hw
    simp only [← Dist.map_fst_eq_fst,← Dist.map_snd_eq_snd,Dist.map_comp,shared] at hh
    rw [← hμ]
    simp only [← Dist.map_fst_eq_fst,← Dist.map_snd_eq_snd,Dist.map_comp]
    exact hh
  have hh (j k : Bool) : W.condIndepCopy.map
      (fun p => join (arm j (pair p.1.1),arm k (pair p.1.2))) = returned μ j k := by
    rw [returned,← hw,← private_resample,Dist.map_comp]
    rfl
  simp only [hh] at hb
  have hsum : entropy W.snd ≤ entropy W.snd.fst + entropy W.snd.snd := by
    unfold entropy
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (H_le_fst_add_snd _) (log_nonneg (by norm_num))
  rw [hW,← shared_information,hs] at hsum
  have ht := sum_le_sum (s := univ) (fun i _ => local_gain i)
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib] at ht
  rw [← he] at ht
  have hfinal : 7*(1+1/10000000)*entropy X ≤ 3*entropy ((X.prod X).map join) +
      ∑ j : Bool, ∑ k : Bool, entropy (returned μ j k) := by
    linarith
  refine ⟨μ,hμ,?_⟩
  apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ) < 2))
  simp only [entropy,← sum_mul] at hfinal
  linarith

end
end UnionClosed040111
