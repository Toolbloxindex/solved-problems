module

public import UnionClosed040111.Bayes

@[expose] public section

namespace UnionClosed040111
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma rename_shared (D : Dist (α × β)) (e : β ≃ γ) :
    (D.map (fun p => (p.1,e p.2))).condIndepCopy =
      D.condIndepCopy.map (fun p => (p.1,e p.2)) := by
  let E := D.map (fun p => (p.1,e p.2))
  have hs : E.snd = D.snd.map e := by
    unfold E
    rw [← Dist.map_snd_eq_snd,← Dist.map_snd_eq_snd D,Dist.map_comp,Dist.map_comp]
    rfl
  change E.condIndepCopy = _
  rw [resample_eq,resample_eq,hs,← map_joint_base D.snd e (fun b =>
    (E.condFst b).prod (E.condFst b))]
  simp only [E,Dist.condFst_map_equiv_right]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def renameWord (e : ι ≃ κ) : Word ι ≃ Word κ where
  toFun w i := w (e.symm i)
  invFun v j := v (e j)
  left_inv w := funext (fun i => by simp)
  right_inv w := funext (fun i => by simp)

def renamePair (e : ι ≃ κ) := (renameWord e).prodCongr (renameWord e)

def renameLaw (e : ι ≃ κ) (μ : Dist (Pair ι × Word ι)) :=
  μ.map (fun p => (renamePair e p.1,renameWord e p.2))

lemma rename_common (e : ι ≃ κ) (μ : Dist (Pair ι × Word ι)) :
    shared (renameLaw e μ) = ((shared μ).map (fun p => (renamePair e p.1,p.2))).map
      (fun p => (p.1,renamePair e p.2)) := by
  simp only [shared,renameLaw,Dist.map_comp]
  rfl

lemma rename_return (e : ι ≃ κ) (μ : Dist (Pair ι × Word ι)) (a b : Bool) :
    returned (renameLaw e μ) a b = (returned μ a b).map (renameWord e) := by
  rw [returned,rename_common,rename_shared,← private_resample,returned]
  simp only [Dist.map_comp]
  cases a <;> cases b <;> rfl

theorem rename_gain (e : ι ≃ κ) (X : Dist (Word ι)) (h : labelledGain X) :
    labelledGain (X.map (renameWord e)) := by
  obtain ⟨μ,hm,hg⟩ := h
  refine ⟨renameLaw e μ,?_,?_⟩
  · rw [← Dist.prod_map,← hm,renameLaw,← Dist.map_fst_eq_fst,← Dist.map_fst_eq_fst μ,
      Dist.map_comp,Dist.map_comp]
    rfl
  · have hh : ((X.map (renameWord e)).prod (X.map (renameWord e))).map join =
        ((X.prod X).map join).map (renameWord e) := by
      rw [← Dist.prod_map,Dist.map_comp,Dist.map_comp]
      rfl
    simp only [hh,rename_return,H_map_equiv]
    exact hg

/-- Transport the assertion along an enumeration, including the shared conditioning law. -/
theorem reindex_labelled (e : ι ≃ κ) (h : LabelledInequality κ) : LabelledInequality ι := by
  intro X hm
  have hh := h (X.map (renameWord e)) (by
    intro i
    rw [Dist.map_comp]
    exact hm (e.symm i))
  have hf := rename_gain e.symm _ hh
  have he : (X.map (renameWord e)).map (renameWord e.symm) = X := by
    rw [Dist.map_comp]
    have hi : (renameWord e.symm) ∘ (renameWord e) = id := by
      funext w i
      simp [renameWord]
    rw [hi,Dist.map_id]
  exact he ▸ hf

end
end UnionClosed040111
