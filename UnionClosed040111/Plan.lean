module

public import UnionClosed040111.GridLaw
public import UnionClosed040111.PairSpec

@[expose] public section

namespace UnionClosed040111
open Finset Real Cert
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000

lemma kl_inj {α β : Type*} [Fintype α] [Fintype β] {f : α → β} (hf : Function.Injective f)
    (X Y : Dist α) : kl (X.map f) (Y.map f) = kl X Y := by
  rw [kl,avg_map]
  simp only [Dist.map_p_injective _ hf]
  rfl

lemma relabel_cost (x y : ℝ) (p q : Bool → Dist State) (e : Equiv.Perm Bool) :
    divergenceCost x y (relabel e p) (relabel e q) = divergenceCost x y p q := by
  simp only [divergenceCost,relabel,kl_inj (option_inj e)]

def flipArm := Equiv.swap true false

lemma recover_flip {x y : ℝ} {p : Bool → Dist State}
    (h : recovers y x p) : recovers x y (relabel flipArm p) := by
  intro s
  obtain ⟨i,hi⟩ : ∃ i : State, Option.map flipArm i = s := by
    refine ⟨Option.map flipArm s,?_⟩
    cases s <;> simp [flipArm]
  unfold relabel
  rw [← hi,← Dist.mix_map,Dist.map_p_injective _ (option_inj flipArm),mul_comm x y,h]
  rcases i with _|(_|_) <;> simp [stateProb,flipArm,mul_comm]

lemma relabel_id (p : Bool → Dist State) : relabel (Equiv.refl _) p = p := by
  funext b
  rw [relabel,show Option.map (Equiv.refl Bool) = id by funext x; cases x <;> rfl,Dist.map_id]

def gridRef {b : Band} (h : Verified b) (k : Fin b.refs) :=
  reference (refAt b k) (good_of_feasible ((shape_spec h).2.2.2 k k.isLt))

def swappedRef {b : Band} (h : Verified b) (k : Fin b.refs) (e : Equiv.Perm Bool) :=
  relabel e (gridRef h k)

lemma ref_uniform {b : Band} (h : Verified b) (i j : Fin b.refs) (e f : Equiv.Perm Bool) :
    universal (outcomeLaw (swappedRef h i e) (swappedRef h j f))
      (requested (refAt b i) (refAt b j)) := by
  have hh : universal (outcomeLaw (gridRef h i) (gridRef h j))
      (requested (refAt b i) (refAt b j)) := reference_post h i j _ _
  have hu := universal_map hh (indexPerm e f false)
  rw [outcome_perm,ite_eq_right (by decide : ¬ false = true)] at hu
  exact hu

structure Policy (J : Type*) where
  actual : J → Bool → Dist State
  target : J → Bool → Dist State
  rate : J → J → ℝ
  ac : ∀ i l, AbsCont (actual i l) (target i l)
  valid : ∀ i j, universal (outcomeLaw (target i) (target j)) (rate i j)

def threshold {b : Band} (p : Nodes b) (k : Fin b.refs) (d : ℝ) :=
  gridTarget p ≤ 6/7*binEntropy (prodCoord p) +
    4/7*((1-prodCoord p)*score (refAt b k)-3/2*d)

lemma oriented_policy {b : Band} (h : Verified b) (p : Nodes b) :
    ∃ (k : Fin b.refs) (e : Equiv.Perm Bool) (a : Bool → Dist State),
      (∀ l, AbsCont (a l) (swappedRef h k e l)) ∧
      recovers (coord (gridNode b p.1)) (coord (gridNode b p.2)) a ∧
      threshold p k (divergenceCost (coord (gridNode b p.1)) (coord (gridNode b p.2))
        a (swappedRef h k e)) := by
  rcases p with ⟨i,j⟩
  rcases le_total i.val j.val with hle|hle
  · obtain ⟨k,u,hk,hc,ht⟩ := pointwise h i j hle j.isLt
    obtain ⟨hr,a,ha,hs,hd⟩ := grid_split h i.isLt j.isLt hk hc
    refine ⟨⟨k,hk⟩,Equiv.refl _,a,?_,ha,?_⟩
    · rw [swappedRef,relabel_id]
      exact hs
    · rw [swappedRef,relabel_id]
      change threshold (b := b) (i,j) ⟨k,hk⟩ (divergenceCost (coord (node b i)) (coord (node b j)) a (reference (refAt b k) hr))
      rw [hd]
      exact ht
  · obtain ⟨k,u,hk,hc,ht⟩ := pointwise h j i hle i.isLt
    obtain ⟨hr,a,ha,hs,hd⟩ := grid_split h j.isLt i.isLt hk hc
    refine ⟨⟨k,hk⟩,flipArm,relabel flipArm a,fun l => (hs l).push (Option.map flipArm),
      recover_flip ha,?_⟩
    rw [swappedRef,relabel_cost]
    change threshold (b := b) (i,j) ⟨k,hk⟩ (divergenceCost (coord (node b i)) (coord (node b j))
      a (reference (refAt b k) hr))
    have hd' : divergenceCost (coord (node b i)) (coord (node b j)) a (reference (refAt b k) hr)
        = cost (node b j) (node b i) (refAt b k) u := by
      rw [divergenceCost,mul_comm (coord (node b i)),← divergenceCost,hd]
    rw [hd']
    unfold threshold gridTarget prodCoord gridNode
    simp only [mul_comm (coord (node b i))]
    unfold kernel at ht
    linarith

end
end UnionClosed040111
