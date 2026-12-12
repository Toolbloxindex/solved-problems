module

public import UnionClosed040111.Plan
public import UnionClosed040111.LowAverage
public import Mathlib.Tactic.Choose

@[expose] public section

namespace UnionClosed040111
open Finset Real Cert
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

def levelCost (x : β → ℝ) (P : Policy (β × β)) (p : β × β) :=
  divergenceCost (x p.1) (x p.2) (P.actual p) (P.target p)

def siteBonus (P : Policy β) (μ : Dist (β × γ)) (w : γ → ℝ) :=
  avg μ.condIndepCopy (fun p => w p.2*P.rate p.1.1 p.1.2)

theorem high_policy {b : Band} (h : Verified b) :
    ∃ (P : Policy (Nodes b)) (v g : Nodes b → ℝ),
      (∀ i : Nodes b, recovers (coord (gridNode b i.1)) (coord (gridNode b i.2)) (P.actual i)) ∧
      (∀ i j, P.rate i j = (v i+v j)/2 + g i*g j) ∧
      (∀ i, gridTarget i ≤ 6/7*binEntropy (prodCoord i) +
        4/7*((1-prodCoord i)*v i-3/2*levelCost (fun j => coord (gridNode b j)) P i)) := by
  choose k e a ha using oriented_policy h
  let P : Policy (Nodes b) := {
    actual := a
    target := fun i => swappedRef h (k i) (e i)
    rate := fun i j => requested (refAt b (k i)) (refAt b (k j))
    ac := fun i => (ha i).1
    valid := fun i j => ref_uniform h (k i) (k j) (e i) (e j)
  }
  exact ⟨P,fun i => score (refAt b (k i)),fun i => feature (refAt b (k i)),
    fun i => (ha i).2.1,fun i j => rfl,fun i => (ha i).2.2⟩

def Qualifies (X : Dist α) (f : α → ℝ) (e u : ℝ)
    (r : α → Dist β) (x : β → ℝ) (P : Policy (β × β)) :=
  (∀ i, x i ∈ Set.Icc (0:ℝ) 1) ∧
  (∀ i, avg (r i) x = f i) ∧
  (∀ j : β × β, recovers (x j.1) (x j.2) (P.actual j)) ∧
  ∀ (γ : Type*) [Fintype γ] (μ : Dist ((β × β) × γ)) (w : γ → ℝ), (∀ c, 0 ≤ w c) →
    (∀ a : β × β → ℝ, avg μ (fun p => w p.2*a p.1) =
      avg ((Dist.mix X r).prod (Dist.mix X r)) (fun p => (1-x p.1*x p.2)*a p)) →
    7/4*(1+1/10000000)*e ≤
      3/2*u - 3/2*avg ((Dist.mix X r).prod (Dist.mix X r)) (levelCost x P) +
        siteBonus P μ w

theorem high_strategy (X : Dist α) (f : α → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    {e u : ℝ} (hl : 3/10000 ≤ e) (hr : e ≤ log 2)
    (hm : 59889/100000 ≤ avg X f)
    (he : avg X (fun i => binEntropy (f i)) = e)
    (hu : avg (X.prod X) (fun ij => binEntropy (f ij.1*f ij.2)) = u) :
    ∃ (b : Band) (r : α → Dist (Fin b.nodes)) (P : Policy (Nodes b)),
      Qualifies X f e u r (fun i => coord (gridNode b i)) P := by
  obtain ⟨b,h,h1,h2⟩ := all_bands e hl hr
  choose r hR using fun i => private_law h (f i) (hf i)
  obtain ⟨P,v,g,ha,hv,hk⟩ := high_policy h
  refine ⟨b,r,P,fun i => coord_mem h i.isLt,fun i => (hR i).1,ha,?_⟩
  intro γ _ μ w hw hμ
  unfold siteBonus
  simp only [hv]
  exact high_average h X f r hR hm he hu h1 h2 v _ g hk μ id w hw hμ

end
end UnionClosed040111
