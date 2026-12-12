module

public import UnionClosed040111.Strategy

@[expose] public section

namespace UnionClosed040111
open Finset Real Cert
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α : Type*} [Fintype α]

lemma low_split {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ∃ p : Dist State, recovers x y (fun _ => p) ∧
      p.p (some true)+p.p (some false) = singleRate x y := by
  let z := (1-x)*y+x*(1-y)
  let a := (1-x)*y
  have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hx.2) hy.1
  have hz : a ≤ z := le_add_of_nonneg_right (mul_nonneg hx.1 (sub_nonneg.mpr hy.2))
  have hd : a/z ∈ Set.Icc (0:ℝ) 1 := by
    rcases (ha.trans hz).eq_or_lt with he|hp
    · simp [← he]
    exact ⟨div_nonneg ha hp.le,(div_le_one hp).mpr hz⟩
  let d := coin (a/z) hd
  let r := coin (singleRate x y) (single_mem hx hy)
  refine ⟨splitLaw r d,?_,?_⟩
  · have hh : (1-x*y)*(4/5*r.p true+1/5*r.p true) = z := by
      change (1-x*y)*(4/5*singleRate x y+1/5*singleRate x y) = z
      rw [show 4/5*singleRate x y+1/5*singleRate x y = singleRate x y by ring]
      rcases ((mul_le_of_le_one_left hy.1 hx.2).trans hy.2).eq_or_lt with h|h
      · have hx' : x=1 := by nlinarith [hx.1,hx.2,hy.2]
        have hy' : y=1 := by nlinarith [hy.1,hx.2,hy.2]
        simp [z,hx',hy']
      rw [singleRate,mul_div_cancel₀ _ (sub_pos.mpr h).ne']
      unfold z
      ring
    have hh' : z*d.p true = a := by
      rcases (ha.trans hz).eq_or_lt with he|hp
      · rw [← he,zero_mul]
        linarith
      exact mul_div_cancel₀ _ hp.ne'
    simpa only [ite_self] using recover_split (x := x) (y := y) r d r hh hh'
  · change r.p true*d.p true+r.p true*d.p false = _
    rw [bool_complement]
    change singleRate x y*d.p true+singleRate x y*(1-d.p true) = _
    ring

lemma self_cost (x y : ℝ) (p : Bool → Dist State) : divergenceCost x y p p = 0 := by
  have hh (q : Dist State) : kl q q = 0 := by
    rw [kl,← avg_const q 0]
    apply avg_congr
    intro i hi
    rw [div_self hi.ne',log_one]
  rw [divergenceCost]
  simp only [hh,avg_const,mul_zero]

lemma mix_dirac (X : Dist α) : Dist.mix X Dist.dirac = X := by
  classical
  ext i
  simp [Dist.mix_p,Dist.dirac]

theorem low_strategy (X : Dist α) (f : α → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    {e u : ℝ} (hl : 0 ≤ e) (hr : e ≤ 3/10000)
    (hm : 59889/100000 ≤ avg X f)
    (he : avg X (fun i => binEntropy (f i)) = e)
    (hu : avg (X.prod X) (fun ij => binEntropy (f ij.1*f ij.2)) = u) :
    ∃ P : Policy (α × α), Qualifies X f e u Dist.dirac f P := by
  choose p hp using fun i : α × α => low_split (hf i.1) (hf i.2)
  let l := fun i : α × α => singleRate (f i.1) (f i.2)
  have hv (i j) : universal (outcomeLaw (fun _ => p i) (fun _ => p j)) (B₀ (l i*l j)) := by
    have hh : total (outcomeLaw (fun _ => p i) (fun _ => p j)) = l i*l j := by
      rw [total_outcome,avg_const,(hp i).2,(hp j).2]
    rw [← hh]
    exact fun r h t ht => scalar_posterior r _ h t ht
  let P : Policy (α × α) := {
    actual := fun i _ => p i
    target := fun i _ => p i
    rate := fun i j => B₀ (l i*l j)
    ac := fun _ _ _ h => h
    valid := hv
  }
  refine ⟨P,hf,?_,fun i => (hp i).1,?_⟩
  · intro i
    classical
    simp [avg,Dist.dirac]
  · intro γ _ μ w hw hμ
    have hz : levelCost f P = fun _ => 0 :=
      funext fun _ => self_cost _ _ _
    rw [hz,avg_const,mul_zero,sub_zero]
    simp only [mix_dirac] at hμ
    exact low_average X f hf hm hl hr rfl he hu μ w hw hμ

end
end UnionClosed040111
