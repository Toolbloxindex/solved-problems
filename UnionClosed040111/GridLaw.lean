module

public import UnionClosed040111.Projection
public import UnionClosed040111.Labels

@[expose] public section

namespace UnionClosed040111
open Finset Real Cert
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma avg_mix (X : Dist α) (Y : α → Dist β) (g : β → ℝ) :
    avg (Dist.mix X Y) g = avg X (fun a => avg (Y a) g) := by
  rw [← Dist.jointOfCond_fst,avg_fst,avg_joint]

lemma h_jensen (X : Dist α) (f : α → ℝ) (hf : ∀ a, f a ∈ Set.Icc (0:ℝ) 1) :
    avg X (fun a => binEntropy (f a)) ≤ binEntropy (avg X f) := by
  have hh := concave_entropy X (fun a => coin (f a) (hf a))
  simp only [entropy_bool] at hh
  exact hh

lemma avg_prod (X : Dist α) (Y : Dist β) (g : α × β → ℝ) :
    avg (X.prod Y) g = avg X (fun i => avg Y (fun j => g (i,j))) := by
  simp only [avg,Fintype.sum_prod_type,Dist.prod_p,mul_sum,mul_assoc]

lemma avg_prod_rev (X : Dist α) (Y : Dist β) (g : α × β → ℝ) :
    avg (X.prod Y) g = avg Y (fun j => avg X (fun i => g (i,j))) := by
  simp only [avg,Fintype.sum_prod_type_right,Dist.prod_p,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma mix_product (X : Dist α) (r : α → Dist β) (g : β × β → ℝ) :
    avg ((Dist.mix X r).prod (Dist.mix X r)) g =
      avg (X.prod X) (fun p => avg ((r p.1).prod (r p.2)) g) := by
  rw [avg_prod,avg_mix,avg_prod]
  apply avg_congr
  intro i _
  simp only [avg_mix,avg_prod]
  simp only [avg,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring_nf

def gridNode (b : Band) (i : Fin b.nodes) := node b i

def RoundingLaw (b : Band) (q : ℝ) (R : Dist (Fin b.nodes)) :=
  avg R (fun i => coord (gridNode b i)) = q ∧
  avg R (fun i => lower (gridNode b i)) ≤ binEntropy q ∧
  binEntropy q ≤ avg R (fun i => upper (gridNode b i))

lemma private_law {b : Band} (h : Verified b) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    ∃ R : Dist (Fin b.nodes), RoundingLaw b q R := by
  obtain ⟨i,t,hi,ht,he,hl,hr⟩ := round_forecast h q hq
  let m := fun a : Bool => if a then (⟨i+1,hi⟩ : Fin b.nodes) else ⟨i,by omega⟩
  have hav (g : ℕ → ℝ) : avg ((coin t ht).map m) (fun j => g (gridNode b j)) =
      (1-t)*g (node b i)+t*g (node b (i+1)) := by
    rw [avg_map,avg,Fintype.sum_bool,add_comm]
    rfl
  refine ⟨(coin t ht).map m,?_⟩
  unfold RoundingLaw
  rw [hav coord,hav lower,hav upper]
  exact ⟨he.symm,hl,hr⟩

theorem private_average {b : Band} (h : Verified b) (X : Dist α) (f : α → ℝ)
    (r : α → Dist (Fin b.nodes)) (hr : ∀ i, RoundingLaw b (f i) (r i)) :
    let Y := Dist.mix X r
    let x := fun i => coord (gridNode b i)
    avg Y x = avg X f ∧
    avg Y (fun i => lower (gridNode b i)) ≤ avg X (fun i => binEntropy (f i)) ∧
    avg X (fun i => binEntropy (f i)) ≤ avg Y (fun i => upper (gridNode b i)) ∧
    avg (Y.prod Y) (fun p => binEntropy (x p.1*x p.2)) ≤
      avg (X.prod X) (fun p => binEntropy (f p.1*f p.2)) := by
  dsimp only
  rw [avg_mix,avg_mix,avg_mix,mix_product]
  refine ⟨avg_congr X (fun i _ => (hr i).1),avg_mono X (fun i => (hr i).2.1),
    avg_mono X (fun i => (hr i).2.2),?_⟩
  apply avg_mono
  rintro ⟨i,j⟩
  let x := fun k => coord (gridNode b k)
  have hx (k : Fin b.nodes) : x k ∈ Set.Icc (0:ℝ) 1 := coord_mem h k.isLt
  have hh := h_jensen ((r i).prod (r j)) (fun p => x p.1*x p.2)
    (fun p => ⟨mul_nonneg (hx p.1).1 (hx p.2).1,
      (mul_le_of_le_one_left (hx p.2).1 (hx p.1).2).trans (hx p.2).2⟩)
  rw [avg_separate,(show avg (r i) x = f i from (hr i).1),
    (show avg (r j) x = f j from (hr j).1)] at hh
  exact hh

end
end UnionClosed040111

namespace UnionClosed040111
open Finset Real Cert
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

abbrev Nodes (b : Band) := Fin b.nodes × Fin b.nodes
def prodCoord {b : Band} (p : Nodes b) := coord (gridNode b p.1)*coord (gridNode b p.2)
def gridTarget {b : Band} (p : Nodes b) :=
  (1+1/10000000)*(upper (gridNode b p.1)+upper (gridNode b p.2))/2 +
    potential b (gridNode b p.1) (gridNode b p.2) + potential b (gridNode b p.2) (gridNode b p.1)

theorem high_average {b : Band} (h : Verified b) (X : Dist α) (f : α → ℝ)
    (r : α → Dist (Fin b.nodes)) (hr : ∀ i, RoundingLaw b (f i) (r i))
    {e u : ℝ} (hmean : 59889/100000 ≤ avg X f)
    (hent : avg X (fun i => binEntropy (f i)) = e)
    (hu : avg (X.prod X) (fun ij => binEntropy (f ij.1*f ij.2)) = u)
    (hl : b.lo/(N:ℝ) ≤ e) (hh : e ≤ b.hi/(N:ℝ))
    (v d g : Nodes b → ℝ)
    (hk : ∀ p : Nodes b, gridTarget p ≤ 6/7*binEntropy (prodCoord p) +
      4/7*((1-prodCoord p)*v p-3/2*d p))
    (μ : Dist (β × γ)) (J : β → Nodes b) (w : γ → ℝ) (hw : ∀ c, 0 ≤ w c)
    (hμ : ∀ a : Nodes b → ℝ, avg μ (fun p => w p.2*a (J p.1)) =
      avg ((Dist.mix X r).prod (Dist.mix X r)) (fun p => (1-prodCoord p)*a p)) :
    7/4*(1+1/10000000)*e ≤
      3/2*u - 3/2*avg ((Dist.mix X r).prod (Dist.mix X r)) d +
      avg μ.condIndepCopy (fun p => w p.2*
        ((v (J p.1.1)+v (J p.1.2))/2 + g (J p.1.1)*g (J p.1.2))) := by
  let Y := Dist.mix X r
  have ha := private_average h X f r hr
  rw [hent,hu] at ha
  have hs := grid_average b Y (gridNode b)
    (fun p => 6/7*binEntropy (prodCoord p) + 4/7*((1-prodCoord p)*v p-3/2*d p))
    e (by unfold Y; rw [ha.1]; exact hmean) hl hh ha.2.1 ha.2.2.1 (fun i j => hk (i,j))
  rw [avg_add,avg_mul,avg_mul,avg_sub,avg_mul] at hs
  have hd := decouple μ (fun i _ => g (J i)) (fun i _ => v (J i)) w hw
  rw [hμ v] at hd
  have hb : avg (Y.prod Y) (fun p => binEntropy (prodCoord p)) ≤ u := ha.2.2.2
  unfold Y at hb hs
  linarith

end
end UnionClosed040111
