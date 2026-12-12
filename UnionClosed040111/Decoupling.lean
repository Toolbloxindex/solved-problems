module

public import UnionClosed040111.Reference
public import UnionClosed040111.Grid

@[expose] public section

namespace UnionClosed040111
open Finset Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
variable {α β : Type*} [Fintype α] [Fintype β]

lemma avg_sub (X : Dist α) (f g : α → ℝ) :
    avg X (fun x => f x - g x) = avg X f - avg X g := by
  simp only [avg,mul_sub,sum_sub_distrib]

lemma avg_separate (X : Dist α) (Y : Dist β) (f : α → ℝ) (g : β → ℝ) :
    avg (X.prod Y) (fun p => f p.1 * g p.2) = avg X f * avg Y g := by
  simp only [avg,Fintype.sum_prod_type,Dist.prod_p,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

lemma avg_separate_rev (X : Dist α) (Y : Dist β) (f : α → ℝ) (g : β → ℝ) :
    avg (X.prod Y) (fun p => g p.2 * f p.1) = avg Y g * avg X f := by
  rw [mul_comm, ← avg_separate]
  apply avg_congr
  intros
  ring

lemma avg_prod_fst (X : Dist α) (Y : Dist β) (f : α → ℝ) :
    avg (X.prod Y) (fun p => f p.1) = avg X f := by
  rw [← avg_fst,Dist.prod_fst]

lemma avg_prod_snd (X : Dist α) (Y : Dist β) (f : β → ℝ) :
    avg (X.prod Y) (fun p => f p.2) = avg Y f := by
  rw [← avg_snd,Dist.prod_snd]

lemma avg_positive (X : Dist α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg X f :=
  sum_nonneg fun a _ => mul_nonneg (X.nonneg a) (h a)

theorem product_potential (X : Dist α) (f g : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hg : 0 ≤ avg X g) :
    0 ≤ avg (X.prod X) (fun p => f p.1*g p.2) ∧
    0 ≤ avg (X.prod X) (fun p => f p.2*g p.1) := by
  rw [avg_separate, avg_separate_rev]
  exact ⟨mul_nonneg (avg_positive X hf) hg, mul_nonneg (avg_positive X hf) hg⟩

open Cert

theorem grid_average (b : Band) (X : Dist α) (x : α → ℕ) (K : α × α → ℝ) (e : ℝ)
    (hmean : 59889/100000 ≤ avg X (fun i => coord (x i)))
    (hl : b.lo/(N:ℝ) ≤ e) (hr : e ≤ b.hi/(N:ℝ))
    (hlo : avg X (fun i => lower (x i)) ≤ e) (hup : e ≤ avg X (fun i => upper (x i)))
    (hk : ∀ i j, (1+1/10000000)*(upper (x i)+upper (x j))/2 +
      potential b (x i) (x j) + potential b (x j) (x i) ≤ K (i,j)) :
    (1+1/10000000)*e ≤ avg (X.prod X) K := by
  have hn (k : ℕ) (i : α) : 0 ≤ mult (x i) k :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ha := product_potential X _ (fun j => coord (x j) - 59889/100000) (hn 1)
    (by rw [avg_sub,avg_const]; exact sub_nonneg.mpr hmean)
  have hb := product_potential X _ (fun j => upper (x j) - b.lo/(N:ℝ)) (hn 2)
    (by rw [avg_sub,avg_const]; exact sub_nonneg.mpr (hl.trans hup))
  have hd := product_potential X _ (fun j => b.hi/(N:ℝ) - lower (x j)) (hn 3)
    (by rw [avg_sub,avg_const]; exact sub_nonneg.mpr (hlo.trans hr))
  let p := fun ij : α × α => potential b (x ij.1) (x ij.2)
  have hp : 0 ≤ avg (X.prod X) p := by
    unfold p potential
    rw [avg_add,avg_add]
    exact add_nonneg (add_nonneg ha.1 hb.1) hd.1
  have hq : 0 ≤ avg (X.prod X) (fun ij => p ij.swap) := by
    unfold p potential
    rw [avg_add,avg_add]
    exact add_nonneg (add_nonneg ha.2 hb.2) hd.2
  have he : avg (X.prod X) (fun ij => ((1+1/10000000)/2) *
      (upper (x ij.1) + upper (x ij.2)) + p ij + p ij.swap) ≤ avg (X.prod X) K := by
    apply avg_mono
    rintro ⟨i,j⟩
    rw [div_mul_eq_mul_div]
    exact hk i j
  rw [avg_add,avg_add,avg_mul,avg_add,avg_prod_fst X X (fun i => upper (x i)),
    avg_prod_snd X X (fun i => upper (x i))] at he
  linarith

theorem decouple (μ : Dist (α × β)) (f v : α → β → ℝ) (w : β → ℝ)
    (hw : ∀ b, 0 ≤ w b) :
    avg μ (fun p => w p.2 * v p.1 p.2) ≤
      avg μ.condIndepCopy (fun p => w p.2 *
        ((v p.1.1 p.2 + v p.1.2 p.2)/2 + f p.1.1 p.2 * f p.1.2 p.2)) := by
  let g := fun p : α × β => w p.2 * v p.1 p.2
  have he := (square_decoupling μ f w hw).2
  have hl : avg μ.condIndepCopy (fun p => g (p.1.1,p.2)) = avg μ g := by
    rw [← avg_map μ.condIndepCopy (fun p => (p.1.1,p.2)) g,Dist.condIndepCopy_map_fst]
  have hr : avg μ.condIndepCopy (fun p => g (p.1.2,p.2)) = avg μ g := by
    rw [← avg_map μ.condIndepCopy (fun p => (p.1.2,p.2)) g,Dist.condIndepCopy_map_snd]
  calc
    _ ≤ 1/2*(avg μ.condIndepCopy (fun p => g (p.1.1,p.2)) +
          avg μ.condIndepCopy (fun p => g (p.1.2,p.2))) +
        avg μ.condIndepCopy (fun p => w p.2*(f p.1.1 p.2*f p.1.2 p.2)) := by
      change avg μ g ≤ _
      linarith
    _ = _ := by
      rw [← avg_add,← avg_mul,← avg_add]
      apply avg_congr
      intro p _
      unfold g
      ring

end
end UnionClosed040111
