module

public import ErdosSzekeresFourthRoot.Recursion

/-! Finite averages over subsets. Independence follows by swapping coordinates
between two copies of the same word space. -/

@[expose] public section
noncomputable section
namespace ES
open Finset
open scoped Classical

abbrev Bits := Finset ℕ
abbrev Random := Bits → ℝ
def mean (m : ℕ) (f : Random) := (∑ s ∈ Words m, f s) / (2:ℝ)^m

variable {m i : ℕ} {f g : Random} {s t : Bits}

theorem mean_mono (h : ∀ s ∈ Words m, f s ≤ g s) : mean m f ≤ mean m g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem mean_const (m : ℕ) (x : ℝ) : mean m (fun _ => x) = x := by
  simp [mean,Words]

theorem mean_add (m : ℕ) (f g : Random) :
    mean m (fun s => f s + g s) = mean m f + mean m g := by
  rw [mean,mean,mean,sum_add_distrib,add_div]

theorem mean_mul (m : ℕ) (x : ℝ) (f : Random) :
    mean m (fun s => x * f s) = x * mean m f := by
  rw [mean,mean,← mul_sum,mul_div_assoc]

theorem mean_sum {β : Type} (m : ℕ) (I : Finset β) (f : β → Random) :
    mean m (fun s => ∑ i ∈ I, f i s) = ∑ i ∈ I, mean m (f i) := by
  simp only [mean]
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  simp only [div_eq_mul_inv]

theorem mean_one_le {u : Random} (h : ∀ s ∈ Words m, 1 ≤ u s) : 1 ≤ mean m u :=
  (mean_const m 1).symm.trans_le (mean_mono h)

theorem mean_Cauchy (m : ℕ) (f g : Random) :
    mean m (fun s => f s * g s) ^ 2 ≤ mean m (fun s => f s ^ 2) * mean m (fun s => g s ^ 2) := by
  unfold mean
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)

def flipAt (i : ℕ) (s : Bits) : Bits := if i ∈ s then s.erase i else insert i s

theorem flip_invol (i : ℕ) (s : Bits) : flipAt i (flipAt i s) = s := by
  by_cases h : i ∈ s <;> simp [flipAt,h]

theorem mean_flip (hi : i < m) (f : Random) :
    mean m (fun s => f (flipAt i s)) = mean m f := by
  have hh (s : Bits) (hs : s ∈ Words m) : flipAt i s ∈ Words m := by
    have := mem_powerset.mp hs
    apply mem_powerset.mpr
    unfold flipAt
    split
    · exact (erase_subset _ _).trans this
    exact insert_subset (mem_range.mpr hi) this
  unfold mean
  congr 1
  exact sum_bij' (fun s _ => flipAt i s) (fun s _ => flipAt i s) hh hh
    (fun s _ => flip_invol i s) (fun s _ => flip_invol i s) (fun _ _ => rfl)

def splice (T s t : Bits) := s ∩ T ∪ t \ T

def Depends (T : Bits) (f : Random) :=
  ∀ s t : Bits, (∀ i ∈ T, i ∈ s ↔ i ∈ t) → f s = f t

theorem mean_independent (T : Bits) (hf : Depends T f)
    (hg : ∀ s t : Bits, (∀ i ∉ T, i ∈ s ↔ i ∈ t) → g s = g t) (m : ℕ) :
    mean m (fun s => f s * g s) = mean m f * mean m g := by
  let R := Words m ×ˢ Words m
  let swap := fun z : Bits × Bits => (splice T z.1 z.2,splice T z.2 z.1)
  have he (z : Bits × Bits) : swap (swap z) = z := by
    apply Prod.ext <;> ext i <;> simp [swap,splice] <;> tauto
  have hm {s t : Bits} (hs : s ∈ Words m) (ht : t ∈ Words m) : splice T s t ∈ Words m :=
    mem_powerset.mpr (union_subset (inter_subset_left.trans (mem_powerset.mp hs))
      (sdiff_subset.trans (mem_powerset.mp ht)))
  have hh (z) (hz : z ∈ R) : swap z ∈ R := by
    obtain ⟨hl,hr⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨hm hl hr,hm hr hl⟩
  have hsum : ∑ z ∈ R, f z.1 * g z.1 = ∑ z ∈ R, f z.1 * g z.2 := by
    refine sum_bij' (fun z _ => swap z) (fun z _ => swap z) hh hh
      (fun z _ => he z) (fun z _ => he z) ?_
    intro z _
    exact congrArg₂ (· * ·) (hf _ _ (by intro i hi; simp [swap,splice,hi]))
      (hg _ _ (by intro i hi; simp [swap,splice,hi]))
  unfold R at hsum
  rw [sum_product,sum_product] at hsum
  simp only [sum_const,nsmul_eq_mul,Words,card_powerset,card_range,Nat.cast_pow,
    Nat.cast_ofNat,← mul_sum] at hsum
  unfold mean Words
  rw [div_mul_div_comm,← mul_div_mul_left _ _ (show (2:ℝ)^m ≠ 0 by positivity)]
  rw [hsum,sum_mul]

theorem mean_prod {β : Type} (m : ℕ) (I : Finset β) (T : β → Bits) (f : β → Random)
    (hdep : ∀ i ∈ I, Depends (T i) (f i))
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (T i) (T j)) :
    mean m (fun s => ∏ i ∈ I, f i s) = ∏ i ∈ I, mean m (f i) := by
  induction I using Finset.induction_on with
  | empty => simp only [prod_empty,mean_const]
  | @insert i I hi ih =>
    simp only [prod_insert hi]
    have hh := insert_subset_iff.mp (Subset.refl (insert i I))
    rw [mean_independent (T i) (hdep i hh.1),ih (fun j hj => hdep j (hh.2 hj))
      (fun j hj k hk => hdis j (hh.2 hj) k (hh.2 hk))]
    intro s t hst
    apply prod_congr rfl
    intro j hj
    apply hdep j (hh.2 hj)
    intro k hk
    exact hst k (fun h => disjoint_left.mp (hdis i hh.1 j (hh.2 hj)
      (by rintro rfl; contradiction)) h hk)

end ES
