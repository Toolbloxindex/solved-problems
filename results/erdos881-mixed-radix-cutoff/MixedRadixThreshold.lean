import MixedRadixConstruct
import MixedRadixSource

namespace Erdos881MixedRadix

def PrefixCylinder (base : Nat → Nat) (allowed : Nat → Nat → Prop)
    (chosen : Nat → Nat) (testWidth x : Nat) : Prop :=
  DigitProduct base allowed x ∧ ∀ i < testWidth, digit base 0 x i = chosen i

theorem prefix_cylinder_unbounded (base : Nat → Nat) (allowed : Nat → Nat → Prop)
    (chosen : Nat → Nat) (testWidth : Nat)
    (large : ∀ i, 1 < base i)
    (allowedBound : ∀ i x, allowed i x → x < base i)
    (zeros : ∀ i, allowed i 0) (ones : ∀ i, allowed i 1)
    (inAlphabet : ∀ i < testWidth, allowed i (chosen i)) :
    Unbounded (PrefixCylinder base allowed chosen testWidth) := by
  intro cutoff
  let j := max cutoff testWidth
  let ds := fun i => if i < testWidth then chosen i else if i = j then 1 else 0
  let n := encode base ds 0 (j + 1)
  have ha (i : Nat) : allowed i (ds i) := by
    by_cases hi : i < testWidth
    · simpa [ds, hi] using inAlphabet i hi
    · by_cases hj : i = j
      · simpa only [ds, ite_eq_right hi, ite_eq_left hj] using ones i
      · simpa only [ds, ite_eq_right hi, ite_eq_right hj] using zeros i
  have hread (i : Nat) : digit base 0 n i = if i < j + 1 then ds i else 0 := by
    have hm : ∀ r < j + 1, ds (0 + r) < base (0 + r) := fun _ _ => allowedBound _ _ (ha _)
    simpa [n] using digit_encode base ds 0 (j + 1) i
      (fun r => Nat.zero_lt_of_lt (large r)) hm
  have hjwidth : testWidth ≤ j := Nat.le_max_right ..
  have hj : digit base 0 n j = 1 := by simp [hread, ds, Nat.not_lt.mpr hjwidth]
  have hn : cutoff ≤ n := by
    by_cases hc : cutoff ≤ n
    · exact hc
    · have hd := digit_eq_zero_of_le_width base 0 n j large
        (Nat.le_trans (by omega : n ≤ cutoff) (Nat.le_max_left _ _))
      omega
  refine ⟨n, hn, ⟨?_, ?_⟩⟩
  · intro i
    rw [hread]
    by_cases hi : i < j + 1
    · simpa [hi] using ha i
    · simpa [hi] using zeros i
  · intro i hi
    have h : i < j + 1 := by omega
    simp [hread, hi, h, ds]

def ColumnSupply (k : Nat) (allowed : Nat → Prop) (chosen target quota : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = k ∧ xs.sum = target ∧
    (∀ x ∈ xs, allowed x) ∧ quota ≤ (DigitColumn.mk chosen xs).capacity

theorem prefix_cylinder_deletion_of_large_weights (k : Nat)
    (base : Nat → Nat) (allowed : Nat → Nat → Prop) (chosen weights : Nat → Nat)
    (testWidth : Nat) (large : ∀ i, 1 < base i)
    (allowedBound : ∀ i x, allowed i x → x < base i)
    (zeros : ∀ i, allowed i 0) (ones : ∀ i, allowed i 1)
    (inAlphabet : ∀ i < testWidth, allowed i (chosen i))
    (columnSupply : ∀ i t, t < base i → ColumnSupply k (allowed i) (chosen i) t (weights i))
    (big : k ≤ rowSum (fun i : Fin testWidth => weights i)) :
    Unbounded (PrefixCylinder base allowed chosen testWidth) ∧
    ExactBasis (fun x => DigitProduct base allowed x ∧
      ¬ PrefixCylinder base allowed chosen testWidth x) k := by
  refine ⟨prefix_cylinder_unbounded base allowed chosen testWidth large allowedBound
    zeros ones inAlphabet, ⟨0, ?_⟩⟩
  intro n _
  have hp (i : Nat) : digit base 0 n i < base i := by
    simpa using digit_lt_base base 0 n i (fun r => Nat.zero_lt_of_lt (large r))
  have supply (i : Nat) := columnSupply i (digit base 0 n i) (hp i)
  let col (i : Nat) := DigitColumn.mk (chosen i) (Classical.choose (supply i))
  have spec (i : Nat) := Classical.choose_spec (supply i)
  have budget : k ≤ rowSum (fun i : Fin testWidth => (col i).capacity) :=
    Nat.le_trans big (rowSum_le (fun i => (spec i).2.2.2))
  obtain ⟨ys, hy, hm⟩ := exists_rows_avoiding_prefix k base allowed n testWidth col
    large zeros allowedBound (fun i => (spec i).1) (fun i => (spec i).2.2.1)
    (fun i => (spec i).2.1) budget
  refine ⟨List.ofFn ys, by simp, hy, ?_⟩
  intro x hx
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx
  refine ⟨(hm r).1, ?_⟩
  intro hc
  obtain ⟨i, hi, hn⟩ := (hm r).2
  exact hn (hc.2 i hi)

theorem mem_one_of_sum_one (xs : List Nat) (hs : xs.sum = 1) : 1 ∈ xs := by
  induction xs with
  | nil => simp at hs
  | cons x xs ih =>
    simp only [List.sum_cons] at hs
    by_cases h : x = 1
    · simp [h]
    · exact List.mem_cons_of_mem x (ih (by omega))

/-- The order-increasing infinite deletion for the entire mixed-radix
    product class. The local cover is exactly the carry-free h-fold sum
    hypothesis on the alphabets. -/
theorem mixed_radix_product_deletion (h : Nat) (hh : 2 ≤ h)
    (bound : Nat → Nat) (allowed : Nat → Nat → Prop)
    (positive : ∀ i, 0 < bound i)
    (allowedBound : ∀ i x, allowed i x → x ≤ bound i)
    (zeros : ∀ i, allowed i 0) (tops : ∀ i, allowed i (bound i))
    (cover : ∀ i t, t ≤ h * bound i →
      ∃ xs : List Nat, xs.length = h ∧ xs.sum = t ∧ ∀ x ∈ xs, allowed i x) :
    ∃ D : Nat → Prop, (∀ x, D x → DigitProduct (fun i => h * bound i + 1) allowed x) ∧
      Unbounded D ∧ ExactBasis (fun x =>
        DigitProduct (fun i => h * bound i + 1) allowed x ∧ ¬ D x) (h + 1) := by
  let base := fun i => h * bound i + 1
  have hl (i : Nat) : 1 < h * bound i := by
    have hmul := Nat.mul_le_mul_left h (show 1 ≤ bound i from positive i)
    rw [Nat.mul_one] at hmul
    omega
  have large (i : Nat) : 1 < base i := by
    change 1 < h * bound i + 1
    have := hl i
    omega
  have allowedFits (i x : Nat) (hx : allowed i x) : x < base i := by
    have hprod := Nat.mul_le_mul_right (bound i) (show 1 ≤ h by omega)
    rw [Nat.one_mul] at hprod
    have := allowedBound i x hx
    change x < h * bound i + 1
    omega
  have ones (i : Nat) : allowed i 1 := by
    obtain ⟨xs, _, hs, hm⟩ := cover i 1 (Nat.le_of_lt (hl i))
    exact hm 1 (mem_one_of_sum_one xs hs)
  have supplied (i t : Nat) (ht : t < base i) : ColumnSupply (h + 1) (allowed i) (bound i) t 1 := by
    obtain ⟨xs, hx, hs, hm⟩ := cover i t (by change t < h * bound i + 1 at ht; omega)
    refine ⟨xs ++ [0], by simp [hx], by simpa using hs, ?_, ?_⟩
    · intro x hm'
      rcases List.mem_append.mp hm' with left | right
      · exact hm x left
      · have hz : x = 0 := by simpa using right
        simpa [hz] using zeros i
    · have hn : (0 : Nat) ≠ bound i := Ne.symm (Nat.ne_of_gt (positive i))
      simp [DigitColumn.capacity, hn]
  let D := PrefixCylinder base allowed bound (h + 1)
  have ⟨hunb, hsurv⟩ := prefix_cylinder_deletion_of_large_weights (h + 1)
    base allowed bound (fun _ => 1) (h + 1) large allowedFits zeros ones (fun i _ => tops i)
    supplied (by simp [rowSum_const])
  exact ⟨D, fun _ hx => hx.1, hunb, hsurv⟩

/-- The two local capacity conditions determine the infinite-deletion
    minimality premise in the source's exact-sum convention. -/
theorem infinite_deletion_minimal_iff_prefix_weights (h : Nat) (hpos : 0 < h)
    (base bound weights chosen : Nat → Nat) (allowed : Nat → Nat → Prop)
    (large : ∀ i, 1 < base i) (fits : ∀ i, h * bound i < base i)
    (allowedBound : ∀ i x, allowed i x → x ≤ bound i)
    (zeros : ∀ i, allowed i 0) (ones : ∀ i, allowed i 1)
    (inAlphabet : ∀ i, allowed i (chosen i))
    (columnChoice : ∀ i a, allowed i a →
      ∃ t < base i, ColumnBudget h (allowed i) a t (weights i))
    (columnSupply : ∀ i t, t < base i →
      ColumnSupply h (allowed i) (chosen i) t (weights i)) :
    (∀ D : Nat → Prop, (∀ a, D a → DigitProduct base allowed a) → Unbounded D →
      ¬ ExactBasis (fun x => DigitProduct base allowed x ∧ ¬ D x) h) ↔
    ∀ len, rowSum (fun i : Fin len => weights i) < h := by
  constructor
  · intro minimal len
    apply Classical.byContradiction
    intro notSmall
    have fitsRadix (i x : Nat) (hx : allowed i x) : x < base i := by
      have hp := fits i
      have hb := allowedBound i x hx
      have hmul := Nat.mul_le_mul_right (bound i) hpos
      rw [Nat.one_mul] at hmul
      omega
    let D := PrefixCylinder base allowed chosen len
    have ⟨hunb, hcover⟩ := prefix_cylinder_deletion_of_large_weights h base allowed chosen
      weights len large fitsRadix zeros ones (fun i _ => inAlphabet i) columnSupply (by omega)
    exact minimal D (fun _ hx => hx.1) hunb hcover
  · intro small D within unbounded
    exact unbounded_deletion_destroys_order_of_small_weights h base bound weights allowed
      large fits allowedBound zeros columnChoice small D within unbounded

#print axioms prefix_cylinder_deletion_of_large_weights
#print axioms mixed_radix_product_deletion
#print axioms infinite_deletion_minimal_iff_prefix_weights

end Erdos881MixedRadix
