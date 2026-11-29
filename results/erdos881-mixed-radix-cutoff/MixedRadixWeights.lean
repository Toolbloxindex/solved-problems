import MixedRadixThreshold

namespace Erdos881MixedRadix

private theorem exists_smallest (p : Nat → Prop) (n : Nat) (hn : p n) :
    ∃ m, p m ∧ ∀ x, p x → m ≤ x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    by_cases hl : ∃ m < n, p m
    · obtain ⟨m, hm, hp⟩ := hl
      exact ih m hm hp
    · exact ⟨n, hn, fun x hx => by
        by_cases hlt : x < n
        · exact False.elim (hl ⟨x, hlt, hx⟩)
        · omega⟩

private theorem exists_greatest (p : Nat → Prop) (n : Nat)
    (someMember : ∃ x, p x) (upper : ∀ x, p x → x ≤ n) :
    ∃ m, p m ∧ ∀ x, p x → x ≤ m := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := someMember
    have he := Nat.eq_zero_of_le_zero (upper x hx)
    exact ⟨0, he ▸ hx, upper⟩
  | succ n ih =>
    classical
    by_cases hn : p (n + 1)
    · exact ⟨n + 1, hn, upper⟩
    · exact ih (fun x hx => by
        have hbound := upper x hx
        by_cases he : x = n + 1
        · exact False.elim (hn (he ▸ hx))
        · omega)

private theorem column_budget_bound (k : Nat) (allowed : Nat → Prop)
    (chosen target : Nat) : ColumnBudget k allowed chosen target k := by
  intro ys _ _
  have hb := List.length_filter_le (· != chosen) (List.ofFn ys)
  simpa [DigitColumn.capacity] using hb

theorem least_column_budget_exists (k : Nat) (allowed : Nat → Prop)
    (radix chosen : Nat) (positive : 0 < radix) :
    ∃ m, LeastColumnBudget k allowed radix chosen m :=
  exists_smallest (fun q => ∃ t < radix, ColumnBudget k allowed chosen t q) k
    ⟨0, positive, column_budget_bound k allowed chosen 0⟩

theorem supply_of_least_column_budget (k : Nat) (allowed : Nat → Prop)
    (radix chosen m : Nat) (least : LeastColumnBudget k allowed radix chosen m)
    (target : Nat) (valid : target < radix)
    (coverage : ∃ ys : Fin k → Nat, rowSum ys = target ∧ ∀ r, allowed (ys r)) :
    ColumnSupply k allowed chosen target m := by
  classical
  by_cases h : ∃ ys : Fin k → Nat, rowSum ys = target ∧
      (∀ r, allowed (ys r)) ∧ m ≤ (DigitColumn.mk chosen (List.ofFn ys)).capacity
  · obtain ⟨ys, ht, hm, hb⟩ := h
    refine ⟨List.ofFn ys, by simp, ht, ?_, hb⟩
    intro x hx
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx
    exact hm r
  · obtain ⟨ys, ht, hm⟩ := coverage
    have hpos : 0 < m := by
      by_cases he : m = 0
      · exact False.elim (h ⟨ys, ht, hm, by simp [he]⟩)
      · omega
    have lower : ColumnBudget k allowed chosen target (m - 1) := by
      intro zs hzs ht'
      by_cases below : m ≤ (DigitColumn.mk chosen (List.ofFn zs)).capacity
      · exact False.elim (h ⟨zs, ht', hzs, below⟩)
      · omega
    have := least.2 (m - 1) ⟨target, valid, lower⟩
    omega

private theorem budget_dominates_supply (k : Nat) (allowed : Nat → Prop)
    (chosen target low high : Nat) (upper : ColumnBudget k allowed chosen target high)
    (lower : ColumnSupply k allowed chosen target low) : low ≤ high := by
  obtain ⟨xs, hlen, hs, ha, hlow⟩ := lower
  let ys : Fin k → Nat := fun r => xs[r.val]'(hlen.symm ▸ r.isLt)
  subst k
  have hof : List.ofFn ys = xs := by
    simpa only [ys] using (List.ofFn_getElem (xs := xs))
  have hb := upper ys (fun r => ha _ (List.getElem_mem r.isLt)) (by
    simpa [rowSum, hof] using hs)
  rw [hof] at hb
  exact Nat.le_trans hlow hb

/-- The minimizing target attains the budget, while each other target
    supplies at least that many departures. -/
theorem least_column_budget_attains_minimum (k : Nat) (allowed : Nat → Prop)
    (radix chosen m : Nat) (least : LeastColumnBudget k allowed radix chosen m)
    (coverage : ∀ t < radix,
      ∃ ys : Fin k → Nat, rowSum ys = t ∧ ∀ r, allowed (ys r)) :
    (∃ t < radix, ColumnBudget k allowed chosen t m ∧ ColumnSupply k allowed chosen t m) ∧
    ∀ t < radix, ColumnSupply k allowed chosen t m := by
  have supplies (t : Nat) (ht : t < radix) :=
    supply_of_least_column_budget k allowed radix chosen m least t ht (coverage t ht)
  obtain ⟨t, ht, hb⟩ := least.1
  exact ⟨⟨t, ht, hb, supplies t ht⟩, supplies⟩

theorem least_column_budget_of_two_sided (k : Nat) (allowed : Nat → Prop)
    (radix chosen m : Nat) (upper : ∃ t < radix, ColumnBudget k allowed chosen t m)
    (lower : ∀ t < radix, ColumnSupply k allowed chosen t m) :
    LeastColumnBudget k allowed radix chosen m := by
  refine ⟨upper, ?_⟩
  rintro w ⟨t, ht, hub⟩
  exact budget_dominates_supply k allowed chosen t m w hub (lower t ht)

theorem column_weight_exists (k : Nat) (allowed : Nat → Prop)
    (radix : Nat) (positive : 0 < radix) (zero : allowed 0) :
    ∃ w, ColumnWeight k allowed radix w := by
  let p := fun m => ∃ a, allowed a ∧ LeastColumnBudget k allowed radix a m
  have someMember : ∃ m, p m := by
    obtain ⟨m, hm⟩ := least_column_budget_exists k allowed radix 0 positive
    exact ⟨m, 0, zero, hm⟩
  have upper (m : Nat) (hm : p m) : m ≤ k := by
    obtain ⟨a, _, ha⟩ := hm
    exact ha.2 k ⟨0, positive, column_budget_bound k allowed a 0⟩
  obtain ⟨w, hw, hmax⟩ := exists_greatest p k someMember upper
  obtain ⟨a, ha, hleast⟩ := hw
  exact ⟨w, a, ha, hleast, fun b m hb hm => hmax m ⟨b, hb, hm⟩⟩

theorem column_weight_unique (k : Nat) (allowed : Nat → Prop) (radix w v : Nat)
    (hw : ColumnWeight k allowed radix w) (hv : ColumnWeight k allowed radix v) : w = v := by
  obtain ⟨a, ha, hleast, hmax⟩ := hw
  obtain ⟨b, hb, hleast', hmax'⟩ := hv
  exact Nat.le_antisymm (hmax' a w ha hleast) (hmax b v hb hleast')

theorem column_weight_certificates (k : Nat) (allowed : Nat → Prop) (radix weight : Nat)
    (positive : 0 < radix) (canonical : ColumnWeight k allowed radix weight)
    (coverage : ∀ target < radix,
      ∃ ys : Fin k → Nat, rowSum ys = target ∧ ∀ r, allowed (ys r)) :
    (∀ a, allowed a → ∃ t < radix, ColumnBudget k allowed a t weight) ∧
    ∃ a, allowed a ∧ ∀ t < radix, ColumnSupply k allowed a t weight := by
  obtain ⟨chosen, ha, hleast, hm⟩ := canonical
  constructor
  · intro a ha'
    obtain ⟨m, hmin⟩ := least_column_budget_exists k allowed radix a positive
    obtain ⟨t, ht, hub⟩ := hmin.1
    exact ⟨t, ht, fun ys hys hs => Nat.le_trans (hub ys hys hs) (hm a m ha' hmin)⟩
  · exact ⟨chosen, ha, fun t ht =>
      supply_of_least_column_budget k allowed radix chosen weight hleast t ht (coverage t ht)⟩

noncomputable def canonicalWeights (k : Nat) (base : Nat → Nat)
    (allowed : Nat → Nat → Prop) (positive : ∀ i, 0 < base i)
    (zeros : ∀ i, allowed i 0) : Nat → Nat :=
  fun i => Classical.choose (column_weight_exists k (allowed i) (base i) (positive i) (zeros i))

theorem canonicalWeights_spec (k : Nat) (base : Nat → Nat)
    (allowed : Nat → Nat → Prop) (positive : ∀ i, 0 < base i)
    (zeros : ∀ i, allowed i 0) (i : Nat) :
    ColumnWeight k (allowed i) (base i) (canonicalWeights k base allowed positive zeros i) :=
  Classical.choose_spec (column_weight_exists k (allowed i) (base i) (positive i) (zeros i))

theorem exact_basis_of_column_coverage (k : Nat) (base : Nat → Nat)
    (allowed : Nat → Nat → Prop) (large : ∀ i, 1 < base i)
    (zeros : ∀ i, allowed i 0) (allowedBound : ∀ i x, allowed i x → x < base i)
    (coverage : ∀ i t, t < base i →
      ∃ ys : Fin k → Nat, rowSum ys = t ∧ ∀ r, allowed i (ys r)) :
    ExactBasis (DigitProduct base allowed) k := by
  refine ⟨0, ?_⟩
  intro n _
  have hpos (i : Nat) : 0 < base i := Nat.zero_lt_of_lt (large i)
  have localCover (i : Nat) : ∃ ys : Fin k → Nat,
      rowSum ys = digit base 0 n i ∧ ∀ r, allowed i (ys r) :=
    coverage i _ (by simpa using digit_lt_base base 0 n i hpos)
  let digits (r : Fin k) (i : Nat) := Classical.choose (localCover i) r
  have hs (i : Nat) : rowSum (fun r => digits r i) = digit base 0 n i :=
    (Classical.choose_spec (localCover i)).1
  have ha (r : Fin k) (i : Nat) : allowed i (digits r i) :=
    (Classical.choose_spec (localCover i)).2 r
  let nums := fun r => encode base (digits r) 0 n
  refine ⟨List.ofFn nums, by simp, ?_, ?_⟩
  · change rowSum nums = n
    unfold nums
    rw [rowSum_encode]
    exact (encode_eq_of_zero_quotient base 0 n n (fun i => rowSum (fun r => digits r i))
      hpos (fun i _ => by simpa using hs i)).mpr (quotient_eq_zero_of_le_width base 0 n n large (by omega))
  · intro x hx i
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx
    have hbound (j : Nat) (_ : j < n) :
        digits r (0 + j) < base (0 + j) := allowedBound _ _ (ha r _)
    have hd := digit_encode base (digits r) 0 n i hpos hbound
    change allowed i (digit base 0 (encode base (digits r) 0 n) i)
    rw [hd]
    by_cases hi : i < n
    · simpa [hi] using ha r i
    · simpa [hi] using zeros i

/-- The exact Erdős 881 premise for the complete carry-free product family.
    A function of canonical column weights is uniquely determined. -/
theorem mixed_radix_product_minimal_iff (h : Nat) (hh : 2 ≤ h)
    (bound weights : Nat → Nat) (allowed : Nat → Nat → Prop)
    (positive : ∀ i, 0 < bound i) (zero : ∀ i, allowed i 0)
    (allowedBound : ∀ i x, allowed i x → x ≤ bound i)
    (cover : ∀ i t, t ≤ h * bound i →
      ∃ xs : List Nat, xs.length = h ∧ xs.sum = t ∧ ∀ x ∈ xs, allowed i x)
    (canonical : ∀ i, ColumnWeight h (allowed i) (h * bound i + 1) (weights i)) :
    let base := fun i => h * bound i + 1
    let A := DigitProduct base allowed
    (ExactBasis A h ∧ ∀ D : Nat → Prop, (∀ a, D a → A a) → Unbounded D →
      ¬ ExactBasis (fun x => A x ∧ ¬ D x) h) ↔
    ∀ len, rowSum (fun i : Fin len => weights i) < h := by
  let base := fun i => h * bound i + 1
  let A := DigitProduct base allowed
  change (ExactBasis A h ∧ ∀ D : Nat → Prop, (∀ a, D a → A a) → Unbounded D →
      ¬ ExactBasis (fun x => A x ∧ ¬ D x) h) ↔ _
  have hge (i : Nat) : h ≤ h * bound i := by
    have hm := Nat.mul_le_mul_left h (show 1 ≤ bound i from positive i)
    simpa using hm
  have large (i : Nat) : 1 < base i := by
    change 1 < h * bound i + 1
    have := hge i
    omega
  have fits (i : Nat) : h * bound i < base i := Nat.lt_succ_self _
  have ones (i : Nat) : allowed i 1 := by
    obtain ⟨xs, _, hs, hm⟩ := cover i 1 (by have := hge i; omega)
    exact hm 1 (mem_one_of_sum_one xs hs)
  have alphabetFits (i x : Nat) (hx : allowed i x) : x < base i := by
    have hx' := allowedBound i x hx
    have hb := Nat.mul_le_mul_right (bound i) (show 1 ≤ h by omega)
    rw [Nat.one_mul] at hb
    exact Nat.lt_of_le_of_lt (Nat.le_trans hx' hb) (fits i)
  have coverage (i t : Nat) (ht : t < base i) :
      ∃ ys : Fin h → Nat, rowSum ys = t ∧ ∀ r, allowed i (ys r) := by
    obtain ⟨xs, hlen, hs, hm⟩ := cover i t (by change t < h * bound i + 1 at ht; omega)
    let ys : Fin h → Nat := fun r => xs[r.val]'(hlen.symm ▸ r.isLt)
    subst h
    refine ⟨ys, ?_, fun r => hm _ (List.getElem_mem r.isLt)⟩
    simpa only [ys, rowSum, List.ofFn_getElem] using hs
  have certified (i : Nat) := column_weight_certificates h (allowed i) (base i) (weights i)
    (Nat.zero_lt_of_lt (large i)) (canonical i) (coverage i)
  let chosen (i : Nat) := Classical.choose (certified i).2
  have hChosen (i : Nat) := Classical.choose_spec (certified i).2
  have criterion := infinite_deletion_minimal_iff_prefix_weights h (by omega) base bound
    weights chosen allowed large fits allowedBound zero ones (fun i => (hChosen i).1)
    (fun i => (certified i).1) (fun i => (hChosen i).2)
  constructor
  · exact fun hm => criterion.mp hm.2
  · intro hw
    exact ⟨exact_basis_of_column_coverage h base allowed large zero alphabetFits coverage,
      criterion.mpr hw⟩

#print axioms least_column_budget_attains_minimum
#print axioms column_weight_unique
#print axioms column_weight_certificates
#print axioms mixed_radix_product_minimal_iff

end Erdos881MixedRadix
