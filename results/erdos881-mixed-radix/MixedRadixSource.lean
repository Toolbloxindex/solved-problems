import MixedRadixMandatory

namespace Erdos881MixedRadix

private theorem positive_target_of_small_budget (h chosen target budget : Nat)
    (allowed : Nat → Prop) (zero : allowed 0) (distinct : chosen ≠ 0)
    (column : ColumnBudget h allowed chosen target budget) (small : budget < h) :
    target ≠ 0 := by
  intro hzero
  have hsum : rowSum (fun _ : Fin h => 0) = target := by simp [rowSum_const, hzero]
  have ample := column (fun _ => 0) (fun _ => zero) hsum
  have heq : (DigitColumn.mk chosen (List.ofFn (fun _ : Fin h => 0))).capacity = h := by
    have hkeep : (List.ofFn (fun _ : Fin h => (0 : Nat))).filter (· != chosen) =
        List.ofFn (fun _ : Fin h => (0 : Nat)) := by
      apply List.filter_eq_self.mpr
      intro x hx
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx
      simpa using Ne.symm distinct
    simp [DigitColumn.capacity, hkeep]
  omega

theorem unbounded_deletion_destroys_order_of_small_weights (h : Nat)
    (base bound weights : Nat → Nat) (allowed : Nat → Nat → Prop)
    (large : ∀ j, 1 < base j) (fits : ∀ i, h * bound i < base i)
    (allowedBound : ∀ i x, allowed i x → x ≤ bound i)
    (zeros : ∀ i, allowed i 0)
    (columnChoice : ∀ i a, allowed i a →
      ∃ t < base i, ColumnBudget h (allowed i) a t (weights i))
    (small : ∀ len, rowSum (fun i : Fin len => weights i) < h)
    (D : Nat → Prop) (within : ∀ a, D a → DigitProduct base allowed a)
    (unbounded : Unbounded D) :
    ¬ ExactBasis (fun x => DigitProduct base allowed x ∧ ¬ D x) h := by
  rintro ⟨cutoff, coverage⟩
  obtain ⟨a, ha, hd⟩ := unbounded (place base 0 cutoff)
  obtain ⟨i, hi, hdigit⟩ := exists_nonzero_digit_after base a cutoff large ha
  have hilt : i < a := by
    by_cases hlt : i < a
    · exact hlt
    · exact False.elim (hdigit (digit_eq_zero_of_le_width base 0 a i large (by omega)))
  have hselect (j : Nat) :
      ∃ t < base j, ColumnBudget h (allowed j) (digit base 0 a j) t (weights j) :=
    columnChoice j (digit base 0 a j) (within a hd j)
  let ds := fun j => Classical.choose (hselect j)
  have hds (j : Nat) := Classical.choose_spec (hselect j)
  let target := encode base ds 0 a
  have hpos : ∀ j, 0 < base j := fun j => Nat.zero_lt_of_lt (large j)
  have hread (j : Nat) : digit base 0 target j = if j < a then ds j else 0 := by
    have hbound : ∀ j < a, ds (0 + j) < base (0 + j) := fun j _ => by
      simpa using (hds j).1
    simpa [target] using digit_encode base ds 0 a j hpos hbound
  have htargetNonzero : digit base 0 target i ≠ 0 := by
    rw [hread i, ite_eq_left hilt]
    exact positive_target_of_small_budget h (digit base 0 a i) (ds i) (weights i)
      (allowed i) (zeros i) hdigit (hds i).2 (by
        have hle := entry_le_rowSum (fun j : Fin (i + 1) => weights j) ⟨i, by omega⟩
        have hsmall := small (i + 1)
        exact Nat.lt_of_le_of_lt hle hsmall)
  have cutoffOk : cutoff ≤ target := by
    by_cases hc : cutoff ≤ target
    · exact hc
    · exact False.elim (htargetNonzero (digit_eq_zero_of_le_width base 0 target i large (by omega)))
  obtain ⟨xs, hlen, htot, hmem⟩ := coverage target cutoffOk
  subst h
  have hlist (r : Fin xs.length) : DigitProduct base allowed xs[r] :=
    (hmem xs[r] (List.getElem_mem r.isLt)).1
  have htail (j : Nat) (hj : a ≤ j) : digit base 0 a j = 0 ∧ digit base 0 target j = 0 := by
    exact ⟨digit_eq_zero_of_le_width base 0 a j large hj, by rw [hread]; simp [Nat.not_lt.mpr hj]⟩
  have hbudget (j : Fin a) : ColumnBudget xs.length (allowed j)
      (digit base 0 a j) (digit base 0 target j) (weights j) := by
    rw [hread, ite_eq_left j.isLt]
    exact (hds j).2
  obtain ⟨r, ra⟩ := mandatory_row_of_column_budgets xs.length base bound allowed a a target
    (fun j => weights j) large fits allowedBound htail hbudget (small a) (fun r => xs[r]) hlist
    (by simpa [rowSum, List.ofFn_getElem] using htot)
  exact (hmem xs[r] (List.getElem_mem r.isLt)).2 (ra.symm ▸ hd)

/-- Exact nonnegative sums and at-most sums of the positive part use the
    same tail threshold when zero belongs to the nonnegative set. -/
theorem exactBasis_iff_atMost_positive (A : Nat → Prop) (h : Nat) (zero : A 0) :
    ExactBasis A h ↔ ∃ cutoff, ∀ n ≥ cutoff, ∃ xs : List Nat,
      xs.length ≤ h ∧ xs.sum = n ∧ ∀ x ∈ xs, 0 < x ∧ A x := by
  constructor
  · rintro ⟨cutoff, coverage⟩
    refine ⟨cutoff, fun n hn => ?_⟩
    obtain ⟨xs, hl, hs, hm⟩ := coverage n hn
    have dropZeros (ys : List Nat) : (ys.filter (· != 0)).sum = ys.sum := by
      induction ys with
      | nil => simp
      | cons x ys ih =>
        by_cases hx : x = 0 <;> simp [hx, ih]
    refine ⟨xs.filter (· != 0), hl ▸ List.length_filter_le _ _, ?_, ?_⟩
    · rwa [dropZeros]
    · intro x hx
      obtain ⟨hx, hne⟩ := List.mem_filter.mp hx
      exact ⟨Nat.pos_of_ne_zero (by simpa using hne), hm x hx⟩
  · rintro ⟨cutoff, coverage⟩
    refine ⟨cutoff, fun n hn => ?_⟩
    obtain ⟨xs, hl, hs, hm⟩ := coverage n hn
    refine ⟨xs ++ List.replicate (h - xs.length) 0, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]
      omega
    · simpa [List.sum_append, List.sum_replicate_nat] using hs
    · intro x hx
      rcases List.mem_append.mp hx with left | right
      · exact (hm x left).2
      · exact (List.eq_of_mem_replicate right).symm ▸ zero

#print axioms unbounded_deletion_destroys_order_of_small_weights
#print axioms exactBasis_iff_atMost_positive

end Erdos881MixedRadix
