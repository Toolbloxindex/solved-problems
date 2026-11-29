import MixedRadixRows
import RowAllocation

namespace Erdos881MixedRadix

/-- A low budget forces the prescribed number to occur in every exact
    representation of the target. Both numbers have zero digits after the prefix. -/
theorem mandatory_row_of_column_budgets (h : Nat) (base bound : Nat → Nat)
    (allowed : Nat → Nat → Prop) (len a target : Nat) (budget : Fin len → Nat)
    (large : ∀ j, 1 < base j)
    (fits : ∀ i, h * bound i < base i)
    (allowedBound : ∀ i x, allowed i x → x ≤ bound i)
    (tailZero : ∀ i ≥ len, digit base 0 a i = 0 ∧ digit base 0 target i = 0)
    (columnBound : ∀ i : Fin len, ColumnBudget h (allowed i)
      (digit base 0 a i) (digit base 0 target i) (budget i))
    (smallBudget : rowSum budget < h)
    (xs : Fin h → Nat) (inProduct : ∀ r, DigitProduct base allowed (xs r))
    (total : rowSum xs = target) : ∃ r, xs r = a := by
  let ys := fun i r => digit base 0 (xs r) i
  have hfits : ∀ i, rowSum (ys i) < base (0 + i) := by
    intro i
    have hle := rowSum_le (fun r => allowedBound i _ (inProduct r i))
    rw [rowSum_const] at hle
    exact Nat.lt_of_le_of_lt hle (by simpa using fits i)
  have hcol (i : Nat) : rowSum (ys i) = digit base 0 target i := by
    have heq := digit_rowSum_of_column_bounds base xs 0 i large hfits
    rw [total] at heq
    exact heq.symm
  let col := fun i : Fin len => DigitColumn.mk (digit base 0 a i) (List.ofFn (ys i))
  have hsum : ((List.ofFn col).map DigitColumn.capacity).sum ≤ rowSum budget := by
    rw [List.map_ofFn]
    exact rowSum_le (fun i => columnBound i (ys i) (fun r => inProduct r i) (hcol i))
  obtain ⟨r, hr, hstay⟩ := exists_row_without_escape h (List.ofFn col) (by omega)
  let rr : Fin h := ⟨r, hr⟩
  refine ⟨rr, digits_injective base 0 (xs rr) a large ?_⟩
  intro i
  by_cases hi : i < len
  · let ii : Fin len := ⟨i, hi⟩
    have hmem : col ii ∈ List.ofFn col := List.mem_ofFn.mpr ⟨ii, rfl⟩
    have hno := hstay (col ii) hmem
    apply Classical.byContradiction
    intro hne
    apply hno
    refine ⟨ys i rr, ?_, hne⟩
    change (List.ofFn (ys i))[r]? = some (ys i rr)
    rw [List.getElem?_eq_getElem (by simpa), List.getElem_ofFn]
  · have hz := tailZero i (by omega)
    have hle := entry_le_rowSum (ys i) rr
    rw [hcol i, hz.2] at hle
    exact (Nat.eq_zero_of_le_zero hle).trans hz.1.symm

#print axioms mandatory_row_of_column_budgets

end Erdos881MixedRadix
