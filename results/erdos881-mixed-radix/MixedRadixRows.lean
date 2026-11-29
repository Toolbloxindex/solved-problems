import MixedRadixDigits

namespace Erdos881MixedRadix

theorem rowSum_add {k : Nat} (f g : Fin k → Nat) :
    rowSum (fun r => f r + g r) = rowSum f + rowSum g := by
  induction k with
  | zero => simp [rowSum]
  | succ k ih =>
    simp only [rowSum, List.ofFn_succ, List.sum_cons] at ih ⊢
    rw [ih]
    omega

theorem rowSum_mul {k : Nat} (a : Nat) (f : Fin k → Nat) :
    rowSum (fun r => a * f r) = a * rowSum f := by
  induction k with
  | zero => simp [rowSum]
  | succ k ih =>
    simp only [rowSum, List.ofFn_succ, List.sum_cons] at ih ⊢
    rw [ih, Nat.mul_add]

theorem rowSum_const (k a : Nat) : rowSum (fun _ : Fin k => a) = k * a := by
  induction k with
  | zero => simp [rowSum]
  | succ k ih =>
    simpa [rowSum, List.ofFn_succ, Nat.add_mul, Nat.add_comm] using
      congrArg (fun x => a + x) ih

theorem rowSum_le {k : Nat} {f g : Fin k → Nat} (leRow : ∀ r, f r ≤ g r) :
    rowSum f ≤ rowSum g := by
  induction k with
  | zero => simp [rowSum]
  | succ k ih =>
    simp only [rowSum, List.ofFn_succ, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (leRow 0) (ih (fun r => leRow r.succ))

theorem entry_le_rowSum {k : Nat} (xs : Fin k → Nat) (r : Fin k) :
    xs r ≤ rowSum xs := by
  induction k with
  | zero => exact Fin.elim0 r
  | succ k ih =>
    simp only [rowSum, List.ofFn_succ, List.sum_cons] at ih ⊢
    refine Fin.cases ?_ (fun i => ?_) r
    · omega
    · have := ih (fun j => xs j.succ) i
      omega

theorem rowSum_encode {k : Nat} (base : Nat → Nat)
    (rows : Fin k → Nat → Nat) (start len : Nat) :
    rowSum (fun r => encode base (rows r) start len) =
      encode base (fun i => rowSum (fun r => rows r i)) start len := by
  induction len generalizing start with
  | zero => simp [encode, rowSum_const]
  | succ len ih =>
    simp only [encode]
    rw [rowSum_add, rowSum_mul, ih]

theorem digit_rowSum_of_column_bounds {k : Nat} (base : Nat → Nat) (xs : Fin k → Nat)
    (start i : Nat) (large : ∀ j, 1 < base j)
    (bounded : ∀ j, rowSum (fun r => digit base start (xs r) j) < base (start + j)) :
    digit base start (rowSum xs) i = rowSum (fun r => digit base start (xs r) i) := by
  let len := rowSum xs + i + 1
  let rows := fun r j => digit base start (xs r) (j - start)
  have hpos : ∀ j, 0 < base j := fun j => Nat.zero_lt_of_lt (large j)
  have hrow : ∀ r, encode base (rows r) start len = xs r := by
    intro r
    apply (encode_eq_of_zero_quotient base start (xs r) len (rows r) hpos
      (fun j _ => by simp [rows])).mpr
    apply quotient_eq_zero_of_le_width base start (xs r) len large
    have := entry_le_rowSum xs r
    unfold len
    omega
  have htotal := rowSum_encode base rows start len
  simp only [hrow] at htotal
  rw [htotal, digit_encode base _ start len i hpos]
  · have hi : i < len := by unfold len; omega
    simp [rows, hi]
  · intro j _
    simpa [rows] using bounded j

end Erdos881MixedRadix
