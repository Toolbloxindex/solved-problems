import MixedRadixMandatory

namespace Erdos881MixedRadix

private theorem rowSum_grid (k : Nat) (xs : List Nat) (hlen : xs.length = k) :
    rowSum (fun r : Fin k => xs[r.val]?.getD 0) = xs.sum := by
  subst k
  change (List.ofFn (fun r : Fin xs.length => xs[r.val]?.getD 0)).sum = xs.sum
  have h : (fun r : Fin xs.length => xs[r.val]?.getD 0) = fun r : Fin xs.length => xs[r] := by
    funext r
    rw [List.getElem?_eq_getElem r.isLt]
    rfl
  rw [h]
  exact congrArg List.sum (List.ofFn_getElem (xs := xs))

private theorem sum_eq_of_perm {xs ys : List Nat} (perm : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp [Nat.add_left_comm]
  | trans _ _ left right => exact left.trans right

theorem position_le_sum (positions : List Nat) (i : Nat) (hi : i ∈ positions) :
    i ≤ positions.sum := by
  induction positions with
  | nil => simp at hi
  | cons n ns ih =>
    rcases List.mem_cons.mp hi with rfl | hm
    · simp
    · have := ih hm
      simp only [List.sum_cons]
      omega

/-- Build an exact sum from independently chosen digit columns.
    Selected columns supply the departures, and every remaining column
    can match its target digit independently. -/
theorem exists_rows_avoiding_positions (k : Nat) (base : Nat → Nat)
    (allowed : Nat → Nat → Prop) (n : Nat) (positions : List Nat) (columns : Nat → DigitColumn)
    (distinct : positions.Nodup)
    (large : ∀ j, 1 < base j)
    (zeros : ∀ j, allowed j 0)
    (allowedBound : ∀ i x, allowed i x → x < base i)
    (lengths : ∀ i, (columns i).entries.length = k)
    (inAlphabet : ∀ i x, x ∈ (columns i).entries → allowed i x)
    (colTotals : ∀ i, (columns i).entries.sum = digit base 0 n i)
    (budget : k ≤ (positions.map (fun i => (columns i).capacity)).sum) :
    ∃ xs : Fin k → Nat, rowSum xs = n ∧ ∀ r, DigitProduct base allowed (xs r) ∧
      ∃ i ∈ positions, digit base 0 (xs r) i ≠ (columns i).distinguished := by
  let original := positions.map columns
  have hlen : ∀ c ∈ original, c.entries.length = k := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact lengths i
  obtain ⟨arranged, hrel, hcover⟩ := allocate_rows k original hlen (by
    simpa only [original, List.map_map, Function.comp_def] using budget)
  have hsize : arranged.length = positions.length := by
    rw [hrel.length_eq]
    simp [original]
  let col (i : Nat) := arranged[positions.idxOf i]?.getD (columns i)
  have hp (i : Nat) : (col i).rearranges (columns i) := by
    by_cases hi : i ∈ positions
    · have hidx := List.idxOf_lt_length_of_mem hi
      have ha : positions.idxOf i < arranged.length := hsize.symm ▸ hidx
      have hb : positions.idxOf i < original.length := by simpa [original] using hidx
      have hpair := hrel.get (positions.idxOf i) ha hb
      simp only [col, List.getElem?_eq_getElem ha, Option.getD_some]
      simpa only [original, List.getElem_map, List.getElem_idxOf hidx] using hpair
    · simp [col, List.idxOf_eq_length hi, List.getElem?_eq_none (Nat.le_of_eq hsize),
        DigitColumn.rearranges]
  have hcolLen (i : Nat) : (col i).entries.length = k := (hp i).2.length_eq.trans (lengths i)
  let ds := fun r : Fin k => fun i => (col i).entries[r.val]?.getD 0
  have hallowed (i : Nat) (r : Fin k) : allowed i (ds r i) := by
    have hr : r.val < (col i).entries.length := by rw [hcolLen]; exact r.isLt
    have he : ds r i = (col i).entries[r.val]'hr := by
      unfold ds
      rw [List.getElem?_eq_getElem hr]
      rfl
    rw [he]
    exact inAlphabet i _ ((hp i).2.mem_iff.mp (List.getElem_mem hr))
  have htot (i : Nat) : rowSum (fun r => ds r i) = digit base 0 n i :=
    (rowSum_grid k _ (hcolLen i)).trans ((sum_eq_of_perm (hp i).2).trans (colTotals i))
  let width := max n (positions.sum + 1)
  let xs := fun r => encode base (ds r) 0 width
  have hpos : ∀ j, 0 < base j := fun j => Nat.zero_lt_of_lt (large j)
  have hdigit (r : Fin k) (i : Nat) :
      digit base 0 (xs r) i = if i < width then ds r i else 0 := by
    have hbound : ∀ j < width, ds r (0 + j) < base (0 + j) := by
      intro j _
      exact allowedBound _ _ (hallowed _ r)
    simpa [xs] using digit_encode base (ds r) 0 width i hpos hbound
  refine ⟨xs, ?_, ?_⟩
  · change rowSum (fun r => encode base (ds r) 0 width) = n
    rw [rowSum_encode]
    exact (encode_eq_of_zero_quotient base 0 n width (fun i => rowSum (fun r => ds r i))
      hpos (fun i _ => by simpa using htot i)).mpr
        (quotient_eq_zero_of_le_width base 0 n width large (Nat.le_max_left _ _))
  · intro r
    constructor
    · intro i
      rw [hdigit]
      by_cases hi : i < width
      · simpa [hi] using hallowed i r
      · simpa [hi] using zeros i
    · obtain ⟨c, hc, hes⟩ := hcover r r.isLt
      obtain ⟨j, hj, dic⟩ := List.getElem_of_mem hc
      have hjp : j < positions.length := by omega
      let i := positions[j]'hjp
      have hip : i ∈ positions := List.getElem_mem hjp
      have hidx : positions.idxOf i = j := distinct.idxOf_getElem j hjp
      have hdist : (col i).distinguished = (columns i).distinguished := (hp i).1
      have hcol : col i = c := by
        simpa only [col, hidx, List.getElem?_eq_getElem hj, Option.getD_some] using dic
      obtain ⟨x, hx, hne⟩ := hes
      have hds : ds r i = x := by
        change (col i).entries[r.val]?.getD 0 = x
        rw [hcol, hx]
        rfl
      have hw : i < width := by
        have := position_le_sum positions i hip
        have := Nat.le_max_right n (positions.sum + 1)
        omega
      exact ⟨i, hip, by simpa [hdigit r i, hw, hds, ← hdist, hcol] using hne⟩

theorem exists_rows_avoiding_prefix (k : Nat) (base : Nat → Nat)
    (allowed : Nat → Nat → Prop) (n testWidth : Nat) (columns : Nat → DigitColumn)
    (large : ∀ j, 1 < base j)
    (zeros : ∀ j, allowed j 0)
    (allowedBound : ∀ i x, allowed i x → x < base i)
    (lengths : ∀ i, (columns i).entries.length = k)
    (inAlphabet : ∀ i x, x ∈ (columns i).entries → allowed i x)
    (colTotals : ∀ i, (columns i).entries.sum = digit base 0 n i)
    (budget : k ≤ rowSum (fun i : Fin testWidth => (columns i).capacity)) :
    ∃ xs : Fin k → Nat, rowSum xs = n ∧ ∀ r, DigitProduct base allowed (xs r) ∧
      ∃ i < testWidth, digit base 0 (xs r) i ≠ (columns i).distinguished := by
  have hmap : (List.range testWidth).map (fun i => (columns i).capacity) =
      List.ofFn (fun i : Fin testWidth => (columns i).capacity) := by
    apply List.ext_getElem
    · simp
    · intro i hl hr
      simp
  have hb : k ≤ ((List.range testWidth).map (fun i => (columns i).capacity)).sum := by
    rw [hmap]
    exact budget
  obtain ⟨xs, hxs, hx⟩ := exists_rows_avoiding_positions k base allowed n (List.range testWidth)
    columns List.nodup_range large zeros allowedBound lengths inAlphabet colTotals hb
  exact ⟨xs, hxs, fun r => by simpa using hx r⟩

#print axioms exists_rows_avoiding_positions
#print axioms exists_rows_avoiding_prefix

end Erdos881MixedRadix
