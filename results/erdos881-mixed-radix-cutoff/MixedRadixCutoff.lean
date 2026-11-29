import MixedRadixPrefix
import MixedRadixWeights

namespace Erdos881MixedRadix

private theorem high_head_sum (h : Nat) (bound : Nat → Nat)
    (xs : Fin (h + 1) → Nat) (start : Nat) :
    let b := h * bound start + 1
    (∀ r, xs r % b ≤ bound start) → bound start ≤ rowSum xs % b →
    rowSum (fun r => xs r % b) = rowSum xs % b ∧
      rowSum (fun r => xs r / b) = rowSum xs / b := by
  dsimp only
  intro bounds high
  let b := h * bound start + 1
  let q : Fin (h + 1) → Nat := fun r => xs r / b
  let raws : Fin (h + 1) → Nat := fun r => xs r % b
  have hsum : rowSum xs = rowSum raws + b * rowSum q := by
    rw [← rowSum_mul, ← rowSum_add]
    congr 1
    funext r
    exact (Nat.mod_add_div (xs r) b).symm
  have hr : rowSum raws ≤ (h + 1) * bound start := by
    have hb := rowSum_le (f := raws) (g := fun _ => bound start) bounds
    rwa [rowSum_const] at hb
  have hmod : rowSum raws % b = rowSum xs % b := by
    rw [hsum, Nat.add_mul_mod_self_left]
  have he := raw_eq_target_of_high_remainder h (bound start) (rowSum raws)
    (rowSum xs % b) high hr hmod
  have hb : 0 < b := Nat.zero_lt_succ _
  have hlt : rowSum raws < b := he ▸ Nat.mod_lt _ hb
  have hdiv : rowSum xs / b = rowSum q := by
    rw [hsum, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hlt, Nat.zero_add]
  exact ⟨he, hdiv.symm⟩

/-- If every target digit through position i is high, the first i+1
    columns in an actual sum have no carry, including through untested columns. -/
theorem digit_rowSum_of_high_targets (h : Nat) (bound : Nat → Nat)
    (xs : Fin (h + 1) → Nat) (start i : Nat)
    (bounds : ∀ j ≤ i, ∀ r,
      digit (fun p => h * bound p + 1) start (xs r) j ≤ bound (start + j))
    (high : ∀ j ≤ i,
      bound (start + j) ≤ digit (fun p => h * bound p + 1) start (rowSum xs) j) :
    digit (fun p => h * bound p + 1) start (rowSum xs) i =
      rowSum (fun r => digit (fun p => h * bound p + 1) start (xs r) i) := by
  let base := fun p => h * bound p + 1
  change digit base start (rowSum xs) i = rowSum (fun r => digit base start (xs r) i)
  induction i generalizing start xs with
  | zero =>
    exact (high_head_sum h bound xs start
      (fun r => by simpa using bounds 0 (by omega) r)
      (by simpa using high 0 (by omega))).1.symm
  | succ i ih =>
    have hd := (high_head_sum h bound xs start
      (fun r => by simpa using bounds 0 (by omega) r)
      (by simpa using high 0 (by omega))).2
    let q : Fin (h + 1) → Nat := fun r => xs r / base start
    have hdiv : rowSum xs / base start = rowSum q := hd.symm
    simp only [digit_succ_index]
    rw [hdiv]
    apply ih q (start + 1)
    · intro j hj r
      simpa [q, base, digit_succ_index, Nat.add_assoc, Nat.add_right_comm, Nat.add_comm 1 j] using
        bounds (j + 1) (by omega) r
    · intro j hj
      simpa [q, base, digit_succ_index, Nat.add_assoc, Nat.add_right_comm, Nat.add_comm 1 j, ← hdiv] using
        high (j + 1) (by omega)

private theorem capacity_eq_length_of_below_top (k d : Nat)
    (ys : Fin k → Nat) (small : rowSum ys < d) :
    (DigitColumn.mk d (List.ofFn ys)).capacity = k := by
  have hf : (List.ofFn ys).filter (· != d) = List.ofFn ys := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx
    have hr := Nat.lt_of_le_of_lt (entry_le_rowSum ys r) small
    simpa using Nat.ne_of_lt hr
  simp [DigitColumn.capacity, hf]

/-- For an (h+1)-row maximal-digit test, a minimizing target can always
    be chosen at least as large as the maximal allowed digit. -/
theorem least_budget_has_high_target (h d : Nat) (allowed : Nat → Prop) (q : Nat)
    (least : LeastColumnBudget (h + 1) allowed (h * d + 1) d q)
    (topFits : d < h * d + 1)
    (coverage : ∀ t < h * d + 1,
      ∃ ys : Fin (h + 1) → Nat, rowSum ys = t ∧ ∀ r, allowed (ys r)) :
    ∃ t, d ≤ t ∧ t < h * d + 1 ∧ ColumnBudget (h + 1) allowed d t q := by
  obtain ⟨t, ht, hub⟩ := least.1
  by_cases high : d ≤ t
  · exact ⟨t, high, ht, hub⟩
  · obtain ⟨ys, hsum, hys⟩ := coverage t ht
    have hc := hub ys hys hsum
    rw [capacity_eq_length_of_below_top (h + 1) d ys (by omega)] at hc
    refine ⟨d, Nat.le_refl _, topFits, ?_⟩
    intro zs _ _
    have hz := List.length_filter_le (· != d) (List.ofFn zs)
    exact Nat.le_trans (by simpa [DigitColumn.capacity] using hz) hc

private theorem sum_map_le_on {xs : List Nat} {f g : Nat → Nat}
    (le_on : ∀ i ∈ xs, f i ≤ g i) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (le_on i (by simp))
      (ih (fun j hj => le_on j (List.mem_cons_of_mem i hj)))

private theorem rowSum_list_index (xs : List Nat) {k : Nat} (len : xs.length = k) :
    rowSum (fun r : Fin k => xs[r.val]'(len.symm ▸ r.isLt)) = xs.sum := by
  subst k
  exact congrArg List.sum (List.ofFn_getElem (xs := xs))

theorem positionSurvivor_iff_difference (h : Nat) (bound : Nat → Nat)
    (allowed : Nat → Nat → Prop) (positions : List Nat) (x : Nat) :
    let base := fun i => h * bound i + 1
    PositionSurvivor h bound allowed positions x ↔
      DigitProduct base allowed x ∧
        ¬ (DigitProduct base allowed x ∧ ∀ i ∈ positions, digit base 0 x i = bound i) := by
  dsimp only
  constructor
  · rintro ⟨ha, i, hi, hn⟩
    exact ⟨ha, fun hc => hn (hc.2 i hi)⟩
  · rintro ⟨ha, hn⟩
    refine ⟨ha, ?_⟩
    apply Classical.byContradiction
    intro hw
    exact hn ⟨ha, fun i hi => Classical.byContradiction (fun he => hw ⟨i, hi, he⟩)⟩

private theorem no_full_sum_below_position_budget (h : Nat) (bound q : Nat → Nat)
    (allowed : Nat → Nat → Prop) (positions : List Nat) (targets : Nat → Nat) (n : Nat)
    (digitsHigh : ∀ i < positions.sum + 1,
      bound i ≤ digit (fun j => h * bound j + 1) 0 n i)
    (digitsMatch : ∀ i ∈ positions, digit (fun j => h * bound j + 1) 0 n i = targets i)
    (localBudget : ∀ i, ColumnBudget (h + 1) (allowed i) (bound i) (targets i) (q i))
    (boundAlphabet : ∀ i x, allowed i x → x ≤ bound i)
    (budget : (positions.map q).sum < h + 1)
    (xs : List Nat) (hlen : xs.length = h + 1) (hsum : xs.sum = n) :
    ¬ (∀ x ∈ xs, PositionSurvivor h bound allowed positions x) := by
  intro hsurv
  let base := fun j => h * bound j + 1
  let ys : Fin (h + 1) → Nat := fun r => xs[r.val]'(hlen.symm ▸ r.isLt)
  have hn : rowSum ys = n := (rowSum_list_index xs hlen).trans hsum
  have hmem (r : Fin (h + 1)) : PositionSurvivor h bound allowed positions (ys r) :=
    hsurv (ys r) (List.getElem_mem _)
  let zs (i : Nat) (r : Fin (h + 1)) := digit base 0 (ys r) i
  let c (i : Nat) := DigitColumn.mk (bound i) (List.ofFn (zs i))
  have hcap (i : Nat) (hi : i ∈ positions) : (c i).capacity ≤ q i := by
    have hi' := position_le_sum positions i hi
    have totals := digit_rowSum_of_high_targets h bound ys 0 i
      (fun j _ r => by simpa [base] using boundAlphabet j _ ((hmem r).1 j))
      (fun j hj => by
        simpa [hn, base] using digitsHigh j (by omega))
    have ht : rowSum (zs i) = targets i := by
      rw [← digitsMatch i hi]
      simpa [hn, base, zs] using totals.symm
    exact localBudget i (zs i) (fun r => (hmem r).1 i) ht
  have htot : (((positions.map c).map DigitColumn.capacity).sum) < h + 1 := by
    simp only [List.map_map, Function.comp_def]
    exact Nat.lt_of_le_of_lt (sum_map_le_on hcap) budget
  obtain ⟨r, hr, hnon⟩ := exists_row_without_escape (h + 1) (positions.map c) htot
  let rr : Fin (h + 1) := ⟨r, hr⟩
  obtain ⟨i, hi, hne⟩ := (hmem rr).2
  have hid : (List.ofFn (zs i))[r]? = some (zs i rr) := by
    rw [List.getElem?_eq_getElem (by simpa), List.getElem_ofFn]
  exact hnon (c i) (List.mem_map.mpr ⟨i, hi, rfl⟩) ⟨zs i rr, hid, hne⟩

private theorem extended_column_cover (h : Nat) (allowed : Nat → Prop)
    (t : Nat) (zero : allowed 0)
    (cover : ∃ xs : List Nat, xs.length = h ∧ xs.sum = t ∧ ∀ x ∈ xs, allowed x) :
    ∃ ys : Fin (h + 1) → Nat, rowSum ys = t ∧ ∀ r, allowed (ys r) := by
  obtain ⟨xs, hl, hs, hm⟩ := cover
  let zs := xs ++ [0]
  have hlen : zs.length = h + 1 := by simp [zs, hl]
  refine ⟨fun r => zs[r.val]'(hlen.symm ▸ r.isLt), ?_, ?_⟩
  · rw [rowSum_list_index zs hlen]
    simpa [zs] using hs
  · intro r
    have hr : r.val < zs.length := hlen.symm ▸ r.isLt
    have hmem := List.getElem_mem (l := zs) hr
    rcases List.mem_append.mp hmem with h | h
    · exact hm _ h
    · have he : zs[r.val] = 0 := by simpa using h
      change allowed (zs[r.val]'hr)
      rw [he]
      exact zero

/-- The maximal-digit deletion for an arbitrary finite set of positions
    leaves an exact order-(h+1) basis precisely at the stated capacity cutoff. -/
theorem sharp_position_cutoff_exact (h : Nat) (hh : 2 ≤ h)
    (bound q : Nat → Nat) (allowed : Nat → Nat → Prop) (positions : List Nat)
    (distinct : positions.Nodup) (positive : ∀ i, 0 < bound i)
    (zero : ∀ i, allowed i 0) (boundAlphabet : ∀ i x, allowed i x → x ≤ bound i)
    (cover : ∀ i t, t ≤ h * bound i →
      ∃ xs : List Nat, xs.length = h ∧ xs.sum = t ∧ ∀ x ∈ xs, allowed i x)
    (least : ∀ i, LeastColumnBudget (h + 1) (allowed i) (h * bound i + 1) (bound i) (q i)) :
    (h + 1 ≤ (positions.map q).sum) ↔
      ExactBasis (PositionSurvivor h bound allowed positions) (h + 1) := by
  let base := fun i => h * bound i + 1
  have large (i : Nat) : 1 < base i := by
    have hm := Nat.mul_le_mul_left h (show 1 ≤ bound i from positive i)
    rw [Nat.mul_one] at hm
    change 1 < h * bound i + 1
    omega
  have topFits (i : Nat) : bound i < base i := by
    have hb := Nat.mul_le_mul_right (bound i) (show 1 ≤ h by omega)
    rw [Nat.one_mul] at hb
    exact Nat.lt_succ_of_le hb
  have hpos (i : Nat) : 0 < base i := Nat.zero_lt_of_lt (large i)
  have coverage (i t : Nat) (ht : t < base i) :
      ∃ ys : Fin (h + 1) → Nat, rowSum ys = t ∧ ∀ r, allowed i (ys r) :=
    extended_column_cover h (allowed i) t (zero i) (cover i t (Nat.lt_succ_iff.mp ht))
  constructor
  · intro budget
    refine ⟨0, ?_⟩
    intro n _
    have ht (i : Nat) : digit base 0 n i < base i := by
      simpa using digit_lt_base base 0 n i hpos
    have supply (i : Nat) :=
      supply_of_least_column_budget (h + 1) (allowed i) (base i) (bound i) (q i)
        (least i) _ (ht i) (coverage i _ (ht i))
    let cols (i : Nat) := DigitColumn.mk (bound i) (Classical.choose (supply i))
    have hs (i : Nat) := Classical.choose_spec (supply i)
    have hbudget : h + 1 ≤ (positions.map (fun i => (cols i).capacity)).sum :=
      Nat.le_trans budget (sum_map_le_on (fun i _ => (hs i).2.2.2))
    obtain ⟨ys, hy, hm⟩ := exists_rows_avoiding_positions (h + 1) base allowed n positions
      cols distinct large zero
      (fun i x hx => Nat.lt_of_le_of_lt (boundAlphabet i x hx) (topFits i))
      (fun i => (hs i).1) (fun i => (hs i).2.2.1) (fun i => (hs i).2.1) hbudget
    refine ⟨List.ofFn ys, by simp, hy, ?_⟩
    intro x hx
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx
    exact hm r
  · intro hex
    apply Classical.byContradiction
    intro hsmall
    have ht (i : Nat) : ∃ t, bound i ≤ t ∧ t < base i ∧
        ColumnBudget (h + 1) (allowed i) (bound i) t (q i) :=
      least_budget_has_high_target h (bound i) (allowed i) (q i) (least i)
        (topFits i) (coverage i)
    let targets (i : Nat) := Classical.choose (ht i)
    have hs (i : Nat) := Classical.choose_spec (ht i)
    obtain ⟨cutoff, hcov⟩ := hex
    obtain ⟨n, hn, _, hmatch⟩ :=
      prefix_cylinder_unbounded base (fun i x => x < base i) targets (positions.sum + 1)
        large (fun _ _ hx => hx) hpos large (fun i _ => (hs i).2.1) cutoff
    obtain ⟨xs, hl, hsum, hm⟩ := hcov n hn
    exact no_full_sum_below_position_budget h bound q allowed positions targets n
      (fun i hi => by rw [hmatch i hi]; exact (hs i).1)
      (fun i hi => hmatch i (Nat.lt_succ_of_le (position_le_sum positions i hi)))
      (fun i => (hs i).2.2) boundAlphabet (by omega) xs hl hsum hm

theorem sharp_position_cutoff_atMost (h : Nat) (hh : 2 ≤ h)
    (bound q : Nat → Nat) (allowed : Nat → Nat → Prop) (positions : List Nat)
    (distinct : positions.Nodup) (positive : ∀ i, 0 < bound i)
    (zero : ∀ i, allowed i 0) (boundAlphabet : ∀ i x, allowed i x → x ≤ bound i)
    (cover : ∀ i t, t ≤ h * bound i →
      ∃ xs : List Nat, xs.length = h ∧ xs.sum = t ∧ ∀ x ∈ xs, allowed i x)
    (least : ∀ i, LeastColumnBudget (h + 1) (allowed i) (h * bound i + 1) (bound i) (q i)) :
    (h + 1 ≤ (positions.map q).sum) ↔
      ∃ cutoff, ∀ n ≥ cutoff, ∃ xs : List Nat, xs.length ≤ h + 1 ∧ xs.sum = n ∧
        ∀ x ∈ xs, 0 < x ∧ PositionSurvivor h bound allowed positions x := by
  cases positions with
  | nil =>
    constructor
    · simp
    · rintro ⟨cutoff, hcov⟩
      obtain ⟨xs, _, hs, hm⟩ := hcov (cutoff + 1) (by omega)
      cases xs with
      | nil => simp at hs
      | cons x xs =>
        obtain ⟨i, hi, _⟩ := (hm x (by simp)).2.2
        cases hi
  | cons i is =>
    have hz : PositionSurvivor h bound allowed (i :: is) 0 := by
      refine ⟨fun j => by simpa [DigitProduct] using zero j, i, by simp, ?_⟩
      simpa using Ne.symm (Nat.ne_of_gt (positive i))
    exact (sharp_position_cutoff_exact h hh bound q allowed (i :: is) distinct positive
      zero boundAlphabet cover least).trans (exactBasis_iff_atMost_positive _ (h + 1) hz)

/-- The capacities exist for every complete carry-free digit product.
    Both order conventions have the same sharp threshold, with an
    infinite deleted cylinder for every finite set of tested positions. -/
theorem sharp_maximal_cylinder_cutoff (h : Nat) (hh : 2 ≤ h)
    (bound : Nat → Nat) (allowed : Nat → Nat → Prop) (positions : List Nat)
    (distinct : positions.Nodup) (positive : ∀ i, 0 < bound i)
    (zero : ∀ i, allowed i 0) (top : ∀ i, allowed i (bound i))
    (boundAlphabet : ∀ i x, allowed i x → x ≤ bound i)
    (cover : ∀ i t, t ≤ h * bound i →
      ∃ xs : List Nat, xs.length = h ∧ xs.sum = t ∧ ∀ x ∈ xs, allowed i x) :
    let base := fun i => h * bound i + 1
    Unbounded (fun x => DigitProduct base allowed x ∧
      ∀ i ∈ positions, digit base 0 x i = bound i) ∧
    ∃ q : Nat → Nat,
      (∀ i, LeastColumnBudget (h + 1) (allowed i) (base i) (bound i) (q i)) ∧
      ((h + 1 ≤ (positions.map q).sum) ↔
        ExactBasis (PositionSurvivor h bound allowed positions) (h + 1)) ∧
      ((h + 1 ≤ (positions.map q).sum) ↔
        ∃ cutoff, ∀ n ≥ cutoff, ∃ xs : List Nat, xs.length ≤ h + 1 ∧ xs.sum = n ∧
          ∀ x ∈ xs, 0 < x ∧ PositionSurvivor h bound allowed positions x) := by
  let base := fun i => h * bound i + 1
  have hge (i : Nat) : h ≤ h * bound i := by
    have hm := Nat.mul_le_mul_left h (show 1 ≤ bound i from positive i)
    simpa using hm
  have large (i : Nat) : 1 < base i := by
    change 1 < h * bound i + 1
    have := hge i
    omega
  have alphabetFits (i x : Nat) (hx : allowed i x) : x < base i := by
    have hx' := boundAlphabet i x hx
    have hb := Nat.mul_le_mul_right (bound i) (show 1 ≤ h by omega)
    rw [Nat.one_mul] at hb
    exact Nat.lt_succ_of_le (Nat.le_trans hx' hb)
  have ones (i : Nat) : allowed i 1 := by
    obtain ⟨xs, _, hs, hm⟩ := cover i 1 (by have := hge i; omega)
    exact hm 1 (mem_one_of_sum_one xs hs)
  have columnMinimum (i : Nat) := least_column_budget_exists (h + 1) (allowed i)
    (base i) (bound i) (Nat.zero_lt_of_lt (large i))
  let q (i : Nat) := Classical.choose (columnMinimum i)
  have least (i : Nat) := Classical.choose_spec (columnMinimum i)
  constructor
  · intro cutoff
    obtain ⟨n, hn, hprod, hprefix⟩ := prefix_cylinder_unbounded base allowed bound
      (positions.sum + 1) large alphabetFits zero ones (fun i _ => top i) cutoff
    exact ⟨n, hn, hprod, fun i hi =>
      hprefix i (Nat.lt_succ_of_le (position_le_sum positions i hi))⟩
  · exact ⟨q, least, sharp_position_cutoff_exact h hh bound q allowed positions distinct positive
      zero boundAlphabet cover least, sharp_position_cutoff_atMost h hh bound q allowed positions
      distinct positive zero boundAlphabet cover least⟩

#print axioms digit_rowSum_of_high_targets
#print axioms sharp_position_cutoff_exact
#print axioms sharp_position_cutoff_atMost
#print axioms sharp_maximal_cylinder_cutoff

end Erdos881MixedRadix
