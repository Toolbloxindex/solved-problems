import Std

namespace DigitalDeletion

/-- The digit at position i, with missing high digits set to zero. -/
def digit (b n i : Nat) : Nat := n / b ^ i % b

private def rowSum (b : Nat) (f : Nat → Nat) : Nat :=
  ((List.range b).map f).sum

private theorem rowSum_add (b : Nat) (f g : Nat → Nat) :
    rowSum b (fun r => f r + g r) = rowSum b f + rowSum b g := by
  induction b with
  | zero => simp [rowSum]
  | succ b ih =>
    simp only [rowSum, List.range_succ, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at ih ⊢
    omega

private theorem rowSum_mul (b c : Nat) (f : Nat → Nat) :
    rowSum b (fun r => c * f r) = c * rowSum b f := by
  induction b with
  | zero => simp [rowSum]
  | succ b ih =>
    simp only [rowSum, List.range_succ, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at ih ⊢
    rw [ih, Nat.mul_add]

private theorem rowSum_congr (b : Nat) (f g : Nat → Nat) (h : ∀ r < b, f r = g r) :
    rowSum b f = rowSum b g := by
  simp only [rowSum]
  congr 1
  exact List.map_congr_left (fun r hr => h r (List.mem_range.mp hr))

private theorem prefix_total (b d : Nat) :
    rowSum b (fun r => if r < d then 1 else 0) = min b d := by
  induction b with
  | zero => simp [rowSum]
  | succ b ih =>
    change rowSum (b+1) _ = _
    have step : ∀ f : Nat → Nat, rowSum (b+1) f = rowSum b f + f b := by
      intro f
      simp [rowSum, List.range_succ]
    rw [step, ih]
    by_cases h : b < d
    · simp [h]
      omega
    · simp [h]
      omega

/-- Use the first d available rows in natural order, skipping the reserved row. -/
private def rowBit (avoid d r : Nat) : Nat :=
  if r < min avoid d ∨ (avoid < r ∧ r ≤ d) then 1 else 0

private theorem rowBit_small (avoid d r : Nat) : rowBit avoid d r ≤ 1 := by
  simp only [rowBit]
  split <;> omega

private theorem rowBit_reserved (avoid d : Nat) : rowBit avoid d avoid = 0 := by
  simp [rowBit, Nat.not_lt.mpr (Nat.min_le_left ..)]

private theorem rowBit_total (b avoid d : Nat) (ha : avoid < b) (hd : d < b) :
    rowSum b (rowBit avoid d) = d := by
  by_cases h : avoid < d
  · have he : rowSum b (fun r => if r = avoid then 1 else 0) = 1 := by
      have hs : rowSum b (fun r => (if r < avoid then 1 else 0) +
          (if r = avoid then 1 else 0)) = rowSum b (fun r => if r < avoid+1 then 1 else 0) := by
        apply rowSum_congr
        intro r _
        split <;> split <;> split <;> omega
      rw [rowSum_add, prefix_total, prefix_total] at hs
      omega
    have hs : rowSum b (fun r => rowBit avoid d r +
        (if r = avoid then 1 else 0)) = rowSum b (fun r => if r < d+1 then 1 else 0) := by
      apply rowSum_congr
      intro r _
      simp only [rowBit, Nat.min_eq_left (Nat.le_of_lt h)]
      split <;> split <;> split <;> omega
    rw [rowSum_add, he, prefix_total] at hs
    omega
  · have hs : rowSum b (rowBit avoid d) = rowSum b (fun r => if r < d then 1 else 0) := by
      apply rowSum_congr
      intro r _
      simp only [rowBit, Nat.min_eq_right (by omega : d ≤ avoid)]
      split <;> split <;> omega
    rw [hs, prefix_total, Nat.min_eq_right (Nat.le_of_lt hd)]

/-- Given one prescribed row to omit in each column, allocate the base-b
    digits of n across b binary-digit rows, with no carries. -/
theorem exists_reserved_rows (b : Nat) (hb : 1 < b) (n : Nat)
    (avoid : Nat → Nat) (ha : ∀ i, avoid i < b) :
    ∃ f : Nat → Nat, ((List.range b).map f).sum = n ∧
      ∀ r < b, (∀ i, digit b (f r) i ≤ 1) ∧
        ∀ i, avoid i = r → digit b (f r) i = 0 := by
  induction n using Nat.strongRecOn generalizing avoid with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      refine ⟨fun _ => 0, ?_, ?_⟩
      · rw [List.sum_eq_zero_iff_forall_eq_nat]
        intro x hx
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
        rfl
      · simp [digit]
    have hdiv : n / b < n := Nat.div_lt_self (Nat.pos_of_ne_zero hz) hb
    obtain ⟨f, hf, hfd⟩ := ih (n/b) hdiv (fun i => avoid (i+1)) (fun i => ha (i+1))
    let d := n % b
    let bit := rowBit (avoid 0) d
    let g := fun r => bit r + b * f r
    have hd : d < b := Nat.mod_lt n (by omega)
    have hbit (r : Nat) : bit r < b :=
      Nat.lt_of_le_of_lt (rowBit_small (avoid 0) d r) hb
    have hhead : ∀ r, digit b (g r) 0 = bit r := by
      intro r
      simp only [digit, Nat.pow_zero, Nat.div_one, g, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (hbit r)
    have htail : ∀ r i, digit b (g r) (i+1) = digit b (f r) i := by
      intro r i
      simp only [digit, Nat.pow_succ', ← Nat.div_div_eq_div_mul, g]
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (hbit r), Nat.zero_add]
    refine ⟨g, ?_, ?_⟩
    · change rowSum b g = n
      rw [show rowSum b g = rowSum b bit + rowSum b (fun r => b*f r) from rowSum_add ..,
        rowSum_mul, rowBit_total b _ _ (ha 0) hd]
      unfold rowSum
      rw [hf]
      exact Nat.mod_add_div n b
    · intro r hr
      obtain ⟨hbina, ha0⟩ := hfd r hr
      constructor
      · intro i
        cases i with
        | zero => rw [hhead]; exact rowBit_small _ _ _
        | succ i => rw [htail]; exact hbina i
      · intro i hi
        cases i with
        | zero =>
          subst r
          rw [hhead]
          exact rowBit_reserved _ _
        | succ i => rw [htail]; exact ha0 i hi

/-- Every natural is an exact sum of b binary-digit numbers, each of which
    omits one entire residue class of digit positions modulo b. -/
theorem exists_cyclic_zero_sum (b n : Nat) (hb : 1 < b) :
    ∃ xs : List Nat, xs.length = b ∧ xs.sum = n ∧ ∀ x ∈ xs,
      (∀ i, digit b x i ≤ 1) ∧
      ∃ r < b, ∀ i, i % b = r → digit b x i = 0 := by
  obtain ⟨f, hs, hf⟩ := exists_reserved_rows b hb n (fun i => i%b)
    (fun i => Nat.mod_lt i (by omega))
  refine ⟨(List.range b).map f, by simp, hs, ?_⟩
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  have h := List.mem_range.mp hr
  exact ⟨(hf r h).1, r, h, (hf r h).2⟩

private def ones (b : Nat) : Nat → Nat
  | 0 => 0
  | length + 1 => 1 + b * ones b length

private theorem digit_ones (b : Nat) (hb : 1 < b) (length i : Nat) :
    digit b (ones b length) i = if i < length then 1 else 0 := by
  induction length generalizing i with
  | zero => simp [digit, ones]
  | succ length ih =>
    cases i with
    | zero =>
      simp [ones, digit, Nat.mod_eq_of_lt hb]
    | succ i =>
      simp only [ones, digit, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
      simpa [digit, Nat.succ_lt_succ_iff] using ih i

private theorem le_ones (b : Nat) (hb : 1 < b) (length : Nat) :
    length ≤ ones b length := by
  induction length with
  | zero => simp [ones]
  | succ length ih =>
    have hmul := Nat.mul_le_mul_right (ones b length) (show 1 ≤ b from by omega)
    simp only [Nat.one_mul] at hmul
    simp only [ones]
    omega

/-- The binary-digit set omitted by the cyclic construction is unbounded. -/
theorem unbounded_cyclic_deletions (b : Nat) (hb : 1 < b) (cutoff : Nat) :
    ∃ x > cutoff, (∀ i, digit b x i ≤ 1) ∧
      ∀ r < b, ∃ i, i % b = r ∧ digit b x i = 1 := by
  let length := cutoff + b + 1
  have hlength := le_ones b hb length
  have hcut : cutoff < length := by dsimp [length]; omega
  refine ⟨ones b length, Nat.lt_of_lt_of_le hcut hlength, ?_, ?_⟩
  · intro i
    rw [digit_ones b hb]
    split <;> omega
  · intro r hr
    refine ⟨r, Nat.mod_eq_of_lt hr, ?_⟩
    have hr' : r < length := by dsimp [length]; omega
    simp [digit_ones b hb, hr']

/-- The binary-digit family in base b. -/
def Binary (b x : Nat) : Prop := ∀ i, digit b x i ≤ 1

/-- The survivor has a zero at some tested digit position. -/
def CylinderSurvivor (b : Nat) (positions : List Nat) (x : Nat) : Prop :=
  Binary b x ∧ ∃ i ∈ positions, digit b x i = 0

private theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem sum_map_const {α : Type} (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem sum_div_split (b : Nat) (xs : List Nat) :
    xs.sum = (xs.map (· % b)).sum + b * (xs.map (· / b)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have h := Nat.mod_add_div x b
    omega

private theorem digit_succ (b x i : Nat) :
    digit b x (i + 1) = digit b (x / b) i := by
  simp only [digit, Nat.pow_succ', Nat.div_div_eq_div_mul]

private theorem quotient_binary (b x : Nat) (hx : Binary b x) : Binary b (x / b) := by
  intro i
  rw [← digit_succ]
  exact hx (i + 1)

private theorem sum_binary_low_le_length (b : Nat) (xs : List Nat)
    (hbin : ∀ x ∈ xs, Binary b x) : (xs.map (· % b)).sum ≤ xs.length := by
  calc
    _ ≤ (xs.map (fun _ => 1)).sum := sum_map_le _ _ _ (by
      intro x hx
      simpa [digit] using hbin x hx 0)
    _ = _ := by simp [sum_map_const]

private theorem first_column (b : Nat) (hb : 1 < b) (xs : List Nat)
    (hlen : xs.length ≤ b) (hbin : ∀ x ∈ xs, Binary b x)
    (hmax : digit b xs.sum 0 = b - 1) :
    (xs.map (· % b)).sum = b - 1 ∧ xs.sum / b = (xs.map (· / b)).sum := by
  have hbound := sum_binary_low_le_length b xs hbin
  let low := (xs.map (· % b)).sum
  let high := (xs.map (· / b)).sum
  have hsplit : xs.sum = low + b * high := sum_div_split b xs
  have hd : low % b = b - 1 := by
    simpa [digit, hsplit, Nat.add_mul_mod_self_left] using hmax
  have hlt : low < b := by
    have hl : low ≤ b := Nat.le_trans hbound hlen
    have hne : low ≠ b := by
      intro he
      rw [he, Nat.mod_self] at hd
      omega
    omega
  have heq := Nat.mod_eq_of_lt hlt
  refine ⟨heq.symm.trans hd, ?_⟩
  rw [hsplit, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, Nat.zero_add]

private theorem column_max (b : Nat) (hb : 1 < b) (xs : List Nat)
    (hlen : xs.length ≤ b) (hbin : ∀ x ∈ xs, Binary b x)
    (i : Nat) (hmax : ∀ j ≤ i, digit b xs.sum j = b - 1) :
    (xs.map (fun x => digit b x i)).sum = b - 1 := by
  induction i generalizing xs with
  | zero =>
    simpa [digit] using (first_column b hb xs hlen hbin (hmax 0 (by omega))).1
  | succ i ih =>
    have hs := (first_column b hb xs hlen hbin (hmax 0 (by omega))).2
    have hl : (xs.map (· / b)).length ≤ b := by simpa using hlen
    have hx : ∀ y ∈ xs.map (· / b), Binary b y := by
      intro y hy j
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact quotient_binary b x (hbin x hx) j
    have hd : ∀ j ≤ i, digit b (xs.map (· / b)).sum j = b - 1 := by
      intro j hj
      rw [← hs, ← digit_succ]
      exact hmax (j + 1) (by omega)
    simpa only [List.map_map, digit_succ, Function.comp_def] using ih _ hl hx hd

private theorem entry_le_sum (xs : List Nat) {x : Nat} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · simp
    · have := ih hy
      simp only [List.sum_cons]
      omega

private theorem swap_finite_sums {α β : Type} (xs : List α) (ys : List β)
    (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil => simp [sum_map_const]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (sum_map_add ys (f x) (fun y => (xs.map (fun z => f z y)).sum)).symm

/-- A full prefix of digits b-1 forces at least b tested positions in any
    exact b-term survivor representation. -/
theorem capacity_of_maximal_prefix (b : Nat) (hb : 1 < b) (xs positions : List Nat)
    (hlen : xs.length = b) (hxs : ∀ x ∈ xs, CylinderSurvivor b positions x)
    (hmax : ∀ i ∈ positions, ∀ j ≤ i, digit b xs.sum j = b - 1) :
    b ≤ positions.length := by
  let deficit := fun x i => 1 - digit b x i
  have hbnd : ∀ i ∈ positions, (xs.map (fun x => deficit x i)).sum ≤ 1 := by
    intro i hi
    have hc := column_max b hb xs (Nat.le_of_eq hlen) (fun x hx => (hxs x hx).1) i (hmax i hi)
    have ht : (xs.map (fun x => digit b x i + deficit x i)).sum = xs.length := by
      have pointwise : ∀ x ∈ xs, digit b x i + deficit x i = 1 := by
        intro x hx
        have := (hxs x hx).1 i
        dsimp [deficit]
        omega
      rw [List.map_congr_left pointwise, sum_map_const, Nat.mul_one]
    rw [sum_map_add, hc] at ht
    omega
  have hrow : ∀ x ∈ xs, 1 ≤ (positions.map (deficit x)).sum := by
    intro x hx
    obtain ⟨i, hi, hz⟩ := (hxs x hx).2
    have hm : deficit x i ∈ positions.map (deficit x) := List.mem_map.mpr ⟨i, hi, rfl⟩
    have hs := entry_le_sum _ hm
    simpa [deficit, hz] using hs
  calc
    b = (xs.map (fun _ => 1)).sum := by simp [sum_map_const, hlen]
    _ ≤ (xs.map (fun x => (positions.map (deficit x)).sum)).sum := sum_map_le _ _ _ hrow
    _ = (positions.map (fun i => (xs.map (fun x => deficit x i)).sum)).sum :=
      swap_finite_sums xs positions deficit
    _ ≤ (positions.map (fun _ => 1)).sum := sum_map_le _ _ _ hbnd
    _ = positions.length := by simp [sum_map_const]

private def maximalPrefix (b : Nat) : Nat → Nat → Nat
  | 0, n => n
  | length + 1, n => (b - 1) + b * maximalPrefix b length n

private theorem digit_maximalPrefix (b : Nat) (hb : 1 < b) (length n i : Nat)
    (hi : i < length) : digit b (maximalPrefix b length n) i = b - 1 := by
  have hlast : b - 1 < b := by omega
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    cases i with
    | zero => simp [maximalPrefix, digit, Nat.mod_eq_of_lt hlast]
    | succ i =>
      rw [digit_succ, maximalPrefix, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hlast, Nat.zero_add]
      exact ih i (by omega)

private theorem le_maximalPrefix (b : Nat) (hb : 1 < b) (length n : Nat) :
    n ≤ maximalPrefix b length n := by
  induction length with
  | zero => exact Nat.le_refl _
  | succ length ih =>
    have hm := Nat.le_mul_of_pos_left (maximalPrefix b length n) (show 0 < b from by omega)
    simp only [maximalPrefix]
    omega

/-- For fewer than b positions, arbitrarily large targets have no
    representation by at most b surviving summands. -/
theorem unbounded_misses_cylinder (b : Nat) (hb : 1 < b) (positions : List Nat)
    (hshort : positions.length < b) (cutoff : Nat) :
    ∃ n ≥ cutoff, ∀ xs : List Nat, xs.length ≤ b → xs.sum = n →
      ¬ (∀ x ∈ xs, CylinderSurvivor b positions x) := by
  refine ⟨maximalPrefix b (positions.sum + 1) (cutoff + 1),
    Nat.le_trans (by omega) (le_maximalPrefix b hb _ _), ?_⟩
  intro xs hlen hsum hx
  cases positions with
  | nil =>
    cases xs with
    | nil =>
      have hge := le_maximalPrefix b hb (([] : List Nat).sum + 1) (cutoff + 1)
      rw [← hsum] at hge
      exact Nat.not_succ_le_zero cutoff hge
    | cons x xs =>
      obtain ⟨_, hi, _⟩ := (hx x List.mem_cons_self).2
      exact List.not_mem_nil hi
  | cons i positions =>
    let rows := xs ++ List.replicate (b - xs.length) 0
    have hrows : rows.length = b := by
      simp only [rows, List.length_append, List.length_replicate]
      omega
    have htot : rows.sum = maximalPrefix b ((i :: positions).sum + 1) (cutoff + 1) := by
      simpa [rows, List.sum_append, List.sum_replicate_nat] using hsum
    have hsurv : ∀ x ∈ rows, CylinderSurvivor b (i :: positions) x := by
      intro x hm
      rcases List.mem_append.mp hm with h | h
      · exact hx x h
      · have hz := List.eq_of_mem_replicate h
        subst x
        exact ⟨by intro j; simp [digit], i, List.mem_cons_self, by simp [digit]⟩
    have hmax : ∀ k ∈ i :: positions, ∀ j ≤ k, digit b rows.sum j = b - 1 := by
      intro k hk j hj
      have hbound := entry_le_sum _ hk
      rw [htot]
      exact digit_maximalPrefix b hb _ _ j (by omega)
    have hcap := capacity_of_maximal_prefix b hb rows (i :: positions) hrows hsurv hmax
    omega

/-- With at least b distinct positions, all targets have exact b-term
    representations in the survivor set. -/
theorem exists_cylinder_sum (b : Nat) (hb : 1 < b) (positions : List Nat)
    (hdis : positions.Nodup) (hlen : b ≤ positions.length) (n : Nat) :
    ∃ xs : List Nat, xs.length = b ∧ xs.sum = n ∧
      ∀ x ∈ xs, CylinderSurvivor b positions x := by
  let avoid := fun i => if positions.idxOf i < b then positions.idxOf i else 0
  have ha : ∀ i, avoid i < b := by
    intro i
    simp only [avoid]
    split <;> omega
  obtain ⟨f, hf, hs⟩ := exists_reserved_rows b hb n avoid ha
  refine ⟨(List.range b).map f, by simp, hf, ?_⟩
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  have hrb := List.mem_range.mp hr
  have hrlen := Nat.lt_of_lt_of_le hrb hlen
  let i := positions[r]'hrlen
  have hi : i ∈ positions := List.getElem_mem _
  have hidxlt := List.idxOf_lt_length_of_mem hi
  have hentry := List.getElem_idxOf (x := i) hidxlt
  have hidx : positions.idxOf i = r := hdis.eq_of_getElem_eq hidxlt hrlen hentry
  have hav : avoid i = r := by simp [avoid, hidx, hrb]
  exact ⟨(hs r hrb).1, i, hi, (hs r hrb).2 i hav⟩

/-- For a finite set of tested positions, the exact and at-most
    asymptotic basis conditions both have the same sharp cutoff. -/
theorem sharp_cylinder_cutoff (b : Nat) (hb : 1 < b) (positions : List Nat)
    (hdis : positions.Nodup) :
    (b ≤ positions.length ↔ ∃ cutoff, ∀ n ≥ cutoff, ∃ xs : List Nat,
      xs.length = b ∧ xs.sum = n ∧ ∀ x ∈ xs, CylinderSurvivor b positions x) ∧
    (b ≤ positions.length ↔ ∃ cutoff, ∀ n ≥ cutoff, ∃ xs : List Nat,
      xs.length ≤ b ∧ xs.sum = n ∧ ∀ x ∈ xs, CylinderSurvivor b positions x) := by
  have only_if (cutoff : Nat) (h : ∀ n ≥ cutoff, ∃ xs : List Nat,
      xs.length ≤ b ∧ xs.sum = n ∧ ∀ x ∈ xs, CylinderSurvivor b positions x) :
      b ≤ positions.length := by
    by_cases hlen : b ≤ positions.length
    · exact hlen
    · obtain ⟨n, hn, hbad⟩ := unbounded_misses_cylinder b hb positions (by omega) cutoff
      obtain ⟨xs, hl, hs, hx⟩ := h n hn
      exact False.elim (hbad xs hl hs hx)
  constructor
  · refine ⟨fun h => ⟨0, fun n _ => exists_cylinder_sum b hb positions hdis h n⟩, ?_⟩
    rintro ⟨cutoff, hall⟩
    apply only_if cutoff
    intro n hn
    obtain ⟨xs, hl, hs, hx⟩ := hall n hn
    exact ⟨xs, Nat.le_of_eq hl, hs, hx⟩
  · refine ⟨?_, fun ⟨cutoff, h⟩ => only_if cutoff h⟩
    intro h
    refine ⟨0, ?_⟩
    intro n _
    obtain ⟨xs, hl, hs, hx⟩ := exists_cylinder_sum b hb positions hdis h n
    exact ⟨xs, Nat.le_of_eq hl, hs, hx⟩

private theorem common_unit_digit (b a : Nat) (xs : List Nat) (ha : a % b ≤ 1)
    (hx : ∀ x ∈ xs, x % b ≤ 1)
    (hs : (xs.map (· % b)).sum = xs.length * (a % b)) :
    ∀ x ∈ xs, x % b = a % b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hhead := hx x List.mem_cons_self
    have htail : ∀ y ∈ xs, y % b ≤ 1 := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have hsum : (xs.map (· % b)).sum ≤ xs.length := by
      calc
        _ ≤ (xs.map (fun _ => 1)).sum := sum_map_le _ _ _ htail
        _ = _ := by simp [sum_map_const]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at hs
    have hl : x % b = a % b := by
      by_cases haz : a % b = 0
      · simp only [haz, Nat.mul_zero, Nat.add_zero] at hs
        omega
      · have hao : a % b = 1 := by omega
        simp only [hao, Nat.mul_one] at hs
        omega
    have hs' : (xs.map (· % b)).sum = xs.length * (a % b) := by omega
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hl
    · exact ih htail hs' y hy

/-- Every exact representation at the original order of this witness
    contains the specified binary-digit element. -/
theorem mem_of_single_witness (b : Nat) (hb : 2 < b) (j a : Nat) (ha : Binary b a)
    (haj : a < b ^ j) (xs : List Nat) (hlen : xs.length = b - 1)
    (hbin : ∀ x ∈ xs, Binary b x) (hsum : xs.sum = (b - 1) * a + b ^ j) :
    a ∈ xs := by
  induction j generalizing a xs with
  | zero =>
    have haz : a = 0 := by simpa using haj
    subst a
    simp only [Nat.pow_zero, Nat.mul_zero, Nat.zero_add] at hsum
    by_cases h : 0 ∈ xs
    · exact h
    · have hpos : ∀ x ∈ xs, 1 ≤ x := by
        intro x hx
        have hne : x ≠ 0 := by
          intro heq
          subst x
          exact h hx
        omega
      have hs := sum_map_le xs (fun _ => 1) id hpos
      simp [sum_map_const, hlen, hsum] at hs
      omega
  | succ j ih =>
    have ham : a % b ≤ 1 := by simpa [digit] using ha 0
    have hsplit : xs.sum = (xs.map (· % b)).sum + b * (xs.map (· / b)).sum :=
      sum_div_split b xs
    have hlow : (xs.map (· % b)).sum < b := by
      have := sum_binary_low_le_length b xs hbin
      omega
    have hsum' : xs.sum = (b - 1) * (a % b) + b * ((b - 1) * (a / b) + b ^ j) := by
      calc
        xs.sum = (b - 1) * (a % b + b * (a / b)) + b ^ (j + 1) := by
          rw [Nat.mod_add_div, hsum]
        _ = _ := by rw [Nat.mul_add, Nat.mul_left_comm (b - 1) b, Nat.pow_succ',
          Nat.add_assoc, Nat.mul_add b]
    have hsmall : (b - 1) * (a % b) < b := by
      have := Nat.mul_le_mul_left (b - 1) ham
      simp only [Nat.mul_one] at this
      omega
    have hl : (xs.map (· % b)).sum = (b - 1) * (a % b) := by
      have h₁ := congrArg (· % b) hsplit
      have h₂ := congrArg (· % b) hsum'
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow, Nat.mod_eq_of_lt hsmall] at h₁ h₂
      exact h₁.symm.trans h₂
    have hh : (xs.map (· / b)).sum = (b - 1) * (a / b) + b ^ j := by
      have h₁ := congrArg (· / b) hsplit
      have h₂ := congrArg (· / b) hsum'
      have hbpos : 0 < b := by omega
      simp only [Nat.add_mul_div_left _ _ hbpos, Nat.div_eq_of_lt hlow, Nat.div_eq_of_lt hsmall,
        Nat.zero_add] at h₁ h₂
      exact h₁.symm.trans h₂
    have hlen' : (xs.map (· / b)).length = b - 1 := by simpa using hlen
    have hja : a / b < b ^ j := (Nat.div_lt_iff_lt_mul (by omega)).2
      (by simpa [Nat.pow_succ] using haj)
    have hbin' : ∀ y ∈ xs.map (· / b), Binary b y := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact quotient_binary b x (hbin x hx)
    have hmem := ih (a / b) (quotient_binary b a ha) hja _ hlen' hbin' hh
    obtain ⟨x, hx, hquot⟩ := List.mem_map.mp hmem
    have hmod := common_unit_digit b a xs ham
      (fun y hy => by simpa [digit] using hbin y hy 0) (by rw [hlen]; exact hl) x hx
    have heq : x = a := by
      calc
        x = x % b + b * (x / b) := (Nat.mod_add_div x b).symm
        _ = a := by rw [hmod, hquot, Nat.mod_add_div]
    exact heq ▸ hx

/-- Removing any element prevents an exact asymptotic basis of order b-1. -/
theorem binary_single_deletion_obstruction (b : Nat) (hb : 2 < b) (a : Nat)
    (ha : Binary b a) (cutoff : Nat) :
    ∃ n ≥ cutoff, ∀ xs : List Nat, xs.length = b - 1 → xs.sum = n →
      (∀ x ∈ xs, Binary b x) → a ∈ xs := by
  let j := a + cutoff
  have hp : j < b ^ j := Nat.lt_pow_self (by omega)
  have haj : a < b ^ j := Nat.lt_of_le_of_lt (by dsimp [j]; omega) hp
  refine ⟨(b - 1) * a + b ^ j, ?_, ?_⟩
  · have hj : cutoff ≤ j := by dsimp [j]; omega
    omega
  · intro xs hlen hsum hbin
    exact mem_of_single_witness b hb j a ha haj xs hlen hbin hsum

private theorem eq_zero_of_zero_digits (b : Nat) (hb : 1 < b) (x : Nat)
    (h : ∀ i, digit b x i = 0) : x = 0 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hzero : x = 0
    · exact hzero
    have hquot : x / b = 0 := by
      apply ih (x / b) (Nat.div_lt_self (by omega) hb)
      intro i
      rw [← digit_succ]
      exact h (i + 1)
    have hrem : x % b = 0 := by simpa [digit] using h 0
    simpa [hquot, hrem] using (Nat.mod_add_div x b).symm

/-- The original family covers every target in exactly b-1 terms. -/
theorem exists_original_order_sum (b : Nat) (hb : 1 < b) (n : Nat) :
    ∃ xs : List Nat, xs.length = b - 1 ∧ xs.sum = n ∧ ∀ x ∈ xs, Binary b x := by
  have hr : b - 1 < b := by omega
  obtain ⟨f, hs, hf⟩ := exists_reserved_rows b hb n (fun _ => b - 1) (fun _ => hr)
  have hz := eq_zero_of_zero_digits b hb (f (b - 1)) (fun i => (hf (b - 1) hr).2 i rfl)
  have hsum : ((List.range (b - 1)).map f).sum = n := by
    have heq : b - 1 + 1 = b := by omega
    rw [← heq, List.range_succ] at hs
    simpa [hz] using hs
  refine ⟨(List.range (b - 1)).map f, by simp, hsum, ?_⟩
  intro x hx
  obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hx
  exact (hf r (Nat.lt_trans (List.mem_range.mp hr') hr)).1

/-- Every finite cylinder deletes an unbounded subset of the family. -/
theorem unbounded_cylinder_deletions (b : Nat) (hb : 1 < b) (positions : List Nat)
    (cutoff : Nat) :
    ∃ x ≥ cutoff, Binary b x ∧ ∀ i ∈ positions, digit b x i = 1 := by
  let length := positions.sum + cutoff + 1
  have hcut : cutoff ≤ length := by dsimp [length]; omega
  refine ⟨ones b length, Nat.le_trans hcut (le_ones b hb _), ?_, ?_⟩
  · intro i
    rw [digit_ones b hb]
    split <;> omega
  · intro i hi
    have hi' := entry_le_sum positions hi
    have hlt : i < length := by dsimp [length]; omega
    simp [digit_ones b hb, hlt]

/-- The list formulation of exact-order asymptotic additive basis on the naturals. -/
def ExactBasis (A : Nat → Prop) (k : Nat) : Prop :=
  ∃ cutoff, ∀ n ≥ cutoff, ∃ xs : List Nat, xs.length = k ∧ xs.sum = n ∧ ∀ x ∈ xs, A x

/-- A natural-number predicate is infinite if it contains arbitrarily large members. -/
def Unbounded (A : Nat → Prop) : Prop := ∀ cutoff, ∃ x ≥ cutoff, A x

/-- The restricted Erdős 881 conclusion for the full binary-digit family.
    The first conjunct also verifies the infinite-deletion minimality premise. -/
theorem binary_family_source_case (b : Nat) (hb : 2 < b) :
    (ExactBasis (Binary b) (b - 1) ∧
      ∀ D : Nat → Prop, (∀ x, D x → Binary b x) → Unbounded D →
        ¬ ExactBasis (fun x => Binary b x ∧ ¬ D x) (b - 1)) ∧
    ∃ D : Nat → Prop, (∀ x, D x → Binary b x) ∧ Unbounded D ∧
      ExactBasis (fun x => Binary b x ∧ ¬ D x) b := by
  have hb' : 1 < b := by omega
  constructor
  · refine ⟨⟨0, fun n _ => exists_original_order_sum b hb' n⟩, ?_⟩
    intro D hsub hinf hbad
    obtain ⟨a, _, ha⟩ := hinf 0
    obtain ⟨cutoff, hcover⟩ := hbad
    obtain ⟨n, hn, hm⟩ := binary_single_deletion_obstruction b hb a (hsub a ha) cutoff
    obtain ⟨xs, hlen, hsum, hxs⟩ := hcover n hn
    have hmem := hm xs hlen hsum (fun x hx => (hxs x hx).1)
    exact (hxs a hmem).2 ha
  · let D := fun x => Binary b x ∧ ∀ r < b, ∃ i, i % b = r ∧ digit b x i = 1
    refine ⟨D, fun x hx => hx.1, ?_, ⟨0, ?_⟩⟩
    · intro cutoff
      obtain ⟨x, hx, hd⟩ := unbounded_cyclic_deletions b hb' cutoff
      exact ⟨x, Nat.le_of_lt hx, hd⟩
    · intro n _
      obtain ⟨xs, hl, hs, hxs⟩ := exists_cyclic_zero_sum b n hb'
      refine ⟨xs, hl, hs, ?_⟩
      intro x hx
      obtain ⟨hbin, r, hr, hz⟩ := hxs x hx
      refine ⟨hbin, ?_⟩
      intro hd
      obtain ⟨i, hi, hone⟩ := hd.2 r hr
      have hzero := hz i hi
      omega

end DigitalDeletion

#print axioms DigitalDeletion.exists_reserved_rows
#print axioms DigitalDeletion.exists_cyclic_zero_sum
#print axioms DigitalDeletion.unbounded_cyclic_deletions
#print axioms DigitalDeletion.unbounded_misses_cylinder
#print axioms DigitalDeletion.sharp_cylinder_cutoff
#print axioms DigitalDeletion.binary_single_deletion_obstruction
#print axioms DigitalDeletion.unbounded_cylinder_deletions
#print axioms DigitalDeletion.binary_family_source_case
