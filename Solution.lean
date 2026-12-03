module

public import Mathlib

/-!
# The greedy queens differences and the ternary tribonacci word

For any pair satisfying the greedy queens rules, its nth shifted difference agrees with the specified partial sum of the indicator of the ternary tribonacci word. This formalizes a result proved by Dekking, Shallit and Sloane.

Mathematical source: https://oeis.org/A276797
-/

@[expose] public section

namespace OMA.S_oeis_a276797

/-- The values used before step `n`: `Y(0)` and `X(k), Y(k)` for `1 ≤ k < n`. -/
def Used (X Y : ℕ → ℕ) (n m : ℕ) : Prop :=
  m = Y 0 ∨ ∃ k, 1 ≤ k ∧ k < n ∧ (m = X k ∨ m = Y k)

/-- The forbidden differences before step `n`: `Y(k) - X(k)` and `Y(k) + X(k)` for `1 ≤ k < n`. -/
def Forbidden (X Y : ℕ → ℕ) (n d : ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ k < n ∧ (d = Y k - X k ∨ d = Y k + X k)

/-- `(X, Y)` follow the greedy rule of A140100/A140101. -/
def IsGreedyPair (X Y : ℕ → ℕ) : Prop :=
  Y 0 = 0 ∧ X 1 = 1 ∧ Y 1 = 2 ∧ ∀ n, 2 ≤ n →
    IsLeast {x : ℕ | 0 < x ∧ ¬ Used X Y n x} (X n) ∧
    IsLeast {y : ℕ | X n < y ∧ ¬ Used X Y n y ∧ ¬ Forbidden X Y n (y - X n)} (Y n)

/-- The tribonacci morphism `0 ↦ [0, 1]`, `1 ↦ [0, 2]`, `2 ↦ [0]`. -/
def tribStep : Fin 3 → List (Fin 3)
  | 0 => [0, 1]
  | 1 => [0, 2]
  | 2 => [0]

/-- The `k`-th iterate of `tribStep` starting from `[0]`. -/
def tribWord : ℕ → List (Fin 3)
  | 0 => [0]
  | k + 1 => (tribWord k).flatMap tribStep

/-- The `n`-th letter (0-indexed) of the infinite ternary tribonacci word (A080843). -/
def trib (n : ℕ) : Fin 3 :=
  (tribWord n).getD n 0

/-- Partial sums of A276794: `a(0) = 0`, `a(1) = 0`, `a(2) = 1`, ..., counting `1`s in the first
`n` 0-indexed positions of the infinite ternary tribonacci word `trib`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if trib k = 1 then 1 else 0

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ X Y : ℕ → ℕ, IsGreedyPair X Y → ∀ n : ℕ, 1 ≤ n →
    (Y n - X n) - n = a (n - 1)

end OMA.S_oeis_a276797

namespace A276797

open OMA.S_oeis_a276797

def bit (t : Fin 3) (n : ℕ) : ℕ := if trib n = t then 1 else 0

def cnt (t : Fin 3) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, bit t i

lemma cnt_succ (t : Fin 3) (n : ℕ) :
    cnt t (n+1) = cnt t n + bit t n := Finset.sum_range_succ _ _

-- The image of the first n letters ends at this boundary.
def boundary (n : ℕ) : ℕ := n + cnt 0 n + cnt 1 n

lemma boundary_succ (n : ℕ) :
    boundary (n+1) = boundary n + 1 + bit 0 n + bit 1 n := by
  simp only [boundary, cnt_succ]
  omega

lemma step_form (t : Fin 3) :
    tribStep t = 0 :: (if t = 0 then [1] else if t = 1 then [2] else []) := by
  fin_cases t <;> decide

lemma step_length (n : ℕ) :
    (tribStep (trib n)).length = 1 + bit 0 n + bit 1 n := by
  unfold bit
  generalize trib n = t
  fin_cases t <;> decide

lemma word_step (k : ℕ) :
    ∃ t ts, tribWord (k+1) = tribWord k ++ t :: ts := by
  induction k with
  | zero => exact ⟨1, [], rfl⟩
  | succ k ih =>
    obtain ⟨t, ts, ht⟩ := ih
    refine ⟨0, (if t = 0 then [1] else if t = 1 then [2] else []) ++
      ts.flatMap tribStep, ?_⟩
    calc
      tribWord (k+1+1) = (tribWord k ++ t :: ts).flatMap tribStep := by
        rw [tribWord, ht]
      _ = tribWord (k+1) ++ 0 :: ((if t = 0 then [1] else if t = 1 then [2] else []) ++
          ts.flatMap tribStep) := by
        rw [List.flatMap_append, List.flatMap_cons, step_form]
        rfl

lemma word_length (k : ℕ) : k < (tribWord k).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨t, ts, ht⟩ := word_step k
    rw [ht, List.length_append, List.length_cons]
    omega

lemma word_prefix {k l : ℕ} (h : k ≤ l) : tribWord k <+: tribWord l := by
  induction l, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ l h ih =>
    obtain ⟨t, ts, ht⟩ := word_step l
    exact ih.trans (ht.symm ▸ List.prefix_append _ _)

lemma word_get {n k : ℕ} (h : n < (tribWord k).length) :
    (tribWord k).getD n 0 = trib n := by
  rw [trib, List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ (word_length n)]
  rcases le_total k n with hkn | hnk
  · exact (word_prefix hkn).getElem h
  · exact ((word_prefix hnk).getElem (word_length n)).symm

lemma expand_take (n k : ℕ) (h : n ≤ (tribWord k).length) :
    (((tribWord k).take n).flatMap tribStep).length = boundary n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n < (tribWord k).length := by omega
    have ht : (tribWord k)[n] = trib n := by
      simpa only [List.getD_eq_getElem _ _ hn] using word_get hn
    simp only [List.take_succ_eq_append_getElem hn, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, ht, ih (by omega),
      step_length, boundary_succ]
    omega

lemma expand_get (n j : ℕ) (hj : j < (tribStep (trib n)).length) :
    trib (boundary n + j) = (tribStep (trib n))[j] := by
  let u := ((tribWord n).take n).flatMap tribStep
  let v := tribStep (trib n)
  let w := ((tribWord n).drop (n+1)).flatMap tribStep
  have hu : u.length = boundary n := expand_take n n (Nat.le_of_lt (word_length n))
  have hsplit : tribWord (n+1) = u ++ (v ++ w) := by
    have hword : tribWord n = (tribWord n).take n ++
        [(tribWord n)[n]'(word_length n)] ++ (tribWord n).drop (n+1) := by
      rw [← List.take_succ_eq_append_getElem (word_length n), List.take_append_drop]
    have ht : (tribWord n)[n]'(word_length n) = trib n :=
      (List.getD_eq_getElem _ _ (word_length n)).symm
    change (tribWord n).flatMap tribStep = u ++ (v ++ w)
    conv_lhs => rw [hword]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ht, u, v, w, List.append_assoc]
  have hi : boundary n + j < (tribWord (n+1)).length := by
    rw [hsplit, List.length_append, List.length_append, hu]
    exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)) _
  rw [← word_get hi, hsplit]
  have hright : j < (v ++ w).length := by
    rw [List.length_append]
    exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)
  rw [List.getD_eq_getElem _ _ (hsplit ▸ hi), List.getElem_append_right (by omega)]
  have he : boundary n + j - u.length = j := by omega
  simp only [he]
  exact List.getElem_append_left hj

lemma boundary_zero (n : ℕ) : trib (boundary n) = 0 := by
  have h := expand_get n 0 (by rw [step_length]; omega)
  simpa only [Nat.add_zero, step_form, List.getElem_cons_zero] using h

lemma boundary_next_zero {n : ℕ} (h : trib n = 0) : trib (boundary n + 1) = 1 := by
  have he := expand_get n 1 (by rw [h]; decide)
  simpa only [h, tribStep, List.getElem_cons_succ, List.getElem_cons_zero] using he

lemma boundary_next_one {n : ℕ} (h : trib n = 1) : trib (boundary n + 1) = 2 := by
  have he := expand_get n 1 (by rw [h]; decide)
  simpa only [h, tribStep, List.getElem_cons_succ, List.getElem_cons_zero] using he

lemma zero_ne_one : (0 : Fin 3) ≠ 1 := by decide
lemma two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
lemma two_ne_one : (2 : Fin 3) ≠ 1 := by decide

-- Each block contributes one zero and contributes a one exactly for input zero.
lemma boundary_counts (n : ℕ) :
    cnt 0 (boundary n) = n ∧ cnt 1 (boundary n) = cnt 0 n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hb := boundary_zero n
    by_cases h0 : trib n = 0
    · have h := boundary_next_zero h0
      have hs : boundary (n+1) = boundary n + 1 + 1 := by
        simp [boundary_succ, bit, h0]
      simp only [hs, cnt_succ, bit, h, hb, h0, zero_ne_one, Ne.symm zero_ne_one,
        if_true, if_false, ih.1, ih.2, Nat.add_zero, true_and, eq_self]
    · by_cases h1 : trib n = 1
      · have h := boundary_next_one h1
        have hs : boundary (n+1) = boundary n + 1 + 1 := by
          simp [boundary_succ, bit, h1]
        simp only [hs, cnt_succ, bit, h, hb, h0, two_ne_zero, two_ne_one, zero_ne_one,
          if_true, if_false, ih.1, ih.2, Nat.add_zero, true_and, eq_self]
      · have hs : boundary (n+1) = boundary n + 1 := by
          simp [boundary_succ, bit, h0, h1]
        simp only [hs, cnt_succ, bit, hb, h0, zero_ne_one, if_true, if_false,
          ih.1, ih.2, Nat.add_zero, and_self]

lemma bit_le (t : Fin 3) (i : ℕ) : bit t i ≤ 1 := by
  unfold bit
  split <;> omega

lemma bit_eq_one {t : Fin 3} {i : ℕ} : bit t i = 1 ↔ trib i = t := by
  unfold bit
  split <;> simp_all

lemma tile_strict {f g : ℕ → ℕ} (step : ∀ i, f (i+1) = f i + 1 + g i) :
    StrictMono f := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [step]
  omega

-- The steps of length two leave one integer between successive values.
lemma tile_cover {f g : ℕ → ℕ} (step : ∀ i, f (i+1) = f i + 1 + g i)
    (small : ∀ i, g i ≤ 1) {m : ℕ} (hm : f 0 ≤ m) :
    (∃ i, m = f i) ∨ ∃ i, g i = 1 ∧ m = f i + 1 := by
  induction m, hm using Nat.le_induction with
  | base => exact Or.inl ⟨0, rfl⟩
  | succ m hm ih =>
    rcases ih with ⟨i, rfl⟩ | ⟨i, hi, rfl⟩
    · by_cases hi : g i = 1
      · exact Or.inr ⟨i, hi, rfl⟩
      · refine Or.inl ⟨i+1, ?_⟩
        rw [step]
        have hb := small i
        omega
    · exact Or.inl ⟨i+1, by rw [step, hi]⟩

lemma tile_gap_ne {f g : ℕ → ℕ} (step : ∀ i, f (i+1) = f i + 1 + g i)
    {i : ℕ} (hi : g i = 1) (k : ℕ) : f i + 1 ≠ f k := by
  have hs := tile_strict step
  by_cases hki : k ≤ i
  · have hk := hs.monotone hki
    omega
  · have hk := hs.monotone (show i+1 ≤ k by omega)
    rw [step, hi] at hk
    omega

lemma boundary_tile_step (i : ℕ) :
    boundary (i+1) = boundary i + 1 + (bit 0 i + bit 1 i) := by
  rw [boundary_succ]
  omega

lemma boundary_tile_small (i : ℕ) : bit 0 i + bit 1 i ≤ 1 := by
  by_cases h : trib i = 0
  · simp [bit, h]
  · simpa [bit, h] using bit_le 1 i

lemma boundary_gap_letter {i : ℕ} (h : bit 0 i + bit 1 i = 1) :
    (trib i = 0 ∧ trib (boundary i+1) = 1) ∨ trib (boundary i+1) = 2 := by
  by_cases h0 : trib i = 0
  · exact Or.inl ⟨h0, boundary_next_zero h0⟩
  · have h1 : bit 1 i = 1 := by simpa [bit, h0] using h
    exact Or.inr (boundary_next_one (bit_eq_one.mp h1))

lemma zero_position {j : ℕ} (h : trib j = 0) : ∃ i, j = boundary i := by
  rcases tile_cover boundary_tile_step boundary_tile_small (m := j) (Nat.zero_le _) with
    he | ⟨i, hi, rfl⟩
  · exact he
  · rcases boundary_gap_letter hi with ⟨_, he⟩ | he
    · rw [he] at h
      exact (zero_ne_one h.symm).elim
    · rw [he] at h
      exact (two_ne_zero h).elim

lemma one_position {j : ℕ} (h : trib j = 1) : ∃ i, j = boundary (boundary i) + 1 := by
  rcases tile_cover boundary_tile_step boundary_tile_small (m := j) (Nat.zero_le _) with
    ⟨i, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [boundary_zero] at h
    exact (zero_ne_one h).elim
  · rcases boundary_gap_letter hi with ⟨h0, _⟩ | he
    · obtain ⟨k, rfl⟩ := zero_position h0
      exact ⟨k, rfl⟩
    · rw [he] at h
      exact (two_ne_one h).elim

def x (i : ℕ) : ℕ := 1 + i + cnt 0 i

def d (i : ℕ) : ℕ := 1 + i + cnt 1 i

def y (i : ℕ) : ℕ := x i + d i

def s (i : ℕ) : ℕ := x i + y i

lemma x_step (i : ℕ) : x (i+1) = x i + 1 + bit 0 i := by
  simp only [x, cnt_succ]
  omega

lemma d_step (i : ℕ) : d (i+1) = d i + 1 + bit 1 i := by
  simp only [d, cnt_succ]
  omega

lemma x_strict : StrictMono x := tile_strict x_step

lemma d_strict : StrictMono d := tile_strict d_step

lemma y_strict : StrictMono y := fun _ _ h => Nat.add_lt_add (x_strict h) (d_strict h)

lemma x_pos (i : ℕ) : 0 < x i := by unfold x; omega

lemma d_pos (i : ℕ) : 0 < d i := by unfold d; omega

lemma x_lt_y (i : ℕ) : x i < y i := by
  have h := d_pos i
  unfold y
  omega

lemma d_lt_s (i : ℕ) : d i < s i := by
  have h := x_pos i
  unfold s y
  omega

lemma y_eq (i : ℕ) : y i = 2 + i + boundary i := by
  unfold y x d boundary
  omega

-- The values of y and s fill the gaps of x and d, respectively.
lemma y_gap (i : ℕ) : y i = x (boundary i) + 1 := by
  rw [y_eq, x, (boundary_counts i).1]
  omega

lemma s_gap (i : ℕ) : s i = d (boundary (boundary i) + 1) + 1 := by
  have hb : boundary (boundary i) = boundary i + i + cnt 0 i := by
    change boundary i + cnt 0 (boundary i) + cnt 1 (boundary i) = _
    rw [(boundary_counts i).1, (boundary_counts i).2]
  have hc : cnt 1 (boundary (boundary i) + 1) = i := by
    rw [cnt_succ, (boundary_counts (boundary i)).2, (boundary_counts i).1]
    simp [bit, boundary_zero]
  unfold s
  rw [y_eq, d, hc, hb]
  unfold x
  omega

lemma y_ne_x (i k : ℕ) : y i ≠ x k := by
  rw [y_gap]
  exact tile_gap_ne x_step (bit_eq_one.mpr (boundary_zero i)) k

lemma s_ne_d (i k : ℕ) : s i ≠ d k := by
  rw [s_gap]
  exact tile_gap_ne d_step (bit_eq_one.mpr (boundary_next_zero (boundary_zero i))) k

lemma xy_cover {m : ℕ} (hm : 1 ≤ m) : (∃ i, m = x i) ∨ ∃ i, m = y i := by
  rcases tile_cover x_step (bit_le 0) (show x 0 ≤ m from hm) with
    he | ⟨i, hi, he⟩
  · exact Or.inl he
  · obtain ⟨k, rfl⟩ := zero_position (bit_eq_one.mp hi)
    exact Or.inr ⟨k, he.trans (y_gap k).symm⟩

lemma ds_cover {m : ℕ} (hm : 1 ≤ m) : (∃ i, m = d i) ∨ ∃ i, m = s i := by
  rcases tile_cover d_step (bit_le 1) (show d 0 ≤ m from hm) with
    he | ⟨i, hi, he⟩
  · exact Or.inl he
  · obtain ⟨k, rfl⟩ := one_position (bit_eq_one.mp hi)
    exact Or.inr ⟨k, he.trans (s_gap k).symm⟩

lemma y_sub_x (i : ℕ) : y i - x i = d i := by
  unfold y
  omega

lemma y_add_x (i : ℕ) : y i + x i = s i := Nat.add_comm _ _

-- Use the two partitions to verify the successive greedy choices.
lemma identify {X Y : ℕ → ℕ} (hg : IsGreedyPair X Y) (i : ℕ) :
    X (i+1) = x i ∧ Y (i+1) = y i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i = 0
    · subst i
      exact ⟨hg.2.1, hg.2.2.1⟩
    obtain ⟨hx, hy⟩ := hg.2.2.2 (i+1) (by omega)
    have used_iff (m : ℕ) : Used X Y (i+1) m ↔
        m = 0 ∨ ∃ j, j < i ∧ (m = x j ∨ m = y j) := by
      rw [Used, hg.1]
      constructor
      · rintro (h0 | ⟨k, hk, hki, hm⟩)
        · exact Or.inl h0
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
          have hj : j < i := by omega
          exact Or.inr ⟨j, hj, by simpa only [(ih j hj).1, (ih j hj).2] using hm⟩
      · rintro (h0 | ⟨j, hj, hm⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨j+1, by omega, by omega, by rw [(ih j hj).1, (ih j hj).2]; exact hm⟩
    have forbidden_iff (m : ℕ) : Forbidden X Y (i+1) m ↔
        ∃ j, j < i ∧ (m = d j ∨ m = s j) := by
      unfold Forbidden
      constructor
      · rintro ⟨k, hk, hki, hm⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
        have hj : j < i := by omega
        exact ⟨j, hj, by simpa only [(ih j hj).1, (ih j hj).2, y_sub_x, y_add_x] using hm⟩
      · rintro ⟨j, hj, hm⟩
        refine ⟨j+1, by omega, by omega, ?_⟩
        rw [(ih j hj).1, (ih j hj).2, y_sub_x, y_add_x]
        exact hm
    have x_available : x i ∈ {m : ℕ | 0 < m ∧ ¬ Used X Y (i+1) m} := by
      refine ⟨x_pos i, ?_⟩
      rw [used_iff]
      rintro (he | ⟨j, hj, he | he⟩)
      · exact (Nat.ne_of_gt (x_pos i)) he
      · exact (Nat.ne_of_gt (x_strict hj)) he
      · exact y_ne_x j i he.symm
    have x_lower (m : ℕ) (hm : 0 < m) (hn : ¬ Used X Y (i+1) m) : x i ≤ m := by
      by_contra! hlt
      apply hn
      rw [used_iff]
      apply Or.inr
      rcases xy_cover hm with ⟨j, h⟩ | ⟨j, h⟩
      · exact ⟨j, x_strict.lt_iff_lt.mp (h ▸ hlt), Or.inl h⟩
      · have hj : x j < x i := (x_lt_y j).trans (h ▸ hlt)
        exact ⟨j, x_strict.lt_iff_lt.mp hj, Or.inr h⟩
    have hxe : X (i+1) = x i := le_antisymm (hx.2 x_available) (x_lower _ hx.1.1 hx.1.2)
    rw [hxe] at hy
    have y_available :
        y i ∈ {m : ℕ | x i < m ∧ ¬ Used X Y (i+1) m ∧
          ¬ Forbidden X Y (i+1) (m - x i)} := by
      refine ⟨x_lt_y i, ?_, ?_⟩
      · rw [used_iff]
        rintro (he | ⟨j, hj, he | he⟩)
        · exact (Nat.ne_of_gt ((x_pos i).trans (x_lt_y i))) he
        · exact y_ne_x i j he
        · exact (Nat.ne_of_gt (y_strict hj)) he
      · rw [y_sub_x, forbidden_iff]
        rintro ⟨j, hj, he | he⟩
        · exact (Nat.ne_of_gt (d_strict hj)) he
        · exact s_ne_d j i he.symm
    have y_lower (m : ℕ) (hm : x i < m)
        (hn : ¬ Forbidden X Y (i+1) (m - x i)) : y i ≤ m := by
      by_contra! hlt
      have hd : m - x i < d i := by
        have h := y_sub_x i
        omega
      have hp : 1 ≤ m - x i := by omega
      apply hn
      rw [forbidden_iff]
      rcases ds_cover hp with ⟨j, h⟩ | ⟨j, h⟩
      · exact ⟨j, d_strict.lt_iff_lt.mp (h ▸ hd), Or.inl h⟩
      · have hj : d j < d i := (d_lt_s j).trans (h ▸ hd)
        exact ⟨j, d_strict.lt_iff_lt.mp hj, Or.inr h⟩
    exact ⟨hxe, le_antisymm (hy.2 y_available) (y_lower _ hy.1.1 hy.1.2.2)⟩

end A276797

open OMA.S_oeis_a276797

theorem OMA.solution : @OMA.S_oeis_a276797.claim := by
  intro X Y hg n hn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨hx, hy⟩ := A276797.identify hg i
  rw [hx, hy, A276797.y_sub_x]
  change (1 + i + A276797.cnt 1 i) - (i+1) = A276797.cnt 1 i
  omega
