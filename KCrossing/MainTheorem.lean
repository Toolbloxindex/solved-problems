module

public import KCrossing.Switches
public import KCrossing.OddGuard
public import KCrossing.Election

/-!
# Unified Main Theorem (Conjectures 5 and 9) and Certified Separator Instances

This module combines the even-bound (`k = 2 * r`, Wang-Lau §3 + Constantinescu-Wattenhofer
Lemma 13), odd-bound (`k = 2 * r + 1`, Endpoint-Guard Lemma 4 + `oddGuardMatrix`), and
paired-candidate matrix-to-election (`matrixToElection`, Constantinescu-Wattenhofer Lemma 10)
reductions into one unified theorem covering every fixed `k ≥ 4`:

- **Conjecture 9** (`k`-switch binary matrix recognition for every fixed `k ≥ 4`),
- **Conjecture 5** (`k`-crossing strict election recognition for every fixed `k ≥ 4`),
- **Conjecture 12** (circular `r`-one-run recognition for every fixed `r ≥ 2`, Wang-Lau §3),

each reduced from fixed-`r` linear `r`-one-run recognition (`r = k / 2 ≥ 2`, NP-complete by
Goldberg, Golumbic, Kaplan, and Shamir 1995, §5, Theorem 5.2 + Lemma 5.1) with explicit
linear-plus-constant row, column, and candidate bounds for every fixed `k`.

It also provides complete kernel-checked certificates for the concrete separator matrices
`M_{5,10}` and `M_{4,6}`, certifying their exact linear one-run, circular one-run, linear switch,
padded circular one-run, election crossing optima, and concrete YES/NO instances of the unified
reduction at `k = 4` and `k = 5`.
-/

@[expose] public section

namespace KCrossing

/-! ## Unified Even/Odd Reduction for Every Fixed `k ≥ 4` -/

/-- Reindex a binary matrix along definitional/propositional dimension equalities. -/
def reindexMatrix {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (M : BinaryMatrix n₁ m₁) : BinaryMatrix n₂ m₂ :=
  fun i j => M (i.cast hn.symm) (j.cast hm.symm)

theorem hasLinearSwitchOrder_reindexMatrix {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (M : BinaryMatrix n₁ m₁) (k : ℕ) :
    HasLinearSwitchOrder (reindexMatrix hn hm M) k ↔ HasLinearSwitchOrder M k := by
  subst hn
  subst hm
  rfl

/-- Target row count of the unified reduction for threshold `k`:
    `n + 1` when `k` is even, and `max n (2 * (k / 2) + 3) + 2` when `k` is odd. -/
def unifiedRows (k n : ℕ) : ℕ :=
  if k % 2 = 0 then n + 1 else oddGuardRows (k / 2) n

/-- Target column count of the unified reduction for threshold `k`:
    `m` when `k` is even, and `m + 2 * Nat.choose (2 * (k / 2) + 3) (k / 2)` when `k` is odd. -/
def unifiedCols (k m : ℕ) : ℕ :=
  if k % 2 = 0 then m else oddGuardCols (k / 2) m

theorem unifiedRows_le (k n : ℕ) : unifiedRows k n ≤ n + 2 * (k / 2) + 5 := by
  unfold unifiedRows
  split_ifs
  · omega
  · exact oddGuardRows_le (k / 2) n

theorem unifiedCols_le (k m : ℕ) :
    unifiedCols k m ≤ m + 2 * Nat.choose (2 * (k / 2) + 3) (k / 2) := by
  unfold unifiedCols oddGuardCols
  split_ifs <;> omega

/-- Unified target binary matrix for `k`-switch recognition reduced from `(k / 2)`-one-run
    recognition. -/
noncomputable def unifiedSwitchMatrix (k : ℕ) {n m : ℕ} (M : BinaryMatrix n m) :
    BinaryMatrix (unifiedRows k n) (unifiedCols k m) :=
  if h : k % 2 = 0 then
    reindexMatrix
      (by unfold unifiedRows; rw [ite_eq_left h])
      (by unfold unifiedCols; rw [ite_eq_left h])
      (appendZeroRow M)
  else
    reindexMatrix
      (by unfold unifiedRows; rw [ite_eq_right h])
      (by unfold unifiedCols; rw [ite_eq_right h])
      (oddGuardMatrix (k / 2) M)

/-- Unified target strict election for `k`-crossing recognition reduced from `(k / 2)`-one-run
    recognition (with `unifiedRows k n` voters and `2 * unifiedCols k m` candidates). -/
noncomputable def unifiedCrossingElection (k : ℕ) {n m : ℕ} (M : BinaryMatrix n m) :
    Election (unifiedRows k n) (2 * unifiedCols k m) :=
  matrixToElection (unifiedSwitchMatrix k M)

/-- Unified reduction for `k`-switch binary matrix recognition (valid for every `k ≥ 2`). -/
theorem unified_k_switch_reduction (k : ℕ) (hk : 2 ≤ k) {n m : ℕ} (M : BinaryMatrix n m) :
    HasLinearOneRunOrder M (k / 2) ↔ HasLinearSwitchOrder (unifiedSwitchMatrix k M) k := by
  unfold unifiedSwitchMatrix
  by_cases h : k % 2 = 0
  · rw [dite_eq_left h, hasLinearSwitchOrder_reindexMatrix]
    have hkeq : k = 2 * (k / 2) := by omega
    have hr : 1 ≤ k / 2 := by omega
    conv_rhs => rw [hkeq]
    exact even_switch_reduction hr M
  · rw [dite_eq_right h, hasLinearSwitchOrder_reindexMatrix]
    have hkeq : 2 * (k / 2) + 1 = k := by omega
    have hres := odd_switch_reduction (k / 2) M
    rwa [hkeq] at hres

/-- Unified reduction for `k`-crossing strict election recognition (valid for every `k ≥ 2`). -/
theorem unified_k_crossing_reduction (k : ℕ) (hk : 2 ≤ k) {n m : ℕ} (M : BinaryMatrix n m) :
    HasLinearOneRunOrder M (k / 2) ↔ IsKCrossing (unifiedCrossingElection k M) k :=
  (unified_k_switch_reduction k hk M).trans
    (hasLinearSwitchOrder_iff_isKCrossing_matrixToElection (unifiedSwitchMatrix k M) k)

/-- **Unified Main Theorem (Settling Constantinescu-Wattenhofer Conjectures 5 and 9)**:
    For every fixed integer `k ≥ 4`, setting `r = k / 2 ≥ 2` (the NP-complete fixed-`r` linear
    `r`-one-run regime of Goldberg, Golumbic, Kaplan, and Shamir 1995), the explicit polynomial-size
    constructions `unifiedSwitchMatrix k` and `unifiedCrossingElection k` give exact many-one
    reductions from linear `r`-one-run recognition to BOTH:
    1. `k`-switch binary matrix recognition (Conjecture 9), and
    2. `k`-crossing strict election recognition (Conjecture 5),
    with at most `n + 2 * (k / 2) + 5` rows/voters and at most
    `m + 2 * Nat.choose (2 * (k / 2) + 3) (k / 2)` columns (constant additive overhead for fixed `k`). -/
theorem main_theorem_constantinescu_wattenhofer_conjectures_5_and_9
    (k : ℕ) (hk : 4 ≤ k) :
    2 ≤ k / 2 ∧
    (∀ {n m : ℕ} (M : BinaryMatrix n m),
      (HasLinearOneRunOrder M (k / 2) ↔ HasLinearSwitchOrder (unifiedSwitchMatrix k M) k) ∧
      (HasLinearOneRunOrder M (k / 2) ↔ IsKCrossing (unifiedCrossingElection k M) k) ∧
      unifiedRows k n ≤ n + 2 * (k / 2) + 5 ∧
      unifiedCols k m ≤ m + 2 * Nat.choose (2 * (k / 2) + 3) (k / 2)) := by
  refine ⟨by omega, fun M => ?_⟩
  have hk2 : 2 ≤ k := by omega
  exact ⟨unified_k_switch_reduction k hk2 M,
    unified_k_crossing_reduction k hk2 M,
    unifiedRows_le k _,
    unifiedCols_le k _⟩

/-- Explicit even-bound theorem (`k = 2 * r`, `r ≥ 2`), simultaneously recording Wang-Lau's
    circular `r`-one-run reduction (Conjecture 12), even `2 * r`-switch matrix recognition, and
    even `2 * r`-crossing election recognition. -/
theorem theorem_even_bounds (r : ℕ) (hr : 2 ≤ r) {n m : ℕ} (M : BinaryMatrix n m) :
    (HasLinearOneRunOrder M r ↔ HasCircularOneRunOrder (appendZeroRow M) r) ∧
    (HasLinearOneRunOrder M r ↔ HasLinearSwitchOrder (appendZeroRow M) (2 * r)) ∧
    (HasLinearOneRunOrder M r ↔ IsKCrossing (matrixToElection (appendZeroRow M)) (2 * r)) := by
  have hr1 : 1 ≤ r := by omega
  have heven := even_switch_reduction hr1 M
  exact ⟨hasLinearOneRunOrder_iff_hasCircularOneRunOrder_appendZeroRow M r,
    heven,
    heven.trans (hasLinearSwitchOrder_iff_isKCrossing_matrixToElection (appendZeroRow M) (2 * r))⟩

/-- Explicit odd-bound theorem (`k = 2 * r + 1`, `r ≥ 2`), recording exact dimensions
    `(max n (2 * r + 3) + 2) × (m + 2 * Nat.choose (2 * r + 3) r)`, odd `(2 * r + 1)`-switch
    matrix recognition, and odd `(2 * r + 1)`-crossing election recognition. -/
theorem theorem_odd_bounds (r : ℕ) (_hr : 2 ≤ r) {n m : ℕ} (M : BinaryMatrix n m) :
    (HasLinearOneRunOrder M r ↔ HasLinearSwitchOrder (oddGuardMatrix r M) (2 * r + 1)) ∧
    (HasLinearOneRunOrder M r ↔ IsKCrossing (matrixToElection (oddGuardMatrix r M)) (2 * r + 1)) ∧
    oddGuardRows r n = max n (2 * r + 3) + 2 ∧
    oddGuardCols r m = m + 2 * Nat.choose (2 * r + 3) r := by
  have hodd := odd_switch_reduction r M
  exact ⟨hodd,
    hodd.trans (hasLinearSwitchOrder_iff_isKCrossing_matrixToElection (oddGuardMatrix r M) (2 * r + 1)),
    rfl, rfl⟩

/-! ## Concrete Certified Separator Examples (`M_{5,10}` and `M_{4,6}`) -/

/-- Exact guard column counts for `r = 1, 2, 3`. -/
theorem guard_column_counts_small :
    oddGuardColCount 1 = 10 ∧ oddGuardColCount 2 = 42 ∧ oddGuardColCount 3 = 168 := by
  decide

/-- The 10 weight-3 supports on `Fin 5` defining the separator matrix `M_{5,10}`. -/
def colSupports5_10 : Fin 10 → Finset (Fin 5)
  | ⟨0, _⟩ => {0, 1, 2}
  | ⟨1, _⟩ => {0, 1, 3}
  | ⟨2, _⟩ => {0, 1, 4}
  | ⟨3, _⟩ => {0, 2, 3}
  | ⟨4, _⟩ => {0, 2, 4}
  | ⟨5, _⟩ => {0, 3, 4}
  | ⟨6, _⟩ => {1, 2, 3}
  | ⟨7, _⟩ => {1, 2, 4}
  | ⟨8, _⟩ => {1, 3, 4}
  | ⟨9, _⟩ => {2, 3, 4}

/-- The `5 × 10` separator matrix `M_{5,10}` containing all weight-3 columns on 5 rows. -/
def mat5_10 : BinaryMatrix 5 10 :=
  fun i j => decide (i ∈ colSupports5_10 j)

theorem exists_col_mat5_10_of_triple :
    ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → ∃ j : Fin 10, colSupports5_10 j = {a, b, c} := by
  decide

theorem card_colSupports5_10 : ∀ j : Fin 10, (colSupports5_10 j).card = 3 := by
  decide

/-- For any row permutation `π` of `Fin 5`, `M_{5,10}` contains a column whose permuted word is
    `[true, false, true, false, true]`, giving 3 linear one-runs, 2 circular one-runs, and
    4 linear switches. -/
theorem mat5_10_exists_alternating_col (π : Equiv.Perm (Fin 5)) :
    ∃ j : Fin 10,
      (fun i : Fin 5 => mat5_10 (π i) j) =
        fun i : Fin 5 => decide (i = 0 ∨ i = 2 ∨ i = 4) := by
  have h02 : π 0 ≠ π 2 := fun h => absurd (π.injective h) (by decide)
  have h04 : π 0 ≠ π 4 := fun h => absurd (π.injective h) (by decide)
  have h24 : π 2 ≠ π 4 := fun h => absurd (π.injective h) (by decide)
  obtain ⟨j, hj⟩ := exists_col_mat5_10_of_triple (π 0) (π 2) (π 4) h02 h04 h24
  refine ⟨j, ?_⟩
  ext i
  simp only [mat5_10, hj, Finset.mem_insert, Finset.mem_singleton]
  have hiff : (π i = π 0 ∨ π i = π 2 ∨ π i = π 4) ↔ (i = 0 ∨ i = 2 ∨ i = 4) := by
    constructor
    · rintro (h | h | h)
      · exact Or.inl (π.injective h)
      · exact Or.inr (Or.inl (π.injective h))
      · exact Or.inr (Or.inr (π.injective h))
    · rintro (rfl | rfl | rfl) <;> simp
  exact decide_eq_decide.mpr hiff

private theorem alt5_stats :
    linearOneRuns (fun i : Fin 5 => decide (i = 0 ∨ i = 2 ∨ i = 4)) = 3 ∧
    circularOneRuns (fun i : Fin 5 => decide (i = 0 ∨ i = 2 ∨ i = 4)) = 2 ∧
    linearSwitches (fun i : Fin 5 => decide (i = 0 ∨ i = 2 ∨ i = 4)) = 4 := by
  decide

private theorem mat5_10_id_upper :
    (∀ j : Fin 10, linearOneRuns (fun i => mat5_10 i j) ≤ 3) ∧
    (∀ j : Fin 10, circularOneRuns (fun i => mat5_10 i j) ≤ 2) ∧
    (∀ j : Fin 10, linearSwitches (fun i => mat5_10 i j) ≤ 4) := by
  decide

/-- Complete certified optima for the separator matrix `M_{5,10}`:
    - linear one-run optimum = `3` (YES at 3, NO at 2),
    - circular one-run optimum = `2` (YES at 2, NO at 1),
    - linear switch optimum = `4` (YES at 4, NO at 3),
    - padded circular one-run optimum (`appendZeroRow M_{5,10}`) = `3`,
    - election crossing optimum (`matrixToElection M_{5,10}`) = `4`,
    - certified NO-instance of the unified reductions at both `k = 4` and `k = 5`. -/
theorem separator_M5_10 :
    HasLinearOneRunOrder mat5_10 3 ∧ ¬ HasLinearOneRunOrder mat5_10 2 ∧
    HasCircularOneRunOrder mat5_10 2 ∧ ¬ HasCircularOneRunOrder mat5_10 1 ∧
    HasLinearSwitchOrder mat5_10 4 ∧ ¬ HasLinearSwitchOrder mat5_10 3 ∧
    HasCircularOneRunOrder (appendZeroRow mat5_10) 3 ∧
      ¬ HasCircularOneRunOrder (appendZeroRow mat5_10) 2 ∧
    IsKCrossing (matrixToElection mat5_10) 4 ∧ ¬ IsKCrossing (matrixToElection mat5_10) 3 ∧
    ¬ HasLinearSwitchOrder (unifiedSwitchMatrix 4 mat5_10) 4 ∧
      ¬ IsKCrossing (unifiedCrossingElection 4 mat5_10) 4 ∧
    ¬ HasLinearSwitchOrder (unifiedSwitchMatrix 5 mat5_10) 5 ∧
      ¬ IsKCrossing (unifiedCrossingElection 5 mat5_10) 5 := by
  have hlin3 : HasLinearOneRunOrder mat5_10 3 := ⟨Equiv.refl _, mat5_10_id_upper.1⟩
  have hlin2 : ¬ HasLinearOneRunOrder mat5_10 2 := by
    rintro ⟨π, hπ⟩
    obtain ⟨j, hj⟩ := mat5_10_exists_alternating_col π
    have hle := hπ j
    rw [hj, alt5_stats.1] at hle
    omega
  have hcirc2 : HasCircularOneRunOrder mat5_10 2 := ⟨Equiv.refl _, mat5_10_id_upper.2.1⟩
  have hcirc1 : ¬ HasCircularOneRunOrder mat5_10 1 := by
    rintro ⟨π, hπ⟩
    obtain ⟨j, hj⟩ := mat5_10_exists_alternating_col π
    have hle := hπ j
    rw [hj, alt5_stats.2.1] at hle
    omega
  have hsw4 : HasLinearSwitchOrder mat5_10 4 := ⟨Equiv.refl _, mat5_10_id_upper.2.2⟩
  have hsw3 : ¬ HasLinearSwitchOrder mat5_10 3 := by
    rintro ⟨π, hπ⟩
    obtain ⟨j, hj⟩ := mat5_10_exists_alternating_col π
    have hle := hπ j
    rw [hj, alt5_stats.2.2] at hle
    omega
  have hpad3 : HasCircularOneRunOrder (appendZeroRow mat5_10) 3 :=
    (hasLinearOneRunOrder_iff_hasCircularOneRunOrder_appendZeroRow mat5_10 3).mp hlin3
  have hpad2 : ¬ HasCircularOneRunOrder (appendZeroRow mat5_10) 2 :=
    mt (hasLinearOneRunOrder_iff_hasCircularOneRunOrder_appendZeroRow mat5_10 2).mpr hlin2
  have hel4 : IsKCrossing (matrixToElection mat5_10) 4 :=
    (hasLinearSwitchOrder_iff_isKCrossing_matrixToElection mat5_10 4).mp hsw4
  have hel3 : ¬ IsKCrossing (matrixToElection mat5_10) 3 :=
    mt (hasLinearSwitchOrder_iff_isKCrossing_matrixToElection mat5_10 3).mpr hsw3
  have hu4 := (main_theorem_constantinescu_wattenhofer_conjectures_5_and_9 4 (by omega)).2 mat5_10
  have hu5 := (main_theorem_constantinescu_wattenhofer_conjectures_5_and_9 5 (by omega)).2 mat5_10
  exact ⟨hlin3, hlin2, hcirc2, hcirc1, hsw4, hsw3, hpad3, hpad2, hel4, hel3,
    mt hu4.1.mpr hlin2, mt hu4.2.1.mpr hlin2,
    mt hu5.1.mpr hlin2, mt hu5.2.1.mpr hlin2⟩

/-- The 6 weight-2 supports on `Fin 4` defining the separator matrix `M_{4,6}`. -/
def colSupports4_6 : Fin 6 → Finset (Fin 4)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {0, 2}
  | ⟨2, _⟩ => {0, 3}
  | ⟨3, _⟩ => {1, 2}
  | ⟨4, _⟩ => {1, 3}
  | ⟨5, _⟩ => {2, 3}

/-- The `4 × 6` separator matrix `M_{4,6}` containing all weight-2 columns on 4 rows. -/
def mat4_6 : BinaryMatrix 4 6 :=
  fun i j => decide (i ∈ colSupports4_6 j)

theorem exists_col_mat4_6_of_pair :
    ∀ a b : Fin 4, a ≠ b → ∃ j : Fin 6, colSupports4_6 j = {a, b} := by
  decide

/-- For any row permutation `π` of `Fin 4`, `M_{4,6}` contains a column whose permuted word is
    `[true, false, true, false]`, giving 2 linear one-runs, 2 circular one-runs, and
    3 linear switches. -/
theorem mat4_6_exists_alternating_col (π : Equiv.Perm (Fin 4)) :
    ∃ j : Fin 6,
      (fun i : Fin 4 => mat4_6 (π i) j) =
        fun i : Fin 4 => decide (i = 0 ∨ i = 2) := by
  have h02 : π 0 ≠ π 2 := fun h => absurd (π.injective h) (by decide)
  obtain ⟨j, hj⟩ := exists_col_mat4_6_of_pair (π 0) (π 2) h02
  refine ⟨j, ?_⟩
  ext i
  simp only [mat4_6, hj, Finset.mem_insert, Finset.mem_singleton]
  have hiff : (π i = π 0 ∨ π i = π 2) ↔ (i = 0 ∨ i = 2) := by
    constructor
    · rintro (h | h)
      · exact Or.inl (π.injective h)
      · exact Or.inr (π.injective h)
    · rintro (rfl | rfl) <;> simp
  exact decide_eq_decide.mpr hiff

private theorem alt4_stats :
    linearOneRuns (fun i : Fin 4 => decide (i = 0 ∨ i = 2)) = 2 ∧
    circularOneRuns (fun i : Fin 4 => decide (i = 0 ∨ i = 2)) = 2 ∧
    linearSwitches (fun i : Fin 4 => decide (i = 0 ∨ i = 2)) = 3 := by
  decide

private theorem mat4_6_id_upper :
    (∀ j : Fin 6, linearOneRuns (fun i => mat4_6 i j) ≤ 2) ∧
    (∀ j : Fin 6, circularOneRuns (fun i => mat4_6 i j) ≤ 2) ∧
    (∀ j : Fin 6, linearSwitches (fun i => mat4_6 i j) ≤ 3) := by
  decide

/-- Complete certified optima for the separator matrix `M_{4,6}`:
    - linear one-run optimum = `2` (YES at 2, NO at 1),
    - circular one-run optimum = `2` (YES at 2, NO at 1),
    - linear switch optimum = `3` (YES at 3, NO at 2),
    - padded circular one-run optimum (`appendZeroRow M_{4,6}`) = `2`,
    - election crossing optimum (`matrixToElection M_{4,6}`) = `3`,
    - certified YES-instance of the unified reductions at both `k = 4` and `k = 5`. -/
theorem separator_M4_6 :
    HasLinearOneRunOrder mat4_6 2 ∧ ¬ HasLinearOneRunOrder mat4_6 1 ∧
    HasCircularOneRunOrder mat4_6 2 ∧ ¬ HasCircularOneRunOrder mat4_6 1 ∧
    HasLinearSwitchOrder mat4_6 3 ∧ ¬ HasLinearSwitchOrder mat4_6 2 ∧
    HasCircularOneRunOrder (appendZeroRow mat4_6) 2 ∧
      ¬ HasCircularOneRunOrder (appendZeroRow mat4_6) 1 ∧
    IsKCrossing (matrixToElection mat4_6) 3 ∧ ¬ IsKCrossing (matrixToElection mat4_6) 2 ∧
    HasLinearSwitchOrder (unifiedSwitchMatrix 4 mat4_6) 4 ∧
      IsKCrossing (unifiedCrossingElection 4 mat4_6) 4 ∧
    HasLinearSwitchOrder (unifiedSwitchMatrix 5 mat4_6) 5 ∧
      IsKCrossing (unifiedCrossingElection 5 mat4_6) 5 := by
  have hlin2 : HasLinearOneRunOrder mat4_6 2 := ⟨Equiv.refl _, mat4_6_id_upper.1⟩
  have hlin1 : ¬ HasLinearOneRunOrder mat4_6 1 := by
    rintro ⟨π, hπ⟩
    obtain ⟨j, hj⟩ := mat4_6_exists_alternating_col π
    have hle := hπ j
    rw [hj, alt4_stats.1] at hle
    omega
  have hcirc2 : HasCircularOneRunOrder mat4_6 2 := ⟨Equiv.refl _, mat4_6_id_upper.2.1⟩
  have hcirc1 : ¬ HasCircularOneRunOrder mat4_6 1 := by
    rintro ⟨π, hπ⟩
    obtain ⟨j, hj⟩ := mat4_6_exists_alternating_col π
    have hle := hπ j
    rw [hj, alt4_stats.2.1] at hle
    omega
  have hsw3 : HasLinearSwitchOrder mat4_6 3 := ⟨Equiv.refl _, mat4_6_id_upper.2.2⟩
  have hsw2 : ¬ HasLinearSwitchOrder mat4_6 2 := by
    rintro ⟨π, hπ⟩
    obtain ⟨j, hj⟩ := mat4_6_exists_alternating_col π
    have hle := hπ j
    rw [hj, alt4_stats.2.2] at hle
    omega
  have hpad2 : HasCircularOneRunOrder (appendZeroRow mat4_6) 2 :=
    (hasLinearOneRunOrder_iff_hasCircularOneRunOrder_appendZeroRow mat4_6 2).mp hlin2
  have hpad1 : ¬ HasCircularOneRunOrder (appendZeroRow mat4_6) 1 :=
    mt (hasLinearOneRunOrder_iff_hasCircularOneRunOrder_appendZeroRow mat4_6 1).mpr hlin1
  have hel3 : IsKCrossing (matrixToElection mat4_6) 3 :=
    (hasLinearSwitchOrder_iff_isKCrossing_matrixToElection mat4_6 3).mp hsw3
  have hel2 : ¬ IsKCrossing (matrixToElection mat4_6) 2 :=
    mt (hasLinearSwitchOrder_iff_isKCrossing_matrixToElection mat4_6 2).mpr hsw2
  have hu4 := (main_theorem_constantinescu_wattenhofer_conjectures_5_and_9 4 (by omega)).2 mat4_6
  have hu5 := (main_theorem_constantinescu_wattenhofer_conjectures_5_and_9 5 (by omega)).2 mat4_6
  exact ⟨hlin2, hlin1, hcirc2, hcirc1, hsw3, hsw2, hpad2, hpad1, hel3, hel2,
    hu4.1.mp hlin2, hu4.2.1.mp hlin2,
    hu5.1.mp hlin2, hu5.2.1.mp hlin2⟩

end KCrossing
