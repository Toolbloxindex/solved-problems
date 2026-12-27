module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Hom.Basic
public import Mathlib.Tactic.Tauto

/-!
# Binary Words, Linear and Circular Switches, and Maximal One-Runs

This module formalizes the combinatorial foundations of `k`-switch binary matrix recognition and
linear/circular `r`-one-run binary matrix recognition:

1. Exact definitions of `linearSwitches`, `circularSwitches`, `linearOneRuns`, and
   `circularOneRuns` on finite binary words `Fin n → Bool`.
2. The exact linear telescoping identity
   `linearSwitches w + boolNat (w 0) + boolNat (w (n - 1)) = 2 * linearOneRuns w`
   for every nonempty binary word `w`.
3. The circular parity identity `circularSwitches w = 2 * circularOneRuns w` for every word
   containing at least one `false` entry (in particular, every nonconstant word), and
   Constantinescu and Wattenhofer's Lemma 13: for every `r ≥ 1`, a row order has at most `2 * r`
   linear switches per column if and only if it has at most `r` circular one-runs per column.
4. Wang and Lau's zero-row circular-to-linear equivalence (Lemma 2): appending an all-zero row
   reduces linear `r`-one-run recognition to circular `r`-one-run recognition, and hence to
   `2 * r`-switch recognition for every `r ≥ 1` (covering all even bounds `k = 2 * r ≥ 4` from
   `r ≥ 2`).
5. Subword monotonicity and zero-padding invariance for `linearOneRuns`, used in the odd-switch
   endpoint-guard reduction.
-/

@[expose] public section

namespace KCrossing

/-- An `n × m` binary matrix indexed by row `Fin n` and column `Fin m`. -/
abbrev BinaryMatrix (n m : ℕ) := Fin n → Fin m → Bool

/-- Convert a Boolean value to `0` or `1` in `ℕ`. -/
def boolNat (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem boolNat_false : boolNat false = 0 := rfl
@[simp] theorem boolNat_true : boolNat true = 1 := rfl

/-! ## Cyclic Index Arithmetic -/

/-- Cyclic successor `(i + 1) mod n` on `Fin n`. -/
def nextFin {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Cyclic predecessor `(i + n - 1) mod n` on `Fin n`. -/
def prevFin {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem prevFin_nextFin {n : ℕ} (i : Fin n) : prevFin (nextFin i) = i := by
  ext
  simp only [prevFin, nextFin]
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  by_cases h : i.val + 1 < n
  · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt h
    rw [hmod]
    have h1 : i.val + 1 + n - 1 = i.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hi : i.val + 1 = n := by omega
    rw [hi, Nat.mod_self]
    have h1 : 0 + n - 1 = n - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]
    omega

theorem nextFin_prevFin {n : ℕ} (i : Fin n) : nextFin (prevFin i) = i := by
  ext
  simp only [nextFin, prevFin]
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  by_cases h : i.val = 0
  · rw [h]
    have h1 : (0 + n - 1) % n = n - 1 := by
      have : 0 + n - 1 = n - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (i.val + n - 1) % n = i.val - 1 := by
      have : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt i.isLt]

/-- Cyclic predecessor as a permutation of `Fin n`. -/
def prevFinEquiv (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := prevFin
  invFun := nextFin
  left_inv := nextFin_prevFin
  right_inv := prevFin_nextFin

/-- Cyclic rotation `i ↦ (i + k) mod n` as a permutation of `Fin n`. -/
def rotFin {n : ℕ} (k : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  invFun i := ⟨(i.val + (n - k % n)) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  left_inv i := by
    ext
    dsimp only
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    have hkm : k % n < n := Nat.mod_lt k hn
    calc
      ((i.val + k) % n + (n - k % n)) % n
          = (i.val + k + (n - k % n)) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (i.val + (k % n + (n - k % n)) + n * (k / n)) % n := by
            congr 1
            have hdiv := Nat.div_add_mod k n
            omega
      _ = (i.val + n + n * (k / n)) % n := by
            congr 1; omega
      _ = i.val % n := by
            rw [Nat.add_mul_mod_self_left, Nat.add_mod_right]
      _ = i.val := Nat.mod_eq_of_lt i.isLt
  right_inv i := by
    ext
    dsimp only
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    have hkm : k % n < n := Nat.mod_lt k hn
    calc
      ((i.val + (n - k % n)) % n + k) % n
          = (i.val + (n - k % n) + k) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (i.val + ((n - k % n) + k % n) + n * (k / n)) % n := by
            congr 1
            have hdiv := Nat.div_add_mod k n
            omega
      _ = (i.val + n + n * (k / n)) % n := by
            congr 1; omega
      _ = i.val % n := by
            rw [Nat.add_mul_mod_self_left, Nat.add_mod_right]
      _ = i.val := Nat.mod_eq_of_lt i.isLt

theorem nextFin_rotFin {n : ℕ} (k : ℕ) (i : Fin n) :
    nextFin (rotFin k i) = rotFin k (nextFin i) := by
  ext
  simp only [nextFin, rotFin, Equiv.coe_fn_mk]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1
  omega

theorem prevFin_rotFin {n : ℕ} (k : ℕ) (i : Fin n) :
    prevFin (rotFin k i) = rotFin k (prevFin i) := by
  have h := congrArg prevFin (nextFin_rotFin k (prevFin i))
  rw [prevFin_nextFin, nextFin_prevFin] at h
  exact h.symm

/-- Decomposition of `Finset.univ` on `Fin (m + 1)` into `Fin.last m` and `Fin.castSuccEmb`. -/
private theorem fin_univ_eq_insert_last (m : ℕ) :
    (Finset.univ : Finset (Fin (m + 1))) =
      insert (Fin.last m) (Finset.univ.map Fin.castSuccEmb) := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
  by_cases h : i.val < m
  · right
    exact ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · left
    exact Fin.ext (by simp only [Fin.val_last]; omega)

/-! ## Word-Level Switch and One-Run Definitions -/

/-- Number of linear switches (adjacent positions with distinct bits) in `w : Fin n → Bool`. -/
def linearSwitches {n : ℕ} (w : Fin n → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin (n - 1))).filter (fun i =>
    w ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ ≠
      w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)).card

/-- Number of linear `false → true` transitions in `w : Fin n → Bool`. -/
def linearZeroToOne {n : ℕ} (w : Fin n → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin (n - 1))).filter (fun i =>
    w ⟨i.val, by omega⟩ = false ∧ w ⟨i.val + 1, by omega⟩ = true)).card

/-- Number of linear `true → false` transitions in `w : Fin n → Bool`. -/
def linearOneToZero {n : ℕ} (w : Fin n → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin (n - 1))).filter (fun i =>
    w ⟨i.val, by omega⟩ = true ∧ w ⟨i.val + 1, by omega⟩ = false)).card

/-- Number of cyclic switches (including wraparound from `n - 1` to `0`) in `w : Fin n → Bool`. -/
def circularSwitches {n : ℕ} (w : Fin n → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => w i ≠ w (nextFin i))).card

/-- Number of cyclic `false → true` transitions in `w : Fin n → Bool`. -/
def circularZeroToOne {n : ℕ} (w : Fin n → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => w i = false ∧ w (nextFin i) = true)).card

/-- Number of cyclic `true → false` transitions in `w : Fin n → Bool`. -/
def circularOneToZero {n : ℕ} (w : Fin n → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => w i = true ∧ w (nextFin i) = false)).card

/-- Predicate characterizing the start index of a maximal linear run (block) of `true`s. -/
def isLinearRunStart {n : ℕ} (w : Fin n → Bool) (i : Fin n) : Prop :=
  w i = true ∧ ∀ _h : 0 < i.val, w ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩ = false

instance {n : ℕ} (w : Fin n → Bool) (i : Fin n) : Decidable (isLinearRunStart w i) :=
  if h0 : 0 < i.val then
    let j : Fin n := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩
    decidable_of_iff (w i = true ∧ w j = false)
      ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h0⟩⟩
  else
    decidable_of_iff (w i = true)
      ⟨fun h1 => ⟨h1, fun h => absurd h h0⟩, fun h => h.1⟩

/-- Number of maximal linear blocks (runs) of ones in `w : Fin n → Bool`. -/
def linearOneRuns {n : ℕ} (w : Fin n → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun i => isLinearRunStart w i)).card

/-- Number of maximal circular blocks (runs) of ones in `w : Fin n → Bool`.
    An all-one nonempty word has `1` circular run; an empty or all-zero word has `0`;
    any word with at least one `false` has one circular run per `false → true` boundary. -/
def circularOneRuns {n : ℕ} (w : Fin n → Bool) : ℕ :=
  if ∃ i : Fin n, w i = false then
    ((Finset.univ : Finset (Fin n)).filter (fun i => w i = true ∧ w (prevFin i) = false)).card
  else
    if 0 < n then 1 else 0

/-! ## Elementary Word Identities -/

@[simp] theorem linearSwitches_zero (w : Fin 0 → Bool) : linearSwitches w = 0 := by
  simp [linearSwitches]

@[simp] theorem linearOneRuns_zero (w : Fin 0 → Bool) : linearOneRuns w = 0 := by
  simp [linearOneRuns]

@[simp] theorem circularSwitches_zero (w : Fin 0 → Bool) : circularSwitches w = 0 := by
  simp [circularSwitches]

@[simp] theorem circularOneRuns_zero (w : Fin 0 → Bool) : circularOneRuns w = 0 := by
  simp [circularOneRuns]

theorem linearSwitches_const {n : ℕ} (b : Bool) :
    linearSwitches (fun _ : Fin n => b) = 0 := by
  simp [linearSwitches]

theorem linearSwitches_not {n : ℕ} (w : Fin n → Bool) :
    linearSwitches (fun i => !(w i)) = linearSwitches w := by
  unfold linearSwitches
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases w ⟨i.val, by omega⟩ <;> cases w ⟨i.val + 1, by omega⟩ <;> simp

theorem linearSwitches_le_sub_one {n : ℕ} (w : Fin n → Bool) :
    linearSwitches w ≤ n - 1 := by
  calc
    linearSwitches w ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_filter_le _ _
    _ = n - 1 := by simp

theorem linearOneRuns_le_card_ones {n : ℕ} (w : Fin n → Bool) :
    linearOneRuns w ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => w i = true)).card := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.1

theorem linearSwitches_eq_add {n : ℕ} (w : Fin n → Bool) :
    linearSwitches w = linearZeroToOne w + linearOneToZero w := by
  unfold linearSwitches linearZeroToOne linearOneToZero
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    cases w ⟨i.val, by omega⟩ <;> cases w ⟨i.val + 1, by omega⟩ <;> simp
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rw [hi1.1] at hi2
    exact Bool.false_ne_true hi2.1

theorem circularSwitches_eq_add {n : ℕ} (w : Fin n → Bool) :
    circularSwitches w = circularZeroToOne w + circularOneToZero w := by
  unfold circularSwitches circularZeroToOne circularOneToZero
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    cases w i <;> cases w (nextFin i) <;> simp
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rw [hi1.1] at hi2
    exact Bool.false_ne_true hi2.1

/-! ## Telescoping Identity and Exact Switch-vs-One-Run Relation -/

theorem linearOneRuns_eq_start_add_zeroToOne {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) :
    linearOneRuns w = boolNat (w ⟨0, hn⟩) + linearZeroToOne w := by
  unfold linearOneRuns linearZeroToOne
  let S := (Finset.univ : Finset (Fin n)).filter (fun i => isLinearRunStart w i)
  let S0 := S.filter (fun i => i.val = 0)
  let Spos := S.filter (fun i => i.val ≠ 0)
  have hpart : S.card = S0.card + Spos.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [S0, Spos, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [S0, Spos, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
  rw [hpart]
  congr 1
  · cases h0 : w ⟨0, hn⟩
    · simp only [boolNat_false, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hieq : i = ⟨0, hn⟩ := Fin.ext hi.2
      have hstart : isLinearRunStart w i := hi.1
      rw [hieq] at hstart
      exact Bool.false_ne_true (h0.symm.trans hstart.1)
    · simp only [boolNat_true]
      have hS0 : S0 = {⟨0, hn⟩} := by
        ext i
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro ⟨_, hi0⟩
          exact Fin.ext hi0
        · intro hieq
          subst hieq
          exact ⟨⟨h0, fun h => absurd h (Nat.lt_irrefl 0)⟩, rfl⟩
      rw [hS0, Finset.card_singleton]
  · refine Finset.card_bij (fun i hi => ⟨i.val - 1, by
        simp only [Spos, S, Finset.mem_filter] at hi
        omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Spos, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hpos : 0 < i.val := Nat.pos_of_ne_zero hi.2
      have hsub : i.val - 1 + 1 = i.val := by omega
      refine ⟨hi.1.2 hpos, ?_⟩
      convert hi.1.1 using 2
      exact Fin.ext hsub
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Spos, S, Finset.mem_filter] at hi₁ hi₂
      have hval : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.val + 1, by omega⟩, ?_, ?_⟩
      · simp only [Spos, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨hj.2, fun _ => ?_⟩, by omega⟩
        convert hj.1 using 2
        exact Fin.ext (by dsimp only; omega)
      · exact Fin.ext (by dsimp only; omega)

/-- Auxiliary step-splitting lemma for `linearZeroToOne` on `m + 2`. -/
private theorem linearZeroToOne_succ (m : ℕ) (w : Fin (m + 2) → Bool) :
    linearZeroToOne w =
      linearZeroToOne (fun i : Fin (m + 1) => w i.castSucc) +
        (if w ⟨m, by omega⟩ = false ∧ w ⟨m + 1, by omega⟩ = true then 1 else 0) := by
  unfold linearZeroToOne
  change ((Finset.univ : Finset (Fin (m + 1))).filter
    (fun i => w ⟨i.val, by omega⟩ = false ∧ w ⟨i.val + 1, by omega⟩ = true)).card =
    ((Finset.univ : Finset (Fin m)).filter
      (fun i => w ⟨i.val, by omega⟩ = false ∧ w ⟨i.val + 1, by omega⟩ = true)).card +
    (if w ⟨m, by omega⟩ = false ∧ w ⟨m + 1, by omega⟩ = true then 1 else 0)
  rw [fin_univ_eq_insert_last m, Finset.filter_insert]
  simp only [Fin.val_last]
  have hnotmem : Fin.last m ∉ (Finset.univ.map Fin.castSuccEmb).filter
      (fun i : Fin (m + 1) => w ⟨i.val, by omega⟩ = false ∧ w ⟨i.val + 1, by omega⟩ = true) := by
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, not_and]
    intro h
    rcases h with ⟨j, hj⟩
    have := congrArg Fin.val hj
    simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at this
    omega
  have hmap : ((Finset.univ.map Fin.castSuccEmb).filter
      (fun i : Fin (m + 1) => w ⟨i.val, by omega⟩ = false ∧ w ⟨i.val + 1, by omega⟩ = true)).card =
      ((Finset.univ : Finset (Fin m)).filter
        (fun i => w ⟨i.val, by omega⟩ = false ∧ w ⟨i.val + 1, by omega⟩ = true)).card := by
    rw [Finset.filter_map, Finset.card_map]
    rfl
  split_ifs with hlast
  · rw [Finset.card_insert_of_notMem hnotmem, hmap]
  · rw [hmap]; omega

/-- Auxiliary step-splitting lemma for `linearOneToZero` on `m + 2`. -/
private theorem linearOneToZero_succ (m : ℕ) (w : Fin (m + 2) → Bool) :
    linearOneToZero w =
      linearOneToZero (fun i : Fin (m + 1) => w i.castSucc) +
        (if w ⟨m, by omega⟩ = true ∧ w ⟨m + 1, by omega⟩ = false then 1 else 0) := by
  unfold linearOneToZero
  change ((Finset.univ : Finset (Fin (m + 1))).filter
    (fun i => w ⟨i.val, by omega⟩ = true ∧ w ⟨i.val + 1, by omega⟩ = false)).card =
    ((Finset.univ : Finset (Fin m)).filter
      (fun i => w ⟨i.val, by omega⟩ = true ∧ w ⟨i.val + 1, by omega⟩ = false)).card +
    (if w ⟨m, by omega⟩ = true ∧ w ⟨m + 1, by omega⟩ = false then 1 else 0)
  rw [fin_univ_eq_insert_last m, Finset.filter_insert]
  simp only [Fin.val_last]
  have hnotmem : Fin.last m ∉ (Finset.univ.map Fin.castSuccEmb).filter
      (fun i : Fin (m + 1) => w ⟨i.val, by omega⟩ = true ∧ w ⟨i.val + 1, by omega⟩ = false) := by
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, not_and]
    intro h
    rcases h with ⟨j, hj⟩
    have := congrArg Fin.val hj
    simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at this
    omega
  have hmap : ((Finset.univ.map Fin.castSuccEmb).filter
      (fun i : Fin (m + 1) => w ⟨i.val, by omega⟩ = true ∧ w ⟨i.val + 1, by omega⟩ = false)).card =
      ((Finset.univ : Finset (Fin m)).filter
        (fun i => w ⟨i.val, by omega⟩ = true ∧ w ⟨i.val + 1, by omega⟩ = false)).card := by
    rw [Finset.filter_map, Finset.card_map]
    rfl
  split_ifs with hlast
  · rw [Finset.card_insert_of_notMem hnotmem, hmap]
  · rw [hmap]; omega

/-- Discrete telescoping identity for every nonempty binary word `w : Fin n → Bool`. -/
theorem linear_telescoping {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) :
    boolNat (w ⟨n - 1, by omega⟩) + linearOneToZero w =
      boolNat (w ⟨0, hn⟩) + linearZeroToOne w := by
  cases n with
  | zero => omega
  | succ m =>
    induction m with
    | zero =>
      have hz1 : linearOneToZero w = 0 := rfl
      have hz2 : linearZeroToOne w = 0 := rfl
      rw [hz1, hz2]
    | succ k ih =>
      have hih := ih (Nat.succ_pos k) (fun i => w i.castSucc)
      have hsub1 : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)).castSucc = ⟨k, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_castSucc]; omega)
      have hsub2 : (⟨k + 1 + 1 - 1, by omega⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)).castSucc = ⟨0, Nat.succ_pos (k + 1)⟩ := rfl
      rw [hsub1, h0] at hih
      rw [hsub2, linearOneToZero_succ, linearZeroToOne_succ]
      cases hm : w ⟨k, by omega⟩ <;> cases hm1 : w ⟨k + 1, by omega⟩ <;>
        simp only [hm, boolNat, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
          false_and, ↓reduceIte] at hih ⊢ <;> omega

/-- Master exact switch-vs-one-run identity for every nonempty binary word:
    `linearSwitches w + boolNat (w 0) + boolNat (w (n - 1)) = 2 * linearOneRuns w`. -/
theorem linearSwitches_add_endpoints {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) :
    linearSwitches w + boolNat (w ⟨0, hn⟩) + boolNat (w ⟨n - 1, by omega⟩) =
      2 * linearOneRuns w := by
  have h1 := linearSwitches_eq_add w
  have h2 := linearOneRuns_eq_start_add_zeroToOne hn w
  have h3 := linear_telescoping hn w
  omega

/-- When both endpoints of a nonempty binary word are `false`, the number of linear switches is
    exactly twice the number of maximal linear one-runs. -/
theorem linearSwitches_eq_two_mul_linearOneRuns_of_false_endpoints
    {n : ℕ} (hn : 0 < n) (w : Fin n → Bool)
    (hfirst : w ⟨0, hn⟩ = false) (hlast : w ⟨n - 1, by omega⟩ = false) :
    linearSwitches w = 2 * linearOneRuns w := by
  have h := linearSwitches_add_endpoints hn w
  rw [hfirst, hlast] at h
  simp only [boolNat_false] at h
  omega

/-! ## Circular Switch Identities and Constantinescu-Wattenhofer Lemma 13 -/

/-- Closing a nonempty linear word into a cycle adds `1` switch iff the endpoints differ. -/
theorem circularSwitches_eq_linear_add {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) :
    circularSwitches w =
      linearSwitches w + (if w ⟨n - 1, by omega⟩ ≠ w ⟨0, hn⟩ then 1 else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  unfold circularSwitches linearSwitches
  simp only [Nat.succ_sub_one]
  rw [fin_univ_eq_insert_last m, Finset.filter_insert]
  have hlast_next : nextFin (Fin.last m) = ⟨0, Nat.succ_pos m⟩ :=
    Fin.ext (Nat.mod_self (m + 1))
  have hnotmem : Fin.last m ∉ (Finset.univ.map Fin.castSuccEmb).filter
      (fun i : Fin (m + 1) => w i ≠ w (nextFin i)) := by
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, not_and]
    intro ⟨j, hj⟩
    have := congrArg Fin.val hj
    simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at this
    omega
  have hmap : ((Finset.univ.map Fin.castSuccEmb).filter
      (fun i : Fin (m + 1) => w i ≠ w (nextFin i))).card =
      ((Finset.univ : Finset (Fin m)).filter
        (fun i => w ⟨i.val, by omega⟩ ≠ w ⟨i.val + 1, by omega⟩)).card := by
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Fin.castSuccEmb_apply]
    have hnext : nextFin j.castSucc = ⟨j.val + 1, by omega⟩ := by
      ext
      simp only [nextFin, Fin.val_castSucc]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hnext]
    rfl
  rw [hlast_next]
  by_cases hdiff : w (Fin.last m) ≠ w ⟨0, hn⟩
  · have hdiff' : w ⟨m, by omega⟩ ≠ w ⟨0, hn⟩ := hdiff
    rw [ite_eq_left hdiff, ite_eq_left hdiff', Finset.card_insert_of_notMem hnotmem, hmap]
  · have hdiff' : ¬(w ⟨m, by omega⟩ ≠ w ⟨0, hn⟩) := hdiff
    rw [ite_eq_right hdiff, ite_eq_right hdiff', hmap]; omega

theorem linearSwitches_le_circularSwitches {n : ℕ} (w : Fin n → Bool) :
    linearSwitches w ≤ circularSwitches w := by
  by_cases hn : 0 < n
  · rw [circularSwitches_eq_linear_add hn w]
    omega
  · have h0 : n = 0 := by omega
    subst h0
    simp

theorem circularSwitches_le_linearSwitches_add_one {n : ℕ} (w : Fin n → Bool) :
    circularSwitches w ≤ linearSwitches w + 1 := by
  by_cases hn : 0 < n
  · rw [circularSwitches_eq_linear_add hn w]
    split_ifs <;> omega
  · have h0 : n = 0 := by omega
    subst h0
    simp

private theorem circularZeroToOne_eq_linear_add {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) :
    circularZeroToOne w =
      linearZeroToOne w +
        (if w ⟨n - 1, by omega⟩ = false ∧ w ⟨0, hn⟩ = true then 1 else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  unfold circularZeroToOne linearZeroToOne
  simp only [Nat.succ_sub_one]
  rw [fin_univ_eq_insert_last m, Finset.filter_insert]
  have hlast_next : nextFin (Fin.last m) = ⟨0, Nat.succ_pos m⟩ :=
    Fin.ext (Nat.mod_self (m + 1))
  have hnotmem : Fin.last m ∉ (Finset.univ.map Fin.castSuccEmb).filter
      (fun i : Fin (m + 1) => w i = false ∧ w (nextFin i) = true) := by
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, not_and]
    intro ⟨j, hj⟩
    have := congrArg Fin.val hj
    simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at this
    omega
  have hmap : ((Finset.univ.map Fin.castSuccEmb).filter
      (fun i : Fin (m + 1) => w i = false ∧ w (nextFin i) = true)).card =
      ((Finset.univ : Finset (Fin m)).filter
        (fun i => w ⟨i.val, by omega⟩ = false ∧ w ⟨i.val + 1, by omega⟩ = true)).card := by
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Fin.castSuccEmb_apply]
    have hnext : nextFin j.castSucc = ⟨j.val + 1, by omega⟩ := by
      ext
      simp only [nextFin, Fin.val_castSucc]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hnext]
    rfl
  rw [hlast_next]
  by_cases hdiff : w (Fin.last m) = false ∧ w ⟨0, hn⟩ = true
  · have hdiff' : w ⟨m, by omega⟩ = false ∧ w ⟨0, hn⟩ = true := hdiff
    rw [ite_eq_left hdiff, ite_eq_left hdiff', Finset.card_insert_of_notMem hnotmem, hmap]
  · have hdiff' : ¬(w ⟨m, by omega⟩ = false ∧ w ⟨0, hn⟩ = true) := hdiff
    rw [ite_eq_right hdiff, ite_eq_right hdiff', hmap]; omega

private theorem circularOneToZero_eq_linear_add {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) :
    circularOneToZero w =
      linearOneToZero w +
        (if w ⟨n - 1, by omega⟩ = true ∧ w ⟨0, hn⟩ = false then 1 else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  unfold circularOneToZero linearOneToZero
  simp only [Nat.succ_sub_one]
  rw [fin_univ_eq_insert_last m, Finset.filter_insert]
  have hlast_next : nextFin (Fin.last m) = ⟨0, Nat.succ_pos m⟩ :=
    Fin.ext (Nat.mod_self (m + 1))
  have hnotmem : Fin.last m ∉ (Finset.univ.map Fin.castSuccEmb).filter
      (fun i : Fin (m + 1) => w i = true ∧ w (nextFin i) = false) := by
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, not_and]
    intro ⟨j, hj⟩
    have := congrArg Fin.val hj
    simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at this
    omega
  have hmap : ((Finset.univ.map Fin.castSuccEmb).filter
      (fun i : Fin (m + 1) => w i = true ∧ w (nextFin i) = false)).card =
      ((Finset.univ : Finset (Fin m)).filter
        (fun i => w ⟨i.val, by omega⟩ = true ∧ w ⟨i.val + 1, by omega⟩ = false)).card := by
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Fin.castSuccEmb_apply]
    have hnext : nextFin j.castSucc = ⟨j.val + 1, by omega⟩ := by
      ext
      simp only [nextFin, Fin.val_castSucc]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hnext]
    rfl
  rw [hlast_next]
  by_cases hdiff : w (Fin.last m) = true ∧ w ⟨0, hn⟩ = false
  · have hdiff' : w ⟨m, by omega⟩ = true ∧ w ⟨0, hn⟩ = false := hdiff
    rw [ite_eq_left hdiff, ite_eq_left hdiff', Finset.card_insert_of_notMem hnotmem, hmap]
  · have hdiff' : ¬(w ⟨m, by omega⟩ = true ∧ w ⟨0, hn⟩ = false) := hdiff
    rw [ite_eq_right hdiff, ite_eq_right hdiff', hmap]; omega

/-- On a cycle, the number of `0 → 1` transitions equals the number of `1 → 0` transitions. -/
theorem circularZeroToOne_eq_circularOneToZero {n : ℕ} (w : Fin n → Bool) :
    circularZeroToOne w = circularOneToZero w := by
  by_cases hn : 0 < n
  · rw [circularZeroToOne_eq_linear_add hn w, circularOneToZero_eq_linear_add hn w]
    have ht := linear_telescoping hn w
    cases h0 : w ⟨0, hn⟩ <;> cases hlast : w ⟨n - 1, by omega⟩ <;>
      simp only [h0, hlast, boolNat, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
        false_and, ↓reduceIte] at ht ⊢ <;> omega
  · have h0 : n = 0 := by omega
    subst h0
    simp [circularZeroToOne, circularOneToZero]

/-- For any word containing at least one `false`, `circularOneRuns w = circularZeroToOne w`. -/
theorem circularOneRuns_eq_circularZeroToOne_of_exists_false {n : ℕ} (w : Fin n → Bool)
    (hf : ∃ i : Fin n, w i = false) :
    circularOneRuns w = circularZeroToOne w := by
  unfold circularOneRuns circularZeroToOne
  rw [ite_eq_left hf]
  refine Finset.card_bij (fun i _ => prevFin i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [nextFin_prevFin]
    exact ⟨hi.2, hi.1⟩
  · intro i₁ _ i₂ _ h
    have := congrArg nextFin h
    rwa [nextFin_prevFin, nextFin_prevFin] at this
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨nextFin j, ?_, prevFin_nextFin j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, prevFin_nextFin]
    exact ⟨hj.2, hj.1⟩

/-- Exact circular switch-vs-one-run parity identity: for every binary word with at least one
    `false` (in particular, every nonconstant word), `circularSwitches w = 2 * circularOneRuns w`. -/
theorem circularSwitches_eq_two_mul_circularOneRuns_of_exists_false {n : ℕ} (w : Fin n → Bool)
    (hf : ∃ i : Fin n, w i = false) :
    circularSwitches w = 2 * circularOneRuns w := by
  rw [circularSwitches_eq_add, ← circularZeroToOne_eq_circularOneToZero,
    circularOneRuns_eq_circularZeroToOne_of_exists_false w hf]
  omega

/-- Exact circular switch-vs-one-run identity for every nonconstant binary word. -/
theorem circularSwitches_eq_two_mul_circularOneRuns_of_nonconst {n : ℕ} (w : Fin n → Bool)
    (hnc : ∃ i j : Fin n, w i ≠ w j) :
    circularSwitches w = 2 * circularOneRuns w := by
  apply circularSwitches_eq_two_mul_circularOneRuns_of_exists_false
  rcases hnc with ⟨i, j, hij⟩
  cases hi : w i
  · exact ⟨i, hi⟩
  · cases hj : w j
    · exact ⟨j, hj⟩
    · rw [hi, hj] at hij; exact absurd rfl hij

/-- Constantinescu-Wattenhofer Lemma 13 (word level): for every `r ≥ 1`, a binary word has at most
    `2 * r` linear switches if and only if it has at most `r` circular one-runs. -/
theorem linearSwitches_le_two_mul_iff_circularOneRuns_le {n r : ℕ} (hr : 1 ≤ r)
    (w : Fin n → Bool) :
    linearSwitches w ≤ 2 * r ↔ circularOneRuns w ≤ r := by
  by_cases hf : ∃ i : Fin n, w i = false
  · have hpar := circularSwitches_eq_two_mul_circularOneRuns_of_exists_false w hf
    have hle := linearSwitches_le_circularSwitches w
    have hge := circularSwitches_le_linearSwitches_add_one w
    omega
  · have hall : ∀ i : Fin n, w i = true := fun i =>
      Bool.eq_true_of_not_eq_false (fun h => hf ⟨i, h⟩)
    have hsw : linearSwitches w = 0 := by
      have : w = fun _ => true := funext hall
      rw [this, linearSwitches_const]
    have hcr : circularOneRuns w ≤ 1 := by
      unfold circularOneRuns
      rw [ite_eq_right hf]
      split_ifs <;> omega
    omega

/-! ## Rotation Invariance of Circular Statistics -/

theorem circularSwitches_comp_rotFin {n : ℕ} (k : ℕ) (w : Fin n → Bool) :
    circularSwitches (fun i => w (rotFin k i)) = circularSwitches w := by
  unfold circularSwitches
  refine Finset.card_bij (fun i _ => rotFin k i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [nextFin_rotFin]
    exact hi
  · intro i₁ _ i₂ _ h
    exact (rotFin k).injective h
  · intro j hj
    refine ⟨(rotFin k).symm j, ?_, (rotFin k).apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [← nextFin_rotFin, (rotFin k).apply_symm_apply]
    exact hj

theorem circularOneRuns_comp_rotFin {n : ℕ} (k : ℕ) (w : Fin n → Bool) :
    circularOneRuns (fun i => w (rotFin k i)) = circularOneRuns w := by
  unfold circularOneRuns
  have hex : (∃ i : Fin n, w (rotFin k i) = false) ↔ (∃ i : Fin n, w i = false) := by
    constructor
    · rintro ⟨i, hi⟩; exact ⟨rotFin k i, hi⟩
    · rintro ⟨j, hj⟩; exact ⟨(rotFin k).symm j, by simpa using hj⟩
  by_cases hf : ∃ i : Fin n, w i = false
  · rw [ite_eq_left (hex.mpr hf), ite_eq_left hf]
    refine Finset.card_bij (fun i _ => rotFin k i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [prevFin_rotFin]
      exact hi
    · intro i₁ _ i₂ _ h
      exact (rotFin k).injective h
    · intro j hj
      refine ⟨(rotFin k).symm j, ?_, (rotFin k).apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [← prevFin_rotFin, (rotFin k).apply_symm_apply]
      exact hj
  · rw [ite_eq_right (mt hex.mp hf), ite_eq_right hf]

/-! ## Binary Matrix Recognition Predicates and Even-Bound Theorems -/

/-- A binary matrix `M` has a row ordering in which every column has at most `r` maximal
    linear runs of ones. -/
def HasLinearOneRunOrder {n m : ℕ} (M : BinaryMatrix n m) (r : ℕ) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ j : Fin m, linearOneRuns (fun i => M (π i) j) ≤ r

/-- A binary matrix `M` has a row ordering in which every column has at most `r` maximal
    circular runs of ones. -/
def HasCircularOneRunOrder {n m : ℕ} (M : BinaryMatrix n m) (r : ℕ) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ j : Fin m, circularOneRuns (fun i => M (π i) j) ≤ r

/-- A binary matrix `M` has a row ordering in which every column has at most `k` linear
    switches. -/
def HasLinearSwitchOrder {n m : ℕ} (M : BinaryMatrix n m) (k : ℕ) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ j : Fin m, linearSwitches (fun i => M (π i) j) ≤ k

/-- Constantinescu-Wattenhofer Lemma 13 (permutation-level): for every `r ≥ 1`, a row order `π`
    gives at most `2 * r` linear switches per column iff it gives at most `r` circular one-runs
    per column. -/
theorem linearSwitchOrder_two_mul_iff_circularOneRunOrder {n m r : ℕ} (hr : 1 ≤ r)
    (M : BinaryMatrix n m) (π : Equiv.Perm (Fin n)) :
    (∀ j : Fin m, linearSwitches (fun i => M (π i) j) ≤ 2 * r) ↔
      (∀ j : Fin m, circularOneRuns (fun i => M (π i) j) ≤ r) := by
  constructor <;> intro h j
  · exact (linearSwitches_le_two_mul_iff_circularOneRuns_le hr _).mp (h j)
  · exact (linearSwitches_le_two_mul_iff_circularOneRuns_le hr _).mpr (h j)

/-- Constantinescu-Wattenhofer Lemma 13 (matrix-level): for every `r ≥ 1`, `2 * r`-switch
    recognition and circular `r`-one-run recognition are identical matrix properties. -/
theorem hasLinearSwitchOrder_two_mul_iff_hasCircularOneRunOrder {n m r : ℕ} (hr : 1 ≤ r)
    (M : BinaryMatrix n m) :
    HasLinearSwitchOrder M (2 * r) ↔ HasCircularOneRunOrder M r := by
  constructor <;> rintro ⟨π, hπ⟩
  · exact ⟨π, (linearSwitchOrder_two_mul_iff_circularOneRunOrder hr M π).mp hπ⟩
  · exact ⟨π, (linearSwitchOrder_two_mul_iff_circularOneRunOrder hr M π).mpr hπ⟩

/-! ## Wang-Lau Zero-Row Reduction (Lemma 2) -/

/-- Append a distinguished all-zero row (at index `n`) to an `n × m` binary matrix. -/
def appendZeroRow {n m : ℕ} (M : BinaryMatrix n m) : BinaryMatrix (n + 1) m :=
  fun i j => if h : i.val < n then M ⟨i.val, h⟩ j else false

/-- Word-level zero-cut identity: appending `false` at position `n` turns linear one-runs into
    circular one-runs identically. -/
theorem circularOneRuns_of_last_false {n : ℕ} (v : Fin (n + 1) → Bool)
    (hlast : v ⟨n, Nat.lt_succ_self n⟩ = false) :
    circularOneRuns v = linearOneRuns (fun i : Fin n => v i.castSucc) := by
  unfold circularOneRuns linearOneRuns
  rw [ite_eq_left ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩]
  refine Finset.card_bij (fun i hi => ⟨i.val, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hge
      have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
      rw [hieq, hlast] at hi
      exact Bool.false_ne_true hi.1⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨hi.1, fun hpos => ?_⟩
    have hlt : i.val < n := by
      by_contra hge
      have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
      rw [hieq, hlast] at hi
      exact Bool.false_ne_true hi.1
    have hprev : prevFin i = ⟨i.val - 1, by omega⟩ := by
      ext
      simp only [prevFin]
      dsimp only at hpos
      have h1 : i.val + (n + 1) - 1 = (i.val - 1) + (n + 1) := by omega
      have h2 : i.val - 1 < n + 1 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    rw [hprev] at hi
    exact hi.2
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.castSucc, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hj.1, ?_⟩
    by_cases h0 : j.val = 0
    · have hprev : prevFin j.castSucc = ⟨n, Nat.lt_succ_self n⟩ := by
        ext
        simp only [prevFin, Fin.val_castSucc, h0]
        have h1 : 0 + (n + 1) - 1 = n := by omega
        rw [h1, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
      rw [hprev]
      exact hlast
    · have hpos : 0 < j.val := Nat.pos_of_ne_zero h0
      have hprev : prevFin j.castSucc = ⟨j.val - 1, by omega⟩ := by
        ext
        simp only [prevFin, Fin.val_castSucc]
        have h1 : j.val + (n + 1) - 1 = (j.val - 1) + (n + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hprev]
      exact hj.2 hpos

/-- Extend a permutation of `Fin n` to `Fin (n + 1)` fixing `Fin.last n`. -/
def extendPermFixLast {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := if h : i.val < n then (π ⟨i.val, h⟩).castSucc else Fin.last n
  invFun i := if h : i.val < n then (π.symm ⟨i.val, h⟩).castSucc else Fin.last n
  left_inv i := by
    by_cases h : i.val < n
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt]
      ext
      simp only [Fin.val_castSucc, Fin.eta, Equiv.symm_apply_apply]
    · have hi : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
      subst hi
      simp [Fin.last]
  right_inv i := by
    by_cases h : i.val < n
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt]
      ext
      simp only [Fin.val_castSucc, Fin.eta, Equiv.apply_symm_apply]
    · have hi : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
      subst hi
      simp [Fin.last]

/-- Restrict a permutation of `Fin (n + 1)` that fixes `Fin.last n` to a permutation of `Fin n`. -/
def restrictPermFixLast {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (hfix : σ (Fin.last n) = Fin.last n) : Equiv.Perm (Fin n) :=
  let hlt : ∀ i : Fin n, (σ i.castSucc).val < n := fun i => by
    by_contra hge
    have heq : σ i.castSucc = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
    have hci : i.castSucc = Fin.last n := σ.injective (heq.trans hfix.symm)
    have := congrArg Fin.val hci
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega
  let hinv_fix : σ.symm (Fin.last n) = Fin.last n := by
    rw [Equiv.symm_apply_eq]; exact hfix.symm
  let hlt_inv : ∀ i : Fin n, (σ.symm i.castSucc).val < n := fun i => by
    by_contra hge
    have heq : σ.symm i.castSucc = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
    have hci : i.castSucc = Fin.last n := σ.symm.injective (heq.trans hinv_fix.symm)
    have := congrArg Fin.val hci
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega
  { toFun := fun i => ⟨(σ i.castSucc).val, hlt i⟩
    invFun := fun i => ⟨(σ.symm i.castSucc).val, hlt_inv i⟩
    left_inv := fun i => by
      ext
      dsimp only
      have hcast : (⟨(σ i.castSucc).val, hlt i⟩ : Fin n).castSucc = σ i.castSucc :=
        Fin.ext rfl
      rw [hcast, Equiv.symm_apply_apply]
      rfl
    right_inv := fun i => by
      ext
      dsimp only
      have hcast : (⟨(σ.symm i.castSucc).val, hlt_inv i⟩ : Fin n).castSucc = σ.symm i.castSucc :=
        Fin.ext rfl
      rw [hcast, Equiv.apply_symm_apply]
      rfl }

/-- Wang-Lau Lemma 2 (§3): appending an all-zero row yields an exact reduction between linear
    `r`-one-run recognition and circular `r`-one-run recognition for every `r : ℕ`. -/
theorem hasLinearOneRunOrder_iff_hasCircularOneRunOrder_appendZeroRow {n m : ℕ}
    (M : BinaryMatrix n m) (r : ℕ) :
    HasLinearOneRunOrder M r ↔ HasCircularOneRunOrder (appendZeroRow M) r := by
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨extendPermFixLast π, fun j => ?_⟩
    have hlast : appendZeroRow M (extendPermFixLast π ⟨n, Nat.lt_succ_self n⟩) j = false := by
      simp [appendZeroRow, extendPermFixLast, Fin.last]
    rw [circularOneRuns_of_last_false _ hlast]
    have hword : (fun i : Fin n => appendZeroRow M (extendPermFixLast π i.castSucc) j) =
        (fun i : Fin n => M (π i) j) := by
      ext i
      simp [appendZeroRow, extendPermFixLast]
    rw [hword]
    exact hπ j
  · rintro ⟨σ, hσ⟩
    let p : Fin (n + 1) := σ.symm (Fin.last n)
    let σ' : Equiv.Perm (Fin (n + 1)) := (rotFin (p.val + 1)).trans σ
    have hrot_last : rotFin (p.val + 1) (Fin.last n) = p := by
      ext
      simp only [rotFin, Equiv.coe_fn_mk, Fin.val_last]
      have h1 : n + (p.val + 1) = p.val + (n + 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
    have hfix : σ' (Fin.last n) = Fin.last n := by
      simp only [σ', Equiv.trans_apply, hrot_last, p, Equiv.apply_symm_apply]
    refine ⟨restrictPermFixLast σ' hfix, fun j => ?_⟩
    have hlast : appendZeroRow M (σ' ⟨n, Nat.lt_succ_self n⟩) j = false := by
      change appendZeroRow M (σ' (Fin.last n)) j = false
      rw [hfix]
      simp [appendZeroRow, Fin.last]
    have hcut := circularOneRuns_of_last_false (fun i => appendZeroRow M (σ' i) j) hlast
    have hword : (fun i : Fin n => appendZeroRow M (σ' i.castSucc) j) =
        (fun i : Fin n => M (restrictPermFixLast σ' hfix i) j) := by
      ext i
      have hlt : (σ' i.castSucc).val < n := (restrictPermFixLast σ' hfix i).isLt
      simp only [appendZeroRow, hlt, ↓reduceDIte, restrictPermFixLast, Equiv.coe_fn_mk]
    rw [← hword, ← hcut]
    have hrot_eq : circularOneRuns (fun i => appendZeroRow M (σ' i) j) =
        circularOneRuns (fun i => appendZeroRow M (σ i) j) :=
      circularOneRuns_comp_rotFin (p.val + 1) (fun i => appendZeroRow M (σ i) j)
    rw [hrot_eq]
    exact hσ j

/-- Combined even-bound reduction (Wang-Lau §3 + Constantinescu-Wattenhofer Lemma 13):
    for every `r ≥ 1`, `M` has a linear `r`-one-run row order iff `appendZeroRow M` has a
    `(2 * r)`-switch row order. -/
theorem even_switch_reduction {n m r : ℕ} (hr : 1 ≤ r) (M : BinaryMatrix n m) :
    HasLinearOneRunOrder M r ↔ HasLinearSwitchOrder (appendZeroRow M) (2 * r) :=
  (hasLinearOneRunOrder_iff_hasCircularOneRunOrder_appendZeroRow M r).trans
    (hasLinearSwitchOrder_two_mul_iff_hasCircularOneRunOrder hr (appendZeroRow M)).symm

/-! ## Subword Deletion Monotonicity and Zero-Padding Invariance -/

/-- Deleting any subset of `false` positions from a binary word never increases `linearOneRuns`. -/
theorem linearOneRuns_comp_orderEmb_le_of_outside_false {n N : ℕ}
    (w : Fin N → Bool) (f : Fin n ↪o Fin N)
    (hfalse : ∀ x : Fin N, x ∉ Set.range f → w x = false) :
    linearOneRuns (fun i => w (f i)) ≤ linearOneRuns w := by
  unfold linearOneRuns
  refine Finset.card_le_card_of_injOn (fun i => f i) ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨hi.1, fun hpos => ?_⟩
    let y : Fin N := ⟨(f i).val - 1, by omega⟩
    by_cases hy : y ∈ Set.range f
    · rcases hy with ⟨j, hj⟩
      have hlt_val : (f j).val < (f i).val := by
        have := congrArg Fin.val hj
        dsimp only [y] at this
        omega
      have hji : j < i := f.lt_iff_lt.mp hlt_val
      have hi_pos : 0 < i.val := by omega
      have hjeq : j = ⟨i.val - 1, by omega⟩ := by
        by_contra hne
        have hlt2 : j < ⟨i.val - 1, by omega⟩ := by
          change j.val < i.val - 1
          have : j.val ≠ i.val - 1 := fun h => hne (Fin.ext h)
          have : j.val < i.val := hji
          omega
        have hf1 : (f j).val < (f ⟨i.val - 1, by omega⟩).val := f.lt_iff_lt.mpr hlt2
        have hf2 : (f ⟨i.val - 1, by omega⟩).val < (f i).val :=
          f.lt_iff_lt.mpr (show (⟨i.val - 1, by omega⟩ : Fin n) < i by
            change i.val - 1 < i.val; omega)
        have := congrArg Fin.val hj
        dsimp only [y] at this
        omega
      change w y = false
      rw [← hj, hjeq]
      exact hi.2 hi_pos
    · exact hfalse y hy
  · intro i₁ _ i₂ _ h
    exact f.injective h

/-- Framing a binary word with a leading `false`, trailing `false` padding, and a final `false`
    preserves `linearOneRuns` identically. -/
theorem linearOneRuns_framed_false {n P : ℕ} (hnP : n ≤ P) (w : Fin (P + 2) → Bool)
    (hzero : w ⟨0, by omega⟩ = false)
    (hpad : ∀ i : Fin (P + 2), n + 1 ≤ i.val → w i = false) :
    linearOneRuns w = linearOneRuns (fun i : Fin n => w ⟨i.val + 1, by omega⟩) := by
  unfold linearOneRuns
  refine Finset.card_bij (fun x hx => ⟨x.val - 1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx0 : x.val ≠ 0 := by
        intro h0
        have : x = ⟨0, by omega⟩ := Fin.ext h0
        have hw := hx.1
        rw [this, hzero] at hw
        exact Bool.false_ne_true hw
      have hxn : x.val < n + 1 := by
        by_contra hge
        have hf := hpad x (by omega)
        have hw := hx.1
        rw [hf] at hw
        exact Bool.false_ne_true hw
      omega⟩) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hx0 : 0 < x.val := by
      by_contra h0
      have : x = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hw := hx.1
      rw [this, hzero] at hw
      exact Bool.false_ne_true hw
    refine ⟨?_, fun hpos => ?_⟩
    · convert hx.1 using 2
      exact Fin.ext (by dsimp only; omega)
    · convert hx.2 hx0 using 2
      exact Fin.ext (by dsimp only at hpos ⊢; omega)
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    have h1 : x₁.val ≠ 0 := fun h0 => by
      have : x₁ = ⟨0, by omega⟩ := Fin.ext h0
      have hw := hx₁.1
      rw [this, hzero] at hw; exact Bool.false_ne_true hw
    have h2 : x₂.val ≠ 0 := fun h0 => by
      have : x₂ = ⟨0, by omega⟩ := Fin.ext h0
      have hw := hx₂.1
      rw [this, hzero] at hw; exact Bool.false_ne_true hw
    have hval := congrArg Fin.val heq
    dsimp only at hval
    exact Fin.ext (by omega)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hi.1, fun _ => ?_⟩
    by_cases hi0 : i.val = 0
    · convert hzero using 2
      exact Fin.ext (by dsimp only; omega)
    · convert hi.2 (Nat.pos_of_ne_zero hi0) using 2
      exact Fin.ext (by dsimp only; omega)

end KCrossing
