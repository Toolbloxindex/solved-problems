module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Hom.Basic
public import Mathlib.Tactic.Tauto

/-!
# NP-completeness of k-switch matrix and k-crossing election recognition for every fixed k >= 4

This module states the five headline theorems of
[the manuscript](https://doi.org/10.5281/zenodo.25018894) settling Conjectures 5 and 9 of
Constantinescu and Wattenhofer (IJCAI 2022, `arXiv:2205.00474v2`) together with the
Wang-Lau circular one-run reduction corresponding to Conjecture 12.
-/

set_option warn.sorry false

@[expose] public section

namespace KCrossing

/-- An `n × m` binary matrix indexed by row `Fin n` and column `Fin m`. -/
abbrev BinaryMatrix (n m : ℕ) := Fin n → Fin m → Bool

/-- Cyclic predecessor `(i + n - 1) mod n` on `Fin n`. -/
def prevFin {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Number of linear switches (adjacent positions with distinct bits) in `w : Fin n → Bool`. -/
def linearSwitches {n : ℕ} (w : Fin n → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin (n - 1))).filter (fun i =>
    w ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ ≠
      w ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)).card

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

/-- Number of maximal circular blocks (runs) of ones in `w : Fin n → Bool`. -/
def circularOneRuns {n : ℕ} (w : Fin n → Bool) : ℕ :=
  if ∃ i : Fin n, w i = false then
    ((Finset.univ : Finset (Fin n)).filter (fun i => w i = true ∧ w (prevFin i) = false)).card
  else
    if 0 < n then 1 else 0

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

/-- Append a distinguished all-zero row (at index `n`) to an `n × m` binary matrix. -/
def appendZeroRow {n m : ℕ} (M : BinaryMatrix n m) : BinaryMatrix (n + 1) m :=
  fun i j => if h : i.val < n then M ⟨i.val, h⟩ j else false

/-- Guard column indicator supported on `{a} ∪ S`. -/
def guardColumn {N : ℕ} (a : Fin N) (S : Finset (Fin N)) (x : Fin N) : Bool :=
  decide (x = a ∨ x ∈ S)

/-- A row permutation `π` places `{s, t}` at the two endpoints `{0, N - 1}`. -/
def placesAtEndpoints {N : ℕ} (hN : 0 < N) (s t : Fin N) (π : Equiv.Perm (Fin N)) : Prop :=
  ({π ⟨0, hN⟩, π ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩} : Finset (Fin N)) = {s, t}

/-- Number of data+padding rows before adding the two marked rows `s, t`. -/
def oddGuardBaseRows (r n : ℕ) : ℕ := max n (2 * r + 3)

/-- Total number of rows in `oddGuardMatrix r M`: `max n (2 * r + 3) + 2`. -/
def oddGuardRows (r n : ℕ) : ℕ := max n (2 * r + 3) + 2

/-- Number of auxiliary guard columns: `2 * Nat.choose (2 * r + 3) r`. -/
def oddGuardColCount (r : ℕ) : ℕ := 2 * Nat.choose (2 * r + 3) r

/-- Total number of columns in `oddGuardMatrix r M`: `m + 2 * Nat.choose (2 * r + 3) r`. -/
def oddGuardCols (r m : ℕ) : ℕ := m + 2 * Nat.choose (2 * r + 3) r

/-- First marked row `s`, at index `max n (2 * r + 3)`. -/
def markedRowS (r n : ℕ) : Fin (oddGuardRows r n) :=
  ⟨oddGuardBaseRows r n, Nat.lt_add_of_pos_right Nat.zero_lt_two⟩

/-- Second marked row `t`, at index `max n (2 * r + 3) + 1`. -/
def markedRowT (r n : ℕ) : Fin (oddGuardRows r n) :=
  ⟨oddGuardBaseRows r n + 1, Nat.lt_succ_self (oddGuardBaseRows r n + 1)⟩

/-- Embedding of the `(2 * r + 3)`-row test pool into `Fin (oddGuardRows r n)`. -/
def testPoolEmb (r n : ℕ) : Fin (2 * r + 3) ↪ Fin (oddGuardRows r n) where
  toFun i := ⟨i.val, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le i.isLt (Nat.le_max_right n (2 * r + 3))) (Nat.le_add_right _ 2)⟩
  inj' i₁ i₂ h := Fin.ext (by simpa using congrArg Fin.val h)

/-- Index type for the `2 * Nat.choose (2 * r + 3) r` guard columns. -/
abbrev GuardColIndex (r : ℕ) :=
  Bool × { S : Finset (Fin (2 * r + 3)) //
    S ∈ (Finset.univ : Finset (Fin (2 * r + 3))).powersetCard r }

/-- Exact cardinality of the guard column index type: `2 * Nat.choose (2 * r + 3) r`. -/
theorem card_guardColIndex (r : ℕ) :
    Fintype.card (GuardColIndex r) = oddGuardColCount r := by
  unfold GuardColIndex oddGuardColCount
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Exact total column count of the augmented matrix: `m + 2 * Nat.choose (2 * r + 3) r`. -/
theorem card_oddGuardColSum (r m : ℕ) :
    Fintype.card (Fin m ⊕ GuardColIndex r) = oddGuardCols r m := by
  rw [Fintype.card_sum, Fintype.card_fin, card_guardColIndex]
  rfl

/-- Structured augmented matrix with column index `Fin m ⊕ GuardColIndex r`. -/
def oddGuardMatrixStructured (r : ℕ) {n m : ℕ} (M : BinaryMatrix n m) :
    Fin (oddGuardRows r n) → (Fin m ⊕ GuardColIndex r) → Bool
  | x, Sum.inl j => if h : x.val < n then M ⟨x.val, h⟩ j else false
  | x, Sum.inr (b, S) =>
      let a := if b then markedRowT r n else markedRowS r n
      guardColumn a (S.val.map (testPoolEmb r n)) x

/-- Bijection reindexing `Fin m ⊕ GuardColIndex r` to `Fin (oddGuardCols r m)`. -/
noncomputable def oddGuardColEquiv (r m : ℕ) :
    (Fin m ⊕ GuardColIndex r) ≃ Fin (oddGuardCols r m) :=
  Fintype.equivFinOfCardEq (card_oddGuardColSum r m)

/-- The odd-switch augmented binary matrix `oddGuardMatrix r M` of exact dimensions
    `(max n (2 * r + 3) + 2) × (m + 2 * Nat.choose (2 * r + 3) r)`. -/
noncomputable def oddGuardMatrix (r : ℕ) {n m : ℕ} (M : BinaryMatrix n m) :
    BinaryMatrix (oddGuardRows r n) (oddGuardCols r m) :=
  fun x c => oddGuardMatrixStructured r M x ((oddGuardColEquiv r m).symm c)

/-- An election profile with `n` voters (`Fin n`) and `c` candidates (`Fin c`). -/
structure Election (n c : ℕ) where
  rank : Fin n → Equiv.Perm (Fin c)

namespace Election

/-- Voter `v` strictly prefers candidate `a` over candidate `b` iff `a` has a strictly smaller
    rank position than `b`. -/
def prefers {n c : ℕ} (E : Election n c) (v : Fin n) (a b : Fin c) : Prop :=
  E.rank v a < E.rank v b

instance {n c : ℕ} (E : Election n c) (v : Fin n) (a b : Fin c) :
    Decidable (E.prefers v a b) :=
  inferInstanceAs (Decidable (E.rank v a < E.rank v b))

/-- Binary comparison word of ordered candidate pair `(a, b)` along voter ordering `π`. -/
def pairWord {n c : ℕ} (E : Election n c) (π : Equiv.Perm (Fin n)) (a b : Fin c) :
    Fin n → Bool :=
  fun i => decide (E.prefers (π i) a b)

/-- Number of relative-order reversals of candidate pair `(a, b)` along voter ordering `π`. -/
def pairReversals {n c : ℕ} (E : Election n c) (π : Equiv.Perm (Fin n)) (a b : Fin c) : ℕ :=
  linearSwitches (E.pairWord π a b)

end Election

/-- An election `E` is `k`-crossing if there exists a linear ordering `π` of its voters such that
    every pair of candidates reverses relative preference at most `k` times. -/
def IsKCrossing {n c : ℕ} (E : Election n c) (k : ℕ) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ a b : Fin c, E.pairReversals π a b ≤ k

/-- Arithmetic helper: an even index `< 2 * m` still satisfies `k + 1 < 2 * m`. -/
theorem even_add_one_lt_two_mul {m k : ℕ} (hk : k < 2 * m) (heven : k % 2 = 0) :
    k + 1 < 2 * m := by
  have hq : k / 2 + 1 ≤ m := Nat.div_lt_of_lt_mul hk
  have hmul : 2 * (k / 2) + 2 ≤ 2 * m := Nat.mul_le_mul_left 2 hq
  have hdiv : 2 * (k / 2) = k := by
    have h := Nat.div_add_mod k 2
    rw [heven, Nat.add_zero] at h
    exact h
  rw [hdiv] at hmul
  exact Nat.lt_of_succ_le hmul

/-- Involution on `Fin (2 * m)` defining voter `v`'s ranking from row `v` of `M`. -/
def voterRankFn {n m : ℕ} (M : BinaryMatrix n m) (v : Fin n) (x : Fin (2 * m)) : Fin (2 * m) :=
  if M v ⟨x.val / 2, Nat.div_lt_of_lt_mul x.isLt⟩ then x
  else if hmod : x.val % 2 = 0 then ⟨x.val + 1, even_add_one_lt_two_mul x.isLt hmod⟩
  else ⟨x.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le x.val 1) x.isLt⟩

theorem voterRankFn_involutive {n m : ℕ} (M : BinaryMatrix n m) (v : Fin n) :
    Function.Involutive (voterRankFn M v) := by
  intro x
  unfold voterRankFn
  by_cases hM : M v ⟨x.val / 2, Nat.div_lt_of_lt_mul x.isLt⟩ = true
  · simp [hM]
  · have hMf : M v ⟨x.val / 2, Nat.div_lt_of_lt_mul x.isLt⟩ = false := Bool.eq_false_iff.mpr hM
    by_cases hmod : x.val % 2 = 0
    · have hdiv2 : 2 * (x.val / 2) = x.val := by
        have h := Nat.div_add_mod x.val 2
        rw [hmod, Nat.add_zero] at h
        exact h
      have hdiv_eq : (x.val + 1) / 2 = x.val / 2 :=
        (congrArg (fun t => (t + 1) / 2) hdiv2.symm).trans
          ((Nat.mul_add_div Nat.zero_lt_two (x.val / 2) 1).trans (Nat.add_zero _))
      have hMf1 : M v ⟨(x.val + 1) / 2, Nat.div_lt_of_lt_mul (even_add_one_lt_two_mul x.isLt hmod)⟩ = false := by
        convert hMf using 2
        exact Fin.ext hdiv_eq
      have hmod1 : (x.val + 1) % 2 ≠ 0 := by
        rw [Nat.add_mod, hmod]
        exact Nat.one_ne_zero
      simp only [hMf, Bool.false_eq_true, ↓reduceIte, hmod, ↓reduceDIte, hMf1, hmod1]
      exact Fin.ext (Nat.add_sub_cancel x.val 1)
    · have hmod_one : x.val % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one x.val with h0 | h1
        · exact absurd h0 hmod
        · exact h1
      have hdiv2 : 2 * (x.val / 2) + 1 = x.val := by
        have h := Nat.div_add_mod x.val 2
        rw [hmod_one] at h
        exact h
      have hsub_eq : x.val - 1 = 2 * (x.val / 2) :=
        (congrArg (· - 1) hdiv2.symm).trans (Nat.add_sub_cancel _ 1)
      have hdiv_eq : (x.val - 1) / 2 = x.val / 2 := by
        rw [hsub_eq, Nat.mul_div_right _ Nat.zero_lt_two]
      have hMf1 : M v ⟨(x.val - 1) / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_le_of_lt (Nat.sub_le x.val 1) x.isLt)⟩ = false := by
        convert hMf using 2
        exact Fin.ext hdiv_eq
      have hmod1 : (x.val - 1) % 2 = 0 := by
        rw [hsub_eq, Nat.mul_mod_right]
      simp only [hMf, Bool.false_eq_true, ↓reduceIte, hmod, ↓reduceDIte, hMf1, hmod1]
      exact Fin.ext (by dsimp only; rw [hsub_eq, hdiv2])

/-- Strict ranking of voter `v` in `matrixToElection M`. -/
def voterRank {n m : ℕ} (M : BinaryMatrix n m) (v : Fin n) : Equiv.Perm (Fin (2 * m)) :=
  (voterRankFn_involutive M v).toPerm (voterRankFn M v)

/-- Paired-candidate election construction (Constantinescu-Wattenhofer Lemma 10). -/
def matrixToElection {n m : ℕ} (M : BinaryMatrix n m) : Election n (2 * m) where
  rank := voterRank M

/-- Reindex a binary matrix along definitional/propositional dimension equalities. -/
def reindexMatrix {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (M : BinaryMatrix n₁ m₁) : BinaryMatrix n₂ m₂ :=
  fun i j => M (i.cast hn.symm) (j.cast hm.symm)

/-- Target row count of the unified reduction for threshold `k`. -/
def unifiedRows (k n : ℕ) : ℕ :=
  if k % 2 = 0 then n + 1 else oddGuardRows (k / 2) n

/-- Target column count of the unified reduction for threshold `k`. -/
def unifiedCols (k m : ℕ) : ℕ :=
  if k % 2 = 0 then m else oddGuardCols (k / 2) m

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
    recognition. -/
noncomputable def unifiedCrossingElection (k : ℕ) {n m : ℕ} (M : BinaryMatrix n m) :
    Election (unifiedRows k n) (2 * unifiedCols k m) :=
  matrixToElection (unifiedSwitchMatrix k M)

end KCrossing

open KCrossing

/-- Unified Main Theorem (Constantinescu-Wattenhofer Conjectures 5 and 9): for every fixed
    `k ≥ 4`, linear `(k / 2)`-one-run recognition (`k / 2 ≥ 2`) reduces with linear-plus-constant
    size to both `k`-switch binary matrix recognition and `k`-crossing strict election recognition. -/
theorem constantinescu_wattenhofer_conjectures_5_and_9
    (k : ℕ) (hk : 4 ≤ k) :
    2 ≤ k / 2 ∧
    (∀ {n m : ℕ} (M : BinaryMatrix n m),
      (HasLinearOneRunOrder M (k / 2) ↔ HasLinearSwitchOrder (unifiedSwitchMatrix k M) k) ∧
      (HasLinearOneRunOrder M (k / 2) ↔ IsKCrossing (unifiedCrossingElection k M) k) ∧
      unifiedRows k n ≤ n + 2 * (k / 2) + 5 ∧
      unifiedCols k m ≤ m + 2 * Nat.choose (2 * (k / 2) + 3) (k / 2)) := by
  sorry

/-- Even-bound reduction (`k = 2 * r`, `r ≥ 2`), recording Wang-Lau's circular `r`-one-run
    reduction (Conjecture 12), even `2 * r`-switch matrix recognition, and even `2 * r`-crossing
    election recognition. -/
theorem k_crossing_even_bounds (r : ℕ) (hr : 2 ≤ r) {n m : ℕ} (M : BinaryMatrix n m) :
    (HasLinearOneRunOrder M r ↔ HasCircularOneRunOrder (appendZeroRow M) r) ∧
    (HasLinearOneRunOrder M r ↔ HasLinearSwitchOrder (appendZeroRow M) (2 * r)) ∧
    (HasLinearOneRunOrder M r ↔ IsKCrossing (matrixToElection (appendZeroRow M)) (2 * r)) := by
  sorry

/-- Odd-bound reduction (`k = 2 * r + 1`, `r ≥ 2`), recording exact dimensions and exact
    equivalences for odd `(2 * r + 1)`-switch matrices and `(2 * r + 1)`-crossing elections. -/
theorem k_crossing_odd_bounds (r : ℕ) (hr : 2 ≤ r) {n m : ℕ} (M : BinaryMatrix n m) :
    (HasLinearOneRunOrder M r ↔ HasLinearSwitchOrder (oddGuardMatrix r M) (2 * r + 1)) ∧
    (HasLinearOneRunOrder M r ↔ IsKCrossing (matrixToElection (oddGuardMatrix r M)) (2 * r + 1)) ∧
    oddGuardRows r n = max n (2 * r + 3) + 2 ∧
    oddGuardCols r m = m + 2 * Nat.choose (2 * r + 3) r := by
  sorry

/-- Endpoint-Guard Lemma (Lemma 4): for a `(2 * r + 3)`-row test pool `Q` disjoint from `{s, t}`,
    every guard column supported on `{a} ∪ S` (`a ∈ {s, t}`, `S ⊆ Q`, `|S| = r`) has at most
    `2 * r + 1` linear switches under `π` if and only if `π` places `{s, t}` at `{0, N - 1}`. -/
theorem endpoint_guard_lemma {r N : ℕ} (hN : 0 < N)
    {s t : Fin N} (hst : s ≠ t) {Q : Finset (Fin N)}
    (hsQ : s ∉ Q) (htQ : t ∉ Q) (hQ : Q.card = 2 * r + 3)
    (π : Equiv.Perm (Fin N)) :
    (∀ a ∈ ({s, t} : Finset (Fin N)), ∀ S ⊆ Q, S.card = r →
      linearSwitches (fun i => guardColumn a S (π i)) ≤ 2 * r + 1) ↔
    placesAtEndpoints hN s t π := by
  sorry

/-- Paired-candidate matrix-to-election equivalence (Constantinescu-Wattenhofer Lemma 10). -/
theorem matrix_to_election_equivalence {n m : ℕ} (M : BinaryMatrix n m) (k : ℕ) :
    HasLinearSwitchOrder M k ↔ IsKCrossing (matrixToElection M) k := by
  sorry
