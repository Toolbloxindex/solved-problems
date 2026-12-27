module

public import KCrossing.Switches

/-!
# Strict Preference Profiles, `k`-Crossing Elections, and Matrix-to-Election Reduction

This module formalizes strict preference profiles (elections), `k`-crossing elections, and the
exact paired-candidate reduction of Constantinescu and Wattenhofer (Lemma 10 and Theorem 11):

1. `Election n c`: a profile of `n` voters over `c` candidates where every voter holds a strict
   linear ranking (`Equiv.Perm (Fin c)`), together with proofs that the induced pairwise preference
   relation `Election.prefers` is irreflexive, transitive, asymmetric, and trichotomous.
2. `pairReversals` and `IsKCrossing`: a voter ordering has at most `k` reversals per ordered pair
   (equivalently, per unordered pair `a < b`) of candidates. We prove `pairReversals` literally
   counts adjacent voter pairs that reverse the relative order of two distinct candidates.
3. `matrixToElection M`: given `M : BinaryMatrix n m`, builds an explicit election with `n` voters
   and `2 * m` candidates (`a_j = 2 * j`, `b_j = 2 * j + 1`) such that pairs from distinct columns
   have fixed relative order across all voters while `(a_j, b_j)` reverses exactly where column `j`
   switches.
4. `hasLinearSwitchOrder_iff_isKCrossing_matrixToElection`: for every `k : ℕ` (in particular every
   `k ≥ 1`), `M` has a `k`-switch row ordering if and only if `matrixToElection M` is
   `k`-crossing.
5. `electionToMatrix E` and `isKCrossing_iff_hasLinearSwitchOrder_electionToMatrix`: the reverse
   polynomial-size reduction from `k`-crossing elections to `k`-switch binary matrices.
-/

@[expose] public section

namespace KCrossing

/-! ## Strict Preference Profiles and `k`-Crossing Elections -/

/-- An election profile with `n` voters (`Fin n`) and `c` candidates (`Fin c`), where
    `rank v a` gives the rank position of candidate `a` in voter `v`'s strict linear order
    (`0` = most preferred, `c - 1` = least preferred). -/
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

theorem prefers_irrefl {n c : ℕ} (E : Election n c) (v : Fin n) (a : Fin c) :
    ¬ E.prefers v a a :=
  lt_irrefl _

theorem prefers_trans {n c : ℕ} (E : Election n c) (v : Fin n) {a b d : Fin c}
    (hab : E.prefers v a b) (hbd : E.prefers v b d) : E.prefers v a d :=
  lt_trans hab hbd

theorem prefers_asymm {n c : ℕ} (E : Election n c) (v : Fin n) {a b : Fin c}
    (hab : E.prefers v a b) : ¬ E.prefers v b a :=
  lt_asymm hab

theorem prefers_trichotomous {n c : ℕ} (E : Election n c) (v : Fin n) {a b : Fin c}
    (hab : a ≠ b) : E.prefers v a b ∨ E.prefers v b a := by
  have hne : E.rank v a ≠ E.rank v b := fun h => hab ((E.rank v).injective h)
  exact lt_or_gt_of_ne hne

theorem prefers_not_iff_swap {n c : ℕ} (E : Election n c) (v : Fin n) {a b : Fin c}
    (hab : a ≠ b) : ¬ E.prefers v a b ↔ E.prefers v b a := by
  constructor
  · intro hnot
    rcases E.prefers_trichotomous v hab with h | h
    · exact absurd h hnot
    · exact h
  · intro hba hab'
    exact E.prefers_asymm v hab' hba

/-- Binary comparison word of ordered candidate pair `(a, b)` along voter ordering `π`. -/
def pairWord {n c : ℕ} (E : Election n c) (π : Equiv.Perm (Fin n)) (a b : Fin c) :
    Fin n → Bool :=
  fun i => decide (E.prefers (π i) a b)

/-- Number of relative-order reversals of candidate pair `(a, b)` along voter ordering `π`. -/
def pairReversals {n c : ℕ} (E : Election n c) (π : Equiv.Perm (Fin n)) (a b : Fin c) : ℕ :=
  linearSwitches (E.pairWord π a b)

theorem pairReversals_self {n c : ℕ} (E : Election n c) (π : Equiv.Perm (Fin n)) (a : Fin c) :
    E.pairReversals π a a = 0 := by
  have hconst : E.pairWord π a a = fun _ => false := by
    ext i
    simp [pairWord, prefers_irrefl]
  rw [pairReversals, hconst, linearSwitches_const]

theorem pairReversals_comm {n c : ℕ} (E : Election n c) (π : Equiv.Perm (Fin n)) (a b : Fin c) :
    E.pairReversals π a b = E.pairReversals π b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · have hnot : E.pairWord π b a = fun i => !(E.pairWord π a b i) := by
      ext i
      simp only [pairWord]
      by_cases h : E.prefers (π i) a b
      · have hnotba : ¬ E.prefers (π i) b a := E.prefers_asymm (π i) h
        simp [h, hnotba]
      · have hba : E.prefers (π i) b a := (E.prefers_not_iff_swap (π i) hab).mp h
        simp [h, hba]
    rw [pairReversals, pairReversals, hnot, linearSwitches_not]

/-- Explicit characterization: for distinct candidates `a ≠ b`, `pairReversals E π a b` counts
    exact adjacent voter pairs in `π` that strictly disagree on the relative ranking of `a` and `b`. -/
theorem pairReversals_eq_card_adjacent_reversals {n c : ℕ} (E : Election n c)
    (π : Equiv.Perm (Fin n)) {a b : Fin c} (hab : a ≠ b) :
    E.pairReversals π a b =
      ((Finset.univ : Finset (Fin (n - 1))).filter (fun i =>
        (E.prefers (π ⟨i.val, by omega⟩) a b ∧ E.prefers (π ⟨i.val + 1, by omega⟩) b a) ∨
        (E.prefers (π ⟨i.val, by omega⟩) b a ∧ E.prefers (π ⟨i.val + 1, by omega⟩) a b))).card := by
  unfold pairReversals linearSwitches pairWord
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 := E.prefers_not_iff_swap (π ⟨i.val, by omega⟩) hab
  have h2 := E.prefers_not_iff_swap (π ⟨i.val + 1, by omega⟩) hab
  by_cases hp1 : E.prefers (π ⟨i.val, by omega⟩) a b <;>
    by_cases hp2 : E.prefers (π ⟨i.val + 1, by omega⟩) a b
  · have hn2 : ¬ E.prefers (π ⟨i.val + 1, by omega⟩) b a := E.prefers_asymm _ hp2
    have hn1 : ¬ E.prefers (π ⟨i.val, by omega⟩) b a := E.prefers_asymm _ hp1
    simp [hp1, hp2, hn1, hn2]
  · have hba2 : E.prefers (π ⟨i.val + 1, by omega⟩) b a := h2.mp hp2
    simp [hp1, hp2, hba2]
  · have hba1 : E.prefers (π ⟨i.val, by omega⟩) b a := h1.mp hp1
    simp [hp1, hp2, hba1]
  · have hba1 : E.prefers (π ⟨i.val, by omega⟩) b a := h1.mp hp1
    have hba2 : E.prefers (π ⟨i.val + 1, by omega⟩) b a := h2.mp hp2
    simp [hp1, hp2, hba1, hba2]

end Election

/-- An election `E` is `k`-crossing if there exists a linear ordering `π` of its voters such that
    every pair of candidates reverses relative preference at most `k` times. -/
def IsKCrossing {n c : ℕ} (E : Election n c) (k : ℕ) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ a b : Fin c, E.pairReversals π a b ≤ k

/-- Equivalence between quantifying over all ordered pairs `(a, b)` and strictly ordered
    (unordered) pairs `a < b`. -/
theorem isKCrossing_iff_lt {n c : ℕ} (E : Election n c) (k : ℕ) :
    IsKCrossing E k ↔
      ∃ π : Equiv.Perm (Fin n), ∀ a b : Fin c, a < b → E.pairReversals π a b ≤ k := by
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨π, fun a b _ => hπ a b⟩
  · rintro ⟨π, hπ⟩
    refine ⟨π, fun a b => ?_⟩
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact hπ a b hlt
    · rw [E.pairReversals_self]; exact Nat.zero_le k
    · rw [E.pairReversals_comm]; exact hπ b a hgt

/-! ## Paired-Candidate Matrix-to-Election Reduction (Constantinescu-Wattenhofer Lemma 10) -/

/-- First candidate `a_j = 2 * j` associated with column `j : Fin m`. -/
def candA {m : ℕ} (j : Fin m) : Fin (2 * m) :=
  ⟨2 * j.val, by omega⟩

/-- Second candidate `b_j = 2 * j + 1` associated with column `j : Fin m`. -/
def candB {m : ℕ} (j : Fin m) : Fin (2 * m) :=
  ⟨2 * j.val + 1, by omega⟩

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

/-- Involution on `Fin (2 * m)` defining voter `v`'s ranking from row `v` of `M`:
    column pairs appear in increasing column order `0, 1, ..., m - 1`, with `a_j` ranked above `b_j`
    iff `M v j = true`, and swapped iff `M v j = false`. -/
def voterRankFn {n m : ℕ} (M : BinaryMatrix n m) (v : Fin n) (x : Fin (2 * m)) : Fin (2 * m) :=
  if M v ⟨x.val / 2, Nat.div_lt_of_lt_mul x.isLt⟩ then x
  else if hmod : x.val % 2 = 0 then ⟨x.val + 1, even_add_one_lt_two_mul x.isLt hmod⟩
  else ⟨x.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le x.val 1) x.isLt⟩

theorem voterRankFn_div_two {n m : ℕ} (M : BinaryMatrix n m) (v : Fin n) (x : Fin (2 * m)) :
    (voterRankFn M v x).val / 2 = x.val / 2 := by
  unfold voterRankFn
  split_ifs with hM hmod
  · rfl
  · dsimp only; omega
  · dsimp only; omega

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

/-- Paired-candidate election construction (Constantinescu-Wattenhofer Lemma 10):
    `n` voters and `2 * m` candidates. -/
def matrixToElection {n m : ℕ} (M : BinaryMatrix n m) : Election n (2 * m) where
  rank := voterRank M

/-- Candidates from earlier columns are strictly preferred over candidates from later columns
    by every voter. -/
theorem matrixToElection_prefers_of_div_lt {n m : ℕ} (M : BinaryMatrix n m) (v : Fin n)
    {a b : Fin (2 * m)} (hdiv : a.val / 2 < b.val / 2) :
    (matrixToElection M).prefers v a b := by
  change (voterRankFn M v a).val < (voterRankFn M v b).val
  have ha := voterRankFn_div_two M v a
  have hb := voterRankFn_div_two M v b
  omega

/-- Pairs of candidates from distinct columns never reverse relative order in any voter ordering. -/
theorem matrixToElection_pairReversals_of_div_ne {n m : ℕ} (M : BinaryMatrix n m)
    (π : Equiv.Perm (Fin n)) {a b : Fin (2 * m)} (hne : a.val / 2 ≠ b.val / 2) :
    (matrixToElection M).pairReversals π a b = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hconst : (matrixToElection M).pairWord π a b = fun _ => true := by
      ext i
      simp [Election.pairWord, matrixToElection_prefers_of_div_lt M (π i) hlt]
    rw [Election.pairReversals, hconst, linearSwitches_const]
  · have hconst : (matrixToElection M).pairWord π a b = fun _ => false := by
      ext i
      have hba := matrixToElection_prefers_of_div_lt M (π i) hgt
      have hnot : ¬ (matrixToElection M).prefers (π i) a b :=
        (matrixToElection M).prefers_asymm (π i) hba
      simp [Election.pairWord, hnot]
    rw [Election.pairReversals, hconst, linearSwitches_const]

/-- Within column `j`, voter `v` prefers `a_j` over `b_j` if and only if `M v j = true`. -/
theorem matrixToElection_prefers_candA_candB {n m : ℕ} (M : BinaryMatrix n m) (v : Fin n)
    (j : Fin m) :
    (matrixToElection M).prefers v (candA j) (candB j) ↔ M v j = true := by
  change (voterRankFn M v (candA j)).val < (voterRankFn M v (candB j)).val ↔ M v j = true
  unfold voterRankFn candA candB
  have hdA : (⟨2 * j.val / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
  have hdB : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
  have hmA : 2 * j.val % 2 = 0 := by omega
  have hmB : (2 * j.val + 1) % 2 ≠ 0 := by omega
  rw [hdA, hdB]
  cases hM : M v j
  · simp only [Bool.false_eq_true, ↓reduceIte, hmA, hmB, ↓reduceDIte, iff_false]
    omega
  · simp only [↓reduceIte, iff_true]
    omega

/-- Within column `j`, the pairwise comparison word of `(a_j, b_j)` along `π` is identical to
    column `j` of `M` permuted by `π`. -/
theorem matrixToElection_pairWord_candA_candB {n m : ℕ} (M : BinaryMatrix n m)
    (π : Equiv.Perm (Fin n)) (j : Fin m) :
    (matrixToElection M).pairWord π (candA j) (candB j) = fun i => M (π i) j := by
  ext i
  simp only [Election.pairWord]
  by_cases h : M (π i) j = true
  · rw [h, decide_eq_true_iff]
    exact (matrixToElection_prefers_candA_candB M (π i) j).mpr h
  · have hf : M (π i) j = false := Bool.eq_false_iff.mpr h
    rw [hf, decide_eq_false_iff_not]
    intro hp
    exact h ((matrixToElection_prefers_candA_candB M (π i) j).mp hp)

/-- Within column `j`, the number of reversals of `(a_j, b_j)` equals the linear switch count of
    column `j` under the exact same permutation `π`. -/
theorem matrixToElection_pairReversals_candA_candB {n m : ℕ} (M : BinaryMatrix n m)
    (π : Equiv.Perm (Fin n)) (j : Fin m) :
    (matrixToElection M).pairReversals π (candA j) (candB j) =
      linearSwitches (fun i => M (π i) j) := by
  rw [Election.pairReversals, matrixToElection_pairWord_candA_candB]

/-- **Constantinescu-Wattenhofer Lemma 10 (permutation-level exact equivalence)**:
    For every binary matrix `M`, permutation `π`, and threshold `k : ℕ`, every column of `M` has
    at most `k` linear switches under `π` if and only if every pair of candidates in
    `matrixToElection M` reverses relative preference at most `k` times under `π`. -/
theorem matrixToElection_order_iff {n m : ℕ} (M : BinaryMatrix n m)
    (π : Equiv.Perm (Fin n)) (k : ℕ) :
    (∀ j : Fin m, linearSwitches (fun i => M (π i) j) ≤ k) ↔
      (∀ a b : Fin (2 * m), (matrixToElection M).pairReversals π a b ≤ k) := by
  constructor
  · intro h a b
    by_cases hdiv : a.val / 2 = b.val / 2
    · let j : Fin m := ⟨a.val / 2, by omega⟩
      by_cases hab : a = b
      · subst hab
        rw [Election.pairReversals_self]
        exact Nat.zero_le k
      · have hcases : (a = candA j ∧ b = candB j) ∨ (a = candB j ∧ b = candA j) := by
          have ha_mod : a.val % 2 = 0 ∨ a.val % 2 = 1 := by omega
          have hb_mod : b.val % 2 = 0 ∨ b.val % 2 = 1 := by omega
          rcases ha_mod with ha0 | ha1 <;> rcases hb_mod with hb0 | hb1
          · exact absurd (Fin.ext (by omega)) hab
          · left; exact ⟨Fin.ext (by dsimp only [candA, j]; omega),
                         Fin.ext (by dsimp only [candB, j]; omega)⟩
          · right; exact ⟨Fin.ext (by dsimp only [candB, j]; omega),
                          Fin.ext (by dsimp only [candA, j]; omega)⟩
          · exact absurd (Fin.ext (by omega)) hab
        rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb, matrixToElection_pairReversals_candA_candB]
          exact h j
        · rw [ha, hb, Election.pairReversals_comm, matrixToElection_pairReversals_candA_candB]
          exact h j
    · rw [matrixToElection_pairReversals_of_div_ne M π hdiv]
      exact Nat.zero_le k
  · intro h j
    rw [← matrixToElection_pairReversals_candA_candB]
    exact h (candA j) (candB j)

/-- **Constantinescu-Wattenhofer Lemma 10 (recognition-level exact equivalence)**:
    For every binary matrix `M : BinaryMatrix n m` and every `k : ℕ` (in particular every `k ≥ 1`),
    `M` has a `k`-switch row ordering if and only if `matrixToElection M` is a `k`-crossing
    election. -/
theorem hasLinearSwitchOrder_iff_isKCrossing_matrixToElection {n m : ℕ}
    (M : BinaryMatrix n m) (k : ℕ) :
    HasLinearSwitchOrder M k ↔ IsKCrossing (matrixToElection M) k := by
  constructor <;> rintro ⟨π, hπ⟩
  · exact ⟨π, (matrixToElection_order_iff M π k).mp hπ⟩
  · exact ⟨π, (matrixToElection_order_iff M π k).mpr hπ⟩

/-! ## Reverse Election-to-Matrix Reduction (Constantinescu-Wattenhofer Theorem 11) -/

/-- Comparison matrix of an election `E`: `n` rows (voters) and `c * c` columns encoding all
    ordered candidate pairs `(a, b) = (p / c, p % c)`. -/
def electionToMatrix {n c : ℕ} (E : Election n c) : BinaryMatrix n (c * c) :=
  fun v p =>
    have hc : 0 < c := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.isLt)
    decide (E.prefers v ⟨p.val / c, Nat.div_lt_of_lt_mul p.isLt⟩
      ⟨p.val % c, Nat.mod_lt p.val hc⟩)

/-- **Constantinescu-Wattenhofer Theorem 11 (reverse equivalence)**:
    For every election `E : Election n c` and every `k : ℕ`, `E` is `k`-crossing if and only if
    its comparison matrix `electionToMatrix E` has a `k`-switch row ordering. -/
theorem isKCrossing_iff_hasLinearSwitchOrder_electionToMatrix {n c : ℕ}
    (E : Election n c) (k : ℕ) :
    IsKCrossing E k ↔ HasLinearSwitchOrder (electionToMatrix E) k := by
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨π, fun p => ?_⟩
    have hc : 0 < c := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p.isLt)
    exact hπ ⟨p.val / c, Nat.div_lt_of_lt_mul p.isLt⟩ ⟨p.val % c, Nat.mod_lt p.val hc⟩
  · rintro ⟨π, hπ⟩
    refine ⟨π, fun a b => ?_⟩
    have hc : 0 < c := Nat.zero_lt_of_lt a.isLt
    have hp_lt : c * a.val + b.val < c * c := by
      have h1 : c * (a.val + 1) ≤ c * c := Nat.mul_le_mul_left c a.isLt
      have h2 : c * a.val + c = c * (a.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
      omega
    let p : Fin (c * c) := ⟨c * a.val + b.val, hp_lt⟩
    have hp_div : (⟨p.val / c, Nat.div_lt_of_lt_mul p.isLt⟩ : Fin c) = a := by
      ext
      dsimp only [p]
      rw [Nat.mul_add_div hc, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
    have hp_mod : (⟨p.val % c, Nat.mod_lt p.val hc⟩ : Fin c) = b := by
      ext
      dsimp only [p]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    have hword : E.pairWord π a b = fun i => electionToMatrix E (π i) p := by
      ext i
      simp only [Election.pairWord, electionToMatrix, hp_div, hp_mod]
    rw [Election.pairReversals, hword]
    exact hπ p

end KCrossing
