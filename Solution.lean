module

public import NonnegProj

/-!
# Sharp Resolution of Zhang-Tepedelenlioglu Conjecture 1 and Unconditional Minimum-Residual Peeling Rescue

Complete proofs of the five exported results from
[Zenodo DOI 10.5281/zenodo.25059924](https://doi.org/10.5281/zenodo.25059924),
delegating to the `NonnegProj` library.
-/

@[expose] public section

open scoped Matrix BigOperators
open NonnegProj

/-- **Sharp Dimensional Dichotomy for Zhang-Tepedelenlioglu Conjecture 1:**
For every integer `n ≥ 1`, Conjecture 1 holds for all entrywise nonnegative full-column-rank
real matrices with `n` columns if and only if `n ≤ 3`. -/
theorem main_conj1_threshold (n : ℕ) (hn : 1 ≤ n) :
    (∀ (m : ℕ) (G : Matrix (Fin m) (Fin n) ℝ),
      NonnegMatrix G → HasIndepCols G → SatisfiesConj1 G) ↔ n ≤ 3 :=
  NonnegProj.main_conj1_threshold n hn

/-- **Lemma 2 (Inverse Gram Characterization of Conjecture 1):**
For any full-column-rank matrix `G`, `G` satisfies Conjecture 1 if and only if some column `k`
of `(Gᵀ G)⁻¹` has all off-diagonal entries `≤ 0`. -/
theorem lemma2_conj1_iff_invGram {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (hG : HasIndepCols G) :
    SatisfiesConj1 G ↔ ∃ k : Fin n, ∀ j : Fin n, j ≠ k → (gram G)⁻¹ j k ≤ 0 :=
  NonnegProj.lemma2_conj1_iff_invGram G hG

/-- **Theorem 1(b) (Complete Disproof for Every `n ≥ 4` Across All Four Structured Classes):**
For every integer `n ≥ 4`, Conjecture 1 fails for `{0, 1}` unimodular matrices, the unified
doubly stochastic circulant family `W_n^{(α)}` for every `α ∈ (0, 1) \ {1/2}`, strictly
positive integer / column-stochastic / doubly stochastic circulant matrices, and genuine
`n² × n` Shannon channel-inclusion dictionaries `dictMat K`. -/
theorem theorem1b_complete_disproof (n : ℕ) (hn : 4 ≤ n) :
    (∃ M : Matrix (Fin n) (Fin n) ℤ,
      IsUnimodularInt M ∧ (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      NonnegMatrix (M.map Int.cast) ∧ HasIndepCols (M.map Int.cast) ∧
      ¬ SatisfiesConj1 (M.map Int.cast)) ∧
    (∀ α : ℝ, 0 < α → α < 1 → α ≠ 1 / 2 →
      DoublyStochastic (unifiedCircMat n α) ∧
      IsCirculant (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn) (unifiedCircMat n α) ∧
      HasIndepCols (unifiedCircMat n α) ∧
      ¬ SatisfiesConj1 (unifiedCircMat n α)) ∧
    (∃ M : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, 0 < M i j) ∧ PosMatrix (M.map Int.cast) ∧
      HasIndepCols (M.map Int.cast) ∧ ¬ SatisfiesConj1 (M.map Int.cast)) ∧
    (∃ W : Matrix (Fin n) (Fin n) ℝ,
      PosMatrix W ∧ ColStochastic W ∧ HasIndepCols W ∧ ¬ SatisfiesConj1 W) ∧
    (∃ W : Matrix (Fin n) (Fin n) ℝ,
      PosMatrix W ∧ DoublyStochastic W ∧
      IsCirculant (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn) W ∧
      HasIndepCols W ∧ ¬ SatisfiesConj1 W) ∧
    (∃ K : Matrix (Fin n) (Fin n) ℝ,
      DoublyStochastic K ∧ IsCirculant (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hn) K ∧
      NonnegMatrix (dictMat K) ∧ HasIndepCols (dictMat K) ∧
      gram (dictMat K) = (n : ℝ) • gram K ∧ ¬ SatisfiesConj1 (dictMat K)) :=
  NonnegProj.theorem1b_complete_disproof n hn

/-- **Theorem 11(a) (Unconditional Minimum-Residual Peeling Rule):**
For ANY full-column-rank real matrix `G` (without Conjecture 1 or nonnegativity) and ANY
`y ≥ 0`, if `k*` minimizes `y_k² / P_{kk}`, then `peelCoord G y k*` is entrywise nonnegative
(and strictly positive whenever `y > 0`). -/
theorem theorem11a_min_residual_peeling_rule {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (hG : HasIndepCols G) (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j)
    {k_star : Fin n}
    (hmin : ∀ j : Fin n, (y k_star) ^ 2 / (gram G)⁻¹ k_star k_star ≤ (y j) ^ 2 / (gram G)⁻¹ j j) :
    (∀ j : {j : Fin n // j ≠ k_star}, 0 ≤ peelCoord G y k_star j) ∧
    ((∀ j, 0 < y j) → ∀ j : {j : Fin n // j ≠ k_star}, 0 < peelCoord G y k_star j) :=
  NonnegProj.theorem11a_min_residual_peeling_rule G hG y hy hmin

/-- **Unconditional Rescue of Zhang-Tepedelenlioglu Theorem 7 and Appendix H Lemmas 2-3:**
For ANY dictionary `A ∈ ℝ^{m × N}` (without nonnegativity or Conjecture 1) and ANY signal
`h = A_S y` supported on an `s`-element linearly independent subset `S` with `y > 0`, there
exists an ordering `e : Fin s ≃ S` with strictly positive prefix least-squares solutions,
strictly positive residual correlations at every depth `1 ≤ t ≤ s`, and exact zero residual
at depth `s`. -/
theorem theorem7_zt14_unconditional_rescue {m N s : ℕ} (hs : 1 ≤ s)
    (A : Matrix (Fin m) (Fin N) ℝ) (S : Finset (Fin N)) (hcard : S.card = s)
    (hS_indep : LinearIndependent ℝ (fun j : {j : Fin N // j ∈ S} => fun i => A i j.1))
    (y : {j : Fin N // j ∈ S} → ℝ) (hy : ∀ j, 0 < y j) :
    let h := submatrixCols A S *ᵥ y
    ∃ e : Fin s ≃ {j : Fin N // j ∈ S},
      (∀ t : ℕ, (ht1 : 1 ≤ t) → (ht2 : t ≤ s) →
        let P_t : Finset (Fin N) := (Finset.univ.filter (fun i : Fin s => i.val < t)).image (fun i => (e i).1)
        let P_prev : Finset (Fin N) := (Finset.univ.filter (fun i : Fin s => i.val < t - 1)).image (fun i => (e i).1)
        ∃ g : {j : Fin N // j ∈ P_t} → ℝ,
          IsLSMinimizer (submatrixCols A P_t) h g ∧
          (∀ j, 0 < g j) ∧
          ∀ g_prev : {j : Fin N // j ∈ P_prev} → ℝ,
            IsLSMinimizer (submatrixCols A P_prev) h g_prev →
            0 < (h - submatrixCols A P_prev *ᵥ g_prev) ⬝ᵥ
              (fun i => A i (e ⟨t - 1, Nat.lt_of_lt_of_le (Nat.sub_lt ht1 Nat.zero_lt_one) ht2⟩).1)) ∧
      (∀ g_s : {j : Fin N // j ∈ S} → ℝ,
        IsLSMinimizer (submatrixCols A S) h g_s → h - submatrixCols A S *ᵥ g_s = 0) :=
  NonnegProj.theorem7_zt14_unconditional_rescue hs A S hcard hS_indep y hy

#print axioms _root_.main_conj1_threshold
#print axioms _root_.lemma2_conj1_iff_invGram
#print axioms _root_.theorem1b_complete_disproof
#print axioms _root_.theorem11a_min_residual_peeling_rule
#print axioms _root_.theorem7_zt14_unconditional_rescue
