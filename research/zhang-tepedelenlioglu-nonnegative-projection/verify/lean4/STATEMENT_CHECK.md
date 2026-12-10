# Statement Check: Zhang and Tepedelenlioglu (IEEE Trans. Inf. Theory 60(1), 2014) Conjecture 1 & Theorem 11 Rescue

Target: Conjecture 1 of Y. Zhang and C. Tepedelenlioglu (*IEEE Trans. Inf. Theory* 60(1), 72-83, 2014; `arXiv:1302.1484v1`, Sec. V, p. 16), plus the Theorem 11 unconditional peeling rescue of Appendix H Lemmas 2-3 & Theorem 7 and the Remark 3 Algorithm 2 boundary-bug repair.

## Verbatim Lean 4 Declarations (`NonnegProj`, standard axioms only)

```lean
def NonnegMatrix {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : Prop := ∀ i j, 0 ≤ G i j
def PosMatrix {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : Prop := ∀ i j, 0 < G i j
def HasIndepCols {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  LinearIndependent ℝ (fun j : Fin n => fun i : Fin m => G i j)
def sqNorm {m : ℕ} (v : Fin m → ℝ) : ℝ := ∑ i : Fin m, (v i) ^ 2
def colSubmatrix {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    Matrix (Fin m) {j : Fin n // j ≠ k} ℝ := fun i j => G i j.1
def IsLSMinimizer {m : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix (Fin m) ι ℝ) (b : Fin m → ℝ) (xhat : ι → ℝ) : Prop :=
  ∀ x : ι → ℝ, sqNorm (b - A *ᵥ xhat) ≤ sqNorm (b - A *ᵥ x)
def SatisfiesConj1 {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ k : Fin n, ∃ xhat : {j : Fin n // j ≠ k} → ℝ,
    IsLSMinimizer (colSubmatrix G k) (fun i => G i k) xhat ∧ ∀ j, 0 ≤ xhat j
def dictMat {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n * n)) (Fin n) ℝ :=
  fun r j => let p := finProdFinEquiv.symm r; (K * (shiftMat n) ^ j.val) p.1 p.2

theorem main_conj1_threshold (n : ℕ) (hn : 1 ≤ n) :
    (∀ (m : ℕ) (G : Matrix (Fin m) (Fin n) ℝ),
      NonnegMatrix G → HasIndepCols G → SatisfiesConj1 G) ↔ n ≤ 3

theorem lemma2_conj1_iff_invGram {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (hG : HasIndepCols G) :
    SatisfiesConj1 G ↔ ∃ k : Fin n, ∀ j : Fin n, j ≠ k → (gram G)⁻¹ j k ≤ 0

theorem theorem1b_complete_disproof (n : ℕ) (hn : 4 ≤ n) :
    (∃ M : Matrix (Fin n) (Fin n) ℤ, IsUnimodularInt M ∧ (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      NonnegMatrix (M.map Int.cast) ∧ HasIndepCols (M.map Int.cast) ∧ ¬ SatisfiesConj1 (M.map Int.cast)) ∧
    (∀ α : ℝ, 0 < α → α < 1 → α ≠ 1 / 2 → DoublyStochastic (unifiedCircMat n α) ∧
      IsCirculant (by omega : 0 < n) (unifiedCircMat n α) ∧ HasIndepCols (unifiedCircMat n α) ∧
      ¬ SatisfiesConj1 (unifiedCircMat n α)) ∧
    (∃ M : Matrix (Fin n) (Fin n) ℤ, (∀ i j, 0 < M i j) ∧ PosMatrix (M.map Int.cast) ∧
      HasIndepCols (M.map Int.cast) ∧ ¬ SatisfiesConj1 (M.map Int.cast)) ∧
    (∃ W : Matrix (Fin n) (Fin n) ℝ, PosMatrix W ∧ ColStochastic W ∧ HasIndepCols W ∧ ¬ SatisfiesConj1 W) ∧
    (∃ W : Matrix (Fin n) (Fin n) ℝ, PosMatrix W ∧ DoublyStochastic W ∧
      IsCirculant (by omega : 0 < n) W ∧ HasIndepCols W ∧ ¬ SatisfiesConj1 W) ∧
    (∃ K : Matrix (Fin n) (Fin n) ℝ, DoublyStochastic K ∧ IsCirculant (by omega : 0 < n) K ∧
      NonnegMatrix (dictMat K) ∧ HasIndepCols (dictMat K) ∧
      gram (dictMat K) = (n : ℝ) • gram K ∧ ¬ SatisfiesConj1 (dictMat K))

theorem theorem11a_min_residual_peeling_rule {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (hG : HasIndepCols G) (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) {k_star : Fin n}
    (hmin : ∀ j : Fin n, (y k_star) ^ 2 / (gram G)⁻¹ k_star k_star ≤ (y j) ^ 2 / (gram G)⁻¹ j j) :
    (∀ j : {j : Fin n // j ≠ k_star}, 0 ≤ peelCoord G y k_star j) ∧
    ((∀ j, 0 < y j) → ∀ j : {j : Fin n // j ≠ k_star}, 0 < peelCoord G y k_star j)
```

## Fidelity Map to Published Conjecture & Paper

- **Literal Conjecture 1:** `SatisfiesConj1 G` encodes verbatim the existence of a column `k` whose global unconstrained Euclidean least-squares projection onto `G_{-k}` has nonnegative coordinates; `lemma2_schur_projection` and `lemma2_conj1_iff_invGram` prove equivalence with `∃ k, ∀ j ≠ k, (Gᵀ G)⁻¹_{jk} ≤ 0`.
- **Complete sharp resolution (`main_conj1_threshold`, `theorem1_complete_resolution`):** Affirmative for all `1 ≤ n ≤ 3` (`theorem3_sharp_le_three`, `cor4_two_by_two_dmc_dict`, `cor4_bsc`, `cor4_bec_transpose`); refuted for every `n ≥ 4` across `{0,1}` unimodular, odd circulant `W_n` (`theorem6_odd_circulant`), even unimodular `G_n` (`theorem7_even_unimodular`), unified circulant `W_n^{(α)}` (`theorem8_unified_circulant`), strictly positive integer/stochastic/circulant, all 7 Table 1 `n = 4` witnesses (`theorem5_minimal_four`), and `n² × n` Shannon channel-inclusion dictionaries `dictMat` (`cor9_dict_disproof`).
- **Unconditional peeling rescue & Algorithm 2 repair:** `prop10_universal_peeling_iff` proves Conjecture 1 is equivalent to universal (signal-independent) peeling; `theorem11a_peeling_step`, `theorem11b_peeling_chain`, and `theorem7_zt14_unconditional_rescue` rescue Appendix H Lemmas 2-3 & ZT14 Theorem 7 for ANY full-column-rank real matrix without Conjecture 1 or nonnegativity; `alg2_bug_algebra` and `alg2_bug_and_one_line_repair` certify the depth-`s` bug witness `(A_bug, h_bug, s = 2)` and one-line fix.
- **Non-vacuity controls:** `control_affirmative_small_dims`, `control_counterexamples_concrete`, and `control_peeling_rescue_and_alg2` concretely instantiate every regime (`n = 1..7`, `G3Uniq`, `BSC(1/4)`, `BEC(1/3)ᵀ`, `G4`, `W_5`, `dictMat W4Circ`, signed `G_signed`, and `ε = 1/10`).
