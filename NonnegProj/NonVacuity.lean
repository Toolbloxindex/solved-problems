module

public import NonnegProj.SmallDimension
public import NonnegProj.PeelingRescue

/-!
# Top-Level Resolution (Theorem 1) & Concrete Non-Vacuity Controls

Unifies all core results of the formalization into:
- `main_conj1_threshold`: Exact sharp dimensional threshold `(∀ m G, Nonneg → Indep → Conj1) ↔ n ≤ 3`.
- `theorem1_complete_resolution`: Complete Theorem 1 (parts (a), (b)(i)-(iv), and (c)) matching
  `paper.tex` verbatim.
- Concrete non-vacuity control theorems instantiating EVERY affirmative regime (`n = 1, 2, 3`,
  `G3Uniq`, `BSC(1/4)`, `BEC(1/3)ᵀ`), EVERY counterexample family (`n = 4, 5, 6, 7`, all 7 Table 1
  witnesses, `{0,1}` unimodular, odd circulant, even unimodular, unified circulant, and `n² × n`
  Shannon dictionaries), unconditional peeling rescue on counterexamples AND signed matrices, and
  the Algorithm 2 boundary bug and one-line repair at `ε = 1/10`.
-/

@[expose] public section

namespace NonnegProj

open scoped Matrix BigOperators

/-! ### Top-Level Sharp Threshold & Theorem 1 -/

/-- **Sharp Dimensional Dichotomy for Zhang-Tepedelenlioglu Conjecture 1:**
For every integer `n ≥ 1`, Conjecture 1 holds for all entrywise nonnegative full-column-rank
real matrices with `n` columns if and only if `n ≤ 3`. -/
theorem main_conj1_threshold (n : ℕ) (hn : 1 ≤ n) :
    (∀ (m : ℕ) (G : Matrix (Fin m) (Fin n) ℝ),
      NonnegMatrix G → HasIndepCols G → SatisfiesConj1 G) ↔ n ≤ 3 := by
  constructor
  · intro hall
    by_contra hgt
    have hn4 : 4 ≤ n := by omega
    obtain ⟨_, _, hnn, hG, hfail⟩ := unimodular_bidiag_disproof n hn4
    exact hfail (hall n (unimodularBidiag n) hnn hG)
  · intro hn3 m G hnn hG
    exact theorem3_sharp_le_three hn hn3 G hnn hG

/-- **Theorem 1 (Complete resolution of Conjecture 1 and unconditional rescue of Appendix H):**
Matches Theorem 1 of `paper.tex` verbatim across parts (a), (b)(i)-(iv), and (c). -/
theorem theorem1_complete_resolution :
    -- (a) Sharp affirmative regime (1 ≤ n ≤ 3)
    (∀ (m n : ℕ), 1 ≤ n → n ≤ 3 →
      ∀ (G : Matrix (Fin m) (Fin n) ℝ), NonnegMatrix G → HasIndepCols G → SatisfiesConj1 G) ∧
    -- (b) Complete disproof for every n ≥ 4 across all four structured classes
    (∀ (n : ℕ) (hn : 4 ≤ n),
      -- (b.i) Unimodular {0,1}, plus even unimodular & odd doubly stochastic circulant
      (∃ M : Matrix (Fin n) (Fin n) ℤ,
        IsUnimodularInt M ∧ (∀ i j, M i j = 0 ∨ M i j = 1) ∧
        NonnegMatrix (M.map Int.cast) ∧ HasIndepCols (M.map Int.cast) ∧
        ¬ SatisfiesConj1 (M.map Int.cast)) ∧
      (Even n → IsUnimodularInt (evenUnimodularInt n) ∧
        NonnegMatrix (evenUnimodularMat n) ∧ HasIndepCols (evenUnimodularMat n) ∧
        ¬ SatisfiesConj1 (evenUnimodularMat n)) ∧
      (Odd n → DoublyStochastic (oddCirculantMat n) ∧
        IsCirculant (by omega : 0 < n) (oddCirculantMat n) ∧
        HasIndepCols (oddCirculantMat n) ∧ ¬ SatisfiesConj1 (oddCirculantMat n)) ∧
      -- (b.ii) Unified one-parameter doubly stochastic circulant W_n^{(α)}
      (∀ α : ℝ, 0 < α → α < 1 → α ≠ 1 / 2 →
        DoublyStochastic (unifiedCircMat n α) ∧
        IsCirculant (by omega : 0 < n) (unifiedCircMat n α) ∧
        HasIndepCols (unifiedCircMat n α) ∧ ¬ SatisfiesConj1 (unifiedCircMat n α)) ∧
      -- (b.iii) Strictly positive integer, col-stochastic, and doubly stochastic circulant
      (∃ M : Matrix (Fin n) (Fin n) ℤ,
        (∀ i j, 0 < M i j) ∧ PosMatrix (M.map Int.cast) ∧
        HasIndepCols (M.map Int.cast) ∧ ¬ SatisfiesConj1 (M.map Int.cast)) ∧
      (∃ W : Matrix (Fin n) (Fin n) ℝ,
        PosMatrix W ∧ ColStochastic W ∧ HasIndepCols W ∧ ¬ SatisfiesConj1 W) ∧
      (∃ W : Matrix (Fin n) (Fin n) ℝ,
        PosMatrix W ∧ DoublyStochastic W ∧ IsCirculant (by omega : 0 < n) W ∧
        HasIndepCols W ∧ ¬ SatisfiesConj1 W) ∧
      -- (b.iv) Genuine n² × n Shannon channel-inclusion dictionary submatrix
      (∃ K : Matrix (Fin n) (Fin n) ℝ,
        DoublyStochastic K ∧ IsCirculant (by omega : 0 < n) K ∧
        NonnegMatrix (dictMat K) ∧ HasIndepCols (dictMat K) ∧
        gram (dictMat K) = (n : ℝ) • gram K ∧ ¬ SatisfiesConj1 (dictMat K))) ∧
    -- (c) Unconditional rescue of Appendix H Lemmas 2 & 3 (no nonnegativity, no Conjecture 1)
    (∀ (m n : ℕ), 1 ≤ n →
      ∀ (G : Matrix (Fin m) (Fin n) ℝ), HasIndepCols G →
      ∀ (y : Fin n → ℝ), (∀ j, 0 ≤ y j) →
      ∃ σ : Equiv.Perm (Fin n),
        ∀ t : ℕ, 1 ≤ t → t ≤ n →
          let S : Finset (Fin n) := Finset.univ.filter (fun j => (σ.symm j).val < t)
          ∃ g : {j : Fin n // j ∈ S} → ℝ,
            IsLSMinimizer (submatrixCols G S) (G *ᵥ y) g ∧
            (∀ j, 0 ≤ g j) ∧
            ((∀ j, 0 < y j) → ∀ j, 0 < g j)) := by
  refine ⟨fun m n hn1 hn3 G hnn hG => theorem3_sharp_le_three hn1 hn3 G hnn hG, ?_, ?_⟩
  · intro n hn
    obtain ⟨hbi, hbii, hbiii1, hbiii2, hbiii3, hbiv⟩ := theorem1b_complete_disproof n hn
    refine ⟨hbi, ?_, ?_, hbii, hbiii1, hbiii2, hbiii3, hbiv⟩
    · intro heven
      obtain ⟨hdet, hnn, hG, _, _, _, _, _, _, hfail⟩ := theorem7_even_unimodular n hn heven
      exact ⟨hdet, hnn, hG, hfail⟩
    · intro hodd
      have hn5 : 5 ≤ n := by obtain ⟨k, rfl⟩ := hodd; omega
      obtain ⟨hds, hcirc, _, hG, _, _, _, hfail⟩ := theorem6_odd_circulant n hn5 hodd
      exact ⟨hds, hcirc, hG, hfail⟩
  · intro m n hn G hG y hy
    obtain ⟨σ, hσ⟩ := theorem11b_peeling_chain hn G hG y hy
    refine ⟨σ, ?_⟩
    intro t ht1 ht2 S
    obtain ⟨g, hmin, hnn, hpos⟩ := hσ t ht1 ht2
    exact ⟨g, hmin, hnn, fun hypos => (hpos hypos).1⟩

/-! ### Concrete Non-Vacuity Controls -/

/-- Non-vacuity control 1: affirmative regime `n = 1, 2, 3`, `G3Uniq`, `BSC(1/4)`, `BEC(1/3)ᵀ`. -/
theorem control_affirmative_small_dims :
    let G1 : Matrix (Fin 1) (Fin 1) ℝ := ![![1]]
    let G2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
    let G3 : Matrix (Fin 3) (Fin 3) ℝ := ![![2, 1, 0], ![1, 2, 1], ![0, 1, 2]]
    (NonnegMatrix G1 ∧ HasIndepCols G1 ∧ SatisfiesConj1 G1) ∧
    (NonnegMatrix G2 ∧ HasIndepCols G2 ∧ SatisfiesConj1 G2) ∧
    (NonnegMatrix G3 ∧ HasIndepCols G3 ∧ SatisfiesConj1 G3) ∧
    (NonnegMatrix G3Uniq ∧ HasIndepCols G3Uniq ∧ SatisfiesConj1 G3Uniq) ∧
    (DoublyStochastic (bscMat (1 / 4)) ∧ HasIndepCols (bscMat (1 / 4)) ∧
      SatisfiesConj1 (bscMat (1 / 4)) ∧
      (2 * ((1 : ℝ) / 4) * (1 - 1 / 4)) / (((1 : ℝ) / 4) ^ 2 + (1 - 1 / 4) ^ 2) = 3 / 5) ∧
    (ColStochastic (becTransposeMat (1 / 3)) ∧ HasIndepCols (becTransposeMat (1 / 3)) ∧
      SatisfiesConj1 (becTransposeMat (1 / 3)) ∧
      ((1 : ℝ) / 3) ^ 2 / ((1 - 1 / 3) ^ 2 + ((1 : ℝ) / 3) ^ 2) = 1 / 5) := by
  intro G1 G2 G3
  have h1nn : NonnegMatrix G1 := by intro i j; fin_cases i; fin_cases j; simp [G1]
  have h1G : HasIndepCols G1 := by
    rw [hasIndepCols_iff_mulVec_eq_zero]
    intro x hx; funext i; fin_cases i
    simpa [G1, Matrix.mulVec, dotProduct] using congr_fun hx 0
  have h2nn : NonnegMatrix G2 := by intro i j; fin_cases i <;> fin_cases j <;> simp [G2]
  have h2G : HasIndepCols G2 := by
    rw [hasIndepCols_iff_mulVec_eq_zero]
    intro x hx
    have h0 : x 0 + x 1 = 0 := by
      simpa [G2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hx 0
    have h1 : x 1 = 0 := by
      simpa [G2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hx 1
    funext i; fin_cases i <;> (simp; linarith)
  have h3nn : NonnegMatrix G3 := by intro i j; fin_cases i <;> fin_cases j <;> simp [G3]
  have h3G : HasIndepCols G3 := by
    rw [hasIndepCols_iff_mulVec_eq_zero]
    intro x hx
    have h0 : 2 * x 0 + x 1 = 0 := by
      simpa [G3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hx 0
    have h1 : x 0 + 2 * x 1 + x 2 = 0 := by
      simpa [G3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hx 1
    have h2 : x 1 + 2 * x 2 = 0 := by
      simpa [G3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hx 2
    funext i; fin_cases i <;> (simp; linarith)
  obtain ⟨hu1, hu2, _, _, hu3, _, _⟩ := G3Uniq_properties
  obtain ⟨hb1, hb2, hb3, _⟩ := cor4_bsc (p := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨he1, he2, he3, _⟩ := cor4_bec_transpose (ε := 1 / 3) (by norm_num) (by norm_num)
  exact ⟨⟨h1nn, h1G, theorem3_sharp_le_three (le_refl 1) (by decide) G1 h1nn h1G⟩,
    ⟨h2nn, h2G, theorem3_sharp_le_three (by decide) (by decide) G2 h2nn h2G⟩,
    ⟨h3nn, h3G, theorem3_sharp_le_three (by decide) (le_refl 3) G3 h3nn h3G⟩,
    ⟨hu1, hu2, hu3⟩,
    ⟨hb1, hb2, hb3, by norm_num⟩,
    ⟨he1, he2, he3, by norm_num⟩⟩

/-- Non-vacuity control 2: explicit counterexamples at `n = 4, 5, 6, 7`, exact support counts
(`7` nonzeros for `unimodularBidiag 4`, `8` nonzeros for `G4`), and `25 × 5` dictionary `W_5`. -/
theorem control_counterexamples_concrete :
    (Finset.univ.filter (fun p : Fin 4 × Fin 4 => unimodularBidiagInt 4 p.1 p.2 ≠ 0)).card = 7 ∧
    (Finset.univ.filter (fun p : Fin 4 × Fin 4 => G4Int p.1 p.2 ≠ 0)).card = 8 ∧
    (IsUnimodularInt (unimodularBidiagInt 4) ∧ ¬ SatisfiesConj1 (unimodularBidiag 4)) ∧
    (IsUnimodularInt (unimodularBidiagInt 5) ∧ ¬ SatisfiesConj1 (unimodularBidiag 5)) ∧
    (DoublyStochastic (oddCirculantMat 5) ∧ ¬ SatisfiesConj1 (oddCirculantMat 5)) ∧
    (DoublyStochastic (oddCirculantMat 7) ∧ ¬ SatisfiesConj1 (oddCirculantMat 7)) ∧
    (IsUnimodularInt (evenUnimodularInt 6) ∧ ¬ SatisfiesConj1 (evenUnimodularMat 6)) ∧
    (NonnegMatrix (dictMat (unifiedCircMat 5 (1 / 2))) ∧
      HasIndepCols (dictMat (unifiedCircMat 5 (1 / 2))) ∧
      ¬ SatisfiesConj1 (dictMat (unifiedCircMat 5 (1 / 2)))) := by
  have hc1 : (Finset.univ.filter (fun p : Fin 4 × Fin 4 => unimodularBidiagInt 4 p.1 p.2 ≠ 0)).card = 7 := by
    decide
  have hc2 : (Finset.univ.filter (fun p : Fin 4 × Fin 4 => G4Int p.1 p.2 ≠ 0)).card = 8 := by
    decide
  obtain ⟨hd4, _, _, _, hf4⟩ := unimodular_bidiag_disproof 4 (le_refl 4)
  obtain ⟨hd5, _, _, _, hf5⟩ := unimodular_bidiag_disproof 5 (by decide)
  obtain ⟨hds5, _, _, _, _, _, _, hof5⟩ := theorem6_odd_circulant 5 (le_refl 5) ⟨2, rfl⟩
  obtain ⟨hds7, _, _, _, _, _, _, hof7⟩ := theorem6_odd_circulant 7 (by decide) ⟨3, rfl⟩
  obtain ⟨he6, _, _, _, _, _, _, _, _, hef6⟩ := theorem7_even_unimodular 6 (by decide) ⟨3, rfl⟩
  obtain ⟨hdn5, hdi5, _, _, hdf5⟩ :=
    cor9_dict_disproof 5 (by decide) (α := (1 : ℝ) / 2) (by norm_num) (by norm_num) (Or.inr ⟨2, rfl⟩)
  exact ⟨hc1, hc2, ⟨hd4, hf4⟩, ⟨hd5, hf5⟩, ⟨hds5, hof5⟩, ⟨hds7, hof7⟩, ⟨he6, hef6⟩,
    ⟨hdn5, hdi5, hdf5⟩⟩

/-- Non-vacuity control 3: unconditional peeling rescue instantiated concretely on
Conjecture 1 counterexamples (`G4`, `W_5`, `dictMat W4Circ`) AND on a signed (non-nonnegative)
full-column-rank matrix `G_signed`, plus Algorithm 2 bug & one-line repair at `ε = 1/10`. -/
theorem control_peeling_rescue_and_alg2 :
    let y4 : Fin 4 → ℝ := ![1, 1, 1, 1]
    let y5 : Fin 5 → ℝ := ![1, 1, 1, 1, 1]
    let G_signed : Matrix (Fin 3) (Fin 3) ℝ := ![![1, -1, 0], ![0, 1, -1], ![1, 0, 1]]
    let y3 : Fin 3 → ℝ := ![1, 2, 3]
    (¬ SatisfiesConj1 G4 ∧
      ∃ k : Fin 4, IsLSMinimizer (colSubmatrix G4 k) (G4 *ᵥ y4) (peelCoord G4 y4 k) ∧
        ∀ j, 0 < peelCoord G4 y4 k j) ∧
    (¬ SatisfiesConj1 (oddCirculantMat 5) ∧
      ∃ k : Fin 5, IsLSMinimizer (colSubmatrix (oddCirculantMat 5) k) (oddCirculantMat 5 *ᵥ y5)
          (peelCoord (oddCirculantMat 5) y5 k) ∧
        ∀ j, 0 < peelCoord (oddCirculantMat 5) y5 k j) ∧
    (¬ SatisfiesConj1 (dictMat W4Circ) ∧
      ∃ k : Fin 4, IsLSMinimizer (colSubmatrix (dictMat W4Circ) k) (dictMat W4Circ *ᵥ y4)
          (peelCoord (dictMat W4Circ) y4 k) ∧
        ∀ j, 0 < peelCoord (dictMat W4Circ) y4 k j) ∧
    (¬ NonnegMatrix G_signed ∧ HasIndepCols G_signed ∧
      ∃ k : Fin 3, IsLSMinimizer (colSubmatrix G_signed k) (G_signed *ᵥ y3)
          (peelCoord G_signed y3 k) ∧
        ∀ j, 0 < peelCoord G_signed y3 k j) ∧
    (¬ alg2LoopActive (nextDepthPublished 2 2 false) 2 false ∧
      alg2LoopActive (nextDepthPatched 2 2 false) 2 false ∧
      linfLt (0 : Fin 3 → ℝ) (1 / 10) ∧
      ¬ alg2LoopActive (nextDepthPatched 2 2 true) 2 true) := by
  intro y4 y5 G_signed y3
  have hy4pos : ∀ j : Fin 4, 0 < y4 j := by intro j; fin_cases j <;> simp [y4]
  have hy4nn : ∀ j : Fin 4, 0 ≤ y4 j := fun j => le_of_lt (hy4pos j)
  have hy5pos : ∀ j : Fin 5, 0 < y5 j := by intro j; fin_cases j <;> simp [y5]
  have hy5nn : ∀ j : Fin 5, 0 ≤ y5 j := fun j => le_of_lt (hy5pos j)
  have hy3pos : ∀ j : Fin 3, 0 < y3 j := by intro j; fin_cases j <;> simp [y3]
  have hy3nn : ∀ j : Fin 3, 0 ≤ y3 j := fun j => le_of_lt (hy3pos j)
  obtain ⟨_, _, hG4, _, _, _, _, _, _, hfG4⟩ := theorem5a_G4
  obtain ⟨k4, _, hm4, _, hp4⟩ := theorem11a_peeling_step (by decide) G4 hG4 y4 hy4nn
  obtain ⟨_, _, _, hW5, _, _, _, hfW5⟩ := theorem6_odd_circulant 5 (le_refl 5) ⟨2, rfl⟩
  obtain ⟨k5, _, hm5, _, hp5⟩ := theorem11a_peeling_step (by decide) (oddCirculantMat 5) hW5 y5 hy5nn
  obtain ⟨_, hGD, _, _, hfGD⟩ := theorem5c_dictW4Circ
  obtain ⟨kD, _, hmD, _, hpD⟩ := theorem11a_peeling_step (by decide) (dictMat W4Circ) hGD y4 hy4nn
  have hnotnn : ¬ NonnegMatrix G_signed := by
    intro hnn
    have h01 := hnn 0 1
    simp [G_signed] at h01
    linarith
  have hGs : HasIndepCols G_signed := by
    rw [hasIndepCols_iff_mulVec_eq_zero]
    intro x hx
    have h0 : x 0 - x 1 = 0 := by
      have := congr_fun hx 0
      simp [G_signed, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
      linarith
    have h1 : x 1 - x 2 = 0 := by
      have := congr_fun hx 1
      simp [G_signed, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
      linarith
    have h2 : x 0 + x 2 = 0 := by
      have := congr_fun hx 2
      simp [G_signed, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
      linarith
    funext i; fin_cases i <;> (simp; linarith)
  obtain ⟨ks, _, hms, _, hps⟩ := theorem11a_peeling_step (by decide) G_signed hGs y3 hy3nn
  obtain ⟨⟨_, _, _, ha1⟩, ⟨_, ha2, ha3, _, ha4⟩, _⟩ :=
    alg2_bug_and_one_line_repair (ε := 1 / 10) (by norm_num) (by norm_num)
  exact ⟨⟨hfG4, k4, hm4, hp4 hy4pos⟩, ⟨hfW5, k5, hm5, hp5 hy5pos⟩,
    ⟨hfGD, kD, hmD, hpD hy4pos⟩, ⟨hnotnn, hGs, ks, hms, hps hy3pos⟩, ⟨ha1, ha2, ha3, ha4⟩⟩

end NonnegProj
