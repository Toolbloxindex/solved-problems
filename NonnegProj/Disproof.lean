module

public import NonnegProj.MinimalFour
public import NonnegProj.InfiniteFamilies

/-!
# Unified Disproof of Conjecture 1 for All `n ≥ 4` Across All Four Structured Classes

Combines `NonnegProj.MinimalFour` (Theorem 5, Table 1) and `NonnegProj.InfiniteFamilies`
(Theorems 6, 7, 8, Corollary 9, and the `{0, 1}` unimodular upper-bidiagonal family) to
establish:
- Complete Theorem 5 (all 7 minimal `n = 4` witnesses, including the `16 × 4` Shannon
  channel-inclusion dictionary `dictMat W4Circ`).
- Strictly positive integer and strictly positive column-stochastic counterexamples for
  every integer `n ≥ 4`.
- Unified Theorem 1(b): complete disproof of Conjecture 1 for every `n ≥ 4` across all four
  structured classes of `paper.tex` (unimodular / `{0, 1}`, doubly stochastic circulant / DMC,
  strictly positive integer & stochastic matrices, and `n² × n` Shannon channel-inclusion
  dictionaries).
-/

@[expose] public section

namespace NonnegProj

open scoped Matrix BigOperators

/-! ### 7th Minimal `n = 4` Witness: `16 × 4` Channel-Inclusion Dictionary (Theorem 5(c)) -/

/-- **Theorem 5(c) (part 3):** The `16 × 4` Shannon channel-inclusion dictionary submatrix
`G_dict(W_4^{(2/3)})` has `gram = 4 • gram W_4^{(2/3)}`, shares exact negative projection
coordinate `-8/17` on every column `k`, and violates Conjecture 1. -/
theorem theorem5c_dictW4Circ :
    NonnegMatrix (dictMat W4Circ) ∧
    HasIndepCols (dictMat W4Circ) ∧
    gram (dictMat W4Circ) = (4 : ℝ) • gram W4Circ ∧
    (∀ k : Fin 4,
      let j : Fin 4 := ⟨(k.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
      j ≠ k ∧ -((gram (dictMat W4Circ))⁻¹ j k) / (gram (dictMat W4Circ))⁻¹ k k = -8 / 17) ∧
    ¬ SatisfiesConj1 (dictMat W4Circ) := by
  have hW_eq : W4Circ = unifiedCircMat 4 ((2 : ℝ) / 3) := by
    ext i j
    simp only [W4Circ, unifiedCircMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  obtain ⟨hnn, hG, hgram, hproj, hfail⟩ :=
    cor9_dict_disproof 4 (le_refl 4) (α := (2 : ℝ) / 3) (by norm_num) (by norm_num)
      (Or.inl (by norm_num))
  rw [← hW_eq] at hnn hG hgram hproj hfail
  obtain ⟨_, _, _, _, hcoordW, _⟩ := theorem5c_W4Circ
  refine ⟨hnn, hG, by simpa using hgram, ?_, hfail⟩
  intro k
  obtain ⟨hne, hval⟩ := hcoordW k
  refine ⟨hne, ?_⟩
  have hpeq := hproj k ⟨⟨(k.val + 2) % 4, Nat.mod_lt _ (by decide)⟩, hne⟩
  rw [hpeq, hval]

/-- **Theorem 5 (Complete `n = 4` disproof across all 7 Table 1 witnesses).** -/
theorem theorem5_minimal_four :
    (IsUnimodularInt G4Int ∧ NonnegMatrix G4 ∧ HasIndepCols G4 ∧ ¬ SatisfiesConj1 G4) ∧
    (G4PosInt.det = 102000000 ∧ PosMatrix G4Pos ∧ HasIndepCols G4Pos ∧ ¬ SatisfiesConj1 G4Pos) ∧
    (ColStochastic W4ColStoch ∧ HasIndepCols W4ColStoch ∧ ¬ SatisfiesConj1 W4ColStoch) ∧
    (PosMatrix W4PosColStoch ∧ ColStochastic W4PosColStoch ∧ HasIndepCols W4PosColStoch ∧
      ¬ SatisfiesConj1 W4PosColStoch) ∧
    (DoublyStochastic W4Circ ∧ IsCirculant (by decide : 0 < 4) W4Circ ∧ HasIndepCols W4Circ ∧
      ¬ SatisfiesConj1 W4Circ) ∧
    (PosMatrix W4CircPos ∧ DoublyStochastic W4CircPos ∧ IsCirculant (by decide : 0 < 4) W4CircPos ∧
      HasIndepCols W4CircPos ∧ ¬ SatisfiesConj1 W4CircPos) ∧
    (NonnegMatrix (dictMat W4Circ) ∧ HasIndepCols (dictMat W4Circ) ∧
      gram (dictMat W4Circ) = (4 : ℝ) • gram W4Circ ∧ ¬ SatisfiesConj1 (dictMat W4Circ)) := by
  obtain ⟨h1a, h1b, h1c, _, _, _, _, _, _, h1d⟩ := theorem5a_G4
  obtain ⟨_, h2a, h2b, h2c, _, _, _, _, h2d⟩ := theorem5b_G4Pos
  obtain ⟨h3a, h3b, _, _, _, _, h3c⟩ := theorem5b_W4ColStoch
  obtain ⟨h4a, h4b, h4c, _, _, _, _, h4d⟩ := theorem5b_W4PosColStoch
  obtain ⟨h5a, h5b, h5c, _, _, h5d⟩ := theorem5c_W4Circ
  obtain ⟨h6a, h6b, h6c, h6d, _, _, h6e⟩ := theorem5c_W4CircPos
  obtain ⟨h7a, h7b, h7c, _, h7d⟩ := theorem5c_dictW4Circ
  exact ⟨⟨h1a, h1b, h1c, h1d⟩, ⟨h2a, h2b, h2c, h2d⟩, ⟨h3a, h3b, h3c⟩, ⟨h4a, h4b, h4c, h4d⟩,
    ⟨h5a, h5b, h5c, h5d⟩, ⟨h6a, h6b, h6c, h6d, h6e⟩, ⟨h7a, h7b, h7c, h7d⟩⟩

/-! ### Strictly Positive Integer and Column-Stochastic Counterexamples for All `n ≥ 4` -/

/-- For every integer `n ≥ 4`, there exist:
1. a strictly positive integer matrix `M ∈ ℤ_{>0}^{n × n}` violating Conjecture 1, and
2. a strictly positive column-stochastic matrix `W ∈ ℝ_{>0}^{n × n}` violating Conjecture 1. -/
theorem strictly_positive_integer_and_colStoch_all_ge_four (n : ℕ) (hn : 4 ≤ n) :
    (∃ M : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, 0 < M i j) ∧
      PosMatrix (M.map Int.cast) ∧
      HasIndepCols (M.map Int.cast) ∧
      ¬ SatisfiesConj1 (M.map Int.cast)) ∧
    (∃ W : Matrix (Fin n) (Fin n) ℝ,
      PosMatrix W ∧ ColStochastic W ∧ HasIndepCols W ∧ ¬ SatisfiesConj1 W) := by
  obtain ⟨_, _, hnnU, hGU, hfailU⟩ := unimodular_bidiag_disproof n hn
  obtain ⟨ε₀, hε₀, hpert⟩ := lemma2_strictly_positive_perturbation hnnU hGU hfailU
  obtain ⟨N, hNlt⟩ := exists_nat_one_div_lt hε₀
  set k : ℕ := N + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hε_pos : (0 : ℝ) < 1 / (k : ℝ) := div_pos one_pos hk_pos
  have hε_lt : 1 / (k : ℝ) < ε₀ := by simpa [k] using hNlt
  obtain ⟨hposP, hGP, hfailP⟩ := hpert (1 / (k : ℝ)) hε_pos hε_lt
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j => (k : ℤ) * unimodularBidiagInt n i j + 1
  have hM_int_pos : ∀ i j, 0 < M i j := by
    intro i j
    dsimp [M, unimodularBidiagInt]
    split_ifs <;> omega
  have hM_cast : (M.map Int.cast : Matrix (Fin n) (Fin n) ℝ) =
      (unimodularBidiag n + (1 / (k : ℝ)) • allOnes n n) * Matrix.diagonal (fun _ => (k : ℝ)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      unimodularBidiag, Matrix.map_apply]
    dsimp only [M, allOnes, smul_eq_mul]
    push_cast
    have hkne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    field_simp [hkne]
  obtain ⟨hGM, _, _, hiffM⟩ := lemma2_col_scaling_invariance
    (unimodularBidiag n + (1 / (k : ℝ)) • allOnes n n) hGP (fun _ => (k : ℝ)) (fun _ => hk_pos)
  rw [← hM_cast] at hGM hiffM
  have hposM : PosMatrix (M.map Int.cast) := by
    intro i j
    simp only [Matrix.map_apply]
    exact_mod_cast hM_int_pos i j
  have hfailM : ¬ SatisfiesConj1 (M.map Int.cast) := fun h => hfailP (hiffM.mp h)
  -- Column-stochastic normalization of M
  let colSum : Fin n → ℝ := fun j => ∑ i : Fin n, (M.map Int.cast : Matrix (Fin n) (Fin n) ℝ) i j
  have hcs_pos : ∀ j : Fin n, 0 < colSum j := by
    intro j
    apply Finset.sum_pos (fun i _ => hposM i j)
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let d : Fin n → ℝ := fun j => (colSum j)⁻¹
  have hd_pos : ∀ j : Fin n, 0 < d j := fun j => inv_pos.mpr (hcs_pos j)
  let W : Matrix (Fin n) (Fin n) ℝ := (M.map Int.cast) * Matrix.diagonal d
  obtain ⟨hGW, _, _, hiffW⟩ := lemma2_col_scaling_invariance (M.map Int.cast) hGM d hd_pos
  have hposW : PosMatrix W := by
    intro i j
    simp only [W, Matrix.mul_diagonal]
    exact mul_pos (hposM i j) (hd_pos j)
  have hcsW : ColStochastic W := by
    refine ⟨hposW.toNonneg, fun j => ?_⟩
    simp only [W, Matrix.mul_diagonal, ← Finset.sum_mul, d]
    exact mul_inv_cancel₀ (ne_of_gt (hcs_pos j))
  have hfailW : ¬ SatisfiesConj1 W := fun h => hfailM (hiffW.mp h)
  exact ⟨⟨M, hM_int_pos, hposM, hGM, hfailM⟩, ⟨W, hposW, hcsW, hGW, hfailW⟩⟩

/-! ### Theorem 1(b): Complete Disproof for Every `n ≥ 4` Across All Four Structured Classes -/

/-- **Theorem 1(b) (Complete disproof for all `n ≥ 4`):**
For every integer `n ≥ 4`, Conjecture 1 is false in ALL FOUR structured matrix classes:
1. `{0, 1}` unimodular integer (`det = 1`) matrices (for all `n ≥ 4`), plus the even unimodular
   family `I_n + C_n + E_{n-1,n-1}` (even `n ≥ 4`) and odd doubly stochastic circulant family
   `W_n = (I_n + C_n)/2` (odd `n ≥ 5`);
2. unified doubly stochastic circulant (symmetric DMC) matrices `W_n^{(α)}` for every
   `α ∈ (0, 1) \ {1/2}`;
3. strictly positive integer matrices, strictly positive column-stochastic matrices, and
   strictly positive doubly stochastic circulant matrices;
4. genuine `n² × n` Shannon channel-inclusion dictionary submatrices `dictMat (W_n^{(α)})`. -/
theorem theorem1b_complete_disproof (n : ℕ) (hn : 4 ≤ n) :
    -- (i) Unimodular {0, 1} for all n >= 4 (plus even unimodular & odd circulant)
    (∃ M : Matrix (Fin n) (Fin n) ℤ,
      IsUnimodularInt M ∧ (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      NonnegMatrix (M.map Int.cast) ∧ HasIndepCols (M.map Int.cast) ∧
      ¬ SatisfiesConj1 (M.map Int.cast)) ∧
    -- (ii) Unified doubly stochastic circulant for all α ∈ (0, 1) \ {1/2}
    (∀ α : ℝ, 0 < α → α < 1 → α ≠ 1 / 2 →
      DoublyStochastic (unifiedCircMat n α) ∧
      IsCirculant (by omega : 0 < n) (unifiedCircMat n α) ∧
      HasIndepCols (unifiedCircMat n α) ∧
      ¬ SatisfiesConj1 (unifiedCircMat n α)) ∧
    -- (iii) Strictly positive integer, strictly positive column-stochastic, and strictly positive
    --       doubly stochastic circulant matrices
    (∃ M : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, 0 < M i j) ∧ PosMatrix (M.map Int.cast) ∧
      HasIndepCols (M.map Int.cast) ∧ ¬ SatisfiesConj1 (M.map Int.cast)) ∧
    (∃ W : Matrix (Fin n) (Fin n) ℝ,
      PosMatrix W ∧ ColStochastic W ∧ HasIndepCols W ∧ ¬ SatisfiesConj1 W) ∧
    (∃ W : Matrix (Fin n) (Fin n) ℝ,
      PosMatrix W ∧ DoublyStochastic W ∧ IsCirculant (by omega : 0 < n) W ∧
      HasIndepCols W ∧ ¬ SatisfiesConj1 W) ∧
    -- (iv) Genuine n^2 x n Shannon channel-inclusion dictionary submatrix
    (∃ K : Matrix (Fin n) (Fin n) ℝ,
      DoublyStochastic K ∧ IsCirculant (by omega : 0 < n) K ∧
      NonnegMatrix (dictMat K) ∧ HasIndepCols (dictMat K) ∧
      gram (dictMat K) = (n : ℝ) • gram K ∧ ¬ SatisfiesConj1 (dictMat K)) := by
  obtain ⟨hdetU, _, hnnU, hGU, hfailU⟩ := unimodular_bidiag_disproof n hn
  have hU01 : ∀ i j, unimodularBidiagInt n i j = 0 ∨ unimodularBidiagInt n i j = 1 := by
    intro i j; by_cases h : i.val = j.val ∨ i.val + 1 = j.val <;> simp [unimodularBidiagInt, h]
  obtain ⟨hposInt, hposCS⟩ := strictly_positive_integer_and_colStoch_all_ge_four n hn
  obtain ⟨hds23, hcirc23, _, _, _, ⟨ε₀, hε₀, _, hpert23⟩⟩ :=
    theorem8_unified_circulant n hn (α := (2 : ℝ) / 3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hposDS, hdsP, hcircP, hGP, hfailP⟩ :=
    hpert23 (ε₀ / 2) (by linarith) (by linarith)
  obtain ⟨hnnD, hGD, hgramD, _, hfailD⟩ :=
    cor9_dict_disproof n hn (α := (2 : ℝ) / 3) (by norm_num) (by norm_num) (Or.inl (by norm_num))
  refine ⟨⟨unimodularBidiagInt n, hdetU, hU01, hnnU, hGU, hfailU⟩, ?_, hposInt, hposCS,
    ⟨_, hposDS, hdsP, hcircP, hGP, hfailP⟩,
    ⟨unifiedCircMat n ((2 : ℝ) / 3), hds23, hcirc23, hnnD, hGD, hgramD, hfailD⟩⟩
  intro α h0 h1 hne
  obtain ⟨a, b, c, _, d, _⟩ := theorem8_unified_circulant n hn h0 h1 hne
  exact ⟨a, b, c, d⟩

end NonnegProj
