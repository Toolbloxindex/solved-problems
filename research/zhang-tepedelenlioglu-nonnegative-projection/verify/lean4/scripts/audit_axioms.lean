import NonnegProj

/-!
# Independent Audit Script: Resolution of Zhang-Tepedelenlioglu Conjecture 1 & Theorem 11 Rescue

Verifies exact theorem signatures, concrete non-vacuity controls, and Lean 4 kernel axiom
dependencies across every exported theorem in all 8 library submodules of `NonnegProj`.
Every checked declaration must depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace NonnegProj.Audit

open scoped Matrix BigOperators

-- ============================================================================
-- 1. Headline Theorems & Concrete Non-Vacuity Controls
-- ============================================================================

#print axioms NonnegProj.main_conj1_threshold
#print axioms NonnegProj.theorem1_complete_resolution
#print axioms NonnegProj.theorem1b_complete_disproof
#print axioms NonnegProj.theorem3_sharp_le_three
#print axioms NonnegProj.theorem5_minimal_four
#print axioms NonnegProj.theorem6_odd_circulant
#print axioms NonnegProj.theorem7_even_unimodular
#print axioms NonnegProj.theorem8_unified_circulant
#print axioms NonnegProj.cor9_dict_disproof
#print axioms NonnegProj.prop10_universal_peeling_iff
#print axioms NonnegProj.prop10_failure_G4_W5
#print axioms NonnegProj.theorem11a_min_residual_peeling_rule
#print axioms NonnegProj.theorem11a_peeling_step
#print axioms NonnegProj.theorem11b_peeling_chain
#print axioms NonnegProj.theorem7_zt14_unconditional_rescue
#print axioms NonnegProj.alg2_bug_algebra
#print axioms NonnegProj.alg2_bug_and_one_line_repair

#print axioms NonnegProj.control_affirmative_small_dims
#print axioms NonnegProj.control_counterexamples_concrete
#print axioms NonnegProj.control_peeling_rescue_and_alg2

-- ============================================================================
-- 2. All Remaining Exported Theorems Across Every Library Module
-- ============================================================================

-- Basic
#print axioms NonnegProj.lsMinimizer_iff_normalEq
#print axioms NonnegProj.lsMinimizer_pythagoras
#print axioms NonnegProj.lsMinimizer_unique

-- SchurProjection (Lemma 2)
#print axioms NonnegProj.gram_posDef
#print axioms NonnegProj.hasIndepCols_iff_det_gram_ne_zero
#print axioms NonnegProj.posDef_cauchy_schwarz_strict
#print axioms NonnegProj.orthProj_mulVec_ls
#print axioms NonnegProj.lemma2_schur_projection
#print axioms NonnegProj.lemma2_conj1_iff_invGram
#print axioms NonnegProj.lemma2_not_conj1_iff_invGram
#print axioms NonnegProj.lemma2_dual_cone
#print axioms NonnegProj.lemma2_col_scaling_invariance
#print axioms NonnegProj.gram_smul_invariance
#print axioms NonnegProj.lemma2_openness_of_failure
#print axioms NonnegProj.lemma2_strictly_positive_perturbation
#print axioms NonnegProj.lemma2_pos_doubly_stochastic_circulant_perturbation

-- SmallDimension (Theorem 3 & Corollary 4)
#print axioms NonnegProj.theorem3_n1
#print axioms NonnegProj.theorem3_n2
#print axioms NonnegProj.theorem3_n3_constructive
#print axioms NonnegProj.theorem3_n3
#print axioms NonnegProj.G3Uniq_properties
#print axioms NonnegProj.cor4_two_by_two_dmc_dict
#print axioms NonnegProj.cor4_bsc
#print axioms NonnegProj.cor4_bec_transpose

-- MinimalFour (Theorem 5 individual Table 1 witnesses)
#print axioms NonnegProj.theorem5a_G4
#print axioms NonnegProj.theorem5b_G4Pos
#print axioms NonnegProj.theorem5b_W4ColStoch
#print axioms NonnegProj.theorem5b_W4PosColStoch
#print axioms NonnegProj.theorem5c_W4Circ
#print axioms NonnegProj.theorem5c_W4CircPos
#print axioms NonnegProj.theorem5c_dictW4Circ

-- InfiniteFamilies & Disproof
#print axioms NonnegProj.unimodular_bidiag_disproof
#print axioms NonnegProj.cor9_dict_gram
#print axioms NonnegProj.strictly_positive_integer_and_colStoch_all_ge_four

-- PeelingRescue supporting theorems
#print axioms NonnegProj.peelCoord_lsMinimizer_and_residual
#print axioms NonnegProj.lsMinimizer_tower
#print axioms NonnegProj.peeling_step_pos_inner_product

-- ============================================================================
-- 3. Explicit Headline Signature Checks
-- ============================================================================

/-- Exact signature check: sharp dimensional dichotomy `n ≤ 3` vs. `n ≥ 4`. -/
example (n : ℕ) (hn : 1 ≤ n) :
    (∀ (m : ℕ) (G : Matrix (Fin m) (Fin n) ℝ),
      NonnegMatrix G → HasIndepCols G → SatisfiesConj1 G) ↔ n ≤ 3 :=
  main_conj1_threshold n hn

/-- Exact signature check: Lemma 2 Schur-complement projection formula and equivalence. -/
example {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (hG : HasIndepCols G) :
    (∀ k : Fin n,
      let P := (gram G)⁻¹
      let xhat : {j : Fin n // j ≠ k} → ℝ := fun j => -(P j.1 k) / (P k k)
      0 < P k k ∧
      IsLSMinimizer (colSubmatrix G k) (fun i => G i k) xhat ∧
      sqNorm ((fun i => G i k) - colSubmatrix G k *ᵥ xhat) = 1 / P k k) ∧
    (SatisfiesConj1 G ↔ ∃ k : Fin n, ∀ j : Fin n, j ≠ k → (gram G)⁻¹ j k ≤ 0) :=
  ⟨fun k => lemma2_schur_projection G hG k, lemma2_conj1_iff_invGram G hG⟩

/-- Exact signature check: Theorem 1 complete resolution (parts (a), (b)(i)-(iv), (c)). -/
example :
    (∀ (m n : ℕ), 1 ≤ n → n ≤ 3 →
      ∀ (G : Matrix (Fin m) (Fin n) ℝ), NonnegMatrix G → HasIndepCols G → SatisfiesConj1 G) ∧
    (∀ (n : ℕ) (hn : 4 ≤ n),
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
      (∀ α : ℝ, 0 < α → α < 1 → α ≠ 1 / 2 →
        DoublyStochastic (unifiedCircMat n α) ∧
        IsCirculant (by omega : 0 < n) (unifiedCircMat n α) ∧
        HasIndepCols (unifiedCircMat n α) ∧ ¬ SatisfiesConj1 (unifiedCircMat n α)) ∧
      (∃ M : Matrix (Fin n) (Fin n) ℤ,
        (∀ i j, 0 < M i j) ∧ PosMatrix (M.map Int.cast) ∧
        HasIndepCols (M.map Int.cast) ∧ ¬ SatisfiesConj1 (M.map Int.cast)) ∧
      (∃ W : Matrix (Fin n) (Fin n) ℝ,
        PosMatrix W ∧ ColStochastic W ∧ HasIndepCols W ∧ ¬ SatisfiesConj1 W) ∧
      (∃ W : Matrix (Fin n) (Fin n) ℝ,
        PosMatrix W ∧ DoublyStochastic W ∧ IsCirculant (by omega : 0 < n) W ∧
        HasIndepCols W ∧ ¬ SatisfiesConj1 W) ∧
      (∃ K : Matrix (Fin n) (Fin n) ℝ,
        DoublyStochastic K ∧ IsCirculant (by omega : 0 < n) K ∧
        NonnegMatrix (dictMat K) ∧ HasIndepCols (dictMat K) ∧
        gram (dictMat K) = (n : ℝ) • gram K ∧ ¬ SatisfiesConj1 (dictMat K))) ∧
    (∀ (m n : ℕ), 1 ≤ n →
      ∀ (G : Matrix (Fin m) (Fin n) ℝ), HasIndepCols G →
      ∀ (y : Fin n → ℝ), (∀ j, 0 ≤ y j) →
      ∃ σ : Equiv.Perm (Fin n),
        ∀ t : ℕ, 1 ≤ t → t ≤ n →
          let S : Finset (Fin n) := Finset.univ.filter (fun j => (σ.symm j).val < t)
          ∃ g : {j : Fin n // j ∈ S} → ℝ,
            IsLSMinimizer (submatrixCols G S) (G *ᵥ y) g ∧
            (∀ j, 0 ≤ g j) ∧
            ((∀ j, 0 < y j) → ∀ j, 0 < g j)) :=
  theorem1_complete_resolution

/-- Exact signature check: Theorem 5 all 7 minimal `n = 4` witnesses. -/
example :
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
      gram (dictMat W4Circ) = (4 : ℝ) • gram W4Circ ∧ ¬ SatisfiesConj1 (dictMat W4Circ)) :=
  theorem5_minimal_four

/-- Exact signature check: Proposition 10 equivalence of Conjecture 1 with universal peeling. -/
example {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (hG : HasIndepCols G) :
    SatisfiesConj1 G ↔
      ∃ k : Fin n, ∀ y : Fin n → ℝ, (∀ j, 0 ≤ y j) → ∀ j, 0 ≤ peelCoord G y k j :=
  (prop10_universal_peeling_iff G hG).2

/-- Exact signature check: Theorem 11(a) unconditional minimum-residual peeling rule. -/
example {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (hG : HasIndepCols G)
    (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) {k_star : Fin n}
    (hmin : ∀ j : Fin n, (y k_star) ^ 2 / (gram G)⁻¹ k_star k_star ≤ (y j) ^ 2 / (gram G)⁻¹ j j) :
    (∀ j : {j : Fin n // j ≠ k_star}, 0 ≤ peelCoord G y k_star j) ∧
    ((∀ j, 0 < y j) → ∀ j : {j : Fin n // j ≠ k_star}, 0 < peelCoord G y k_star j) :=
  theorem11a_min_residual_peeling_rule G hG y hy hmin

/-- Exact signature check: Unconditional rescue of Zhang-Tepedelenlioglu Theorem 7. -/
example {m N s : ℕ} (hs : 1 ≤ s)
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
            0 < (h - submatrixCols A P_prev *ᵥ g_prev) ⬝ᵥ (fun i => A i (e ⟨t - 1, by omega⟩).1)) ∧
      (∀ g_s : {j : Fin N // j ∈ S} → ℝ,
        IsLSMinimizer (submatrixCols A S) h g_s → h - submatrixCols A S *ᵥ g_s = 0) :=
  theorem7_zt14_unconditional_rescue hs A S hcard hS_indep y hy

/-- Exact signature check: Remark 3 Algorithm 2 boundary bug and one-line repair. -/
example {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 2 / 5) :
    (¬ linfLt (![0, 1 / 5, -2 / 5] : Fin 3 → ℝ) ε ∧
     ¬ linfLt (![1 / 5, 0, -2 / 5] : Fin 3 → ℝ) ε ∧
     nextDepthPublished 2 2 false = 3 ∧
     ¬ alg2LoopActive (nextDepthPublished 2 2 false) 2 false) ∧
    (nextDepthPatched 2 2 false = 2 ∧
     alg2LoopActive (nextDepthPatched 2 2 false) 2 false ∧
     linfLt (0 : Fin 3 → ℝ) ε ∧
     nextDepthPatched 2 2 true = 3 ∧
     ¬ alg2LoopActive (nextDepthPatched 2 2 true) 2 true) ∧
    (let S1 : Finset (Fin 3) := {1}
     let g1_ok : {j : Fin 3 // j ∈ S1} → ℝ := fun _ => 1
     let r1_ok : Fin 3 → ℝ := ![0, 1, 0]
     0 < h_bug ⬝ᵥ (fun i => A_bug i 1) ∧
     IsLSMinimizer (submatrixCols A_bug S1) h_bug g1_ok ∧
     (∀ j, 0 < g1_ok j) ∧
     h_bug - submatrixCols A_bug S1 *ᵥ g1_ok = r1_ok ∧
     0 < r1_ok ⬝ᵥ (fun i => A_bug i 2)) :=
  alg2_bug_and_one_line_repair hε0 hε

-- ============================================================================
-- 4. Concrete Non-Vacuity Control Checks
-- ============================================================================

example :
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
      ((1 : ℝ) / 3) ^ 2 / ((1 - 1 / 3) ^ 2 + ((1 : ℝ) / 3) ^ 2) = 1 / 5) :=
  control_affirmative_small_dims

example :
    (Finset.univ.filter (fun p : Fin 4 × Fin 4 => unimodularBidiagInt 4 p.1 p.2 ≠ 0)).card = 7 ∧
    (Finset.univ.filter (fun p : Fin 4 × Fin 4 => G4Int p.1 p.2 ≠ 0)).card = 8 ∧
    (IsUnimodularInt (unimodularBidiagInt 4) ∧ ¬ SatisfiesConj1 (unimodularBidiag 4)) ∧
    (IsUnimodularInt (unimodularBidiagInt 5) ∧ ¬ SatisfiesConj1 (unimodularBidiag 5)) ∧
    (DoublyStochastic (oddCirculantMat 5) ∧ ¬ SatisfiesConj1 (oddCirculantMat 5)) ∧
    (DoublyStochastic (oddCirculantMat 7) ∧ ¬ SatisfiesConj1 (oddCirculantMat 7)) ∧
    (IsUnimodularInt (evenUnimodularInt 6) ∧ ¬ SatisfiesConj1 (evenUnimodularMat 6)) ∧
    (NonnegMatrix (dictMat (unifiedCircMat 5 (1 / 2))) ∧
      HasIndepCols (dictMat (unifiedCircMat 5 (1 / 2))) ∧
      ¬ SatisfiesConj1 (dictMat (unifiedCircMat 5 (1 / 2)))) :=
  control_counterexamples_concrete

example :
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
      ¬ alg2LoopActive (nextDepthPatched 2 2 true) 2 true) :=
  control_peeling_rescue_and_alg2

end NonnegProj.Audit
