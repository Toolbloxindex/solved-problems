module

public import TranspositionAlpha.Bipartite

@[expose] public section

/-!
# Exact Operator Reductions and Qubit Identity (Proposition 2.1)

This module formalizes Section 2 of the paper (`prop:reduction`):

- Diamond norm characterization on pure states with a `d`-dimensional ancilla for every
  Hermiticity-preserving linear map `Ψ : M_d(ℂ) → M_{d'}(ℂ)` (flag trick, spectral convexity,
  Schmidt isometric reduction to ancilla dimension `d`).
- Exact channel and transposition diamond norms: `‖T‖_◇ = 1` for every CPTP channel `T`, and
  `‖Θ_d‖_◇ = d` (attained on the maximally entangled projector `Ω_d`).
- Exact operator reductions `α_HPTA(d) = β(d)` and `α_CPTP(d) = β_1(d)` for every `d ≥ 2`,
  including singular marginals `R`.
- Qubit (`d = 2`) symplectic identity `Zᵀ = (Tr Z) I - J_2 Z J_2ᴴ`, giving `‖X^Γ‖_1 = ‖X‖_1`
  whenever `Tr_1 X = 0`, and proving `α_unitary(2) = α_CPTP(2) = β_1(2) = α_HPTA(2) = β(2) = 1/2`,
  with every non-identity qubit unitary channel attaining `a(id - Ad_U) = 1/2`.
-/

open scoped Matrix MatrixOrder Kronecker ComplexOrder BigOperators
open Matrix

namespace TranspositionAlpha

section DiamondNormReduction

/-- Reindexing a square matrix by an equivalence preserves trace norm. -/
lemma traceNorm_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : β ≃ α) (A : Matrix α α ℂ) :
    traceNorm (A.submatrix e e) = traceNorm A := by
  obtain ⟨U, V, σ, hU, hV, hσ, hA⟩ := exists_svd A
  rw [traceNorm_of_svd hU hV hσ hA]
  have hUe : U.submatrix e e ∈ Matrix.unitaryGroup β ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext a b
    have hmul := congrFun (congrFun (unitary_conjTranspose_mul_self hU) (e a)) (e b)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.one_apply] at hmul ⊢
    rw [← e.sum_comp] at hmul
    simpa [e.injective.eq_iff] using hmul
  have hVe : V.submatrix e e ∈ Matrix.unitaryGroup β ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext a b
    have hmul := congrFun (congrFun (unitary_conjTranspose_mul_self hV) (e a)) (e b)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.one_apply] at hmul ⊢
    rw [← e.sum_comp] at hmul
    simpa [e.injective.eq_iff] using hmul
  have hAe : A.submatrix e e =
      U.submatrix e e * diagonal (fun p => (σ (e p) : ℂ)) * (V.submatrix e e)ᴴ := by
    ext a b
    have hx := congrFun (congrFun hA (e a)) (e b)
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hx ⊢
    rw [← e.sum_comp] at hx
    exact hx
  rw [traceNorm_of_svd hUe hVe (fun p => hσ (e p)) hAe]
  exact e.sum_comp σ

/-- Hermitian dilation (flag matrix) `(1/2) * [[0, A], [Aᴴ, 0]]` on `Fin 2 × α`. -/
noncomputable def flagMat {α : Type*} (A : Matrix α α ℂ) : Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
  Matrix.of fun (s, a) (t, b) =>
    if s = 0 ∧ t = 1 then ((2 : ℂ)⁻¹) * A a b
    else if s = 1 ∧ t = 0 then ((2 : ℂ)⁻¹) * Aᴴ a b
    else 0

@[simp]
lemma flagMat_apply {α : Type*} (A : Matrix α α ℂ) (s t : Fin 2) (a b : α) :
    flagMat A (s, a) (t, b) =
      if s = 0 ∧ t = 1 then ((2 : ℂ)⁻¹) * A a b
      else if s = 1 ∧ t = 0 then ((2 : ℂ)⁻¹) * Aᴴ a b
      else 0 := rfl

lemma flagMat_isHermitian {α : Type*} (A : Matrix α α ℂ) : (flagMat A).IsHermitian := by
  ext ⟨s, a⟩ ⟨t, b⟩
  fin_cases s <;> fin_cases t <;> simp [Matrix.conjTranspose_apply]

lemma traceNorm_flagMat {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    traceNorm (flagMat A) = traceNorm A := by
  let B : Matrix (Fin 2 × α) (Fin 2 × α) ℂ :=
    Matrix.of fun (s, a) (t, b) =>
      if s = 0 ∧ t = 0 then ((2 : ℂ)⁻¹) * absMat Aᴴ a b
      else if s = 1 ∧ t = 1 then ((2 : ℂ)⁻¹) * absMat A a b
      else 0
  have hB_apply : ∀ s t a b, B (s, a) (t, b) =
      if s = 0 ∧ t = 0 then ((2 : ℂ)⁻¹) * absMat Aᴴ a b
      else if s = 1 ∧ t = 1 then ((2 : ℂ)⁻¹) * absMat A a b
      else 0 := fun _ _ _ _ => rfl
  have hB_psd : B.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext ⟨s, a⟩ ⟨t, b⟩
      have h0 := congrFun (congrFun (absMat_posSemidef Aᴴ).isHermitian.eq a) b
      have h1 := congrFun (congrFun (absMat_posSemidef A).isHermitian.eq a) b
      simp only [Matrix.conjTranspose_apply, hB_apply] at h0 h1 ⊢
      fin_cases s <;> fin_cases t <;> simp [h0, h1]
    · have hsplit : star v ⬝ᵥ (B *ᵥ v) =
          ((2 : ℂ)⁻¹) * (star (fun a => v (0, a)) ⬝ᵥ (absMat Aᴴ *ᵥ fun a => v (0, a))) +
          ((2 : ℂ)⁻¹) * (star (fun a => v (1, a)) ⬝ᵥ (absMat A *ᵥ fun a => v (1, a))) := by
        simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          hB_apply, Fin.isValue, zero_ne_one, one_ne_zero,
          and_self, and_false, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero,
          add_zero, zero_add, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hsplit]
      have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (absMat_posSemidef Aᴴ)).2 (fun a => v (0, a))
      have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (absMat_posSemidef A)).2 (fun a => v (1, a))
      have h2 : (0 : ℂ) ≤ (2 : ℂ)⁻¹ := by
        rw [show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num]
        exact_mod_cast (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      exact add_nonneg (mul_nonneg h2 h0) (mul_nonneg h2 h1)
  have hB_sq : B * B = (flagMat A)ᴴ * flagMat A := by
    rw [(flagMat_isHermitian A).eq]
    ext ⟨s, a⟩ ⟨t, b⟩
    have hAA : (absMat A * absMat A) a b = (Aᴴ * A) a b :=
      congrFun (congrFun (absMat_mul_self A) a) b
    have hAAh : (absMat Aᴴ * absMat Aᴴ) a b = (A * Aᴴ) a b := by
      have h := congrFun (congrFun (absMat_mul_self Aᴴ) a) b
      simpa [Matrix.conjTranspose_conjTranspose] using h
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hB_apply,
      flagMat_apply] at hAA hAAh ⊢
    fin_cases s <;> fin_cases t <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_self,
        and_false, false_and, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
        zero_add]
    · calc ∑ x : α, (2 : ℂ)⁻¹ * absMat Aᴴ a x * ((2 : ℂ)⁻¹ * absMat Aᴴ x b)
          = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * ∑ x : α, absMat Aᴴ a x * absMat Aᴴ x b := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * ∑ x : α, A a x * Aᴴ x b := by rw [hAAh]
        _ = ∑ x : α, (2 : ℂ)⁻¹ * A a x * ((2 : ℂ)⁻¹ * Aᴴ x b) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    · calc ∑ x : α, (2 : ℂ)⁻¹ * absMat A a x * ((2 : ℂ)⁻¹ * absMat A x b)
          = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * ∑ x : α, absMat A a x * absMat A x b := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * ∑ x : α, Aᴴ a x * A x b := by rw [hAA]
        _ = ∑ x : α, (2 : ℂ)⁻¹ * Aᴴ a x * ((2 : ℂ)⁻¹ * A x b) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hAbs : absMat (flagMat A) = B := sqrtMat_unique hB_psd hB_sq
  rw [traceNorm, hAbs]
  have htr : B.trace = ((2 : ℂ)⁻¹) * (absMat Aᴴ).trace + ((2 : ℂ)⁻¹) * (absMat A).trace := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, hB_apply,
      Fin.isValue, one_ne_zero, and_self, ↓reduceIte, Finset.mul_sum]
  rw [htr, Complex.add_re]
  have hhalf : ∀ z : ℂ, ((2 : ℂ)⁻¹ * z).re = (2 : ℝ)⁻¹ * z.re := by
    intro z
    rw [show (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hhalf, hhalf]
  have h1 : (absMat Aᴴ).trace.re = traceNorm A := by rw [← traceNorm, traceNorm_conjTranspose]
  have h2 : (absMat A).trace.re = traceNorm A := rfl
  rw [h1, h2]
  ring

/-- Partial-isometry conjugation invariance of trace norm: if `W : Matrix m k ℂ` satisfies
`Wᴴ * W = Q` with `Q * Q = Q`, `Q * Y = Y`, and `Y * Q = Y`, then
`traceNorm (W * Y * Wᴴ) = traceNorm Y`. -/
lemma traceNorm_partialIsometry_conj {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    [DecidableEq k] {W : Matrix m k ℂ} {Y : Matrix k k ℂ}
    (hQ_proj : (Wᴴ * W) * (Wᴴ * W) = Wᴴ * W)
    (hQY : (Wᴴ * W) * Y = Y) (hYQ : Y * (Wᴴ * W) = Y) :
    traceNorm (W * Y * Wᴴ) = traceNorm Y := by
  let Q : Matrix k k ℂ := Wᴴ * W
  have hQ_h : Q.IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self W).isHermitian
  have h1Q_psd : (1 - Q).PosSemidef := by
    have heq : 1 - Q = (1 - Q)ᴴ * (1 - Q) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ_h.eq,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, hQ_proj]
      abel
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - Q)
  have hY1Q : Y * (1 - Q) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hYQ, sub_self]
  have habs_1Q : absMat Y * (1 - Q) = 0 := by
    have hhs : hsNorm (absMat Y * (1 - Q)) ^ 2 = 0 := by
      rw [hsNorm_sq_eq_trace_re, Matrix.conjTranspose_mul, (absMat_posSemidef Y).isHermitian.eq,
        h1Q_psd.isHermitian.eq]
      have htr : ((1 - Q) * absMat Y * (absMat Y * (1 - Q))).trace = 0 := by
        calc ((1 - Q) * absMat Y * (absMat Y * (1 - Q))).trace
            = ((1 - Q) * (absMat Y * absMat Y) * (1 - Q)).trace := by simp only [Matrix.mul_assoc]
          _ = ((1 - Q) * (Yᴴ * Y) * (1 - Q)).trace := by rw [absMat_mul_self]
          _ = ((1 - Q) * Yᴴ * (Y * (1 - Q))).trace := by simp only [Matrix.mul_assoc]
          _ = 0 := by simp [hY1Q]
      rw [htr, Complex.zero_re]
    exact hsNorm_eq_zero.mp (sq_eq_zero_iff.mp hhs)
  have habsQ : absMat Y * Q = absMat Y := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at habs_1Q
    exact habs_1Q.symm
  have hQabs : Q * absMat Y = absMat Y := by
    have h := congrArg Matrix.conjTranspose habsQ
    rw [Matrix.conjTranspose_mul, hQ_h.eq, (absMat_posSemidef Y).isHermitian.eq] at h
    exact h
  have hAbs : absMat (W * Y * Wᴴ) = W * absMat Y * Wᴴ := by
    refine sqrtMat_unique ((absMat_posSemidef Y).mul_mul_conjTranspose_same W) ?_
    calc (W * absMat Y * Wᴴ) * (W * absMat Y * Wᴴ)
        = W * (absMat Y * Q) * absMat Y * Wᴴ := by simp only [Q, Matrix.mul_assoc]
      _ = W * (absMat Y * absMat Y) * Wᴴ := by rw [habsQ]; simp only [Matrix.mul_assoc]
      _ = W * (Yᴴ * Y) * Wᴴ := by rw [absMat_mul_self]
      _ = W * (Yᴴ * (Q * Y)) * Wᴴ := by rw [hQY]
      _ = (W * Y * Wᴴ)ᴴ * (W * Y * Wᴴ) := by
            simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
  rw [traceNorm, hAbs, Matrix.trace_mul_cycle]
  have htr : (Wᴴ * W * absMat Y).trace = (absMat Y).trace := by
    change (Q * absMat Y).trace = (absMat Y).trace
    rw [hQabs]
  rw [htr]; rfl

/-- Ancilla reduction for pure-state inputs: for any linear map `Ψ : M_d(ℂ) → M_{d'}(ℂ)` and any
vector `v ∈ ℂ^d ⊗ ℂ^m`, there exists `u ∈ ℂ^d ⊗ ℂ^d` with `‖u‖ = ‖v‖` and
`‖(Ψ ⊗ id_m)(|v⟩⟨v|)‖_1 = ‖(Ψ ⊗ id_d)(|u⟩⟨u|)‖_1`. -/
theorem pureState_ancilla_reduction {d d' m : ℕ}
    (Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ)
    (v : Fin d × Fin m → ℂ) :
    ∃ u : Fin d × Fin d → ℂ,
      vecNorm u = vecNorm v ∧
      traceNorm (ampliate Ψ m (pureState v)) = traceNorm (ampliate Ψ d (pureState u)) := by
  let A : Matrix (Fin d) (Fin m) ℂ := matOfVec v
  let M : Matrix (Fin d) (Fin d) ℂ := A * Aᴴ
  have hM : M.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose A
  let e := hM.isHermitian.eigenvectorBasis
  let lam := hM.isHermitian.eigenvalues
  have hlam_nn : ∀ j, 0 ≤ lam j := hM.eigenvalues_nonneg
  let u : Fin d × Fin d → ℂ := fun (i, j) => ((Real.sqrt (lam j) : ℝ) : ℂ) * (e j : Fin d → ℂ) i
  let V : Matrix (Fin m) (Fin d) ℂ := Matrix.of fun a j =>
    if 0 < lam j then (((Real.sqrt (lam j))⁻¹ : ℝ) : ℂ) * (Aᵀ *ᵥ star (e j : Fin d → ℂ)) a
    else 0
  have hV_apply : ∀ a j, V a j =
      if 0 < lam j then (((Real.sqrt (lam j))⁻¹ : ℝ) : ℂ) * (Aᵀ *ᵥ star (e j : Fin d → ℂ)) a
      else 0 := fun _ _ => rfl
  have hnorm_u : vecNorm u = vecNorm v := by
    have hsq : vecNorm u ^ 2 = vecNorm v ^ 2 := by
      rw [vecNorm_sq, Fintype.sum_prod_type, Finset.sum_comm]
      have h1 : ∀ j : Fin d, ∑ i : Fin d, ‖u (i, j)‖ ^ 2 = lam j := by
        intro j
        have hvn : ∑ i : Fin d, ‖(e j : Fin d → ℂ) i‖ ^ 2 = 1 := by
          have h2 : vecNorm (e j : Fin d → ℂ) = 1 := e.orthonormal.1 j
          rw [← vecNorm_sq, h2, one_pow]
        calc ∑ i : Fin d, ‖u (i, j)‖ ^ 2
            = ∑ i : Fin d, lam j * ‖(e j : Fin d → ℂ) i‖ ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [u, norm_mul, mul_pow, Complex.norm_real,
                  Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hlam_nn j)]
          _ = lam j * ∑ i : Fin d, ‖(e j : Fin d → ℂ) i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = lam j := by rw [hvn, mul_one]
      simp_rw [h1]
      have htr : ∑ j : Fin d, lam j = M.trace.re := by
        have h := congrArg Complex.re hM.isHermitian.trace_eq_sum_eigenvalues
        simpa [lam] using h.symm
      rw [htr]
      have hMtr : M.trace.re = hsNorm A ^ 2 := by
        rw [trace_mul_conjTranspose_self_eq_hsNorm_sq, Complex.ofReal_re]
      rw [hMtr, hsNorm_matOfVec]
    exact (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp hsq
  have hcol_inner : ∀ j k : Fin d,
      (Vᴴ * V) j k = if j = k ∧ 0 < lam j then 1 else 0 := by
    intro j k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hV_apply]
    by_cases hj : 0 < lam j
    · by_cases hk : 0 < lam k
      · simp only [hj, hk, ↓reduceIte, Complex.star_def, map_mul, Complex.conj_ofReal]
        have hdot : ∑ a : Fin m,
            star ((Aᵀ *ᵥ star (e j : Fin d → ℂ)) a) * (Aᵀ *ᵥ star (e k : Fin d → ℂ)) a =
            star (e k : Fin d → ℂ) ⬝ᵥ (M *ᵥ (e j : Fin d → ℂ)) := by
          have hst : ∀ x : Fin d → ℂ, star (Aᵀ *ᵥ star x) = Aᴴ *ᵥ x := by
            intro x; ext a; simp [mulVec, dotProduct, Matrix.conjTranspose_apply]
          have h2 : ∑ a : Fin m,
              star ((Aᵀ *ᵥ star (e j : Fin d → ℂ)) a) * (Aᵀ *ᵥ star (e k : Fin d → ℂ)) a =
              star (Aᴴ *ᵥ (e k : Fin d → ℂ)) ⬝ᵥ (Aᴴ *ᵥ (e j : Fin d → ℂ)) := by
            simp only [dotProduct, Pi.star_apply]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← hst (e j : Fin d → ℂ), ← hst (e k : Fin d → ℂ), Pi.star_apply, Pi.star_apply,
              star_star, mul_comm]
          rw [h2, star_mulVec, dotProduct_mulVec, vecMul_vecMul, dotProduct_mulVec,
            Matrix.conjTranspose_conjTranspose]
        have hsum : ∑ a : Fin m,
            (((Real.sqrt (lam j))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) ((Aᵀ *ᵥ star (e j : Fin d → ℂ)) a) *
              ((((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) * (Aᵀ *ᵥ star (e k : Fin d → ℂ)) a) =
            (((Real.sqrt (lam j))⁻¹ * (Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) *
              (star (e k : Fin d → ℂ) ⬝ᵥ (M *ᵥ (e j : Fin d → ℂ))) := by
          rw [← hdot, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Complex.ofReal_mul, Complex.star_def]; ring
        rw [hsum, hM.isHermitian.mulVec_eigenvectorBasis j, dotProduct_smul, dotProduct_comm,
          ← EuclideanSpace.inner_eq_star_dotProduct]
        have horth := orthonormal_iff_ite.mp e.orthonormal k j
        rw [horth]
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, and_self, Complex.real_smul, mul_one]
          have hreal : (Real.sqrt (lam j))⁻¹ * (Real.sqrt (lam j))⁻¹ * lam j = 1 := by
            rw [← mul_inv, Real.mul_self_sqrt hj.le, inv_mul_cancel₀ hj.ne']
          exact_mod_cast hreal
        · have hkj : k ≠ j := Ne.symm hjk
          simp [hjk, hkj]
      · have hne : ¬(j = k ∧ 0 < lam j) := fun ⟨h1, h2⟩ => hk (h1 ▸ h2)
        simp [hk, hne]
    · simp [hj]
  have hV_proj : (Vᴴ * V) * (Vᴴ * V) = Vᴴ * V := by
    ext j k
    rw [Matrix.mul_apply, hcol_inner j k]
    rw [Finset.sum_congr rfl fun r _ => by rw [hcol_inner j r, hcol_inner r k]]
    have h1 : ∀ r : Fin d,
        (if j = r ∧ 0 < lam j then (1 : ℂ) else 0) * (if r = k ∧ 0 < lam r then 1 else 0) =
        if r = j then (if j = k ∧ 0 < lam j then 1 else 0) else 0 := by
      intro r
      by_cases hr : r = j
      · subst hr; by_cases h1 : 0 < lam r
        · by_cases h2 : r = k <;> simp [h1, h2]
        · simp [h1]
      · have hne : j ≠ r := Ne.symm hr
        simp [hr, hne]
    rw [Finset.sum_congr rfl fun r _ => h1 r]
    simp
  have hA_zero : ∀ j : Fin d, lam j = 0 → Aᵀ *ᵥ star (e j : Fin d → ℂ) = 0 := by
    intro j hj0
    have hnorm : vecNorm (Aᴴ *ᵥ (e j : Fin d → ℂ)) ^ 2 = 0 := by
      rw [← star_dotProduct_self_re]
      have h1 : star (Aᴴ *ᵥ (e j : Fin d → ℂ)) ⬝ᵥ (Aᴴ *ᵥ (e j : Fin d → ℂ)) =
          star (e j : Fin d → ℂ) ⬝ᵥ (M *ᵥ (e j : Fin d → ℂ)) := by
        rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, dotProduct_mulVec,
          Matrix.conjTranspose_conjTranspose]
      have hj0' : hM.isHermitian.eigenvalues j = 0 := hj0
      rw [h1, hM.isHermitian.mulVec_eigenvectorBasis j, dotProduct_smul, Complex.real_smul,
        hj0', Complex.ofReal_zero, zero_mul, Complex.zero_re]
    have h0 : Aᴴ *ᵥ (e j : Fin d → ℂ) = 0 := vecNorm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    ext a
    have ha := congrArg star (congrFun h0 a)
    simpa [mulVec, dotProduct, Matrix.conjTranspose_apply] using ha
  have hv_eq : ∀ (i : Fin d) (a : Fin m), v (i, a) = ∑ j : Fin d, V a j * u (i, j) := by
    intro i a
    have hterm : ∀ j : Fin d, V a j * u (i, j) =
        (Aᵀ *ᵥ star (e j : Fin d → ℂ)) a * (e j : Fin d → ℂ) i := by
      intro j
      by_cases hj : 0 < lam j
      · simp only [hV_apply, hj, ↓reduceIte, u]
        have hcan : (((Real.sqrt (lam j))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (lam j) : ℝ) : ℂ) = 1 := by
          have : (Real.sqrt (lam j))⁻¹ * Real.sqrt (lam j) = 1 :=
            inv_mul_cancel₀ (Real.sqrt_pos.mpr hj).ne'
          exact_mod_cast this
        calc (((Real.sqrt (lam j))⁻¹ : ℝ) : ℂ) * (Aᵀ *ᵥ star (e j : Fin d → ℂ)) a *
              (((Real.sqrt (lam j) : ℝ) : ℂ) * (e j : Fin d → ℂ) i)
            = ((((Real.sqrt (lam j))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (lam j) : ℝ) : ℂ)) *
                ((Aᵀ *ᵥ star (e j : Fin d → ℂ)) a * (e j : Fin d → ℂ) i) := by ring
          _ = (Aᵀ *ᵥ star (e j : Fin d → ℂ)) a * (e j : Fin d → ℂ) i := by rw [hcan, one_mul]
      · have hj0 : lam j = 0 := le_antisymm (not_lt.mp hj) (hlam_nn j)
        simp [hV_apply, hj, hA_zero j hj0]
    simp_rw [hterm]
    have hcomp : ∀ r : Fin d, ∑ j : Fin d, star ((e j : Fin d → ℂ) r) * (e j : Fin d → ℂ) i =
        if i = r then 1 else 0 := by
      intro r
      have hU := congrFun (congrFun (unitary_mul_conjTranspose_self
        hM.isHermitian.eigenvectorUnitary.2) i) r
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply] at hU
      simpa [mul_comm] using hU
    calc v (i, a) = ∑ r : Fin d, (if i = r then (1 : ℂ) else 0) * A r a := by simp [A, matOfVec]
      _ = ∑ r : Fin d, (∑ j : Fin d, star ((e j : Fin d → ℂ) r) * (e j : Fin d → ℂ) i) * A r a := by
            simp_rw [hcomp]
      _ = ∑ j : Fin d, ∑ r : Fin d, (A r a * star ((e j : Fin d → ℂ) r)) * (e j : Fin d → ℂ) i := by
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ j : Fin d, (Aᵀ *ᵥ star (e j : Fin d → ℂ)) a * (e j : Fin d → ℂ) i := by
            refine Finset.sum_congr rfl fun j _ => by
              rw [← Finset.sum_mul]; simp [mulVec, dotProduct]
  have hQ_u_eq : ∀ (s q : Fin d), ∑ t : Fin d, (Vᴴ * V) q t * u (s, t) = u (s, q) := by
    intro s q
    simp_rw [hcol_inner]
    have h2 : ∀ t : Fin d, (if q = t ∧ 0 < lam q then (1 : ℂ) else 0) * u (s, t) =
        if t = q then (if 0 < lam q then u (s, q) else 0) else 0 := by
      intro t; by_cases ht : t = q
      · subst ht; by_cases hl : 0 < lam t <;> simp [hl]
      · have hne : q ≠ t := Ne.symm ht
        simp [ht, hne]
    simp_rw [h2]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hl : 0 < lam q
    · simp [hl]
    · have hl0 : lam q = 0 := le_antisymm (not_lt.mp hl) (hlam_nn q)
      simp [u, hl0]
  let W : Matrix (Fin d' × Fin m) (Fin d' × Fin d) ℂ := (1 : Matrix (Fin d') (Fin d') ℂ) ⊗ₖ V
  have hAmp : ampliate Ψ m (pureState v) = W * ampliate Ψ d (pureState u) * Wᴴ := by
    ext ⟨i, a⟩ ⟨k, b⟩
    have hblk : Matrix.of (fun r s => pureState v (r, a) (s, b)) =
        ∑ p : Fin d, ∑ q : Fin d,
          (V a p * star (V b q)) • Matrix.of (fun r s => pureState u (r, p) (s, q)) := by
      ext r s
      simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState,
        ketBra, vecMulVec_apply, Pi.star_apply, hv_eq r a, hv_eq s b, star_sum, star_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp only [ampliate_apply, hblk, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    have hleft : ∀ x : Fin d', ∀ q : Fin d,
        (∑ y : Fin d', ∑ p : Fin d,
          (if i = y then (1 : ℂ) else 0) * V a p * ampliate Ψ d (pureState u) (y, p) (x, q)) *
          star ((if k = x then (1 : ℂ) else 0) * V b q) =
        if x = k then (∑ p : Fin d, V a p * ampliate Ψ d (pureState u) (i, p) (k, q)) * star (V b q)
        else 0 := by
      intro x q
      by_cases hx : x = k
      · subst hx
        simp only [↓reduceIte, one_mul]
        congr 1
        have hinner : ∀ y : Fin d', ∑ p : Fin d,
            (if i = y then (1 : ℂ) else 0) * V a p * ampliate Ψ d (pureState u) (y, p) (x, q) =
            if y = i then ∑ p : Fin d, V a p * ampliate Ψ d (pureState u) (i, p) (x, q) else 0 := by
          intro y; by_cases hy : y = i
          · subst hy; simp
          · have hne : i ≠ y := Ne.symm hy
            simp [hy, hne]
        simp_rw [hinner]; simp
      · have hne : k ≠ x := Ne.symm hx
        simp [hx, hne]
    simp_rw [hleft]
    have houter : ∀ x : Fin d',
        ∑ q : Fin d,
          (if x = k then (∑ p : Fin d, V a p * ampliate Ψ d (pureState u) (i, p) (k, q)) * star (V b q)
           else 0) =
        if x = k then ∑ q : Fin d, (∑ p : Fin d, V a p * ampliate Ψ d (pureState u) (i, p) (k, q)) * star (V b q)
        else 0 := by
      intro x; by_cases hx : x = k <;> simp [hx]
    simp_rw [houter]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_mul, ampliate_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hWW : Wᴴ * W = (1 : Matrix (Fin d') (Fin d') ℂ) ⊗ₖ (Vᴴ * V) := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hW_proj : (Wᴴ * W) * (Wᴴ * W) = Wᴴ * W := by
    rw [hWW, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hV_proj]
  have hVhV_h : ∀ t q : Fin d, (Vᴴ * V) t q = star ((Vᴴ * V) q t) := by
    intro t q
    have h := congrFun (congrFun (Matrix.posSemidef_conjTranspose_mul_self V).isHermitian.eq t) q
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hYQ : ampliate Ψ d (pureState u) * (Wᴴ * W) = ampliate Ψ d (pureState u) := by
    rw [hWW]
    ext ⟨i, p⟩ ⟨k, q⟩
    have hblk : Matrix.of (fun r s => pureState u (r, p) (s, q)) =
        ∑ t : Fin d, (Vᴴ * V) t q • Matrix.of (fun r s => pureState u (r, p) (s, t)) := by
      ext r s
      simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState,
        ketBra, vecMulVec_apply, Pi.star_apply]
      conv_lhs => rw [← hQ_u_eq s q]
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [star_mul, ← hVhV_h t q]; ring
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ampliate_apply]
    have h1 : ∀ x : Fin d', ∑ t : Fin d,
        Ψ (Matrix.of fun a b => pureState u (a, p) (b, t)) i x *
          ((if x = k then (1 : ℂ) else 0) * (Vᴴ * V) t q) =
        if x = k then ∑ t : Fin d,
          (Vᴴ * V) t q * Ψ (Matrix.of fun a b => pureState u (a, p) (b, t)) i k else 0 := by
      intro x; by_cases hx : x = k
      · subst hx
        simp only [↓reduceIte, one_mul]
        refine Finset.sum_congr rfl fun t _ => mul_comm _ _
      · simp [hx]
    rw [Finset.sum_congr rfl fun x _ => h1 x]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    conv_rhs => rw [hblk, map_sum]
    simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hQY : (Wᴴ * W) * ampliate Ψ d (pureState u) = ampliate Ψ d (pureState u) := by
    rw [hWW]
    ext ⟨i, p⟩ ⟨k, q⟩
    have hblk : Matrix.of (fun r s => pureState u (r, p) (s, q)) =
        ∑ t : Fin d, (Vᴴ * V) p t • Matrix.of (fun r s => pureState u (r, t) (s, q)) := by
      ext r s
      simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState,
        ketBra, vecMulVec_apply, Pi.star_apply]
      conv_lhs => rw [← hQ_u_eq r p]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ampliate_apply]
    have h1 : ∀ x : Fin d', ∑ t : Fin d,
        ((if i = x then (1 : ℂ) else 0) * (Vᴴ * V) p t) *
          Ψ (Matrix.of fun a b => pureState u (a, t) (b, q)) x k =
        if x = i then ∑ t : Fin d,
          (Vᴴ * V) p t * Ψ (Matrix.of fun a b => pureState u (a, t) (b, q)) i k else 0 := by
      intro x; by_cases hx : x = i
      · subst hx; simp
      · have hne : i ≠ x := Ne.symm hx
        simp [hx, hne]
    rw [Finset.sum_congr rfl fun x _ => h1 x]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    conv_rhs => rw [hblk, map_sum]
    simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine ⟨u, hnorm_u, ?_⟩
  rw [hAmp]
  exact traceNorm_partialIsometry_conj hW_proj hQY hYQ

/-- Core attainment theorem for Hermiticity-preserving maps: there exists a normalized pure state
`ψ ∈ ℂ^d ⊗ ℂ^d` attaining the maximum of `‖(Ψ ⊗ id_n)(Z)‖_1` across ALL ancilla dimensions `n ≥ 1`
and ALL trace-norm-1 inputs `Z`. -/
theorem exists_pureState_maximizing_diamond {d d' : ℕ} (hd : 1 ≤ d)
    {Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (hΨ : IsHermiticityPreserving Ψ) :
    ∃ ψ : Fin d × Fin d → ℂ, vecNorm ψ = 1 ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ Z : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ,
        traceNorm Z = 1 →
        traceNorm (ampliate Ψ n Z) ≤ traceNorm (ampliate Ψ d (pureState ψ)) := by
  let f : EuclideanSpace ℂ (Fin d × Fin d) → ℝ :=
    fun v => traceNorm (ampliate Ψ d (pureState (WithLp.ofLp v)))
  have hf_cont : Continuous f := by
    have hamp_cont : Continuous (ampliate Ψ d) := LinearMap.continuous_of_finiteDimensional _
    have hpure_cont : Continuous (fun v : EuclideanSpace ℂ (Fin d × Fin d) =>
        pureState (WithLp.ofLp v)) := by
      change Continuous (fun v : EuclideanSpace ℂ (Fin d × Fin d) =>
        fun p q : Fin d × Fin d => v.ofLp p * star (v.ofLp q))
      rw [continuous_pi_iff]; intro p; rw [continuous_pi_iff]; intro q
      have hcoord : ∀ x : Fin d × Fin d, Continuous (fun v : EuclideanSpace ℂ (Fin d × Fin d) =>
          v.ofLp x) := fun x => PiLp.continuous_apply 2 (fun _ => ℂ) x
      exact (hcoord p).mul (continuous_star.comp (hcoord q))
    exact continuous_traceNorm.comp (hamp_cont.comp hpure_cont)
  have hne_sph : (Metric.sphere (0 : EuclideanSpace ℂ (Fin d × Fin d)) 1).Nonempty := by
    let ψ₀ : Fin d × Fin d → ℂ := fun p => if p = (⟨0, hd⟩, ⟨0, hd⟩) then 1 else 0
    have hψ₀ : vecNorm ψ₀ = 1 := by
      have hsq : vecNorm ψ₀ ^ 2 = 1 := by
        rw [vecNorm_sq]
        have h1 : ∀ p : Fin d × Fin d, ‖ψ₀ p‖ ^ 2 = if p = (⟨0, hd⟩, ⟨0, hd⟩) then 1 else 0 := by
          intro p; by_cases hp : p = (⟨0, hd⟩, ⟨0, hd⟩) <;> simp [ψ₀, hp]
        simp_rw [h1]; simp
      exact (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp (by simpa using hsq)
    exact ⟨WithLp.toLp 2 ψ₀, by simpa [Metric.mem_sphere, dist_zero_right, vecNorm] using hψ₀⟩
  obtain ⟨v_max, hv_mem, hv_max⟩ := (isCompact_sphere _ _).exists_isMaxOn hne_sph hf_cont.continuousOn
  have hv_norm : vecNorm (WithLp.ofLp v_max) = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right, vecNorm] using hv_mem
  refine ⟨WithLp.ofLp v_max, hv_norm, fun n hn Z hZ1 => ?_⟩
  let e : Fin d × Fin (2 * n) ≃ Fin 2 × (Fin d × Fin n) :=
    { toFun := fun (i, t) => (⟨t.1 / n, Nat.div_lt_of_lt_mul (by omega)⟩,
        (i, ⟨t.1 % n, Nat.mod_lt _ (by omega)⟩))
      invFun := fun (s, (i, j)) => (i, ⟨s.1 * n + j.1, by
        have hs : s.1 < 2 := s.2
        have hj : j.1 < n := j.2
        nlinarith⟩)
      left_inv := fun (i, t) => Prod.ext rfl (Fin.ext (Nat.div_add_mod' t.1 n))
      right_inv := fun (s, (i, j)) => by
        have hj : j.1 < n := j.2; have hn0 : 0 < n := by omega
        refine Prod.ext (Fin.ext ?_) (Prod.ext rfl (Fin.ext ?_))
        · dsimp only
          rw [mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt hj, add_zero]
        · dsimp only
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj] }
  let e' : Fin d' × Fin (2 * n) ≃ Fin 2 × (Fin d' × Fin n) :=
    { toFun := fun (i, t) => (⟨t.1 / n, Nat.div_lt_of_lt_mul (by omega)⟩,
        (i, ⟨t.1 % n, Nat.mod_lt _ (by omega)⟩))
      invFun := fun (s, (i, j)) => (i, ⟨s.1 * n + j.1, by
        have hs : s.1 < 2 := s.2; have hj : j.1 < n := j.2; nlinarith⟩)
      left_inv := fun (i, t) => Prod.ext rfl (Fin.ext (Nat.div_add_mod' t.1 n))
      right_inv := fun (s, (i, j)) => by
        have hj : j.1 < n := j.2; have hn0 : 0 < n := by omega
        refine Prod.ext (Fin.ext ?_) (Prod.ext rfl (Fin.ext ?_))
        · dsimp only
          rw [mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt hj, add_zero]
        · dsimp only
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj] }
  let Zt : Matrix (Fin d × Fin (2 * n)) (Fin d × Fin (2 * n)) ℂ := (flagMat Z).submatrix e e
  have hZt_h : Zt.IsHermitian := by
    ext p q
    have h := congrFun (congrFun (flagMat_isHermitian Z).eq (e p)) (e q)
    simpa [Zt, Matrix.conjTranspose_apply, Matrix.submatrix_apply] using h
  have hZt_tn : traceNorm Zt = 1 := by
    rw [traceNorm_submatrix_equiv e (flagMat Z), traceNorm_flagMat, hZ1]
  have hAmp_Zt : ampliate Ψ (2 * n) Zt = (flagMat (ampliate Ψ n Z)).submatrix e' e' := by
    ext ⟨i, t₁⟩ ⟨k, t₂⟩
    simp only [ampliate_apply, Matrix.submatrix_apply, Zt, flagMat_apply, e, e', Equiv.coe_fn_mk]
    set s₁ : Fin 2 := ⟨t₁.1 / n, Nat.div_lt_of_lt_mul (by omega)⟩
    set s₂ : Fin 2 := ⟨t₂.1 / n, Nat.div_lt_of_lt_mul (by omega)⟩
    set j₁ : Fin n := ⟨t₁.1 % n, Nat.mod_lt _ (by omega)⟩
    set j₂ : Fin n := ⟨t₂.1 % n, Nat.mod_lt _ (by omega)⟩
    by_cases h01 : s₁ = 0 ∧ s₂ = 1
    · have hblk : (Matrix.of fun a b =>
          if s₁ = 0 ∧ s₂ = 1 then ((2 : ℂ)⁻¹) * Z (a, j₁) (b, j₂)
          else if s₁ = 1 ∧ s₂ = 0 then ((2 : ℂ)⁻¹) * Zᴴ (a, j₁) (b, j₂) else 0) =
          ((2 : ℂ)⁻¹) • Matrix.of (fun a b => Z (a, j₁) (b, j₂)) := by
        ext a b; simp [h01]
      change Ψ _ i k = if s₁ = 0 ∧ s₂ = 1 then _ else _
      rw [hblk, map_smul, Matrix.smul_apply, smul_eq_mul]
      simp [h01]
    · by_cases h10 : s₁ = 1 ∧ s₂ = 0
      · have hblk : (Matrix.of fun a b =>
            if s₁ = 0 ∧ s₂ = 1 then ((2 : ℂ)⁻¹) * Z (a, j₁) (b, j₂)
            else if s₁ = 1 ∧ s₂ = 0 then ((2 : ℂ)⁻¹) * Zᴴ (a, j₁) (b, j₂) else 0) =
            ((2 : ℂ)⁻¹) • (Matrix.of fun a b => Z (a, j₂) (b, j₁))ᴴ := by
          ext a b; simp [h10, Matrix.conjTranspose_apply]
        change Ψ _ i k = if s₁ = 0 ∧ s₂ = 1 then _ else _
        rw [hblk, map_smul, ← hΨ, Matrix.smul_apply, smul_eq_mul]
        simp [h10, Matrix.conjTranspose_apply]
      · have hblk : (Matrix.of fun a b =>
            if s₁ = 0 ∧ s₂ = 1 then ((2 : ℂ)⁻¹) * Z (a, j₁) (b, j₂)
            else if s₁ = 1 ∧ s₂ = 0 then ((2 : ℂ)⁻¹) * Zᴴ (a, j₁) (b, j₂) else 0) = 0 := by
          ext a b; simp [h01, h10]
        change Ψ _ i k = if s₁ = 0 ∧ s₂ = 1 then _ else _
        rw [hblk, map_zero, Matrix.zero_apply]
        simp [h01, h10]
  have htn_eq : traceNorm (ampliate Ψ n Z) = traceNorm (ampliate Ψ (2 * n) Zt) := by
    rw [hAmp_Zt, traceNorm_submatrix_equiv e', traceNorm_flagMat]
  rw [htn_eq]
  let lam := hZt_h.eigenvalues
  let ev := hZt_h.eigenvectorBasis
  have hZt_decomp : Zt = ∑ idx : Fin d × Fin (2 * n),
      (lam idx : ℂ) • pureState (ev idx : Fin d × Fin (2 * n) → ℂ) := by
    conv_lhs => rw [hZt_h.spectral_theorem, Unitary.conjStarAlgAut_apply]
    ext p q
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, pureState, ketBra, vecMulVec_apply, Pi.star_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply,
      lam, ev]
    refine Finset.sum_congr rfl fun idx _ => ?_
    change (ev idx : Fin d × Fin (2 * n) → ℂ) p * ((lam idx : ℝ) : ℂ) *
      star ((ev idx : Fin d × Fin (2 * n) → ℂ) q) = _
    ring
  have hsum_abs : ∑ idx : Fin d × Fin (2 * n), |lam idx| = 1 := by
    rw [← traceNorm_of_isHermitian hZt_h, hZt_tn]
  have hbound_ev : ∀ idx : Fin d × Fin (2 * n),
      traceNorm (ampliate Ψ (2 * n) (pureState (ev idx : Fin d × Fin (2 * n) → ℂ))) ≤ f v_max := by
    intro idx
    obtain ⟨u, hu_norm, hu_eq⟩ := pureState_ancilla_reduction Ψ (ev idx : Fin d × Fin (2 * n) → ℂ)
    rw [hu_eq]
    have hu1 : vecNorm u = 1 := by rw [hu_norm]; exact ev.orthonormal.1 idx
    exact hv_max (by simpa [Metric.mem_sphere, dist_zero_right, vecNorm] using hu1)
  calc traceNorm (ampliate Ψ (2 * n) Zt)
      = traceNorm (∑ idx, (lam idx : ℂ) •
          ampliate Ψ (2 * n) (pureState (ev idx : Fin d × Fin (2 * n) → ℂ))) := by
          rw [hZt_decomp, map_sum]
          congr 1; refine Finset.sum_congr rfl fun idx _ => map_smul _ _ _
    _ ≤ ∑ idx, traceNorm ((lam idx : ℂ) •
          ampliate Ψ (2 * n) (pureState (ev idx : Fin d × Fin (2 * n) → ℂ))) :=
          traceNorm_sum_le _ _
    _ = ∑ idx, |lam idx| *
          traceNorm (ampliate Ψ (2 * n) (pureState (ev idx : Fin d × Fin (2 * n) → ℂ))) := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ idx, |lam idx| * f v_max :=
          Finset.sum_le_sum fun idx _ =>
            mul_le_mul_of_nonneg_left (hbound_ev idx) (abs_nonneg _)
    _ = (∑ idx, |lam idx|) * f v_max := (Finset.sum_mul _ _ _).symm
    _ = f v_max := by rw [hsum_abs, one_mul]

/-- The diamond norm of a Hermiticity-preserving map is attained on a pure state with ancilla `d`. -/
theorem exists_pureState_diamondNorm {d d' : ℕ} (hd : 1 ≤ d)
    {Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (hΨ : IsHermiticityPreserving Ψ) :
    ∃ ψ : Fin d × Fin d → ℂ, vecNorm ψ = 1 ∧
      traceNorm (ampliate Ψ d (pureState ψ)) = diamondNorm Ψ := by
  obtain ⟨ψ, hψ, hmax⟩ := exists_pureState_maximizing_diamond hd hΨ
  refine ⟨ψ, hψ, ?_⟩
  have hmem : traceNorm (ampliate Ψ d (pureState ψ)) ∈
      {r : ℝ | ∃ (n : ℕ) (_ : 1 ≤ n) (Z : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ),
        traceNorm Z = 1 ∧ r = traceNorm (ampliate Ψ n Z)} := by
    exact ⟨d, hd, pureState ψ, by rw [traceNorm_pureState, hψ, one_pow], rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ (n : ℕ) (_ : 1 ≤ n)
      (Z : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ),
      traceNorm Z = 1 ∧ r = traceNorm (ampliate Ψ n Z)} := by
    refine ⟨traceNorm (ampliate Ψ d (pureState ψ)), ?_⟩
    rintro r ⟨n, hn, Z, hZ1, rfl⟩
    exact hmax n hn Z hZ1
  refine le_antisymm (le_csSup hbdd hmem) (csSup_le ⟨_, hmem⟩ ?_)
  rintro r ⟨n, hn, Z, hZ1, rfl⟩
  exact hmax n hn Z hZ1

lemma diamondNorm_eq_sSup_pureState {d d' : ℕ} (hd : 1 ≤ d)
    {Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (hΨ : IsHermiticityPreserving Ψ) :
    diamondNorm Ψ =
      sSup {r : ℝ | ∃ ψ : Fin d × Fin d → ℂ, vecNorm ψ = 1 ∧
        r = traceNorm (ampliate Ψ d (pureState ψ))} := by
  obtain ⟨ψ₀, hψ₀, hmax⟩ := exists_pureState_maximizing_diamond hd hΨ
  have hmem : traceNorm (ampliate Ψ d (pureState ψ₀)) ∈
      {r : ℝ | ∃ ψ : Fin d × Fin d → ℂ, vecNorm ψ = 1 ∧
        r = traceNorm (ampliate Ψ d (pureState ψ))} := ⟨ψ₀, hψ₀, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ ψ : Fin d × Fin d → ℂ, vecNorm ψ = 1 ∧
      r = traceNorm (ampliate Ψ d (pureState ψ))} := by
    refine ⟨traceNorm (ampliate Ψ d (pureState ψ₀)), ?_⟩
    rintro r ⟨ψ, hψ, rfl⟩
    exact hmax d hd (pureState ψ) (by rw [traceNorm_pureState, hψ, one_pow])
  have hdn : diamondNorm Ψ = traceNorm (ampliate Ψ d (pureState ψ₀)) := by
    have hmem' : traceNorm (ampliate Ψ d (pureState ψ₀)) ∈
        {r : ℝ | ∃ (n : ℕ) (_ : 1 ≤ n) (Z : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ),
          traceNorm Z = 1 ∧ r = traceNorm (ampliate Ψ n Z)} :=
      ⟨d, hd, pureState ψ₀, by rw [traceNorm_pureState, hψ₀, one_pow], rfl⟩
    have hbdd' : BddAbove {r : ℝ | ∃ (n : ℕ) (_ : 1 ≤ n)
        (Z : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ),
        traceNorm Z = 1 ∧ r = traceNorm (ampliate Ψ n Z)} := by
      refine ⟨traceNorm (ampliate Ψ d (pureState ψ₀)), ?_⟩
      rintro r ⟨n, hn, Z, hZ1, rfl⟩
      exact hmax n hn Z hZ1
    refine le_antisymm (csSup_le ⟨_, hmem'⟩ ?_) (le_csSup hbdd' hmem')
    rintro r ⟨n, hn, Z, hZ1, rfl⟩
    exact hmax n hn Z hZ1
  rw [hdn]
  refine le_antisymm (le_csSup hbdd hmem) (csSup_le ⟨_, hmem⟩ ?_)
  rintro r ⟨ψ, hψ, rfl⟩
  exact hmax d hd (pureState ψ) (by rw [traceNorm_pureState, hψ, one_pow])

lemma traceNorm_ampliate_le_diamondNorm {d d' n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (hΨ : IsHermiticityPreserving Ψ) (Z : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ) :
    traceNorm (ampliate Ψ n Z) ≤ diamondNorm Ψ * traceNorm Z := by
  by_cases hZ : Z = 0
  · subst hZ; simp [traceNorm_zero]
  · have htn_pos : 0 < traceNorm Z :=
      lt_of_le_of_ne (traceNorm_nonneg Z) (Ne.symm (mt traceNorm_eq_zero.mp hZ))
    obtain ⟨ψ₀, hψ₀, hmax⟩ := exists_pureState_maximizing_diamond hd hΨ
    have hdn : diamondNorm Ψ = traceNorm (ampliate Ψ d (pureState ψ₀)) := by
      have hmem' : traceNorm (ampliate Ψ d (pureState ψ₀)) ∈
          {r : ℝ | ∃ (m : ℕ) (_ : 1 ≤ m) (W : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ),
            traceNorm W = 1 ∧ r = traceNorm (ampliate Ψ m W)} :=
        ⟨d, hd, pureState ψ₀, by rw [traceNorm_pureState, hψ₀, one_pow], rfl⟩
      have hbdd' : BddAbove {r : ℝ | ∃ (m : ℕ) (_ : 1 ≤ m)
          (W : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ),
          traceNorm W = 1 ∧ r = traceNorm (ampliate Ψ m W)} := by
        refine ⟨traceNorm (ampliate Ψ d (pureState ψ₀)), ?_⟩
        rintro r ⟨m, hm, W, hW1, rfl⟩
        exact hmax m hm W hW1
      refine le_antisymm (csSup_le ⟨_, hmem'⟩ ?_) (le_csSup hbdd' hmem')
      rintro r ⟨m, hm, W, hW1, rfl⟩
      exact hmax m hm W hW1
    let Z' : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ := ((traceNorm Z)⁻¹ : ℂ) • Z
    have hZ'_tn : traceNorm Z' = 1 := by
      rw [traceNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg htn_pos.le,
        inv_mul_cancel₀ htn_pos.ne']
    have hle := hmax n hn Z' hZ'_tn
    rw [← hdn] at hle
    have hZ_eq : Z = (traceNorm Z : ℂ) • Z' := by
      simp [Z', smul_smul, mul_inv_cancel₀ (by exact_mod_cast htn_pos.ne' : (traceNorm Z : ℂ) ≠ 0)]
    conv_lhs => rw [hZ_eq, map_smul, traceNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg htn_pos.le]
    nlinarith

lemma diamondNorm_nonneg {d d' : ℕ} (hd : 1 ≤ d)
    {Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (hΨ : IsHermiticityPreserving Ψ) : 0 ≤ diamondNorm Ψ := by
  obtain ⟨ψ, _, hψ⟩ := exists_pureState_diamondNorm hd hΨ
  rw [← hψ]; exact traceNorm_nonneg _

lemma diamondNorm_pos_of_ne_zero {d d' : ℕ} (hd : 1 ≤ d)
    {Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (hΨ : IsHermiticityPreserving Ψ) (hne : Ψ ≠ 0) : 0 < diamondNorm Ψ := by
  have ⟨A, hA⟩ : ∃ A, Ψ A ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (LinearMap.ext hall)
  let Z : Matrix (Fin d × Fin 1) (Fin d × Fin 1) ℂ := Matrix.of fun p q => A p.1 q.1
  have hAmp_ne : ampliate Ψ 1 Z ≠ 0 := by
    intro h0
    apply hA
    ext i k
    have := congrFun (congrFun h0 (i, 0)) (k, 0)
    have hof : (Matrix.of fun a b => A a b) = A := rfl
    simpa [ampliate_apply, Z, hof] using this
  have hpos : 0 < traceNorm (ampliate Ψ 1 Z) :=
    lt_of_le_of_ne (traceNorm_nonneg _) (Ne.symm (mt traceNorm_eq_zero.mp hAmp_ne))
  have hle := traceNorm_ampliate_le_diamondNorm hd le_rfl hΨ Z
  by_contra hle0
  have h0 : diamondNorm Ψ = 0 := le_antisymm (not_lt.mp hle0) (diamondNorm_nonneg hd hΨ)
  rw [h0, zero_mul] at hle
  linarith

lemma diamondNorm_add_le {d d' : ℕ} (hd : 1 ≤ d)
    {Ψ₁ Ψ₂ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (h₁ : IsHermiticityPreserving Ψ₁) (h₂ : IsHermiticityPreserving Ψ₂) :
    diamondNorm (Ψ₁ + Ψ₂) ≤ diamondNorm Ψ₁ + diamondNorm Ψ₂ := by
  have h12 : IsHermiticityPreserving (Ψ₁ + Ψ₂) := fun Z => by
    simp [Matrix.conjTranspose_add, h₁ Z, h₂ Z]
  obtain ⟨ψ, hψ, hmax⟩ := exists_pureState_diamondNorm hd h12
  rw [← hmax]
  have hadd : ampliate (Ψ₁ + Ψ₂) d (pureState ψ) =
      ampliate Ψ₁ d (pureState ψ) + ampliate Ψ₂ d (pureState ψ) := by
    ext ⟨i, j⟩ ⟨k, l⟩; rfl
  rw [hadd]
  have hp1 : traceNorm (pureState ψ) = 1 := by rw [traceNorm_pureState, hψ, one_pow]
  have hb1 := traceNorm_ampliate_le_diamondNorm hd hd h₁ (pureState ψ)
  have hb2 := traceNorm_ampliate_le_diamondNorm hd hd h₂ (pureState ψ)
  rw [hp1, mul_one] at hb1 hb2
  exact (traceNorm_add_le _ _).trans (add_le_add hb1 hb2)

lemma diamondNorm_neg {d d' : ℕ} (hd : 1 ≤ d)
    {Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (hΨ : IsHermiticityPreserving Ψ) :
    diamondNorm (-Ψ) = diamondNorm Ψ := by
  have hneg : IsHermiticityPreserving (-Ψ) := fun Z => by simp [hΨ Z]
  rw [diamondNorm_eq_sSup_pureState hd hneg, diamondNorm_eq_sSup_pureState hd hΨ]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun ψ => and_congr_right fun _ => ?_
  have h1 : ampliate (-Ψ) d (pureState ψ) = -ampliate Ψ d (pureState ψ) := by
    ext ⟨i, j⟩ ⟨k, l⟩; rfl
  rw [h1, traceNorm_neg]

lemma diamondNorm_sub_le {d d' : ℕ} (hd : 1 ≤ d)
    {Ψ₁ Ψ₂ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ}
    (h₁ : IsHermiticityPreserving Ψ₁) (h₂ : IsHermiticityPreserving Ψ₂) :
    diamondNorm (Ψ₁ - Ψ₂) ≤ diamondNorm Ψ₁ + diamondNorm Ψ₂ := by
  rw [sub_eq_add_neg]
  have h2n : IsHermiticityPreserving (-Ψ₂) := fun Z => by simp [h₂ Z]
  calc diamondNorm (Ψ₁ + -Ψ₂) ≤ diamondNorm Ψ₁ + diamondNorm (-Ψ₂) :=
        diamondNorm_add_le hd h₁ h2n
    _ = diamondNorm Ψ₁ + diamondNorm Ψ₂ := by rw [diamondNorm_neg hd h₂]

/-- Every CPTP channel has diamond norm `1`. -/
theorem diamondNorm_eq_one_of_isCPTP {d d' : ℕ} (hd : 1 ≤ d)
    {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ} (hT : IsCPTP T) :
    diamondNorm T = 1 := by
  have hHP := isHermiticityPreserving_of_isCompletelyPositive hT.1
  obtain ⟨ψ, hψ, hmax⟩ := exists_pureState_diamondNorm hd hHP
  rw [← hmax]
  have hpsd : (ampliate T d (pureState ψ)).PosSemidef := hT.1 d (pureState ψ) (pureState_posSemidef ψ)
  rw [traceNorm_of_posSemidef hpsd, ← trace_partialTrace₁]
  have hpt : partialTrace₁ (ampliate T d (pureState ψ)) = partialTrace₁ (pureState ψ) := by
    ext j l
    exact hT.2 (Matrix.of fun a b => pureState ψ (a, j) (b, l))
  rw [hpt, trace_partialTrace₁, trace_pureState, hψ, one_pow, Complex.ofReal_one, Complex.one_re]

/-- Matrix transposition has exact diamond norm `‖Θ_d‖_◇ = d` (attained on `Ω_d`). -/
theorem diamondNorm_transposeMap {d : ℕ} (hd : 1 ≤ d) :
    diamondNorm (transposeMap d) = (d : ℝ) := by
  have hHP := transposeMap_isHermiticityPreserving d
  obtain ⟨ψ, hψ, hmax⟩ := exists_pureState_diamondNorm hd hHP
  refine le_antisymm ?_ ?_
  · rw [← hmax, ampliate_transposeMap]
    calc traceNorm (partialTranspose (pureState ψ))
        ≤ Real.sqrt (Fintype.card (Fin d × Fin d) : ℝ) * hsNorm (partialTranspose (pureState ψ)) :=
          traceNorm_le_sqrt_card_mul_hsNorm _
      _ = (d : ℝ) * hsNorm (pureState ψ) := by
          rw [hsNorm_partialTranspose, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq,
            Real.sqrt_sq (Nat.cast_nonneg d)]
      _ ≤ (d : ℝ) * traceNorm (pureState ψ) :=
          mul_le_mul_of_nonneg_left (hsNorm_le_traceNorm _) (Nat.cast_nonneg d)
      _ = (d : ℝ) := by rw [traceNorm_pureState, hψ, one_pow, mul_one]
  · have hle := traceNorm_ampliate_le_diamondNorm hd hd hHP (maxEntangled d)
    have htn_om : traceNorm (maxEntangled d) = 1 := by
      rw [maxEntangled, traceNorm_pureState, vecNorm_maxEntangledVec hd, one_pow]
    rw [htn_om, mul_one, ampliate_transposeMap] at hle
    have hpt_om : partialTranspose (maxEntangled d) = (((d : ℝ)⁻¹ : ℝ) : ℂ) • swapMat d := by
      have hsw := partialTranspose_swapMat hd
      have h1 := congrArg partialTranspose hsw
      rw [partialTranspose_involutive, partialTranspose_smul] at h1
      have hd_ne : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.cast_pos.mpr hd).ne'
      calc partialTranspose (maxEntangled d)
          = (((d : ℝ)⁻¹ : ℝ) : ℂ) • (((d : ℝ) : ℂ) • partialTranspose (maxEntangled d)) := by
              rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (Nat.cast_pos.mpr hd).ne',
                Complex.ofReal_one, one_smul]
        _ = (((d : ℝ)⁻¹ : ℝ) : ℂ) • swapMat d := by rw [← h1]
    have htn_sw : traceNorm (swapMat d) = (d : ℝ) ^ 2 := by
      have hunit : swapMat d = swapMat d * diagonal (fun _ => ((1 : ℝ) : ℂ)) * (1 : Matrix _ _ ℂ)ᴴ := by
        simp
      rw [traceNorm_of_svd (swapMat_mem_unitaryGroup d) (one_mem _) (fun _ => zero_le_one) hunit]
      simp [sq]
    rw [hpt_om, traceNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)), htn_sw] at hle
    have hval : (d : ℝ)⁻¹ * (d : ℝ) ^ 2 = (d : ℝ) := by
      rw [sq, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hd).ne', one_mul]
    linarith

end DiamondNormReduction

section ExactOperatorReductions

/-- Kraus channel constructor: given a finite family of Kraus operators `K_i` satisfying
`∑_i K_iᴴ * K_i = 1`, the map `Z ↦ ∑_i K_i Z K_iᴴ` is CPTP. -/
def krausChannel {ι : Type*} [Fintype ι] {d₁ d₂ : ℕ}
    (K : ι → Matrix (Fin d₂) (Fin d₁) ℂ) :
    Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ where
  toFun Z := ∑ i, K i * Z * (K i)ᴴ
  map_add' X Y := by
    simp_rw [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply]

lemma krausChannel_isCPTP {ι : Type*} [Fintype ι] {d₁ d₂ : ℕ}
    (K : ι → Matrix (Fin d₂) (Fin d₁) ℂ) (hsum : ∑ i, (K i)ᴴ * K i = 1) :
    IsCPTP (krausChannel K) := by
  refine ⟨fun n Z hZ => ?_, fun Z => ?_⟩
  · have hamp : ampliate (krausChannel K) n Z =
        ∑ i, (K i ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * Z *
          (K i ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ := by
      ext ⟨r, j⟩ ⟨s, l⟩
      simp only [ampliate_apply, krausChannel, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Matrix.of_apply,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.sum_ite_eq]
    rw [hamp]
    exact posSemidef_sum Finset.univ _ fun i _ => hZ.mul_mul_conjTranspose_same _
  · simp only [krausChannel, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum]
    calc ∑ i, (K i * Z * (K i)ᴴ).trace
        = ∑ i, ((K i)ᴴ * K i * Z).trace := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.trace_mul_cycle]
      _ = ((∑ i, (K i)ᴴ * K i) * Z).trace := by rw [Finset.sum_mul, Matrix.trace_sum]
      _ = Z.trace := by rw [hsum, Matrix.one_mul]

/-- Channel realization of any bipartite PSD state `P` with marginal `R = Tr_1 P` (including
singular `R`): there exists a CPTP channel `E_P` mapping the canonical purification
`|ψ_R⟩ = vecOfMat (sqrtMat Rᵀ)` to `P`. -/
theorem exists_cptp_realizing_state {d : ℕ} {P : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hP : P.PosSemidef) :
    ∃ E : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ,
      IsCPTP E ∧
      ampliate E d (pureState (vecOfMat (sqrtMat (partialTrace₁ P)ᵀ))) = P := by
  let R : Matrix (Fin d) (Fin d) ℂ := partialTrace₁ P
  have hR : R.PosSemidef := partialTrace₁_posSemidef hP
  have hRt : Rᵀ.PosSemidef := hR.transpose
  let ev := hP.isHermitian.eigenvectorBasis
  let lam := hP.isHermitian.eigenvalues
  have hlam_nn : ∀ idx, 0 ≤ lam idx := hP.eigenvalues_nonneg
  let A : Fin d × Fin d → Matrix (Fin d) (Fin d) ℂ :=
    fun idx => matOfVec (((Real.sqrt (lam idx) : ℝ) : ℂ) • (ev idx : Fin d × Fin d → ℂ))
  have hP_decomp : P = ∑ idx : Fin d × Fin d, pureState (vecOfMat (A idx)) := by
    conv_lhs => rw [hP.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    ext p q
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.sum_apply,
      pureState, ketBra, vecMulVec_apply, vecOfMat, A, matOfVec, Pi.smul_apply, smul_eq_mul,
      Pi.star_apply, star_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Function.comp_apply, lam, ev]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hconj : star ((Real.sqrt (lam idx) : ℝ) : ℂ) = ((Real.sqrt (lam idx) : ℝ) : ℂ) := by
      simp
    rw [hconj]
    have hsq : ((Real.sqrt (lam idx) : ℝ) : ℂ) * ((Real.sqrt (lam idx) : ℝ) : ℂ) =
        ((lam idx : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nn idx)]
    change (ev idx : Fin d × Fin d → ℂ) p * ((lam idx : ℝ) : ℂ) *
        star ((ev idx : Fin d × Fin d → ℂ) q) = _
    calc (ev idx : Fin d × Fin d → ℂ) p * (lam idx : ℂ) * star ((ev idx : Fin d × Fin d → ℂ) q)
        = ((Real.sqrt (lam idx) : ℝ) : ℂ) * ((Real.sqrt (lam idx) : ℝ) : ℂ) *
            ((ev idx : Fin d × Fin d → ℂ) p * star ((ev idx : Fin d × Fin d → ℂ) q)) := by
            rw [hsq]; ring
      _ = ((Real.sqrt (lam idx) : ℝ) : ℂ) * (ev idx : Fin d × Fin d → ℂ) p *
            (star ((ev idx : Fin d × Fin d → ℂ) q) * ((Real.sqrt (lam idx) : ℝ) : ℂ)) := by ring
  have hRt_sum : ∑ idx : Fin d × Fin d, (A idx)ᴴ * A idx = Rᵀ := by
    have h1 : R = ∑ idx : Fin d × Fin d, ((A idx)ᴴ * A idx)ᵀ := by
      change partialTrace₁ P = _
      rw [hP_decomp, partialTrace₁_sum]
      refine Finset.sum_congr rfl fun idx _ => partialTrace₁_pureState_vecOfMat (A idx)
    have h2 := congrArg Matrix.transpose h1
    rw [Matrix.transpose_sum] at h2
    simpa [Matrix.transpose_transpose] using h2.symm
  have hA_supp : ∀ idx : Fin d × Fin d, A idx * suppProj Rᵀ = A idx := by
    intro idx
    have hle : (A idx)ᴴ * A idx ≤ Rᵀ := by
      rw [Matrix.le_iff, ← hRt_sum]
      have hsub : (∑ x : Fin d × Fin d, (A x)ᴴ * A x) - (A idx)ᴴ * A idx =
          ∑ x ∈ Finset.univ.erase idx, (A x)ᴴ * A x := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]; abel
      rw [hsub]
      exact posSemidef_sum _ _ fun x _ => Matrix.posSemidef_conjTranspose_mul_self (A x)
    have h1Q_psd : (1 - suppProj Rᵀ).PosSemidef := Matrix.le_iff.mp (suppProj_le_one hRt)
    have hhs : hsNorm (A idx * (1 - suppProj Rᵀ)) ^ 2 = 0 := by
      rw [hsNorm_sq_eq_trace_re, Matrix.conjTranspose_mul, h1Q_psd.isHermitian.eq]
      have htr : ((1 - suppProj Rᵀ) * (A idx)ᴴ * (A idx * (1 - suppProj Rᵀ))).trace = 0 := by
        have htr1 : ((1 - suppProj Rᵀ) * (A idx)ᴴ * (A idx * (1 - suppProj Rᵀ))).trace =
            ((1 - suppProj Rᵀ) * (1 - suppProj Rᵀ) * ((A idx)ᴴ * A idx)).trace := by
          calc ((1 - suppProj Rᵀ) * (A idx)ᴴ * (A idx * (1 - suppProj Rᵀ))).trace
              = ((1 - suppProj Rᵀ) * ((A idx)ᴴ * A idx) * (1 - suppProj Rᵀ)).trace := by
                  simp only [Matrix.mul_assoc]
            _ = ((1 - suppProj Rᵀ) * (1 - suppProj Rᵀ) * ((A idx)ᴴ * A idx)).trace := by
                  rw [Matrix.trace_mul_cycle]
        have hproj : (1 - suppProj Rᵀ) * (1 - suppProj Rᵀ) = 1 - suppProj Rᵀ := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
            Matrix.mul_one, suppProj_mul_self hRt]; abel
        have h0 : (1 - suppProj Rᵀ) * ((A idx)ᴴ * A idx) = 0 := by
          rw [Matrix.sub_mul, Matrix.one_mul,
            suppProj_mul_eq_self_of_le hRt (Matrix.posSemidef_conjTranspose_mul_self (A idx)) hle,
            sub_self]
        rw [htr1, hproj, h0, Matrix.trace_zero]
      rw [htr, Complex.zero_re]
    have hA0 : A idx * (1 - suppProj Rᵀ) = 0 := hsNorm_eq_zero.mp (sq_eq_zero_iff.mp hhs)
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hA0
    exact hA0.symm
  -- Kraus operators: Option (Fin d × Fin d) where `some idx` is `A idx * pinvSqrt Rᵀ`
  -- and `none` is `1 - suppProj Rᵀ`.
  let K : Option (Fin d × Fin d) → Matrix (Fin d) (Fin d) ℂ
    | some idx => A idx * pinvSqrt Rᵀ
    | none => 1 - suppProj Rᵀ
  have hK_sum : ∑ o : Option (Fin d × Fin d), (K o)ᴴ * K o = 1 := by
    rw [Fintype.sum_option]
    have hnone : (K none)ᴴ * K none = 1 - suppProj Rᵀ := by
      simp only [K, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        (suppProj_posSemidef hRt).isHermitian.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, suppProj_mul_self hRt]
      abel
    have hsome : ∑ idx : Fin d × Fin d, (K (some idx))ᴴ * K (some idx) = suppProj Rᵀ := by
      have hp := (pinvSqrt_posSemidef hRt).isHermitian.eq
      calc ∑ idx : Fin d × Fin d, (A idx * pinvSqrt Rᵀ)ᴴ * (A idx * pinvSqrt Rᵀ)
          = ∑ idx : Fin d × Fin d, pinvSqrt Rᵀ * ((A idx)ᴴ * A idx) * pinvSqrt Rᵀ := by
              refine Finset.sum_congr rfl fun idx _ => ?_
              rw [Matrix.conjTranspose_mul, hp]; simp only [Matrix.mul_assoc]
        _ = pinvSqrt Rᵀ * (∑ idx : Fin d × Fin d, (A idx)ᴴ * A idx) * pinvSqrt Rᵀ := by
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = pinvSqrt Rᵀ * (sqrtMat Rᵀ * sqrtMat Rᵀ) * pinvSqrt Rᵀ := by
              rw [hRt_sum, sqrtMat_mul_self hRt]
        _ = (pinvSqrt Rᵀ * sqrtMat Rᵀ) * (sqrtMat Rᵀ * pinvSqrt Rᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = suppProj Rᵀ := by
              rw [pinvSqrt_mul_sqrtMat hRt, sqrtMat_mul_pinvSqrt hRt, suppProj_mul_self hRt]
    rw [hnone, hsome]; abel
  refine ⟨krausChannel K, krausChannel_isCPTP K hK_sum, ?_⟩
  let ψR : Fin d × Fin d → ℂ := vecOfMat (sqrtMat Rᵀ)
  have hamp : ampliate (krausChannel K) d (pureState ψR) =
      ∑ o : Option (Fin d × Fin d),
        pureState ((K o ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψR) := by
    have h1 : ampliate (krausChannel K) d (pureState ψR) =
        ∑ o : Option (Fin d × Fin d),
          (K o ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * pureState ψR *
            (K o ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ := by
      ext ⟨r, j⟩ ⟨s, l⟩
      simp only [ampliate_apply, krausChannel, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Matrix.of_apply,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.sum_ite_eq]
    rw [h1]
    refine Finset.sum_congr rfl fun o _ => pureState_mulVec_conj _ ψR
  rw [hamp, Fintype.sum_option]
  have hnone_vec : (K none ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψR = 0 := by
    rw [kronecker_mulVec_vecOfMat, Matrix.transpose_one, Matrix.mul_one]
    have h0 : (1 - suppProj Rᵀ) * sqrtMat Rᵀ = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul]
      have hsp : suppProj Rᵀ * sqrtMat Rᵀ = sqrtMat Rᵀ := by
        have h1 : suppProj Rᵀ * sqrtMat Rᵀ =
            cfc (fun x : ℝ => if 0 < x then 1 else 0) Rᵀ * cfc Real.sqrt Rᵀ := by
          rw [sqrtMat_eq_cfc hRt]; rfl
        rw [h1, cfc_mul_cfc hRt.isHermitian, sqrtMat_eq_cfc hRt]
        exact cfc_congr_eigenvalues hRt.isHermitian fun i => by
          split_ifs with hi
          · ring
          · have hnn := hRt.eigenvalues_nonneg i
            have : hRt.isHermitian.eigenvalues i = 0 := by linarith
            simp [this]
      rw [hsp, sub_self]
    have hv0 : vecOfMat (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := rfl
    simp [K, h0, hv0]
  have hsome_vec : ∀ idx : Fin d × Fin d,
      (K (some idx) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψR = vecOfMat (A idx) := by
    intro idx
    rw [kronecker_mulVec_vecOfMat, Matrix.transpose_one, Matrix.mul_one]
    simp only [K, Matrix.mul_assoc, pinvSqrt_mul_sqrtMat hRt, hA_supp idx]
  have hpure0 : pureState (0 : Fin d × Fin d → ℂ) = 0 := by ext p q; simp [pureState, ketBra]
  rw [hnone_vec, hpure0, zero_add]
  simp_rw [hsome_vec]
  exact hP_decomp.symm

/-- Helper: any matrix satisfies `‖X^Γ‖_1 ≤ d ‖X‖_1`. -/
lemma partialTranspose_ratio_le_one {d : ℕ}
    (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    traceNorm (partialTranspose X) ≤ (d : ℝ) * traceNorm X := by
  calc traceNorm (partialTranspose X)
      ≤ Real.sqrt (Fintype.card (Fin d × Fin d) : ℝ) * hsNorm (partialTranspose X) :=
        traceNorm_le_sqrt_card_mul_hsNorm _
    _ = (d : ℝ) * hsNorm X := by
        rw [hsNorm_partialTranspose, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq,
          Real.sqrt_sq (Nat.cast_nonneg d)]
    _ ≤ (d : ℝ) * traceNorm X :=
        mul_le_mul_of_nonneg_left (hsNorm_le_traceNorm X) (Nat.cast_nonneg d)

lemma beta_bddAbove {d : ℕ} (hd : 1 ≤ d) :
    BddAbove {r : ℝ | ∃ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      X.IsHermitian ∧ X ≠ 0 ∧ partialTrace₁ X = 0 ∧
        r = traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨X, _, hXne, _, rfl⟩
  have htn : 0 < traceNorm X :=
    lt_of_le_of_ne (traceNorm_nonneg X) (Ne.symm (mt traceNorm_eq_zero.mp hXne))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_one (mul_pos hd_pos htn)]
  exact partialTranspose_ratio_le_one X

lemma betaOne_bddAbove {d : ℕ} (hd : 1 ≤ d) :
    BddAbove {r : ℝ | ∃ (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (hX : X.IsHermitian),
      partialTrace₁ X = 0 ∧ posEigCount hX = 1 ∧
        r = traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨X, hX, _, hpos1, rfl⟩
  have hXne : X ≠ 0 := by
    intro h0
    have heig : hX.eigenvalues = 0 := hX.eigenvalues_eq_zero_iff.mpr h0
    have hcard0 : posEigCount hX = 0 := by
      simp [posEigCount, heig]
    omega
  have htn : 0 < traceNorm X :=
    lt_of_le_of_ne (traceNorm_nonneg X) (Ne.symm (mt traceNorm_eq_zero.mp hXne))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_one (mul_pos hd_pos htn)]
  exact partialTranspose_ratio_le_one X

lemma transpositionRatio_le_one {d : ℕ} (hd : 1 ≤ d)
    {Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hHP : IsHermiticityPreserving Φ) (hΦ : Φ ≠ 0) :
    transpositionRatio Φ ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdn_pos : 0 < diamondNorm Φ := diamondNorm_pos_of_ne_zero hd hHP hΦ
  rw [transpositionRatio, div_le_one (mul_pos hd_pos hdn_pos)]
  have hHP' := comp_isHermiticityPreserving (transposeMap_isHermiticityPreserving d) hHP
  obtain ⟨ψ, hψ, hmax⟩ := exists_pureState_diamondNorm hd hHP'
  rw [← hmax, ampliate_comp, LinearMap.comp_apply, ampliate_transposeMap]
  have hle1 := partialTranspose_ratio_le_one (ampliate Φ d (pureState ψ))
  have hle2 := traceNorm_ampliate_le_diamondNorm hd hd hHP (pureState ψ)
  rw [traceNorm_pureState, hψ, one_pow, mul_one] at hle2
  nlinarith

/-- Nonemptiness of the feasible set for `β_1(d)` (and hence `β(d)`) when `d ≥ 2`:
take `X = |0,0⟩⟨0,0| - |1,0⟩⟨1,0|`. -/
lemma exists_feasible_betaOne {d : ℕ} (hd : 2 ≤ d) :
    ∃ (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (hX : X.IsHermitian),
      X ≠ 0 ∧ partialTrace₁ X = 0 ∧ posEigCount hX = 1 ∧ X.rank = 2 := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let e0 : Fin d × Fin d → ℂ := fun p => if p = (i0, i0) then 1 else 0
  let e1 : Fin d × Fin d → ℂ := fun p => if p = (i1, i0) then 1 else 0
  let X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := pureState e0 - pureState e1
  have hX : X.IsHermitian := (pureState_posSemidef e0).isHermitian.sub (pureState_posSemidef e1).isHermitian
  have hXne : X ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 (i0, i0)) (i0, i0)
    simp [X, pureState, ketBra, vecMulVec_apply, e0, e1, h01] at this
  have htr1 : partialTrace₁ X = 0 := by
    ext j l
    simp only [partialTrace₁_apply, X, Matrix.sub_apply, pureState, ketBra, vecMulVec_apply,
      Pi.star_apply, e0, e1, Matrix.zero_apply]
    have h0 : ∑ i : Fin d, (if (i, j) = (i0, i0) then (1 : ℂ) else 0) *
        star (if (i, l) = (i0, i0) then (1 : ℂ) else 0) =
        if j = i0 ∧ l = i0 then 1 else 0 := by
      have hterm : ∀ i : Fin d,
          (if (i, j) = (i0, i0) then (1 : ℂ) else 0) *
            star (if (i, l) = (i0, i0) then (1 : ℂ) else 0) =
          if i = i0 then (if j = i0 ∧ l = i0 then 1 else 0) else 0 := by
        intro i; by_cases hi : i = i0
        · subst hi; by_cases hj : j = i0 <;> by_cases hl : l = i0 <;> simp [hj, hl]
        · simp [hi]
      simp_rw [hterm]; simp
    have h1 : ∑ i : Fin d, (if (i, j) = (i1, i0) then (1 : ℂ) else 0) *
        star (if (i, l) = (i1, i0) then (1 : ℂ) else 0) =
        if j = i0 ∧ l = i0 then 1 else 0 := by
      have hterm : ∀ i : Fin d,
          (if (i, j) = (i1, i0) then (1 : ℂ) else 0) *
            star (if (i, l) = (i1, i0) then (1 : ℂ) else 0) =
          if i = i1 then (if j = i0 ∧ l = i0 then 1 else 0) else 0 := by
        intro i; by_cases hi : i = i1
        · subst hi; by_cases hj : j = i0 <;> by_cases hl : l = i0 <;> simp [hj, hl]
        · simp [hi]
      simp_rw [hterm]; simp
    rw [Finset.sum_sub_distrib, h0, h1, sub_self]
  have hdiag : X = diagonal (fun p : Fin d × Fin d =>
      if p = (i0, i0) then (1 : ℂ) else if p = (i1, i0) then -1 else 0) := by
    ext p q
    by_cases hp0 : p = (i0, i0)
    · subst hp0
      by_cases hq0 : q = (i0, i0)
      · subst hq0; simp [X, pureState, ketBra, vecMulVec_apply, e0, e1, h01]
      · simp [X, pureState, ketBra, vecMulVec_apply, e0, e1, h01, hq0, Ne.symm hq0]
    · by_cases hp1 : p = (i1, i0)
      · subst hp1
        by_cases hq1 : q = (i1, i0)
        · subst hq1; simp [X, pureState, ketBra, vecMulVec_apply, e0, e1, Ne.symm h01]
        · simp [X, pureState, ketBra, vecMulVec_apply, e0, e1, hp0, hq1, Ne.symm hq1]
      · simp [X, pureState, ketBra, vecMulVec_apply, e0, e1, hp0, hp1, Matrix.diagonal_apply]
  have hpos1 : posEigCount hX = 1 := by
    have hle1 : posEigCount hX ≤ 1 := by
      refine posEigCount_le_one_of_negSemidef_on_orth hX e0 fun v hv => ?_
      have h0v : pureState e0 *ᵥ v = 0 := by
        ext p
        have : (pureState e0 *ᵥ v) p = e0 p * (star e0 ⬝ᵥ v) := by
          simp [pureState, ketBra, mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc]
        rw [this, hv, mul_zero]; rfl
      have h1nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (pureState_posSemidef e1)).2 v
      have h1re : 0 ≤ (star v ⬝ᵥ (pureState e1 *ᵥ v)).re := by
        have := Complex.le_def.mp h1nn
        simpa using this.1
      simp only [X, Matrix.sub_mulVec, h0v, zero_sub, dotProduct_neg, Complex.neg_re]
      linarith
    have hne0 : posEigCount hX ≠ 0 := by
      intro hc0
      have hall : ∀ idx, hX.eigenvalues idx ≤ 0 := fun idx => by
        by_contra hgt
        have hmem : idx ∈ Finset.univ.filter (fun i => 0 < hX.eigenvalues i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ idx, not_le.mp hgt⟩
        exact Finset.card_ne_zero_of_mem hmem hc0
      have htr0 : ∑ idx, hX.eigenvalues idx = 0 := by
        have h := congrArg Complex.re hX.trace_eq_sum_eigenvalues
        have htrX : X.trace = 0 := by rw [← trace_partialTrace₁, htr1, Matrix.trace_zero]
        rw [htrX, Complex.zero_re, Complex.re_sum] at h
        simpa using h.symm
      have heig0 : hX.eigenvalues = 0 := by
        ext idx
        have hle := hall idx
        by_contra hne
        have hlt : hX.eigenvalues idx < 0 := lt_of_le_of_ne hle hne
        have hsum_neg : ∑ j, hX.eigenvalues j < 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
          have hrest : ∑ j ∈ Finset.univ.erase idx, hX.eigenvalues j ≤ 0 :=
            Finset.sum_nonpos fun j _ => hall j
          linarith
        linarith
      exact hXne (hX.eigenvalues_eq_zero_iff.mp heig0)
    omega
  have hrank2 : X.rank = 2 := by
    rw [hdiag, Matrix.rank_diagonal]
    have hset : Fintype.card {p : Fin d × Fin d //
        (if p = (i0, i0) then (1 : ℂ) else if p = (i1, i0) then -1 else 0) ≠ 0} =
        (({(i0, i0), (i1, i0)} : Finset (Fin d × Fin d))).card := by
      rw [Fintype.card_subtype]
      congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hp0 : p = (i0, i0)
      · simp [hp0]
      · by_cases hp1 : p = (i1, i0)
        · simp [hp1, Ne.symm h01]
        · simp [hp0, hp1]
    rw [hset, Finset.card_pair]
    intro heq
    exact h01 (congrArg Prod.fst heq)
  exact ⟨X, hX, hXne, htr1, hpos1, hrank2⟩

/-- For every `d ≥ 2`, there exists a unitary matrix `U` whose conjugation channel is not the
identity. -/
lemma exists_nonId_unitary {d : ℕ} (hd : 2 ≤ d) :
    ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ, adUnitary U ≠ LinearMap.id := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let U : Matrix (Fin d) (Fin d) ℂ := diagonal (fun i => if i = i0 then (1 : ℂ) else -1)
  have hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext a b
    by_cases hab : a = b
    · subst hab; by_cases ha : a = i0 <;> simp [U, Matrix.mul_apply, Matrix.diagonal_apply, ha]
    · simp [U, Matrix.mul_apply, Matrix.diagonal_apply, hab]
  have hne_id : adUnitary U ≠ LinearMap.id := by
    intro heq
    let E01 : Matrix (Fin d) (Fin d) ℂ := Matrix.single i0 i1 (1 : ℂ)
    have h := congrFun (congrFun (congrArg (fun f => f E01) heq) i0) i1
    simp [adUnitary_apply, U, E01, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.single_apply,
      Ne.symm h01] at h
    norm_num at h
  exact ⟨U, hU, hne_id⟩

/-- **Proposition 2.1 (Part 1)**: For every `d ≥ 2`, `α_HPTA(d) = β(d)`. -/
theorem alphaHPTA_eq_beta {d : ℕ} (hd : 2 ≤ d) : alphaHPTA d = beta d := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  let S_HPTA : Set ℝ := {r : ℝ | ∃ Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ,
    IsHPTA Φ ∧ Φ ≠ 0 ∧ r = transpositionRatio Φ}
  let S_beta : Set ℝ := {r : ℝ | ∃ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
    X.IsHermitian ∧ X ≠ 0 ∧ partialTrace₁ X = 0 ∧
      r = traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X)}
  have hbdd_beta : BddAbove S_beta := beta_bddAbove hd1
  have hbdd_HPTA : BddAbove S_HPTA := by
    refine ⟨1, ?_⟩
    rintro r ⟨Φ, hΦ, hne, rfl⟩
    exact transpositionRatio_le_one hd1 hΦ.1 hne
  have hne_beta : S_beta.Nonempty := by
    obtain ⟨X, hX, hXne, htr1, _, _⟩ := exists_feasible_betaOne hd
    exact ⟨_, X, hX, hXne, htr1, rfl⟩
  -- Forward: every element of S_HPTA is ≤ beta d
  have hfwd : ∀ r ∈ S_HPTA, r ≤ beta d := by
    rintro r ⟨Φ, hΦ, hne, rfl⟩
    have hdn_pos : 0 < diamondNorm Φ := diamondNorm_pos_of_ne_zero hd1 hΦ.1 hne
    rw [transpositionRatio, div_le_iff₀ (mul_pos hd_pos hdn_pos)]
    have hHP' := comp_isHermiticityPreserving (transposeMap_isHermiticityPreserving d) hΦ.1
    obtain ⟨ψ, hψ, hmax⟩ := exists_pureState_diamondNorm hd1 hHP'
    rw [← hmax, ampliate_comp, LinearMap.comp_apply, ampliate_transposeMap]
    set X := ampliate Φ d (pureState ψ)
    have hX_h : X.IsHermitian := by
      change Xᴴ = X
      rw [ampliate_isHermiticityPreserving hΦ.1, (pureState_posSemidef ψ).isHermitian.eq]
    have hX_tr1 : partialTrace₁ X = 0 := partialTrace₁_ampliate_of_isTraceAnnihilating hΦ.2 _
    have hX_tn_le : traceNorm X ≤ diamondNorm Φ := by
      have h := traceNorm_ampliate_le_diamondNorm hd1 hd1 hΦ.1 (pureState ψ)
      rwa [traceNorm_pureState, hψ, one_pow, mul_one] at h
    have hbeta_nn : 0 ≤ beta d := by
      obtain ⟨r₀, X₀, hX₀, hX₀ne, htr₀, rfl⟩ := hne_beta
      have h0 : 0 ≤ traceNorm (partialTranspose X₀) / ((d : ℝ) * traceNorm X₀) :=
        div_nonneg (traceNorm_nonneg _) (mul_nonneg hd_pos.le (traceNorm_nonneg _))
      exact h0.trans (le_csSup hbdd_beta ⟨X₀, hX₀, hX₀ne, htr₀, rfl⟩)
    by_cases hX0 : X = 0
    · rw [hX0, partialTranspose_zero, traceNorm_zero]
      exact mul_nonneg hbeta_nn (mul_nonneg hd_pos.le hdn_pos.le)
    · have hX_tn_pos : 0 < traceNorm X :=
        lt_of_le_of_ne (traceNorm_nonneg X) (Ne.symm (mt traceNorm_eq_zero.mp hX0))
      have hle_beta : traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X) ≤ beta d :=
        le_csSup hbdd_beta ⟨X, hX_h, hX0, hX_tr1, rfl⟩
      have h1 : traceNorm (partialTranspose X) ≤ beta d * ((d : ℝ) * traceNorm X) :=
        (div_le_iff₀ (mul_pos hd_pos hX_tn_pos)).mp hle_beta
      calc traceNorm (partialTranspose X)
          ≤ beta d * ((d : ℝ) * traceNorm X) := h1
        _ ≤ beta d * ((d : ℝ) * diamondNorm Φ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX_tn_le hd_pos.le) hbeta_nn
  -- Reverse: every element of S_beta is ≤ alphaHPTA d
  have hrev : ∀ r ∈ S_beta, r ≤ alphaHPTA d := by
    rintro r ⟨X, hX, hXne, htr1, rfl⟩
    have htn_pos : 0 < traceNorm X :=
      lt_of_le_of_ne (traceNorm_nonneg X) (Ne.symm (mt traceNorm_eq_zero.mp hXne))
    let c : ℝ := 2 / traceNorm X
    have hc_pos : 0 < c := div_pos zero_lt_two htn_pos
    let Xs : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := (c : ℂ) • X
    have hXs_h : Xs.IsHermitian := by
      change ((c : ℂ) • X)ᴴ = (c : ℂ) • X
      rw [Matrix.conjTranspose_smul, hX.eq]; simp
    have hXs_tr1 : partialTrace₁ Xs = 0 := by rw [partialTrace₁_smul, htr1, smul_zero]
    have hXs_tn : traceNorm Xs = 2 := by
      rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
        div_mul_cancel₀ 2 htn_pos.ne']
    let P := posPartMat Xs
    let Q := negPartMat Xs
    have hP : P.PosSemidef := posPartMat_posSemidef hXs_h
    have hQ : Q.PosSemidef := negPartMat_posSemidef hXs_h
    have hsub : P - Q = Xs := posPartMat_sub_negPartMat hXs_h
    have hadd : P + Q = absMat Xs := posPartMat_add_negPartMat hXs_h
    have hmarg : partialTrace₁ P = partialTrace₁ Q := by
      have h1 : partialTrace₁ (P - Q) = 0 := hsub.symm ▸ hXs_tr1
      rw [partialTrace₁_sub, sub_eq_zero] at h1
      exact h1
    have hP_tr : P.trace = 1 := by
      have htr_eq : P.trace = Q.trace := by
        rw [← trace_partialTrace₁, hmarg, trace_partialTrace₁]
      have hsum_re : (P + Q).trace.re = 2 := by rw [hadd]; exact hXs_tn
      have hsum_im : (P + Q).trace.im = 0 := by
        have h := congrArg Complex.im (hP.add hQ).isHermitian.trace_eq_sum_eigenvalues
        simpa using h
      have hP_im : P.trace.im = 0 := by
        have h := congrArg Complex.im hP.isHermitian.trace_eq_sum_eigenvalues
        simpa using h
      have hP_re : P.trace.re = 1 := by
        rw [Matrix.trace_add, Complex.add_re, ← htr_eq] at hsum_re; linarith
      exact Complex.ext hP_re hP_im
    obtain ⟨EP, hEP_cptp, hEP_act⟩ := exists_cptp_realizing_state hP
    obtain ⟨EQ, hEQ_cptp, hEQ_act⟩ := exists_cptp_realizing_state hQ
    let ψR : Fin d × Fin d → ℂ := vecOfMat (sqrtMat (partialTrace₁ P)ᵀ)
    have hψR_norm : vecNorm ψR = 1 := by
      have hsq : vecNorm ψR ^ 2 = 1 := by
        rw [vecNorm_vecOfMat, hsNorm_sq_eq_trace_re,
          (sqrtMat_isHermitian (partialTrace₁_posSemidef hP).transpose).eq,
          sqrtMat_mul_self (partialTrace₁_posSemidef hP).transpose, Matrix.trace_transpose,
          trace_partialTrace₁, hP_tr, Complex.one_re]
      exact (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp (by simpa using hsq)
    let Φ := EP - EQ
    have hΦ_hpta : IsHPTA Φ := by
      refine ⟨fun Z => ?_, fun Z => ?_⟩
      · simp [Φ, Matrix.conjTranspose_sub,
          isHermiticityPreserving_of_isCompletelyPositive hEP_cptp.1 Z,
          isHermiticityPreserving_of_isCompletelyPositive hEQ_cptp.1 Z]
      · simp [Φ, hEP_cptp.2 Z, hEQ_cptp.2 Z]
    have hΦ_act : ampliate Φ d (pureState ψR) = Xs := by
      have h1 : ampliate Φ d (pureState ψR) =
          ampliate EP d (pureState ψR) - ampliate EQ d (pureState ψR) := by
        ext ⟨i, j⟩ ⟨k, l⟩; rfl
      rw [h1, hEP_act]
      have hψR_eq : ψR = vecOfMat (sqrtMat (partialTrace₁ Q)ᵀ) := by simp [ψR, hmarg]
      rw [hψR_eq, hEQ_act, hsub]
    have hdn_le2 : diamondNorm Φ ≤ 2 := by
      have h1 := diamondNorm_sub_le hd1 (isHermiticityPreserving_of_isCompletelyPositive hEP_cptp.1)
        (isHermiticityPreserving_of_isCompletelyPositive hEQ_cptp.1)
      rw [diamondNorm_eq_one_of_isCPTP hd1 hEP_cptp, diamondNorm_eq_one_of_isCPTP hd1 hEQ_cptp] at h1
      linarith
    have hdn_ge2 : 2 ≤ diamondNorm Φ := by
      have h := traceNorm_ampliate_le_diamondNorm hd1 hd1 hΦ_hpta.1 (pureState ψR)
      rw [hΦ_act, hXs_tn, traceNorm_pureState, hψR_norm, one_pow, mul_one] at h
      exact h
    have hdn_eq2 : diamondNorm Φ = 2 := le_antisymm hdn_le2 hdn_ge2
    have hΦ_ne : Φ ≠ 0 := by
      intro h0
      have h1 : ampliate Φ d (pureState ψR) = 0 := by ext ⟨i, j⟩ ⟨k, l⟩; simp [h0]
      rw [hΦ_act] at h1
      have h2 := congrArg traceNorm h1
      rw [hXs_tn, traceNorm_zero] at h2
      norm_num at h2
    have hnum_ge : traceNorm (partialTranspose Xs) ≤ diamondNorm ((transposeMap d).comp Φ) := by
      have hHP' := comp_isHermiticityPreserving (transposeMap_isHermiticityPreserving d) hΦ_hpta.1
      have h := traceNorm_ampliate_le_diamondNorm hd1 hd1 hHP' (pureState ψR)
      rw [ampliate_comp, LinearMap.comp_apply, ampliate_transposeMap, hΦ_act,
        traceNorm_pureState, hψR_norm, one_pow, mul_one] at h
      exact h
    have hratio_eq : traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X) =
        traceNorm (partialTranspose Xs) / ((d : ℝ) * 2) := by
      rw [partialTranspose_smul, traceNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le]
      simp only [c]
      field_simp [htn_pos.ne', hd_pos.ne']
    have hle_tr : traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X) ≤ transpositionRatio Φ := by
      rw [hratio_eq, transpositionRatio, hdn_eq2]
      exact div_le_div_of_nonneg_right hnum_ge (by positivity)
    exact hle_tr.trans (le_csSup hbdd_HPTA ⟨Φ, hΦ_hpta, hΦ_ne, rfl⟩)
  have hne_HPTA : S_HPTA.Nonempty := by
    obtain ⟨U, hU, hne_id⟩ := exists_nonId_unitary hd
    exact ⟨_, LinearMap.id - adUnitary U, id_sub_isHPTA_of_isCPTP (adUnitary_isCPTP hU),
      sub_ne_zero.mpr hne_id.symm, rfl⟩
  exact le_antisymm (csSup_le hne_HPTA hfwd) (csSup_le hne_beta hrev)

/-- **Proposition 2.1 (Part 2)**: For every `d ≥ 2`, `α_CPTP(d) = β_1(d)`. -/
theorem alphaCPTP_eq_betaOne {d : ℕ} (hd : 2 ≤ d) : alphaCPTP d = betaOne d := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  let S_CPTP : Set ℝ := {r : ℝ | ∃ T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ,
    IsCPTP T ∧ T ≠ LinearMap.id ∧ r = transpositionRatio (LinearMap.id - T)}
  let S_b1 : Set ℝ := {r : ℝ | ∃ (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (hX : X.IsHermitian),
    partialTrace₁ X = 0 ∧ posEigCount hX = 1 ∧
      r = traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X)}
  have hbdd_b1 : BddAbove S_b1 := betaOne_bddAbove hd1
  have hbdd_CPTP : BddAbove S_CPTP := by
    refine ⟨1, ?_⟩
    rintro r ⟨T, hT, hne, rfl⟩
    exact transpositionRatio_le_one hd1 (id_sub_isHPTA_of_isCPTP hT).1 (sub_ne_zero.mpr hne.symm)
  have hne_b1 : S_b1.Nonempty := by
    obtain ⟨X, hX, _, htr1, hpos1, _⟩ := exists_feasible_betaOne hd
    exact ⟨_, X, hX, htr1, hpos1, rfl⟩
  -- Forward: every element of S_CPTP is ≤ betaOne d
  have hfwd : ∀ r ∈ S_CPTP, r ≤ betaOne d := by
    rintro r ⟨T, hT, hne, rfl⟩
    let Φ := LinearMap.id - T
    have hΦ_hpta : IsHPTA Φ := id_sub_isHPTA_of_isCPTP hT
    have hΦ_ne : Φ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hdn_pos : 0 < diamondNorm Φ := diamondNorm_pos_of_ne_zero hd1 hΦ_hpta.1 hΦ_ne
    rw [transpositionRatio, div_le_iff₀ (mul_pos hd_pos hdn_pos)]
    have hHP' := comp_isHermiticityPreserving (transposeMap_isHermiticityPreserving d) hΦ_hpta.1
    obtain ⟨ψ, hψ, hmax⟩ := exists_pureState_diamondNorm hd1 hHP'
    rw [← hmax, ampliate_comp, LinearMap.comp_apply, ampliate_transposeMap]
    set X := ampliate Φ d (pureState ψ)
    have hX_h : X.IsHermitian := by
      change Xᴴ = X
      rw [ampliate_isHermiticityPreserving hΦ_hpta.1, (pureState_posSemidef ψ).isHermitian.eq]
    have hX_tr1 : partialTrace₁ X = 0 := partialTrace₁_ampliate_of_isTraceAnnihilating hΦ_hpta.2 _
    have hX_tn_le : traceNorm X ≤ diamondNorm Φ := by
      have h := traceNorm_ampliate_le_diamondNorm hd1 hd1 hΦ_hpta.1 (pureState ψ)
      rwa [traceNorm_pureState, hψ, one_pow, mul_one] at h
    have hb1_nn : 0 ≤ betaOne d := by
      obtain ⟨r₀, X₀, hX₀, htr₀, hpos₀, rfl⟩ := hne_b1
      have h0 : 0 ≤ traceNorm (partialTranspose X₀) / ((d : ℝ) * traceNorm X₀) :=
        div_nonneg (traceNorm_nonneg _) (mul_nonneg hd_pos.le (traceNorm_nonneg _))
      exact h0.trans (le_csSup hbdd_b1 ⟨X₀, hX₀, htr₀, hpos₀, rfl⟩)
    by_cases hX0 : X = 0
    · rw [hX0, partialTranspose_zero, traceNorm_zero]
      exact mul_nonneg hb1_nn (mul_nonneg hd_pos.le hdn_pos.le)
    · have hX_eq : X = pureState ψ - ampliate T d (pureState ψ) := by
        ext ⟨i, j⟩ ⟨k, l⟩; rfl
      have hpos_le : posEigCount hX_h ≤ 1 := by
        refine posEigCount_le_one_of_negSemidef_on_orth hX_h ψ fun v hv => ?_
        have hPv : pureState ψ *ᵥ v = 0 := by
          ext p
          have : (pureState ψ *ᵥ v) p = ψ p * (star ψ ⬝ᵥ v) := by
            simp [pureState, ketBra, mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc]
          rw [this, hv, mul_zero]; rfl
        have hTpsd := hT.1 d (pureState ψ) (pureState_posSemidef ψ)
        have hTnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hTpsd).2 v
        have hTre : 0 ≤ (star v ⬝ᵥ (ampliate T d (pureState ψ) *ᵥ v)).re := by
          have := Complex.le_def.mp hTnn
          simpa using this.1
        rw [hX_eq, Matrix.sub_mulVec, hPv, zero_sub, dotProduct_neg, Complex.neg_re]
        linarith
      have hpos_ne0 : posEigCount hX_h ≠ 0 := by
        intro hc0
        have hall : ∀ idx, hX_h.eigenvalues idx ≤ 0 := fun idx => by
          by_contra hgt
          have hmem : idx ∈ Finset.univ.filter (fun i => 0 < hX_h.eigenvalues i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ idx, not_le.mp hgt⟩
          exact Finset.card_ne_zero_of_mem hmem hc0
        have htr0 : ∑ idx, hX_h.eigenvalues idx = 0 := by
          have h := congrArg Complex.re hX_h.trace_eq_sum_eigenvalues
          have htrX : X.trace = 0 := by rw [← trace_partialTrace₁, hX_tr1, Matrix.trace_zero]
          rw [htrX, Complex.zero_re, Complex.re_sum] at h
          simpa using h.symm
        have heig0 : hX_h.eigenvalues = 0 := by
          ext idx
          have hle := hall idx
          by_contra hne'
          have hlt : hX_h.eigenvalues idx < 0 := lt_of_le_of_ne hle hne'
          have hsum_neg : ∑ j, hX_h.eigenvalues j < 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
            have hrest : ∑ j ∈ Finset.univ.erase idx, hX_h.eigenvalues j ≤ 0 :=
              Finset.sum_nonpos fun j _ => hall j
            linarith
          linarith
        exact hX0 (hX_h.eigenvalues_eq_zero_iff.mp heig0)
      have hpos1 : posEigCount hX_h = 1 := by omega
      have hX_tn_pos : 0 < traceNorm X :=
        lt_of_le_of_ne (traceNorm_nonneg X) (Ne.symm (mt traceNorm_eq_zero.mp hX0))
      have hle_b1 : traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X) ≤ betaOne d :=
        le_csSup hbdd_b1 ⟨X, hX_h, hX_tr1, hpos1, rfl⟩
      have h1 : traceNorm (partialTranspose X) ≤ betaOne d * ((d : ℝ) * traceNorm X) :=
        (div_le_iff₀ (mul_pos hd_pos hX_tn_pos)).mp hle_b1
      calc traceNorm (partialTranspose X)
          ≤ betaOne d * ((d : ℝ) * traceNorm X) := h1
        _ ≤ betaOne d * ((d : ℝ) * diamondNorm Φ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX_tn_le hd_pos.le) hb1_nn
  -- Reverse: every element of S_b1 is ≤ alphaCPTP d
  have hrev : ∀ r ∈ S_b1, r ≤ alphaCPTP d := by
    rintro r ⟨X, hX, htr1, hpos1, rfl⟩
    have hXne : X ≠ 0 := by
      intro h0
      have heig : hX.eigenvalues = 0 := hX.eigenvalues_eq_zero_iff.mpr h0
      have : posEigCount hX = 0 := by simp [posEigCount, heig]
      omega
    have htn_pos : 0 < traceNorm X :=
      lt_of_le_of_ne (traceNorm_nonneg X) (Ne.symm (mt traceNorm_eq_zero.mp hXne))
    let c : ℝ := 2 / traceNorm X
    have hc_pos : 0 < c := div_pos zero_lt_two htn_pos
    let Xs : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := (c : ℂ) • X
    have hXs_h : Xs.IsHermitian := by
      change ((c : ℂ) • X)ᴴ = (c : ℂ) • X
      rw [Matrix.conjTranspose_smul, hX.eq]; simp
    have hXs_tr1 : partialTrace₁ Xs = 0 := by rw [partialTrace₁_smul, htr1, smul_zero]
    have hXs_tn : traceNorm Xs = 2 := by
      rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
        div_mul_cancel₀ 2 htn_pos.ne']
    let P := posPartMat Xs
    let Q := negPartMat Xs
    have hP : P.PosSemidef := posPartMat_posSemidef hXs_h
    have hQ : Q.PosSemidef := negPartMat_posSemidef hXs_h
    have hsub : P - Q = Xs := posPartMat_sub_negPartMat hXs_h
    have hadd : P + Q = absMat Xs := posPartMat_add_negPartMat hXs_h
    have hmarg : partialTrace₁ P = partialTrace₁ Q := by
      have h1 : partialTrace₁ (P - Q) = 0 := hsub.symm ▸ hXs_tr1
      rw [partialTrace₁_sub, sub_eq_zero] at h1
      exact h1
    have hP_tr : P.trace = 1 := by
      have htr_eq : P.trace = Q.trace := by
        rw [← trace_partialTrace₁, hmarg, trace_partialTrace₁]
      have hsum_re : (P + Q).trace.re = 2 := by rw [hadd]; exact hXs_tn
      have hP_im : P.trace.im = 0 := by
        have h := congrArg Complex.im hP.isHermitian.trace_eq_sum_eigenvalues
        simpa using h
      have hP_re : P.trace.re = 1 := by
        rw [Matrix.trace_add, Complex.add_re, ← htr_eq] at hsum_re; linarith
      exact Complex.ext hP_re hP_im
    -- Because posEigCount hX = 1, P = posPartMat Xs has rank 1, so P = pureState a with ‖a‖ = 1!
    obtain ⟨idx₀, hidx₀_eq⟩ := Finset.card_eq_one.mp hpos1
    have hidx₀_pos : 0 < hX.eigenvalues idx₀ := by
      have : idx₀ ∈ Finset.univ.filter (fun i => 0 < hX.eigenvalues i) := by
        rw [hidx₀_eq]; exact Finset.mem_singleton_self idx₀
      exact (Finset.mem_filter.mp this).2
    have hP_pure : P = pureState (hX.eigenvectorBasis idx₀ : Fin d × Fin d → ℂ) := by
      have hP_eq_c : P = (c : ℂ) • posPartMat X := by
        have h1 : Xs = cfc (fun x => c * x) X := by
          rw [← cfc_smul_eq hX c, cfc_id_eq hX]
        -- Directly check on eigenbasis of X!
        have hspecP : (c : ℂ) • posPartMat X - (c : ℂ) • negPartMat X = Xs := by
          rw [← smul_sub, posPartMat_sub_negPartMat hX]
        have hspecA : (c : ℂ) • posPartMat X + (c : ℂ) • negPartMat X = absMat Xs := by
          have hpos_nn : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc_pos.le
          have hA : absMat Xs = (c : ℂ) • absMat X := by
            refine sqrtMat_unique ((absMat_posSemidef X).smul hpos_nn) ?_
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, absMat_mul_self,
              Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            simp
          rw [hA, ← smul_add, posPartMat_add_negPartMat hX]
        have h2P : (2 : ℂ) • P = (2 : ℂ) • ((c : ℂ) • posPartMat X) := by
          have h1 : P + P = Xs + absMat Xs := by
            calc P + P = (P - Q) + (P + Q) := by abel
              _ = Xs + absMat Xs := by rw [hsub, hadd]
          have h2 : (c : ℂ) • posPartMat X + (c : ℂ) • posPartMat X = Xs + absMat Xs := by
            calc (c : ℂ) • posPartMat X + (c : ℂ) • posPartMat X
                = ((c : ℂ) • posPartMat X - (c : ℂ) • negPartMat X) +
                    ((c : ℂ) • posPartMat X + (c : ℂ) • negPartMat X) := by abel
              _ = Xs + absMat Xs := by rw [hspecP, hspecA]
          rw [two_smul, two_smul, h1, h2]
        have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
        calc P = (2 : ℂ)⁻¹ • ((2 : ℂ) • P) := by rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul]
          _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • ((c : ℂ) • posPartMat X)) := by rw [h2P]
          _ = (c : ℂ) • posPartMat X := by rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul]
      have hposX : posPartMat X =
          (hX.eigenvalues idx₀ : ℂ) • pureState (hX.eigenvectorBasis idx₀ : Fin d × Fin d → ℂ) := by
        rw [posPartMat, cfc_hermitian_eq_conj_diagonal hX]
        ext p q
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.smul_apply, smul_eq_mul,
          pureState, ketBra, vecMulVec_apply, Pi.star_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hterm : ∀ j : Fin d × Fin d,
            (hX.eigenvectorBasis j : Fin d × Fin d → ℂ) p *
              ((max (hX.eigenvalues j) 0 : ℝ) : ℂ) *
              star ((hX.eigenvectorBasis j : Fin d × Fin d → ℂ) q) =
            if j = idx₀ then (hX.eigenvalues idx₀ : ℂ) *
              ((hX.eigenvectorBasis idx₀ : Fin d × Fin d → ℂ) p *
                star ((hX.eigenvectorBasis idx₀ : Fin d × Fin d → ℂ) q)) else 0 := by
          intro j
          by_cases hj : j = idx₀
          · subst hj; simp [max_eq_left hidx₀_pos.le]; ring
          · have hle0 : hX.eigenvalues j ≤ 0 := by
              by_contra hgt
              have hmem : j ∈ Finset.univ.filter (fun i => 0 < hX.eigenvalues i) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hgt⟩
              rw [hidx₀_eq, Finset.mem_singleton] at hmem
              exact hj hmem
            simp [hj, max_eq_right hle0]
        simp_rw [hterm]
        simp
      rw [hP_eq_c, hposX, smul_smul] at hP_tr ⊢
      have htr_ev : (pureState (hX.eigenvectorBasis idx₀ : Fin d × Fin d → ℂ)).trace = 1 := by
        rw [trace_pureState]
        have hvn : vecNorm (hX.eigenvectorBasis idx₀ : Fin d × Fin d → ℂ) = 1 :=
          hX.eigenvectorBasis.orthonormal.1 idx₀
        simp [hvn]
      rw [Matrix.trace_smul, htr_ev, smul_eq_mul, mul_one] at hP_tr
      rw [hP_tr, one_smul]
    -- Now let A := matOfVec a where a = eigenvectorBasis idx₀, so Aᴴ * A = Rᵀ!
    let a : Fin d × Fin d → ℂ := hX.eigenvectorBasis idx₀
    let A : Matrix (Fin d) (Fin d) ℂ := matOfVec a
    let R : Matrix (Fin d) (Fin d) ℂ := partialTrace₁ P
    have hRt : Rᵀ.PosSemidef := (partialTrace₁_posSemidef hP).transpose
    have hGram : (sqrtMat Rᵀ)ᴴ * sqrtMat Rᵀ = Aᴴ * A := by
      rw [(sqrtMat_isHermitian hRt).eq, sqrtMat_mul_self hRt]
      have h1 : R = (Aᴴ * A)ᵀ := by
        change partialTrace₁ P = _
        rw [hP_pure]
        exact partialTrace₁_pureState_vecOfMat A
      rw [h1, Matrix.transpose_transpose]
    obtain ⟨U, hU, hUA⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq hGram
    obtain ⟨EQ, hEQ_cptp, hEQ_act⟩ := exists_cptp_realizing_state hQ
    let T := (adUnitary Uᴴ).comp EQ
    have hT_cptp : IsCPTP T := by
      have hAd := adUnitary_isCPTP (unitary_conjTranspose_mem hU)
      refine ⟨fun n Z hZ => ?_, fun Z => ?_⟩
      · rw [ampliate_comp, LinearMap.comp_apply]
        exact hAd.1 n _ (hEQ_cptp.1 n Z hZ)
      · exact (hAd.2 (EQ Z)).trans (hEQ_cptp.2 Z)
    let ψR : Fin d × Fin d → ℂ := vecOfMat (sqrtMat Rᵀ)
    have hψR_norm : vecNorm ψR = 1 := by
      have hsq : vecNorm ψR ^ 2 = 1 := by
        rw [vecNorm_vecOfMat, hsNorm_sq_eq_trace_re, (sqrtMat_isHermitian hRt).eq,
          sqrtMat_mul_self hRt, Matrix.trace_transpose, trace_partialTrace₁, hP_tr, Complex.one_re]
      exact (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp (by simpa using hsq)
    have hUψR : (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψR = a := by
      rw [kronecker_mulVec_vecOfMat, Matrix.transpose_one, Matrix.mul_one, hUA]; rfl
    have hψR_eq : pureState ψR =
        (Uᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * P * (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      have hPa : P = pureState a := hP_pure
      rw [hPa, ← hUψR, ← pureState_mulVec_conj]
      have hKr1 : (Uᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
        rw [← Matrix.mul_kronecker_mul, unitary_conjTranspose_mul_self hU, Matrix.one_mul,
          Matrix.one_kronecker_one]
      have hKr2 : (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ * (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hKr1]
      calc pureState ψR = 1 * pureState ψR * 1 := by simp
        _ = (Uᴴ ⊗ₖ 1) * (U ⊗ₖ 1) * pureState ψR * ((U ⊗ₖ 1)ᴴ * (U ⊗ₖ 1)) := by
              rw [hKr1, hKr2]
        _ = (Uᴴ ⊗ₖ 1) * ((U ⊗ₖ 1) * pureState ψR * (U ⊗ₖ 1)ᴴ) * (U ⊗ₖ 1) := by
              simp only [Matrix.mul_assoc]
    have hT_act : ampliate T d (pureState ψR) =
        (Uᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Q * (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      rw [ampliate_comp, LinearMap.comp_apply]
      have hψR_Q : ψR = vecOfMat (sqrtMat (partialTrace₁ Q)ᵀ) := by simp [ψR, R, hmarg]
      rw [hψR_Q, hEQ_act, ampliate_adUnitary, Matrix.conjTranspose_conjTranspose]
    let Φ := LinearMap.id - T
    have hΦ_act : ampliate Φ d (pureState ψR) =
        (Uᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Xs * (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      have h1 : ampliate Φ d (pureState ψR) = pureState ψR - ampliate T d (pureState ψR) := by
        ext ⟨i, j⟩ ⟨k, l⟩; rfl
      rw [h1, hT_act, hψR_eq, ← hsub, Matrix.mul_sub, Matrix.sub_mul]
    have hΦ_hpta := id_sub_isHPTA_of_isCPTP hT_cptp
    have hUK : (Uᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        unitary_mul_conjTranspose_self hU, Matrix.one_mul, Matrix.one_kronecker_one]
    have hUK' : (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, unitary_conjTranspose_mul_self hU,
        Matrix.one_mul, Matrix.one_kronecker_one]
    have hΦ_tn : traceNorm (ampliate Φ d (pureState ψR)) = 2 := by
      rw [hΦ_act, traceNorm_mul_unitary _ hUK', traceNorm_unitary_mul hUK, hXs_tn]
    have hdn_le2 : diamondNorm Φ ≤ 2 := by
      have hid_hp : IsHermiticityPreserving
          (LinearMap.id : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :=
        fun _ => rfl
      have h1 := diamondNorm_sub_le hd1 hid_hp
        (isHermiticityPreserving_of_isCompletelyPositive hT_cptp.1)
      have hid_cptp : IsCPTP (LinearMap.id : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :=
        ⟨fun n Z hZ => by simpa [ampliate_id] using hZ, fun _ => rfl⟩
      rw [diamondNorm_eq_one_of_isCPTP hd1 hid_cptp, diamondNorm_eq_one_of_isCPTP hd1 hT_cptp] at h1
      linarith
    have hdn_ge2 : 2 ≤ diamondNorm Φ := by
      have h := traceNorm_ampliate_le_diamondNorm hd1 hd1 hΦ_hpta.1 (pureState ψR)
      rw [hΦ_tn, traceNorm_pureState, hψR_norm, one_pow, mul_one] at h
      exact h
    have hdn_eq2 : diamondNorm Φ = 2 := le_antisymm hdn_le2 hdn_ge2
    have hT_ne : T ≠ LinearMap.id := by
      intro heq
      have h0 : Φ = 0 := sub_eq_zero.mpr heq.symm
      have h1 : ampliate Φ d (pureState ψR) = 0 := by ext ⟨i, j⟩ ⟨k, l⟩; simp [h0]
      rw [h1, traceNorm_zero] at hΦ_tn
      norm_num at hΦ_tn
    have hnum_ge : traceNorm (partialTranspose Xs) ≤ diamondNorm ((transposeMap d).comp Φ) := by
      have hHP' := comp_isHermiticityPreserving (transposeMap_isHermiticityPreserving d) hΦ_hpta.1
      have h := traceNorm_ampliate_le_diamondNorm hd1 hd1 hHP' (pureState ψR)
      rw [ampliate_comp, LinearMap.comp_apply, ampliate_transposeMap, hΦ_act,
        traceNorm_pureState, hψR_norm, one_pow, mul_one] at h
      have hcov : traceNorm (partialTranspose ((Uᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Xs *
          (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)))) = traceNorm (partialTranspose Xs) := by
        simpa [Matrix.conjTranspose_conjTranspose] using
          traceNorm_partialTranspose_local_unitary_left (unitary_conjTranspose_mem hU) Xs
      rwa [hcov] at h
    have hratio_eq : traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X) =
        traceNorm (partialTranspose Xs) / ((d : ℝ) * 2) := by
      rw [partialTranspose_smul, traceNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le]
      simp only [c]
      field_simp [htn_pos.ne', hd_pos.ne']
    have hle_tr : traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X) ≤ transpositionRatio Φ := by
      rw [hratio_eq, transpositionRatio, hdn_eq2]
      exact div_le_div_of_nonneg_right hnum_ge (by positivity)
    exact hle_tr.trans (le_csSup hbdd_CPTP ⟨T, hT_cptp, hT_ne, rfl⟩)
  have hne_CPTP : S_CPTP.Nonempty := by
    obtain ⟨U, hU, hne_id⟩ := exists_nonId_unitary hd
    exact ⟨_, adUnitary U, adUnitary_isCPTP hU, hne_id, rfl⟩
  exact le_antisymm (csSup_le hne_CPTP hfwd) (csSup_le hne_b1 hrev)

/-- Hierarchy `α_unitary(d) ≤ α_CPTP(d) ≤ α_HPTA(d)` for every `d ≥ 2`. -/
lemma alphaUnitary_le_alphaCPTP {d : ℕ} (hd : 2 ≤ d) : alphaUnitary d ≤ alphaCPTP d := by
  have hd1 : 1 ≤ d := by omega
  have hbdd : BddAbove {r : ℝ | ∃ T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ,
      IsCPTP T ∧ T ≠ LinearMap.id ∧ r = transpositionRatio (LinearMap.id - T)} := by
    refine ⟨1, ?_⟩
    rintro r ⟨T, hT, hne, rfl⟩
    exact transpositionRatio_le_one hd1 (id_sub_isHPTA_of_isCPTP hT).1 (sub_ne_zero.mpr hne.symm)
  have hne : {r : ℝ | ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      adUnitary U ≠ LinearMap.id ∧ r = transpositionRatio (LinearMap.id - adUnitary U)}.Nonempty := by
    obtain ⟨U, hU, hne_id⟩ := exists_nonId_unitary hd
    exact ⟨_, U, hU, hne_id, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨U, hU, hne_id, rfl⟩
  exact le_csSup hbdd ⟨adUnitary U, adUnitary_isCPTP hU, hne_id, rfl⟩

lemma alphaCPTP_le_alphaHPTA {d : ℕ} (hd : 2 ≤ d) : alphaCPTP d ≤ alphaHPTA d := by
  have hd1 : 1 ≤ d := by omega
  have hbdd : BddAbove {r : ℝ | ∃ Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ,
      IsHPTA Φ ∧ Φ ≠ 0 ∧ r = transpositionRatio Φ} := by
    refine ⟨1, ?_⟩
    rintro r ⟨Φ, hΦ, hne, rfl⟩
    exact transpositionRatio_le_one hd1 hΦ.1 hne
  have hne : {r : ℝ | ∃ T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ,
      IsCPTP T ∧ T ≠ LinearMap.id ∧ r = transpositionRatio (LinearMap.id - T)}.Nonempty := by
    obtain ⟨U, hU, hne_id⟩ := exists_nonId_unitary hd
    exact ⟨_, adUnitary U, adUnitary_isCPTP hU, hne_id, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨T, hT, hne_id, rfl⟩
  exact le_csSup hbdd ⟨LinearMap.id - T, id_sub_isHPTA_of_isCPTP hT, sub_ne_zero.mpr hne_id.symm, rfl⟩

end ExactOperatorReductions

section QubitIdentity

/-- Symplectic 2x2 unitary `J_2 = [[0, 1], [-1, 0]]`. -/
def J2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

lemma J2_mem_unitaryGroup : J2 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-- Direct 2x2 identity: `Zᵀ = (Tr Z) I - J_2 Z J_2ᴴ` for every `Z ∈ M_2(ℂ)`. -/
lemma qubit_transpose_identity (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    Zᵀ = Z.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J2 * Z * J2ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, J2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      ↓reduceIte, star_zero, star_one, star_neg] <;> ring

/-- Blockwise qubit partial transpose identity:
`X^Γ = I ⊗ Tr_1 X - (J_2 ⊗ I) X (J_2ᴴ ⊗ I)`. -/
lemma qubit_partialTranspose_identity {n : ℕ} (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    partialTranspose X =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ partialTrace₁ X) -
      (J2 ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * X * (J2ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  let Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => X (a, j) (b, l)
  have h := congrFun (congrFun (qubit_transpose_identity Z) i) k
  have htr : Z.trace = partialTrace₁ X j l := by
    simp [Z, Matrix.trace, Matrix.diag, partialTrace₁_apply]
  have hmul : (J2 * Z * J2ᴴ) i k =
      ((J2 ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * X * (J2ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))
        (i, j) (k, l) := by
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Z, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq]
  simp only [partialTranspose_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Z, Matrix.of_apply,
    htr, hmul] at h ⊢
  simpa [mul_comm] using h

/-- **Proposition 2.1 (Qubit identity)**: For `d = 2` and any `X` with `Tr_1 X = 0`,
`‖X^Γ‖_1 = ‖X‖_1`. -/
theorem qubit_traceNorm_partialTranspose_eq {n : ℕ}
    {X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ} (htr1 : partialTrace₁ X = 0) :
    traceNorm (partialTranspose X) = traceNorm X := by
  rw [qubit_partialTranspose_identity, htr1, Matrix.kronecker_zero, zero_sub, traceNorm_neg]
  have hJ1 : (J2 ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ∈ Matrix.unitaryGroup (Fin 2 × Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      unitary_conjTranspose_mul_self J2_mem_unitaryGroup, Matrix.one_mul, Matrix.one_kronecker_one]
  have hJ2 : (J2ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ∈ Matrix.unitaryGroup (Fin 2 × Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      unitary_conjTranspose_mul_self (unitary_conjTranspose_mem J2_mem_unitaryGroup),
      Matrix.one_mul, Matrix.one_kronecker_one]
  rw [traceNorm_mul_unitary _ hJ2, traceNorm_unitary_mul hJ1]

/-- Every nonzero qubit HPTA map has transposition ratio identically equal to `1/2`. -/
theorem qubit_transpositionRatio_eq_half
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : IsHPTA Φ) (hne : Φ ≠ 0) :
    transpositionRatio Φ = 1 / 2 := by
  have hdn_pos : 0 < diamondNorm Φ := diamondNorm_pos_of_ne_zero (by norm_num) hΦ.1 hne
  have hHP' := comp_isHermiticityPreserving (transposeMap_isHermiticityPreserving 2) hΦ.1
  have hnum : diamondNorm ((transposeMap 2).comp Φ) = diamondNorm Φ := by
    rw [diamondNorm_eq_sSup_pureState (by norm_num) hHP',
      diamondNorm_eq_sSup_pureState (by norm_num) hΦ.1]
    congr 1; ext r
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun ψ => and_congr_right fun _ => ?_
    rw [ampliate_comp, LinearMap.comp_apply, ampliate_transposeMap,
      qubit_traceNorm_partialTranspose_eq (partialTrace₁_ampliate_of_isTraceAnnihilating hΦ.2 _)]
  rw [transpositionRatio, hnum]
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2]
  field_simp [hdn_pos.ne']

/-- Every non-identity qubit unitary channel attains `a(id - Ad_U) = 1/2`. -/
theorem qubit_unitary_transpositionRatio_eq_half {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hne : adUnitary U ≠ LinearMap.id) :
    transpositionRatio (LinearMap.id - adUnitary U) = 1 / 2 :=
  qubit_transpositionRatio_eq_half (id_sub_isHPTA_of_isCPTP (adUnitary_isCPTP hU))
    (sub_ne_zero.mpr hne.symm)

/-- **Proposition 2.1 (Qubit values)**: For `d = 2`, all constants in the main chain equal `1/2`. -/
theorem qubit_constants_eq_half :
    kVal 2 = 1 / 2 ∧
    alphaUnitary 2 = 1 / 2 ∧
    alphaCPTP 2 = 1 / 2 ∧
    betaOne 2 = 1 / 2 ∧
    alphaHPTA 2 = 1 / 2 ∧
    beta 2 = 1 / 2 := by
  have hk2 : kVal 2 = 1 / 2 := by
    rw [kVal, tVal, cot]
    have harg : Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 := by push_cast; ring
    rw [harg, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity)]
    norm_num
  have hU_ex : ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, adUnitary U ≠ LinearMap.id :=
    exists_nonId_unitary le_rfl
  have h_alphaU : alphaUnitary 2 = 1 / 2 := by
    obtain ⟨U₀, hU₀, hne₀⟩ := hU_ex
    have hset : {r : ℝ | ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ,
        adUnitary U ≠ LinearMap.id ∧ r = transpositionRatio (LinearMap.id - adUnitary U)} =
        {1 / 2} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨U, hU, hne, rfl⟩; exact qubit_unitary_transpositionRatio_eq_half hU hne
      · rintro rfl; exact ⟨U₀, hU₀, hne₀, (qubit_unitary_transpositionRatio_eq_half hU₀ hne₀).symm⟩
    rw [alphaUnitary, hset, csSup_singleton]
  have h_alphaHPTA : alphaHPTA 2 = 1 / 2 := by
    obtain ⟨U₀, hU₀, hne₀⟩ := hU_ex
    have hset : {r : ℝ | ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
        IsHPTA Φ ∧ Φ ≠ 0 ∧ r = transpositionRatio Φ} = {1 / 2} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨Φ, hΦ, hne, rfl⟩; exact qubit_transpositionRatio_eq_half hΦ hne
      · rintro rfl
        exact ⟨LinearMap.id - adUnitary U₀, id_sub_isHPTA_of_isCPTP (adUnitary_isCPTP hU₀),
          sub_ne_zero.mpr hne₀.symm, (qubit_unitary_transpositionRatio_eq_half hU₀ hne₀).symm⟩
    rw [alphaHPTA, hset, csSup_singleton]
  have h_alphaCPTP : alphaCPTP 2 = 1 / 2 := by
    have h1 := alphaUnitary_le_alphaCPTP (d := 2) le_rfl
    have h2 := alphaCPTP_le_alphaHPTA (d := 2) le_rfl
    linarith
  have h_beta1 : betaOne 2 = 1 / 2 := by rw [← alphaCPTP_eq_betaOne le_rfl, h_alphaCPTP]
  have h_beta : beta 2 = 1 / 2 := by rw [← alphaHPTA_eq_beta le_rfl, h_alphaHPTA]
  exact ⟨hk2, h_alphaU, h_alphaCPTP, h_beta1, h_alphaHPTA, h_beta⟩

end QubitIdentity

end TranspositionAlpha
