module

public import TranspositionAlpha.Unitary

/-!
# Individual Unitary Diamond Norms and Maximizer Classification (Proposition 3.2)

This file formalizes Proposition 3.2 (`prop:unitary-class`) of the paper:
* Exact individual unitary transposition diamond norm
  `‖Θ_d ∘ (id - Ad_U)‖_◇ = 2 λ_max(Σ_sin)`.
* Exact individual unitary channel diamond norm
  `‖id - Ad_U‖_◇ = 2 √(1 - ν^2)` where `ν = dist(0, conv(σ(U)))`.
* Complete equality classification in (3.1) for `d ≥ 3` (maximally entangled inputs and
  rotated regular `d`-gon unitaries).
* Complete classification of rank-two extremizers of `β(d)` for `d ≥ 3`.
* Complete rotated regular `d`-gon classification of unitary maximizers `a(id - Ad_U) = k_d`
  for `d ≥ 3`.
-/

@[expose] public section

open scoped Matrix MatrixOrder Kronecker ComplexOrder BigOperators
open Matrix

namespace TranspositionAlpha

section IndividualUnitaryNorms

/-- The real symmetric nonnegative matrix `(Σ_sin)_{ij} = |sin(θ_j - θ_i)|`. -/
noncomputable def sigmaSin {d : ℕ} (θ : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ((|Real.sin (θ j - θ i)| : ℝ) : ℂ)

@[simp]
lemma sigmaSin_apply {d : ℕ} (θ : Fin d → ℝ) (i j : Fin d) :
    sigmaSin θ i j = ((|Real.sin (θ j - θ i)| : ℝ) : ℂ) := rfl

lemma sigmaSin_isHermitian {d : ℕ} (θ : Fin d → ℝ) : (sigmaSin θ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, sigmaSin_apply, Complex.star_def, Complex.conj_ofReal]
  congr 1
  rw [← neg_sub (θ j) (θ i), Real.sin_neg, abs_neg]

/-- Maximum eigenvalue `λ_max(A)` of a Hermitian matrix on a nonempty finite index type. -/
noncomputable def lambdaMaxHerm {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues

lemma eigenvalues_le_lambdaMaxHerm {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) :
    hA.eigenvalues i ≤ lambdaMaxHerm hA :=
  Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)

lemma rayleigh_le_lambdaMaxHerm {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (v : n → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).re ≤ lambdaMaxHerm hA * vecNorm v ^ 2 := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup n ℂ := hA.eigenvectorUnitary.2
  let w : n → ℂ := Uᴴ *ᵥ v
  have hnorm : ∑ r : n, ‖w r‖ ^ 2 = vecNorm v ^ 2 := by
    rw [← vecNorm_sq, ← star_dotProduct_self_re, ← star_dotProduct_self_re]
    have h1 : star (Uᴴ *ᵥ v) ⬝ᵥ (Uᴴ *ᵥ v) = star v ⬝ᵥ v := by
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, Matrix.conjTranspose_conjTranspose,
        unitary_mul_conjTranspose_self hU, Matrix.vecMul_one]
    rw [h1]
  have hspec : A = U * diagonal (fun r => (hA.eigenvalues r : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.spectral_theorem
  have hquad : (star v ⬝ᵥ (A *ᵥ v)).re = ∑ r : n, hA.eigenvalues r * ‖w r‖ ^ 2 := by
    conv_lhs => rw [hspec]
    have h1 : star v ⬝ᵥ ((U * diagonal (fun r => (hA.eigenvalues r : ℂ)) * Uᴴ) *ᵥ v) =
        star w ⬝ᵥ (diagonal (fun r => (hA.eigenvalues r : ℂ)) *ᵥ w) := by
      simp only [w, star_mulVec, Matrix.conjTranspose_conjTranspose, dotProduct_mulVec,
        vecMul_vecMul, Matrix.mul_assoc]
    rw [h1]
    have h2 : star w ⬝ᵥ (diagonal (fun r => (hA.eigenvalues r : ℂ)) *ᵥ w) =
        ∑ r : n, ((hA.eigenvalues r * ‖w r‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hnm : star (w r) * w r = (‖w r‖ : ℂ) ^ 2 := by
        rw [Complex.star_def, Complex.conj_mul']
      push_cast; linear_combination (hA.eigenvalues r : ℂ) * hnm
    rw [h2, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hquad, ← hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_right (eigenvalues_le_lambdaMaxHerm hA r) (sq_nonneg _)

/-- Every `Σ_sin` attains its top eigenvalue `λ_max(Σ_sin)` on a nonnegative real unit vector `x`. -/
lemma exists_nonneg_unit_rayleigh_sigmaSin {d : ℕ} (hd : 1 ≤ d) (θ : Fin d → ℝ) :
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    ∃ x : Fin d → ℝ, (∀ j, 0 ≤ x j) ∧ (∑ j : Fin d, x j ^ 2 = 1) ∧
      ∑ i : Fin d, ∑ j : Fin d, x i * x j * |Real.sin (θ j - θ i)| =
        lambdaMaxHerm (sigmaSin_isHermitian θ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (sigmaSin_isHermitian θ).eigenvalues
  let u : Fin d → ℂ := ((sigmaSin_isHermitian θ).eigenvectorBasis r₀).ofLp
  have hu_norm : vecNorm u = 1 := (sigmaSin_isHermitian θ).eigenvectorBasis.orthonormal.1 r₀
  have hu_eig : sigmaSin θ *ᵥ u = ((sigmaSin_isHermitian θ).eigenvalues r₀ : ℂ) • u :=
    (sigmaSin_isHermitian θ).mulVec_eigenvectorBasis r₀
  let x : Fin d → ℝ := fun j => ‖u j‖
  have hx_nn : ∀ j, 0 ≤ x j := fun j => norm_nonneg _
  have hx_sq : ∑ j : Fin d, x j ^ 2 = 1 := by
    have h := vecNorm_sq u
    rw [hu_norm, one_pow] at h
    exact h.symm
  let xc : Fin d → ℂ := fun j => (x j : ℂ)
  have hxc_norm : vecNorm xc = 1 := by
    have hsq : vecNorm xc ^ 2 = 1 := by
      rw [vecNorm_sq]
      simp only [xc, Complex.norm_real, Real.norm_of_nonneg (hx_nn _)]
      exact hx_sq
    exact (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hxc_quad : (star xc ⬝ᵥ (sigmaSin θ *ᵥ xc)).re =
      ∑ i : Fin d, ∑ j : Fin d, x i * x j * |Real.sin (θ j - θ i)| := by
    have h1 : star xc ⬝ᵥ (sigmaSin θ *ᵥ xc) =
        ∑ i : Fin d, ∑ j : Fin d, ((x i * x j * |Real.sin (θ j - θ i)| : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec, Pi.star_apply, xc, sigmaSin_apply, Complex.star_def,
        Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [Complex.re_sum]; simp
  have hle : ∑ i : Fin d, ∑ j : Fin d, x i * x j * |Real.sin (θ j - θ i)| ≤
      lambdaMaxHerm (sigmaSin_isHermitian θ) := by
    rw [← hxc_quad]
    have h := rayleigh_le_lambdaMaxHerm (sigmaSin_isHermitian θ) xc
    rwa [hxc_norm, one_pow, mul_one] at h
  have hge : lambdaMaxHerm (sigmaSin_isHermitian θ) ≤
      ∑ i : Fin d, ∑ j : Fin d, x i * x j * |Real.sin (θ j - θ i)| := by
    have hu_ray : (star u ⬝ᵥ (sigmaSin θ *ᵥ u)).re = lambdaMaxHerm (sigmaSin_isHermitian θ) := by
      rw [hu_eig, dotProduct_smul, smul_eq_mul, mul_comm, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, star_dotProduct_self_re, hu_norm, one_pow,
        one_mul, lambdaMaxHerm, ← hr₀]
    rw [← hu_ray]
    have h1 : (star u ⬝ᵥ (sigmaSin θ *ᵥ u)).re =
        ∑ i : Fin d, ∑ j : Fin d, (star (u i) * u j).re * |Real.sin (θ j - θ i)| := by
      have h2 : star u ⬝ᵥ (sigmaSin θ *ᵥ u) =
          ∑ i : Fin d, ∑ j : Fin d, (star (u i) * u j) * ((|Real.sin (θ j - θ i)| : ℝ) : ℂ) := by
        simp only [dotProduct, mulVec, Pi.star_apply, sigmaSin_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h2, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => by
        simp [Complex.mul_re]
    rw [h1]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc (star (u i) * u j).re ≤ ‖star (u i) * u j‖ := Complex.re_le_norm _
      _ = x i * x j := by simp [x]
  exact ⟨x, hx_nn, hx_sq, le_antisymm hle hge⟩

/-- Local unitary covariance of `diamondNorm (LinearMap.id - adUnitary U)` and
`diamondNorm ((transposeMap d).comp (LinearMap.id - adUnitary U))`. -/
lemma diamondNorm_id_sub_adUnitary_conj {d : ℕ} (hd : 1 ≤ d)
    {V U : Matrix (Fin d) (Fin d) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    diamondNorm (LinearMap.id - adUnitary (V * U * Vᴴ)) =
      diamondNorm (LinearMap.id - adUnitary U) := by
  have hVU : V * U * Vᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc V * (Uᴴ * Vᴴ) * (V * U * Vᴴ) = V * Uᴴ * (Vᴴ * V) * U * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (Uᴴ * U) * Vᴴ := by
            rw [unitary_conjTranspose_mul_self hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [unitary_conjTranspose_mul_self hU, Matrix.mul_one,
              unitary_mul_conjTranspose_self hV]
  have h1 := (id_sub_isHPTA_of_isCPTP (adUnitary_isCPTP hVU)).1
  have h2 := (id_sub_isHPTA_of_isCPTP (adUnitary_isCPTP hU)).1
  have hVK : (V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, unitary_conjTranspose_mul_self hV,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hVKh : (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      unitary_mul_conjTranspose_self hV, Matrix.one_mul, Matrix.one_kronecker_one]
  have hmap : ∀ ψ : Fin d × Fin d → ℂ,
      traceNorm (ampliate (LinearMap.id - adUnitary (V * U * Vᴴ)) d (pureState ψ)) =
      traceNorm (ampliate (LinearMap.id - adUnitary U) d
        (pureState ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ))) := by
    intro ψ
    have hact1 : ampliate (LinearMap.id - adUnitary (V * U * Vᴴ)) d (pureState ψ) =
        pureState ψ - pureState (((V * U * Vᴴ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ) := by
      have ha : ampliate (LinearMap.id - adUnitary (V * U * Vᴴ)) d (pureState ψ) =
          pureState ψ - ampliate (adUnitary (V * U * Vᴴ)) d (pureState ψ) := by
        ext ⟨i, j⟩ ⟨k, l⟩; rfl
      rw [ha, ampliate_adUnitary,
        show ((V * U * Vᴴ)ᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
          ((V * U * Vᴴ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one],
        pureState_mulVec_conj]
    have hact2 : ampliate (LinearMap.id - adUnitary U) d
        (pureState ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ)) =
        (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
          (pureState ψ - pureState (((V * U * Vᴴ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ)) *
          (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ := by
      have ha : ampliate (LinearMap.id - adUnitary U) d
          (pureState ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ)) =
          pureState ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ) -
          pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ
            ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ)) := by
        have hb : ampliate (LinearMap.id - adUnitary U) d
            (pureState ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ)) =
            pureState ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ) -
            ampliate (adUnitary U) d (pureState ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ)) := by
          ext ⟨i, j⟩ ⟨k, l⟩; rfl
        rw [hb, ampliate_adUnitary,
          show (Uᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ by
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one],
          pureState_mulVec_conj]
      rw [ha]
      have hvec : (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ
          ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ) =
          (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ
            (((V * U * Vᴴ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        congr 2
        calc U * Vᴴ = (Vᴴ * V) * U * Vᴴ := by rw [unitary_conjTranspose_mul_self hV, Matrix.one_mul]
          _ = Vᴴ * (V * U * Vᴴ) := by simp only [Matrix.mul_assoc]
      rw [hvec, ← pureState_mulVec_conj, ← pureState_mulVec_conj, Matrix.mul_sub, Matrix.sub_mul]
    rw [hact1, hact2, traceNorm_mul_unitary _ (unitary_conjTranspose_mem hVKh),
      traceNorm_unitary_mul hVKh]
  rw [diamondNorm_eq_sSup_pureState hd h1, diamondNorm_eq_sSup_pureState hd h2]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨(Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ, ?_, hmap ψ⟩
    rw [vecNorm_unitary_mulVec hVKh, hψ]
  · rintro ⟨ψ', hψ', rfl⟩
    refine ⟨(V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ', ?_, ?_⟩
    · rw [vecNorm_unitary_mulVec hVK, hψ']
    · rw [hmap, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
        unitary_conjTranspose_mul_self hV, Matrix.one_mul, Matrix.one_kronecker_one,
        Matrix.one_mulVec]

lemma diamondNorm_transpose_id_sub_adUnitary_conj {d : ℕ} (hd : 1 ≤ d)
    {V U : Matrix (Fin d) (Fin d) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    diamondNorm ((transposeMap d).comp (LinearMap.id - adUnitary (V * U * Vᴴ))) =
      diamondNorm ((transposeMap d).comp (LinearMap.id - adUnitary U)) := by
  have hVU : V * U * Vᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc V * (Uᴴ * Vᴴ) * (V * U * Vᴴ) = V * Uᴴ * (Vᴴ * V) * U * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (Uᴴ * U) * Vᴴ := by
            rw [unitary_conjTranspose_mul_self hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [unitary_conjTranspose_mul_self hU, Matrix.mul_one,
              unitary_mul_conjTranspose_self hV]
  have h1 := comp_isHermiticityPreserving (transposeMap_isHermiticityPreserving d)
    (id_sub_isHPTA_of_isCPTP (adUnitary_isCPTP hVU)).1
  have h2 := comp_isHermiticityPreserving (transposeMap_isHermiticityPreserving d)
    (id_sub_isHPTA_of_isCPTP (adUnitary_isCPTP hU)).1
  have hVK : (V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, unitary_conjTranspose_mul_self hV,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hVKh : (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      unitary_mul_conjTranspose_self hV, Matrix.one_mul, Matrix.one_kronecker_one]
  have hmap : ∀ ψ : Fin d × Fin d → ℂ,
      traceNorm (ampliate ((transposeMap d).comp (LinearMap.id - adUnitary (V * U * Vᴴ))) d
        (pureState ψ)) =
      traceNorm (ampliate ((transposeMap d).comp (LinearMap.id - adUnitary U)) d
        (pureState ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ))) := by
    intro ψ
    rw [ampliate_comp, LinearMap.comp_apply, ampliate_transposeMap,
      ampliate_comp, LinearMap.comp_apply, ampliate_transposeMap]
    have hact1 : ampliate (LinearMap.id - adUnitary (V * U * Vᴴ)) d (pureState ψ) =
        pureState ψ - pureState (((V * U * Vᴴ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ) := by
      have ha : ampliate (LinearMap.id - adUnitary (V * U * Vᴴ)) d (pureState ψ) =
          pureState ψ - ampliate (adUnitary (V * U * Vᴴ)) d (pureState ψ) := by
        ext ⟨i, j⟩ ⟨k, l⟩; rfl
      rw [ha, ampliate_adUnitary,
        show ((V * U * Vᴴ)ᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
          ((V * U * Vᴴ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one],
        pureState_mulVec_conj]
    have hact2 : ampliate (LinearMap.id - adUnitary U) d
        (pureState ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ)) =
        (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
          (pureState ψ - pureState (((V * U * Vᴴ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ)) *
          (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ := by
      have ha : ampliate (LinearMap.id - adUnitary U) d
          (pureState ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ)) =
          pureState ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ) -
          pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ
            ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ)) := by
        have hb : ampliate (LinearMap.id - adUnitary U) d
            (pureState ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ)) =
            pureState ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ) -
            ampliate (adUnitary U) d (pureState ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ)) := by
          ext ⟨i, j⟩ ⟨k, l⟩; rfl
        rw [hb, ampliate_adUnitary,
          show (Uᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ by
            rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one],
          pureState_mulVec_conj]
      rw [ha]
      have hvec : (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ
          ((Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ) =
          (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ
            (((V * U * Vᴴ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        congr 2
        calc U * Vᴴ = (Vᴴ * V) * U * Vᴴ := by rw [unitary_conjTranspose_mul_self hV, Matrix.one_mul]
          _ = Vᴴ * (V * U * Vᴴ) := by simp only [Matrix.mul_assoc]
      rw [hvec, ← pureState_mulVec_conj, ← pureState_mulVec_conj, Matrix.mul_sub, Matrix.sub_mul]
    rw [hact1, hact2, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      traceNorm_partialTranspose_local_unitary_left (unitary_conjTranspose_mem hV)]
  rw [diamondNorm_eq_sSup_pureState hd h1, diamondNorm_eq_sSup_pureState hd h2]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨(Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ, ?_, hmap ψ⟩
    rw [vecNorm_unitary_mulVec hVKh, hψ]
  · rintro ⟨ψ', hψ', rfl⟩
    refine ⟨(V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ', ?_, ?_⟩
    · rw [vecNorm_unitary_mulVec hVK, hψ']
    · rw [hmap, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
        unitary_conjTranspose_mul_self hV, Matrix.one_mul, Matrix.one_kronecker_one,
        Matrix.one_mulVec]

/-- **Proposition 3.2 (Eq. 3.4, first identity)**: For every unitary `U` with eigenvalues
`exp(2 i θ_j)`, `‖Θ_d ∘ (id - Ad_U)‖_◇ = 2 λ_max(Σ_sin)`. -/
theorem diamondNorm_transpose_id_sub_adUnitary {d : ℕ} (hd : 1 ≤ d)
    {U V : Matrix (Fin d) (Fin d) ℂ} {θ : Fin d → ℝ}
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U = V * diagonal (fun j => Complex.exp (2 * Complex.I * (θ j : ℂ))) * Vᴴ) :
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    diamondNorm ((transposeMap d).comp (LinearMap.id - adUnitary U)) =
      2 * lambdaMaxHerm (sigmaSin_isHermitian θ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let D : Matrix (Fin d) (Fin d) ℂ :=
    diagonal (fun j => Complex.exp (2 * Complex.I * (θ j : ℂ)))
  have hD : D ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    simp only [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.one_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Complex.star_def, Complex.conj_mul']
      have hnm : ‖Complex.exp (2 * Complex.I * (θ i : ℂ))‖ = 1 := by
        have harg : 2 * Complex.I * (θ i : ℂ) = ((2 * θ i : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hnm]; norm_num
    · simp [hij, Ne.symm hij]
  rw [hU, diamondNorm_transpose_id_sub_adUnitary_conj hd hV hD]
  have hHP := comp_isHermiticityPreserving (transposeMap_isHermiticityPreserving d)
    (id_sub_isHPTA_of_isCPTP (adUnitary_isCPTP hD)).1
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha_norm, hmax⟩ := exists_pureState_diamondNorm hd hHP
    rw [← hmax, ampliate_comp, LinearMap.comp_apply, ampliate_transposeMap]
    have hact : ampliate (LinearMap.id - adUnitary D) d (pureState a) =
        pureState a - pureState ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) := by
      have ha : ampliate (LinearMap.id - adUnitary D) d (pureState a) =
          pureState a - ampliate (adUnitary D) d (pureState a) := by
        ext ⟨i, j⟩ ⟨k, l⟩; rfl
      rw [ha, ampliate_adUnitary,
        show (Dᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = (D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one],
        pureState_mulVec_conj]
    rw [hact]
    let x : Fin d → ℝ := fun j => vecNorm (fun p => a (j, p))
    let xc : Fin d → ℂ := fun j => (x j : ℂ)
    have hxc_norm : vecNorm xc ^ 2 = 1 := by
      rw [vecNorm_sq]
      have h1 : ∑ j : Fin d, ‖xc j‖ ^ 2 = vecNorm a ^ 2 := by
        rw [vecNorm_sq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [xc, x, Complex.norm_real, Real.norm_of_nonneg (vecNorm_nonneg _), vecNorm_sq]
      rw [h1, ha_norm, one_pow]
    have hquad : (star xc ⬝ᵥ (sigmaSin θ *ᵥ xc)).re =
        ∑ i : Fin d, ∑ j : Fin d, x i * x j * |Real.sin (θ j - θ i)| := by
      have h1 : star xc ⬝ᵥ (sigmaSin θ *ᵥ xc) =
          ∑ i : Fin d, ∑ j : Fin d, ((x i * x j * |Real.sin (θ j - θ i)| : ℝ) : ℂ) := by
        simp only [dotProduct, mulVec, Pi.star_apply, xc, sigmaSin_apply, Complex.star_def,
          Complex.conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        push_cast; ring
      rw [h1, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Complex.re_sum]; simp
    calc traceNorm (partialTranspose (pureState a -
            pureState ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a)))
        ≤ ∑ i : Fin d, ∑ j : Fin d,
            traceNorm (getBlock i j (partialTranspose (pureState a -
              pureState ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a)))) :=
          traceNorm_le_sum_blocks _
      _ = 2 * ∑ i : Fin d, ∑ j : Fin d, x i * x j * |Real.sin (θ j - θ i)| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [diag_partialTranspose_block_traceNorm]; simp only [x]; ring
      _ = 2 * (star xc ⬝ᵥ (sigmaSin θ *ᵥ xc)).re := by rw [hquad]
      _ ≤ 2 * (lambdaMaxHerm (sigmaSin_isHermitian θ) * vecNorm xc ^ 2) :=
            mul_le_mul_of_nonneg_left (rayleigh_le_lambdaMaxHerm (sigmaSin_isHermitian θ) xc)
              zero_le_two
      _ = 2 * lambdaMaxHerm (sigmaSin_isHermitian θ) := by rw [hxc_norm, mul_one]
  · obtain ⟨x, hx_nn, hx_sq, hx_eq⟩ := exists_nonneg_unit_rayleigh_sigmaSin hd θ
    let a : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then (x p.1 : ℂ) else 0
    have ha_norm : vecNorm a = 1 := by
      have hsq : vecNorm a ^ 2 = 1 := by
        rw [vecNorm_sq, Fintype.sum_prod_type]
        have h1 : ∀ i : Fin d, ∑ j : Fin d, ‖a (i, j)‖ ^ 2 = x i ^ 2 := by
          intro i
          have hin : ∀ j : Fin d, ‖a (i, j)‖ ^ 2 = if j = i then x i ^ 2 else 0 := by
            intro j; by_cases hj : j = i
            · subst hj; simp [a, Real.norm_of_nonneg (hx_nn j)]
            · have hne : i ≠ j := Ne.symm hj; simp [a, hj, hne]
          rw [Finset.sum_congr rfl fun j _ => hin j, Finset.sum_ite_eq']; simp
        rw [Finset.sum_congr rfl fun i _ => h1 i, hx_sq]
      exact (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp (by simpa using hsq)
    have hle := traceNorm_ampliate_le_diamondNorm hd hd hHP (pureState a)
    rw [traceNorm_pureState, ha_norm, one_pow, mul_one, ampliate_comp, LinearMap.comp_apply,
      ampliate_transposeMap] at hle
    have hact : ampliate (LinearMap.id - adUnitary D) d (pureState a) =
        pureState a - pureState ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) := by
      have ha : ampliate (LinearMap.id - adUnitary D) d (pureState a) =
          pureState a - ampliate (adUnitary D) d (pureState a) := by
        ext ⟨i, j⟩ ⟨k, l⟩; rfl
      rw [ha, ampliate_adUnitary,
        show (Dᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = (D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one],
        pureState_mulVec_conj]
    rw [hact, traceNorm_partialTranspose_diag_weighted θ hx_nn, hx_eq] at hle
    exact hle

/-- Distance `ν = dist(0, conv(σ(U)))` from the origin to the convex hull of a tuple `μ` of
eigenvalues. -/
noncomputable def nuVal {d : ℕ} (μ : Fin d → ℂ) : ℝ :=
  Metric.infDist (0 : ℂ) (convexHull ℝ (Set.range μ))

/-- The convex hull of `{μ_0, ..., μ_{d-1}}` equals the image of the probability simplex. -/
lemma convexHull_range_eq_simplex {d : ℕ} (μ : Fin d → ℂ) :
    convexHull ℝ (Set.range μ) =
      {z : ℂ | ∃ p : Fin d → ℝ, (∀ j, 0 ≤ p j) ∧ ∑ j : Fin d, p j = 1 ∧
        z = ∑ j : Fin d, (p j : ℂ) * μ j} := by
  let K : Set ℂ := {z : ℂ | ∃ p : Fin d → ℝ, (∀ j, 0 ≤ p j) ∧ ∑ j : Fin d, p j = 1 ∧
    z = ∑ j : Fin d, (p j : ℂ) * μ j}
  have hK_conv : Convex ℝ K := by
    rintro z₁ ⟨p₁, hp1_nn, hp1_sum, rfl⟩ z₂ ⟨p₂, hp2_nn, hp2_sum, rfl⟩ a b ha hb hab
    refine ⟨fun j => a * p₁ j + b * p₂ j,
      fun j => add_nonneg (mul_nonneg ha (hp1_nn j)) (mul_nonneg hb (hp2_nn j)), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1_sum, hp2_sum]
      linarith
    · simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
  have hsub : Set.range μ ⊆ K := by
    rintro _ ⟨j, rfl⟩
    refine ⟨fun i => if i = j then 1 else 0, fun i => by dsimp; split_ifs <;> norm_num, by simp, ?_⟩
    have h1 : ∀ i : Fin d, (((if i = j then (1 : ℝ) else 0) : ℝ) : ℂ) * μ i =
        if i = j then μ j else 0 := by
      intro i; by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_ite_eq']; simp
  refine Set.Subset.antisymm (convexHull_min hsub hK_conv) ?_
  rintro _ ⟨p, hp_nn, hp_sum, rfl⟩
  have hmem := (convex_convexHull ℝ (Set.range μ)).sum_mem (t := Finset.univ)
    (fun j _ => hp_nn j) hp_sum (fun j _ => subset_convexHull ℝ (Set.range μ) ⟨j, rfl⟩)
  simpa only [Complex.real_smul] using hmem

/-- `nuVal μ` is attained on the probability simplex and satisfies `0 ≤ nuVal μ ≤ 1` when
`∀ j, ‖μ j‖ = 1`. -/
lemma exists_simplex_attaining_nuVal {d : ℕ} (hd : 1 ≤ d) {μ : Fin d → ℂ}
    (hμ : ∀ j, ‖μ j‖ = 1) :
    (0 ≤ nuVal μ ∧ nuVal μ ≤ 1) ∧
    (∃ p₀ : Fin d → ℝ, (∀ j, 0 ≤ p₀ j) ∧ ∑ j : Fin d, p₀ j = 1 ∧
      ‖∑ j : Fin d, (p₀ j : ℂ) * μ j‖ = nuVal μ) ∧
    (∀ p : Fin d → ℝ, (∀ j, 0 ≤ p j) → ∑ j : Fin d, p j = 1 →
      nuVal μ ≤ ‖∑ j : Fin d, (p j : ℂ) * μ j‖) := by
  let Δ : Set (Fin d → ℝ) := {p | (∀ j, 0 ≤ p j) ∧ ∑ j : Fin d, p j = 1}
  have hΔ_ne : Δ.Nonempty := by
    let j0 : Fin d := ⟨0, hd⟩
    exact ⟨fun j => if j = j0 then 1 else 0, fun j => by dsimp; split_ifs <;> norm_num, by simp⟩
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {p : Fin d → ℝ | ∀ j, 0 ≤ p j} := by
      have : {p : Fin d → ℝ | ∀ j, 0 ≤ p j} = ⋂ j : Fin d, {p : Fin d → ℝ | 0 ≤ p j} := by
        ext p; simp
      rw [this]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    have h2 : IsClosed {p : Fin d → ℝ | ∑ j : Fin d, p j = 1} := by
      have hsum_cont : Continuous (fun p : Fin d → ℝ => ∑ j : Fin d, p j) := by
        have h : ∀ s : Finset (Fin d), Continuous (fun p : Fin d → ℝ => ∑ j ∈ s, p j) := fun s =>
          Finset.induction_on s (by simpa using continuous_const) fun a s ha ih => by
            have h1 := continuous_add.comp ((continuous_apply a).prodMk ih)
            simpa [Finset.sum_insert ha, Function.comp_def] using h1
        exact h Finset.univ
      exact isClosed_eq hsum_cont continuous_const
    exact h1.inter h2
  have hΔ_sub : Δ ⊆ Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) 1 := by
    rintro p ⟨hp_nn, hp_sum⟩ j _
    refine ⟨hp_nn j, ?_⟩
    rw [← hp_sum]
    exact Finset.single_le_sum (fun i _ => hp_nn i) (Finset.mem_univ j)
  have hΔ_compact : IsCompact Δ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  let g : (Fin d → ℝ) → ℝ := fun p => ‖∑ j : Fin d, (p j : ℂ) * μ j‖
  have hg_cont : Continuous g := by
    refine continuous_norm.comp ?_
    have h : ∀ s : Finset (Fin d), Continuous (fun p : Fin d → ℝ => ∑ j ∈ s, (p j : ℂ) * μ j) :=
      fun s => Finset.induction_on s (by simpa using continuous_const) fun a s ha ih => by
        have h1 : Continuous (fun p : Fin d → ℝ => (p a : ℂ) * μ a + ∑ j ∈ s, (p j : ℂ) * μ j) :=
          continuous_add.comp
            ((continuous_mul.comp
              ((Complex.continuous_ofReal.comp (continuous_apply a)).prodMk continuous_const)).prodMk ih)
        simpa [Finset.sum_insert ha] using h1
    exact h Finset.univ
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hΔ_compact.exists_isMinOn hΔ_ne hg_cont.continuousOn
  have hne_hull : (convexHull ℝ (Set.range μ)).Nonempty := by
    rw [convexHull_range_eq_simplex]
    obtain ⟨p, hp1, hp2⟩ := hΔ_ne
    exact ⟨_, p, hp1, hp2, rfl⟩
  let _ : Nonempty ↑(convexHull ℝ (Set.range μ)) := hne_hull.to_subtype
  have hnu_eq : nuVal μ = g p₀ := by
    rw [nuVal, Metric.infDist_eq_iInf]
    refine le_antisymm ?_ ?_
    · have hz₀ : ∑ j : Fin d, (p₀ j : ℂ) * μ j ∈ convexHull ℝ (Set.range μ) := by
        rw [convexHull_range_eq_simplex]; exact ⟨p₀, hp₀_mem.1, hp₀_mem.2, rfl⟩
      have hbdd : BddBelow (Set.range fun y : ↑(convexHull ℝ (Set.range μ)) => dist (0 : ℂ) y) :=
        ⟨0, Set.forall_mem_range.mpr fun _ => dist_nonneg⟩
      have hle := ciInf_le hbdd (⟨∑ j : Fin d, (p₀ j : ℂ) * μ j, hz₀⟩ : ↑(convexHull ℝ (Set.range μ)))
      simpa [dist_zero_left, g] using hle
    · refine le_ciInf fun ⟨z, hz⟩ => ?_
      rw [convexHull_range_eq_simplex] at hz
      rcases hz with ⟨p, hp1, hp2, rfl⟩
      simpa [dist_zero_left, g] using hp₀_min ⟨hp1, hp2⟩
  have hle1 : nuVal μ ≤ 1 := by
    rw [hnu_eq]
    calc ‖∑ j : Fin d, (p₀ j : ℂ) * μ j‖
        ≤ ∑ j : Fin d, ‖(p₀ j : ℂ) * μ j‖ := norm_sum_le _ _
      _ = ∑ j : Fin d, p₀ j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp₀_mem.1 j), hμ j, mul_one]
      _ = 1 := hp₀_mem.2
  refine ⟨⟨Metric.infDist_nonneg, hle1⟩, ⟨p₀, hp₀_mem.1, hp₀_mem.2, hnu_eq.symm⟩, ?_⟩
  intro p hp1 hp2
  rw [hnu_eq]
  exact hp₀_min ⟨hp1, hp2⟩

/-- **Proposition 3.2 (Eq. 3.4, second identity)**: For every unitary `U` with eigenvalues `μ`,
`‖id - Ad_U‖_◇ = 2 √(1 - ν^2)` where `ν = dist(0, conv(σ(U)))`. -/
theorem diamondNorm_id_sub_adUnitary {d : ℕ} (hd : 1 ≤ d)
    {U V : Matrix (Fin d) (Fin d) ℂ} {μ : Fin d → ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (hμ : ∀ j, ‖μ j‖ = 1)
    (hU : U = V * diagonal μ * Vᴴ) :
    diamondNorm (LinearMap.id - adUnitary U) = 2 * Real.sqrt (1 - nuVal μ ^ 2) := by
  let D : Matrix (Fin d) (Fin d) ℂ := diagonal μ
  have hD : D ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    simp only [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.one_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp [Complex.conj_mul', hμ i]
    · simp [hij, Ne.symm hij]
  rw [hU, diamondNorm_id_sub_adUnitary_conj hd hV hD]
  have hHP := (id_sub_isHPTA_of_isCPTP (adUnitary_isCPTP hD)).1
  obtain ⟨⟨hnu_nn, hnu_le1⟩, ⟨p₀, hp₀_nn, hp₀_sum, hp₀_att⟩, hnu_min⟩ :=
    exists_simplex_attaining_nuVal hd hμ
  have hDKr : (D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, unitary_conjTranspose_mul_self hD,
      Matrix.one_mul, Matrix.one_kronecker_one]
  have hinner_eq : ∀ a : Fin d × Fin d → ℂ,
      star a ⬝ᵥ ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) =
        ∑ j : Fin d, ((vecNorm (fun p => a (j, p)) ^ 2 : ℝ) : ℂ) * μ j := by
    intro a
    have hmul : ∀ r s, ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) (r, s) = μ r * a (r, s) := by
      intro r s
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, D,
        Matrix.diagonal_apply, Matrix.one_apply]
      have h1 : ∀ x : Fin d, ∑ y : Fin d,
          (if r = x then μ r else 0) * (if s = y then (1 : ℂ) else 0) * a (x, y) =
          if x = r then μ r * a (r, s) else 0 := by
        intro x; by_cases hx : x = r
        · subst hx; simp [mul_ite, ite_mul]
        · have hne : r ≠ x := Ne.symm hx; simp [hx, hne]
      simp_rw [h1]; simp
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [vecNorm_sq, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hmul j p]
    have hnm : star (a (j, p)) * a (j, p) = ((‖a (j, p)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    linear_combination μ j * hnm
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha_norm, hmax⟩ := exists_pureState_diamondNorm hd hHP
    rw [← hmax]
    have hact : ampliate (LinearMap.id - adUnitary D) d (pureState a) =
        pureState a - pureState ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) := by
      have ha : ampliate (LinearMap.id - adUnitary D) d (pureState a) =
          pureState a - ampliate (adUnitary D) d (pureState a) := by
        ext ⟨i, j⟩ ⟨k, l⟩; rfl
      rw [ha, ampliate_adUnitary,
        show (Dᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = (D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one],
        pureState_mulVec_conj]
    have hDa_norm : vecNorm ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) = 1 := by
      rw [vecNorm_unitary_mulVec hDKr, ha_norm]
    rw [hact, pureState, pureState, ketBra, ketBra, traceNorm_pure_sub_pure ha_norm hDa_norm,
      hinner_eq]
    have hp_sum : ∑ j : Fin d, vecNorm (fun p => a (j, p)) ^ 2 = 1 := by
      have h := vecNorm_sq a
      rw [ha_norm, one_pow, Fintype.sum_prod_type] at h
      rw [h]
      refine Finset.sum_congr rfl fun j _ => vecNorm_sq _
    have hge := hnu_min (fun j => vecNorm (fun p => a (j, p)) ^ 2) (fun _ => sq_nonneg _) hp_sum
    have hsq_ge : nuVal μ ^ 2 ≤ ‖∑ j : Fin d, ((vecNorm (fun p => a (j, p)) ^ 2 : ℝ) : ℂ) * μ j‖ ^ 2 :=
      pow_le_pow_left₀ hnu_nn hge 2
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two
  · let a : Fin d × Fin d → ℂ := fun p => if p.2 = ⟨0, hd⟩ then (Real.sqrt (p₀ p.1) : ℂ) else 0
    have hslice : ∀ j : Fin d, vecNorm (fun p => a (j, p)) ^ 2 = p₀ j := by
      intro j
      rw [vecNorm_sq]
      have h1 : ∀ p : Fin d, ‖a (j, p)‖ ^ 2 = if p = ⟨0, hd⟩ then p₀ j else 0 := by
        intro p; by_cases hp : p = ⟨0, hd⟩
        · subst hp
          simp only [a, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (hp₀_nn j)]
        · simp [a, hp]
      rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_ite_eq']; simp
    have ha_norm : vecNorm a = 1 := by
      have hsq : vecNorm a ^ 2 = 1 := by
        rw [vecNorm_sq, Fintype.sum_prod_type]
        have h1 : ∀ j : Fin d, ∑ p : Fin d, ‖a (j, p)‖ ^ 2 = p₀ j := fun j => by
          rw [← vecNorm_sq, hslice j]
        rw [Finset.sum_congr rfl fun j _ => h1 j, hp₀_sum]
      exact (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp (by simpa using hsq)
    have hDa_norm : vecNorm ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) = 1 := by
      rw [vecNorm_unitary_mulVec hDKr, ha_norm]
    have hle := traceNorm_ampliate_le_diamondNorm hd hd hHP (pureState a)
    rw [traceNorm_pureState, ha_norm, one_pow, mul_one] at hle
    have hact : ampliate (LinearMap.id - adUnitary D) d (pureState a) =
        pureState a - pureState ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) := by
      have ha : ampliate (LinearMap.id - adUnitary D) d (pureState a) =
          pureState a - ampliate (adUnitary D) d (pureState a) := by
        ext ⟨i, j⟩ ⟨k, l⟩; rfl
      rw [ha, ampliate_adUnitary,
        show (Dᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = (D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one],
        pureState_mulVec_conj]
    rw [hact, pureState, pureState, ketBra, ketBra, traceNorm_pure_sub_pure ha_norm hDa_norm,
      hinner_eq] at hle
    have hsum_eq : ∑ j : Fin d, ((vecNorm (fun p => a (j, p)) ^ 2 : ℝ) : ℂ) * μ j =
        ∑ j : Fin d, (p₀ j : ℂ) * μ j :=
      Finset.sum_congr rfl fun j _ => by rw [hslice j]
    rw [hsum_eq, hp₀_att] at hle
    exact hle

end IndividualUnitaryNorms

section MaximizerClassification

/-- A unitary matrix `U` has rotated regular `d`-gon spectrum if it is unitarily similar to
`diag(exp(i (φ + 2 π j / d)))`. -/
def IsRotatedRegularPolygon {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (φ : ℝ) (V : Matrix (Fin d) (Fin d) ℂ),
    V ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
    U = V * diagonal (fun j : Fin d =>
      Complex.exp (Complex.I * ((φ + 2 * Real.pi * (j.1 : ℝ) / (d : ℝ) : ℝ) : ℂ))) * Vᴴ

/-- A unit bipartite vector `a ∈ ℂ^d ⊗ ℂ^d` is maximally entangled if its reduced marginal
on the second system is the maximally mixed state `(1/d) I`. -/
def IsMaximallyEntangled {d : ℕ} (a : Fin d × Fin d → ℂ) : Prop :=
  vecNorm a = 1 ∧
  partialTrace₁ (pureState a) = (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- Local unitaries on `ℋ_1` preserve maximal entanglement. -/
lemma isMaximallyEntangled_unitary_mulVec {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) {a : Fin d × Fin d → ℂ}
    (ha : IsMaximallyEntangled a) :
    IsMaximallyEntangled ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) := by
  have hUKr : (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, unitary_conjTranspose_mul_self hU,
      Matrix.one_mul, Matrix.one_kronecker_one]
  refine ⟨by rw [vecNorm_unitary_mulVec hUKr, ha.1], ?_⟩
  rw [← pureState_mulVec_conj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    partialTrace₁_local_unitary_conj hU, ha.2]

/-- Equality in the two-purification bound (3.1) for `d ≥ 3` forces `U` to have a rotated
regular `d`-gon spectrum and both normalized vectors `a / ‖a‖` and `(U ⊗ I) a / ‖a‖` to be
maximally entangled. -/
theorem two_pure_equality_classification {d : ℕ} (hd : 3 ≤ d)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {a : Fin d × Fin d → ℂ} (ha : a ≠ 0)
    (heq : traceNorm (partialTranspose (pureState a -
      pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a))) =
      2 * tVal d * vecNorm a ^ 2) :
    IsRotatedRegularPolygon U ∧
    IsMaximallyEntangled (((vecNorm a)⁻¹ : ℂ) • a) ∧
    IsMaximallyEntangled (((vecNorm a)⁻¹ : ℂ) • ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a)) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have ha_pos : 0 < vecNorm a :=
    lt_of_le_of_ne (vecNorm_nonneg a) (Ne.symm (mt vecNorm_eq_zero.mp ha))
  obtain ⟨V, θ, hV, hmono, hθ, hUeq⟩ := unitary_diagonalization_sorted hU
  let D : Matrix (Fin d) (Fin d) ℂ :=
    diagonal (fun j => Complex.exp (2 * Complex.I * (θ j : ℂ)))
  let a' : Fin d × Fin d → ℂ := (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a
  have hVKr : (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      unitary_mul_conjTranspose_self hV, Matrix.one_mul, Matrix.one_kronecker_one]
  have hnorm_a' : vecNorm a' = vecNorm a := vecNorm_unitary_mulVec hVKr a
  let X' : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    pureState a' - pureState ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a')
  have hconj : X' = (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
      (pureState a - pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a)) *
      (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ := by
    have hvec : (D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a' =
        (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) := by
      simp only [a', Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      have hDV : D * Vᴴ = Vᴴ * U := by
        rw [hUeq]
        calc D * Vᴴ = (Vᴴ * V) * D * Vᴴ := by rw [unitary_conjTranspose_mul_self hV, Matrix.one_mul]
          _ = Vᴴ * (V * D * Vᴴ) := by simp only [Matrix.mul_assoc]
      rw [hDV]
    calc X' = (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * pureState a *
          (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ -
          (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
            pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) *
            (Vᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ := by
            rw [show X' = pureState a' - pureState ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a') from rfl,
              hvec, ← pureState_mulVec_conj, ← pureState_mulVec_conj]
      _ = _ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  have htn_eq' : traceNorm (partialTranspose X') = 2 * tVal d * vecNorm a' ^ 2 := by
    rw [hconj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      traceNorm_partialTranspose_local_unitary_left (unitary_conjTranspose_mem hV), hnorm_a']
    exact heq
  let x : Fin d → ℝ := fun j => vecNorm (fun p => a' (j, p))
  let v : Fin d → ℂ := fun j => (x j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ))
  have hv_norm : vecNorm v ^ 2 = vecNorm a' ^ 2 := by
    rw [vecNorm_sq, vecNorm_sq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [v, x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (vecNorm_nonneg _),
      mul_comm Complex.I (θ j : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one, vecNorm_sq]
  have hstep1 : traceNorm (partialTranspose X') ≤
      ∑ i : Fin d, ∑ j : Fin d, traceNorm (getBlock i j (partialTranspose X')) :=
    traceNorm_le_sum_blocks _
  have hstep2 : ∑ i : Fin d, ∑ j : Fin d, traceNorm (getBlock i j (partialTranspose X')) =
      2 * (star v ⬝ᵥ (hermSignMat d *ᵥ v)).re := by
    calc ∑ i : Fin d, ∑ j : Fin d, traceNorm (getBlock i j (partialTranspose X'))
        = 2 * ∑ i : Fin d, ∑ j : Fin d, x i * x j * |Real.sin (θ j - θ i)| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [diag_partialTranspose_block_traceNorm]; simp only [x]; ring
      _ = 2 * (star v ⬝ᵥ (hermSignMat d *ᵥ v)).re :=
            sum_abs_sin_eq_hermSignMat_rayleigh hmono hθ x
  have hstep3 : 2 * (star v ⬝ᵥ (hermSignMat d *ᵥ v)).re ≤ 2 * tVal d * vecNorm a' ^ 2 := by
    rw [← hv_norm]
    linarith [hermSignMat_rayleigh_le hd1 v]
  -- Both inequalities in the chain are equalities!
  have htri_eq : traceNorm (partialTranspose X') =
      ∑ i : Fin d, ∑ j : Fin d, traceNorm (getBlock i j (partialTranspose X')) := by linarith
  have hray_eq : (star v ⬝ᵥ (hermSignMat d *ᵥ v)).re = tVal d * vecNorm v ^ 2 := by
    rw [hv_norm]; linarith
  -- Simple top eigenline of -i S forces v = α • signEigvec d 0
  obtain ⟨α, hα_eq⟩ := (hermSignMat_rayleigh_eq_iff hd1 v).mp hray_eq
  have hα_ne : α ≠ 0 := by
    intro h0
    have hv0 : v = 0 := by rw [hα_eq, h0, zero_smul]
    have : vecNorm a' ^ 2 = 0 := by
      rw [← hv_norm, hv0, vecNorm_eq_zero.mpr rfl, zero_pow two_ne_zero]
    rw [hnorm_a'] at this
    exact ha_pos.ne' (sq_eq_zero_iff.mp this)
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα_ne
  have hα_norm : ‖α‖ = vecNorm a := by
    have hsq : ‖α‖ ^ 2 = vecNorm a ^ 2 := by
      rw [← hnorm_a', ← hv_norm, hα_eq, vecNorm_smul]
      have he0 : vecNorm (signEigvec d ⟨0, hd1⟩) = 1 := by
        have h1 : vecNorm (signEigvec d ⟨0, hd1⟩) ^ 2 = 1 := by
          rw [← star_dotProduct_self_re, signEigvec_orthonormal hd1]; simp
        exact (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp (by simpa using h1)
      rw [he0, mul_one]
    exact (sq_eq_sq₀ hα_pos.le ha_pos.le).mp hsq
  -- Extract x_j = ‖a‖ / √d > 0 and exp(2 i θ_j) = u₀^2 * exp(2 π i j / d)
  have hv_j : ∀ j : Fin d, (x j : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)) =
      α * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (oddRoot d ⟨0, hd1⟩) ^ j.1 := by
    intro j
    have hj := congrFun hα_eq j
    simp only [v, Pi.smul_apply, smul_eq_mul, signEigvec] at hj
    linear_combination hj
  have hx_eq : ∀ j : Fin d, x j = vecNorm a * (Real.sqrt (d : ℝ))⁻¹ := by
    intro j
    have hnm := congrArg norm (hv_j j)
    have hexp1 : ‖Complex.exp (Complex.I * (θ j : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    have hroot1 : ‖(oddRoot d ⟨0, hd1⟩) ^ j.1‖ = 1 := by
      rw [norm_pow, oddRoot_norm, one_pow]
    simp only [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ x j from vecNorm_nonneg _),
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hexp1, hroot1, mul_one,
      hα_norm] at hnm
    exact hnm
  have hx_pos : ∀ j : Fin d, 0 < x j := fun j => by
    rw [hx_eq j]; positivity
  -- Prove U has rotated regular d-gon spectrum
  let u₀ : ℂ := α / (‖α‖ : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hα_pos.le, div_self hα_pos.ne']
  have hexp_j : ∀ j : Fin d, Complex.exp (Complex.I * (θ j : ℂ)) =
      u₀ * (oddRoot d ⟨0, hd1⟩) ^ j.1 := by
    intro j
    have h1 := hv_j j
    rw [hx_eq j, ← hα_norm] at h1
    have hfac_ne : ((‖α‖ * (Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0 := by
      have : 0 < ‖α‖ * (Real.sqrt (d : ℝ))⁻¹ := by positivity
      exact_mod_cast this.ne'
    apply mul_left_cancel₀ hfac_ne
    have hαc : (‖α‖ : ℂ) ≠ 0 := by exact_mod_cast hα_pos.ne'
    have hLHS : ((‖α‖ * (Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ j : ℂ)) =
        α * (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * (oddRoot d ⟨0, hd1⟩) ^ j.1 := by
      simpa [Complex.ofReal_mul] using h1
    rw [hLHS]
    simp only [u₀, Complex.ofReal_mul]
    field_simp [hαc]
  have hpoly : IsRotatedRegularPolygon U := by
    let φ : ℝ := Complex.arg (u₀ ^ 2)
    have hu₀sq : Complex.exp (Complex.I * (φ : ℂ)) = u₀ ^ 2 := by
      have h := Complex.norm_mul_exp_arg_mul_I (u₀ ^ 2)
      rw [norm_pow, hu₀_norm, one_pow, Complex.ofReal_one, one_mul, mul_comm] at h
      exact h
    refine ⟨φ, V, hV, ?_⟩
    rw [hUeq]
    congr 2; congr 1; ext j
    have h2 : Complex.exp (2 * Complex.I * (θ j : ℂ)) =
        (Complex.exp (Complex.I * (θ j : ℂ))) ^ 2 := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    rw [h2, hexp_j j, mul_pow, ← hu₀sq]
    have hroot_sq : ((oddRoot d ⟨0, hd1⟩) ^ j.1) ^ 2 =
        Complex.exp (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / (d : ℝ) : ℝ) : ℂ)) := by
      rw [oddRoot, ← Complex.exp_natCast_mul, sq, ← Complex.exp_add]
      congr 1; simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]; push_cast; ring
    rw [hroot_sq, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hphase_diff_ne : ∀ i j : Fin d, i ≠ j →
      (1 : ℂ) - Complex.exp (2 * Complex.I * ((θ j - θ i : ℝ) : ℂ)) ≠ 0 := by
    intro i j hij
    have h1 : Complex.exp (2 * Complex.I * ((θ j - θ i : ℝ) : ℂ)) =
        Complex.exp (2 * Complex.I * (θ j : ℂ)) * star (Complex.exp (2 * Complex.I * (θ i : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1; simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
    have hexp_sq : ∀ k : Fin d, Complex.exp (2 * Complex.I * (θ k : ℂ)) =
        u₀ ^ 2 * Complex.exp (Complex.I * ((2 * Real.pi * (k.1 : ℝ) / (d : ℝ) : ℝ) : ℂ)) := by
      intro k
      have h2 : Complex.exp (2 * Complex.I * (θ k : ℂ)) =
          (Complex.exp (Complex.I * (θ k : ℂ))) ^ 2 := by
        rw [sq, ← Complex.exp_add]; congr 1; ring
      rw [h2, hexp_j k, mul_pow]
      congr 1
      rw [oddRoot, ← Complex.exp_natCast_mul, sq, ← Complex.exp_add]
      congr 1; simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]; push_cast; ring
    have hratio : Complex.exp (2 * Complex.I * ((θ j - θ i : ℝ) : ℂ)) =
        Complex.exp ((((j.1 : ℝ) - (i.1 : ℝ)) * (2 * Real.pi) / (d : ℝ) : ℝ) : ℂ) * 0 +
          Complex.exp (((((j.1 : ℝ) - (i.1 : ℝ)) * (2 * Real.pi) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [mul_zero, zero_add, h1, hexp_sq j, hexp_sq i, star_mul']
      have hu2 : u₀ ^ 2 * star (u₀ ^ 2) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', norm_pow, hu₀_norm, one_pow,
          Complex.ofReal_one, one_pow]
      have hst : star (Complex.exp (Complex.I * ((2 * Real.pi * (i.1 : ℝ) / (d : ℝ) : ℝ) : ℂ))) =
          Complex.exp (-(Complex.I * ((2 * Real.pi * (i.1 : ℝ) / (d : ℝ) : ℝ) : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [hst]
      have hrearr : u₀ ^ 2 * Complex.exp (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / (d : ℝ) : ℝ) : ℂ)) *
            (Complex.exp (-(Complex.I * ((2 * Real.pi * (i.1 : ℝ) / (d : ℝ) : ℝ) : ℂ))) *
              star (u₀ ^ 2)) =
          (u₀ ^ 2 * star (u₀ ^ 2)) *
            (Complex.exp (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / (d : ℝ) : ℝ) : ℂ)) *
              Complex.exp (-(Complex.I * ((2 * Real.pi * (i.1 : ℝ) / (d : ℝ) : ℝ) : ℂ)))) := by
        ring
      rw [show star (u₀ ^ 2) * Complex.exp (-(Complex.I * ((2 * Real.pi * (i.1 : ℝ) / (d : ℝ) : ℝ) : ℂ))) =
          Complex.exp (-(Complex.I * ((2 * Real.pi * (i.1 : ℝ) / (d : ℝ) : ℝ) : ℂ))) * star (u₀ ^ 2) by ring,
        hrearr, hu2, one_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [mul_zero, zero_add] at hratio
    rw [hratio, sub_ne_zero]
    intro heq1
    have h1' := heq1.symm
    rw [Complex.exp_eq_one_iff] at h1'
    rcases h1' with ⟨n, hn⟩
    have hreal : ((j.1 : ℝ) - (i.1 : ℝ)) * (2 * Real.pi) / (d : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      have h2 : ((((j.1 : ℝ) - (i.1 : ℝ)) * (2 * Real.pi) / (d : ℝ) : ℝ) : ℂ) =
          (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        simpa [mul_assoc, mul_comm, mul_left_comm] using hn
      exact_mod_cast h2
    have hdiv : ((j.1 : ℝ) - (i.1 : ℝ)) / (d : ℝ) = (n : ℝ) := by
      field_simp [Real.pi_ne_zero, hd_pos.ne'] at hreal ⊢; linarith
    have hlt1 : |((j.1 : ℝ) - (i.1 : ℝ)) / (d : ℝ)| < 1 := by
      rw [abs_div, abs_of_pos hd_pos, div_lt_one hd_pos, abs_lt]
      have hj : (j.1 : ℝ) < (d : ℝ) := by exact_mod_cast j.2
      have hi : (i.1 : ℝ) < (d : ℝ) := by exact_mod_cast i.2
      constructor <;> linarith
    rw [hdiv, abs_lt] at hlt1
    have hn0 : n = 0 := by
      have h1 : (-1 : ℤ) < n := by exact_mod_cast hlt1.1
      have h2 : n < (1 : ℤ) := by exact_mod_cast hlt1.2
      omega
    rw [hn0, Int.cast_zero, div_eq_zero_iff] at hdiv
    rcases hdiv with hji | hd0
    · have : (j.1 : ℝ) = (i.1 : ℝ) := sub_eq_zero.mp hji
      have : j.1 = i.1 := by exact_mod_cast this
      exact hij (Fin.ext this.symm)
    · linarith
  -- Equality in block triangle inequality forces slices a'_0, ..., a'_{d-1} to be mutually orthogonal!
  obtain ⟨W, hW, hW_norm⟩ := exists_unitary_trace_mul_eq_traceNorm (partialTranspose X')
  have hX'_blocks : partialTranspose X' =
      ∑ i : Fin d, ∑ j : Fin d, embedBlock i j (getBlock i j (partialTranspose X')) := by
    ext ⟨r, p⟩ ⟨s, q⟩
    simp only [Matrix.sum_apply, embedBlock_apply, getBlock_apply]
    have h1 : ∀ i : Fin d, ∑ j : Fin d,
        (if r = i ∧ s = j then partialTranspose X' (i, p) (j, q) else 0) =
        if i = r then partialTranspose X' (r, p) (s, q) else 0 := by
      intro i; by_cases hi : i = r
      · subst hi
        have hin : ∀ j : Fin d,
            (if i = i ∧ s = j then partialTranspose X' (i, p) (j, q) else 0) =
            if j = s then partialTranspose X' (i, p) (s, q) else 0 := by
          intro j; by_cases hj : j = s
          · subst hj; simp
          · have hne : s ≠ j := Ne.symm hj; simp [hj, hne]
        rw [Finset.sum_congr rfl fun j _ => hin j, Finset.sum_ite_eq']; simp
      · have hne : r ≠ i := Ne.symm hi; simp [hi, hne]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_ite_eq']; simp
  have hblock_le : ∀ i j : Fin d,
      (W * embedBlock i j (getBlock i j (partialTranspose X'))).trace.re ≤
      traceNorm (getBlock i j (partialTranspose X')) := by
    intro i j
    calc (W * embedBlock i j (getBlock i j (partialTranspose X'))).trace.re
        ≤ ‖(W * embedBlock i j (getBlock i j (partialTranspose X'))).trace‖ := Complex.re_le_norm _
      _ ≤ opNorm W * traceNorm (embedBlock i j (getBlock i j (partialTranspose X'))) :=
            norm_trace_mul_le _ _
      _ ≤ 1 * traceNorm (getBlock i j (partialTranspose X')) := by
            rw [traceNorm_embedBlock]
            exact mul_le_mul_of_nonneg_right (opNorm_unitary_le hW) (traceNorm_nonneg _)
      _ = traceNorm (getBlock i j (partialTranspose X')) := one_mul _
  have hsum_eq : ∑ i : Fin d, ∑ j : Fin d,
      (traceNorm (getBlock i j (partialTranspose X')) -
        (W * embedBlock i j (getBlock i j (partialTranspose X'))).trace.re) = 0 := by
    have htr : ∑ i : Fin d, ∑ j : Fin d,
        (W * embedBlock i j (getBlock i j (partialTranspose X'))).trace.re =
        traceNorm (partialTranspose X') := by
      have hre := congrArg Complex.re hW_norm
      rw [Complex.ofReal_re] at hre
      rw [← hre]
      conv_rhs => rw [hX'_blocks, Finset.mul_sum]
      rw [Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    have hsplit : ∑ i : Fin d, ∑ j : Fin d,
        (traceNorm (getBlock i j (partialTranspose X')) -
          (W * embedBlock i j (getBlock i j (partialTranspose X'))).trace.re) =
        (∑ i : Fin d, ∑ j : Fin d, traceNorm (getBlock i j (partialTranspose X'))) -
        ∑ i : Fin d, ∑ j : Fin d,
          (W * embedBlock i j (getBlock i j (partialTranspose X'))).trace.re := by
      simp_rw [Finset.sum_sub_distrib]
    rw [hsplit, htr, htri_eq, sub_self]
  have hblock_eq : ∀ i j : Fin d,
      (W * embedBlock i j (getBlock i j (partialTranspose X'))).trace.re =
      traceNorm (getBlock i j (partialTranspose X')) := by
    intro i j
    have houter : ∀ r ∈ (Finset.univ : Finset (Fin d)),
        0 ≤ ∑ s : Fin d, (traceNorm (getBlock r s (partialTranspose X')) -
          (W * embedBlock r s (getBlock r s (partialTranspose X'))).trace.re) :=
      fun r _ => Finset.sum_nonneg fun s _ => sub_nonneg.mpr (hblock_le r s)
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg houter).mp hsum_eq i (Finset.mem_univ i)
    have hcell0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun s _ => sub_nonneg.mpr (hblock_le i s))).mp hrow0 j (Finset.mem_univ j)
    linarith
  -- Normalize slices: ahat j := (x j)⁻¹ • a'_j (unit vectors in ℂ^d)
  let ahat : Fin d → Fin d → ℂ := fun j p => ((x j)⁻¹ : ℂ) * a' (j, p)
  have hahat_norm : ∀ j : Fin d, vecNorm (ahat j) = 1 := by
    intro j
    have h1 : ahat j = ((x j)⁻¹ : ℂ) • (fun p => a' (j, p)) := rfl
    rw [h1, vecNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hx_pos j).le,
      inv_mul_cancel₀ (hx_pos j).ne']
  -- For every i ≠ j, W maps (|i⟩ ⊗ ahat j) to a unit-modulus scalar multiple of (|j⟩ ⊗ ahat i)
  let basisKet : Fin d → (Fin d → ℂ) → Fin d × Fin d → ℂ :=
    fun r w p => if p.1 = r then w p.2 else 0
  have hbk_norm : ∀ (r : Fin d) (w : Fin d → ℂ), vecNorm (basisKet r w) = vecNorm w := by
    intro r w
    have hsq : vecNorm (basisKet r w) ^ 2 = vecNorm w ^ 2 := by
      rw [vecNorm_sq, vecNorm_sq, Fintype.sum_prod_type]
      have h1 : ∀ i : Fin d, ∑ p : Fin d, ‖basisKet r w (i, p)‖ ^ 2 =
          if i = r then ∑ p : Fin d, ‖w p‖ ^ 2 else 0 := by
        intro i; by_cases hi : i = r
        · subst hi; simp [basisKet]
        · simp [basisKet, hi]
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_ite_eq']; simp
    exact (sq_eq_sq₀ (vecNorm_nonneg _) (vecNorm_nonneg _)).mp hsq
  have hW_action : ∀ i j : Fin d, i ≠ j →
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ W *ᵥ basisKet i (ahat j) = ζ • basisKet j (ahat i) := by
    intro i j hij
    let γ : ℂ := ((1 : ℂ) - Complex.exp (2 * Complex.I * ((θ j - θ i : ℝ) : ℂ))) *
      ((x i * x j : ℝ) : ℂ)
    have hγ_ne : γ ≠ 0 := by
      apply mul_ne_zero (hphase_diff_ne i j hij)
      have : 0 < x i * x j := mul_pos (hx_pos i) (hx_pos j)
      exact_mod_cast this.ne'
    have hγ_norm : ‖γ‖ = traceNorm (getBlock i j (partialTranspose X')) := by
      rw [diag_partialTranspose_block_traceNorm, norm_mul, norm_one_sub_exp_two_mul_I,
        Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hx_pos i).le (hx_pos j).le)]
      simp only [x]; ring
    have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ_ne
    have hblk_rank1 : embedBlock i j (getBlock i j (partialTranspose X')) =
        γ • ketBra (basisKet i (ahat j)) (basisKet j (ahat i)) := by
      ext ⟨r, p⟩ ⟨s, q⟩
      simp only [embedBlock_apply, Matrix.smul_apply, smul_eq_mul,
        ketBra, vecMulVec_apply, Pi.star_apply, basisKet]
      by_cases hrs : r = i ∧ s = j
      · rcases hrs with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, ahat, star_mul',
          Complex.star_def, map_inv₀, Complex.conj_ofReal]
        have hblk := congrFun (congrFun (diag_partialTranspose_block_eq θ a' r s) p) q
        change getBlock r s (partialTranspose X') p q = _ at hblk
        rw [hblk]
        simp only [Matrix.smul_apply, smul_eq_mul, ketBra, vecMulVec_apply, Pi.star_apply,
          Complex.star_def]
        have hxi : ((x r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hx_pos r).ne'
        have hxj : ((x s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hx_pos s).ne'
        simp only [γ, Complex.ofReal_mul]
        field_simp [hxi, hxj]
      · by_cases hr : r = i
        · have hs : s ≠ j := fun hs => hrs ⟨hr, hs⟩
          simp [hr, hs]
        · simp [hr]
    let u_ij := basisKet i (ahat j)
    let v_ij := basisKet j (ahat i)
    let ζ : ℂ := star (γ / (‖γ‖ : ℂ))
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_star, norm_div, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le,
        div_self hγ_pos.ne']
    have htr_eq : (W * embedBlock i j (getBlock i j (partialTranspose X'))).trace =
        γ * (star v_ij ⬝ᵥ (W *ᵥ u_ij)) := by
      rw [hblk_rank1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ketBra, vecMulVec_apply,
        dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by ring
    have hre_one : (star (ζ • v_ij) ⬝ᵥ (W *ᵥ u_ij)).re = 1 := by
      have hb := hblock_eq i j
      rw [htr_eq, ← hγ_norm] at hb
      have h1 : star (ζ • v_ij) ⬝ᵥ (W *ᵥ u_ij) = (‖γ‖ : ℂ)⁻¹ * (γ * (star v_ij ⬝ᵥ (W *ᵥ u_ij))) := by
        rw [star_smul, smul_dotProduct, smul_eq_mul]
        simp only [ζ, star_star, div_eq_inv_mul]; ring
      rw [h1, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hb, inv_mul_cancel₀ hγ_pos.ne']
    have hdiff0 : vecNorm (W *ᵥ u_ij - ζ • v_ij) ^ 2 = 0 := by
      rw [← star_dotProduct_self_re]
      have hexp : star (W *ᵥ u_ij - ζ • v_ij) ⬝ᵥ (W *ᵥ u_ij - ζ • v_ij) =
          star (W *ᵥ u_ij) ⬝ᵥ (W *ᵥ u_ij) + star (ζ • v_ij) ⬝ᵥ (ζ • v_ij) -
            star (ζ • v_ij) ⬝ᵥ (W *ᵥ u_ij) - star (star (ζ • v_ij) ⬝ᵥ (W *ᵥ u_ij)) := by
        rw [star_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
        have hswap : star (W *ᵥ u_ij) ⬝ᵥ (ζ • v_ij) = star (star (ζ • v_ij) ⬝ᵥ (W *ᵥ u_ij)) := by
          simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hswap]; ring
      rw [hexp, Complex.sub_re, Complex.sub_re, Complex.add_re, star_dotProduct_self_re,
        star_dotProduct_self_re, Complex.star_def, Complex.conj_re, hre_one,
        vecNorm_unitary_mulVec hW, vecNorm_smul, hζ_norm, one_mul, hbk_norm, hbk_norm,
        hahat_norm j, hahat_norm i]
      ring
    refine ⟨ζ, hζ_norm, sub_eq_zero.mp (vecNorm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))⟩
  -- For any distinct i, l, pick a third index j ∉ {i, l} (using d ≥ 3) to deduce ahat i ⊥ ahat l!
  have horth : ∀ i l : Fin d, i ≠ l → star (ahat i) ⬝ᵥ ahat l = 0 := by
    intro i l hil
    have hex_j : ∃ j : Fin d, j ≠ i ∧ j ≠ l := by
      have hcard : (({i, l} : Finset (Fin d))).card < (Finset.univ : Finset (Fin d)).card := by
        rw [Finset.card_pair hil, Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨j, _, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
      exact ⟨j, hj_not.1, hj_not.2⟩
    obtain ⟨j, hji, hjl⟩ := hex_j
    obtain ⟨ζ₁, hζ1, hW1⟩ := hW_action i j (Ne.symm hji)
    obtain ⟨ζ₂, hζ2, hW2⟩ := hW_action l j (Ne.symm hjl)
    have h0 : star (W *ᵥ basisKet i (ahat j)) ⬝ᵥ (W *ᵥ basisKet l (ahat j)) = 0 := by
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, unitary_conjTranspose_mul_self hW,
        Matrix.vecMul_one]
      simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, basisKet]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun p _ => ?_
      by_cases hri : r = i
      · subst hri; simp [hil]
      · simp [hri]
    rw [hW1, hW2, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h0
    have hsame : star (basisKet j (ahat i)) ⬝ᵥ basisKet j (ahat l) = star (ahat i) ⬝ᵥ ahat l := by
      simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, basisKet]
      have h1 : ∀ r : Fin d, ∑ p : Fin d,
          star (if r = j then ahat i p else 0) * (if r = j then ahat l p else 0) =
          if r = j then ∑ p : Fin d, star (ahat i p) * ahat l p else 0 := by
        intro r; by_cases hr : r = j
        · subst hr; simp
        · simp [hr]
      rw [Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_ite_eq']; simp
    rw [hsame] at h0
    have hζ1_ne : star ζ₁ ≠ 0 := by intro h; rw [star_eq_zero] at h; rw [h, norm_zero] at hζ1; norm_num at hζ1
    have hζ2_ne : ζ₂ ≠ 0 := by intro h; rw [h, norm_zero] at hζ2; norm_num at hζ2
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hζ1_ne)).resolve_left hζ2_ne
  -- Assemble the unitary matrix B_{j, p} := ahat j p (rows are orthonormal -> B * Bᴴ = 1 -> Bᴴ * B = 1!)
  let B : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun j p => ahat j p
  have hB_row : B * Bᴴ = 1 := by
    ext i l
    have h : (B * Bᴴ) i l = star (star (ahat i) ⬝ᵥ ahat l) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B, Matrix.of_apply, dotProduct,
        Pi.star_apply, star_sum, star_mul', star_star]
    rw [h]
    by_cases hil : i = l
    · subst hil
      have h1 : star (ahat i) ⬝ᵥ ahat i = 1 := by
        have hre : (star (ahat i) ⬝ᵥ ahat i).re = 1 := by
          rw [star_dotProduct_self_re, hahat_norm i, one_pow]
        have him : (star (ahat i) ⬝ᵥ ahat i).im = 0 := by
          simp only [dotProduct, Pi.star_apply, Complex.im_sum]
          refine Finset.sum_eq_zero fun p _ => ?_
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
        exact Complex.ext hre him
      rw [h1, star_one, Matrix.one_apply_eq]
    · rw [horth i l hil, star_zero, Matrix.one_apply_ne hil]
  have hB_mem : Bᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact hB_row
  have hB_col : Bᴴ * B = 1 := by
    have h := unitary_mul_conjTranspose_self hB_mem
    simpa [Matrix.conjTranspose_conjTranspose] using h
  -- Compute partialTrace₁ (pureState ((‖a‖⁻¹) • a')) = (1/d) • 1
  have hME_a' : IsMaximallyEntangled (((vecNorm a)⁻¹ : ℂ) • a') := by
    have ha'_norm : vecNorm (((vecNorm a)⁻¹ : ℂ) • a') = 1 := by
      rw [vecNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, hnorm_a',
        inv_mul_cancel₀ ha_pos.ne']
    refine ⟨ha'_norm, ?_⟩
    ext p q
    simp only [partialTrace₁_apply, pureState, ketBra, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Pi.star_apply, Matrix.smul_apply, Matrix.one_apply]
    have hterm : ∀ j : Fin d,
        ((vecNorm a : ℂ)⁻¹ * a' (j, p)) * star ((vecNorm a : ℂ)⁻¹ * a' (j, q)) =
        (((d : ℝ)⁻¹ : ℝ) : ℂ) * (B j p * star (B j q)) := by
      intro j
      have haj : a' (j, p) = (x j : ℂ) * B j p := by
        simp only [B, Matrix.of_apply, ahat]
        have hxne : (x j : ℂ) ≠ 0 := by exact_mod_cast (hx_pos j).ne'
        field_simp [hxne]
      have haq : a' (j, q) = (x j : ℂ) * B j q := by
        simp only [B, Matrix.of_apply, ahat]
        have hxne : (x j : ℂ) ≠ 0 := by exact_mod_cast (hx_pos j).ne'
        field_simp [hxne]
      rw [haj, haq, hx_eq j]
      have hsq : ((vecNorm a : ℂ)⁻¹ * ((vecNorm a * (Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)) *
          star ((vecNorm a : ℂ)⁻¹ * ((vecNorm a * (Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)) =
          (((d : ℝ)⁻¹ : ℝ) : ℂ) := by
        have h1 : (vecNorm a : ℂ)⁻¹ * ((vecNorm a * (Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) =
            (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) := by
          have ha_ne : (vecNorm a : ℂ) ≠ 0 := by exact_mod_cast ha_pos.ne'
          push_cast; field_simp [ha_ne]
        rw [h1, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt hd_pos.le]
      rw [← hsq, star_mul', star_mul', star_mul']; ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum]
    have hcol : ∑ j : Fin d, B j p * star (B j q) = if p = q then 1 else 0 := by
      have hqp := congrFun (congrFun hB_col q) p
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hqp
      have hcomm : ∑ j : Fin d, B j p * star (B j q) = ∑ j : Fin d, star (B j q) * B j p :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm, hqp]
      by_cases hpq : p = q
      · subst hpq; simp
      · simp [hpq, Ne.symm hpq]
    rw [hcol]
  have hME_a : IsMaximallyEntangled (((vecNorm a)⁻¹ : ℂ) • a) := by
    have hV_a' : (V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ (((vecNorm a)⁻¹ : ℂ) • a') =
        ((vecNorm a)⁻¹ : ℂ) • a := by
      rw [Matrix.mulVec_smul]
      congr 1
      simp only [a', Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul,
        unitary_mul_conjTranspose_self hV, Matrix.one_mul, Matrix.one_kronecker_one,
        Matrix.one_mulVec]
    rw [← hV_a']
    exact isMaximallyEntangled_unitary_mulVec hV hME_a'
  have hME_Ua : IsMaximallyEntangled (((vecNorm a)⁻¹ : ℂ) • ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a)) := by
    rw [← Matrix.mulVec_smul]
    exact isMaximallyEntangled_unitary_mulVec hU hME_a
  exact ⟨hpoly, hME_a, hME_Ua⟩

/-- **Proposition 3.2 (Rank-two extremizer classification for `d ≥ 3`)**: Every rank-two
extremizer `X` of `β(d)` for `d ≥ 3` has both spectral vectors maximally entangled and related
on `ℋ_1` by a unitary whose spectrum is a rotated regular `d`-gon. -/
theorem rankTwo_extremizer_classification {d : ℕ} (hd : 3 ≤ d)
    {X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hX : X.IsHermitian) (hXne : X ≠ 0) (htr1 : partialTrace₁ X = 0) (hrk : X.rank = 2)
    (hext : traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X) = kVal d) :
    ∃ (p q : Fin d × Fin d → ℂ) (U : Matrix (Fin d) (Fin d) ℂ),
      U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      IsRotatedRegularPolygon U ∧
      IsMaximallyEntangled p ∧
      IsMaximallyEntangled q ∧
      q = (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ p ∧
      X = (((traceNorm X / 2 : ℝ) : ℂ)) • (pureState p - pureState q) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have htr0 : ∑ idx, hX.eigenvalues idx = 0 := by
    have h := congrArg Complex.re hX.trace_eq_sum_eigenvalues
    have htrX : X.trace = 0 := by rw [← trace_partialTrace₁, htr1, Matrix.trace_zero]
    rw [htrX, Complex.zero_re, Complex.re_sum] at h
    simpa using h.symm
  have hsupp_card : (Finset.univ.filter (fun idx => hX.eigenvalues idx ≠ 0)).card = 2 := by
    let Ue : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := hX.eigenvectorUnitary
    have hspec : X = Ue * diagonal (fun idx => (hX.eigenvalues idx : ℂ)) * Ueᴴ := by
      simpa [Ue, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hX.spectral_theorem
    have hU : Ue ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := hX.eigenvectorUnitary.2
    have h1 : X.rank = (diagonal (fun idx => (hX.eigenvalues idx : ℂ))).rank := by
      conv_lhs => rw [hspec]
      have hdetU : IsUnit Ue.det := isUnit_iff_exists_inv.mpr ⟨Ueᴴ.det, by
        rw [← Matrix.det_mul, unitary_mul_conjTranspose_self hU, Matrix.det_one]⟩
      have hdetUh : IsUnit Ueᴴ.det := isUnit_iff_exists_inv.mpr ⟨Ue.det, by
        rw [← Matrix.det_mul, unitary_conjTranspose_mul_self hU, Matrix.det_one]⟩
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdetUh,
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdetU]
    rw [hrk] at h1
    rw [h1, Matrix.rank_diagonal, Fintype.card_subtype]
    congr 1; ext idx; simp
  have hex_pos : ∃ i, 0 < hX.eigenvalues i := by
    by_contra hall; push Not at hall
    have h0 : ∀ i, hX.eigenvalues i = 0 := by
      intro i; by_contra hne
      have hlt : hX.eigenvalues i < 0 := lt_of_le_of_ne (hall i) hne
      have hsum : ∑ j, hX.eigenvalues j < 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        linarith [Finset.sum_nonpos (s := Finset.univ.erase i) fun j _ => hall j]
      linarith
    exact hXne (hX.eigenvalues_eq_zero_iff.mp (funext h0))
  have hex_neg : ∃ j, hX.eigenvalues j < 0 := by
    by_contra hall; push Not at hall
    have h0 : ∀ i, hX.eigenvalues i = 0 := by
      intro i; by_contra hne
      have hgt : 0 < hX.eigenvalues i := lt_of_le_of_ne (hall i) (Ne.symm hne)
      have hsum : 0 < ∑ j, hX.eigenvalues j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        linarith [Finset.sum_nonneg (s := Finset.univ.erase i) fun j _ => hall j]
      linarith
    exact hXne (hX.eigenvalues_eq_zero_iff.mp (funext h0))
  obtain ⟨i₀, hi₀⟩ := hex_pos
  obtain ⟨j₀, hj₀⟩ := hex_neg
  have hij : i₀ ≠ j₀ := fun h => by subst h; linarith
  have hsupp_eq : Finset.univ.filter (fun idx => hX.eigenvalues idx ≠ 0) = {i₀, j₀} := by
    have hsub : ({i₀, j₀} : Finset _) ⊆ Finset.univ.filter (fun idx => hX.eigenvalues idx ≠ 0) := by
      intro idx hidx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hidx with rfl | rfl <;> linarith
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hij, hsupp_card])).symm
  have hother : ∀ idx, idx ≠ i₀ → idx ≠ j₀ → hX.eigenvalues idx = 0 := by
    intro idx h1 h2
    by_contra hne
    have hmem : idx ∈ Finset.univ.filter (fun k => hX.eigenvalues k ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hne⟩
    rw [hsupp_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    tauto
  have hlam_eq : hX.eigenvalues j₀ = -hX.eigenvalues i₀ := by
    have hsum : ∑ idx, hX.eigenvalues idx = hX.eigenvalues i₀ + hX.eigenvalues j₀ := by
      rw [← Finset.sum_subset (Finset.subset_univ {i₀, j₀})]
      · rw [Finset.sum_pair hij]
      · intro idx _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hother idx hnot.1 hnot.2
    linarith
  set lam : ℝ := hX.eigenvalues i₀
  let p : Fin d × Fin d → ℂ := (hX.eigenvectorBasis i₀).ofLp
  let q : Fin d × Fin d → ℂ := (hX.eigenvectorBasis j₀).ofLp
  have hp_norm : vecNorm p = 1 := hX.eigenvectorBasis.orthonormal.1 i₀
  have hp_ne : p ≠ 0 := by intro h0; rw [h0, vecNorm_eq_zero.mpr rfl] at hp_norm; norm_num at hp_norm
  have hX_eq : X = (lam : ℂ) • (pureState p - pureState q) := by
    conv_lhs => rw [hX.spectral_theorem, Unitary.conjStarAlgAut_apply]
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, pureState, ketBra, vecMulVec_apply, Pi.star_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply]
    rw [← Finset.sum_subset (Finset.subset_univ {i₀, j₀})]
    · rw [Finset.sum_pair hij]
      change (p a) * (lam : ℂ) * star (p b) + (q a) * ((hX.eigenvalues j₀ : ℝ) : ℂ) * star (q b) = _
      rw [hlam_eq, Complex.ofReal_neg]; ring
    · intro idx _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have h0 : hX.eigenvalues idx = 0 := hother idx hnot.1 hnot.2
      change (hX.eigenvectorBasis idx).ofLp a * ((hX.eigenvalues idx : ℝ) : ℂ) *
        star ((hX.eigenvectorBasis idx).ofLp b) = 0
      rw [h0, Complex.ofReal_zero, mul_zero, zero_mul]
  have htn_X : traceNorm X = 2 * lam := by
    rw [traceNorm_of_isHermitian hX]
    rw [← Finset.sum_subset (Finset.subset_univ {i₀, j₀})]
    · rw [Finset.sum_pair hij, hlam_eq, abs_neg, abs_of_pos hi₀]; ring
    · intro idx _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hother idx hnot.1 hnot.2, abs_zero]
  have hmarg : partialTrace₁ (pureState p) = partialTrace₁ (pureState q) := by
    rw [hX_eq, partialTrace₁_smul, partialTrace₁_sub] at htr1
    have hlam_ne : (lam : ℂ) ≠ 0 := by exact_mod_cast hi₀.ne'
    have hsub0 : partialTrace₁ (pureState p) - partialTrace₁ (pureState q) = 0 := by
      have h1 := congrArg (fun M => (lam : ℂ)⁻¹ • M) htr1
      rw [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul, smul_zero] at h1
      exact h1
    exact sub_eq_zero.mp hsub0
  have hGram : (matOfVec p)ᴴ * matOfVec p = (matOfVec q)ᴴ * matOfVec q := by
    have hp := partialTrace₁_pureState_vecOfMat (matOfVec p)
    have hq := partialTrace₁_pureState_vecOfMat (matOfVec q)
    change partialTrace₁ (pureState p) = ((matOfVec p)ᴴ * matOfVec p)ᵀ at hp
    change partialTrace₁ (pureState q) = ((matOfVec q)ᴴ * matOfVec q)ᵀ at hq
    rw [hp, hq] at hmarg
    have h := congrArg Matrix.transpose hmarg
    simpa [Matrix.transpose_transpose] using h
  obtain ⟨U, hU, hUp⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq hGram
  have hUq : (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ p = q := by
    change (U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ vecOfMat (matOfVec p) = vecOfMat (matOfVec q)
    rw [kronecker_mulVec_vecOfMat, Matrix.transpose_one, Matrix.mul_one, hUp]
  have htwo_eq : traceNorm (partialTranspose (pureState p -
      pureState ((U ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ p))) = 2 * tVal d * vecNorm p ^ 2 := by
    have h1 : traceNorm (partialTranspose X) = (d : ℝ) * kVal d * traceNorm X := by
      have htn_pos : 0 < traceNorm X := by rw [htn_X]; linarith
      have := (div_eq_iff (mul_pos hd_pos htn_pos).ne').mp hext
      linarith
    rw [htn_X, hX_eq, partialTranspose_smul, traceNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg hi₀.le, ← hUq, kVal] at h1
    have hdk : (d : ℝ) * (tVal d / (d : ℝ)) = tVal d := mul_div_cancel₀ _ hd_pos.ne'
    rw [hdk] at h1
    rw [hp_norm, one_pow, mul_one]
    nlinarith
  obtain ⟨hpoly, hME_p, hME_q⟩ := two_pure_equality_classification hd hU hp_ne htwo_eq
  rw [hp_norm, Complex.ofReal_one, inv_one, one_smul] at hME_p hME_q
  rw [hUq] at hME_q
  have hhalf : traceNorm X / 2 = lam := by rw [htn_X]; ring
  exact ⟨p, q, U, hU, hpoly, hME_p, hME_q, hUq.symm, by rw [hhalf]; exact hX_eq⟩

/-- **Proposition 3.2 (Unitary maximizer classification for `d ≥ 3`)**: For `d ≥ 3` and any
non-identity unitary `U`, `a(id - Ad_U) = k_d` holds if and only if `σ(U)` is a rotated
regular `d`-gon. -/
theorem unitary_maximizer_classification {d : ℕ} (hd : 3 ≤ d)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hne : adUnitary U ≠ LinearMap.id) :
    transpositionRatio (LinearMap.id - adUnitary U) = kVal d ↔
      IsRotatedRegularPolygon U := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  constructor
  · intro hratio
    obtain ⟨V, θ, hV, hmono, hθ, hUeq⟩ := unitary_diagonalization_sorted hU
    let μ : Fin d → ℂ := fun j => Complex.exp (2 * Complex.I * (θ j : ℂ))
    have hμ : ∀ j, ‖μ j‖ = 1 := fun j => by
      have harg : 2 * Complex.I * (θ j : ℂ) = ((2 * θ j : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      simp only [μ, harg, Complex.norm_exp_ofReal_mul_I]
    let D : Matrix (Fin d) (Fin d) ℂ := diagonal μ
    have hD : D ∈ Matrix.unitaryGroup (Fin d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      ext i j
      simp only [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.one_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp [Complex.conj_mul', hμ i]
      · simp [hij, Ne.symm hij]
    have hne_D : adUnitary D ≠ LinearMap.id := by
      intro hDid
      apply hne
      ext Z i j
      have h1 : adUnitary U Z = V * adUnitary D (Vᴴ * Z * V) * Vᴴ := by
        simp only [adUnitary_apply, hUeq, D, μ, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      have h2 : adUnitary D (Vᴴ * Z * V) = Vᴴ * Z * V := by rw [hDid]; rfl
      rw [h1, h2]
      have h3 : V * (Vᴴ * Z * V) * Vᴴ = Z := by
        calc V * (Vᴴ * Z * V) * Vᴴ = (V * Vᴴ) * Z * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
          _ = Z := by rw [unitary_mul_conjTranspose_self hV, Matrix.one_mul, Matrix.mul_one]
      rw [h3]; rfl
    have hratio_D : transpositionRatio (LinearMap.id - adUnitary D) = kVal d := by
      rw [← hratio, transpositionRatio, transpositionRatio, hUeq,
        diamondNorm_transpose_id_sub_adUnitary_conj hd1 hV hD,
        diamondNorm_id_sub_adUnitary_conj hd1 hV hD]
    -- Show ν < 1 because D is non-scalar
    obtain ⟨⟨hnu_nn, hnu_le1⟩, ⟨p₀, hp₀_nn, hp₀_sum, hp₀_att⟩, hnu_min⟩ :=
      exists_simplex_attaining_nuVal hd1 hμ
    have hnu_lt1 : nuVal μ < 1 := by
      have hdn_pos : 0 < diamondNorm (LinearMap.id - adUnitary D) :=
        diamondNorm_pos_of_ne_zero hd1 (id_sub_isHPTA_of_isCPTP (adUnitary_isCPTP hD)).1
          (sub_ne_zero.mpr hne_D.symm)
      rw [diamondNorm_id_sub_adUnitary hd1 (one_mem _) hμ (by simp [D])] at hdn_pos
      have hsq_pos : 0 < 1 - nuVal μ ^ 2 := by
        by_contra hle; push Not at hle
        rw [Real.sqrt_eq_zero_of_nonpos hle, mul_zero] at hdn_pos
        linarith
      nlinarith
    have hdn_D : diamondNorm (LinearMap.id - adUnitary D) = 2 * Real.sqrt (1 - nuVal μ ^ 2) :=
      diamondNorm_id_sub_adUnitary hd1 (one_mem _) hμ (by simp [D])
    -- Pick a pure state a maximizing ‖Θ_d ∘ (id - Ad_D)‖_◇
    have hHP' := comp_isHermiticityPreserving (transposeMap_isHermiticityPreserving d)
      (id_sub_isHPTA_of_isCPTP (adUnitary_isCPTP hD)).1
    obtain ⟨a, ha_norm, ha_max⟩ := exists_pureState_diamondNorm hd1 hHP'
    have ha_ne : a ≠ 0 := by intro h0; rw [h0, vecNorm_eq_zero.mpr rfl] at ha_norm; norm_num at ha_norm
    let X := pureState a - pureState ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a)
    have hact : ampliate (LinearMap.id - adUnitary D) d (pureState a) = X := by
      have ha : ampliate (LinearMap.id - adUnitary D) d (pureState a) =
          pureState a - ampliate (adUnitary D) d (pureState a) := by
        ext ⟨i, j⟩ ⟨k, l⟩; rfl
      rw [ha, ampliate_adUnitary,
        show (Dᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) = (D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ by
          rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one],
        pureState_mulVec_conj]
    have hX_pt : traceNorm (partialTranspose X) =
        (d : ℝ) * kVal d * diamondNorm (LinearMap.id - adUnitary D) := by
      have hdn_pos : 0 < diamondNorm (LinearMap.id - adUnitary D) :=
        diamondNorm_pos_of_ne_zero hd1 (id_sub_isHPTA_of_isCPTP (adUnitary_isCPTP hD)).1
          (sub_ne_zero.mpr hne_D.symm)
      rw [ampliate_comp, LinearMap.comp_apply, ampliate_transposeMap, hact] at ha_max
      rw [ha_max]
      have h1 := (div_eq_iff (mul_pos hd_pos hdn_pos).ne').mp hratio_D
      linarith
    by_cases hnu0 : nuVal μ = 0
    · -- Case ν = 0: equality holds directly in (3.1)!
      rw [hdn_D, hnu0] at hX_pt
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one,
        mul_one] at hX_pt
      have hdk : (d : ℝ) * kVal d = tVal d := by
        rw [kVal]; exact mul_div_cancel₀ _ hd_pos.ne'
      have heq31 : traceNorm (partialTranspose X) = 2 * tVal d * vecNorm a ^ 2 := by
        rw [hX_pt, ha_norm, one_pow, mul_one, hdk]; ring
      obtain ⟨hpoly_D, _, _⟩ := two_pure_equality_classification hd hD ha_ne heq31
      rcases hpoly_D with ⟨φ, W, hW, hDeq⟩
      have hVW : V * W ∈ Matrix.unitaryGroup (Fin d) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul]
        calc Wᴴ * Vᴴ * (V * W) = Wᴴ * (Vᴴ * V) * W := by simp only [Matrix.mul_assoc]
          _ = 1 := by
                rw [unitary_conjTranspose_mul_self hV, Matrix.mul_one,
                  unitary_conjTranspose_mul_self hW]
      refine ⟨φ, V * W, hVW, ?_⟩
      rw [hUeq]
      change V * D * Vᴴ = _
      rw [hDeq, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    · -- Case ν > 0: derive contradiction!
      exfalso
      have hnu_pos : 0 < nuVal μ := lt_of_le_of_ne hnu_nn (Ne.symm hnu0)
      have hX_h : X.IsHermitian :=
        (pureState_posSemidef _).isHermitian.sub (pureState_posSemidef _).isHermitian
      have hX_tr1 : partialTrace₁ X = 0 := by
        rw [← hact]
        exact partialTrace₁_ampliate_of_isTraceAnnihilating
          (id_sub_isHPTA_of_isCPTP (adUnitary_isCPTP hD)).2 _
      have hX_rk_le : X.rank ≤ 2 := rank_pureState_sub_pureState_le_two _ _
      have hX_tn_le : traceNorm X ≤ diamondNorm (LinearMap.id - adUnitary D) := by
        have h := traceNorm_ampliate_le_diamondNorm hd1 hd1
          (id_sub_isHPTA_of_isCPTP (adUnitary_isCPTP hD)).1 (pureState a)
        rwa [hact, traceNorm_pureState, ha_norm, one_pow, mul_one] at h
      have hX_bound := traceNorm_partialTranspose_rankTwo_le hd1 hX_h hX_tr1 hX_rk_le
      have hk_pos : 0 < kVal d := kVal_pos hd2
      have hX_tn_eq : traceNorm X = diamondNorm (LinearMap.id - adUnitary D) := by
        nlinarith [mul_pos hd_pos hk_pos]
      have hX_tn_pos : 0 < traceNorm X := by
        rw [hX_tn_eq, hdn_D]
        have : 0 < 1 - nuVal μ ^ 2 := by nlinarith
        positivity
      have hX_ne : X ≠ 0 := by
        intro h0; rw [h0, traceNorm_zero] at hX_tn_pos; linarith
      have hX_rk : X.rank = 2 := by
        -- Nonzero trace-zero Hermitian matrix has rank ≥ 2
        have htr0 : ∑ idx, hX_h.eigenvalues idx = 0 := by
          have h := congrArg Complex.re hX_h.trace_eq_sum_eigenvalues
          have htrX : X.trace = 0 := by rw [← trace_partialTrace₁, hX_tr1, Matrix.trace_zero]
          rw [htrX, Complex.zero_re, Complex.re_sum] at h
          simpa using h.symm
        have hex_pos : ∃ i, 0 < hX_h.eigenvalues i := by
          by_contra hall; push Not at hall
          have h0 : ∀ i, hX_h.eigenvalues i = 0 := by
            intro i; by_contra hne
            have hlt : hX_h.eigenvalues i < 0 := lt_of_le_of_ne (hall i) hne
            have hsum : ∑ j, hX_h.eigenvalues j < 0 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
              linarith [Finset.sum_nonpos (s := Finset.univ.erase i) fun j _ => hall j]
            linarith
          exact hX_ne (hX_h.eigenvalues_eq_zero_iff.mp (funext h0))
        have hex_neg : ∃ j, hX_h.eigenvalues j < 0 := by
          by_contra hall; push Not at hall
          have h0 : ∀ i, hX_h.eigenvalues i = 0 := by
            intro i; by_contra hne
            have hgt : 0 < hX_h.eigenvalues i := lt_of_le_of_ne (hall i) (Ne.symm hne)
            have hsum : 0 < ∑ j, hX_h.eigenvalues j := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
              linarith [Finset.sum_nonneg (s := Finset.univ.erase i) fun j _ => hall j]
            linarith
          exact hX_ne (hX_h.eigenvalues_eq_zero_iff.mp (funext h0))
        obtain ⟨i₀, hi₀⟩ := hex_pos
        obtain ⟨j₀, hj₀⟩ := hex_neg
        have hij : i₀ ≠ j₀ := fun h => by subst h; linarith
        let Ue : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := hX_h.eigenvectorUnitary
        have hspec : X = Ue * diagonal (fun idx => (hX_h.eigenvalues idx : ℂ)) * Ueᴴ := by
          simpa [Ue, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
            hX_h.spectral_theorem
        have hUe : Ue ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := hX_h.eigenvectorUnitary.2
        have hrk_eq : X.rank = (Finset.univ.filter (fun idx => hX_h.eigenvalues idx ≠ 0)).card := by
          have h1 : X.rank = (diagonal (fun idx => (hX_h.eigenvalues idx : ℂ))).rank := by
            conv_lhs => rw [hspec]
            have hdetU : IsUnit Ue.det := isUnit_iff_exists_inv.mpr ⟨Ueᴴ.det, by
              rw [← Matrix.det_mul, unitary_mul_conjTranspose_self hUe, Matrix.det_one]⟩
            have hdetUh : IsUnit Ueᴴ.det := isUnit_iff_exists_inv.mpr ⟨Ue.det, by
              rw [← Matrix.det_mul, unitary_conjTranspose_mul_self hUe, Matrix.det_one]⟩
            rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdetUh,
              Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdetU]
          rw [h1, Matrix.rank_diagonal, Fintype.card_subtype]
          congr 1; ext idx; simp
        have hge : 2 ≤ X.rank := by
          rw [hrk_eq, ← Finset.card_pair hij]
          refine Finset.card_le_card fun idx hidx => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hidx with rfl | rfl <;> linarith
        omega
      have hX_ext : traceNorm (partialTranspose X) / ((d : ℝ) * traceNorm X) = kVal d := by
        rw [hX_pt, ← hX_tn_eq]
        field_simp [hd_pos.ne', hX_tn_pos.ne']
      obtain ⟨p, q, U', _, _, hME_p, hME_q, _, hX_pq⟩ :=
        rankTwo_extremizer_classification hd hX_h hX_ne hX_tr1 hX_rk hX_ext
      -- Step A: Show every slice norm x_j = vecNorm (fun k => a (j, k)) is strictly positive.
      have hp_orth_q : star q ⬝ᵥ p = 0 := by
        have htn_pq : traceNorm (pureState p - pureState q) = 2 := by
          have h1 := congrArg traceNorm hX_pq
          rw [traceNorm_smul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith : 0 ≤ traceNorm X / 2)] at h1
          nlinarith
        have h2 := traceNorm_pure_sub_pure hME_p.1 hME_q.1
        change traceNorm (pureState p - pureState q) = _ at h2
        rw [htn_pq] at h2
        have hsq : Real.sqrt (1 - ‖star p ⬝ᵥ q‖ ^ 2) = 1 := by linarith
        have hnorm0 : ‖star p ⬝ᵥ q‖ ^ 2 = 0 := by
          have h3 : 1 - ‖star p ⬝ᵥ q‖ ^ 2 = 1 := by
            have := congrArg (fun r : ℝ => r ^ 2) hsq
            rw [Real.sq_sqrt (by
              have hcs := norm_star_dotProduct_le p q
              rw [hME_p.1, hME_q.1, mul_one] at hcs
              nlinarith [norm_nonneg (star p ⬝ᵥ q)])] at this
            simpa using this
          linarith
        have hpq0 : star p ⬝ᵥ q = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
        have hstar : star q ⬝ᵥ p = star (star p ⬝ᵥ q) := by
          simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hstar, hpq0, star_zero]
      have hstar_sq : ∀ {α : Type} [Fintype α] (v : α → ℂ),
          star v ⬝ᵥ v = ((vecNorm v ^ 2 : ℝ) : ℂ) := fun v => by
        rw [vecNorm_sq, Complex.ofReal_sum]
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun idx _ => by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      have hps_mul : ∀ (v w : Fin d × Fin d → ℂ), pureState v *ᵥ w = (star v ⬝ᵥ w) • v := by
        intro v w; ext idx
        simp only [mulVec, dotProduct, pureState, ketBra, vecMulVec_apply, Pi.smul_apply,
          smul_eq_mul, Pi.star_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hXp : X *ᵥ p = ((traceNorm X / 2 : ℝ) : ℂ) • p := by
        conv_lhs => rw [hX_pq]
        rw [Matrix.smul_mulVec, Matrix.sub_mulVec, hps_mul, hps_mul, hp_orth_q, zero_smul,
          sub_zero]
        have hpp : star p ⬝ᵥ p = 1 := by
          rw [hstar_sq p, hME_p.1, one_pow, Complex.ofReal_one]
        rw [hpp, one_smul]
      have hx_pos : ∀ j : Fin d, 0 < vecNorm (fun k => a (j, k)) := by
        intro j
        by_contra hle0
        have hslice0 : (fun k => a (j, k)) = 0 :=
          vecNorm_eq_zero.mp (le_antisymm (not_lt.mp hle0) (vecNorm_nonneg _))
        have hDa_j : ∀ k : Fin d, ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) (j, k) = 0 := by
          intro k
          have hmul : ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) (j, k) = μ j * a (j, k) := by
            simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, D,
              Matrix.diagonal_apply, Matrix.one_apply]
            have h1 : ∀ x : Fin d, ∑ y : Fin d,
                (if j = x then μ j else 0) * (if k = y then (1 : ℂ) else 0) * a (x, y) =
                if x = j then μ j * a (j, k) else 0 := by
              intro x; by_cases hx : x = j
              · subst hx; simp [mul_ite, ite_mul]
              · have hne : j ≠ x := Ne.symm hx; simp [hx, hne]
            simp_rw [h1]; simp
          rw [hmul, congrFun hslice0 k, Pi.zero_apply, mul_zero]
        have hp_j0 : ∀ k : Fin d, p (j, k) = 0 := by
          intro k
          have h1 := congrFun hXp (j, k)
          simp only [Pi.smul_apply, smul_eq_mul] at h1
          have hXpk : (X *ᵥ p) (j, k) = 0 := by
            rw [show X = pureState a - pureState ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) from rfl,
              Matrix.sub_mulVec, Pi.sub_apply, hps_mul, hps_mul, Pi.smul_apply, Pi.smul_apply,
              smul_eq_mul, smul_eq_mul, congrFun hslice0 k, Pi.zero_apply, hDa_j k, mul_zero,
              mul_zero, sub_self]
          rw [hXpk] at h1
          have hc_ne : ((traceNorm X / 2 : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast (show traceNorm X / 2 ≠ 0 by linarith)
          exact (mul_eq_zero.mp h1.symm).resolve_left hc_ne
        -- Contradicts maximal entanglement of p: √d • matOfVec p is unitary, so row j cannot vanish.
        let Mp : Matrix (Fin d) (Fin d) ℂ := matOfVec p
        have hMp_gram : Mpᴴ * Mp = (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
          ext k l
          have hpt := congrFun (congrFun hME_p.2 l) k
          simp only [partialTrace₁, pureState, ketBra, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul] at hpt
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Mp, matOfVec,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          have hswap : (if k = l then (1 : ℂ) else 0) = if l = k then 1 else 0 := by
            by_cases h : k = l <;> simp [h, eq_comm]
          rw [hswap, ← hpt]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        let Wp : Matrix (Fin d) (Fin d) ℂ := ((Real.sqrt (d : ℝ) : ℝ) : ℂ) • Mp
        have hWp_u : Wp ∈ Matrix.unitaryGroup (Fin d) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, hMp_gram, smul_smul]
          have hfac : star ((Real.sqrt (d : ℝ) : ℝ) : ℂ) * ((Real.sqrt (d : ℝ) : ℝ) : ℂ) *
              (((d : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
              Real.mul_self_sqrt hd_pos.le, mul_inv_cancel₀ hd_pos.ne', Complex.ofReal_one]
          rw [hfac, one_smul]
        have hrow := congrFun (congrFun (unitary_mul_conjTranspose_self hWp_u) j) j
        simp only [Wp, Matrix.mul_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, Mp,
          matOfVec, smul_eq_mul, hp_j0, mul_zero, zero_mul, Finset.sum_const_zero,
          Matrix.one_apply_eq] at hrow
        exact zero_ne_one hrow
      -- Step B: Rotate μ by z₀ / ν so all μ' j satisfy Re(μ' j) ≥ ν, then force Re(μ' j) = ν.
      let x : Fin d → ℝ := fun j => vecNorm (fun k => a (j, k))
      have hx_sum : ∑ j : Fin d, x j ^ 2 = 1 := by
        have h := vecNorm_sq a
        rw [ha_norm, one_pow, Fintype.sum_prod_type] at h
        rw [h]
        refine Finset.sum_congr rfl fun j _ => vecNorm_sq _
      have hinner_a : star a ⬝ᵥ ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) =
          ∑ j : Fin d, ((x j ^ 2 : ℝ) : ℂ) * μ j := by
        simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmul : ∀ k : Fin d, ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) (j, k) =
            μ j * a (j, k) := by
          intro k
          simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, D,
            Matrix.diagonal_apply, Matrix.one_apply]
          have h1 : ∀ r : Fin d, ∑ y : Fin d,
              (if j = r then μ j else 0) * (if k = y then (1 : ℂ) else 0) * a (r, y) =
              if r = j then μ j * a (j, k) else 0 := by
            intro r; by_cases hr : r = j
            · subst hr; simp [mul_ite, ite_mul]
            · have hne : j ≠ r := Ne.symm hr; simp [hr, hne]
          simp_rw [h1]; simp
        simp_rw [hmul]
        have hsum_k : ∑ k : Fin d, star (a (j, k)) * (μ j * a (j, k)) =
            (∑ k : Fin d, star (a (j, k)) * a (j, k)) * μ j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum_k]
        congr 1
        exact hstar_sq (fun k => a (j, k))
      have hDa_norm : vecNorm ((D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ a) = 1 := by
        have hDKr : (D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
            unitary_conjTranspose_mul_self hD, Matrix.one_mul, Matrix.one_kronecker_one]
        rw [vecNorm_unitary_mulVec hDKr, ha_norm]
      have hx_norm_eq : ‖∑ j : Fin d, ((x j ^ 2 : ℝ) : ℂ) * μ j‖ = nuVal μ := by
        have htn := traceNorm_pure_sub_pure ha_norm hDa_norm
        change traceNorm X = _ at htn
        rw [hinner_a, hX_tn_eq, hdn_D] at htn
        have hsq : 1 - ‖∑ j : Fin d, ((x j ^ 2 : ℝ) : ℂ) * μ j‖ ^ 2 = 1 - nuVal μ ^ 2 := by
          have h1 : Real.sqrt (1 - ‖∑ j : Fin d, ((x j ^ 2 : ℝ) : ℂ) * μ j‖ ^ 2) =
              Real.sqrt (1 - nuVal μ ^ 2) := by linarith
          have h2 := congrArg (fun r : ℝ => r ^ 2) h1
          have hle1 : ‖∑ j : Fin d, ((x j ^ 2 : ℝ) : ℂ) * μ j‖ ≤ 1 := by
            calc ‖∑ j : Fin d, ((x j ^ 2 : ℝ) : ℂ) * μ j‖
                ≤ ∑ j : Fin d, ‖((x j ^ 2 : ℝ) : ℂ) * μ j‖ := norm_sum_le _ _
              _ = ∑ j : Fin d, x j ^ 2 := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hμ j,
                      mul_one]
              _ = 1 := hx_sum
          rw [Real.sq_sqrt (by nlinarith [norm_nonneg (∑ j : Fin d, ((x j ^ 2 : ℝ) : ℂ) * μ j)]),
            Real.sq_sqrt (by nlinarith)] at h2
          exact h2
        exact (sq_eq_sq₀ (norm_nonneg _) hnu_nn).mp (by linarith)
      let z₀ : ℂ := ∑ j : Fin d, (p₀ j : ℂ) * μ j
      let w : ℂ := z₀ / (nuVal μ : ℂ)
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_div, hp₀_att, Complex.norm_real, Real.norm_of_nonneg hnu_nn, div_self hnu_pos.ne']
      let μ' : Fin d → ℂ := fun j => star w * μ j
      have hμ'_norm : ∀ j : Fin d, ‖μ' j‖ = 1 := fun j => by
        rw [norm_mul, norm_star, hw_norm, one_mul, hμ j]
      have hμ'_p₀ : ∑ j : Fin d, (p₀ j : ℂ) * μ' j = (nuVal μ : ℂ) := by
        have h1 : ∑ j : Fin d, (p₀ j : ℂ) * μ' j = star w * z₀ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp only [μ']; ring
        rw [h1]
        have hnu_c : (nuVal μ : ℂ) ≠ 0 := by exact_mod_cast hnu_pos.ne'
        have hz₀_sq : star z₀ * z₀ = ((nuVal μ : ℝ) : ℂ) ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul', hp₀_att]
        simp only [w, star_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.star_def, div_mul_eq_mul_div, hz₀_sq, sq, mul_div_cancel_right₀ _ hnu_c]
      have hμ'_re_ge : ∀ j₀ : Fin d, nuVal μ ≤ (μ' j₀).re := by
        intro j₀
        by_contra hlt; push Not at hlt
        let δ : ℝ := nuVal μ - (μ' j₀).re
        have hδ : 0 < δ := by linarith
        let C : ℝ := ((μ' j₀).re - nuVal μ) ^ 2 + (μ' j₀).im ^ 2
        have hC : 0 ≤ C := by positivity
        let t : ℝ := min 1 (nuVal μ * δ / (C + 1))
        have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
        have ht_le1 : t ≤ 1 := min_le_left _ _
        let q : Fin d → ℝ := fun j => (1 - t) * p₀ j + if j = j₀ then t else 0
        have hq_nn : ∀ j, 0 ≤ q j := fun j => by
          simp only [q]
          have h1 : 0 ≤ (1 - t) * p₀ j := mul_nonneg (by linarith) (hp₀_nn j)
          split_ifs <;> linarith
        have hq_sum : ∑ j : Fin d, q j = 1 := by
          simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, hp₀_sum, mul_one,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        have hmin := hnu_min q hq_nn hq_sum
        have hrot : ‖∑ j : Fin d, (q j : ℂ) * μ' j‖ = ‖∑ j : Fin d, (q j : ℂ) * μ j‖ := by
          have h1 : ∑ j : Fin d, (q j : ℂ) * μ' j = star w * ∑ j : Fin d, (q j : ℂ) * μ j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp only [μ']; ring
          rw [h1, norm_mul, norm_star, hw_norm, one_mul]
        have hcomb : ∑ j : Fin d, (q j : ℂ) * μ' j =
            (((1 - t) * nuVal μ : ℝ) : ℂ) + (t : ℂ) * μ' j₀ := by
          have h1 : ∑ j : Fin d, (q j : ℂ) * μ' j =
              ((1 - t : ℝ) : ℂ) * (∑ j : Fin d, (p₀ j : ℂ) * μ' j) + (t : ℂ) * μ' j₀ := by
            calc ∑ j : Fin d, (q j : ℂ) * μ' j
                = ∑ j : Fin d, (((1 - t : ℝ) : ℂ) * ((p₀ j : ℂ) * μ' j) +
                    if j = j₀ then (t : ℂ) * μ' j else 0) := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    simp only [q, Complex.ofReal_add, Complex.ofReal_mul]
                    split_ifs <;> simp <;> ring
              _ = _ := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
                    simp
          rw [h1, hμ'_p₀, Complex.ofReal_mul]
        have hsq_ge : nuVal μ ^ 2 ≤ ‖(((1 - t) * nuVal μ : ℝ) : ℂ) + (t : ℂ) * μ' j₀‖ ^ 2 := by
          rw [← hcomb, hrot]
          exact pow_le_pow_left₀ hnu_nn hmin 2
        have hnsq : ‖(((1 - t) * nuVal μ : ℝ) : ℂ) + (t : ℂ) * μ' j₀‖ ^ 2 =
            ((1 - t) * nuVal μ + t * (μ' j₀).re) ^ 2 + (t * (μ' j₀).im) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, zero_add, add_zero]
          ring
        rw [hnsq] at hsq_ge
        have hexp : ((1 - t) * nuVal μ + t * (μ' j₀).re) ^ 2 + (t * (μ' j₀).im) ^ 2 -
            nuVal μ ^ 2 = t * (t * C - 2 * nuVal μ * δ) := by
          simp only [C, δ]; ring
        have hpos_rhs : 0 ≤ t * C - 2 * nuVal μ * δ := by
          have : 0 ≤ t * (t * C - 2 * nuVal μ * δ) := by linarith
          exact nonneg_of_mul_nonneg_right this ht_pos
        have htC : t * C < nuVal μ * δ := by
          have hle : t ≤ nuVal μ * δ / (C + 1) := min_le_right _ _
          have h1 : t * C ≤ (nuVal μ * δ / (C + 1)) * C := mul_le_mul_of_nonneg_right hle hC
          have h2 : (nuVal μ * δ / (C + 1)) * C < nuVal μ * δ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < C + 1)]
            have := mul_pos hnu_pos hδ
            nlinarith only [this, hC]
          linarith only [h1, h2]
        have := mul_pos hnu_pos hδ
        linarith only [hpos_rhs, htC, this]
      have hμ'_re_eq : ∀ j : Fin d, (μ' j).re = nuVal μ := by
        have hrot_x : ‖∑ j : Fin d, ((x j ^ 2 : ℝ) : ℂ) * μ' j‖ = nuVal μ := by
          have h1 : ∑ j : Fin d, ((x j ^ 2 : ℝ) : ℂ) * μ' j =
              star w * ∑ j : Fin d, ((x j ^ 2 : ℝ) : ℂ) * μ j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp only [μ']; ring
          rw [h1, norm_mul, norm_star, hw_norm, one_mul, hx_norm_eq]
        have hre_le : (∑ j : Fin d, ((x j ^ 2 : ℝ) : ℂ) * μ' j).re ≤ nuVal μ := by
          rw [← hrot_x]; exact Complex.re_le_norm _
        have hre_eq : (∑ j : Fin d, ((x j ^ 2 : ℝ) : ℂ) * μ' j).re =
            ∑ j : Fin d, x j ^ 2 * (μ' j).re := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => by
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hsum_zero : ∑ j : Fin d, x j ^ 2 * ((μ' j).re - nuVal μ) = 0 := by
          have hge0 : 0 ≤ ∑ j : Fin d, x j ^ 2 * ((μ' j).re - nuVal μ) :=
            Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (by linarith [hμ'_re_ge j])
          have hrew : ∑ j : Fin d, x j ^ 2 * ((μ' j).re - nuVal μ) =
              (∑ j : Fin d, x j ^ 2 * (μ' j).re) - nuVal μ := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx_sum, one_mul]
          linarith
        intro j
        have hterm0 : x j ^ 2 * ((μ' j).re - nuVal μ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
            mul_nonneg (sq_nonneg _) (by linarith [hμ'_re_ge i])).mp hsum_zero j (Finset.mem_univ j)
        have hxj_pos : 0 < x j ^ 2 := sq_pos_of_pos (hx_pos j)
        have hdiff0 : (μ' j).re - nuVal μ = 0 := (mul_eq_zero.mp hterm0).resolve_left hxj_pos.ne'
        linarith
      -- Step C: Every μ' j has Im(μ' j) = ±√(1 - ν^2), so Σ_sin is rank-2 bipartite with λ_max ≤ (d/2) √(1 - ν^2).
      let r : ℝ := Real.sqrt (1 - nuVal μ ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith only [hnu_nn, hnu_lt1])
      have hμ'_im : ∀ j : Fin d, (μ' j).im = r ∨ (μ' j).im = -r := by
        intro j
        have hnsq : (μ' j).re ^ 2 + (μ' j).im ^ 2 = 1 := by
          have h := Complex.normSq_eq_norm_sq (μ' j)
          rw [hμ'_norm j, one_pow, Complex.normSq_apply] at h
          linarith only [h]
        rw [hμ'_re_eq j] at hnsq
        have him_sq : (μ' j).im ^ 2 = r ^ 2 := by
          rw [Real.sq_sqrt (by nlinarith only [hnu_nn, hnu_lt1])]; linarith only [hnsq]
        exact sq_eq_sq_iff_eq_or_eq_neg.mp him_sq
      have hsin_eq : ∀ i j : Fin d, |Real.sin (θ j - θ i)| =
          if (0 ≤ (μ' i).im ↔ 0 ≤ (μ' j).im) then 0 else r := by
        intro i j
        have hnorm_diff : ‖μ j - μ i‖ = 2 * |Real.sin (θ j - θ i)| := by
          have h1 : μ j - μ i = -(((1 : ℂ) - Complex.exp (2 * Complex.I * ((θ j - θ i : ℝ) : ℂ))) * μ i) := by
            simp only [μ, sub_mul, one_mul, ← Complex.exp_add]
            have h2 : 2 * Complex.I * ((θ j - θ i : ℝ) : ℂ) + 2 * Complex.I * (θ i : ℂ) =
                2 * Complex.I * (θ j : ℂ) := by push_cast; ring
            rw [h2]; ring
          rw [h1, norm_neg, norm_mul, hμ i, mul_one, norm_one_sub_exp_two_mul_I]
        have hnorm_diff' : ‖μ' j - μ' i‖ = ‖μ j - μ i‖ := by
          have h1 : μ' j - μ' i = star w * (μ j - μ i) := by simp only [μ']; ring
          rw [h1, norm_mul, norm_star, hw_norm, one_mul]
        have hnorm_im : ‖μ' j - μ' i‖ = |(μ' j).im - (μ' i).im| := by
          have hsq : ‖μ' j - μ' i‖ ^ 2 = ((μ' j).im - (μ' i).im) ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
              hμ'_re_eq j, hμ'_re_eq i, sub_self, zero_mul, zero_add, sq]
          rw [← sq_abs ((μ' j).im - (μ' i).im)] at hsq
          exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
        have h2sin : 2 * |Real.sin (θ j - θ i)| = |(μ' j).im - (μ' i).im| := by
          rw [← hnorm_diff, ← hnorm_diff', hnorm_im]
        rcases hμ'_im i with hi | hi <;> rcases hμ'_im j with hj | hj
        · simp only [hi, hj, hr_pos.le, iff_self, ↓reduceIte, sub_self, abs_zero] at h2sin ⊢
          linarith
        · have hnot : ¬ (0 ≤ r ↔ 0 ≤ -r) := by simp [hr_pos.le, show ¬ (0 ≤ -r) by linarith]
          simp only [hi, hj, hnot, ↓reduceIte] at h2sin ⊢
          have habs : |-r - r| = 2 * r := by
            rw [show -r - r = -(2 * r) by ring, abs_neg, abs_of_pos (by linarith)]
          linarith
        · have hnot : ¬ (0 ≤ -r ↔ 0 ≤ r) := by simp [hr_pos.le, show ¬ (0 ≤ -r) by linarith]
          simp only [hi, hj, hnot, ↓reduceIte] at h2sin ⊢
          have habs : |r - -r| = 2 * r := by
            rw [show r - -r = 2 * r by ring, abs_of_pos (by linarith)]
          linarith
        · simp only [hi, hj, iff_self, ↓reduceIte, sub_self, abs_zero] at h2sin ⊢
          linarith
      let _ : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
      obtain ⟨y, hy_nn, hy_sum, hy_lam⟩ := exists_nonneg_unit_rayleigh_sigmaSin hd1 θ
      let Spos : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => 0 ≤ (μ' j).im)
      let Sneg : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => ¬ 0 ≤ (μ' j).im)
      have hdisj : Disjoint Spos Sneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : Spos ∪ Sneg = Finset.univ := Finset.filter_union_filter_not_eq _ _
      have hlam_split : lambdaMaxHerm (sigmaSin_isHermitian θ) =
          2 * r * (∑ i ∈ Spos, y i) * (∑ j ∈ Sneg, y j) := by
        rw [← hy_lam]
        have hrewrite : ∑ i : Fin d, ∑ j : Fin d, y i * y j * |Real.sin (θ j - θ i)| =
            (∑ i ∈ Spos, ∑ j ∈ Sneg, r * (y i * y j)) +
            (∑ i ∈ Sneg, ∑ j ∈ Spos, r * (y i * y j)) := by
          rw [← hunion, Finset.sum_union hdisj]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : 0 ≤ (μ' i).im := (Finset.mem_filter.mp hi).2
            rw [Finset.sum_union hdisj]
            have h0 : ∑ j ∈ Spos, y i * y j * |Real.sin (θ j - θ i)| = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have hj' : 0 ≤ (μ' j).im := (Finset.mem_filter.mp hj).2
                rw [hsin_eq i j]; simp [hi', hj']
            rw [h0, zero_add]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : ¬ 0 ≤ (μ' j).im := (Finset.mem_filter.mp hj).2
            rw [hsin_eq i j]; simp only [hi', hj', iff_false, not_true_eq_false, ↓reduceIte]; ring
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : ¬ 0 ≤ (μ' i).im := (Finset.mem_filter.mp hi).2
            rw [Finset.sum_union hdisj]
            have h0 : ∑ j ∈ Sneg, y i * y j * |Real.sin (θ j - θ i)| = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have hj' : ¬ 0 ≤ (μ' j).im := (Finset.mem_filter.mp hj).2
                rw [hsin_eq i j]; simp [hi', hj']
            rw [h0, add_zero]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : 0 ≤ (μ' j).im := (Finset.mem_filter.mp hj).2
            rw [hsin_eq i j]; simp only [hi', hj', iff_true, ↓reduceIte]; ring
        rw [hrewrite]
        have hfact1 : ∑ i ∈ Spos, ∑ j ∈ Sneg, r * (y i * y j) =
            r * (∑ i ∈ Spos, y i) * (∑ j ∈ Sneg, y j) := by
          rw [mul_assoc, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
        have hfact2 : ∑ i ∈ Sneg, ∑ j ∈ Spos, r * (y i * y j) =
            r * (∑ i ∈ Spos, y i) * (∑ j ∈ Sneg, y j) := by
          rw [Finset.sum_comm]
          rw [mul_assoc, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hfact1, hfact2]; ring
      have hcs_pos : (∑ i ∈ Spos, y i) ^ 2 ≤ (Spos.card : ℝ) * ∑ i ∈ Spos, y i ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Spos) (f := y)
      have hcs_neg : (∑ j ∈ Sneg, y j) ^ 2 ≤ (Sneg.card : ℝ) * ∑ j ∈ Sneg, y j ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Sneg) (f := y)
      have hcard_sum : (Spos.card : ℝ) + (Sneg.card : ℝ) = (d : ℝ) := by
        have h := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin] at h
        exact_mod_cast h.symm
      have hsq_sum : (∑ i ∈ Spos, y i ^ 2) + (∑ j ∈ Sneg, y j ^ 2) = 1 := by
        rw [← Finset.sum_union hdisj, hunion, hy_sum]
      have hprod_le : (∑ i ∈ Spos, y i) * (∑ j ∈ Sneg, y j) ≤ (d : ℝ) / 4 := by
        have hP_nn : 0 ≤ ∑ i ∈ Spos, y i := Finset.sum_nonneg fun i _ => hy_nn i
        have hN_nn : 0 ≤ ∑ j ∈ Sneg, y j := Finset.sum_nonneg fun j _ => hy_nn j
        have hsq_prod : ((∑ i ∈ Spos, y i) * (∑ j ∈ Sneg, y j)) ^ 2 ≤ ((d : ℝ) / 4) ^ 2 := by
          rw [mul_pow]
          have h1 : (∑ i ∈ Spos, y i) ^ 2 * (∑ j ∈ Sneg, y j) ^ 2 ≤
              ((Spos.card : ℝ) * (Sneg.card : ℝ)) *
                ((∑ i ∈ Spos, y i ^ 2) * (∑ j ∈ Sneg, y j ^ 2)) := by
            have hmul := mul_le_mul hcs_pos hcs_neg (sq_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            linarith
          have h2 : (Spos.card : ℝ) * (Sneg.card : ℝ) ≤ (d : ℝ) ^ 2 / 4 := by
            nlinarith only [hcard_sum, sq_nonneg ((Spos.card : ℝ) - (Sneg.card : ℝ))]
          have h3 : (∑ i ∈ Spos, y i ^ 2) * (∑ j ∈ Sneg, y j ^ 2) ≤ 1 / 4 := by
            nlinarith only [hsq_sum, sq_nonneg ((∑ i ∈ Spos, y i ^ 2) - (∑ j ∈ Sneg, y j ^ 2))]
          have h4 : ((Spos.card : ℝ) * (Sneg.card : ℝ)) *
              ((∑ i ∈ Spos, y i ^ 2) * (∑ j ∈ Sneg, y j ^ 2)) ≤ ((d : ℝ) ^ 2 / 4) * (1 / 4) :=
            mul_le_mul h2 h3
              (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _))
              (by positivity)
          linarith only [h1, h4, show ((d : ℝ) ^ 2 / 4) * (1 / 4) = ((d : ℝ) / 4) ^ 2 by ring]
        nlinarith only [hsq_prod, mul_nonneg hP_nn hN_nn, hd_pos]
      have hlam_le : lambdaMaxHerm (sigmaSin_isHermitian θ) ≤ (d : ℝ) / 2 * r := by
        rw [hlam_split]
        have := mul_le_mul_of_nonneg_left hprod_le (show 0 ≤ 2 * r by linarith)
        linarith
      have hdn_t_D : diamondNorm (transposeMap d ∘ₗ (LinearMap.id - adUnitary D)) =
          2 * lambdaMaxHerm (sigmaSin_isHermitian θ) :=
        diamondNorm_transpose_id_sub_adUnitary hd1 (one_mem _) (by simp [D, μ])
      have hratio_le_half : transpositionRatio (LinearMap.id - adUnitary D) ≤ 1 / 2 := by
        rw [transpositionRatio, hdn_t_D, hdn_D]
        change 2 * lambdaMaxHerm (sigmaSin_isHermitian θ) / ((d : ℝ) * (2 * r)) ≤ 1 / 2
        rw [div_le_iff₀ (by positivity : 0 < (d : ℝ) * (2 * r))]
        linarith
      have hk_gt_half : (1 / 2 : ℝ) < kVal d := half_lt_kVal hd
      linarith
  · rintro ⟨φ, V, hV, hUeq⟩
    -- Reverse direction: U = V * (e^{i φ} • fourierUnitary d) * Vᴴ
    let c : ℂ := Complex.exp (Complex.I * (φ : ℂ))
    have hc_norm : ‖c‖ = 1 := by
      simp only [c, mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I]
    have hD_eq : diagonal (fun j : Fin d =>
        Complex.exp (Complex.I * ((φ + 2 * Real.pi * (j.1 : ℝ) / (d : ℝ) : ℝ) : ℂ))) =
        c • fourierUnitary d := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, fourierUnitary, c,
          ← Complex.exp_add]
        congr 1; push_cast; ring
      · simp [fourierUnitary, hij]
    have hcF_u : c • fourierUnitary d ∈ Matrix.unitaryGroup (Fin d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        unitary_conjTranspose_mul_self (fourierUnitary_mem_unitaryGroup d)]
      have hcc : star c * c = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hc_norm, Complex.ofReal_one, one_pow]
      rw [hcc, one_smul]
    have had_eq : adUnitary (c • fourierUnitary d) = adUnitary (fourierUnitary d) := by
      ext Z i j
      simp only [adUnitary_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]
      have hcc : star c * c = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hc_norm, Complex.ofReal_one, one_pow]
      rw [hcc, one_smul]
    rw [transpositionRatio, hUeq, hD_eq,
      diamondNorm_transpose_id_sub_adUnitary_conj hd1 hV hcF_u,
      diamondNorm_id_sub_adUnitary_conj hd1 hV hcF_u, had_eq]
    exact (fourierUnitary_attains_kVal hd2).2.2

end MaximizerClassification

end TranspositionAlpha
