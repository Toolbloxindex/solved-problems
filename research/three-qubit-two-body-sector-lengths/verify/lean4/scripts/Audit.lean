import ShravanMorelli

/-!
# Audit and Non-Vacuity Verification Script (`NEON-STRIKE-44`)

1. Concrete non-vacuity checks directly from verbatim definitions on canonical three-qubit states:
   - GHZ state `(|000⟩ + |111⟩) / √2` -> `(1, 1, 1)` (spherical boundary).
   - W state `(|100⟩ + |010⟩ + |001⟩) / √3` -> `(1, 1, 1)` (spherical boundary).
   - Computational product state `|000⟩` -> `(1, 1, 1)` (spherical boundary).
   - Biseparable Bell-product state `(|000⟩ + |110⟩) / √2` -> `(√3, 0, 0)` (sharp corner).
   - Maximally mixed state `I / 8` -> `(0, 0, 0)` (origin).
   - Planar-facet interior witness `(√3 / 2, √3 / 2, 0)` (strictly inside the ball, on facet).
   - Refutation of `(1, 1, 0)` (inside the Wyderka-Gühne ball `1^2 + 1^2 + 0^2 = 2 ≤ 3`,
     excluded by Conjecture 3 since `1 + 1 - 0 = 2 > √3`).
2. Verbatim `#print axioms` audit on every headline theorem in `ShravanMorelli`.
-/

open scoped Matrix
open Matrix ShravanMorelli

namespace ShravanMorelliAudit

/-! ## 1. Concrete Three-Qubit State Non-Vacuity Witnesses -/

/-- GHZ state vector `(|000⟩ + |111⟩) / √2`. -/
noncomputable def ghzVec : Qubit3 → ℂ
  | (0, 0, 0) => ((1 / Real.sqrt 2 : ℝ) : ℂ)
  | (1, 1, 1) => ((1 / Real.sqrt 2 : ℝ) : ℂ)
  | _ => 0

/-- W state vector `(|100⟩ + |010⟩ + |001⟩) / √3`. -/
noncomputable def wVec : Qubit3 → ℂ :=
  oneExcVec (1 / Real.sqrt 3) (1 / Real.sqrt 3) (1 / Real.sqrt 3)

/-- Computational product state vector `|000⟩`. -/
def ket000 : Qubit3 → ℂ
  | (0, 0, 0) => 1
  | _ => 0

/-- Biseparable Bell-product state vector `(|00⟩ + |11⟩)/√2 ⊗ |0⟩ = (|000⟩ + |110⟩)/√2`. -/
noncomputable def bellProdVec : Qubit3 → ℂ
  | (0, 0, 0) => ((1 / Real.sqrt 2 : ℝ) : ℂ)
  | (1, 1, 0) => ((1 / Real.sqrt 2 : ℝ) : ℂ)
  | _ => 0

private lemma inv_sqrt2_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [hpos.ne']
  linarith

private lemma sqrt2_div_two_mul : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma inv_sqrt3_mul_self : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (1 / 3 : ℝ) := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [hpos.ne']
  linarith

private lemma sqrt3_div_three_mul : Real.sqrt 3 / 3 * (Real.sqrt 3 / 3) = (1 / 3 : ℝ) := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma frobNormSq_diag3 (x y z : ℝ) :
    frobNormSq (Matrix.diagonal ![x, y, z]) = x ^ 2 + y ^ 2 + z ^ 2 := by
  simp [frobNormSq, Matrix.diagonal, Fin.sum_univ_three]

private lemma ghz_cyclic : permuteCyclic (pureState ghzVec) = pureState ghzVec := by
  rw [permuteCyclic_pureState]
  congr 1
  ext ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

private lemma ghz_corrAB : corrAB (pureState ghzVec) = Matrix.diagonal ![0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [corrAB, trace_pureState_mul, ghzVec, dotProduct, mulVec, pauli3, kron3,
      pauli, pauliI, pauliX, pauliY, pauliZ, Matrix.diagonal, Fintype.sum_prod_type,
      Fin.sum_univ_two, sqrt2_div_two_mul]; try norm_num)

theorem nonvacuity_ghz :
    IsDensityMatrix (pureState ghzVec) ∧ sectorLengths (pureState ghzVec) = (1, 1, 1) := by
  have hnorm : star ghzVec ⬝ᵥ ghzVec = 1 := by
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, ghzVec,
      Complex.star_def, Complex.conj_ofReal]
    have hmul : (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      exact_mod_cast inv_sqrt2_mul_self
    simp [hmul]
    norm_num
  have hBC : corrBC (pureState ghzVec) = Matrix.diagonal ![0, 0, 1] := by
    rw [← ghz_cyclic, corrBC_permuteCyclic, ghz_corrAB]
  have hCA : corrCA (pureState ghzVec) = Matrix.diagonal ![0, 0, 1] := by
    rw [← ghz_cyclic, corrCA_permuteCyclic, hBC]
  refine ⟨pureState_isDensityMatrix hnorm, ?_⟩
  simp only [sectorLengths, ghz_corrAB, hBC, hCA, frobNorm, frobNormSq_diag3]
  norm_num

private lemma w_cyclic : permuteCyclic (pureState wVec) = pureState wVec := by
  rw [permuteCyclic_pureState]
  congr 1
  ext ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

private lemma w_corrAB : corrAB (pureState wVec) = Matrix.diagonal ![2 / 3, 2 / 3, -1 / 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [wVec, corrAB, trace_pureState_mul, oneExcVec, dotProduct, mulVec, pauli3, kron3,
      pauli, pauliI, pauliX, pauliY, pauliZ, Matrix.diagonal, Fintype.sum_prod_type,
      Fin.sum_univ_two, sqrt3_div_three_mul]; try norm_num)

theorem nonvacuity_w :
    IsDensityMatrix (pureState wVec) ∧ sectorLengths (pureState wVec) = (1, 1, 1) := by
  have hnorm : star wVec ⬝ᵥ wVec = 1 := by
    simp only [wVec, dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      oneExcVec, Complex.star_def, Complex.conj_ofReal]
    have hmul : (((Real.sqrt 3)⁻¹ : ℂ) * ((Real.sqrt 3)⁻¹ : ℂ)) = ((1 / 3 : ℝ) : ℂ) := by
      exact_mod_cast inv_sqrt3_mul_self
    simp [hmul]
    norm_num
  have hBC : corrBC (pureState wVec) = Matrix.diagonal ![2 / 3, 2 / 3, -1 / 3] := by
    rw [← w_cyclic, corrBC_permuteCyclic, w_corrAB]
  have hCA : corrCA (pureState wVec) = Matrix.diagonal ![2 / 3, 2 / 3, -1 / 3] := by
    rw [← w_cyclic, corrCA_permuteCyclic, hBC]
  refine ⟨pureState_isDensityMatrix hnorm, ?_⟩
  simp only [sectorLengths, w_corrAB, hBC, hCA, frobNorm, frobNormSq_diag3]
  norm_num

theorem nonvacuity_product :
    IsDensityMatrix (pureState ket000) ∧ sectorLengths (pureState ket000) = (1, 1, 1) := by
  have hnorm : star ket000 ⬝ᵥ ket000 = 1 := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, ket000]
  have hcyc : permuteCyclic (pureState ket000) = pureState ket000 := by
    rw [permuteCyclic_pureState]
    congr 1
    ext ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  have hAB : corrAB (pureState ket000) = Matrix.diagonal ![0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [corrAB, trace_pureState_mul, ket000, dotProduct, mulVec, pauli3, kron3,
        pauli, pauliI, pauliX, pauliY, pauliZ, Matrix.diagonal, Fintype.sum_prod_type,
        Fin.sum_univ_two]
  have hBC : corrBC (pureState ket000) = Matrix.diagonal ![0, 0, 1] := by
    rw [← hcyc, corrBC_permuteCyclic, hAB]
  have hCA : corrCA (pureState ket000) = Matrix.diagonal ![0, 0, 1] := by
    rw [← hcyc, corrCA_permuteCyclic, hBC]
  refine ⟨pureState_isDensityMatrix hnorm, ?_⟩
  simp only [sectorLengths, hAB, hBC, hCA, frobNorm, frobNormSq_diag3]
  norm_num

private lemma bellProd_corrAB : corrAB (pureState bellProdVec) = Matrix.diagonal ![1, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [corrAB, trace_pureState_mul, bellProdVec, dotProduct, mulVec, pauli3, kron3,
      pauli, pauliI, pauliX, pauliY, pauliZ, Matrix.diagonal, Fintype.sum_prod_type,
      Fin.sum_univ_two, sqrt2_div_two_mul]; try norm_num)

private lemma bellProd_corrBC : corrBC (pureState bellProdVec) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corrBC, trace_pureState_mul, bellProdVec, dotProduct, mulVec, pauli3, kron3,
      pauli, pauliI, pauliX, pauliY, pauliZ, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma bellProd_corrCA : corrCA (pureState bellProdVec) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corrCA, trace_pureState_mul, bellProdVec, dotProduct, mulVec, pauli3, kron3,
      pauli, pauliI, pauliX, pauliY, pauliZ, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem nonvacuity_bell_product_corner :
    IsDensityMatrix (pureState bellProdVec) ∧
      sectorLengths (pureState bellProdVec) = (Real.sqrt 3, 0, 0) := by
  have hnorm : star bellProdVec ⬝ᵥ bellProdVec = 1 := by
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, bellProdVec,
      Complex.star_def, Complex.conj_ofReal]
    have hmul : (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      exact_mod_cast inv_sqrt2_mul_self
    simp [hmul]
    norm_num
  refine ⟨pureState_isDensityMatrix hnorm, ?_⟩
  simp only [sectorLengths, bellProd_corrAB, bellProd_corrBC, bellProd_corrCA, frobNorm,
    frobNormSq_diag3]
  have hzero : frobNormSq (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    simp [frobNormSq]
  rw [hzero]
  norm_num

theorem nonvacuity_maxMixed :
    IsDensityMatrix maxMixed ∧ sectorLengths maxMixed = (0, 0, 0) :=
  ⟨maxMixed_isDensityMatrix, sectorLengths_maxMixed⟩

/-- Strictly inside the ball (`a^2 + b^2 + c^2 = 3/2 < 3`) and on the planar facet `a + b - c = √3`:
witnessed via the main theorem `three_qubit_sector_length_region_iff`. -/
theorem nonvacuity_planar_facet_mixed :
    ∃ ρ : Mat8, IsDensityMatrix ρ ∧
      sectorLengths ρ = (Real.sqrt 3 / 2, Real.sqrt 3 / 2, 0) := by
  rw [three_qubit_sector_length_region_iff]
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  refine ⟨by positivity, by positivity, le_refl 0, ?_, by linarith, by linarith, by linarith⟩
  nlinarith

/-- Non-triviality of Conjecture 3: `(1, 1, 0)` lies inside the Wyderka-Gühne ball
(`1^2 + 1^2 + 0^2 = 2 ≤ 3`), yet is impossible for ANY three-qubit density matrix
because `1 + 1 - 0 = 2 > √3`. -/
theorem nonvacuity_excludes_conjecture3_violation :
    ¬ ∃ ρ : Mat8, IsDensityMatrix ρ ∧ sectorLengths ρ = (1, 1, 0) := by
  rw [three_qubit_sector_length_region_iff]
  rintro ⟨_, _, _, _, h1, _, _⟩
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

/-! ## 2. Verbatim `#print axioms` Audit -/

#print axioms ShravanMorelli.three_qubit_sector_length_region_iff
#print axioms ShravanMorelli.three_qubit_sector_length_necessity
#print axioms ShravanMorelli.three_qubit_sector_length_sufficiency
#print axioms ShravanMorelli.mixedState_necessity
#print axioms ShravanMorelli.exists_kramers_decomposition
#print axioms ShravanMorelli.kramersPair_gram_matrix
#print axioms ShravanMorelli.pureState_marginal_polygon
#print axioms ShravanMorelli.pureState_frobNormSq_sum
#print axioms ShravanMorelli.attain_sector_region
#print axioms ShravanMorelli.trace_mul_im_eq_zero
#print axioms ShravanMorelliAudit.nonvacuity_ghz
#print axioms ShravanMorelliAudit.nonvacuity_w
#print axioms ShravanMorelliAudit.nonvacuity_product
#print axioms ShravanMorelliAudit.nonvacuity_bell_product_corner
#print axioms ShravanMorelliAudit.nonvacuity_maxMixed
#print axioms ShravanMorelliAudit.nonvacuity_planar_facet_mixed
#print axioms ShravanMorelliAudit.nonvacuity_excludes_conjecture3_violation

end ShravanMorelliAudit
