module

public import ShravanMorelli.MixedStates

/-!
# Section 4: Explicit Attainment of the Full Two-Body Sector-Length Region

This module formalizes Section 4 of the proof of Theorem 1:
1. Spherical boundary (`a^2 + b^2 + c^2 = 3`): attained by the 4-term Higuchi-Sudbery-Szulc
   even-weight pure state `√p000 |000⟩ + √p110 |110⟩ + √p101 |101⟩ + √p011 |011⟩`.
2. Planar facets (`a + b - c = √3`, and cyclic permutations): attained by convex mixtures of
   two one-excitation pure states proportional to `x |100⟩ + (x + y) |010⟩ + y |001⟩` with
   collinear diagonal correlation tensors.
3. Full region interior and origin: attained by radial scaling to the boundary (sphere or
   planar facet) followed by convex mixing with the maximally mixed state `I / 8`.
-/

@[expose] public section


open scoped Matrix ComplexOrder
open Matrix

namespace ShravanMorelli

/-! ## 1. Spherical Boundary Attainment (Higuchi-Sudbery-Szulc Pure State) -/

/-- Even-weight 4-term pure state vector with real nonnegative square-root amplitudes. -/
noncomputable def hssVec (p000 p110 p101 p011 : ℝ) : Qubit3 → ℂ
  | (0, 0, 0) => (Real.sqrt p000 : ℂ)
  | (1, 1, 0) => (Real.sqrt p110 : ℂ)
  | (1, 0, 1) => (Real.sqrt p101 : ℂ)
  | (0, 1, 1) => (Real.sqrt p011 : ℂ)
  | _ => 0

private lemma hssVec_norm_one {p000 p110 p101 p011 : ℝ}
    (h000 : 0 ≤ p000) (h110 : 0 ≤ p110) (h101 : 0 ≤ p101) (h011 : 0 ≤ p011)
    (hsum : p000 + p110 + p101 + p011 = 1) :
    star (hssVec p000 p110 p101 p011) ⬝ᵥ hssVec p000 p110 p101 p011 = 1 := by
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hssVec,
    Complex.star_def, Complex.conj_ofReal]
  have hsq : ∀ r : ℝ, 0 ≤ r → (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := fun r hr => by
    exact_mod_cast Real.mul_self_sqrt hr
  rw [hsq p000 h000, hsq p110 h110, hsq p101 h101, hsq p011 h011]
  have hre : ((p000 + p011 + (p101 + p110) : ℝ) : ℂ) = 1 := by
    exact_mod_cast (by linarith : p000 + p011 + (p101 + p110) = 1)
  simpa [Complex.ofReal_add] using hre

private lemma hssVec_blochSq {p000 p110 p101 p011 : ℝ}
    (h000 : 0 ≤ p000) (h110 : 0 ≤ p110) (h101 : 0 ≤ p101) (h011 : 0 ≤ p011) :
    blochSqA (pureState (hssVec p000 p110 p101 p011)) = (p000 + p011 - p110 - p101) ^ 2 ∧
    blochSqB (pureState (hssVec p000 p110 p101 p011)) = (p000 + p101 - p110 - p011) ^ 2 ∧
    blochSqC (pureState (hssVec p000 p110 p101 p011)) = (p000 + p110 - p101 - p011) ^ 2 := by
  let ψ := hssVec p000 p110 p101 p011
  have hA1 : ((pureState ψ * pauli3 1 0 0).trace).re = 0 := by
    rw [trace_pureState_mul]
    simp [ψ, hssVec, dotProduct, mulVec, pauli3, kron3, pauli, pauliI, pauliX,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hA2 : ((pureState ψ * pauli3 2 0 0).trace).re = 0 := by
    rw [trace_pureState_mul]
    simp [ψ, hssVec, dotProduct, mulVec, pauli3, kron3, pauli, pauliI, pauliY,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hA3 : ((pureState ψ * pauli3 3 0 0).trace).re = p000 + p011 - p110 - p101 := by
    rw [trace_pureState_mul]
    simp [ψ, hssVec, dotProduct, mulVec, pauli3, kron3, pauli, pauliI, pauliZ,
      Fintype.sum_prod_type, Fin.sum_univ_two, Real.mul_self_sqrt h000,
      Real.mul_self_sqrt h011, Real.mul_self_sqrt h101, Real.mul_self_sqrt h110]
    ring
  have hB1 : ((pureState ψ * pauli3 0 1 0).trace).re = 0 := by
    rw [trace_pureState_mul]
    simp [ψ, hssVec, dotProduct, mulVec, pauli3, kron3, pauli, pauliI, pauliX,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hB2 : ((pureState ψ * pauli3 0 2 0).trace).re = 0 := by
    rw [trace_pureState_mul]
    simp [ψ, hssVec, dotProduct, mulVec, pauli3, kron3, pauli, pauliI, pauliY,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hB3 : ((pureState ψ * pauli3 0 3 0).trace).re = p000 + p101 - p110 - p011 := by
    rw [trace_pureState_mul]
    simp [ψ, hssVec, dotProduct, mulVec, pauli3, kron3, pauli, pauliI, pauliZ,
      Fintype.sum_prod_type, Fin.sum_univ_two, Real.mul_self_sqrt h000,
      Real.mul_self_sqrt h011, Real.mul_self_sqrt h101, Real.mul_self_sqrt h110]
    ring
  have hC1 : ((pureState ψ * pauli3 0 0 1).trace).re = 0 := by
    rw [trace_pureState_mul]
    simp [ψ, hssVec, dotProduct, mulVec, pauli3, kron3, pauli, pauliI, pauliX,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hC2 : ((pureState ψ * pauli3 0 0 2).trace).re = 0 := by
    rw [trace_pureState_mul]
    simp [ψ, hssVec, dotProduct, mulVec, pauli3, kron3, pauli, pauliI, pauliY,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hC3 : ((pureState ψ * pauli3 0 0 3).trace).re = p000 + p110 - p101 - p011 := by
    rw [trace_pureState_mul]
    simp [ψ, hssVec, dotProduct, mulVec, pauli3, kron3, pauli, pauliI, pauliZ,
      Fintype.sum_prod_type, Fin.sum_univ_two, Real.mul_self_sqrt h000,
      Real.mul_self_sqrt h011, Real.mul_self_sqrt h101, Real.mul_self_sqrt h110]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [blochSqA, Fin.sum_univ_three]
    change ((pureState ψ * pauli3 1 0 0).trace).re ^ 2 +
      ((pureState ψ * pauli3 2 0 0).trace).re ^ 2 +
      ((pureState ψ * pauli3 3 0 0).trace).re ^ 2 = _
    rw [hA1, hA2, hA3]; ring
  · simp only [blochSqB, Fin.sum_univ_three]
    change ((pureState ψ * pauli3 0 1 0).trace).re ^ 2 +
      ((pureState ψ * pauli3 0 2 0).trace).re ^ 2 +
      ((pureState ψ * pauli3 0 3 0).trace).re ^ 2 = _
    rw [hB1, hB2, hB3]; ring
  · simp only [blochSqC, Fin.sum_univ_three]
    change ((pureState ψ * pauli3 0 0 1).trace).re ^ 2 +
      ((pureState ψ * pauli3 0 0 2).trace).re ^ 2 +
      ((pureState ψ * pauli3 0 0 3).trace).re ^ 2 = _
    rw [hC1, hC2, hC3]; ring

/-- Attainment of every point on the spherical boundary `a^2 + b^2 + c^2 = 3`. -/
theorem attain_spherical {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsph : a ^ 2 + b ^ 2 + c ^ 2 = 3)
    (h1 : a + b - c ≤ Real.sqrt 3)
    (h2 : a + c - b ≤ Real.sqrt 3)
    (h3 : b + c - a ≤ Real.sqrt 3) :
    ∃ ρ : Mat8, IsDensityMatrix ρ ∧ sectorLengths ρ = (a, b, c) := by
  let h := Real.sqrt 3
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by norm_num)
  have hh_sq : h ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let p000 := (h + a + b + c) / (4 * h)
  let p110 := (h + a - b - c) / (4 * h)
  let p101 := (h - a - b + c) / (4 * h)
  let p011 := (h - a + b - c) / (4 * h)
  have hp000 : 0 ≤ p000 := div_nonneg (by linarith) (by positivity)
  have hp110 : 0 ≤ p110 := div_nonneg (by linarith) (by positivity)
  have hp101 : 0 ≤ p101 := div_nonneg (by linarith) (by positivity)
  have hp011 : 0 ≤ p011 := div_nonneg (by linarith) (by positivity)
  have hpsum : p000 + p110 + p101 + p011 = 1 := by
    simp only [p000, p110, p101, p011]
    field_simp [hh_pos.ne']
    ring
  let ψ := hssVec p000 p110 p101 p011
  have hψ : star ψ ⬝ᵥ ψ = 1 := hssVec_norm_one hp000 hp110 hp101 hp011 hpsum
  obtain ⟨hrA, hrB, hrC⟩ := hssVec_blochSq hp000 hp110 hp101 hp011
  have hA_val : p000 + p011 - p110 - p101 = b / h := by
    simp only [p000, p110, p101, p011]; field_simp [hh_pos.ne']; ring
  have hB_val : p000 + p101 - p110 - p011 = c / h := by
    simp only [p000, p110, p101, p011]; field_simp [hh_pos.ne']; ring
  have hC_val : p000 + p110 - p101 - p011 = a / h := by
    simp only [p000, p110, p101, p011]; field_simp [hh_pos.ne']; ring
  rw [hA_val, div_pow, hh_sq] at hrA
  rw [hB_val, div_pow, hh_sq] at hrB
  rw [hC_val, div_pow, hh_sq] at hrC
  refine ⟨pureState ψ, pureState_isDensityMatrix hψ, ?_⟩
  simp only [sectorLengths, frobNorm, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [pureState_frobNormSq_AB hψ, hrA, hrB, hrC]
    have : 1 + 2 * (a ^ 2 / 3) - b ^ 2 / 3 - c ^ 2 / 3 = a ^ 2 := by linarith
    rw [this, Real.sqrt_sq ha]
  · rw [pureState_frobNormSq_BC hψ, hrA, hrB, hrC]
    have : 1 + 2 * (b ^ 2 / 3) - c ^ 2 / 3 - a ^ 2 / 3 = b ^ 2 := by linarith
    rw [this, Real.sqrt_sq hb]
  · rw [pureState_frobNormSq_CA hψ, hrA, hrB, hrC]
    have : 1 + 2 * (c ^ 2 / 3) - a ^ 2 / 3 - b ^ 2 / 3 = c ^ 2 := by linarith
    rw [this, Real.sqrt_sq hc]

/-! ## 2. Planar Facet Attainment (One-Excitation Mixtures) -/

/-- One-excitation three-qubit state vector `α |100⟩ + β |010⟩ + γ |001⟩`. -/
def oneExcVec (α β γ : ℝ) : Qubit3 → ℂ
  | (1, 0, 0) => (α : ℂ)
  | (0, 1, 0) => (β : ℂ)
  | (0, 0, 1) => (γ : ℂ)
  | _ => 0

/-- Diagonal template `diag(1, 1, -1)` for `T_{AB}` and `T_{BC}` on the `a + b - c = √3` facet. -/
def diag11m1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1, -1]

/-- Diagonal template `diag(1, 1, 1)` for `T_{CA}` on the `a + b - c = √3` facet. -/
def diag111 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1, 1]

lemma frobNormSq_diag11m1 : frobNormSq diag11m1 = 3 := by
  simp [frobNormSq, diag11m1, Matrix.diagonal, Fin.sum_univ_three]
  norm_num

lemma frobNormSq_diag111 : frobNormSq diag111 = 3 := by
  simp [frobNormSq, diag111, Matrix.diagonal, Fin.sum_univ_three]
  norm_num

lemma frobNorm_diag11m1 : frobNorm diag11m1 = Real.sqrt 3 := by
  rw [frobNorm, frobNormSq_diag11m1]

lemma frobNorm_diag111 : frobNorm diag111 = Real.sqrt 3 := by
  rw [frobNorm, frobNormSq_diag111]

private lemma oneExcVec_normSq (α β γ : ℝ) :
    star (oneExcVec α β γ) ⬝ᵥ oneExcVec α β γ = ((α ^ 2 + β ^ 2 + γ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, oneExcVec,
    Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

private lemma oneExcVec_corrAB (α β γ : ℝ) :
    corrAB (pureState (oneExcVec α β γ)) =
      Matrix.diagonal ![2 * α * β, 2 * α * β, γ ^ 2 - α ^ 2 - β ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corrAB, trace_pureState_mul, oneExcVec, dotProduct, mulVec, pauli3, kron3,
      pauli, pauliI, pauliX, pauliY, pauliZ, Matrix.diagonal, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;>
    ring

private lemma oneExcVec_corrBC (α β γ : ℝ) :
    corrBC (pureState (oneExcVec α β γ)) =
      Matrix.diagonal ![2 * β * γ, 2 * β * γ, α ^ 2 - β ^ 2 - γ ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corrBC, trace_pureState_mul, oneExcVec, dotProduct, mulVec, pauli3, kron3,
      pauli, pauliI, pauliX, pauliY, pauliZ, Matrix.diagonal, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;>
    ring

private lemma oneExcVec_corrCA (α β γ : ℝ) :
    corrCA (pureState (oneExcVec α β γ)) =
      Matrix.diagonal ![2 * α * γ, 2 * α * γ, β ^ 2 - α ^ 2 - γ ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corrCA, trace_pureState_mul, oneExcVec, dotProduct, mulVec, pauli3, kron3,
      pauli, pauliI, pauliX, pauliY, pauliZ, Matrix.diagonal, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;>
    ring

/-- Spherical endpoint on the planar facet `u + v - z = √3`, `u^2 + v^2 + z^2 = 3`:
realized by the normalized one-excitation pure state proportional to
`u |100⟩ + (u + v) |010⟩ + v |001⟩`, with fixed diagonal correlation directions. -/
private lemma oneExc_spherical_endpoint {u v z : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hplane : u + v - z = Real.sqrt 3)
    (hsph : u ^ 2 + v ^ 2 + z ^ 2 = 3) :
    ∃ ρ : Mat8, IsDensityMatrix ρ ∧
      corrAB ρ = (u / Real.sqrt 3) • diag11m1 ∧
      corrBC ρ = (v / Real.sqrt 3) • diag11m1 ∧
      corrCA ρ = (z / Real.sqrt 3) • diag111 := by
  let h := Real.sqrt 3
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by norm_num)
  have hh_sq : h ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have huv_pos : 0 < u + v := by linarith
  have huv_eq : u * v = z * (u + v) := by
    have hsq : (u + v - z) ^ 2 = 3 := by rw [hplane, hh_sq]
    nlinarith
  let N : ℝ := 2 * h * (u + v)
  have hN_pos : 0 < N := by positivity
  have hN_sq_sum : u ^ 2 + (u + v) ^ 2 + v ^ 2 = N := by
    have h1 : u ^ 2 + u * v + v ^ 2 = h * (u + v) := by
      have : (u + v) ^ 2 - u * v = h * (u + v) := by
        calc
          (u + v) ^ 2 - u * v = (u + v) ^ 2 - z * (u + v) := by rw [huv_eq]
          _ = (u + v - z) * (u + v) := by ring
          _ = h * (u + v) := by rw [hplane]
      linarith
    dsimp [N]
    linarith
  let sN := Real.sqrt N
  have hsN_pos : 0 < sN := Real.sqrt_pos.mpr hN_pos
  have hsN_sq : sN ^ 2 = N := Real.sq_sqrt hN_pos.le
  let α := u / sN
  let β := (u + v) / sN
  let γ := v / sN
  let ψ := oneExcVec α β γ
  have hnorm : star ψ ⬝ᵥ ψ = 1 := by
    rw [oneExcVec_normSq]
    have hreal : α ^ 2 + β ^ 2 + γ ^ 2 = 1 := by
      simp only [α, β, γ, div_pow, hsN_sq]
      field_simp [hN_pos.ne']
      linarith
    exact_mod_cast hreal
  have h2ab : 2 * α * β = u / h := by
    simp only [α, β]
    have hmul : sN * sN = 2 * h * (u + v) := by rw [← sq, hsN_sq]
    field_simp [hsN_pos.ne', hh_pos.ne', huv_pos.ne']
    nlinarith
  have h2bg : 2 * β * γ = v / h := by
    simp only [β, γ]
    have hmul : sN * sN = 2 * h * (u + v) := by rw [← sq, hsN_sq]
    field_simp [hsN_pos.ne', hh_pos.ne', huv_pos.ne']
    nlinarith
  have h2ag : 2 * α * γ = z / h := by
    simp only [α, γ]
    have hmul : sN * sN = 2 * h * (u + v) := by rw [← sq, hsN_sq]
    field_simp [hsN_pos.ne', hh_pos.ne', huv_pos.ne']
    nlinarith
  have hzz_AB : γ ^ 2 - α ^ 2 - β ^ 2 = -(u / h) := by
    have : γ ^ 2 - α ^ 2 - β ^ 2 = -(2 * α * β) := by
      simp only [α, β, γ]
      field_simp [hsN_pos.ne']
      ring
    rw [this, h2ab]
  have hzz_BC : α ^ 2 - β ^ 2 - γ ^ 2 = -(v / h) := by
    have : α ^ 2 - β ^ 2 - γ ^ 2 = -(2 * β * γ) := by
      simp only [α, β, γ]
      field_simp [hsN_pos.ne']
      ring
    rw [this, h2bg]
  have hzz_CA : β ^ 2 - α ^ 2 - γ ^ 2 = z / h := by
    have : β ^ 2 - α ^ 2 - γ ^ 2 = 2 * α * γ := by
      simp only [α, β, γ]
      field_simp [hsN_pos.ne']
      ring
    rw [this, h2ag]
  refine ⟨pureState ψ, pureState_isDensityMatrix hnorm, ?_, ?_, ?_⟩
  · rw [oneExcVec_corrAB, h2ab, hzz_AB]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h, diag11m1, Matrix.diagonal]
  · rw [oneExcVec_corrBC, h2bg, hzz_BC]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h, diag11m1, Matrix.diagonal]
  · rw [oneExcVec_corrCA, h2ag, hzz_CA]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h, diag111, Matrix.diagonal]

/-- Attainment of every point on the planar facet `a + b - c = √3`. -/
theorem attain_planar_AB_sub_CA {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hball : a ^ 2 + b ^ 2 + c ^ 2 ≤ 3)
    (hplane : a + b - c = Real.sqrt 3) :
    ∃ ρ : Mat8, IsDensityMatrix ρ ∧ sectorLengths ρ = (a, b, c) := by
  let h := Real.sqrt 3
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by norm_num)
  have hh_sq : h ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let Δ : ℝ := 3 - 2 * h * c - 3 * c ^ 2
  have hΔ_ge : (a - b) ^ 2 ≤ Δ := by
    have hsum : a + b = h + c := by linarith
    have : 2 * (a ^ 2 + b ^ 2) - (a + b) ^ 2 = (a - b) ^ 2 := by ring
    dsimp [Δ]
    nlinarith
  have hΔ_nonneg : 0 ≤ Δ := le_trans (sq_nonneg (a - b)) hΔ_ge
  let δ := Real.sqrt Δ
  have hδ_nonneg : 0 ≤ δ := Real.sqrt_nonneg Δ
  have hδ_sq : δ ^ 2 = Δ := Real.sq_sqrt hΔ_nonneg
  let x₁ := (h + c + δ) / 2
  let y₁ := (h + c - δ) / 2
  have hx1_add_y1 : x₁ + y₁ = h + c := by dsimp [x₁, y₁]; ring
  have hx1_mul_y1 : x₁ * y₁ = c * (h + c) := by
    dsimp [x₁, y₁]
    have : ((h + c + δ) / 2) * ((h + c - δ) / 2) = ((h + c) ^ 2 - δ ^ 2) / 4 := by ring
    rw [this, hδ_sq]
    dsimp [Δ]
    nlinarith
  have hx1_nonneg : 0 ≤ x₁ := by dsimp [x₁]; linarith
  have hy1_nonneg : 0 ≤ y₁ := by
    have hprod : 0 ≤ x₁ * y₁ := by rw [hx1_mul_y1]; nlinarith
    have hx1_pos : 0 < x₁ := by dsimp [x₁]; linarith
    nlinarith
  have h1_plane : x₁ + y₁ - c = h := by linarith
  have h1_sph : x₁ ^ 2 + y₁ ^ 2 + c ^ 2 = 3 := by
    have : x₁ ^ 2 + y₁ ^ 2 = ((h + c) ^ 2 + δ ^ 2) / 2 := by dsimp [x₁, y₁]; ring
    rw [this, hδ_sq]
    dsimp [Δ]
    nlinarith
  have h2_plane : y₁ + x₁ - c = h := by linarith
  have h2_sph : y₁ ^ 2 + x₁ ^ 2 + c ^ 2 = 3 := by linarith
  obtain ⟨ρ₁, hdm₁, hAB₁, hBC₁, hCA₁⟩ :=
    oneExc_spherical_endpoint hx1_nonneg hy1_nonneg hc h1_plane h1_sph
  obtain ⟨ρ₂, hdm₂, hAB₂, hBC₂, hCA₂⟩ :=
    oneExc_spherical_endpoint hy1_nonneg hx1_nonneg hc h2_plane h2_sph
  by_cases hδ0 : δ = 0
  · have hab_eq : a = b := by
      have : (a - b) ^ 2 ≤ 0 := by rw [← hδ_sq, hδ0] at hΔ_ge; simpa using hΔ_ge
      nlinarith [sq_nonneg (a - b)]
    have ha_eq : x₁ = a := by dsimp [x₁]; linarith
    have hb_eq : y₁ = b := by dsimp [y₁]; linarith
    refine ⟨ρ₁, hdm₁, ?_⟩
    simp only [sectorLengths, hAB₁, hBC₁, hCA₁, ha_eq, hb_eq, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [frobNorm_smul_of_nonneg (div_nonneg ha hh_pos.le), frobNorm_diag11m1]
      dsimp only [h]; field_simp [hh_pos.ne']
    · rw [frobNorm_smul_of_nonneg (div_nonneg hb hh_pos.le), frobNorm_diag11m1]
      dsimp only [h]; field_simp [hh_pos.ne']
    · rw [frobNorm_smul_of_nonneg (div_nonneg hc hh_pos.le), frobNorm_diag111]
      dsimp only [h]; field_simp [hh_pos.ne']
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nonneg (Ne.symm hδ0)
    have hab_le_δ : a - b ≤ δ ∧ -(a - b) ≤ δ := by
      have hsq_le : (a - b) ^ 2 ≤ δ ^ 2 := by rwa [hδ_sq]
      have habs : |a - b| ≤ δ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hδ_nonneg]
        exact Real.sqrt_le_sqrt hsq_le
      have hlr := abs_le.mp habs
      exact ⟨hlr.2, by linarith⟩
    let t := (δ + (a - b)) / (2 * δ)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
    have ht1 : t ≤ 1 := by
      dsimp [t]
      rw [div_le_one (by positivity)]
      linarith
    let ρ := convexMix t ρ₁ ρ₂
    have hdm : IsDensityMatrix ρ := convexMix_isDensityMatrix ht0 ht1 hdm₁ hdm₂
    have hhc : h + c = a + b := by dsimp only [h]; linarith
    have hta : t * x₁ + (1 - t) * y₁ = a := by
      dsimp [t, x₁, y₁]
      field_simp [hδ_pos.ne']
      linear_combination 2 * δ * hhc
    have htb : t * y₁ + (1 - t) * x₁ = b := by
      dsimp [t, x₁, y₁]
      field_simp [hδ_pos.ne']
      linear_combination 2 * δ * hhc
    have hAB : corrAB ρ = (a / h) • diag11m1 := by
      simp only [ρ, convexMix, corrAB_add, corrAB_smul_ofReal, hAB₁, hAB₂, smul_smul, ← add_smul]
      congr 1
      have : t * (x₁ / h) + (1 - t) * (y₁ / h) = (t * x₁ + (1 - t) * y₁) / h := by ring
      rw [this, hta]
    have hBC : corrBC ρ = (b / h) • diag11m1 := by
      simp only [ρ, convexMix, corrBC_add, corrBC_smul_ofReal, hBC₁, hBC₂, smul_smul, ← add_smul]
      congr 1
      have : t * (y₁ / h) + (1 - t) * (x₁ / h) = (t * y₁ + (1 - t) * x₁) / h := by ring
      rw [this, htb]
    have hCA : corrCA ρ = (c / h) • diag111 := by
      simp only [ρ, convexMix, corrCA_add, corrCA_smul_ofReal, hCA₁, hCA₂, smul_smul, ← add_smul]
      congr 1
      ring
    refine ⟨ρ, hdm, ?_⟩
    simp only [sectorLengths, hAB, hBC, hCA, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [frobNorm_smul_of_nonneg (div_nonneg ha hh_pos.le), frobNorm_diag11m1]
      dsimp only [h]; field_simp [hh_pos.ne']
    · rw [frobNorm_smul_of_nonneg (div_nonneg hb hh_pos.le), frobNorm_diag11m1]
      dsimp only [h]; field_simp [hh_pos.ne']
    · rw [frobNorm_smul_of_nonneg (div_nonneg hc hh_pos.le), frobNorm_diag111]
      dsimp only [h]; field_simp [hh_pos.ne']

/-- Attainment of every point on the planar facet `a + c - b = √3`. -/
theorem attain_planar_AB_CA_sub_BC {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hball : a ^ 2 + b ^ 2 + c ^ 2 ≤ 3)
    (hplane : a + c - b = Real.sqrt 3) :
    ∃ ρ : Mat8, IsDensityMatrix ρ ∧ sectorLengths ρ = (a, b, c) := by
  obtain ⟨ρ', hdm', hsec'⟩ := attain_planar_AB_sub_CA hc ha hb (by linarith) (by linarith)
  refine ⟨permuteCyclic (permuteCyclic ρ'),
    permuteCyclic_isDensityMatrix (permuteCyclic_isDensityMatrix hdm'), ?_⟩
  rw [sectorLengths_permuteCyclic, sectorLengths_permuteCyclic, hsec']

/-- Attainment of every point on the planar facet `b + c - a = √3`. -/
theorem attain_planar_BC_CA_sub_AB {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hball : a ^ 2 + b ^ 2 + c ^ 2 ≤ 3)
    (hplane : b + c - a = Real.sqrt 3) :
    ∃ ρ : Mat8, IsDensityMatrix ρ ∧ sectorLengths ρ = (a, b, c) := by
  obtain ⟨ρ', hdm', hsec'⟩ := attain_planar_AB_sub_CA hb hc ha (by linarith) (by linarith)
  refine ⟨permuteCyclic ρ', permuteCyclic_isDensityMatrix hdm', ?_⟩
  rw [sectorLengths_permuteCyclic, hsec']

/-! ## 3. Full Region Attainment via Radial Scaling and Mixing with `I / 8` -/

lemma sectorLengths_mix_maxMixed {p : ℝ} (hp : 0 ≤ p) (ρ : Mat8) :
    sectorLengths (convexMix p ρ maxMixed) =
      (p * (sectorLengths ρ).1, p * (sectorLengths ρ).2.1, p * (sectorLengths ρ).2.2) := by
  simp only [sectorLengths, convexMix, corrAB_add, corrBC_add, corrCA_add,
    corrAB_smul_ofReal, corrBC_smul_ofReal, corrCA_smul_ofReal,
    corrAB_maxMixed, corrBC_maxMixed, corrCA_maxMixed, smul_zero, add_zero,
    frobNorm_smul_of_nonneg hp]

/-- **Sufficiency / Attainment of Theorem 1**: every triple `(a, b, c)` satisfying the seven
characterizing inequalities is the exact two-body sector-length triple of a three-qubit
density matrix `ρ`. -/
theorem attain_sector_region {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hball : a ^ 2 + b ^ 2 + c ^ 2 ≤ 3)
    (h1 : a + b - c ≤ Real.sqrt 3)
    (h2 : a + c - b ≤ Real.sqrt 3)
    (h3 : b + c - a ≤ Real.sqrt 3) :
    ∃ ρ : Mat8, IsDensityMatrix ρ ∧ sectorLengths ρ = (a, b, c) := by
  by_cases hzero : a = 0 ∧ b = 0 ∧ c = 0
  · rcases hzero with ⟨rfl, rfl, rfl⟩
    exact ⟨maxMixed, maxMixed_isDensityMatrix, sectorLengths_maxMixed⟩
  · let s := a ^ 2 + b ^ 2 + c ^ 2
    have hs_pos : 0 < s := by
      have hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by tauto
      rcases hne with h | h | h
      · have : 0 < a ^ 2 := sq_pos_of_ne_zero h; dsimp [s]; nlinarith [sq_nonneg b, sq_nonneg c]
      · have : 0 < b ^ 2 := sq_pos_of_ne_zero h; dsimp [s]; nlinarith [sq_nonneg a, sq_nonneg c]
      · have : 0 < c ^ 2 := sq_pos_of_ne_zero h; dsimp [s]; nlinarith [sq_nonneg a, sq_nonneg b]
    let h := Real.sqrt 3
    have hh_pos : 0 < h := Real.sqrt_pos.mpr (by norm_num)
    let lamS := Real.sqrt (3 / s)
    have hlamS_ge1 : 1 ≤ lamS := by
      have hge1 : 1 ≤ 3 / s := (one_le_div hs_pos).mpr hball
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hge1
    let lam1 := if 0 < a + b - c then h / (a + b - c) else lamS
    let lam2 := if 0 < a + c - b then h / (a + c - b) else lamS
    let lam3 := if 0 < b + c - a then h / (b + c - a) else lamS
    have hlam1_ge1 : 1 ≤ lam1 := by
      dsimp [lam1]; split_ifs with hp
      · exact (one_le_div hp).mpr h1
      · exact hlamS_ge1
    have hlam2_ge1 : 1 ≤ lam2 := by
      dsimp [lam2]; split_ifs with hp
      · exact (one_le_div hp).mpr h2
      · exact hlamS_ge1
    have hlam3_ge1 : 1 ≤ lam3 := by
      dsimp [lam3]; split_ifs with hp
      · exact (one_le_div hp).mpr h3
      · exact hlamS_ge1
    let lam := min (min lamS lam1) (min lam2 lam3)
    have hlam_ge1 : 1 ≤ lam := le_min (le_min hlamS_ge1 hlam1_ge1) (le_min hlam2_ge1 hlam3_ge1)
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
    have hlam_leS : lam ≤ lamS := le_trans (min_le_left _ _) (min_le_left _ _)
    have hlam_le1 : lam ≤ lam1 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hlam_le2 : lam ≤ lam2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hlam_le3 : lam ≤ lam3 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hball' : (lam * a) ^ 2 + (lam * b) ^ 2 + (lam * c) ^ 2 ≤ 3 := by
      have hsq : lam ^ 2 ≤ 3 / s := by
        have h1 : lam ^ 2 ≤ lamS ^ 2 := by nlinarith
        rwa [Real.sq_sqrt (div_nonneg (by norm_num) hs_pos.le)] at h1
      have hmul : lam ^ 2 * s ≤ 3 := (le_div_iff₀ hs_pos).mp hsq
      dsimp [s] at hmul
      linarith
    have h1' : lam * a + lam * b - lam * c ≤ h := by
      by_cases hp : 0 < a + b - c
      · have hle : lam ≤ h / (a + b - c) := by simpa [lam1, hp] using hlam_le1
        have hmul : lam * (a + b - c) ≤ h := (le_div_iff₀ hp).mp hle
        linarith
      · push Not at hp
        have hmul : lam * (a + b - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hp
        linarith
    have h2' : lam * a + lam * c - lam * b ≤ h := by
      by_cases hp : 0 < a + c - b
      · have hle : lam ≤ h / (a + c - b) := by simpa [lam2, hp] using hlam_le2
        have hmul : lam * (a + c - b) ≤ h := (le_div_iff₀ hp).mp hle
        linarith
      · push Not at hp
        have hmul : lam * (a + c - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hp
        linarith
    have h3' : lam * b + lam * c - lam * a ≤ h := by
      by_cases hp : 0 < b + c - a
      · have hle : lam ≤ h / (b + c - a) := by simpa [lam3, hp] using hlam_le3
        have hmul : lam * (b + c - a) ≤ h := (le_div_iff₀ hp).mp hle
        linarith
      · push Not at hp
        have hmul : lam * (b + c - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hp
        linarith
    -- The scaled triple `(lam * a, lam * b, lam * c)` lies on the sphere or a planar facet
    have hbdry : ∃ ρ_b : Mat8, IsDensityMatrix ρ_b ∧
        sectorLengths ρ_b = (lam * a, lam * b, lam * c) := by
      have ha' : 0 ≤ lam * a := mul_nonneg hlam_pos.le ha
      have hb' : 0 ≤ lam * b := mul_nonneg hlam_pos.le hb
      have hc' : 0 ≤ lam * c := mul_nonneg hlam_pos.le hc
      have hcases : lam = lamS ∨ lam = lam1 ∨ lam = lam2 ∨ lam = lam3 := by
        rcases min_choice (min lamS lam1) (min lam2 lam3) with hL | hR
        · rcases min_choice lamS lam1 with hS | h1e
          · exact Or.inl (hL.trans hS)
          · exact Or.inr (Or.inl (hL.trans h1e))
        · rcases min_choice lam2 lam3 with h2e | h3e
          · exact Or.inr (Or.inr (Or.inl (hR.trans h2e)))
          · exact Or.inr (Or.inr (Or.inr (hR.trans h3e)))
      have hsph_of_eq : lam = lamS → (lam * a) ^ 2 + (lam * b) ^ 2 + (lam * c) ^ 2 = 3 := by
        intro heq
        have hsq : lam ^ 2 = 3 / s := by
          rw [heq]; exact Real.sq_sqrt (div_nonneg (by norm_num) hs_pos.le)
        have hmul : lam ^ 2 * s = 3 := by rw [hsq]; field_simp [hs_pos.ne']
        dsimp [s] at hmul
        linarith
      rcases hcases with hS | h1e | h2e | h3e
      · exact attain_spherical ha' hb' hc' (hsph_of_eq hS) h1' h2' h3'
      · by_cases hp : 0 < a + b - c
        · have heq : lam * a + lam * b - lam * c = Real.sqrt 3 := by
            have hval : lam = h / (a + b - c) := by simpa [lam1, hp] using h1e
            have : lam * (a + b - c) = h := by rw [hval]; field_simp [hp.ne']
            linarith
          exact attain_planar_AB_sub_CA ha' hb' hc' hball' heq
        · have hS : lam = lamS := by simpa [lam1, hp] using h1e
          exact attain_spherical ha' hb' hc' (hsph_of_eq hS) h1' h2' h3'
      · by_cases hp : 0 < a + c - b
        · have heq : lam * a + lam * c - lam * b = Real.sqrt 3 := by
            have hval : lam = h / (a + c - b) := by simpa [lam2, hp] using h2e
            have : lam * (a + c - b) = h := by rw [hval]; field_simp [hp.ne']
            linarith
          exact attain_planar_AB_CA_sub_BC ha' hb' hc' hball' heq
        · have hS : lam = lamS := by simpa [lam2, hp] using h2e
          exact attain_spherical ha' hb' hc' (hsph_of_eq hS) h1' h2' h3'
      · by_cases hp : 0 < b + c - a
        · have heq : lam * b + lam * c - lam * a = Real.sqrt 3 := by
            have hval : lam = h / (b + c - a) := by simpa [lam3, hp] using h3e
            have : lam * (b + c - a) = h := by rw [hval]; field_simp [hp.ne']
            linarith
          exact attain_planar_BC_CA_sub_AB ha' hb' hc' hball' heq
        · have hS : lam = lamS := by simpa [lam3, hp] using h3e
          exact attain_spherical ha' hb' hc' (hsph_of_eq hS) h1' h2' h3'
    obtain ⟨ρ_b, hdm_b, hsec_b⟩ := hbdry
    let p := 1 / lam
    have hp0 : 0 ≤ p := div_nonneg zero_le_one hlam_pos.le
    have hp1 : p ≤ 1 := (div_le_one hlam_pos).mpr hlam_ge1
    refine ⟨convexMix p ρ_b maxMixed,
      convexMix_isDensityMatrix hp0 hp1 hdm_b maxMixed_isDensityMatrix, ?_⟩
    rw [sectorLengths_mix_maxMixed hp0, hsec_b]
    simp only [p, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [hlam_pos.ne']

end ShravanMorelli
