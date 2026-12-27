module

public import ShravanMorelli.BlochCore

/-!
# Section 2: Pure-State Sector-Length Inequalities

This module formalizes Section 2 of the proof of Theorem 1:
1. Purity identities for three-qubit pure states:
   `s_A = 1 + 2 r_A^2 - r_B^2 - r_C^2` (and cyclic permutations) and `s_A + s_B + s_C = 3`,
   proved directly by comparing `Tr(ρ_A^2)` and `Tr(ρ_{BC}^2)` via Pauli Parseval identities.
2. Spectral diagonalization of single-qubit density matrices into `diag((1+r)/2, (1-r)/2)`
   and the Higuchi-Sudbery-Szulc three-qubit marginal polygon inequality `r_A + r_B - r_C ≤ 1`.
3. Purely algebraic proof of the elementary implication (avoiding calculus via an exact
   quartic sum-of-squares factorization), yielding the three signed pure-state sector-length
   bounds `a + b - c ≤ √3`, `a + c - b ≤ √3`, `b + c - a ≤ √3`.
-/

@[expose] public section


open scoped Matrix ComplexOrder
open Matrix

namespace ShravanMorelli

/-! ## 1. One-Qubit Bloch Vectors and Purity Identities -/

/-- Squared Bloch vector length `r^2 = ∑_{i=1}^3 (Re Tr(σ σ_i))^2` of a `2 × 2` matrix. -/
def blochSq1 (σ : Mat2) : ℝ :=
  ∑ i : Fin 3, ((σ * pauli i.succ).trace).re ^ 2

/-- Bloch vector length `r = √(blochSq1 σ)` of a `2 × 2` matrix. -/
noncomputable def blochLen1 (σ : Mat2) : ℝ :=
  Real.sqrt (blochSq1 σ)

lemma blochSq1_nonneg (σ : Mat2) : 0 ≤ blochSq1 σ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma blochLen1_nonneg (σ : Mat2) : 0 ≤ blochLen1 σ :=
  Real.sqrt_nonneg _

lemma blochLen1_sq (σ : Mat2) : (blochLen1 σ) ^ 2 = blochSq1 σ :=
  Real.sq_sqrt (blochSq1_nonneg σ)

/-- Squared Bloch lengths `r_A^2, r_B^2, r_C^2` of the three single-qubit marginals of `ρ`. -/
def blochSqA (ρ : Mat8) : ℝ :=
  ∑ i : Fin 3, ((ρ * pauli3 i.succ 0 0).trace).re ^ 2

def blochSqB (ρ : Mat8) : ℝ :=
  ∑ i : Fin 3, ((ρ * pauli3 0 i.succ 0).trace).re ^ 2

def blochSqC (ρ : Mat8) : ℝ :=
  ∑ i : Fin 3, ((ρ * pauli3 0 0 i.succ).trace).re ^ 2

/-- Bloch vector lengths `r_A, r_B, r_C` of the three single-qubit marginals. -/
noncomputable def blochA (ρ : Mat8) : ℝ := Real.sqrt (blochSqA ρ)
noncomputable def blochB (ρ : Mat8) : ℝ := Real.sqrt (blochSqB ρ)
noncomputable def blochC (ρ : Mat8) : ℝ := Real.sqrt (blochSqC ρ)

lemma blochSqA_nonneg (ρ : Mat8) : 0 ≤ blochSqA ρ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma blochSqB_nonneg (ρ : Mat8) : 0 ≤ blochSqB ρ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma blochSqC_nonneg (ρ : Mat8) : 0 ≤ blochSqC ρ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma blochA_nonneg (ρ : Mat8) : 0 ≤ blochA ρ := Real.sqrt_nonneg _
lemma blochB_nonneg (ρ : Mat8) : 0 ≤ blochB ρ := Real.sqrt_nonneg _
lemma blochC_nonneg (ρ : Mat8) : 0 ≤ blochC ρ := Real.sqrt_nonneg _

lemma blochA_sq (ρ : Mat8) : (blochA ρ) ^ 2 = blochSqA ρ := Real.sq_sqrt (blochSqA_nonneg ρ)
lemma blochB_sq (ρ : Mat8) : (blochB ρ) ^ 2 = blochSqB ρ := Real.sq_sqrt (blochSqB_nonneg ρ)
lemma blochC_sq (ρ : Mat8) : (blochC ρ) ^ 2 = blochSqC ρ := Real.sq_sqrt (blochSqC_nonneg ρ)

lemma blochSq1_partialTraceBC (ρ : Mat8) : blochSq1 (partialTraceBC ρ) = blochSqA ρ := by
  simp only [blochSq1, blochSqA, trace_partialTraceBC_mul, pauli3, pauli_zero]

lemma blochSqA_permuteCyclic (ρ : Mat8) : blochSqA (permuteCyclic ρ) = blochSqC ρ := by
  simp only [blochSqA, blochSqC, pauli3, trace_permuteCyclic_kron3]

lemma blochSqB_permuteCyclic (ρ : Mat8) : blochSqB (permuteCyclic ρ) = blochSqA ρ := by
  simp only [blochSqB, blochSqA, pauli3, trace_permuteCyclic_kron3]

lemma blochSqC_permuteCyclic (ρ : Mat8) : blochSqC (permuteCyclic ρ) = blochSqB ρ := by
  simp only [blochSqC, blochSqB, pauli3, trace_permuteCyclic_kron3]

/-- Purity formula for a single-qubit Hermitian trace-1 matrix: `Tr(σ^2) = (1 + r^2) / 2`. -/
lemma re_trace_sq_qubit {σ : Mat2} (hH : σ.IsHermitian) (htr : σ.trace = 1) :
    ((σ * σ).trace).re = (1 + blochSq1 σ) / 2 := by
  rw [trace_mul_eq_pauli1]
  have him : ∀ k : Fin 4, ((σ * pauli k).trace).im = 0 :=
    fun k => trace_mul_im_eq_zero hH (pauli_isHermitian k)
  have hsum : (∑ k : Fin 4, (σ * pauli k).trace * (σ * pauli k).trace).re =
      ∑ k : Fin 4, ((σ * pauli k).trace).re ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [re_mul_of_im_zero (him k) (him k), sq]
  have hre : ((1 / 2 : ℂ) * ∑ k : Fin 4, (σ * pauli k).trace * (σ * pauli k).trace).re =
      (1 / 2 : ℝ) * (∑ k : Fin 4, (σ * pauli k).trace * (σ * pauli k).trace).re := by
    simp [Complex.mul_re]
  rw [hre, hsum, Fin.sum_univ_succ]
  simp only [pauli_zero, Matrix.mul_one, htr, Complex.one_re, one_pow, blochSq1]
  ring

/-- Purity formula for the two-qubit marginal `ρ_{BC}`:
`Tr(ρ_{BC}^2) = (1 + r_B^2 + r_C^2 + ‖T_{BC}‖_F^2) / 4`. -/
lemma re_trace_sq_partialTraceA {ρ : Mat8} (hH : ρ.IsHermitian) (htr : ρ.trace = 1) :
    ((partialTraceA ρ * partialTraceA ρ).trace).re =
      (1 + blochSqB ρ + blochSqC ρ + frobNormSq (corrBC ρ)) / 4 := by
  rw [trace_mul_eq_pauli2]
  have hterm : ∀ b c : Fin 4,
      (partialTraceA ρ * pauli2 b c).trace = (ρ * pauli3 0 b c).trace := by
    intro b c
    simpa only [pauli2, pauli3, pauli_zero] using trace_partialTraceA_mul ρ (pauli b) (pauli c)
  simp_rw [hterm]
  have him : ∀ b c : Fin 4, ((ρ * pauli3 0 b c).trace).im = 0 :=
    fun b c => trace_mul_im_eq_zero hH (pauli3_isHermitian 0 b c)
  have hsum :
      (∑ b : Fin 4, ∑ c : Fin 4, (ρ * pauli3 0 b c).trace * (ρ * pauli3 0 b c).trace).re =
      ∑ b : Fin 4, ∑ c : Fin 4, ((ρ * pauli3 0 b c).trace).re ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [re_mul_of_im_zero (him b c) (him b c), sq]
  have hre :
      ((1 / 4 : ℂ) * ∑ b : Fin 4, ∑ c : Fin 4,
        (ρ * pauli3 0 b c).trace * (ρ * pauli3 0 b c).trace).re =
      (1 / 4 : ℝ) *
        (∑ b : Fin 4, ∑ c : Fin 4,
          (ρ * pauli3 0 b c).trace * (ρ * pauli3 0 b c).trace).re := by
    simp [Complex.mul_re]
  rw [hre, hsum, Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ]
  simp only [pauli3_zero, Matrix.mul_one, htr, Complex.one_re, one_pow]
  have htail :
      ∑ b : Fin 3, ∑ c : Fin 4, ((ρ * pauli3 0 b.succ c).trace).re ^ 2 =
        blochSqB ρ + frobNormSq (corrBC ρ) := by
    calc
      ∑ b : Fin 3, ∑ c : Fin 4, ((ρ * pauli3 0 b.succ c).trace).re ^ 2
          = ∑ b : Fin 3,
              (((ρ * pauli3 0 b.succ 0).trace).re ^ 2 +
                ∑ c : Fin 3, ((ρ * pauli3 0 b.succ c.succ).trace).re ^ 2) :=
            Finset.sum_congr rfl fun b _ => Fin.sum_univ_succ _
      _ = blochSqB ρ + frobNormSq (corrBC ρ) := by
            rw [Finset.sum_add_distrib]
            rfl
  rw [htail]
  change (1 / 4 : ℝ) * (1 + blochSqC ρ + (blochSqB ρ + frobNormSq (corrBC ρ))) = _
  ring

/-- Direct algebraic Schmidt purity equality for any pure state vector `ψ`:
`Tr(ρ_A^2) = Tr(ρ_{BC}^2)`. -/
lemma trace_sq_partialTraceBC_eq_partialTraceA (ψ : Qubit3 → ℂ) :
    (partialTraceBC (pureState ψ) * partialTraceBC (pureState ψ)).trace =
      (partialTraceA (pureState ψ) * partialTraceA (pureState ψ)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceBC, partialTraceA,
    pureState_apply, Matrix.of_apply, Fintype.sum_prod_type]
  have hlhs :
      ∑ a₁ : Qubit, ∑ a₂ : Qubit,
        (∑ b₁ : Qubit, ∑ c₁ : Qubit, ψ (a₁, b₁, c₁) * star (ψ (a₂, b₁, c₁))) *
        (∑ b₂ : Qubit, ∑ c₂ : Qubit, ψ (a₂, b₂, c₂) * star (ψ (a₁, b₂, c₂))) =
      ∑ a₁ : Qubit, ∑ a₂ : Qubit, ∑ b₁ : Qubit, ∑ c₁ : Qubit, ∑ b₂ : Qubit, ∑ c₂ : Qubit,
        ψ (a₁, b₁, c₁) * star (ψ (a₂, b₁, c₁)) * ψ (a₂, b₂, c₂) * star (ψ (a₁, b₂, c₂)) := by
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ => by ring
  have hrhs :
      ∑ b₁ : Qubit, ∑ c₁ : Qubit, ∑ b₂ : Qubit, ∑ c₂ : Qubit,
        (∑ a₁ : Qubit, ψ (a₁, b₁, c₁) * star (ψ (a₁, b₂, c₂))) *
        (∑ a₂ : Qubit, ψ (a₂, b₂, c₂) * star (ψ (a₂, b₁, c₁))) =
      ∑ b₁ : Qubit, ∑ c₁ : Qubit, ∑ b₂ : Qubit, ∑ c₂ : Qubit, ∑ a₁ : Qubit, ∑ a₂ : Qubit,
        ψ (a₁, b₁, c₁) * star (ψ (a₂, b₁, c₁)) * ψ (a₂, b₂, c₂) * star (ψ (a₁, b₂, c₂)) := by
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun c₁ _ =>
      Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun c₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => by ring
  rw [hlhs, hrhs]
  -- Move `a₁, a₂` from outermost to innermost
  let f : Qubit → Qubit → Qubit → Qubit → Qubit → Qubit → ℂ :=
    fun a₁ a₂ b₁ c₁ b₂ c₂ =>
      ψ (a₁, b₁, c₁) * star (ψ (a₂, b₁, c₁)) * ψ (a₂, b₂, c₂) * star (ψ (a₁, b₂, c₂))
  change ∑ a₁, ∑ a₂, ∑ b₁, ∑ c₁, ∑ b₂, ∑ c₂, f a₁ a₂ b₁ c₁ b₂ c₂ =
    ∑ b₁, ∑ c₁, ∑ b₂, ∑ c₂, ∑ a₁, ∑ a₂, f a₁ a₂ b₁ c₁ b₂ c₂
  have h1 : ∀ a₁ : Qubit,
      ∑ a₂, ∑ b₁, ∑ c₁, ∑ b₂, ∑ c₂, f a₁ a₂ b₁ c₁ b₂ c₂ =
      ∑ b₁, ∑ c₁, ∑ b₂, ∑ c₂, ∑ a₂, f a₁ a₂ b₁ c₁ b₂ c₂ := by
    intro a₁
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_comm

/-- Pure-state purity identity for `BC`:
`‖T_{BC}‖_F^2 = 1 + 2 r_A^2 - r_B^2 - r_C^2`. -/
theorem pureState_frobNormSq_BC {ψ : Qubit3 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    frobNormSq (corrBC (pureState ψ)) =
      1 + 2 * blochSqA (pureState ψ) - blochSqB (pureState ψ) - blochSqC (pureState ψ) := by
  have hdm := pureState_isDensityMatrix hψ
  have hA := partialTraceBC_posSemidef hdm.1
  have hAtr : (partialTraceBC (pureState ψ)).trace = 1 := by
    rw [partialTraceBC_trace, hdm.2]
  have heq := congrArg Complex.re (trace_sq_partialTraceBC_eq_partialTraceA ψ)
  rw [re_trace_sq_qubit hA.isHermitian hAtr, blochSq1_partialTraceBC,
    re_trace_sq_partialTraceA hdm.1.isHermitian hdm.2] at heq
  linarith

lemma permuteCyclic_pureState (ψ : Qubit3 → ℂ) :
    permuteCyclic (pureState ψ) = pureState (ψ ∘ cycleQubits) := by
  ext i j
  simp [permuteCyclic, pureState, Matrix.vecMulVec_apply]

lemma dotProduct_star_comp_cycleQubits (ψ : Qubit3 → ℂ) :
    star (ψ ∘ cycleQubits) ⬝ᵥ (ψ ∘ cycleQubits) = star ψ ⬝ᵥ ψ := by
  simp only [dotProduct, Pi.star_apply, Function.comp_apply]
  exact Equiv.sum_comp cycleQubits (fun t => star (ψ t) * ψ t)

/-- Pure-state purity identity for `AB`:
`‖T_{AB}‖_F^2 = 1 + 2 r_C^2 - r_A^2 - r_B^2`. -/
theorem pureState_frobNormSq_AB {ψ : Qubit3 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    frobNormSq (corrAB (pureState ψ)) =
      1 + 2 * blochSqC (pureState ψ) - blochSqA (pureState ψ) - blochSqB (pureState ψ) := by
  have hψ' : star (ψ ∘ cycleQubits) ⬝ᵥ (ψ ∘ cycleQubits) = 1 := by
    rw [dotProduct_star_comp_cycleQubits, hψ]
  have h := pureState_frobNormSq_BC hψ'
  rw [← permuteCyclic_pureState, corrBC_permuteCyclic, blochSqA_permuteCyclic,
    blochSqB_permuteCyclic, blochSqC_permuteCyclic] at h
  linarith

/-- Pure-state purity identity for `CA`:
`‖T_{CA}‖_F^2 = 1 + 2 r_B^2 - r_C^2 - r_A^2`. -/
theorem pureState_frobNormSq_CA {ψ : Qubit3 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    frobNormSq (corrCA (pureState ψ)) =
      1 + 2 * blochSqB (pureState ψ) - blochSqC (pureState ψ) - blochSqA (pureState ψ) := by
  have hψ' : star ((ψ ∘ cycleQubits) ∘ cycleQubits) ⬝ᵥ ((ψ ∘ cycleQubits) ∘ cycleQubits) = 1 := by
    rw [dotProduct_star_comp_cycleQubits, dotProduct_star_comp_cycleQubits, hψ]
  have h := pureState_frobNormSq_BC hψ'
  rw [← permuteCyclic_pureState, ← permuteCyclic_pureState, corrBC_permuteCyclic,
    corrAB_permuteCyclic, blochSqA_permuteCyclic, blochSqC_permuteCyclic,
    blochSqB_permuteCyclic, blochSqA_permuteCyclic, blochSqC_permuteCyclic,
    blochSqB_permuteCyclic] at h
  linarith

/-- Pure-state sum of squared two-body sector lengths:
`‖T_{AB}‖_F^2 + ‖T_{BC}‖_F^2 + ‖T_{CA}‖_F^2 = 3`. -/
theorem pureState_frobNormSq_sum {ψ : Qubit3 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    frobNormSq (corrAB (pureState ψ)) + frobNormSq (corrBC (pureState ψ)) +
      frobNormSq (corrCA (pureState ψ)) = 3 := by
  rw [pureState_frobNormSq_AB hψ, pureState_frobNormSq_BC hψ, pureState_frobNormSq_CA hψ]
  ring

/-! ## 2. Single-Qubit Eigenbasis and Higuchi-Sudbery-Szulc Marginal Polygon Inequality -/

lemma pauliX_conjTranspose : pauliXᴴ = pauliX :=
  (pauli_isHermitian 1).eq

lemma pauliX_mul_self : pauliX * pauliX = (1 : Mat2) :=
  pauli_mul_self 1

lemma pauliX_mul_diagonal_mul_pauliX (a b : ℂ) :
    pauliX * Matrix.diagonal ![a, b] * pauliX = Matrix.diagonal ![b, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, Matrix.mul_apply, Matrix.diagonal, Matrix.vecHead, Matrix.vecTail]

/-- Every single-qubit density matrix `σ` is unitarily diagonalizable with eigenvalues
`(1 + r) / 2 ≥ (1 - r) / 2` in descending order, where `r = blochLen1 σ`. -/
lemma exists_unitary_diag_qubit {σ : Mat2} (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    ∃ U : Mat2, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * σ * U =
        Matrix.diagonal ![(((1 + blochLen1 σ) / 2 : ℝ) : ℂ), (((1 - blochLen1 σ) / 2 : ℝ) : ℂ)] := by
  let hH := hσ.isHermitian
  let U₀ : Mat2 := (hH.eigenvectorUnitary : Mat2)
  let ev : Qubit → ℝ := hH.eigenvalues
  have hU₀L : U₀ᴴ * U₀ = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU₀R : U₀ * U₀ᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hdiag₀ : U₀ᴴ * σ * U₀ = Matrix.diagonal (fun i => (ev i : ℂ)) := by
    simpa [U₀, ev, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hH.conjStarAlgAut_star_eigenvectorUnitary
  have hsum_ev : ev 0 + ev 1 = 1 := by
    have htr_diag : (U₀ᴴ * σ * U₀).trace = 1 := by
      rw [Matrix.trace_mul_cycle, hU₀R, Matrix.one_mul, htr]
    rw [hdiag₀, Matrix.trace_diagonal, Fin.sum_univ_two] at htr_diag
    have := congrArg Complex.re htr_diag
    simpa using this
  have hsq_ev : (ev 0) ^ 2 + (ev 1) ^ 2 = (1 + blochSq1 σ) / 2 := by
    have hsq_tr : ((U₀ᴴ * σ * U₀) * (U₀ᴴ * σ * U₀)).trace = (σ * σ).trace := by
      calc
        ((U₀ᴴ * σ * U₀) * (U₀ᴴ * σ * U₀)).trace
            = (U₀ᴴ * σ * (U₀ * U₀ᴴ) * σ * U₀).trace := by simp only [Matrix.mul_assoc]
        _ = (U₀ᴴ * (σ * σ) * U₀).trace := by rw [hU₀R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U₀ * U₀ᴴ * (σ * σ)).trace := by rw [Matrix.trace_mul_cycle]
        _ = (σ * σ).trace := by rw [hU₀R, Matrix.one_mul]
    rw [hdiag₀, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two] at hsq_tr
    have hre := congrArg Complex.re hsq_tr
    rw [re_trace_sq_qubit hH htr] at hre
    simpa [sq] using hre
  have hdiff_sq : (ev 0 - ev 1) ^ 2 = (blochLen1 σ) ^ 2 := by
    rw [blochLen1_sq]
    nlinarith
  by_cases hord : ev 1 ≤ ev 0
  · have hdiff : ev 0 - ev 1 = blochLen1 σ := by
      have h1 : 0 ≤ ev 0 - ev 1 := by linarith
      have h2 : 0 ≤ blochLen1 σ := blochLen1_nonneg σ
      nlinarith
    have hev0 : ev 0 = (1 + blochLen1 σ) / 2 := by linarith
    have hev1 : ev 1 = (1 - blochLen1 σ) / 2 := by linarith
    refine ⟨U₀, hU₀L, hU₀R, ?_⟩
    rw [hdiag₀]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, hev0, hev1]
  · have hdiff : ev 1 - ev 0 = blochLen1 σ := by
      have h1 : 0 ≤ ev 1 - ev 0 := by linarith
      have h2 : 0 ≤ blochLen1 σ := blochLen1_nonneg σ
      nlinarith
    have hev0 : ev 0 = (1 - blochLen1 σ) / 2 := by linarith
    have hev1 : ev 1 = (1 + blochLen1 σ) / 2 := by linarith
    refine ⟨U₀ * pauliX, ?_, ?_, ?_⟩
    · calc
        (U₀ * pauliX)ᴴ * (U₀ * pauliX)
            = pauliX * (U₀ᴴ * U₀) * pauliX := by
              rw [Matrix.conjTranspose_mul, pauliX_conjTranspose]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU₀L, Matrix.mul_one, pauliX_mul_self]
    · calc
        (U₀ * pauliX) * (U₀ * pauliX)ᴴ
            = U₀ * (pauliX * pauliX) * U₀ᴴ := by
              rw [Matrix.conjTranspose_mul, pauliX_conjTranspose]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [pauliX_mul_self, Matrix.mul_one, hU₀R]
    · have hdiag_vec : Matrix.diagonal (fun i : Qubit => (ev i : ℂ)) =
          Matrix.diagonal ![(((1 - blochLen1 σ) / 2 : ℝ) : ℂ),
            (((1 + blochLen1 σ) / 2 : ℝ) : ℂ)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, hev0, hev1]
      calc
        (U₀ * pauliX)ᴴ * σ * (U₀ * pauliX)
            = pauliX * (U₀ᴴ * σ * U₀) * pauliX := by
              rw [Matrix.conjTranspose_mul, pauliX_conjTranspose]; simp only [Matrix.mul_assoc]
        _ = pauliX * Matrix.diagonal ![(((1 - blochLen1 σ) / 2 : ℝ) : ℂ),
              (((1 + blochLen1 σ) / 2 : ℝ) : ℂ)] * pauliX := by rw [hdiag₀, hdiag_vec]
        _ = Matrix.diagonal ![(((1 + blochLen1 σ) / 2 : ℝ) : ℂ),
              (((1 - blochLen1 σ) / 2 : ℝ) : ℂ)] := pauliX_mul_diagonal_mul_pauliX _ _

/-- Action of a local unitary `V_A ⊗ V_B ⊗ V_C` on a pure state `|ψ⟩⟨ψ|` conjugates
the 1-qubit marginal `ρ_A` by `V_A`. -/
lemma partialTraceBC_pureState_localUnitary (ψ : Qubit3 → ℂ) (V_A V_B V_C : Mat2)
    (hB : V_Bᴴ * V_B = 1) (hC : V_Cᴴ * V_C = 1) :
    partialTraceBC (pureState (kron3 V_A V_B V_C *ᵥ ψ)) =
      V_A * partialTraceBC (pureState ψ) * V_Aᴴ := by
  have hBsum : ∀ y y' : Qubit, ∑ b : Qubit, V_B b y * star (V_B b y') = if y' = y then 1 else 0 := by
    intro y y'
    have h := congrFun (congrFun hB y') y
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
    calc
      ∑ b : Qubit, V_B b y * star (V_B b y')
          = ∑ b : Qubit, star (V_B b y') * V_B b y :=
            Finset.sum_congr rfl fun b _ => mul_comm _ _
      _ = if y' = y then 1 else 0 := h
  have hCsum : ∀ z z' : Qubit, ∑ c : Qubit, V_C c z * star (V_C c z') = if z' = z then 1 else 0 := by
    intro z z'
    have h := congrFun (congrFun hC z') z
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
    calc
      ∑ c : Qubit, V_C c z * star (V_C c z')
          = ∑ c : Qubit, star (V_C c z') * V_C c z :=
            Finset.sum_congr rfl fun c _ => mul_comm _ _
      _ = if z' = z then 1 else 0 := h
  ext a₁ a₂
  simp only [partialTraceBC, pureState_apply, Matrix.of_apply, mulVec, dotProduct, kron3_apply,
    Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, star_sum, star_mul]
  -- Expand LHS completely and collapse the `b` and `c` sums using unitarity of `V_B, V_C`.
  have hlhs :
      ∑ b : Qubit, ∑ c : Qubit,
        (∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit, V_A a₁ x * V_B b y * V_C c z * ψ (x, y, z)) *
        (∑ x' : Qubit, ∑ y' : Qubit, ∑ z' : Qubit,
          star (ψ (x', y', z')) * (star (V_C c z') * (star (V_B b y') * star (V_A a₂ x')))) =
      ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit, ∑ x' : Qubit, ∑ y' : Qubit, ∑ z' : Qubit,
        (V_A a₁ x * ψ (x, y, z) * star (ψ (x', y', z')) * star (V_A a₂ x')) *
          (∑ b : Qubit, V_B b y * star (V_B b y')) *
          (∑ c : Qubit, V_C c z * star (V_C c z')) := by
    have hstep : ∀ b c : Qubit,
        (∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit, V_A a₁ x * V_B b y * V_C c z * ψ (x, y, z)) *
        (∑ x' : Qubit, ∑ y' : Qubit, ∑ z' : Qubit,
          star (ψ (x', y', z')) * (star (V_C c z') * (star (V_B b y') * star (V_A a₂ x')))) =
        ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit, ∑ x' : Qubit, ∑ y' : Qubit, ∑ z' : Qubit,
          (V_A a₁ x * ψ (x, y, z) * star (ψ (x', y', z')) * star (V_A a₂ x')) *
            (V_B b y * star (V_B b y')) * (V_C c z * star (V_C c z')) := by
      intro b c
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z' _ => by ring
    simp_rw [hstep]
    -- Push `∑ c` inside, then `∑ b` inside
    have hpush : ∀ (F : Qubit → Qubit → Qubit → Qubit → Qubit → Qubit → Qubit → ℂ),
        (∑ k : Qubit, ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit, ∑ x' : Qubit, ∑ y' : Qubit, ∑ z' : Qubit,
          F k x y z x' y' z') =
        ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit, ∑ x' : Qubit, ∑ y' : Qubit, ∑ z' : Qubit, ∑ k : Qubit,
          F k x y z x' y' z' := by
      intro F
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => Finset.sum_comm
    have hpush_c : ∀ b : Qubit,
        ∑ c : Qubit, ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit, ∑ x' : Qubit, ∑ y' : Qubit, ∑ z' : Qubit,
          (V_A a₁ x * ψ (x, y, z) * star (ψ (x', y', z')) * star (V_A a₂ x')) *
            (V_B b y * star (V_B b y')) * (V_C c z * star (V_C c z')) =
        ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit, ∑ x' : Qubit, ∑ y' : Qubit, ∑ z' : Qubit,
          (V_A a₁ x * ψ (x, y, z) * star (ψ (x', y', z')) * star (V_A a₂ x')) *
            (V_B b y * star (V_B b y')) * (∑ c : Qubit, V_C c z * star (V_C c z')) := by
      intro b
      rw [hpush]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x' _ =>
        Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun z' _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hpush_c]
    rw [hpush]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x' _ =>
      Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun z' _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hlhs]
  simp_rw [hBsum, hCsum]
  -- Collapse `y' = y` and `z' = z`
  have hcol :
      ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit, ∑ x' : Qubit, ∑ y' : Qubit, ∑ z' : Qubit,
        (V_A a₁ x * ψ (x, y, z) * star (ψ (x', y', z')) * star (V_A a₂ x')) *
          (if y' = y then 1 else 0) * (if z' = z then 1 else 0) =
      ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit, ∑ x' : Qubit,
        V_A a₁ x * ψ (x, y, z) * star (ψ (x', y, z)) * star (V_A a₂ x') := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single z]
      · simp
      · intro z' _ hz'; simp [hz']
      · intro hz; exact (hz (Finset.mem_univ z)).elim
    · intro y' _ hy'
      refine Finset.sum_eq_zero fun z' _ => ?_
      simp [hy']
    · intro hy; exact (hy (Finset.mem_univ y)).elim
  rw [hcol]
  -- Match RHS
  symm
  calc
    ∑ x' : Qubit,
      (∑ x : Qubit, V_A a₁ x * ∑ y : Qubit, ∑ z : Qubit, ψ (x, y, z) * star (ψ (x', y, z))) *
        star (V_A a₂ x')
        = ∑ x' : Qubit, ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit,
            V_A a₁ x * ψ (x, y, z) * star (ψ (x', y, z)) * star (V_A a₂ x') := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ x : Qubit, ∑ y : Qubit, ∑ z : Qubit, ∑ x' : Qubit,
          V_A a₁ x * ψ (x, y, z) * star (ψ (x', y, z)) * star (V_A a₂ x') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_comm

lemma localUnitary_comp_cycleQubits (ψ : Qubit3 → ℂ) (V_A V_B V_C : Mat2) :
    (kron3 V_A V_B V_C *ᵥ ψ) ∘ cycleQubits =
      kron3 V_C V_A V_B *ᵥ (ψ ∘ cycleQubits) := by
  ext ⟨c, a, b⟩
  simp only [Function.comp_apply, cycleQubits, Equiv.coe_fn_mk, mulVec, dotProduct,
    kron3_apply, Fintype.sum_prod_type]
  -- LHS sums over `(x, y, z)` and RHS sums over `(z, x, y)`.
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

lemma kron3_mulVec_normSq {ψ : Qubit3 → ℂ} {V_A V_B V_C : Mat2}
    (hA : V_Aᴴ * V_A = 1) (hB : V_Bᴴ * V_B = 1) (hC : V_Cᴴ * V_C = 1) :
    star (kron3 V_A V_B V_C *ᵥ ψ) ⬝ᵥ (kron3 V_A V_B V_C *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    kron3_conjTranspose, kron3_mul, hA, hB, hC, kron3_one, Matrix.vecMul_one]

/-- Helper for the marginal polygon inequality once the three 1-qubit marginals are
diagonalized in descending eigenvalue order. -/
private lemma marginal_polygon_of_diag_marginals (φ : Qubit3 → ℂ)
    (rA rB rC : ℝ) (hrC : 0 ≤ rC)
    (hφ_norm : star φ ⬝ᵥ φ = 1)
    (hφA : partialTraceBC (pureState φ) =
      Matrix.diagonal ![(((1 + rA) / 2 : ℝ) : ℂ), (((1 - rA) / 2 : ℝ) : ℂ)])
    (hφB : partialTraceBC (permuteCyclic (permuteCyclic (pureState φ))) =
      Matrix.diagonal ![(((1 + rB) / 2 : ℝ) : ℂ), (((1 - rB) / 2 : ℝ) : ℂ)])
    (hφC : partialTraceBC (permuteCyclic (pureState φ)) =
      Matrix.diagonal ![(((1 + rC) / 2 : ℝ) : ℂ), (((1 - rC) / 2 : ℝ) : ℂ)]) :
    rA + rB - rC ≤ 1 := by
  set lA : ℝ := (1 - rA) / 2
  set lB : ℝ := (1 - rB) / 2
  set lC : ℝ := (1 - rC) / 2
  have hlA_eq : ∑ c : Qubit, Complex.normSq (φ (1, 0, c)) +
      ∑ c : Qubit, Complex.normSq (φ (1, 1, c)) = lA := by
    have h11 := congrArg Complex.re (congrFun (congrFun hφA 1) 1)
    simp only [partialTraceBC, pureState_apply, Matrix.of_apply, Matrix.diagonal,
      Fin.sum_univ_two, Complex.add_re, ↓reduceIte] at h11
    have hmul : ∀ b c : Qubit, (φ (1, b, c) * star (φ (1, b, c))).re =
        Complex.normSq (φ (1, b, c)) := fun b c => by
      simp [Complex.mul_conj]
    simp_rw [hmul] at h11
    simpa [Fin.sum_univ_two, lA] using h11
  have hlB_eq : ∑ c : Qubit, Complex.normSq (φ (0, 1, c)) +
      ∑ c : Qubit, Complex.normSq (φ (1, 1, c)) = lB := by
    have h11 := congrArg Complex.re (congrFun (congrFun hφB 1) 1)
    simp only [partialTraceBC, permuteCyclic, pureState_apply, Matrix.of_apply,
      Matrix.submatrix_apply, cycleQubits, Equiv.coe_fn_mk, Matrix.diagonal,
      Fin.sum_univ_two, Complex.add_re, ↓reduceIte] at h11
    have hmul : ∀ a c : Qubit, (φ (a, 1, c) * star (φ (a, 1, c))).re =
        Complex.normSq (φ (a, 1, c)) := fun a c => by
      simp [Complex.mul_conj]
    simp_rw [hmul] at h11
    simpa [Fin.sum_univ_two, lB, add_comm, add_left_comm, add_assoc] using h11
  set w : Qubit → ℂ := fun c => φ (0, 0, c)
  set S : ℝ := ∑ c : Qubit, Complex.normSq (w c)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hnorm_split :
      S + (∑ c : Qubit, Complex.normSq (φ (0, 1, c))) +
        (∑ c : Qubit, Complex.normSq (φ (1, 0, c))) +
        (∑ c : Qubit, Complex.normSq (φ (1, 1, c))) = 1 := by
    have h1 := congrArg Complex.re hφ_norm
    rw [dotProduct_star_self_eq_sum_normSq] at h1
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Complex.add_re, Complex.ofReal_re,
      Complex.one_re] at h1
    simp only [S, w, Fin.sum_univ_two]
    linarith
  have h11_nonneg : 0 ≤ ∑ c : Qubit, Complex.normSq (φ (1, 1, c)) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hS_ge : 1 - lA - lB ≤ S := by linarith
  set σC : Mat2 := partialTraceBC (permuteCyclic (pureState φ))
  have hQ_upper : (star w ⬝ᵥ (σC *ᵥ w)).re ≤ (1 - lC) * S := by
    have hval : (star w ⬝ᵥ (σC *ᵥ w)).re =
        (1 + rC) / 2 * Complex.normSq (w 0) + (1 - rC) / 2 * Complex.normSq (w 1) := by
      have hre : ∀ (r : ℝ) (z : ℂ), (star z * ((r : ℂ) * z)).re = r * Complex.normSq z := by
        intro r z
        have : star z * ((r : ℂ) * z) = (r : ℂ) * (Complex.normSq z : ℂ) := by
          calc
            star z * ((r : ℂ) * z) = (r : ℂ) * (z * star z) := by ring
            _ = (r : ℂ) * (Complex.normSq z : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
        rw [this]
        simp
      have hdot : star w ⬝ᵥ (σC *ᵥ w) =
          star (w 0) * ((((1 + rC) / 2 : ℝ) : ℂ) * w 0) +
            star (w 1) * ((((1 - rC) / 2 : ℝ) : ℂ) * w 1) := by
        simp [σC, hφC, lC, dotProduct, mulVec, Matrix.diagonal, Fin.sum_univ_two]
      rw [hdot, Complex.add_re, hre, hre]
    rw [hval]
    have hS_exp : S = Complex.normSq (w 0) + Complex.normSq (w 1) := by
      simp [S, Fin.sum_univ_two]
    rw [hS_exp]
    have h1lC : 1 - lC = (1 + rC) / 2 := by simp only [lC]; ring
    rw [h1lC]
    nlinarith [Complex.normSq_nonneg (w 1)]
  have hQ_lower : S ^ 2 ≤ (star w ⬝ᵥ (σC *ᵥ w)).re := by
    have hsum : star w ⬝ᵥ (σC *ᵥ w) =
        ∑ a : Qubit, ∑ b : Qubit,
          (Complex.normSq (∑ c : Qubit, star (w c) * φ (a, b, c)) : ℂ) := by
      simp only [σC, partialTraceBC, permuteCyclic, pureState_apply, Matrix.of_apply,
        Matrix.submatrix_apply, cycleQubits, Equiv.coe_fn_mk, dotProduct, mulVec, Pi.star_apply]
      have hterm : ∀ a b : Qubit,
          (Complex.normSq (∑ c : Qubit, star (w c) * φ (a, b, c)) : ℂ) =
          ∑ c₁ : Qubit, ∑ c₂ : Qubit,
            star (w c₁) * (φ (a, b, c₁) * star (φ (a, b, c₂)) * w c₂) := by
        intro a b
        rw [← Complex.mul_conj]
        simp only [map_sum, map_mul, ← Complex.star_def, star_star]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₂ _ => by ring
      simp_rw [hterm]
      calc
        ∑ c₁ : Qubit, star (w c₁) *
          ∑ c₂ : Qubit, (∑ a : Qubit, ∑ b : Qubit, φ (a, b, c₁) * star (φ (a, b, c₂))) * w c₂
            = ∑ c₁ : Qubit, ∑ c₂ : Qubit, ∑ a : Qubit, ∑ b : Qubit,
                star (w c₁) * (φ (a, b, c₁) * star (φ (a, b, c₂)) * w c₂) := by
              refine Finset.sum_congr rfl fun c₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c₂ _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ c₁ : Qubit, ∑ a : Qubit, ∑ b : Qubit, ∑ c₂ : Qubit,
              star (w c₁) * (φ (a, b, c₁) * star (φ (a, b, c₂)) * w c₂) := by
              refine Finset.sum_congr rfl fun c₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Qubit, ∑ b : Qubit, ∑ c₁ : Qubit, ∑ c₂ : Qubit,
              star (w c₁) * (φ (a, b, c₁) * star (φ (a, b, c₂)) * w c₂) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hsum, Complex.re_sum]
    have hre : ∀ a : Qubit,
        (∑ b : Qubit, (Complex.normSq (∑ c : Qubit, star (w c) * φ (a, b, c)) : ℂ)).re =
        ∑ b : Qubit, Complex.normSq (∑ c : Qubit, star (w c) * φ (a, b, c)) := fun a => by
      rw [Complex.re_sum]
      simp
    simp_rw [hre]
    have h00 : Complex.normSq (∑ c : Qubit, star (w c) * φ (0, 0, c)) = S ^ 2 := by
      have hinner : ∑ c : Qubit, star (w c) * φ (0, 0, c) = (S : ℂ) := by
        simp only [S, w, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      rw [hinner, Complex.normSq_ofReal, sq]
    calc
      S ^ 2 = Complex.normSq (∑ c : Qubit, star (w c) * φ (0, 0, c)) := h00.symm
      _ ≤ ∑ b : Qubit, Complex.normSq (∑ c : Qubit, star (w c) * φ (0, b, c)) :=
            Finset.single_le_sum (f := fun b : Qubit => Complex.normSq (∑ c : Qubit, star (w c) * φ (0, b, c)))
              (fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ (0 : Qubit))
      _ ≤ ∑ a : Qubit, ∑ b : Qubit, Complex.normSq (∑ c : Qubit, star (w c) * φ (a, b, c)) :=
            Finset.single_le_sum (f := fun a : Qubit => ∑ b : Qubit, Complex.normSq (∑ c : Qubit, star (w c) * φ (a, b, c)))
              (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ (0 : Qubit))
  have h1lC_nonneg : 0 ≤ 1 - lC := by
    simp only [lC]; linarith
  have hS_sq_le : S ^ 2 ≤ (1 - lC) * S := le_trans hQ_lower hQ_upper
  have hS_le : S ≤ 1 - lC := by
    by_cases hS0 : S = 0
    · linarith
    · have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
      have hmul : S * S ≤ (1 - lC) * S := by simpa [sq] using hS_sq_le
      exact le_of_mul_le_mul_right hmul hSpos
  have hl_ineq : 1 - lA - lB ≤ 1 - lC := le_trans hS_ge hS_le
  simp only [lA, lB, lC] at hl_ineq
  linarith

/-- Higuchi-Sudbery-Szulc three-qubit marginal polygon inequality:
`r_A + r_B - r_C ≤ 1` for every normalized three-qubit pure state `ψ`. -/
theorem pureState_marginal_polygon {ψ : Qubit3 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    blochA (pureState ψ) + blochB (pureState ψ) - blochC (pureState ψ) ≤ 1 := by
  have hdm := pureState_isDensityMatrix hψ
  let ρA := partialTraceBC (pureState ψ)
  let ρC := partialTraceBC (permuteCyclic (pureState ψ))
  let ρB := partialTraceBC (permuteCyclic (permuteCyclic (pureState ψ)))
  have hdmA : ρA.PosSemidef ∧ ρA.trace = 1 :=
    ⟨partialTraceBC_posSemidef hdm.1, by rw [partialTraceBC_trace, hdm.2]⟩
  have hdmC : ρC.PosSemidef ∧ ρC.trace = 1 :=
    ⟨partialTraceBC_posSemidef (permuteCyclic_posSemidef hdm.1),
      by rw [partialTraceBC_trace, permuteCyclic_trace, hdm.2]⟩
  have hdmB : ρB.PosSemidef ∧ ρB.trace = 1 :=
    ⟨partialTraceBC_posSemidef (permuteCyclic_posSemidef (permuteCyclic_posSemidef hdm.1)),
      by rw [partialTraceBC_trace, permuteCyclic_trace, permuteCyclic_trace, hdm.2]⟩
  obtain ⟨U_A, _, hUAR, hdiagA⟩ := exists_unitary_diag_qubit hdmA.1 hdmA.2
  obtain ⟨U_B, _, hUBR, hdiagB⟩ := exists_unitary_diag_qubit hdmB.1 hdmB.2
  obtain ⟨U_C, _, hUCR, hdiagC⟩ := exists_unitary_diag_qubit hdmC.1 hdmC.2
  have hblA : blochLen1 ρA = blochA (pureState ψ) := by
    simp only [blochLen1, blochA, ρA, blochSq1_partialTraceBC]
  have hblC : blochLen1 ρC = blochC (pureState ψ) := by
    simp only [blochLen1, blochC, ρC, blochSq1_partialTraceBC, blochSqA_permuteCyclic]
  have hblB : blochLen1 ρB = blochB (pureState ψ) := by
    simp only [blochLen1, blochB, ρB, blochSq1_partialTraceBC, blochSqA_permuteCyclic,
      blochSqC_permuteCyclic]
  let φ : Qubit3 → ℂ := kron3 U_Aᴴ U_Bᴴ U_Cᴴ *ᵥ ψ
  have hUA' : (U_Aᴴ)ᴴ * U_Aᴴ = 1 := by simpa using hUAR
  have hUB' : (U_Bᴴ)ᴴ * U_Bᴴ = 1 := by simpa using hUBR
  have hUC' : (U_Cᴴ)ᴴ * U_Cᴴ = 1 := by simpa using hUCR
  have hφ_norm : star φ ⬝ᵥ φ = 1 := by
    rw [kron3_mulVec_normSq hUA' hUB' hUC', hψ]
  have hφA : partialTraceBC (pureState φ) =
      Matrix.diagonal ![(((1 + blochA (pureState ψ)) / 2 : ℝ) : ℂ),
        (((1 - blochA (pureState ψ)) / 2 : ℝ) : ℂ)] := by
    have h1 := partialTraceBC_pureState_localUnitary ψ U_Aᴴ U_Bᴴ U_Cᴴ hUB' hUC'
    rw [Matrix.conjTranspose_conjTranspose] at h1
    simpa [φ, ρA, hblA] using h1.trans hdiagA
  have hφC : partialTraceBC (permuteCyclic (pureState φ)) =
      Matrix.diagonal ![(((1 + blochC (pureState ψ)) / 2 : ℝ) : ℂ),
        (((1 - blochC (pureState ψ)) / 2 : ℝ) : ℂ)] := by
    rw [permuteCyclic_pureState, localUnitary_comp_cycleQubits]
    have h1 := partialTraceBC_pureState_localUnitary (ψ ∘ cycleQubits) U_Cᴴ U_Aᴴ U_Bᴴ hUA' hUB'
    rw [Matrix.conjTranspose_conjTranspose] at h1
    have hρC : partialTraceBC (pureState (ψ ∘ cycleQubits)) = ρC := by
      simp [ρC, permuteCyclic_pureState]
    rw [hρC] at h1
    simpa [hblC] using h1.trans hdiagC
  have hφB : partialTraceBC (permuteCyclic (permuteCyclic (pureState φ))) =
      Matrix.diagonal ![(((1 + blochB (pureState ψ)) / 2 : ℝ) : ℂ),
        (((1 - blochB (pureState ψ)) / 2 : ℝ) : ℂ)] := by
    rw [permuteCyclic_pureState, permuteCyclic_pureState, localUnitary_comp_cycleQubits,
      localUnitary_comp_cycleQubits]
    have h1 := partialTraceBC_pureState_localUnitary ((ψ ∘ cycleQubits) ∘ cycleQubits)
      U_Bᴴ U_Cᴴ U_Aᴴ hUC' hUA'
    rw [Matrix.conjTranspose_conjTranspose] at h1
    have hρB : partialTraceBC (pureState ((ψ ∘ cycleQubits) ∘ cycleQubits)) = ρB := by
      simp [ρB, permuteCyclic_pureState]
    rw [hρB] at h1
    simpa [hblB] using h1.trans hdiagB
  exact marginal_polygon_of_diag_marginals φ (blochA (pureState ψ)) (blochB (pureState ψ))
    (blochC (pureState ψ)) (blochC_nonneg _) hφ_norm hφA hφB hφC

/-! ## 3. Elementary Algebraic Implication and Pure-State Signed Sector-Length Bounds -/

/-- Purely algebraic proof of the key implication in Section 2:
If `x, y, z ≥ 0`, `x^2 + y^2 + z^2 = 1`, and `r₁, r₂, r₃ ≥ 0` satisfy
`r₁^2 - r₃^2 = x^2 - z^2`, `r₂^2 - r₃^2 = y^2 - z^2`, and `r₁ + r₂ - r₃ ≤ 1`,
then `x + y - z ≤ 1`.

Instead of calculus on `g(u)`, this uses the exact quartic sum-of-squares identity
`4(u^2 + x^2 - z^2)(u^2 + y^2 - z^2) - (3z^2 + 2u - u^2)^2`
`= (u - z)^2 (3u^2 + (6z + 4)u + 3z^2 + 8z) + 4(x^2 y^2 - (z + z^2)^2)`. -/
theorem algebraic_signed_implication {x y z r₁ r₂ r₃ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxyz : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr₃ : 0 ≤ r₃)
    (h1 : r₁ ^ 2 - r₃ ^ 2 = x ^ 2 - z ^ 2)
    (h2 : r₂ ^ 2 - r₃ ^ 2 = y ^ 2 - z ^ 2)
    (hpoly : r₁ + r₂ - r₃ ≤ 1) :
    x + y - z ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hx1 : x ≤ 1 := by
    have : x ^ 2 ≤ 1 := by linarith [sq_nonneg y, sq_nonneg z]
    nlinarith [sq_nonneg (x - 1)]
  have hy1 : y ≤ 1 := by
    have : y ^ 2 ≤ 1 := by linarith [sq_nonneg x, sq_nonneg z]
    nlinarith [sq_nonneg (y - 1)]
  have hxz : z < x := by linarith
  have hyz : z < y := by linarith
  have hr1_sq_pos : 0 < r₁ ^ 2 := by
    have : z ^ 2 < x ^ 2 := by nlinarith
    linarith [sq_nonneg r₃]
  have hr2_sq_pos : 0 < r₂ ^ 2 := by
    have : z ^ 2 < y ^ 2 := by nlinarith
    linarith [sq_nonneg r₃]
  have hr1_pos : 0 < r₁ := lt_of_le_of_ne hr₁ (fun h => by rw [← h] at hr1_sq_pos; norm_num at hr1_sq_pos)
  have hr2_pos : 0 < r₂ := lt_of_le_of_ne hr₂ (fun h => by rw [← h] at hr2_sq_pos; norm_num at hr2_sq_pos)
  have hxy : z + z ^ 2 < x * y := by
    have hsq : (1 + z) ^ 2 < (x + y) ^ 2 := by
      have h1 : 0 < x + y - (1 + z) := by linarith
      have h2 : 0 < x + y + (1 + z) := by linarith
      have h3 : 0 < (x + y - (1 + z)) * (x + y + (1 + z)) := mul_pos h1 h2
      linarith
    linarith
  have hxy_sq : (z + z ^ 2) ^ 2 < x ^ 2 * y ^ 2 := by
    have h1 : 0 < x * y - (z + z ^ 2) := by linarith
    have h2 : 0 < x * y + (z + z ^ 2) := by nlinarith [mul_nonneg hx hy]
    have h3 : 0 < (x * y - (z + z ^ 2)) * (x * y + (z + z ^ 2)) := mul_pos h1 h2
    linarith
  have hr12_sq : (r₁ + r₂) ^ 2 ≤ (1 + r₃) ^ 2 := by
    have h1 : 0 ≤ (1 + r₃) - (r₁ + r₂) := by linarith
    have h2 : 0 ≤ (1 + r₃) + (r₁ + r₂) := by linarith
    have h3 : 0 ≤ ((1 + r₃) - (r₁ + r₂)) * ((1 + r₃) + (r₁ + r₂)) := mul_nonneg h1 h2
    linarith
  have h2r12 : 2 * r₁ * r₂ ≤ 3 * z ^ 2 + 2 * r₃ - r₃ ^ 2 := by
    linarith [hr12_sq, h1, h2, hxyz]
  have h4r12 : 4 * r₁ ^ 2 * r₂ ^ 2 ≤ (3 * z ^ 2 + 2 * r₃ - r₃ ^ 2) ^ 2 := by
    have hpos : 0 < 2 * r₁ * r₂ := by positivity
    have h1 : 0 ≤ (3 * z ^ 2 + 2 * r₃ - r₃ ^ 2) - 2 * r₁ * r₂ := by linarith
    have h2 : 0 ≤ (3 * z ^ 2 + 2 * r₃ - r₃ ^ 2) + 2 * r₁ * r₂ := by linarith
    have h3 : 0 ≤ ((3 * z ^ 2 + 2 * r₃ - r₃ ^ 2) - 2 * r₁ * r₂) *
        ((3 * z ^ 2 + 2 * r₃ - r₃ ^ 2) + 2 * r₁ * r₂) := mul_nonneg h1 h2
    linarith
  have hident :
      4 * r₁ ^ 2 * r₂ ^ 2 - (3 * z ^ 2 + 2 * r₃ - r₃ ^ 2) ^ 2 =
        (r₃ - z) ^ 2 * (3 * r₃ ^ 2 + (6 * z + 4) * r₃ + 3 * z ^ 2 + 8 * z) +
          4 * (x ^ 2 * y ^ 2 - (z + z ^ 2) ^ 2) := by
    have hr1_eq : r₁ ^ 2 = r₃ ^ 2 + x ^ 2 - z ^ 2 := by linarith
    have hr2_eq : r₂ ^ 2 = r₃ ^ 2 + y ^ 2 - z ^ 2 := by linarith
    have hxy_sum : x ^ 2 + y ^ 2 = 1 - z ^ 2 := by linarith
    calc
      4 * r₁ ^ 2 * r₂ ^ 2 - (3 * z ^ 2 + 2 * r₃ - r₃ ^ 2) ^ 2
          = 4 * (r₃ ^ 2 + x ^ 2 - z ^ 2) * (r₃ ^ 2 + y ^ 2 - z ^ 2) -
              (3 * z ^ 2 + 2 * r₃ - r₃ ^ 2) ^ 2 := by rw [hr1_eq, hr2_eq]
      _ = 4 * r₃ ^ 4 + 4 * (x ^ 2 + y ^ 2 - 2 * z ^ 2) * r₃ ^ 2 +
            4 * (x ^ 2 * y ^ 2 - z ^ 2 * (x ^ 2 + y ^ 2) + z ^ 4) -
            (3 * z ^ 2 + 2 * r₃ - r₃ ^ 2) ^ 2 := by ring
      _ = 4 * r₃ ^ 4 + 4 * (1 - z ^ 2 - 2 * z ^ 2) * r₃ ^ 2 +
            4 * (x ^ 2 * y ^ 2 - z ^ 2 * (1 - z ^ 2) + z ^ 4) -
            (3 * z ^ 2 + 2 * r₃ - r₃ ^ 2) ^ 2 := by rw [hxy_sum]
      _ = (r₃ - z) ^ 2 * (3 * r₃ ^ 2 + (6 * z + 4) * r₃ + 3 * z ^ 2 + 8 * z) +
            4 * (x ^ 2 * y ^ 2 - (z + z ^ 2) ^ 2) := by ring
  have hterm1 : 0 ≤ (r₃ - z) ^ 2 * (3 * r₃ ^ 2 + (6 * z + 4) * r₃ + 3 * z ^ 2 + 8 * z) := by
    positivity
  linarith

/-- Pure-state signed sector-length bound: `‖T_{BC}‖_F + ‖T_{CA}‖_F - ‖T_{AB}‖_F ≤ √3`. -/
theorem pureState_signed_BC_CA_sub_AB {ψ : Qubit3 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    frobNorm (corrBC (pureState ψ)) + frobNorm (corrCA (pureState ψ)) -
      frobNorm (corrAB (pureState ψ)) ≤ Real.sqrt 3 := by
  let h3 := Real.sqrt 3
  have hh3_pos : 0 < h3 := Real.sqrt_pos.mpr (by norm_num)
  have hh3_sq : h3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let x := frobNorm (corrBC (pureState ψ)) / h3
  let y := frobNorm (corrCA (pureState ψ)) / h3
  let z := frobNorm (corrAB (pureState ψ)) / h3
  have hx : 0 ≤ x := div_nonneg (frobNorm_nonneg _) hh3_pos.le
  have hy : 0 ≤ y := div_nonneg (frobNorm_nonneg _) hh3_pos.le
  have hz : 0 ≤ z := div_nonneg (frobNorm_nonneg _) hh3_pos.le
  have hxyz : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    simp only [x, y, z, div_pow, frobNorm_sq, hh3_sq]
    have hsum := pureState_frobNormSq_sum hψ
    linarith
  have h1 : (blochA (pureState ψ)) ^ 2 - (blochC (pureState ψ)) ^ 2 = x ^ 2 - z ^ 2 := by
    simp only [x, z, div_pow, frobNorm_sq, hh3_sq, blochA_sq, blochC_sq]
    rw [pureState_frobNormSq_BC hψ, pureState_frobNormSq_AB hψ]
    ring
  have h2 : (blochB (pureState ψ)) ^ 2 - (blochC (pureState ψ)) ^ 2 = y ^ 2 - z ^ 2 := by
    simp only [y, z, div_pow, frobNorm_sq, hh3_sq, blochB_sq, blochC_sq]
    rw [pureState_frobNormSq_CA hψ, pureState_frobNormSq_AB hψ]
    ring
  have himp := algebraic_signed_implication hx hy hz hxyz
    (blochA_nonneg _) (blochB_nonneg _) (blochC_nonneg _) h1 h2 (pureState_marginal_polygon hψ)
  have hmul : (x + y - z) * h3 ≤ 1 * h3 := mul_le_mul_of_nonneg_right himp hh3_pos.le
  have hlhs : (x + y - z) * h3 =
      frobNorm (corrBC (pureState ψ)) + frobNorm (corrCA (pureState ψ)) -
        frobNorm (corrAB (pureState ψ)) := by
    simp only [x, y, z]
    field_simp [hh3_pos.ne']
  linarith

/-- Pure-state signed sector-length bound: `‖T_{AB}‖_F + ‖T_{BC}‖_F - ‖T_{CA}‖_F ≤ √3`. -/
theorem pureState_signed_AB_BC_sub_CA {ψ : Qubit3 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    frobNorm (corrAB (pureState ψ)) + frobNorm (corrBC (pureState ψ)) -
      frobNorm (corrCA (pureState ψ)) ≤ Real.sqrt 3 := by
  have hψ' : star (ψ ∘ cycleQubits) ⬝ᵥ (ψ ∘ cycleQubits) = 1 := by
    rw [dotProduct_star_comp_cycleQubits, hψ]
  have h := pureState_signed_BC_CA_sub_AB hψ'
  rw [← permuteCyclic_pureState, corrBC_permuteCyclic, corrCA_permuteCyclic,
    corrAB_permuteCyclic] at h
  exact h

/-- Pure-state signed sector-length bound: `‖T_{AB}‖_F + ‖T_{CA}‖_F - ‖T_{BC}‖_F ≤ √3`. -/
theorem pureState_signed_AB_CA_sub_BC {ψ : Qubit3 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    frobNorm (corrAB (pureState ψ)) + frobNorm (corrCA (pureState ψ)) -
      frobNorm (corrBC (pureState ψ)) ≤ Real.sqrt 3 := by
  have hψ' : star (ψ ∘ cycleQubits) ⬝ᵥ (ψ ∘ cycleQubits) = 1 := by
    rw [dotProduct_star_comp_cycleQubits, hψ]
  have h := pureState_signed_AB_BC_sub_CA hψ'
  rw [← permuteCyclic_pureState, corrAB_permuteCyclic, corrBC_permuteCyclic,
    corrCA_permuteCyclic] at h
  linarith

end ShravanMorelli

