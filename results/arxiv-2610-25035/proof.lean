import OMAStatements.S_arxiv_2610_25035

namespace OMA.SaddleEigenvalues

open Matrix
open scoped BigOperators

lemma saddleTransport {n : ℕ} (Q A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    (Q *ᵥ u) ⬝ᵥ (A *ᵥ (Q *ᵥ v)) = u ⬝ᵥ ((Qᵀ * A * Q) *ᵥ v) := by
  rw [← vecMul_transpose Q u, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

lemma saddleWeightedSum {n : ℕ} (d u v : Fin n → ℝ) :
    u ⬝ᵥ (diagonal d *ᵥ v) = ∑ i, d i * u i * v i := by
  simp only [dotProduct, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma saddleDiagonalNonpos {n : ℕ} (d : Fin n → ℝ)
    (h : ∀ i j, i ≠ j → d i * d j ≤ 0) (u v : Fin n → ℝ) :
    (u ⬝ᵥ (diagonal d *ᵥ u)) * (v ⬝ᵥ (diagonal d *ᵥ v)) -
      (u ⬝ᵥ (diagonal d *ᵥ v)) ^ 2 ≤ 0 := by
  let a := fun i => d i * u i * u i
  let b := fun i => d i * v i * v i
  let c := fun i => d i * u i * v i
  have hexpand :
      (∑ i, ∑ j, d i * d j * (u i * v j - u j * v i) ^ 2) =
        2 * ((∑ i, a i) * (∑ i, b i) - (∑ i, c i) ^ 2) := by
    calc
      _ = ∑ i, ∑ j, ((a i * b j - c i * c j) + (a j * b i - c i * c j)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        dsimp [a, b, c]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [show (∑ i, ∑ j, a j * b i) = ∑ i, ∑ j, a i * b j from Finset.sum_comm]
        have hprod (f g : Fin n → ℝ) :
            (∑ i, ∑ j, f i * g j) = (∑ i, f i) * (∑ j, g j) := by
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum]
        simp only [hprod]
        ring
  have hsum : (∑ i, ∑ j, d i * d j * (u i * v j - u j * v i) ^ 2) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    apply Finset.sum_nonpos
    intro j _
    by_cases hij : i = j
    · subst j
      simp
    · exact mul_nonpos_of_nonpos_of_nonneg (h i j hij) (sq_nonneg _)
  rw [hexpand] at hsum
  simp only [saddleWeightedSum]
  change (∑ i, a i) * (∑ i, b i) - (∑ i, c i) ^ 2 ≤ 0
  linarith

lemma saddlePairwiseIff {n : ℕ} (d : Fin n → ℝ) :
    (∀ i j, i ≠ j → d i * d j ≤ 0) ↔
      ((Finset.univ.filter fun i => 0 < d i).card ≤ 1 ∧
        (Finset.univ.filter fun i => d i < 0).card ≤ 1) := by
  simp only [Finset.card_le_one, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    constructor
    · intro i hi j hj
      by_contra hij
      exact (not_lt_of_ge (h i j hij)) (mul_pos hi hj)
    · intro i hi j hj
      by_contra hij
      exact (not_lt_of_ge (h i j hij)) (mul_pos_of_neg_of_neg hi hj)
  · rintro ⟨hp, hn⟩ i j hij
    by_contra! h
    rcases mul_pos_iff.mp h with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact hij (hp i hi j hj)
    · exact hij (hn i hi j hj)

end OMA.SaddleEigenvalues

open Matrix OMA.SaddleEigenvalues in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25035.main := by
  intro n A hA
  let Q : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  have hleft : Qᵀ * Q = 1 := by
    simpa [Q, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.property
  have hright : Q * Qᵀ = 1 := by
    simpa [Q, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.property
  have hdiagonal : Qᵀ * A * Q = diagonal hA.eigenvalues := by
    simpa [Q, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hA.conjStarAlgAut_star_eigenvectorUnitary
  have hdot (u v : Fin n → ℝ) :
      (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
    simpa only [one_mulVec, mul_one, hleft] using saddleTransport Q 1 u v
  have hbilinear (u v : Fin n → ℝ) :
      (Q *ᵥ u) ⬝ᵥ (A *ᵥ (Q *ᵥ v)) = u ⬝ᵥ (diagonal hA.eigenvalues *ᵥ v) := by
    rw [saddleTransport, hdiagonal]
  constructor
  · intro hs
    apply (saddlePairwiseIff hA.eigenvalues).mp
    intro i j hij
    let u : Fin n → ℝ := Pi.single i 1
    let v : Fin n → ℝ := Pi.single j 1
    have huu : u ⬝ᵥ u = 1 := by simp [u]
    have hvv : v ⬝ᵥ v = 1 := by simp [v]
    have huv : u ⬝ᵥ v = 0 := by simp [u, v, hij]
    have h := hs (Q *ᵥ u) (Q *ᵥ v) (by rwa [hdot]) (by rwa [hdot]) (by rwa [hdot])
    simp only [hbilinear] at h
    simpa [u, v, single_dotProduct, mulVec_diagonal, Pi.single_apply, hij] using h
  · intro hs u v _ _ _
    let x := Qᵀ *ᵥ u
    let y := Qᵀ *ᵥ v
    have hx : Q *ᵥ x = u := by simp only [x, mulVec_mulVec, hright, one_mulVec]
    have hy : Q *ᵥ y = v := by simp only [y, mulVec_mulVec, hright, one_mulVec]
    have h := saddleDiagonalNonpos hA.eigenvalues ((saddlePairwiseIff hA.eigenvalues).mpr hs) x y
    simpa only [← hbilinear, hx, hy] using h
