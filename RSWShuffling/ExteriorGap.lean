module

public import RSWShuffling.PairSpaces

@[expose] public section

/-!
# Exterior-Power Representations, 2x2 Gram-Weight Spectral Lifting, and Gap-Binomial Identities

This module provides the shared spectral and exterior-algebra engine used to prove Theorems 2, 3,
and 4 of Reiner-Saliola-Welker (Sections 5 and 6 of `paper.tex`):
- Reversal permutation `revPerm n` and its commutation with `nu R lam` in `ℝ[S_n]`;
- General `2 x 2` Gram-weight eigenvalue lifting (`exists_two_irrational_eigs_of_gram_weight`) and
  placement-column Gram expansion (`vecDot_evalRep_nu_gram`) for any orthogonal `S_n`-representation;
- Exterior-power spaces `AltIdx n r`, `AltVec n r`, orthogonal `S_n`-action `rhoAlt n r`,
  contraction `iotaU`, exterior multiplication `wedgeU`, orthogonal projector `projAlt` onto
  `Λ^{r+1} V_0`, and reversal projector `projRevAlt`;
- Weak-composition gap bijection `altIdxEquivWeakComp` and the Master Gap-Binomial Summation Lemma
  `sum_weakComp_prod_choose`, single-gap product linearization `choose_mul_choose_eq_sum`,
  contraction of gap monomials `iotaU_gapMonom`, and the `r = 2` pair-gap equivalence.
-/

namespace RSWShuffling

open Finset BigOperators

/-! ## Section 1: Position Reversal and Commutation with `nu_lam` -/

/-- Position reversal permutation `i ↦ n - 1 - i` on `Fin n`. -/
def revPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := by apply Fin.ext; dsimp only; omega
  right_inv i := by apply Fin.ext; dsimp only; omega

@[simp] lemma revPerm_val (n : ℕ) (i : Fin n) : (revPerm n i).val = n - 1 - i.val := rfl

@[simp] lemma revPerm_inv (n : ℕ) : (revPerm n)⁻¹ = revPerm n := rfl

@[simp] lemma revPerm_involutive (n : ℕ) (i : Fin n) : revPerm n (revPerm n i) = i := by
  apply Fin.ext; simp; omega

lemma revPerm_mul_self (n : ℕ) : revPerm n * revPerm n = 1 := by
  ext i; simp [Equiv.Perm.mul_apply]

lemma revPerm_lt_iff {n : ℕ} (i j : Fin n) : revPerm n i < revPerm n j ↔ j < i := by
  simp only [Fin.lt_def, revPerm_val]
  omega

/-- Conjugating a permutation `w` by `revPerm n` preserves `noninv lam w`. -/
lemma noninv_conj_revPerm {n : ℕ} (lam : Nat.Partition n) (w : Equiv.Perm (Fin n)) :
    noninv lam (revPerm n * w * revPerm n) = noninv lam w := by
  unfold noninv
  refine Finset.card_bij (fun P _ => mapSetPartition (revPerm n) P) ?_ ?_ ?_
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    refine ⟨by rw [blockType_mapSetPartition, hP.1], ?_⟩
    intro B' hB' x hx y hy hxy
    rcases Finset.mem_map.mp hB' with ⟨B, hB, rfl⟩
    rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
    simp only [Equiv.toEmbedding_apply] at hxy ⊢
    have hji : j < i := (revPerm_lt_iff i j).mp hxy
    have hw := hP.2 B hB j hj i hi hji
    change revPerm n (w (revPerm n j)) < revPerm n (w (revPerm n i)) at hw
    exact (revPerm_lt_iff _ _).mp hw
  · intro P₁ _ P₂ _ h
    have h' := congrArg (mapSetPartition (revPerm n)) h
    have hinv : ∀ P, mapSetPartition (revPerm n) (mapSetPartition (revPerm n) P) = P := fun P => by
      simpa [revPerm_inv] using mapSetPartition_inv (revPerm n) P
    rwa [hinv, hinv] at h'
  · intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
    refine ⟨mapSetPartition (revPerm n) Q, ?_, by simpa [revPerm_inv] using mapSetPartition_inv (revPerm n) Q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rw [blockType_mapSetPartition, hQ.1], ?_⟩
    intro B' hB' x hx y hy hxy
    rcases Finset.mem_map.mp hB' with ⟨B, hB, rfl⟩
    rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨j, hj, rfl⟩
    simp only [Equiv.toEmbedding_apply] at hxy ⊢
    have hji : j < i := (revPerm_lt_iff i j).mp hxy
    have hw : w j < w i := hQ.2 B hB j hj i hi hji
    change revPerm n (w (revPerm n (revPerm n i))) < revPerm n (w (revPerm n (revPerm n j)))
    rw [revPerm_involutive, revPerm_involutive, revPerm_lt_iff]
    exact hw

/-- Position reversal commutes with `nu ℝ lam` in the group algebra `ℝ[S_n]`. -/
theorem nu_comm_revPerm {n : ℕ} (lam : Nat.Partition n) :
    MonoidAlgebra.single (revPerm n) (1 : ℝ) * nu ℝ lam =
      nu ℝ lam * MonoidAlgebra.single (revPerm n) (1 : ℝ) := by
  ext w
  rw [monoidAlgebra_coeff_mul_univ, monoidAlgebra_coeff_mul_univ]
  have hL : (∑ a : Equiv.Perm (Fin n),
      (MonoidAlgebra.single (revPerm n) (1 : ℝ)).coeff a * (nu ℝ lam).coeff (a⁻¹ * w)) =
      (noninv lam (revPerm n * w) : ℝ) := by
    rw [Finset.sum_eq_single (revPerm n)]
    · simp [nu_coeff]
    · intro a _ ha; simp [ha.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (∑ a : Equiv.Perm (Fin n),
      (nu ℝ lam).coeff a * (MonoidAlgebra.single (revPerm n) (1 : ℝ)).coeff (a⁻¹ * w)) =
      (noninv lam (w * revPerm n) : ℝ) := by
    rw [Finset.sum_eq_single (w * revPerm n)]
    · have hmul : (w * revPerm n)⁻¹ * w = revPerm n := by
        rw [mul_inv_rev, revPerm_inv, mul_assoc, inv_mul_cancel, mul_one]
      rw [hmul]; simp [nu_coeff]
    · intro a _ ha
      have hne : a⁻¹ * w ≠ revPerm n := by
        intro h
        apply ha
        calc a = a * (revPerm n * revPerm n) := by rw [revPerm_mul_self, mul_one]
          _ = a * ((a⁻¹ * w) * revPerm n) := by rw [h]
          _ = w * revPerm n := by group
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]
  have heq : revPerm n * w = revPerm n * (w * revPerm n) * revPerm n := by
    rw [mul_assoc, mul_assoc, revPerm_mul_self, mul_one]
  rw [heq, noninv_conj_revPerm]

/-- In ANY real `S_n`-representation `ρ`, `ρ (revPerm n)` commutes with `evalRep ρ (nu ℝ lam)`. -/
lemma rho_revPerm_comm_evalRep_nu {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Equiv.Perm (Fin n) →* (V →ₗ[ℝ] V)) (lam : Nat.Partition n) :
    ρ (revPerm n) * evalRep ρ (nu ℝ lam) = evalRep ρ (nu ℝ lam) * ρ (revPerm n) := by
  have h := congrArg (evalRep ρ) (nu_comm_revPerm lam)
  rw [evalRep_mul, evalRep_mul, evalRep_single, one_smul] at h
  exact h

/-! ## Section 2: General `2 x 2` Gram-Weight Eigenvalue Lifting -/

/-- Standard Euclidean inner product on a finite-coordinate real vector space `ι → ℝ`. -/
def vecDot {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  ∑ i : ι, u i * v i

lemma vecDot_comm {ι : Type*} [Fintype ι] (u v : ι → ℝ) : vecDot u v = vecDot v u := by
  unfold vecDot; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma vecDot_add_left {ι : Type*} [Fintype ι] (u₁ u₂ v : ι → ℝ) :
    vecDot (u₁ + u₂) v = vecDot u₁ v + vecDot u₂ v := by
  simp [vecDot, add_mul, Finset.sum_add_distrib]

lemma vecDot_add_right {ι : Type*} [Fintype ι] (u v₁ v₂ : ι → ℝ) :
    vecDot u (v₁ + v₂) = vecDot u v₁ + vecDot u v₂ := by
  simp [vecDot, mul_add, Finset.sum_add_distrib]

lemma vecDot_sub_left {ι : Type*} [Fintype ι] (u₁ u₂ v : ι → ℝ) :
    vecDot (u₁ - u₂) v = vecDot u₁ v - vecDot u₂ v := by
  simp [vecDot, sub_mul, Finset.sum_sub_distrib]

lemma vecDot_sub_right {ι : Type*} [Fintype ι] (u v₁ v₂ : ι → ℝ) :
    vecDot u (v₁ - v₂) = vecDot u v₁ - vecDot u v₂ := by
  simp [vecDot, mul_sub, Finset.sum_sub_distrib]

lemma vecDot_smul_left {ι : Type*} [Fintype ι] (c : ℝ) (u v : ι → ℝ) :
    vecDot (c • u) v = c * vecDot u v := by
  simp [vecDot, Finset.mul_sum, mul_assoc]

lemma vecDot_smul_right {ι : Type*} [Fintype ι] (c : ℝ) (u v : ι → ℝ) :
    vecDot u (c • v) = c * vecDot u v := by
  simp [vecDot, Finset.mul_sum]; congr 1; ext i; ring

lemma vecDot_sum_left {ι α : Type*} [Fintype ι] (s : Finset α) (f : α → (ι → ℝ)) (v : ι → ℝ) :
    vecDot (∑ a ∈ s, f a) v = ∑ a ∈ s, vecDot (f a) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecDot]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, vecDot_add_left, ih]

lemma vecDot_sum_right {ι α : Type*} [Fintype ι] (u : ι → ℝ) (s : Finset α) (f : α → (ι → ℝ)) :
    vecDot u (∑ a ∈ s, f a) = ∑ a ∈ s, vecDot u (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecDot]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, vecDot_add_right, ih]

lemma vecDot_self_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ vecDot u u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma vecDot_self_eq_zero_iff {ι : Type*} [Fintype ι] (u : ι → ℝ) : vecDot u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have h0 : u i * u i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (u j))).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp h0
  · rintro rfl; simp [vecDot]

/-- Standard basis vector `e_i` in `ι → ℝ`. -/
def stdBasis {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℝ :=
  fun j => if j = i then 1 else 0

lemma vecDot_stdBasis_left {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (v : ι → ℝ) :
    vecDot (stdBasis i) v = v i := by
  unfold vecDot stdBasis
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma vecDot_stdBasis_right {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (i : ι) :
    vecDot u (stdBasis i) = u i := by
  rw [vecDot_comm, vecDot_stdBasis_left]

lemma vecDot_evalRep_adj {n : ℕ} {ι : Type*} [Fintype ι]
    (ρ : Equiv.Perm (Fin n) →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)))
    (horth : ∀ w u v, vecDot (ρ w u) (ρ w v) = vecDot u v)
    (x : MonoidAlgebra ℝ (Equiv.Perm (Fin n))) (u v : ι → ℝ) :
    vecDot (evalRep ρ x u) v = vecDot u (evalRep ρ (starAlg x) v) := by
  have hadj : ∀ w u v, vecDot (ρ w u) v = vecDot u (ρ w⁻¹ v) := fun w u v => by
    have h := horth w⁻¹ (ρ w u) v
    have hc : ρ w⁻¹ (ρ w u) = u := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [hc] at h; exact h.symm
  simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [vecDot_sum_left, vecDot_sum_right]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun w => ?_
  simp only [Equiv.inv_apply, starAlg_coeff, inv_inv, vecDot_smul_left, vecDot_smul_right, hadj]

/-- General placement-column Gram identity for ANY orthogonal `S_n`-representation `ρ` and
self-adjoint idempotent projector `Q` commuting with `evalRep ρ (nu ℝ lam)`:
`D_lam * <u, evalRep ρ (nu ℝ lam) (Q w)> = ∑ e, <Q (K e), u> * <Q (K e), w>`. -/
theorem vecDot_evalRep_nu_gram {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Equiv.Perm (Fin n) →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)))
    (horth : ∀ w u v, vecDot (ρ w u) (ρ w v) = vecDot u v)
    (lam : Nat.Partition n)
    (Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hQsymm : ∀ u v, vecDot (Q u) v = vecDot u (Q v))
    (hQidem : ∀ u, Q (Q u) = Q u)
    (hQcomm : ∀ u, Q (evalRep ρ (nu ℝ lam) u) = evalRep ρ (nu ℝ lam) (Q u))
    (u w : ι → ℝ) :
    (D_factor lam : ℝ) * vecDot u (evalRep ρ (nu ℝ lam) (Q w)) =
      ∑ e : ι,
        vecDot (Q (evalRep ρ (K_elem ℝ (sortedParts lam) (sortedParts_sum lam)) (stdBasis e))) u *
        vecDot (Q (evalRep ρ (K_elem ℝ (sortedParts lam) (sortedParts_sum lam)) (stdBasis e))) w := by
  have hfac := placement_factorization ℝ lam
  have hstarK : starAlg (K_elem ℝ (sortedParts lam) (sortedParts_sum lam)) =
      K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam) := by
    ext σ
    rw [starAlg_coeff]
    unfold K_elem K_elem_adj
    simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.single_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hiff : t.1 = σ⁻¹ ↔ t.1⁻¹ = σ := by
      constructor <;> intro h
      · rw [← inv_inv σ, ← h]
      · rw [← h, inv_inv]
    simp [hiff]
  have h1 : (D_factor lam : ℝ) * vecDot u (evalRep ρ (nu ℝ lam) (Q w)) =
      (D_factor lam : ℝ) * vecDot (Q u) (evalRep ρ (nu ℝ lam) (Q w)) := by
    rw [hQsymm u, hQcomm, hQidem]
  rw [h1]
  have h2 : (D_factor lam : ℝ) * vecDot (Q u) (evalRep ρ (nu ℝ lam) (Q w)) =
      vecDot (evalRep ρ (K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam)) (Q u))
             (evalRep ρ (K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam)) (Q w)) := by
    calc (D_factor lam : ℝ) * vecDot (Q u) (evalRep ρ (nu ℝ lam) (Q w))
        = vecDot (Q u) (evalRep ρ ((D_factor lam : ℝ) • nu ℝ lam) (Q w)) := by
            rw [evalRep_smul, LinearMap.smul_apply, vecDot_smul_right]
      _ = vecDot (Q u) (evalRep ρ
            (K_elem ℝ (sortedParts lam) (sortedParts_sum lam) *
             K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam)) (Q w)) := by rw [hfac]
      _ = vecDot (Q u) (evalRep ρ (K_elem ℝ (sortedParts lam) (sortedParts_sum lam))
            (evalRep ρ (K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam)) (Q w))) := by
            rw [evalRep_mul, mul_apply_eq_comp]
      _ = vecDot (evalRep ρ (starAlg (K_elem ℝ (sortedParts lam) (sortedParts_sum lam))) (Q u))
            (evalRep ρ (K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam)) (Q w)) := by
            rw [vecDot_comm, vecDot_evalRep_adj ρ horth, vecDot_comm]
      _ = _ := by rw [hstarK]
  rw [h2]
  change ∑ e : ι, evalRep ρ (K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam)) (Q u) e *
      evalRep ρ (K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam)) (Q w) e = _
  refine Finset.sum_congr rfl fun e _ => ?_
  have heval : ∀ x : ι → ℝ,
      evalRep ρ (K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam)) (Q x) e =
        vecDot (Q (evalRep ρ (K_elem ℝ (sortedParts lam) (sortedParts_sum lam)) (stdBasis e))) x := by
    intro x
    rw [← vecDot_stdBasis_left e (evalRep ρ (K_elem_adj ℝ (sortedParts lam) (sortedParts_sum lam)) (Q x)),
        ← hstarK, ← vecDot_evalRep_adj ρ horth, vecDot_comm, hQsymm, vecDot_comm]
  rw [heval u, heval w]

/-- **General `2 x 2` Gram-Weight Spectral Lifting Theorem**:
If on the image of `Q`, a positive rational multiple `c_scale * evalRep ρ (nu ℝ lam)` has
rank-`≤ 2` Gram-weight form `∑_{a,b} W_{ab} <v_a, u> <v_b, w>` with linearly independent
`v 0, v 1 ∈ Fix(Q)` (`det G > 0`), and `M = W * G` has positive nonsquare discriminant `Δ`,
then:
1. `evalRep ρ (nu ℝ lam)` has TWO DISTINCT irrational eigenvalues `μ₁ ≠ μ₂` with nonzero
   eigenvectors in `Fix(Q)`;
2. `HasIrrationalEigenvalue lam` holds in `ℝ[S_n]`. -/
theorem exists_two_irrational_eigs_of_gram_weight {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Equiv.Perm (Fin n) →* ((ι → ℝ) →ₗ[ℝ] (ι → ℝ)))
    (lam : Nat.Partition n)
    (Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (v : Fin 2 → (ι → ℝ))
    (hvQ : ∀ a : Fin 2, Q (v a) = v a)
    (W G : Matrix (Fin 2) (Fin 2) ℚ)
    (hG : ∀ a b : Fin 2, vecDot (v a) (v b) = (G a b : ℝ))
    (hGdet : (0 : ℚ) < G 0 0 * G 1 1 - G 0 1 * G 1 0)
    (c_scale : ℚ) (hc_pos : (0 : ℚ) < c_scale)
    (hGram : ∀ u w : ι → ℝ,
      (c_scale : ℝ) * vecDot u (evalRep ρ (nu ℝ lam) (Q w)) =
        ∑ a : Fin 2, ∑ b : Fin 2, (W a b : ℝ) * vecDot (v a) u * vecDot (v b) w)
    (hΔpos : (0 : ℚ) < ((W * G) 0 0 + (W * G) 1 1) ^ 2 -
      4 * ((W * G) 0 0 * (W * G) 1 1 - (W * G) 0 1 * (W * G) 1 0))
    (hΔnsq : ¬ IsSquare (((W * G) 0 0 + (W * G) 1 1) ^ 2 -
      4 * ((W * G) 0 0 * (W * G) 1 1 - (W * G) 0 1 * (W * G) 1 0))) :
    (∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧ Irrational μ₁ ∧ Irrational μ₂ ∧
      (∃ w₁ : ι → ℝ, w₁ ≠ 0 ∧ Q w₁ = w₁ ∧ evalRep ρ (nu ℝ lam) w₁ = μ₁ • w₁) ∧
      (∃ w₂ : ι → ℝ, w₂ ≠ 0 ∧ Q w₂ = w₂ ∧ evalRep ρ (nu ℝ lam) w₂ = μ₂ • w₂)) ∧
    HasIrrationalEigenvalue lam := by
  set M := W * G
  set a : ℚ := M 0 0
  set b : ℚ := M 0 1
  set c : ℚ := M 1 0
  set d : ℚ := M 1 1
  set Δ : ℚ := (a + d) ^ 2 - 4 * (a * d - b * c)
  have hΔR_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔpos
  have hcR_pos : (0 : ℝ) < (c_scale : ℝ) := by exact_mod_cast hc_pos
  have hcR_ne : (c_scale : ℝ) ≠ 0 := ne_of_gt hcR_pos
  have hb_ne : b ≠ 0 := by
    intro hb0
    apply hΔnsq
    refine ⟨a - d, ?_⟩
    change (a + d) ^ 2 - 4 * (a * d - b * c) = (a - d) * (a - d)
    rw [hb0]; ring
  have hlinind : ∀ x y : ℝ, x • v 0 + y • v 1 = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have h0 := congrArg (fun z => vecDot (v 0) z) hxy
    have h1 := congrArg (fun z => vecDot (v 1) z) hxy
    have h0z : vecDot (v 0) 0 = 0 := by simp [vecDot]
    have h1z : vecDot (v 1) 0 = 0 := by simp [vecDot]
    rw [vecDot_add_right, vecDot_smul_right, vecDot_smul_right, hG, hG, h0z] at h0
    rw [vecDot_add_right, vecDot_smul_right, vecDot_smul_right, hG, hG, h1z] at h1
    have hdetR : (0 : ℝ) < (G 0 0 : ℝ) * (G 1 1 : ℝ) - (G 0 1 : ℝ) * (G 1 0 : ℝ) := by
      exact_mod_cast hGdet
    have hdet_ne : (G 0 0 : ℝ) * (G 1 1 : ℝ) - (G 0 1 : ℝ) * (G 1 0 : ℝ) ≠ 0 := ne_of_gt hdetR
    have hx0 : ((G 0 0 : ℝ) * (G 1 1 : ℝ) - (G 0 1 : ℝ) * (G 1 0 : ℝ)) * x = 0 := by
      linear_combination (G 1 1 : ℝ) * h0 - (G 0 1 : ℝ) * h1
    have hy0 : ((G 0 0 : ℝ) * (G 1 1 : ℝ) - (G 0 1 : ℝ) * (G 1 0 : ℝ)) * y = 0 := by
      linear_combination -(G 1 0 : ℝ) * h0 + (G 0 0 : ℝ) * h1
    exact ⟨(mul_eq_zero.mp hx0).resolve_left hdet_ne, (mul_eq_zero.mp hy0).resolve_left hdet_ne⟩
  have hact : ∀ x y : ℝ,
      (c_scale : ℝ) • evalRep ρ (nu ℝ lam) (x • v 0 + y • v 1) =
        ((a : ℝ) * x + (b : ℝ) * y) • v 0 + ((c : ℝ) * x + (d : ℝ) * y) • v 1 := by
    intro x y
    have hQxy : Q (x • v 0 + y • v 1) = x • v 0 + y • v 1 := by
      rw [map_add, map_smul, map_smul, hvQ 0, hvQ 1]
    funext i
    have hgi := hGram (stdBasis i) (x • v 0 + y • v 1)
    rw [hQxy, vecDot_stdBasis_left] at hgi
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.sum_univ_two, vecDot_stdBasis_right,
      vecDot_add_right, vecDot_smul_right, hG] at hgi ⊢
    rw [hgi]
    have haM : (a : ℝ) = (W 0 0 : ℝ) * (G 0 0 : ℝ) + (W 0 1 : ℝ) * (G 1 0 : ℝ) := by
      have : a = W 0 0 * G 0 0 + W 0 1 * G 1 0 := by
        simp [a, M, Matrix.mul_apply, Fin.sum_univ_two]
      exact_mod_cast this
    have hbM : (b : ℝ) = (W 0 0 : ℝ) * (G 0 1 : ℝ) + (W 0 1 : ℝ) * (G 1 1 : ℝ) := by
      have : b = W 0 0 * G 0 1 + W 0 1 * G 1 1 := by
        simp [b, M, Matrix.mul_apply, Fin.sum_univ_two]
      exact_mod_cast this
    have hcM : (c : ℝ) = (W 1 0 : ℝ) * (G 0 0 : ℝ) + (W 1 1 : ℝ) * (G 1 0 : ℝ) := by
      have : c = W 1 0 * G 0 0 + W 1 1 * G 1 0 := by
        simp [c, M, Matrix.mul_apply, Fin.sum_univ_two]
      exact_mod_cast this
    have hdM : (d : ℝ) = (W 1 0 : ℝ) * (G 0 1 : ℝ) + (W 1 1 : ℝ) * (G 1 1 : ℝ) := by
      have : d = W 1 0 * G 0 1 + W 1 1 * G 1 1 := by
        simp [d, M, Matrix.mul_apply, Fin.sum_univ_two]
      exact_mod_cast this
    rw [haM, hbM, hcM, hdM]; ring
  have hsqrt_irr : Irrational (Real.sqrt (Δ : ℝ)) := by
    intro ⟨q, hq⟩
    apply hΔnsq
    refine ⟨q, ?_⟩
    have hq2 : (q : ℝ) ^ 2 = (Δ : ℝ) := by rw [hq, Real.sq_sqrt hΔR_pos.le]
    have hq2' : (q * q : ℚ) = Δ := by exact_mod_cast (by simpa [sq] using hq2 : ((q * q : ℚ) : ℝ) = (Δ : ℝ))
    exact hq2'.symm
  have hroot : ∀ s : ℝ, s ^ 2 = 1 →
      let lam0 : ℝ := (((a + d : ℚ) : ℝ) + s * Real.sqrt (Δ : ℝ)) / 2
      let μ : ℝ := lam0 / (c_scale : ℝ)
      let w : ι → ℝ := (b : ℝ) • v 0 + (lam0 - (a : ℝ)) • v 1
      (s = 1 ∨ s = -1) →
      Irrational μ ∧ w ≠ 0 ∧ Q w = w ∧ evalRep ρ (nu ℝ lam) w = μ • w := by
    intro s hs2 lam0 μ w hsor
    have hchar : lam0 ^ 2 - ((a + d : ℚ) : ℝ) * lam0 + ((a * d - b * c : ℚ) : ℝ) = 0 := by
      have hsq : Real.sqrt (Δ : ℝ) ^ 2 = (Δ : ℝ) := Real.sq_sqrt hΔR_pos.le
      have hΔdef : (Δ : ℝ) = ((a + d : ℚ) : ℝ) ^ 2 - 4 * ((a * d - b * c : ℚ) : ℝ) := by simp [Δ]
      dsimp only [lam0]
      nlinarith
    have hirr : Irrational μ := by
      intro ⟨q, hq⟩
      apply hsqrt_irr
      rcases hsor with rfl | rfl
      · refine ⟨2 * c_scale * q - (a + d), ?_⟩
        have h1 : (((a + d : ℚ) : ℝ) + 1 * Real.sqrt (Δ : ℝ)) / 2 / (c_scale : ℝ) = (q : ℝ) := hq.symm
        have h2 : ((a + d : ℚ) : ℝ) + Real.sqrt (Δ : ℝ) = 2 * (c_scale : ℝ) * (q : ℝ) := by
          field_simp [hcR_ne] at h1; linarith
        push_cast at h2 ⊢; linarith
      · refine ⟨(a + d) - 2 * c_scale * q, ?_⟩
        have h1 : (((a + d : ℚ) : ℝ) + (-1) * Real.sqrt (Δ : ℝ)) / 2 / (c_scale : ℝ) = (q : ℝ) := hq.symm
        have h2 : ((a + d : ℚ) : ℝ) - Real.sqrt (Δ : ℝ) = 2 * (c_scale : ℝ) * (q : ℝ) := by
          field_simp [hcR_ne] at h1; linarith
        push_cast at h2 ⊢; linarith
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hb0 := (hlinind (b : ℝ) (lam0 - (a : ℝ)) hw0).1
      exact hb_ne (by exact_mod_cast hb0)
    have hwQ : Q w = w := by
      dsimp only [w]; rw [map_add, map_smul, map_smul, hvQ 0, hvQ 1]
    have heig : evalRep ρ (nu ℝ lam) w = μ • w := by
      have h1 := hact (b : ℝ) (lam0 - (a : ℝ))
      have hx : (a : ℝ) * (b : ℝ) + (b : ℝ) * (lam0 - (a : ℝ)) = lam0 * (b : ℝ) := by ring
      have hy : (c : ℝ) * (b : ℝ) + (d : ℝ) * (lam0 - (a : ℝ)) = lam0 * (lam0 - (a : ℝ)) := by
        have : (c : ℝ) * (b : ℝ) + (d : ℝ) * (lam0 - (a : ℝ)) - lam0 * (lam0 - (a : ℝ)) =
            -(lam0 ^ 2 - ((a + d : ℚ) : ℝ) * lam0 + ((a * d - b * c : ℚ) : ℝ)) := by
          push_cast; ring
        linarith
      rw [hx, hy] at h1
      have h2 : (c_scale : ℝ) • evalRep ρ (nu ℝ lam) w = (c_scale : ℝ) • (μ • w) := by
        rw [h1, smul_smul, show (c_scale : ℝ) * μ = lam0 by dsimp only [μ]; field_simp [hcR_ne]]
        dsimp only [w]; rw [smul_add, smul_smul, smul_smul]
      exact smul_right_injective _ hcR_ne h2
    exact ⟨hirr, hw_ne, hwQ, heig⟩
  rcases hroot 1 (by norm_num) (Or.inl rfl) with ⟨hirr1, hw1_ne, hw1Q, heig1⟩
  rcases hroot (-1) (by norm_num) (Or.inr rfl) with ⟨hirr2, hw2_ne, hw2Q, heig2⟩
  set μ₁ := ((((a + d : ℚ) : ℝ) + 1 * Real.sqrt (Δ : ℝ)) / 2) / (c_scale : ℝ)
  set μ₂ := ((((a + d : ℚ) : ℝ) + (-1) * Real.sqrt (Δ : ℝ)) / 2) / (c_scale : ℝ)
  set w₁ : ι → ℝ := (b : ℝ) • v 0 + ((((a + d : ℚ) : ℝ) + 1 * Real.sqrt (Δ : ℝ)) / 2 - (a : ℝ)) • v 1
  set w₂ : ι → ℝ := (b : ℝ) • v 0 + ((((a + d : ℚ) : ℝ) + (-1) * Real.sqrt (Δ : ℝ)) / 2 - (a : ℝ)) • v 1
  have hne : μ₁ ≠ μ₂ := by
    intro h
    have hsqrt_pos : 0 < Real.sqrt (Δ : ℝ) := Real.sqrt_pos.mpr hΔR_pos
    have hsub : μ₁ - μ₂ = Real.sqrt (Δ : ℝ) / (c_scale : ℝ) := by dsimp only [μ₁, μ₂]; ring
    rw [h, sub_self] at hsub
    exact ne_of_gt (div_pos hsqrt_pos hcR_pos) hsub.symm
  have hlhs : ∃ μ₁ μ₂ : ℝ, μ₁ ≠ μ₂ ∧ Irrational μ₁ ∧ Irrational μ₂ ∧
      (∃ w₁ : ι → ℝ, w₁ ≠ 0 ∧ Q w₁ = w₁ ∧ evalRep ρ (nu ℝ lam) w₁ = μ₁ • w₁) ∧
      (∃ w₂ : ι → ℝ, w₂ ≠ 0 ∧ Q w₂ = w₂ ∧ evalRep ρ (nu ℝ lam) w₂ = μ₂ • w₂) :=
    ⟨μ₁, μ₂, hne, hirr1, hirr2, ⟨w₁, hw1_ne, hw1Q, heig1⟩, ⟨w₂, hw2_ne, hw2Q, heig2⟩⟩
  refine ⟨hlhs, μ₁, hirr1, ?_⟩
  let φ : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => vecDot w₁ x
      map_add' := fun x y => vecDot_add_right w₁ x y
      map_smul' := fun r x => vecDot_smul_right r w₁ x }
  have hφ : φ w₁ ≠ 0 := by
    change vecDot w₁ w₁ ≠ 0
    intro h0; exact hw1_ne ((vecDot_self_eq_zero_iff w₁).mp h0)
  exact exists_eigenvalue_of_rep ρ lam μ₁ w₁ φ hφ heig1

/-! ## Section 3: Exterior-Power Representation `Λ^r ℝ^n` and Projectors `projAlt`, `projRevAlt` -/

/-- Basis index of `Λ^r ℝ^n`: cardinality-`r` subsets of `Fin n`. -/
abbrev AltIdx (n r : ℕ) := { S : Finset (Fin n) // S.card = r }

/-- Vector space `Λ^r ℝ^n` in the sorted-subset basis. -/
abbrev AltVec (n r : ℕ) := AltIdx n r → ℝ

/-- Inversion sign of a permutation `w` on a subset `S ⊆ Fin n`:
`(-1) ^ #{(i, j) ∈ S × S | i < j ∧ w j < w i}`. -/
def permSetSign {n : ℕ} (w : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : ℝ :=
  ∏ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2), if w p.2 < w p.1 then (-1 : ℝ) else 1

lemma permSetSign_one {n : ℕ} (S : Finset (Fin n)) : permSetSign (1 : Equiv.Perm (Fin n)) S = 1 := by
  unfold permSetSign
  apply Finset.prod_eq_one
  intro p hp
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  simp [not_lt_of_gt hlt]

lemma permSetSign_sq {n : ℕ} (w : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    permSetSign w S * permSetSign w S = 1 := by
  unfold permSetSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro p _; split_ifs <;> norm_num

/-- Multiplicative cocycle property: `permSetSign (u * v) S = permSetSign u (v S) * permSetSign v S`. -/
lemma permSetSign_mul {n : ℕ} (u v : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    permSetSign (u * v) S = permSetSign u (S.map v.toEmbedding) * permSetSign v S := by
  unfold permSetSign
  have hbij : (∏ p ∈ ((S.map v.toEmbedding) ×ˢ (S.map v.toEmbedding)).filter (fun p => p.1 < p.2),
        if u p.2 < u p.1 then (-1 : ℝ) else 1) =
      ∏ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2),
        if v p.1 < v p.2 then (if u (v p.2) < u (v p.1) then (-1 : ℝ) else 1)
        else (if u (v p.1) < u (v p.2) then (-1 : ℝ) else 1) := by
    symm
    refine Finset.prod_bij (fun p _ => if v p.1 < v p.2 then (v p.1, v p.2) else (v p.2, v p.1))
      ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      have hne : v p.1 ≠ v p.2 := fun h => (ne_of_lt hlt) (v.injective h)
      split_ifs with hv
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_map.mpr ⟨p.1, h1, rfl⟩, Finset.mem_map.mpr ⟨p.2, h2, rfl⟩⟩, hv⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_map.mpr ⟨p.2, h2, rfl⟩, Finset.mem_map.mpr ⟨p.1, h1, rfl⟩⟩,
          lt_of_le_of_ne (not_lt.mp hv) hne.symm⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have hlt2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      split_ifs at heq with hv1 hv2 hv2
      · exact Prod.ext (v.injective (congrArg Prod.fst heq)) (v.injective (congrArg Prod.snd heq))
      · have h1 := v.injective (congrArg Prod.fst heq)
        have h2 := v.injective (congrArg Prod.snd heq)
        exact absurd (h1 ▸ h2 ▸ hlt1) (not_lt_of_gt hlt2)
      · have h1 := v.injective (congrArg Prod.fst heq)
        have h2 := v.injective (congrArg Prod.snd heq)
        exact absurd (h1 ▸ h2 ▸ hlt2) (not_lt_of_gt hlt1)
      · exact Prod.ext (v.injective (congrArg Prod.snd heq)) (v.injective (congrArg Prod.fst heq))
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hprod, hqlt⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      rcases Finset.mem_map.mp h1 with ⟨a, ha, haq⟩
      rcases Finset.mem_map.mp h2 with ⟨b, hb, hbq⟩
      simp only [Equiv.toEmbedding_apply] at haq hbq
      have hq_eq : q = (v a, v b) := Prod.ext haq.symm hbq.symm
      rw [← haq, ← hbq] at hqlt
      have hne : a ≠ b := fun h => (ne_of_lt hqlt) (congrArg v h)
      rcases lt_or_gt_of_ne hne with hab | hba
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, by rw [hq_eq]; simp [hqlt]⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hba⟩, by rw [hq_eq]; simp [not_lt_of_gt hqlt]⟩
    · intro p _; split_ifs <;> rfl
  rw [hbij, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hnev : v p.1 ≠ v p.2 := fun h => (ne_of_lt hlt) (v.injective h)
  have hneuv : u (v p.1) ≠ u (v p.2) := fun h => hnev (u.injective h)
  simp only [Equiv.Perm.mul_apply]
  rcases lt_or_gt_of_ne hnev with hv | hv <;> rcases lt_or_gt_of_ne hneuv with huv | huv <;>
    simp [hv, not_lt_of_gt hv, huv, not_lt_of_gt huv]

lemma permSetSign_inv {n : ℕ} (w : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    permSetSign w⁻¹ (S.map w.toEmbedding) = permSetSign w S := by
  have h := permSetSign_mul w⁻¹ w S
  rw [inv_mul_cancel, permSetSign_one] at h
  have hsq := permSetSign_sq w S
  calc permSetSign w⁻¹ (S.map w.toEmbedding)
      = permSetSign w⁻¹ (S.map w.toEmbedding) * (permSetSign w S * permSetSign w S) := by rw [hsq, mul_one]
    _ = (permSetSign w⁻¹ (S.map w.toEmbedding) * permSetSign w S) * permSetSign w S := by ring
    _ = permSetSign w S := by rw [← h, one_mul]

/-- Reversal sign on any `r`-subset is `(-1)^(r.choose 2)`. -/
lemma permSetSign_revPerm {n : ℕ} (S : Finset (Fin n)) :
    permSetSign (revPerm n) S = (-1 : ℝ) ^ (S.card.choose 2) := by
  unfold permSetSign
  have hall : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2),
      (if revPerm n p.2 < revPerm n p.1 then (-1 : ℝ) else 1) = -1 := by
    intro p hp
    rw [ite_eq_left ((revPerm_lt_iff p.2 p.1).mpr (Finset.mem_filter.mp hp).2)]
  rw [Finset.prod_congr rfl hall, Finset.prod_const]
  congr 1
  -- Cardinality of strictly increasing pairs in `S` equals `S.card.choose 2`!
  have hbij : ((S ×ˢ S).filter (fun p => p.1 < p.2)).card = (S.powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (ne_of_lt hlt)⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h1
      · rw [Finset.mem_singleton.mp hx']; exact h2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hm3 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin n)) := heq.symm ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3
      rcases hm1 with h | h <;> rcases hm2 with h' | h'
      · exact absurd (h.trans h'.symm) (ne_of_lt h1)
      · exact Prod.ext h h'
      · exact absurd (lt_trans (h ▸ h2) (h' ▸ h1)) (lt_irrefl _)
      · exact absurd (h.trans h'.symm) (ne_of_lt h1)
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTS, hTc⟩
      rcases Finset.card_eq_two.mp hTc with ⟨a, b, hab, rfl⟩
      have ha : a ∈ S := hTS (Finset.mem_insert_self _ _)
      have hb : b ∈ S := hTS (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hgt⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard]

/-- Map an `AltIdx n r` by a permutation `w`. -/
def mapAltIdx {n r : ℕ} (w : Equiv.Perm (Fin n)) (S : AltIdx n r) : AltIdx n r :=
  ⟨S.1.map w.toEmbedding, (Finset.card_map w.toEmbedding).trans S.2⟩

@[simp] lemma mapAltIdx_one {n r : ℕ} (S : AltIdx n r) : mapAltIdx (1 : Equiv.Perm (Fin n)) S = S :=
  Subtype.ext <| Finset.ext fun x =>
    ⟨fun hx => (Finset.mem_map.mp hx).elim fun _y h => h.2 ▸ h.1,
     fun hx => Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩

lemma mapAltIdx_mul {n r : ℕ} (u v : Equiv.Perm (Fin n)) (S : AltIdx n r) :
    mapAltIdx (u * v) S = mapAltIdx u (mapAltIdx v S) :=
  Subtype.ext <| Finset.ext fun _x =>
    ⟨fun hx => (Finset.mem_map.mp hx).elim fun y h =>
      Finset.mem_map.mpr ⟨v y, Finset.mem_map.mpr ⟨y, h.1, rfl⟩, h.2⟩,
     fun hx => (Finset.mem_map.mp hx).elim fun _w hz =>
      (Finset.mem_map.mp hz.1).elim fun y hy =>
        Finset.mem_map.mpr ⟨y, hy.1, (congrArg u hy.2).trans hz.2⟩⟩

/-- Permutation equivalence on `AltIdx n r` induced by `w : S_n`. -/
def altIdxEquiv {n r : ℕ} (w : Equiv.Perm (Fin n)) : AltIdx n r ≃ AltIdx n r where
  toFun := mapAltIdx w
  invFun := mapAltIdx w⁻¹
  left_inv S := by rw [← mapAltIdx_mul, inv_mul_cancel, mapAltIdx_one]
  right_inv S := by rw [← mapAltIdx_mul, mul_inv_cancel, mapAltIdx_one]

lemma rhoAlt_map_add {n r : ℕ} (w : Equiv.Perm (Fin n)) (f g : AltVec n r) :
    (fun S : AltIdx n r => permSetSign w⁻¹ S.1 * (f + g) (mapAltIdx w⁻¹ S)) =
    (fun S : AltIdx n r => permSetSign w⁻¹ S.1 * f (mapAltIdx w⁻¹ S)) +
    (fun S : AltIdx n r => permSetSign w⁻¹ S.1 * g (mapAltIdx w⁻¹ S)) := by
  funext S; simp [mul_add]

lemma rhoAlt_map_smul {n r : ℕ} (w : Equiv.Perm (Fin n)) (c : ℝ) (f : AltVec n r) :
    (fun S : AltIdx n r => permSetSign w⁻¹ S.1 * (c • f) (mapAltIdx w⁻¹ S)) =
    c • (fun S : AltIdx n r => permSetSign w⁻¹ S.1 * f (mapAltIdx w⁻¹ S)) := by
  funext S; simp [mul_left_comm]

lemma rhoAlt_map_one (n r : ℕ) :
    ({ toFun := fun (f : AltVec n r) S => permSetSign (1 : Equiv.Perm (Fin n))⁻¹ S.1 * f (mapAltIdx (1 : Equiv.Perm (Fin n))⁻¹ S)
       map_add' := rhoAlt_map_add (1 : Equiv.Perm (Fin n))
       map_smul' := rhoAlt_map_smul (1 : Equiv.Perm (Fin n)) } : AltVec n r →ₗ[ℝ] AltVec n r) = 1 := by
  apply LinearMap.ext; intro f; funext S
  simp [permSetSign_one]

lemma rhoAlt_map_mul (n r : ℕ) (u v : Equiv.Perm (Fin n)) :
    ({ toFun := fun (f : AltVec n r) S => permSetSign (u * v)⁻¹ S.1 * f (mapAltIdx (u * v)⁻¹ S)
       map_add' := rhoAlt_map_add (u * v)
       map_smul' := rhoAlt_map_smul (u * v) } : AltVec n r →ₗ[ℝ] AltVec n r) =
    ({ toFun := fun (f : AltVec n r) S => permSetSign u⁻¹ S.1 * f (mapAltIdx u⁻¹ S)
       map_add' := rhoAlt_map_add u
       map_smul' := rhoAlt_map_smul u } : AltVec n r →ₗ[ℝ] AltVec n r) *
    ({ toFun := fun (f : AltVec n r) S => permSetSign v⁻¹ S.1 * f (mapAltIdx v⁻¹ S)
       map_add' := rhoAlt_map_add v
       map_smul' := rhoAlt_map_smul v } : AltVec n r →ₗ[ℝ] AltVec n r) := by
  apply LinearMap.ext; intro f; funext S
  change permSetSign (u * v)⁻¹ S.1 * f (mapAltIdx (u * v)⁻¹ S) =
    permSetSign u⁻¹ S.1 * (permSetSign v⁻¹ (mapAltIdx u⁻¹ S).1 * f (mapAltIdx v⁻¹ (mapAltIdx u⁻¹ S)))
  rw [mul_inv_rev, permSetSign_mul v⁻¹ u⁻¹ S.1, mapAltIdx_mul v⁻¹ u⁻¹ S]
  change (permSetSign v⁻¹ (mapAltIdx u⁻¹ S).1 * permSetSign u⁻¹ S.1) *
      f (mapAltIdx v⁻¹ (mapAltIdx u⁻¹ S)) = _
  ring

/-- Orthogonal exterior-power representation `rhoAlt n r` of `S_n` on `Λ^r ℝ^n`. -/
noncomputable def rhoAlt (n r : ℕ) :
    Equiv.Perm (Fin n) →* (AltVec n r →ₗ[ℝ] AltVec n r) where
  toFun w :=
    { toFun := fun f S => permSetSign w⁻¹ S.1 * f (mapAltIdx w⁻¹ S)
      map_add' := rhoAlt_map_add w
      map_smul' := rhoAlt_map_smul w }
  map_one' := rhoAlt_map_one n r
  map_mul' := rhoAlt_map_mul n r

lemma vecDot_rhoAlt {n r : ℕ} (w : Equiv.Perm (Fin n)) (f g : AltVec n r) :
    vecDot (rhoAlt n r w f) (rhoAlt n r w g) = vecDot f g := by
  unfold vecDot
  refine Fintype.sum_equiv (altIdxEquiv w⁻¹) _ _ fun S => ?_
  change (permSetSign w⁻¹ S.1 * f (mapAltIdx w⁻¹ S)) * (permSetSign w⁻¹ S.1 * g (mapAltIdx w⁻¹ S)) =
    f (mapAltIdx w⁻¹ S) * g (mapAltIdx w⁻¹ S)
  calc (permSetSign w⁻¹ S.1 * f (mapAltIdx w⁻¹ S)) * (permSetSign w⁻¹ S.1 * g (mapAltIdx w⁻¹ S))
      = (permSetSign w⁻¹ S.1 * permSetSign w⁻¹ S.1) * (f (mapAltIdx w⁻¹ S) * g (mapAltIdx w⁻¹ S)) := by ring
    _ = _ := by rw [permSetSign_sq, one_mul]

/-- Exact column coordinate of `evalRep (rhoAlt n r) (K_elem ℝ L hsum) (stdBasis A)` at `S`. -/
lemma evalRep_rhoAlt_K_stdBasis {n r : ℕ} (L : List ℕ) (hsum : L.sum = n) (A S : AltIdx n r) :
    evalRep (rhoAlt n r) (K_elem ℝ L hsum) (stdBasis A) S =
      ∑ u : LabeledWord L hsum, if mapAltIdx u.1 A = S then permSetSign u.1 A.1 else 0 := by
  unfold K_elem
  rw [evalRep_sum]
  simp only [LinearMap.sum_apply, Finset.sum_apply, evalRep_single, one_smul]
  refine Finset.sum_congr rfl fun u _ => ?_
  change permSetSign u.1⁻¹ S.1 * stdBasis A (mapAltIdx u.1⁻¹ S) =
    if mapAltIdx u.1 A = S then permSetSign u.1 A.1 else 0
  unfold stdBasis
  have hiff : mapAltIdx u.1⁻¹ S = A ↔ mapAltIdx u.1 A = S := by
    constructor <;> intro h
    · rw [← h, ← mapAltIdx_mul, mul_inv_cancel, mapAltIdx_one]
    · rw [← h, ← mapAltIdx_mul, inv_mul_cancel, mapAltIdx_one]
  by_cases h : mapAltIdx u.1 A = S
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, mul_one, ← h]
    exact permSetSign_inv u.1 A.1
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, mul_zero]

/-- Sign factor `(-1) ^ #{t ∈ T | t < i}` for inserting `i` into a sorted subset `T`. -/
def insertSign {n : ℕ} (T : Finset (Fin n)) (i : Fin n) : ℝ :=
  (-1 : ℝ) ^ (T.filter (· < i)).card

lemma insertSign_sq {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    insertSign T i * insertSign T i = 1 := by
  unfold insertSign; rw [← mul_pow]; norm_num

lemma insertSign_insert_swap {n : ℕ} (T : Finset (Fin n)) {i j : Fin n}
    (hi : i ∉ T) (hj : j ∉ T) (hij : i ≠ j) :
    insertSign (insert i T) j * insertSign (insert j T) i = -(insertSign T i * insertSign T j) := by
  unfold insertSign
  have hA : ((insert i T).filter (· < j)).card =
      (T.filter (· < j)).card + if i < j then 1 else 0 := by
    rw [Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hm => hi (Finset.mem_filter.mp hm).1)]
    · simp
  have hB : ((insert j T).filter (· < i)).card =
      (T.filter (· < i)).card + if j < i then 1 else 0 := by
    rw [Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hm => hj (Finset.mem_filter.mp hm).1)]
    · simp
  rw [hA, hB]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_gt h), add_zero, pow_succ]; ring
  · rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h, add_zero, pow_succ]; ring

lemma permSetSign_insert {n : ℕ} (w : Equiv.Perm (Fin n)) (T : Finset (Fin n)) {i : Fin n} (hi : i ∉ T) :
    permSetSign w (insert i T) * insertSign T i =
      permSetSign w T * insertSign (T.map w.toEmbedding) (w i) := by
  let E_all := (insert i T ×ˢ insert i T).filter (fun p => p.1 < p.2)
  let E_T := (T ×ˢ T).filter (fun p => p.1 < p.2)
  let E_L := (T.filter (· < i)).image (fun t => (t, i))
  let E_R := (T.filter (i < ·)).image (fun t => (i, t))
  have hpart : E_all = E_T ∪ (E_L ∪ E_R) := by
    ext ⟨a, b⟩
    simp only [E_all, E_T, E_L, E_R, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha | ha, hb | hb⟩, hab⟩
      · subst ha; subst hb; exact absurd hab (lt_irrefl _)
      · subst ha; right; right; exact ⟨b, ⟨hb, hab⟩, rfl, rfl⟩
      · subst hb; right; left; exact ⟨a, ⟨ha, hab⟩, rfl, rfl⟩
      · left; exact ⟨⟨ha, hb⟩, hab⟩
    · rintro (⟨⟨ha, hb⟩, hab⟩ | (⟨t, ⟨ht, hti⟩, rfl, rfl⟩ | ⟨t, ⟨ht, hit⟩, rfl, rfl⟩))
      · exact ⟨⟨Or.inr ha, Or.inr hb⟩, hab⟩
      · exact ⟨⟨Or.inr ht, Or.inl rfl⟩, hti⟩
      · exact ⟨⟨Or.inl rfl, Or.inr ht⟩, hit⟩
  have hd_LR : Disjoint E_L E_R := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨t₂, _, h2'⟩
    have hti : t₁ = i := (Prod.mk.inj h2').1.symm
    exact hi (hti ▸ (Finset.mem_filter.mp ht₁).1)
  have hd_T : Disjoint E_T (E_L ∪ E_R) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rcases Finset.mem_filter.mp h1 with ⟨hprod, _⟩
    rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
    rcases Finset.mem_union.mp h2 with hL | hR
    · rcases Finset.mem_image.mp hL with ⟨_, _, rfl⟩; exact hi hb
    · rcases Finset.mem_image.mp hR with ⟨_, _, rfl⟩; exact hi ha
  have hprod_split : permSetSign w (insert i T) =
      permSetSign w T *
      (∏ t ∈ T.filter (· < i), if w i < w t then (-1 : ℝ) else 1) *
      (∏ t ∈ T.filter (i < ·), if w t < w i then (-1 : ℝ) else 1) := by
    unfold permSetSign
    change ∏ p ∈ E_all, _ = (∏ p ∈ E_T, _) * _ * _
    rw [hpart, Finset.prod_union hd_T, Finset.prod_union hd_LR, mul_assoc]
    congr 1; congr 1
    · rw [Finset.prod_image]; intro a _ b _ h; exact (Prod.mk.inj h).1
    · rw [Finset.prod_image]; intro a _ b _ h; exact (Prod.mk.inj h).2
  rw [hprod_split]
  have hcomb : (∏ t ∈ T.filter (· < i), if w i < w t then (-1 : ℝ) else 1) *
      (∏ t ∈ T.filter (i < ·), if w t < w i then (-1 : ℝ) else 1) * insertSign T i =
      insertSign (T.map w.toEmbedding) (w i) := by
    have hL : (∏ t ∈ T.filter (· < i), if w i < w t then (-1 : ℝ) else 1) * insertSign T i =
        ∏ t ∈ T.filter (· < i), if w t < w i then (-1 : ℝ) else 1 := by
      unfold insertSign
      have hpow : (-1 : ℝ) ^ (T.filter (· < i)).card = ∏ _t ∈ T.filter (· < i), (-1 : ℝ) := by
        rw [Finset.prod_const]
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t ht => ?_
      have hne : t ≠ i := ne_of_lt (Finset.mem_filter.mp ht).2
      have hne' : w t ≠ w i := fun h => hne (w.injective h)
      rcases lt_or_gt_of_ne hne' with h | h <;> simp [h, not_lt_of_gt h]
    calc (∏ t ∈ T.filter (· < i), if w i < w t then (-1 : ℝ) else 1) *
            (∏ t ∈ T.filter (i < ·), if w t < w i then (-1 : ℝ) else 1) * insertSign T i
        = ((∏ t ∈ T.filter (· < i), if w i < w t then (-1 : ℝ) else 1) * insertSign T i) *
            (∏ t ∈ T.filter (i < ·), if w t < w i then (-1 : ℝ) else 1) := by ring
      _ = (∏ t ∈ T.filter (· < i), if w t < w i then (-1 : ℝ) else 1) *
            (∏ t ∈ T.filter (i < ·), if w t < w i then (-1 : ℝ) else 1) := by rw [hL]
      _ = ∏ t ∈ T, if w t < w i then (-1 : ℝ) else 1 := by
            have hT : T = T.filter (· < i) ∪ T.filter (i < ·) := by
              ext t; simp only [Finset.mem_union, Finset.mem_filter]
              constructor
              · intro ht
                have hne : t ≠ i := fun h => hi (h ▸ ht)
                rcases lt_or_gt_of_ne hne with h | h
                · exact Or.inl ⟨ht, h⟩
                · exact Or.inr ⟨ht, h⟩
              · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
            have hd : Disjoint (T.filter (· < i)) (T.filter (i < ·)) := by
              rw [Finset.disjoint_left]; intro t h1 h2
              exact not_lt_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
            conv_rhs => rw [hT, Finset.prod_union hd]
      _ = (-1 : ℝ) ^ (T.filter (fun t => w t < w i)).card := by
            rw [← Finset.prod_filter_mul_prod_filter_not T (fun t => w t < w i)]
            have h1 : (∏ t ∈ T.filter (fun t => w t < w i), if w t < w i then (-1 : ℝ) else 1) =
                (-1 : ℝ) ^ (T.filter (fun t => w t < w i)).card := by
              rw [Finset.prod_congr rfl fun t ht => ite_eq_left (Finset.mem_filter.mp ht).2, Finset.prod_const]
            have h2 : (∏ t ∈ T.filter (fun t => ¬ w t < w i), if w t < w i then (-1 : ℝ) else 1) = 1 :=
              Finset.prod_eq_one fun t ht => ite_eq_right (Finset.mem_filter.mp ht).2
            rw [h1, h2, mul_one]
      _ = insertSign (T.map w.toEmbedding) (w i) := by
            unfold insertSign; congr 1
            refine Finset.card_bij (fun t _ => w t) ?_ ?_ ?_
            · intro t ht
              rcases Finset.mem_filter.mp ht with ⟨htT, hlt⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨t, htT, rfl⟩, hlt⟩
            · intro _ _ _ _ h; exact w.injective h
            · intro y hy
              rcases Finset.mem_filter.mp hy with ⟨hym, hlt⟩
              rcases Finset.mem_map.mp hym with ⟨t, htT, rfl⟩
              exact ⟨t, Finset.mem_filter.mpr ⟨htT, hlt⟩, rfl⟩
  calc permSetSign w T * (∏ t ∈ T.filter (· < i), if w i < w t then (-1 : ℝ) else 1) *
          (∏ t ∈ T.filter (i < ·), if w t < w i then (-1 : ℝ) else 1) * insertSign T i
      = permSetSign w T * ((∏ t ∈ T.filter (· < i), if w i < w t then (-1 : ℝ) else 1) *
          (∏ t ∈ T.filter (i < ·), if w t < w i then (-1 : ℝ) else 1) * insertSign T i) := by ring
    _ = permSetSign w T * insertSign (T.map w.toEmbedding) (w i) := by rw [hcomb]

lemma iotaU_map_add (n r : ℕ) (f g : AltVec n (r + 1)) :
    (fun T : AltIdx n r => ∑ i : Fin n,
      if hi : i ∉ T.1 then
        insertSign T.1 i * (f + g) ⟨insert i T.1, (Finset.card_insert_of_notMem hi).trans (congrArg Nat.succ T.2)⟩
      else 0) =
    (fun T : AltIdx n r => ∑ i : Fin n,
      if hi : i ∉ T.1 then
        insertSign T.1 i * f ⟨insert i T.1, (Finset.card_insert_of_notMem hi).trans (congrArg Nat.succ T.2)⟩
      else 0) +
    (fun T : AltIdx n r => ∑ i : Fin n,
      if hi : i ∉ T.1 then
        insertSign T.1 i * g ⟨insert i T.1, (Finset.card_insert_of_notMem hi).trans (congrArg Nat.succ T.2)⟩
      else 0) :=
  funext fun T =>
    (Finset.sum_congr rfl fun i _ =>
      if hi : i ∉ T.1 then
        Eq.trans (dite_eq_left hi)
          (Eq.trans (mul_add (insertSign T.1 i) _ _)
            (Eq.symm (congrArg₂ (· + ·) (dite_eq_left hi) (dite_eq_left hi))))
      else
        Eq.trans (dite_eq_right hi)
          (Eq.trans (add_zero (0 : ℝ)).symm
            (Eq.symm (congrArg₂ (· + ·) (dite_eq_right hi) (dite_eq_right hi))))).trans
      Finset.sum_add_distrib

lemma iotaU_map_smul (n r : ℕ) (c : ℝ) (f : AltVec n (r + 1)) :
    (fun T : AltIdx n r => ∑ i : Fin n,
      if hi : i ∉ T.1 then
        insertSign T.1 i * (c • f) ⟨insert i T.1, (Finset.card_insert_of_notMem hi).trans (congrArg Nat.succ T.2)⟩
      else 0) =
    c • (fun T : AltIdx n r => ∑ i : Fin n,
      if hi : i ∉ T.1 then
        insertSign T.1 i * f ⟨insert i T.1, (Finset.card_insert_of_notMem hi).trans (congrArg Nat.succ T.2)⟩
      else 0) := by
  funext T
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

/-- Contraction operator `ι_u : Λ^{r+1} ℝ^n → Λ^r ℝ^n` by `u = ∑ e_i`. -/
def iotaU (n r : ℕ) : AltVec n (r + 1) →ₗ[ℝ] AltVec n r where
  toFun f T := ∑ i : Fin n,
    if hi : i ∉ T.1 then
      insertSign T.1 i * f ⟨insert i T.1, (Finset.card_insert_of_notMem hi).trans (congrArg Nat.succ T.2)⟩
    else 0
  map_add' := iotaU_map_add n r
  map_smul' := iotaU_map_smul n r

lemma wedgeU_card_erase {n r : ℕ} (S : AltIdx n (r + 1)) {i : Fin n} (hi : i ∈ S.1) :
    (S.1.erase i).card = r :=
  (Finset.card_erase_of_mem hi).trans ((congrArg (· - 1) S.2).trans (Nat.add_sub_cancel r 1))

lemma wedgeU_map_add (n r : ℕ) (f g : AltVec n r) :
    (fun S : AltIdx n (r + 1) => ∑ i : Fin n,
      if hi : i ∈ S.1 then
        insertSign (S.1.erase i) i * (f + g) ⟨S.1.erase i, wedgeU_card_erase S hi⟩
      else 0) =
    (fun S : AltIdx n (r + 1) => ∑ i : Fin n,
      if hi : i ∈ S.1 then
        insertSign (S.1.erase i) i * f ⟨S.1.erase i, wedgeU_card_erase S hi⟩
      else 0) +
    (fun S : AltIdx n (r + 1) => ∑ i : Fin n,
      if hi : i ∈ S.1 then
        insertSign (S.1.erase i) i * g ⟨S.1.erase i, wedgeU_card_erase S hi⟩
      else 0) :=
  funext fun S =>
    (Finset.sum_congr rfl fun i _ =>
      if hi : i ∈ S.1 then
        Eq.trans (dite_eq_left hi)
          (Eq.trans (mul_add (insertSign (S.1.erase i) i) _ _)
            (Eq.symm (congrArg₂ (· + ·) (dite_eq_left hi) (dite_eq_left hi))))
      else
        Eq.trans (dite_eq_right hi)
          (Eq.trans (add_zero (0 : ℝ)).symm
            (Eq.symm (congrArg₂ (· + ·) (dite_eq_right hi) (dite_eq_right hi))))).trans
      Finset.sum_add_distrib

lemma wedgeU_map_smul (n r : ℕ) (c : ℝ) (f : AltVec n r) :
    (fun S : AltIdx n (r + 1) => ∑ i : Fin n,
      if hi : i ∈ S.1 then
        insertSign (S.1.erase i) i * (c • f) ⟨S.1.erase i, wedgeU_card_erase S hi⟩
      else 0) =
    c • (fun S : AltIdx n (r + 1) => ∑ i : Fin n,
      if hi : i ∈ S.1 then
        insertSign (S.1.erase i) i * f ⟨S.1.erase i, wedgeU_card_erase S hi⟩
      else 0) := by
  funext S
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

/-- Exterior multiplication `u ∧ (·) : Λ^r ℝ^n → Λ^{r+1} ℝ^n` by `u = ∑ e_i`. -/
def wedgeU (n r : ℕ) : AltVec n r →ₗ[ℝ] AltVec n (r + 1) where
  toFun g S := ∑ i : Fin n,
    if hi : i ∈ S.1 then
      insertSign (S.1.erase i) i * g ⟨S.1.erase i, wedgeU_card_erase S hi⟩
    else 0
  map_add' := wedgeU_map_add n r
  map_smul' := wedgeU_map_smul n r

/-- Helper: rewrite a sum of a dependent `if` over a `Fintype` as a sum over the subtype. -/
lemma sum_dite_eq_sum_subtype {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : (a : α) → p a → ℝ) :
    (∑ a : α, if h : p a then f a h else 0) = ∑ x : { a : α // p a }, f x.1 x.2 := by
  have h1 : (∑ a : α, if h : p a then f a h else 0) =
      ∑ a ∈ Finset.univ.filter p, if h : p a then f a h else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
    have hnot : ¬ p a := fun hp => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    rw [dite_eq_right hnot]
  rw [h1]
  symm
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro a ha; exact ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩
  · intro x _; rw [dite_eq_left x.2]

/-- Adjointness `<ι_u f, g> = <f, u ∧ g>`. -/
lemma vecDot_iotaU_eq_wedgeU {n r : ℕ} (f : AltVec n (r + 1)) (g : AltVec n r) :
    vecDot (iotaU n r f) g = vecDot f (wedgeU n r g) := by
  let A_ins := { x : AltIdx n r × Fin n // x.2 ∉ x.1.1 }
  let A_ers := { y : AltIdx n (r + 1) × Fin n // y.2 ∈ y.1.1 }
  let e : A_ins ≃ A_ers :=
    { toFun := fun ⟨⟨T, i⟩, hi⟩ =>
        ⟨(⟨insert i T.1, by rw [Finset.card_insert_of_notMem hi, T.2]⟩, i), Finset.mem_insert_self i T.1⟩
      invFun := fun ⟨⟨S, i⟩, hi⟩ =>
        ⟨(⟨S.1.erase i, by rw [Finset.card_erase_of_mem hi, S.2]; omega⟩, i), Finset.notMem_erase i S.1⟩
      left_inv := fun ⟨⟨T, i⟩, hi⟩ => by
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext; exact Finset.erase_insert hi
        · rfl
      right_inv := fun ⟨⟨S, i⟩, hi⟩ => by
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext; exact Finset.insert_erase hi
        · rfl }
  have hL : vecDot (iotaU n r f) g =
      ∑ x : A_ins, insertSign x.1.1.1 x.1.2 *
        f ⟨insert x.1.2 x.1.1.1, by rw [Finset.card_insert_of_notMem x.2, x.1.1.2]⟩ * g x.1.1 := by
    unfold vecDot iotaU
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
    rw [← Fintype.sum_prod_type']
    have hrew : ∀ x : AltIdx n r × Fin n,
        (if hi : x.2 ∉ x.1.1 then
          insertSign x.1.1 x.2 * f ⟨insert x.2 x.1.1, by rw [Finset.card_insert_of_notMem hi, x.1.2]⟩
        else 0) * g x.1 =
        if hi : x.2 ∉ x.1.1 then
          insertSign x.1.1 x.2 * f ⟨insert x.2 x.1.1, by rw [Finset.card_insert_of_notMem hi, x.1.2]⟩ * g x.1
        else 0 := fun x => by split_ifs <;> ring
    simp_rw [hrew]
    exact sum_dite_eq_sum_subtype (fun x : AltIdx n r × Fin n => x.2 ∉ x.1.1) _
  have hR : vecDot f (wedgeU n r g) =
      ∑ y : A_ers, f y.1.1 * (insertSign (y.1.1.1.erase y.1.2) y.1.2 *
        g ⟨y.1.1.1.erase y.1.2, by rw [Finset.card_erase_of_mem y.2, y.1.1.2]; omega⟩) := by
    unfold vecDot wedgeU
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    have hrew : ∀ y : AltIdx n (r + 1) × Fin n,
        f y.1 * (if hi : y.2 ∈ y.1.1 then
          insertSign (y.1.1.erase y.2) y.2 * g ⟨y.1.1.erase y.2, by rw [Finset.card_erase_of_mem hi, y.1.2]; omega⟩
        else 0) =
        if hi : y.2 ∈ y.1.1 then
          f y.1 * (insertSign (y.1.1.erase y.2) y.2 * g ⟨y.1.1.erase y.2, by rw [Finset.card_erase_of_mem hi, y.1.2]; omega⟩)
        else 0 := fun y => by split_ifs <;> ring
    simp_rw [hrew]
    exact sum_dite_eq_sum_subtype (fun y : AltIdx n (r + 1) × Fin n => y.2 ∈ y.1.1) _
  rw [hL, hR]
  refine Fintype.sum_equiv e _ _ fun ⟨⟨T, i⟩, hi⟩ => ?_
  dsimp only [e, Equiv.coe_fn_mk]
  have her : (insert i T.1).erase i = T.1 := Finset.erase_insert hi
  have hsub : (⟨(insert i T.1).erase i, by rw [Finset.card_erase_of_mem (Finset.mem_insert_self i T.1),
      Finset.card_insert_of_notMem hi, T.2]; omega⟩ : AltIdx n r) = T := Subtype.ext her
  rw [hsub, her]; ring

/-- Nilpotence `ι_u ∘ ι_u = 0`. -/
lemma iotaU_comp_iotaU {n r : ℕ} (f : AltVec n (r + 2)) :
    iotaU n r (iotaU n (r + 1) f) = 0 := by
  funext T
  simp only [iotaU, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  let term : Fin n → Fin n → ℝ := fun i j =>
    if hi : i ∉ T.1 then
      if hj : j ∉ insert i T.1 then
        insertSign T.1 i * (insertSign (insert i T.1) j *
          f ⟨insert j (insert i T.1), by rw [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hi, T.2]⟩)
      else 0
    else 0
  have hrew : (∑ i : Fin n, if hi : i ∉ T.1 then insertSign T.1 i *
        ∑ j : Fin n, if hj : j ∉ insert i T.1 then insertSign (insert i T.1) j *
          f ⟨insert j (insert i T.1), by rw [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hi, T.2]⟩ else 0
        else 0) = ∑ i : Fin n, ∑ j : Fin n, term i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∉ T.1
    · rw [dite_eq_left hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term]; rw [dite_eq_left hi]; split_ifs <;> ring
    · rw [dite_eq_right hi]; symm; apply Finset.sum_eq_zero; intro j _; dsimp only [term]; rw [dite_eq_right hi]
  rw [hrew]
  have hanti : ∀ i j : Fin n, term j i = -term i j := by
    intro i j
    dsimp only [term]
    by_cases hi : i ∉ T.1
    · by_cases hj : j ∉ T.1
      · by_cases hij : i = j
        · subst hij; simp [hi]
        · have hj' : j ∉ insert i T.1 := by simp [hj, Ne.symm hij]
          have hi' : i ∉ insert j T.1 := by simp [hi, hij]
          rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hj', dite_eq_left hi']
          have hset : (⟨insert i (insert j T.1), by rw [Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem hj, T.2]⟩ : AltIdx n (r + 2)) =
              ⟨insert j (insert i T.1), by rw [Finset.card_insert_of_notMem hj', Finset.card_insert_of_notMem hi, T.2]⟩ :=
            Subtype.ext (Finset.insert_comm i j T.1)
          rw [hset]
          have hsw := insertSign_insert_swap T.1 hi hj hij
          have hsq1 := insertSign_sq T.1 i
          have hsq2 := insertSign_sq T.1 j
          have hneg : insertSign T.1 j * insertSign (insert j T.1) i = -(insertSign T.1 i * insertSign (insert i T.1) j) := by
            have hA := insertSign_sq (insert i T.1) j
            calc insertSign T.1 j * insertSign (insert j T.1) i
                = insertSign T.1 j * insertSign (insert j T.1) i * (insertSign (insert i T.1) j * insertSign (insert i T.1) j) := by rw [hA, mul_one]
              _ = insertSign T.1 j * (insertSign (insert i T.1) j * insertSign (insert j T.1) i) * insertSign (insert i T.1) j := by ring
              _ = insertSign T.1 j * (-(insertSign T.1 i * insertSign T.1 j)) * insertSign (insert i T.1) j := by rw [hsw]
              _ = -(insertSign T.1 i * (insertSign T.1 j * insertSign T.1 j) * insertSign (insert i T.1) j) := by ring
              _ = -(insertSign T.1 i * insertSign (insert i T.1) j) := by rw [hsq2, mul_one]
          linear_combination f ⟨insert j (insert i T.1), _⟩ * hneg
      · have hj' : ¬ j ∉ insert i T.1 := fun h => hj (fun hm => h (Finset.mem_insert_of_mem hm))
        rw [dite_eq_left hi, dite_eq_right hj, dite_eq_right hj', neg_zero]
    · have hi' : ¬ i ∉ insert j T.1 := fun h => hi (fun hm => h (Finset.mem_insert_of_mem hm))
      rw [dite_eq_right hi]
      by_cases hj : j ∉ T.1
      · rw [dite_eq_left hj, dite_eq_right hi', neg_zero]
      · rw [dite_eq_right hj, neg_zero]
  have hneg_sum : (∑ i : Fin n, ∑ j : Fin n, term i j) = -(∑ i : Fin n, ∑ j : Fin n, term i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => hanti j i
  linarith

/-- Anticommutator identity `ι_u (u ∧ (ι_u f)) = n • ι_u f` on `Λ^{r+1} ℝ^n`. -/
lemma iotaU_wedgeU_iotaU {n r : ℕ} (f : AltVec n (r + 1)) :
    iotaU n r (wedgeU n r (iotaU n r f)) = (n : ℝ) • iotaU n r f := by
  cases r with
  | zero =>
      funext T
      have hT : T.1 = ∅ := Finset.card_eq_zero.mp T.2
      simp only [iotaU, wedgeU, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ i : Fin n,
          (if hi : i ∉ T.1 then insertSign T.1 i *
            ∑ j : Fin n, if hj : j ∈ insert i T.1 then
              insertSign ((insert i T.1).erase j) j *
              iotaU n 0 f ⟨(insert i T.1).erase j, by rw [Finset.card_erase_of_mem hj, Finset.card_insert_of_notMem hi, T.2]⟩
            else 0 else 0) = iotaU n 0 f T := by
        intro i
        have hi : i ∉ T.1 := by rw [hT]; simp
        rw [dite_eq_left hi]
        rw [Finset.sum_eq_single i]
        · have hj : i ∈ insert i T.1 := Finset.mem_insert_self i T.1
          rw [dite_eq_left hj]
          have her : (insert i T.1).erase i = T.1 := Finset.erase_insert hi
          have hsub : (⟨(insert i T.1).erase i, by rw [Finset.card_erase_of_mem hj, Finset.card_insert_of_notMem hi, T.2]⟩ : AltIdx n 0) = T :=
            Subtype.ext her
          rw [hsub, her, ← mul_assoc, insertSign_sq, one_mul]
        · intro j _ hji
          have hj : j ∉ insert i T.1 := by rw [hT]; simp [hji]
          rw [dite_eq_right hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hbody : (∑ i : Fin n, if hi : i ∉ T.1 then insertSign T.1 i *
            ∑ j : Fin n, if hj : j ∈ insert i T.1 then
              insertSign ((insert i T.1).erase j) j *
              iotaU n 0 f ⟨(insert i T.1).erase j, by rw [Finset.card_erase_of_mem hj, Finset.card_insert_of_notMem hi, T.2]⟩
            else 0 else 0) = ∑ _i : Fin n, iotaU n 0 f T :=
        Finset.sum_congr rfl fun i _ => hterm i
      change (∑ i : Fin n, if hi : i ∉ T.1 then insertSign T.1 i *
            ∑ j : Fin n, if hj : j ∈ insert i T.1 then
              insertSign ((insert i T.1).erase j) j *
              iotaU n 0 f ⟨(insert i T.1).erase j, by rw [Finset.card_erase_of_mem hj, Finset.card_insert_of_notMem hi, T.2]⟩
            else 0 else 0) = (n : ℝ) * iotaU n 0 f T
      rw [hbody, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  | succ k =>
      -- Prove the general Clifford anticommutator `ι_u (u ∧ g) + u ∧ (ι_u g) = n • g` for `g = ι_u f`!
      suffices hcliff : ∀ g : AltVec n (k + 1),
          iotaU n (k + 1) (wedgeU n (k + 1) g) + wedgeU n k (iotaU n k g) = (n : ℝ) • g by
        have h := hcliff (iotaU n (k + 1) f)
        rw [iotaU_comp_iotaU f, map_zero, add_zero] at h
        exact h
      intro g
      funext T
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, iotaU, wedgeU, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : (∑ i : Fin n, if hi : i ∉ T.1 then insertSign T.1 i *
            ∑ j : Fin n, if hj : j ∈ insert i T.1 then
              insertSign ((insert i T.1).erase j) j *
              g ⟨(insert i T.1).erase j, by rw [Finset.card_erase_of_mem hj, Finset.card_insert_of_notMem hi, T.2]; omega⟩
            else 0 else 0) =
          (((Finset.univ : Finset (Fin n)).filter (· ∉ T.1)).card : ℝ) * g T +
          ∑ i : Fin n, ∑ j : Fin n,
            if hi : i ∉ T.1 then if hj : j ∈ T.1 then
              insertSign T.1 i * insertSign ((insert i T.1).erase j) j *
              g ⟨(insert i T.1).erase j, by rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hj), Finset.card_insert_of_notMem hi, T.2]; omega⟩
            else 0 else 0 := by
        have hcard : (((Finset.univ : Finset (Fin n)).filter (· ∉ T.1)).card : ℝ) * g T =
            ∑ i : Fin n, if i ∉ T.1 then g T else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hcard, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∉ T.1
        · rw [dite_eq_left hi, ite_eq_left hi, Finset.mul_sum]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hdiag : insertSign T.1 i *
              (if hj : i ∈ insert i T.1 then insertSign ((insert i T.1).erase i) i *
                g ⟨(insert i T.1).erase i, by rw [Finset.card_erase_of_mem hj, Finset.card_insert_of_notMem hi, T.2]; omega⟩ else 0) =
              g T := by
            rw [dite_eq_left (Finset.mem_insert_self i T.1)]
            have her : (insert i T.1).erase i = T.1 := Finset.erase_insert hi
            have hsub : (⟨(insert i T.1).erase i, by rw [Finset.card_erase_of_mem (Finset.mem_insert_self i T.1),
                Finset.card_insert_of_notMem hi, T.2]; omega⟩ : AltIdx n (k + 1)) = T := Subtype.ext her
            rw [hsub, her, ← mul_assoc, insertSign_sq, one_mul]
          rw [hdiag]; congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have h0 : (if hi' : i ∉ T.1 then if hj : i ∈ T.1 then
              insertSign T.1 i * insertSign ((insert i T.1).erase i) i *
              g ⟨(insert i T.1).erase i, by rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hj), Finset.card_insert_of_notMem hi', T.2]; omega⟩
            else 0 else 0) = 0 := by rw [dite_eq_left hi, dite_eq_right hi]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun j hjne => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hjne).1
          rw [dite_eq_left hi]
          by_cases hj : j ∈ T.1
          · rw [dite_eq_left (Finset.mem_insert_of_mem hj), dite_eq_left hj]; ring
          · have hj' : j ∉ insert i T.1 := by simp [hj, hji]
            rw [dite_eq_right hj', dite_eq_right hj, mul_zero]
        · rw [dite_eq_right hi, ite_eq_right hi, zero_add]; symm
          apply Finset.sum_eq_zero; intro j _; rw [dite_eq_right hi]
      have h2 : (∑ j : Fin n, if hj : j ∈ T.1 then insertSign (T.1.erase j) j *
            ∑ i : Fin n, if hi : i ∉ T.1.erase j then
              insertSign (T.1.erase j) i *
              g ⟨insert i (T.1.erase j), by rw [Finset.card_insert_of_notMem hi, Finset.card_erase_of_mem hj, T.2]; omega⟩
            else 0 else 0) =
          (((Finset.univ : Finset (Fin n)).filter (· ∈ T.1)).card : ℝ) * g T +
          ∑ i : Fin n, ∑ j : Fin n,
            if hi : i ∉ T.1 then if hj : j ∈ T.1 then
              insertSign (T.1.erase j) j * insertSign (T.1.erase j) i *
              g ⟨insert i (T.1.erase j), by rw [Finset.card_insert_of_notMem (fun hm => hi (Finset.mem_of_mem_erase hm)),
                Finset.card_erase_of_mem hj, T.2]; omega⟩
            else 0 else 0 := by
        have hcard : (((Finset.univ : Finset (Fin n)).filter (· ∈ T.1)).card : ℝ) * g T =
            ∑ j : Fin n, if j ∈ T.1 then g T else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hcard, Finset.sum_comm (f := fun i j => _), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ T.1
        · rw [dite_eq_left hj, ite_eq_left hj, Finset.mul_sum]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hdiag : insertSign (T.1.erase j) j *
              (if hi : j ∉ T.1.erase j then insertSign (T.1.erase j) j *
                g ⟨insert j (T.1.erase j), by rw [Finset.card_insert_of_notMem hi, Finset.card_erase_of_mem hj, T.2]; omega⟩ else 0) =
              g T := by
            rw [dite_eq_left (Finset.notMem_erase j T.1)]
            have hins : insert j (T.1.erase j) = T.1 := Finset.insert_erase hj
            have hcard_j : (insert j (T.1.erase j)).card = k + 1 := by
              rw [Finset.card_insert_of_notMem (Finset.notMem_erase j T.1), Finset.card_erase_of_mem hj, T.2]; omega
            have hsub : (⟨insert j (T.1.erase j), hcard_j⟩ : AltIdx n (k + 1)) = T := Subtype.ext hins
            rw [hsub, ← mul_assoc, insertSign_sq, one_mul]
          rw [hdiag]; congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have h0 : (if hi : j ∉ T.1 then if hj' : j ∈ T.1 then
              insertSign (T.1.erase j) j * insertSign (T.1.erase j) j *
              g ⟨insert j (T.1.erase j), by rw [Finset.card_insert_of_notMem (fun hm => hi (Finset.mem_of_mem_erase hm)),
                Finset.card_erase_of_mem hj', T.2]; omega⟩
            else 0 else 0) = 0 := by rw [dite_eq_right (not_not.mpr hj)]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun i hine => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hine).1
          by_cases hi : i ∉ T.1
          · have hi' : i ∉ T.1.erase j := fun hm => hi (Finset.mem_of_mem_erase hm)
            rw [dite_eq_left hi', dite_eq_left hi, dite_eq_left hj]; ring
          · have hi' : ¬ i ∉ T.1.erase j := not_not.mpr (Finset.mem_erase.mpr ⟨hij, not_not.mp hi⟩)
            rw [dite_eq_right hi', dite_eq_right hi, mul_zero]
        · rw [dite_eq_right hj, ite_eq_right hj, zero_add]; symm
          apply Finset.sum_eq_zero; intro i _; by_cases hi : i ∉ T.1 <;> simp [hi, hj]
      rw [h1, h2]
      have hcard_sum :
          (((Finset.univ : Finset (Fin n)).filter (· ∉ T.1)).card : ℝ) +
          (((Finset.univ : Finset (Fin n)).filter (· ∈ T.1)).card : ℝ) = (n : ℝ) := by
        have hnat : ((Finset.univ : Finset (Fin n)).filter (· ∉ T.1)).card +
            ((Finset.univ : Finset (Fin n)).filter (· ∈ T.1)).card = n := by
          have hd : Disjoint ((Finset.univ : Finset (Fin n)).filter (· ∉ T.1))
              ((Finset.univ : Finset (Fin n)).filter (· ∈ T.1)) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          have hu : ((Finset.univ : Finset (Fin n)).filter (· ∉ T.1)) ∪
              ((Finset.univ : Finset (Fin n)).filter (· ∈ T.1)) = Finset.univ := by
            ext x
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact (em (x ∈ T.1)).symm
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast hnat
      have hcancel :
          (∑ i : Fin n, ∑ j : Fin n,
            if hi : i ∉ T.1 then if hj : j ∈ T.1 then
              insertSign T.1 i * insertSign ((insert i T.1).erase j) j *
              g ⟨(insert i T.1).erase j, by rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hj), Finset.card_insert_of_notMem hi, T.2]; omega⟩
            else 0 else 0) +
          (∑ i : Fin n, ∑ j : Fin n,
            if hi : i ∉ T.1 then if hj : j ∈ T.1 then
              insertSign (T.1.erase j) j * insertSign (T.1.erase j) i *
              g ⟨insert i (T.1.erase j), by rw [Finset.card_insert_of_notMem (fun hm => hi (Finset.mem_of_mem_erase hm)),
                Finset.card_erase_of_mem hj, T.2]; omega⟩
            else 0 else 0) = 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero; intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero; intro j _
        by_cases hi : i ∉ T.1
        · by_cases hj : j ∈ T.1
          · rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hi, dite_eq_left hj]
            have hij : i ≠ j := fun h => hi (h ▸ hj)
            have hset_eq' : (insert i T.1).erase j = insert i (T.1.erase j) := by
              ext x; simp only [Finset.mem_erase, Finset.mem_insert]
              constructor
              · rintro ⟨hxj, rfl | hxT⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hxj, hxT⟩
              · rintro (rfl | ⟨hxj, hxT⟩)
                · exact ⟨hij, Or.inl rfl⟩
                · exact ⟨hxj, Or.inr hxT⟩
            have hsub : (⟨(insert i T.1).erase j, by rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hj), Finset.card_insert_of_notMem hi, T.2]; omega⟩ : AltIdx n (k + 1)) =
                ⟨insert i (T.1.erase j), by rw [Finset.card_insert_of_notMem (fun hm => hi (Finset.mem_of_mem_erase hm)),
                  Finset.card_erase_of_mem hj, T.2]; omega⟩ := Subtype.ext hset_eq'
            rw [hsub, hset_eq']
            have hT_eq : T.1 = insert j (T.1.erase j) := (Finset.insert_erase hj).symm
            have hsw := insertSign_insert_swap (T.1.erase j) (fun hm => hi (Finset.mem_of_mem_erase hm))
              (Finset.notMem_erase j T.1) hij
            rw [← hT_eq] at hsw
            linear_combination g ⟨insert i (T.1.erase j), _⟩ * hsw
          · rw [dite_eq_left hi, dite_eq_right hj, dite_eq_left hi, dite_eq_right hj, add_zero]
        · rw [dite_eq_right hi, dite_eq_right hi, add_zero]
      linear_combination g T * hcard_sum + hcancel

/-- Orthogonal projector `projAlt n r : Λ^{r+1} ℝ^n → Λ^{r+1} V_0` (`I - (1/n) u ∧ ι_u`). -/
noncomputable def projAlt (n r : ℕ) : AltVec n (r + 1) →ₗ[ℝ] AltVec n (r + 1) :=
  LinearMap.id - ((n : ℝ)⁻¹) • ((wedgeU n r).comp (iotaU n r))

lemma iotaU_projAlt {n r : ℕ} (hn : 1 ≤ n) (f : AltVec n (r + 1)) :
    iotaU n r (projAlt n r f) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [projAlt, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_sub, map_smul, iotaU_wedgeU_iotaU, smul_smul, inv_mul_cancel₀ hn0,
    one_smul, sub_self]

lemma projAlt_eq_self_of_iotaU_eq_zero {n r : ℕ} {f : AltVec n (r + 1)} (hf : iotaU n r f = 0) :
    projAlt n r f = f := by
  simp [projAlt, hf]

lemma projAlt_idempotent {n r : ℕ} (hn : 1 ≤ n) (f : AltVec n (r + 1)) :
    projAlt n r (projAlt n r f) = projAlt n r f :=
  projAlt_eq_self_of_iotaU_eq_zero (iotaU_projAlt hn f)

lemma vecDot_projAlt_left {n r : ℕ} (f g : AltVec n (r + 1)) :
    vecDot (projAlt n r f) g = vecDot f (projAlt n r g) := by
  simp only [projAlt, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, vecDot_sub_left, vecDot_sub_right, vecDot_smul_left, vecDot_smul_right]
  congr 2
  rw [vecDot_comm, ← vecDot_iotaU_eq_wedgeU, vecDot_comm, vecDot_iotaU_eq_wedgeU]

/-- Exact projected inner product formula `<P f, P g> = <f, g> - (1/n) <ι_u f, ι_u g>`. -/
lemma vecDot_projAlt_projAlt {n r : ℕ} (hn : 1 ≤ n) (f g : AltVec n (r + 1)) :
    vecDot (projAlt n r f) (projAlt n r g) =
      vecDot f g - (1 / (n : ℝ)) * vecDot (iotaU n r f) (iotaU n r g) := by
  rw [vecDot_projAlt_left, projAlt_idempotent hn]
  simp only [projAlt, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, vecDot_sub_right, vecDot_smul_right, ← vecDot_iotaU_eq_wedgeU, one_div]

/-- `S_n`-equivariance of contraction `ι_u`. -/
lemma iotaU_rhoAlt_comm {n r : ℕ} (w : Equiv.Perm (Fin n)) (f : AltVec n (r + 1)) :
    iotaU n r (rhoAlt n (r + 1) w f) = rhoAlt n r w (iotaU n r f) := by
  funext T
  change (∑ i : Fin n, if hi : i ∉ T.1 then
      insertSign T.1 i * (permSetSign w⁻¹ (insert i T.1) *
        f (mapAltIdx w⁻¹ ⟨insert i T.1, by rw [Finset.card_insert_of_notMem hi, T.2]⟩))
      else 0) =
    permSetSign w⁻¹ T.1 * ∑ j : Fin n, if hj : j ∉ (mapAltIdx w⁻¹ T).1 then
      insertSign (mapAltIdx w⁻¹ T).1 j *
        f ⟨insert j (mapAltIdx w⁻¹ T).1, by rw [Finset.card_insert_of_notMem hj, (mapAltIdx w⁻¹ T).2]⟩
      else 0
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv w⁻¹ (fun i =>
    if hi : i ∉ T.1 then
      insertSign T.1 i * (permSetSign w⁻¹ (insert i T.1) *
        f (mapAltIdx w⁻¹ ⟨insert i T.1, by rw [Finset.card_insert_of_notMem hi, T.2]⟩))
    else 0) (fun j =>
    permSetSign w⁻¹ T.1 * (if hj : j ∉ (mapAltIdx w⁻¹ T).1 then
      insertSign (mapAltIdx w⁻¹ T).1 j * f ⟨insert j (mapAltIdx w⁻¹ T).1, by rw [Finset.card_insert_of_notMem hj, (mapAltIdx w⁻¹ T).2]⟩
    else 0)) fun i => ?_
  have hiff : i ∉ T.1 ↔ w⁻¹ i ∉ (mapAltIdx w⁻¹ T).1 := by
    simp only [mapAltIdx, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro h ⟨x, hx, heq⟩; exact h (w⁻¹.injective heq ▸ hx)
    · intro h hi; exact h ⟨i, hi, rfl⟩
  by_cases hi : i ∉ T.1
  · have hi' : w⁻¹ i ∉ (mapAltIdx w⁻¹ T).1 := hiff.mp hi
    rw [dite_eq_left hi, dite_eq_left hi']
    have hset : mapAltIdx w⁻¹ ⟨insert i T.1, by rw [Finset.card_insert_of_notMem hi, T.2]⟩ =
        ⟨insert (w⁻¹ i) (mapAltIdx w⁻¹ T).1, by rw [Finset.card_insert_of_notMem hi', (mapAltIdx w⁻¹ T).2]⟩ := by
      apply Subtype.ext; ext x; simp [mapAltIdx]
    rw [hset]
    have hsign := permSetSign_insert w⁻¹ T.1 hi
    change insertSign T.1 i * (permSetSign w⁻¹ (insert i T.1) * f _) =
      permSetSign w⁻¹ T.1 * (insertSign (T.1.map w⁻¹.toEmbedding) (w⁻¹ i) * f _)
    linear_combination f _ * hsign
  · have hi' : ¬ w⁻¹ i ∉ (mapAltIdx w⁻¹ T).1 := fun h => hi (hiff.mpr h)
    rw [dite_eq_right hi, dite_eq_right hi', mul_zero]

/-- `S_n`-equivariance of `wedgeU`. -/
lemma wedgeU_rhoAlt_comm {n r : ℕ} (w : Equiv.Perm (Fin n)) (g : AltVec n r) :
    wedgeU n r (rhoAlt n r w g) = rhoAlt n (r + 1) w (wedgeU n r g) := by
  funext S
  rw [← vecDot_stdBasis_left S (wedgeU n r (rhoAlt n r w g)),
      ← vecDot_stdBasis_left S (rhoAlt n (r + 1) w (wedgeU n r g)), ← vecDot_iotaU_eq_wedgeU]
  have h1 : vecDot (stdBasis S) (rhoAlt n (r + 1) w (wedgeU n r g)) =
      vecDot (rhoAlt n (r + 1) w⁻¹ (stdBasis S)) (wedgeU n r g) := by
    have h := vecDot_rhoAlt w⁻¹ (stdBasis S) (rhoAlt n (r + 1) w (wedgeU n r g))
    have hc : rhoAlt n (r + 1) w⁻¹ (rhoAlt n (r + 1) w (wedgeU n r g)) = wedgeU n r g := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [hc] at h; exact h.symm
  have h2 : vecDot (iotaU n r (stdBasis S)) (rhoAlt n r w g) =
      vecDot (rhoAlt n r w⁻¹ (iotaU n r (stdBasis S))) g := by
    have h := vecDot_rhoAlt w⁻¹ (iotaU n r (stdBasis S)) (rhoAlt n r w g)
    have hc : rhoAlt n r w⁻¹ (rhoAlt n r w g) = g := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [hc] at h; exact h.symm
  rw [h1, h2, ← vecDot_iotaU_eq_wedgeU, iotaU_rhoAlt_comm]

/-- `S_n`-equivariance of `projAlt`. -/
lemma projAlt_rhoAlt_comm {n r : ℕ} (w : Equiv.Perm (Fin n)) (f : AltVec n (r + 1)) :
    projAlt n r (rhoAlt n (r + 1) w f) = rhoAlt n (r + 1) w (projAlt n r f) := by
  simp only [projAlt, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_sub, map_smul, iotaU_rhoAlt_comm, wedgeU_rhoAlt_comm]

lemma projAlt_comm_evalRep {n r : ℕ} (x : MonoidAlgebra ℝ (Equiv.Perm (Fin n))) (f : AltVec n (r + 1)) :
    projAlt n r (evalRep (rhoAlt n (r + 1)) x f) = evalRep (rhoAlt n (r + 1)) x (projAlt n r f) := by
  simp only [evalRep, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun w _ => by rw [projAlt_rhoAlt_comm]

/-- Reversal operator `R = rhoAlt n r (revPerm n)` on `Λ^r ℝ^n`. -/
noncomputable def revAlt (n r : ℕ) : AltVec n r →ₗ[ℝ] AltVec n r :=
  rhoAlt n r (revPerm n)

lemma revAlt_apply {n r : ℕ} (f : AltVec n r) (S : AltIdx n r) :
    revAlt n r f S = (-1 : ℝ) ^ (r.choose 2) * f (mapAltIdx (revPerm n) S) := by
  change permSetSign (revPerm n)⁻¹ S.1 * f (mapAltIdx (revPerm n)⁻¹ S) = _
  rw [revPerm_inv, permSetSign_revPerm, S.2]

lemma revAlt_involutive {n r : ℕ} (f : AltVec n r) : revAlt n r (revAlt n r f) = f := by
  unfold revAlt
  rw [← mul_apply_eq_comp, ← map_mul, revPerm_mul_self, map_one]; rfl

lemma vecDot_revAlt_left {n r : ℕ} (f g : AltVec n r) :
    vecDot (revAlt n r f) g = vecDot f (revAlt n r g) := by
  have h := vecDot_rhoAlt (revPerm n) f (revAlt n r g)
  change vecDot (revAlt n r f) (revAlt n r (revAlt n r g)) = vecDot f (revAlt n r g) at h
  rwa [revAlt_involutive] at h

/-- Combined projector `Q_{sgn} = projAlt ∘ (1/2)(I + sgn • revAlt)` onto the `sgn`-reversal
eigenspace of `Λ^{r+1} V_0` (`sgn^2 = 1`). -/
noncomputable def projRevAlt (n r : ℕ) (sgn : ℝ) : AltVec n (r + 1) →ₗ[ℝ] AltVec n (r + 1) :=
  (projAlt n r).comp ((1 / 2 : ℝ) • (LinearMap.id + sgn • revAlt n (r + 1)))

lemma projRevAlt_symm {n r : ℕ} (sgn : ℝ) (f g : AltVec n (r + 1)) :
    vecDot (projRevAlt n r sgn f) g = vecDot f (projRevAlt n r sgn g) := by
  simp only [projRevAlt, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply]
  have hrev_comm : ∀ x, projAlt n r (revAlt n (r + 1) x) = revAlt n (r + 1) (projAlt n r x) :=
    fun x => projAlt_rhoAlt_comm (revPerm n) x
  rw [vecDot_projAlt_left, vecDot_smul_left, vecDot_add_left, vecDot_smul_left, vecDot_revAlt_left]
  rw [map_smul, map_add, map_smul, vecDot_smul_right, vecDot_add_right, vecDot_smul_right, hrev_comm]

lemma projRevAlt_idem {n r : ℕ} (hn : 1 ≤ n) {sgn : ℝ} (hsgn : sgn * sgn = 1) (f : AltVec n (r + 1)) :
    projRevAlt n r sgn (projRevAlt n r sgn f) = projRevAlt n r sgn f := by
  let Qrev : AltVec n (r + 1) →ₗ[ℝ] AltVec n (r + 1) :=
    (1 / 2 : ℝ) • (LinearMap.id + sgn • revAlt n (r + 1))
  have hcomm : ∀ x, projAlt n r (Qrev x) = Qrev (projAlt n r x) := fun x => by
    simp only [Qrev, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add]
    unfold revAlt
    rw [projAlt_rhoAlt_comm (revPerm n)]
  have hQrev_idem : ∀ x, Qrev (Qrev x) = Qrev x := fun x => by
    funext S
    simp only [Qrev, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add,
      revAlt_involutive, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    calc (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (x S + sgn * revAlt n (r + 1) x S) +
          sgn * ((1 / 2 : ℝ) * (revAlt n (r + 1) x S + sgn * x S)))
        = (1 / 2 : ℝ) * (((1 + sgn * sgn) / 2) * x S + sgn * revAlt n (r + 1) x S) := by ring
      _ = (1 / 2 : ℝ) * (x S + sgn * revAlt n (r + 1) x S) := by rw [hsgn]; ring
  change projAlt n r (Qrev (projAlt n r (Qrev f))) = projAlt n r (Qrev f)
  rw [← hcomm, projAlt_idempotent hn, hQrev_idem]

lemma projRevAlt_comm_evalRep_nu {n r : ℕ} (lam : Nat.Partition n) (sgn : ℝ) (f : AltVec n (r + 1)) :
    projRevAlt n r sgn (evalRep (rhoAlt n (r + 1)) (nu ℝ lam) f) =
      evalRep (rhoAlt n (r + 1)) (nu ℝ lam) (projRevAlt n r sgn f) := by
  simp only [projRevAlt, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply]
  have hR : revAlt n (r + 1) (evalRep (rhoAlt n (r + 1)) (nu ℝ lam) f) =
      evalRep (rhoAlt n (r + 1)) (nu ℝ lam) (revAlt n (r + 1) f) := by
    have h := congrArg (fun T => T f) (rho_revPerm_comm_evalRep_nu (rhoAlt n (r + 1)) lam)
    simpa [revAlt, mul_apply_eq_comp] using h
  rw [hR, ← map_smul, ← map_add, ← map_smul, projAlt_comm_evalRep]

/-! ## Section 4: Weak Compositions, Gap Bijection, and Master Gap-Binomial Identities -/

/-- Weak compositions of `M` into `m` nonnegative parts. -/
abbrev WeakComp (m M : ℕ) := { g : Fin m → ℕ // ∑ i : Fin m, g i = M }

noncomputable instance instFintypeWeakComp (m M : ℕ) : Fintype (WeakComp m M) :=
  Fintype.ofEquiv { g : Fin m → Fin (M + 1) // ∑ i : Fin m, (g i).val = M }
    { toFun := fun g => ⟨fun i => (g.1 i).val, g.2⟩
      invFun := fun g => ⟨fun i => ⟨g.1 i, Nat.lt_succ_of_le (by
        have h := Finset.single_le_sum (f := g.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [g.2] at h; exact h)⟩, g.2⟩
      left_inv := fun g => by apply Subtype.ext; funext i; exact Fin.ext rfl
      right_inv := fun g => by apply Subtype.ext; funext i; rfl }

/-- Hockey-Stick / Chu-Vandermonde identity:
`∑_{t = 0}^M C(t, a) * C(M - t, b) = C(M + 1, a + b + 1)`. -/
theorem sum_choose_mul_choose (M a b : ℕ) :
    ∑ t ∈ Finset.range (M + 1), t.choose a * (M - t).choose b = (M + 1).choose (a + b + 1) := by
  induction M generalizing b with
  | zero =>
      rw [Finset.sum_range_one, Nat.sub_zero]
      cases a with
      | zero =>
          cases b with
          | zero => simp
          | succ b' =>
              rw [Nat.choose_eq_zero_of_lt (show 1 < 0 + (b' + 1) + 1 by omega)]
              simp
      | succ a' =>
          simp [Nat.choose_eq_zero_of_lt (show 1 < (a' + 1) + b + 1 by omega)]
  | succ M ih =>
      cases b with
      | zero =>
          have ih0 := ih 0
          simp only [Nat.choose_zero_right, mul_one, add_zero] at ih0 ⊢
          rw [Finset.sum_range_succ, ih0, Nat.choose_succ_succ (M + 1) a, add_comm]
      | succ b' =>
          rw [Finset.sum_range_succ]
          have hlast : (M + 1).choose a * (M + 1 - (M + 1)).choose (b' + 1) = 0 := by
            simp
          rw [hlast, add_zero]
          have hstep : ∀ t ∈ Finset.range (M + 1),
              t.choose a * (M + 1 - t).choose (b' + 1) =
              t.choose a * (M - t).choose b' + t.choose a * (M - t).choose (b' + 1) := by
            intro t ht
            have htM : t ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
            rw [show M + 1 - t = (M - t) + 1 by omega, Nat.choose_succ_succ, mul_add]
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih b', ih (b' + 1)]
          rw [show a + (b' + 1) + 1 = (a + b' + 1) + 1 by omega]
          exact (Nat.choose_succ_succ (M + 1) (a + b' + 1)).symm

/-- **Master Gap-Binomial Summation Lemma**:
For `1 ≤ m`, `M : ℕ`, and any exponents `a : Fin m → ℕ`,
`∑_{g : WeakComp m M} ∏_i C(g_i, a_i) = C(M + m - 1, m - 1 + ∑_i a_i)`. -/
theorem sum_weakComp_prod_choose : ∀ (m : ℕ), 1 ≤ m → ∀ (M : ℕ) (a : Fin m → ℕ),
    (∑ g : WeakComp m M, ∏ i : Fin m, (g.1 i).choose (a i)) =
      (M + m - 1).choose (m - 1 + ∑ i : Fin m, a i)
  | 0, hm, _, _ => by omega
  | 1, _, M, a => by
      have huniq : ∀ g : WeakComp 1 M, g = ⟨fun _ => M, by simp⟩ := fun g => by
        apply Subtype.ext; funext i
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        simpa [Fin.sum_univ_one] using g.2
      rw [Finset.sum_eq_single ⟨fun _ => M, by simp⟩]
      · simp
      · intro g _ hg; exact absurd (huniq g) hg
      · intro h; exact absurd (Finset.mem_univ _) h
  | m + 2, _, M, a => by
      have ih := sum_weakComp_prod_choose (m + 1) (by omega)
      let e : WeakComp (m + 2) M ≃ Σ t : Fin (M + 1), WeakComp (m + 1) (M - t.val) :=
        { toFun := fun g =>
            have hle : g.1 (Fin.last (m + 1)) ≤ M := by
              have h := g.2; rw [Fin.sum_univ_castSucc] at h; omega
            ⟨⟨g.1 (Fin.last (m + 1)), Nat.lt_succ_of_le hle⟩,
             ⟨fun i => g.1 i.castSucc, by have h := g.2; rw [Fin.sum_univ_castSucc] at h; dsimp only; omega⟩⟩
          invFun := fun ⟨t, g'⟩ =>
            ⟨Fin.snoc g'.1 t.val, by
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.snoc_castSucc, Fin.snoc_last, g'.2]
              have := t.isLt; omega⟩
          left_inv := fun g => by
            apply Subtype.ext; funext i
            refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
          right_inv := fun ⟨t, g'⟩ => by
            have hheq : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (x : WeakComp (m + 1) k₁) (y : WeakComp (m + 1) k₂),
                x.1 = y.1 → HEq x y := fun hk x y h => by subst hk; exact heq_of_eq (Subtype.ext h)
            apply Sigma.ext
            · apply Fin.ext; simp
            · exact hheq (by simp) _ _ (by funext j; simp) }
      rw [Fintype.sum_equiv e _ (fun p : Σ t : Fin (M + 1), WeakComp (m + 1) (M - t.val) =>
          (p.1.val).choose (a (Fin.last (m + 1))) * ∏ j : Fin (m + 1), (p.2.1 j).choose (a j.castSucc))]
      · rw [Fintype.sum_sigma]
        have hinner : ∀ t : Fin (M + 1),
            (∑ g' : WeakComp (m + 1) (M - t.val),
              (t.val).choose (a (Fin.last (m + 1))) * ∏ j : Fin (m + 1), (g'.1 j).choose (a j.castSucc)) =
            (t.val).choose (a (Fin.last (m + 1))) *
              ((M - t.val) + (m + 1) - 1).choose (m + ∑ j : Fin (m + 1), a j.castSucc) := fun t => by
          rw [← Finset.mul_sum, ih (M - t.val) (fun j => a j.castSucc)]
          simp
        simp_rw [hinner]
        rw [Fin.sum_univ_eq_sum_range (fun t => t.choose (a (Fin.last (m + 1))) *
            (M - t + (m + 1) - 1).choose (m + ∑ j : Fin (m + 1), a j.castSucc))]
        have hext : (∑ t ∈ Finset.range (M + 1), t.choose (a (Fin.last (m + 1))) *
              (M - t + (m + 1) - 1).choose (m + ∑ j : Fin (m + 1), a j.castSucc)) =
            ∑ t ∈ Finset.range (M + m + 1), t.choose (a (Fin.last (m + 1))) *
              (M + m - t).choose (m + ∑ j : Fin (m + 1), a j.castSucc) := by
          have hsub : (∑ t ∈ Finset.range (M + 1), t.choose (a (Fin.last (m + 1))) *
                (M - t + (m + 1) - 1).choose (m + ∑ j : Fin (m + 1), a j.castSucc)) =
              ∑ t ∈ Finset.range (M + 1), t.choose (a (Fin.last (m + 1))) *
                (M + m - t).choose (m + ∑ j : Fin (m + 1), a j.castSucc) := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have htM : t ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
            rw [show M - t + (m + 1) - 1 = M + m - t by omega]
          rw [hsub]
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun t ht hnot => ?_
          have ht_lt : t < M + m + 1 := Finset.mem_range.mp ht
          have ht1 : M + 1 ≤ t := by simp only [Finset.mem_range] at hnot; omega
          have hlt : M + m - t < m + ∑ j : Fin (m + 1), a j.castSucc := by omega
          rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
        rw [hext, sum_choose_mul_choose (M + m) (a (Fin.last (m + 1))) (m + ∑ j : Fin (m + 1), a j.castSucc)]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        rw [show M + m + 1 = M + (m + 2) - 1 by omega,
            show a (Fin.last (m + 1)) + (m + ∑ j : Fin (m + 1), a j.castSucc) + 1 =
              m + 2 - 1 + ((∑ j : Fin (m + 1), a j.castSucc) + a (Fin.last (m + 1))) by omega]
      · intro g
        dsimp only [e, Equiv.coe_fn_mk]
        rw [Fin.prod_univ_castSucc, mul_comm]

/-- Single-gap product linearization:
`C(g, a) * C(g, b) = ∑_{t=0}^{min a b} C(a + b - t, a) * C(a, t) * C(g, a + b - t)`. -/
theorem choose_mul_choose_eq_sum (g a b : ℕ) :
    g.choose a * g.choose b =
      ∑ t ∈ Finset.range (min a b + 1),
        (a + b - t).choose a * a.choose t * g.choose (a + b - t) := by
  let S : Finset (Finset (Fin g) × Finset (Fin g)) :=
    (Finset.univ : Finset (Fin g)).powersetCard a ×ˢ (Finset.univ : Finset (Fin g)).powersetCard b
  have hLHS : S.card = g.choose a * g.choose b := by
    simp [S, Finset.card_product, Finset.card_powersetCard]
  rw [← hLHS]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun AB : Finset (Fin g) × Finset (Fin g) => (AB.1 ∩ AB.2).card)
      (t := Finset.range (min a b + 1))]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have ht_le : t ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hta : t ≤ a := le_trans ht_le (min_le_left a b)
    have htb : t ≤ b := le_trans ht_le (min_le_right a b)
    -- Fiber over `U = A ∪ B` of size `a + b - t`, `A ⊆ U` of size `a`, `I = A ∩ B ⊆ A` of size `t`!
    let T_sig := ((Finset.univ : Finset (Fin g)).powersetCard (a + b - t)).sigma fun U =>
      (U.powersetCard a).sigma fun A => A.powersetCard t
    have hcard_T : T_sig.card = (a + b - t).choose a * a.choose t * g.choose (a + b - t) := by
      simp only [T_sig, Finset.card_sigma]
      have h1 : ∀ U ∈ (Finset.univ : Finset (Fin g)).powersetCard (a + b - t),
          (∑ A ∈ U.powersetCard a, (A.powersetCard t).card) = (a + b - t).choose a * a.choose t := by
        intro U hU
        have hUc : U.card = a + b - t := (Finset.mem_powersetCard.mp hU).2
        have h2 : ∀ A ∈ U.powersetCard a, (A.powersetCard t).card = a.choose t := fun A hA => by
          rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp hA).2]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_powersetCard, hUc, smul_eq_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [← hcard_T]
    refine Finset.card_bij (fun AB _ => ⟨AB.1 ∪ AB.2, ⟨AB.1, AB.1 ∩ AB.2⟩⟩) ?_ ?_ ?_
    · intro ⟨A, B⟩ hAB
      rcases Finset.mem_filter.mp hAB with ⟨hS, hinter⟩
      rcases Finset.mem_product.mp hS with ⟨hA, hB⟩
      have hAc : A.card = a := (Finset.mem_powersetCard.mp hA).2
      have hBc : B.card = b := (Finset.mem_powersetCard.mp hB).2
      have hUc : (A ∪ B).card = a + b - t := by
        have := Finset.card_union_add_card_inter A B
        rw [hAc, hBc, hinter] at this; omega
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hUc⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, hAc⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hinter⟩⟩⟩
    · intro ⟨A₁, B₁⟩ _ ⟨A₂, B₂⟩ _ heq
      have hU : A₁ ∪ B₁ = A₂ ∪ B₂ := congrArg Sigma.fst heq
      have hA : A₁ = A₂ := by
        have h2 := eq_of_heq (Sigma.mk.inj heq).2
        exact congrArg Sigma.fst h2
      have hI : A₁ ∩ B₁ = A₂ ∩ B₂ := by
        have h2 := eq_of_heq (Sigma.mk.inj heq).2
        exact eq_of_heq (Sigma.mk.inj h2).2
      have hB : B₁ = B₂ := by
        ext x
        have h1 : x ∈ A₁ ∪ B₁ ↔ x ∈ A₂ ∪ B₂ := by rw [hU]
        have h2 : x ∈ A₁ ↔ x ∈ A₂ := by rw [hA]
        have h3 : x ∈ A₁ ∩ B₁ ↔ x ∈ A₂ ∩ B₂ := by rw [hI]
        simp only [Finset.mem_union, Finset.mem_inter] at h1 h3
        tauto
      exact Prod.ext hA hB
    · intro ⟨U, ⟨A, I⟩⟩ hmem
      rcases Finset.mem_sigma.mp hmem with ⟨hU, hAI⟩
      rcases Finset.mem_sigma.mp hAI with ⟨hA, hI⟩
      rcases Finset.mem_powersetCard.mp hU with ⟨_, hUc⟩
      rcases Finset.mem_powersetCard.mp hA with ⟨hAU, hAc⟩
      rcases Finset.mem_powersetCard.mp hI with ⟨hIA, hIc⟩
      let B := (U \ A) ∪ I
      have hdisj : Disjoint (U \ A) I := Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx1).2 (hIA hx2)
      have hBc : B.card = b := by
        dsimp only [B]
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hAU, hUc, hAc, hIc]
        omega
      have hAB_U : A ∪ B = U := by
        ext x; simp only [B, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (hxA | (⟨hxU, _⟩ | hxI))
          · exact hAU hxA
          · exact hxU
          · exact hAU (hIA hxI)
        · intro hxU; by_cases hxA : x ∈ A
          · exact Or.inl hxA
          · exact Or.inr (Or.inl ⟨hxU, hxA⟩)
      have hAB_I : A ∩ B = I := by
        ext x; simp only [B, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hxA, ⟨_, hnxA⟩ | hxI⟩
          · exact absurd hxA hnxA
          · exact hxI
        · intro hxI; exact ⟨hIA hxI, Or.inr hxI⟩
      refine ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBc⟩⟩, by rw [hAB_I, hIc]⟩, ?_⟩
      exact Sigma.ext hAB_U (heq_of_eq (Sigma.ext rfl (heq_of_eq hAB_I)))
  · intro ⟨A, B⟩ hAB
    rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
    have h1 : (A ∩ B).card ≤ a := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq (Finset.mem_powersetCard.mp hA).2)
    have h2 : (A ∩ B).card ≤ b := (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq (Finset.mem_powersetCard.mp hB).2)
    exact Finset.mem_range.mpr (by dsimp only; omega)

/-- Helper: `orderEmbOfFin` agrees with any `StrictMono` enumeration of `S`. -/
lemma orderEmbOfFin_eq_of_strictMono {n r : ℕ} {S : Finset (Fin n)} (hS : S.card = r)
    (f : Fin r → Fin n) (hf : StrictMono f) (hmem : ∀ k, f k ∈ S) :
    ∀ k : Fin r, S.orderEmbOfFin hS k = f k := by
  let g : Fin r → S := fun k => ⟨f k, hmem k⟩
  have hg_mono : StrictMono g := fun a b hab => hf hab
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_mono.injective, by rw [Fintype.card_fin, Fintype.card_coe, hS]⟩
  let iso1 : Fin r ≃o S := S.orderIsoOfFin hS
  let iso2 : Fin r ≃o S := ⟨Equiv.ofBijective g hg_bij, fun {a b} => hg_mono.le_iff_le⟩
  have heq : iso1 = iso2 := Subsingleton.elim _ _
  intro k
  exact congrArg Subtype.val (congrFun (OrderIso.ext_iff.mp heq) k)

/-- Gap vector of a sorted `r`-subset `S : AltIdx n r`. -/
def gapVec {n r : ℕ} (S : AltIdx n r) : Fin (r + 1) → ℕ :=
  let e := S.1.orderEmbOfFin S.2
  fun i =>
    if hr0 : r = 0 then n
    else if hi0 : i.val = 0 then (e ⟨0, by omega⟩).val
    else if hir : i.val = r then n - 1 - (e ⟨r - 1, by omega⟩).val
    else (e ⟨i.val, by omega⟩).val - (e ⟨i.val - 1, by omega⟩).val - 1

/-- Prefix sum of gaps: `∑_{j ≤ k} gapVec S j + k = (orderEmbOfFin S k).val`. -/
lemma sum_gapVec_prefix {n r : ℕ} (S : AltIdx n r) (k : Fin r) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => i.val ≤ k.val), gapVec S i) + k.val =
      (S.1.orderEmbOfFin S.2 k).val := by
  have hr0 : r ≠ 0 := by have := k.isLt; omega
  let e := S.1.orderEmbOfFin S.2
  suffices h : ∀ m : ℕ, (hm : m < r) →
      (∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => i.val ≤ m), gapVec S i) + m = (e ⟨m, hm⟩).val from
    h k.val k.isLt
  intro m
  induction m with
  | zero =>
      intro hm0
      have hf : Finset.univ.filter (fun i : Fin (r + 1) => i.val ≤ 0) = {⟨0, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hf, Finset.sum_singleton, add_zero]
      unfold gapVec; rw [dite_eq_right hr0, dite_eq_left rfl]
  | succ m ih =>
      intro hm1
      have hsplit : Finset.univ.filter (fun i : Fin (r + 1) => i.val ≤ m + 1) =
          insert ⟨m + 1, by omega⟩ (Finset.univ.filter (fun i : Fin (r + 1) => i.val ≤ m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hnot : (⟨m + 1, by omega⟩ : Fin (r + 1)) ∉ Finset.univ.filter (fun i : Fin (r + 1) => i.val ≤ m) := by
        simp
      rw [hsplit, Finset.sum_insert hnot]
      have hstep : gapVec S ⟨m + 1, by omega⟩ = (e ⟨m + 1, hm1⟩).val - (e ⟨m, by omega⟩).val - 1 := by
        unfold gapVec; rw [dite_eq_right hr0, dite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega)]; rfl
      have hlt : (e ⟨m, by omega⟩).val < (e ⟨m + 1, hm1⟩).val :=
        e.strictMono (show (⟨m, by omega⟩ : Fin r) < ⟨m + 1, hm1⟩ by simp [Fin.lt_def])
      have hprev := ih (by omega)
      rw [hstep]; omega

lemma sum_gapVec {n r : ℕ} (hr : r ≤ n) (S : AltIdx n r) :
    ∑ i : Fin (r + 1), gapVec S i = n - r := by
  by_cases hr0 : r = 0
  · subst hr0; simp [gapVec]
  · rw [Fin.sum_univ_castSucc]
    have hfilt : (∑ i : Fin r, gapVec S i.castSucc) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => i.val ≤ r - 1), gapVec S i := by
      refine Finset.sum_bij (fun i _ => i.castSucc) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
      · intro _ _ _ _ h; exact Fin.castSucc_injective r h
      · intro j hj
        have hjl := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hfilt]
    have hp := sum_gapVec_prefix S ⟨r - 1, by omega⟩
    have hlast : gapVec S (Fin.last r) = n - 1 - (S.1.orderEmbOfFin S.2 ⟨r - 1, by omega⟩).val := by
      unfold gapVec; rw [dite_eq_right hr0, dite_eq_right (by simp [hr0]), dite_eq_left (by simp)]
    have hlt := (S.1.orderEmbOfFin S.2 ⟨r - 1, by omega⟩).isLt
    dsimp only at hp
    rw [hlast]; omega

/-- Explicit bijection `AltIdx n r ≃ WeakComp (r + 1) (n - r)` for `r ≤ n`. -/
def altIdxEquivWeakComp {n r : ℕ} (hr : r ≤ n) : AltIdx n r ≃ WeakComp (r + 1) (n - r) where
  toFun S := ⟨gapVec S, sum_gapVec hr S⟩
  invFun g :=
    let pos : Fin r → Fin n := fun k =>
      ⟨k.val + ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => i.val ≤ k.val), g.1 i, by
        have hle : (∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => i.val ≤ k.val), g.1 i) ≤ n - r := by
          have := Finset.sum_le_sum_of_subset (f := g.1)
            (Finset.filter_subset (fun i : Fin (r + 1) => i.val ≤ k.val) (Finset.univ : Finset (Fin (r + 1))))
          rw [g.2] at this; exact this
        have hk := k.isLt; omega⟩
    have hmono : StrictMono pos := by
      intro a b hab
      simp only [Fin.lt_def, pos]
      have hsub : Finset.univ.filter (fun i : Fin (r + 1) => i.val ≤ a.val) ⊆
          Finset.univ.filter (fun i : Fin (r + 1) => i.val ≤ b.val) := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hi).2 (le_of_lt hab)⟩
      have hle := Finset.sum_le_sum_of_subset (f := g.1) hsub
      have : a.val < b.val := hab
      omega
    ⟨Finset.univ.image pos, by rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]⟩
  left_inv S := by
    apply Subtype.ext
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hpos : ∀ k : Fin r,
        (⟨k.val + ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => i.val ≤ k.val), gapVec S i, by
          have hle : (∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => i.val ≤ k.val), gapVec S i) ≤ n - r := by
            have := Finset.sum_le_sum_of_subset (f := gapVec S)
              (Finset.filter_subset (fun i : Fin (r + 1) => i.val ≤ k.val) (Finset.univ : Finset (Fin (r + 1))))
            rw [sum_gapVec hr S] at this; exact this
          have := k.isLt; omega⟩ : Fin n) = S.1.orderEmbOfFin S.2 k := by
      intro k
      apply Fin.ext
      have hp := sum_gapVec_prefix S k
      dsimp only; omega
    constructor
    · rintro ⟨k, rfl⟩
      rw [hpos k]
      exact Finset.orderEmbOfFin_mem S.1 S.2 k
    · intro hx
      let e := S.1.orderIsoOfFin S.2
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      rw [hpos]
      change (e (e.symm ⟨x, hx⟩)).1 = x
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  right_inv g := by
    apply Subtype.ext
    funext i
    let pos : Fin r → Fin n := fun k =>
      ⟨k.val + ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ k.val), g.1 j, by
        have hle : (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ k.val), g.1 j) ≤ n - r := by
          have := Finset.sum_le_sum_of_subset (f := g.1)
            (Finset.filter_subset (fun j : Fin (r + 1) => j.val ≤ k.val) (Finset.univ : Finset (Fin (r + 1))))
          rw [g.2] at this; exact this
        have := k.isLt; omega⟩
    have hmono : StrictMono pos := by
      intro a b hab
      simp only [Fin.lt_def, pos]
      have hsub : Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ a.val) ⊆
          Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ b.val) := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hj).2 (le_of_lt hab)⟩
      have hle := Finset.sum_le_sum_of_subset (f := g.1) hsub
      have : a.val < b.val := hab; omega
    let S : AltIdx n r := ⟨Finset.univ.image pos, by
      rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]⟩
    have he_eq : ∀ k : Fin r, S.1.orderEmbOfFin S.2 k = pos k :=
      orderEmbOfFin_eq_of_strictMono S.2 pos hmono (fun k => Finset.mem_image_of_mem pos (Finset.mem_univ k))
    change gapVec S i = g.1 i
    unfold gapVec
    by_cases hr0 : r = 0
    · rw [dite_eq_left hr0]
      subst hr0
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      simpa [Fin.sum_univ_one] using g.2.symm
    · rw [dite_eq_right hr0]
      by_cases hi0 : i.val = 0
      · rw [dite_eq_left hi0, he_eq]
        dsimp only [pos]
        have hf : Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ 0) = {i} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hf, Finset.sum_singleton, zero_add]
      · rw [dite_eq_right hi0]
        by_cases hir : i.val = r
        · rw [dite_eq_left hir, he_eq]
          dsimp only [pos]
          have hcomp : (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ r - 1), g.1 j) + g.1 i = n - r := by
            have h1 : (Finset.univ : Finset (Fin (r + 1))) =
                insert i (Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ r - 1)) := by
              ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff, true_iff]
              have hj := j.isLt; omega
            have hnot : i ∉ Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ r - 1) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            set gf : Fin (r + 1) → ℕ := g.1
            have htot : ∑ j : Fin (r + 1), gf j = n - r := g.2
            rw [h1, Finset.sum_insert hnot] at htot
            omega
          omega
        · rw [dite_eq_right hir, he_eq, he_eq]
          dsimp only [pos]
          have hsplit : Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ i.val) =
              insert i (Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ i.val - 1)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          have hnot : i ∉ Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ i.val - 1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hsplit, Finset.sum_insert hnot]
          have hi_lt := i.isLt
          have hge : 1 ≤ i.val := by omega
          omega

/-- Reversing `S` reverses its gap vector: `gapVec (mapAltIdx (revPerm n) S) i = gapVec S i.rev`. -/
lemma gapVec_mapAltIdx_revPerm {n r : ℕ} (S : AltIdx n r) (i : Fin (r + 1)) :
    gapVec (mapAltIdx (revPerm n) S) i = gapVec S i.rev := by
  by_cases hr0 : r = 0
  · subst hr0; simp [gapVec]
  · -- Compare `orderEmbOfFin` of `mapAltIdx (revPerm n) S` with `k ↦ revPerm n (e k.rev)`:
    let e := S.1.orderEmbOfFin S.2
    let f : Fin r → Fin n := fun k => revPerm n (e k.rev)
    have hf_mono : StrictMono f := by
      intro a b hab
      dsimp only [f]
      rw [revPerm_lt_iff]
      exact e.strictMono (by simp [Fin.lt_def, Fin.rev]; omega)
    have he_rev : ∀ k : Fin r, (mapAltIdx (revPerm n) S).1.orderEmbOfFin (mapAltIdx (revPerm n) S).2 k = f k :=
      orderEmbOfFin_eq_of_strictMono (mapAltIdx (revPerm n) S).2 f hf_mono
        (fun k => Finset.mem_map.mpr ⟨e k.rev, Finset.orderEmbOfFin_mem S.1 S.2 k.rev, rfl⟩)
    unfold gapVec
    rw [dite_eq_right hr0, dite_eq_right hr0]
    have hlt_all : ∀ a : Fin r, (e a).val < n := fun a => (e a).isLt
    by_cases hi0 : i.val = 0
    · rw [dite_eq_left hi0, dite_eq_right (by simp [Fin.rev]; omega), dite_eq_left (by simp [Fin.rev]; omega), he_rev]
      dsimp only [f, revPerm_val]
      have hidx : (⟨0, by omega⟩ : Fin r).rev = ⟨r - 1, by omega⟩ := by apply Fin.ext; simp [Fin.rev]
      rw [hidx]
    · rw [dite_eq_right hi0]
      by_cases hir : i.val = r
      · rw [dite_eq_left hir, dite_eq_left (by simp [Fin.rev]; omega), he_rev]
        dsimp only [f, revPerm_val]
        have hidx : (⟨r - 1, by omega⟩ : Fin r).rev = ⟨0, by omega⟩ := by apply Fin.ext; simp [Fin.rev]; omega
        rw [hidx]
        have h0 := hlt_all ⟨0, by omega⟩
        change n - 1 - (n - 1 - (e ⟨0, by omega⟩).val) = (e ⟨0, by omega⟩).val
        omega
      · rw [dite_eq_right hir, dite_eq_right (by simp [Fin.rev]; omega), dite_eq_right (by simp [Fin.rev]; omega), he_rev, he_rev]
        dsimp only [f, revPerm_val]
        have hrev_val : i.rev.val = r - i.val := by simp [Fin.rev]
        have h1 : (⟨i.val, by omega⟩ : Fin r).rev = ⟨i.rev.val - 1, by omega⟩ := by
          apply Fin.ext; simp [Fin.rev]; omega
        have h2 : (⟨i.val - 1, by omega⟩ : Fin r).rev = ⟨i.rev.val, by omega⟩ := by
          apply Fin.ext; simp [Fin.rev]; omega
        rw [h1, h2]
        have hlt1 := hlt_all ⟨i.rev.val, by omega⟩
        have hlt2 : (e ⟨i.rev.val - 1, by omega⟩).val < (e ⟨i.rev.val, by omega⟩).val :=
          e.strictMono (by simp only [Fin.lt_def]; omega)
        change n - 1 - (e ⟨i.rev.val - 1, by omega⟩).val - (n - 1 - (e ⟨i.rev.val, by omega⟩).val) - 1 =
          (e ⟨i.rev.val, by omega⟩).val - (e ⟨i.rev.val - 1, by omega⟩).val - 1
        omega

/-- Gap monomial vector `∏_i C(g_i, a_i)` on `Λ^r ℝ^n`. -/
def gapMonom {n r : ℕ} (a : Fin (r + 1) → ℕ) : AltVec n r :=
  fun S => ∏ i : Fin (r + 1), ((gapVec S i).choose (a i) : ℝ)

/-- Exact sum of a gap monomial over all `r`-subsets of `Fin n`: `C(n, r + ∑ a_i)`. -/
theorem sum_gapMonom {n r : ℕ} (hr : r ≤ n) (a : Fin (r + 1) → ℕ) :
    ∑ S : AltIdx n r, gapMonom a S = ((n.choose (r + ∑ i : Fin (r + 1), a i) : ℕ) : ℝ) := by
  have hnat : (∑ S : AltIdx n r, ∏ i : Fin (r + 1), (gapVec S i).choose (a i)) =
      n.choose (r + ∑ i : Fin (r + 1), a i) := by
    rw [Fintype.sum_equiv (altIdxEquivWeakComp hr) (fun S => ∏ i : Fin (r + 1), (gapVec S i).choose (a i))
        (fun g : WeakComp (r + 1) (n - r) => ∏ i : Fin (r + 1), (g.1 i).choose (a i)) (fun _ => rfl)]
    rw [sum_weakComp_prod_choose (r + 1) (by omega) (n - r) a]
    rw [show n - r + (r + 1) - 1 = n by omega, show r + 1 - 1 = r by omega]
  have hR := congrArg (Nat.cast (R := ℝ)) hnat
  simpa [gapMonom, Nat.cast_sum, Nat.cast_prod] using hR

/-- Merged exponent vector for contracting gap `k` and `k + 1` in `ι_u`. -/
def mergeExp {r : ℕ} (k : Fin (r + 1)) (a : Fin (r + 2) → ℕ) : Fin (r + 1) → ℕ :=
  fun j =>
    if j.val < k.val then a ⟨j.val, by omega⟩
    else if j = k then a ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩ + 1
    else a ⟨j.val + 1, by omega⟩

/-- Exact contraction formula for any gap monomial:
`(ι_u (gapMonom a)) T = ∑_{k : Fin (r+1)} (-1)^k * gapMonom (mergeExp k a) T`. -/
theorem iotaU_gapMonom {n r : ℕ} (hr : r + 1 ≤ n) (a : Fin (r + 2) → ℕ) (T : AltIdx n r) :
    iotaU n r (gapMonom a) T = ∑ k : Fin (r + 1), (-1 : ℝ) ^ k.val * gapMonom (mergeExp k a) T := by
  let g : Fin (r + 1) → ℕ := gapVec T
  have hg_sum : ∑ j : Fin (r + 1), g j = n - r := sum_gapVec (by omega) T
  let eT := T.1.orderEmbOfFin T.2
  have hpref : ∀ m : Fin r, (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ m.val), g j) + m.val = (eT m).val :=
    fun m => sum_gapVec_prefix T m
  -- Define the insertion position `insPos k t : Fin n` for `k : Fin (r+1)` and `t : Fin (g k)`:
  let insPos : (Σ k : Fin (r + 1), Fin (g k)) → Fin n := fun ⟨k, t⟩ =>
    ⟨k.val + (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val < k.val), g j) + t.val, by
      have hsub : insert k (Finset.univ.filter (fun j : Fin (r + 1) => j.val < k.val)) ⊆ Finset.univ := Finset.subset_univ _
      have hnot : k ∉ Finset.univ.filter (fun j : Fin (r + 1) => j.val < k.val) := by simp
      have hle := Finset.sum_le_sum_of_subset (f := g) hsub
      rw [Finset.sum_insert hnot, hg_sum] at hle
      have hk := k.isLt; have ht := t.isLt; omega⟩
  -- Compare `insPos ⟨k, t⟩` against every element `eT m` of `T.1`:
  have hins_gt : ∀ (k : Fin (r + 1)) (t : Fin (g k)) (m : Fin r), m.val < k.val → eT m < insPos ⟨k, t⟩ := by
    intro k t m hmk
    simp only [Fin.lt_def, insPos]
    have hsub : Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ m.val) ⊆
        Finset.univ.filter (fun j : Fin (r + 1) => j.val < k.val) := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (Finset.mem_filter.mp hj).2 hmk⟩
    have hle := Finset.sum_le_sum_of_subset (f := g) hsub
    have hp := hpref m
    omega
  have hins_lt : ∀ (k : Fin (r + 1)) (t : Fin (g k)) (m : Fin r), k.val ≤ m.val → insPos ⟨k, t⟩ < eT m := by
    intro k t m hkm
    simp only [Fin.lt_def, insPos]
    have hsub : insert k (Finset.univ.filter (fun j : Fin (r + 1) => j.val < k.val)) ⊆
        Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ m.val) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hj').2 hkm)⟩
    have hnot : k ∉ Finset.univ.filter (fun j : Fin (r + 1) => j.val < k.val) := by simp
    have hle := Finset.sum_le_sum_of_subset (f := g) hsub
    rw [Finset.sum_insert hnot] at hle
    have hp := hpref m
    have ht := t.isLt
    omega
  have hins_notMem : ∀ p : Σ k : Fin (r + 1), Fin (g k), insPos p ∉ T.1 := by
    rintro ⟨k, t⟩ hmem
    let iso := T.1.orderIsoOfFin T.2
    let m := iso.symm ⟨insPos ⟨k, t⟩, hmem⟩
    have heq : eT m = insPos ⟨k, t⟩ := congrArg Subtype.val (iso.apply_symm_apply ⟨insPos ⟨k, t⟩, hmem⟩)
    by_cases hmk : m.val < k.val
    · exact lt_irrefl _ (heq ▸ hins_gt k t m hmk)
    · exact lt_irrefl _ (heq ▸ hins_lt k t m (by omega))
  have hins_card : ∀ (k : Fin (r + 1)) (t : Fin (g k)),
      (T.1.filter (· < insPos ⟨k, t⟩)).card = k.val := by
    intro k t
    have hbij : (T.1.filter (· < insPos ⟨k, t⟩)).card = ((Finset.univ : Finset (Fin r)).filter (fun m => m.val < k.val)).card := by
      symm
      refine Finset.card_bij (fun m _ => eT m) ?_ ?_ ?_
      · intro m hm
        exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem T.1 T.2 m, hins_gt k t m (Finset.mem_filter.mp hm).2⟩
      · intro _ _ _ _ h; exact eT.injective h
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxT, hxlt⟩
        let iso := T.1.orderIsoOfFin T.2
        let m := iso.symm ⟨x, hxT⟩
        have hxm : eT m = x := congrArg Subtype.val (iso.apply_symm_apply ⟨x, hxT⟩)
        have hmk : m.val < k.val := by
          by_contra hnot
          have := hins_lt k t m (by omega)
          rw [hxm] at this; exact lt_asymm hxlt this
        exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, hxm⟩
    rw [hbij]
    have hfin : ((Finset.univ : Finset (Fin r)).filter (fun m => m.val < k.val)).card = (Finset.range k.val).card := by
      refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
      · intro m hm; exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
      · intro _ _ _ _ h; exact Fin.ext h
      · intro j hj
        have hjk : j < k.val := Finset.mem_range.mp hj
        have hkr : k.val ≤ r := Nat.lt_succ_iff.mp k.isLt
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
    rw [hfin, Finset.card_range]
  -- Bijection `(Σ k, Fin (g k)) ≃ { i : Fin n // i ∉ T.1 }` via `Equiv.ofBijective`:
  let toNotMem : (Σ k : Fin (r + 1), Fin (g k)) → { i : Fin n // i ∉ T.1 } :=
    fun p => ⟨insPos p, hins_notMem p⟩
  have hbij_to : Function.Bijective toNotMem := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro ⟨k₁, t₁⟩ ⟨k₂, t₂⟩ heq
      have hpos : insPos ⟨k₁, t₁⟩ = insPos ⟨k₂, t₂⟩ := congrArg Subtype.val heq
      have hk_val : k₁.val = k₂.val := by
        rw [← hins_card k₁ t₁, ← hins_card k₂ t₂, hpos]
      have hk : k₁ = k₂ := Fin.ext hk_val
      subst hk
      have ht_val : t₁.val = t₂.val := by
        have hv := congrArg Fin.val hpos
        dsimp only [insPos] at hv
        omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext ht_val))
    · rw [Fintype.card_sigma, Fintype.card_subtype_compl, Fintype.card_fin]
      have hcardT : Fintype.card { x : Fin n // x ∈ T.1 } = r := by
        rw [Fintype.card_coe, T.2]
      rw [hcardT]
      simp only [Fintype.card_fin]
      exact hg_sum
  let eIns : (Σ k : Fin (r + 1), Fin (g k)) ≃ { i : Fin n // i ∉ T.1 } :=
    Equiv.ofBijective toNotMem hbij_to
  -- Compute `gapVec ⟨insert (insPos ⟨k, t⟩) T.1, _⟩` via `altIdxEquivWeakComp hr`!
  let splitGap (k : Fin (r + 1)) (t : Fin (g k)) : WeakComp (r + 2) (n - (r + 1)) :=
    ⟨fun j =>
      if hj1 : j.val < k.val then g ⟨j.val, by omega⟩
      else if hj2 : j.val = k.val then t.val
      else if hj3 : j.val = k.val + 1 then g k - 1 - t.val
      else g ⟨j.val - 1, by omega⟩, by
      have hsum_sg : (∑ j : Fin (r + 2),
          if hj1 : j.val < k.val then g ⟨j.val, by omega⟩
          else if hj2 : j.val = k.val then t.val
          else if hj3 : j.val = k.val + 1 then g k - 1 - t.val
          else g ⟨j.val - 1, by omega⟩) + 1 = ∑ j : Fin (r + 1), g j := by
        let f : Fin (r + 2) → ℕ := fun j =>
          if hj1 : j.val < k.val then g ⟨j.val, by omega⟩
          else if hj2 : j.val = k.val then t.val
          else if hj3 : j.val = k.val + 1 then g k - 1 - t.val
          else g ⟨j.val - 1, by omega⟩
        let k0 : Fin (r + 2) := ⟨k.val, by omega⟩
        let k1 : Fin (r + 2) := ⟨k.val + 1, by omega⟩
        have hk01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp only [k0, k1] at this; omega
        have hL : ∑ j : Fin (r + 2), f j = f k0 + f k1 +
            ∑ j ∈ (Finset.univ.erase k0).erase k1, f j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k1⟩)]
          ring
        have hR : ∑ j : Fin (r + 1), g j = g k + ∑ j ∈ Finset.univ.erase k, g j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
        have hfk0 : f k0 = t.val := by dsimp only [f, k0]; rw [dite_eq_right (by omega), dite_eq_left rfl]
        have hfk1 : f k1 = g k - 1 - t.val := by
          dsimp only [f, k1]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
        have hrest : (∑ j ∈ (Finset.univ.erase k0).erase k1, f j) = ∑ j ∈ Finset.univ.erase k, g j := by
          refine Finset.sum_bij (fun j hj =>
              if hjk : j.val < k.val then (⟨j.val, by omega⟩ : Fin (r + 1)) else ⟨j.val - 1, by omega⟩) ?_ ?_ ?_ ?_
          · intro j hj
            have hj1 : j ≠ k1 := (Finset.mem_erase.mp hj).1
            have hj0 : j ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            have hne0 : j.val ≠ k.val := fun h => hj0 (Fin.ext h)
            have hne1 : j.val ≠ k.val + 1 := fun h => hj1 (Fin.ext h)
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            split_ifs with hjk <;> intro h <;> have := congrArg Fin.val h <;> dsimp only at this <;> omega
          · intro j₁ hj₁ j₂ hj₂ heq
            have h1_1 : j₁.val ≠ k.val + 1 := fun h => (Finset.mem_erase.mp hj₁).1 (Fin.ext h)
            have h1_0 : j₁.val ≠ k.val := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj₁).2).1 (Fin.ext h)
            have h2_1 : j₂.val ≠ k.val + 1 := fun h => (Finset.mem_erase.mp hj₂).1 (Fin.ext h)
            have h2_0 : j₂.val ≠ k.val := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1 (Fin.ext h)
            split_ifs at heq with h1 h2 h2 <;> have hv := congrArg Fin.val heq <;> dsimp only at hv <;> exact Fin.ext (by omega)
          · intro j hj
            have hjk : j.val ≠ k.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            by_cases hlt : j.val < k.val
            · refine ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [k1] at this; omega,
                Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega, Finset.mem_univ _⟩⟩, ?_⟩
              simp [hlt]
            · refine ⟨⟨j.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [k1] at this; omega,
                Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega, Finset.mem_univ _⟩⟩, ?_⟩
              simp [show ¬ j.val + 1 < k.val by omega]
          · intro j hj
            have hj1 : j.val ≠ k.val + 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            have hj0 : j.val ≠ k.val := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
            dsimp only [f]
            by_cases hjk : j.val < k.val
            · rw [dite_eq_left hjk, dite_eq_left hjk]
            · rw [dite_eq_right hjk, dite_eq_right hj0, dite_eq_right hj1, dite_eq_right hjk]
        have ht : t.val < g k := t.isLt
        rw [hL, hR, hfk0, hfk1, hrest]; omega
      rw [hg_sum] at hsum_sg; dsimp only at hsum_sg ⊢; omega⟩
  have hgap_ins : ∀ (k : Fin (r + 1)) (t : Fin (g k)),
      gapVec (⟨insert (insPos ⟨k, t⟩) T.1, by rw [Finset.card_insert_of_notMem (hins_notMem ⟨k, t⟩), T.2]⟩ : AltIdx n (r + 1)) =
        (splitGap k t).1 := by
    intro k t
    let S' : AltIdx n (r + 1) :=
      ⟨insert (insPos ⟨k, t⟩) T.1, by rw [Finset.card_insert_of_notMem (hins_notMem ⟨k, t⟩), T.2]⟩
    suffices hEq : (altIdxEquivWeakComp hr).symm (splitGap k t) = S' by
      have h := congrArg (altIdxEquivWeakComp hr) hEq
      rw [Equiv.apply_symm_apply] at h
      exact (congrArg Subtype.val h).symm
    apply Subtype.ext
    ext x
    change x ∈ Finset.univ.image _ ↔ x ∈ insert (insPos ⟨k, t⟩) T.1
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    -- Compute the prefix sum of `(splitGap k t).1` for every `m : Fin (r + 1)`!
    let sg := (splitGap k t).1
    have hsg_pref : ∀ m : Fin (r + 1),
        (⟨m.val + ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 2) => j.val ≤ m.val), sg j, by
          have hle : (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 2) => j.val ≤ m.val), sg j) ≤ n - (r + 1) := by
            have := Finset.sum_le_sum_of_subset (f := sg)
              (Finset.filter_subset (fun j : Fin (r + 2) => j.val ≤ m.val) Finset.univ)
            rw [(splitGap k t).2] at this; exact this
          have := m.isLt; omega⟩ : Fin n) =
        if hmk : m.val < k.val then eT ⟨m.val, by omega⟩
        else if hmeq : m.val = k.val then insPos ⟨k, t⟩
        else eT ⟨m.val - 1, by omega⟩ := by
      intro m
      apply Fin.ext
      by_cases hmk : m.val < k.val
      · rw [dite_eq_left hmk]
        have hsum_eq : (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 2) => j.val ≤ m.val), sg j) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ m.val), g j := by
          refine Finset.sum_bij (fun j hj => ⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
          · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
          · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j hj; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
          · intro j hj
            have hjl : j.val < k.val := lt_of_le_of_lt (Finset.mem_filter.mp hj).2 hmk
            dsimp only [sg, splitGap]; rw [dite_eq_left hjl]
        have hp := hpref ⟨m.val, by omega⟩
        dsimp only at hp ⊢; rw [hsum_eq]; omega
      · rw [dite_eq_right hmk]
        by_cases hmeq : m.val = k.val
        · rw [dite_eq_left hmeq]
          have hsplit : Finset.univ.filter (fun j : Fin (r + 2) => j.val ≤ m.val) =
              insert ⟨k.val, by omega⟩ (Finset.univ.filter (fun j : Fin (r + 2) => j.val < k.val)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          have hnot : (⟨k.val, by omega⟩ : Fin (r + 2)) ∉ Finset.univ.filter (fun j : Fin (r + 2) => j.val < k.val) := by simp
          dsimp only
          rw [hsplit, Finset.sum_insert hnot]
          have hvalk : sg ⟨k.val, by omega⟩ = t.val := by
            dsimp only [sg, splitGap]; rw [dite_eq_right (by omega), dite_eq_left rfl]
          have hlt_eq : (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 2) => j.val < k.val), sg j) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val < k.val), g j := by
            refine Finset.sum_bij (fun j hj => ⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
            · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j hj; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
            · intro j hj; dsimp only [sg, splitGap]; rw [dite_eq_left (Finset.mem_filter.mp hj).2]
          dsimp only [insPos]; rw [hvalk, hlt_eq, hmeq]; omega
        · rw [dite_eq_right hmeq]
          have hklt : k.val < m.val := by omega
          let k0 : Fin (r + 2) := ⟨k.val, by omega⟩
          let k1 : Fin (r + 2) := ⟨k.val + 1, by omega⟩
          have hk01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
          have hmem0 : k0 ∈ Finset.univ.filter (fun j : Fin (r + 2) => j.val ≤ m.val) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [k0]; omega⟩
          have hmem1 : k1 ∈ (Finset.univ.filter (fun j : Fin (r + 2) => j.val ≤ m.val)).erase k0 :=
            Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [k1]; omega⟩⟩
          have hL : (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 2) => j.val ≤ m.val), sg j) =
              sg k0 + sg k1 + ∑ j ∈ ((Finset.univ.filter (fun j : Fin (r + 2) => j.val ≤ m.val)).erase k0).erase k1, sg j := by
            rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmem1]; ring
          have hsg0 : sg k0 = t.val := by
            change (if hj1 : k0.val < k.val then _ else if hj2 : k0.val = k.val then t.val else _) = t.val
            rw [dite_eq_right (by dsimp [k0]; omega), dite_eq_left (by dsimp [k0])]
          have hsg1 : sg k1 = g k - 1 - t.val := by
            change (if hj1 : k1.val < k.val then _ else if hj2 : k1.val = k.val then t.val
              else if hj3 : k1.val = k.val + 1 then g k - 1 - t.val else _) = g k - 1 - t.val
            rw [dite_eq_right (by dsimp [k1]; omega), dite_eq_right (by dsimp [k1]; omega), dite_eq_left (by dsimp [k1])]
          have hmemk : k ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ m.val - 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hR : (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ m.val - 1), g j) =
              g k + ∑ j ∈ (Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ m.val - 1)).erase k, g j :=
            (Finset.add_sum_erase _ _ hmemk).symm
          have hrest : (∑ j ∈ ((Finset.univ.filter (fun j : Fin (r + 2) => j.val ≤ m.val)).erase k0).erase k1, sg j) =
              ∑ j ∈ (Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ m.val - 1)).erase k, g j := by
            refine Finset.sum_bij (fun j hj =>
                if hjk : j.val < k.val then (⟨j.val, by omega⟩ : Fin (r + 1)) else ⟨j.val - 1, by omega⟩) ?_ ?_ ?_ ?_
            · intro j hj
              have hj1 : j.val ≠ k.val + 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
              have hj0 : j.val ≠ k.val := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
              have hjm : j.val ≤ m.val := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).2
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              · split_ifs with hjk <;> intro h <;> have := congrArg Fin.val h <;> dsimp only at this <;> omega
              · split_ifs with hjk <;> dsimp only <;> omega
            · intro j₁ hj₁ j₂ hj₂ heq
              have h1_1 : j₁.val ≠ k.val + 1 := fun h => (Finset.mem_erase.mp hj₁).1 (Fin.ext h)
              have h1_0 : j₁.val ≠ k.val := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj₁).2).1 (Fin.ext h)
              have h2_1 : j₂.val ≠ k.val + 1 := fun h => (Finset.mem_erase.mp hj₂).1 (Fin.ext h)
              have h2_0 : j₂.val ≠ k.val := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1 (Fin.ext h)
              split_ifs at heq with h1 h2 h2 <;> have hv := congrArg Fin.val heq <;> dsimp only at hv <;> exact Fin.ext (by omega)
            · intro j hj
              have hjk : j.val ≠ k.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
              have hjm : j.val ≤ m.val - 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
              by_cases hlt : j.val < k.val
              · refine ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [k1] at this; omega,
                  Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩⟩, by simp [hlt]⟩
              · refine ⟨⟨j.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [k1] at this; omega,
                  Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩⟩, by simp [show ¬ j.val + 1 < k.val by omega]⟩
            · intro j hj
              have hj1 : j.val ≠ k.val + 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
              have hj0 : j.val ≠ k.val := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
              dsimp only [sg, splitGap]
              by_cases hjk : j.val < k.val
              · rw [dite_eq_left hjk, dite_eq_left hjk]
              · rw [dite_eq_right hjk, dite_eq_right hj0, dite_eq_right hj1, dite_eq_right hjk]
          have hp := hpref ⟨m.val - 1, by omega⟩
          have ht := t.isLt
          dsimp only at hp ⊢
          rw [hL, hsg0, hsg1, hrest]; omega
    constructor
    · rintro ⟨m, rfl⟩
      rw [hsg_pref m]
      split_ifs with h1 h2
      · exact Or.inr (Finset.orderEmbOfFin_mem T.1 T.2 _)
      · exact Or.inl rfl
      · exact Or.inr (Finset.orderEmbOfFin_mem T.1 T.2 _)
    · rintro (rfl | hxT)
      · refine ⟨k, ?_⟩
        rw [hsg_pref k, dite_eq_right (lt_irrefl _), dite_eq_left rfl]
      · let iso := T.1.orderIsoOfFin T.2
        let m := iso.symm ⟨x, hxT⟩
        have hxm : eT m = x := congrArg Subtype.val (iso.apply_symm_apply ⟨x, hxT⟩)
        by_cases hmk : m.val < k.val
        · refine ⟨⟨m.val, by omega⟩, ?_⟩
          rw [hsg_pref ⟨m.val, by omega⟩, dite_eq_left hmk]
          exact hxm
        · refine ⟨⟨m.val + 1, by omega⟩, ?_⟩
          rw [hsg_pref ⟨m.val + 1, by omega⟩, dite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega)]
          exact hxm
  -- Now evaluate `iotaU n r (gapMonom a) T` by reindexing over `eIns : (Σ k, Fin (g k)) ≃ { i // i ∉ T.1 }`!
  unfold iotaU
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hsub_sum :
      (∑ i : Fin n, if hi : i ∉ T.1 then
        insertSign T.1 i * gapMonom a ⟨insert i T.1, by rw [Finset.card_insert_of_notMem hi, T.2]⟩ else 0) =
      ∑ x : { i : Fin n // i ∉ T.1 },
        insertSign T.1 x.1 * gapMonom a ⟨insert x.1 T.1, by rw [Finset.card_insert_of_notMem x.2, T.2]⟩ :=
    sum_dite_eq_sum_subtype (fun i : Fin n => i ∉ T.1) _
  rw [hsub_sum]
  rw [← Fintype.sum_equiv eIns (fun p : Σ k : Fin (r + 1), Fin (g k) =>
      insertSign T.1 (insPos p) *
        gapMonom a ⟨insert (insPos p) T.1, by rw [Finset.card_insert_of_notMem (hins_notMem p), T.2]⟩)
      (fun x : { i : Fin n // i ∉ T.1 } =>
        insertSign T.1 x.1 * gapMonom a ⟨insert x.1 T.1, by rw [Finset.card_insert_of_notMem x.2, T.2]⟩)
      (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- Factor out `(-1)^k` and the product over `j ≠ k`, leaving `∑_{t < g k} C(t, a k) * C(g k - 1 - t, a (k+1))`!
  have hterm : ∀ t : Fin (g k),
      insertSign T.1 (insPos ⟨k, t⟩) *
        gapMonom a ⟨insert (insPos ⟨k, t⟩) T.1, by rw [Finset.card_insert_of_notMem (hins_notMem ⟨k, t⟩), T.2]⟩ =
      (-1 : ℝ) ^ k.val *
        (((t.val).choose (a ⟨k.val, by omega⟩) * (g k - 1 - t.val).choose (a ⟨k.val + 1, by omega⟩) : ℕ) : ℝ) *
        ∏ j ∈ Finset.univ.erase k, ((g j).choose (mergeExp k a j) : ℝ) := by
    intro t
    have hsign : insertSign T.1 (insPos ⟨k, t⟩) = (-1 : ℝ) ^ k.val := by
      unfold insertSign; rw [hins_card k t]
    rw [hsign]
    unfold gapMonom
    rw [hgap_ins k t]
    let k0 : Fin (r + 2) := ⟨k.val, by omega⟩
    let k1 : Fin (r + 2) := ⟨k.val + 1, by omega⟩
    have hk01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k0),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k1⟩)]
    have hv0 : (splitGap k t).1 k0 = t.val := by
      change (if hj1 : k0.val < k.val then _ else if hj2 : k0.val = k.val then t.val else _) = t.val
      rw [dite_eq_right (by dsimp [k0]; omega), dite_eq_left (by dsimp [k0])]
    have hv1 : (splitGap k t).1 k1 = g k - 1 - t.val := by
      change (if hj1 : k1.val < k.val then _ else if hj2 : k1.val = k.val then t.val
        else if hj3 : k1.val = k.val + 1 then g k - 1 - t.val else _) = g k - 1 - t.val
      rw [dite_eq_right (by dsimp [k1]; omega), dite_eq_right (by dsimp [k1]; omega), dite_eq_left (by dsimp [k1])]
    rw [hv0, hv1]
    have hprod_rest :
        (∏ j ∈ (Finset.univ.erase k0).erase k1, (((splitGap k t).1 j).choose (a j) : ℝ)) =
        ∏ j ∈ Finset.univ.erase k, ((g j).choose (mergeExp k a j) : ℝ) := by
      refine Finset.prod_bij (fun j hj =>
          if hjk : j.val < k.val then (⟨j.val, by omega⟩ : Fin (r + 1)) else ⟨j.val - 1, by omega⟩) ?_ ?_ ?_ ?_
      · intro j hj
        have hj1 : j.val ≠ k.val + 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hj0 : j.val ≠ k.val := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        split_ifs with hjk <;> intro h <;> have := congrArg Fin.val h <;> dsimp only at this <;> omega
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1_1 : j₁.val ≠ k.val + 1 := fun h => (Finset.mem_erase.mp hj₁).1 (Fin.ext h)
        have h1_0 : j₁.val ≠ k.val := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj₁).2).1 (Fin.ext h)
        have h2_1 : j₂.val ≠ k.val + 1 := fun h => (Finset.mem_erase.mp hj₂).1 (Fin.ext h)
        have h2_0 : j₂.val ≠ k.val := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1 (Fin.ext h)
        split_ifs at heq with h1 h2 h2 <;> have hv := congrArg Fin.val heq <;> dsimp only at hv <;> exact Fin.ext (by omega)
      · intro j hj
        have hjk : j.val ≠ k.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hlt : j.val < k.val
        · refine ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [k1] at this; omega,
            Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega, Finset.mem_univ _⟩⟩, by simp [hlt]⟩
        · refine ⟨⟨j.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [k1] at this; omega,
            Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega, Finset.mem_univ _⟩⟩,
            by simp [show ¬ j.val + 1 < k.val by omega]⟩
      · intro j hj
        have hj1 : j.val ≠ k.val + 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hj0 : j.val ≠ k.val := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
        dsimp only [splitGap, mergeExp]
        by_cases hjk : j.val < k.val
        · rw [dite_eq_left hjk, dite_eq_left hjk, ite_eq_left (by simp [hjk])]
        · rw [dite_eq_right hjk, dite_eq_right hj0, dite_eq_right hj1, dite_eq_right hjk, ite_eq_right (by dsimp only; omega),
              ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]
          have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin (r + 2)) = j := Fin.ext (by dsimp only; omega)
          rw [hidx]
    rw [hprod_rest]; push_cast; ring
  rw [Finset.sum_congr rfl fun t _ => hterm t]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hsum_t : (∑ t : Fin (g k),
      (((t.val).choose (a ⟨k.val, by omega⟩) * (g k - 1 - t.val).choose (a ⟨k.val + 1, by omega⟩) : ℕ) : ℝ)) =
      ((g k).choose (mergeExp k a k) : ℝ) := by
    have hmk : mergeExp k a k = a ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩ + 1 := by
      unfold mergeExp; rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    rw [hmk]
    cases hgk : g k with
    | zero => simp
    | succ G =>
        have hnat : (∑ t : Fin (G + 1),
            t.val.choose (a ⟨k.val, by omega⟩) * (G + 1 - 1 - t.val).choose (a ⟨k.val + 1, by omega⟩)) =
            (G + 1).choose (a ⟨k.val, by omega⟩ + a ⟨k.val + 1, by omega⟩ + 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun t =>
              t.choose (a ⟨k.val, by omega⟩) * (G + 1 - 1 - t).choose (a ⟨k.val + 1, by omega⟩))]
          simpa using sum_choose_mul_choose G (a ⟨k.val, by omega⟩) (a ⟨k.val + 1, by omega⟩)
        exact_mod_cast hnat
  rw [hsum_t]
  unfold gapMonom
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  change (-1 : ℝ) ^ k.val * ((g k).choose (mergeExp k a k) : ℝ) *
      ∏ j ∈ Finset.univ.erase k, ((g j).choose (mergeExp k a j) : ℝ) =
    (-1 : ℝ) ^ k.val * (((g k).choose (mergeExp k a k) : ℝ) *
      ∏ j ∈ Finset.univ.erase k, ((g j).choose (mergeExp k a j) : ℝ))
  ring

/-! ## Section 5: Pair-Space Gap Equivalence (`PairIdx n ≃ WeakComp 3 (n - 2)`) -/

/-- Explicit bijection `PairIdx n ≃ WeakComp 3 (n - 2)` (`(i, j) ↦ (i, j - i - 1, n - 1 - j)`). -/
def pairGapEquivWeakComp {n : ℕ} (hn : 2 ≤ n) : PairIdx n ≃ WeakComp 3 (n - 2) where
  toFun p :=
    ⟨fun k => if k.val = 0 then p.1.1.val else if k.val = 1 then p.1.2.val - p.1.1.val - 1 else n - 1 - p.1.2.val, by
      have h1 : p.1.1.val < p.1.2.val := p.2
      have h2 : p.1.2.val < n := p.1.2.isLt
      simp only [Fin.sum_univ_three]
      change p.1.1.val + (p.1.2.val - p.1.1.val - 1) + (n - 1 - p.1.2.val) = n - 2
      omega⟩
  invFun g :=
    have hg : g.1 0 + g.1 1 + g.1 2 = n - 2 := by
      simpa [Fin.sum_univ_three] using g.2
    ⟨(⟨g.1 0, by omega⟩, ⟨g.1 0 + g.1 1 + 1, by omega⟩), by simp [Fin.lt_def]⟩
  left_inv p := by
    apply Subtype.ext; apply Prod.ext
    · exact Fin.ext rfl
    · apply Fin.ext
      have h1 : p.1.1.val < p.1.2.val := p.2
      change p.1.1.val + (p.1.2.val - p.1.1.val - 1) + 1 = p.1.2.val
      omega
  right_inv g := by
    apply Subtype.ext; funext i
    have hg : g.1 0 + g.1 1 + g.1 2 = n - 2 := by
      simpa [Fin.sum_univ_three] using g.2
    fin_cases i
    · rfl
    · change g.1 0 + g.1 1 + 1 - g.1 0 - 1 = g.1 1; omega
    · change n - 1 - (g.1 0 + g.1 1 + 1) = g.1 2; omega

/-- Exact pair-gap binomial summation identity:
`∑_{0 ≤ i < j < n} C(i, a) C(j - i - 1, b) C(n - 1 - j, c) = C(n, a + b + c + 2)`. -/
theorem sum_pairIdx_choose {n : ℕ} (hn : 2 ≤ n) (a b c : ℕ) :
    (∑ p : PairIdx n,
      ((p.1.1.val).choose a * (p.1.2.val - p.1.1.val - 1).choose b * (n - 1 - p.1.2.val).choose c : ℕ)) =
      n.choose (a + b + c + 2) := by
  rw [Fintype.sum_equiv (pairGapEquivWeakComp hn)
      (fun p : PairIdx n => (p.1.1.val).choose a * (p.1.2.val - p.1.1.val - 1).choose b * (n - 1 - p.1.2.val).choose c)
      (fun g : WeakComp 3 (n - 2) => (g.1 0).choose a * (g.1 1).choose b * (g.1 2).choose c) (fun _ => rfl)]
  have h := sum_weakComp_prod_choose 3 (by omega) (n - 2) (fun k => if k.val = 0 then a else if k.val = 1 then b else c)
  simp only [Fin.prod_univ_three, Fin.sum_univ_three] at h
  change (∑ g : WeakComp 3 (n - 2), (g.1 0).choose a * (g.1 1).choose b * (g.1 2).choose c) =
      (n - 2 + 3 - 1).choose (3 - 1 + (a + b + c)) at h
  rw [show n - 2 + 3 - 1 = n by omega, show 3 - 1 + (a + b + c) = a + b + c + 2 by omega] at h
  exact h

/-- Explicit bijection `PairIdx n ≃ AltIdx n 2` (`(i, j) ↦ {i, j}`). -/
def pairIdxEquivAltIdx2 (n : ℕ) : PairIdx n ≃ AltIdx n 2 where
  toFun p := ⟨{p.1.1, p.1.2}, Finset.card_pair (ne_of_lt p.2)⟩
  invFun S :=
    let e := S.1.orderEmbOfFin S.2
    ⟨(e 0, e 1), e.strictMono (by decide)⟩
  left_inv p := by
    apply Subtype.ext
    let S : AltIdx n 2 := ⟨{p.1.1, p.1.2}, Finset.card_pair (ne_of_lt p.2)⟩
    let f : Fin 2 → Fin n := fun k => if k = 0 then p.1.1 else p.1.2
    have hf : StrictMono f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f, p.2]
    have hmem : ∀ k : Fin 2, f k ∈ S.1 := fun k => by fin_cases k <;> simp [S, f]
    have he := orderEmbOfFin_eq_of_strictMono S.2 f hf hmem
    change (S.1.orderEmbOfFin S.2 0, S.1.orderEmbOfFin S.2 1) = p.1
    rw [he 0, he 1]; simp [f]
  right_inv S := by
    apply Subtype.ext
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hr := Finset.range_orderEmbOfFin S.1 S.2
    constructor
    · rintro (rfl | rfl) <;> exact Finset.orderEmbOfFin_mem S.1 S.2 _
    · intro hx
      have hmem : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by rw [hr]; exact hx
      rcases hmem with ⟨k, rfl⟩
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl

end RSWShuffling


