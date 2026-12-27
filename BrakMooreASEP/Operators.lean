module

public import BrakMooreASEP.RationalIdentities
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Tactic.LinearCombination

/-!
# Rational Tridiagonal Operators `sd` and `se` and the LDU Pairing

This file defines the square-root-free tridiagonal operators `sd`, `se` on
`ℕ →₀ K`, proves:
1. The bulk `q`-commutation relation `sd * se - q • (se * sd) = (1 - q) • 1`
   (Proposition 3.2).
2. The right and left boundary vector equations (Proposition 3.3).
3. The row/column factorization and LDU bilinear pairing
   `(sd^i * se^j (e_0)) 0 = ∑_{k=0}^{min i j} L_{i,k} D_k U_{k,j}` (Lemma 2.1).
-/

@[expose] public section

namespace BrakMooreASEP

variable {K : Type*} [Field K]

/-- Column `k` of the tridiagonal operator `sd` acting on `ℕ →₀ K`. -/
noncomputable def sdCol (q a b c d : K) : ℕ → (ℕ →₀ K)
  | 0 =>
      Finsupp.single 0 (d' q a b c d 0)
        + Finsupp.single 1 (-b * d * q ^ (0 : ℕ) * g q a b c d 0)
  | k + 1 =>
      Finsupp.single k 1
        + Finsupp.single (k + 1) (d' q a b c d (k + 1))
        + Finsupp.single (k + 2) (-b * d * q ^ (k + 1) * g q a b c d (k + 1))

/-- Column `k` of the tridiagonal operator `se` acting on `ℕ →₀ K`. -/
noncomputable def seCol (q a b c d : K) : ℕ → (ℕ →₀ K)
  | 0 =>
      Finsupp.single 0 (e' q a b c d 0)
        + Finsupp.single 1 (g q a b c d 0)
  | k + 1 =>
      Finsupp.single k (-a * c * q ^ k)
        + Finsupp.single (k + 1) (e' q a b c d (k + 1))
        + Finsupp.single (k + 2) (g q a b c d (k + 1))

/-- Square-root-free tridiagonal operator `sd ∈ End_K (ℕ →₀ K)`. -/
noncomputable def sd (q a b c d : K) : Module.End K (ℕ →₀ K) :=
  Finsupp.lsum K (fun k => LinearMap.toSpanSingleton K (ℕ →₀ K) (sdCol q a b c d k))

/-- Square-root-free tridiagonal operator `se ∈ End_K (ℕ →₀ K)`. -/
noncomputable def se (q a b c d : K) : Module.End K (ℕ →₀ K) :=
  Finsupp.lsum K (fun k => LinearMap.toSpanSingleton K (ℕ →₀ K) (seCol q a b c d k))

/-- Evaluation of a vector at coordinate `0`, corresponding to `e_0^T`. -/
noncomputable def eval0 (K : Type*) [Field K] : (ℕ →₀ K) →ₗ[K] K :=
  Finsupp.lapply 0

/-- Algebra homomorphism `K⟨d, e⟩ →ₐ[K] End_K(ℕ →₀ K)` sending `d ↦ sd`, `e ↦ se`. -/
noncomputable def evalOp (q a b c d : K) : Alg K →ₐ[K] Module.End K (ℕ →₀ K) :=
  FreeAlgebra.lift K (fun gen => match gen with
    | Gen.d => sd q a b c d
    | Gen.e => se q a b c d)

@[simp]
lemma evalOp_genD (q a b c d : K) : evalOp q a b c d (genD K) = sd q a b c d := by
  simp [evalOp, genD]

@[simp]
lemma evalOp_genE (q a b c d : K) : evalOp q a b c d (genE K) = se q a b c d := by
  simp [evalOp, genE]

lemma sd_single (q a b c d : K) (k : ℕ) (c₀ : K) :
    sd q a b c d (Finsupp.single k c₀) = c₀ • sdCol q a b c d k := by
  simp [sd]

lemma se_single (q a b c d : K) (k : ℕ) (c₀ : K) :
    se q a b c d (Finsupp.single k c₀) = c₀ • seCol q a b c d k := by
  simp [se]

lemma sd_single_one (q a b c d : K) (k : ℕ) :
    sd q a b c d (Finsupp.single k 1) = sdCol q a b c d k := by
  simp [sd_single]

lemma se_single_one (q a b c d : K) (k : ℕ) :
    se q a b c d (Finsupp.single k 1) = seCol q a b c d k := by
  simp [se_single]

/-- Extensionality for linear maps out of `ℕ →₀ K`: it suffices to check basis vectors
`Finsupp.single k 1`. -/
lemma lhom_ext_basis {M : Type*} [AddCommMonoid M] [Module K M]
    {f g : (ℕ →₀ K) →ₗ[K] M} (h : ∀ k : ℕ, f (Finsupp.single k 1) = g (Finsupp.single k 1)) :
    f = g := by
  refine Finsupp.lhom_ext' fun k => LinearMap.ext_ring ?_
  simpa using h k

section CommutatorAndBoundaries

private lemma sd_se_comm_col0 {q a b c d : K} (hnd : NonDeg q a b c d) :
    (sd q a b c d * se q a b c d - q • (se q a b c d * sd q a b c d)) (Finsupp.single 0 1) =
      ((1 - q) • (1 : Module.End K (ℕ →₀ K))) (Finsupp.single 0 1) := by
  have h0 := diag_zero_k0 hnd
  have h1 := diag_minus_one_id hnd 0
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self,
    sd_single, se_single, sdCol, seCol, map_add, smul_add, Finsupp.smul_single, smul_eq_mul]
  ext r
  simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
    Finsupp.single_apply]
  rcases r with _ | _ | _ | r
  · simp
    unfold P at h0
    linear_combination h0
  · simp
    have : g q a b c d 0 *
        ((d' q a b c d 1 + b * d * q ^ 1 * e' q a b c d 1) -
          (q * d' q a b c d 0 + b * d * q ^ 0 * e' q a b c d 0)) = 0 := by
      rw [h1, mul_zero]
    linear_combination this
  · simp
    ring
  · simp

private lemma sd_se_comm_col1 {q a b c d : K} (hnd : NonDeg q a b c d) :
    (sd q a b c d * se q a b c d - q • (se q a b c d * sd q a b c d)) (Finsupp.single 1 1) =
      ((1 - q) • (1 : Module.End K (ℕ →₀ K))) (Finsupp.single 1 1) := by
  have hp1 := diag_plus_one_id hnd 0
  have h0 := diag_zero_succ hnd 0
  have hm1 := diag_minus_one_id hnd 1
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self,
    sd_single, se_single, sdCol, seCol, map_add, smul_add, Finsupp.smul_single, smul_eq_mul]
  ext r
  simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
    Finsupp.single_apply]
  rcases r with _ | _ | _ | _ | r
  · simp
    linear_combination hp1
  · simp
    unfold P at h0
    linear_combination h0
  · simp
    have : g q a b c d 1 *
        ((d' q a b c d 2 + b * d * q ^ 2 * e' q a b c d 2) -
          (q * d' q a b c d 1 + b * d * q ^ 1 * e' q a b c d 1)) = 0 := by
      rw [hm1, mul_zero]
    linear_combination this
  · simp
    ring
  · simp

private lemma sd_se_comm_col_add_two {q a b c d : K} (hnd : NonDeg q a b c d) (k : ℕ) :
    (sd q a b c d * se q a b c d - q • (se q a b c d * sd q a b c d))
      (Finsupp.single (k + 2) 1) =
      ((1 - q) • (1 : Module.End K (ℕ →₀ K))) (Finsupp.single (k + 2) 1) := by
  have hp1 := diag_plus_one_id hnd (k + 1)
  have h0 := diag_zero_succ hnd (k + 1)
  have hm1 := diag_minus_one_id hnd (k + 2)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self,
    sd_single, se_single, sdCol, seCol, map_add, smul_add, Finsupp.smul_single, smul_eq_mul]
  ext r
  simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
    Finsupp.single_apply]
  by_cases hr0 : r = k
  · subst r
    simp only [↓reduceIte, show ¬ k + 1 = k by omega, show ¬ k + 2 = k by omega,
      show ¬ k + 3 = k by omega, show ¬ k + 4 = k by omega]
    ring
  · by_cases hr1 : r = k + 1
    · subst r
      simp only [↓reduceIte, show ¬ k = k + 1 by omega, show ¬ k + 2 = k + 1 by omega,
        show ¬ k + 3 = k + 1 by omega, show ¬ k + 4 = k + 1 by omega]
      linear_combination hp1
    · by_cases hr2 : r = k + 2
      · subst r
        simp only [↓reduceIte, show ¬ k = k + 2 by omega, show ¬ k + 1 = k + 2 by omega,
          show ¬ k + 3 = k + 2 by omega, show ¬ k + 4 = k + 2 by omega]
        unfold P at h0
        have he1 : 2 * (k + 1) + 3 = (k + 2) + (k + 2) + 1 := by omega
        have he2 : 2 * (k + 1) = (k + 1) + (k + 1) := by omega
        rw [he1, he2] at h0
        simp only [pow_add, pow_one] at h0 ⊢
        linear_combination h0
      · by_cases hr3 : r = k + 3
        · subst r
          simp only [↓reduceIte, show ¬ k = k + 3 by omega, show ¬ k + 1 = k + 3 by omega,
            show ¬ k + 2 = k + 3 by omega, show ¬ k + 4 = k + 3 by omega]
          have : g q a b c d (k + 2) *
              ((d' q a b c d (k + 3) + b * d * q ^ (k + 3) * e' q a b c d (k + 3)) -
                (q * d' q a b c d (k + 2) + b * d * q ^ (k + 2) * e' q a b c d (k + 2))) = 0 := by
            rw [hm1, mul_zero]
          linear_combination this
        · by_cases hr4 : r = k + 4
          · subst r
            simp only [↓reduceIte, show ¬ k = k + 4 by omega, show ¬ k + 1 = k + 4 by omega,
              show ¬ k + 2 = k + 4 by omega, show ¬ k + 3 = k + 4 by omega]
            ring
          · simp only [show ¬ k = r from fun h => hr0 h.symm,
              show ¬ k + 1 = r from fun h => hr1 h.symm,
              show ¬ k + 2 = r from fun h => hr2 h.symm,
              show ¬ k + 3 = r from fun h => hr3 h.symm,
              show ¬ k + 4 = r from fun h => hr4 h.symm, ↓reduceIte]
            ring

/-- Proposition 3.2: Bulk `q`-commutation relation `sd * se - q • (se * sd) = (1 - q) • 1`. -/
theorem sd_se_comm {q a b c d : K} (hnd : NonDeg q a b c d) :
    sd q a b c d * se q a b c d - q • (se q a b c d * sd q a b c d) =
      (1 - q) • (1 : Module.End K (ℕ →₀ K)) := by
  refine lhom_ext_basis fun m => ?_
  rcases m with _ | _ | k
  · exact sd_se_comm_col0 hnd
  · exact sd_se_comm_col1 hnd
  · exact sd_se_comm_col_add_two hnd k

/-- Proposition 3.3 (right boundary): `(sd + bd • se - (b + d) • 1) e_0 = 0`. -/
theorem right_bdry_op {q a b c d : K} (hnd : NonDeg q a b c d) :
    (sd q a b c d + (b * d) • se q a b c d - (b + d) • (1 : Module.End K (ℕ →₀ K)))
      (Finsupp.single 0 1) = 0 := by
  have h0 := right_bdry_k0 hnd
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    sd_single_one, se_single_one, sdCol, seCol]
  ext r
  simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply]
  rcases r with _ | _ | r
  · simp
    linear_combination h0
  · simp
  · simp

/-- Proposition 3.3 (left boundary): `e_0^T (se + ac • sd - (a + c) • 1) = 0`. -/
theorem left_bdry_op {q a b c d : K} (hnd : NonDeg q a b c d) :
    eval0 K ∘ₗ (se q a b c d + (a * c) • sd q a b c d - (a + c) • (1 : Module.End K (ℕ →₀ K))) =
      0 := by
  refine lhom_ext_basis fun m => ?_
  have h0 := left_bdry_k0 hnd
  simp only [LinearMap.comp_apply, eval0, Finsupp.lapply_apply, LinearMap.zero_apply,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    sd_single_one, se_single_one]
  rcases m with _ | _ | k
  · simp [sdCol, seCol]
    linear_combination h0
  · simp [sdCol, seCol]
  · simp [sdCol, seCol]

end CommutatorAndBoundaries

section RowColumnPairing

/-- Lemma 2.1(a): Row `i` of `L` equals `e_0^T sd^i`, i.e., `(sd^i e_j)_0 = L_{i, j}`. -/
theorem sd_pow_eval_zero (q a b c d : K) :
    ∀ i j : ℕ, ((sd q a b c d ^ i) (Finsupp.single j 1)) 0 = LMat q a b c d i j
  | 0, 0 => by simp [LMat]
  | 0, j + 1 => by simp [LMat]
  | i + 1, 0 => by
      rw [pow_succ, mul_apply_eq_comp, sd_single_one, sdCol, map_add]
      have hs0 : Finsupp.single 0 (d' q a b c d 0) =
          d' q a b c d 0 • Finsupp.single 0 (1 : K) := by
        simp [Finsupp.smul_single]
      have hs1 : Finsupp.single 1 (-b * d * q ^ (0 : ℕ) * g q a b c d 0) =
          (-b * d * q ^ (0 : ℕ) * g q a b c d 0) • Finsupp.single 1 (1 : K) := by
        simp [Finsupp.smul_single]
      rw [hs0, hs1, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, sd_pow_eval_zero q a b c d i 0,
        sd_pow_eval_zero q a b c d i 1]
      simp only [LMat]
      ring
  | i + 1, j + 1 => by
      rw [pow_succ, mul_apply_eq_comp, sd_single_one, sdCol, map_add, map_add]
      have hs1 : Finsupp.single (j + 1) (d' q a b c d (j + 1)) =
          d' q a b c d (j + 1) • Finsupp.single (j + 1) (1 : K) := by
        simp [Finsupp.smul_single]
      have hs2 : Finsupp.single (j + 2) (-b * d * q ^ (j + 1) * g q a b c d (j + 1)) =
          (-b * d * q ^ (j + 1) * g q a b c d (j + 1)) • Finsupp.single (j + 2) (1 : K) := by
        simp [Finsupp.smul_single]
      rw [hs1, hs2, map_smul, map_smul, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, sd_pow_eval_zero q a b c d i j,
        sd_pow_eval_zero q a b c d i (j + 1), sd_pow_eval_zero q a b c d i (j + 2)]
      simp only [LMat]
      ring

private lemma se_apply_zero (q a b c d : K) (v : ℕ →₀ K) :
    (se q a b c d v) 0 = e' q a b c d 0 * v 0 + (-a * c * q ^ (0 : ℕ)) * v 1 := by
  let lhs : (ℕ →₀ K) →ₗ[K] K := (Finsupp.lapply 0).comp (se q a b c d)
  let rhs : (ℕ →₀ K) →ₗ[K] K :=
    e' q a b c d 0 • Finsupp.lapply 0 + (-a * c * q ^ (0 : ℕ)) • Finsupp.lapply 1
  suffices h : lhs = rhs by
    have hv := LinearMap.congr_fun h v
    simpa [lhs, rhs] using hv
  refine lhom_ext_basis fun m => ?_
  simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Finsupp.lapply_apply, se_single_one, smul_eq_mul]
  rcases m with _ | _ | m <;> simp [seCol]

private lemma se_apply_succ (q a b c d : K) (k : ℕ) (v : ℕ →₀ K) :
    (se q a b c d v) (k + 1) =
      g q a b c d k * v k + e' q a b c d (k + 1) * v (k + 1)
        + (-a * c * q ^ (k + 1)) * v (k + 2) := by
  let lhs : (ℕ →₀ K) →ₗ[K] K := (Finsupp.lapply (k + 1)).comp (se q a b c d)
  let rhs : (ℕ →₀ K) →ₗ[K] K :=
    g q a b c d k • Finsupp.lapply k
      + e' q a b c d (k + 1) • Finsupp.lapply (k + 1)
      + (-a * c * q ^ (k + 1)) • Finsupp.lapply (k + 2)
  suffices h : lhs = rhs by
    have hv := LinearMap.congr_fun h v
    simpa [lhs, rhs] using hv
  refine lhom_ext_basis fun m => ?_
  simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Finsupp.lapply_apply, se_single_one, smul_eq_mul]
  rcases m with _ | m
  · rcases k with _ | k <;> simp [seCol]
  · simp only [seCol, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hm0 : m + 1 = k
    · subst k; simp [show ¬ m = m + 1 + 1 by omega]
    · by_cases hm1 : m = k
      · subst k; simp
      · by_cases hm2 : m = k + 1
        · subst m; simp [hm0]
        · simp [hm0, hm1, hm2, show ¬ m + 2 = k + 1 by omega]

/-- Lemma 2.1(b): Column `j` of `D * U` equals `se^j e_0`, i.e., `(se^j e_0)_k = D_k U_{k, j}`. -/
theorem se_pow_single_zero (q a b c d : K) :
    ∀ j k : ℕ, ((se q a b c d ^ j) (Finsupp.single 0 1)) k =
      DSeq q a b c d k * UMat q a b c d k j
  | 0, 0 => by simp [DSeq_zero, UMat]
  | 0, k + 1 => by simp [UMat]
  | j + 1, 0 => by
      rw [pow_succ', mul_apply_eq_comp, se_apply_zero,
        se_pow_single_zero q a b c d j 0, se_pow_single_zero q a b c d j 1]
      simp only [DSeq_zero, DSeq_succ, UMat]
      ring
  | j + 1, k + 1 => by
      rw [pow_succ', mul_apply_eq_comp, se_apply_succ,
        se_pow_single_zero q a b c d j k, se_pow_single_zero q a b c d j (k + 1),
        se_pow_single_zero q a b c d j (k + 2)]
      simp only [DSeq_succ, UMat]
      ring

private lemma finsupp_eq_sum_range (v : ℕ →₀ K) (n : ℕ) (hv : ∀ k, n < k → v k = 0) :
    v = ∑ k ∈ Finset.range (n + 1), v k • Finsupp.single k 1 := by
  ext r
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases hr : r ≤ n
  · rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hkr
      simp [hkr]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [hv r (by omega), Finset.sum_eq_zero]
    intro k hk
    have hk' : k < n + 1 := Finset.mem_range.mp hk
    have hne : k ≠ r := by omega
    simp [hne]

/-- Lemma 2.1(c): Bilinear LDU pairing
`e_0^T sd^i se^j e_0 = ∑_{k=0}^{min i j} L_{i,k} D_k U_{k,j}`. -/
theorem ldu_bilinear_pairing (q a b c d : K) (i j : ℕ) :
    ((sd q a b c d ^ i * se q a b c d ^ j) (Finsupp.single 0 1)) 0 =
      ∑ k ∈ Finset.range (min i j + 1),
        LMat q a b c d i k * DSeq q a b c d k * UMat q a b c d k j := by
  have hsupp : ∀ k, j < k → ((se q a b c d ^ j) (Finsupp.single 0 1)) k = 0 := by
    intro k hk
    rw [se_pow_single_zero, UMat_eq_zero_of_lt q a b c d hk, mul_zero]
  have hv := finsupp_eq_sum_range ((se q a b c d ^ j) (Finsupp.single 0 1)) j hsupp
  rw [mul_apply_eq_comp, hv, map_sum]
  simp only [map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    sd_pow_eval_zero, se_pow_single_zero]
  have hsub :
      ∑ k ∈ Finset.range (min i j + 1),
        LMat q a b c d i k * DSeq q a b c d k * UMat q a b c d k j =
      ∑ k ∈ Finset.range (j + 1),
        LMat q a b c d i k * DSeq q a b c d k * UMat q a b c d k j := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot => ?_
    have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hlt : i < k := by
      have : ¬ k < min i j + 1 := fun h => hnot (Finset.mem_range.mpr h)
      omega
    rw [LMat_eq_zero_of_lt q a b c d hlt, zero_mul, zero_mul]
  rw [hsub]
  refine Finset.sum_congr rfl fun k _ => by ring

end RowColumnPairing

end BrakMooreASEP
