module

public import AhmedShiuCycle.Dichotomy

/-!
# Concrete Non-Vacuity Controls and Combined Headline Theorem

This module provides concrete, machine-checked non-vacuity checks instantiating every headline
theorem across both branches of the dichotomy, plus the combined headline theorem
`ahmed_shiu_conjecture_4_6_dichotomy`:
1. `control1_minorPolyP_small`: explicit symbolic expansion of `P_1`, `P_2`, and `P_3`.
2. `control2_disproof_n3_p2_and_n4_p3`: concrete disproofs on `(n, p, Leak) = (3, 2, {2})`
   (explicit witness `(2, 1, 1, 1)` with `det M = -4 ≠ 0`) and `(4, 3, {3})`.
3. `control3_irreducible_and_nonlinear_p_eq_n_n4`: irreducibility of `P_3` over `ℂ` and a
   strictly positive point `(1, 2, 6, 1, 3)` with pairwise distinct `x_i` lying on `P_3 = 0`
   in `SingularLocus 4 4 {4}`.
4. `control4_affirmative_n4_p3_both_subcases_and_boundary`: Example 4.4 of Ahmed et al.
   (`n = 4, p = 3, Leak = {1, 3}`, `a = 2`), verifying `GenericallyLocallyIdentifiable`,
   both the 3-column (`l = 1 < p`) and 4-column (`l = 3 = p`) hyperplane inclusions, and the
   2-column boundary nullvector at `k_{32} = 0`.
5. `control5_dichotomy_both_truth_values`: joint satisfiability of `theorem_1_1_c` in both
   the failing (`False`) and affirmative (`True`) regimes.
6. `ahmed_shiu_conjecture_4_6_dichotomy`: combined headline theorem.
-/

@[expose] public section

namespace AhmedShiuCycle

open scoped BigOperators Matrix

/-- Helper: full column rank from injectivity of `mulVec`. -/
private theorem rank_eq_card_of_mulVec_eq_zero_imp {n p : ℕ} {Leak : Finset (Fin n)}
    (θ : Param n Leak)
    (hinj : ∀ v : ParamIdx n Leak → ℝ, (jacobian n p Leak θ).mulVec v = 0 → v = 0) :
    (jacobian n p Leak θ).rank = Fintype.card (ParamIdx n Leak) := by
  have hnotS : θ ∉ SingularLocus n p Leak := by
    rw [mem_singularLocus_iff_exists_nullvec]
    rintro ⟨v, hv_ne, hv_zero⟩
    exact hv_ne (hinj v hv_zero)
  have hle : (jacobian n p Leak θ).rank ≤ Fintype.card (ParamIdx n Leak) := by
    have h := LinearMap.finrank_range_add_finrank_ker (jacobian n p Leak θ).mulVecLin
    have h' : (jacobian n p Leak θ).rank +
        Module.finrank ℝ (LinearMap.ker (jacobian n p Leak θ).mulVecLin) =
        Fintype.card (ParamIdx n Leak) := by
      rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi] at h
      exact h
    omega
  simp only [SingularLocus, Set.mem_ofPred_eq, not_lt] at hnotS
  omega

/-- Control 1: Explicit symbolic expansions of `P_1`, `P_2`, and `P_3` over any commutative ring. -/
theorem control1_minorPolyP_small {R : Type*} [CommRing R] (x1 x2 x3 y : R) :
    minorPolyP 1 ![x1] y = 1 ∧
    minorPolyP 2 ![x1, x2] y = x1 + x2 - y ∧
    minorPolyP 3 ![x1, x2, x3] y =
      (x1 * x2 + x1 * x3 + x2 * x3) - (x1 + x2 + x3) * y + y ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [minorPolyP]
  · simp only [minorPolyP, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    have he1 : esymmOf (Finset.univ : Finset (Fin 2)) ![x1, x2] 1 = x1 + x2 := by
      rw [esymmOf_one, Fin.sum_univ_two]
      rfl
    simp [he1]
    ring
  · simp only [minorPolyP, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    have he1 : esymmOf (Finset.univ : Finset (Fin 3)) ![x1, x2, x3] 1 = x1 + x2 + x3 := by
      rw [esymmOf_one, Fin.sum_univ_three]
      simp [add_assoc]
    have he2 : esymmOf (Finset.univ : Finset (Fin 3)) ![x1, x2, x3] 2 =
        x1 * x2 + x1 * x3 + x2 * x3 := by
      have huniv : (Finset.univ : Finset (Fin 3)) = insert 0 (insert 1 {2}) := by decide
      rw [huniv, esymmOf_insert (by decide), esymmOf_insert (by decide), esymmOf_one, esymmOf_one]
      have he2_2 : esymmOf ({(2 : Fin 3)} : Finset (Fin 3)) ![x1, x2, x3] 2 = 0 :=
        esymmOf_eq_zero_of_lt _ _ (by decide)
      rw [he2_2]
      simp [Finset.sum_insert]
      ring
    simp [he1, he2]
    ring

/-- Control 2: Concrete disproofs on `(n = 3, p = 2, Leak = {2})` (with explicit witness
`(2, 1, 1, 1)` giving `det M = -4 ≠ 0`) and `(n = 4, p = 3, Leak = {3})`. -/
theorem control2_disproof_n3_p2_and_n4_p3 :
    let p2 : Fin 3 := ⟨1, by omega⟩
    let l2 : {x : Fin 3 // x ∈ ({p2} : Finset (Fin 3))} := ⟨p2, Finset.mem_singleton_self _⟩
    let θZ := posWitnessZ 3 2 (by omega) (by omega) 0
    let θ : Param 3 {p2} := fun c => (θZ c : ℝ)
    let p3 : Fin 4 := ⟨2, by omega⟩
    let l3 : {x : Fin 4 // x ∈ ({p3} : Finset (Fin 4))} := ⟨p3, Finset.mem_singleton_self _⟩
    (θZ (Sum.inl 0) = 2 ∧ θZ (Sum.inl 1) = 1 ∧ θZ (Sum.inl 2) = 1 ∧ θZ (Sum.inr l2) = 1) ∧
    ((minorSubmatrixPoly 3 2 (by omega) (by omega)).map (MvPolynomial.aeval θ)).det = -4 ∧
    θ ∈ Hyperplane 3 {p2} 0 l2 \ SingularLocus 3 2 {p2} ∧
    ¬ (Hyperplane 3 {p2} 0 l2 ⊆ SingularLocus 3 2 {p2}) ∧
    GenericallyLocallyIdentifiable 3 2 {p2} ∧
    ¬ (Hyperplane 4 {p3} 0 l3 ⊆ SingularLocus 4 3 {p3}) ∧
    ¬ (Hyperplane 4 {p3} 1 l3 ⊆ SingularLocus 4 3 {p3}) := by
  intro p2 l2 θZ θ p3 l3
  have hvals :
      θZ (Sum.inl 0) = 2 ∧ θZ (Sum.inl 1) = 1 ∧ θZ (Sum.inl 2) = 1 ∧ θZ (Sum.inr l2) = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl
  have hH : θ ∈ Hyperplane 3 {p2} 0 l2 :=
    posWitnessZ_mem_hyperplane 3 2 (by omega) (by omega) 0 (by decide)
  have hdet :
      ((minorSubmatrixPoly 3 2 (by omega) (by omega)).map (MvPolynomial.aeval θ)).det = -4 := by
    have h12b := theorem_1_2_b 3 2 (by omega) (by omega) (by omega) 0 θ hH
    dsimp only at h12b
    rw [h12b]
    change -((∏ i : Fin 1, θ (Sum.inl ⟨i.val, by omega⟩)) ^ 2 *
        (∏ i ∈ Finset.univ.erase (0 : Fin 1), θ (Sum.inl ⟨i.val, by omega⟩))) *
      (∏ j : Fin 1, θ (Sum.inl ⟨2 + j.val, by omega⟩)) *
      (∏ i : Fin 1, ∏ j ∈ Finset.Ioi i,
        (θ (Sum.inl ⟨2 + i.val, by omega⟩) - θ (Sum.inl ⟨2 + j.val, by omega⟩))) *
      (∏ i : Fin 1, ∏ j ∈ Finset.Ioi i,
        (θ (Sum.inl ⟨i.val, by omega⟩) - θ (Sum.inl ⟨j.val, by omega⟩))) = -4
    simp [θ, hvals.1, hvals.2.2.1]
    norm_num
  have hrank : (jacobian 3 2 {p2} θ).rank = Fintype.card (ParamIdx 3 {p2}) := by
    refine rank_eq_card_of_submatrix_det_ne_zero 3 2 {p2} θ
      (minorRowMap 3 2 (by omega) (by omega)) (minorColEquiv 3 2 (by omega) (by omega)) ?_
    change ((minorSubmatrixPoly 3 2 (by omega) (by omega)).map (MvPolynomial.aeval θ)).det ≠ 0
    rw [hdet]
    norm_num
  have hnotS : θ ∉ SingularLocus 3 2 {p2} := by
    simp [SingularLocus, hrank]
  refine ⟨hvals, hdet, ⟨hH, hnotS⟩,
    (theorem_1_1_a 3 2 (by omega) (by omega) (by omega) 0 (by decide)).1,
    ⟨θ, hrank⟩,
    (theorem_1_1_a 4 3 (by omega) (by omega) (by omega) 0 (by decide)).1,
    (theorem_1_1_a 4 3 (by omega) (by omega) (by omega) 1 (by decide)).1⟩

/-- Control 3: Irreducibility of `P_3` over `ℂ` and a concrete strictly positive point
`(k_{21}, k_{32}, k_{43}, k_{14}, k_{04}) = (1, 2, 6, 1, 3)` with pairwise distinct `x_i` and
`y = 4 ∉ {1, 2, 6}` lying on the nonlinear hypersurface `P_3 = 0` inside `SingularLocus 4 4 {4}`. -/
theorem control3_irreducible_and_nonlinear_p_eq_n_n4 :
    let n4 : Fin 4 := ⟨3, by omega⟩
    let l4 : {x : Fin 4 // x ∈ ({n4} : Finset (Fin 4))} := ⟨n4, Finset.mem_singleton_self _⟩
    let θ44 : Param 4 {n4} := fun
      | Sum.inl 0 => 1
      | Sum.inl 1 => 2
      | Sum.inl 2 => 6
      | Sum.inl 3 => 1
      | Sum.inr _ => 3
    Irreducible (minorPolyP 3
      (fun i : Fin 3 => (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin 3 ⊕ Unit) ℂ))
      (MvPolynomial.X (Sum.inr ()))) ∧
    (∀ c : ParamIdx 4 {n4}, 0 < θ44 c) ∧
    (θ44 (Sum.inl 0) ≠ θ44 (Sum.inl 1) ∧
     θ44 (Sum.inl 0) ≠ θ44 (Sum.inl 2) ∧
     θ44 (Sum.inl 1) ≠ θ44 (Sum.inl 2)) ∧
    (θ44 (Sum.inl 3) + θ44 (Sum.inr l4) ≠ θ44 (Sum.inl 0) ∧
     θ44 (Sum.inl 3) + θ44 (Sum.inr l4) ≠ θ44 (Sum.inl 1) ∧
     θ44 (Sum.inl 3) + θ44 (Sum.inr l4) ≠ θ44 (Sum.inl 2)) ∧
    θ44 ∈ SingularLocus 4 4 {n4} := by
  intro n4 l4 θ44
  refine ⟨theorem_1_2_c_irreducible 3 (by omega), ?_, ?_, ?_, ?_⟩
  · intro c
    rcases c with i | ⟨l, hl⟩
    · fin_cases i <;> norm_num [θ44]
    · norm_num [θ44]
  · refine ⟨by norm_num [θ44], by norm_num [θ44], by norm_num [θ44]⟩
  · refine ⟨by norm_num [θ44], by norm_num [θ44], by norm_num [θ44]⟩
  · have hiff := theorem_1_2_c_singularLocus_p_eq_n 4 (by omega) θ44
    dsimp only at hiff
    rw [hiff]
    have hx : (fun i : Fin 3 => θ44 (Sum.inl ⟨i.val, by omega⟩)) = ![(1 : ℝ), 2, 6] := by
      ext i; fin_cases i <;> rfl
    have hy : θ44 (Sum.inl n4) + θ44 (Sum.inr ⟨n4, Finset.mem_singleton_self _⟩) = (4 : ℝ) := by
      norm_num [θ44, n4]
    have hP := (control1_minorPolyP_small (1 : ℝ) 2 6 4).2.2
    change (∏ i : Fin 3, θ44 (Sum.inl ⟨i.val, by omega⟩)) *
      (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i,
        (θ44 (Sum.inl ⟨i.val, by omega⟩) - θ44 (Sum.inl ⟨j.val, by omega⟩))) *
      minorPolyP 3 (fun i : Fin 3 => θ44 (Sum.inl ⟨i.val, by omega⟩))
        (θ44 (Sum.inl n4) + θ44 (Sum.inr ⟨n4, Finset.mem_singleton_self _⟩)) = 0
    rw [hx, hy, hP]
    norm_num

/-- Helper: full column rank of `n = 4, p = 3, Leak = {0, 2}` (Example 4.4 of Ahmed et al.)
at the strictly positive parameter vector `(k_{21}, k_{32}, k_{43}, k_{14}, k_{01}, k_{03}) =
(2, 5, 1, 1, 1, 1)`, where `det J = -3000 ≠ 0`. -/
private theorem example_4_4_gli :
    let Leak4 : Finset (Fin 4) := {0, 2}
    GenericallyLocallyIdentifiable 4 3 Leak4 := by
  intro Leak4
  let θ : Param 4 Leak4 := fun
    | Sum.inl 0 => 2
    | Sum.inl 1 => 5
    | Sum.inl 2 => 1
    | Sum.inl 3 => 1
    | Sum.inr ⟨0, _⟩ => 1
    | Sum.inr ⟨2, _⟩ => 1
    | Sum.inr ⟨1, h⟩ => absurd h (by decide)
    | Sum.inr ⟨3, h⟩ => absurd h (by decide)
  refine ⟨θ, rank_eq_card_of_mulVec_eq_zero_imp θ ?_⟩
  intro v hv
  let s0 : {x : Fin 4 // x ∈ Leak4} := ⟨0, by decide⟩
  let s2 : {x : Fin 4 // x ∈ Leak4} := ⟨2, by decide⟩
  -- Compute directional derivatives of exit rates at `θ`
  have hd0 : MvPolynomial.aeval θ (exitRatePoly 4 Leak4 0) = 3 := by
    simp [aeval_exitRatePoly, Leak4, θ]; norm_num
  have hd1 : MvPolynomial.aeval θ (exitRatePoly 4 Leak4 1) = 5 := by
    simp [aeval_exitRatePoly, Leak4, θ]
  have hd2 : MvPolynomial.aeval θ (exitRatePoly 4 Leak4 2) = 2 := by
    simp [aeval_exitRatePoly, Leak4, θ]; norm_num
  have hd3 : MvPolynomial.aeval θ (exitRatePoly 4 Leak4 3) = 1 := by
    simp [aeval_exitRatePoly, Leak4, θ]
  have hDd0 : dirDeriv θ v (exitRatePoly 4 Leak4 0) = v (Sum.inl 0) + v (Sum.inr s0) := by
    simp [dirDeriv_exitRatePoly, Leak4, s0]
  have hDd1 : dirDeriv θ v (exitRatePoly 4 Leak4 1) = v (Sum.inl 1) := by
    simp [dirDeriv_exitRatePoly, Leak4]
  have hDd2 : dirDeriv θ v (exitRatePoly 4 Leak4 2) = v (Sum.inl 2) + v (Sum.inr s2) := by
    simp [dirDeriv_exitRatePoly, Leak4, s2]
  have hDd3 : dirDeriv θ v (exitRatePoly 4 Leak4 3) = v (Sum.inl 3) := by
    simp [dirDeriv_exitRatePoly, Leak4]
  -- Extract the 6 linear equations from `hv : J(θ).mulVec v = 0`
  have hr0 : dirDeriv θ v (coeffPoly 4 3 Leak4 (Sum.inl 0)) = 0 := congrFun hv (Sum.inl 0)
  have hr1 : dirDeriv θ v (coeffPoly 4 3 Leak4 (Sum.inl 1)) = 0 := congrFun hv (Sum.inl 1)
  have hr2 : dirDeriv θ v (coeffPoly 4 3 Leak4 (Sum.inl 2)) = 0 := congrFun hv (Sum.inl 2)
  have hr3 : dirDeriv θ v (coeffPoly 4 3 Leak4 (Sum.inl 3)) = 0 := congrFun hv (Sum.inl 3)
  have hr4 : dirDeriv θ v (coeffPoly 4 3 Leak4 (Sum.inr 0)) = 0 := congrFun hv (Sum.inr 0)
  have hr5 : dirDeriv θ v (coeffPoly 4 3 Leak4 (Sum.inr 1)) = 0 := congrFun hv (Sum.inr 1)
  -- Helper for evaluating `aeval θ (esymmOf s (exitRatePoly 4 Leak4) k)`
  have hev_esymm : ∀ (s : Finset (Fin 4)) (k : ℕ),
      MvPolynomial.aeval θ (esymmOf s (exitRatePoly 4 Leak4) k) =
        esymmOf s (fun i => MvPolynomial.aeval θ (exitRatePoly 4 Leak4 i)) k := fun s k =>
    map_esymmOf (MvPolynomial.aeval θ).toRingHom s (exitRatePoly 4 Leak4) k
  -- Row 0 (`e_1`): `Dd0 + Dd1 + Dd2 + Dd3 = 0`
  have eq0 : (v (Sum.inl 0) + v (Sum.inr s0)) + v (Sum.inl 1) +
      (v (Sum.inl 2) + v (Sum.inr s2)) + v (Sum.inl 3) = 0 := by
    dsimp only [coeffPoly] at hr0
    rw [ite_eq_left (by decide : (0 : Fin 4).val + 1 < 4), dirDeriv_esymmOf_succ, Fin.sum_univ_four] at hr0
    simp only [Fin.val_zero, esymmOf_zero, map_one, mul_one] at hr0
    rw [hDd0, hDd1, hDd2, hDd3] at hr0
    linarith
  -- Row 4 (`κ = k_{21} * k_{32}`): `5 * v(inl 0) + 2 * v(inl 1) = 0`
  have hS_up : Finset.univ.filter (fun i : Fin 4 => i.val + 1 < 3) = ({0, 1} : Finset (Fin 4)) := by
    decide
  have hS_ret : Finset.univ.filter (fun i : Fin 4 => 3 ≤ i.val + 1 ∧ i.val + 1 ≠ 3) =
      ({3} : Finset (Fin 4)) := by decide
  have eq4 : 5 * v (Sum.inl 0) + 2 * v (Sum.inl 1) = 0 := by
    simp only [coeffPoly, Fin.val_zero, esymmOf_zero, one_mul, kappaPoly, hS_up,
      dirDeriv_prod_X_inl] at hr4
    rw [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)] at hr4
    have he0 : ({0, 1} : Finset (Fin 4)).erase 0 = {1} := by decide
    have he1 : ({0, 1} : Finset (Fin 4)).erase 1 = {0} := by decide
    rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton] at hr4
    simp only [θ] at hr4
    linarith
  -- Row 5 (`d_3 * κ`): `10 * v(inl 3) + 1 * (5 * v(inl 0) + 2 * v(inl 1)) = 0`, so `v(inl 3) = 0`
  have hDκ : dirDeriv θ v (kappaPoly 4 3 Leak4) = 0 := by
    simpa [coeffPoly] using hr4
  have hκ_val : MvPolynomial.aeval θ (kappaPoly 4 3 Leak4) = 10 := by
    unfold kappaPoly
    rw [hS_up, map_prod, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1)]
    simp [θ]; norm_num
  have eq5 : v (Sum.inl 3) = 0 := by
    simp only [coeffPoly, Fin.val_one, hS_ret] at hr5
    rw [dirDeriv_mul, hDκ, mul_zero, add_zero, hκ_val, dirDeriv_esymmOf_succ] at hr5
    simp only [Finset.sum_singleton, esymmOf_zero, map_one, mul_one, hDd3] at hr5
    linarith
  -- Row 1 (`e_2`): `8 * Dd0 + 6 * Dd1 + 9 * Dd2 + 10 * Dd3 = 0`
  have eq1 : 8 * (v (Sum.inl 0) + v (Sum.inr s0)) + 6 * v (Sum.inl 1) +
      9 * (v (Sum.inl 2) + v (Sum.inr s2)) + 10 * v (Sum.inl 3) = 0 := by
    dsimp only [coeffPoly] at hr1
    rw [ite_eq_left (by decide : (1 : Fin 4).val + 1 < 4), dirDeriv_esymmOf_succ, Fin.sum_univ_four] at hr1
    simp only [Fin.val_one] at hr1
    rw [hDd0, hDd1, hDd2, hDd3] at hr1
    have hc0 : MvPolynomial.aeval θ (esymmOf (Finset.univ.erase (0 : Fin 4)) (exitRatePoly 4 Leak4) 1) = 8 := by
      rw [hev_esymm, esymmOf_one, show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} by decide]
      simp [Finset.sum_insert, hd1, hd2, hd3]; norm_num
    have hc1 : MvPolynomial.aeval θ (esymmOf (Finset.univ.erase (1 : Fin 4)) (exitRatePoly 4 Leak4) 1) = 6 := by
      rw [hev_esymm, esymmOf_one, show (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} by decide]
      simp [Finset.sum_insert, hd0, hd2, hd3]; norm_num
    have hc2 : MvPolynomial.aeval θ (esymmOf (Finset.univ.erase (2 : Fin 4)) (exitRatePoly 4 Leak4) 1) = 9 := by
      rw [hev_esymm, esymmOf_one, show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} by decide]
      simp [Finset.sum_insert, hd0, hd1, hd3]; norm_num
    have hc3 : MvPolynomial.aeval θ (esymmOf (Finset.univ.erase (3 : Fin 4)) (exitRatePoly 4 Leak4) 1) = 10 := by
      rw [hev_esymm, esymmOf_one, show (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} by decide]
      simp [Finset.sum_insert, hd0, hd1, hd2]; norm_num
    rw [hc0, hc1, hc2, hc3] at hr1
    linarith
  -- Row 2 (`e_3`): `17 * Dd0 + 11 * Dd1 + 23 * Dd2 + 31 * Dd3 = 0`
  have he2_triple : ∀ (a b c : Fin 4), a ≠ b → a ≠ c → b ≠ c →
      esymmOf ({a, b, c} : Finset (Fin 4)) (fun i => MvPolynomial.aeval θ (exitRatePoly 4 Leak4 i)) 2 =
        MvPolynomial.aeval θ (exitRatePoly 4 Leak4 a) * MvPolynomial.aeval θ (exitRatePoly 4 Leak4 b) +
        MvPolynomial.aeval θ (exitRatePoly 4 Leak4 a) * MvPolynomial.aeval θ (exitRatePoly 4 Leak4 c) +
        MvPolynomial.aeval θ (exitRatePoly 4 Leak4 b) * MvPolynomial.aeval θ (exitRatePoly 4 Leak4 c) := by
    intro a b c hab hac hbc
    have ha_not : a ∉ ({b, c} : Finset (Fin 4)) := by simp [hab, hac]
    have hb_not : b ∉ ({c} : Finset (Fin 4)) := by simp [hbc]
    rw [esymmOf_insert ha_not, esymmOf_insert hb_not, esymmOf_one, esymmOf_one]
    have hlt : ({c} : Finset (Fin 4)).card < 2 := by simp
    rw [esymmOf_eq_zero_of_lt _ _ hlt, Finset.sum_pair hbc, Finset.sum_singleton]
    ring
  have eq2 : 17 * (v (Sum.inl 0) + v (Sum.inr s0)) + 11 * v (Sum.inl 1) +
      23 * (v (Sum.inl 2) + v (Sum.inr s2)) + 31 * v (Sum.inl 3) = 0 := by
    dsimp only [coeffPoly] at hr2
    rw [ite_eq_left (by decide : (2 : Fin 4).val + 1 < 4), dirDeriv_esymmOf_succ, Fin.sum_univ_four] at hr2
    simp only [show (2 : Fin 4).val = 2 from rfl] at hr2
    rw [hDd0, hDd1, hDd2, hDd3] at hr2
    have hc0 : MvPolynomial.aeval θ (esymmOf (Finset.univ.erase (0 : Fin 4)) (exitRatePoly 4 Leak4) 2) = 17 := by
      rw [hev_esymm, show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} by decide,
        he2_triple 1 2 3 (by decide) (by decide) (by decide), hd1, hd2, hd3]; norm_num
    have hc1 : MvPolynomial.aeval θ (esymmOf (Finset.univ.erase (1 : Fin 4)) (exitRatePoly 4 Leak4) 2) = 11 := by
      rw [hev_esymm, show (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} by decide,
        he2_triple 0 2 3 (by decide) (by decide) (by decide), hd0, hd2, hd3]; norm_num
    have hc2 : MvPolynomial.aeval θ (esymmOf (Finset.univ.erase (2 : Fin 4)) (exitRatePoly 4 Leak4) 2) = 23 := by
      rw [hev_esymm, show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} by decide,
        he2_triple 0 1 3 (by decide) (by decide) (by decide), hd0, hd1, hd3]; norm_num
    have hc3 : MvPolynomial.aeval θ (esymmOf (Finset.univ.erase (3 : Fin 4)) (exitRatePoly 4 Leak4) 2) = 31 := by
      rw [hev_esymm, show (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} by decide,
        he2_triple 0 1 2 (by decide) (by decide) (by decide), hd0, hd1, hd2]; norm_num
    rw [hc0, hc1, hc2, hc3] at hr2
    linarith
  -- Row 3 (`e_4 - ∏ k`): `10 * Dd0 + 6 * Dd1 + 15 * Dd2 + 30 * Dd3 - (5*v0 + 2*v1 + 10*v2 + 10*v3) = 0`
  have he3_triple : ∀ (s : Finset (Fin 4)), s.card = 3 →
      esymmOf s (fun i => MvPolynomial.aeval θ (exitRatePoly 4 Leak4 i)) 3 =
        ∏ i ∈ s, MvPolynomial.aeval θ (exitRatePoly 4 Leak4 i) := by
    intro s hs
    have h := esymmOf_card s (fun i => MvPolynomial.aeval θ (exitRatePoly 4 Leak4 i))
    rwa [hs] at h
  have eq3 : 10 * (v (Sum.inl 0) + v (Sum.inr s0)) + 6 * v (Sum.inl 1) +
      15 * (v (Sum.inl 2) + v (Sum.inr s2)) + 30 * v (Sum.inl 3) -
      (5 * v (Sum.inl 0) + 2 * v (Sum.inl 1) + 10 * v (Sum.inl 2) + 10 * v (Sum.inl 3)) = 0 := by
    simp only [coeffPoly, show ¬ ((3 : Fin 4).val + 1 < 4) by omega, ↓reduceIte,
      dirDeriv_sub, dirDeriv_esymmOf_succ, dirDeriv_prod_X_inl, Fin.sum_univ_four] at hr3
    rw [hDd0, hDd1, hDd2, hDd3] at hr3
    have hc0 : MvPolynomial.aeval θ (esymmOf (Finset.univ.erase (0 : Fin 4)) (exitRatePoly 4 Leak4) 3) = 10 := by
      rw [hev_esymm, show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} by decide,
        he3_triple {1, 2, 3} (by decide)]
      simp [Finset.prod_insert, hd1, hd2, hd3]; norm_num
    have hc1 : MvPolynomial.aeval θ (esymmOf (Finset.univ.erase (1 : Fin 4)) (exitRatePoly 4 Leak4) 3) = 6 := by
      rw [hev_esymm, show (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} by decide,
        he3_triple {0, 2, 3} (by decide)]
      simp [Finset.prod_insert, hd0, hd2, hd3]; norm_num
    have hc2 : MvPolynomial.aeval θ (esymmOf (Finset.univ.erase (2 : Fin 4)) (exitRatePoly 4 Leak4) 3) = 15 := by
      rw [hev_esymm, show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} by decide,
        he3_triple {0, 1, 3} (by decide)]
      simp [Finset.prod_insert, hd0, hd1, hd3]; norm_num
    have hc3 : MvPolynomial.aeval θ (esymmOf (Finset.univ.erase (3 : Fin 4)) (exitRatePoly 4 Leak4) 3) = 30 := by
      rw [hev_esymm, show (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} by decide,
        he3_triple {0, 1, 2} (by decide)]
      simp [Finset.prod_insert, hd0, hd1, hd2]; norm_num
    have hp0 : ∏ j ∈ Finset.univ.erase (0 : Fin 4), θ (Sum.inl j) = 5 := by
      rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide]
      simp [Finset.prod_insert, θ]
    have hp1 : ∏ j ∈ Finset.univ.erase (1 : Fin 4), θ (Sum.inl j) = 2 := by
      rw [show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide]
      simp [Finset.prod_insert, θ]
    have hp2 : ∏ j ∈ Finset.univ.erase (2 : Fin 4), θ (Sum.inl j) = 10 := by
      rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide]
      simp [Finset.prod_insert, θ]; norm_num
    have hp3 : ∏ j ∈ Finset.univ.erase (3 : Fin 4), θ (Sum.inl j) = 10 := by
      rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide]
      simp [Finset.prod_insert, θ]; norm_num
    rw [hc0, hc1, hc2, hc3, hp0, hp1, hp2, hp3] at hr3
    linarith
  -- Solve the 6 linear equations (`eq0`, `eq1`, `eq2`, `eq3`, `eq4`, `eq5`) directly!
  have hv0 : v (Sum.inl 0) = 0 := by linarith
  have hv1 : v (Sum.inl 1) = 0 := by linarith
  have hv2 : v (Sum.inl 2) = 0 := by linarith
  have hv3 : v (Sum.inl 3) = 0 := by linarith
  have hvs0 : v (Sum.inr s0) = 0 := by linarith
  have hvs2 : v (Sum.inr s2) = 0 := by linarith
  ext c
  rw [Pi.zero_apply]
  rcases c with i | ⟨l, hl⟩
  · fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
  · have hl' : l = 0 ∨ l = 2 := by simpa [Leak4] using hl
    rcases hl' with rfl | rfl
    · have : (⟨0, hl⟩ : {x : Fin 4 // x ∈ Leak4}) = s0 := Subtype.ext rfl
      rw [this]; exact hvs0
    · have : (⟨2, hl⟩ : {x : Fin 4 // x ∈ Leak4}) = s2 := Subtype.ext rfl
      rw [this]; exact hvs2

/-- Control 4: Affirmative branch on Example 4.4 of Ahmed et al. (`n = 4, p = 3, Leak = {1, 3}`,
`a = 2`): verifies `IsLeakInterlacing`, `GenericallyLocallyIdentifiable`, both hyperplane
inclusions `H_{2,1} ⊆ S_M` (3-column) and `H_{2,3} ⊆ S_M` (4-column), and explicit generic and
`k_{32} = 0` boundary points inside `SingularLocus 4 3 {1, 3}`. -/
theorem control4_affirmative_n4_p3_both_subcases_and_boundary :
    let Leak4 : Finset (Fin 4) := {0, 2}
    let l1 : {x : Fin 4 // x ∈ Leak4} := ⟨0, by decide⟩
    let l3 : {x : Fin 4 // x ∈ Leak4} := ⟨2, by decide⟩
    let θ_bdry : Param 4 Leak4 := fun
      | Sum.inl 0 => 1
      | Sum.inl 1 => 0
      | Sum.inl 2 => 1
      | Sum.inl 3 => 1
      | Sum.inr ⟨0, _⟩ => 1
      | Sum.inr ⟨2, _⟩ => -1
      | Sum.inr ⟨1, h⟩ => absurd h (by decide)
      | Sum.inr ⟨3, h⟩ => absurd h (by decide)
    IsLeakInterlacing 4 3 Leak4 ∧
    GenericallyLocallyIdentifiable 4 3 Leak4 ∧
    Hyperplane 4 Leak4 1 l1 ⊆ SingularLocus 4 3 Leak4 ∧
    Hyperplane 4 Leak4 1 l3 ⊆ SingularLocus 4 3 Leak4 ∧
    θ_bdry ∈ Hyperplane 4 Leak4 1 l3 ∧
    θ_bdry (Sum.inl 1) = 0 ∧
    θ_bdry ∈ SingularLocus 4 3 Leak4 := by
  intro Leak4 l1 l3 θ_bdry
  have hGLI : GenericallyLocallyIdentifiable 4 3 Leak4 := example_4_4_gli
  have hLI : IsLeakInterlacing 4 3 Leak4 :=
    genericallyLocallyIdentifiable_imp_isLeakInterlacing (by omega) Leak4 hGLI
  have hUp : (Leak4.filter (fun i : Fin 4 => i.val + 1 < 3)).Nonempty :=
    ⟨0, by decide⟩
  have h1 : Hyperplane 4 Leak4 1 l1 ⊆ SingularLocus 4 3 Leak4 :=
    theorem_1_1_b 4 3 (by omega) (by omega) (by omega) Leak4 hUp 1 (by decide) (by decide)
      l1 (by decide)
  have h3 : Hyperplane 4 Leak4 1 l3 ⊆ SingularLocus 4 3 Leak4 :=
    theorem_1_1_b 4 3 (by omega) (by omega) (by omega) Leak4 hUp 1 (by decide) (by decide)
      l3 (by decide)
  have hbdry_H : θ_bdry ∈ Hyperplane 4 Leak4 1 l3 := by
    simp [Hyperplane, θ_bdry, l3]
  have hbdry_0 : θ_bdry (Sum.inl 1) = 0 := rfl
  refine ⟨hLI, hGLI, h1, h3, hbdry_H, hbdry_0, h3 hbdry_H⟩

/-- Control 5: Joint satisfiability of the hypotheses of `theorem_1_1_c` in both truth values
(failing branch `(3, 2, {2})` and affirmative branch `(4, 3, {1, 3})`). -/
theorem control5_dichotomy_both_truth_values :
    let p2 : Fin 3 := ⟨1, by omega⟩
    let Leak4 : Finset (Fin 4) := {0, 2}
    (GenericallyLocallyIdentifiable 3 2 {p2} ∧
      ¬ (∀ (a : Fin 3) (_ : a.val + 1 < 2) (_ : a ∉ ({p2} : Finset (Fin 3)))
           (l : {x : Fin 3 // x ∈ ({p2} : Finset (Fin 3))}) (_ : l.1.val + 1 ≤ 2),
           Hyperplane 3 {p2} a l ⊆ SingularLocus 3 2 {p2}) ∧
      ¬ (({p2} : Finset (Fin 3)).filter (fun i : Fin 3 => i.val + 1 < 2)).Nonempty) ∧
    (GenericallyLocallyIdentifiable 4 3 Leak4 ∧
      (∀ (a : Fin 4) (_ : a.val + 1 < 3) (_ : a ∉ Leak4)
         (l : {x : Fin 4 // x ∈ Leak4}) (_ : l.1.val + 1 ≤ 3),
         Hyperplane 4 Leak4 a l ⊆ SingularLocus 4 3 Leak4) ∧
      (Leak4.filter (fun i : Fin 4 => i.val + 1 < 3)).Nonempty) := by
  intro p2 Leak4
  have hGLI3 := control2_disproof_n3_p2_and_n4_p3.2.2.2.2.1
  have hNon3 :
      (∃ a : Fin 3, a.val + 1 < 2 ∧ a ∉ ({p2} : Finset (Fin 3))) ∧
      (∃ l : Fin 3, l ∈ ({p2} : Finset (Fin 3)) ∧ l.val + 1 ≤ 2) :=
    ⟨⟨0, by decide⟩, ⟨p2, by decide⟩⟩
  have hEmpty3 : ¬ (({p2} : Finset (Fin 3)).filter (fun i : Fin 3 => i.val + 1 < 2)).Nonempty := by
    rintro ⟨i, hi⟩
    have hi' := Finset.mem_filter.mp hi
    have hip : i = p2 := Finset.mem_singleton.mp hi'.1
    subst hip
    exact absurd hi'.2 (by decide)
  have hFalse3 := mt (theorem_1_1_c 3 2 (by omega) (by omega) (by omega) {p2} hGLI3 hNon3).mp hEmpty3
  have hGLI4 := example_4_4_gli
  have hNon4 :
      (∃ a : Fin 4, a.val + 1 < 3 ∧ a ∉ Leak4) ∧
      (∃ l : Fin 4, l ∈ Leak4 ∧ l.val + 1 ≤ 3) :=
    ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  have hUp4 : (Leak4.filter (fun i : Fin 4 => i.val + 1 < 3)).Nonempty := ⟨0, by decide⟩
  have hTrue4 := (theorem_1_1_c 4 3 (by omega) (by omega) (by omega) Leak4 hGLI4 hNon4).mpr hUp4
  exact ⟨⟨hGLI3, hFalse3, hEmpty3⟩, ⟨hGLI4, hTrue4, hUp4⟩⟩

/-- Combined headline theorem bundling the complete disproof and necessary-and-sufficient
dichotomy for Ahmed et al. Conjecture 4.6 (Theorem 1.1(a)-(c)) together with the exact signed
Vandermonde-Lagrange minor factorization, hyperplane specialization, irreducibility of `P_m`
over `ℂ`, and full singular-locus hypersurface at `p = n` (Theorem 1.2(a)-(c)). -/
theorem ahmed_shiu_conjecture_4_6_dichotomy :
    -- (1) Theorem 1.1(a): Complete disproof for Leak = {p} (2 ≤ p ≤ n)
    (∀ (n p : ℕ) (_hn : 3 ≤ n) (hp2 : 2 ≤ p) (hpn : p ≤ n) (a : Fin n) (_ : a.val + 1 < p),
      let pFin : Fin n := ⟨p - 1, by omega⟩
      let l : {x : Fin n // x ∈ ({pFin} : Finset (Fin n))} := ⟨pFin, Finset.mem_singleton_self _⟩
      let H := Hyperplane n {pFin} a l
      ¬ (H ⊆ SingularLocus n p {pFin}) ∧
      (∃ (θZ : ParamIdx n {pFin} → ℤ),
        (∀ c, 0 < θZ c) ∧
        (fun c => (θZ c : ℝ)) ∈ H \ SingularLocus n p {pFin}) ∧
      (∃ P : MvPolynomial (ParamIdx n {pFin}) ℝ,
        ({θ ∈ H | MvPolynomial.eval θ P ≠ 0}).Nonempty ∧
        {θ ∈ H | MvPolynomial.eval θ P ≠ 0} ⊆ H \ SingularLocus n p {pFin})) ∧
    -- (2) Theorem 1.1(b): Complete positive resolution for Leak ∩ [p-1] ≠ ∅
    (∀ (n p : ℕ) (_ : 3 ≤ n) (_ : 1 ≤ p) (_ : p ≤ n) (Leak : Finset (Fin n))
       (_ : (Leak.filter (fun i : Fin n => i.val + 1 < p)).Nonempty)
       (a : Fin n) (_ : a.val + 1 < p) (_ : a ∉ Leak)
       (l : {x : Fin n // x ∈ Leak}) (_ : l.1.val + 1 ≤ p),
       Hyperplane n Leak a l ⊆ SingularLocus n p Leak) ∧
    -- (3) Theorem 1.1(c): Exact necessary-and-sufficient dichotomy under GLI
    (∀ (n p : ℕ) (_ : 3 ≤ n) (_ : 1 ≤ p) (_ : p ≤ n) (Leak : Finset (Fin n))
       (_ : GenericallyLocallyIdentifiable n p Leak)
       (_ : (∃ a : Fin n, a.val + 1 < p ∧ a ∉ Leak) ∧ (∃ l : Fin n, l ∈ Leak ∧ l.val + 1 ≤ p)),
      (∀ (a : Fin n) (_ : a.val + 1 < p) (_ : a ∉ Leak)
         (l : {x : Fin n // x ∈ Leak}) (_ : l.1.val + 1 ≤ p),
         Hyperplane n Leak a l ⊆ SingularLocus n p Leak) ↔
      (Leak.filter (fun i : Fin n => i.val + 1 < p)).Nonempty) ∧
    -- (4) Theorem 1.2(a): Exact signed global minor factorization in ℤ[θ]
    (∀ (n p : ℕ) (hn : 3 ≤ n) (hp2 : 2 ≤ p) (hpn : p ≤ n),
      let pFin : Fin n := ⟨p - 1, by omega⟩
      let x : Fin (p - 1) → MvPolynomial (ParamIdx n {pFin}) ℤ :=
        fun i => MvPolynomial.X (Sum.inl ⟨i.val, by omega⟩)
      let y : MvPolynomial (ParamIdx n {pFin}) ℤ :=
        MvPolynomial.X (Sum.inl pFin) + MvPolynomial.X (Sum.inr ⟨pFin, Finset.mem_singleton_self _⟩)
      let z : Fin (n - p) → MvPolynomial (ParamIdx n {pFin}) ℤ :=
        fun j => MvPolynomial.X (Sum.inl ⟨p + j.val, by omega⟩)
      (minorSubmatrixPoly n p hp2 hpn).det =
        -(kappaPoly n p {pFin}) ^ (n - p + 1) *
        (∏ j : Fin (n - p), z j) *
        (∏ i : Fin (n - p), ∏ j ∈ Finset.Ioi i, (z i - z j)) *
        (∏ i : Fin (p - 1), ∏ j ∈ Finset.Ioi i, (x i - x j)) *
        minorPolyP (p - 1) x y) ∧
    -- (5) Theorem 1.2(b): Exact specialization of det M on H_{a,p}
    (∀ (n p : ℕ) (_hn : 3 ≤ n) (hp2 : 2 ≤ p) (hpn : p ≤ n)
       (a : Fin (p - 1))
       (θ : Param n {⟨p - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hp2) Nat.one_pos) hpn⟩})
       (_ : θ ∈ Hyperplane n
                 {⟨p - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hp2) Nat.one_pos) hpn⟩}
                 ⟨a.val, by omega⟩
                 ⟨⟨p - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hp2) Nat.one_pos) hpn⟩,
                   Finset.mem_singleton_self _⟩),
      let x : Fin (p - 1) → ℝ := fun i => θ (Sum.inl ⟨i.val, by omega⟩)
      let z : Fin (n - p) → ℝ := fun j => θ (Sum.inl ⟨p + j.val, by omega⟩)
      let κ : ℝ := ∏ i : Fin (p - 1), x i
      ((minorSubmatrixPoly n p hp2 hpn).map (MvPolynomial.aeval θ)).det =
        -(κ ^ (n - p + 1) * (∏ i ∈ Finset.univ.erase a, x i)) *
        (∏ j : Fin (n - p), z j) *
        (∏ i : Fin (n - p), ∏ j ∈ Finset.Ioi i, (z i - z j)) *
        (∏ i : Fin (p - 1), ∏ j ∈ Finset.Ioi i, (x i - x j))) ∧
    -- (6) Theorem 1.2(c), Part 1: Irreducibility of P_m over ℂ
    (∀ (m : ℕ) (_ : 2 ≤ m),
      Irreducible (minorPolyP m
        (fun i : Fin m => (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Unit) ℂ))
        (MvPolynomial.X (Sum.inr ())))) ∧
    -- (7) Theorem 1.2(c), Part 2: Complete singular locus hypersurface at p = n, Leak = {n}
    (∀ (n : ℕ) (hn : 3 ≤ n)
       (θ : Param n {⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hn) Nat.one_pos⟩}),
      let nFin : Fin n := ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hn) Nat.one_pos⟩
      let x : Fin (n - 1) → ℝ := fun i => θ (Sum.inl ⟨i.val, by omega⟩)
      let y : ℝ := θ (Sum.inl nFin) + θ (Sum.inr ⟨nFin, Finset.mem_singleton_self _⟩)
      θ ∈ SingularLocus n n {nFin} ↔
        (∏ i : Fin (n - 1), x i) *
        (∏ i : Fin (n - 1), ∏ j ∈ Finset.Ioi i, (x i - x j)) *
        minorPolyP (n - 1) x y = 0) :=
  ⟨fun n p hn hp2 hpn a ha => theorem_1_1_a n p hn hp2 hpn a ha,
   fun n p hn hp1 hpn Leak hUp a ha ha_not l hl =>
     theorem_1_1_b n p hn hp1 hpn Leak hUp a ha ha_not l hl,
   fun n p hn hp1 hpn Leak hGLI hNonempty =>
     theorem_1_1_c n p hn hp1 hpn Leak hGLI hNonempty,
   fun n p hn hp2 hpn => theorem_1_2_a n p hn hp2 hpn,
   fun n p hn hp2 hpn a θ hH => theorem_1_2_b n p hn hp2 hpn a θ hH,
   fun m hm => theorem_1_2_c_irreducible m hm,
   fun n hn θ => theorem_1_2_c_singularLocus_p_eq_n n hn θ⟩

end AhmedShiuCycle
