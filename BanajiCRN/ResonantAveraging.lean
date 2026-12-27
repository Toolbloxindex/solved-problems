module

public import BanajiCRN.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Exact 1:3 Resonant Averaging for the Four-Species Oscillator

This module formalizes the exact linear algebra, trigonometric Fourier integration, averaged
polynomial vector field `Favg`, fixed point `uStar = (2, 0, 0, -2/√3)`, invertible section
Jacobian, rational-over-`ℚ(√3)` diagonalization of `B(0)` with eigenvalues
`2π(3/16, -3/16, -3/8)`, and strict box/nonconstancy bounds for the unperturbed orbit
`zStar(s) ∈ (-3, 3)^4 ⊂ (-4, 4)^4`.
-/

@[expose] public section

namespace BanajiCRN

open scoped BigOperators Matrix
open MeasureTheory

/-! ### Part 1: Exact 4D Matrices `Kmat`, `Umat`, `KuMat`, and Rotation Flow `rotMat` -/

/-- Unperturbed 4D skew-tridiagonal matrix `K` with `b₁ = b₃ = √3`, `b₂ = 2`. -/
noncomputable def Kmat : Mat 4 :=
  ![![0, Real.sqrt 3, 0, 0],
    ![-Real.sqrt 3, 0, 2, 0],
    ![0, -2, 0, Real.sqrt 3],
    ![0, 0, -Real.sqrt 3, 0]]

/-- Explicit orthonormal modal basis matrix `U` conjugating `K` to `diag(J₁, 3 J₁)`. -/
noncomputable def Umat : Mat 4 :=
  ![![0, Real.sqrt 3 / 2, 0, 1 / 2],
    ![1 / 2, 0, Real.sqrt 3 / 2, 0],
    ![0, 1 / 2, 0, -Real.sqrt 3 / 2],
    ![Real.sqrt 3 / 2, 0, -1 / 2, 0]]

/-- Block-diagonal skew matrix `K_u = Uᵀ K U = diag(J₁, 3 J₁)`. -/
def KuMat : Mat 4 :=
  ![![0, -1, 0, 0],
    ![1, 0, 0, 0],
    ![0, 0, 0, -3],
    ![0, 0, 3, 0]]

/-- Explicit rotation flow `R(s) = exp(s K_u) = diag(rot(s), rot(3s))`. -/
noncomputable def rotMat (s : ℝ) : Mat 4 :=
  ![![Real.cos s, -Real.sin s, 0, 0],
    ![Real.sin s, Real.cos s, 0, 0],
    ![0, 0, Real.cos (3 * s), -Real.sin (3 * s)],
    ![0, 0, Real.sin (3 * s), Real.cos (3 * s)]]

theorem sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem mul_sqrt3_self : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
theorem cube_sqrt3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
    _ = 3 * Real.sqrt 3 := by rw [sq_sqrt3]

theorem Umat_transpose_mul_self : Umat.transpose * Umat = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp [Umat] <;>
    (first | ring1 | (ring_nf; simp only [sq_sqrt3]; done) | (ring_nf; simp only [sq_sqrt3]; ring1))

theorem Umat_mul_transpose : Umat * Umat.transpose = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp [Umat] <;>
    (first | ring1 | (ring_nf; simp only [sq_sqrt3]; done) | (ring_nf; simp only [sq_sqrt3]; ring1))

theorem Umat_conj_Kmat : Umat.transpose * Kmat * Umat = KuMat := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp [Umat, Kmat, KuMat] <;>
    (first | (ring_nf; simp only [sq_sqrt3, cube_sqrt3]; done) | (ring_nf; simp only [sq_sqrt3, cube_sqrt3]; ring1))

theorem Kmat_mul_Umat : Kmat * Umat = Umat * KuMat := by
  calc Kmat * Umat = (Umat * Umat.transpose) * (Kmat * Umat) := by
        rw [Umat_mul_transpose, Matrix.one_mul]
    _ = Umat * (Umat.transpose * Kmat * Umat) := by simp [Matrix.mul_assoc]
    _ = Umat * KuMat := by rw [Umat_conj_Kmat]

theorem rotMat_zero : rotMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat]

theorem rotMat_two_pi : rotMat (2 * Real.pi) = 1 := by
  ext i j
  have h1 : Real.cos (3 * (2 * Real.pi)) = 1 := by
    rw [show 3 * (2 * Real.pi) = (2 * Real.pi + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_two_pi]
  have h2 : Real.sin (3 * (2 * Real.pi)) = 0 := by
    rw [show 3 * (2 * Real.pi) = (2 * Real.pi + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_two_pi]
  fin_cases i <;> fin_cases j <;> dsimp only <;> simp [rotMat, h1, h2]

theorem rotMat_neg_mul_self (s : ℝ) : rotMat (-s) * rotMat s = 1 := by
  ext i j
  have hc1 := Real.sin_sq_add_cos_sq s
  have hc3 := Real.sin_sq_add_cos_sq (3 * s)
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp [rotMat, Real.cos_neg, Real.sin_neg] <;>
    nlinarith

theorem rotMat_mul_neg (s : ℝ) : rotMat s * rotMat (-s) = 1 := by
  simpa using rotMat_neg_mul_self (-s)

theorem rotMat_neg_mul_KuMat_mul (s : ℝ) : rotMat (-s) * KuMat * rotMat s = KuMat := by
  ext i j
  have hc1 := Real.sin_sq_add_cos_sq s
  have hc3 := Real.sin_sq_add_cos_sq (3 * s)
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp [rotMat, KuMat, Real.cos_neg, Real.sin_neg] <;>
    nlinarith

theorem rotMat_hasDerivAt (s : ℝ) (i j : Fin 4) :
    HasDerivAt (fun t => rotMat t i j) ((KuMat * rotMat s) i j) s := by
  have hcos3 : HasDerivAt (fun t => Real.cos (3 * t)) (-3 * Real.sin (3 * s)) s := by
    have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 s := by simpa using (hasDerivAt_id s).const_mul 3
    have h2 := h1.cos
    convert h2 using 1; ring
  have hsin3 : HasDerivAt (fun t => Real.sin (3 * t)) (3 * Real.cos (3 * s)) s := by
    have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 s := by simpa using (hasDerivAt_id s).const_mul 3
    have h2 := h1.sin
    convert h2 using 1; ring
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> dsimp only <;> simp [rotMat, KuMat]
  · exact Real.hasDerivAt_cos s
  · exact (Real.hasDerivAt_sin s).fun_neg
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_const s (0 : ℝ)
  · exact Real.hasDerivAt_sin s
  · exact Real.hasDerivAt_cos s
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_const s (0 : ℝ)
  · convert hcos3 using 1; ring
  · exact hsin3.fun_neg
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hsin3
  · convert hcos3 using 1; ring

theorem rotMat_continuous (i j : Fin 4) : Continuous (fun s => rotMat s i j) := by
  fin_cases i <;> fin_cases j <;> dsimp only <;> simp [rotMat] <;> fun_prop

/-! ### Part 2: Perturbation Vector Field in `z`- and `u`-Coordinates -/

/-- Rescaled nonlinear + damping + detuning perturbation `P(z)` from `paper.tex` eq. (2). -/
noncomputable def oscPert (z : Vec 4) : Vec 4 :=
  ![-(3 / 32) * z 0,
    -(3 / 32) * z 1 + (9 / 8) * z 2,
    -(3 / 32) * z 2 - (9 / 8) * z 1 + (z 1) ^ 3,
    -(3 / 32) * z 3]

/-- Full 4D resonant oscillator vector field `F_osc(ε, z) = K z + ε P(z)`. -/
noncomputable def oscField (ε : ℝ) (z : Vec 4) : Vec 4 :=
  Kmat.mulVec z + ε • oscPert z

/-- Perturbation conjugated into modal coordinates: `g_u(u) = Uᵀ P(U u)`. -/
noncomputable def uPert (u : Vec 4) : Vec 4 :=
  Umat.transpose.mulVec (oscPert (Umat.mulVec u))

/-- Modal vector field `F_u(ε, u) = K_u u + ε g_u(u)`. -/
noncomputable def uField (ε : ℝ) (u : Vec 4) : Vec 4 :=
  KuMat.mulVec u + ε • uPert u

theorem uField_conj (ε : ℝ) (u : Vec 4) :
    Umat.mulVec (uField ε u) = oscField ε (Umat.mulVec u) := by
  simp only [uField, oscField, uPert, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Kmat_mul_Umat, Umat_mul_transpose, Matrix.one_mulVec]

/-! ### Part 3: Exact Elementary Fourier Integrals on `[0, 2π]` -/

/-- For any `q : ℝ → ℝ`, `∫₀^{2π} sin(s) * q(cos(s)) ds = 0` by `s ↦ 2π - s`. -/
theorem integral_sin_mul_comp_cos_eq_zero (q : ℝ → ℝ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin s * q (Real.cos s) = 0 := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun s => Real.sin s * q (Real.cos s)) (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  have hneg : (∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin (2 * Real.pi - s) * q (Real.cos (2 * Real.pi - s))) =
      -(∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin s * q (Real.cos s)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [Real.sin_two_pi_sub, Real.cos_two_pi_sub]
    ring
  simp only [sub_zero, sub_self] at hsub
  linarith

/-- Recurrence `∫₀^{2π} cos^{n+2}(s) ds = ((n + 1) / (n + 2)) * ∫₀^{2π} cos^n(s) ds`. -/
theorem integral_cos_pow_succ_succ (n : ℕ) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s ^ (n + 2)) =
      ((n + 1 : ℝ) / (n + 2 : ℝ)) * (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s ^ n) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => Real.cos t ^ (n + 1) * Real.sin t)
        (((n + 2 : ℝ) * Real.cos s ^ (n + 2)) - ((n + 1 : ℝ) * Real.cos s ^ n)) s := fun s _ => by
    have h1 : HasDerivAt (fun t => Real.cos t ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * Real.cos s ^ n * (-Real.sin s)) s :=
      (Real.hasDerivAt_cos s).pow (n + 1)
    have h2 := h1.mul (Real.hasDerivAt_sin s)
    have hval : ((n + 1 : ℕ) : ℝ) * Real.cos s ^ n * (-Real.sin s) * Real.sin s +
        Real.cos s ^ (n + 1) * Real.cos s =
        (n + 2 : ℝ) * Real.cos s ^ (n + 2) - (n + 1 : ℝ) * Real.cos s ^ n := by
      have hsc : Real.sin s ^ 2 = 1 - Real.cos s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
      have hp1 : Real.cos s ^ (n + 1) = Real.cos s ^ n * Real.cos s := pow_succ (Real.cos s) n
      have hp2 : Real.cos s ^ (n + 2) = Real.cos s ^ n * Real.cos s ^ 2 := by
        rw [pow_succ, pow_succ]; ring
      rw [hp1, hp2]
      push_cast
      calc ((n : ℝ) + 1) * Real.cos s ^ n * -Real.sin s * Real.sin s +
            Real.cos s ^ n * Real.cos s * Real.cos s
          = -((n : ℝ) + 1) * Real.cos s ^ n * Real.sin s ^ 2 +
            Real.cos s ^ n * Real.cos s ^ 2 := by ring
        _ = -((n : ℝ) + 1) * Real.cos s ^ n * (1 - Real.cos s ^ 2) +
            Real.cos s ^ n * Real.cos s ^ 2 := by rw [hsc]
        _ = ((n : ℝ) + 2) * (Real.cos s ^ n * Real.cos s ^ 2) -
            ((n : ℝ) + 1) * Real.cos s ^ n := by ring
    rwa [hval] at h2
  have h1_int : IntervalIntegrable (fun s => (n + 2 : ℝ) * Real.cos s ^ (n + 2))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.pow (n + 2))).intervalIntegrable 0 (2 * Real.pi)
  have h2_int : IntervalIntegrable (fun s => (n + 1 : ℝ) * Real.cos s ^ n)
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.pow n)).intervalIntegrable 0 (2 * Real.pi)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (h1_int.sub h2_int)
  simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_self] at hftc
  have hsplit : (∫ s in (0 : ℝ)..(2 * Real.pi),
        ((n + 2 : ℝ) * Real.cos s ^ (n + 2) - (n + 1 : ℝ) * Real.cos s ^ n)) =
      (n + 2 : ℝ) * (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s ^ (n + 2)) -
      (n + 1 : ℝ) * (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s ^ n) := by
    rw [intervalIntegral.integral_sub (μ := volume) h1_int h2_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit] at hftc
  have hne : (n + 2 : ℝ) ≠ 0 := by positivity
  field_simp [hne]
  linarith

theorem int_cos_0 : (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s ^ 0) = 2 * Real.pi := by
  simp

theorem int_cos_2 : (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s ^ 2) = 2 * Real.pi * (1 / 2) := by
  rw [integral_cos_pow_succ_succ 0, int_cos_0]; ring

theorem int_cos_4 : (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s ^ 4) = 2 * Real.pi * (3 / 8) := by
  rw [integral_cos_pow_succ_succ 2, int_cos_2]; ring

theorem int_cos_6 : (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s ^ 6) = 2 * Real.pi * (5 / 16) := by
  rw [integral_cos_pow_succ_succ 4, int_cos_4]; ring

theorem int_cos_8 : (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s ^ 8) = 2 * Real.pi * (35 / 128) := by
  rw [integral_cos_pow_succ_succ 6, int_cos_6]; ring

theorem int_cos_10 : (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s ^ 10) = 2 * Real.pi * (63 / 256) := by
  rw [integral_cos_pow_succ_succ 8, int_cos_8]; ring

theorem int_cos_12 : (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s ^ 12) = 2 * Real.pi * (231 / 1024) := by
  rw [integral_cos_pow_succ_succ 10, int_cos_10]; ring

/-- Master Fourier integral lemma: integrates any even degree-12 polynomial in `cos s` plus
`sin s * q(cos s)` over `[0, 2π]` in one call. -/
theorem integral_even_cos_add_sin_mul (a0 a2 a4 a6 a8 a10 a12 : ℝ) (q : ℝ → ℝ) (hq : Continuous q) :
    (∫ s in (0 : ℝ)..(2 * Real.pi),
      (a0 + a2 * Real.cos s ^ 2 + a4 * Real.cos s ^ 4 + a6 * Real.cos s ^ 6 +
        a8 * Real.cos s ^ 8 + a10 * Real.cos s ^ 10 + a12 * Real.cos s ^ 12 +
        Real.sin s * q (Real.cos s))) =
    2 * Real.pi * (a0 + (1 / 2) * a2 + (3 / 8) * a4 + (5 / 16) * a6 +
      (35 / 128) * a8 + (63 / 256) * a10 + (231 / 1024) * a12) := by
  have hi : ∀ (k : ℕ) (c : ℝ),
      IntervalIntegrable (fun s => c * Real.cos s ^ k) volume 0 (2 * Real.pi) := fun k c =>
    (continuous_const.mul (Real.continuous_cos.pow k)).intervalIntegrable 0 (2 * Real.pi)
  have hq_int : IntervalIntegrable (fun s => Real.sin s * q (Real.cos s)) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.mul (hq.comp Real.continuous_cos)).intervalIntegrable 0 (2 * Real.pi)
  have hsum_int : ∀ (f g : ℝ → ℝ),
      IntervalIntegrable f volume 0 (2 * Real.pi) →
      IntervalIntegrable g volume 0 (2 * Real.pi) →
      IntervalIntegrable (fun s => f s + g s) volume 0 (2 * Real.pi) := fun _ _ hf hg => hf.add hg
  rw [intervalIntegral.integral_add
      (hsum_int _ _ (hsum_int _ _ (hsum_int _ _ (hsum_int _ _ (hsum_int _ _ (hsum_int _ _
        intervalIntegrable_const (hi 2 a2)) (hi 4 a4)) (hi 6 a6)) (hi 8 a8)) (hi 10 a10)) (hi 12 a12))
      hq_int,
    integral_sin_mul_comp_cos_eq_zero q, add_zero]
  rw [intervalIntegral.integral_add
      (hsum_int _ _ (hsum_int _ _ (hsum_int _ _ (hsum_int _ _ (hsum_int _ _
        intervalIntegrable_const (hi 2 a2)) (hi 4 a4)) (hi 6 a6)) (hi 8 a8)) (hi 10 a10)) (hi 12 a12),
    intervalIntegral.integral_add
      (hsum_int _ _ (hsum_int _ _ (hsum_int _ _ (hsum_int _ _
        intervalIntegrable_const (hi 2 a2)) (hi 4 a4)) (hi 6 a6)) (hi 8 a8)) (hi 10 a10),
    intervalIntegral.integral_add
      (hsum_int _ _ (hsum_int _ _ (hsum_int _ _
        intervalIntegrable_const (hi 2 a2)) (hi 4 a4)) (hi 6 a6)) (hi 8 a8),
    intervalIntegral.integral_add
      (hsum_int _ _ (hsum_int _ _ intervalIntegrable_const (hi 2 a2)) (hi 4 a4)) (hi 6 a6),
    intervalIntegral.integral_add
      (hsum_int _ _ intervalIntegrable_const (hi 2 a2)) (hi 4 a4),
    intervalIntegral.integral_add intervalIntegrable_const (hi 2 a2)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul, int_cos_2, int_cos_4, int_cos_6, int_cos_8,
    int_cos_10, int_cos_12]
  ring

private theorem sin_three_mul_eq (s : ℝ) :
    Real.sin (3 * s) = Real.sin s * (4 * Real.cos s ^ 2 - 1) := by
  rw [Real.sin_three_mul]
  have hsc : Real.sin s ^ 2 = 1 - Real.cos s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
  calc 3 * Real.sin s - 4 * Real.sin s ^ 3
      = Real.sin s * (3 - 4 * Real.sin s ^ 2) := by ring
    _ = Real.sin s * (3 - 4 * (1 - Real.cos s ^ 2)) := by rw [hsc]
    _ = Real.sin s * (4 * Real.cos s ^ 2 - 1) := by ring

/-- Degree-2 cross-frequency orthogonality integrals (`cos s * cos 3s`, `sin s * sin 3s`, etc.). -/
theorem int_cos1_cos3 :
    (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s * Real.cos (3 * s)) = 0 := by
  have heq : (fun s => Real.cos s * Real.cos (3 * s)) = fun s =>
      (0 : ℝ) + (-3) * Real.cos s ^ 2 + 4 * Real.cos s ^ 4 + 0 * Real.cos s ^ 6 +
      0 * Real.cos s ^ 8 + 0 * Real.cos s ^ 10 + 0 * Real.cos s ^ 12 + Real.sin s * (0 : ℝ) := by
    funext s; rw [Real.cos_three_mul]; ring
  rw [heq, integral_even_cos_add_sin_mul _ _ _ _ _ _ _ (fun _ => 0) continuous_const]
  ring

theorem int_sin1_sin3 :
    (∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin s * Real.sin (3 * s)) = 0 := by
  have heq : (fun s => Real.sin s * Real.sin (3 * s)) = fun s =>
      (-1 : ℝ) + 5 * Real.cos s ^ 2 + (-4) * Real.cos s ^ 4 + 0 * Real.cos s ^ 6 +
      0 * Real.cos s ^ 8 + 0 * Real.cos s ^ 10 + 0 * Real.cos s ^ 12 + Real.sin s * (0 : ℝ) := by
    funext s; rw [sin_three_mul_eq]; have h := Real.sin_sq_add_cos_sq s; nlinarith
  rw [heq, integral_even_cos_add_sin_mul _ _ _ _ _ _ _ (fun _ => 0) continuous_const]
  ring

theorem int_cos1_sin3 :
    (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s * Real.sin (3 * s)) = 0 := by
  have heq : (fun s => Real.cos s * Real.sin (3 * s)) =
      fun s => Real.sin s * (Real.cos s * (4 * Real.cos s ^ 2 - 1)) := by
    funext s; rw [sin_three_mul_eq]; ring
  rw [heq]
  exact integral_sin_mul_comp_cos_eq_zero (fun c => c * (4 * c ^ 2 - 1))

theorem int_sin1_cos3 :
    (∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin s * Real.cos (3 * s)) = 0 := by
  have heq : (fun s => Real.sin s * Real.cos (3 * s)) =
      fun s => Real.sin s * (4 * Real.cos s ^ 3 - 3 * Real.cos s) := by
    funext s; rw [Real.cos_three_mul]
  rw [heq]
  exact integral_sin_mul_comp_cos_eq_zero (fun c => 4 * c ^ 3 - 3 * c)

/-! ### Part 4: Exact Cubic Fourier Integrals for `h(s) = A cos s + B sin s + C cos 3s + D sin 3s` -/

noncomputable def hTrig (A B C D s : ℝ) : ℝ :=
  A * Real.cos s + B * Real.sin s + C * Real.cos (3 * s) + D * Real.sin (3 * s)

private def Xpoly (A C c : ℝ) : ℝ := (A - 3 * C) * c + 4 * C * c ^ 3
private def Ypoly (B D c : ℝ) : ℝ := (B - D) + 4 * D * c ^ 2
private def Epoly (A B C D c : ℝ) : ℝ :=
  Xpoly A C c ^ 3 + 3 * Xpoly A C c * (1 - c ^ 2) * Ypoly B D c ^ 2
private def Opoly (A B C D c : ℝ) : ℝ :=
  3 * Xpoly A C c ^ 2 * Ypoly B D c + (1 - c ^ 2) * Ypoly B D c ^ 3

private theorem hTrig_cube (A B C D s : ℝ) :
    hTrig A B C D s ^ 3 =
      Epoly A B C D (Real.cos s) + Real.sin s * Opoly A B C D (Real.cos s) := by
  have h1 : hTrig A B C D s = Xpoly A C (Real.cos s) + Real.sin s * Ypoly B D (Real.cos s) := by
    simp only [hTrig, Xpoly, Ypoly, Real.cos_three_mul, sin_three_mul_eq]
    ring
  rw [h1]
  simp only [Epoly, Opoly]
  have hsc : Real.sin s ^ 2 = 1 - Real.cos s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
  calc (Xpoly A C (Real.cos s) + Real.sin s * Ypoly B D (Real.cos s)) ^ 3
      = Xpoly A C (Real.cos s) ^ 3 +
          3 * Xpoly A C (Real.cos s) * Real.sin s ^ 2 * Ypoly B D (Real.cos s) ^ 2 +
          Real.sin s * (3 * Xpoly A C (Real.cos s) ^ 2 * Ypoly B D (Real.cos s) +
            Real.sin s ^ 2 * Ypoly B D (Real.cos s) ^ 3) := by ring
    _ = _ := by rw [hsc]

theorem int_hTrig_cube_sin1 (A B C D : ℝ) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), hTrig A B C D s ^ 3 * Real.sin s) =
      2 * Real.pi * ((3 / 4) * B * D ^ 2 + (3 / 4) * B * C ^ 2 - (3 / 8) * B ^ 2 * D +
        (3 / 8) * B ^ 3 - (3 / 4) * A * B * C + (3 / 8) * A ^ 2 * D + (3 / 8) * A ^ 2 * B) := by
  let a0 := -D ^ 3 + 3 * B * D ^ 2 - 3 * B ^ 2 * D + B ^ 3
  let a2 := 14 * D ^ 3 - 27 * C ^ 2 * D - 30 * B * D ^ 2 + 27 * B * C ^ 2 + 18 * B ^ 2 * D -
    2 * B ^ 3 + 18 * A * C * D - 18 * A * B * C - 3 * A ^ 2 * D + 3 * A ^ 2 * B
  let a4 := -73 * D ^ 3 + 207 * C ^ 2 * D + 99 * B * D ^ 2 - 99 * B * C ^ 2 - 27 * B ^ 2 * D +
    B ^ 3 - 114 * A * C * D + 42 * A * B * C + 15 * A ^ 2 * D - 3 * A ^ 2 * B
  let a6 := 172 * D ^ 3 - 516 * C ^ 2 * D - 120 * B * D ^ 2 + 120 * B * C ^ 2 + 12 * B ^ 2 * D +
    192 * A * C * D - 24 * A * B * C - 12 * A ^ 2 * D
  let a8 := -176 * D ^ 3 + 528 * C ^ 2 * D + 48 * B * D ^ 2 - 48 * B * C ^ 2 - 96 * A * C * D
  let a10 := 64 * D ^ 3 - 192 * C ^ 2 * D
  have heq : (fun s => hTrig A B C D s ^ 3 * Real.sin s) = fun s =>
      a0 + a2 * Real.cos s ^ 2 + a4 * Real.cos s ^ 4 + a6 * Real.cos s ^ 6 +
        a8 * Real.cos s ^ 8 + a10 * Real.cos s ^ 10 + 0 * Real.cos s ^ 12 +
        Real.sin s * Epoly A B C D (Real.cos s) := by
    funext s
    rw [hTrig_cube]
    have hsc : Real.sin s ^ 2 = 1 - Real.cos s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
    have h1 : (Epoly A B C D (Real.cos s) + Real.sin s * Opoly A B C D (Real.cos s)) * Real.sin s =
        (1 - Real.cos s ^ 2) * Opoly A B C D (Real.cos s) +
        Real.sin s * Epoly A B C D (Real.cos s) := by
      calc (Epoly A B C D (Real.cos s) + Real.sin s * Opoly A B C D (Real.cos s)) * Real.sin s
          = Real.sin s ^ 2 * Opoly A B C D (Real.cos s) +
              Real.sin s * Epoly A B C D (Real.cos s) := by ring
        _ = _ := by rw [hsc]
    rw [h1]
    congr 1
    simp only [Opoly, Xpoly, Ypoly, a0, a2, a4, a6, a8, a10]
    ring
  rw [heq, integral_even_cos_add_sin_mul a0 a2 a4 a6 a8 a10 0 (Epoly A B C D) (by
    unfold Epoly Xpoly Ypoly; fun_prop)]
  simp only [a0, a2, a4, a6, a8, a10]
  ring

theorem int_hTrig_cube_cos1 (A B C D : ℝ) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), hTrig A B C D s ^ 3 * Real.cos s) =
      2 * Real.pi * (-(3 / 8) * B ^ 2 * C + (3 / 4) * A * D ^ 2 + (3 / 4) * A * C ^ 2 +
        (3 / 4) * A * B * D + (3 / 8) * A * B ^ 2 + (3 / 8) * A ^ 2 * C + (3 / 8) * A ^ 3) := by
  let a2 := -9 * C * D ^ 2 + 18 * B * C * D - 9 * B ^ 2 * C + 3 * A * D ^ 2 -
    6 * A * B * D + 3 * A * B ^ 2
  let a4 := 93 * C * D ^ 2 - 27 * C ^ 3 - 114 * B * C * D + 21 * B ^ 2 * C -
    27 * A * D ^ 2 + 27 * A * C ^ 2 + 30 * A * B * D - 3 * A * B ^ 2 - 9 * A ^ 2 * C + A ^ 3
  let a6 := -324 * C * D ^ 2 + 108 * C ^ 3 + 192 * B * C * D - 12 * B ^ 2 * C +
    72 * A * D ^ 2 - 72 * A * C ^ 2 - 24 * A * B * D + 12 * A ^ 2 * C
  let a8 := 432 * C * D ^ 2 - 144 * C ^ 3 - 96 * B * C * D - 48 * A * D ^ 2 + 48 * A * C ^ 2
  let a10 := -192 * C * D ^ 2 + 64 * C ^ 3
  have heq : (fun s => hTrig A B C D s ^ 3 * Real.cos s) = fun s =>
      0 + a2 * Real.cos s ^ 2 + a4 * Real.cos s ^ 4 + a6 * Real.cos s ^ 6 +
        a8 * Real.cos s ^ 8 + a10 * Real.cos s ^ 10 + 0 * Real.cos s ^ 12 +
        Real.sin s * (Real.cos s * Opoly A B C D (Real.cos s)) := by
    funext s
    rw [hTrig_cube]
    have h1 : (Epoly A B C D (Real.cos s) + Real.sin s * Opoly A B C D (Real.cos s)) * Real.cos s =
        Real.cos s * Epoly A B C D (Real.cos s) +
        Real.sin s * (Real.cos s * Opoly A B C D (Real.cos s)) := by ring
    rw [h1]
    congr 1
    simp only [Epoly, Xpoly, Ypoly, a2, a4, a6, a8, a10]
    ring
  rw [heq, integral_even_cos_add_sin_mul 0 a2 a4 a6 a8 a10 0 (fun c => c * Opoly A B C D c) (by
    unfold Opoly Xpoly Ypoly; fun_prop)]
  simp only [a2, a4, a6, a8, a10]
  ring

theorem int_hTrig_cube_sin3 (A B C D : ℝ) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), hTrig A B C D s ^ 3 * Real.sin (3 * s)) =
      2 * Real.pi * ((3 / 8) * D ^ 3 + (3 / 8) * C ^ 2 * D + (3 / 4) * B ^ 2 * D -
        (1 / 8) * B ^ 3 + (3 / 4) * A ^ 2 * D + (3 / 8) * A ^ 2 * B) := by
  let a0 := D ^ 3 - 3 * B * D ^ 2 + 3 * B ^ 2 * D - B ^ 3
  let a2 := -18 * D ^ 3 + 27 * C ^ 2 * D + 42 * B * D ^ 2 - 27 * B * C ^ 2 - 30 * B ^ 2 * D +
    6 * B ^ 3 - 18 * A * C * D + 18 * A * B * C + 3 * A ^ 2 * D - 3 * A ^ 2 * B
  let a4 := 129 * D ^ 3 - 315 * C ^ 2 * D - 219 * B * D ^ 2 + 207 * B * C ^ 2 + 99 * B ^ 2 * D -
    9 * B ^ 3 + 186 * A * C * D - 114 * A * B * C - 27 * A ^ 2 * D + 15 * A ^ 2 * B
  let a6 := -464 * D ^ 3 + 1344 * C ^ 2 * D + 516 * B * D ^ 2 - 516 * B * C ^ 2 -
    120 * B ^ 2 * D + 4 * B ^ 3 - 648 * A * C * D + 192 * A * B * C + 72 * A ^ 2 * D -
    12 * A ^ 2 * B
  let a8 := 864 * D ^ 3 - 2592 * C ^ 2 * D - 528 * B * D ^ 2 + 528 * B * C ^ 2 +
    48 * B ^ 2 * D + 864 * A * C * D - 96 * A * B * C - 48 * A ^ 2 * D
  let a10 := -768 * D ^ 3 + 2304 * C ^ 2 * D + 192 * B * D ^ 2 - 192 * B * C ^ 2 - 384 * A * C * D
  let a12 := 256 * D ^ 3 - 768 * C ^ 2 * D
  have heq : (fun s => hTrig A B C D s ^ 3 * Real.sin (3 * s)) = fun s =>
      a0 + a2 * Real.cos s ^ 2 + a4 * Real.cos s ^ 4 + a6 * Real.cos s ^ 6 +
        a8 * Real.cos s ^ 8 + a10 * Real.cos s ^ 10 + a12 * Real.cos s ^ 12 +
        Real.sin s * ((4 * Real.cos s ^ 2 - 1) * Epoly A B C D (Real.cos s)) := by
    funext s
    rw [hTrig_cube, sin_three_mul_eq]
    have hsc : Real.sin s ^ 2 = 1 - Real.cos s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
    have h1 : (Epoly A B C D (Real.cos s) + Real.sin s * Opoly A B C D (Real.cos s)) *
        (Real.sin s * (4 * Real.cos s ^ 2 - 1)) =
        (1 - Real.cos s ^ 2) * (4 * Real.cos s ^ 2 - 1) * Opoly A B C D (Real.cos s) +
        Real.sin s * ((4 * Real.cos s ^ 2 - 1) * Epoly A B C D (Real.cos s)) := by
      calc _ = Real.sin s ^ 2 * (4 * Real.cos s ^ 2 - 1) * Opoly A B C D (Real.cos s) +
                Real.sin s * ((4 * Real.cos s ^ 2 - 1) * Epoly A B C D (Real.cos s)) := by ring
        _ = _ := by rw [hsc]
    rw [h1]
    congr 1
    simp only [Opoly, Xpoly, Ypoly, a0, a2, a4, a6, a8, a10, a12]
    ring
  rw [heq, integral_even_cos_add_sin_mul a0 a2 a4 a6 a8 a10 a12
    (fun c => (4 * c ^ 2 - 1) * Epoly A B C D c) (by unfold Epoly Xpoly Ypoly; fun_prop)]
  simp only [a0, a2, a4, a6, a8, a10, a12]
  ring

theorem int_hTrig_cube_cos3 (A B C D : ℝ) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), hTrig A B C D s ^ 3 * Real.cos (3 * s)) =
      2 * Real.pi * ((3 / 8) * C * D ^ 2 + (3 / 8) * C ^ 3 + (3 / 4) * B ^ 2 * C -
        (3 / 8) * A * B ^ 2 + (3 / 4) * A ^ 2 * C + (1 / 8) * A ^ 3) := by
  let a2 := 27 * C * D ^ 2 - 54 * B * C * D + 27 * B ^ 2 * C - 9 * A * D ^ 2 +
    18 * A * B * D - 9 * A * B ^ 2
  let a4 := -315 * C * D ^ 2 + 81 * C ^ 3 + 414 * B * C * D - 99 * B ^ 2 * C +
    93 * A * D ^ 2 - 81 * A * C ^ 2 - 114 * A * B * D + 21 * A * B ^ 2 + 27 * A ^ 2 * C - 3 * A ^ 3
  let a6 := 1344 * C * D ^ 2 - 432 * C ^ 3 - 1032 * B * C * D + 120 * B ^ 2 * C -
    324 * A * D ^ 2 + 324 * A * C ^ 2 + 192 * A * B * D - 12 * A * B ^ 2 - 72 * A ^ 2 * C + 4 * A ^ 3
  let a8 := -2592 * C * D ^ 2 + 864 * C ^ 3 + 1056 * B * C * D - 48 * B ^ 2 * C +
    432 * A * D ^ 2 - 432 * A * C ^ 2 - 96 * A * B * D + 48 * A ^ 2 * C
  let a10 := 2304 * C * D ^ 2 - 768 * C ^ 3 - 384 * B * C * D - 192 * A * D ^ 2 + 192 * A * C ^ 2
  let a12 := -768 * C * D ^ 2 + 256 * C ^ 3
  have heq : (fun s => hTrig A B C D s ^ 3 * Real.cos (3 * s)) = fun s =>
      0 + a2 * Real.cos s ^ 2 + a4 * Real.cos s ^ 4 + a6 * Real.cos s ^ 6 +
        a8 * Real.cos s ^ 8 + a10 * Real.cos s ^ 10 + a12 * Real.cos s ^ 12 +
        Real.sin s * ((4 * Real.cos s ^ 3 - 3 * Real.cos s) * Opoly A B C D (Real.cos s)) := by
    funext s
    rw [hTrig_cube, Real.cos_three_mul]
    have h1 : (Epoly A B C D (Real.cos s) + Real.sin s * Opoly A B C D (Real.cos s)) *
        (4 * Real.cos s ^ 3 - 3 * Real.cos s) =
        (4 * Real.cos s ^ 3 - 3 * Real.cos s) * Epoly A B C D (Real.cos s) +
        Real.sin s * ((4 * Real.cos s ^ 3 - 3 * Real.cos s) * Opoly A B C D (Real.cos s)) := by
      ring
    rw [h1]
    congr 1
    simp only [Epoly, Xpoly, Ypoly, a2, a4, a6, a8, a10, a12]
    ring
  rw [heq, integral_even_cos_add_sin_mul 0 a2 a4 a6 a8 a10 a12
    (fun c => (4 * c ^ 3 - 3 * c) * Opoly A B C D c) (by unfold Opoly Xpoly Ypoly; fun_prop)]
  simp only [a2, a4, a6, a8, a10, a12]
  ring

/-! ### Part 5: Exact Averaged Vector Field `Favg` and Integral Identity -/

/-- Exact averaged displacement `F_avg(τ, u) = ∫₀^{2π} R(-s)(τ K_u R(s) u + g_u(R(s) u)) ds`. -/
noncomputable def Favg (τ : ℝ) (u : Vec 4) : Vec 4 :=
  let s3 := Real.sqrt 3
  let u0 := u 0; let u1 := u 1; let u2 := u 2; let u3 := u 3
  (2 * Real.pi) • ![
    -(3 / 32) * u0 + (9 / 32) * u1 - τ * u1
      - (9 / 64) * u1 * (u2 ^ 2 + u3 ^ 2) - (3 / 128) * u1 * (u0 ^ 2 + u1 ^ 2)
      + (3 / 128) * s3 * (u1 ^ 2 * u3 - u0 ^ 2 * u3 + 2 * u0 * u1 * u2),
    -(9 / 32) * u0 - (3 / 32) * u1 + τ * u0
      + (9 / 64) * u0 * (u2 ^ 2 + u3 ^ 2) + (3 / 128) * u0 * (u0 ^ 2 + u1 ^ 2)
      + (3 / 128) * s3 * (u0 ^ 2 * u2 - u1 ^ 2 * u2 + 2 * u0 * u1 * u3),
    -(3 / 32) * u2 - (27 / 32) * u3 - 3 * τ * u3
      + (27 / 128) * u3 * (u2 ^ 2 + u3 ^ 2) + (9 / 64) * u3 * (u0 ^ 2 + u1 ^ 2)
      + (1 / 128) * s3 * (3 * u0 ^ 2 * u1 - u1 ^ 3),
    (27 / 32) * u2 - (3 / 32) * u3 + 3 * τ * u2
      - (27 / 128) * u2 * (u2 ^ 2 + u3 ^ 2) - (9 / 64) * u2 * (u0 ^ 2 + u1 ^ 2)
      + (1 / 128) * s3 * (3 * u0 * u1 ^ 2 - u0 ^ 3)
  ]

/-- Exact integral of the variation-of-constants integrand at `ε = 0` equals `Favg τ u`. -/
theorem integral_avg_eq (τ : ℝ) (u : Vec 4) :
    (∫ s in (0 : ℝ)..(2 * Real.pi),
      (rotMat (-s)).mulVec (τ • KuMat.mulVec ((rotMat s).mulVec u) +
        uPert ((rotMat s).mulVec u))) = Favg τ u := by
  let A : ℝ := u 0 / 2
  let B : ℝ := -u 1 / 2
  let C : ℝ := Real.sqrt 3 * u 2 / 2
  let D : ℝ := -Real.sqrt 3 * u 3 / 2
  have hcont_all : Continuous (fun s : ℝ =>
      (rotMat (-s)).mulVec (τ • KuMat.mulVec ((rotMat s).mulVec u) +
        uPert ((rotMat s).mulVec u))) := by
    rw [continuous_pi_iff]
    intro i
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      uPert, oscPert, Umat, KuMat, rotMat, Fin.sum_univ_four]
    fin_cases i <;> fun_prop
  funext i
  change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)
      (∫ s in (0 : ℝ)..(2 * Real.pi),
        (rotMat (-s)).mulVec (τ • KuMat.mulVec ((rotMat s).mulVec u) +
          uPert ((rotMat s).mulVec u))) = Favg τ u i
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)
    (hcont_all.intervalIntegrable 0 (2 * Real.pi))]
  change (∫ s in (0 : ℝ)..(2 * Real.pi),
      ((rotMat (-s)).mulVec (τ • KuMat.mulVec ((rotMat s).mulVec u) +
        uPert ((rotMat s).mulVec u))) i) = Favg τ u i
  -- Decompose integrand coordinate `i` into constant + cross-frequency linear + cubic * trig
  have hlin_int : ∀ c1 c2 c3 c4 : ℝ,
      (∫ s in (0 : ℝ)..(2 * Real.pi),
        (c1 * (Real.cos s * Real.cos (3 * s)) + c2 * (Real.sin s * Real.sin (3 * s)) +
          c3 * (Real.cos s * Real.sin (3 * s)) + c4 * (Real.sin s * Real.cos (3 * s)))) = 0 := by
    intro c1 c2 c3 c4
    have h1 : IntervalIntegrable (fun s => c1 * (Real.cos s * Real.cos (3 * s))) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_cos.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun s => c2 * (Real.sin s * Real.sin (3 * s))) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_sin.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have h3 : IntervalIntegrable (fun s => c3 * (Real.cos s * Real.sin (3 * s))) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_cos.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have h4 : IntervalIntegrable (fun s => c4 * (Real.sin s * Real.cos (3 * s))) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_sin.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((h1.add h2).add h3) h4,
      intervalIntegral.integral_add (h1.add h2) h3,
      intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      int_cos1_cos3, int_sin1_sin3, int_cos1_sin3, int_sin1_cos3]
    ring
  have hh_cont : Continuous (fun s => hTrig A B C D s ^ 3) := by
    unfold hTrig; fun_prop
  have hz1 : ∀ s : ℝ, (Umat.mulVec ((rotMat s).mulVec u)) 1 = hTrig A B C D s := by
    intro s
    simp only [Matrix.mulVec, dotProduct, Umat, rotMat, hTrig, Fin.sum_univ_four,
      A, B, C, D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hs3_4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [sq_sqrt3]; norm_num
  fin_cases i
  · -- Coordinate 0
    change (∫ s in (0 : ℝ)..(2 * Real.pi),
      ((rotMat (-s)).mulVec (τ • KuMat.mulVec ((rotMat s).mulVec u) +
        uPert ((rotMat s).mulVec u))) 0) = Favg τ u 0
    set const0 : ℝ := -(3 / 32) * u 0 + (9 / 32) * u 1 - τ * u 1
    set c1 : ℝ := -(9 * Real.sqrt 3 / 32) * u 3
    set c2 : ℝ := (9 * Real.sqrt 3 / 32) * u 3
    set c3 : ℝ := -(9 * Real.sqrt 3 / 32) * u 2
    set c4 : ℝ := -(9 * Real.sqrt 3 / 32) * u 2
    have hpt : ∀ s : ℝ,
        ((rotMat (-s)).mulVec (τ • KuMat.mulVec ((rotMat s).mulVec u) +
          uPert ((rotMat s).mulVec u))) 0 =
        const0 +
        (c1 * (Real.cos s * Real.cos (3 * s)) + c2 * (Real.sin s * Real.sin (3 * s)) +
          c3 * (Real.cos s * Real.sin (3 * s)) + c4 * (Real.sin s * Real.cos (3 * s))) +
        (1 / 2) * (hTrig A B C D s ^ 3 * Real.sin s) := by
      intro s
      have h3neg : 3 * -s = -(3 * s) := by ring
      have hcs1 : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
      simp only [uPert, oscPert]
      rw [show (Umat.mulVec ((rotMat s).mulVec u)) 1 ^ 3 = hTrig A B C D s ^ 3 by rw [hz1 s]]
      generalize hTrig A B C D s ^ 3 = H
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_four, Matrix.transpose_apply]
      simp only [Umat, KuMat, rotMat, h3neg, Real.cos_neg, Real.sin_neg,
        const0, c1, c2, c3, c4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      generalize Real.cos (3 * s) = cc3
      generalize Real.sin (3 * s) = ss3
      ring_nf; simp only [hcs1, sq_sqrt3]; ring
    simp_rw [hpt]
    have hi_lin : IntervalIntegrable (fun s =>
        c1 * (Real.cos s * Real.cos (3 * s)) + c2 * (Real.sin s * Real.sin (3 * s)) +
          c3 * (Real.cos s * Real.sin (3 * s)) + c4 * (Real.sin s * Real.cos (3 * s)))
        volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi_cub : IntervalIntegrable (fun s => (1 / 2) * (hTrig A B C D s ^ 3 * Real.sin s))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hh_cont.mul Real.continuous_sin)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add hi_lin) hi_cub,
      intervalIntegral.integral_add intervalIntegrable_const hi_lin,
      hlin_int, add_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul, int_hTrig_cube_sin1]
    simp only [Favg, const0, A, B, C, D, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    ring_nf; simp only [sq_sqrt3]; ring
  · -- Coordinate 1
    change (∫ s in (0 : ℝ)..(2 * Real.pi),
      ((rotMat (-s)).mulVec (τ • KuMat.mulVec ((rotMat s).mulVec u) +
        uPert ((rotMat s).mulVec u))) 1) = Favg τ u 1
    set const1 : ℝ := -(9 / 32) * u 0 - (3 / 32) * u 1 + τ * u 0
    set c1 : ℝ := -(9 * Real.sqrt 3 / 32) * u 2
    set c2 : ℝ := (9 * Real.sqrt 3 / 32) * u 2
    set c3 : ℝ := (9 * Real.sqrt 3 / 32) * u 3
    set c4 : ℝ := (9 * Real.sqrt 3 / 32) * u 3
    have hpt : ∀ s : ℝ,
        ((rotMat (-s)).mulVec (τ • KuMat.mulVec ((rotMat s).mulVec u) +
          uPert ((rotMat s).mulVec u))) 1 =
        const1 +
        (c1 * (Real.cos s * Real.cos (3 * s)) + c2 * (Real.sin s * Real.sin (3 * s)) +
          c3 * (Real.cos s * Real.sin (3 * s)) + c4 * (Real.sin s * Real.cos (3 * s))) +
        (1 / 2) * (hTrig A B C D s ^ 3 * Real.cos s) := by
      intro s
      have h3neg : 3 * -s = -(3 * s) := by ring
      have hcs1 : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
      simp only [uPert, oscPert]
      rw [show (Umat.mulVec ((rotMat s).mulVec u)) 1 ^ 3 = hTrig A B C D s ^ 3 by rw [hz1 s]]
      generalize hTrig A B C D s ^ 3 = H
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_four, Matrix.transpose_apply]
      simp only [Umat, KuMat, rotMat, h3neg, Real.cos_neg, Real.sin_neg,
        const1, c1, c2, c3, c4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      generalize Real.cos (3 * s) = cc3
      generalize Real.sin (3 * s) = ss3
      ring_nf; simp only [hcs1, sq_sqrt3]; ring
    simp_rw [hpt]
    have hi_lin : IntervalIntegrable (fun s =>
        c1 * (Real.cos s * Real.cos (3 * s)) + c2 * (Real.sin s * Real.sin (3 * s)) +
          c3 * (Real.cos s * Real.sin (3 * s)) + c4 * (Real.sin s * Real.cos (3 * s)))
        volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi_cub : IntervalIntegrable (fun s => (1 / 2) * (hTrig A B C D s ^ 3 * Real.cos s))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hh_cont.mul Real.continuous_cos)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add hi_lin) hi_cub,
      intervalIntegral.integral_add intervalIntegrable_const hi_lin,
      hlin_int, add_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul, int_hTrig_cube_cos1]
    simp only [Favg, const1, A, B, C, D, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    ring_nf; simp only [sq_sqrt3]; ring
  · -- Coordinate 2
    change (∫ s in (0 : ℝ)..(2 * Real.pi),
      ((rotMat (-s)).mulVec (τ • KuMat.mulVec ((rotMat s).mulVec u) +
        uPert ((rotMat s).mulVec u))) 2) = Favg τ u 2
    set const2 : ℝ := -(3 / 32) * u 2 - (27 / 32) * u 3 - 3 * τ * u 3
    set c1 : ℝ := (9 * Real.sqrt 3 / 32) * u 1
    set c2 : ℝ := -(9 * Real.sqrt 3 / 32) * u 1
    set c3 : ℝ := (9 * Real.sqrt 3 / 32) * u 0
    set c4 : ℝ := (9 * Real.sqrt 3 / 32) * u 0
    have hpt : ∀ s : ℝ,
        ((rotMat (-s)).mulVec (τ • KuMat.mulVec ((rotMat s).mulVec u) +
          uPert ((rotMat s).mulVec u))) 2 =
        const2 +
        (c1 * (Real.cos s * Real.cos (3 * s)) + c2 * (Real.sin s * Real.sin (3 * s)) +
          c3 * (Real.cos s * Real.sin (3 * s)) + c4 * (Real.sin s * Real.cos (3 * s))) +
        (-(Real.sqrt 3 / 2)) * (hTrig A B C D s ^ 3 * Real.sin (3 * s)) := by
      intro s
      have h3neg : 3 * -s = -(3 * s) := by ring
      have hcs3 : Real.cos (3 * s) ^ 2 = 1 - Real.sin (3 * s) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (3 * s)]
      simp only [uPert, oscPert]
      rw [show (Umat.mulVec ((rotMat s).mulVec u)) 1 ^ 3 = hTrig A B C D s ^ 3 by rw [hz1 s]]
      generalize hTrig A B C D s ^ 3 = H
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_four, Matrix.transpose_apply]
      simp only [Umat, KuMat, rotMat, h3neg, Real.cos_neg, Real.sin_neg,
        const2, c1, c2, c3, c4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      generalize Real.cos (3 * s) = cc3 at hcs3 ⊢
      generalize Real.sin (3 * s) = ss3 at hcs3 ⊢
      ring_nf; simp only [hcs3, sq_sqrt3]; ring
    simp_rw [hpt]
    have hi_lin : IntervalIntegrable (fun s =>
        c1 * (Real.cos s * Real.cos (3 * s)) + c2 * (Real.sin s * Real.sin (3 * s)) +
          c3 * (Real.cos s * Real.sin (3 * s)) + c4 * (Real.sin s * Real.cos (3 * s)))
        volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi_cub : IntervalIntegrable
        (fun s => (-(Real.sqrt 3 / 2)) * (hTrig A B C D s ^ 3 * Real.sin (3 * s)))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hh_cont.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add hi_lin) hi_cub,
      intervalIntegral.integral_add intervalIntegrable_const hi_lin,
      hlin_int, add_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul, int_hTrig_cube_sin3]
    simp only [Favg, const2, A, B, C, D, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring_nf; simp only [sq_sqrt3, hs3_4]; ring
  · -- Coordinate 3
    change (∫ s in (0 : ℝ)..(2 * Real.pi),
      ((rotMat (-s)).mulVec (τ • KuMat.mulVec ((rotMat s).mulVec u) +
        uPert ((rotMat s).mulVec u))) 3) = Favg τ u 3
    set const3 : ℝ := (27 / 32) * u 2 - (3 / 32) * u 3 + 3 * τ * u 2
    set c1 : ℝ := (9 * Real.sqrt 3 / 32) * u 0
    set c2 : ℝ := -(9 * Real.sqrt 3 / 32) * u 0
    set c3 : ℝ := -(9 * Real.sqrt 3 / 32) * u 1
    set c4 : ℝ := -(9 * Real.sqrt 3 / 32) * u 1
    have hpt : ∀ s : ℝ,
        ((rotMat (-s)).mulVec (τ • KuMat.mulVec ((rotMat s).mulVec u) +
          uPert ((rotMat s).mulVec u))) 3 =
        const3 +
        (c1 * (Real.cos s * Real.cos (3 * s)) + c2 * (Real.sin s * Real.sin (3 * s)) +
          c3 * (Real.cos s * Real.sin (3 * s)) + c4 * (Real.sin s * Real.cos (3 * s))) +
        (-(Real.sqrt 3 / 2)) * (hTrig A B C D s ^ 3 * Real.cos (3 * s)) := by
      intro s
      have h3neg : 3 * -s = -(3 * s) := by ring
      have hcs3 : Real.cos (3 * s) ^ 2 = 1 - Real.sin (3 * s) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (3 * s)]
      simp only [uPert, oscPert]
      rw [show (Umat.mulVec ((rotMat s).mulVec u)) 1 ^ 3 = hTrig A B C D s ^ 3 by rw [hz1 s]]
      generalize hTrig A B C D s ^ 3 = H
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_four, Matrix.transpose_apply]
      simp only [Umat, KuMat, rotMat, h3neg, Real.cos_neg, Real.sin_neg,
        const3, c1, c2, c3, c4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      generalize Real.cos (3 * s) = cc3 at hcs3 ⊢
      generalize Real.sin (3 * s) = ss3 at hcs3 ⊢
      ring_nf; simp only [hcs3, sq_sqrt3]; ring
    simp_rw [hpt]
    have hi_lin : IntervalIntegrable (fun s =>
        c1 * (Real.cos s * Real.cos (3 * s)) + c2 * (Real.sin s * Real.sin (3 * s)) +
          c3 * (Real.cos s * Real.sin (3 * s)) + c4 * (Real.sin s * Real.cos (3 * s)))
        volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi_cub : IntervalIntegrable
        (fun s => (-(Real.sqrt 3 / 2)) * (hTrig A B C D s ^ 3 * Real.cos (3 * s)))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hh_cont.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add hi_lin) hi_cub,
      intervalIntegral.integral_add intervalIntegrable_const hi_lin,
      hlin_int, add_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul, int_hTrig_cube_cos3]
    simp only [Favg, const3, A, B, C, D, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    ring_nf; simp only [sq_sqrt3, hs3_4]; ring

/-! ### Part 6: Fixed Point, Section Jacobian, and Rational Diagonalization of `B(0)` -/

/-- Exact averaged fixed point `uStar = (2, 0, 0, -2/√3)` on the section `H = {u₁ = 0}`. -/
noncomputable def uStar : Vec 4 := ![2, 0, 0, -2 / Real.sqrt 3]

/-- Section coordinates `yStar = (2, 0, -2/√3)` so that `Fin.insertNth 1 0 yStar = uStar`. -/
noncomputable def yStar : Vec 3 := ![2, 0, -2 / Real.sqrt 3]

theorem insertNth_one_zero_apply (y : Vec 3) :
    (1 : Fin 4).insertNth (α := fun _ => ℝ) 0 y 0 = y 0 ∧
    (1 : Fin 4).insertNth (α := fun _ => ℝ) 0 y 1 = 0 ∧
    (1 : Fin 4).insertNth (α := fun _ => ℝ) 0 y 2 = y 1 ∧
    (1 : Fin 4).insertNth (α := fun _ => ℝ) 0 y 3 = y 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (1 : Fin 4) (0 : ℝ) y 0
  · exact Fin.insertNth_apply_same (α := fun _ => ℝ) (1 : Fin 4) (0 : ℝ) y
  · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (1 : Fin 4) (0 : ℝ) y 1
  · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (1 : Fin 4) (0 : ℝ) y 2

theorem insertNth_yStar : (1 : Fin 4).insertNth (α := fun _ => ℝ) 0 yStar = uStar := by
  obtain ⟨h0, h1, h2, h3⟩ := insertNth_one_zero_apply yStar
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem Favg_uStar : Favg 0 uStar = 0 := by
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  funext i
  fin_cases i <;> dsimp only <;>
    simp [Favg, uStar] <;>
    field_simp [hs3_ne] <;>
    nlinarith [sq_sqrt3]

/-- Unperturbed modal velocity `K_u uStar = (0, 2, 2√3, 0)`. -/
theorem KuMat_mulVec_uStar :
    KuMat.mulVec uStar = ![0, 2, 2 * Real.sqrt 3, 0] := by
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  funext i
  fin_cases i <;> dsimp only <;>
    simp [KuMat, uStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  field_simp [hs3_ne]
  nlinarith [sq_sqrt3]

/-- Exact 4×4 derivative matrix `J_avg` of `(τ, y) ↦ Favg τ (Fin.insertNth 1 0 y)` at `(0, yStar)`. -/
noncomputable def FavgSectionDerivMat : Mat 4 :=
  let s3 := Real.sqrt 3
  (2 * Real.pi) •
    ![![0, 3 / 32, 0, -(3 / 32) * s3],
      ![2, 3 / 16, (3 / 32) * s3, -(3 / 8) * s3],
      ![2 * s3, -(3 / 8) * s3, -(3 / 32), 9 / 16],
      ![0, -(3 / 32) * s3, 0, -(3 / 32)]]

/-- Exact derivative matrix `J_avg` of `(τ, y) ↦ Favg τ (Fin.insertNth 1 0 y)` at `(0, yStar)`
represented as a linear map `(ℝ × Vec 3) →L[ℝ] Vec 4`. -/
noncomputable def FavgSectionDerivCLM : (ℝ × Vec 3) →L[ℝ] Vec 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => FavgSectionDerivMat.mulVec ![q.1, q.2 0, q.2 1, q.2 2]
      map_add' := fun x y => by
        have h : ![x.1 + y.1, (x.2 + y.2) 0, (x.2 + y.2) 1, (x.2 + y.2) 2] =
            ![x.1, x.2 0, x.2 1, x.2 2] + ![y.1, y.2 0, y.2 1, y.2 2] := by
          funext i; fin_cases i <;> rfl
        rw [Prod.fst_add, Prod.snd_add, h, Matrix.mulVec_add]
      map_smul' := fun c x => by
        have h : ![c * x.1, (c • x.2) 0, (c • x.2) 1, (c • x.2) 2] =
            c • ![x.1, x.2 0, x.2 1, x.2 2] := by
          funext i; fin_cases i <;> simp
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, h, Matrix.mulVec_smul] }

theorem FavgSectionDerivCLM_apply (q : ℝ × Vec 3) :
    FavgSectionDerivCLM q = FavgSectionDerivMat.mulVec ![q.1, q.2 0, q.2 1, q.2 2] := rfl

/-- Exact derivative `FavgSectionDerivCLM` of `(τ, y) ↦ Favg τ (Fin.insertNth 1 0 y)` at `(0, yStar)`. -/
theorem hasStrictFDerivAt_Favg_section :
    HasStrictFDerivAt (fun q : ℝ × Vec 3 => Favg q.1 ((1 : Fin 4).insertNth (α := fun _ => ℝ) 0 q.2))
      FavgSectionDerivCLM (0, yStar) := by
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hinv_s3 : (Real.sqrt 3)⁻¹ = Real.sqrt 3 / 3 := by
    field_simp [hs3_ne]
    linarith [sq_sqrt3]
  -- Prove coordinatewise via `hasStrictFDerivAt_pi`
  have hpi : FavgSectionDerivCLM = ContinuousLinearMap.pi fun i : Fin 4 =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp FavgSectionDerivCLM := by
    ext q i <;> rfl
  rw [hpi, hasStrictFDerivAt_pi]
  intro i
  -- Coordinate projections on `ℝ × Vec 3`
  let pτ : (ℝ × Vec 3) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Vec 3)
  let py0 : (ℝ × Vec 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ ℝ (Vec 3))
  let py1 : (ℝ × Vec 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).comp
      (ContinuousLinearMap.snd ℝ ℝ (Vec 3))
  let py2 : (ℝ × Vec 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp
      (ContinuousLinearMap.snd ℝ ℝ (Vec 3))
  have hτ : HasStrictFDerivAt (fun q : ℝ × Vec 3 => q.1) pτ (0, yStar) := pτ.hasStrictFDerivAt
  have hy0 : HasStrictFDerivAt (fun q : ℝ × Vec 3 => q.2 0) py0 (0, yStar) := py0.hasStrictFDerivAt
  have hy1 : HasStrictFDerivAt (fun q : ℝ × Vec 3 => q.2 1) py1 (0, yStar) := py1.hasStrictFDerivAt
  have hy2 : HasStrictFDerivAt (fun q : ℝ × Vec 3 => q.2 2) py2 (0, yStar) := py2.hasStrictFDerivAt
  have hcoord : ∀ (f : ℝ × Vec 3 → ℝ) (df : (ℝ × Vec 3) →L[ℝ] ℝ),
      (fun q => Favg q.1 ((1 : Fin 4).insertNth (α := fun _ => ℝ) 0 q.2) i) = f →
      HasStrictFDerivAt f df (0, yStar) →
      (∀ d : ℝ × Vec 3, df d = FavgSectionDerivCLM d i) →
      HasStrictFDerivAt (fun q => Favg q.1 ((1 : Fin 4).insertNth (α := fun _ => ℝ) 0 q.2) i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp FavgSectionDerivCLM)
        (0, yStar) := by
    intro f df hfeq hdf hdeq
    have hclm : df = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
        FavgSectionDerivCLM := ContinuousLinearMap.ext fun d => hdeq d
    rw [hfeq, ← hclm]
    exact hdf
  have hproj_eval : ∀ d : ℝ × Vec 3,
      pτ d = d.1 ∧ py0 d = d.2 0 ∧ py1 d = d.2 1 ∧ py2 d = d.2 2 := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  fin_cases i
  · -- Coordinate 0: `2π * (-(3/32)*y0 - (3/128)*s3*y0^2*y2)`
    have hdf := (((hy0.const_mul (-(3 / 32))).sub
        (((hy0.pow 2).mul hy2).const_mul ((3 / 128) * Real.sqrt 3))).const_mul (2 * Real.pi))
    refine hcoord _ _ (by
      funext q
      obtain ⟨h0, _, h2, h3⟩ := insertNth_one_zero_apply q.2
      simp [Favg, h0, h2, h3]; ring) hdf fun d => ?_
    obtain ⟨_, hdy0, _, hdy2⟩ := hproj_eval d
    change _ = FavgSectionDerivCLM d 0
    rw [FavgSectionDerivCLM_apply]
    simp only [FavgSectionDerivMat, yStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Pi.smul_apply, smul_eq_mul, add_apply, sub_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      hdy0, hdy2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hs3_ne]
    ring_nf
  · -- Coordinate 1
    have hdf := (((((hy0.const_mul (-(9 / 32))).add (hτ.mul hy0)).add
        ((hy0.mul ((hy1.pow 2).add (hy2.pow 2))).const_mul (9 / 64))).add
        ((hy0.pow 3).const_mul (3 / 128))).add
        (((hy0.pow 2).mul hy1).const_mul ((3 / 128) * Real.sqrt 3))).const_mul (2 * Real.pi)
    refine hcoord _ _ (by
      funext q
      obtain ⟨h0, _, h2, h3⟩ := insertNth_one_zero_apply q.2
      simp [Favg, h0, h2, h3]; ring) hdf fun d => ?_
    obtain ⟨hdτ, hdy0, hdy1, hdy2⟩ := hproj_eval d
    change _ = FavgSectionDerivCLM d 1
    rw [FavgSectionDerivCLM_apply]
    simp only [FavgSectionDerivMat, yStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      hdτ, hdy0, hdy1, hdy2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    simp only [div_eq_mul_inv, hinv_s3]
    ring_nf; simp only [sq_sqrt3]; ring
  · -- Coordinate 2
    have hdf := (((((hy1.const_mul (-(3 / 32))).sub (hy2.const_mul (27 / 32))).sub
        ((hτ.mul hy2).const_mul 3)).add
        ((hy2.mul ((hy1.pow 2).add (hy2.pow 2))).const_mul (27 / 128))).add
        ((hy2.mul (hy0.pow 2)).const_mul (9 / 64))).const_mul (2 * Real.pi)
    refine hcoord _ _ (by
      funext q
      obtain ⟨h0, _, h2, h3⟩ := insertNth_one_zero_apply q.2
      simp [Favg, h0, h2, h3]; ring) hdf fun d => ?_
    obtain ⟨hdτ, hdy0, hdy1, hdy2⟩ := hproj_eval d
    change _ = FavgSectionDerivCLM d 2
    rw [FavgSectionDerivCLM_apply]
    simp only [FavgSectionDerivMat, yStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_apply, sub_apply, smul_apply, nsmul_eq_mul,
      Nat.cast_ofNat, hdτ, hdy0, hdy1, hdy2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    simp only [div_eq_mul_inv, hinv_s3]
    ring_nf; simp only [sq_sqrt3]; ring
  · -- Coordinate 3
    have hdf := ((((((hy1.const_mul (27 / 32)).sub (hy2.const_mul (3 / 32))).add
        ((hτ.mul hy1).const_mul 3)).sub
        ((hy1.mul ((hy1.pow 2).add (hy2.pow 2))).const_mul (27 / 128))).sub
        ((hy1.mul (hy0.pow 2)).const_mul (9 / 64))).sub
        ((hy0.pow 3).const_mul ((1 / 128) * Real.sqrt 3))).const_mul (2 * Real.pi)
    refine hcoord _ _ (by
      funext q
      obtain ⟨h0, _, h2, h3⟩ := insertNth_one_zero_apply q.2
      simp [Favg, h0, h2, h3]; ring) hdf fun d => ?_
    obtain ⟨hdτ, hdy0, hdy1, hdy2⟩ := hproj_eval d
    change _ = FavgSectionDerivCLM d 3
    rw [FavgSectionDerivCLM_apply]
    simp only [FavgSectionDerivMat, yStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_apply, sub_apply, smul_apply, nsmul_eq_mul,
      Nat.cast_ofNat, hdτ, hdy0, hdy1, hdy2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hs3_ne]
    ring_nf; simp only [sq_sqrt3]; ring

/-- Invertibility of `FavgSectionDerivCLM` packaged as a `ContinuousLinearEquiv`. -/
noncomputable def FavgSectionDerivCLE : (ℝ × Vec 3) ≃L[ℝ] Vec 4 := by
  have hinj : Function.Injective FavgSectionDerivCLM := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨dτ, dy⟩ h0
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hs3 : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hrow0 : 2 * Real.pi * ((3 / 32) * dy 0 - (3 / 32) * Real.sqrt 3 * dy 2) = 0 := by
      have h := congrFun h0 0
      rw [FavgSectionDerivCLM_apply] at h
      simp only [FavgSectionDerivMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons] at h
      linarith
    have hrow1 : 2 * Real.pi * (2 * dτ + (3 / 16) * dy 0 + (3 / 32) * Real.sqrt 3 * dy 1 -
        (3 / 8) * Real.sqrt 3 * dy 2) = 0 := by
      have h := congrFun h0 1
      rw [FavgSectionDerivCLM_apply] at h
      simp only [FavgSectionDerivMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons] at h
      linarith
    have hrow2 : 2 * Real.pi * (2 * Real.sqrt 3 * dτ - (3 / 8) * Real.sqrt 3 * dy 0 -
        (3 / 32) * dy 1 + (9 / 16) * dy 2) = 0 := by
      have h := congrFun h0 2
      rw [FavgSectionDerivCLM_apply] at h
      simp only [FavgSectionDerivMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons] at h
      linarith
    have hrow3 : 2 * Real.pi * (-(3 / 32) * Real.sqrt 3 * dy 0 - (3 / 32) * dy 2) = 0 := by
      have h := congrFun h0 3
      rw [FavgSectionDerivCLM_apply] at h
      simp only [FavgSectionDerivMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons] at h
      linarith
    have e0 : (3 / 32) * dy 0 - (3 / 32) * Real.sqrt 3 * dy 2 = 0 := (mul_eq_zero.mp hrow0).resolve_left hpi
    have e1 : 2 * dτ + (3 / 16) * dy 0 + (3 / 32) * Real.sqrt 3 * dy 1 - (3 / 8) * Real.sqrt 3 * dy 2 = 0 :=
      (mul_eq_zero.mp hrow1).resolve_left hpi
    have e2 : 2 * Real.sqrt 3 * dτ - (3 / 8) * Real.sqrt 3 * dy 0 - (3 / 32) * dy 1 + (9 / 16) * dy 2 = 0 :=
      (mul_eq_zero.mp hrow2).resolve_left hpi
    have e3 : -(3 / 32) * Real.sqrt 3 * dy 0 - (3 / 32) * dy 2 = 0 := (mul_eq_zero.mp hrow3).resolve_left hpi
    have hdy0 : dy 0 = 0 := by nlinarith [hs3]
    have hdy2 : dy 2 = 0 := by nlinarith [hs3]
    have hdy1 : dy 1 = 0 := by nlinarith [hs3]
    have hdτ : dτ = 0 := by nlinarith [hs3]
    apply Prod.ext hdτ
    funext k
    fin_cases k <;> assumption
  have hfinrank : Module.finrank ℝ (ℝ × Vec 3) = Module.finrank ℝ (Vec 4) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hbij : Function.Bijective FavgSectionDerivCLM.toLinearMap :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj⟩
  exact (LinearEquiv.ofBijective FavgSectionDerivCLM.toLinearMap hbij).toContinuousLinearEquiv

theorem FavgSectionDerivCLE_coe :
    (FavgSectionDerivCLE : (ℝ × Vec 3) →L[ℝ] Vec 4) = FavgSectionDerivCLM := rfl

/-- Exact 3×3 limit matrix `B(0)` of the reduced section monodromy `(A(ε) - I₃) / ε`. -/
noncomputable def B0Mat : Mat 3 :=
  let s3 := Real.sqrt 3
  (2 * Real.pi) •
    ![![3 / 32, 0, -(3 / 32) * s3],
      ![-(9 / 16) * s3, -(3 / 8), 27 / 16],
      ![-(3 / 32) * s3, 0, -(3 / 32)]]

/-- Explicit eigenvector matrix `Q` diagonalizing `B0Mat` over `ℚ(√3)`. -/
noncomputable def Qmat : Mat 3 :=
  ![![Real.sqrt 3, 1, 0],
    ![-6, 6 * Real.sqrt 3, 1],
    ![-1, Real.sqrt 3, 0]]

/-- Explicit inverse `Q⁻¹` of `Qmat`. -/
noncomputable def QmatInv : Mat 3 :=
  ![![Real.sqrt 3 / 4, 0, -(1 / 4)],
    ![1 / 4, 0, Real.sqrt 3 / 4],
    ![0, 1, -6]]

/-- Exact eigenvalues of `B0Mat`: `2π(3/16, -3/16, -3/8)`. -/
noncomputable def Lambda0 : Fin 3 → ℝ :=
  ![2 * Real.pi * (3 / 16), 2 * Real.pi * (-(3 / 16)), 2 * Real.pi * (-(3 / 8))]

theorem QmatInv_mul_Qmat : QmatInv * Qmat = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp [QmatInv, Qmat] <;>
    (first | ring1 | (ring_nf; simp only [sq_sqrt3]; done) | (ring_nf; simp only [sq_sqrt3]; ring1))

theorem QmatInv_mul_B0Mat_mul_Qmat : QmatInv * B0Mat * Qmat = Matrix.diagonal Lambda0 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp [QmatInv, B0Mat, Qmat, Lambda0] <;>
    (first | ring1 | (ring_nf; simp only [sq_sqrt3, cube_sqrt3]; done) | (ring_nf; simp only [sq_sqrt3, cube_sqrt3]; ring1))

theorem Lambda0_abs_ge (i : Fin 3) : 2 * Real.pi * (3 / 16) ≤ |Lambda0 i| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  fin_cases i <;> dsimp only [Lambda0]
  · change 2 * Real.pi * (3 / 16) ≤ |2 * Real.pi * (3 / 16)|
    rw [abs_of_pos (by positivity)]
  · change 2 * Real.pi * (3 / 16) ≤ |2 * Real.pi * -(3 / 16)|
    rw [abs_of_neg (by nlinarith)]; linarith
  · change 2 * Real.pi * (3 / 16) ≤ |2 * Real.pi * -(3 / 8)|
    rw [abs_of_neg (by nlinarith)]; linarith

/-- Explicit `B0Mat` matches the Schur-complement formula from `FavgSectionDerivCLM` and `K_u uStar`. -/
theorem B0Mat_eq_reduced_FavgDeriv (a b : Fin 3) :
    let j₁ : Fin 4 := 1
    let v0 : Vec 4 := KuMat.mulVec uStar
    B0Mat a b =
      FavgSectionDerivCLM (0, Pi.single b 1) (j₁.succAbove a) -
      (v0 (j₁.succAbove a) / v0 j₁) * FavgSectionDerivCLM (0, Pi.single b 1) j₁ := by
  intro j₁ v0
  have hv0 : v0 = ![0, 2, 2 * Real.sqrt 3, 0] := KuMat_mulVec_uStar
  rw [hv0]
  fin_cases a <;> fin_cases b <;> dsimp only <;>
    simp [j₁, B0Mat, FavgSectionDerivCLM_apply, FavgSectionDerivMat, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Fin.succAbove] <;>
    (first | ring1 | (ring_nf; simp only [sq_sqrt3]; done) | (ring_nf; simp only [sq_sqrt3]; ring1))

/-! ### Part 7: Strict Box Bounds and Nonconstancy of the Unperturbed Orbit `zStar(s)` -/

/-- Unperturbed resonant periodic orbit in translated coordinates `zStar(s) = U R(s) uStar`. -/
noncomputable def zStar (s : ℝ) : Vec 4 :=
  Umat.mulVec ((rotMat s).mulVec uStar)

theorem zStar_formula (s : ℝ) :
    zStar s 0 = Real.sqrt 3 * Real.sin s - (1 / Real.sqrt 3) * Real.cos (3 * s) ∧
    zStar s 1 = Real.cos s + Real.sin (3 * s) ∧
    zStar s 2 = Real.sin s + Real.cos (3 * s) ∧
    zStar s 3 = Real.sqrt 3 * Real.cos s - (1 / Real.sqrt 3) * Real.sin (3 * s) := by
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [zStar, Umat, rotMat, uStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons];
     field_simp [hs3_ne]; nlinarith [sq_sqrt3])

theorem zStar_abs_lt_three (s : ℝ) (i : Fin 4) : |zStar s i| < 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := zStar_formula s
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_lt : Real.sqrt 3 < 2 := by
    have : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hs3_gt : 1 < Real.sqrt 3 := by
    have : Real.sqrt 1 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using this
  have hinv_pos : 0 < 1 / Real.sqrt 3 := div_pos zero_lt_one hs3_pos
  have hinv_lt : 1 / Real.sqrt 3 < 1 := by
    rw [div_lt_one hs3_pos]; exact hs3_gt
  have hc1 : |Real.cos s| ≤ 1 := Real.abs_cos_le_one s
  have hs1 : |Real.sin s| ≤ 1 := Real.abs_sin_le_one s
  have hc3 : |Real.cos (3 * s)| ≤ 1 := Real.abs_cos_le_one (3 * s)
  have hs3' : |Real.sin (3 * s)| ≤ 1 := Real.abs_sin_le_one (3 * s)
  fin_cases i
  · change |zStar s 0| < 3
    rw [h0]
    calc |Real.sqrt 3 * Real.sin s - 1 / Real.sqrt 3 * Real.cos (3 * s)|
        ≤ |Real.sqrt 3 * Real.sin s| + |1 / Real.sqrt 3 * Real.cos (3 * s)| := abs_sub _ _
      _ = Real.sqrt 3 * |Real.sin s| + (1 / Real.sqrt 3) * |Real.cos (3 * s)| := by
          rw [abs_mul, abs_mul, abs_of_pos hs3_pos, abs_of_pos hinv_pos]
      _ ≤ Real.sqrt 3 * 1 + (1 / Real.sqrt 3) * 1 := by nlinarith [hs3_pos, hinv_pos]
      _ < 3 := by linarith
  · change |zStar s 1| < 3
    rw [h1]
    calc |Real.cos s + Real.sin (3 * s)| ≤ |Real.cos s| + |Real.sin (3 * s)| := abs_add_le _ _
      _ < 3 := by linarith
  · change |zStar s 2| < 3
    rw [h2]
    calc |Real.sin s + Real.cos (3 * s)| ≤ |Real.sin s| + |Real.cos (3 * s)| := abs_add_le _ _
      _ < 3 := by linarith
  · change |zStar s 3| < 3
    rw [h3]
    calc |Real.sqrt 3 * Real.cos s - 1 / Real.sqrt 3 * Real.sin (3 * s)|
        ≤ |Real.sqrt 3 * Real.cos s| + |1 / Real.sqrt 3 * Real.sin (3 * s)| := abs_sub _ _
      _ = Real.sqrt 3 * |Real.cos s| + (1 / Real.sqrt 3) * |Real.sin (3 * s)| := by
          rw [abs_mul, abs_mul, abs_of_pos hs3_pos, abs_of_pos hinv_pos]
      _ ≤ Real.sqrt 3 * 1 + (1 / Real.sqrt 3) * 1 := by nlinarith [hs3_pos, hinv_pos]
      _ < 3 := by linarith

theorem zStar_nonconst_gap (i : Fin 4) : 1 ≤ |zStar 0 i - zStar Real.pi i| := by
  obtain ⟨h00, h01, h02, h03⟩ := zStar_formula 0
  obtain ⟨hp0, hp1, hp2, hp3⟩ := zStar_formula Real.pi
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt : 1 < Real.sqrt 3 := by
    have : Real.sqrt 1 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using this
  have hs3_lt : Real.sqrt 3 < 2 := by
    have : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hc3pi : Real.cos (3 * Real.pi) = -1 := by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  have hs3pi : Real.sin (3 * Real.pi) = 0 := by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi]
  fin_cases i
  · change 1 ≤ |zStar 0 0 - zStar Real.pi 0|
    rw [h00, hp0]; simp only [Real.sin_zero, Real.cos_zero, mul_zero, mul_one, Real.sin_pi, hc3pi]
    rw [show 0 - 1 / Real.sqrt 3 - (0 - 1 / Real.sqrt 3 * -1) = -(2 / Real.sqrt 3) by ring,
      abs_neg, abs_of_pos (by positivity)]
    rw [le_div_iff₀ hs3_pos]; linarith
  · change 1 ≤ |zStar 0 1 - zStar Real.pi 1|
    rw [h01, hp1]; simp only [Real.cos_zero, Real.sin_zero, mul_zero, add_zero, Real.cos_pi, hs3pi]
    norm_num
  · change 1 ≤ |zStar 0 2 - zStar Real.pi 2|
    rw [h02, hp2]; simp only [Real.sin_zero, Real.cos_zero, mul_zero, zero_add, Real.sin_pi, hc3pi]
    norm_num
  · change 1 ≤ |zStar 0 3 - zStar Real.pi 3|
    rw [h03, hp3]; simp only [Real.cos_zero, Real.sin_zero, mul_zero, mul_one, Real.cos_pi, hs3pi]
    rw [show Real.sqrt 3 - 0 - (Real.sqrt 3 * -1 - 0) = 2 * Real.sqrt 3 by ring,
      abs_of_pos (by positivity)]
    linarith

end BanajiCRN
