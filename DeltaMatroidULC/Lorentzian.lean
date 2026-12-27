module

public import DeltaMatroidULC.Spectral
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace DeltaMatroidULC

open MvPolynomial Finsupp Matrix Finset

/-!
# Homogeneous Lorentzian Polynomials (Exact Branden-Huh Definition)

This module defines homogeneous Lorentzian polynomials directly on Mathlib's `MvPolynomial ι ℝ`
following Branden and Huh (2020):
- M-convexity of polynomial support (`MConvex`).
- Iterated coordinate partial derivatives (`pderivMulti`), polynomial Hessians (`hessianAt`,
  `quadHessian`), and directional derivatives (`dirDeriv`).
- `IsLorentzian d P`: degree-`d` homogeneous with nonnegative coefficients, M-convex support,
  and every order-`(d - 2)` coordinate partial derivative having a Hessian with at most one
  positive eigenvalue.
- Self-contained Euler identities, Lemma 2.3 (`coord_averaging_lorentzian`), and Proposition 3.1
  (`dirDeriv_preserves_lorentzian`) via the symmetric Perron-Frobenius lemma.
- Iterated directional derivative corollaries yielding both the exact undifferentiated Hessian
  signature at all strictly positive points and the bivariate Mason-type ULC inequality.
-/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- M-convexity of a finite set of exponent vectors `S ⊆ ℕ^ι`. -/
def MConvex (S : Finset (ι →₀ ℕ)) : Prop :=
  ∀ α ∈ S, ∀ β ∈ S, ∀ i : ι, β i < α i →
    ∃ j : ι, α j < β j ∧ α - Finsupp.single i 1 + Finsupp.single j 1 ∈ S

/-- Partial derivative as an `ℝ`-linear endomorphism of `MvPolynomial ι ℝ`. -/
noncomputable def pderivLin (i : ι) : Module.End ℝ (MvPolynomial ι ℝ) :=
  (MvPolynomial.pderiv (R := ℝ) i).toLinearMap

omit [Fintype ι] [DecidableEq ι] in
lemma pderivLin_apply (i : ι) (P : MvPolynomial ι ℝ) :
    pderivLin i P = MvPolynomial.pderiv i P := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma pderivLin_comm (i j : ι) : Commute (pderivLin i) (pderivLin j) := by
  apply LinearMap.ext
  intro P
  exact MvPolynomial.pderiv_comm i j P

/-- Iterated partial derivative operator `∂^γ` for a multi-index `γ : ι →₀ ℕ`. -/
noncomputable def pderivMultiOp (γ : ι →₀ ℕ) : Module.End ℝ (MvPolynomial ι ℝ) :=
  Finset.univ.noncommProd (fun i => (pderivLin i) ^ (γ i)) (by
    intro i _ j _ _
    exact (pderivLin_comm i j).pow_pow (γ i) (γ j))

/-- Iterated partial derivative `∂^γ P`. -/
noncomputable def pderivMulti (γ : ι →₀ ℕ) (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  pderivMultiOp γ P

omit [DecidableEq ι] in
lemma pderivMultiOp_zero : pderivMultiOp (0 : ι →₀ ℕ) = 1 := by
  unfold pderivMultiOp
  rw [Finset.noncommProd_eq_pow_card _ _ _ (1 : Module.End ℝ (MvPolynomial ι ℝ))
    (fun i _ => by simp)]
  exact one_pow _

omit [DecidableEq ι] in
lemma pderivMulti_zero (P : MvPolynomial ι ℝ) : pderivMulti 0 P = P := by
  simp [pderivMulti, pderivMultiOp_zero]

omit [DecidableEq ι] in
lemma pderivMultiOp_add (γ₁ γ₂ : ι →₀ ℕ) :
    pderivMultiOp (γ₁ + γ₂) = pderivMultiOp γ₁ * pderivMultiOp γ₂ := by
  unfold pderivMultiOp
  rw [← Finset.noncommProd_mul_distrib]
  · exact Finset.noncommProd_congr rfl (fun i _ => by simp [pow_add]) _
  · intro i _ j _ _
    exact (pderivLin_comm i j).pow_pow (γ₂ i) (γ₁ j)

omit [DecidableEq ι] in
lemma pderivMulti_add (γ₁ γ₂ : ι →₀ ℕ) (P : MvPolynomial ι ℝ) :
    pderivMulti (γ₁ + γ₂) P = pderivMulti γ₁ (pderivMulti γ₂ P) := by
  simp [pderivMulti, pderivMultiOp_add]

lemma pderivMultiOp_single (i : ι) (k : ℕ) :
    pderivMultiOp (Finsupp.single i k) = (pderivLin i) ^ k := by
  unfold pderivMultiOp
  have h1 : Finset.univ.noncommProd (fun j => (pderivLin j) ^ (Finsupp.single i k j))
      (fun a _ b _ _ => (pderivLin_comm a b).pow_pow _ _) =
      (pderivLin i) ^ (Finsupp.single i k i) *
      (Finset.univ.erase i).noncommProd (fun j => (pderivLin j) ^ (Finsupp.single i k j))
        (fun a _ b _ _ => (pderivLin_comm a b).pow_pow _ _) := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i)]
    exact Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase i _)
  rw [h1, Finsupp.single_eq_same]
  have h2 : (Finset.univ.erase i).noncommProd (fun j => (pderivLin j) ^ (Finsupp.single i k j))
      (fun a _ b _ _ => (pderivLin_comm a b).pow_pow _ _) = 1 := by
    have hpow := Finset.noncommProd_eq_pow_card (Finset.univ.erase i)
      (fun j => (pderivLin j) ^ (Finsupp.single i k j))
      (fun a _ b _ _ => (pderivLin_comm a b).pow_pow _ _)
      (1 : Module.End ℝ (MvPolynomial ι ℝ))
      (fun j hj => by
        rw [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, pow_zero])
    rw [hpow, one_pow]
  rw [h2, mul_one]

lemma pderivMulti_single_one (i : ι) (P : MvPolynomial ι ℝ) :
    pderivMulti (Finsupp.single i 1) P = MvPolynomial.pderiv i P := by
  simp [pderivMulti, pderivMultiOp_single, pderivLin_apply]

lemma pderivMulti_add_single_one (γ : ι →₀ ℕ) (i : ι) (P : MvPolynomial ι ℝ) :
    pderivMulti (γ + Finsupp.single i 1) P = MvPolynomial.pderiv i (pderivMulti γ P) := by
  rw [add_comm, pderivMulti_add, pderivMulti_single_one]

lemma pderivMulti_comm_pderiv (γ : ι →₀ ℕ) (i : ι) (P : MvPolynomial ι ℝ) :
    MvPolynomial.pderiv i (pderivMulti γ P) = pderivMulti γ (MvPolynomial.pderiv i P) := by
  rw [← pderivMulti_single_one, ← pderivMulti_add, add_comm, pderivMulti_add,
    pderivMulti_single_one]

omit [DecidableEq ι] in
lemma pderivMulti_add_poly (γ : ι →₀ ℕ) (P Q : MvPolynomial ι ℝ) :
    pderivMulti γ (P + Q) = pderivMulti γ P + pderivMulti γ Q :=
  map_add (pderivMultiOp γ) P Q

omit [DecidableEq ι] in
lemma pderivMulti_smul (γ : ι →₀ ℕ) (c : ℝ) (P : MvPolynomial ι ℝ) :
    pderivMulti γ (c • P) = c • pderivMulti γ P :=
  map_smul (pderivMultiOp γ) c P

omit [DecidableEq ι] in
lemma pderivMulti_C_mul (γ : ι →₀ ℕ) (c : ℝ) (P : MvPolynomial ι ℝ) :
    pderivMulti γ (C c * P) = C c * pderivMulti γ P := by
  rw [C_mul', pderivMulti_smul, C_mul']

omit [DecidableEq ι] in
lemma pderivMulti_sum {τ : Type*} (s : Finset τ) (γ : ι →₀ ℕ) (f : τ → MvPolynomial ι ℝ) :
    pderivMulti γ (∑ t ∈ s, f t) = ∑ t ∈ s, pderivMulti γ (f t) :=
  map_sum (pderivMultiOp γ) f s

omit [DecidableEq ι] in
lemma pderivMulti_zero_poly (γ : ι →₀ ℕ) : pderivMulti γ (0 : MvPolynomial ι ℝ) = 0 :=
  map_zero (pderivMultiOp γ)

omit [Fintype ι] in
lemma coeff_pderiv_pow (i : ι) (k : ℕ) (P : MvPolynomial ι ℝ) (α : ι →₀ ℕ) :
    (((pderivLin i) ^ k) P).coeff α =
      P.coeff (α + Finsupp.single i k) * (Nat.descFactorial (α i + k) k : ℝ) := by
  induction k generalizing α with
  | zero => simp
  | succ k ih =>
    have hpow : (pderivLin i) ^ (k + 1) = pderivLin i * (pderivLin i) ^ k := pow_succ' _ k
    rw [hpow, mul_apply_eq_comp, pderivLin_apply, MvPolynomial.coeff_pderiv, ih]
    have hadd : α + Finsupp.single i 1 + Finsupp.single i k = α + Finsupp.single i (k + 1) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp; ring
      · simp [hji]
    rw [hadd]
    have hval : ((α + Finsupp.single i 1 : ι →₀ ℕ) i) + k = α i + (k + 1) := by simp; omega
    rw [hval]
    have hdesc : Nat.descFactorial (α i + (k + 1)) (k + 1) =
        Nat.descFactorial (α i + (k + 1)) k * (α i + 1) := by
      have h := Nat.descFactorial_succ (α i + (k + 1)) k
      have hsub : α i + (k + 1) - k = α i + 1 := by omega
      rw [hsub] at h
      linarith
    rw [hdesc, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]

/-- Exact coefficient formula for `pderivMulti γ P`. -/
theorem coeff_pderivMulti (γ : ι →₀ ℕ) (P : MvPolynomial ι ℝ) (α : ι →₀ ℕ) :
    (pderivMulti γ P).coeff α =
      P.coeff (α + γ) * ∏ i : ι, (Nat.descFactorial (α i + γ i) (γ i) : ℝ) := by
  induction γ using Finsupp.induction generalizing α with
  | zero => simp [pderivMulti_zero]
  | @single_add i k γ hi hk ih =>
    rw [pderivMulti_add, pderivMulti, pderivMultiOp_single, coeff_pderiv_pow, ih]
    have hadd : α + Finsupp.single i k + γ = α + (Finsupp.single i k + γ) := add_assoc _ _ _
    rw [hadd, mul_assoc]
    congr 1
    have hprod : ∏ j : ι, (Nat.descFactorial (α j + (Finsupp.single i k + γ) j)
          ((Finsupp.single i k + γ) j) : ℝ) =
        (Nat.descFactorial (α i + k) k : ℝ) *
        ∏ j : ι, (Nat.descFactorial ((α + Finsupp.single i k) j + γ j) (γ j) : ℝ) := by
      have hγi : γ i = 0 := Finsupp.notMem_support_iff.mp hi
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, hγi, add_zero, Nat.descFactorial_zero,
        Nat.cast_one, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Finsupp.single_eq_of_ne hji]
    rw [hprod, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
lemma weight_one_eq_degree (α : ι →₀ ℕ) : Finsupp.weight (1 : ι → ℕ) α = α.degree := by
  change Finsupp.weight (fun _ => 1) α = α.degree
  exact (congrFun (congrArg DFunLike.coe (Finsupp.degree_eq_weight_one (σ := ι) (R := ℕ))) α).symm

omit [Fintype ι] [DecidableEq ι] in
lemma degree_add' (α β : ι →₀ ℕ) : (α + β).degree = α.degree + β.degree :=
  map_add Finsupp.degree α β

omit [DecidableEq ι] in
lemma degree_eq_sum (α : ι →₀ ℕ) : α.degree = ∑ i : ι, α i :=
  Finset.sum_subset (Finset.subset_univ α.support)
    (fun _ _ hi => Finsupp.notMem_support_iff.mp hi)

lemma finsupp_sum_apply {τ κ : Type*} (s : Finset τ) (f : τ → (κ →₀ ℕ)) (a : κ) :
    (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

omit [Fintype ι] [DecidableEq ι] in
lemma pderiv_isHomogeneous {d : ℕ} {P : MvPolynomial ι ℝ} (hP : P.IsHomogeneous (d + 1)) (i : ι) :
    (MvPolynomial.pderiv i P).IsHomogeneous d := by
  intro α hα
  rw [MvPolynomial.coeff_pderiv] at hα
  have hc : P.coeff (α + Finsupp.single i 1) ≠ 0 := fun h => by simp [h] at hα
  have hdeg := hP hc
  rw [weight_one_eq_degree] at hdeg ⊢
  have h1 : (α + Finsupp.single i 1).degree = α.degree + 1 := by
    rw [degree_add', Finsupp.degree_single]
  omega

lemma pderivMulti_isHomogeneous {d : ℕ} {P : MvPolynomial ι ℝ} (hP : P.IsHomogeneous d)
    (γ : ι →₀ ℕ) (hγ : γ.degree ≤ d) :
    (pderivMulti γ P).IsHomogeneous (d - γ.degree) := by
  intro α hα
  rw [coeff_pderivMulti] at hα
  have hc : P.coeff (α + γ) ≠ 0 := fun h => by simp [h] at hα
  have hdeg := hP hc
  rw [weight_one_eq_degree] at hdeg ⊢
  have h1 : (α + γ).degree = α.degree + γ.degree := degree_add' α γ
  omega

lemma coeff_pderivMulti_nonneg {P : MvPolynomial ι ℝ} (hnn : ∀ α, 0 ≤ P.coeff α)
    (γ α : ι →₀ ℕ) : 0 ≤ (pderivMulti γ P).coeff α := by
  rw [coeff_pderivMulti]
  exact mul_nonneg (hnn _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)

/-- Polynomial Hessian `(∇² P)(v)` evaluated at `v : ι → ℝ`. -/
noncomputable def hessianAt (P : MvPolynomial ι ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => MvPolynomial.eval v (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))

/-- Constant Hessian matrix of a polynomial (exact Hessian of a homogeneous quadratic). -/
noncomputable def quadHessian (P : MvPolynomial ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)).coeff 0

omit [Fintype ι] [DecidableEq ι] in
lemma hessianAt_isHermitian (P : MvPolynomial ι ℝ) (v : ι → ℝ) :
    (hessianAt P v).IsHermitian := by
  rw [isHermitian_iff_transpose_eq]
  ext i j
  simp [hessianAt, MvPolynomial.pderiv_comm]

omit [Fintype ι] [DecidableEq ι] in
lemma quadHessian_isHermitian (P : MvPolynomial ι ℝ) :
    (quadHessian P).IsHermitian := by
  rw [isHermitian_iff_transpose_eq]
  ext i j
  simp [quadHessian, MvPolynomial.pderiv_comm]

omit [Fintype ι] in
lemma quadHessian_apply (P : MvPolynomial ι ℝ) (i j : ι) :
    quadHessian P i j =
      if i = j then 2 * P.coeff (Finsupp.single i 2)
      else P.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
  simp only [quadHessian, Matrix.of_apply, MvPolynomial.coeff_pderiv, Finsupp.zero_apply,
    zero_add]
  split_ifs with hij
  · subst hij
    have h2 : Finsupp.single i 1 + Finsupp.single i 1 = Finsupp.single i 2 := by
      rw [← Finsupp.single_add]
    rw [h2, Finsupp.single_eq_same]
    norm_num
    ring
  · rw [Finsupp.single_eq_of_ne (Ne.symm hij)]
    simp

omit [DecidableEq ι] in
lemma eval_eq_coeff_zero_of_isHomogeneous_zero {P : MvPolynomial ι ℝ} (hP : P.IsHomogeneous 0)
    (v : ι → ℝ) : MvPolynomial.eval v P = P.coeff 0 := by
  rw [MvPolynomial.eval_eq']
  by_cases h0 : (0 : ι →₀ ℕ) ∈ P.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro α hα hne
      have hdeg := hP (MvPolynomial.mem_support_iff.mp hα)
      rw [weight_one_eq_degree, degree_eq_sum] at hdeg
      have hα0 : α = 0 := by
        ext i
        have hle : α i ≤ ∑ j : ι, α j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simp only [Finsupp.zero_apply]
        omega
      exact absurd hα0 hne
    · intro h; exact absurd h0 h
  · have hc0 : P.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0
    rw [hc0]
    refine Finset.sum_eq_zero fun α hα => ?_
    have hdeg := hP (MvPolynomial.mem_support_iff.mp hα)
    rw [weight_one_eq_degree, degree_eq_sum] at hdeg
    have hα0 : α = 0 := by
      ext i
      have hle : α i ≤ ∑ j : ι, α j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [Finsupp.zero_apply]
      omega
    subst hα0
    exact absurd hα h0

omit [DecidableEq ι] in
lemma hessianAt_eq_quadHessian_of_isHomogeneous_two {P : MvPolynomial ι ℝ}
    (hP : P.IsHomogeneous 2) (v : ι → ℝ) :
    hessianAt P v = quadHessian P := by
  ext i j
  simp only [hessianAt, quadHessian, Matrix.of_apply]
  exact eval_eq_coeff_zero_of_isHomogeneous_zero
    (pderiv_isHomogeneous (pderiv_isHomogeneous hP j) i) v

omit [Fintype ι] [DecidableEq ι] in
lemma quadHessian_add (P Q : MvPolynomial ι ℝ) :
    quadHessian (P + Q) = quadHessian P + quadHessian Q := by
  ext i j; simp [quadHessian]

omit [Fintype ι] [DecidableEq ι] in
lemma quadHessian_smul (c : ℝ) (P : MvPolynomial ι ℝ) :
    quadHessian (c • P) = c • quadHessian P := by
  ext i j; simp [quadHessian]

omit [Fintype ι] [DecidableEq ι] in
lemma quadHessian_C_mul (c : ℝ) (P : MvPolynomial ι ℝ) :
    quadHessian (C c * P) = c • quadHessian P := by
  rw [C_mul', quadHessian_smul]

omit [Fintype ι] [DecidableEq ι] in
lemma quadHessian_sum {τ : Type*} (s : Finset τ) (f : τ → MvPolynomial ι ℝ) :
    quadHessian (∑ t ∈ s, f t) = ∑ t ∈ s, quadHessian (f t) := by
  ext i j
  simp [quadHessian, map_sum, Matrix.sum_apply]

omit [Fintype ι] [DecidableEq ι] in
lemma quadHessian_zero : quadHessian (0 : MvPolynomial ι ℝ) = 0 := by
  ext i j; simp [quadHessian]

/-- **Exact Branden-Huh definition of homogeneous Lorentzian polynomials.** -/
def IsLorentzian (d : ℕ) (P : MvPolynomial ι ℝ) : Prop :=
  P.IsHomogeneous d ∧
  (∀ α, 0 ≤ P.coeff α) ∧
  MConvex P.support ∧
  (2 ≤ d → ∀ γ : ι →₀ ℕ, γ.degree = d - 2 →
    AtMostOnePosEig (quadHessian (pderivMulti γ P)))

/-! ## Directional derivatives and Euler identities -/

/-- Directional derivative `D_v P = ∑ i, v_i ∂_i P`. -/
noncomputable def dirDeriv (v : ι → ℝ) (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ i : ι, MvPolynomial.C (v i) * MvPolynomial.pderiv i P

omit [DecidableEq ι] in
lemma dirDeriv_add (v : ι → ℝ) (P Q : MvPolynomial ι ℝ) :
    dirDeriv v (P + Q) = dirDeriv v P + dirDeriv v Q := by
  simp [dirDeriv, mul_add, Finset.sum_add_distrib]

omit [DecidableEq ι] in
lemma dirDeriv_smul (v : ι → ℝ) (c : ℝ) (P : MvPolynomial ι ℝ) :
    dirDeriv v (c • P) = c • dirDeriv v P := by
  simp [dirDeriv, ← C_mul', Finset.mul_sum, mul_left_comm]

omit [DecidableEq ι] in
lemma dirDeriv_C_mul (v : ι → ℝ) (c : ℝ) (P : MvPolynomial ι ℝ) :
    dirDeriv v (C c * P) = C c * dirDeriv v P := by
  rw [C_mul', dirDeriv_smul, C_mul']

omit [DecidableEq ι] in
lemma dirDeriv_zero (v : ι → ℝ) : dirDeriv v (0 : MvPolynomial ι ℝ) = 0 := by
  simp [dirDeriv]

omit [DecidableEq ι] in
lemma dirDeriv_pderiv_comm (v : ι → ℝ) (j : ι) (P : MvPolynomial ι ℝ) :
    dirDeriv v (MvPolynomial.pderiv j P) = MvPolynomial.pderiv j (dirDeriv v P) := by
  simp only [dirDeriv, map_sum, MvPolynomial.pderiv_C_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.pderiv_comm]

lemma dirDeriv_pderivMulti_comm (v : ι → ℝ) (γ : ι →₀ ℕ) (P : MvPolynomial ι ℝ) :
    dirDeriv v (pderivMulti γ P) = pderivMulti γ (dirDeriv v P) := by
  simp only [dirDeriv, pderivMulti_sum, pderivMulti_C_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderivMulti_comm_pderiv]

omit [DecidableEq ι] in
lemma dirDeriv_iterate_pderiv_comm (v : ι → ℝ) (k : ℕ) (j : ι) (P : MvPolynomial ι ℝ) :
    (dirDeriv v)^[k] (MvPolynomial.pderiv j P) = MvPolynomial.pderiv j ((dirDeriv v)^[k] P) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, dirDeriv_pderiv_comm]

omit [DecidableEq ι] in
lemma dirDeriv_comm (u v : ι → ℝ) (P : MvPolynomial ι ℝ) :
    dirDeriv u (dirDeriv v P) = dirDeriv v (dirDeriv u P) := by
  simp only [dirDeriv, map_sum, MvPolynomial.pderiv_C_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.pderiv_comm]
  ring

omit [DecidableEq ι] in
lemma dirDeriv_isHomogeneous {d : ℕ} {P : MvPolynomial ι ℝ} (hP : P.IsHomogeneous (d + 1))
    (v : ι → ℝ) : (dirDeriv v P).IsHomogeneous d := by
  unfold dirDeriv
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  have h1 : (C (v i) : MvPolynomial ι ℝ).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C _ _
  have h2 := pderiv_isHomogeneous hP i
  simpa using h1.mul h2

omit [DecidableEq ι] in
lemma dirDeriv_iterate_isHomogeneous {d k : ℕ} {P : MvPolynomial ι ℝ} (hP : P.IsHomogeneous d)
    (hk : k ≤ d) (v : ι → ℝ) : ((dirDeriv v)^[k] P).IsHomogeneous (d - k) := by
  induction k generalizing d P with
  | zero => simpa using hP
  | succ k ih =>
    have hd : d = (d - 1) + 1 := by omega
    rw [hd] at hP
    have h1 := dirDeriv_isHomogeneous hP v
    have h2 := ih h1 (by omega)
    have hsub : d - 1 - k = d - (k + 1) := by omega
    rw [Function.iterate_succ_apply]
    rwa [hsub] at h2

/-- **Euler's Homogeneous Function Theorem** for `MvPolynomial ι ℝ`. -/
theorem eval_dirDeriv_of_isHomogeneous {d : ℕ} {P : MvPolynomial ι ℝ} (hP : P.IsHomogeneous d)
    (v : ι → ℝ) :
    MvPolynomial.eval v (dirDeriv v P) = (d : ℝ) * MvPolynomial.eval v P := by
  have hmon : ∀ (α : ι →₀ ℕ) (c : ℝ),
      MvPolynomial.eval v (dirDeriv v (monomial α c)) =
        (α.degree : ℝ) * MvPolynomial.eval v (monomial α c) := by
    intro α c
    simp only [dirDeriv, map_sum, map_mul, eval_C, MvPolynomial.pderiv_monomial, eval_monomial]
    have hterm : ∀ i : ι,
        v i * (c * (α i : ℝ) * ((α - Finsupp.single i 1).prod fun j k => v j ^ k)) =
          (α i : ℝ) * (c * (α.prod fun j k => v j ^ k)) := by
      intro i
      by_cases hi : α i = 0
      · simp [hi]
      · have hprod : v i * ((α - Finsupp.single i 1).prod fun j k => v j ^ k) =
            α.prod fun j k => v j ^ k := by
          have h1 : α = (α - Finsupp.single i 1) + Finsupp.single i 1 := by
            ext j
            by_cases hji : j = i
            · subst hji; simp; omega
            · simp [hji]
          conv_rhs => rw [h1]
          rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
          simp [Finsupp.prod_single_index, mul_comm]
        calc v i * (c * (α i : ℝ) * ((α - Finsupp.single i 1).prod fun j k => v j ^ k))
            = (α i : ℝ) * (c * (v i * ((α - Finsupp.single i 1).prod fun j k => v j ^ k))) := by ring
          _ = (α i : ℝ) * (c * (α.prod fun j k => v j ^ k)) := by rw [hprod]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    congr 1
    have hdeg : (α.degree : ℝ) = ∑ i : ι, (α i : ℝ) := by
      rw [degree_eq_sum, Nat.cast_sum]
    exact hdeg.symm
  rw [P.as_sum]
  simp only [dirDeriv, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg := hP (MvPolynomial.mem_support_iff.mp hα)
  rw [weight_one_eq_degree] at hdeg
  have hterm := hmon α (P.coeff α)
  simp only [dirDeriv, map_sum] at hterm
  rw [hterm, hdeg]

/-- Iterated Euler identity: `eval v ((D_v)^k P) = (d.descFactorial k) * eval v P`. -/
theorem eval_dirDeriv_iterate {d k : ℕ} {P : MvPolynomial ι ℝ} (hP : P.IsHomogeneous d)
    (hk : k ≤ d) (v : ι → ℝ) :
    MvPolynomial.eval v ((dirDeriv v)^[k] P) = (Nat.descFactorial d k : ℝ) * MvPolynomial.eval v P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hhom : ((dirDeriv v)^[k] P).IsHomogeneous (d - k) :=
      dirDeriv_iterate_isHomogeneous hP (by omega) v
    rw [eval_dirDeriv_of_isHomogeneous hhom v, ih (by omega), ← mul_assoc]
    congr 1
    rw [Nat.descFactorial_succ, Nat.cast_mul]

/-- **Undifferentiated Hessian via iterated directional derivative:** For `P` homogeneous of
degree `d ≥ 2`, `(d - 2)! • (∇² P)(v) = quadHessian ((D_v)^{d - 2} P)`. -/
theorem hessianAt_eq_dirDeriv_quadHessian {d : ℕ} {P : MvPolynomial ι ℝ} (hP : P.IsHomogeneous d)
    (hd : 2 ≤ d) (v : ι → ℝ) :
    ((d - 2).factorial : ℝ) • hessianAt P v = quadHessian ((dirDeriv v)^[d - 2] P) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, hessianAt, quadHessian, Matrix.of_apply]
  have hhom2 : ((dirDeriv v)^[d - 2] P).IsHomogeneous 2 := by
    have h := dirDeriv_iterate_isHomogeneous hP (by omega : d - 2 ≤ d) v
    have hsub : d - (d - 2) = 2 := by omega
    rwa [hsub] at h
  have h0 : (MvPolynomial.pderiv i (MvPolynomial.pderiv j ((dirDeriv v)^[d - 2] P))).IsHomogeneous 0 :=
    pderiv_isHomogeneous (pderiv_isHomogeneous hhom2 j) i
  rw [← eval_eq_coeff_zero_of_isHomogeneous_zero h0 v]
  rw [← dirDeriv_iterate_pderiv_comm, ← dirDeriv_iterate_pderiv_comm]
  have hhom_ij : (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)).IsHomogeneous (d - 2) := by
    have hd' : d = (d - 2) + 1 + 1 := by omega
    rw [hd'] at hP
    exact pderiv_isHomogeneous (pderiv_isHomogeneous hP j) i
  rw [eval_dirDeriv_iterate hhom_ij (le_refl _) v, Nat.descFactorial_self]

/-- Euler quadratic form identity: `vᵀ (∇² P)(v) v = d (d - 1) P(v)` for homogeneous `P`. -/
theorem quadForm_hessianAt_self {d : ℕ} {P : MvPolynomial ι ℝ} (hP : P.IsHomogeneous d)
    (hd : 2 ≤ d) (v : ι → ℝ) :
    dotProduct v ((hessianAt P v).mulVec v) = (d : ℝ) * ((d - 1 : ℕ) : ℝ) * MvPolynomial.eval v P := by
  have h1 : dotProduct v ((hessianAt P v).mulVec v) =
      MvPolynomial.eval v (dirDeriv v (dirDeriv v P)) := by
    simp only [dotProduct, Matrix.mulVec, hessianAt, Matrix.of_apply, dirDeriv,
      map_sum, map_mul, eval_C, MvPolynomial.pderiv_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1]
  have hd1 : d = (d - 1) + 1 := by omega
  have hhom1 : (dirDeriv v P).IsHomogeneous (d - 1) := dirDeriv_isHomogeneous (hd1 ▸ hP) v
  rw [eval_dirDeriv_of_isHomogeneous hhom1 v, eval_dirDeriv_of_isHomogeneous hP v]
  ring

/-- For a homogeneous quadratic `P`, `vᵀ (quadHessian P) v = 2 P(v)`. -/
theorem quadForm_quadHessian_self {P : MvPolynomial ι ℝ} (hP : P.IsHomogeneous 2) (v : ι → ℝ) :
    dotProduct v ((quadHessian P).mulVec v) = 2 * MvPolynomial.eval v P := by
  rw [← hessianAt_eq_quadHessian_of_isHomogeneous_two hP v, quadForm_hessianAt_self hP (le_refl 2)]
  norm_num

end General

/-! ## Squarefree-in-`x` support, Lemma 2.3, and Proposition 3.1 -/

section Squarefree

variable {n : ℕ}

/-- Support pattern of type (2.1) (generalized to any degree `d`): homogeneous of degree `d`
with strictly positive coefficients on all monomials squarefree in `x_1, ..., x_n` (unrestricted
in `z = none`) and zero elsewhere. -/
def SquarefreeSupport (d : ℕ) (P : MvPolynomial (Option (Fin n)) ℝ) : Prop :=
  P.IsHomogeneous d ∧
  (∀ α, 0 ≤ P.coeff α) ∧
  (∀ α, 0 < P.coeff α ↔ α.degree = d ∧ ∀ i : Fin n, α (some i) ≤ 1)

lemma squarefreeSupport_mconvex {d : ℕ} {P : MvPolynomial (Option (Fin n)) ℝ}
    (hP : SquarefreeSupport d P) : MConvex P.support := by
  rcases hP with ⟨_, hnn, hsupp⟩
  have hmem : ∀ α, α ∈ P.support ↔ α.degree = d ∧ ∀ i : Fin n, α (some i) ≤ 1 := by
    intro α
    rw [MvPolynomial.mem_support_iff, ← hsupp α]
    exact ⟨fun h => lt_of_le_of_ne (hnn α) (Ne.symm h), fun h => h.ne'⟩
  intro α hα β hβ u hu
  rw [hmem] at hα hβ
  -- Since `∑ α = ∑ β = d` and `β u < α u`, there exists `v` with `α v < β v`.
  have hex : ∃ v : Option (Fin n), α v < β v := by
    by_contra hall
    push Not at hall
    have hsum_ge : ∑ a : Option (Fin n), β a < ∑ a : Option (Fin n), α a :=
      Finset.sum_lt_sum (fun a _ => hall a) ⟨u, Finset.mem_univ u, hu⟩
    rw [← degree_eq_sum β, ← degree_eq_sum α, hα.1, hβ.1] at hsum_ge
    exact lt_irrefl d hsum_ge
  rcases hex with ⟨v, hv⟩
  refine ⟨v, hv, (hmem _).mpr ⟨?_, ?_⟩⟩
  · -- Degree is preserved (`d - 1 + 1 = d`).
    rw [degree_eq_sum]
    have hαu : 1 ≤ α u := by omega
    have hsum : ∑ a : Option (Fin n),
        ((α - Finsupp.single u 1 + Finsupp.single v 1 : Option (Fin n) →₀ ℕ) a) =
        (∑ a : Option (Fin n), α a) := by
      have hne : u ≠ v := fun h => by subst h; omega
      have hs1 : ∑ a : Option (Fin n),
          ((α - Finsupp.single u 1 + Finsupp.single v 1 : Option (Fin n) →₀ ℕ) a) + 1 =
          (∑ a : Option (Fin n), α a) + 1 := by
        have hstep : ∀ a : Option (Fin n),
            ((α - Finsupp.single u 1 + Finsupp.single v 1 : Option (Fin n) →₀ ℕ) a) +
              (if a = u then 1 else 0) =
            α a + (if a = v then 1 else 0) := by
          intro a
          by_cases hau : a = u
          · subst hau; simp [hne]; omega
          · by_cases hav : a = v
            · subst hav; simp [hau]
            · simp [hau, hav]
        have hsum_eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ => hstep a)
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_eq
        exact hsum_eq
      omega
    rw [hsum, ← degree_eq_sum α, hα.1]
  · intro i
    have hβi : β (some i) ≤ 1 := hβ.2 i
    have hαi : α (some i) ≤ 1 := hα.2 i
    by_cases hv_eq : some i = v
    · subst hv_eq
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hv_eq, add_zero]
      omega

lemma pderivMulti_eq_zero_of_two_x {d : ℕ} {P : MvPolynomial (Option (Fin n)) ℝ}
    (hP : SquarefreeSupport d P) {γ : Option (Fin n) →₀ ℕ}
    {j : Fin n} (hj : 2 ≤ γ (some j)) :
    pderivMulti γ P = 0 := by
  ext α
  rw [coeff_pderivMulti]
  have hc0 : P.coeff (α + γ) = 0 := by
    by_contra hne
    have hpos : 0 < P.coeff (α + γ) := lt_of_le_of_ne (hP.2.1 _) (Ne.symm hne)
    have hle := ((hP.2.2 _).mp hpos).2 j
    simp only [Finsupp.add_apply] at hle
    omega
  rw [hc0, zero_mul]
  rfl

/-- **Lemma 2.3 (`lem:coord-avg`):** Coordinate averaging preserves `SquarefreeSupport n` and
`IsLorentzian n` whenever the polynomials share the same `x_i`-partial derivative. -/
theorem coord_averaging_lorentzian {τ : Type*} (s : Finset τ)
    (P : τ → MvPolynomial (Option (Fin n)) ℝ) (p : τ → ℝ) (i : Fin n)
    (hp_nn : ∀ t ∈ s, 0 ≤ p t)
    (hp_pos : ∃ t ∈ s, 0 < p t)
    (hP_sf : ∀ t ∈ s, SquarefreeSupport n (P t))
    (hP_lor : ∀ t ∈ s, IsLorentzian n (P t))
    (hshared : ∀ t₁ ∈ s, ∀ t₂ ∈ s,
      MvPolynomial.pderiv (some i) (P t₁) = MvPolynomial.pderiv (some i) (P t₂)) :
    let Q := ∑ t ∈ s, C (p t) * P t
    SquarefreeSupport n Q ∧ IsLorentzian n Q := by
  intro Q
  -- Step 1: `SquarefreeSupport n Q`.
  have hQ_hom : Q.IsHomogeneous n := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun t ht => ?_
    simpa using (MvPolynomial.isHomogeneous_C _ (p t)).mul (hP_sf t ht).1
  have hQ_nn : ∀ α, 0 ≤ Q.coeff α := by
    intro α
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    exact Finset.sum_nonneg fun t ht => mul_nonneg (hp_nn t ht) ((hP_sf t ht).2.1 α)
  have hQ_sf : SquarefreeSupport n Q := by
    refine ⟨hQ_hom, hQ_nn, fun α => ?_⟩
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    constructor
    · intro hpos
      by_contra hnot
      have h0 : ∑ t ∈ s, p t * (P t).coeff α = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hct0 : (P t).coeff α = 0 := by
          by_contra hne
          exact hnot (((hP_sf t ht).2.2 α).mp (lt_of_le_of_ne ((hP_sf t ht).2.1 α) (Ne.symm hne)))
        rw [hct0, mul_zero]
      linarith
    · intro hcond
      rcases hp_pos with ⟨t₀, ht₀, hpt₀⟩
      refine Finset.sum_pos' (fun t ht => mul_nonneg (hp_nn t ht) ((hP_sf t ht).2.1 α))
        ⟨t₀, ht₀, mul_pos hpt₀ (((hP_sf t₀ ht₀).2.2 α).mpr hcond)⟩
  refine ⟨hQ_sf, hQ_hom, hQ_nn, squarefreeSupport_mconvex hQ_sf, ?_⟩
  -- Step 2: Order-`(n - 2)` Hessian signature using Lemma 2.2 (`common_isotropic_row_convex`).
  intro hn2 γ hγ
  by_cases htwo : ∃ j : Fin n, 2 ≤ γ (some j)
  · rcases htwo with ⟨j, hj⟩
    rw [pderivMulti_eq_zero_of_two_x hQ_sf hj, quadHessian_zero]
    exact atMostOnePosEig_zero
  push Not at htwo
  have hγ_le : ∀ j : Fin n, γ (some j) ≤ 1 := fun j => by have := htwo j; omega
  rcases hp_pos with ⟨t₀, ht₀, hpt₀⟩
  by_cases hγi : 1 ≤ γ (some i)
  · -- `∂^γ` contains `∂_{x_i}`, so `∂^γ (P t)` is independent of `t ∈ s`.
    let γ' : Option (Fin n) →₀ ℕ := γ - Finsupp.single (some i) 1
    have hγ_eq : γ = γ' + Finsupp.single (some i) 1 := by
      ext a
      by_cases ha : a = some i
      · subst ha; simp [γ']; omega
      · simp [γ', ha]
    have hsame : ∀ t ∈ s, pderivMulti γ (P t) = pderivMulti γ (P t₀) := by
      intro t ht
      rw [hγ_eq, pderivMulti_add, pderivMulti_single_one,
        pderivMulti_add, pderivMulti_single_one, hshared t ht t₀ ht₀]
    have hQderiv : pderivMulti γ Q = C (∑ t ∈ s, p t) * pderivMulti γ (P t₀) := by
      simp only [Q, pderivMulti_sum, pderivMulti_C_mul]
      rw [Finset.sum_congr rfl (fun t ht => by rw [hsame t ht]), ← Finset.sum_mul, map_sum]
    rw [hQderiv, quadHessian_C_mul]
    exact atMostOnePosEig_smul ((hP_lor t₀ ht₀).2.2.2 hn2 γ hγ)
      (Finset.sum_nonneg fun t ht => hp_nn t ht)
  · -- `γ (some i) = 0`: apply Lemma 2.2 with `e = e_{x_i}` and common row `r = H_t e_{x_i}`.
    have hγi0 : γ (some i) = 0 := by omega
    have hQhess : quadHessian (pderivMulti γ Q) =
        ∑ t ∈ s, p t • quadHessian (pderivMulti γ (P t)) := by
      simp only [Q, pderivMulti_sum, pderivMulti_C_mul, quadHessian_sum, quadHessian_C_mul]
    rw [hQhess]
    let e : Option (Fin n) → ℝ := Pi.single (some i) 1
    let r : Option (Fin n) → ℝ := (quadHessian (pderivMulti γ (P t₀))).mulVec e
    have hcol : ∀ t ∈ s, (quadHessian (pderivMulti γ (P t))).mulVec e = r := by
      intro t ht
      ext a
      simp only [r, Matrix.mulVec, dotProduct, e, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, quadHessian, Matrix.of_apply]
      rw [pderivMulti_comm_pderiv γ (some i) (P t), pderivMulti_comm_pderiv γ (some i) (P t₀),
        hshared t ht t₀ ht₀]
    have hiso : dotProduct e r = 0 := by
      simp only [e, r, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        quadHessian, Matrix.of_apply]
      have h2 : MvPolynomial.pderiv (some i) (MvPolynomial.pderiv (some i) (pderivMulti γ (P t₀))) =
          pderivMulti (γ + Finsupp.single (some i) 2) (P t₀) := by
        have h1 : Finsupp.single (some i) 2 = Finsupp.single (some i) 1 + Finsupp.single (some i) 1 := by
          rw [← Finsupp.single_add]
        rw [h1, ← add_assoc, pderivMulti_add_single_one, pderivMulti_add_single_one]
      rw [h2, pderivMulti_eq_zero_of_two_x (hP_sf t₀ ht₀) (j := i) (by simp)]
      simp
    have hr_ne : r ≠ 0 := by
      intro h0
      have hrz : r none = 0 := congrFun h0 none
      simp only [r, Matrix.mulVec, dotProduct, e, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, quadHessian, Matrix.of_apply] at hrz
      -- `r none = (pderiv none (pderiv (some i) (pderivMulti γ (P t₀)))).coeff 0 > 0`.
      have hderiv_eq : MvPolynomial.pderiv none (MvPolynomial.pderiv (some i) (pderivMulti γ (P t₀))) =
          pderivMulti (γ + Finsupp.single (some i) 1 + Finsupp.single none 1) (P t₀) := by
        rw [pderivMulti_add_single_one, pderivMulti_add_single_one]
      rw [hderiv_eq, coeff_pderivMulti] at hrz
      have hpos_coeff : 0 < (P t₀).coeff (0 + (γ + Finsupp.single (some i) 1 + Finsupp.single none 1)) := by
        apply ((hP_sf t₀ ht₀).2.2 _).mpr
        refine ⟨?_, fun j => ?_⟩
        · rw [zero_add, degree_add', degree_add', Finsupp.degree_single,
            Finsupp.degree_single, hγ]
          omega
        · rw [zero_add]
          by_cases hji : j = i
          · subst hji; simp [hγi0]
          · simp [hji, hγ_le j]
      have hpos_prod : 0 < ∏ a : Option (Fin n),
          (Nat.descFactorial
            ((0 : Option (Fin n) →₀ ℕ) a +
              ((γ + Finsupp.single (some i) 1 + Finsupp.single none 1 : Option (Fin n) →₀ ℕ) a))
            ((γ + Finsupp.single (some i) 1 + Finsupp.single none 1 : Option (Fin n) →₀ ℕ) a) : ℝ) := by
        refine Finset.prod_pos fun a _ => ?_
        simp only [Finsupp.zero_apply, zero_add, Nat.descFactorial_self]
        exact_mod_cast Nat.factorial_pos _
      have hmul_pos := mul_pos hpos_coeff hpos_prod
      linarith
    exact common_isotropic_row_convex s (fun t => quadHessian (pderivMulti γ (P t))) p e r
      (fun t ht => (hP_lor t ht).2.2.2 hn2 γ hγ) hp_nn hr_ne hcol hiso

/-- **Proposition 3.1 (`prop:dir-deriv`):** Self-contained linear-algebraic proof (via our
symmetric Perron-Frobenius lemma) that for `d ≥ 3`, every strictly positive directional
derivative `D_v P` preserves `SquarefreeSupport` and `IsLorentzian`. -/
theorem dirDeriv_preserves_lorentzian {d : ℕ} {P : MvPolynomial (Option (Fin n)) ℝ}
    (hd : 3 ≤ d) (hP_sf : SquarefreeSupport d P) (hP_lor : IsLorentzian d P)
    {v : Option (Fin n) → ℝ} (hv : ∀ a, 0 < v a) :
    SquarefreeSupport (d - 1) (dirDeriv v P) ∧ IsLorentzian (d - 1) (dirDeriv v P) := by
  have hd1 : d = (d - 1) + 1 := by omega
  have hQ_hom : (dirDeriv v P).IsHomogeneous (d - 1) :=
    dirDeriv_isHomogeneous (hd1 ▸ hP_sf.1) v
  have hQ_coeff : ∀ α, (dirDeriv v P).coeff α =
      ∑ a : Option (Fin n), v a * (P.coeff (α + Finsupp.single a 1) * ((α a + 1 : ℕ) : ℝ)) := by
    intro α
    simp only [dirDeriv, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv,
      Nat.cast_add, Nat.cast_one]
  have hQ_nn : ∀ α, 0 ≤ (dirDeriv v P).coeff α := by
    intro α
    rw [hQ_coeff]
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (hv a).le (mul_nonneg (hP_sf.2.1 _) (Nat.cast_nonneg _))
  have hQ_sf : SquarefreeSupport (d - 1) (dirDeriv v P) := by
    refine ⟨hQ_hom, hQ_nn, fun α => ?_⟩
    rw [hQ_coeff]
    constructor
    · intro hpos
      by_contra hnot
      have h0 : ∑ a : Option (Fin n), v a * (P.coeff (α + Finsupp.single a 1) * ((α a + 1 : ℕ) : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hc0 : P.coeff (α + Finsupp.single a 1) = 0 := by
          by_contra hne
          have hcond := (hP_sf.2.2 _).mp (lt_of_le_of_ne (hP_sf.2.1 _) (Ne.symm hne))
          apply hnot
          refine ⟨?_, fun j => ?_⟩
          · have hdeg := hcond.1
            rw [degree_add', Finsupp.degree_single] at hdeg
            omega
          · have hj := hcond.2 j
            simp only [Finsupp.add_apply] at hj
            omega
        rw [hc0, zero_mul, mul_zero]
      linarith
    · rintro ⟨hdeg, hsq⟩
      refine Finset.sum_pos'
        (fun a _ => mul_nonneg (hv a).le (mul_nonneg (hP_sf.2.1 _) (Nat.cast_nonneg _)))
        ⟨none, Finset.mem_univ none, mul_pos (hv none) (mul_pos ?_ (by positivity))⟩
      apply (hP_sf.2.2 _).mpr
      refine ⟨?_, fun j => ?_⟩
      · rw [degree_add', Finsupp.degree_single, hdeg]; omega
      · simp [hsq j]
  refine ⟨hQ_sf, hQ_hom, hQ_nn, squarefreeSupport_mconvex hQ_sf, ?_⟩
  -- Signature step: let `γ` have degree `(d - 1) - 2 = d - 3`.
  intro _ γ hγ
  by_cases htwo : ∃ j : Fin n, 2 ≤ γ (some j)
  · rcases htwo with ⟨j, hj⟩
    rw [pderivMulti_eq_zero_of_two_x hQ_sf hj, quadHessian_zero]
    exact atMostOnePosEig_zero
  push Not at htwo
  have hγ_le : ∀ j : Fin n, γ (some j) ≤ 1 := fun j => by have := htwo j; omega
  -- Let `C := pderivMulti γ P` (homogeneous cubic of degree 3), and let `Act` be the active
  -- coordinates: `none` (`z`) together with `some j` where `γ (some j) = 0`.
  let Cpoly : MvPolynomial (Option (Fin n)) ℝ := pderivMulti γ P
  have hC_deriv : pderivMulti γ (dirDeriv v P) = dirDeriv v Cpoly :=
    (dirDeriv_pderivMulti_comm v γ P).symm
  rw [hC_deriv]
  let Afull : Matrix (Option (Fin n)) (Option (Fin n)) ℝ := quadHessian (dirDeriv v Cpoly)
  -- Active indices: `a` is active iff `a = none ∨ γ a = 0`.
  let isActive : Option (Fin n) → Prop := fun a => a = none ∨ γ a = 0
  let Act := {a : Option (Fin n) // isActive a}
  -- Inactive indices have zero rows and columns in `Afull` (and zero `pderiv a Cpoly`).
  have hinactive_zero : ∀ a : Option (Fin n), ¬ isActive a →
      MvPolynomial.pderiv a Cpoly = 0 := by
    intro a ha
    cases a with
    | none => exact absurd (Or.inl rfl) ha
    | some j =>
      have hj1 : γ (some j) = 1 := by
        have hne0 : γ (some j) ≠ 0 := fun h => ha (Or.inr h)
        have hle := hγ_le j
        omega
      have h2 : MvPolynomial.pderiv (some j) Cpoly =
          pderivMulti (γ + Finsupp.single (some j) 1) P := by
        dsimp only [Cpoly]; rw [pderivMulti_add_single_one]
      rw [h2]
      exact pderivMulti_eq_zero_of_two_x hP_sf (j := j) (by simp [hj1])
  have hAfull_inactive_left : ∀ a b, ¬ isActive a → Afull a b = 0 := by
    intro a b ha
    simp only [Afull, quadHessian, Matrix.of_apply]
    rw [← dirDeriv_pderiv_comm, ← dirDeriv_pderiv_comm, MvPolynomial.pderiv_comm a b,
      hinactive_zero a ha]
    simp [dirDeriv_zero]
  have hAfull_inactive_right : ∀ a b, ¬ isActive b → Afull a b = 0 := by
    intro a b hb
    have hT : Afullᵀ = Afull := (isHermitian_iff_transpose_eq Afull).mp (quadHessian_isHermitian _)
    have : Afull a b = Afull b a := congrFun (congrFun hT b) a
    rw [this]
    exact hAfull_inactive_left b a hb
  -- Restrict to `A : Matrix Act Act ℝ` and prove `AtMostOnePosEig A` via symmetric Perron-Frobenius.
  let A : Matrix Act Act ℝ := Afull.submatrix Subtype.val Subtype.val
  let vAct : Act → ℝ := fun a => v a.1
  let H_act : Act → Matrix Act Act ℝ :=
    fun a => (quadHessian (MvPolynomial.pderiv a.1 Cpoly)).submatrix Subtype.val Subtype.val
  have hsub_sum : ∀ f : Option (Fin n) → ℝ,
      (∑ a : Act, f a.1) = ∑ x ∈ Finset.univ.filter isActive, f x := fun f =>
    (Finset.sum_subtype (Finset.univ.filter isActive) (fun x => by simp) f).symm
  have hA_eq_sum : A = ∑ a : Act, vAct a • H_act a := by
    ext b c
    simp only [A, Afull, H_act, vAct, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, quadHessian, Matrix.of_apply, dirDeriv, map_sum, MvPolynomial.pderiv_C_mul,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    rw [hsub_sum (fun a => v a * (MvPolynomial.pderiv b.1 (MvPolynomial.pderiv c.1 (MvPolynomial.pderiv a Cpoly))).coeff 0)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · rfl
    · simp [hinactive_zero a ha]
  have hH_atMost : ∀ a : Act, AtMostOnePosEig (H_act a) := by
    intro a
    refine atMostOnePosEig_submatrix ?_ Subtype.val
    have hdeg_a : (γ + Finsupp.single a.1 1).degree = d - 2 := by
      rw [degree_add', Finsupp.degree_single, hγ]; omega
    have hder : MvPolynomial.pderiv a.1 Cpoly = pderivMulti (γ + Finsupp.single a.1 1) P := by
      dsimp only [Cpoly]; rw [pderivMulti_add_single_one]
    rw [hder]
    exact hP_lor.2.2.2 (by omega) (γ + Finsupp.single a.1 1) hdeg_a
  have hHv_eq : ∀ a : Act, (H_act a).mulVec vAct = fun b => A b a := by
    intro a
    ext b
    simp only [Matrix.mulVec, dotProduct, H_act, vAct, A, Afull, Matrix.submatrix_apply,
      quadHessian, Matrix.of_apply, dirDeriv, map_sum, MvPolynomial.pderiv_C_mul,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    rw [hsub_sum (fun c => (MvPolynomial.pderiv b.1 (MvPolynomial.pderiv c (MvPolynomial.pderiv a.1 Cpoly))).coeff 0 * v c)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · rw [mul_comm (v c)]
      congr 1
      rw [MvPolynomial.pderiv_comm c a.1]
    · simp [hinactive_zero c hc]
  have hA_nn : ∀ a b : Act, 0 ≤ A a b := by
    intro a b
    simp only [A, Afull, Matrix.submatrix_apply, quadHessian, Matrix.of_apply, dirDeriv,
      map_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    refine Finset.sum_nonneg fun c _ => mul_nonneg (hv c).le ?_
    have hder : MvPolynomial.pderiv a.1 (MvPolynomial.pderiv b.1 (MvPolynomial.pderiv c Cpoly)) =
        pderivMulti (γ + Finsupp.single c 1 + Finsupp.single b.1 1 + Finsupp.single a.1 1) P := by
      dsimp only [Cpoly]
      rw [pderivMulti_add_single_one, pderivMulti_add_single_one, pderivMulti_add_single_one]
    rw [hder]
    exact coeff_pderivMulti_nonneg hP_sf.2.1 _ 0
  let zAct : Act := ⟨none, Or.inl rfl⟩
  have hA_z_pos : ∀ b : Act, 0 < A zAct b := by
    intro b
    simp only [A, Afull, zAct, Matrix.submatrix_apply, quadHessian, Matrix.of_apply, dirDeriv,
      map_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    refine Finset.sum_pos' (fun c _ => mul_nonneg (hv c).le ?_) ⟨none, Finset.mem_univ none, ?_⟩
    · have hder : MvPolynomial.pderiv none (MvPolynomial.pderiv b.1 (MvPolynomial.pderiv c Cpoly)) =
          pderivMulti (γ + Finsupp.single c 1 + Finsupp.single b.1 1 + Finsupp.single none 1) P := by
        dsimp only [Cpoly]
        rw [pderivMulti_add_single_one, pderivMulti_add_single_one, pderivMulti_add_single_one]
      rw [hder]
      exact coeff_pderivMulti_nonneg hP_sf.2.1 _ 0
    · refine mul_pos (hv none) ?_
      have hder : MvPolynomial.pderiv none (MvPolynomial.pderiv b.1 (MvPolynomial.pderiv none Cpoly)) =
          pderivMulti (γ + Finsupp.single none 1 + Finsupp.single b.1 1 + Finsupp.single none 1) P := by
        dsimp only [Cpoly]
        rw [pderivMulti_add_single_one, pderivMulti_add_single_one, pderivMulti_add_single_one]
      rw [hder, coeff_pderivMulti]
      refine mul_pos ((hP_sf.2.2 _).mpr ⟨?_, fun j => ?_⟩) ?_
      · simp only [zero_add, degree_add', Finsupp.degree_single, hγ]
        omega
      · rw [zero_add]
        rcases b with ⟨bval, hb⟩
        cases bval with
        | none => simp [hγ_le j]
        | some k =>
          have hk0 : γ (some k) = 0 := hb.resolve_left (by simp)
          by_cases hjk : j = k
          · subst hjk; simp [hk0]
          · simp [hjk, hγ_le j]
      · refine Finset.prod_pos fun a _ => ?_
        simp only [Finsupp.zero_apply, zero_add, Nat.descFactorial_self]
        exact_mod_cast Nat.factorial_pos _
  have hA_symm : A.IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    ext a b
    have hT : Afullᵀ = Afull := (isHermitian_iff_transpose_eq _).mp (quadHessian_isHermitian _)
    exact congrFun (congrFun hT a.1) b.1
  have hAv_pos : ∀ a : Act, 0 < (A.mulVec vAct) a := by
    intro a
    have hAz_pos : 0 < A a zAct := by
      have hT : Aᵀ = A := (isHermitian_iff_transpose_eq A).mp hA_symm
      have : A a zAct = A zAct a := congrFun (congrFun hT zAct) a
      rw [this]; exact hA_z_pos a
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_pos' (fun b _ => mul_nonneg (hA_nn a b) (hv b.1).le)
      ⟨zAct, Finset.mem_univ zAct, mul_pos hAz_pos (hv none)⟩
  -- Construct `D_a = (A v)_a / v_a > 0`, `s_a = √D_a > 0`, `Q_{a,b} = A_{a,b} / (s_a s_b)`, `u_a = s_a v_a`.
  let dVec : Act → ℝ := fun a => (A.mulVec vAct) a / vAct a
  have hdVec_pos : ∀ a : Act, 0 < dVec a := fun a => div_pos (hAv_pos a) (hv a.1)
  let sVec : Act → ℝ := fun a => Real.sqrt (dVec a)
  have hsVec_pos : ∀ a : Act, 0 < sVec a := fun a => Real.sqrt_pos.mpr (hdVec_pos a)
  have hsVec_sq : ∀ a : Act, (sVec a) ^ 2 = dVec a := fun a => Real.sq_sqrt (hdVec_pos a).le
  let Qmat : Matrix Act Act ℝ := Matrix.of fun a b => A a b / (sVec a * sVec b)
  let uVec : Act → ℝ := fun a => sVec a * vAct a
  have hQmat_symm : Qmat.IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    ext a b
    have hT : Aᵀ = A := (isHermitian_iff_transpose_eq A).mp hA_symm
    have hab : A b a = A a b := congrFun (congrFun hT a) b
    simp [Qmat, hab, mul_comm]
  have hQmat_nn : ∀ a b : Act, 0 ≤ Qmat a b := fun a b =>
    div_nonneg (hA_nn a b) (mul_pos (hsVec_pos a) (hsVec_pos b)).le
  have hQmat_z : ∀ b : Act, 0 < Qmat zAct b := fun b =>
    div_pos (hA_z_pos b) (mul_pos (hsVec_pos zAct) (hsVec_pos b))
  have huVec_pos : ∀ a : Act, 0 < uVec a := fun a => mul_pos (hsVec_pos a) (hv a.1)
  have hQu : Qmat.mulVec uVec = uVec := by
    ext a
    simp only [Matrix.mulVec, dotProduct, Qmat, Matrix.of_apply, uVec]
    have hstep : ∀ b : Act, A a b / (sVec a * sVec b) * (sVec b * vAct b) =
        (A a b * vAct b) / sVec a := by
      intro b
      have hsa : sVec a ≠ 0 := (hsVec_pos a).ne'
      have hsb : sVec b ≠ 0 := (hsVec_pos b).ne'
      field_simp [hsa, hsb]
    simp_rw [hstep, ← Finset.sum_div]
    have hAv_eq : (∑ b : Act, A a b * vAct b) = (A.mulVec vAct) a := rfl
    rw [hAv_eq]
    have hsq := hsVec_sq a
    have hsa : sVec a ≠ 0 := (hsVec_pos a).ne'
    have hva : vAct a ≠ 0 := (hv a.1).ne'
    have hAv : (A.mulVec vAct) a = sVec a ^ 2 * vAct a := by
      rw [hsq]; exact (div_mul_cancel₀ _ hva).symm
    rw [hAv]
    field_simp [hsa]
  -- Prove `Qmat ≼ Qmat²` from the rank-one upper bound on each `H_act a`.
  have hQ_le_Q2 : ∀ y : Act → ℝ,
      dotProduct y (Qmat.mulVec y) ≤ dotProduct y ((Qmat * Qmat).mulVec y) := by
    intro y
    let x : Act → ℝ := fun a => y a / sVec a
    have hLHS : dotProduct y (Qmat.mulVec y) = dotProduct x (A.mulVec x) := by
      simp only [dotProduct, Matrix.mulVec, Qmat, Matrix.of_apply, x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hsa : sVec a ≠ 0 := (hsVec_pos a).ne'
      have hsb : sVec b ≠ 0 := (hsVec_pos b).ne'
      field_simp [hsa, hsb]
    have hRHS : dotProduct y ((Qmat * Qmat).mulVec y) =
        ∑ a : Act, ((A.mulVec x) a) ^ 2 / dVec a := by
      have hQT : Qmatᵀ = Qmat := (isHermitian_iff_transpose_eq Qmat).mp hQmat_symm
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec]
      conv_lhs => rw [← hQT, Matrix.vecMul_transpose, hQT]
      simp only [dotProduct, Matrix.mulVec, Qmat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hrow : (∑ b : Act, A a b / (sVec a * sVec b) * y b) =
          (∑ b : Act, A a b * x b) / sVec a := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [x]
        have hsa : sVec a ≠ 0 := (hsVec_pos a).ne'
        have hsb : sVec b ≠ 0 := (hsVec_pos b).ne'
        field_simp [hsa, hsb]
      rw [hrow, ← sq, div_pow, hsVec_sq a]
    rw [hLHS, hRHS]
    -- Expand `xᵀ A x = ∑ a, vAct a * (xᵀ (H_act a) x)` and apply `rank_one_upper_bound`.
    have hA_exp : dotProduct x (A.mulVec x) =
        ∑ a : Act, vAct a * dotProduct x ((H_act a).mulVec x) := by
      rw [hA_eq_sum]
      simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    rw [hA_exp]
    refine Finset.sum_le_sum fun a _ => ?_
    have hvHv : dotProduct vAct ((H_act a).mulVec vAct) = (A.mulVec vAct) a := by
      rw [hHv_eq a]
      have hT : Aᵀ = A := (isHermitian_iff_transpose_eq A).mp hA_symm
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hab : A b a = A a b := congrFun (congrFun hT a) b
      rw [hab, mul_comm]
    have hxHv : dotProduct x ((H_act a).mulVec vAct) = (A.mulVec x) a := by
      rw [hHv_eq a]
      have hT : Aᵀ = A := (isHermitian_iff_transpose_eq A).mp hA_symm
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hab : A b a = A a b := congrFun (congrFun hT a) b
      rw [hab, mul_comm]
    have hpos_a : 0 < dotProduct vAct ((H_act a).mulVec vAct) := by
      rw [hvHv]; exact hAv_pos a
    have hbound := rank_one_upper_bound (hH_atMost a) hpos_a x
    rw [hvHv, hxHv] at hbound
    have hmul := mul_le_mul_of_nonneg_left hbound (hv a.1).le
    have hEq : vAct a * ((A.mulVec x) a ^ 2 / (A.mulVec vAct) a) =
        ((A.mulVec x) a) ^ 2 / dVec a := by
      dsimp only [dVec]
      have hva : vAct a ≠ 0 := (hv a.1).ne'
      have hAva : (A.mulVec vAct) a ≠ 0 := (hAv_pos a).ne'
      field_simp [hva, hAva]
    rwa [hEq] at hmul
  -- Conclude `AtMostOnePosEig Qmat` by symmetric Perron-Frobenius!
  have hQ_atMost : AtMostOnePosEig Qmat :=
    symm_perron_frobenius_atMostOnePosEig hQmat_symm hQmat_nn hQmat_z huVec_pos hQu hQ_le_Q2
  -- Lift `AtMostOnePosEig Qmat` -> `AtMostOnePosEig A` -> `AtMostOnePosEig Afull`!
  have hA_atMost : AtMostOnePosEig A := by
    let Sdiag : Matrix Act Act ℝ := Matrix.diagonal sVec
    have hcongr : Sdiagᵀ * Qmat * Sdiag = A := by
      ext a b
      simp only [Sdiag, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Qmat, Matrix.of_apply]
      have hsa : sVec a ≠ 0 := (hsVec_pos a).ne'
      have hsb : sVec b ≠ 0 := (hsVec_pos b).ne'
      field_simp [hsa, hsb]
    rw [← hcongr]
    exact atMostOnePosEig_congr hQ_atMost Sdiag
  -- Lift `A` back to `Afull` via the projection matrix `T` onto active coordinates.
  let T : Matrix Act (Option (Fin n)) ℝ :=
    Matrix.of fun a b => if a.1 = b then 1 else 0
  have hfull_eq : Tᵀ * A * T = Afull := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, T, Matrix.of_apply, A,
      Matrix.submatrix_apply]
    by_cases ha : isActive a
    · by_cases hb : isActive b
      · have h1 : ∀ c : Act, (∑ d : Act, (if d.1 = a then (1 : ℝ) else 0) * Afull d.1 c.1) =
            Afull a c.1 := by
          intro c
          rw [Finset.sum_eq_single (⟨a, ha⟩ : Act)]
          · simp
          · intro d _ hd
            have hne : d.1 ≠ a := fun h => hd (Subtype.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [h1]
        rw [Finset.sum_eq_single (⟨b, hb⟩ : Act)]
        · simp
        · intro c _ hc
          have hne : c.1 ≠ b := fun h => hc (Subtype.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hAfull_inactive_right a b hb]
        refine Finset.sum_eq_zero fun c _ => ?_
        have hne : c.1 ≠ b := fun h => hb (h ▸ c.2)
        simp [hne]
    · rw [hAfull_inactive_left a b ha]
      refine Finset.sum_eq_zero fun c _ => ?_
      have h0 : ∑ d : Act, (if d.1 = a then (1 : ℝ) else 0) * Afull d.1 c.1 = 0 := by
        refine Finset.sum_eq_zero fun d _ => ?_
        have hne : d.1 ≠ a := fun h => ha (h ▸ d.2)
        simp [hne]
      rw [h0, zero_mul]
  change AtMostOnePosEig Afull
  rw [← hfull_eq]
  exact atMostOnePosEig_congr hA_atMost T

/-- Iterated version of Proposition 3.1: applying `k` strictly positive directional derivatives
preserves `SquarefreeSupport` and `IsLorentzian` as long as `d - k ≥ 2`. -/
theorem dirDeriv_iterate_preserves_lorentzian {d k : ℕ} {P : MvPolynomial (Option (Fin n)) ℝ}
    (hdk : 2 ≤ d - k) (hP_sf : SquarefreeSupport d P) (hP_lor : IsLorentzian d P)
    {v : Option (Fin n) → ℝ} (hv : ∀ a, 0 < v a) :
    SquarefreeSupport (d - k) ((dirDeriv v)^[k] P) ∧
    IsLorentzian (d - k) ((dirDeriv v)^[k] P) := by
  induction k with
  | zero => simpa using ⟨hP_sf, hP_lor⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨hsf, hlor⟩
    rw [Function.iterate_succ_apply']
    have h3 : 3 ≤ d - k := by omega
    have hstep := dirDeriv_preserves_lorentzian h3 hsf hlor hv
    have hsub : d - k - 1 = d - (k + 1) := by omega
    rwa [hsub] at hstep

/-- **Undifferentiated Hessian signature at strictly positive points:** If `n ≥ 2`,
`SquarefreeSupport n P`, and `IsLorentzian n P`, then for every strictly positive point `v > 0`,
`hessianAt P v` has **exactly one** positive eigenvalue. -/
theorem hessianAt_exactlyOnePosEig_of_squarefree {d : ℕ} {P : MvPolynomial (Option (Fin n)) ℝ}
    (hd : 2 ≤ d) (hP_sf : SquarefreeSupport d P) (hP_lor : IsLorentzian d P)
    {v : Option (Fin n) → ℝ} (hv : ∀ a, 0 < v a) :
    ExactlyOnePosEig (hessianAt P v) := by
  have hiter := dirDeriv_iterate_preserves_lorentzian (k := d - 2) (by omega) hP_sf hP_lor hv
  have hlor2 : IsLorentzian 2 ((dirDeriv v)^[d - 2] P) := by
    convert hiter.2 using 1; omega
  have hquad_atMost : AtMostOnePosEig (quadHessian ((dirDeriv v)^[d - 2] P)) := by
    have h := hlor2.2.2.2 (le_refl 2) 0 (by simp)
    rwa [pderivMulti_zero] at h
  have hscale := hessianAt_eq_dirDeriv_quadHessian hP_sf.1 hd v
  have hfac_pos : (0 : ℝ) < ((d - 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hatMost : AtMostOnePosEig (hessianAt P v) := by
    have h1 : hessianAt P v = (((d - 2).factorial : ℝ)⁻¹) • quadHessian ((dirDeriv v)^[d - 2] P) := by
      rw [← hscale, smul_smul, inv_mul_cancel₀ hfac_pos.ne', one_smul]
    rw [h1]
    exact atMostOnePosEig_smul hquad_atMost (inv_nonneg.mpr hfac_pos.le)
  -- Check `vᵀ (hessianAt P v) v = d (d - 1) P(v) > 0`.
  have hPv_pos : 0 < MvPolynomial.eval v P := by
    rw [MvPolynomial.eval_eq']
    have hα_mem : Finsupp.single (none : Option (Fin n)) d ∈ P.support := by
      rw [MvPolynomial.mem_support_iff]
      have hpos : 0 < P.coeff (Finsupp.single (none : Option (Fin n)) d) :=
        (hP_sf.2.2 _).mpr ⟨by simp [Finsupp.degree_single], fun j => by simp⟩
      exact hpos.ne'
    refine Finset.sum_pos' (fun α _ => mul_nonneg (hP_sf.2.1 α) ?_) ⟨Finsupp.single none d, hα_mem, ?_⟩
    · exact Finset.prod_nonneg fun a _ => pow_nonneg (hv a).le _
    · refine mul_pos ((hP_sf.2.2 _).mpr ⟨by simp [Finsupp.degree_single], fun j => by simp⟩) ?_
      exact Finset.prod_pos fun a _ => pow_pos (hv a) _
  have hquad_pos : 0 < dotProduct v ((hessianAt P v).mulVec v) := by
    rw [quadForm_hessianAt_self hP_sf.1 hd v]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
    exact mul_pos (mul_pos hd_pos hd1_pos) hPv_pos
  exact exactlyOnePosEig_of_atMostOne_of_pos hatMost hquad_pos

/-- **Bivariate specialization ULC lemma (self-contained via Proposition 3.1):**
For any degree-`n` polynomial `P(z, x) = ∑_{A ⊆ Fin n} c_A z^{|A|} ∏_{i ∉ A} x_i` with
`SquarefreeSupport n P` and `IsLorentzian n P`, letting `a_k := ∑_{|A| = k} c_A`, for every
`1 ≤ k ≤ n - 1` we have `k (n - k) a_k² ≥ (k + 1) (n - k + 1) a_{k - 1} a_{k + 1}`. -/
theorem ulc_of_squarefree_lorentzian {P : MvPolynomial (Option (Fin n)) ℝ}
    (c : Finset (Fin n) → ℝ)
    (hP_eq : P = ∑ A : Finset (Fin n),
      C (c A) * (X none ^ A.card * ∏ i ∈ Finset.univ \ A, X (some i)))
    (hP_sf : SquarefreeSupport n P) (hP_lor : IsLorentzian n P)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    let a : ℕ → ℝ := fun j => ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.card = j), c A
    (k : ℝ) * ((n - k : ℕ) : ℝ) * (a k) ^ 2 ≥
      ((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) * a (k - 1) * a (k + 1) := by
  intro a
  -- Directions `ez = (1, 0, ..., 0)` and `ex = (0, 1, ..., 1)`, approximated by `v_m = ex + (1/(m+1)) ez`
  -- and `w_m = ez + (1/(m+1)) ex`.
  let ez : Option (Fin n) → ℝ := fun idx => match idx with | none => 1 | Option.some _ => 0
  let ex : Option (Fin n) → ℝ := fun idx => match idx with | none => 0 | Option.some _ => 1
  let vseq : ℕ → Option (Fin n) → ℝ := fun m idx =>
    match idx with | none => ((m : ℝ) + 1)⁻¹ | Option.some _ => 1
  let wseq : ℕ → Option (Fin n) → ℝ := fun m idx =>
    match idx with | none => 1 | Option.some _ => ((m : ℝ) + 1)⁻¹
  have hv_pos : ∀ m idx, 0 < vseq m idx := fun m idx => by
    cases idx <;> simp [vseq]; positivity
  have hw_pos : ∀ m idx, 0 < wseq m idx := fun m idx => by
    cases idx <;> simp [wseq]; positivity
  -- Define `Q_m := (dirDeriv (wseq m))^[k - 1] ((dirDeriv (vseq m))^[n - k - 1] P)`.
  -- Its quadratic Hessian has `AtMostOnePosEig` for every `m` by Proposition 3.1!
  have hQ_atMost : ∀ m : ℕ,
      AtMostOnePosEig (quadHessian ((dirDeriv (wseq m))^[k - 1] ((dirDeriv (vseq m))^[n - k - 1] P))) := by
    intro m
    have h1 := dirDeriv_iterate_preserves_lorentzian (k := n - k - 1) (by omega) hP_sf hP_lor (hv_pos m)
    have h2 := dirDeriv_iterate_preserves_lorentzian (k := k - 1) (by omega) h1.1 h1.2 (hw_pos m)
    have hsub : n - (n - k - 1) - (k - 1) = 2 := by omega
    have hlor2 : IsLorentzian 2 ((dirDeriv (wseq m))^[k - 1] ((dirDeriv (vseq m))^[n - k - 1] P)) :=
      hsub ▸ h2.2
    have h := hlor2.2.2.2 (le_refl 2) 0 (by simp)
    rwa [pderivMulti_zero] at h
  -- Pull back each `quadHessian` to `Fin 2` via `T` with columns `ez` and `ex`.
  let T : Matrix (Option (Fin n)) (Fin 2) ℝ :=
    Matrix.of fun idx j => if j = 0 then ez idx else ex idx
  let H2seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun m => Tᵀ * quadHessian ((dirDeriv (wseq m))^[k - 1] ((dirDeriv (vseq m))^[n - k - 1] P)) * T
  let Qlim : MvPolynomial (Option (Fin n)) ℝ :=
    (dirDeriv ez)^[k - 1] ((dirDeriv ex)^[n - k - 1] P)
  let H2 : Matrix (Fin 2) (Fin 2) ℝ := Tᵀ * quadHessian Qlim * T
  -- Entrywise convergence `H2seq m → H2` because `quadHessian (dirDeriv ...)` is polynomial in the direction entries.
  have hcoeff_tendsto : ∀ (r : ℕ) (useq : ℕ → Option (Fin n) → ℝ) (ulim : Option (Fin n) → ℝ),
      (∀ idx, Filter.Tendsto (fun m => useq m idx) Filter.atTop (nhds (ulim idx))) →
      ∀ (Rseq : ℕ → MvPolynomial (Option (Fin n)) ℝ) (Rlim : MvPolynomial (Option (Fin n)) ℝ),
      (∀ α, Filter.Tendsto (fun m => (Rseq m).coeff α) Filter.atTop (nhds (Rlim.coeff α))) →
      ∀ α, Filter.Tendsto (fun m => ((dirDeriv (useq m))^[r] (Rseq m)).coeff α)
        Filter.atTop (nhds (((dirDeriv ulim)^[r] Rlim).coeff α)) := by
    intro r useq ulim hulim
    induction r with
    | zero => intro _ _ hR α; simpa using hR α
    | succ r ih =>
      intro Rseq Rlim hR α
      simp only [Function.iterate_succ_apply']
      have hstep : ∀ (u : Option (Fin n) → ℝ) (R : MvPolynomial (Option (Fin n)) ℝ),
          (dirDeriv u R).coeff α =
          ∑ idx : Option (Fin n), u idx * (R.coeff (α + Finsupp.single idx 1) * ((α idx + 1 : ℕ) : ℝ)) := by
        intro u R
        simp only [dirDeriv, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv,
          Nat.cast_add, Nat.cast_one]
      simp_rw [hstep]
      refine tendsto_finset_sum_real Finset.univ _ _ fun idx _ => ?_
      exact (hulim idx).mul ((ih Rseq Rlim hR (α + Finsupp.single idx 1)).mul_const _)
  have hv_lim : ∀ idx, Filter.Tendsto (fun m => vseq m idx) Filter.atTop (nhds (ex idx)) := by
    intro idx
    cases idx with
    | none =>
      simp only [vseq, ex]
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    | some j => simp [vseq, ex]
  have hw_lim : ∀ idx, Filter.Tendsto (fun m => wseq m idx) Filter.atTop (nhds (ez idx)) := by
    intro idx
    cases idx with
    | none => simp [wseq, ez]
    | some j =>
      simp only [wseq, ez]
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hQ_lim : ∀ α, Filter.Tendsto
      (fun m => ((dirDeriv (wseq m))^[k - 1] ((dirDeriv (vseq m))^[n - k - 1] P)).coeff α)
      Filter.atTop (nhds (Qlim.coeff α)) := by
    refine hcoeff_tendsto (k - 1) wseq ez hw_lim _ _ ?_
    exact hcoeff_tendsto (n - k - 1) vseq ex hv_lim (fun _ => P) P (fun _ => tendsto_const_nhds)
  have hH2_lim : ∀ i j : Fin 2, Filter.Tendsto (fun m => H2seq m i j) Filter.atTop (nhds (H2 i j)) := by
    intro i j
    simp only [H2seq, H2, Matrix.mul_apply, Matrix.transpose_apply]
    refine tendsto_finset_sum_real Finset.univ _ _ fun b _ => ?_
    refine Filter.Tendsto.mul_const (T b j) ?_
    refine tendsto_finset_sum_real Finset.univ _ _ fun c _ => ?_
    refine Filter.Tendsto.const_mul (T c i) ?_
    simp only [quadHessian_apply]
    split_ifs
    · exact (hQ_lim _).const_mul 2
    · exact hQ_lim _
  have hH2_atMost : AtMostOnePosEig H2 :=
    atMostOnePosEig_of_tendsto (fun m => atMostOnePosEig_congr (hQ_atMost m) T) hH2_lim
  -- Compute the entries of `H2` directly by evaluating `g(z, u) = P(z, u, ..., u)`.
  -- Actually, notice that for `u_vec(z, u) := z • ez + u • ex`:
  -- `dirDeriv ez` differentiates wrt `z`, and `dirDeriv ex` differentiates wrt `u` after `x_i = u`!
  -- Even more directly: compute `(Tᵀ * quadHessian Qlim * T) r s = eval (1, 1) (D_{t_r} D_{t_s} Qlim)`!
  -- Because `Qlim` is homogeneous of degree 2, `(quadHessian Qlim) b c = (pderiv b (pderiv c Qlim)).coeff 0`,
  -- so `(Tᵀ * quadHessian Qlim * T) r s = (dirDeriv t_r (dirDeriv t_s Qlim)).coeff 0`!
  have hQlim_hom : Qlim.IsHomogeneous 2 := by
    have h1 := dirDeriv_iterate_isHomogeneous hP_sf.1 (by omega : n - k - 1 ≤ n) ex
    have h2 := dirDeriv_iterate_isHomogeneous h1 (by omega : k - 1 ≤ n - (n - k - 1)) ez
    have hsub : n - (n - k - 1) - (k - 1) = 2 := by omega
    rwa [hsub] at h2
  have hH2_entry : ∀ r s : Fin 2,
      H2 r s = (dirDeriv (fun idx => T idx r) (dirDeriv (fun idx => T idx s) Qlim)).coeff 0 := by
    intro r s
    simp only [H2, Matrix.mul_apply, Matrix.transpose_apply, quadHessian, Matrix.of_apply,
      dirDeriv, map_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  -- Compute `((dirDeriv ez)^[p] ((dirDeriv ex)^[q] P)).coeff 0` when `p + q = n`!
  have hdir_monom : ∀ (p q : ℕ) (A : Finset (Fin n)), p + q = n →
      ((dirDeriv ez)^[p] ((dirDeriv ex)^[q]
        (X (none : Option (Fin n)) ^ A.card * ∏ i ∈ Finset.univ \ A, X (some i)))).coeff 0 =
        if A.card = p then (p.factorial : ℝ) * (q.factorial : ℝ) else 0 := by
    intro p q A hpq
    -- First compute `(dirDeriv ez)^[p] (X none ^ m * R)` where `R` does not involve `none`.
    have hdir_ez : ∀ (m : ℕ) (R : MvPolynomial (Option (Fin n)) ℝ),
        MvPolynomial.pderiv none R = 0 →
        ∀ r : ℕ, (dirDeriv ez)^[r] (X none ^ m * R) =
          C (Nat.descFactorial m r : ℝ) * (X none ^ (m - r) * R) := by
      intro m R hR r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Function.iterate_succ_apply', ih]
        have hstep : dirDeriv ez (C (Nat.descFactorial m r : ℝ) * (X none ^ (m - r) * R)) =
            C (Nat.descFactorial m r : ℝ) * MvPolynomial.pderiv none (X none ^ (m - r) * R) := by
          rw [dirDeriv_C_mul]
          congr 1
          simp only [dirDeriv]
          rw [Finset.sum_eq_single none]
          · simp [ez]
          · intro idx _ hidx; cases idx <;> simp [ez] at hidx ⊢
          · intro h; exact absurd (Finset.mem_univ none) h
        rw [hstep, MvPolynomial.pderiv_mul, hR, mul_zero, add_zero, MvPolynomial.pderiv_pow,
          MvPolynomial.pderiv_X_self, mul_one]
        have hdesc : (Nat.descFactorial m (r + 1) : ℝ) =
            (Nat.descFactorial m r : ℝ) * ((m - r : ℕ) : ℝ) := by
          rw [Nat.descFactorial_succ, Nat.cast_mul]; ring
        have hsub : m - r - 1 = m - (r + 1) := by omega
        rw [hdesc, hsub, map_mul, map_natCast, map_natCast]
        ring
    -- Next compute `(dirDeriv ex)^[q] (∏ i ∈ S, X (some i))` by induction on `S` and `q`!
    -- Even better: `(dirDeriv ex) (∏ i ∈ S, X (some i)) = ∑ i ∈ S, ∏ j ∈ S.erase i, X (some j)`!
    -- So by induction on `q`, `eval 1 ((dirDeriv ex)^[q] (∏ i ∈ S, X (some i)))` =
    -- `Nat.descFactorial S.card q`, and for `q = S.card` the polynomial is constant `C (S.card.factorial)`!
    have hdir_ex_prod : ∀ (S : Finset (Fin n)),
        dirDeriv ex (∏ i ∈ S, (X (some i) : MvPolynomial (Option (Fin n)) ℝ)) =
          ∑ i ∈ S, ∏ j ∈ S.erase i, X (some j) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [dirDeriv]
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hleib : ∀ (f g : MvPolynomial (Option (Fin n)) ℝ),
            dirDeriv ex (f * g) = dirDeriv ex f * g + f * dirDeriv ex g := by
          intro f g
          simp only [dirDeriv, MvPolynomial.pderiv_mul, mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun idx _ => by ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun idx _ => by ring
        have hXa : dirDeriv ex (X (some a) : MvPolynomial (Option (Fin n)) ℝ) = 1 := by
          simp only [dirDeriv]
          rw [Finset.sum_eq_single (some a)]
          · simp [ex]
          · intro idx _ hidx
            rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hidx), mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hleib, hXa, one_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (fun h => ha (Finset.mem_erase.mp h).2)]
    -- From `hdir_ex_prod`, prove `((dirDeriv ex)^[q] (∏ i ∈ S, X (some i))).coeff 0`
    -- via Euler's theorem on the `some`-variables!
    -- Wait: `(dirDeriv ez)^[p]` commutes with `(dirDeriv ex)^[q]`!
    -- Apply `(dirDeriv ez)^[p]` FIRST!
    have hcomm : (dirDeriv ez)^[p] ((dirDeriv ex)^[q]
        (X (none : Option (Fin n)) ^ A.card * ∏ i ∈ Finset.univ \ A, X (some i))) =
      (dirDeriv ex)^[q] ((dirDeriv ez)^[p]
        (X (none : Option (Fin n)) ^ A.card * ∏ i ∈ Finset.univ \ A, X (some i))) := by
      have hcomm1 : ∀ r (f : MvPolynomial (Option (Fin n)) ℝ),
          dirDeriv ez ((dirDeriv ex)^[r] f) = (dirDeriv ex)^[r] (dirDeriv ez f) := by
        intro r
        induction r with
        | zero => intro f; rfl
        | succ r ih =>
          intro f
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dirDeriv_comm, ih]
      have hcomm2 : ∀ (r₁ r₂ : ℕ) (f : MvPolynomial (Option (Fin n)) ℝ),
          (dirDeriv ez)^[r₁] ((dirDeriv ex)^[r₂] f) = (dirDeriv ex)^[r₂] ((dirDeriv ez)^[r₁] f) := by
        intro r₁ r₂ f
        induction r₁ with
        | zero => rfl
        | succ r₁ ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hcomm1]
      exact hcomm2 p q _
    rw [hcomm]
    have hpderiv_none_prod : MvPolynomial.pderiv (none : Option (Fin n))
        (∏ i ∈ Finset.univ \ A, (X (some i) : MvPolynomial (Option (Fin n)) ℝ)) = 0 := by
      refine Finset.induction_on (Finset.univ \ A) (by simp) fun a s ha ih => ?_
      rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih, mul_zero, add_zero,
        MvPolynomial.pderiv_X_of_ne (by simp), zero_mul]
    rw [hdir_ez A.card _ hpderiv_none_prod p]
    -- Pull `C (descFactorial A.card p)` out of `(dirDeriv ex)^[q]`.
    have hC_out : ∀ r (c : ℝ) (f : MvPolynomial (Option (Fin n)) ℝ),
        (dirDeriv ex)^[r] (C c * f) = C c * (dirDeriv ex)^[r] f := by
      intro r c f
      induction r with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dirDeriv_C_mul]
    rw [hC_out, MvPolynomial.coeff_C_mul]
    -- Also pull `X none ^ (A.card - p)` out of `(dirDeriv ex)^[q]`!
    have hXnone_out : ∀ r (m : ℕ) (f : MvPolynomial (Option (Fin n)) ℝ),
        (dirDeriv ex)^[r] (X none ^ m * f) = X none ^ m * (dirDeriv ex)^[r] f := by
      intro r m f
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        simp only [dirDeriv, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow]
        have hstep : ∀ idx : Option (Fin n),
            C (ex idx) * ((m : MvPolynomial (Option (Fin n)) ℝ) * X none ^ (m - 1) *
              MvPolynomial.pderiv idx (X none) * (dirDeriv ex)^[r] f +
              X none ^ m * MvPolynomial.pderiv idx ((dirDeriv ex)^[r] f)) =
            X none ^ m * (C (ex idx) * MvPolynomial.pderiv idx ((dirDeriv ex)^[r] f)) := by
          intro idx
          cases idx with
          | none => simp [ex]
          | some j =>
            rw [MvPolynomial.pderiv_X_of_ne (by simp)]
            ring
        simp_rw [hstep, ← Finset.mul_sum]
    rw [hXnone_out]
    by_cases hAp : A.card = p
    · rw [ite_eq_left_iff.mpr (fun h => absurd hAp h), hAp, Nat.descFactorial_self, Nat.sub_self, pow_zero, one_mul]
      have hcard_sdiff : (Finset.univ \ A).card = q := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
        simp only [Finset.card_univ, Fintype.card_fin] at h1
        omega
      -- Evaluate `((dirDeriv ex)^[q] (∏ i ∈ S, X (some i))).coeff 0 = q!`.
      have hprod_eval : ∀ (r : ℕ) (S : Finset (Fin n)), S.card = r →
          (dirDeriv ex)^[r] (∏ i ∈ S, (X (some i) : MvPolynomial (Option (Fin n)) ℝ)) =
            C (r.factorial : ℝ) := by
        intro r
        induction r with
        | zero =>
          intro S hS
          rw [Finset.card_eq_zero.mp hS]; simp
        | succ r ih =>
          intro S hS
          rw [Function.iterate_succ_apply, hdir_ex_prod]
          have hdir_sum : ∀ (t : Finset (Fin n)) (g : Fin n → MvPolynomial (Option (Fin n)) ℝ),
              dirDeriv ex (∑ i ∈ t, g i) = ∑ i ∈ t, dirDeriv ex (g i) := by
            intro t g
            simp only [dirDeriv, map_sum, Finset.mul_sum]
            rw [Finset.sum_comm]
          have hlin : ∀ (m : ℕ) (t : Finset (Fin n)) (g : Fin n → MvPolynomial (Option (Fin n)) ℝ),
              (dirDeriv ex)^[m] (∑ i ∈ t, g i) = ∑ i ∈ t, (dirDeriv ex)^[m] (g i) := by
            intro m t g
            induction m with
            | zero => rfl
            | succ m ihm =>
              simp_rw [Function.iterate_succ_apply']
              rw [ihm, hdir_sum]
          rw [hlin r]
          have hterm : ∀ i ∈ S, (dirDeriv ex)^[r] (∏ j ∈ S.erase i, (X (some j) : MvPolynomial (Option (Fin n)) ℝ)) =
              C (r.factorial : ℝ) := fun i hi => ih (S.erase i) (by rw [Finset.card_erase_of_mem hi, hS]; simp)
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS, nsmul_eq_mul, ← map_natCast C, ← map_mul,
            Nat.factorial_succ, Nat.cast_mul]
      rw [hprod_eval q (Finset.univ \ A) hcard_sdiff, MvPolynomial.coeff_zero_C]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hAp)]
      by_cases hlt : A.card < p
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]
      · -- `A.card > p`, so `X none ^ (A.card - p)` has positive degree in `none`, hence coeff 0 is 0!
        have hpos : 1 ≤ A.card - p := by omega
        have hc0 : (X (none : Option (Fin n)) ^ (A.card - p) *
            (dirDeriv ex)^[q] (∏ i ∈ Finset.univ \ A, X (some i))).coeff 0 = 0 := by
          have hpow : (X (none : Option (Fin n)) : MvPolynomial (Option (Fin n)) ℝ) ^ (A.card - p) =
              X none * X none ^ (A.card - p - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
          rw [hpow, mul_assoc, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero,
            map_mul, MvPolynomial.eval_X, Pi.zero_apply, zero_mul]
        rw [hc0, mul_zero]
  -- Deduce `((dirDeriv ez)^[p] ((dirDeriv ex)^[q] P)).coeff 0 = p! q! a_p`!
  have hP_eval_pq : ∀ p q : ℕ, p + q = n →
      ((dirDeriv ez)^[p] ((dirDeriv ex)^[q] P)).coeff 0 =
        (p.factorial : ℝ) * (q.factorial : ℝ) * a p := by
    intro p q hpq
    rw [hP_eq]
    have hdir_sum : ∀ (u : Option (Fin n) → ℝ) (t : Finset (Finset (Fin n)))
        (g : Finset (Fin n) → MvPolynomial (Option (Fin n)) ℝ),
        dirDeriv u (∑ x ∈ t, g x) = ∑ x ∈ t, dirDeriv u (g x) := by
      intro u t g
      simp only [dirDeriv, map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hlin_iter : ∀ (u : Option (Fin n) → ℝ) (r : ℕ) (t : Finset (Finset (Fin n)))
        (g : Finset (Fin n) → MvPolynomial (Option (Fin n)) ℝ),
        (dirDeriv u)^[r] (∑ x ∈ t, g x) = ∑ x ∈ t, (dirDeriv u)^[r] (g x) := by
      intro u r t g
      induction r with
      | zero => rfl
      | succ r ih =>
        simp_rw [Function.iterate_succ_apply']
        rw [ih, hdir_sum]
    have hC_iter : ∀ (u : Option (Fin n) → ℝ) (r : ℕ) (x : ℝ) (f : MvPolynomial (Option (Fin n)) ℝ),
        (dirDeriv u)^[r] (C x * f) = C x * (dirDeriv u)^[r] f := by
      intro u r x f
      induction r with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dirDeriv_C_mul]
    rw [hlin_iter ex q, hlin_iter ez p]
    simp_rw [hC_iter ex q, hC_iter ez p, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simp_rw [hdir_monom p q _ hpq, mul_ite, mul_zero, ← Finset.sum_filter]
    dsimp only [a]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => by ring
  -- Now read off `H2 0 0`, `H2 0 1`, `H2 1 1`!
  have hT0 : (fun idx => T idx 0) = ez := by ext idx; simp [T]
  have hT1 : (fun idx => T idx 1) = ex := by ext idx; simp [T]
  have hcomm_iter : ∀ (r : ℕ) (f : MvPolynomial (Option (Fin n)) ℝ),
      dirDeriv ex ((dirDeriv ez)^[r] f) = (dirDeriv ez)^[r] (dirDeriv ex f) := by
    intro r
    induction r with
    | zero => intro f; rfl
    | succ r ih =>
      intro f
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dirDeriv_comm, ih]
  have hH00 : H2 0 0 = ((k + 1).factorial : ℝ) * ((n - k - 1).factorial : ℝ) * a (k + 1) := by
    rw [hH2_entry 0 0, hT0]
    dsimp only [Qlim]
    have h1 : dirDeriv ez (dirDeriv ez ((dirDeriv ez)^[k - 1] ((dirDeriv ex)^[n - k - 1] P))) =
        (dirDeriv ez)^[k + 1] ((dirDeriv ex)^[n - k - 1] P) := by
      have hk_eq : k + 1 = (k - 1) + 1 + 1 := by omega
      conv_rhs => rw [hk_eq, Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [h1]
    exact hP_eval_pq (k + 1) (n - k - 1) (by omega)
  have hH01 : H2 0 1 = (k.factorial : ℝ) * ((n - k).factorial : ℝ) * a k := by
    rw [hH2_entry 0 1, hT0, hT1]
    dsimp only [Qlim]
    have h1 : dirDeriv ez (dirDeriv ex ((dirDeriv ez)^[k - 1] ((dirDeriv ex)^[n - k - 1] P))) =
        (dirDeriv ez)^[k] ((dirDeriv ex)^[n - k] P) := by
      rw [hcomm_iter]
      have hstep1 : dirDeriv ex ((dirDeriv ex)^[n - k - 1] P) = (dirDeriv ex)^[n - k] P := by
        have hnk_eq : n - k = (n - k - 1) + 1 := by omega
        conv_rhs => rw [hnk_eq, Function.iterate_succ_apply']
      have hstep2 : ∀ f : MvPolynomial (Option (Fin n)) ℝ,
          dirDeriv ez ((dirDeriv ez)^[k - 1] f) = (dirDeriv ez)^[k] f := by
        intro f
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk_eq, Function.iterate_succ_apply']
      rw [hstep1, hstep2]
    rw [h1]
    exact hP_eval_pq k (n - k) (by omega)
  have hH11 : H2 1 1 = ((k - 1).factorial : ℝ) * ((n - k + 1).factorial : ℝ) * a (k - 1) := by
    rw [hH2_entry 1 1, hT1]
    dsimp only [Qlim]
    have h1 : dirDeriv ex (dirDeriv ex ((dirDeriv ez)^[k - 1] ((dirDeriv ex)^[n - k - 1] P))) =
        (dirDeriv ez)^[k - 1] ((dirDeriv ex)^[n - k + 1] P) := by
      rw [hcomm_iter, hcomm_iter]
      have hnk_eq : n - k + 1 = (n - k - 1) + 1 + 1 := by omega
      conv_rhs => rw [hnk_eq, Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [h1]
    exact hP_eval_pq (k - 1) (n - k + 1) (by omega)
  -- Nonnegativity of `a j` (hence `H2 0 0 ≥ 0`, `H2 1 1 ≥ 0`):
  have hc_nn : ∀ A : Finset (Fin n), 0 ≤ c A := by
    intro A
    let αA : Option (Fin n) →₀ ℕ :=
      Finsupp.single none A.card + ∑ i ∈ Finset.univ \ A, Finsupp.single (some i) 1
    have hcoeff_A : P.coeff αA = c A := by
      rw [hP_eq, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single A]
      · rw [MvPolynomial.coeff_C_mul]
        have hmon : (X (none : Option (Fin n)) ^ A.card *
            ∏ i ∈ Finset.univ \ A, (X (some i) : MvPolynomial (Option (Fin n)) ℝ)) =
            monomial αA 1 := by
          have h1 : (X (none : Option (Fin n)) ^ A.card : MvPolynomial (Option (Fin n)) ℝ) =
              monomial (Finsupp.single none A.card) 1 := by
            rw [MvPolynomial.X_pow_eq_monomial]
          have h2 : (∏ i ∈ Finset.univ \ A, (X (some i) : MvPolynomial (Option (Fin n)) ℝ)) =
              monomial (∑ i ∈ Finset.univ \ A, Finsupp.single (some i) 1) 1 := by
            refine Finset.induction_on (Finset.univ \ A) (by simp [MvPolynomial.monomial_zero']) fun i s hi ih => ?_
            rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPolynomial.X,
              MvPolynomial.monomial_mul_monomial, mul_one]
          rw [h1, h2, MvPolynomial.monomial_mul_monomial, mul_one]
        simp [hmon]
      · intro B _ hBA
        rw [MvPolynomial.coeff_C_mul]
        let αB : Option (Fin n) →₀ ℕ :=
          Finsupp.single none B.card + ∑ i ∈ Finset.univ \ B, Finsupp.single (some i) 1
        have hmon : (X (none : Option (Fin n)) ^ B.card *
            ∏ i ∈ Finset.univ \ B, (X (some i) : MvPolynomial (Option (Fin n)) ℝ)) =
            monomial αB 1 := by
          have h1 : (X (none : Option (Fin n)) ^ B.card : MvPolynomial (Option (Fin n)) ℝ) =
              monomial (Finsupp.single none B.card) 1 := by rw [MvPolynomial.X_pow_eq_monomial]
          have h2 : (∏ i ∈ Finset.univ \ B, (X (some i) : MvPolynomial (Option (Fin n)) ℝ)) =
              monomial (∑ i ∈ Finset.univ \ B, Finsupp.single (some i) 1) 1 := by
            refine Finset.induction_on (Finset.univ \ B) (by simp [MvPolynomial.monomial_zero']) fun i s hi ih => ?_
            rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPolynomial.X,
              MvPolynomial.monomial_mul_monomial, mul_one]
          rw [h1, h2, MvPolynomial.monomial_mul_monomial, mul_one]
        have hne : αB ≠ αA := by
          intro heq
          apply hBA
          ext i
          have hi := congrFun (congrArg DFunLike.coe heq) (some i)
          simp only [αA, αB, Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp : (some i : Option (Fin n)) ≠ none),
            zero_add, finsupp_sum_apply, Finsupp.single_apply] at hi
          have hsum_ind : ∀ S : Finset (Fin n),
              (∑ j ∈ Finset.univ \ S, if some j = some i then (1 : ℕ) else 0) = if i ∉ S then 1 else 0 := by
            intro S
            by_cases hiS : i ∈ S
            · rw [ite_eq_right_iff.mpr (fun h => absurd hiS h)]
              refine Finset.sum_eq_zero fun j hj => ?_
              have hji : j ≠ i := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hiS)
              simp [hji]
            · rw [ite_eq_left_iff.mpr (fun h => absurd hiS h), Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [hji]
              · intro h; exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩) h
          rw [hsum_ind B, hsum_ind A] at hi
          by_cases h1 : i ∈ B <;> by_cases h2 : i ∈ A <;> simp_all
        rw [hmon, MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
      · intro h; exact absurd (Finset.mem_univ A) h
    rw [← hcoeff_A]
    exact hP_sf.2.1 αA
  have ha_nn : ∀ j, 0 ≤ a j := fun j => Finset.sum_nonneg fun A _ => hc_nn A
  have h00_nn : 0 ≤ H2 0 0 := by
    rw [hH00]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (ha_nn _)
  have h11_nn : 0 ≤ H2 1 1 := by
    rw [hH11]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (ha_nn _)
  have hdet := atMostOnePosEig_two_by_two hH2_atMost h00_nn h11_nn
  rw [hH00, hH01, hH11] at hdet
  -- Cancel positive factorial factor `((k - 1)! * (n - k - 1)!)² * k * (n - k)`!
  have hfk : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk', Nat.factorial_succ, Nat.cast_mul]
    rw [← hk']
  have hfk1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) * ((k - 1).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, hfk]; ring
  have hfnk : ((n - k).factorial : ℝ) = ((n - k : ℕ) : ℝ) * ((n - k - 1).factorial : ℝ) := by
    have hnk' : n - k = (n - k - 1) + 1 := by omega
    conv_lhs => rw [hnk', Nat.factorial_succ, Nat.cast_mul]
    rw [← hnk']
  have hfnk1 : ((n - k + 1).factorial : ℝ) =
      ((n - k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k - 1).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, hfnk]; ring
  rw [hfk, hfk1, hfnk, hfnk1] at hdet
  let Cfac : ℝ := ((k - 1).factorial : ℝ) ^ 2 * ((n - k - 1).factorial : ℝ) ^ 2 *
      (k : ℝ) * ((n - k : ℕ) : ℝ)
  have hCfac_pos : 0 < Cfac := by
    dsimp only [Cfac]
    have h1 : (0 : ℝ) < ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h2 : (0 : ℝ) < ((n - k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h3 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h4 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
    positivity
  have hfac_eq :
      Cfac * (((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) * a (k - 1) * a (k + 1)) ≤
      Cfac * ((k : ℝ) * ((n - k : ℕ) : ℝ) * (a k) ^ 2) := by
    dsimp only [Cfac]
    linarith [hdet]
  exact le_of_mul_le_mul_left hfac_eq hCfac_pos

end Squarefree

end DeltaMatroidULC

end
