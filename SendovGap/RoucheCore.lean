module

public import SendovGap.Defs
public import SendovGap.SchurCohn
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Effective Rouche-Antiderivative Framework (Section 2: Lemmas 2.1 through 2.6)

This module formalizes all six analytic lemmas of Section 2 of the manuscript with explicit
constants and zero asymptotic `O(·)` notation:
- Lemma 2.1 (`lemma_2_1_Q_geom`): geometry and unit-circle modulus `|Q(e^{iθ})|^2 = ∏ f_k(cos θ)^{m_k}`.
- Lemma 2.2 (`lemma_2_2_ibp`): exact integration-by-parts representation of `q_n` and `H_tilde_n`
  with uniform defect bounds on `|z| ≤ 1` and at `z = a_n`.
- Lemma 2.3 (`lemma_2_3_exp_factor`): effective exponential factor comparison.
- Lemma 2.4 (`lemma_2_4_nearest_crit`): nearest critical point dominance `d(p_n, a_n) = 1 - t/n`.
- Lemma 2.5 (`lemma_2_5_master_rouche` and `lemma_2_5_master_rouche_3crit`): master effective
  Rouche theorem for `c_n`, `c_n^(3-crit)`, `limsup`, and universal refutation.
- Lemma 2.6 (`lemma_2_6_primal_interval`): first-order exact interval certificate for Condition (1)
  and exact convex quadratic minimization of `f_k` on `[a, b]`.
-/

@[expose] public section

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

open scoped Polynomial BigOperators
open Polynomial Complex Filter

namespace SendovGap

/-! ## Section 1: Elementary Logarithm Inequalities (Derivative Proofs) -/

/-- For `|y| ≤ 1/2`, `y - y^2 ≤ Real.log (1 + y)`. -/
theorem log_one_add_ge_sub_sq {y : ℝ} (hy : |y| ≤ 1 / 2) :
    y - y ^ 2 ≤ Real.log (1 + y) := by
  have hy_lo : -(1 / 2 : ℝ) ≤ y := (abs_le.mp hy).1
  have hy_hi : y ≤ 1 / 2 := (abs_le.mp hy).2
  let φ : ℝ → ℝ := fun s => Real.log (1 + s) - (s - s ^ 2)
  have hderiv : ∀ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt φ (1 / (1 + s) - (1 - 2 * s)) s := by
    intro s hs
    have hpos : 1 + s ≠ 0 := by linarith [hs.1]
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + s)) s := by
      have h := (Real.hasDerivAt_log hpos).comp s ((hasDerivAt_id s).const_add 1)
      have heq : (1 + s)⁻¹ * (1 : ℝ) = 1 / (1 + s) := by ring
      rw [heq] at h
      exact h
    have hpoly : HasDerivAt (fun x : ℝ => x - x ^ 2) (1 - 2 * s) s := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      exact (hasDerivAt_id s).sub hsq
    exact hlog.sub hpoly
  have hφ0 : φ 0 = 0 := by simp [φ]
  by_cases hnonneg : 0 ≤ y
  · have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · intro s hs
        exact (hderiv s ⟨by linarith [hs.1], hs.2⟩).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hderiv s ⟨by linarith [hs.1], hs.2.le⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hderiv s ⟨by linarith [hs.1], hs.2.le⟩).deriv]
        have hpos : 0 < 1 + s := by linarith [hs.1]
        have hEq : 1 / (1 + s) - (1 - 2 * s) = s * (1 + 2 * s) / (1 + s) := by
          field_simp [hpos.ne']; ring
        rw [hEq]
        exact div_nonneg (by nlinarith [hs.1]) hpos.le
    have hge : φ 0 ≤ φ y := hmono ⟨le_rfl, by norm_num⟩ ⟨hnonneg, hy_hi⟩ hnonneg
    simp only [φ, hφ0] at hge
    linarith
  · have hneg : y ≤ 0 := le_of_not_ge hnonneg
    have hanti : AntitoneOn φ (Set.Icc (-(1 / 2 : ℝ)) 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 2 : ℝ)) 0)
      · intro s hs
        exact (hderiv s ⟨hs.1, by linarith [hs.2]⟩).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hderiv s ⟨hs.1.le, by linarith [hs.2]⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hderiv s ⟨hs.1.le, by linarith [hs.2]⟩).deriv]
        have hpos : 0 < 1 + s := by linarith [hs.1]
        have hEq : 1 / (1 + s) - (1 - 2 * s) = s * (1 + 2 * s) / (1 + s) := by
          field_simp [hpos.ne']; ring
        rw [hEq]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hs.1, hs.2]) hpos.le
    have hge : φ 0 ≤ φ y := hanti ⟨hy_lo, hneg⟩ ⟨by norm_num, le_rfl⟩ hneg
    simp only [φ, hφ0] at hge
    linarith

/-- For `|w| < 1/2`, `w - w^2 / (2 * (1 - |w|)) ≤ Real.log (1 + w)`. -/
theorem log_one_add_ge_sub_quad_rem {w : ℝ} (hw : |w| < 1 / 2) :
    w - w ^ 2 / (2 * (1 - |w|)) ≤ Real.log (1 + w) := by
  have hw_lo : -(1 / 2 : ℝ) < w := (abs_lt.mp hw).1
  have hw_hi : w < 1 / 2 := (abs_lt.mp hw).2
  by_cases hnonneg : 0 ≤ w
  · rw [abs_of_nonneg hnonneg]
    let ψ : ℝ → ℝ := fun s => Real.log (1 + s) - s + s ^ 2 / (2 * (1 - s))
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) w,
        HasDerivAt ψ (1 / (1 + s) - 1 + (2 * s * (1 - s) + s ^ 2) / (2 * (1 - s) ^ 2)) s := by
      intro s hs
      have h1s : 1 + s ≠ 0 := by linarith [hs.1]
      have hms : 1 - s ≠ 0 := by linarith [hs.2]
      have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + s)) s := by
        have h := (Real.hasDerivAt_log h1s).comp s ((hasDerivAt_id s).const_add 1)
        have heq : (1 + s)⁻¹ * (1 : ℝ) = 1 / (1 + s) := by ring
        rw [heq] at h
        exact h
      have hnum : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have hden : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (-2) s := by
        have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
          have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
          have heq : (0 : ℝ) - 1 = -1 := by norm_num
          rw [heq] at h
          exact h
        have h2 := h1.const_mul 2
        have heq : (2 : ℝ) * (-1) = -2 := by norm_num
        rw [heq] at h2
        exact h2
      have hdiv := hnum.div hden (by linarith [hs.2] : 2 * (1 - s) ≠ 0)
      have hquot : (2 * s * (2 * (1 - s)) - s ^ 2 * (-2)) / (2 * (1 - s)) ^ 2 =
          (2 * s * (1 - s) + s ^ 2) / (2 * (1 - s) ^ 2) := by
        field_simp [hms]; ring
      rw [hquot] at hdiv
      exact (hlog.sub (hasDerivAt_id s)).add hdiv
    have hmono : MonotoneOn ψ (Set.Icc (0 : ℝ) w) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 w)
      · intro s hs; exact (hderiv s hs).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hderiv s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hderiv s ⟨hs.1.le, hs.2.le⟩).deriv]
        have h1s : 0 < 1 + s := by linarith [hs.1]
        have hms : 0 < 1 - s := by linarith [hs.2]
        have hEq : 1 / (1 + s) - 1 + (2 * s * (1 - s) + s ^ 2) / (2 * (1 - s) ^ 2) =
            s ^ 2 * (5 - 3 * s) / (2 * (1 + s) * (1 - s) ^ 2) := by
          field_simp [h1s.ne', hms.ne']; ring
        rw [hEq]
        exact div_nonneg (by nlinarith [sq_nonneg s, hs.2]) (by positivity)
    have hge : ψ 0 ≤ ψ w := hmono ⟨le_rfl, hnonneg⟩ ⟨hnonneg, le_rfl⟩ hnonneg
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    simp only [ψ, hψ0] at hge
    linarith
  · have hneg : w ≤ 0 := le_of_not_ge hnonneg
    rw [abs_of_nonpos hneg, sub_neg_eq_add]
    let ψ : ℝ → ℝ := fun s => Real.log (1 + s) - s + s ^ 2 / (2 * (1 + s))
    have hderiv : ∀ s ∈ Set.Icc w (0 : ℝ),
        HasDerivAt ψ (1 / (1 + s) - 1 + (2 * s * (1 + s) - s ^ 2) / (2 * (1 + s) ^ 2)) s := by
      intro s hs
      have h1s : 1 + s ≠ 0 := by linarith [hs.1]
      have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + s)) s := by
        have h := (Real.hasDerivAt_log h1s).comp s ((hasDerivAt_id s).const_add 1)
        have heq : (1 + s)⁻¹ * (1 : ℝ) = 1 / (1 + s) := by ring
        rw [heq] at h
        exact h
      have hnum : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have hden : HasDerivAt (fun x : ℝ => 2 * (1 + x)) 2 s := by
        have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 s := (hasDerivAt_id s).const_add 1
        have h2 := h1.const_mul 2
        have heq : (2 : ℝ) * 1 = 2 := by norm_num
        rw [heq] at h2
        exact h2
      have hdiv := hnum.div hden (by linarith [hs.1] : 2 * (1 + s) ≠ 0)
      have hquot : (2 * s * (2 * (1 + s)) - s ^ 2 * 2) / (2 * (1 + s)) ^ 2 =
          (2 * s * (1 + s) - s ^ 2) / (2 * (1 + s) ^ 2) := by
        field_simp [h1s]
      rw [hquot] at hdiv
      exact (hlog.sub (hasDerivAt_id s)).add hdiv
    have hanti : AntitoneOn ψ (Set.Icc w (0 : ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc w 0)
      · intro s hs; exact (hderiv s hs).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hderiv s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hderiv s ⟨hs.1.le, hs.2.le⟩).deriv]
        have h1s : 0 < 1 + s := by linarith [hs.1]
        have hEq : 1 / (1 + s) - 1 + (2 * s * (1 + s) - s ^ 2) / (2 * (1 + s) ^ 2) =
            -(s ^ 2 / (2 * (1 + s) ^ 2)) := by
          field_simp [h1s.ne']; ring
        rw [hEq]
        exact neg_nonpos.mpr (by positivity)
    have hge : ψ 0 ≤ ψ w := hanti ⟨le_rfl, hneg⟩ ⟨hneg, le_rfl⟩ hneg
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    simp only [ψ, hψ0] at hge
    linarith

/-! ## Section 2: General Rouche-Antiderivative Family Definitions -/

/-- A single conjugate critical-point pair `(u, r, m)` with quadratic factor
`(z^2 - 2 u z + r)^m`. -/
structure RoucheFactor where
  u : ℝ
  r : ℝ
  m : ℕ

/-- Parameters defining a general Rouche-antiderivative family of Section 2. -/
structure RoucheFamily where
  factors : List RoucheFactor
  γ : ℝ
  t : ℝ
  η : ℝ
  hfactors_ne : factors ≠ []
  hpos_m : ∀ f ∈ factors, 1 ≤ f.m
  hu_pos : ∀ f ∈ factors, 0 < f.u
  hu_lt : ∀ f ∈ factors, f.u < 1 / 2
  hr_gt : ∀ f ∈ factors, 2 * f.u < f.r
  hr_lt : ∀ f ∈ factors, f.r < 1
  hγ_pos : 0 < γ
  ht_pos : 0 < t
  hη_pos : 0 < η

/-- Squared unit-circle modulus of one quadratic factor `z^2 - 2 u z + r` at `x = cos θ`. -/
def fPrimal (u r x : ℝ) : ℝ :=
  4 * r * x ^ 2 - 4 * u * (1 + r) * x + (1 - r) ^ 2 + 4 * u ^ 2

/-- Derivative of `fPrimal u r x` with respect to `x`. -/
def fPrimalDeriv (u r x : ℝ) : ℝ :=
  8 * r * x - 4 * u * (1 + r)

namespace RoucheFamily

variable (F : RoucheFamily)

/-- Total pair multiplicity `M := ∑_{k=1}^r m_k ≥ 1`. -/
def M : ℕ := (F.factors.map (·.m)).sum

theorem M_pos : 1 ≤ F.M := by
  cases h : F.factors with
  | nil => exact absurd h F.hfactors_ne
  | cons f fs =>
    have hf : 1 ≤ f.m := F.hpos_m f (by simp [h])
    simp only [M, h, List.map_cons, List.sum_cons]
    omega

/-- Combined shift parameter `λ := t + γ`. -/
def lam : ℝ := F.t + F.γ

theorem lam_pos : 0 < F.lam := add_pos F.ht_pos F.hγ_pos

/-- Dominant critical-point shift `δ_n := γ / n`. -/
noncomputable def delta (n : ℕ) : ℝ := F.γ / (n : ℝ)

/-- Prescribed real zero `a_n := 1 - λ / n`. -/
noncomputable def a (n : ℕ) : ℝ := 1 - F.lam / (n : ℝ)

/-- Monic degree-`2M` polynomial `Q(z) = ∏_{k=1}^r (z^2 - 2 u_k z + r_k)^{m_k}`. -/
noncomputable def Q : ℂ[X] :=
  (F.factors.map (fun f => (X ^ 2 - C ((2 * f.u : ℝ) : ℂ) * X + C (f.r : ℂ)) ^ f.m)).prod

/-- Real evaluation value `Q(1) = ∏_{k=1}^r (1 + r_k - 2 u_k)^{m_k}`. -/
noncomputable def Q1 : ℝ :=
  (F.factors.map (fun f => (1 + (f.r - 2 * f.u)) ^ f.m)).prod

/-- Coefficient `ℓ^1`-norm of `Q'`, `M_{Q'} := ∑_{j=0}^{2M-1} (j + 1) |Q.coeff (j + 1)|`. -/
noncomputable def M_Q' : ℝ :=
  ∑ j ∈ Finset.range (2 * F.M), ((j + 1 : ℕ) : ℝ) * ‖F.Q.coeff (j + 1)‖

/-- Shifted polynomial `Q_shift(y) = Q(y - δ_n)`. -/
noncomputable def Q_shift (n : ℕ) : ℂ[X] :=
  F.Q.comp (X - C (F.delta n : ℂ))

/-- Degree-`2M` integration-by-parts perturbation polynomial `H_tilde_n(z)`. -/
noncomputable def H_tilde (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (2 * F.M + 1),
    C ((((n - 2 * F.M : ℕ) : ℂ) / (((n - 2 * F.M + j : ℕ) : ℂ))) * (F.Q_shift n).coeff j) *
      (X + C (F.delta n : ℂ)) ^ j

/-- Antiderivative polynomial `q_n(z) = (n / (n - 2M)) (z + δ_n)^{n - 2M} H_tilde_n(z)`. -/
noncomputable def q (n : ℕ) : ℂ[X] :=
  C ((n : ℂ) / ((n - 2 * F.M : ℕ) : ℂ)) * (X + C (F.delta n : ℂ)) ^ (n - 2 * F.M) * F.H_tilde n

/-- Final Sendov witness polynomial `p_n(z) := q_n(z) - q_n(a_n)`. -/
noncomputable def p (n : ℕ) : ℂ[X] :=
  F.q n - C ((F.q n).eval (F.a n : ℂ))

/-- Effective exponential defect constant `C_exp := 2 M λ + 2 γ^2`. -/
def C_exp : ℝ := 2 * (F.M : ℝ) * F.lam + 2 * F.γ ^ 2

/-! ## Section 3: Algebraic Properties of `Q`, `H_tilde`, `q`, `p` -/

private theorem quad_factor_monic (u r : ℝ) :
    (X ^ 2 - C ((2 * u : ℝ) : ℂ) * X + C (r : ℂ)).Monic := by
  have h1 : (X ^ 2 : ℂ[X]).Monic := Polynomial.monic_X_pow 2
  have hdeg1 : (C ((2 * u : ℝ) : ℂ) * X).degree < (X ^ 2 : ℂ[X]).degree := by
    calc (C ((2 * u : ℝ) : ℂ) * X).degree ≤ (C ((2 * u : ℝ) : ℂ)).degree + X.degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
      _ < (2 : WithBot ℕ) := by norm_num
      _ = (X ^ 2 : ℂ[X]).degree := by simp
  have hm1 : (X ^ 2 - C ((2 * u : ℝ) : ℂ) * X).Monic := h1.sub_of_left hdeg1
  have hdeg2 : (C (r : ℂ)).degree < (X ^ 2 - C ((2 * u : ℝ) : ℂ) * X).degree := by
    have hdeg_eq : (X ^ 2 - C ((2 * u : ℝ) : ℂ) * X).degree = 2 := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1]; simp
    rw [hdeg_eq]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
  exact hm1.add_of_left hdeg2

private theorem quad_factor_natDegree (u r : ℝ) :
    (X ^ 2 - C ((2 * u : ℝ) : ℂ) * X + C (r : ℂ)).natDegree = 2 := by
  have hdeg1 : (C ((2 * u : ℝ) : ℂ) * X).natDegree < (X ^ 2 : ℂ[X]).natDegree := by
    calc (C ((2 * u : ℝ) : ℂ) * X).natDegree ≤ (C ((2 * u : ℝ) : ℂ)).natDegree + X.natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
      _ < 2 := by decide
      _ = (X ^ 2 : ℂ[X]).natDegree := by simp
  have hsub : (X ^ 2 - C ((2 * u : ℝ) : ℂ) * X).natDegree = 2 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg1]; simp
  have hdeg2 : (C (r : ℂ)).natDegree < (X ^ 2 - C ((2 * u : ℝ) : ℂ) * X).natDegree := by
    rw [hsub, Polynomial.natDegree_C]; decide
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg2, hsub]

private theorem list_prod_monic (l : List ℂ[X]) (hl : ∀ p ∈ l, p.Monic) : l.prod.Monic := by
  induction l with
  | nil => simp [Polynomial.monic_one]
  | cons a t ih =>
    rw [List.prod_cons]
    exact (hl a (by simp)).mul (ih (fun p hp => hl p (by simp [hp])))

private theorem list_prod_natDegree_of_monic (l : List ℂ[X]) (hl : ∀ p ∈ l, p.Monic) :
    l.prod.natDegree = (l.map Polynomial.natDegree).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hl a (by simp)
    have ht := list_prod_monic t (fun p hp => hl p (by simp [hp]))
    rw [List.prod_cons, Polynomial.natDegree_mul ha.ne_zero ht.ne_zero,
      ih (fun p hp => hl p (by simp [hp])), List.map_cons, List.sum_cons]

theorem Q_monic : F.Q.Monic := by
  apply list_prod_monic
  intro p hp
  rw [List.mem_map] at hp
  obtain ⟨f, _, rfl⟩ := hp
  exact (quad_factor_monic f.u f.r).pow f.m

theorem Q_natDegree : F.Q.natDegree = 2 * F.M := by
  unfold Q M
  rw [list_prod_natDegree_of_monic]
  · rw [List.map_map]
    have hmap : List.map (Polynomial.natDegree ∘ fun f : RoucheFactor =>
        (X ^ 2 - C ((2 * f.u : ℝ) : ℂ) * X + C (f.r : ℂ)) ^ f.m) F.factors =
        List.map (fun f : RoucheFactor => 2 * f.m) F.factors := by
      refine List.map_congr_left fun f _ => ?_
      simp only [Function.comp_apply, (quad_factor_monic f.u f.r).natDegree_pow,
        quad_factor_natDegree]
      ring
    rw [hmap]
    have hsum : ∀ (l : List RoucheFactor), (l.map (fun f => 2 * f.m)).sum = 2 * (l.map (·.m)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih => simp [ih, mul_add]
    exact hsum F.factors
  · intro p hp
    rw [List.mem_map] at hp
    obtain ⟨f, _, rfl⟩ := hp
    exact (quad_factor_monic f.u f.r).pow f.m

theorem M_Q'_pos : 0 < F.M_Q' := by
  unfold M_Q'
  have hM := F.M_pos
  have hmem : 2 * F.M - 1 ∈ Finset.range (2 * F.M) := Finset.mem_range.mpr (by omega)
  have hterm : 0 < ((2 * F.M - 1 + 1 : ℕ) : ℝ) * ‖F.Q.coeff (2 * F.M - 1 + 1)‖ := by
    have hidx : 2 * F.M - 1 + 1 = 2 * F.M := by omega
    rw [hidx, ← F.Q_natDegree, F.Q_monic.coeff_natDegree, norm_one, mul_one]
    rw [F.Q_natDegree]
    exact_mod_cast (show 0 < 2 * F.M by omega)
  refine lt_of_lt_of_le hterm ?_
  exact Finset.single_le_sum (f := fun j : ℕ => ((j + 1 : ℕ) : ℝ) * ‖F.Q.coeff (j + 1)‖)
    (fun j _ => by positivity) hmem

theorem Q_shift_monic (n : ℕ) : (F.Q_shift n).Monic := by
  unfold Q_shift
  exact F.Q_monic.comp (Polynomial.monic_X_sub_C _) (by simp)

theorem Q_shift_natDegree (n : ℕ) : (F.Q_shift n).natDegree = 2 * F.M := by
  unfold Q_shift
  rw [Polynomial.natDegree_comp, F.Q_natDegree, Polynomial.natDegree_X_sub_C, mul_one]

theorem Q_eq_Q_shift_comp (n : ℕ) :
    F.Q = (F.Q_shift n).comp (X + C (F.delta n : ℂ)) := by
  unfold Q_shift
  rw [Polynomial.comp_assoc]
  have hlin : (X - C (F.delta n : ℂ)).comp (X + C (F.delta n : ℂ)) = X := by
    simp
  rw [hlin, Polynomial.comp_X]

theorem Q_eq_sum_Q_shift (n : ℕ) :
    F.Q = ∑ j ∈ Finset.range (2 * F.M + 1),
      C ((F.Q_shift n).coeff j) * (X + C (F.delta n : ℂ)) ^ j := by
  have hdeg : (F.Q_shift n).natDegree < 2 * F.M + 1 := by rw [F.Q_shift_natDegree]; omega
  conv_lhs => rw [F.Q_eq_Q_shift_comp n, Polynomial.as_sum_range' (F.Q_shift n) (2 * F.M + 1) hdeg]
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp]

theorem q_eq_sum {n : ℕ} (hn : 2 * F.M < n) :
    F.q n = ∑ j ∈ Finset.range (2 * F.M + 1),
      C ((n : ℂ) / ((n - 2 * F.M + j : ℕ) : ℂ) * (F.Q_shift n).coeff j) *
        (X + C (F.delta n : ℂ)) ^ (n - 2 * F.M + j) := by
  unfold q H_tilde
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hne : ((n - 2 * F.M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne2 : ((n - 2 * F.M + j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC : C ((n : ℂ) / ((n - 2 * F.M : ℕ) : ℂ)) *
      C ((((n - 2 * F.M : ℕ) : ℂ) / ((n - 2 * F.M + j : ℕ) : ℂ)) * (F.Q_shift n).coeff j) =
      C ((n : ℂ) / ((n - 2 * F.M + j : ℕ) : ℂ) * (F.Q_shift n).coeff j) := by
    rw [← map_mul]; congr 1; field_simp [hne, hne2]
  calc C ((n : ℂ) / ((n - 2 * F.M : ℕ) : ℂ)) * (X + C (F.delta n : ℂ)) ^ (n - 2 * F.M) *
        (C ((((n - 2 * F.M : ℕ) : ℂ) / ((n - 2 * F.M + j : ℕ) : ℂ)) * (F.Q_shift n).coeff j) *
          (X + C (F.delta n : ℂ)) ^ j)
      = (C ((n : ℂ) / ((n - 2 * F.M : ℕ) : ℂ)) *
          C ((((n - 2 * F.M : ℕ) : ℂ) / ((n - 2 * F.M + j : ℕ) : ℂ)) * (F.Q_shift n).coeff j)) *
        ((X + C (F.delta n : ℂ)) ^ (n - 2 * F.M) * (X + C (F.delta n : ℂ)) ^ j) := by ring
    _ = C ((n : ℂ) / ((n - 2 * F.M + j : ℕ) : ℂ) * (F.Q_shift n).coeff j) *
        (X + C (F.delta n : ℂ)) ^ (n - 2 * F.M + j) := by rw [hC, pow_add]

theorem q_monic_and_natDegree {n : ℕ} (hn : 2 * F.M < n) :
    (F.q n).Monic ∧ (F.q n).natDegree = n := by
  rw [F.q_eq_sum hn, Finset.sum_range_succ]
  have htop_idx : n - 2 * F.M + 2 * F.M = n := by omega
  have htop_coeff : (F.Q_shift n).coeff (2 * F.M) = 1 := by
    rw [← F.Q_shift_natDegree n]; exact (F.Q_shift_monic n).coeff_natDegree
  have htop_scalar : (n : ℂ) / ((n - 2 * F.M + 2 * F.M : ℕ) : ℂ) * (F.Q_shift n).coeff (2 * F.M) = 1 := by
    rw [htop_idx, htop_coeff, mul_one, div_self (Nat.cast_ne_zero.mpr (by omega))]
  have htop_monic : ((X + C (F.delta n : ℂ)) ^ n).Monic := (Polynomial.monic_X_add_C _).pow n
  have htop_deg : ((X + C (F.delta n : ℂ)) ^ n).natDegree = n := by
    rw [(Polynomial.monic_X_add_C _).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  set lower := ∑ j ∈ Finset.range (2 * F.M),
    C ((n : ℂ) / ((n - 2 * F.M + j : ℕ) : ℂ) * (F.Q_shift n).coeff j) *
      (X + C (F.delta n : ℂ)) ^ (n - 2 * F.M + j)
  have hlower_deg : lower.natDegree < n := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun j hj => ?_⟩
    have hj_lt : j < 2 * F.M := Finset.mem_range.mp hj
    calc (C ((n : ℂ) / ((n - 2 * F.M + j : ℕ) : ℂ) * (F.Q_shift n).coeff j) *
            (X + C (F.delta n : ℂ)) ^ (n - 2 * F.M + j)).natDegree
        ≤ ((X + C (F.delta n : ℂ)) ^ (n - 2 * F.M + j)).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ = n - 2 * F.M + j := by
          rw [(Polynomial.monic_X_add_C _).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      _ < n := by omega
  have hlower_degree : lower.degree < ((X + C (F.delta n : ℂ)) ^ n).degree := by
    rw [Polynomial.degree_eq_natDegree htop_monic.ne_zero, htop_deg]
    by_cases hl0 : lower = 0
    · rw [hl0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
    · rw [Polynomial.degree_eq_natDegree hl0]; exact_mod_cast hlower_deg
  have hlower_lt_top : lower.natDegree < ((X + C (F.delta n : ℂ)) ^ n).natDegree := by
    rw [htop_deg]; exact hlower_deg
  rw [htop_scalar, map_one, one_mul, htop_idx]
  exact ⟨htop_monic.add_of_right hlower_degree, by
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlower_lt_top, htop_deg]⟩

theorem H_tilde_natDegree_le {n : ℕ} : (F.H_tilde n).natDegree ≤ 2 * F.M := by
  unfold H_tilde
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  have hj_le : j ≤ 2 * F.M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  calc (C ((((n - 2 * F.M : ℕ) : ℂ) / ((n - 2 * F.M + j : ℕ) : ℂ)) * (F.Q_shift n).coeff j) *
          (X + C (F.delta n : ℂ)) ^ j).natDegree
      ≤ ((X + C (F.delta n : ℂ)) ^ j).natDegree := Polynomial.natDegree_C_mul_le _ _
    _ = j := by rw [(Polynomial.monic_X_add_C _).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    _ ≤ 2 * F.M := hj_le

theorem p_monic_and_natDegree {n : ℕ} (hn : 2 * F.M < n) :
    (F.p n).Monic ∧ (F.p n).natDegree = n := by
  obtain ⟨hqm, hqd⟩ := F.q_monic_and_natDegree hn
  have hn_pos : 0 < n := by omega
  have hdeg_c : (C ((F.q n).eval (F.a n : ℂ))).degree < (F.q n).degree := by
    rw [Polynomial.degree_eq_natDegree hqm.ne_zero, hqd]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hn_pos)
  have hndeg_c : (C ((F.q n).eval (F.a n : ℂ))).natDegree < (F.q n).natDegree := by
    rw [Polynomial.natDegree_C, hqd]; exact hn_pos
  exact ⟨hqm.sub_of_left hdeg_c, by
    rw [p, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hndeg_c, hqd]⟩

theorem p_eval_a (n : ℕ) : (F.p n).eval (F.a n : ℂ) = 0 := by
  simp [p]

theorem p_derivative_eq {n : ℕ} (hn : 2 * F.M + 1 ≤ n) :
    Polynomial.derivative (F.p n) =
      C (n : ℂ) * (X + C (F.delta n : ℂ)) ^ (n - 1 - 2 * F.M) * F.Q := by
  have hgt : 2 * F.M < n := by omega
  rw [p, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, F.q_eq_sum hgt,
    map_sum, F.Q_eq_sum_Q_shift n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_add,
    Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one]
  have hne : ((n - 2 * F.M + j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : n - 2 * F.M + j - 1 = (n - 1 - 2 * F.M) + j := by omega
  rw [hexp, pow_add]
  have hC : C ((n : ℂ) / ((n - 2 * F.M + j : ℕ) : ℂ) * (F.Q_shift n).coeff j) *
      C ((n - 2 * F.M + j : ℕ) : ℂ) = C (n : ℂ) * C ((F.Q_shift n).coeff j) := by
    rw [← map_mul, ← map_mul]
    congr 1
    field_simp [hne]
  calc C ((n : ℂ) / ((n - 2 * F.M + j : ℕ) : ℂ) * (F.Q_shift n).coeff j) *
        (↑(n - 2 * F.M + j) * ((X + C (F.delta n : ℂ)) ^ (n - 1 - 2 * F.M) *
          (X + C (F.delta n : ℂ)) ^ j))
      = (C ((n : ℂ) / ((n - 2 * F.M + j : ℕ) : ℂ) * (F.Q_shift n).coeff j) *
          C ((n - 2 * F.M + j : ℕ) : ℂ)) *
        ((X + C (F.delta n : ℂ)) ^ (n - 1 - 2 * F.M) * (X + C (F.delta n : ℂ)) ^ j) := by
        simp only [Polynomial.C_eq_natCast]; ring
    _ = C (n : ℂ) * (X + C (F.delta n : ℂ)) ^ (n - 1 - 2 * F.M) *
        (C ((F.Q_shift n).coeff j) * (X + C (F.delta n : ℂ)) ^ j) := by rw [hC]; ring

/-! ## Section 4: Lemma 2.1 (Geometry and Unit-Circle Modulus of `Q`) -/

private theorem fPrimal_pos_of_params {u r : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2)
    (hr0 : 2 * u < r) (hr1 : r < 1) (x : ℝ) :
    0 < fPrimal u r x := by
  have hr_pos : 0 < r := by linarith
  have hdisc : u ^ 2 < r := by nlinarith
  have hcomp : fPrimal u r x =
      4 * r * (x - u * (1 + r) / (2 * r)) ^ 2 + (1 - r) ^ 2 * (r - u ^ 2) / r := by
    unfold fPrimal
    field_simp [hr_pos.ne']
    ring
  rw [hcomp]
  have h1 : 0 ≤ 4 * r * (x - u * (1 + r) / (2 * r)) ^ 2 := by positivity
  have h2 : 0 < (1 - r) ^ 2 * (r - u ^ 2) / r := div_pos (mul_pos (sq_pos_of_pos (by linarith)) (by linarith)) hr_pos
  linarith

private theorem exp_I_mul_re (θ : ℝ) : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
  rw [mul_comm Complex.I (θ : ℂ)]
  exact Complex.exp_ofReal_mul_I_re θ

private theorem exp_I_mul_im (θ : ℝ) : (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
  rw [mul_comm Complex.I (θ : ℂ)]
  exact Complex.exp_ofReal_mul_I_im θ

private theorem quad_unitCircle_norm_sq (u r θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) ^ 2 -
      ((2 * u : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (r : ℂ)‖ ^ 2 =
      fPrimal u r (Real.cos θ) := by
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz_re : z.re = Real.cos θ := exp_I_mul_re θ
  have hz_im : z.im = Real.sin θ := exp_I_mul_im θ
  have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.sub_im, Complex.mul_im,
    add_zero, hz_re, hz_im, fPrimal]
  set c := Real.cos θ
  set s := Real.sin θ
  have hs2' : s * s = 1 - c * c := by simpa [sq] using hs2
  have hsimp : (c * c - s * s - 2 * u * c + r) * (c * c - s * s - 2 * u * c + r) +
      (c * s + s * c - 2 * u * s) * (c * s + s * c - 2 * u * s) =
      (s * s) ^ 2 + (s * s) * (2 * c * c - 4 * u * c - 2 * r + 4 * u * u) +
      (c * c - 2 * u * c + r) ^ 2 := by ring
  rw [hsimp, hs2']
  ring

private theorem list_prod_eval (l : List ℂ[X]) (z : ℂ) :
    l.prod.eval z = (l.map (Polynomial.eval z)).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [Polynomial.eval_mul, ih]

private theorem list_norm_prod (l : List ℂ) : ‖l.prod‖ = (l.map norm).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem list_prod_sq (l : List ℝ) : l.prod ^ 2 = (l.map (fun x => x ^ 2)).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [mul_pow, ih]

private theorem list_prod_pos (l : List ℝ) (hl : ∀ x ∈ l, 0 < x) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact mul_pos (hl a (by simp)) (ih (fun x hx => hl x (by simp [hx])))

private theorem list_prod_gt_one (l : List ℝ) (hne : l ≠ []) (hl : ∀ x ∈ l, 1 < x) : 1 < l.prod := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    rw [List.prod_cons]
    have ha : 1 < a := hl a (by simp)
    cases t with
    | nil => simpa using ha
    | cons b t' =>
      have ht := ih (by simp) (fun x hx => hl x (by simp [hx]))
      nlinarith

/-- **Lemma 2.1 (Geometry and unit-circle modulus of `Q`)**. -/
theorem lemma_2_1_Q_geom :
    (∀ w : ℂ, F.Q.eval w = 0 →
      ‖w‖ < 1 ∧ ∃ f ∈ F.factors, ‖(1 : ℂ) - w‖ ^ 2 = 1 + (f.r - 2 * f.u) ∧ 1 < ‖(1 : ℂ) - w‖ ^ 2) ∧
    (∀ θ : ℝ, ‖F.Q.eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 =
      (F.factors.map (fun f => fPrimal f.u f.r (Real.cos θ) ^ f.m)).prod ∧
      0 < ‖F.Q.eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) ∧
    (F.Q.eval 1 = (F.Q1 : ℂ) ∧ 1 < F.Q1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    unfold Q at hw
    rw [list_prod_eval, List.prod_eq_zero_iff] at hw
    simp only [List.mem_map] at hw
    obtain ⟨_, ⟨f, hf, rfl⟩, hroot⟩ := hw
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C] at hroot
    have hq0 : w ^ 2 - 2 * (f.u : ℂ) * w + (f.r : ℂ) = 0 := by
      have h0 := eq_zero_of_pow_eq_zero hroot
      convert h0 using 1; push_cast; ring
    have hu0 := F.hu_pos f hf
    have hu1 := F.hu_lt f hf
    have hr0 := F.hr_gt f hf
    have hr1 := F.hr_lt f hf
    have hdisc : f.u ^ 2 < f.r := by nlinarith
    have hprops := quad_root_props (a := 1) hdisc hq0
    have hwn_lt : ‖w‖ < 1 := by
      have : ‖w‖ ^ 2 < 1 := hprops.2.2.1.symm ▸ hr1
      nlinarith [norm_nonneg w]
    have hdist1 : ‖(1 : ℂ) - w‖ ^ 2 = 1 + (f.r - 2 * f.u) := by
      rw [norm_sub_rev]
      have h1 := hprops.2.2.2
      simp only [Complex.ofReal_one] at h1
      linarith
    exact ⟨hwn_lt, f, hf, hdist1, by linarith⟩
  · intro θ
    have heq : ‖F.Q.eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 =
        (F.factors.map (fun f => fPrimal f.u f.r (Real.cos θ) ^ f.m)).prod := by
      unfold Q
      rw [list_prod_eval, list_norm_prod, list_prod_sq, List.map_map, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun f _ => ?_
      simp only [Function.comp_apply, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, norm_pow]
      rw [← pow_mul, mul_comm f.m 2, pow_mul, quad_unitCircle_norm_sq]
    have hpos : 0 < (F.factors.map (fun f => fPrimal f.u f.r (Real.cos θ) ^ f.m)).prod := by
      apply list_prod_pos
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨f, hf, rfl⟩ := hy
      exact pow_pos (fPrimal_pos_of_params (F.hu_pos f hf) (F.hu_lt f hf)
        (F.hr_gt f hf) (F.hr_lt f hf) (Real.cos θ)) f.m
    exact ⟨heq, heq.symm ▸ hpos⟩
  · have heval1 : F.Q.eval 1 = (F.Q1 : ℂ) := by
      unfold Q Q1
      rw [list_prod_eval, List.map_map]
      have hcast : ∀ l : List ℝ, (l.prod : ℂ) = (l.map (fun x : ℝ => (x : ℂ))).prod := by
        intro l; induction l with
        | nil => simp
        | cons a t ih => simp [ih]
      rw [hcast, List.map_map]
      congr 1
      refine List.map_congr_left fun f _ => ?_
      simp only [Function.comp_apply, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, one_pow, mul_one]
      push_cast
      ring
    have hgt1 : 1 < F.Q1 := by
      unfold Q1
      apply list_prod_gt_one
      · simp [F.hfactors_ne]
      · intro y hy
        rw [List.mem_map] at hy
        obtain ⟨f, hf, rfl⟩ := hy
        have hbase : 1 < 1 + (f.r - 2 * f.u) := by linarith [F.hr_gt f hf]
        have hm := F.hpos_m f hf
        exact one_lt_pow₀ hbase (by omega)
    exact ⟨heval1, hgt1⟩

/-! ## Section 5: Lemma 2.2 (Integration-by-Parts Representation and Defect Bounds) -/

theorem norm_deriv_Q_le_M_Q' {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(Polynomial.derivative F.Q).eval w‖ ≤ F.M_Q' := by
  have hdeg : (Polynomial.derivative F.Q).natDegree < 2 * F.M := by
    calc (Polynomial.derivative F.Q).natDegree ≤ F.Q.natDegree - 1 := Polynomial.natDegree_derivative_le _
      _ = 2 * F.M - 1 := by rw [F.Q_natDegree]
      _ < 2 * F.M := by have := F.M_pos; omega
  rw [Polynomial.eval_eq_sum_range' hdeg]
  calc ‖∑ j ∈ Finset.range (2 * F.M), (Polynomial.derivative F.Q).coeff j * w ^ j‖
      ≤ ∑ j ∈ Finset.range (2 * F.M), ‖(Polynomial.derivative F.Q).coeff j * w ^ j‖ :=
        norm_sum_le _ _
    _ ≤ F.M_Q' := by
      unfold M_Q'
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Polynomial.coeff_derivative, norm_mul, norm_mul, norm_pow]
      have hcast_norm : ‖((j : ℂ) + 1)‖ = ((j + 1 : ℕ) : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]
      rw [hcast_norm]
      have hpow : ‖w‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
      have h1 : ‖F.Q.coeff (j + 1)‖ * ((j + 1 : ℕ) : ℝ) * ‖w‖ ^ j ≤
          ‖F.Q.coeff (j + 1)‖ * ((j + 1 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      linarith

/-- **Lemma 2.2 (Exact integration-by-parts representation and uniform defect bounds)**. -/
theorem lemma_2_2_ibp {n : ℕ} (hn_gt : 2 * F.M < n) :
    (∀ z : ℂ, (F.H_tilde n).eval z = F.Q.eval z - (z + (F.delta n : ℂ)) *
      ∫ s in (0 : ℝ)..1, (s : ℂ) ^ (n - 2 * F.M) *
        (Polynomial.derivative F.Q).eval ((s : ℂ) * z - ((1 - s : ℝ) : ℂ) * (F.delta n : ℂ))) ∧
    ((6 * F.γ ≤ (n : ℝ) → (2 * F.M : ℝ) + F.lam ≤ (n : ℝ) →
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        ‖(F.H_tilde n).eval z - F.Q.eval z‖ ≤
          (‖z‖ + F.delta n) * F.M_Q' / ((n - 2 * F.M + 1 : ℕ) : ℝ) ∧
        ‖(F.H_tilde n).eval z - F.Q.eval z‖ <
          2 * F.M_Q' / ((n - 2 * F.M + 1 : ℕ) : ℝ)) ∧
      ‖(F.H_tilde n).eval (F.a n : ℂ) - F.Q.eval 1‖ <
        (F.lam + 2) * F.M_Q' / ((n - 2 * F.M + 1 : ℕ) : ℝ))) := by
  have hint_rep : ∀ z : ℂ, (F.H_tilde n).eval z = F.Q.eval z - (z + (F.delta n : ℂ)) *
      ∫ s in (0 : ℝ)..1, (s : ℂ) ^ (n - 2 * F.M) *
        (Polynomial.derivative F.Q).eval ((s : ℂ) * z - ((1 - s : ℝ) : ℂ) * (F.delta n : ℂ)) := by
    intro z
    set w := z + (F.delta n : ℂ)
    have hQ' : Polynomial.derivative F.Q =
        ∑ j ∈ Finset.range (2 * F.M + 1),
          C ((j : ℂ) * (F.Q_shift n).coeff j) * (X + C (F.delta n : ℂ)) ^ (j - 1) := by
      conv_lhs => rw [F.Q_eq_sum_Q_shift n]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_add,
        Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one]
      simp only [map_mul, Polynomial.C_eq_natCast]
      ring
    have harg : ∀ s : ℝ, (s : ℂ) * z - ((1 - s : ℝ) : ℂ) * (F.delta n : ℂ) + (F.delta n : ℂ) =
        (s : ℂ) * w := by
      intro s; simp only [w]; push_cast; ring
    have hint_eval : ∫ s in (0 : ℝ)..1, (s : ℂ) ^ (n - 2 * F.M) *
        (Polynomial.derivative F.Q).eval ((s : ℂ) * z - ((1 - s : ℝ) : ℂ) * (F.delta n : ℂ)) =
        ∑ j ∈ Finset.range (2 * F.M + 1),
          ((j : ℂ) / ((n - 2 * F.M + j : ℕ) : ℂ)) * (F.Q_shift n).coeff j * w ^ (j - 1) := by
      have hfun : (fun s : ℝ => (s : ℂ) ^ (n - 2 * F.M) *
          (Polynomial.derivative F.Q).eval ((s : ℂ) * z - ((1 - s : ℝ) : ℂ) * (F.delta n : ℂ))) =
          fun s : ℝ => ∑ j ∈ Finset.range (2 * F.M + 1),
            ((j : ℂ) * (F.Q_shift n).coeff j * w ^ (j - 1)) * (s : ℂ) ^ (n - 2 * F.M + (j - 1)) := by
        ext s
        rw [hQ', Polynomial.eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, harg s, mul_pow, pow_add]
        ring
      rw [hfun, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul]
        have hpow_int : ∫ s in (0 : ℝ)..1, (s : ℂ) ^ (n - 2 * F.M + (j - 1)) =
            1 / ((n - 2 * F.M + (j - 1) + 1 : ℕ) : ℂ) := by
          have hreal : ∫ s in (0 : ℝ)..1, s ^ (n - 2 * F.M + (j - 1)) =
              1 / ((n - 2 * F.M + (j - 1) + 1 : ℕ) : ℝ) := by
            rw [integral_pow]; simp
          have hcomp := Complex.ofRealCLM.intervalIntegral_comp_comm
            ((continuous_pow (n - 2 * F.M + (j - 1))).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
          simp only [Complex.ofRealCLM_apply, Complex.ofReal_pow] at hcomp
          rw [hcomp, hreal]
          push_cast
          rfl
        rw [hpow_int]
        cases j with
        | zero => simp
        | succ k =>
          have hidx : n - 2 * F.M + (k + 1 - 1) + 1 = n - 2 * F.M + (k + 1) := by omega
          rw [hidx]
          ring
      · intro j _
        exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [hint_eval, Finset.mul_sum]
    conv_rhs => rw [F.Q_eq_sum_Q_shift n, Polynomial.eval_finsetSum]
    unfold H_tilde
    rw [Polynomial.eval_finsetSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X]
    have hne : ((n - 2 * F.M + j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    cases j with
    | zero =>
      have hne0 : ((n - 2 * F.M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [hne0]
    | succ k =>
      have hsplit : (w ^ (k + 1)) = w * w ^ k := pow_succ' w k
      have hcast : (((n - 2 * F.M + (k + 1) : ℕ) : ℂ)) =
          ((n - 2 * F.M : ℕ) : ℂ) + ((k + 1 : ℕ) : ℂ) := by
        push_cast; ring
      change (((n - 2 * F.M : ℕ) : ℂ) / ((n - 2 * F.M + (k + 1) : ℕ) : ℂ)) *
          (F.Q_shift n).coeff (k + 1) * w ^ (k + 1) =
        (F.Q_shift n).coeff (k + 1) * w ^ (k + 1) -
          w * (((k + 1 : ℕ) : ℂ) / ((n - 2 * F.M + (k + 1) : ℕ) : ℂ) *
            (F.Q_shift n).coeff (k + 1) * w ^ k)
      rw [hsplit]
      field_simp [hne]
      rw [hcast]
      ring
  refine ⟨hint_rep, ?_⟩
  intro h6γ h2Mlam
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hδ_pos : 0 < F.delta n := div_pos F.hγ_pos hn_pos
  have hδ_le : F.delta n ≤ 1 / 6 := by
    unfold delta
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    linarith
  have hbound_disc : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖(F.H_tilde n).eval z - F.Q.eval z‖ ≤
        (‖z‖ + F.delta n) * F.M_Q' / ((n - 2 * F.M + 1 : ℕ) : ℝ) ∧
      ‖(F.H_tilde n).eval z - F.Q.eval z‖ <
        2 * F.M_Q' / ((n - 2 * F.M + 1 : ℕ) : ℝ) := by
    intro z hz
    have hsub : (F.H_tilde n).eval z - F.Q.eval z = -(z + (F.delta n : ℂ)) *
        ∫ s in (0 : ℝ)..1, (s : ℂ) ^ (n - 2 * F.M) *
          (Polynomial.derivative F.Q).eval ((s : ℂ) * z - ((1 - s : ℝ) : ℂ) * (F.delta n : ℂ)) := by
      rw [hint_rep z]; ring
    rw [hsub, norm_mul, norm_neg]
    have hint_norm : ‖∫ s in (0 : ℝ)..1, (s : ℂ) ^ (n - 2 * F.M) *
        (Polynomial.derivative F.Q).eval ((s : ℂ) * z - ((1 - s : ℝ) : ℂ) * (F.delta n : ℂ))‖ ≤
        F.M_Q' / ((n - 2 * F.M + 1 : ℕ) : ℝ) := by
      have h1 : ‖∫ s in (0 : ℝ)..1, (s : ℂ) ^ (n - 2 * F.M) *
          (Polynomial.derivative F.Q).eval ((s : ℂ) * z - ((1 - s : ℝ) : ℂ) * (F.delta n : ℂ))‖ ≤
          ∫ s in (0 : ℝ)..1, s ^ (n - 2 * F.M) * F.M_Q' := by
        apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        · filter_upwards with s hs
          rw [Set.mem_Ioc] at hs
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.1.le _)
          apply F.norm_deriv_Q_le_M_Q'
          calc ‖(s : ℂ) * z - ((1 - s : ℝ) : ℂ) * (F.delta n : ℂ)‖
              ≤ ‖(s : ℂ) * z‖ + ‖((1 - s : ℝ) : ℂ) * (F.delta n : ℂ)‖ := norm_sub_le _ _
            _ = s * ‖z‖ + (1 - s) * F.delta n := by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_pos hs.1, abs_of_nonneg (by linarith [hs.2]), abs_of_pos hδ_pos]
            _ ≤ s * 1 + (1 - s) * 1 := by
                have h1a : s * ‖z‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hz hs.1.le
                have h2a : (1 - s) * F.delta n ≤ (1 - s) * 1 :=
                  mul_le_mul_of_nonneg_left (by linarith) (by linarith [hs.2])
                linarith
            _ = 1 := by ring
        · exact ((continuous_pow (n - 2 * F.M)).mul continuous_const).intervalIntegrable 0 1
      have h2 : ∫ s in (0 : ℝ)..1, s ^ (n - 2 * F.M) * F.M_Q' =
          F.M_Q' / ((n - 2 * F.M + 1 : ℕ) : ℝ) := by
        rw [intervalIntegral.integral_mul_const, integral_pow]
        simp [div_eq_mul_inv, mul_comm]
      exact h1.trans_eq h2
    have hzd : ‖z + (F.delta n : ℂ)‖ ≤ ‖z‖ + F.delta n := by
      calc ‖z + (F.delta n : ℂ)‖ ≤ ‖z‖ + ‖(F.delta n : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ + F.delta n := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
    have hle1 : ‖z + (F.delta n : ℂ)‖ *
        ‖∫ s in (0 : ℝ)..1, (s : ℂ) ^ (n - 2 * F.M) *
          (Polynomial.derivative F.Q).eval ((s : ℂ) * z - ((1 - s : ℝ) : ℂ) * (F.delta n : ℂ))‖ ≤
        (‖z‖ + F.delta n) * F.M_Q' / ((n - 2 * F.M + 1 : ℕ) : ℝ) := by
      rw [mul_div_assoc]
      exact mul_le_mul hzd hint_norm (norm_nonneg _) (by linarith [norm_nonneg z])
    have hlt2 : (‖z‖ + F.delta n) * F.M_Q' / ((n - 2 * F.M + 1 : ℕ) : ℝ) <
        2 * F.M_Q' / ((n - 2 * F.M + 1 : ℕ) : ℝ) := by
      apply div_lt_div_of_pos_right _ (by positivity)
      exact mul_lt_mul_of_pos_right (by linarith) F.M_Q'_pos
    exact ⟨hle1, lt_of_le_of_lt hle1 hlt2⟩
  refine ⟨hbound_disc, ?_⟩
  have ha_pos : 0 < F.a n := by
    unfold a
    have h1 : F.lam < (n : ℝ) := by
      have : (2 : ℝ) ≤ (2 * F.M : ℝ) := by exact_mod_cast (show 2 ≤ 2 * F.M by have := F.M_pos; omega)
      linarith
    rw [sub_pos, div_lt_one hn_pos]
    exact h1
  have ha_lt1 : F.a n < 1 := by
    unfold a
    linarith [div_pos F.lam_pos hn_pos]
  have ha_norm : ‖(F.a n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos]
    exact ha_lt1.le
  have h1 := (hbound_disc (F.a n : ℂ) ha_norm).2
  -- Bound ‖Q(a_n) - Q(1)‖ via FTC along [a_n, 1]
  have hQ_sub : F.Q.eval 1 - F.Q.eval (F.a n : ℂ) =
      ∫ t in F.a n..1, (Polynomial.derivative F.Q).eval (t : ℂ) := by
    symm
    have hderiv : ∀ t ∈ Set.uIcc (F.a n) 1,
        HasDerivAt (fun s : ℝ => F.Q.eval (s : ℂ)) ((Polynomial.derivative F.Q).eval (t : ℂ)) t := by
      intro t _
      have h := (F.Q.hasDerivAt (t : ℂ)).comp t Complex.ofRealCLM.hasDerivAt
      have heq : (Polynomial.derivative F.Q).eval (t : ℂ) * Complex.ofRealCLM 1 =
          (Polynomial.derivative F.Q).eval (t : ℂ) := by simp
      rw [heq] at h
      exact h
    have hcont : Continuous (fun s : ℝ => (Polynomial.derivative F.Q).eval (s : ℂ)) := by fun_prop
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (F.a n) 1)
    simpa using this
  have h2 : ‖F.Q.eval (F.a n : ℂ) - F.Q.eval 1‖ <
      F.lam * F.M_Q' / ((n - 2 * F.M + 1 : ℕ) : ℝ) := by
    rw [norm_sub_rev, hQ_sub]
    have hle_int : ‖∫ t in F.a n..1, (Polynomial.derivative F.Q).eval (t : ℂ)‖ ≤
        F.M_Q' * (1 - F.a n) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := F.a n) (b := 1)
        (C := F.M_Q') (fun t ht => by
          rw [Set.uIoc_of_le ha_lt1.le] at ht
          apply F.norm_deriv_Q_le_M_Q'
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_trans ha_pos ht.1)]
          exact ht.2)
      simpa [abs_of_pos (sub_pos.mpr ha_lt1)] using this
    have hsub_a : 1 - F.a n = F.lam / (n : ℝ) := by unfold a; ring
    rw [hsub_a] at hle_int
    have hden_lt : ((n - 2 * F.M + 1 : ℕ) : ℝ) < (n : ℝ) := by
      have := F.M_pos
      exact_mod_cast (show n - 2 * F.M + 1 < n by omega)
    have hden_pos : (0 : ℝ) < ((n - 2 * F.M + 1 : ℕ) : ℝ) := by positivity
    have hlt : F.lam * F.M_Q' / (n : ℝ) < F.lam * F.M_Q' / ((n - 2 * F.M + 1 : ℕ) : ℝ) :=
      div_lt_div_of_pos_left (mul_pos F.lam_pos F.M_Q'_pos) hden_pos hden_lt
    calc ‖∫ t in F.a n..1, (Polynomial.derivative F.Q).eval (t : ℂ)‖
        ≤ F.M_Q' * (F.lam / (n : ℝ)) := hle_int
      _ = F.lam * F.M_Q' / (n : ℝ) := by ring
      _ < F.lam * F.M_Q' / ((n - 2 * F.M + 1 : ℕ) : ℝ) := hlt
  calc ‖(F.H_tilde n).eval (F.a n : ℂ) - F.Q.eval 1‖
      = ‖((F.H_tilde n).eval (F.a n : ℂ) - F.Q.eval (F.a n : ℂ)) +
          (F.Q.eval (F.a n : ℂ) - F.Q.eval 1)‖ := by ring_nf
    _ ≤ ‖(F.H_tilde n).eval (F.a n : ℂ) - F.Q.eval (F.a n : ℂ)‖ +
          ‖F.Q.eval (F.a n : ℂ) - F.Q.eval 1‖ := norm_add_le _ _
    _ < 2 * F.M_Q' / ((n - 2 * F.M + 1 : ℕ) : ℝ) +
          F.lam * F.M_Q' / ((n - 2 * F.M + 1 : ℕ) : ℝ) := add_lt_add h1 h2
    _ = (F.lam + 2) * F.M_Q' / ((n - 2 * F.M + 1 : ℕ) : ℝ) := by ring

/-! ## Section 6: Lemma 2.3 (Effective Exponential Factor Comparison) -/

/-- **Lemma 2.3 (Effective exponential factor comparison)**. -/
theorem lemma_2_3_exp_factor {n : ℕ} (h6γ : 6 * F.γ ≤ (n : ℝ))
    (h2M2lam : (2 * F.M : ℝ) + 2 * F.lam ≤ (n : ℝ)) (θ : ℝ) :
    Real.exp (F.t + F.γ * Real.cos θ) * (1 - F.C_exp / (n : ℝ)) ≤
      (‖Complex.exp (Complex.I * (θ : ℂ)) + (F.delta n : ℂ)‖ / (F.a n + F.delta n)) ^ (n - 2 * F.M) := by
  have hM := F.M_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [F.hγ_pos]
  have h2M_lt_n : 2 * F.M < n := by
    have : (2 * F.M : ℝ) < (n : ℝ) := by linarith [F.lam_pos]
    exact_mod_cast this
  have hδ_pos : 0 < F.delta n := div_pos F.hγ_pos hn_pos
  have hδ_le : F.delta n ≤ 1 / 6 := by
    unfold delta; rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
  set x := Real.cos θ
  have hx_le1 : |x| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  set y := 2 * F.delta n * x + (F.delta n) ^ 2
  have hy_abs : |y| ≤ 1 / 2 := by
    have h1 : |2 * F.delta n * x| ≤ 2 * F.delta n := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * F.delta n)]
      nlinarith [hx_le1]
    have h2 : |(F.delta n) ^ 2| = (F.delta n) ^ 2 := abs_of_nonneg (sq_nonneg _)
    calc |y| ≤ |2 * F.delta n * x| + |(F.delta n) ^ 2| := abs_add_le _ _
      _ ≤ 2 * F.delta n + (F.delta n) ^ 2 := by linarith
      _ ≤ 1 / 2 := by nlinarith
  have h1py_pos : 0 < 1 + y := by linarith [(abs_le.mp hy_abs).1]
  have hnorm_sq : ‖Complex.exp (Complex.I * (θ : ℂ)) + (F.delta n : ℂ)‖ ^ 2 = 1 + y := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero,
      exp_I_mul_re, exp_I_mul_im]
    have hcs := Real.cos_sq_add_sin_sq θ
    simp only [y, x]
    nlinarith [hcs]
  have hnorm_pos : 0 < ‖Complex.exp (Complex.I * (θ : ℂ)) + (F.delta n : ℂ)‖ := by
    have hsq_pos : 0 < ‖Complex.exp (Complex.I * (θ : ℂ)) + (F.delta n : ℂ)‖ ^ 2 :=
      hnorm_sq.symm ▸ h1py_pos
    nlinarith [norm_nonneg (Complex.exp (Complex.I * (θ : ℂ)) + (F.delta n : ℂ))]
  have hlog_num : F.delta n * x - 2 * (F.delta n) ^ 2 ≤
      Real.log ‖Complex.exp (Complex.I * (θ : ℂ)) + (F.delta n : ℂ)‖ := by
    have h1 : y - y ^ 2 ≤ Real.log (1 + y) := log_one_add_ge_sub_sq hy_abs
    have h2 : 2 * Real.log ‖Complex.exp (Complex.I * (θ : ℂ)) + (F.delta n : ℂ)‖ = Real.log (1 + y) := by
      rw [← hnorm_sq, Real.log_pow]; simp
    have h3 : 4 * x ^ 2 + 4 * F.delta n * x + (F.delta n) ^ 2 - 1 ≤ 4 := by
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx_le1]
      have hx_hi : x ≤ 1 := (abs_le.mp hx_le1).2
      nlinarith
    have h4 : 2 * F.delta n * x - 4 * (F.delta n) ^ 2 ≤ y - y ^ 2 := by
      have hexp : y - y ^ 2 = 2 * F.delta n * x - (F.delta n) ^ 2 *
          (4 * x ^ 2 + 4 * F.delta n * x + (F.delta n) ^ 2 - 1) := by
        simp only [y]; ring
      rw [hexp]
      nlinarith [sq_nonneg (F.delta n)]
    linarith
  have hnm_cast : ((n - 2 * F.M : ℕ) : ℝ) = (n : ℝ) - (2 * F.M : ℝ) := by
    rw [Nat.cast_sub h2M_lt_n.le]; push_cast; rfl
  have hnm_pos : (0 : ℝ) < ((n - 2 * F.M : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 * F.M by omega)
  have hterm1 : F.γ * x - (2 * (F.M : ℝ) * F.γ + 2 * F.γ ^ 2) / (n : ℝ) ≤
      ((n - 2 * F.M : ℕ) : ℝ) * Real.log ‖Complex.exp (Complex.I * (θ : ℂ)) + (F.delta n : ℂ)‖ := by
    have hmul := mul_le_mul_of_nonneg_left hlog_num hnm_pos.le
    have hx_le : x ≤ 1 := (abs_le.mp hx_le1).2
    have hsimp : ((n - 2 * F.M : ℕ) : ℝ) * (F.delta n * x - 2 * (F.delta n) ^ 2) =
        F.γ * x - (2 * (F.M : ℝ) * F.γ * x) / (n : ℝ) -
          2 * (((n - 2 * F.M : ℕ) : ℝ) / (n : ℝ)) * (F.γ ^ 2 / (n : ℝ)) := by
      rw [hnm_cast]; unfold delta; field_simp [hn_pos.ne']
    have hMγ_nn : 0 ≤ 2 * (F.M : ℝ) * F.γ :=
      mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) F.hγ_pos.le
    have hbound1 : (2 * (F.M : ℝ) * F.γ * x) / (n : ℝ) ≤ (2 * (F.M : ℝ) * F.γ) / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hn_pos.le
      nlinarith
    have hbound2 : 2 * (((n - 2 * F.M : ℕ) : ℝ) / (n : ℝ)) * (F.γ ^ 2 / (n : ℝ)) ≤
        (2 * F.γ ^ 2) / (n : ℝ) := by
      have hfrac : ((n - 2 * F.M : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; exact_mod_cast Nat.sub_le n (2 * F.M)
      have hpos2 : 0 ≤ F.γ ^ 2 / (n : ℝ) := by positivity
      calc 2 * (((n - 2 * F.M : ℕ) : ℝ) / (n : ℝ)) * (F.γ ^ 2 / (n : ℝ))
          ≤ 2 * 1 * (F.γ ^ 2 / (n : ℝ)) := by nlinarith
        _ = (2 * F.γ ^ 2) / (n : ℝ) := by ring
    have hadd_div : (2 * (F.M : ℝ) * F.γ + 2 * F.γ ^ 2) / (n : ℝ) =
        (2 * (F.M : ℝ) * F.γ) / (n : ℝ) + (2 * F.γ ^ 2) / (n : ℝ) := add_div _ _ _
    linarith
  -- Denominator: a_n + δ_n = 1 - t / n > 0
  have had_eq : F.a n + F.delta n = 1 - F.t / (n : ℝ) := by
    unfold a delta lam; ring
  have had_pos : 0 < F.a n + F.delta n := by
    rw [had_eq, sub_pos, div_lt_one hn_pos]
    linarith [F.hγ_pos, show (0 : ℝ) ≤ (2 * F.M : ℝ) by positivity, show F.lam = F.t + F.γ from rfl]
  have hlog_den : F.t / (n : ℝ) ≤ -Real.log (F.a n + F.delta n) := by
    have hle := Real.log_le_sub_one_of_pos had_pos
    rw [had_eq] at hle ⊢
    linarith
  have hterm2 : F.t - (2 * (F.M : ℝ) * F.t) / (n : ℝ) ≤
      -((n - 2 * F.M : ℕ) : ℝ) * Real.log (F.a n + F.delta n) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_den hnm_pos.le
    have hsimp : ((n - 2 * F.M : ℕ) : ℝ) * (F.t / (n : ℝ)) = F.t - (2 * (F.M : ℝ) * F.t) / (n : ℝ) := by
      rw [hnm_cast]; field_simp [hn_pos.ne']
    linarith
  have hlog_tot : F.t + F.γ * x - F.C_exp / (n : ℝ) ≤
      Real.log ((‖Complex.exp (Complex.I * (θ : ℂ)) + (F.delta n : ℂ)‖ /
        (F.a n + F.delta n)) ^ (n - 2 * F.M)) := by
    rw [Real.log_pow, Real.log_div hnorm_pos.ne' had_pos.ne']
    have hC : F.C_exp / (n : ℝ) = (2 * (F.M : ℝ) * F.γ + 2 * F.γ ^ 2) / (n : ℝ) +
        (2 * (F.M : ℝ) * F.t) / (n : ℝ) := by
      unfold C_exp lam; ring
    linarith
  have hexp_tot : Real.exp (F.t + F.γ * x - F.C_exp / (n : ℝ)) ≤
      (‖Complex.exp (Complex.I * (θ : ℂ)) + (F.delta n : ℂ)‖ / (F.a n + F.delta n)) ^ (n - 2 * F.M) := by
    have h := Real.exp_le_exp.mpr hlog_tot
    rwa [Real.exp_log (pow_pos (div_pos hnorm_pos had_pos) _)] at h
  calc Real.exp (F.t + F.γ * x) * (1 - F.C_exp / (n : ℝ))
      ≤ Real.exp (F.t + F.γ * x) * Real.exp (-(F.C_exp / (n : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (-(F.C_exp / (n : ℝ)))]
    _ = Real.exp (F.t + F.γ * x - F.C_exp / (n : ℝ)) := by
        rw [← Real.exp_add, sub_eq_add_neg]
    _ ≤ (‖Complex.exp (Complex.I * (θ : ℂ)) + (F.delta n : ℂ)‖ / (F.a n + F.delta n)) ^ (n - 2 * F.M) :=
        hexp_tot

/-! ## Section 7: Lemma 2.4 (Nearest Critical Point Dominance) -/

/-- **Lemma 2.4 (Nearest critical point dominance)**:
Under `n ≥ max(2M + 2, 2M + λ + 1, 2λ / ε_min)`, `d(p_n, a_n) = 1 - t / n`. -/
theorem lemma_2_4_nearest_crit {n : ℕ} {ε_min : ℝ} (hε_pos : 0 < ε_min)
    (hε_le : ∀ f ∈ F.factors, ε_min ≤ f.r - 2 * f.u)
    (h2M2 : 2 * F.M + 2 ≤ n)
    (h2Mlam1 : (2 * F.M : ℝ) + F.lam + 1 ≤ (n : ℝ))
    (h2lam : 2 * F.lam / ε_min ≤ (n : ℝ)) :
    critDist (F.p n) (F.a n) = 1 - F.t / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2M_lt : 2 * F.M < n := by omega
  have h1mt_pos : 0 < 1 - F.t / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn_pos]
    linarith [F.hγ_pos, show (0 : ℝ) ≤ (2 * F.M : ℝ) by positivity, show F.lam = F.t + F.γ from rfl]
  have h1mt_lt1 : 1 - F.t / (n : ℝ) < 1 := by linarith [div_pos F.ht_pos hn_pos]
  have hdp := F.p_derivative_eq (n := n) (by omega)
  set w₀ : ℂ := (-(F.delta n) : ℂ)
  have hw₀_root : (Polynomial.derivative (F.p n)).eval w₀ = 0 := by
    rw [hdp]
    simp [w₀, zero_pow (show n - 1 - 2 * F.M ≠ 0 by omega)]
  have hw₀_dist : ‖w₀ - (F.a n : ℂ)‖ = 1 - F.t / (n : ℝ) := by
    have hsub : w₀ - (F.a n : ℂ) = -(((1 - F.t / (n : ℝ) : ℝ) : ℂ)) := by
      simp only [w₀, a, delta, lam]
      push_cast; ring
    rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1mt_pos]
  have hpm := F.p_monic_and_natDegree h2M_lt
  have hdeg2 : 2 ≤ (F.p n).natDegree := by rw [hpm.2]; have := F.M_pos; omega
  rw [← hw₀_dist]
  apply critDist_eq_of_min hpm.1 hdeg2 hw₀_root
  intro w hw
  rw [hdp, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, mul_eq_zero] at hw
  rcases hw with (hn0 | hlin) | hQ0
  · exact absurd (Nat.cast_eq_zero.mp hn0) (by omega)
  · have h0 : w + (F.delta n : ℂ) = 0 := eq_zero_of_pow_eq_zero hlin
    have hweq : w = w₀ := eq_neg_of_add_eq_zero_left h0
    rw [hweq]
  · unfold Q at hQ0
    rw [list_prod_eval, List.prod_eq_zero_iff] at hQ0
    simp only [List.mem_map] at hQ0
    obtain ⟨_, ⟨f, hf, rfl⟩, hroot⟩ := hQ0
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C] at hroot
    have hq0 : w ^ 2 - 2 * (f.u : ℂ) * w + (f.r : ℂ) = 0 := by
      have h0 := eq_zero_of_pow_eq_zero hroot
      convert h0 using 1; push_cast; ring
    have hu0 := F.hu_pos f hf
    have hu1 := F.hu_lt f hf
    have hr0 := F.hr_gt f hf
    have hdisc : f.u ^ 2 < f.r := by nlinarith
    have hdist_sq := (quad_root_props (a := F.a n) hdisc hq0).2.2.2
    have hexpand : (F.a n) ^ 2 - 2 * F.a n * f.u + f.r =
        1 + (f.r - 2 * f.u) - 2 * F.lam * (1 - f.u) / (n : ℝ) + (F.lam / (n : ℝ)) ^ 2 := by
      unfold a; ring
    rw [hexpand] at hdist_sq
    have hεk : 2 * F.lam / (n : ℝ) ≤ f.r - 2 * f.u := by
      have h1 : 2 * F.lam ≤ (n : ℝ) * ε_min := (div_le_iff₀ hε_pos).mp h2lam
      rw [div_le_iff₀ hn_pos]
      have h2 := hε_le f hf
      nlinarith
    have hgt1 : 1 < ‖w - (F.a n : ℂ)‖ ^ 2 := by
      rw [hdist_sq]
      have hpos_u : 0 < 2 * F.lam * f.u / (n : ℝ) := div_pos (mul_pos (mul_pos two_pos F.lam_pos) hu0) hn_pos
      have hsq_nn : 0 ≤ (F.lam / (n : ℝ)) ^ 2 := sq_nonneg _
      have hsub_eq : 2 * F.lam * (1 - f.u) / (n : ℝ) = 2 * F.lam / (n : ℝ) - 2 * F.lam * f.u / (n : ℝ) := by ring
      linarith
    rw [hw₀_dist]
    have : (1 - F.t / (n : ℝ)) ^ 2 < ‖w - (F.a n : ℂ)‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (w - (F.a n : ℂ))]

/-! ## Section 8: Lemma 2.5 (Master Effective Rouche Theorem) -/

/-- Conjugate symmetry of `Q` since `Q` has real coefficients. -/
theorem Q_eval_conj (z : ℂ) : F.Q.eval (star z) = star (F.Q.eval z) := by
  unfold Q
  rw [list_prod_eval, list_prod_eval]
  have hstar_prod : ∀ l : List ℂ, star l.prod = (l.map star).prod := by
    intro l; induction l with
    | nil => simp
    | cons a t ih => simp [star_mul', ih]
  rw [hstar_prod, List.map_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun f _ => ?_
  simp only [Function.comp_apply, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Complex.star_def,
    map_pow, map_add, map_sub, map_mul, Complex.conj_ofReal]

/-- Conjugate symmetry of `q_n` since `q_n` has real coefficients. -/
theorem q_eval_conj {n : ℕ} (h2M_lt : 2 * F.M < n) (z : ℂ) :
    (F.q n).eval (star z) = star ((F.q n).eval z) := by
  have hQshift_conj : ∀ j : ℕ, star ((F.Q_shift n).coeff j) = (F.Q_shift n).coeff j := by
    have hQs : ∀ w : ℂ, (F.Q_shift n).eval (star w) = star ((F.Q_shift n).eval w) := by
      intro w
      unfold Q_shift
      rw [Polynomial.eval_comp, Polynomial.eval_comp]
      have hsub : (X - C (F.delta n : ℂ)).eval (star w) = star ((X - C (F.delta n : ℂ)).eval w) := by
        simp
      rw [hsub, F.Q_eval_conj]
    have hmap_eq : (F.Q_shift n).map (starRingEnd ℂ) = F.Q_shift n := by
      apply Polynomial.funext
      intro w
      have h1 : ((F.Q_shift n).map (starRingEnd ℂ)).eval w =
          star ((F.Q_shift n).eval (star w)) := by
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
        simp only [Complex.star_def, map_sum, map_mul, map_pow, RingHomCompTriple.comp_apply,
          RingHom.id_apply]
      rw [h1, hQs, star_star]
    intro j
    have hc := congrArg (fun R : ℂ[X] => R.coeff j) hmap_eq
    simpa [Polynomial.coeff_map, Complex.star_def] using hc
  rw [F.q_eq_sum h2M_lt, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  simp only [Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, map_mul, map_div₀, map_natCast, map_pow, map_add, Complex.conj_ofReal]
  have hre : (starRingEnd ℂ) ((F.Q_shift n).coeff j) = (F.Q_shift n).coeff j := hQshift_conj j
  rw [hre]

theorem unitCircle_param (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      (z = Complex.exp (Complex.I * (θ : ℂ)) ∨ star z = Complex.exp (Complex.I * (θ : ℂ))) := by
  set θ := Real.arccos z.re
  have hz_re_lo : -1 ≤ z.re := by
    have := Complex.abs_re_le_norm z; rw [hz] at this; exact (abs_le.mp this).1
  have hz_re_hi : z.re ≤ 1 := by
    have := Complex.abs_re_le_norm z; rw [hz] at this; exact (abs_le.mp this).2
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos : Real.cos θ = z.re := Real.cos_arccos hz_re_lo hz_re_hi
  have hsin_sq : Real.sin θ ^ 2 = z.im ^ 2 := by
    have h1 := Real.cos_sq_add_sin_sq θ
    have h2 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply, hz, one_pow] at this
      nlinarith
    nlinarith
  have hexp_eq : Complex.exp (Complex.I * (θ : ℂ)) = ⟨Real.cos θ, Real.sin θ⟩ := by
    apply Complex.ext
    · exact exp_I_mul_re θ
    · exact exp_I_mul_im θ
  refine ⟨θ, hθ_mem, ?_⟩
  rcases eq_or_eq_neg_of_sq_eq_sq (Real.sin θ) z.im hsin_sq with hpos | hneg
  · left
    apply Complex.ext
    · rw [hexp_eq]; exact hcos.symm
    · rw [hexp_eq]; exact hpos.symm
  · right
    apply Complex.ext
    · rw [hexp_eq]; simp [hcos]
    · rw [hexp_eq]; simp [hneg]

private theorem norm_q_a_lt_norm_q_exp
    {q_min_lo : ℝ} (hqmin_pos : 0 < q_min_lo)
    (hqmin_le : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      q_min_lo ≤ ‖F.Q.eval (Complex.exp (Complex.I * (θ : ℂ)))‖)
    (hcond1 : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      ((1 + F.η) * F.Q1) ^ 2 ≤
        ‖F.Q.eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 *
          Real.exp (2 * (F.t + F.γ * Real.cos θ)))
    {n : ℕ}
    (hN1_a : 6 * F.γ ≤ (n : ℝ))
    (hN1_b : (2 * F.M : ℝ) + 2 * F.lam ≤ (n : ℝ))
    (hN1_c : 2 * F.M + 2 ≤ n)
    (hN4 : (1 + F.η) * (F.C_exp + 2 * F.M_Q' / q_min_lo) + (F.lam + 2) * F.M_Q' / F.Q1 <
      F.η * ((n - 2 * F.M + 1 : ℕ) : ℝ))
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    ‖(F.q n).eval (F.a n : ℂ)‖ < ‖(F.q n).eval (Complex.exp (Complex.I * (θ : ℂ)))‖ := by
  have hM := F.M_pos
  have h2M_lt : 2 * F.M < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2Mlam : (2 * F.M : ℝ) + F.lam ≤ (n : ℝ) := by linarith [F.lam_pos]
  set k : ℝ := ((n - 2 * F.M + 1 : ℕ) : ℝ)
  have hk_pos : 0 < k := by positivity
  have hk_lt_n : k < (n : ℝ) := by
    show ((n - 2 * F.M + 1 : ℕ) : ℝ) < (n : ℝ)
    exact_mod_cast (show n - 2 * F.M + 1 < n by omega)
  have hQgeom := F.lemma_2_1_Q_geom
  have hibp := (F.lemma_2_2_ibp h2M_lt).2 hN1_a h2Mlam
  set B₁ : ℝ := 2 * F.M_Q' / q_min_lo
  set B₂ : ℝ := (F.lam + 2) * F.M_Q' / F.Q1
  set u : ℝ := F.C_exp / (n : ℝ)
  set v : ℝ := B₁ / k
  have hB₁_pos : 0 < B₁ := div_pos (mul_pos two_pos F.M_Q'_pos) hqmin_pos
  have hB₂_pos : 0 < B₂ := div_pos (mul_pos (by linarith [F.lam_pos]) F.M_Q'_pos) (by linarith [hQgeom.2.2.2])
  have hCexp_pos : 0 < F.C_exp := by
    unfold C_exp
    have : 0 < 2 * (F.M : ℝ) * F.lam := mul_pos (mul_pos two_pos (by exact_mod_cast hM)) F.lam_pos
    have : 0 < 2 * F.γ ^ 2 := mul_pos two_pos (sq_pos_of_pos F.hγ_pos)
    linarith
  have hu_pos : 0 < u := div_pos hCexp_pos hn_pos
  have hv_pos : 0 < v := div_pos hB₁_pos hk_pos
  have hk_gt : F.C_exp + B₁ < k := by
    have h1 : (1 + F.η) * (F.C_exp + B₁) < F.η * k := by linarith
    nlinarith [F.hη_pos]
  have hu_lt1 : u < 1 := (div_lt_one hn_pos).mpr (lt_trans (by linarith) hk_lt_n)
  have hv_lt1 : v < 1 := (div_lt_one hk_pos).mpr (by linarith)
  have h1m_ineq : 1 + B₂ / k < (1 - u) * (1 - v) * (1 + F.η) := by
    have hu_lt : u < F.C_exp / k := div_lt_div_of_pos_left hCexp_pos hk_pos hk_lt_n
    have hsum_lt1 : u + v < (F.C_exp + B₁) / k := by
      have : F.C_exp / k + B₁ / k = (F.C_exp + B₁) / k := by ring
      linarith
    have hprod_ge : 1 - (F.C_exp + B₁) / k < (1 - u) * (1 - v) := by
      have : 0 < u * v := mul_pos hu_pos hv_pos
      nlinarith
    have hstep : 1 + B₂ / k < (1 - (F.C_exp + B₁) / k) * (1 + F.η) := by
      rw [← mul_lt_mul_iff_left₀ hk_pos]
      have hl : (1 + B₂ / k) * k = k + B₂ := by field_simp [hk_pos.ne']
      have hr : (1 - (F.C_exp + B₁) / k) * (1 + F.η) * k =
          (k - (F.C_exp + B₁)) * (1 + F.η) := by field_simp [hk_pos.ne']
      rw [hl, hr]
      linarith
    nlinarith [F.hη_pos]
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz1 : ‖z‖ = 1 := by simp [z, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hH_lo : ‖F.Q.eval z‖ * (1 - v) < ‖(F.H_tilde n).eval z‖ := by
    have hdiff := (hibp.1 z (le_of_eq hz1)).2
    have hrev : ‖F.Q.eval z‖ - ‖(F.H_tilde n).eval z‖ ≤ ‖(F.H_tilde n).eval z - F.Q.eval z‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have hv_bound : 2 * F.M_Q' / k ≤ ‖F.Q.eval z‖ * v := by
      have h1 : B₁ / k = (2 * F.M_Q' / k) / q_min_lo := by simp only [B₁]; ring
      rw [show v = B₁ / k from rfl, h1, ← mul_div_assoc]
      have h2 : 1 ≤ ‖F.Q.eval z‖ / q_min_lo := (one_le_div hqmin_pos).mpr (hqmin_le θ hθ)
      have hpos_m : 0 ≤ 2 * F.M_Q' / k := div_nonneg (mul_nonneg zero_le_two F.M_Q'_pos.le) hk_pos.le
      calc 2 * F.M_Q' / k = (2 * F.M_Q' / k) * 1 := (mul_one _).symm
        _ ≤ (2 * F.M_Q' / k) * (‖F.Q.eval z‖ / q_min_lo) :=
            mul_le_mul_of_nonneg_left h2 hpos_m
        _ = ‖F.Q.eval z‖ * (2 * F.M_Q' / k) / q_min_lo := by ring
    linarith
  have hH_a_hi : ‖(F.H_tilde n).eval (F.a n : ℂ)‖ < F.Q1 * (1 + B₂ / k) := by
    have hdiff := hibp.2
    have hQ1_norm : ‖F.Q.eval 1‖ = F.Q1 := by
      rw [hQgeom.2.2.1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hQgeom.2.2.2])]
    have htri : ‖(F.H_tilde n).eval (F.a n : ℂ)‖ ≤
        ‖F.Q.eval 1‖ + ‖(F.H_tilde n).eval (F.a n : ℂ) - F.Q.eval 1‖ := by
      have := norm_add_le (F.Q.eval 1) ((F.H_tilde n).eval (F.a n : ℂ) - F.Q.eval 1)
      simpa using this
    have hB2_eq : F.Q1 * (B₂ / k) = (F.lam + 2) * F.M_Q' / k := by
      simp only [B₂]; field_simp [(show F.Q1 ≠ 0 by linarith [hQgeom.2.2.2])]
    linarith
  have hcond1_sqrt : (1 + F.η) * F.Q1 ≤ ‖F.Q.eval z‖ * Real.exp (F.t + F.γ * Real.cos θ) := by
    have hsq := hcond1 θ hθ
    have hrhs_sq : (‖F.Q.eval z‖ * Real.exp (F.t + F.γ * Real.cos θ)) ^ 2 =
        ‖F.Q.eval z‖ ^ 2 * Real.exp (2 * (F.t + F.γ * Real.cos θ)) := by
      rw [mul_pow, ← Real.exp_natCast_mul]; simp
    rw [← hrhs_sq] at hsq
    have hl_nn : 0 ≤ (1 + F.η) * F.Q1 := by nlinarith [F.hη_pos, hQgeom.2.2.2]
    have hr_nn : 0 ≤ ‖F.Q.eval z‖ * Real.exp (F.t + F.γ * Real.cos θ) := by positivity
    nlinarith
  have had_pos : 0 < F.a n + F.delta n := by
    have : F.a n + F.delta n = 1 - F.t / (n : ℝ) := by unfold a delta lam; ring
    rw [this, sub_pos, div_lt_one hn_pos]
    linarith [F.hγ_pos, show (0 : ℝ) ≤ (2 * F.M : ℝ) by positivity, show F.lam = F.t + F.γ from rfl]
  have hexp_fac := F.lemma_2_3_exp_factor hN1_a hN1_b θ
  have hpow_lo : (F.a n + F.delta n) ^ (n - 2 * F.M) *
      (Real.exp (F.t + F.γ * Real.cos θ) * (1 - u)) ≤
      ‖z + (F.delta n : ℂ)‖ ^ (n - 2 * F.M) := by
    rw [div_pow] at hexp_fac
    have h1 := (le_div_iff₀ (pow_pos had_pos (n - 2 * F.M))).mp hexp_fac
    simpa [mul_comm] using h1
  set scale : ℝ := ((n : ℝ) / ((n - 2 * F.M : ℕ) : ℝ))
  have hscale_pos : 0 < scale := div_pos hn_pos (by exact_mod_cast (show 0 < n - 2 * F.M by omega))
  have hqa_norm : ‖(F.q n).eval (F.a n : ℂ)‖ =
      scale * (F.a n + F.delta n) ^ (n - 2 * F.M) * ‖(F.H_tilde n).eval (F.a n : ℂ)‖ := by
    unfold q
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, norm_mul, norm_div, Complex.norm_natCast, norm_pow, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos had_pos]
    rfl
  have hqz_norm : ‖(F.q n).eval z‖ =
      scale * ‖z + (F.delta n : ℂ)‖ ^ (n - 2 * F.M) * ‖(F.H_tilde n).eval z‖ := by
    unfold q
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, norm_mul, norm_div, Complex.norm_natCast, norm_pow]
    rfl
  rw [hqa_norm, hqz_norm]
  have hA_pos : 0 < scale * (F.a n + F.delta n) ^ (n - 2 * F.M) := mul_pos hscale_pos (pow_pos had_pos _)
  have h1 : scale * (F.a n + F.delta n) ^ (n - 2 * F.M) * ‖(F.H_tilde n).eval (F.a n : ℂ)‖ <
      scale * (F.a n + F.delta n) ^ (n - 2 * F.M) * (F.Q1 * (1 + B₂ / k)) :=
    mul_lt_mul_of_pos_left hH_a_hi hA_pos
  have h2 : F.Q1 * (1 + B₂ / k) < F.Q1 * ((1 - u) * (1 - v) * (1 + F.η)) :=
    mul_lt_mul_of_pos_left h1m_ineq (by linarith [hQgeom.2.2.2])
  have h3 : F.Q1 * ((1 - u) * (1 - v) * (1 + F.η)) ≤
      (1 - u) * Real.exp (F.t + F.γ * Real.cos θ) * (‖F.Q.eval z‖ * (1 - v)) := by
    have hnonneg : 0 ≤ (1 - u) * (1 - v) := mul_nonneg (by linarith) (by linarith)
    calc F.Q1 * ((1 - u) * (1 - v) * (1 + F.η))
        = (1 - u) * (1 - v) * ((1 + F.η) * F.Q1) := by ring
      _ ≤ (1 - u) * (1 - v) * (‖F.Q.eval z‖ * Real.exp (F.t + F.γ * Real.cos θ)) :=
          mul_le_mul_of_nonneg_left hcond1_sqrt hnonneg
      _ = (1 - u) * Real.exp (F.t + F.γ * Real.cos θ) * (‖F.Q.eval z‖ * (1 - v)) := by ring
  have h4 : (1 - u) * Real.exp (F.t + F.γ * Real.cos θ) * (‖F.Q.eval z‖ * (1 - v)) <
      (1 - u) * Real.exp (F.t + F.γ * Real.cos θ) * ‖(F.H_tilde n).eval z‖ :=
    mul_lt_mul_of_pos_left hH_lo (mul_pos (by linarith) (Real.exp_pos _))
  have h5 : scale * (F.a n + F.delta n) ^ (n - 2 * F.M) *
      ((1 - u) * Real.exp (F.t + F.γ * Real.cos θ) * ‖(F.H_tilde n).eval z‖) ≤
      scale * ‖z + (F.delta n : ℂ)‖ ^ (n - 2 * F.M) * ‖(F.H_tilde n).eval z‖ := by
    have hH_nn : 0 ≤ ‖(F.H_tilde n).eval z‖ := norm_nonneg _
    calc scale * (F.a n + F.delta n) ^ (n - 2 * F.M) *
          ((1 - u) * Real.exp (F.t + F.γ * Real.cos θ) * ‖(F.H_tilde n).eval z‖)
        = scale * ((F.a n + F.delta n) ^ (n - 2 * F.M) *
            (Real.exp (F.t + F.γ * Real.cos θ) * (1 - u))) * ‖(F.H_tilde n).eval z‖ := by ring
      _ ≤ scale * ‖z + (F.delta n : ℂ)‖ ^ (n - 2 * F.M) * ‖(F.H_tilde n).eval z‖ := by
          apply mul_le_mul_of_nonneg_right _ hH_nn
          exact mul_le_mul_of_nonneg_left hpow_lo hscale_pos.le
  have hmid : F.Q1 * (1 + B₂ / k) <
      (1 - u) * Real.exp (F.t + F.γ * Real.cos θ) * ‖(F.H_tilde n).eval z‖ :=
    lt_of_lt_of_le h2 (h3.trans h4.le)
  exact lt_of_lt_of_le (lt_trans h1 (mul_lt_mul_of_pos_left hmid hA_pos)) h5

/-- **Lemma 2.5 (Master effective Rouche theorem for `c_n`)**:
If Condition (1) holds uniformly on `θ ∈ [0, π]` and `q_min_lo ≤ |Q(z)|` on `|z| = 1`,
then for every integer `n` satisfying the five explicit threshold inequalities, `p_n` lies
strictly inside `S_n(a_n)` with `d(p_n, a_n) = 1 - t/n` and certifies
`c_n ≤ t / (λ (1 - λ/n)) < c_target`. -/
theorem lemma_2_5_master_rouche
    {ε_min q_min_lo c_target : ℝ}
    (hε_pos : 0 < ε_min)
    (hε_le : ∀ f ∈ F.factors, ε_min ≤ f.r - 2 * f.u)
    (hqmin_pos : 0 < q_min_lo)
    (hqmin_le : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      q_min_lo ≤ ‖F.Q.eval (Complex.exp (Complex.I * (θ : ℂ)))‖)
    (hcond1 : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      ((1 + F.η) * F.Q1) ^ 2 ≤
        ‖F.Q.eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 *
          Real.exp (2 * (F.t + F.γ * Real.cos θ)))
    {n : ℕ}
    (hN1_a : 6 * F.γ ≤ (n : ℝ))
    (hN1_b : (2 * F.M : ℝ) + 2 * F.lam ≤ (n : ℝ))
    (hN1_c : 2 * F.M + 2 ≤ n)
    (hN2 : 2 * F.lam / ε_min ≤ (n : ℝ))
    (hN3 : 2 * F.M_Q' < q_min_lo * ((n - 2 * F.M + 1 : ℕ) : ℝ))
    (hN4 : (1 + F.η) * (F.C_exp + 2 * F.M_Q' / q_min_lo) + (F.lam + 2) * F.M_Q' / F.Q1 <
      F.η * ((n - 2 * F.M + 1 : ℕ) : ℝ))
    (hN5 : F.t / (F.lam * (1 - F.lam / (n : ℝ))) < c_target) :
    IsStrictSendovPoly n (F.a n) (F.p n) ∧
      critDist (F.p n) (F.a n) = 1 - F.t / (n : ℝ) ∧
      sendovGapConst n ≤ F.t / (F.lam * (1 - F.lam / (n : ℝ))) ∧
      F.t / (F.lam * (1 - F.lam / (n : ℝ))) < c_target := by
  have hM := F.M_pos
  have hn_ge2 : 2 ≤ n := by omega
  have h2M_lt : 2 * F.M < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2Mlam1 : (2 * F.M : ℝ) + F.lam + 1 ≤ (n : ℝ) := by
    have h1 : (2 * F.M : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hN1_c
    linarith [hN1_b]
  have h2Mlam : (2 * F.M : ℝ) + F.lam ≤ (n : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < ((n - 2 * F.M + 1 : ℕ) : ℝ) := by positivity
  have hQgeom := F.lemma_2_1_Q_geom
  have hibp := (F.lemma_2_2_ibp h2M_lt).2 hN1_a h2Mlam
  have hqmin_circle : ∀ z : ℂ, ‖z‖ = 1 → q_min_lo ≤ ‖F.Q.eval z‖ := by
    intro z hz
    obtain ⟨θ, hθ, hcase⟩ := unitCircle_param z hz
    rcases hcase with rfl | hconj
    · exact hqmin_le θ hθ
    · have hstar : ‖F.Q.eval z‖ = ‖F.Q.eval (star z)‖ := by rw [F.Q_eval_conj, norm_star]
      rw [hstar, hconj]
      exact hqmin_le θ hθ
  have hH_roots : ∀ z : ℂ, 1 ≤ ‖z‖ → (F.H_tilde n).eval z ≠ 0 := by
    apply rouche_unitDisc_of_degree_le F.Q_monic.ne_zero
    · rw [F.Q_natDegree]; exact F.H_tilde_natDegree_le
    · intro z hz h0
      have := (hQgeom.1 z h0).1
      linarith
    · intro z hz
      have h1 := (hibp.1 z (le_of_eq hz)).2
      have h2 : 2 * F.M_Q' / ((n - 2 * F.M + 1 : ℕ) : ℝ) < q_min_lo := (div_lt_iff₀ hk_pos).mpr hN3
      exact lt_of_lt_of_le (lt_trans h1 h2) (hqmin_circle z hz)
  have hq_roots : ∀ z : ℂ, 1 ≤ ‖z‖ → (F.q n).eval z ≠ 0 := by
    intro z hz
    unfold q
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X]
    have hcoeff_ne : (n : ℂ) / ((n - 2 * F.M : ℕ) : ℂ) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    have hlin_ne : z + (F.delta n : ℂ) ≠ 0 := by
      intro h0
      have hzeq : z = -(F.delta n : ℂ) := eq_neg_of_add_eq_zero_left h0
      have hδ_pos : 0 < F.delta n := div_pos F.hγ_pos hn_pos
      have hzn : ‖z‖ = F.delta n := by
        rw [hzeq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
      have hδ_le : F.delta n ≤ 1 / 6 := by
        unfold delta; rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
      linarith
    exact mul_ne_zero (mul_ne_zero hcoeff_ne (pow_ne_zero _ hlin_ne)) (hH_roots z hz)
  have hp_roots : ∀ z : ℂ, 1 ≤ ‖z‖ → (F.p n).eval z ≠ 0 := by
    have hqm := F.q_monic_and_natDegree h2M_lt
    have hpm := F.p_monic_and_natDegree h2M_lt
    apply rouche_unitDisc_of_degree_le hqm.1.ne_zero (by rw [hpm.2, hqm.2]) hq_roots
    intro z hz
    have hsub : (F.p n).eval z - (F.q n).eval z = -((F.q n).eval (F.a n : ℂ)) := by
      simp [p]
    rw [hsub, norm_neg]
    obtain ⟨θ, hθ, hcase⟩ := unitCircle_param z hz
    rcases hcase with rfl | hconj
    · exact F.norm_q_a_lt_norm_q_exp hqmin_pos hqmin_le hcond1 hN1_a hN1_b hN1_c hN4 hθ
    · have hnorm_eq : ‖(F.q n).eval z‖ = ‖(F.q n).eval (star z)‖ := by
        rw [F.q_eval_conj h2M_lt z, norm_star]
      rw [hnorm_eq, hconj]
      exact F.norm_q_a_lt_norm_q_exp hqmin_pos hqmin_le hcond1 hN1_a hN1_b hN1_c hN4 hθ
  have hpm := F.p_monic_and_natDegree h2M_lt
  have hstrict : IsStrictSendovPoly n (F.a n) (F.p n) := by
    refine ⟨hpm.1, hpm.2, F.p_eval_a n, fun z hz => ?_⟩
    by_contra hge
    push Not at hge
    exact hp_roots z hge hz
  have hcd := F.lemma_2_4_nearest_crit hε_pos hε_le hN1_c h2Mlam1 hN2
  have ha_mem : F.a n ∈ Set.Ioo (0 : ℝ) 1 := by
    unfold a
    constructor
    · rw [sub_pos, div_lt_one hn_pos]; linarith
    · linarith [div_pos F.lam_pos hn_pos]
  have hc_le := sendovGapConst_le_of_witness hn_ge2 ha_mem hstrict.isSendovPoly (le_of_eq hcd.symm)
  have hquot : (1 - (1 - F.t / (n : ℝ))) / (F.a n * (1 - F.a n)) =
      F.t / (F.lam * (1 - F.lam / (n : ℝ))) := by
    have ha_ne : F.a n ≠ 0 := ha_mem.1.ne'
    have h1ma : 1 - F.a n = F.lam / (n : ℝ) := by unfold a; ring
    have hnum : 1 - (1 - F.t / (n : ℝ)) = F.t / (n : ℝ) := by ring
    rw [hnum, h1ma]
    have ha_eq : F.a n = 1 - F.lam / (n : ℝ) := rfl
    rw [← ha_eq]
    field_simp [hn_pos.ne', F.lam_pos.ne', ha_ne]
  rw [hquot] at hc_le
  exact ⟨hstrict, hcd, hc_le, hN5⟩

private theorem hasAtMostThreeCritPts_of_single
    {f₀ : RoucheFactor} (hsingle : F.factors = [f₀])
    {n : ℕ} (hN1_c : 2 * F.M + 2 ≤ n) (hstrict : IsStrictSendovPoly n (F.a n) (F.p n)) :
    HasAtMostThreeCritPts (F.p n) := by
  have hM := F.M_pos
  have hn_ge2 : 2 ≤ n := by omega
  have hdeg2 : 2 ≤ (F.p n).natDegree := by rw [hstrict.2.1]; exact hn_ge2
  have hdp_ne : Polynomial.derivative (F.p n) ≠ 0 :=
    monic_derivative_ne_zero hstrict.1 hdeg2
  have hf₀_mem : f₀ ∈ F.factors := by rw [hsingle]; exact List.mem_cons_self
  have hdisc : f₀.u ^ 2 < f₀.r := by nlinarith [F.hu_pos f₀ hf₀_mem, F.hu_lt f₀ hf₀_mem, F.hr_gt f₀ hf₀_mem]
  let v₀ : ℝ := Real.sqrt (f₀.r - f₀.u ^ 2)
  let w_pos : ℂ := ⟨f₀.u, v₀⟩
  let w_neg : ℂ := ⟨f₀.u, -v₀⟩
  let w₀ : ℂ := -(F.delta n : ℂ)
  rw [hasAtMostThreeCritPts_iff_exists_finset hdp_ne]
  refine ⟨({w₀, w_pos, w_neg} : Finset ℂ), ?_, fun w hw => ?_⟩
  · have h1 : ({w₀, w_pos, w_neg} : Finset ℂ).card ≤ ({w_pos, w_neg} : Finset ℂ).card + 1 :=
      Finset.card_insert_le w₀ {w_pos, w_neg}
    have h2 : ({w_pos, w_neg} : Finset ℂ).card ≤ ({w_neg} : Finset ℂ).card + 1 :=
      Finset.card_insert_le w_pos {w_neg}
    have h3 : ({w_neg} : Finset ℂ).card = 1 := Finset.card_singleton w_neg
    omega
  · rw [F.p_derivative_eq (n := n) (by omega)] at hw
    have hQ_eq : F.Q = (X ^ 2 - C ((2 * f₀.u : ℝ) : ℂ) * X + C (f₀.r : ℂ)) ^ f₀.m := by
      unfold Q
      rw [hsingle, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [hQ_eq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, mul_eq_zero] at hw
    rcases hw with (hn0 | hlin) | hq
    · exact absurd (Nat.cast_eq_zero.mp hn0) (by omega)
    · have h0 : w + (F.delta n : ℂ) = 0 := eq_zero_of_pow_eq_zero hlin
      have hweq : w = w₀ := eq_neg_of_add_eq_zero_left h0
      rw [hweq]
      exact Finset.mem_insert_self w₀ _
    · have h0 : w ^ 2 - 2 * (f₀.u : ℂ) * w + (f₀.r : ℂ) = 0 := by
        have hrew : w ^ 2 - 2 * (f₀.u : ℂ) * w + (f₀.r : ℂ) =
            w ^ 2 - ((2 * f₀.u : ℝ) : ℂ) * w + (f₀.r : ℂ) := by push_cast; ring
        rw [hrew]
        exact eq_zero_of_pow_eq_zero hq
      have hp := quad_root_props (a := 0) hdisc h0
      have hvsq : v₀ ^ 2 = f₀.r - f₀.u ^ 2 := Real.sq_sqrt (by linarith)
      have him_sq : w.im ^ 2 = v₀ ^ 2 := by rw [hp.2.1, hvsq]
      rcases eq_or_eq_neg_of_sq_eq_sq w.im v₀ him_sq with hpos | hneg
      · have hweq : w = w_pos := Complex.ext hp.1 hpos
        rw [hweq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self w_pos _)
      · have hweq : w = w_neg := Complex.ext hp.1 hneg
        rw [hweq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w_neg))

/-- 3-critical-point specialization of Lemma 2.5 when `F.factors` has length 1. -/
theorem lemma_2_5_master_rouche_3crit
    {f₀ : RoucheFactor} (hsingle : F.factors = [f₀])
    {ε_min q_min_lo c_target : ℝ}
    (hε_pos : 0 < ε_min)
    (hε_le : ∀ f ∈ F.factors, ε_min ≤ f.r - 2 * f.u)
    (hqmin_pos : 0 < q_min_lo)
    (hqmin_le : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      q_min_lo ≤ ‖F.Q.eval (Complex.exp (Complex.I * (θ : ℂ)))‖)
    (hcond1 : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      ((1 + F.η) * F.Q1) ^ 2 ≤
        ‖F.Q.eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 *
          Real.exp (2 * (F.t + F.γ * Real.cos θ)))
    {n : ℕ}
    (hN1_a : 6 * F.γ ≤ (n : ℝ))
    (hN1_b : (2 * F.M : ℝ) + 2 * F.lam ≤ (n : ℝ))
    (hN1_c : 2 * F.M + 2 ≤ n)
    (hN2 : 2 * F.lam / ε_min ≤ (n : ℝ))
    (hN3 : 2 * F.M_Q' < q_min_lo * ((n - 2 * F.M + 1 : ℕ) : ℝ))
    (hN4 : (1 + F.η) * (F.C_exp + 2 * F.M_Q' / q_min_lo) + (F.lam + 2) * F.M_Q' / F.Q1 <
      F.η * ((n - 2 * F.M + 1 : ℕ) : ℝ))
    (hN5 : F.t / (F.lam * (1 - F.lam / (n : ℝ))) < c_target) :
    IsStrictSendovPoly n (F.a n) (F.p n) ∧
      HasAtMostThreeCritPts (F.p n) ∧
      critDist (F.p n) (F.a n) = 1 - F.t / (n : ℝ) ∧
      sendovGapConst3Crit n ≤ F.t / (F.lam * (1 - F.lam / (n : ℝ))) ∧
      F.t / (F.lam * (1 - F.lam / (n : ℝ))) < c_target := by
  obtain ⟨hstrict, hcd, _, hlt⟩ :=
    F.lemma_2_5_master_rouche hε_pos hε_le hqmin_pos hqmin_le hcond1 hN1_a hN1_b hN1_c hN2 hN3 hN4 hN5
  have hM := F.M_pos
  have hn_ge2 : 2 ≤ n := by omega
  have h3 : HasAtMostThreeCritPts (F.p n) := F.hasAtMostThreeCritPts_of_single hsingle hN1_c hstrict
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha_mem : F.a n ∈ Set.Ioo (0 : ℝ) 1 := by
    unfold a
    constructor
    · rw [sub_pos, div_lt_one hn_pos]; linarith [F.lam_pos, show (0 : ℝ) ≤ (2 * F.M : ℝ) by positivity]
    · linarith [div_pos F.lam_pos hn_pos]
  have hc_le := sendovGapConst3Crit_le_of_witness hn_ge2 ha_mem hstrict.isSendovPoly h3 (le_of_eq hcd.symm)
  have hquot : (1 - (1 - F.t / (n : ℝ))) / (F.a n * (1 - F.a n)) =
      F.t / (F.lam * (1 - F.lam / (n : ℝ))) := by
    have ha_ne : F.a n ≠ 0 := ha_mem.1.ne'
    have h1ma : 1 - F.a n = F.lam / (n : ℝ) := by unfold a; ring
    have hnum : 1 - (1 - F.t / (n : ℝ)) = F.t / (n : ℝ) := by ring
    rw [hnum, h1ma]
    have ha_eq : F.a n = 1 - F.lam / (n : ℝ) := rfl
    rw [← ha_eq]
    field_simp [hn_pos.ne', F.lam_pos.ne', ha_ne]
  rw [hquot] at hc_le
  exact ⟨hstrict, h3, hcd, hc_le, hlt⟩

/-! ## Section 9: Lemma 2.6 (First-Order Exact Interval Certificate) -/

/-- Exact minimum of the convex quadratic `fPrimal u r` on `[a, b]`. -/
noncomputable def quadMinPrimal (u r a b : ℝ) : ℝ :=
  let xstar := u * (1 + r) / (2 * r)
  let ends := min (fPrimal u r a) (fPrimal u r b)
  if a < xstar ∧ xstar < b then min ends (fPrimal u r xstar) else ends

theorem quadMinPrimal_le {u r a b x : ℝ} (hr : 0 < r) (hx : x ∈ Set.Icc a b) :
    quadMinPrimal u r a b ≤ fPrimal u r x := by
  set xstar := u * (1 + r) / (2 * r)
  have hcomp : ∀ s : ℝ, fPrimal u r s =
      4 * r * (s - xstar) ^ 2 + fPrimal u r xstar := by
    intro s
    unfold fPrimal
    simp only [xstar]
    field_simp [hr.ne']
    ring
  unfold quadMinPrimal
  dsimp only
  split_ifs with hmid
  · calc min (min (fPrimal u r a) (fPrimal u r b)) (fPrimal u r xstar)
        ≤ fPrimal u r xstar := min_le_right _ _
      _ ≤ 4 * r * (x - xstar) ^ 2 + fPrimal u r xstar := by nlinarith [sq_nonneg (x - xstar)]
      _ = fPrimal u r x := (hcomp x).symm
  · have hcase : xstar ≤ a ∨ b ≤ xstar := by
      by_contra hnot
      push Not at hnot
      exact hmid hnot
    rcases hcase with hle | hge
    · calc min (fPrimal u r a) (fPrimal u r b)
          ≤ fPrimal u r a := min_le_left _ _
        _ = 4 * r * (a - xstar) ^ 2 + fPrimal u r xstar := hcomp a
        _ ≤ 4 * r * (x - xstar) ^ 2 + fPrimal u r xstar := by
            have : (a - xstar) ^ 2 ≤ (x - xstar) ^ 2 := by nlinarith [hx.1]
            nlinarith
        _ = fPrimal u r x := (hcomp x).symm
    · calc min (fPrimal u r a) (fPrimal u r b)
          ≤ fPrimal u r b := min_le_right _ _
        _ = 4 * r * (b - xstar) ^ 2 + fPrimal u r xstar := hcomp b
        _ ≤ 4 * r * (x - xstar) ^ 2 + fPrimal u r xstar := by
            have : (b - xstar) ^ 2 ≤ (x - xstar) ^ 2 := by nlinarith [hx.2]
            nlinarith
        _ = fPrimal u r x := (hcomp x).symm

/-- **Lemma 2.6 (First-order exact interval certificate for Condition (1))**:
On `[a, b]` with midpoint `x₀ = (a + b)/2` and half-width `h = (b - a)/2 > 0`,
if `W_k := |f_k'(x₀) / f_k(x₀)| * h < 1/2` for every factor, then for every `x ∈ [a, b]`:
`(∏ f_k(x₀)^{m_k}) * exp(2(t + γ x₀) - E(x₀, h)) ≤ (∏ f_k(x)^{m_k}) * exp(2(t + γ x))`. -/
theorem lemma_2_6_primal_interval {a b : ℝ} (hab : a < b)
    (hW : ∀ f ∈ F.factors,
      |fPrimalDeriv f.u f.r ((a + b) / 2) / fPrimal f.u f.r ((a + b) / 2)| * ((b - a) / 2) < 1 / 2) :
    let x₀ := (a + b) / 2
    let h := (b - a) / 2
    let E := |2 * F.γ + (F.factors.map (fun f => (f.m : ℝ) *
        (fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀))).sum| * h +
      (F.factors.map (fun f =>
        let W := |fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀| * h
        (f.m : ℝ) * (W ^ 2 / (2 * (1 - W))))).sum
    ∀ x ∈ Set.Icc a b,
      (F.factors.map (fun f => fPrimal f.u f.r x₀ ^ f.m)).prod *
        Real.exp (2 * (F.t + F.γ * x₀) - E) ≤
      (F.factors.map (fun f => fPrimal f.u f.r x ^ f.m)).prod *
        Real.exp (2 * (F.t + F.γ * x)) := by
  intro x₀ h E x hx
  set δ := x - x₀
  have hh_pos : 0 < h := by simp only [h]; linarith
  have hδ_abs : |δ| ≤ h := by
    rw [abs_le]
    simp only [δ, x₀, h]
    constructor <;> linarith [hx.1, hx.2]
  have hf_pos : ∀ f ∈ F.factors, ∀ s : ℝ, 0 < fPrimal f.u f.r s := fun f hf s =>
    fPrimal_pos_of_params (F.hu_pos f hf) (F.hu_lt f hf) (F.hr_gt f hf) (F.hr_lt f hf) s
  have hlog_fac : ∀ f ∈ F.factors,
      (f.m : ℝ) * Real.log (fPrimal f.u f.r x₀) +
        (f.m : ℝ) * (fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀) * δ -
        (f.m : ℝ) * ((|fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀| * h) ^ 2 /
          (2 * (1 - |fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀| * h))) ≤
      (f.m : ℝ) * Real.log (fPrimal f.u f.r x) := by
    intro f hf
    have hfx₀_pos : 0 < fPrimal f.u f.r x₀ := hf_pos f hf x₀
    have hr_pos : 0 < f.r := by linarith [F.hu_pos f hf, F.hr_gt f hf]
    set w := (fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀) * δ
    set W := |fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀| * h
    have hW_lt : W < 1 / 2 := hW f hf
    have hw_le_W : |w| ≤ W := by
      simp only [w, W, abs_mul]
      exact mul_le_mul_of_nonneg_left hδ_abs (abs_nonneg _)
    have hw_lt : |w| < 1 / 2 := lt_of_le_of_lt hw_le_W hW_lt
    have hquad : fPrimal f.u f.r x =
        fPrimal f.u f.r x₀ + fPrimalDeriv f.u f.r x₀ * δ + 4 * f.r * δ ^ 2 := by
      simp only [fPrimal, fPrimalDeriv, δ]; ring
    have hge_lin : fPrimal f.u f.r x₀ * (1 + w) ≤ fPrimal f.u f.r x := by
      rw [hquad]
      have h1 : fPrimal f.u f.r x₀ * (1 + w) = fPrimal f.u f.r x₀ + fPrimalDeriv f.u f.r x₀ * δ := by
        simp only [w]; field_simp [hfx₀_pos.ne']
      rw [h1]
      nlinarith [sq_nonneg δ]
    have h1pw_pos : 0 < 1 + w := by linarith [(abs_lt.mp hw_lt).1]
    have hlog1 : Real.log (fPrimal f.u f.r x₀) + Real.log (1 + w) ≤ Real.log (fPrimal f.u f.r x) := by
      rw [← Real.log_mul hfx₀_pos.ne' h1pw_pos.ne']
      exact Real.log_le_log (mul_pos hfx₀_pos h1pw_pos) hge_lin
    have hlog2 : w - w ^ 2 / (2 * (1 - |w|)) ≤ Real.log (1 + w) := log_one_add_ge_sub_quad_rem hw_lt
    have hrem_le : w ^ 2 / (2 * (1 - |w|)) ≤ W ^ 2 / (2 * (1 - W)) := by
      have h1 : w ^ 2 ≤ W ^ 2 := by
        rw [← sq_abs w]
        exact pow_le_pow_left₀ (abs_nonneg w) hw_le_W 2
      have h2 : 0 < 2 * (1 - W) := by linarith
      have h3 : 2 * (1 - W) ≤ 2 * (1 - |w|) := by linarith
      exact div_le_div₀ (sq_nonneg W) h1 h2 h3
    have hlog3 : Real.log (fPrimal f.u f.r x₀) + w - W ^ 2 / (2 * (1 - W)) ≤
        Real.log (fPrimal f.u f.r x) := by linarith
    have hm_nn : (0 : ℝ) ≤ (f.m : ℝ) := Nat.cast_nonneg f.m
    have hmul := mul_le_mul_of_nonneg_left hlog3 hm_nn
    linarith
  have hlog_prod : ∀ (l : List RoucheFactor) (s : ℝ), (∀ f ∈ l, 0 < fPrimal f.u f.r s) →
      Real.log (l.map (fun f => fPrimal f.u f.r s ^ f.m)).prod =
        (l.map (fun f => (f.m : ℝ) * Real.log (fPrimal f.u f.r s))).sum := by
    intro l s hl
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha_pos : 0 < fPrimal a.u a.r s ^ a.m := pow_pos (hl a (by simp)) a.m
      have ht_pos : 0 < (t.map (fun f => fPrimal f.u f.r s ^ f.m)).prod := by
        apply list_prod_pos
        intro y hy
        rw [List.mem_map] at hy
        obtain ⟨f, hf, rfl⟩ := hy
        exact pow_pos (hl f (by simp [hf])) f.m
      rw [List.map_cons, List.prod_cons, Real.log_mul ha_pos.ne' ht_pos.ne', Real.log_pow,
        ih (fun f hf => hl f (by simp [hf])), List.map_cons, List.sum_cons]
  have hsum_le : ∀ (l : List RoucheFactor) (g₁ g₂ : RoucheFactor → ℝ),
      (∀ f ∈ l, g₁ f ≤ g₂ f) → (l.map g₁).sum ≤ (l.map g₂).sum := by
    intro l g₁ g₂ hle
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hle a (by simp)) (ih (fun f hf => hle f (by simp [hf])))
  have hsum_add_sub : ∀ (l : List RoucheFactor) (g₁ g₂ g₃ : RoucheFactor → ℝ),
      (l.map (fun f => g₁ f + g₂ f - g₃ f)).sum = (l.map g₁).sum + (l.map g₂).sum - (l.map g₃).sum := by
    intro l g₁ g₂ g₃
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hsum_mul_const : ∀ (l : List RoucheFactor) (g : RoucheFactor → ℝ) (c : ℝ),
      (l.map (fun f => g f * c)).sum = (l.map g).sum * c := by
    intro l g c
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hsum_ineq := hsum_le F.factors _ _ hlog_fac
  rw [hsum_add_sub, hsum_mul_const] at hsum_ineq
  have hprod_x₀_pos : 0 < (F.factors.map (fun f => fPrimal f.u f.r x₀ ^ f.m)).prod :=
    list_prod_pos _ (by intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨f, hf, rfl⟩; exact pow_pos (hf_pos f hf x₀) _)
  have hprod_x_pos : 0 < (F.factors.map (fun f => fPrimal f.u f.r x ^ f.m)).prod :=
    list_prod_pos _ (by intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨f, hf, rfl⟩; exact pow_pos (hf_pos f hf x) _)
  have hlin_bound : -( |2 * F.γ + (F.factors.map (fun f => (f.m : ℝ) *
        (fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀))).sum| * h ) ≤
      (2 * F.γ + (F.factors.map (fun f => (f.m : ℝ) *
        (fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀))).sum) * δ := by
    set S := 2 * F.γ + (F.factors.map (fun f => (f.m : ℝ) *
        (fPrimalDeriv f.u f.r x₀ / fPrimal f.u f.r x₀))).sum
    have h1 : |S * δ| ≤ |S| * h := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hδ_abs (abs_nonneg S)
    exact (abs_le.mp h1).1
  have hlog_final :
      Real.log ((F.factors.map (fun f => fPrimal f.u f.r x₀ ^ f.m)).prod *
        Real.exp (2 * (F.t + F.γ * x₀) - E)) ≤
      Real.log ((F.factors.map (fun f => fPrimal f.u f.r x ^ f.m)).prod *
        Real.exp (2 * (F.t + F.γ * x))) := by
    rw [Real.log_mul hprod_x₀_pos.ne' (Real.exp_pos _).ne',
      Real.log_mul hprod_x_pos.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp,
      hlog_prod F.factors x₀ (fun f hf => hf_pos f hf x₀),
      hlog_prod F.factors x (fun f hf => hf_pos f hf x)]
    have hx_eq : 2 * (F.t + F.γ * x) = 2 * (F.t + F.γ * x₀) + 2 * F.γ * δ := by
      simp only [δ]; ring
    rw [hx_eq]
    simp only [E]
    linarith
  exact (Real.log_le_log_iff (mul_pos hprod_x₀_pos (Real.exp_pos _))
    (mul_pos hprod_x_pos (Real.exp_pos _))).mp hlog_final

end RoucheFamily

/-! ## Section 10: General `limsup` and Asymptotic Helpers -/

private theorem ereal_le_coe_of_forall_pos {x : EReal} {b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ((b + ε : ℝ) : EReal)) :
    x ≤ (b : EReal) := by
  induction x with
  | bot => exact bot_le
  | top =>
    have h1 := h 1 zero_lt_one
    exact absurd h1 (not_le.mpr (EReal.coe_lt_top (b + 1)))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra hgt
    push Not at hgt
    have hε : 0 < (r - b) / 2 := by linarith
    have hle := EReal.coe_le_coe_iff.mp (h ((r - b) / 2) hε)
    linarith

/-- If `f n ≤ t / (λ * (1 - λ / n))` for all sufficiently large `n` (with `λ > 0`, `t > 0`),
then `Filter.limsup (fun n => (f n : EReal)) Filter.atTop ≤ ((t / λ : ℝ) : EReal)`
and `⨅ (n : {n : ℕ // 2 ≤ n}), (f n.1 : EReal) ≤ Filter.limsup (fun n => (f n : EReal)) Filter.atTop`. -/
theorem limsup_ereal_le_of_eventually_div_bound {f : ℕ → ℝ} {t lam : ℝ} {N₀ : ℕ}
    (ht : 0 < t) (hlam : 0 < lam)
    (hbound : ∀ n : ℕ, N₀ ≤ n → f n ≤ t / (lam * (1 - lam / (n : ℝ)))) :
    (⨅ (n : {n : ℕ // 2 ≤ n}), (f n.1 : EReal)) ≤
        Filter.limsup (fun n => (f n : EReal)) Filter.atTop ∧
      Filter.limsup (fun n => (f n : EReal)) Filter.atTop ≤ ((t / lam : ℝ) : EReal) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, f n < t / lam + ε) := by
  have heps : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, f n < t / lam + ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (lam * (1 + (t / lam) / ε))
    rw [Filter.eventually_atTop]
    refine ⟨max N₀ (max M 1), fun n hn => ?_⟩
    have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hnM : M ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn_gt : lam * (1 + (t / lam) / ε) < (n : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hnM)
    have hlam_lt : lam < (n : ℝ) := by
      have hpos : 0 < (t / lam) / ε := div_pos (div_pos ht hlam) hε
      nlinarith
    have h1ml_pos : 0 < 1 - lam / (n : ℝ) := by rw [sub_pos, div_lt_one hn_pos]; exact hlam_lt
    have hlt : t / (lam * (1 - lam / (n : ℝ))) < t / lam + ε := by
      rw [div_lt_iff₀ (mul_pos hlam h1ml_pos)]
      have hdiff : (t / lam + ε) * (lam * (1 - lam / (n : ℝ))) - t =
          ε * lam - (t + ε * lam) * (lam / (n : ℝ)) := by
        field_simp [hlam.ne']; ring
      have hpos_diff : 0 < ε * lam - (t + ε * lam) * (lam / (n : ℝ)) := by
        have h1 : (t + ε * lam) * lam < ε * lam * (n : ℝ) := by
          have h2 := mul_lt_mul_of_pos_left hn_gt (mul_pos hε hlam)
          have hlhs : ε * lam * (lam * (1 + t / lam / ε)) = (t + ε * lam) * lam := by
            field_simp [hlam.ne', hε.ne']; ring
          linarith
        have h2 : (t + ε * lam) * (lam / (n : ℝ)) < ε * lam := by
          rw [← mul_div_assoc, div_lt_iff₀ hn_pos]; exact h1
        linarith
      linarith
    exact lt_of_le_of_lt (hbound n hnN) hlt
  have hlimsup_le : Filter.limsup (fun n => (f n : EReal)) Filter.atTop ≤ ((t / lam : ℝ) : EReal) := by
    apply ereal_le_coe_of_forall_pos
    intro ε hε
    have hev := heps ε hε
    have hev_E : ∀ᶠ n in Filter.atTop, (f n : EReal) ≤ (((t / lam + ε : ℝ) : EReal)) :=
      hev.mono fun n hn => EReal.coe_le_coe_iff.mpr hn.le
    exact Filter.limsup_le_of_le (by isBoundedDefault) hev_E
  have hinf_le : (⨅ (n : {n : ℕ // 2 ≤ n}), (f n.1 : EReal)) ≤
      Filter.limsup (fun n => (f n : EReal)) Filter.atTop := by
    rw [Filter.limsup_eq]
    apply le_sInf
    intro b hb
    rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at hb
    obtain ⟨K, hK⟩ := hb
    set m : {n : ℕ // 2 ≤ n} := ⟨max K 2, le_max_right K 2⟩
    calc (⨅ (n : {n : ℕ // 2 ≤ n}), (f n.1 : EReal))
        ≤ (f m.1 : EReal) := iInf_le (fun n : {n : ℕ // 2 ≤ n} => (f n.1 : EReal)) m
      _ ≤ b := hK m.1 (le_max_left K 2)
  exact ⟨hinf_le, hlimsup_le, heps⟩

end SendovGap
