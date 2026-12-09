import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Trigonometric, Support, and Concavity Core for Even-Party MABK Inequalities

This module formalizes the analytic core of the exact parity-score boundary and
randomness trade-off for even-party Mermin-Ardehali-Belinskii-Klyshko (MABK)
Bell inequalities for all even `N ≥ 2`:

1. Exact MABK parameters `S`, `β`, `K`, `η`, `δ`, `H`, `D`, `v`, `u`, `q`, `F`.
2. The multiaffine torus polynomial `P(w)` and its diagonal parametrization
   across all four residues `N mod 8`.
3. Strict two-angle reduction: every maximizer of `|P(w) - z|` on the unit
   torus `T^N` is strictly diagonal.
4. Exact directional support function `h(ψ) = H((ψ - π/4) / K)` of the planar
   diagonal curve `Γ_N` with strict uniqueness for `ψ ∈ (0, π)`.
5. Strict monotonicity of the shift ratio `q(ψ) = D(u(ψ)) / sin ψ` on `(0, π)`,
   exact shifted torus norms, and strict concavity of the boundary `F(γ)`.
6. Exact correspondence with the Wooltorton-Brown-Colbeck strategy family
   `s_N(φ)` and threshold `m_N^* = s_N(0) = F(0)`.
-/

open scoped BigOperators Real ComplexConjugate

namespace WooltortonMabk

-- ============================================================================
-- Section 1: Basic MABK Parameters and Modulo-8 Identities
-- ============================================================================

/-- Hamming weight of a bitstring `x : Fin N → Bool`. -/
def hammingWeight {N : ℕ} (x : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun k => x k = true).card

/-- Output parity sign `(-1)^{|a|}` of a bitstring `a : Fin N → Bool`. -/
def paritySign {N : ℕ} (a : Fin N → Bool) : ℝ :=
  (-1 : ℝ) ^ (hammingWeight a)

lemma paritySign_eq_prod {N : ℕ} (a : Fin N → Bool) :
    paritySign a = ∏ k : Fin N, if a k then (-1 : ℝ) else 1 := by
  unfold paritySign hammingWeight
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

lemma paritySign_sq {N : ℕ} (a : Fin N → Bool) : (paritySign a) ^ 2 = 1 := by
  unfold paritySign
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma abs_paritySign {N : ℕ} (a : Fin N → Bool) : |paritySign a| = 1 := by
  unfold paritySign
  rw [abs_pow, abs_neg, abs_one, one_pow]

/-- Quantum maximum `S = 2^{(N-1)/2}` of the normalized `N`-party MABK operator. -/
noncomputable def mabkS (N : ℕ) : ℝ :=
  (2 : ℝ) ^ (((N : ℝ) - 1) / 2)

/-- Phase offset `β = (N - 1) π / 4`. -/
noncomputable def mabkBeta (N : ℕ) : ℝ :=
  ((N : ℝ) - 1) * Real.pi / 4

/-- Degree parameter `K = N + 1`. -/
def mabkK (N : ℕ) : ℕ := N + 1

/-- Sign `η = (-1)^{N/2 + 1} ∈ {-1, 1}`. -/
def mabkEta (N : ℕ) : ℝ := (-1 : ℝ) ^ (N / 2 + 1)

/-- Sign `δ = √2 cos β ∈ {-1, 1}` for even `N`. -/
noncomputable def mabkDelta (N : ℕ) : ℝ := Real.sqrt 2 * Real.cos (mabkBeta N)

/-- Envelope function `H(u) = cos^K u + η sin^K u`. -/
noncomputable def mabkH (N : ℕ) (u : ℝ) : ℝ :=
  (Real.cos u) ^ (N + 1) + mabkEta N * (Real.sin u) ^ (N + 1)

/-- Dual auxiliary function `D(u) = sin u cos^N u - η cos u sin^N u`. -/
noncomputable def mabkD (N : ℕ) (u : ℝ) : ℝ :=
  Real.sin u * (Real.cos u) ^ N - mabkEta N * Real.cos u * (Real.sin u) ^ N

/-- Phase map `v(u) = π / 4 + K u`. -/
noncomputable def mabkV (N : ℕ) (u : ℝ) : ℝ :=
  Real.pi / 4 + ((N + 1 : ℕ) : ℝ) * u

/-- Inverse phase map `u(ψ) = (ψ - π / 4) / K`. -/
noncomputable def mabkU (N : ℕ) (ψ : ℝ) : ℝ :=
  (ψ - Real.pi / 4) / ((N + 1 : ℕ) : ℝ)

/-- Shift ratio `q(ψ) = D(u(ψ)) / sin ψ`. -/
noncomputable def mabkQ (N : ℕ) (ψ : ℝ) : ℝ :=
  mabkD N (mabkU N ψ) / Real.sin ψ

/-- Exact upper parity-score boundary function `F(γ)`. -/
noncomputable def mabkF (N : ℕ) (γ : ℝ) : ℝ :=
  mabkS N * mabkH N (mabkU N (Real.arccos (mabkDelta N * γ)))

lemma mabkS_pos (N : ℕ) : 0 < mabkS N := by
  unfold mabkS
  exact Real.rpow_pos_of_pos (by norm_num) _

lemma mabkS_ne_zero (N : ℕ) : mabkS N ≠ 0 := (mabkS_pos N).ne'

lemma mabkS_sq (N : ℕ) (hN : 1 ≤ N) : (mabkS N) ^ 2 = (2 : ℝ) ^ (N - 1) := by
  unfold mabkS
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : (((N : ℝ) - 1) / 2) * (2 : ℕ) = ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hN, Nat.cast_one]
    push_cast
    ring
  rw [h1, Real.rpow_natCast]

lemma two_mul_mabkS_sq (N : ℕ) (hN : 1 ≤ N) : 2 * (mabkS N) ^ 2 = (2 : ℝ) ^ N := by
  rw [mabkS_sq N hN]
  cases N with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel, pow_succ']

lemma mabkS_eq_pow_mul_sqrt_two (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    mabkS N = (2 : ℝ) ^ (N / 2 - 1) * Real.sqrt 2 := by
  rcases hNeven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hhalf : (m + m) / 2 - 1 = m - 1 := by omega
  rw [hhalf]
  unfold mabkS
  rw [Real.sqrt_eq_rpow]
  rw [← Real.rpow_natCast (2 : ℝ) (m - 1), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  rw [Nat.cast_sub hm, Nat.cast_add, Nat.cast_one]
  ring

lemma mabkEta_sq (N : ℕ) : (mabkEta N) ^ 2 = 1 := by
  unfold mabkEta
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma abs_mabkEta (N : ℕ) : |mabkEta N| = 1 := by
  unfold mabkEta
  rw [abs_pow, abs_neg, abs_one, one_pow]

lemma mabkEta_eq_one_or_neg_one (N : ℕ) : mabkEta N = 1 ∨ mabkEta N = -1 :=
  sq_eq_one_iff.mp (mabkEta_sq N)

lemma neg_I_pow_even (N : ℕ) (hNeven : Even N) :
    (-Complex.I) ^ N = -(mabkEta N : ℂ) := by
  rcases hNeven with ⟨m, rfl⟩
  have h1 : (m + m) / 2 = m := by omega
  unfold mabkEta
  rw [h1, show m + m = 2 * m by omega, pow_mul]
  have hI : (-Complex.I) ^ 2 = (-1 : ℂ) := by
    rw [neg_sq, Complex.I_sq]
  rw [hI, pow_succ]
  push_cast
  ring

lemma mabkBeta_mod8_cases (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    (N % 8 = 2 ∧ ∃ q : ℕ, mabkBeta N = 2 * (q : ℝ) * Real.pi + Real.pi / 4 ∧
        mabkEta N = 1 ∧ mabkDelta N = 1) ∨
    (N % 8 = 4 ∧ ∃ q : ℕ, mabkBeta N = 2 * (q : ℝ) * Real.pi + 3 * Real.pi / 4 ∧
        mabkEta N = -1 ∧ mabkDelta N = -1) ∨
    (N % 8 = 6 ∧ ∃ q : ℕ, mabkBeta N = 2 * (q : ℝ) * Real.pi + 5 * Real.pi / 4 ∧
        mabkEta N = 1 ∧ mabkDelta N = -1) ∨
    (N % 8 = 0 ∧ ∃ q : ℕ, mabkBeta N = 2 * (q : ℝ) * Real.pi - Real.pi / 4 ∧
        mabkEta N = -1 ∧ mabkDelta N = 1) := by
  rcases hNeven with ⟨m, rfl⟩
  have hmod : (m + m) % 8 = 0 ∨ (m + m) % 8 = 2 ∨ (m + m) % 8 = 4 ∨ (m + m) % 8 = 6 := by omega
  rcases hmod with h0 | h2 | h4 | h6
  · right; right; right
    refine ⟨h0, (m + m) / 8, ?_, ?_, ?_⟩
    · have hEq : m + m = 8 * ((m + m) / 8) := by omega
      unfold mabkBeta
      have hcast : ((m + m : ℕ) : ℝ) = 8 * (((m + m) / 8 : ℕ) : ℝ) := by exact_mod_cast hEq
      rw [hcast]; ring
    · have hdiv : (m + m) / 2 + 1 = 2 * (2 * ((m + m) / 8)) + 1 := by omega
      unfold mabkEta
      rw [hdiv, pow_succ, pow_mul]; norm_num
    · have hEq : m + m = 8 * ((m + m) / 8) := by omega
      unfold mabkDelta mabkBeta
      have hcast : ((m + m : ℕ) : ℝ) = 8 * (((m + m) / 8 : ℕ) : ℝ) := by exact_mod_cast hEq
      rw [hcast]
      have harg : (8 * (((m + m) / 8 : ℕ) : ℝ) - 1) * Real.pi / 4 =
          -(Real.pi / 4) + (((m + m) / 8 : ℕ) : ℝ) * (2 * Real.pi) := by ring
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_neg, Real.cos_pi_div_four]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
  · left
    refine ⟨h2, (m + m) / 8, ?_, ?_, ?_⟩
    · have hEq : m + m = 8 * ((m + m) / 8) + 2 := by omega
      unfold mabkBeta
      have hcast : ((m + m : ℕ) : ℝ) = 8 * (((m + m) / 8 : ℕ) : ℝ) + 2 := by exact_mod_cast hEq
      rw [hcast]; ring
    · have hdiv : (m + m) / 2 + 1 = 2 * (2 * ((m + m) / 8) + 1) := by omega
      unfold mabkEta
      rw [hdiv, pow_mul]; norm_num
    · have hEq : m + m = 8 * ((m + m) / 8) + 2 := by omega
      unfold mabkDelta mabkBeta
      have hcast : ((m + m : ℕ) : ℝ) = 8 * (((m + m) / 8 : ℕ) : ℝ) + 2 := by exact_mod_cast hEq
      rw [hcast]
      have harg : (8 * (((m + m) / 8 : ℕ) : ℝ) + 2 - 1) * Real.pi / 4 =
          Real.pi / 4 + (((m + m) / 8 : ℕ) : ℝ) * (2 * Real.pi) := by ring
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_four]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
  · right; left
    refine ⟨h4, (m + m) / 8, ?_, ?_, ?_⟩
    · have hEq : m + m = 8 * ((m + m) / 8) + 4 := by omega
      unfold mabkBeta
      have hcast : ((m + m : ℕ) : ℝ) = 8 * (((m + m) / 8 : ℕ) : ℝ) + 4 := by exact_mod_cast hEq
      rw [hcast]; ring
    · have hdiv : (m + m) / 2 + 1 = 2 * (2 * ((m + m) / 8) + 1) + 1 := by omega
      unfold mabkEta
      rw [hdiv, pow_succ, pow_mul]; norm_num
    · have hEq : m + m = 8 * ((m + m) / 8) + 4 := by omega
      unfold mabkDelta mabkBeta
      have hcast : ((m + m : ℕ) : ℝ) = 8 * (((m + m) / 8 : ℕ) : ℝ) + 4 := by exact_mod_cast hEq
      rw [hcast]
      have harg : (8 * (((m + m) / 8 : ℕ) : ℝ) + 4 - 1) * Real.pi / 4 =
          (Real.pi - Real.pi / 4) + (((m + m) / 8 : ℕ) : ℝ) * (2 * Real.pi) := by ring
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub, Real.cos_pi_div_four]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
  · right; right; left
    refine ⟨h6, (m + m) / 8, ?_, ?_, ?_⟩
    · have hEq : m + m = 8 * ((m + m) / 8) + 6 := by omega
      unfold mabkBeta
      have hcast : ((m + m : ℕ) : ℝ) = 8 * (((m + m) / 8 : ℕ) : ℝ) + 6 := by exact_mod_cast hEq
      rw [hcast]; ring
    · have hdiv : (m + m) / 2 + 1 = 2 * (2 * ((m + m) / 8) + 2) := by omega
      unfold mabkEta
      rw [hdiv, pow_mul]; norm_num
    · have hEq : m + m = 8 * ((m + m) / 8) + 6 := by omega
      unfold mabkDelta mabkBeta
      have hcast : ((m + m : ℕ) : ℝ) = 8 * (((m + m) / 8 : ℕ) : ℝ) + 6 := by exact_mod_cast hEq
      rw [hcast]
      have harg : (8 * (((m + m) / 8 : ℕ) : ℝ) + 6 - 1) * Real.pi / 4 =
          (Real.pi / 4 + Real.pi) + (((m + m) / 8 : ℕ) : ℝ) * (2 * Real.pi) := by ring
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, Real.cos_pi_div_four]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith

lemma mabkDelta_sq (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) : (mabkDelta N) ^ 2 = 1 := by
  rcases mabkBeta_mod8_cases N hNeven hN with
    ⟨_, _, _, _, hδ⟩ | ⟨_, _, _, _, hδ⟩ | ⟨_, _, _, _, hδ⟩ | ⟨_, _, _, _, hδ⟩ <;>
    simp [hδ]

lemma mabkDelta_eq_one_or_neg_one (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    mabkDelta N = 1 ∨ mabkDelta N = -1 :=
  sq_eq_one_iff.mp (mabkDelta_sq N hNeven hN)

lemma abs_mabkDelta (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) : |mabkDelta N| = 1 := by
  rcases mabkDelta_eq_one_or_neg_one N hNeven hN with h | h <;> simp [h]

lemma cexp_two_I_mul_beta (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    Complex.exp (2 * Complex.I * (mabkBeta N : ℂ)) = Complex.I * (mabkEta N : ℂ) := by
  have hperiod (q : ℕ) (θ : ℝ) :
      Complex.exp (2 * Complex.I * ((2 * (q : ℝ) * Real.pi + θ : ℝ) : ℂ)) =
        Complex.exp (2 * Complex.I * (θ : ℂ)) := by
    have hEq : 2 * Complex.I * ((2 * (q : ℝ) * Real.pi + θ : ℝ) : ℂ) =
        2 * Complex.I * (θ : ℂ) + ((2 * q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hEq, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rcases mabkBeta_mod8_cases N hNeven hN with
    ⟨_, q, hβ, hη, _⟩ | ⟨_, q, hβ, hη, _⟩ | ⟨_, q, hβ, hη, _⟩ | ⟨_, q, hβ, hη, _⟩
  · rw [hβ, hη, hperiod]
    have h1 : 2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = Real.pi / 2 * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_pi_div_two_mul_I]; simp
  · rw [hβ, hη, hperiod]
    have h1 : 2 * Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ) =
        Real.pi * Complex.I + Real.pi / 2 * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    push_cast; ring
  · rw [hβ, hη, hperiod]
    have h1 : 2 * Complex.I * ((5 * Real.pi / 4 : ℝ) : ℂ) =
        2 * Real.pi * Complex.I + Real.pi / 2 * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    push_cast; ring
  · rw [hβ, hη]
    have h1 : 2 * Complex.I * ((2 * (q : ℝ) * Real.pi - Real.pi / 4 : ℝ) : ℂ) =
        -(Real.pi / 2 * Complex.I) + ((2 * q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    push_cast; ring

lemma neg_eta_mul_cexp_neg_I_beta (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    -(mabkEta N : ℂ) * Complex.exp (-(Complex.I * (mabkBeta N : ℂ))) =
      Complex.I * Complex.exp (Complex.I * (mabkBeta N : ℂ)) := by
  have h := cexp_two_I_mul_beta N hNeven hN
  have h2 : Complex.exp (2 * Complex.I * (mabkBeta N : ℂ)) *
      Complex.exp (-(Complex.I * (mabkBeta N : ℂ))) =
      Complex.exp (Complex.I * (mabkBeta N : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h3 : (Complex.I * (mabkEta N : ℂ)) *
      Complex.exp (-(Complex.I * (mabkBeta N : ℂ))) =
      Complex.exp (Complex.I * (mabkBeta N : ℂ)) := by
    rw [← h]; exact h2
  have h4 := congrArg (Complex.I * ·) h3
  simp only [← mul_assoc, Complex.I_mul_I] at h4
  simpa [neg_mul] using h4

-- ============================================================================
-- Section 2: Multiaffine Polynomial `mabkP` and Diagonal Parametrization
-- ============================================================================

/-- Symmetric multiaffine MABK polynomial `P(w)` on `ℂ^N`. -/
noncomputable def mabkP (N : ℕ) (w : Fin N → ℂ) : ℂ :=
  (Complex.exp (Complex.I * (mabkBeta N : ℂ)) * (∏ k : Fin N, (1 - Complex.I * w k)) +
   Complex.exp (-(Complex.I * (mabkBeta N : ℂ))) * (∏ k : Fin N, (1 + Complex.I * w k))) /
    (2 * (mabkS N : ℂ))

lemma prod_one_add_eq_sum_bool {N : ℕ} (c : ℂ) (w : Fin N → ℂ) :
    ∏ k : Fin N, (1 + c * w k) =
      ∑ x : Fin N → Bool, c ^ (hammingWeight x) * ∏ k : Fin N, if x k then w k else 1 := by
  have hstep : ∏ k : Fin N, (1 + c * w k) =
      ∑ s : Finset (Fin N), ∏ k ∈ s, (c * w k) := by
    have h := Finset.prod_add (fun k : Fin N => c * w k) (fun _ : Fin N => (1 : ℂ)) Finset.univ
    simpa [add_comm] using h
  rw [hstep]
  let e : (Fin N → Bool) ≃ Finset (Fin N) :=
    { toFun := fun x => Finset.univ.filter fun k => x k = true
      invFun := fun s k => decide (k ∈ s)
      left_inv := fun x => by ext k; simp
      right_inv := fun s => by ext k; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [e, Equiv.coe_fn_mk, Finset.prod_mul_distrib, Finset.prod_const]
  unfold hammingWeight
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]

lemma mabkP_eq_sum (N : ℕ) (w : Fin N → ℂ) :
    mabkP N w = (mabkS N : ℂ)⁻¹ *
      ∑ x : Fin N → Bool,
        (Real.cos (mabkBeta N - Real.pi * (hammingWeight x : ℝ) / 2) : ℂ) *
          ∏ k : Fin N, if x k then w k else 1 := by
  unfold mabkP
  have hminus : ∏ k : Fin N, (1 - Complex.I * w k) =
      ∑ x : Fin N → Bool, (-Complex.I) ^ (hammingWeight x) *
        ∏ k : Fin N, if x k then w k else 1 := by
    simpa [sub_eq_add_neg, neg_mul] using prod_one_add_eq_sum_bool (-Complex.I) w
  have hplus : ∏ k : Fin N, (1 + Complex.I * w k) =
      ∑ x : Fin N → Bool, (Complex.I) ^ (hammingWeight x) *
        ∏ k : Fin N, if x k then w k else 1 :=
    prod_one_add_eq_sum_bool Complex.I w
  rw [hminus, hplus, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm _ (mabkS N : ℂ)⁻¹, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hnegI : (-Complex.I) ^ (hammingWeight x) =
      Complex.exp (-(Complex.I * ((Real.pi * (hammingWeight x : ℝ) / 2 : ℝ) : ℂ))) := by
    have hbase : (-Complex.I) = Complex.exp (-(Real.pi / 2 * Complex.I)) := by
      rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    rw [hbase, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hposI : (Complex.I) ^ (hammingWeight x) =
      Complex.exp (Complex.I * ((Real.pi * (hammingWeight x : ℝ) / 2 : ℝ) : ℂ)) := by
    have hbase : (Complex.I) = Complex.exp (Real.pi / 2 * Complex.I) := by
      rw [Complex.exp_pi_div_two_mul_I]
    conv_lhs => rw [hbase, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hcos : (Real.cos (mabkBeta N - Real.pi * (hammingWeight x : ℝ) / 2) : ℂ) =
      (Complex.exp (Complex.I * ((mabkBeta N - Real.pi * (hammingWeight x : ℝ) / 2 : ℝ) : ℂ)) +
       Complex.exp (-(Complex.I * ((mabkBeta N - Real.pi * (hammingWeight x : ℝ) / 2 : ℝ) : ℂ)))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 1; congr 1
    · congr 1; ring
    · congr 1; ring
  rw [hnegI, hposI, hcos]
  have he1 : Complex.exp (Complex.I * (mabkBeta N : ℂ)) *
      Complex.exp (-(Complex.I * ((Real.pi * (hammingWeight x : ℝ) / 2 : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((mabkBeta N - Real.pi * (hammingWeight x : ℝ) / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he2 : Complex.exp (-(Complex.I * (mabkBeta N : ℂ))) *
      Complex.exp (Complex.I * ((Real.pi * (hammingWeight x : ℝ) / 2 : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * ((mabkBeta N - Real.pi * (hammingWeight x : ℝ) / 2 : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc
    (Complex.exp (Complex.I * (mabkBeta N : ℂ)) *
        (Complex.exp (-(Complex.I * ((Real.pi * (hammingWeight x : ℝ) / 2 : ℝ) : ℂ))) *
          ∏ k : Fin N, if x k then w k else 1) +
      Complex.exp (-(Complex.I * (mabkBeta N : ℂ))) *
        (Complex.exp (Complex.I * ((Real.pi * (hammingWeight x : ℝ) / 2 : ℝ) : ℂ)) *
          ∏ k : Fin N, if x k then w k else 1)) * 2⁻¹
      = (Complex.exp (Complex.I * ((mabkBeta N - Real.pi * (hammingWeight x : ℝ) / 2 : ℝ) : ℂ)) +
          Complex.exp (-(Complex.I * ((mabkBeta N - Real.pi * (hammingWeight x : ℝ) / 2 : ℝ) : ℂ)))) / 2 *
          ∏ k : Fin N, if x k then w k else 1 := by
        rw [← mul_assoc, he1, ← mul_assoc, he2]; ring

lemma mabkP_conj (N : ℕ) (w : Fin N → ℂ) :
    mabkP N (fun k => conj (w k)) = conj (mabkP N w) := by
  rw [mabkP_eq_sum, mabkP_eq_sum]
  simp only [map_mul, map_inv₀, Complex.conj_ofReal, map_sum, map_prod]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- Canonical planar diagonal curve `f(u) = e^{i(π/4 + N u)} (cos^N u + i η sin^N u)`. -/
noncomputable def mabkFcurve (N : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi / 4 + (N : ℝ) * u : ℝ) : ℂ)) *
    ((Real.cos u : ℂ) ^ N + Complex.I * (mabkEta N : ℂ) * (Real.sin u : ℂ) ^ N)

/-- Reflection isometry `T_δ(x + i y) = δ x + i y` on `ℂ`. -/
def reflectDelta (δ : ℝ) (z : ℂ) : ℂ := ⟨δ * z.re, z.im⟩

lemma reflectDelta_one (z : ℂ) : reflectDelta 1 z = z := by
  apply Complex.ext <;> simp [reflectDelta]

lemma reflectDelta_neg_one (z : ℂ) : reflectDelta (-1) z = -conj z := by
  apply Complex.ext <;> simp [reflectDelta]

lemma reflectDelta_ofReal (δ a : ℝ) : reflectDelta δ (a : ℂ) = ((δ * a : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [reflectDelta]

lemma reflectDelta_sub (δ : ℝ) (z w : ℂ) :
    reflectDelta δ (z - w) = reflectDelta δ z - reflectDelta δ w := by
  apply Complex.ext <;> simp [reflectDelta, mul_sub]

lemma reflectDelta_conj (δ : ℝ) (z : ℂ) :
    reflectDelta δ (conj z) = conj (reflectDelta δ z) := by
  apply Complex.ext <;> simp [reflectDelta]

lemma norm_reflectDelta {δ : ℝ} (hδ : δ ^ 2 = 1) (z : ℂ) :
    ‖reflectDelta δ z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm, Complex.normSq_apply, reflectDelta]
  nlinarith

lemma re_conj_mul_reflectDelta {δ : ℝ} (hδ : δ ^ 2 = 1) (z w : ℂ) :
    (conj (reflectDelta δ z) * reflectDelta δ w).re = (conj z * w).re := by
  simp only [reflectDelta, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have h1 : δ * z.re * (δ * w.re) = δ ^ 2 * (z.re * w.re) := by ring
  rw [h1, hδ, one_mul]

/-- Helper: `cos u` as average of complex exponentials. -/
lemma ofReal_cos_eq_exp (u : ℝ) :
    (Real.cos u : ℂ) =
      (Complex.exp (Complex.I * (u : ℂ)) + Complex.exp (-(Complex.I * (u : ℂ)))) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos]
  congr 1
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- Helper: `sin u` in terms of complex exponentials. -/
lemma ofReal_sin_eq_exp (u : ℝ) :
    (Real.sin u : ℂ) =
      (Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (-(Complex.I * (u : ℂ)))) / (2 * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin]
  have h1 : Complex.exp (-(u : ℂ) * Complex.I) = Complex.exp (-(Complex.I * (u : ℂ))) := by
    congr 1; ring
  have h2 : Complex.exp ((u : ℂ) * Complex.I) = Complex.exp (Complex.I * (u : ℂ)) := by
    congr 1; ring
  rw [h1, h2]
  have hI : (2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hI]
  linear_combination (Complex.exp (-(Complex.I * (u : ℂ))) - Complex.exp (Complex.I * (u : ℂ))) * Complex.I_sq

/-- Helper: `conj (exp (I * r)) = exp (-(I * r))` for real `r`. -/
lemma conj_cexp_I_mul_ofReal (r : ℝ) :
    conj (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-(Complex.I * (r : ℂ))) := by
  rw [← Complex.exp_conj]
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal]

/-- Fundamental rotation identity `e^{-i v(u)} f(u) = H(u) - i D(u)`. -/
lemma cexp_neg_I_v_mul_mabkFcurve (N : ℕ) (u : ℝ) :
    Complex.exp (-(Complex.I * (mabkV N u : ℂ))) * mabkFcurve N u =
      (mabkH N u : ℂ) - Complex.I * (mabkD N u : ℂ) := by
  unfold mabkFcurve mabkV mabkH mabkD
  rw [← mul_assoc, ← Complex.exp_add]
  have harg : -(Complex.I * ((Real.pi / 4 + ((N + 1 : ℕ) : ℝ) * u : ℝ) : ℂ)) +
      Complex.I * ((Real.pi / 4 + (N : ℝ) * u : ℝ) : ℂ) = -((u : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_neg, Complex.exp_mul_I]
  have hinv : (Complex.cos (u : ℂ) + Complex.sin (u : ℂ) * Complex.I)⁻¹ =
      Complex.cos (u : ℂ) - Complex.sin (u : ℂ) * Complex.I := by
    have h1 : (Complex.cos (u : ℂ) + Complex.sin (u : ℂ) * Complex.I) *
        (Complex.cos (u : ℂ) - Complex.sin (u : ℂ) * Complex.I) = 1 := by
      have hsc := Complex.sin_sq_add_cos_sq (u : ℂ)
      linear_combination hsc - (Complex.sin (u : ℂ)) ^ 2 * Complex.I_sq
    exact eq_inv_of_mul_eq_one_right h1 |>.symm
  rw [hinv, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -((mabkEta N : ℂ) * (Complex.sin (u : ℂ)) ^ (N + 1)) * hI2

lemma mabkP_diag_raw (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) (u : ℝ) :
    mabkP N (fun _ => Complex.exp (Complex.I * ((Real.pi / 2 + 2 * u : ℝ) : ℂ))) =
      (mabkS N : ℂ) * Complex.exp (Complex.I * ((mabkBeta N + (N : ℝ) * u : ℝ) : ℂ)) *
        ((Real.cos u : ℂ) ^ N + Complex.I * (Real.sin u : ℂ) ^ N) := by
  unfold mabkP
  have hpi2 : Complex.exp (Complex.I * ((Real.pi / 2 + 2 * u : ℝ) : ℂ)) =
      Complex.I * Complex.exp (2 * Complex.I * (u : ℂ)) := by
    have harg : Complex.I * ((Real.pi / 2 + 2 * u : ℝ) : ℂ) =
        Real.pi / 2 * Complex.I + 2 * Complex.I * (u : ℂ) := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have he2 : Complex.exp (Complex.I * (u : ℂ)) * Complex.exp (Complex.I * (u : ℂ)) =
      Complex.exp (2 * Complex.I * (u : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he0 : Complex.exp (Complex.I * (u : ℂ)) * Complex.exp (-(Complex.I * (u : ℂ))) = 1 := by
    rw [← Complex.exp_add]; simp
  have hfactor1 : 1 - Complex.I * Complex.exp (Complex.I * ((Real.pi / 2 + 2 * u : ℝ) : ℂ)) =
      2 * Complex.exp (Complex.I * (u : ℂ)) * (Real.cos u : ℂ) := by
    rw [hpi2, ← mul_assoc, Complex.I_mul_I, neg_one_mul, sub_neg_eq_add, ofReal_cos_eq_exp]
    linear_combination -he0 - he2
  have hfactor2 : 1 + Complex.I * Complex.exp (Complex.I * ((Real.pi / 2 + 2 * u : ℝ) : ℂ)) =
      2 * (-Complex.I) * Complex.exp (Complex.I * (u : ℂ)) * (Real.sin u : ℂ) := by
    rw [hpi2, ← mul_assoc, Complex.I_mul_I, neg_one_mul, ← sub_eq_add_neg, ofReal_sin_eq_exp]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    linear_combination -he0 + he2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hfactor1, hfactor2]
  rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, neg_I_pow_even N hNeven]
  have hexpN : Complex.exp (Complex.I * (u : ℂ)) ^ N =
      Complex.exp (Complex.I * ((N : ℝ) * u : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexpN]
  have h2N : ((2 : ℂ) ^ N) = 2 * (mabkS N : ℂ) ^ 2 := by
    exact_mod_cast (two_mul_mabkS_sq N (by omega)).symm
  rw [h2N]
  have hS : (mabkS N : ℂ) ≠ 0 := by exact_mod_cast mabkS_ne_zero N
  have hneg := neg_eta_mul_cexp_neg_I_beta N hNeven hN
  have hadd : Complex.exp (Complex.I * ((mabkBeta N + (N : ℝ) * u : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (mabkBeta N : ℂ)) * Complex.exp (Complex.I * ((N : ℝ) * u : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hadd]
  have h2S : (2 * (mabkS N : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hS
  rw [div_eq_iff h2S]
  linear_combination
    2 * (mabkS N : ℂ) ^ 2 * Complex.exp (Complex.I * ((N : ℝ) * u : ℂ)) *
      (Real.sin u : ℂ) ^ N * hneg

/-- Canonical diagonal angle parametrization `α(u)` across all four residues `N mod 8`. -/
noncomputable def alphaDiag (N : ℕ) (u : ℝ) : ℝ :=
  if N % 8 = 2 then Real.pi / 2 + 2 * u
  else if N % 8 = 4 then Real.pi / 2 - 2 * u
  else if N % 8 = 6 then 3 * Real.pi / 2 - 2 * u
  else 3 * Real.pi / 2 + 2 * u

lemma mabkP_alphaDiag (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) (u : ℝ) :
    mabkP N (fun _ => Complex.exp (Complex.I * (alphaDiag N u : ℂ))) =
      (mabkS N : ℂ) * reflectDelta (mabkDelta N) (mabkFcurve N u) := by
  have hcos_neg : (Real.cos (-u) : ℂ) ^ N = (Real.cos u : ℂ) ^ N := by rw [Real.cos_neg]
  have hsin_neg : (Real.sin (-u) : ℂ) ^ N = (Real.sin u : ℂ) ^ N := by
    rw [Real.sin_neg, Complex.ofReal_neg, hNeven.neg_pow]
  rcases mabkBeta_mod8_cases N hNeven hN with
    ⟨hmod, q, hβ, hη, hδ⟩ | ⟨hmod, q, hβ, hη, hδ⟩ |
    ⟨hmod, q, hβ, hη, hδ⟩ | ⟨hmod, q, hβ, hη, hδ⟩
  · -- N % 8 = 2
    have hα : alphaDiag N u = Real.pi / 2 + 2 * u := by simp [alphaDiag, hmod]
    rw [hα, mabkP_diag_raw N hNeven hN u, hδ, reflectDelta_one, mabkFcurve, hη, hβ]
    have hper : Complex.exp (Complex.I * ((2 * (q : ℝ) * Real.pi + Real.pi / 4 + (N : ℝ) * u : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi / 4 + (N : ℝ) * u : ℝ) : ℂ)) := by
      have harg : Complex.I * ((2 * (q : ℝ) * Real.pi + Real.pi / 4 + (N : ℝ) * u : ℝ) : ℂ) =
          Complex.I * ((Real.pi / 4 + (N : ℝ) * u : ℝ) : ℂ) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    rw [hper]; push_cast; ring
  · -- N % 8 = 4
    have hα : alphaDiag N u = Real.pi / 2 + 2 * (-u) := by simp [alphaDiag, hmod]; ring
    rw [hα, mabkP_diag_raw N hNeven hN (-u), hδ, reflectDelta_neg_one, mabkFcurve, hη, hβ,
      hcos_neg, hsin_neg]
    simp only [map_mul, map_add, map_pow, Complex.conj_ofReal, Complex.conj_I,
      conj_cexp_I_mul_ofReal]
    have hper : Complex.exp (Complex.I * ((2 * (q : ℝ) * Real.pi + 3 * Real.pi / 4 + (N : ℝ) * -u : ℝ) : ℂ)) =
        -Complex.exp (-(Complex.I * ((Real.pi / 4 + (N : ℝ) * u : ℝ) : ℂ))) := by
      have harg : Complex.I * ((2 * (q : ℝ) * Real.pi + 3 * Real.pi / 4 + (N : ℝ) * -u : ℝ) : ℂ) =
          -(Complex.I * ((Real.pi / 4 + (N : ℝ) * u : ℝ) : ℂ)) + Real.pi * Complex.I +
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
        Complex.exp_nat_mul_two_pi_mul_I]; ring
    rw [hper]; push_cast; ring
  · -- N % 8 = 6
    have hα : Complex.exp (Complex.I * (alphaDiag N u : ℂ)) =
        conj (Complex.exp (Complex.I * ((Real.pi / 2 + 2 * u : ℝ) : ℂ))) := by
      have ha : alphaDiag N u = 3 * Real.pi / 2 - 2 * u := by simp [alphaDiag, hmod]
      rw [ha, conj_cexp_I_mul_ofReal]
      have harg : Complex.I * ((3 * Real.pi / 2 - 2 * u : ℝ) : ℂ) =
          -(Complex.I * ((Real.pi / 2 + 2 * u : ℝ) : ℂ)) + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp_rw [hα]
    rw [mabkP_conj, mabkP_diag_raw N hNeven hN u, hδ, reflectDelta_neg_one, mabkFcurve, hη, hβ]
    simp only [map_mul, map_add, map_pow, Complex.conj_ofReal, Complex.conj_I,
      conj_cexp_I_mul_ofReal]
    have hper : Complex.exp (-(Complex.I * ((2 * (q : ℝ) * Real.pi + 5 * Real.pi / 4 + (N : ℝ) * u : ℝ) : ℂ))) =
        -Complex.exp (-(Complex.I * ((Real.pi / 4 + (N : ℝ) * u : ℝ) : ℂ))) := by
      have harg : -(Complex.I * ((2 * (q : ℝ) * Real.pi + 5 * Real.pi / 4 + (N : ℝ) * u : ℝ) : ℂ)) =
          -(Complex.I * ((Real.pi / 4 + (N : ℝ) * u : ℝ) : ℂ)) - Real.pi * Complex.I -
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_sub, Complex.exp_sub, Complex.exp_pi_mul_I,
        Complex.exp_nat_mul_two_pi_mul_I]; ring
    rw [hper]; push_cast; ring
  · -- N % 8 = 0
    have hα : Complex.exp (Complex.I * (alphaDiag N u : ℂ)) =
        conj (Complex.exp (Complex.I * ((Real.pi / 2 + 2 * (-u) : ℝ) : ℂ))) := by
      have ha : alphaDiag N u = 3 * Real.pi / 2 + 2 * u := by simp [alphaDiag, hmod]
      rw [ha, conj_cexp_I_mul_ofReal]
      have harg : Complex.I * ((3 * Real.pi / 2 + 2 * u : ℝ) : ℂ) =
          -(Complex.I * ((Real.pi / 2 + 2 * (-u) : ℝ) : ℂ)) + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp_rw [hα]
    rw [mabkP_conj, mabkP_diag_raw N hNeven hN (-u), hδ, reflectDelta_one, mabkFcurve, hη, hβ,
      hcos_neg, hsin_neg]
    simp only [map_mul, map_add, map_pow, Complex.conj_ofReal, Complex.conj_I,
      conj_cexp_I_mul_ofReal]
    have hper : Complex.exp (-(Complex.I * ((2 * (q : ℝ) * Real.pi - Real.pi / 4 + (N : ℝ) * -u : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((Real.pi / 4 + (N : ℝ) * u : ℝ) : ℂ)) := by
      have harg : -(Complex.I * ((2 * (q : ℝ) * Real.pi - Real.pi / 4 + (N : ℝ) * -u : ℝ) : ℂ)) =
          Complex.I * ((Real.pi / 4 + (N : ℝ) * u : ℝ) : ℂ) -
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one]
    rw [hper]; push_cast; ring

/-- Every unit complex number is realized on the `f` or `conj f` branch of `Γ_N`. -/
lemma unit_circle_diag_mem_gamma (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∃ u ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4),
      mabkP N (fun _ => ζ) = (mabkS N : ℂ) * reflectDelta (mabkDelta N) (mabkFcurve N u) ∨
      mabkP N (fun _ => ζ) = (mabkS N : ℂ) * reflectDelta (mabkDelta N) (conj (mabkFcurve N u)) := by
  set θ := Complex.arg ζ
  have hθ_lo : -Real.pi < θ := Complex.neg_pi_lt_arg ζ
  have hθ_hi : θ ≤ Real.pi := Complex.arg_le_pi ζ
  have hζ_eq : ζ = Complex.exp (Complex.I * (θ : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I ζ
    rw [hζ, Complex.ofReal_one, one_mul] at h
    rw [← h, mul_comm]
  have hconj_exp : ∀ α : ℝ,
      Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) = conj (Complex.exp (Complex.I * (α : ℂ))) := by
    intro α
    rw [conj_cexp_I_mul_ofReal]; push_cast; congr 1; ring
  have hperiod_exp : ∀ α : ℝ,
      Complex.exp (Complex.I * ((α - 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * (α : ℂ)) := by
    intro α
    have harg : Complex.I * ((α - 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (α : ℂ) - 2 * Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  rcases mabkBeta_mod8_cases N hNeven hN with
    ⟨hmod, _, _, _, _⟩ | ⟨hmod, _, _, _, _⟩ | ⟨hmod, _, _, _, _⟩ | ⟨hmod, _, _, _, _⟩
  · -- N % 8 = 2: alphaDiag = π/2 + 2u
    by_cases hθ0 : 0 ≤ θ
    · let u := (θ - Real.pi / 2) / 2
      refine ⟨u, ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩, Or.inl ?_⟩
      have hα : alphaDiag N u = θ := by simp only [alphaDiag, hmod, ↓reduceIte, u]; ring
      have hζ' : ζ = Complex.exp (Complex.I * (alphaDiag N u : ℂ)) := by rw [hα, ← hζ_eq]
      rw [hζ', mabkP_alphaDiag N hNeven hN]
    · push Not at hθ0
      let u := (-θ - Real.pi / 2) / 2
      refine ⟨u, ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩, Or.inr ?_⟩
      have hα : alphaDiag N u = -θ := by simp only [alphaDiag, hmod, ↓reduceIte, u]; ring
      have hζ' : ζ = conj (Complex.exp (Complex.I * (alphaDiag N u : ℂ))) := by
        rw [hα, ← hconj_exp, neg_neg, ← hζ_eq]
      rw [hζ', mabkP_conj, mabkP_alphaDiag N hNeven hN, map_mul, Complex.conj_ofReal,
        reflectDelta_conj]
  · -- N % 8 = 4: alphaDiag = π/2 - 2u
    by_cases hθ0 : 0 ≤ θ
    · let u := (Real.pi / 2 - θ) / 2
      refine ⟨u, ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩, Or.inl ?_⟩
      have hα : alphaDiag N u = θ := by simp only [alphaDiag, hmod, u]; norm_num; ring
      have hζ' : ζ = Complex.exp (Complex.I * (alphaDiag N u : ℂ)) := by rw [hα, ← hζ_eq]
      rw [hζ', mabkP_alphaDiag N hNeven hN]
    · push Not at hθ0
      let u := (Real.pi / 2 + θ) / 2
      refine ⟨u, ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩, Or.inr ?_⟩
      have hα : alphaDiag N u = -θ := by simp only [alphaDiag, hmod, u]; norm_num; ring
      have hζ' : ζ = conj (Complex.exp (Complex.I * (alphaDiag N u : ℂ))) := by
        rw [hα, ← hconj_exp, neg_neg, ← hζ_eq]
      rw [hζ', mabkP_conj, mabkP_alphaDiag N hNeven hN, map_mul, Complex.conj_ofReal,
        reflectDelta_conj]
  · -- N % 8 = 6: alphaDiag = 3π/2 - 2u
    by_cases hθ0 : 0 ≤ θ
    · let u := (θ - Real.pi / 2) / 2
      refine ⟨u, ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩, Or.inr ?_⟩
      have hα : alphaDiag N u = 2 * Real.pi - θ := by simp [alphaDiag, hmod, u]; ring
      have hζ' : ζ = conj (Complex.exp (Complex.I * (alphaDiag N u : ℂ))) := by
        rw [hα, ← hconj_exp]
        have heq : -(2 * Real.pi - θ) = θ - 2 * Real.pi := by ring
        rw [heq, hperiod_exp, ← hζ_eq]
      rw [hζ', mabkP_conj, mabkP_alphaDiag N hNeven hN, map_mul, Complex.conj_ofReal,
        reflectDelta_conj]
    · push Not at hθ0
      let u := (-Real.pi / 2 - θ) / 2
      refine ⟨u, ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩, Or.inl ?_⟩
      have hα : alphaDiag N u = θ + 2 * Real.pi := by simp [alphaDiag, hmod, u]; ring
      have hζ' : ζ = Complex.exp (Complex.I * (alphaDiag N u : ℂ)) := by
        rw [hα, ← hperiod_exp (θ + 2 * Real.pi)]
        have : θ + 2 * Real.pi - 2 * Real.pi = θ := by ring
        rw [this, ← hζ_eq]
      rw [hζ', mabkP_alphaDiag N hNeven hN]
  · -- N % 8 = 0: alphaDiag = 3π/2 + 2u
    by_cases hθ0 : 0 ≤ θ
    · let u := (Real.pi / 2 - θ) / 2
      refine ⟨u, ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩, Or.inr ?_⟩
      have hα : alphaDiag N u = 2 * Real.pi - θ := by simp [alphaDiag, hmod, u]; ring
      have hζ' : ζ = conj (Complex.exp (Complex.I * (alphaDiag N u : ℂ))) := by
        rw [hα, ← hconj_exp]
        have heq : -(2 * Real.pi - θ) = θ - 2 * Real.pi := by ring
        rw [heq, hperiod_exp, ← hζ_eq]
      rw [hζ', mabkP_conj, mabkP_alphaDiag N hNeven hN, map_mul, Complex.conj_ofReal,
        reflectDelta_conj]
    · push Not at hθ0
      let u := (θ + Real.pi / 2) / 2
      refine ⟨u, ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩, Or.inl ?_⟩
      have hα : alphaDiag N u = θ + 2 * Real.pi := by simp [alphaDiag, hmod, u]; ring
      have hζ' : ζ = Complex.exp (Complex.I * (alphaDiag N u : ℂ)) := by
        rw [hα, ← hperiod_exp (θ + 2 * Real.pi)]
        have : θ + 2 * Real.pi - 2 * Real.pi = θ := by ring
        rw [this, ← hζ_eq]
      rw [hζ', mabkP_alphaDiag N hNeven hN]

-- ============================================================================
-- Section 3: Strict Two-Angle Reduction (Lemma 3 / Lemma 2.3)
-- ============================================================================

lemma abs_sin_lt_cos_of_mem_Ioo {u : ℝ}
    (hlo : -(Real.pi / 4) < u) (hhi : u < Real.pi / 4) : |Real.sin u| < Real.cos u := by
  have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2u : 0 < Real.cos (2 * u) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsq : Real.sin u ^ 2 < Real.cos u ^ 2 := by
    have h := Real.cos_two_mul' u
    linarith
  have hsq' : |Real.sin u| ^ 2 < (Real.cos u) ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg (Real.sin u)]

lemma abs_sin_le_cos_of_mem_Icc {u : ℝ}
    (hlo : -(Real.pi / 4) ≤ u) (hhi : u ≤ Real.pi / 4) : |Real.sin u| ≤ Real.cos u := by
  have hcos : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have h2u : 0 ≤ Real.cos (2 * u) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsq : |Real.sin u| ^ 2 ≤ (Real.cos u) ^ 2 := by
    rw [sq_abs]
    have h := Real.cos_two_mul' u
    linarith
  nlinarith [abs_nonneg (Real.sin u)]

lemma mabkH_pos_on_Ioo (N : ℕ) {u : ℝ}
    (hlo : -(Real.pi / 4) < u) (hhi : u < Real.pi / 4) : 0 < mabkH N u := by
  unfold mabkH
  have hlt : |Real.sin u| < Real.cos u := abs_sin_lt_cos_of_mem_Ioo hlo hhi
  have hpow : |Real.sin u| ^ (N + 1) < (Real.cos u) ^ (N + 1) :=
    pow_lt_pow_left₀ hlt (abs_nonneg _) (Nat.succ_ne_zero N)
  have habs : |mabkEta N * (Real.sin u) ^ (N + 1)| = |Real.sin u| ^ (N + 1) := by
    rw [abs_mul, abs_mabkEta, one_mul, abs_pow]
  have hle : -(mabkEta N * (Real.sin u) ^ (N + 1)) ≤ |mabkEta N * (Real.sin u) ^ (N + 1)| :=
    neg_le_abs _
  linarith

lemma mabkH_pos_at_three_pi_div_four_K (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) :
    0 < mabkH N (3 * Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) := by
  by_cases hN2 : N = 2
  · subst hN2
    unfold mabkH mabkEta
    have harg : 3 * Real.pi / (4 * ((2 + 1 : ℕ) : ℝ)) = Real.pi / 4 := by push_cast; ring
    rw [harg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    positivity
  · have hN4 : 4 ≤ N := by
      rcases hNeven with ⟨m, rfl⟩; omega
    have hK : (5 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ N + 1 by omega)
    apply mabkH_pos_on_Ioo N
    · have hpos : 0 < 3 * Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) := by positivity
      linarith [Real.pi_pos]
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]

lemma exists_diag_norm_sub_gt_abs (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) (z : ℝ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ |z| < ‖mabkP N (fun _ => ζ) - (z : ℂ)‖ := by
  have hSpos : 0 < mabkS N := mabkS_pos N
  -- Point 1: u = 0 gives Re(f(0)) = 1 / √2 > 0
  have hf0 : (mabkFcurve N 0).re = Real.sqrt 2 / 2 := by
    unfold mabkFcurve
    have h0 : ((Real.pi / 4 + (N : ℝ) * 0 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by simp
    rw [h0, Real.cos_zero, Real.sin_zero]
    have hpow : (0 : ℂ) ^ N = 0 := zero_pow (by omega)
    rw [Complex.ofReal_one, one_pow, Complex.ofReal_zero, hpow, mul_zero, add_zero, mul_one]
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Real.cos_pi_div_four]
  -- Point 2: u₁ = 3π/(4K) gives v(u₁) = π, so Re(f(u₁)) = -H(u₁) < 0
  set u₁ := 3 * Real.pi / (4 * ((N + 1 : ℕ) : ℝ))
  have hv1 : mabkV N u₁ = Real.pi := by
    unfold mabkV
    have hK : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [u₁]
    field_simp [hK]; ring
  have hf1 : (mabkFcurve N u₁).re = -mabkH N u₁ := by
    have hrot := cexp_neg_I_v_mul_mabkFcurve N u₁
    rw [hv1] at hrot
    have hexp : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
      rw [Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I]; norm_num
    rw [hexp, neg_one_mul] at hrot
    have hre := congrArg Complex.re hrot
    simp only [Complex.neg_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero] at hre
    linarith
  have hH1 : 0 < mabkH N u₁ := mabkH_pos_at_three_pi_div_four_K N hNeven hN
  have hnorm_ge_abs_re : ∀ w : ℂ, |w.re| ≤ ‖w‖ := fun w => Complex.abs_re_le_norm w
  have hre_at (u : ℝ) :
      (mabkP N (fun _ => Complex.exp (Complex.I * (alphaDiag N u : ℂ))) - (z : ℂ)).re =
        mabkS N * mabkDelta N * (mabkFcurve N u).re - z := by
    rw [mabkP_alphaDiag N hNeven hN u]
    simp [reflectDelta, mul_assoc]
  by_cases hsign : 0 ≤ mabkDelta N * z
  · refine ⟨Complex.exp (Complex.I * (alphaDiag N u₁ : ℂ)), ?_, ?_⟩
    · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    · have hle := hnorm_ge_abs_re
        (mabkP N (fun _ => Complex.exp (Complex.I * (alphaDiag N u₁ : ℂ))) - (z : ℂ))
      rw [hre_at u₁, hf1] at hle
      rcases mabkDelta_eq_one_or_neg_one N hNeven hN with hδ | hδ
      · rw [hδ] at hsign hle
        have hz0 : 0 ≤ z := by linarith
        rw [abs_of_nonneg hz0]
        have hneg : mabkS N * 1 * -mabkH N u₁ - z < -z := by nlinarith
        have habs : z < |mabkS N * 1 * -mabkH N u₁ - z| := by
          rw [abs_of_neg (by linarith)]; linarith
        linarith
      · rw [hδ] at hsign hle
        have hz0 : z ≤ 0 := by linarith
        rw [abs_of_nonpos hz0]
        have hpos : -z < mabkS N * -1 * -mabkH N u₁ - z := by nlinarith
        have habs : -z < |mabkS N * -1 * -mabkH N u₁ - z| := by
          rw [abs_of_pos (by linarith)]; linarith
        linarith
  · push Not at hsign
    refine ⟨Complex.exp (Complex.I * (alphaDiag N 0 : ℂ)), ?_, ?_⟩
    · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    · have hle := hnorm_ge_abs_re
        (mabkP N (fun _ => Complex.exp (Complex.I * (alphaDiag N 0 : ℂ))) - (z : ℂ))
      rw [hre_at 0, hf0] at hle
      have hsqrt : 0 < Real.sqrt 2 / 2 := by positivity
      rcases mabkDelta_eq_one_or_neg_one N hNeven hN with hδ | hδ
      · rw [hδ] at hsign hle
        have hz0 : z < 0 := by linarith
        rw [abs_of_neg hz0]
        have hpos : -z < mabkS N * 1 * (Real.sqrt 2 / 2) - z := by nlinarith
        have habs : -z < |mabkS N * 1 * (Real.sqrt 2 / 2) - z| := by
          rw [abs_of_pos (by linarith)]; linarith
        linarith
      · rw [hδ] at hsign hle
        have hz0 : 0 < z := by linarith
        rw [abs_of_pos hz0]
        have hneg : mabkS N * -1 * (Real.sqrt 2 / 2) - z < -z := by nlinarith
        have habs : z < |mabkS N * -1 * (Real.sqrt 2 / 2) - z| := by
          rw [abs_of_neg (by linarith)]; linarith
        linarith

/-- Strict two-angle reduction (Lemma 3): every maximizer of `‖P(w) - z‖` on the unit
torus `T^N` has all coordinates equal. -/
theorem strict_angle_reduction (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) (z : ℝ)
    {w : Fin N → ℂ} (hw : ∀ k, ‖w k‖ = 1)
    (hmax : ∀ w' : Fin N → ℂ, (∀ k, ‖w' k‖ = 1) →
      ‖mabkP N w' - (z : ℂ)‖ ≤ ‖mabkP N w - (z : ℂ)‖) :
    ∀ i j : Fin N, w i = w j := by
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  obtain ⟨ζ₀, hζ₀_norm, hζ₀_gt⟩ := exists_diag_norm_sub_gt_abs N hNeven hN z
  have hgt_z : |z| < ‖mabkP N w - (z : ℂ)‖ :=
    lt_of_lt_of_le hζ₀_gt (hmax (fun _ => ζ₀) (fun _ => hζ₀_norm))
  let s : Finset (Fin N) := (Finset.univ.erase i).erase j
  have hi_not_s : i ∉ s := by simp [s]
  have hj_not_s : j ∉ s := by simp [s]
  have hs_union : insert i (insert j s) = Finset.univ := by
    ext k
    simp only [s, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, iff_true]
    tauto
  have hs_card : s.card = N - 2 := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [show s.card = ((Finset.univ.erase i).erase j).card from rfl,
      Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  set Lminus : ℂ := ∏ k ∈ s, (1 - Complex.I * w k)
  set Lplus : ℂ := ∏ k ∈ s, (1 + Complex.I * w k)
  let wUpdate (u v : ℂ) : Fin N → ℂ := fun k => if k = i then u else if k = j then v else w k
  have hprod_split : ∀ (u v : ℂ) (c : ℂ),
      (∏ k : Fin N, (1 + c * wUpdate u v k)) =
        (1 + c * u) * (1 + c * v) * ∏ k ∈ s, (1 + c * w k) := by
    intro u v c
    rw [← hs_union, Finset.prod_insert (by simp [hij, hi_not_s]),
      Finset.prod_insert hj_not_s, ← mul_assoc]
    congr 1
    · congr 1
      · simp [wUpdate]
      · simp [wUpdate, Ne.symm hij]
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hki : k ≠ i := by intro h; subst h; exact hi_not_s hk
      have hkj : k ≠ j := by intro h; subst h; exact hj_not_s hk
      simp [wUpdate, hki, hkj]
  set A : ℂ :=
    (Complex.exp (Complex.I * (mabkBeta N : ℂ)) * Lminus +
     Complex.exp (-(Complex.I * (mabkBeta N : ℂ))) * Lplus) / (2 * (mabkS N : ℂ)) - (z : ℂ)
  set B : ℂ :=
    Complex.I * (Complex.exp (-(Complex.I * (mabkBeta N : ℂ))) * Lplus -
      Complex.exp (Complex.I * (mabkBeta N : ℂ)) * Lminus) / (2 * (mabkS N : ℂ))
  set C : ℂ :=
    -(Complex.exp (Complex.I * (mabkBeta N : ℂ)) * Lminus +
      Complex.exp (-(Complex.I * (mabkBeta N : ℂ))) * Lplus) / (2 * (mabkS N : ℂ))
  have hP_update (u v : ℂ) :
      mabkP N (wUpdate u v) - (z : ℂ) = A + B * (u + v) + C * (u * v) := by
    unfold mabkP
    have hm := hprod_split u v (-Complex.I)
    have hp := hprod_split u v Complex.I
    simp only [neg_mul, ← sub_eq_add_neg] at hm
    rw [hm, hp]
    dsimp only [A, B, C, Lminus, Lplus]
    have hS : (2 * (mabkS N : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (by exact_mod_cast mabkS_ne_zero N)
    have hmul :
        (Complex.exp (Complex.I * (mabkBeta N : ℂ)) *
            ((1 - Complex.I * u) * (1 - Complex.I * v) * ∏ k ∈ s, (1 - Complex.I * w k)) +
          Complex.exp (-(Complex.I * (mabkBeta N : ℂ))) *
            ((1 + Complex.I * u) * (1 + Complex.I * v) * ∏ k ∈ s, (1 + Complex.I * w k))) =
        (Complex.exp (Complex.I * (mabkBeta N : ℂ)) * (∏ k ∈ s, (1 - Complex.I * w k)) +
          Complex.exp (-(Complex.I * (mabkBeta N : ℂ))) * (∏ k ∈ s, (1 + Complex.I * w k))) +
        Complex.I * (Complex.exp (-(Complex.I * (mabkBeta N : ℂ))) * (∏ k ∈ s, (1 + Complex.I * w k)) -
          Complex.exp (Complex.I * (mabkBeta N : ℂ)) * (∏ k ∈ s, (1 - Complex.I * w k))) * (u + v) -
        (Complex.exp (Complex.I * (mabkBeta N : ℂ)) * (∏ k ∈ s, (1 - Complex.I * w k)) +
          Complex.exp (-(Complex.I * (mabkBeta N : ℂ))) * (∏ k ∈ s, (1 + Complex.I * w k))) * (u * v) := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination
        (Complex.exp (Complex.I * (mabkBeta N : ℂ)) * (u * v) *
            (∏ x ∈ s, (1 - Complex.I * w x)) +
          Complex.exp (-(Complex.I * (mabkBeta N : ℂ))) * (u * v) *
            (∏ x ∈ s, (1 + Complex.I * w x))) * hI2
    rw [hmul]
    field_simp [hS]
    ring
  have hB_ne : B ≠ 0 := by
    intro hB0
    have hS : (2 * (mabkS N : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (by exact_mod_cast mabkS_ne_zero N)
    have hnum : Complex.exp (-(Complex.I * (mabkBeta N : ℂ))) * Lplus =
        Complex.exp (Complex.I * (mabkBeta N : ℂ)) * Lminus := by
      have h1 := (div_eq_zero_iff.mp hB0).resolve_right hS
      have h2 := (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
      exact sub_eq_zero.mp h2
    by_cases hLm : Lminus = 0
    · have hLp : Lplus = 0 := by
        rw [hLm, mul_zero] at hnum
        exact (mul_eq_zero.mp hnum).resolve_left (Complex.exp_ne_zero _)
      have hPw0 : mabkP N w = 0 := by
        have hw_eq : w = wUpdate (w i) (w j) := by
          ext k; simp only [wUpdate]; split_ifs with h1 h2 <;> subst_vars <;> rfl
        have hval := hP_update (w i) (w j)
        rw [← hw_eq] at hval
        have hA : A = -(z : ℂ) := by simp [A, hLm, hLp]
        have hC : C = 0 := by simp [C, hLm, hLp]
        rw [hA, hB0, hC] at hval
        linear_combination hval
      rw [hPw0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hgt_z
      exact lt_irrefl _ hgt_z
    · have hdiv : Lplus / Lminus = Complex.I * (mabkEta N : ℂ) := by
        rw [← cexp_two_I_mul_beta N hNeven hN]
        have he1 : Complex.exp (2 * Complex.I * (mabkBeta N : ℂ)) =
            Complex.exp (Complex.I * (mabkBeta N : ℂ)) /
              Complex.exp (-(Complex.I * (mabkBeta N : ℂ))) := by
          rw [← Complex.exp_sub]; congr 1; ring
        rw [he1, div_eq_div_iff hLm (Complex.exp_ne_zero _)]
        linear_combination hnum
      have hfac_im : ∀ k ∈ s, ∃ r : ℝ, (1 + Complex.I * w k) / (1 - Complex.I * w k) = (r : ℂ) * Complex.I := by
        intro k hk
        have hne : 1 - Complex.I * w k ≠ 0 := by
          intro h0
          apply hLm
          exact Finset.prod_eq_zero hk h0
        have hw_conj : conj (w k) * w k = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw k]
          norm_num
        have hconj_eq : conj ((1 + Complex.I * w k) / (1 - Complex.I * w k)) =
            -((1 + Complex.I * w k) / (1 - Complex.I * w k)) := by
          simp only [map_div₀, map_add, map_sub, map_one, map_mul, Complex.conj_I]
          have hne_conj : 1 - -Complex.I * conj (w k) ≠ 0 := by
            intro h0
            apply hne
            have := congrArg conj h0
            simp only [map_sub, map_one, map_mul, map_neg, Complex.conj_I, map_zero,
              neg_neg, RingHomCompTriple.comp_apply, RingHom.id_apply] at this
            simpa [sub_eq_add_neg] using this
          rw [← neg_div, div_eq_div_iff hne_conj hne]
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination 2 * (conj (w k) * w k) * hI2 - 2 * hw_conj
        set q := (1 + Complex.I * w k) / (1 - Complex.I * w k)
        refine ⟨q.im, ?_⟩
        have hre : q.re = 0 := by
          have h := congrArg Complex.re hconj_eq
          simp only [Complex.conj_re, Complex.neg_re] at h
          linarith
        apply Complex.ext <;> simp [hre]
      have hratio_prod : Lplus / Lminus = ∏ k ∈ s, ((1 + Complex.I * w k) / (1 - Complex.I * w k)) := by
        dsimp only [Lplus, Lminus]
        rw [Finset.prod_div_distrib]
      choose r hr using hfac_im
      have hprod_eq : ∏ k ∈ s, ((1 + Complex.I * w k) / (1 - Complex.I * w k)) =
          ((∏ k ∈ s.attach, (r k.1 k.2 : ℝ) : ℝ) : ℂ) * Complex.I ^ s.card := by
        rw [← Finset.prod_attach s]
        have h1 : ∏ k ∈ s.attach, ((1 + Complex.I * w k.1) / (1 - Complex.I * w k.1)) =
            ∏ k ∈ s.attach, ((r k.1 k.2 : ℂ) * Complex.I) :=
          Finset.prod_congr rfl fun k _ => hr k.1 k.2
        rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_attach]
        push_cast; rfl
      have hcard_even : Even s.card := by
        rw [hs_card]
        rcases hNeven with ⟨m, rfl⟩
        exact ⟨m - 1, by omega⟩
      rcases hcard_even with ⟨t, ht⟩
      have hIpow : Complex.I ^ s.card = (((-1 : ℝ) ^ t : ℝ) : ℂ) := by
        rw [ht, show t + t = 2 * t by omega, pow_mul, Complex.I_sq]
        push_cast; rfl
      have hreal : (Lplus / Lminus).im = 0 := by
        rw [hratio_prod, hprod_eq, hIpow, ← Complex.ofReal_mul, Complex.ofReal_im]
      rw [hdiv] at hreal
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, one_mul] at hreal
      rcases mabkEta_eq_one_or_neg_one N with hη | hη <;> linarith
  set θi := Complex.arg (w i)
  set θj := Complex.arg (w j)
  have hwi : w i = Complex.exp (Complex.I * (θi : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I (w i)
    rw [hw i, Complex.ofReal_one, one_mul] at h
    rw [← h, mul_comm]
  have hwj : w j = Complex.exp (Complex.I * (θj : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I (w j)
    rw [hw j, Complex.ofReal_one, one_mul] at h
    rw [← h, mul_comm]
  set ζ : ℂ := Complex.exp (Complex.I * (((θi + θj) / 2 : ℝ) : ℂ))
  set t : ℝ := (θi - θj) / 2
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hwi_eq : w i = ζ * Complex.exp (Complex.I * (t : ℂ)) := by
    rw [hwi]; dsimp only [ζ, t]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hwj_eq : w j = ζ * Complex.exp (-(Complex.I * (t : ℂ))) := by
    rw [hwj]; dsimp only [ζ, t]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hmul_eq : w i * w j = ζ ^ 2 := by
    rw [hwi_eq, hwj_eq]
    calc
      ζ * Complex.exp (Complex.I * (t : ℂ)) * (ζ * Complex.exp (-(Complex.I * (t : ℂ))))
        = ζ ^ 2 * (Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-(Complex.I * (t : ℂ)))) := by ring
      _ = ζ ^ 2 := by rw [← Complex.exp_add]; simp
  have hadd_eq : w i + w j = 2 * ζ * (Real.cos t : ℂ) := by
    rw [hwi_eq, hwj_eq, ofReal_cos_eq_exp]; ring
  set u₀ : ℂ := A + C * ζ ^ 2
  set v₀ : ℂ := 2 * B * ζ
  have hv₀_ne : v₀ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero hB_ne) ?_
    intro h0; simp [h0] at hζ_norm
  have hv₀_sq_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀_ne)
  have hg_at_w : ‖mabkP N w - (z : ℂ)‖ ^ 2 = ‖u₀ + (Real.cos t : ℂ) * v₀‖ ^ 2 := by
    have hw_eq : w = wUpdate (w i) (w j) := by
      ext k; simp only [wUpdate]; split_ifs with h1 h2 <;> subst_vars <;> rfl
    rw [hw_eq, hP_update, hmul_eq, hadd_eq]
    congr 2; dsimp only [u₀, v₀]; ring
  have hg_pos : ‖u₀ + (1 : ℂ) * v₀‖ ≤ ‖mabkP N w - (z : ℂ)‖ := by
    have hle := hmax (wUpdate ζ ζ) (fun k => by
      dsimp only [wUpdate]; split_ifs <;> simp [hζ_norm, hw])
    rw [hP_update] at hle
    convert hle using 2; dsimp only [u₀, v₀]; ring
  have hg_neg : ‖u₀ + (-1 : ℂ) * v₀‖ ≤ ‖mabkP N w - (z : ℂ)‖ := by
    have hle := hmax (wUpdate (-ζ) (-ζ)) (fun k => by
      dsimp only [wUpdate]; split_ifs <;> simp [hζ_norm, hw])
    rw [hP_update] at hle
    convert hle using 2; dsimp only [u₀, v₀]; ring
  have hquad (c : ℝ) :
      ‖u₀ + (c : ℂ) * v₀‖ ^ 2 =
        ‖u₀‖ ^ 2 + 2 * c * (conj u₀ * v₀).re + c ^ 2 * ‖v₀‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hconv : (1 - (Real.cos t) ^ 2) * ‖v₀‖ ^ 2 ≤ 0 := by
    have h1 := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hg_pos
    have h2 := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hg_neg
    rw [hg_at_w] at h1 h2
    have hq1 := hquad 1
    have hq2 := hquad (-1)
    have hqc := hquad (Real.cos t)
    simp only [Complex.ofReal_one, Complex.ofReal_neg] at hq1 hq2
    rw [hq1, hqc] at h1
    rw [hq2, hqc] at h2
    have hlo : -1 ≤ Real.cos t := Real.neg_one_le_cos t
    have hhi : Real.cos t ≤ 1 := Real.cos_le_one t
    nlinarith
  have hcos_sq : (Real.cos t) ^ 2 = 1 := by
    have hle1 : (Real.cos t) ^ 2 ≤ 1 := by nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
    nlinarith
  have hsin_zero : Real.sin t = 0 := by
    have hsc := Real.sin_sq_add_cos_sq t
    nlinarith
  have hexp_eq : Complex.exp (Complex.I * (t : ℂ)) = Complex.exp (-(Complex.I * (t : ℂ))) := by
    have hcs : Complex.sin (t : ℂ) = 0 := by rw [← Complex.ofReal_sin, hsin_zero, Complex.ofReal_zero]
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I]
    simp [hcs]
  rw [hwi_eq, hwj_eq, hexp_eq]

/-- Compactness + strict angle reduction: the torus supremum of `‖P(w) - z‖` is
attained on the diagonal `w₁ = ... = w_N`. -/
theorem torus_bound_eq_diag (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) (z : ℝ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ w : Fin N → ℂ, (∀ k, ‖w k‖ = 1) →
      ‖mabkP N w - (z : ℂ)‖ ≤ ‖mabkP N (fun _ => ζ) - (z : ℂ)‖ := by
  let S : Set (Fin N → ℂ) := Set.pi Set.univ (fun _ => Metric.sphere (0 : ℂ) 1)
  have hS_compact : IsCompact S :=
    isCompact_univ_pi (fun _ => isCompact_sphere (0 : ℂ) 1)
  have hS_nonempty : S.Nonempty := ⟨fun _ => 1, fun _ _ => by simp⟩
  have hcont : Continuous (fun w : Fin N → ℂ => ‖mabkP N w - (z : ℂ)‖) := by
    unfold mabkP
    fun_prop
  obtain ⟨w, hwS, hwMax⟩ := hS_compact.exists_isMaxOn hS_nonempty hcont.continuousOn
  have hw : ∀ k, ‖w k‖ = 1 := fun k => by simpa [S] using hwS k (Set.mem_univ k)
  have hmax : ∀ w' : Fin N → ℂ, (∀ k, ‖w' k‖ = 1) →
      ‖mabkP N w' - (z : ℂ)‖ ≤ ‖mabkP N w - (z : ℂ)‖ := fun w' hw' =>
    hwMax (fun k _ => by simpa [S] using hw' k)
  have hdiag := strict_angle_reduction N hNeven hN z hw hmax
  let i0 : Fin N := ⟨0, by omega⟩
  refine ⟨w i0, hw i0, fun w' hw' => ?_⟩
  have hw_eq : w = fun _ => w i0 := funext fun k => hdiag k i0
  rw [← hw_eq]
  exact hmax w' hw'

-- ============================================================================
-- Section 4: Elementary Calculus, Rational Bounds, and Derivatives of H, D
-- ============================================================================

lemma pi_sq_lt_ten : Real.pi ^ 2 < 10 := by
  have h1 : Real.pi < 3.15 := Real.pi_lt_d2
  have h0 : 0 < Real.pi := Real.pi_pos
  nlinarith

lemma bernoulli_sub (n : ℕ) {y : ℝ} (hy1 : y ≤ 1) :
    1 - (n : ℝ) * y ≤ (1 - y) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hmul : (1 - (k : ℝ) * y) * (1 - y) ≤ (1 - y) ^ k * (1 - y) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hquad : 1 - ((k + 1 : ℕ) : ℝ) * y ≤ (1 - (k : ℝ) * y) * (1 - y) := by
      push_cast
      have hsq : 0 ≤ (k : ℝ) * y ^ 2 := by positivity
      nlinarith
    linarith

lemma pow_sub_pow_ge_mul_sub (K : ℕ) (hK : 1 ≤ K) {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) :
    (K : ℝ) * b ^ (K - 1) * (a - b) ≤ a ^ K - b ^ K := by
  induction K with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih hk1
      have hstep : a ^ (k + 2) - b ^ (k + 2) =
          a * (a ^ (k + 1) - b ^ (k + 1)) + b ^ (k + 1) * (a - b) := by ring
      rw [hstep]
      have h1 : b * ((k + 1 : ℕ) : ℝ) * b ^ k * (a - b) ≤ a * (a ^ (k + 1) - b ^ (k + 1)) := by
        have hnonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) * b ^ k * (a - b) := by
          have : 0 ≤ a - b := by linarith
          positivity
        calc
          b * ((k + 1 : ℕ) : ℝ) * b ^ k * (a - b)
            = b * (((k + 1 : ℕ) : ℝ) * b ^ k * (a - b)) := by ring
          _ ≤ a * (((k + 1 : ℕ) : ℝ) * b ^ k * (a - b)) :=
            mul_le_mul_of_nonneg_right hba hnonneg
          _ ≤ a * (a ^ (k + 1) - b ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hih (by linarith)
      have hpow : b * ((k + 1 : ℕ) : ℝ) * b ^ k * (a - b) + b ^ (k + 1) * (a - b) =
          ((k + 2 : ℕ) : ℝ) * b ^ (k + 1) * (a - b) := by
        push_cast; rw [pow_succ]; ring
      simpa only [Nat.add_sub_cancel] using (by linarith : ((k + 2 : ℕ) : ℝ) * b ^ (k + 1) * (a - b) ≤ _)

lemma sin_sub_mul_cos_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    x * Real.cos x ≤ Real.sin x := by
  let g : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hderiv : ∀ t, HasDerivAt g (t * Real.sin t) t := fun t => by
    have h1 := Real.hasDerivAt_sin t
    have h2 := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    exact (h1.sub h2).congr_deriv (by simp only [id_eq]; ring)
  have hmono : MonotoneOn g (Set.Icc 0 (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
    · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      exact mul_nonneg ht.1.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2]))
  have hle := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx0, hx1⟩ hx0
  simp only [g, Real.sin_zero, zero_mul, sub_zero] at hle
  linarith

lemma cos_sub_cos_ge_trap {t R : ℝ} (ht0 : 0 ≤ t) (htR : t ≤ R) (hR : R ≤ Real.pi / 4) :
    (R - t) / 2 * (Real.sin t + Real.sin R) ≤ Real.cos t - Real.cos R := by
  set α := (R + t) / 2
  set β := (R - t) / 2
  have ht_eq : t = α - β := by dsimp only [α, β]; ring
  have hR_eq : R = α + β := by dsimp only [α, β]; ring
  have hcos : Real.cos t - Real.cos R = 2 * Real.sin α * Real.sin β := by
    rw [ht_eq, hR_eq, Real.cos_sub, Real.cos_add]; ring
  have hsin : Real.sin t + Real.sin R = 2 * Real.sin α * Real.cos β := by
    rw [ht_eq, hR_eq, Real.sin_sub, Real.sin_add]; ring
  rw [hcos, hsin]
  have hα0 : 0 ≤ α := by dsimp only [α]; linarith
  have hαpi : α ≤ Real.pi := by dsimp only [α]; linarith [Real.pi_pos]
  have hβ0 : 0 ≤ β := by dsimp only [β]; linarith
  have hβhi : β ≤ Real.pi / 2 := by dsimp only [β]; linarith [Real.pi_pos]
  have hsinα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαpi
  have hstep := sin_sub_mul_cos_nonneg hβ0 hβhi
  nlinarith

lemma tan_le_four_div_pi_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 4) :
    Real.tan x ≤ 4 / Real.pi * x := by
  let g : ℝ → ℝ := fun t => Real.tan t - 4 / Real.pi * t
  have hcos_pos : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 4), 0 < Real.cos t := fun t ht =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 4),
      HasDerivAt g (1 / (Real.cos t) ^ 2 - 4 / Real.pi) t := fun t ht => by
    have h1 := Real.hasDerivAt_tan (hcos_pos t ht).ne'
    have h2 := (hasDerivAt_id t).const_mul (4 / Real.pi)
    exact (h1.sub h2).congr_deriv (by ring)
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) (Real.pi / 4)) g := by
    apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 (Real.pi / 4))
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro a ha b hb hab
      rw [interior_Icc] at ha hb
      rw [(hderiv a ⟨ha.1.le, ha.2.le⟩).deriv, (hderiv b ⟨hb.1.le, hb.2.le⟩).deriv]
      have hca : 0 < Real.cos a := hcos_pos a ⟨ha.1.le, ha.2.le⟩
      have hcb : 0 < Real.cos b := hcos_pos b ⟨hb.1.le, hb.2.le⟩
      have hcos_le : Real.cos b ≤ Real.cos a :=
        Real.cos_le_cos_of_nonneg_of_le_pi ha.1.le (by linarith [hb.2, Real.pi_pos]) hab
      have hsq_le : (Real.cos b) ^ 2 ≤ (Real.cos a) ^ 2 := by nlinarith
      have hdiv_le : 1 / (Real.cos a) ^ 2 ≤ 1 / (Real.cos b) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hcb) hsq_le
      linarith
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  set lam := 4 * x / Real.pi
  have hlam0 : 0 ≤ lam := by dsimp only [lam]; positivity
  have hlam1 : lam ≤ 1 := by
    dsimp only [lam]
    rw [div_le_one Real.pi_pos]; linarith
  have hcomb : (1 - lam) * 0 + lam * (Real.pi / 4) = x := by
    dsimp only [lam]; field_simp [hpi_ne]; ring
  have hineq := hconv.2 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
    (by linarith : 0 ≤ 1 - lam) hlam0 (by ring : (1 - lam) + lam = 1)
  simp only [smul_eq_mul] at hineq
  rw [hcomb] at hineq
  have hg0 : g 0 = 0 := by simp [g]
  have hgpi4 : g (Real.pi / 4) = 0 := by
    dsimp only [g]; rw [Real.tan_pi_div_four]; field_simp [hpi_ne]; ring
  rw [hg0, hgpi4] at hineq
  dsimp only [g] at hineq
  linarith

lemma cos_pi_div_five : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := by
  set x := Real.pi / 5
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp only [x]; positivity) (by dsimp only [x]; linarith [Real.pi_pos])
  have hsin_eq : Real.sin (2 * x) = Real.sin (3 * x) := by
    have harg : 3 * x = Real.pi - 2 * x := by dsimp only [x]; ring
    rw [harg, Real.sin_pi_sub]
  have h2 : Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := Real.sin_two_mul x
  have h3 : Real.sin (3 * x) = Real.sin x * (4 * (Real.cos x) ^ 2 - 1) := by
    have h3' := Real.sin_three_mul x
    have hsc := Real.sin_sq_add_cos_sq x
    nlinarith
  rw [h2, h3] at hsin_eq
  have hquad : 4 * (Real.cos x) ^ 2 - 2 * Real.cos x - 1 = 0 := by
    have hmul : Real.sin x * (4 * (Real.cos x) ^ 2 - 2 * Real.cos x - 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hsin_pos.ne'
  have hsq : (4 * Real.cos x - 1) ^ 2 = 5 := by linarith
  have hcos_gt : 1 / 2 < Real.cos x := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by dsimp only [x]; positivity)
      (by linarith [Real.pi_pos]) (by dsimp only [x]; linarith [Real.pi_pos])
  have hpos : 0 ≤ 4 * Real.cos x - 1 := by linarith
  have hroot : 4 * Real.cos x - 1 = Real.sqrt 5 := by
    rw [← Real.sqrt_sq hpos, hsq]
  linarith

lemma tan_pi_div_five_lt : Real.tan (Real.pi / 5) < 3 / 4 := by
  have hc := cos_pi_div_five
  have hsqrt5_gt : (71 : ℝ) / 32 < Real.sqrt 5 := by
    have h1 : ((71 : ℝ) / 32) ^ 2 < 5 := by norm_num
    have h2 : Real.sqrt (((71 : ℝ) / 32) ^ 2) < Real.sqrt 5 := Real.sqrt_lt_sqrt (by positivity) h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have hc_pos : 0 < Real.cos (Real.pi / 5) := by rw [hc]; positivity
  have htan_nonneg : 0 ≤ Real.tan (Real.pi / 5) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))
      hc_pos.le
  have hsq_sqrt5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcos_sq : (Real.cos (Real.pi / 5)) ^ 2 = (3 + Real.sqrt 5) / 8 := by
    rw [hc]; nlinarith
  have htan_sq : (Real.tan (Real.pi / 5)) ^ 2 < (3 / 4) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    have hsin_sq : (Real.sin (Real.pi / 5)) ^ 2 = 1 - (Real.cos (Real.pi / 5)) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 5)]
    rw [hsin_sq, div_lt_iff₀ (sq_pos_of_pos hc_pos), hcos_sq]
    nlinarith
  nlinarith

lemma hasDerivAt_cos_pow (k : ℕ) (u : ℝ) :
    HasDerivAt (fun t => (Real.cos t) ^ k) ((k : ℝ) * (Real.cos u) ^ (k - 1) * (-Real.sin u)) u :=
  (Real.hasDerivAt_cos u).pow k

lemma hasDerivAt_sin_pow (k : ℕ) (u : ℝ) :
    HasDerivAt (fun t => (Real.sin t) ^ k) ((k : ℝ) * (Real.sin u) ^ (k - 1) * Real.cos u) u :=
  (Real.hasDerivAt_sin u).pow k

lemma hasDerivAt_mabkH (N : ℕ) (u : ℝ) :
    HasDerivAt (mabkH N) (-((N + 1 : ℕ) : ℝ) * mabkD N u) u := by
  have h1 := hasDerivAt_cos_pow (N + 1) u
  have h2 := (hasDerivAt_sin_pow (N + 1) u).const_mul (mabkEta N)
  refine (h1.add h2).congr_deriv ?_
  unfold mabkD
  simp only [Nat.add_sub_cancel]
  ring

lemma hasDerivAt_mabkD (N : ℕ) (hN : 1 ≤ N) (u : ℝ) :
    HasDerivAt (mabkD N)
      ((Real.cos u) ^ (N - 1) * (1 - ((N + 1 : ℕ) : ℝ) * (Real.sin u) ^ 2) -
       mabkEta N * (Real.sin u) ^ (N - 1) * (((N + 1 : ℕ) : ℝ) * (Real.cos u) ^ 2 - 1)) u := by
  have h1 := (Real.hasDerivAt_sin u).mul (hasDerivAt_cos_pow N u)
  have h2 := ((Real.hasDerivAt_cos u).const_mul (mabkEta N)).mul (hasDerivAt_sin_pow N u)
  refine (h1.sub h2).congr_deriv ?_
  have hcos_split : (Real.cos u) ^ N = (Real.cos u) ^ (N - 1) * Real.cos u := by
    cases N with
    | zero => omega
    | succ m => simp [pow_succ]
  have hsin_split : (Real.sin u) ^ N = (Real.sin u) ^ (N - 1) * Real.sin u := by
    cases N with
    | zero => omega
    | succ m => simp [pow_succ]
  rw [hcos_split, hsin_split]
  have hsc := Real.sin_sq_add_cos_sq u
  push_cast
  linear_combination
    ((Real.cos u) ^ (N - 1) + mabkEta N * (Real.sin u) ^ (N - 1)) * hsc

lemma strictAntiOn_cos_pow_add_sin_pow (K : ℕ) (hK : 3 ≤ K) :
    StrictAntiOn (fun t => (Real.cos t) ^ K + (Real.sin t) ^ K) (Set.Icc 0 (Real.pi / 4)) := by
  have hderiv : ∀ t, HasDerivAt (fun x => (Real.cos x) ^ K + (Real.sin x) ^ K)
      (-(K : ℝ) * Real.sin t * Real.cos t * ((Real.cos t) ^ (K - 2) - (Real.sin t) ^ (K - 2))) t := by
    intro t
    refine ((hasDerivAt_cos_pow K t).add (hasDerivAt_sin_pow K t)).congr_deriv ?_
    have hc : (Real.cos t) ^ (K - 1) = (Real.cos t) ^ (K - 2) * Real.cos t := by
      cases K with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ k => simp [pow_succ]
    have hs : (Real.sin t) ^ (K - 1) = (Real.sin t) ^ (K - 2) * Real.sin t := by
      cases K with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ k => simp [pow_succ]
    rw [hc, hs]; ring
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 4))
  · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
    have hlt : Real.sin t < Real.cos t := by
      have h := abs_sin_lt_cos_of_mem_Ioo (by linarith [ht.1, Real.pi_pos]) ht.2
      rwa [abs_of_pos hsin] at h
    have hpow : (Real.sin t) ^ (K - 2) < (Real.cos t) ^ (K - 2) :=
      pow_lt_pow_left₀ hlt hsin.le (by omega)
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    nlinarith [mul_pos hKpos (mul_pos hsin hcos)]

lemma strictAntiOn_cos_pow_sub_sin_pow (K : ℕ) (hK : 3 ≤ K) :
    StrictAntiOn (fun t => (Real.cos t) ^ K - (Real.sin t) ^ K) (Set.Icc 0 (Real.pi / 4)) := by
  have hderiv : ∀ t, HasDerivAt (fun x => (Real.cos x) ^ K - (Real.sin x) ^ K)
      (-(K : ℝ) * Real.sin t * Real.cos t * ((Real.cos t) ^ (K - 2) + (Real.sin t) ^ (K - 2))) t := by
    intro t
    refine ((hasDerivAt_cos_pow K t).sub (hasDerivAt_sin_pow K t)).congr_deriv ?_
    have hc : (Real.cos t) ^ (K - 1) = (Real.cos t) ^ (K - 2) * Real.cos t := by
      cases K with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ k => simp [pow_succ]
    have hs : (Real.sin t) ^ (K - 1) = (Real.sin t) ^ (K - 2) * Real.sin t := by
      cases K with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ k => simp [pow_succ]
    rw [hc, hs]; ring
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 4))
  · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
    have hsum : 0 < (Real.cos t) ^ (K - 2) + (Real.sin t) ^ (K - 2) := by positivity
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    nlinarith [mul_pos hKpos (mul_pos hsin hcos)]

-- ============================================================================
-- Section 5: Directional Support Function of Γ_N (Proposition 3.1 / Lemma 4)
-- ============================================================================

/-- Real projection `Φ_ψ(u) = Re(e^{-i ψ} f(u))`. -/
noncomputable def projF (N : ℕ) (ψ u : ℝ) : ℝ :=
  (Complex.exp (-(Complex.I * (ψ : ℂ))) * mabkFcurve N u).re

lemma re_cexp_I_mul_sub_I (θ a b : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ)) * ((a : ℂ) - Complex.I * (b : ℂ))).re =
      Real.cos θ * a + Real.sin θ * b := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.mul_im, Complex.add_im,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma projF_eq_real (N : ℕ) (ψ u : ℝ) :
    projF N ψ u =
      Real.cos (mabkV N u - ψ) * mabkH N u + Real.sin (mabkV N u - ψ) * mabkD N u := by
  unfold projF
  have hsplit : Complex.exp (-(Complex.I * (ψ : ℂ))) * mabkFcurve N u =
      Complex.exp (Complex.I * ((mabkV N u - ψ : ℝ) : ℂ)) *
        (Complex.exp (-(Complex.I * (mabkV N u : ℂ))) * mabkFcurve N u) := by
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hsplit, cexp_neg_I_v_mul_mabkFcurve N u, re_cexp_I_mul_sub_I]

lemma projF_conj_eq (N : ℕ) (ψ u : ℝ) :
    (Complex.exp (-(Complex.I * (ψ : ℂ))) * conj (mabkFcurve N u)).re = projF N (-ψ) u := by
  unfold projF
  have h1 : conj (Complex.exp (-(Complex.I * (ψ : ℂ))) * conj (mabkFcurve N u)) =
      Complex.exp (-(Complex.I * ((-ψ : ℝ) : ℂ))) * mabkFcurve N u := by
    simp only [map_mul, Complex.conj_conj, ← Complex.exp_conj, map_neg, Complex.conj_I,
      Complex.conj_ofReal]
    congr 2; push_cast; ring
  rw [← Complex.conj_re, h1]

lemma projF_at_u0 (N : ℕ) (ψ : ℝ) : projF N ψ (mabkU N ψ) = mabkH N (mabkU N ψ) := by
  rw [projF_eq_real]
  have hv : mabkV N (mabkU N ψ) - ψ = 0 := by
    unfold mabkV mabkU
    have hK : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hK]; ring
  rw [hv, Real.cos_zero, Real.sin_zero]; ring

lemma hasDerivAt_projF (N : ℕ) (hN : 1 ≤ N) (ψ u : ℝ) :
    HasDerivAt (projF N ψ)
      (-(N : ℝ) * Real.sin (mabkV N u - ψ) *
        ((Real.cos u) ^ (N - 1) + mabkEta N * (Real.sin u) ^ (N - 1))) u := by
  have heq : projF N ψ = fun t =>
      Real.cos (mabkV N t - ψ) * mabkH N t + Real.sin (mabkV N t - ψ) * mabkD N t :=
    funext fun t => projF_eq_real N ψ t
  rw [heq]
  have hv : HasDerivAt (fun t => mabkV N t - ψ) ((N + 1 : ℕ) : ℝ) u := by
    unfold mabkV
    exact (((hasDerivAt_id u).const_mul ((N + 1 : ℕ) : ℝ)).const_add (Real.pi / 4) |>.sub_const ψ).congr_deriv
      (by ring)
  have hcos : HasDerivAt (fun t => Real.cos (mabkV N t - ψ))
      (-Real.sin (mabkV N u - ψ) * ((N + 1 : ℕ) : ℝ)) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (mabkV N u - ψ)).comp u hv
  have hsin : HasDerivAt (fun t => Real.sin (mabkV N t - ψ))
      (Real.cos (mabkV N u - ψ) * ((N + 1 : ℕ) : ℝ)) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (mabkV N u - ψ)).comp u hv
  have hterm1 := hcos.mul (hasDerivAt_mabkH N u)
  have hterm2 := hsin.mul (hasDerivAt_mabkD N hN u)
  refine (hterm1.add hterm2).congr_deriv ?_
  unfold mabkH
  have hcos_split : (Real.cos u) ^ (N + 1) = (Real.cos u) ^ (N - 1) * (Real.cos u) ^ 2 := by
    cases N with
    | zero => omega
    | succ m => simp [pow_succ]; ring
  have hsin_split : (Real.sin u) ^ (N + 1) = (Real.sin u) ^ (N - 1) * (Real.sin u) ^ 2 := by
    cases N with
    | zero => omega
    | succ m => simp [pow_succ]; ring
  rw [hcos_split, hsin_split]
  have hsc := Real.sin_sq_add_cos_sq u
  push_cast
  linear_combination
    -(((N : ℝ) + 1) * Real.sin (mabkV N u - ψ) *
      ((Real.cos u) ^ (N - 1) + mabkEta N * (Real.sin u) ^ (N - 1))) * hsc

lemma norm_mabkFcurve_endpoint (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {u : ℝ} (hu : u = Real.pi / 4 ∨ u = -(Real.pi / 4)) :
    ‖mabkFcurve N u‖ = (mabkS N)⁻¹ := by
  unfold mabkFcurve
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hcs : (Real.cos u) ^ N = (Real.sqrt 2 / 2) ^ N ∧ (Real.sin u) ^ N = (Real.sqrt 2 / 2) ^ N := by
    rcases hu with rfl | rfl
    · exact ⟨by rw [Real.cos_pi_div_four], by rw [Real.sin_pi_div_four]⟩
    · refine ⟨by rw [Real.cos_neg, Real.cos_pi_div_four], ?_⟩
      rw [Real.sin_neg, hNeven.neg_pow, Real.sin_pi_div_four]
  have hsq : ‖((Real.cos u : ℂ) ^ N + Complex.I * (mabkEta N : ℂ) * (Real.sin u : ℂ) ^ N)‖ ^ 2 =
      ((mabkS N)⁻¹) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [← Complex.ofReal_pow, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, mul_zero, sub_zero, zero_add, add_zero]
    rw [hcs.1, hcs.2]
    have hη2 : (mabkEta N) ^ 2 = 1 := mabkEta_sq N
    have hval : ((Real.sqrt 2 / 2) ^ N) ^ 2 = ((2 : ℝ) ^ N)⁻¹ := by
      rw [← pow_mul, mul_comm N 2, pow_mul]
      have hsq2 : (Real.sqrt 2 / 2) ^ 2 = (2 : ℝ)⁻¹ := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [hsq2, inv_pow]
    have h2S : 2 * (mabkS N) ^ 2 = (2 : ℝ) ^ N := two_mul_mabkS_sq N (by omega)
    have hS : (mabkS N) ^ 2 ≠ 0 := pow_ne_zero 2 (mabkS_ne_zero N)
    calc
      (Real.sqrt 2 / 2) ^ N * (Real.sqrt 2 / 2) ^ N +
          mabkEta N * (Real.sqrt 2 / 2) ^ N * (mabkEta N * (Real.sqrt 2 / 2) ^ N)
        = (1 + (mabkEta N) ^ 2) * ((Real.sqrt 2 / 2) ^ N) ^ 2 := by ring
      _ = 2 * ((2 : ℝ) ^ N)⁻¹ := by rw [hη2, hval]; ring
      _ = 2 * (2 * (mabkS N) ^ 2)⁻¹ := by rw [h2S]
      _ = ((mabkS N)⁻¹) ^ 2 := by field_simp [hS]
  have hnonneg : 0 ≤ (mabkS N)⁻¹ := inv_nonneg.mpr (mabkS_pos N).le
  nlinarith [norm_nonneg ((Real.cos u : ℂ) ^ N + Complex.I * (mabkEta N : ℂ) * (Real.sin u : ℂ) ^ N)]

lemma endpoint_le_mabkH_u0 (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψpi : ψ ≤ Real.pi) :
    (mabkS N)⁻¹ ≤ mabkH N (mabkU N ψ) ∧
      (0 < ψ → ψ < Real.pi → (mabkS N)⁻¹ < mabkH N (mabkU N ψ)) := by
  set u₀ := mabkU N ψ
  have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  by_cases hN2 : N = 2
  · subst hN2
    have hS2 : (mabkS 2)⁻¹ = 1 / Real.sqrt 2 := by
      rw [mabkS_eq_pow_mul_sqrt_two 2 ⟨1, rfl⟩ le_rfl]; norm_num
    have hη2 : mabkEta 2 = 1 := by unfold mabkEta; norm_num
    have hu_lo : -(Real.pi / 12) ≤ u₀ := by dsimp only [u₀, mabkU]; push_cast; linarith
    have hu_hi : u₀ ≤ Real.pi / 4 := by dsimp only [u₀, mabkU]; push_cast; linarith
    by_cases hu0 : 0 ≤ u₀
    · have hH_pi4 : mabkH 2 (Real.pi / 4) = 1 / Real.sqrt 2 := by
        unfold mabkH; rw [hη2, Real.cos_pi_div_four, Real.sin_pi_div_four]
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hne]; nlinarith
      have hanti := strictAntiOn_cos_pow_add_sin_pow 3 le_rfl
      have hH_eq : ∀ t, mabkH 2 t = (Real.cos t) ^ 3 + (Real.sin t) ^ 3 := fun t => by
        unfold mabkH; rw [hη2, one_mul]
      rw [hS2, ← hH_pi4]
      constructor
      · rw [hH_eq u₀, hH_eq (Real.pi / 4)]
        by_cases heq : u₀ = Real.pi / 4
        · rw [heq]
        · exact (hanti ⟨hu0, hu_hi⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ (lt_of_le_of_ne hu_hi heq)).le
      · intro _ hψlt
        have hult : u₀ < Real.pi / 4 := by dsimp only [u₀, mabkU]; push_cast; linarith
        rw [hH_eq u₀, hH_eq (Real.pi / 4)]
        exact hanti ⟨hu0, hu_hi⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hult
    · push Not at hu0
      have hstrict : (mabkS 2)⁻¹ < mabkH 2 u₀ := by
        rw [hS2]
        unfold mabkH; rw [hη2, one_mul]
        have habs_u : |u₀| ≤ Real.pi / 12 := by rw [abs_of_neg hu0]; linarith
        have hu_sq : u₀ ^ 2 ≤ Real.pi ^ 2 / 144 := by
          have h := (sq_le_sq₀ (abs_nonneg u₀) (by positivity : 0 ≤ Real.pi / 12)).mpr habs_u
          rw [sq_abs] at h; linarith
        have hu_sq_lt : u₀ ^ 2 < 10 / 144 := lt_of_le_of_lt hu_sq (by linarith [pi_sq_lt_ten])
        have hcos3 : 1 - 3 * (u₀ ^ 2 / 2) ≤ (Real.cos u₀) ^ 3 := by
          calc
            1 - 3 * (u₀ ^ 2 / 2) ≤ (1 - u₀ ^ 2 / 2) ^ 3 := bernoulli_sub 3 (by linarith)
            _ ≤ (Real.cos u₀) ^ 3 :=
              pow_le_pow_left₀ (by linarith) Real.one_sub_sq_div_two_le_cos 3
        have hsin_le : -(Real.sin u₀) ^ 3 ≤ (1 / 3 : ℝ) ^ 3 := by
          have habs : |Real.sin u₀| ≤ |u₀| := Real.abs_sin_le_abs
          have hlt13 : |u₀| < 1 / 3 := by linarith [Real.pi_lt_d2]
          have hpow : |Real.sin u₀| ^ 3 ≤ (1 / 3 : ℝ) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) (habs.trans hlt13.le) 3
          have hneg : -(Real.sin u₀) ^ 3 ≤ |Real.sin u₀| ^ 3 := by
            rw [← abs_pow]; exact neg_le_abs _
          linarith
        have h742 : 1 / Real.sqrt 2 < (742 : ℝ) / 864 := by
          have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
          rw [div_lt_div_iff₀ hsqrt2 (by norm_num)]
          have hsq : (864 : ℝ) ^ 2 < (742 * Real.sqrt 2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith
        have h13 : (1 / 3 : ℝ) ^ 3 = 1 / 27 := by norm_num
        have h21 : (2 + 1 : ℕ) = 3 := rfl
        rw [h21]
        linarith
      exact ⟨hstrict.le, fun _ _ => hstrict⟩
  · -- N ≥ 4 (K ≥ 5): strict bound for ALL ψ ∈ [0, π]
    have hN4 : 4 ≤ N := by rcases hNeven with ⟨m, rfl⟩; omega
    have hK5 : (5 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ N + 1 by omega)
    have hstrict : (mabkS N)⁻¹ < mabkH N u₀ := by
      have habs_u : |u₀| ≤ 3 * Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) := by
        dsimp only [u₀, mabkU]
        rw [abs_div, abs_of_pos hK_pos, div_le_div_iff₀ hK_pos (by positivity)]
        have h1 : |ψ - Real.pi / 4| ≤ 3 * Real.pi / 4 := by
          rw [abs_le]; constructor <;> linarith [Real.pi_pos]
        nlinarith
      have habs_half : |u₀| < 1 / 2 := by
        have h1 : 3 * Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) ≤ 3 * Real.pi / 20 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
        linarith [Real.pi_lt_d2]
      have hu_sq : u₀ ^ 2 ≤ 9 * Real.pi ^ 2 / (16 * ((N + 1 : ℕ) : ℝ) ^ 2) := by
        have h := (sq_le_sq₀ (abs_nonneg u₀) (by positivity)).mpr habs_u
        rw [sq_abs] at h
        have hrhs : (3 * Real.pi / (4 * ((N + 1 : ℕ) : ℝ))) ^ 2 =
            9 * Real.pi ^ 2 / (16 * ((N + 1 : ℕ) : ℝ) ^ 2) := by ring
        linarith
      have hu_sq_lt_quarter : u₀ ^ 2 < 1 / 4 := by
        have h1 := (sq_lt_sq₀ (abs_nonneg u₀) (by norm_num)).mpr habs_half
        rw [sq_abs] at h1; linarith
      have hK_mul_sq : ((N + 1 : ℕ) : ℝ) * (u₀ ^ 2 / 2) < 90 / 160 := by
        have h1 : ((N + 1 : ℕ) : ℝ) * (u₀ ^ 2 / 2) ≤ 9 * Real.pi ^ 2 / (32 * ((N + 1 : ℕ) : ℝ)) := by
          have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := hK_pos.ne'
          calc
            ((N + 1 : ℕ) : ℝ) * (u₀ ^ 2 / 2)
              ≤ ((N + 1 : ℕ) : ℝ) * (9 * Real.pi ^ 2 / (16 * ((N + 1 : ℕ) : ℝ) ^ 2) / 2) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu_sq (by norm_num)) hK_pos.le
            _ = 9 * Real.pi ^ 2 / (32 * ((N + 1 : ℕ) : ℝ)) := by field_simp [hne]; ring
        have h2 : 9 * Real.pi ^ 2 / (32 * ((N + 1 : ℕ) : ℝ)) < 90 / 160 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [pi_sq_lt_ten]
        linarith
      have hcos_pow : 1 - ((N + 1 : ℕ) : ℝ) * (u₀ ^ 2 / 2) ≤ (Real.cos u₀) ^ (N + 1) := by
        calc
          1 - ((N + 1 : ℕ) : ℝ) * (u₀ ^ 2 / 2)
            ≤ (1 - u₀ ^ 2 / 2) ^ (N + 1) := bernoulli_sub (N + 1) (by linarith)
          _ ≤ (Real.cos u₀) ^ (N + 1) :=
            pow_le_pow_left₀ (by linarith) Real.one_sub_sq_div_two_le_cos (N + 1)
      have hsin_pow : |mabkEta N * (Real.sin u₀) ^ (N + 1)| < 1 / 32 := by
        rw [abs_mul, abs_mabkEta, one_mul, abs_pow]
        calc
          |Real.sin u₀| ^ (N + 1) ≤ |u₀| ^ (N + 1) :=
            pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs (N + 1)
          _ < (1 / 2 : ℝ) ^ (N + 1) := pow_lt_pow_left₀ habs_half (abs_nonneg _) (by omega)
          _ ≤ (1 / 2 : ℝ) ^ 5 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 32 := by norm_num
      have hH_gt : (13 : ℝ) / 32 < mabkH N u₀ := by
        unfold mabkH
        have hle : -(mabkEta N * (Real.sin u₀) ^ (N + 1)) ≤ |mabkEta N * (Real.sin u₀) ^ (N + 1)| :=
          neg_le_abs _
        linarith
      have hS_inv_lt : (mabkS N)⁻¹ < 13 / 32 := by
        rw [mabkS_eq_pow_mul_sqrt_two N hNeven hN]
        have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (N / 2 - 1) := by
          have hexp : 1 ≤ N / 2 - 1 := by omega
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (N / 2 - 1) := pow_le_pow_right₀ (by norm_num) hexp
        have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hS_ge : 2 * Real.sqrt 2 ≤ (2 : ℝ) ^ (N / 2 - 1) * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_right h2pow hsqrt2.le
        have hlt : (2 * Real.sqrt 2)⁻¹ < 13 / 32 := by
          rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
          have hsq : (1 : ℝ) ^ 2 < (13 / 32 * (2 * Real.sqrt 2)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith
        exact lt_of_le_of_lt (inv_anti₀ (by positivity) hS_ge) hlt
      linarith
    exact ⟨hstrict.le, fun _ _ => hstrict⟩

/-- Opposite-side criterion subcase `K ≥ 7`. -/
lemma opposite_side_crit_K7 (K : ℕ) (hK7 : 7 ≤ K) {t R p : ℝ}
    (ht_le : t ≤ 3 * Real.pi / (4 * (K : ℝ)))
    (hR_eq : R = t + Real.pi / (2 * (K : ℝ)))
    (hR_pos : 0 < R) (hR_lt : R < Real.pi / 4)
    (hp0 : 0 ≤ p) (hp_lt1 : p < 1) :
    (1 + p ^ K) * (Real.tan R) ^ (K - 1) < (Real.pi / 4) * (1 + p) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hR_le : R ≤ 5 * Real.pi / (4 * (K : ℝ)) := by
    rw [hR_eq]
    have hsum : 3 * Real.pi / (4 * (K : ℝ)) + Real.pi / (2 * (K : ℝ)) = 5 * Real.pi / (4 * (K : ℝ)) := by
      ring
    linarith
  have htanR_pos : 0 < Real.tan R := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hR_pos (by linarith [Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have htan_le : Real.tan R ≤ 5 / 7 := by
    calc
      Real.tan R ≤ 4 / Real.pi * R := tan_le_four_div_pi_mul hR_pos.le hR_lt.le
      _ ≤ 4 / Real.pi * (5 * Real.pi / (4 * (K : ℝ))) :=
        mul_le_mul_of_nonneg_left hR_le (by positivity)
      _ = 5 / (K : ℝ) := by field_simp [Real.pi_pos.ne', hK_pos.ne']
      _ ≤ 5 / 7 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        exact_mod_cast hK7
  have hpow_le : (Real.tan R) ^ (K - 1) ≤ (5 / 7 : ℝ) ^ 6 := by
    calc
      (Real.tan R) ^ (K - 1) ≤ (5 / 7 : ℝ) ^ (K - 1) :=
        pow_le_pow_left₀ htanR_pos.le htan_le (K - 1)
      _ ≤ (5 / 7 : ℝ) ^ 6 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpK_lt : 1 + p ^ K < 2 := by
    have : p ^ K < 1 := by
      have := pow_lt_pow_left₀ hp_lt1 hp0 (by omega : K ≠ 0)
      simpa using this
    linarith
  have hnum : 2 * (5 / 7 : ℝ) ^ 6 < Real.pi / 4 := by linarith [Real.pi_gt_d2]
  calc
    (1 + p ^ K) * (Real.tan R) ^ (K - 1)
      ≤ (1 + p ^ K) * (5 / 7 : ℝ) ^ 6 := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ < 2 * (5 / 7 : ℝ) ^ 6 := mul_lt_mul_of_pos_right hpK_lt (by norm_num)
    _ < Real.pi / 4 := hnum
    _ ≤ (Real.pi / 4) * (1 + p) := by nlinarith [Real.pi_pos]

/-- Opposite-side criterion subcase `K = 5`. -/
lemma opposite_side_crit_K5 {t R p : ℝ}
    (hR_eq : R = t + Real.pi / 10)
    (hR_pos : 0 < R) (hR_lt : R < Real.pi / 4)
    (hp_def : p = Real.sin t / Real.sin R)
    (hp0 : 0 ≤ p) (hp_lt1 : p < 1) :
    (1 + p ^ 5) * (Real.tan R) ^ 4 < (Real.pi / 4) * (1 + p) := by
  have hcosR_pos : 0 < Real.cos R :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsinR_pos : 0 < Real.sin R :=
    Real.sin_pos_of_pos_of_lt_pi hR_pos (by linarith [Real.pi_pos])
  have htanR_pos : 0 < Real.tan R := by
    rw [Real.tan_eq_sin_div_cos]; exact div_pos hsinR_pos hcosR_pos
  by_cases hR5 : R ≤ Real.pi / 5
  · have htan_le : Real.tan R < 3 / 4 := by
      have hmono : Real.tan R ≤ Real.tan (Real.pi / 5) := by
        by_cases heq : R = Real.pi / 5
        · rw [heq]
        · exact (Real.strictMonoOn_tan
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            (lt_of_le_of_ne hR5 heq)).le
      exact lt_of_le_of_lt hmono tan_pi_div_five_lt
    have hp5_lt : 1 + p ^ 5 < 2 := by
      have : p ^ 5 < 1 := by
        have := pow_lt_pow_left₀ hp_lt1 hp0 (by norm_num : 5 ≠ 0)
        simpa using this
      linarith
    have hpow_lt : (Real.tan R) ^ 4 < (3 / 4 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ htan_le htanR_pos.le (by norm_num)
    have hnum : 2 * (3 / 4 : ℝ) ^ 4 < Real.pi / 4 := by linarith [Real.pi_gt_d2]
    calc
      (1 + p ^ 5) * (Real.tan R) ^ 4
        < 2 * (3 / 4 : ℝ) ^ 4 := mul_lt_mul'' hp5_lt hpow_lt (by positivity) (by positivity)
      _ < Real.pi / 4 := hnum
      _ ≤ (Real.pi / 4) * (1 + p) := by nlinarith [Real.pi_pos]
  · push Not at hR5
    have ht_eq : t = R - Real.pi / 10 := by linarith
    have hp_form : p = Real.cos (Real.pi / 10) - (Real.cos R / Real.sin R) * Real.sin (Real.pi / 10) := by
      rw [hp_def, ht_eq, Real.sin_sub]
      field_simp [hsinR_pos.ne']
    have hsin10_pos : 0 < Real.sin (Real.pi / 10) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hsin5_pos : 0 < Real.sin (Real.pi / 5) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hcot_le : Real.cos R / Real.sin R ≤ Real.cos (Real.pi / 5) / Real.sin (Real.pi / 5) := by
      rw [div_le_div_iff₀ hsinR_pos hsin5_pos]
      have hdiff : Real.cos (Real.pi / 5) * Real.sin R - Real.cos R * Real.sin (Real.pi / 5) =
          Real.sin (R - Real.pi / 5) := by rw [Real.sin_sub]; ring
      have hspos : 0 < Real.sin (R - Real.pi / 5) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
      linarith
    have hcot_ge : 1 ≤ Real.cos R / Real.sin R := by
      rw [one_le_div hsinR_pos]
      have h := abs_sin_lt_cos_of_mem_Ioo (by linarith [Real.pi_pos]) hR_lt
      rw [abs_of_pos hsinR_pos] at h; exact h.le
    have hp_gt_half : 1 / 2 < p := by
      have hval : Real.cos (Real.pi / 10) -
          (Real.cos (Real.pi / 5) / Real.sin (Real.pi / 5)) * Real.sin (Real.pi / 10) =
          Real.sin (Real.pi / 10) / Real.sin (Real.pi / 5) := by
        have hsub : Real.sin (Real.pi / 5 - Real.pi / 10) = Real.sin (Real.pi / 10) := by
          congr 1; ring
        rw [Real.sin_sub] at hsub
        field_simp [hsin5_pos.ne']; linarith
      have hdbl : Real.sin (Real.pi / 5) = 2 * Real.sin (Real.pi / 10) * Real.cos (Real.pi / 10) := by
        have : Real.pi / 5 = 2 * (Real.pi / 10) := by ring
        rw [this, Real.sin_two_mul]
      have hcos10_pos : 0 < Real.cos (Real.pi / 10) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hcos10_lt1 : Real.cos (Real.pi / 10) < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) (by positivity)
      have hfrac : 1 / 2 < Real.sin (Real.pi / 10) / Real.sin (Real.pi / 5) := by
        rw [hdbl, div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      have hp_ge : Real.sin (Real.pi / 10) / Real.sin (Real.pi / 5) ≤ p := by
        rw [← hval, hp_form]; nlinarith
      linarith
    have hp_lt_710 : p < 7 / 10 := by
      have hp_le : p ≤ Real.cos (Real.pi / 10) - Real.sin (Real.pi / 10) := by
        rw [hp_form]; nlinarith
      have hident : Real.cos (Real.pi / 10) - Real.sin (Real.pi / 10) =
          Real.sqrt 2 * Real.sin (3 * Real.pi / 20) := by
        have harg : 3 * Real.pi / 20 = Real.pi / 4 - Real.pi / 10 := by ring
        rw [harg, Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        nlinarith
      have hsin320 : Real.sin (3 * Real.pi / 20) ≤ 3 * Real.pi / 20 := Real.sin_le (by positivity)
      have hsqrt2_lt : Real.sqrt 2 < 142 / 100 := by
        have h1 : (2 : ℝ) < (142 / 100 : ℝ) ^ 2 := by norm_num
        have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
        rwa [Real.sqrt_sq (by norm_num)] at h2
      have hbound : Real.sqrt 2 * (3 * Real.pi / 20) < 7 / 10 := by
        have hpi := Real.pi_lt_d2
        have hpi0 := Real.pi_pos
        nlinarith [Real.sqrt_nonneg 2]
      have hstep : Real.sqrt 2 * Real.sin (3 * Real.pi / 20) ≤ Real.sqrt 2 * (3 * Real.pi / 20) :=
        mul_le_mul_of_nonneg_left hsin320 (Real.sqrt_nonneg 2)
      linarith
    have htan_le1 : Real.tan R ≤ 1 := by
      rw [← Real.tan_pi_div_four]
      exact (Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        hR_lt).le
    have hpow_le1 : (Real.tan R) ^ 4 ≤ 1 := by
      calc (Real.tan R) ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ htanR_pos.le htan_le1 4
        _ = 1 := one_pow 4
    have hp5_lt : 1 + p ^ 5 < 1 + (7 / 10 : ℝ) ^ 5 := by
      have := pow_lt_pow_left₀ hp_lt_710 hp0 (by norm_num : 5 ≠ 0)
      linarith
    have hnum : 1 + (7 / 10 : ℝ) ^ 5 < 3 * Real.pi / 8 := by linarith [Real.pi_gt_d2]
    calc
      (1 + p ^ 5) * (Real.tan R) ^ 4
        ≤ (1 + p ^ 5) * 1 := mul_le_mul_of_nonneg_left hpow_le1 (by positivity)
      _ = 1 + p ^ 5 := mul_one _
      _ < 1 + (7 / 10 : ℝ) ^ 5 := hp5_lt
      _ < 3 * Real.pi / 8 := hnum
      _ < (Real.pi / 4) * (1 + p) := by nlinarith [Real.pi_pos]

lemma opposite_side_mabkH_lt (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {ψ u : ℝ} (hψ0 : 0 < ψ) (hψpi : ψ < Real.pi)
    (hN2_ok : N = 2 → Real.pi / 4 < ψ)
    (hu_lo : -(Real.pi / 4) < u) (hu_hi : u < Real.pi / 4)
    (hgap : |mabkU N ψ| + Real.pi / (2 * ((N + 1 : ℕ) : ℝ)) ≤ |u|) :
    mabkH N u < mabkH N (mabkU N ψ) := by
  set t := |mabkU N ψ|
  set r := |u|
  set d := Real.pi / (2 * ((N + 1 : ℕ) : ℝ))
  set R := t + d
  have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have ht_nonneg : 0 ≤ t := abs_nonneg _
  have hr_lt : r < Real.pi / 4 := abs_lt.mpr ⟨hu_lo, hu_hi⟩
  have hR_le_r : R ≤ r := hgap
  have hR_lt_pi4 : R < Real.pi / 4 := lt_of_le_of_lt hR_le_r hr_lt
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have ht_lt_pi4 : t < Real.pi / 4 := by dsimp only [R] at hR_lt_pi4; linarith
  have hu0_bounds := abs_lt.mp ht_lt_pi4
  -- Upper bound on H(u) and lower bound on H(u₀)
  have hH_u_le : mabkH N u ≤ (Real.cos R) ^ (N + 1) + (Real.sin R) ^ (N + 1) := by
    have h1 : mabkH N u ≤ (Real.cos r) ^ (N + 1) + (Real.sin r) ^ (N + 1) := by
      unfold mabkH
      have hc : Real.cos u = Real.cos r := by
        rcases le_total 0 u with h | h
        · rw [show r = u from abs_of_nonneg h]
        · rw [show r = -u from abs_of_nonpos h, Real.cos_neg]
      have hs : mabkEta N * (Real.sin u) ^ (N + 1) ≤ (Real.sin r) ^ (N + 1) := by
        have habs : |mabkEta N * (Real.sin u) ^ (N + 1)| = |Real.sin u| ^ (N + 1) := by
          rw [abs_mul, abs_mabkEta, one_mul, abs_pow]
        have hsin_r : |Real.sin u| = Real.sin r := by
          rcases le_total 0 u with h | h
          · rw [show r = u from abs_of_nonneg h, abs_of_nonneg
              (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos]))]
          · rw [show r = -u from abs_of_nonpos h, Real.sin_neg, abs_of_nonpos
              (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith [Real.pi_pos]))]
        have hle := le_abs_self (mabkEta N * (Real.sin u) ^ (N + 1))
        rw [habs, hsin_r] at hle; exact hle
      rw [hc]; linarith
    have h2 : (Real.cos r) ^ (N + 1) + (Real.sin r) ^ (N + 1) ≤
        (Real.cos R) ^ (N + 1) + (Real.sin R) ^ (N + 1) := by
      have hanti := strictAntiOn_cos_pow_add_sin_pow (N + 1) (by omega)
      by_cases hEq : R = r
      · rw [hEq]
      · exact (hanti ⟨hR_pos.le, hR_lt_pi4.le⟩ ⟨by linarith, hr_lt.le⟩ (lt_of_le_of_ne hR_le_r hEq)).le
    linarith
  have hH_u0_ge : (Real.cos t) ^ (N + 1) - (Real.sin t) ^ (N + 1) ≤ mabkH N (mabkU N ψ) := by
    unfold mabkH
    have hc : Real.cos (mabkU N ψ) = Real.cos t := by
      rcases le_total 0 (mabkU N ψ) with h | h
      · rw [show t = mabkU N ψ from abs_of_nonneg h]
      · rw [show t = -mabkU N ψ from abs_of_nonpos h, Real.cos_neg]
    have hs : -(Real.sin t) ^ (N + 1) ≤ mabkEta N * (Real.sin (mabkU N ψ)) ^ (N + 1) := by
      have habs : |mabkEta N * (Real.sin (mabkU N ψ)) ^ (N + 1)| = |Real.sin (mabkU N ψ)| ^ (N + 1) := by
        rw [abs_mul, abs_mabkEta, one_mul, abs_pow]
      have hsin_t : |Real.sin (mabkU N ψ)| = Real.sin t := by
        rcases le_total 0 (mabkU N ψ) with h | h
        · rw [show t = mabkU N ψ from abs_of_nonneg h, abs_of_nonneg
            (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [hu0_bounds.2, Real.pi_pos]))]
        · rw [show t = -mabkU N ψ from abs_of_nonpos h, Real.sin_neg, abs_of_nonpos
            (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith [hu0_bounds.1, Real.pi_pos]))]
      have hle := neg_abs_le (mabkEta N * (Real.sin (mabkU N ψ)) ^ (N + 1))
      rw [habs, hsin_t] at hle; exact hle
    rw [hc]; linarith
  -- Case N = 2 (K = 3, η = 1)
  by_cases hN2 : N = 2
  · subst hN2
    have hη2 : mabkEta 2 = 1 := by unfold mabkEta; norm_num
    have hψ_gt : Real.pi / 4 < ψ := hN2_ok rfl
    have hu0_pos : 0 < mabkU 2 ψ := by unfold mabkU; push_cast; linarith
    have hH_u0_eq : mabkH 2 (mabkU 2 ψ) = (Real.cos t) ^ 3 + (Real.sin t) ^ 3 := by
      unfold mabkH; rw [hη2, one_mul, show t = mabkU 2 ψ from abs_of_pos hu0_pos]
    have hanti := strictAntiOn_cos_pow_add_sin_pow 3 le_rfl
    have hlt := hanti ⟨ht_nonneg, ht_lt_pi4.le⟩ ⟨hR_pos.le, hR_lt_pi4.le⟩ (by dsimp only [R]; linarith)
    dsimp only at hlt
    have h21 : (2 + 1 : ℕ) = 3 := rfl
    rw [h21] at hH_u_le
    linarith
  -- Case N ≥ 4 (K = N + 1 ≥ 5)
  have hN4 : 4 ≤ N := by rcases hNeven with ⟨m, rfl⟩; omega
  have hcosR_pos : 0 < Real.cos R :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsinR_pos : 0 < Real.sin R :=
    Real.sin_pos_of_pos_of_lt_pi hR_pos (by linarith [Real.pi_pos])
  have hcos_le : Real.cos R ≤ Real.cos t :=
    Real.cos_le_cos_of_nonneg_of_le_pi ht_nonneg (by linarith [Real.pi_pos]) (by dsimp only [R]; linarith)
  have hsin_t_nonneg : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht_nonneg (by linarith [Real.pi_pos])
  set p := Real.sin t / Real.sin R
  have hp0 : 0 ≤ p := div_nonneg hsin_t_nonneg hsinR_pos.le
  have hp_lt1 : p < 1 := by
    dsimp only [p]
    rw [div_lt_one hsinR_pos]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by dsimp only [R]; linarith)
  have hgap_cos : (Real.pi / 4) * (1 + p) * Real.tan R * (Real.cos R) ^ (N + 1) ≤
      (Real.cos t) ^ (N + 1) - (Real.cos R) ^ (N + 1) := by
    have hpow := pow_sub_pow_ge_mul_sub (N + 1) (by omega) hcosR_pos.le hcos_le
    have htrap := cos_sub_cos_ge_trap ht_nonneg (by dsimp only [R]; linarith) hR_lt_pi4.le
    have hRsub : R - t = d := by dsimp only [R]; ring
    rw [hRsub] at htrap
    have hsum_sin : Real.sin t + Real.sin R = (1 + p) * Real.sin R := by
      dsimp only [p]; field_simp [hsinR_pos.ne']; ring
    rw [hsum_sin] at htrap
    have h1 : ((N + 1 : ℕ) : ℝ) * (Real.cos R) ^ N * (d / 2 * ((1 + p) * Real.sin R)) ≤
        ((N + 1 : ℕ) : ℝ) * (Real.cos R) ^ N * (Real.cos t - Real.cos R) :=
      mul_le_mul_of_nonneg_left htrap (by positivity)
    have hLHS : ((N + 1 : ℕ) : ℝ) * (Real.cos R) ^ N * (d / 2 * ((1 + p) * Real.sin R)) =
        (Real.pi / 4) * (1 + p) * Real.tan R * (Real.cos R) ^ (N + 1) := by
      rw [Real.tan_eq_sin_div_cos, pow_succ]
      dsimp only [d]
      field_simp [hK_pos.ne', hcosR_pos.ne']; ring
    simp only [Nat.add_sub_cancel] at hpow
    linarith
  have hsin_sum : (Real.sin t) ^ (N + 1) + (Real.sin R) ^ (N + 1) =
      (1 + p ^ (N + 1)) * (Real.tan R) ^ (N + 1) * (Real.cos R) ^ (N + 1) := by
    have hst : Real.sin t = p * Real.sin R := by dsimp only [p]; field_simp [hsinR_pos.ne']
    have htan_cos : Real.tan R * Real.cos R = Real.sin R := by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hcosR_pos.ne']
    have hpow_tc : (Real.tan R) ^ (N + 1) * (Real.cos R) ^ (N + 1) = (Real.sin R) ^ (N + 1) := by
      rw [← mul_pow, htan_cos]
    rw [hst, mul_pow, mul_assoc, hpow_tc]; ring
  have htanR_pos : 0 < Real.tan R := by
    rw [Real.tan_eq_sin_div_cos]; exact div_pos hsinR_pos hcosR_pos
  have hcrit : (1 + p ^ (N + 1)) * (Real.tan R) ^ N < (Real.pi / 4) * (1 + p) := by
    by_cases hK7 : 7 ≤ N + 1
    · have ht_le : t ≤ 3 * Real.pi / (4 * ((N + 1 : ℕ) : ℝ)) := by
        dsimp only [t, mabkU]
        rw [abs_div, abs_of_pos hK_pos, div_le_div_iff₀ hK_pos (by positivity)]
        have h1 : |ψ - Real.pi / 4| ≤ 3 * Real.pi / 4 := by
          rw [abs_le]; constructor <;> linarith [Real.pi_pos]
        nlinarith
      simpa only [Nat.add_sub_cancel] using
        opposite_side_crit_K7 (N + 1) hK7 ht_le rfl hR_pos hR_lt_pi4 hp0 hp_lt1
    · have hN_eq4 : N = 4 := by rcases hNeven with ⟨m, rfl⟩; omega
      subst hN_eq4
      have hR_eq : R = t + Real.pi / 10 := by dsimp only [R, d]; push_cast; ring
      exact opposite_side_crit_K5 hR_eq hR_pos hR_lt_pi4 rfl hp0 hp_lt1
  have hmul_pos : 0 < Real.tan R * (Real.cos R) ^ (N + 1) := mul_pos htanR_pos (pow_pos hcosR_pos (N + 1))
  have hstrict_mul : (1 + p ^ (N + 1)) * (Real.tan R) ^ (N + 1) * (Real.cos R) ^ (N + 1) <
      (Real.pi / 4) * (1 + p) * Real.tan R * (Real.cos R) ^ (N + 1) := by
    have h1 := mul_lt_mul_of_pos_right hcrit hmul_pos
    have hEq : (1 + p ^ (N + 1)) * (Real.tan R) ^ N * (Real.tan R * (Real.cos R) ^ (N + 1)) =
        (1 + p ^ (N + 1)) * (Real.tan R) ^ (N + 1) * (Real.cos R) ^ (N + 1) := by
      rw [pow_succ]; ring
    linarith
  linarith

lemma cos_eq_one_of_sin_eq_zero {θ : ℝ} (hsin : Real.sin θ = 0) (hcos : Real.cos θ = 1) :
    ∃ j : ℤ, θ = (j : ℝ) * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hcosk : Real.cos ((k : ℝ) * Real.pi) = 1 := by rw [hk]; exact hcos
  rw [Real.cos_int_mul_pi] at hcosk
  have heven : Even k := by
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    have hneg : (-1 : ℝ) ^ k = -1 := hodd.neg_one_zpow
    linarith
  rcases heven with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  rw [← hk, hj]; push_cast; ring

lemma mabkH_same_sign_le (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N) {u₀ u : ℝ}
    (hu₀_mem : u₀ ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4))
    (hu_mem : u ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4))
    (hsign : 0 ≤ u₀ * u) (hle : |u₀| ≤ |u|) :
    mabkH N u ≤ mabkH N u₀ ∧ (|u₀| < |u| → mabkH N u < mabkH N u₀) := by
  have hu0_le_pi4 : |u₀| ≤ Real.pi / 4 := abs_le.mpr hu₀_mem
  have hu_le_pi4 : |u| ≤ Real.pi / 4 := abs_le.mpr hu_mem
  have hK_odd : Odd (N + 1) := by rcases hNeven with ⟨m, rfl⟩; exact ⟨m, by omega⟩
  by_cases hu0z : u₀ = 0
  · subst hu0z
    have hH0 : mabkH N 0 = 1 := by
      unfold mabkH; rw [Real.cos_zero, Real.sin_zero, one_pow, zero_pow (by omega), mul_zero, add_zero]
    rw [hH0, abs_zero]
    have hanti := strictAntiOn_cos_pow_add_sin_pow (N + 1) (by omega)
    have hH_le_add : mabkH N u ≤ (Real.cos |u|) ^ (N + 1) + (Real.sin |u|) ^ (N + 1) := by
      unfold mabkH
      have hc : Real.cos u = Real.cos |u| := by
        rcases le_total 0 u with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, Real.cos_neg]
      have hs : mabkEta N * (Real.sin u) ^ (N + 1) ≤ (Real.sin |u|) ^ (N + 1) := by
        have habs : |mabkEta N * (Real.sin u) ^ (N + 1)| = |Real.sin u| ^ (N + 1) := by
          rw [abs_mul, abs_mabkEta, one_mul, abs_pow]
        have hsin_abs : |Real.sin u| = Real.sin |u| := by
          rcases le_total 0 u with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg
              (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [hu_mem.2, Real.pi_pos]))]
          · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos
              (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith [hu_mem.1, Real.pi_pos]))]
        have h1 := le_abs_self (mabkEta N * (Real.sin u) ^ (N + 1))
        rw [habs, hsin_abs] at h1; exact h1
      rw [hc]; linarith
    constructor
    · by_cases huz : u = 0
      · rw [huz, hH0]
      · have hlt := hanti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨abs_nonneg u, hu_le_pi4⟩ (abs_pos.mpr huz)
        simp only [Real.cos_zero, Real.sin_zero, one_pow, zero_pow (by omega : N + 1 ≠ 0), add_zero] at hlt
        linarith
    · intro hlt0
      have hlt := hanti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨abs_nonneg u, hu_le_pi4⟩ hlt0
      simp only [Real.cos_zero, Real.sin_zero, one_pow, zero_pow (by omega : N + 1 ≠ 0), add_zero] at hlt
      linarith
  · have hH_nonneg : ∀ x : ℝ, 0 ≤ x → mabkH N x = (Real.cos |x|) ^ (N + 1) + mabkEta N * (Real.sin |x|) ^ (N + 1) := by
      intro x hx; unfold mabkH; rw [abs_of_nonneg hx]
    have hH_nonpos : ∀ x : ℝ, x ≤ 0 → mabkH N x = (Real.cos |x|) ^ (N + 1) - mabkEta N * (Real.sin |x|) ^ (N + 1) := by
      intro x hx; unfold mabkH
      rw [abs_of_nonpos hx, Real.cos_neg, Real.sin_neg, hK_odd.neg_pow]; ring
    rcases lt_or_gt_of_ne hu0z with hu0_neg | hu0_pos
    · have hu_neg : u ≤ 0 := by nlinarith
      rw [hH_nonpos u hu_neg, hH_nonpos u₀ hu0_neg.le]
      rcases mabkEta_eq_one_or_neg_one N with hη | hη
      · simp only [hη, one_mul]
        have hanti := strictAntiOn_cos_pow_sub_sin_pow (N + 1) (by omega)
        refine ⟨?_, fun hlt => hanti ⟨abs_nonneg u₀, hu0_le_pi4⟩ ⟨abs_nonneg u, hu_le_pi4⟩ hlt⟩
        by_cases heq : |u₀| = |u|
        · rw [heq]
        · exact (hanti ⟨abs_nonneg u₀, hu0_le_pi4⟩ ⟨abs_nonneg u, hu_le_pi4⟩ (lt_of_le_of_ne hle heq)).le
      · simp only [hη, neg_mul, one_mul, sub_neg_eq_add]
        have hanti := strictAntiOn_cos_pow_add_sin_pow (N + 1) (by omega)
        refine ⟨?_, fun hlt => hanti ⟨abs_nonneg u₀, hu0_le_pi4⟩ ⟨abs_nonneg u, hu_le_pi4⟩ hlt⟩
        by_cases heq : |u₀| = |u|
        · rw [heq]
        · exact (hanti ⟨abs_nonneg u₀, hu0_le_pi4⟩ ⟨abs_nonneg u, hu_le_pi4⟩ (lt_of_le_of_ne hle heq)).le
    · have hu_pos : 0 ≤ u := by nlinarith
      rw [hH_nonneg u hu_pos, hH_nonneg u₀ hu0_pos.le]
      rcases mabkEta_eq_one_or_neg_one N with hη | hη
      · simp only [hη, one_mul]
        have hanti := strictAntiOn_cos_pow_add_sin_pow (N + 1) (by omega)
        refine ⟨?_, fun hlt => hanti ⟨abs_nonneg u₀, hu0_le_pi4⟩ ⟨abs_nonneg u, hu_le_pi4⟩ hlt⟩
        by_cases heq : |u₀| = |u|
        · rw [heq]
        · exact (hanti ⟨abs_nonneg u₀, hu0_le_pi4⟩ ⟨abs_nonneg u, hu_le_pi4⟩ (lt_of_le_of_ne hle heq)).le
      · simp only [hη, neg_mul, one_mul, ← sub_eq_add_neg]
        have hanti := strictAntiOn_cos_pow_sub_sin_pow (N + 1) (by omega)
        refine ⟨?_, fun hlt => hanti ⟨abs_nonneg u₀, hu0_le_pi4⟩ ⟨abs_nonneg u, hu_le_pi4⟩ hlt⟩
        by_cases heq : |u₀| = |u|
        · rw [heq]
        · exact (hanti ⟨abs_nonneg u₀, hu0_le_pi4⟩ ⟨abs_nonneg u, hu_le_pi4⟩ (lt_of_le_of_ne hle heq)).le

lemma opposite_side_mabkH_le_closed (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {ψ u : ℝ} (hψ0 : 0 ≤ ψ) (hψpi : ψ ≤ Real.pi)
    (hN2_ok : N = 2 → Real.pi / 4 < ψ)
    (hu_lo : -(Real.pi / 4) < u) (hu_hi : u < Real.pi / 4)
    (hgap : |mabkU N ψ| + Real.pi / (2 * ((N + 1 : ℕ) : ℝ)) ≤ |u|) :
    mabkH N u ≤ mabkH N (mabkU N ψ) ∧ (0 < ψ → ψ < Real.pi → mabkH N u < mabkH N (mabkU N ψ)) := by
  by_cases hψint : 0 < ψ ∧ ψ < Real.pi
  · have hlt := opposite_side_mabkH_lt N hNeven hN hψint.1 hψint.2 hN2_ok hu_lo hu_hi hgap
    exact ⟨hlt.le, fun _ _ => hlt⟩
  · have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hle : mabkH N u ≤ mabkH N (mabkU N ψ) := by
      rcases lt_or_eq_of_le hψ0 with hgt0 | rfl
      · have hψeq : ψ = Real.pi := by
          rcases lt_or_eq_of_le hψpi with hltpi | heq
          · exact absurd ⟨hgt0, hltpi⟩ hψint
          · exact heq
        subst hψeq
        by_contra hgt; push Not at hgt
        have hcont : ContinuousAt (fun t => mabkH N (mabkU N t)) Real.pi := by
          unfold mabkH mabkU; fun_prop
        obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont
          ((mabkH N u - mabkH N (mabkU N Real.pi)) / 2) (by linarith)
        set ψ' := Real.pi - min (δ / 2) (Real.pi / 4)
        have hmin_pos : 0 < min (δ / 2) (Real.pi / 4) := lt_min (by positivity) (by positivity)
        have hψ'0 : 0 < ψ' := by dsimp only [ψ']; linarith [min_le_right (δ / 2) (Real.pi / 4), Real.pi_pos]
        have hψ'pi : ψ' < Real.pi := by dsimp only [ψ']; linarith
        have hψ'_gt_pi4 : Real.pi / 4 < ψ' := by
          dsimp only [ψ']; linarith [min_le_right (δ / 2) (Real.pi / 4), Real.pi_pos]
        have hu'_le : |mabkU N ψ'| ≤ |mabkU N Real.pi| := by
          unfold mabkU
          have h1 : 0 ≤ (ψ' - Real.pi / 4) / ((N + 1 : ℕ) : ℝ) :=
            div_nonneg (by linarith) hK_pos.le
          have h2 : 0 ≤ (Real.pi - Real.pi / 4) / ((N + 1 : ℕ) : ℝ) :=
            div_nonneg (by linarith [Real.pi_pos]) hK_pos.le
          rw [abs_of_nonneg h1, abs_of_nonneg h2, div_le_div_iff_of_pos_right hK_pos]
          dsimp only [ψ']; linarith
        have hlt' := opposite_side_mabkH_lt N hNeven hN hψ'0 hψ'pi (fun _ => hψ'_gt_pi4) hu_lo hu_hi (by linarith)
        have hdist : dist ψ' Real.pi < δ := by
          rw [Real.dist_eq, show ψ' - Real.pi = -min (δ / 2) (Real.pi / 4) by dsimp only [ψ']; ring,
            abs_neg, abs_of_pos hmin_pos]
          linarith [min_le_left (δ / 2) (Real.pi / 4)]
        have hclose := hδ hdist
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).2]
      · have hNne2 : N ≠ 2 := by intro h2; linarith [hN2_ok h2, Real.pi_pos]
        by_contra hgt; push Not at hgt
        have hcont : ContinuousAt (fun t => mabkH N (mabkU N t)) 0 := by
          unfold mabkH mabkU; fun_prop
        obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont
          ((mabkH N u - mabkH N (mabkU N 0)) / 2) (by linarith)
        set ψ' := min (δ / 2) (Real.pi / 8)
        have hψ'0 : 0 < ψ' := lt_min (by positivity) (by positivity)
        have hψ'pi : ψ' < Real.pi := by linarith [min_le_right (δ / 2) (Real.pi / 8), Real.pi_pos]
        have hu'_le : |mabkU N ψ'| ≤ |mabkU N 0| := by
          unfold mabkU
          have h1 : (ψ' - Real.pi / 4) / ((N + 1 : ℕ) : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by dsimp only [ψ']; linarith [min_le_right (δ / 2) (Real.pi / 8), Real.pi_pos]) hK_pos.le
          have h2 : (0 - Real.pi / 4) / ((N + 1 : ℕ) : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hK_pos.le
          rw [abs_of_nonpos h1, abs_of_nonpos h2, ← neg_div, ← neg_div, div_le_div_iff_of_pos_right hK_pos]
          linarith [hψ'0]
        have hlt' := opposite_side_mabkH_lt N hNeven hN hψ'0 hψ'pi (fun h => absurd h hNne2) hu_lo hu_hi (by linarith)
        have hdist : dist ψ' 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hψ'0]
          linarith [min_le_left (δ / 2) (Real.pi / 8)]
        have hclose := hδ hdist
        rw [Real.dist_eq] at hclose
        linarith [(abs_lt.mp hclose).2]
    exact ⟨hle, fun h1 h2 => absurd ⟨h1, h2⟩ hψint⟩

lemma directional_support_crit_bound (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψpi : ψ ≤ Real.pi)
    (sgn : Bool) {u : ℝ} (hu_lo : -(Real.pi / 4) < u) (hu_hi : u < Real.pi / 4)
    (hsin0 : Real.sin (mabkV N u - (if sgn then ψ else -ψ)) = 0) :
    projF N (if sgn then ψ else -ψ) u ≤ mabkH N (mabkU N ψ) ∧
    (0 < ψ → ψ < Real.pi → (sgn = false ∨ u ≠ mabkU N ψ) →
      projF N (if sgn then ψ else -ψ) u < mabkH N (mabkU N ψ)) := by
  set u₀ := mabkU N ψ
  have hK_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hu₀_mem : u₀ ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4) := by
    dsimp only [u₀, mabkU]
    have hK3 : (3 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ N + 1 by omega)
    constructor
    · rw [le_div_iff₀ hK_pos]; nlinarith [Real.pi_pos]
    · rw [div_le_iff₀ hK_pos]; nlinarith [Real.pi_pos]
  have hH_u_pos : 0 < mabkH N u := mabkH_pos_on_Ioo N hu_lo hu_hi
  have hH_u0_pos : 0 < mabkH N u₀ := by
    have h1 := (endpoint_le_mabkH_u0 N hNeven hN hψ0 hψpi).1
    have h2 : 0 < (mabkS N)⁻¹ := inv_pos.mpr (mabkS_pos N)
    linarith
  have hcos_sq : (Real.cos (mabkV N u - (if sgn then ψ else -ψ))) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (mabkV N u - (if sgn then ψ else -ψ))
    nlinarith
  rcases sq_eq_one_iff.mp hcos_sq with hcos1 | hcosneg1
  · have hproj : projF N (if sgn then ψ else -ψ) u = mabkH N u := by
      rw [projF_eq_real, hcos1, hsin0]; ring
    rw [hproj]
    obtain ⟨j, hj⟩ := cos_eq_one_of_sin_eq_zero hsin0 hcos1
    have hKu : ((N + 1 : ℕ) : ℝ) * u = (if sgn then ψ else -ψ) - Real.pi / 4 + 2 * (j : ℝ) * Real.pi := by
      unfold mabkV at hj; linarith
    have hKu0 : ((N + 1 : ℕ) : ℝ) * u₀ = ψ - Real.pi / 4 := by
      dsimp only [u₀, mabkU]; field_simp [hK_pos.ne']
    have hKu0_abs : |((N + 1 : ℕ) : ℝ) * u₀| ≤ 3 * Real.pi / 4 := by
      rw [hKu0, abs_le]; constructor <;> linarith [Real.pi_pos]
    have hKu_lt_Kpi4 : |((N + 1 : ℕ) : ℝ) * u| < ((N + 1 : ℕ) : ℝ) * (Real.pi / 4) := by
      rw [abs_mul, abs_of_pos hK_pos]
      exact mul_lt_mul_of_pos_left (abs_lt.mpr ⟨hu_lo, hu_hi⟩) hK_pos
    have hgap_from_K : (N = 2 → Real.pi / 4 < ψ) →
        |((N + 1 : ℕ) : ℝ) * u₀| + Real.pi / 2 ≤ |((N + 1 : ℕ) : ℝ) * u| →
        mabkH N u ≤ mabkH N u₀ ∧ (0 < ψ → ψ < Real.pi → mabkH N u < mabkH N u₀) := by
      intro hN2_ok hgapK
      rw [abs_mul, abs_mul, abs_of_pos hK_pos] at hgapK
      have hgap : |u₀| + Real.pi / (2 * ((N + 1 : ℕ) : ℝ)) ≤ |u| := by
        have hEq : ((N + 1 : ℕ) : ℝ) * (|u₀| + Real.pi / (2 * ((N + 1 : ℕ) : ℝ))) =
            ((N + 1 : ℕ) : ℝ) * |u₀| + Real.pi / 2 := by field_simp [hK_pos.ne']
        exact le_of_mul_le_mul_left (by linarith) hK_pos
      exact opposite_side_mabkH_le_closed N hNeven hN hψ0 hψpi hN2_ok hu_lo hu_hi hgap
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte] at hKu
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at hKu
        by_cases hψpi4 : Real.pi / 4 < ψ
        · have hgapK : |((N + 1 : ℕ) : ℝ) * u₀| + Real.pi / 2 ≤ |((N + 1 : ℕ) : ℝ) * u| := by
            rw [hKu0, hKu, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith [Real.pi_pos])]
            linarith
          have hres := hgap_from_K (fun _ => hψpi4) hgapK
          exact ⟨hres.1, fun h1 h2 _ => hres.2 h1 h2⟩
        · push Not at hψpi4
          have hsign : 0 ≤ u₀ * u := by
            have hu0n : u₀ ≤ 0 := by nlinarith
            have hun : u < 0 := by nlinarith [Real.pi_pos]
            nlinarith
          have hle : |u₀| ≤ |u| := by
            have h1 : |((N + 1 : ℕ) : ℝ) * u₀| ≤ |((N + 1 : ℕ) : ℝ) * u| := by
              rw [hKu0, hKu, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [Real.pi_pos])]
              linarith
            rw [abs_mul, abs_mul, abs_of_pos hK_pos] at h1
            exact le_of_mul_le_mul_left h1 hK_pos
          have hres := mabkH_same_sign_le N hNeven hN hu₀_mem ⟨hu_lo.le, hu_hi.le⟩ hsign hle
          refine ⟨hres.1, fun hψpos _ _ => hres.2 ?_⟩
          have h1 : |((N + 1 : ℕ) : ℝ) * u₀| < |((N + 1 : ℕ) : ℝ) * u| := by
            rw [hKu0, hKu, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [Real.pi_pos])]
            linarith
          rw [abs_mul, abs_mul, abs_of_pos hK_pos] at h1
          exact lt_of_mul_lt_mul_left h1 hK_pos.le
      · by_cases hj1 : j = 1
        · subst hj1
          simp only [Int.cast_one, mul_one] at hKu
          by_cases hψpi4 : Real.pi / 4 ≤ ψ
          · have hsign : 0 ≤ u₀ * u := by
              have hu0p : 0 ≤ u₀ := by nlinarith
              have hup : 0 ≤ u := by nlinarith [Real.pi_pos]
              nlinarith
            have hle : |u₀| ≤ |u| := by
              have h1 : |((N + 1 : ℕ) : ℝ) * u₀| ≤ |((N + 1 : ℕ) : ℝ) * u| := by
                rw [hKu0, hKu, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [Real.pi_pos])]
                linarith
              rw [abs_mul, abs_mul, abs_of_pos hK_pos] at h1
              exact le_of_mul_le_mul_left h1 hK_pos
            have hres := mabkH_same_sign_le N hNeven hN hu₀_mem ⟨hu_lo.le, hu_hi.le⟩ hsign hle
            refine ⟨hres.1, fun _ hψlt _ => hres.2 ?_⟩
            have h1 : |((N + 1 : ℕ) : ℝ) * u₀| < |((N + 1 : ℕ) : ℝ) * u| := by
              rw [hKu0, hKu, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [Real.pi_pos])]
              linarith
            rw [abs_mul, abs_mul, abs_of_pos hK_pos] at h1
            exact lt_of_mul_lt_mul_left h1 hK_pos.le
          · push Not at hψpi4
            have hNne2 : N ≠ 2 := by
              intro h2; subst h2
              have h3u : 3 * u = 7 * Real.pi / 4 - ψ := by
                have := hKu; push_cast at this; linarith
              linarith [Real.pi_pos]
            have hgapK : |((N + 1 : ℕ) : ℝ) * u₀| + Real.pi / 2 ≤ |((N + 1 : ℕ) : ℝ) * u| := by
              rw [hKu0, hKu, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith [Real.pi_pos])]
              linarith [Real.pi_pos]
            have hres := hgap_from_K (fun h => absurd h hNne2) hgapK
            exact ⟨hres.1, fun h1 h2 _ => hres.2 h1 h2⟩
        · have hKu_ge : 9 * Real.pi / 4 ≤ |((N + 1 : ℕ) : ℝ) * u| := by
            have hjcase : (2 : ℤ) ≤ j ∨ j ≤ -1 := by omega
            rcases hjcase with hj2 | hjm1
            · have hjr : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
              have hpos : 11 * Real.pi / 4 ≤ ((N + 1 : ℕ) : ℝ) * u := by rw [hKu]; nlinarith [Real.pi_pos]
              rw [abs_of_nonneg (by linarith [Real.pi_pos])]; linarith [Real.pi_pos]
            · have hjr : (j : ℝ) ≤ -1 := by exact_mod_cast hjm1
              have hneg : ((N + 1 : ℕ) : ℝ) * u ≤ -(9 * Real.pi / 4) := by rw [hKu]; nlinarith [Real.pi_pos]
              rw [abs_of_nonpos (by linarith [Real.pi_pos])]; linarith [Real.pi_pos]
          have hNne2 : N ≠ 2 := by
            intro h2; subst h2; push_cast at hKu_lt_Kpi4; linarith [Real.pi_pos]
          have hres := hgap_from_K (fun h => absurd h hNne2) (by linarith [Real.pi_pos])
          exact ⟨hres.1, fun h1 h2 _ => hres.2 h1 h2⟩
    · simp only [↓reduceIte] at hKu
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at hKu
        have hueq : u = u₀ := mul_left_cancel₀ hK_pos.ne' (by linarith)
        subst hueq
        exact ⟨le_rfl, fun _ _ hne => absurd rfl (hne.resolve_left (by simp))⟩
      · have hKu_ge : 5 * Real.pi / 4 ≤ |((N + 1 : ℕ) : ℝ) * u| := by
          have hjcase : (1 : ℤ) ≤ j ∨ j ≤ -1 := by omega
          rcases hjcase with hj1 | hjm1
          · have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
            have hpos : 7 * Real.pi / 4 ≤ ((N + 1 : ℕ) : ℝ) * u := by rw [hKu]; nlinarith [Real.pi_pos]
            rw [abs_of_nonneg (by linarith [Real.pi_pos])]; linarith [Real.pi_pos]
          · have hjr : (j : ℝ) ≤ -1 := by exact_mod_cast hjm1
            have hneg : ((N + 1 : ℕ) : ℝ) * u ≤ -(5 * Real.pi / 4) := by rw [hKu]; nlinarith [Real.pi_pos]
            rw [abs_of_nonpos (by linarith [Real.pi_pos])]; linarith [Real.pi_pos]
        have hNne2 : N ≠ 2 := by
          intro h2; subst h2; push_cast at hKu_lt_Kpi4; linarith [Real.pi_pos]
        have hres := hgap_from_K (fun h => absurd h hNne2) (by linarith [Real.pi_pos])
        exact ⟨hres.1, fun h1 h2 _ => hres.2 h1 h2⟩
  · have hproj : projF N (if sgn then ψ else -ψ) u = -mabkH N u := by
      rw [projF_eq_real, hcosneg1, hsin0]; ring
    rw [hproj]
    exact ⟨by linarith, fun _ _ _ => by linarith⟩

lemma directional_support_branch (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψpi : ψ ≤ Real.pi) (sgn : Bool) :
    (∀ u ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4),
      projF N (if sgn then ψ else -ψ) u ≤ mabkH N (mabkU N ψ)) ∧
    (0 < ψ → ψ < Real.pi →
      ∀ u ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4),
        (sgn = false ∨ u ≠ mabkU N ψ) →
        projF N (if sgn then ψ else -ψ) u < mabkH N (mabkU N ψ)) := by
  set ψ' := if sgn then ψ else -ψ
  have hproj_norm : ∀ u, projF N ψ' u ≤ ‖mabkFcurve N u‖ := fun u => by
    unfold projF
    calc
      (Complex.exp (-(Complex.I * (ψ' : ℂ))) * mabkFcurve N u).re
        ≤ ‖Complex.exp (-(Complex.I * (ψ' : ℂ))) * mabkFcurve N u‖ := Complex.re_le_norm _
      _ = ‖Complex.exp (-(Complex.I * (ψ' : ℂ)))‖ * ‖mabkFcurve N u‖ := norm_mul _ _
      _ = ‖mabkFcurve N u‖ := by
          have h1 : -(Complex.I * (ψ' : ℂ)) = ((-ψ' : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [h1, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsin_zero_of_localMax : ∀ u, -(Real.pi / 4) < u → u < Real.pi / 4 →
      IsLocalMax (projF N ψ') u → Real.sin (mabkV N u - ψ') = 0 := by
    intro u hlo hhi hloc
    have hd0 : deriv (projF N ψ') u = 0 := hloc.deriv_eq_zero
    rw [(hasDerivAt_projF N (by omega) ψ' u).deriv] at hd0
    have hfac_pos : 0 < (Real.cos u) ^ (N - 1) + mabkEta N * (Real.sin u) ^ (N - 1) := by
      have hlt := abs_sin_lt_cos_of_mem_Ioo hlo hhi
      have hpow : |Real.sin u| ^ (N - 1) < (Real.cos u) ^ (N - 1) :=
        pow_lt_pow_left₀ hlt (abs_nonneg _) (by omega)
      have habs : |mabkEta N * (Real.sin u) ^ (N - 1)| = |Real.sin u| ^ (N - 1) := by
        rw [abs_mul, abs_mabkEta, one_mul, abs_pow]
      have hle := neg_le_abs (mabkEta N * (Real.sin u) ^ (N - 1))
      linarith
    have hNne : (-(N : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      linarith
    have h1 := (mul_eq_zero.mp hd0).resolve_right hfac_pos.ne'
    exact (mul_eq_zero.mp h1).resolve_left hNne
  have hcont : Continuous (projF N ψ') := by
    have heq : projF N ψ' = fun t =>
        Real.cos (mabkV N t - ψ') * mabkH N t + Real.sin (mabkV N t - ψ') * mabkD N t :=
      funext fun t => projF_eq_real N ψ' t
    rw [heq]; unfold mabkV mabkH mabkD; fun_prop
  have hne : (Set.Icc (-(Real.pi / 4)) (Real.pi / 4)).Nonempty :=
    ⟨0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨umax, humax_mem, humax_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  have hmax_le : projF N ψ' umax ≤ mabkH N (mabkU N ψ) := by
    by_cases hend : umax = -(Real.pi / 4) ∨ umax = Real.pi / 4
    · have hle1 := hproj_norm umax
      rw [norm_mabkFcurve_endpoint N hNeven hN hend.symm] at hle1
      exact hle1.trans (endpoint_le_mabkH_u0 N hNeven hN hψ0 hψpi).1
    · push Not at hend
      have hlo : -(Real.pi / 4) < umax := lt_of_le_of_ne humax_mem.1 (Ne.symm hend.1)
      have hhi : umax < Real.pi / 4 := lt_of_le_of_ne humax_mem.2 hend.2
      have hsin0 := hsin_zero_of_localMax umax hlo hhi (humax_max.isLocalMax (Icc_mem_nhds hlo hhi))
      exact (directional_support_crit_bound N hNeven hN hψ0 hψpi sgn hlo hhi hsin0).1
  refine ⟨fun u hu => (humax_max hu).trans hmax_le, ?_⟩
  intro hψpos hψlt u hu hcond
  by_contra hge; push Not at hge
  have hu_eq : projF N ψ' u = mabkH N (mabkU N ψ) := le_antisymm ((humax_max hu).trans hmax_le) hge
  by_cases hend : u = -(Real.pi / 4) ∨ u = Real.pi / 4
  · have hle1 := hproj_norm u
    rw [norm_mabkFcurve_endpoint N hNeven hN hend.symm] at hle1
    have hlt := (endpoint_le_mabkH_u0 N hNeven hN hψ0 hψpi).2 hψpos hψlt
    linarith
  · push Not at hend
    have hlo : -(Real.pi / 4) < u := lt_of_le_of_ne hu.1 (Ne.symm hend.1)
    have hhi : u < Real.pi / 4 := lt_of_le_of_ne hu.2 hend.2
    have hu_max : IsMaxOn (projF N ψ') (Set.Icc (-(Real.pi / 4)) (Real.pi / 4)) u := fun x hx => by
      rw [hu_eq]; exact (humax_max hx).trans hmax_le
    have hsin0 := hsin_zero_of_localMax u hlo hhi (hu_max.isLocalMax (Icc_mem_nhds hlo hhi))
    have hlt := (directional_support_crit_bound N hNeven hN hψ0 hψpi sgn hlo hhi hsin0).2 hψpos hψlt hcond
    linarith

/-- Directional support function of `Γ_N` (Proposition 3.1 / Lemma 4):
for every `ψ ∈ [0, π]` and every `u ∈ [-π/4, π/4]`, both `Re(e^{-i ψ} f(u))`
and `Re(e^{-i ψ} conj(f(u)))` are bounded by `H((ψ - π/4) / K)`, with strict
uniqueness of `f(u₀)` for every interior direction `ψ ∈ (0, π)`. -/
theorem directional_support_le (N : ℕ) (hNeven : Even N) (hN : 2 ≤ N)
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (hψpi : ψ ≤ Real.pi) :
    (∀ u ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4),
      projF N ψ u ≤ mabkH N (mabkU N ψ) ∧
      projF N (-ψ) u ≤ mabkH N (mabkU N ψ)) ∧
    (0 < ψ → ψ < Real.pi →
      ∀ u ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4),
        (u ≠ mabkU N ψ → projF N ψ u < mabkH N (mabkU N ψ)) ∧
        projF N (-ψ) u < mabkH N (mabkU N ψ)) := by
  have ht := directional_support_branch N hNeven hN hψ0 hψpi true
  have hf := directional_support_branch N hNeven hN hψ0 hψpi false
  simp only [↓reduceIte, Bool.false_eq_true] at ht hf
  refine ⟨fun u hu => ⟨ht.1 u hu, hf.1 u hu⟩, ?_⟩
  intro hψpos hψlt u hu
  exact ⟨fun hne => ht.2 hψpos hψlt u hu (Or.inr hne), hf.2 hψpos hψlt u hu (Or.inl trivial)⟩

end WooltortonMabk
