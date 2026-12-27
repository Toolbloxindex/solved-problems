module

public import CrampeVinetZaimi.BlockStructure
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Theorem 2 (Quantum Askey-Wilson Counterexamples at Real `q > 1`) and `j = 7/2` Separation

This file proves:
1. **Theorem 2 (`crampe_vinet_zaimi_theorem_2`)**: For every integer `m ≥ 3`, there exists a
   positive real parameter `q > 1` (hence a non-root of unity in `ℂˣ`) at which the literal
   Definition 4.2 block quotient `AWBlock ℂ q (2*m+1) (2*m+1) (2*m+1) (2*m+1)` admits an explicit
   1-dimensional character `A = B = D = D' = chi q (2*m+2)`, while the centralizer block is
   `Mat_{2m+2}(ℂ)`. Consequently, the canonical Casimir homomorphism `φ_aw_block` is NOT injective
   and `(2*m + 2)^2 < Module.finrank ℂ (AWBlock ℂ q (2*m+1) (2*m+1) (2*m+1) (2*m+1))`.
   We also verify the exact Casimir discrepancy identity
   `4 * (Ω - ω_k) = -(X - T)^2 * (X^2 - 4) ≠ 0`, explaining why omitting `(4.17)` is essential.
2. **Theorem 4 Part 2 (`crampe_vinet_zaimi_separation_j72`)**: For three spin-`7/2` factors
   (`tj₁ = tj₂ = tj₃ = 7`, `m = 3`), there exists a positive real `q ∈ (6531/5000, 130621/100000)`
   at which **Conjecture 4.1 HOLDS** (`AWFull ℂ q 7 7 7 ≃ₐ[ℂ] ∀ k, Mat_{d_k}(ℂ)`) while
   **Conjecture 4.2 FAILS** (`¬ Function.Injective (φ_aw_block ... 7 7 7 7)`).
-/

open scoped BigOperators
open Polynomial

namespace CrampeVinetZaimi

open AlgebraCore

/-! ## 1. Positive Real Parameters as Complex Non-Roots of Unity -/

section RealParameters

/-- Embed a real `q > 1` as a unit in `ℂˣ`. -/
noncomputable def realUnits {q : ℝ} (hq : 1 < q) : ℂˣ :=
  Units.mk0 (q : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one hq)))

@[simp]
theorem realUnits_val {q : ℝ} (hq : 1 < q) : ((realUnits hq : ℂˣ) : ℂ) = (q : ℂ) := rfl

/-- Every real `q > 1` is a non-root of unity in `ℂˣ`. -/
theorem notRootOfUnity_realUnits {q : ℝ} (hq : 1 < q) : NotRootOfUnity (realUnits hq) := by
  intro k hk heq
  have h1 : ((q ^ k : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    simpa [realUnits, Complex.ofReal_pow] using heq
  have h2 : q ^ k = 1 := Complex.ofReal_injective h1
  have hgt : 1 < q ^ k := one_lt_pow₀ hq (Nat.ne_of_gt hk)
  linarith

/-- Real Askey-Wilson character `chiR q n = q^(n+1) + q^(-(n+1))`. -/
noncomputable def chiR (q : ℝ) (n : ℕ) : ℝ :=
  q ^ (n + 1) + (q ^ (n + 1))⁻¹

theorem chi_realUnits {q : ℝ} (hq : 1 < q) (n : ℕ) :
    chi (realUnits hq) n = ((chiR q n : ℝ) : ℂ) := by
  simp only [chi, mu, realUnits_val, chiR, Complex.ofReal_add, Complex.ofReal_inv,
    Complex.ofReal_pow, zpow_neg]
  have heq : (((n : ℤ) + 1)) = ((n + 1 : ℕ) : ℤ) := by omega
  rw [heq, zpow_natCast]

theorem T_realUnits {q : ℝ} (hq : 1 < q) :
    T (realUnits hq) = ((chiR q 0 : ℝ) : ℂ) := by
  rw [T, chi_realUnits hq 0]

theorem chiR_mono {q₁ q₂ : ℝ} (h1 : 1 < q₁) (hle : q₁ ≤ q₂) (n : ℕ) :
    chiR q₁ n ≤ chiR q₂ n := by
  have hq1_pos : 0 < q₁ := by linarith
  have hq2_pos : 0 < q₂ := by linarith
  have hx1 : 1 ≤ q₁ ^ (n + 1) := one_le_pow₀ (le_of_lt h1)
  have hxy : q₁ ^ (n + 1) ≤ q₂ ^ (n + 1) := pow_le_pow_left₀ (le_of_lt hq1_pos) hle _
  have hx_pos : 0 < q₁ ^ (n + 1) := pow_pos hq1_pos _
  have hy_pos : 0 < q₂ ^ (n + 1) := pow_pos hq2_pos _
  have hprod : 1 ≤ q₁ ^ (n + 1) * q₂ ^ (n + 1) := by nlinarith
  have hdiff : chiR q₂ n - chiR q₁ n =
      (q₂ ^ (n + 1) - q₁ ^ (n + 1)) * (1 - (q₁ ^ (n + 1) * q₂ ^ (n + 1))⁻¹) := by
    simp only [chiR]; field_simp [ne_of_gt hx_pos, ne_of_gt hy_pos]; ring
  have hinv_le : (q₁ ^ (n + 1) * q₂ ^ (n + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hprod
  have hnonneg : 0 ≤ chiR q₂ n - chiR q₁ n := by
    rw [hdiff]; exact mul_nonneg (by linarith) (by linarith)
  linarith

theorem chiR_gt_two {q : ℝ} (hq : 1 < q) (n : ℕ) : 2 < chiR q n := by
  have hgt : 1 < q ^ (n + 1) := one_lt_pow₀ hq (Nat.succ_ne_zero n)
  have hpos : 0 < q ^ (n + 1) := by linarith
  have hsq : 0 < (q ^ (n + 1) - 1) ^ 2 / q ^ (n + 1) :=
    div_pos (sq_pos_of_pos (by linarith)) hpos
  have hid : chiR q n - 2 = (q ^ (n + 1) - 1) ^ 2 / q ^ (n + 1) := by
    simp only [chiR]; field_simp [ne_of_gt hpos]; ring
  linarith

end RealParameters

/-! ## 2. Analytic Root Existence and 1D Characters for All `m ≥ 3` (Theorem 2) -/

section QuantumCounterexampleFamily

/-- The scalar character equation `F_m(q) = chi_{2m+2}(q)^2 + T(q)*chi_{2m+2}(q) - 2*chi_{2m+1}(q)^2`. -/
noncomputable def awCharFunc (m : ℕ) (q : ℝ) : ℝ :=
  chiR q (2 * m + 2) ^ 2 + chiR q 0 * chiR q (2 * m + 2) - 2 * chiR q (2 * m + 1) ^ 2

theorem chiR_continuousOn (n : ℕ) : ContinuousOn (fun q : ℝ => chiR q n) (Set.Ici 1) := by
  unfold chiR
  refine ContinuousOn.add (continuous_pow (n + 1)).continuousOn ?_
  exact ContinuousOn.inv₀ (continuous_pow (n + 1)).continuousOn fun x hx =>
    pow_ne_zero _ (by have : (1 : ℝ) ≤ x := hx; linarith)

theorem awCharFunc_continuousOn (m : ℕ) : ContinuousOn (awCharFunc m) (Set.Ici 1) := by
  unfold awCharFunc
  exact (((chiR_continuousOn (2 * m + 2)).pow 2).add
    ((chiR_continuousOn 0).mul (chiR_continuousOn (2 * m + 2)))).sub
    (continuousOn_const.mul ((chiR_continuousOn (2 * m + 1)).pow 2))

/-- Elementary Taylor bound for `(exp u + exp (-u)) / 2` on `0 ≤ u ≤ 1` directly from
`Real.exp_bound` at order `n = 4`. -/
private theorem abs_cosh_sub_quad_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |(Real.exp u + Real.exp (-u)) / 2 - (1 + u ^ 2 / 2)| ≤ (5 / 96 : ℝ) * u ^ 4 := by
  have h1 : |u| ≤ 1 := by rw [abs_of_nonneg hu0]; exact hu1
  have h2 : |-u| ≤ 1 := by rw [abs_neg, abs_of_nonneg hu0]; exact hu1
  have hb1 := Real.exp_bound h1 (n := 4) (by decide)
  have hb2 := Real.exp_bound h2 (n := 4) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.succ_eq_add_one, Nat.cast_ofNat, pow_zero, pow_one, zero_add] at hb1 hb2
  rw [abs_of_nonneg hu0] at hb1
  rw [abs_neg, abs_of_nonneg hu0] at hb2
  have hnorm1 : |Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)| ≤ (5 / 96 : ℝ) * u ^ 4 := by
    have heq1 : (1 : ℝ) + u + u ^ 2 / 2 + u ^ 3 / 6 =
        1 / ((1 : ℕ) : ℝ) + u / ((1 * 1 : ℕ) : ℝ) +
          u ^ 2 / (((1 + 1) * (1 * 1) : ℕ) : ℝ) +
          u ^ 3 / (((2 + 1) * ((1 + 1) * (1 * 1)) : ℕ) : ℝ) := by norm_num
    have heq2 : (5 / 96 : ℝ) * u ^ 4 =
        u ^ 4 * (((4 + 1 : ℕ) : ℝ) / (((3 + 1) * ((2 + 1) * ((1 + 1) * (1 * 1))) : ℕ) * 4)) := by
      norm_num; ring
    rw [heq1, heq2]; exact hb1
  have hnorm2 : |Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)| ≤ (5 / 96 : ℝ) * u ^ 4 := by
    have heq1 : (1 : ℝ) - u + u ^ 2 / 2 - u ^ 3 / 6 =
        1 / ((1 : ℕ) : ℝ) + (-u) / ((1 * 1 : ℕ) : ℝ) +
          (-u) ^ 2 / (((1 + 1) * (1 * 1) : ℕ) : ℝ) +
          (-u) ^ 3 / (((2 + 1) * ((1 + 1) * (1 * 1)) : ℕ) : ℝ) := by norm_num; ring
    have heq2 : (5 / 96 : ℝ) * u ^ 4 =
        u ^ 4 * (((4 + 1 : ℕ) : ℝ) / (((3 + 1) * ((2 + 1) * ((1 + 1) * (1 * 1))) : ℕ) * 4)) := by
      norm_num; ring
    rw [heq1, heq2]; exact hb2
  have havg : (Real.exp u + Real.exp (-u)) / 2 - (1 + u ^ 2 / 2) =
      ((Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)) +
        (Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6))) / 2 := by ring
  rw [havg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_add_le (Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6))
    (Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6))
  linarith

/-- For every `m ≥ 3`, `F_m(exp (1 / (20 * m))) < 0`. -/
theorem awCharFunc_neg_at_exp {m : ℕ} (hm : 3 ≤ m) :
    awCharFunc m (Real.exp (1 / (20 * (m : ℝ)))) < 0 := by
  set h : ℝ := 1 / (20 * (m : ℝ))
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hh_pos : 0 < h := div_pos zero_lt_one (by linarith)
  -- Express `chiR (exp h) n` as `2 * c (n + 1)` where `c k = (exp (k*h) + exp (-(k*h))) / 2`.
  let c : ℕ → ℝ := fun k => (Real.exp ((k : ℝ) * h) + Real.exp (-((k : ℝ) * h))) / 2
  have hchi_c : ∀ n : ℕ, chiR (Real.exp h) n = 2 * c (n + 1) := by
    intro n
    simp only [chiR, c, ← Real.exp_natCast_mul, ← Real.exp_neg]
    ring_nf
  have hc_sq : ∀ k : ℕ, (2 * c k) ^ 2 = 2 * c (2 * k) + 2 := by
    intro k
    simp only [c, Nat.cast_mul, Nat.cast_ofNat]
    have e1 : Real.exp ((k : ℝ) * h) * Real.exp ((k : ℝ) * h) = Real.exp (2 * (k : ℝ) * h) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-((k : ℝ) * h)) * Real.exp (-((k : ℝ) * h)) =
        Real.exp (-(2 * (k : ℝ) * h)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp ((k : ℝ) * h) * Real.exp (-((k : ℝ) * h)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [e1, e2, e3]
  have hc_prod : ∀ k : ℕ, 1 ≤ k → 4 * c 1 * c k = 2 * c (k + 1) + 2 * c (k - 1) := by
    intro k hk
    simp only [c, Nat.cast_one, one_mul, Nat.cast_add, Nat.cast_sub hk]
    have e1 : Real.exp h * Real.exp ((k : ℝ) * h) = Real.exp (((k : ℝ) + 1) * h) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-h) * Real.exp (-((k : ℝ) * h)) = Real.exp (-(((k : ℝ) + 1) * h)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp h * Real.exp (-((k : ℝ) * h)) = Real.exp (-(((k : ℝ) - 1) * h)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e4 : Real.exp (-h) * Real.exp ((k : ℝ) * h) = Real.exp (((k : ℝ) - 1) * h) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [e1, e2, e3, e4]
  have hF_eq : awCharFunc m (Real.exp h) =
      2 * (c (4 * m + 6) + c (2 * m + 4) + c (2 * m + 2) - 2 * c (4 * m + 4) - 1) := by
    unfold awCharFunc
    rw [hchi_c (2 * m + 2), hchi_c 0, hchi_c (2 * m + 1), hc_sq (2 * m + 3), hc_sq (2 * m + 2)]
    have hp := hc_prod (2 * m + 3) (by omega)
    have h46 : 2 * (2 * m + 3) = 4 * m + 6 := by omega
    have h44 : 2 * (2 * m + 2) = 4 * m + 4 := by omega
    have h24 : 2 * m + 3 + 1 = 2 * m + 4 := by omega
    have h22 : 2 * m + 3 - 1 = 2 * m + 2 := by omega
    rw [h46, h44]
    rw [h24, h22] at hp
    linarith
  rw [hF_eq]
  -- Apply `abs_cosh_sub_quad_le` to `4m+6`, `2m+4`, `2m+2`, `4m+4`.
  have hbound : ∀ k : ℕ, (k : ℝ) ≤ 6 * (m : ℝ) →
      |c k - (1 + ((k : ℝ) * h) ^ 2 / 2)| ≤ (5 / 96 : ℝ) * ((k : ℝ) * h) ^ 4 := by
    intro k hk
    have hu0 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh_pos)
    have hu1 : (k : ℝ) * h ≤ 1 := by
      calc
        (k : ℝ) * h ≤ 6 * (m : ℝ) * (1 / (20 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hk (le_of_lt hh_pos)
        _ = 6 / 20 := by field_simp [ne_of_gt hm_pos]
        _ ≤ 1 := by norm_num
    exact abs_cosh_sub_quad_le hu0 hu1
  have b1 := (abs_sub_le_iff.mp (hbound (4 * m + 6) (by push_cast; linarith))).1
  have b2 := (abs_sub_le_iff.mp (hbound (2 * m + 4) (by push_cast; linarith))).1
  have b3 := (abs_sub_le_iff.mp (hbound (2 * m + 2) (by push_cast; linarith))).1
  have b4 := (abs_sub_le_iff.mp (hbound (4 * m + 4) (by push_cast; linarith))).2
  -- Bound each `((k : ℝ) * h) ^ 4` cleanly by `(6/20)^4`!
  have hle_6 : ∀ k : ℕ, (k : ℝ) ≤ 6 * (m : ℝ) → ((k : ℝ) * h) ^ 4 ≤ (3 / 10 : ℝ) ^ 4 := by
    intro k hk
    have h0 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh_pos)
    have h1 : (k : ℝ) * h ≤ 3 / 10 := by
      calc
        (k : ℝ) * h ≤ 6 * (m : ℝ) * (1 / (20 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hk (le_of_lt hh_pos)
        _ = 3 / 10 := by field_simp [ne_of_gt hm_pos]; ring
    exact pow_le_pow_left₀ h0 h1 4
  have p1 := hle_6 (4 * m + 6) (by push_cast; linarith)
  have p2 := hle_6 (2 * m + 4) (by push_cast; linarith)
  have p3 := hle_6 (2 * m + 2) (by push_cast; linarith)
  have p4 := hle_6 (4 * m + 4) (by push_cast; linarith)
  have hquad : (((4 * m + 6 : ℕ) : ℝ) * h) ^ 2 / 2 + (((2 * m + 4 : ℕ) : ℝ) * h) ^ 2 / 2 +
      (((2 * m + 2 : ℕ) : ℝ) * h) ^ 2 / 2 - 2 * ((((4 * m + 4 : ℕ) : ℝ) * h) ^ 2 / 2) =
      -4 * ((m : ℝ) ^ 2 - (m : ℝ) - 3) * h ^ 2 := by
    push_cast; ring
  have hm_quad : (m : ℝ) ^ 2 / 3 ≤ (m : ℝ) ^ 2 - (m : ℝ) - 3 := by nlinarith
  have hmh : (m : ℝ) ^ 2 * h ^ 2 = 1 / 400 := by
    simp only [h]; field_simp [ne_of_gt hm_pos]; ring
  have hquad_le : -4 * ((m : ℝ) ^ 2 - (m : ℝ) - 3) * h ^ 2 ≤ -(1 / 300 : ℝ) := by
    have h1 : (m : ℝ) ^ 2 / 3 * h ^ 2 ≤ ((m : ℝ) ^ 2 - (m : ℝ) - 3) * h ^ 2 :=
      mul_le_mul_of_nonneg_right hm_quad (sq_nonneg h)
    linarith [h1, hmh]
  -- Total `u^4` error is at most `5 * (5/96) * (3/10)^4 = 2025/960000 = 27/12800 < 1/300`!
  nlinarith [b1, b2, b3, b4, p1, p2, p3, p4, hquad, hquad_le]

/-- For every `m ≥ 3`, `0 < F_m(2)`. -/
theorem awCharFunc_pos_at_two (m : ℕ) : 0 < awCharFunc m 2 := by
  unfold awCharFunc chiR
  set A : ℝ := (2 : ℝ) ^ (2 * m + 2)
  have hA1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hA_pos : 0 < A := by linarith
  have h2A : (2 : ℝ) ^ (2 * m + 2 + 1) = 2 * A := by
    rw [pow_succ, mul_comm]
  have h0 : (2 : ℝ) ^ (0 + 1) + ((2 : ℝ) ^ (0 + 1))⁻¹ = 5 / 2 := by norm_num
  rw [h2A, h0]
  have hid : (2 * A + (2 * A)⁻¹) ^ 2 + 5 / 2 * (2 * A + (2 * A)⁻¹) - 2 * (A + A⁻¹) ^ 2 =
      (2 * A ^ 2 + 5 * A - 2) + (5 * A - 7) / (4 * A ^ 2) := by
    field_simp [ne_of_gt hA_pos]; ring
  rw [hid]
  have h1 : 5 ≤ 2 * A ^ 2 + 5 * A - 2 := by nlinarith
  have h2 : -2 ≤ (5 * A - 7) / (4 * A ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * A ^ 2)]
    nlinarith
  linarith

/-- Existence of a positive real root `q > 1` of `F_m(q) = 0` for every `m ≥ 3`. -/
theorem exists_aw_counterexample_param {m : ℕ} (hm : 3 ≤ m) :
    ∃ q : ℝ, 1 < q ∧ awCharFunc m q = 0 := by
  set a : ℝ := Real.exp (1 / (20 * (m : ℝ)))
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 < 1 / (20 * (m : ℝ)) := div_pos zero_lt_one (by linarith)
  have ha1 : 1 < a := Real.one_lt_exp_iff.mpr hpos
  have ha2 : a ≤ 2 := by
    have hle1 : 1 / (20 * (m : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hb := Real.exp_bound' (le_of_lt hpos) (by linarith : 1 / (20 * (m : ℝ)) ≤ 1)
      (n := 2) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_ofNat, pow_zero, pow_one, zero_add] at hb
    nlinarith
  have hcont : ContinuousOn (awCharFunc m) (Set.Icc a 2) :=
    (awCharFunc_continuousOn m).mono fun x hx => le_trans (le_of_lt ha1) hx.1
  have h0_mem : (0 : ℝ) ∈ Set.Icc (awCharFunc m a) (awCharFunc m 2) :=
    ⟨le_of_lt (awCharFunc_neg_at_exp hm), le_of_lt (awCharFunc_pos_at_two m)⟩
  obtain ⟨q, hq_mem, hq0⟩ := intermediate_value_Icc ha2 hcont h0_mem
  exact ⟨q, lt_of_lt_of_le ha1 hq_mem.1, hq0⟩

/-- Explicit 1-dimensional `K`-algebra character `AWBlock K q (2m+1) (2m+1) (2m+1) (2m+1) →ₐ[K] K`
whenever `chi q (2m+2)^2 + T q * chi q (2m+2) - 2 * chi q (2m+1)^2 = 0`. -/
noncomputable def awBlock_character {K : Type*} [Field K] {q : Kˣ} (hq : NotRootOfUnity q)
    (m : ℕ) (hroot : chi q (2 * m + 2) ^ 2 + T q * chi q (2 * m + 2) - 2 * chi q (2 * m + 1) ^ 2 = 0) :
    AWBlock K q (2 * m + 1) (2 * m + 1) (2 * m + 1) (2 * m + 1) →ₐ[K] K := by
  let tj : ℕ := 2 * m + 1
  let tx : ℕ := 2 * m + 2
  let X : K := chi q tx
  let f0 : FreeAlgebra K (Fin 4) →ₐ[K] K :=
    FreeAlgebra.lift K (fun _ : Fin 4 => X)
  have hf0_A : f0 (awGenA K) = X := by simp [f0, awGenA]
  have hf0_B : f0 (awGenB K) = X := by simp [f0, awGenB]
  have hf0_D : f0 (awGenD K) = X := by simp [f0, awGenD]
  have hf0_Dp : f0 (awGenDp K) = X := by simp [f0, awGenDp]
  have hrel : X + (Delta q)⁻¹ * ((q : K) * (X * X) - (q : K)⁻¹ * (X * X)) =
      (2 * chi q tj ^ 2) / T q := by
    have h1 : (q : K) * (X * X) - (q : K)⁻¹ * (X * X) = tq q * X ^ 2 := by rw [tq_eq]; ring
    rw [h1, Delta_eq_tq_mul_T]
    have hT : T q ≠ 0 := T_ne_zero hq
    have htq : tq q ≠ 0 := tq_ne_zero hq
    field_simp [hT, htq]
    linear_combination hroot
  have hA0 : awA0 q tj tj tj tj = 2 * chi q tj ^ 2 := by simp [awA0]; ring
  have hB0 : awB0 q tj tj tj tj = 2 * chi q tj ^ 2 := by simp [awB0]; ring
  have hC0 : awC0 q tj tj tj tj = 2 * chi q tj ^ 2 := by simp [awC0]; ring
  have hmemA : tx ∈ channelA tj tj tj tj := by
    rw [mem_channelA_iff]; simp only [lowA, highA, absDiff, tj, tx]; omega
  have hmemB : tx ∈ channelB tj tj tj tj := by
    rw [channelB, mem_channelA_iff]; simp only [lowA, highA, absDiff, tj, tx]; omega
  have hmemD : tx ∈ channelD tj tj tj tj := by
    rw [channelD, mem_channelA_iff]; simp only [lowA, highA, absDiff, tj, tx]; omega
  refine liftAlgHomSpan f0 ?_
  intro r hr
  simp only [relSetAWBlock, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [qComm, map_sub, map_add, map_mul, map_smul, map_one, hf0_A, hf0_B, hf0_D,
      smul_eq_mul, mul_one, tj, hA0, hrel, sub_self]
  · simp only [qComm, map_sub, map_add, map_mul, map_smul, map_one, hf0_A, hf0_B, hf0_D,
      smul_eq_mul, mul_one, tj, hB0, hrel, sub_self]
  · simp only [qComm, map_sub, map_add, map_mul, map_smul, map_one, hf0_A, hf0_B, hf0_D,
      smul_eq_mul, mul_one, tj, hC0, hrel, sub_self]
  · simp only [qComm, map_sub, map_add, map_mul, map_smul, map_one, hf0_A, hf0_B, hf0_Dp,
      smul_eq_mul, mul_one, tj, hC0, hrel, sub_self]
  · rw [← Polynomial.aeval_algHom_apply, hf0_A]
    simp only [splitPoly, Polynomial.aeval_def, Polynomial.eval₂_finsetProd,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact Finset.prod_eq_zero hmemA (sub_self _)
  · rw [← Polynomial.aeval_algHom_apply, hf0_B]
    simp only [splitPoly, Polynomial.aeval_def, Polynomial.eval₂_finsetProd,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact Finset.prod_eq_zero hmemB (sub_self _)
  · rw [← Polynomial.aeval_algHom_apply, hf0_D]
    simp only [splitPoly, Polynomial.aeval_def, Polynomial.eval₂_finsetProd,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact Finset.prod_eq_zero hmemD (sub_self _)
  · rw [← Polynomial.aeval_algHom_apply, hf0_Dp]
    simp only [splitPoly, Polynomial.aeval_def, Polynomial.eval₂_finsetProd,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact Finset.prod_eq_zero hmemD (sub_self _)

/-- Exact Casimir discrepancy on the scalar character (`RESULT.md`, Section 3):
`4 * (Ω(X,X,X) - ω_k) = -(X - T)^2 * (X^2 - 4)`. -/
theorem awBlock_character_casimir_discrepancy {K : Type*} [Field K] {q : Kˣ}
    (m : ℕ) (hroot : chi q (2 * m + 2) ^ 2 + T q * chi q (2 * m + 2) - 2 * chi q (2 * m + 1) ^ 2 = 0) :
    let tj := 2 * m + 1
    let X := chi q (2 * m + 2)
    4 * (awOmega q (awA0 q tj tj tj tj) (awB0 q tj tj tj tj) (awC0 q tj tj tj tj) X X X -
      awOmegaVal q tj tj tj tj) = -(X - T q) ^ 2 * (X ^ 2 - 4) := by
  dsimp only
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have h2s : 2 * chi q (2 * m + 1) ^ 2 = chi q (2 * m + 2) ^ 2 + T q * chi q (2 * m + 2) := by
    linear_combination -hroot
  have hT_sq : (q : K) ^ 2 + ((q : K) ^ 2)⁻¹ = T q ^ 2 - 2 := by
    rw [T_eq]; field_simp [hq0]; ring
  simp only [awOmega, awOmegaVal, awA0, awB0, awC0, smul_eq_mul]
  have hLHS : 4 * ((q : K) * (chi q (2 * m + 1) * chi q (2 * m + 1) + chi q (2 * m + 1) * chi q (2 * m + 1)) *
        chi q (2 * m + 2) +
      (q : K)⁻¹ * (chi q (2 * m + 1) * chi q (2 * m + 1) + chi q (2 * m + 1) * chi q (2 * m + 1)) *
        chi q (2 * m + 2) +
      (q : K) * (chi q (2 * m + 1) * chi q (2 * m + 1) + chi q (2 * m + 1) * chi q (2 * m + 1)) *
        chi q (2 * m + 2) -
      (q : K) ^ 2 * (chi q (2 * m + 2) * chi q (2 * m + 2)) -
      ((q : K) ^ 2)⁻¹ * (chi q (2 * m + 2) * chi q (2 * m + 2)) -
      (q : K) ^ 2 * (chi q (2 * m + 2) * chi q (2 * m + 2)) -
      (q : K) * (chi q (2 * m + 2) * chi q (2 * m + 2) * chi q (2 * m + 2)) -
      (chi q (2 * m + 1) ^ 2 + chi q (2 * m + 1) ^ 2 + chi q (2 * m + 1) ^ 2 + chi q (2 * m + 1) ^ 2 +
        chi q (2 * m + 1) * chi q (2 * m + 1) * chi q (2 * m + 1) * chi q (2 * m + 1) - T q ^ 2)) =
      4 * ((2 * (q : K) + (q : K)⁻¹) * (2 * chi q (2 * m + 1) ^ 2) * chi q (2 * m + 2) -
        (2 * (q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (2 * m + 2) ^ 2 -
        (q : K) * chi q (2 * m + 2) ^ 3 - 2 * (2 * chi q (2 * m + 1) ^ 2) + T q ^ 2) -
        (2 * chi q (2 * m + 1) ^ 2) ^ 2 := by ring
  rw [hLHS, h2s]
  have hq2 : (q : K) ^ 2 = T q * (q : K) - 1 := by rw [T_eq]; field_simp [hq0]; ring
  have hqi : (q : K)⁻¹ = T q - (q : K) := by rw [T_eq]; ring
  have hq2i : ((q : K) ^ 2)⁻¹ = T q ^ 2 - 2 - (T q * (q : K) - 1) := by linear_combination hT_sq - hq2
  rw [hq2i, hq2, hqi]
  ring

/-- Helper: equal-spin admissibility and block dimension `blockDim (2m+1) (2m+1) (2m+1) (2m+1) = 2m+2`. -/
theorem equal_halfint_mem_totalSpins (m : ℕ) :
    2 * m + 1 ∈ totalSpins (2 * m + 1) (2 * m + 1) (2 * m + 1) := by
  rw [mem_totalSpins_iff_lowA_le_highA]
  simp only [lowA, highA, absDiff]; omega

theorem equal_halfint_blockDim (m : ℕ) :
    blockDim (2 * m + 1) (2 * m + 1) (2 * m + 1) (2 * m + 1) = 2 * m + 2 := by
  simp only [blockDim, lowA, highA, absDiff]; omega

/-- **Failure of Conjecture 4.2 at any real root `q > 1` of `F_m(q) = 0`** (`m ≥ 3`). -/
theorem awBlock_counterexample_of_root {m : ℕ} {q : ℝ} (hq : 1 < q)
    (hroot : awCharFunc m q = 0) :
    let qU := realUnits hq
    let hnu := notRootOfUnity_realUnits hq
    let tj := 2 * m + 1
    let hk := equal_halfint_mem_totalSpins m
    (∃ χ : AWBlock ℂ qU tj tj tj tj →ₐ[ℂ] ℂ, χ (awbA ℂ qU tj tj tj tj) = chi qU (2 * m + 2)) ∧
    ¬ Function.Injective (φ_aw_block hnu tj tj tj tj hk) ∧
    (2 * m + 2) ^ 2 < Module.finrank ℂ (AWBlock ℂ qU tj tj tj tj) := by
  dsimp only
  let qU := realUnits hq
  let hnu := notRootOfUnity_realUnits hq
  let tj := 2 * m + 1
  let hk := equal_halfint_mem_totalSpins m
  have hrootC : chi qU (2 * m + 2) ^ 2 + T qU * chi qU (2 * m + 2) - 2 * chi qU (2 * m + 1) ^ 2 = 0 := by
    rw [chi_realUnits hq (2 * m + 2), T_realUnits hq, chi_realUnits hq (2 * m + 1)]
    exact_mod_cast hroot
  let χ := awBlock_character hnu m hrootC
  have hχA : χ (awbA ℂ qU tj tj tj tj) = chi qU (2 * m + 2) := by
    change FreeAlgebra.lift ℂ (fun _ : Fin 4 => chi qU (2 * m + 2)) (awGenA ℂ) = chi qU (2 * m + 2)
    simp [awGenA]
  have hfin : Module.Finite ℂ (AWBlock ℂ qU tj tj tj tj) := finite_awBlock hnu tj tj tj tj hk
  have hdim : blockDim tj tj tj tj = 2 * m + 2 := equal_halfint_blockDim m
  have h2le : 2 ≤ blockDim tj tj tj tj := by omega
  have hfin_ge := finrank_matrix_add_one_le_of_character
    (φ := φ_aw_block hnu tj tj tj tj hk) (χ := χ) h2le
    (φ_aw_block_surjective hnu tj tj tj tj hk)
  have hgt : (2 * m + 2) ^ 2 < Module.finrank ℂ (AWBlock ℂ qU tj tj tj tj) := by
    rw [hdim] at hfin_ge; nlinarith
  have hninj : ¬ Function.Injective (φ_aw_block hnu tj tj tj tj hk) := by
    intro hinj
    have hle : Module.finrank ℂ (AWBlock ℂ qU tj tj tj tj) ≤
        Module.finrank ℂ (Matrix (Fin (blockDim tj tj tj tj)) (Fin (blockDim tj tj tj tj)) ℂ) :=
      LinearMap.finrank_le_finrank_of_injective (f := (φ_aw_block hnu tj tj tj tj hk).toLinearMap) hinj
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, hdim] at hle
    nlinarith
  exact ⟨⟨χ, hχA⟩, hninj, hgt⟩

/-- **Theorem 2 (Quantum Askey-Wilson Conjecture 4.2 Infinite-Family Disproof):**
For every integer `m ≥ 3`, there exists a positive real `q > 1` (hence non-root of unity in `ℂˣ`)
at which the equal-spin `j₁ = j₂ = j₃ = m + 1/2`, total-spin `k = m + 1/2` block of Definition 4.2
admits a 1-dimensional character above `Mat_{2m+2}(ℂ)`, so `φ_aw_block` is NOT injective and
`(2*m + 2)^2 < Module.finrank ℂ (AWBlock ℂ q (2m+1) (2m+1) (2m+1) (2m+1))`. -/
theorem crampe_vinet_zaimi_theorem_2 (m : ℕ) (hm : 3 ≤ m) :
    ∃ (q : ℝ) (hq : 1 < q),
      let qU := realUnits hq
      let hnu := notRootOfUnity_realUnits hq
      let tj := 2 * m + 1
      let hk := equal_halfint_mem_totalSpins m
      blockDim tj tj tj tj = 2 * m + 2 ∧
      (∃ χ : AWBlock ℂ qU tj tj tj tj →ₐ[ℂ] ℂ, χ (awbA ℂ qU tj tj tj tj) = chi qU (2 * m + 2)) ∧
      ¬ Function.Injective (φ_aw_block hnu tj tj tj tj hk) ∧
      (2 * m + 2) ^ 2 < Module.finrank ℂ (AWBlock ℂ qU tj tj tj tj) := by
  obtain ⟨q, hq, hroot⟩ := exists_aw_counterexample_param hm
  obtain ⟨hχ, hninj, hgt⟩ := awBlock_counterexample_of_root hq hroot
  exact ⟨q, hq, equal_halfint_blockDim m, hχ, hninj, hgt⟩

end QuantumCounterexampleFamily

/-! ## 3. Certified Rational Arithmetic & `j = 7/2` Separation (Theorem 4 Part 2) -/

section SeparationJ72

/-- Common scaling denominator `10^6` for certified `j = 7/2` interval arithmetic. -/
abbrev D72 : ℕ := 1000000

/-- Certified lower/upper tables for `(6531/5000)^k * D72` and `(130621/100000)^k * D72`,
verified below purely by kernel integer multiplication (without `Nat.div` or external evaluators). -/
def loL72 : Array ℕ := #[
  1000000, 1306200, 1706158, 2228583, 2910975, 3802315,
  4966583, 6487350, 8473776, 11068446, 14457604, 18884522,
  24666962, 32219985, 42085744, 54972398, 71804946, 93791620,
  122510614, 160023364, 209022518, 273025213, 356625533, 465824271,
  608459662, 794770010, 1038128587, 1356003560, 1771211850, 2313556918,
  3021968046, 3947294661, 5155956286, 6734710100, 8796878332, 11490482477,
  15008868211
]

def hiL72 : Array ℕ := #[
  1000000, 1306200, 1706159, 2228585, 2910978, 3802320,
  4966591, 6487362, 8473793, 11068469, 14457635, 18884563,
  24667017, 32220058, 42085840, 54972525, 71805113, 93791839,
  122510901, 160023739, 209023008, 273025854, 356626371, 465825366,
  608461094, 794771881, 1038131031, 1356006753, 1771216021, 2313562367,
  3021975164, 3947303960, 5155968433, 6734725968, 8796899060, 11490509553,
  15008903579
]

def loH72 : Array ℕ := #[
  1000000, 1306210, 1706184, 2228634, 2911064, 3802460,
  4966811, 6487698, 8474296, 11069210, 14458712, 18886114,
  24669230, 32223194, 42090258, 54978715, 71813747, 93803834,
  122527506, 160046653, 209054538, 273069128, 356685625, 465906330,
  608571507, 794922188, 1038335311, 1356283966, 1771591679, 2314070767,
  3022662376, 3948231822, 5157219888, 6736412189, 8799168965, 11493562493,
  15013006263
]

def hiH72 : Array ℕ := #[
  1000000, 1306210, 1706185, 2228636, 2911067, 3802465,
  4966818, 6487708, 8474310, 11069229, 14458738, 18886149,
  24669277, 32223257, 42090341, 54978825, 71813892, 93804024,
  122527755, 160046979, 209054965, 273069686, 356686355, 465907284,
  608572754, 794923818, 1038337441, 1356286749, 1771595315, 2314075517,
  3022668582, 3948239929, 5157230478, 6736426023, 8799187036, 11493586099,
  15013037099
]

def invLoL72 : Array ℕ := #[
  765579, 586111, 448715, 343527, 262997, 201345,
  154145, 118010, 90346, 69167, 52953, 40539,
  31036, 23760, 18190, 13926, 10661, 8162,
  6249, 4784, 3662, 2804
]

def invHiH72 : Array ℕ := #[
  765574, 586104, 448706, 343518, 262988, 201337,
  154138, 118004, 90341, 69163, 52949, 40537,
  31034, 23759, 18189, 13925, 10661, 8162,
  6249, 4784, 3663, 2804
]

private theorem table_pow_lo (arr : Array ℕ) (num den D N : ℕ) (hden : 0 < den) (hD : 0 < D)
    (h0 : arr.getD 0 0 ≤ D)
    (hstep : ∀ k < N, arr.getD (k + 1) 0 * den ≤ arr.getD k 0 * num) :
    ∀ k ≤ N, (arr.getD k 0 : ℝ) / (D : ℝ) ≤ ((num : ℝ) / (den : ℝ)) ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [pow_zero, div_le_one (Nat.cast_pos.mpr hD)]
    exact_mod_cast h0
  | succ k ih =>
    intro hk
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
    have hs : (arr.getD (k + 1) 0 : ℝ) * (den : ℝ) ≤ (arr.getD k 0 : ℝ) * (num : ℝ) := by
      exact_mod_cast hstep k (by omega)
    have hstepR : (arr.getD (k + 1) 0 : ℝ) / (D : ℝ) ≤
        ((arr.getD k 0 : ℝ) / (D : ℝ)) * ((num : ℝ) / (den : ℝ)) := by
      rw [div_le_iff₀ hD_pos]
      have h1 : (arr.getD (k + 1) 0 : ℝ) ≤ ((arr.getD k 0 : ℝ) * (num : ℝ)) / (den : ℝ) := by
        rw [le_div_iff₀ hden_pos]; exact hs
      calc
        (arr.getD (k + 1) 0 : ℝ) ≤ ((arr.getD k 0 : ℝ) * (num : ℝ)) / (den : ℝ) := h1
        _ = (arr.getD k 0 : ℝ) / (D : ℝ) * ((num : ℝ) / (den : ℝ)) * (D : ℝ) := by
            field_simp [ne_of_gt hD_pos, ne_of_gt hden_pos]
    rw [pow_succ]
    exact le_trans hstepR
      (mul_le_mul_of_nonneg_right (ih (by omega)) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hden_pos)))

private theorem table_pow_hi (arr : Array ℕ) (num den D N : ℕ) (hden : 0 < den) (hD : 0 < D)
    (h0 : D ≤ arr.getD 0 0)
    (hstep : ∀ k < N, arr.getD k 0 * num ≤ arr.getD (k + 1) 0 * den) :
    ∀ k ≤ N, ((num : ℝ) / (den : ℝ)) ^ k ≤ (arr.getD k 0 : ℝ) / (D : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [pow_zero, one_le_div (Nat.cast_pos.mpr hD)]
    exact_mod_cast h0
  | succ k ih =>
    intro hk
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
    have hs : (arr.getD k 0 : ℝ) * (num : ℝ) ≤ (arr.getD (k + 1) 0 : ℝ) * (den : ℝ) := by
      exact_mod_cast hstep k (by omega)
    have hstepR : ((arr.getD k 0 : ℝ) / (D : ℝ)) * ((num : ℝ) / (den : ℝ)) ≤
        (arr.getD (k + 1) 0 : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ hD_pos]
      have h1 : ((arr.getD k 0 : ℝ) * (num : ℝ)) / (den : ℝ) ≤ (arr.getD (k + 1) 0 : ℝ) := by
        rw [div_le_iff₀ hden_pos]; exact hs
      calc
        (arr.getD k 0 : ℝ) / (D : ℝ) * ((num : ℝ) / (den : ℝ)) * (D : ℝ)
            = ((arr.getD k 0 : ℝ) * (num : ℝ)) / (den : ℝ) := by
            field_simp [ne_of_gt hD_pos, ne_of_gt hden_pos]
        _ ≤ (arr.getD (k + 1) 0 : ℝ) := h1
    rw [pow_succ]
    exact le_trans
      (mul_le_mul_of_nonneg_right (ih (by omega)) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hden_pos)))
      hstepR

private theorem loL72_le : ∀ k ≤ 36, (loL72.getD k 0 : ℝ) / (D72 : ℝ) ≤ (6531 / 5000 : ℝ) ^ k := by
  have hcheck : (List.range 36).all
      (fun k => decide (loL72.getD (k + 1) 0 * 5000 ≤ loL72.getD k 0 * 6531)) = true := by decide
  simpa using table_pow_lo loL72 6531 5000 D72 36 (by decide) (by decide) (by decide)
    (fun k hk => of_decide_eq_true (List.all_eq_true.mp hcheck k (List.mem_range.mpr hk)))

private theorem le_hiL72 : ∀ k ≤ 36, (6531 / 5000 : ℝ) ^ k ≤ (hiL72.getD k 0 : ℝ) / (D72 : ℝ) := by
  have hcheck : (List.range 36).all
      (fun k => decide (hiL72.getD k 0 * 6531 ≤ hiL72.getD (k + 1) 0 * 5000)) = true := by decide
  simpa using table_pow_hi hiL72 6531 5000 D72 36 (by decide) (by decide) (by decide)
    (fun k hk => of_decide_eq_true (List.all_eq_true.mp hcheck k (List.mem_range.mpr hk)))

private theorem loH72_le : ∀ k ≤ 36, (loH72.getD k 0 : ℝ) / (D72 : ℝ) ≤ (130621 / 100000 : ℝ) ^ k := by
  have hcheck : (List.range 36).all
      (fun k => decide (loH72.getD (k + 1) 0 * 100000 ≤ loH72.getD k 0 * 130621)) = true := by decide
  simpa using table_pow_lo loH72 130621 100000 D72 36 (by decide) (by decide) (by decide)
    (fun k hk => of_decide_eq_true (List.all_eq_true.mp hcheck k (List.mem_range.mpr hk)))

private theorem le_hiH72 : ∀ k ≤ 36, (130621 / 100000 : ℝ) ^ k ≤ (hiH72.getD k 0 : ℝ) / (D72 : ℝ) := by
  have hcheck : (List.range 36).all
      (fun k => decide (hiH72.getD k 0 * 130621 ≤ hiH72.getD (k + 1) 0 * 100000)) = true := by decide
  simpa using table_pow_hi hiH72 130621 100000 D72 36 (by decide) (by decide) (by decide)
    (fun k hk => of_decide_eq_true (List.all_eq_true.mp hcheck k (List.mem_range.mpr hk)))

/-- Exact polynomial identity `q^18 * F_3(q) = q^36 - 2q^34 + q^28 + q^26 - 2q^18 + q^10 + q^8 - 2q^2 + 1`. -/
theorem awCharFunc3_mul_pow18 {q : ℝ} (hq : q ≠ 0) :
    q ^ 18 * awCharFunc 3 q =
      q ^ 36 - 2 * q ^ 34 + q ^ 28 + q ^ 26 - 2 * q ^ 18 + q ^ 10 + q ^ 8 - 2 * q ^ 2 + 1 := by
  simp only [awCharFunc, chiR]
  field_simp [hq]
  ring

private theorem awCharFunc3_neg_at_l : awCharFunc 3 (6531 / 5000 : ℝ) < 0 := by
  have hpos : (0 : ℝ) < (6531 / 5000 : ℝ) ^ 18 := by positivity
  suffices h : (6531 / 5000 : ℝ) ^ 18 * awCharFunc 3 (6531 / 5000 : ℝ) < 0 by nlinarith
  rw [awCharFunc3_mul_pow18 (by norm_num)]
  have hcheck :
      ((hiL72.getD 36 0 : ℤ) - 2 * loL72.getD 34 0 + hiL72.getD 28 0 + hiL72.getD 26 0 -
        2 * loL72.getD 18 0 + hiL72.getD 10 0 + hiL72.getD 8 0 - 2 * loL72.getD 2 0 + D72) < 0 := by
    decide
  have hcheckR :
      ((hiL72.getD 36 0 : ℝ) - 2 * loL72.getD 34 0 + hiL72.getD 28 0 + hiL72.getD 26 0 -
        2 * loL72.getD 18 0 + hiL72.getD 10 0 + hiL72.getD 8 0 - 2 * loL72.getD 2 0 + D72) < 0 := by
    exact_mod_cast hcheck
  have hD : (0 : ℝ) < (D72 : ℝ) := by norm_num
  have hDne : (D72 : ℝ) ≠ 0 := ne_of_gt hD
  have hdiv : ((hiL72.getD 36 0 : ℝ) - 2 * loL72.getD 34 0 + hiL72.getD 28 0 + hiL72.getD 26 0 -
        2 * loL72.getD 18 0 + hiL72.getD 10 0 + hiL72.getD 8 0 - 2 * loL72.getD 2 0 + D72) /
      (D72 : ℝ) < 0 := div_neg_of_neg_of_pos hcheckR hD
  have hsplit : ((hiL72.getD 36 0 : ℝ) - 2 * loL72.getD 34 0 + hiL72.getD 28 0 + hiL72.getD 26 0 -
        2 * loL72.getD 18 0 + hiL72.getD 10 0 + hiL72.getD 8 0 - 2 * loL72.getD 2 0 + D72) /
      (D72 : ℝ) =
      (hiL72.getD 36 0 : ℝ) / D72 - 2 * ((loL72.getD 34 0 : ℝ) / D72) +
        (hiL72.getD 28 0 : ℝ) / D72 + (hiL72.getD 26 0 : ℝ) / D72 -
        2 * ((loL72.getD 18 0 : ℝ) / D72) + (hiL72.getD 10 0 : ℝ) / D72 +
        (hiL72.getD 8 0 : ℝ) / D72 - 2 * ((loL72.getD 2 0 : ℝ) / D72) + 1 := by
    field_simp [hDne]
  rw [hsplit] at hdiv
  linarith [le_hiL72 36 (by decide), loL72_le 34 (by decide), le_hiL72 28 (by decide),
    le_hiL72 26 (by decide), loL72_le 18 (by decide), le_hiL72 10 (by decide),
    le_hiL72 8 (by decide), loL72_le 2 (by decide)]

private theorem awCharFunc3_pos_at_h : 0 < awCharFunc 3 (130621 / 100000 : ℝ) := by
  have hpos : (0 : ℝ) < (130621 / 100000 : ℝ) ^ 18 := by positivity
  suffices h : 0 < (130621 / 100000 : ℝ) ^ 18 * awCharFunc 3 (130621 / 100000 : ℝ) by nlinarith
  rw [awCharFunc3_mul_pow18 (by norm_num)]
  have hcheck :
      0 < ((loH72.getD 36 0 : ℤ) - 2 * hiH72.getD 34 0 + loH72.getD 28 0 + loH72.getD 26 0 -
        2 * hiH72.getD 18 0 + loH72.getD 10 0 + loH72.getD 8 0 - 2 * hiH72.getD 2 0 + D72) := by
    decide
  have hcheckR :
      0 < ((loH72.getD 36 0 : ℝ) - 2 * hiH72.getD 34 0 + loH72.getD 28 0 + loH72.getD 26 0 -
        2 * hiH72.getD 18 0 + loH72.getD 10 0 + loH72.getD 8 0 - 2 * hiH72.getD 2 0 + D72) := by
    exact_mod_cast hcheck
  have hD : (0 : ℝ) < (D72 : ℝ) := by norm_num
  have hDne : (D72 : ℝ) ≠ 0 := ne_of_gt hD
  have hdiv : 0 < ((loH72.getD 36 0 : ℝ) - 2 * hiH72.getD 34 0 + loH72.getD 28 0 + loH72.getD 26 0 -
        2 * hiH72.getD 18 0 + loH72.getD 10 0 + loH72.getD 8 0 - 2 * hiH72.getD 2 0 + D72) /
      (D72 : ℝ) := div_pos hcheckR hD
  have hsplit : ((loH72.getD 36 0 : ℝ) - 2 * hiH72.getD 34 0 + loH72.getD 28 0 + loH72.getD 26 0 -
        2 * hiH72.getD 18 0 + loH72.getD 10 0 + loH72.getD 8 0 - 2 * hiH72.getD 2 0 + D72) /
      (D72 : ℝ) =
      (loH72.getD 36 0 : ℝ) / D72 - 2 * ((hiH72.getD 34 0 : ℝ) / D72) +
        (loH72.getD 28 0 : ℝ) / D72 + (loH72.getD 26 0 : ℝ) / D72 -
        2 * ((hiH72.getD 18 0 : ℝ) / D72) + (loH72.getD 10 0 : ℝ) / D72 +
        (loH72.getD 8 0 : ℝ) / D72 - 2 * ((hiH72.getD 2 0 : ℝ) / D72) + 1 := by
    field_simp [hDne]
  rw [hsplit] at hdiv
  linarith [loH72_le 36 (by decide), le_hiH72 34 (by decide), loH72_le 28 (by decide),
    loH72_le 26 (by decide), le_hiH72 18 (by decide), loH72_le 10 (by decide),
    loH72_le 8 (by decide), le_hiH72 2 (by decide)]

/-- Existence of the `j = 7/2` root `q ∈ (6531/5000, 130621/100000)` of `F_3(q) = 0`. -/
theorem exists_j72_root :
    ∃ q : ℝ, (6531 / 5000 : ℝ) < q ∧ q < (130621 / 100000 : ℝ) ∧ awCharFunc 3 q = 0 := by
  have hcont : ContinuousOn (awCharFunc 3) (Set.Icc (6531 / 5000 : ℝ) (130621 / 100000 : ℝ)) :=
    (awCharFunc_continuousOn 3).mono fun x hx => by show (1 : ℝ) ≤ x; linarith [hx.1]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (awCharFunc 3 (6531 / 5000)) (awCharFunc 3 (130621 / 100000)) :=
    ⟨le_of_lt awCharFunc3_neg_at_l, le_of_lt awCharFunc3_pos_at_h⟩
  obtain ⟨q, hq_mem, hq0⟩ := intermediate_value_Icc (by norm_num) hcont h0_mem
  have hlt1 : (6531 / 5000 : ℝ) < q := lt_of_le_of_ne hq_mem.1 fun heq => by
    subst heq; linarith [awCharFunc3_neg_at_l]
  have hlt2 : q < (130621 / 100000 : ℝ) := lt_of_le_of_ne hq_mem.2 fun heq => by
    subst heq; linarith [awCharFunc3_pos_at_h]
  exact ⟨q, hlt1, hlt2, hq0⟩

/-- Certified integer lower/upper bounds on `chiR q n * D72` for `q ∈ [6531/5000, 130621/100000]`. -/
def chiLo72 (n : ℕ) : ℕ := loL72.getD (n + 1) 0 + invLoL72.getD n 0
def chiHi72 (n : ℕ) : ℕ := hiH72.getD (n + 1) 0 + invHiH72.getD n 0

theorem chiLo72_le_chiR {q : ℝ} (hl : (6531 / 5000 : ℝ) ≤ q) {n : ℕ} (hn : n ≤ 21) :
    (chiLo72 n : ℝ) / (D72 : ℝ) ≤ chiR q n := by
  have hmono : chiR (6531 / 5000 : ℝ) n ≤ chiR q n := chiR_mono (by norm_num) hl n
  refine le_trans ?_ hmono
  have hD_pos : (0 : ℝ) < (D72 : ℝ) := by norm_num
  have hlo := loL72_le (n + 1) (by omega)
  have hhi := le_hiL72 (n + 1) (by omega)
  have hpow_pos : (0 : ℝ) < (6531 / 5000 : ℝ) ^ (n + 1) := by positivity
  have hhi_pos : (0 : ℝ) < (hiL72.getD (n + 1) 0 : ℝ) := by
    have : 0 < (hiL72.getD (n + 1) 0 : ℝ) / D72 := lt_of_lt_of_le hpow_pos hhi
    nlinarith
  have hmul_check : (List.range 22).all
      (fun k => decide (invLoL72.getD k 0 * hiL72.getD (k + 1) 0 ≤ D72 * D72)) = true := by decide
  have hmul : (invLoL72.getD n 0 : ℝ) * (hiL72.getD (n + 1) 0 : ℝ) ≤ (D72 : ℝ) * (D72 : ℝ) := by
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hmul_check n (List.mem_range.mpr (by omega)))
  have hinv_le : (invLoL72.getD n 0 : ℝ) / D72 ≤ ((6531 / 5000 : ℝ) ^ (n + 1))⁻¹ := by
    have h1 : (invLoL72.getD n 0 : ℝ) / D72 ≤ ((hiL72.getD (n + 1) 0 : ℝ) / D72)⁻¹ := by
      rw [inv_div, div_le_div_iff₀ hD_pos hhi_pos]; linarith
    exact le_trans h1 (inv_anti₀ hpow_pos hhi)
  simp only [chiLo72, chiR, Nat.cast_add, add_div]
  linarith

theorem chiR_le_chiHi72 {q : ℝ} (h1 : (1 : ℝ) < q) (hh : q ≤ (130621 / 100000 : ℝ))
    {n : ℕ} (hn : n ≤ 21) :
    chiR q n ≤ (chiHi72 n : ℝ) / (D72 : ℝ) := by
  have hmono : chiR q n ≤ chiR (130621 / 100000 : ℝ) n := chiR_mono h1 hh n
  refine le_trans hmono ?_
  have hD_pos : (0 : ℝ) < (D72 : ℝ) := by norm_num
  have hlo := loH72_le (n + 1) (by omega)
  have hhi := le_hiH72 (n + 1) (by omega)
  have hpos_check : (List.range 22).all (fun k => decide (0 < loH72.getD (k + 1) 0)) = true := by
    decide
  have hp_pos : (0 : ℝ) < (loH72.getD (n + 1) 0 : ℝ) := by
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hpos_check n (List.mem_range.mpr (by omega)))
  have hlo_pos : (0 : ℝ) < (loH72.getD (n + 1) 0 : ℝ) / D72 := div_pos hp_pos hD_pos
  have hmul_check : (List.range 22).all
      (fun k => decide (D72 * D72 ≤ invHiH72.getD k 0 * loH72.getD (k + 1) 0)) = true := by decide
  have hmul : (D72 : ℝ) * (D72 : ℝ) ≤ (invHiH72.getD n 0 : ℝ) * (loH72.getD (n + 1) 0 : ℝ) := by
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hmul_check n (List.mem_range.mpr (by omega)))
  have hinv_le : ((130621 / 100000 : ℝ) ^ (n + 1))⁻¹ ≤ (invHiH72.getD n 0 : ℝ) / D72 := by
    have h1 : ((130621 / 100000 : ℝ) ^ (n + 1))⁻¹ ≤ ((loH72.getD (n + 1) 0 : ℝ) / D72)⁻¹ :=
      inv_anti₀ hlo_pos hlo
    have h2 : ((loH72.getD (n + 1) 0 : ℝ) / D72)⁻¹ ≤ (invHiH72.getD n 0 : ℝ) / D72 := by
      rw [inv_div, div_le_div_iff₀ hp_pos hD_pos]; linarith
    exact le_trans h1 h2
  simp only [chiHi72, chiR, Nat.cast_add, add_div]
  linarith

/-- Interval endpoints (in units of `1 / 10^6`) for `chi_k(q) - chi_j(q)` on `[l, h]`. -/
def ivLo72 (p : ℕ × ℕ) : ℤ := (chiLo72 p.1 : ℤ) - (chiHi72 p.2 : ℤ)
def ivHi72 (p : ℕ × ℕ) : ℤ := (chiHi72 p.1 : ℤ) - (chiLo72 p.2 : ℤ)

/-- The 88 pairs `(k, j) ∈ totalSpins 7 7 7 × couple 7 7`, sorted strictly by interval order. -/
def j72SortedPairs : List (ℕ × ℕ) :=
  [(1, 14), (3, 14), (5, 14), (7, 14), (9, 14), (11, 14), (1, 12), (3, 12), (5, 12), (7, 12), (9, 12),
   (1, 10), (3, 10), (5, 10), (13, 14), (7, 10), (1, 8), (3, 8), (11, 12), (5, 8), (9, 10), (1, 6),
   (3, 6), (7, 8), (1, 4), (5, 6), (3, 4), (1, 2), (1, 0), (3, 2), (5, 4), (3, 0), (7, 6),
   (5, 2), (5, 0), (9, 8), (7, 4), (11, 10), (7, 2), (7, 0), (9, 6), (13, 12), (9, 4), (9, 2),
   (9, 0), (11, 8), (15, 14), (11, 6), (11, 4), (11, 2), (11, 0), (13, 10), (13, 8), (13, 6), (13, 4),
   (13, 2), (15, 12), (13, 0), (15, 10), (15, 8), (15, 6), (17, 14), (15, 4), (15, 2), (15, 0), (17, 12),
   (17, 10), (17, 8), (17, 6), (17, 4), (17, 2), (17, 0), (19, 14), (19, 12), (19, 10), (19, 8), (19, 6),
   (19, 4), (19, 2), (19, 0), (21, 14), (21, 12), (21, 10), (21, 8), (21, 6), (21, 4), (21, 2), (21, 0)]

/-- Helper: in any list where consecutive intervals satisfy `hi a < lo b` and every element
satisfies `lo x ≤ hi x`, distinct elements have strictly separated intervals. -/
private theorem list_chain_disjoint {α : Type*} (lo hi : α → ℤ) :
    ∀ L : List α, (∀ x ∈ L, lo x ≤ hi x) → L.IsChain (fun a b => hi a < lo b) →
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → hi a < lo b ∨ hi b < lo a := by
  intro L hle hch
  induction L with
  | nil => intro _ ha; cases ha
  | cons x xs ih =>
    have hxs : xs.IsChain (fun a b => hi a < lo b) := by
      cases hch with
      | singleton => exact List.isChain_nil
      | cons_cons _ h => exact h
    have hle_xs : ∀ y ∈ xs, lo y ≤ hi y := fun y hy => hle y (List.mem_cons_of_mem x hy)
    have hhead : ∀ y ∈ xs, hi x < lo y := by
      have htrans : ∀ (z : α) (M : List α), (∀ w ∈ M, lo w ≤ hi w) →
          (z :: M).IsChain (fun a b => hi a < lo b) →
          ∀ y ∈ M, hi z < lo y := by
        intro z M
        induction M generalizing z with
        | nil => intro _ _ _ hy; cases hy
        | cons w ws ihM =>
          intro hleM hzw y hy
          cases hzw with
          | cons_cons h1 h2 =>
            rcases List.mem_cons.mp hy with rfl | hys
            · exact h1
            · have hw := hleM w (List.mem_cons_self)
              have := ihM w (fun u hu => hleM u (List.mem_cons_of_mem w hu)) h2 y hys
              linarith
      exact htrans x xs hle_xs hch
    intro a ha b hb hab
    rcases List.mem_cons.mp ha with rfl | hax <;>
    rcases List.mem_cons.mp hb with rfl | hbx
    · exact (hab rfl).elim
    · exact Or.inl (hhead b hbx)
    · exact Or.inr (hhead a hax)
    · exact ih hle_xs hxs a hax b hbx hab

private theorem isChain_append_aux {α : Type*} {R : α → α → Prop} :
    ∀ {L₁ L₂ : List α}, L₁.IsChain R → L₂.IsChain R →
      (∀ a ∈ L₁.getLast?, ∀ b ∈ L₂.head?, R a b) → (L₁ ++ L₂).IsChain R := by
  intro L₁ L₂ h₁ h₂ hmid
  induction L₁ with
  | nil => simpa using h₂
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases L₂ with
      | nil => exact List.isChain_singleton x
      | cons y ys =>
        exact List.IsChain.cons_cons (hmid x rfl y rfl) h₂
    | cons x' xs' =>
      cases h₁ with
      | cons_cons hxx' htail =>
        refine List.IsChain.cons_cons hxx' (ih htail ?_)
        intro a ha b hb
        exact hmid a (by simpa using ha) b hb

private theorem j72SortedPairs_chain :
    j72SortedPairs.IsChain (fun a b => ivHi72 a < ivLo72 b) := by
  let L0 := j72SortedPairs.take 22
  let L1 := (j72SortedPairs.drop 22).take 22
  let L2 := (j72SortedPairs.drop 44).take 22
  let L3 := j72SortedPairs.drop 66
  have hsplit : j72SortedPairs = ((L0 ++ L1) ++ L2) ++ L3 := by decide
  rw [hsplit]
  have h0 : L0.IsChain (fun a b => ivHi72 a < ivLo72 b) := by decide
  have h1 : L1.IsChain (fun a b => ivHi72 a < ivLo72 b) := by decide
  have h2 : L2.IsChain (fun a b => ivHi72 a < ivLo72 b) := by decide
  have h3 : L3.IsChain (fun a b => ivHi72 a < ivLo72 b) := by decide
  have h01 : (L0 ++ L1).IsChain (fun a b => ivHi72 a < ivLo72 b) :=
    isChain_append_aux h0 h1 (by decide)
  have h012 : ((L0 ++ L1) ++ L2).IsChain (fun a b => ivHi72 a < ivLo72 b) :=
    isChain_append_aux h01 h2 (by decide)
  exact isChain_append_aux h012 h3 (by decide)

private theorem mem_j72SortedPairs {k j : ℕ}
    (hk : k ∈ totalSpins 7 7 7) (hj : j ∈ couple 7 7) :
    (k, j) ∈ j72SortedPairs := by
  have hk_odd : ∃ a < 11, k = 2 * a + 1 := by
    rw [mem_totalSpins_iff_lowA_le_highA] at hk
    have h1 := hk.1; have h2 := hk.2
    simp only [lowA, highA, absDiff] at h1
    exact ⟨(k - 1) / 2, by omega, by omega⟩
  have hj_even : ∃ b < 8, j = 2 * b := by
    rw [mem_couple_iff] at hj
    exact ⟨j / 2, by omega, by omega⟩
  rcases hk_odd with ⟨a, ha, rfl⟩
  rcases hj_even with ⟨b, hb, rfl⟩
  have hcheck : (List.range 11).all (fun a => (List.range 8).all
      (fun b => decide ((2 * a + 1, 2 * b) ∈ j72SortedPairs))) = true := by decide
  have h1 := List.all_eq_true.mp hcheck a (List.mem_range.mpr ha)
  exact of_decide_eq_true (List.all_eq_true.mp h1 b (List.mem_range.mpr hb))

/-- Pairwise injectivity of `(k, j) ↦ chi q k - chi q j` on `totalSpins 7 7 7 × couple 7 7`
throughout `[6531/5000, 130621/100000]`. -/
theorem j72_diff_inj {q : ℝ} (hl : (6531 / 5000 : ℝ) ≤ q) (hh : q ≤ (130621 / 100000 : ℝ))
    {k₁ k₂ j₁ j₂ : ℕ}
    (hk₁ : k₁ ∈ totalSpins 7 7 7) (hk₂ : k₂ ∈ totalSpins 7 7 7)
    (hj₁ : j₁ ∈ couple 7 7) (hj₂ : j₂ ∈ couple 7 7)
    (heq : chi (realUnits (by linarith : 1 < q)) k₁ - chi (realUnits (by linarith : 1 < q)) j₁ =
      chi (realUnits (by linarith : 1 < q)) k₂ - chi (realUnits (by linarith : 1 < q)) j₂) :
    k₁ = k₂ ∧ j₁ = j₂ := by
  have hq1 : 1 < q := by linarith
  have heqR : chiR q k₁ - chiR q j₁ = chiR q k₂ - chiR q j₂ := by
    rw [chi_realUnits hq1, chi_realUnits hq1, chi_realUnits hq1, chi_realUnits hq1] at heq
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_sub] using heq)
  have hk_le : ∀ k ∈ totalSpins 7 7 7, k ≤ 21 := by
    intro k hk; rw [mem_totalSpins_iff_lowA_le_highA] at hk
    have h1 := hk.1; simp only [lowA, highA, absDiff] at h1; omega
  have hj_le : ∀ j ∈ couple 7 7, j ≤ 14 := by
    intro j hj; rw [mem_couple_iff] at hj; omega
  have hbounds : ∀ k j, k ≤ 21 → j ≤ 21 →
      (ivLo72 (k, j) : ℝ) / D72 ≤ chiR q k - chiR q j ∧
        chiR q k - chiR q j ≤ (ivHi72 (k, j) : ℝ) / D72 := by
    intro k j hk hj
    have h1 := chiLo72_le_chiR hl hk
    have h2 := chiR_le_chiHi72 hq1 hh hk
    have h3 := chiLo72_le_chiR hl hj
    have h4 := chiR_le_chiHi72 hq1 hh hj
    simp only [ivLo72, ivHi72, Int.cast_sub, Int.cast_natCast, sub_div]
    constructor <;> linarith
  by_contra hne
  have hpair_ne : (k₁, j₁) ≠ (k₂, j₂) := fun h => hne (Prod.mk.inj h)
  have hle_iv : ∀ p ∈ j72SortedPairs, ivLo72 p ≤ ivHi72 p := by
    have hcheck : j72SortedPairs.all (fun p => decide (ivLo72 p ≤ ivHi72 p)) = true := by decide
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp hcheck p hp)
  have hdisj := list_chain_disjoint ivLo72 ivHi72 j72SortedPairs hle_iv j72SortedPairs_chain
    (k₁, j₁) (mem_j72SortedPairs hk₁ hj₁) (k₂, j₂) (mem_j72SortedPairs hk₂ hj₂) hpair_ne
  have hb1 := hbounds k₁ j₁ (hk_le k₁ hk₁) (le_trans (hj_le j₁ hj₁) (by omega))
  have hb2 := hbounds k₂ j₂ (hk_le k₂ hk₂) (le_trans (hj_le j₂ hj₂) (by omega))
  have hD_pos : (0 : ℝ) < (D72 : ℝ) := by norm_num
  rcases hdisj with hlt | hlt
  · have hltR : (ivHi72 (k₁, j₁) : ℝ) < (ivLo72 (k₂, j₂) : ℝ) := by exact_mod_cast hlt
    have hdiv : (ivHi72 (k₁, j₁) : ℝ) / D72 < (ivLo72 (k₂, j₂) : ℝ) / D72 :=
      div_lt_div_of_pos_right hltR hD_pos
    linarith [hb1.2, hb2.1, heqR]
  · have hltR : (ivHi72 (k₂, j₂) : ℝ) < (ivLo72 (k₁, j₁) : ℝ) := by exact_mod_cast hlt
    have hdiv : (ivHi72 (k₂, j₂) : ℝ) / D72 < (ivLo72 (k₁, j₁) : ℝ) / D72 :=
      div_lt_div_of_pos_right hltR hD_pos
    linarith [hb2.2, hb1.1, heqR]

/-- Helper: if `AWFull` has injective `K - A` differences on `totalSpins × couple tj₁ tj₂`, then
`φ_aw_full` is bijective! -/
theorem awFull_bijective_of_diff_inj {K : Type*} [Field K] {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ : ℕ)
    (hdiff_inj : ∀ k₁ ∈ totalSpins tj₁ tj₂ tj₃, ∀ k₂ ∈ totalSpins tj₁ tj₂ tj₃,
      ∀ j₁ ∈ couple tj₁ tj₂, ∀ j₂ ∈ couple tj₁ tj₂,
      chi q k₁ - chi q j₁ = chi q k₂ - chi q j₂ → k₁ = k₂ ∧ j₁ = j₂) :
    Function.Bijective (φ_aw_full hq tj₁ tj₂ tj₃) := by
  let R := AWFull K q tj₁ tj₂ tj₃
  let ts := totalSpins tj₁ tj₂ tj₃
  have hts_ne : ts.Nonempty := totalSpins_nonempty tj₁ tj₂ tj₃
  have hchi_inj : Set.InjOn (chi q) (ts : Set ℕ) := Set.injOn_of_injective (chi_injective hq)
  -- Central Lagrange idempotents for `awfK`.
  let c : {k // k ∈ ts} → R := fun k => lagrangeIdem ts (chi q) (awfK K q tj₁ tj₂ tj₃) k.1
  have hidem : ∀ k : {k // k ∈ ts}, c k * c k = c k := fun k =>
    lagrangeIdem_mul_self hchi_inj (awf_specK q tj₁ tj₂ tj₃) k.2
  have horth : ∀ k₁ k₂ : {k // k ∈ ts}, k₁ ≠ k₂ → c k₁ * c k₂ = 0 := fun k₁ k₂ hne =>
    lagrangeIdem_mul_of_ne hchi_inj (awf_specK q tj₁ tj₂ tj₃) k₂.2 (fun h => hne (Subtype.ext h))
  have hsum : ∑ k : {k // k ∈ ts}, c k = 1 := by
    rw [Finset.sum_coe_sort ts (fun k => lagrangeIdem ts (chi q) (awfK K q tj₁ tj₂ tj₃) k)]
    exact sum_lagrangeIdem hchi_inj hts_ne
  have hcomm : ∀ (k : {k // k ∈ ts}) (x : R), c k * x = x * c k := fun k x =>
    lagrangeIdem_comm (awf_comm_K q tj₁ tj₂ tj₃) k.1 x
  -- Central block decomposition `eBlk : R ≃ₐ[K] ∀ k, PeirceCorner (c k) (hidem k)`.
  let eBlk := PeirceCorner.centralBlockEquiv (K := K) c hidem horth hsum hcomm
  -- For each `k`, build the surjective homomorphism `φ_k : PeirceCorner (c k) →ₐ[K] Mat_{d_k}(K)`
  -- and prove it is bijective via `AWSectorData.bijective_of_d'_zero`!
  have hblock_bij : ∀ k : {k // k ∈ ts},
      ∃ φk : PeirceCorner (c k) (hidem k) →ₐ[K]
          Matrix (Fin (blockDim tj₁ tj₂ tj₃ k.1)) (Fin (blockDim tj₁ tj₂ tj₃ k.1)) K,
        (∀ x : R, φk (PeirceCorner.centralProj (K := K) (he := hidem k) (hcomm k) x) =
          φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2 x) ∧
        Function.Bijective φk := by
    intro k
    let proj := PeirceCorner.centralProj (K := K) (he := hidem k) (hcomm k)
    let Rk := PeirceCorner (c k) (hidem k)
    let Ak : Rk := proj (awfA K q tj₁ tj₂ tj₃)
    let Bk : Rk := proj (awfB K q tj₁ tj₂ tj₃)
    let Dk : Rk := proj (awfD K q tj₁ tj₂ tj₃)
    have hK_eq : proj (awfK K q tj₁ tj₂ tj₃) = chi q k.1 • (1 : Rk) := by
      ext
      simp only [proj, PeirceCorner.val_centralProj]
      exact lagrangeIdem_mul hchi_inj (awf_specK q tj₁ tj₂ tj₃)
    -- Shrink `specA` from `couple tj₁ tj₂` to `channelA tj₁ tj₂ tj₃ k.1` using `awf_diffA`!
    have hspecA_big : Polynomial.aeval Ak (splitPoly (couple tj₁ tj₂) (chi q)) = 0 := by
      rw [Polynomial.aeval_algHom_apply, awf_specA, map_zero]
    have hdiffA_k : Polynomial.aeval (chi q k.1 • (1 : Rk) - Ak)
        (splitPoly (awDiffSet q tj₁ tj₂ tj₃) id) = 0 := by
      rw [← hK_eq, ← map_sub, Polynomial.aeval_algHom_apply, awf_diffA, map_zero]
    have hspecA_k : Polynomial.aeval Ak (splitPoly (channelA tj₁ tj₂ tj₃ k.1) (chi q)) = 0 := by
      have hcpl_ne : (couple tj₁ tj₂).Nonempty := ⟨tj₁ + tj₂, by
        rw [mem_couple_iff]; simp only [absDiff]; omega⟩
      have hinjA : Set.InjOn (chi q) (couple tj₁ tj₂ : Set ℕ) :=
        Set.injOn_of_injective (chi_injective hq)
      -- Kill every Lagrange idempotent of `Ak` outside `channelA tj₁ tj₂ tj₃ k.1`!
      have hkill : ∀ j ∈ couple tj₁ tj₂, j ∉ channelA tj₁ tj₂ tj₃ k.1 →
          lagrangeIdem (couple tj₁ tj₂) (chi q) Ak j = 0 := by
        intro j hj hnot
        let ej := lagrangeIdem (couple tj₁ tj₂) (chi q) Ak j
        have hKA_mul : (chi q k.1 • (1 : Rk) - Ak) * ej = (chi q k.1 - chi q j) • ej := by
          rw [sub_mul, smul_mul_assoc, one_mul, mul_lagrangeIdem hinjA hspecA_big, ← sub_smul]
        have hQ_eval : (splitPoly (awDiffSet q tj₁ tj₂ tj₃) id).eval (chi q k.1 - chi q j) ≠ 0 := by
          simp only [splitPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, id_eq, Finset.prod_ne_zero_iff, sub_ne_zero]
          intro d hd heq
          classical
          rw [awDiffSet, Finset.mem_image] at hd
          rcases hd with ⟨⟨j', k'⟩, hp, rfl⟩
          rw [mem_admissiblePairs_iff] at hp
          rcases hp with ⟨hp1, hp2⟩
          have hk' : k' ∈ totalSpins tj₁ tj₂ tj₃ := mem_totalSpins_iff.mpr ⟨j', hp1, hp2⟩
          have hj'_ch : j' ∈ channelA tj₁ tj₂ tj₃ k' := by
            rw [mem_channelA_iff]; rw [mem_couple_iff] at hp1 hp2
            simp only [lowA, highA, absDiff] at hp1 hp2 ⊢; omega
          obtain ⟨rfl, rfl⟩ := hdiff_inj k.1 k.2 k' hk' j hj j' hp1 heq
          exact hnot hj'_ch
        have haeval : Polynomial.aeval (chi q k.1 • (1 : Rk) - Ak)
            (splitPoly (awDiffSet q tj₁ tj₂ tj₃) id) * ej =
            ((splitPoly (awDiffSet q tj₁ tj₂ tj₃) id).eval (chi q k.1 - chi q j)) • ej := by
          have hpow : ∀ n : ℕ, (chi q k.1 • (1 : Rk) - Ak) ^ n * ej =
              (chi q k.1 - chi q j) ^ n • ej := by
            intro n; induction n with
            | zero => simp
            | succ n ih =>
              rw [pow_succ', mul_assoc, ih, mul_smul_comm, hKA_mul, smul_smul, pow_succ]
          induction (splitPoly (awDiffSet q tj₁ tj₂ tj₃) id) using Polynomial.induction_on' with
          | add p₁ p₂ hp₁ hp₂ =>
            rw [map_add, add_mul, Polynomial.eval_add, add_smul, hp₁, hp₂]
          | monomial n a =>
            rw [Polynomial.aeval_monomial, Polynomial.eval_monomial,
              Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, hpow n,
              smul_smul]
        rw [hdiffA_k, zero_mul] at haeval
        exact (smul_eq_zero.mp haeval.symm).resolve_left hQ_eval
      -- Multiply `aeval Ak (splitPoly channelA)` by `1 = ∑ j ∈ couple, e_j`!
      calc
        Polynomial.aeval Ak (splitPoly (channelA tj₁ tj₂ tj₃ k.1) (chi q))
            = Polynomial.aeval Ak (splitPoly (channelA tj₁ tj₂ tj₃ k.1) (chi q)) * 1 := (mul_one _).symm
        _ = Polynomial.aeval Ak (splitPoly (channelA tj₁ tj₂ tj₃ k.1) (chi q)) *
              ∑ j ∈ couple tj₁ tj₂, lagrangeIdem (couple tj₁ tj₂) (chi q) Ak j := by
            rw [sum_lagrangeIdem hinjA hcpl_ne]
        _ = ∑ j ∈ couple tj₁ tj₂,
              Polynomial.aeval Ak (splitPoly (channelA tj₁ tj₂ tj₃ k.1) (chi q)) *
                lagrangeIdem (couple tj₁ tj₂) (chi q) Ak j := Finset.mul_sum _ _ _
        _ = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            by_cases hmem : j ∈ channelA tj₁ tj₂ tj₃ k.1
            · rw [aeval_mul_lagrangeIdem hinjA hspecA_big]
              have hev : (splitPoly (channelA tj₁ tj₂ tj₃ k.1) (chi q)).eval (chi q j) = 0 := by
                simp only [splitPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
                  Polynomial.eval_C]
                exact Finset.prod_eq_zero hmem (sub_self _)
              rw [hev, zero_smul]
            · rw [hkill j hj hmem, mul_zero]
    -- Assemble `AWSectorData` on `Rk`!
    have h16k : Ak + (Delta q)⁻¹ • qComm q Bk Dk = (awA0 q tj₁ tj₂ tj₃ k.1 / T q) • (1 : Rk) := by
      have h := congrArg proj (awf_rel216 q tj₁ tj₂ tj₃)
      simp only [qComm, map_add, map_sub, map_mul, map_smul, map_one, hK_eq] at h
      dsimp only [Ak, Bk, Dk, qComm]
      rw [h]; simp only [awA0, smul_smul, ← add_smul]; congr 1; ring
    have h17k : Bk + (Delta q)⁻¹ • qComm q Dk Ak = (awB0 q tj₁ tj₂ tj₃ k.1 / T q) • (1 : Rk) := by
      have h := congrArg proj (awf_rel217 q tj₁ tj₂ tj₃)
      simp only [qComm, map_add, map_sub, map_mul, map_smul, map_one, hK_eq] at h
      dsimp only [Ak, Bk, Dk, qComm]
      rw [h]; simp only [awB0, smul_smul, ← add_smul]; congr 1; ring
    have h18k : Dk + (Delta q)⁻¹ • qComm q Ak Bk = (awC0 q tj₁ tj₂ tj₃ k.1 / T q) • (1 : Rk) := by
      have h := congrArg proj (awf_rel218 q tj₁ tj₂ tj₃)
      simp only [qComm, map_add, map_sub, map_mul, map_smul, map_one, hK_eq] at h
      dsimp only [Ak, Bk, Dk, qComm]
      rw [h]; simp only [awC0, smul_smul, ← add_smul]; congr 1; ring
    have hgenk : ∀ U : Subalgebra K Rk, Ak ∈ U → Bk ∈ U → U = ⊤ := by
      intro U hA hB
      have hpre : U.comap proj = ⊤ := by
        refine awf_subalgebra_eq_top q tj₁ tj₂ tj₃ (U.comap proj) hA hB ?_
        show proj (awfK K q tj₁ tj₂ tj₃) ∈ U
        rw [hK_eq]; exact U.smul_mem U.one_mem _
      rw [eq_top_iff]; intro y _
      obtain ⟨x, rfl⟩ := PeirceCorner.centralProj_surjective (K := K) (he := hidem k) (hcomm k) y
      have : x ∈ U.comap proj := by rw [hpre]; trivial
      exact this
    let Sk : AWSectorData K Rk q tj₁ tj₂ tj₃ k.1 :=
      { hq := hq, hk := k.2, A := Ak, B := Bk, D := Dk,
        h16 := h16k, h17 := h17k, h18 := h18k, hspecA := hspecA_k, hgen := hgenk }
    have hd'_zero : Sk.d' = 0 := by
      have h := congrArg proj (awf_rel417 q tj₁ tj₂ tj₃)
      simp only [map_add, map_sub, map_mul, map_smul, map_one, hK_eq] at h
      have hOm : awOmega q (awA0 q tj₁ tj₂ tj₃ k.1) (awB0 q tj₁ tj₂ tj₃ k.1) (awC0 q tj₁ tj₂ tj₃ k.1)
          Ak Bk Dk = awOmegaVal q tj₁ tj₂ tj₃ k.1 • (1 : Rk) := by
        have hLHS : awOmega q (awA0 q tj₁ tj₂ tj₃ k.1) (awB0 q tj₁ tj₂ tj₃ k.1) (awC0 q tj₁ tj₂ tj₃ k.1)
            Ak Bk Dk =
            (q : K) • (((chi q tj₁ * chi q tj₂) • (1 : Rk) + chi q tj₃ • (chi q k.1 • (1 : Rk))) * Ak) +
            (q : K)⁻¹ • (((chi q tj₂ * chi q tj₃) • (1 : Rk) + chi q tj₁ • (chi q k.1 • (1 : Rk))) * Bk) +
            (q : K) • (((chi q tj₁ * chi q tj₃) • (1 : Rk) + chi q tj₂ • (chi q k.1 • (1 : Rk))) * Dk) -
            ((q : K) ^ 2) • (Ak * Ak) - (((q : K) ^ 2)⁻¹) • (Bk * Bk) -
            ((q : K) ^ 2) • (Dk * Dk) - (q : K) • (Ak * Bk * Dk) := by
          simp only [awOmega, awA0, awB0, awC0, smul_smul, ← add_smul, smul_mul_assoc, one_mul]
        have hRHS : (chi q tj₁ ^ 2 + chi q tj₂ ^ 2 + chi q tj₃ ^ 2 - T q ^ 2) • (1 : Rk) +
            chi q k.1 • (1 : Rk) * (chi q k.1 • (1 : Rk)) +
            (chi q tj₁ * chi q tj₂ * chi q tj₃) • (chi q k.1 • (1 : Rk)) =
            awOmegaVal q tj₁ tj₂ tj₃ k.1 • (1 : Rk) := by
          simp only [awOmegaVal, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, ← add_smul]
          congr 1; ring
        rw [hLHS, h, hRHS]
      simp only [AWSectorData.d', Sk, hOm, sub_self]
    -- Define `φk : Rk →ₐ[K] Mat_{d_k}(K)` by restricting `φ_aw_sector k` to `PeirceCorner (c k)`.
    have hφ_ck_one : φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2 (c k) = 1 := by
      have hK_sec : φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2 (awfK K q tj₁ tj₂ tj₃) =
          algebraMap K (Matrix (Fin (blockDim tj₁ tj₂ tj₃ k.1)) (Fin (blockDim tj₁ tj₂ tj₃ k.1)) K)
            (chi q k.1) := by
        rw [Algebra.algebraMap_eq_smul_one]
        change FreeAlgebra.lift K _ (awfGenK K) = _
        simp [awfGenK]
      have haev_alg : ∀ (p : K[X]) (x : K),
          Polynomial.aeval
            (algebraMap K (Matrix (Fin (blockDim tj₁ tj₂ tj₃ k.1)) (Fin (blockDim tj₁ tj₂ tj₃ k.1)) K) x) p =
          algebraMap K (Matrix (Fin (blockDim tj₁ tj₂ tj₃ k.1)) (Fin (blockDim tj₁ tj₂ tj₃ k.1)) K)
            (p.eval x) := fun p x => by
        have h1 := Polynomial.aeval_algHom_apply
          (Algebra.ofId K (Matrix (Fin (blockDim tj₁ tj₂ tj₃ k.1)) (Fin (blockDim tj₁ tj₂ tj₃ k.1)) K))
          x p
        simpa using h1
      simp only [c, lagrangeIdem, ← Polynomial.aeval_algHom_apply, hK_sec, haev_alg,
        Lagrange.eval_basis_self hchi_inj k.2, map_one]
    let φk : Rk →ₐ[K] Matrix (Fin (blockDim tj₁ tj₂ tj₃ k.1)) (Fin (blockDim tj₁ tj₂ tj₃ k.1)) K :=
      { toFun := fun y => φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2 y.val
        map_one' := hφ_ck_one
        map_mul' := fun x y => map_mul (φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2) x.val y.val
        map_zero' := map_zero (φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2)
        map_add' := fun x y => map_add (φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2) x.val y.val
        commutes' := fun a => by
          show φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2 (a • c k) = algebraMap K _ a
          rw [map_smul, hφ_ck_one, Algebra.algebraMap_eq_smul_one] }
    have hφk_proj : ∀ x : R, φk (proj x) = φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2 x := fun x => by
      show φ_aw_sector hq tj₁ tj₂ tj₃ k.1 k.2 (c k * x) = _
      rw [map_mul, hφ_ck_one, one_mul]
    have hφk_surj : Function.Surjective φk := by
      intro M
      obtain ⟨x, hx⟩ := φ_aw_sector_surjective hq tj₁ tj₂ tj₃ k.1 k.2 M
      exact ⟨proj x, by rw [hφk_proj, hx]⟩
    have hspecB_k : Polynomial.aeval Bk (splitPoly (couple tj₂ tj₃) (chi q)) = 0 := by
      rw [Polynomial.aeval_algHom_apply, awf_specB, map_zero]
    have hcplB_ne : (couple tj₂ tj₃).Nonempty := ⟨tj₂ + tj₃, by
      rw [mem_couple_iff]; simp only [absDiff]; omega⟩
    exact ⟨φk, hφk_proj, Sk.bijective_of_d'_zero hd'_zero (couple tj₂ tj₃) hcplB_ne hspecB_k φk hφk_surj⟩
  choose φk hφk_proj hφk_bij using hblock_bij
  -- `φ_aw_full` is the composition of `eBlk` with the coordinatewise bijective map `fun f k => φk k (f k)`!
  have hcomp : (φ_aw_full hq tj₁ tj₂ tj₃ : R → _) =
      (fun (f : ∀ k : {k // k ∈ ts}, PeirceCorner (c k) (hidem k)) k => φk k (f k)) ∘ eBlk := by
    funext x k
    exact (hφk_proj k x).symm
  rw [hcomp]
  refine Function.Bijective.comp ?_ eBlk.bijective
  exact ⟨fun f g hfg => funext fun k => (hφk_bij k).1 (congrFun hfg k),
    fun g => ⟨fun k => (hφk_bij k).2 (g k) |>.choose,
      funext fun k => (hφk_bij k).2 (g k) |>.choose_spec⟩⟩

/-- **Theorem 4 Part 2 (Explicit `j = 7/2` Separation of Conjecture 4.1 vs Conjecture 4.2):**
There exists a positive real `q ∈ (6531/5000, 130621/100000)` at which, for three spin-`7/2`
factors (`tj₁ = tj₂ = tj₃ = 7`):
1. **Conjecture 4.1 HOLDS:** `φ_aw_full` is an isomorphism `AWFull ℂ q 7 7 7 ≃ₐ[ℂ] ∀ k, Mat_{d_k}(ℂ)`.
2. **Conjecture 4.2 FAILS:** in the total-spin `k = 7/2` block (`tk = 7`), `AWBlock ℂ q 7 7 7 7`
   admits a 1-dimensional character above `Mat_8(ℂ)`, so `φ_aw_block` is NOT injective and
   `64 < Module.finrank ℂ (AWBlock ℂ q 7 7 7 7)`. -/
theorem crampe_vinet_zaimi_separation_j72 :
    ∃ (q : ℝ) (hq : 1 < q),
      (6531 / 5000 : ℝ) < q ∧ q < (130621 / 100000 : ℝ) ∧
      Function.Bijective (φ_aw_full (notRootOfUnity_realUnits hq) 7 7 7) ∧
      ¬ Function.Injective
          (φ_aw_block (notRootOfUnity_realUnits hq) 7 7 7 7 (equal_halfint_mem_totalSpins 3)) ∧
      64 < Module.finrank ℂ (AWBlock ℂ (realUnits hq) 7 7 7 7) := by
  obtain ⟨q, hl, hh, hroot⟩ := exists_j72_root
  have hq : 1 < q := by linarith
  have hbij := awFull_bijective_of_diff_inj (notRootOfUnity_realUnits hq) 7 7 7
    (fun k₁ hk₁ k₂ hk₂ j₁ hj₁ j₂ hj₂ heq =>
      j72_diff_inj (le_of_lt hl) (le_of_lt hh) hk₁ hk₂ hj₁ hj₂ heq)
  obtain ⟨_, hninj, hgt⟩ := awBlock_counterexample_of_root (m := 3) hq hroot
  exact ⟨q, hq, hl, hh, hbij, hninj, by simpa using hgt⟩

end SeparationJ72

end CrampeVinetZaimi
