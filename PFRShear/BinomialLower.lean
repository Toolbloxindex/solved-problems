module

public import PFRShear.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Doubled Binomial Lower Bound and Small Binary Witnesses

This module formalizes Section 8 of *Polarizing the Shear in Bounded-Torsion PFR*:

- Binomial distribution `binomLaw n` on `Fin (n + 1)`, exact second and fourth
  central moments of `2 S_n / n - 1`, the analytic bound
  `1 - h_2((1 + x) / 2) <= x^2 / (2 ln 2) + x^4 / 3` on `[-1, 1]`, the
  exchangeability identity `H(S_n) - H(S_{n-1}) = 1 - E[h_2(S_n / n)]`, and
  telescoping entropy growth bounds `H(S_m) <= 2 + (1/2) log_2 m` and
  `H(S_{2m}) - H(S_m) <= 1/2 + 1/m`.
- Modular binomial law `modBinomLaw m` on `ZMod m` (`m >= 2`), modulo-reduction
  entropy loss `2^(1 - m)`, symmetry and doubling convolution identity
  `X + X' ~ X - X' ~ S_{2m} mod m`, central binomial peak bound `C(m, k) / 2^m <= 1 / sqrt m`,
  unimodal subgroup coset mass bound `M_X(H) <= 1/r + 1/sqrt m <= 2 sqrt(q/m)`,
  the universal lower bound `kl_lower_bound_binomial`, and its asymptotic limits.
- Explicit finite binary witnesses on `ZMod 2`:
  `Ber(293 / 1000)` proving `c_KL(2) > 6 / 5` (for both difference and sum signs),
  and `Ber(11 / 100)` proving one-law entropic constant `> 117 / 100` and
  two-law entropic constant `> 117 / 50`.
-/

@[expose] public section

namespace PFRShear

open Finset BigOperators

/-! ## Section 1: Binomial Law, Exact Moments, and Binary Entropy Bound -/

section BinomialLaw

/-- The symmetric binomial law `Bin(n, 1/2)` on `Fin (n + 1)`. -/
noncomputable def binomLaw (n : ℕ) : FinLaw (Fin (n + 1)) where
  p := fun k => (Nat.choose n k.val : ℝ) / (2 : ℝ) ^ n
  nonneg := fun k => by positivity
  sum_eq_one := by
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k => (Nat.choose n k : ℝ))]
    have hsum : (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ)) = (2 : ℝ) ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [hsum, div_self (by positivity)]

lemma binomLaw_p (n : ℕ) (k : Fin (n + 1)) :
    (binomLaw n).p k = (Nat.choose n k.val : ℝ) / (2 : ℝ) ^ n := rfl

lemma binomLaw_p_pos (n : ℕ) (k : Fin (n + 1)) : 0 < (binomLaw n).p k := by
  rw [binomLaw_p]
  have hc : 0 < Nat.choose n k.val := Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt)
  positivity

/-- Pascal-shift summation identity for binomial weights. -/
lemma sum_range_choose_succ (n : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * g k =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (g k + g (k + 1)) := by
  rw [Finset.sum_range_succ']
  have h0 : ((n + 1).choose 0 : ℝ) * g 0 = (n.choose 0 : ℝ) * g 0 := by simp
  rw [h0]
  have hstep : ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℝ) * g (k + 1) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * g (k + 1) +
      ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℝ) * g (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [hstep]
  have htail : ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℝ) * g (k + 1) +
      (n.choose 0 : ℝ) * g 0 = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * g k := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero,
      zero_mul, add_zero, Finset.sum_range_succ']
  have hsplit : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (g k + g (k + 1)) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * g k +
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * g (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  linarith

lemma sum_choose_two_pow (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = (2 : ℝ) ^ n := by
  exact_mod_cast Nat.sum_range_choose n

/-- Exact raw second central moment: `sum C(n, k) (2k - n)^2 = n * 2^n`. -/
lemma sum_choose_sq_centered (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - (n : ℝ)) ^ 2 =
      (n : ℝ) * (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_choose_succ n (fun k => (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2)]
    have hpt : ∀ k : ℕ,
        (n.choose k : ℝ) * ((2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 +
          (2 * ((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2) =
        2 * ((n.choose k : ℝ) * (2 * (k : ℝ) - (n : ℝ)) ^ 2) + 2 * (n.choose k : ℝ) := by
      intro k; push_cast; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ih, sum_choose_two_pow]
    push_cast; ring

/-- Exact raw fourth central moment: `sum C(n, k) (2k - n)^4 = (3 n^2 - 2 n) * 2^n`. -/
lemma sum_choose_pow4_centered (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - (n : ℝ)) ^ 4 =
      (3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) * (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_choose_succ n (fun k => (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 4)]
    have hpt : ∀ k : ℕ,
        (n.choose k : ℝ) * ((2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 4 +
          (2 * ((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 4) =
        2 * ((n.choose k : ℝ) * (2 * (k : ℝ) - (n : ℝ)) ^ 4) +
        12 * ((n.choose k : ℝ) * (2 * (k : ℝ) - (n : ℝ)) ^ 2) +
        2 * (n.choose k : ℝ) := by
      intro k; push_cast; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ih, sum_choose_sq_centered,
      sum_choose_two_pow]
    push_cast; ring

/-- Exact second moment `E[(2 S_n / n - 1)^2] = 1 / n` for `n >= 1`. -/
theorem binomLaw_moment2 {n : ℕ} (hn : 1 ≤ n) :
    ∑ k : Fin (n + 1), (binomLaw n).p k * (2 * (k.val : ℝ) / (n : ℝ) - 1) ^ 2 = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  simp_rw [binomLaw_p]
  rw [Fin.sum_univ_eq_sum_range (fun k => ((n.choose k : ℝ) / (2 : ℝ) ^ n) *
    (2 * (k : ℝ) / (n : ℝ) - 1) ^ 2)]
  have hrew : ∀ k : ℕ, ((n.choose k : ℝ) / (2 : ℝ) ^ n) * (2 * (k : ℝ) / (n : ℝ) - 1) ^ 2 =
      ((n.choose k : ℝ) * (2 * (k : ℝ) - (n : ℝ)) ^ 2) / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) := by
    intro k
    field_simp [ne_of_gt hn_pos, ne_of_gt h2n]
  simp_rw [hrew, ← Finset.sum_div, sum_choose_sq_centered]
  field_simp [ne_of_gt hn_pos, ne_of_gt h2n]

/-- Exact fourth moment `E[(2 S_n / n - 1)^4] = (3 n^2 - 2 n) / n^4` for `n >= 1`. -/
theorem binomLaw_moment4 {n : ℕ} (hn : 1 ≤ n) :
    ∑ k : Fin (n + 1), (binomLaw n).p k * (2 * (k.val : ℝ) / (n : ℝ) - 1) ^ 4 =
      (3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) / (n : ℝ) ^ 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  simp_rw [binomLaw_p]
  rw [Fin.sum_univ_eq_sum_range (fun k => ((n.choose k : ℝ) / (2 : ℝ) ^ n) *
    (2 * (k : ℝ) / (n : ℝ) - 1) ^ 4)]
  have hrew : ∀ k : ℕ, ((n.choose k : ℝ) / (2 : ℝ) ^ n) * (2 * (k : ℝ) / (n : ℝ) - 1) ^ 4 =
      ((n.choose k : ℝ) * (2 * (k : ℝ) - (n : ℝ)) ^ 4) / ((n : ℝ) ^ 4 * (2 : ℝ) ^ n) := by
    intro k
    field_simp [ne_of_gt hn_pos, ne_of_gt h2n]
  simp_rw [hrew, ← Finset.sum_div, sum_choose_pow4_centered]
  field_simp [ne_of_gt hn_pos, ne_of_gt h2n]

/-! ### Analytic Bound for `1 - binEntropy ((1 + x) / 2)` -/

private noncomputable def entGapNat (x : ℝ) : ℝ :=
  ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x)

private lemma one_sub_binEntropy_eq_div_log2 {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    1 - binEntropy ((1 + x) / 2) = entGapNat x / Real.log 2 := by
  unfold binEntropy eta entGapNat
  have h1mx : 1 - (1 + x) / 2 = (1 - x) / 2 := by ring
  rw [h1mx, logb_two_eq, logb_two_eq]
  have hln2 : Real.log 2 ≠ 0 := ne_of_gt log2_pos
  have hplus : ((1 + x) / 2) * Real.log ((1 + x) / 2) =
      ((1 + x) / 2) * Real.log (1 + x) - ((1 + x) / 2) * Real.log 2 := by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ 1 + x by linarith) with h0 | hpos
    · rw [← h0]; ring
    · rw [Real.log_div (ne_of_gt hpos) (by norm_num)]; ring
  have hminus : ((1 - x) / 2) * Real.log ((1 - x) / 2) =
      ((1 - x) / 2) * Real.log (1 - x) - ((1 - x) / 2) * Real.log 2 := by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ 1 - x by linarith) with h0 | hpos
    · rw [← h0]; ring
    · rw [Real.log_div (ne_of_gt hpos) (by norm_num)]; ring
  field_simp [hln2]
  linarith

private lemma hasDerivAt_entGapNat {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    HasDerivAt entGapNat ((Real.log (1 + x) - Real.log (1 - x)) / 2) x := by
  unfold entGapNat
  have h1p : 1 + x ≠ 0 := by linarith
  have h1m : 1 - x ≠ 0 := by linarith
  have d1 : HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) x := by
    simpa using ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).div_const 2
  have d2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
    have h := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log h1p
    simpa using h
  have d3 : HasDerivAt (fun t : ℝ => (1 - t) / 2) (-1 / 2) x := by
    simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).div_const 2
  have d4 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by
    have h := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log h1m
    simpa using h
  have hsum := (d1.mul d2).add (d3.mul d4)
  convert hsum using 1
  field_simp [h1p, h1m]
  ring

private lemma hasDerivAt_entGapNat_deriv {x : ℝ} (hx0 : -1 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ => (Real.log (1 + t) - Real.log (1 - t)) / 2) (1 / (1 - x ^ 2)) x := by
  have h1p : 1 + x ≠ 0 := by linarith
  have h1m : 1 - x ≠ 0 := by linarith
  have h1m2 : 1 - x ^ 2 ≠ 0 := by nlinarith
  have d2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
    simpa using ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log h1p
  have d4 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by
    simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log h1m
  have h := (d2.sub d4).div_const 2
  convert h using 1
  field_simp [h1p, h1m, h1m2]
  ring

private lemma entGapNat_le_quad_quartic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    entGapNat x ≤ x ^ 2 / 2 + (Real.log 2 - 1 / 2) * x ^ 4 := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp [entGapNat]
  let h : ℝ → ℝ := fun t => entGapNat t - t ^ 2 / 2
  let h' : ℝ → ℝ := fun t => (Real.log (1 + t) - Real.log (1 - t)) / 2 - t
  let h'' : ℝ → ℝ := fun t => t ^ 2 / (1 - t ^ 2)
  have hh_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt h (h' t) t := by
    intro t ht
    have hd1 := hasDerivAt_entGapNat (by linarith [ht.1]) ht.2
    have hd2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      simpa using this
    exact hd1.sub hd2
  have hh'_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt h' (h'' t) t := by
    intro t ht
    have hd1 := hasDerivAt_entGapNat_deriv (by linarith [ht.1]) ht.2
    have hd := hd1.sub (hasDerivAt_id' t)
    have h1m2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hval : 1 / (1 - t ^ 2) - 1 = h'' t := by
      dsimp [h'']; field_simp [h1m2]; ring
    exact hval ▸ hd
  have hh''_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt h'' (2 * t / (1 - t ^ 2) ^ 2) t := by
    intro t ht
    have h1m2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have dnum : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have dden : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
      simpa using dnum.const_sub 1
    have hd := dnum.div dden h1m2
    have hval : (2 * t * (1 - t ^ 2) - t ^ 2 * -(2 * t)) / (1 - t ^ 2) ^ 2 =
        2 * t / (1 - t ^ 2) ^ 2 := by
      field_simp [h1m2]; ring
    exact hval ▸ hd
  let k : ℝ → ℝ := fun t => t * h' t - 4 * h t
  let k' : ℝ → ℝ := fun t => t * h'' t - 3 * h' t
  have hk_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt k (k' t) t := by
    intro t ht
    have hd := ((hasDerivAt_id' t).mul (hh'_deriv t ht)).sub ((hh_deriv t ht).const_mul 4)
    have hval : 1 * h' t + t * h'' t - 4 * h' t = k' t := by dsimp [k']; ring
    exact hval ▸ hd
  have hk'_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt k' (2 * t ^ 4 / (1 - t ^ 2) ^ 2) t := by
    intro t ht
    have h1m2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hd := ((hasDerivAt_id' t).mul (hh''_deriv t ht)).sub ((hh'_deriv t ht).const_mul 3)
    have hval : 1 * h'' t + t * (2 * t / (1 - t ^ 2) ^ 2) - 3 * h'' t =
        2 * t ^ 4 / (1 - t ^ 2) ^ 2 := by
      dsimp [h'']; field_simp [h1m2]; ring
    exact hval ▸ hd
  have hk'_mono : MonotoneOn k' (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun t ht => (hk'_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      exact (hk'_deriv t ⟨le_of_lt ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      rw [(hk'_deriv t ⟨le_of_lt ht.1, ht.2⟩).deriv]
      positivity
  have hk'_nonneg : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ k' t := by
    intro t ht
    have h0 : k' 0 = 0 := by simp [k', h'', h']
    rw [← h0]
    exact hk'_mono ⟨le_refl 0, by norm_num⟩ ht ht.1
  have hk_mono : MonotoneOn k (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun t ht => (hk_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      exact (hk_deriv t ⟨le_of_lt ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      rw [(hk_deriv t ⟨le_of_lt ht.1, ht.2⟩).deriv]
      exact hk'_nonneg t ⟨le_of_lt ht.1, ht.2⟩
  have hk_nonneg : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ k t := by
    intro t ht
    have h0 : k 0 = 0 := by simp [k, h', h, entGapNat]
    rw [← h0]
    exact hk_mono ⟨le_refl 0, by norm_num⟩ ht ht.1
  let q : ℝ → ℝ := fun t => h t / t ^ 4
  have hcont_ent : Continuous entGapNat := by
    unfold entGapNat
    have h1 : Continuous (fun t : ℝ => ((1 + t) * Real.log (1 + t)) / 2) :=
      (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).div_const 2
    have h2 : Continuous (fun t : ℝ => ((1 - t) * Real.log (1 - t)) / 2) :=
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).div_const 2
    have heq : (fun t : ℝ => ((1 + t) / 2) * Real.log (1 + t) +
        ((1 - t) / 2) * Real.log (1 - t)) =
        fun t => ((1 + t) * Real.log (1 + t)) / 2 + ((1 - t) * Real.log (1 - t)) / 2 := by
      funext t; ring
    rw [heq]
    exact h1.add h2
  have hcont_h : Continuous h := hcont_ent.sub ((continuous_pow 2).div_const 2)
  have hq_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt q (k t / t ^ 5) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have ht4 : t ^ 4 ≠ 0 := pow_ne_zero 4 ht0
    have hd := (hh_deriv t ⟨le_of_lt ht.1, ht.2⟩).div (hasDerivAt_pow 4 t) ht4
    convert hd using 1
    dsimp [k]
    field_simp [ht0]
  have hq_mono : MonotoneOn q (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
    · exact hcont_h.continuousOn.div (continuous_pow 4).continuousOn
        (fun t ht => pow_ne_zero 4 (ne_of_gt ht.1))
    · intro t ht
      rw [interior_Ioc] at ht
      exact (hq_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hq_deriv t ht).deriv]
      exact div_nonneg (hk_nonneg t ⟨le_of_lt ht.1, ht.2⟩) (le_of_lt (pow_pos ht.1 5))
  have hle : q x ≤ q 1 := hq_mono ⟨hxpos, hx1⟩ ⟨by norm_num, le_refl 1⟩ hx1
  have hq1 : q 1 = Real.log 2 - 1 / 2 := by
    simp [q, h, entGapNat]; norm_num
  rw [hq1] at hle
  have hx4 : 0 < x ^ 4 := by positivity
  have hmul : h x ≤ (Real.log 2 - 1 / 2) * x ^ 4 := (div_le_iff₀ hx4).mp hle
  dsimp [h] at hmul
  linarith

/-- Key analytic entropy inequality: for all `x in [-1, 1]`,
    `1 - h_2((1 + x) / 2) <= x^2 / (2 ln 2) + x^4 / 3`. -/
theorem one_sub_binEntropy_le {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 1) :
    1 - binEntropy ((1 + x) / 2) ≤ x ^ 2 / (2 * Real.log 2) + x ^ 4 / 3 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      1 - binEntropy ((1 + y) / 2) ≤ y ^ 2 / (2 * Real.log 2) + y ^ 4 / 3 := by
    intro y hy0 hy1
    rw [one_sub_binEntropy_eq_div_log2 (by linarith) hy1]
    have hln2_pos : 0 < Real.log 2 := log2_pos
    have hln2_le : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
    have h1 := entGapNat_le_quad_quartic hy0 hy1
    have h2 : entGapNat y / Real.log 2 ≤
        (y ^ 2 / 2 + (Real.log 2 - 1 / 2) * y ^ 4) / Real.log 2 :=
      div_le_div_of_nonneg_right h1 (le_of_lt hln2_pos)
    have h3 : (Real.log 2 - 1 / 2) / Real.log 2 ≤ 1 / 3 := by
      rw [div_le_iff₀ hln2_pos]
      linarith
    have hy4 : 0 ≤ y ^ 4 := by positivity
    have h4 : (y ^ 2 / 2 + (Real.log 2 - 1 / 2) * y ^ 4) / Real.log 2 =
        y ^ 2 / (2 * Real.log 2) + ((Real.log 2 - 1 / 2) / Real.log 2) * y ^ 4 := by
      field_simp [ne_of_gt hln2_pos]
    have h5 : ((Real.log 2 - 1 / 2) / Real.log 2) * y ^ 4 ≤ (1 / 3) * y ^ 4 :=
      mul_le_mul_of_nonneg_right h3 hy4
    linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx hx1
  · have hsymm : binEntropy ((1 + x) / 2) = binEntropy ((1 + (-x)) / 2) := by
      have harg : (1 + (-x)) / 2 = 1 - (1 + x) / 2 := by ring
      rw [harg, binEntropy_symm]
    rw [hsymm]
    have h := hnonneg (-x) (by linarith) (by linarith)
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    rwa [h2, h4] at h

/-! ### Exchangeability Identity and Entropy Growth of `binomLaw` -/

/-- Fair coin distribution on `Bool`. -/
noncomputable def fairBit : FinLaw Bool where
  p := fun _ => 1 / 2
  nonneg := fun _ => by norm_num
  sum_eq_one := by simp

lemma shannonH_fairBit : shannonH fairBit = 1 := by
  unfold shannonH fairBit eta
  simp only [Fintype.sum_bool, one_div, logb_two_inv, logb_two_two]
  ring

/-- Exchangeability identity: for `n >= 1`,
    `H(S_n) - H(S_{n-1}) = 1 - sum_k P(S_n = k) h_2(k / n)`. -/
theorem shannonH_binomLaw_sub {n : ℕ} (hn : 1 ≤ n) :
    shannonH (binomLaw n) - shannonH (binomLaw (n - 1)) =
      1 - ∑ k : Fin (n + 1), (binomLaw n).p k * binEntropy ((k.val : ℝ) / (n : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  let φ : Fin (m + 1) × Bool → Bool × Fin (m + 2) :=
    fun p => (p.2, ⟨p.1.val + if p.2 then 1 else 0, by cases p.2 <;> simp <;> omega⟩)
  let ψ : Bool × Fin (m + 2) → Fin (m + 1) × Bool :=
    fun q => (if q.1 then ⟨min (q.2.val - 1) m, by omega⟩ else ⟨min q.2.val m, by omega⟩, q.1)
  have hψφ : ∀ p : Fin (m + 1) × Bool, ψ (φ p) = p := by
    rintro ⟨⟨s, hs⟩, b⟩
    cases b <;> simp [φ, ψ] <;> omega
  let J : FinLaw (Bool × Fin (m + 2)) := ((binomLaw m).prod fairBit).map φ
  have hHJ : shannonH J = shannonH (binomLaw m) + 1 := by
    have hbij : shannonH J = shannonH ((binomLaw m).prod fairBit) :=
      shannonH_map_eq_self_of_bij ((binomLaw m).prod fairBit) φ ψ hψφ
    rw [hbij, shannonH_prod, shannonH_fairBit]
  have hJ_false : ∀ k : Fin (m + 2),
      J.p (false, k) = (Nat.choose m k.val : ℝ) / (2 : ℝ) ^ (m + 1) := by
    intro ⟨k, hk⟩
    classical
    unfold J
    rw [FinLaw.map_p]
    by_cases hkm : k < m + 1
    · have hfilt : Finset.univ.filter (fun p : Fin (m + 1) × Bool => φ p = (false, ⟨k, hk⟩)) =
          {(⟨k, hkm⟩, false)} := by
        ext ⟨⟨s, hs⟩, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq, φ, Fin.mk.injEq]
        constructor
        · rintro ⟨rfl, h2⟩; simp at h2; exact ⟨h2, rfl⟩
        · rintro ⟨rfl, rfl⟩; simp
      rw [hfilt, Finset.sum_singleton]
      simp [FinLaw.prod, binomLaw, fairBit, pow_succ]
      ring
    · have hk_eq : k = m + 1 := by omega
      have hfilt : Finset.univ.filter (fun p : Fin (m + 1) × Bool => φ p = (false, ⟨k, hk⟩)) = ∅ := by
        ext ⟨⟨s, hs⟩, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          Prod.mk.injEq, φ, Fin.mk.injEq]
        rintro ⟨rfl, h2⟩
        simp at h2
        omega
      rw [hfilt, Finset.sum_empty]
      simp [hk_eq]
  have hJ_true : ∀ k : Fin (m + 2),
      J.p (true, k) =
        (if k.val = 0 then (0 : ℝ) else (Nat.choose m (k.val - 1) : ℝ)) / (2 : ℝ) ^ (m + 1) := by
    intro ⟨k, hk⟩
    classical
    unfold J
    rw [FinLaw.map_p]
    by_cases hk0 : k = 0
    · have hfilt : Finset.univ.filter (fun p : Fin (m + 1) × Bool => φ p = (true, ⟨k, hk⟩)) = ∅ := by
        ext ⟨⟨s, hs⟩, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          Prod.mk.injEq, φ, Fin.mk.injEq]
        rintro ⟨rfl, h2⟩
        simp at h2
        omega
      rw [hfilt, Finset.sum_empty]
      simp [hk0]
    · have hkm : k - 1 < m + 1 := by omega
      have hfilt : Finset.univ.filter (fun p : Fin (m + 1) × Bool => φ p = (true, ⟨k, hk⟩)) =
          {(⟨k - 1, hkm⟩, true)} := by
        ext ⟨⟨s, hs⟩, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq, φ, Fin.mk.injEq]
        constructor
        · rintro ⟨rfl, h2⟩; simp at h2; exact ⟨by omega, rfl⟩
        · rintro ⟨rfl, rfl⟩; simp; omega
      rw [hfilt, Finset.sum_singleton]
      simp only [FinLaw.prod, binomLaw, fairBit, hk0, ↓reduceIte, pow_succ]
      ring
  have hJsnd : J.snd = binomLaw (m + 1) := by
    ext ⟨k, hk⟩
    rw [FinLaw.snd_p, Fintype.sum_bool, hJ_true, hJ_false, binomLaw_p]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [← add_div, Nat.choose_succ_succ, Nat.cast_add]
  have hcond_H : ∀ k : Fin (m + 2),
      shannonH (J.condSnd k) = binEntropy ((k.val : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    intro k
    have hkpos : 0 < J.snd.p k := by rw [hJsnd]; exact binomLaw_p_pos (m + 1) k
    have hpT : (J.condSnd k).p true = (k.val : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [J.condSnd_p_of_pos hkpos true, hJsnd, hJ_true k, binomLaw_p]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      have hcpos : (0 : ℝ) < (Nat.choose (m + 1) k.val : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt))
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      cases hkv : k.val with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hchoose : (m + 1) * Nat.choose m k' = (k' + 1) * Nat.choose (m + 1) (k' + 1) := by
          have := Nat.add_one_mul_choose_eq m k'
          linarith
        have hchooseR : ((m + 1 : ℕ) : ℝ) * (Nat.choose m k' : ℝ) =
            ((k' + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k' + 1) : ℝ) := by exact_mod_cast hchoose
        rw [hkv] at hcpos
        rw [div_div_div_cancel_right₀ (ne_of_gt h2pos), div_eq_div_iff (ne_of_gt hcpos) (ne_of_gt hm1pos)]
        linarith
    have hpF : (J.condSnd k).p false = 1 - (k.val : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      have hsum := (J.condSnd k).sum_eq_one
      rw [Fintype.sum_bool, hpT] at hsum
      linarith
    unfold shannonH binEntropy
    rw [Fintype.sum_bool, hpT, hpF]
  have hchain := chain_rule J
  rw [hHJ, hJsnd] at hchain
  unfold condH at hchain
  rw [hJsnd] at hchain
  simp_rw [hcond_H] at hchain
  linarith

/-- One-step binomial entropy increment bound: for `n >= 1`,
    `H(S_n) - H(S_{n-1}) <= 1 / (2 n ln 2) + 1 / n^2`. -/
theorem shannonH_binomLaw_step_le {n : ℕ} (hn : 1 ≤ n) :
    shannonH (binomLaw n) - shannonH (binomLaw (n - 1)) ≤
      1 / (2 * (n : ℝ) * Real.log 2) + 1 / (n : ℝ) ^ 2 := by
  rw [shannonH_binomLaw_sub hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 1 - ∑ k : Fin (n + 1), (binomLaw n).p k * binEntropy ((k.val : ℝ) / (n : ℝ)) =
      ∑ k : Fin (n + 1), (binomLaw n).p k * (1 - binEntropy ((k.val : ℝ) / (n : ℝ))) := by
    have hsum1 : ∑ k : Fin (n + 1), (binomLaw n).p k * (1 : ℝ) = 1 := by
      simp_rw [mul_one]; exact (binomLaw n).sum_eq_one
    simp_rw [mul_sub, Finset.sum_sub_distrib, hsum1]
  rw [h1]
  have hpt : ∀ k : Fin (n + 1),
      (binomLaw n).p k * (1 - binEntropy ((k.val : ℝ) / (n : ℝ))) ≤
        (binomLaw n).p k *
          ((2 * (k.val : ℝ) / (n : ℝ) - 1) ^ 2 / (2 * Real.log 2) +
            (2 * (k.val : ℝ) / (n : ℝ) - 1) ^ 4 / 3) := by
    intro k
    refine mul_le_mul_of_nonneg_left ?_ ((binomLaw n).nonneg k)
    have hk_le : (k.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    have harg : (k.val : ℝ) / (n : ℝ) = (1 + (2 * (k.val : ℝ) / (n : ℝ) - 1)) / 2 := by ring
    rw [harg]
    refine one_sub_binEntropy_le ?_ ?_
    · have : (0 : ℝ) ≤ 2 * (k.val : ℝ) / (n : ℝ) := by positivity
      linarith
    · have : (k.val : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hk_le
      linarith
  calc
    ∑ k : Fin (n + 1), (binomLaw n).p k * (1 - binEntropy ((k.val : ℝ) / (n : ℝ)))
        ≤ ∑ k : Fin (n + 1), (binomLaw n).p k *
            ((2 * (k.val : ℝ) / (n : ℝ) - 1) ^ 2 / (2 * Real.log 2) +
              (2 * (k.val : ℝ) / (n : ℝ) - 1) ^ 4 / 3) :=
          Finset.sum_le_sum (fun k _ => hpt k)
    _ = (∑ k : Fin (n + 1), (binomLaw n).p k * (2 * (k.val : ℝ) / (n : ℝ) - 1) ^ 2) /
          (2 * Real.log 2) +
        (∑ k : Fin (n + 1), (binomLaw n).p k * (2 * (k.val : ℝ) / (n : ℝ) - 1) ^ 4) / 3 := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div]
    _ = (1 / (n : ℝ)) / (2 * Real.log 2) +
        ((3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) / (n : ℝ) ^ 4) / 3 := by
          rw [binomLaw_moment2 hn, binomLaw_moment4 hn]
    _ ≤ 1 / (2 * (n : ℝ) * Real.log 2) + 1 / (n : ℝ) ^ 2 := by
          have hln2 : 0 < Real.log 2 := log2_pos
          have hterm1 : (1 / (n : ℝ)) / (2 * Real.log 2) = 1 / (2 * (n : ℝ) * Real.log 2) := by
            field_simp [ne_of_gt hn_pos, ne_of_gt hln2]
          have hterm2 : ((3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) / (n : ℝ) ^ 4) / 3 ≤ 1 / (n : ℝ) ^ 2 := by
            have hdiff : 1 / (n : ℝ) ^ 2 - ((3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) / (n : ℝ) ^ 4) / 3 =
                2 / (3 * (n : ℝ) ^ 3) := by
              field_simp [ne_of_gt hn_pos]; ring
            have hpos : (0 : ℝ) ≤ 2 / (3 * (n : ℝ) ^ 3) := by positivity
            linarith
          linarith

lemma shannonH_binomLaw_one : shannonH (binomLaw 1) = 1 := by
  unfold shannonH binomLaw eta
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, pow_one, Fin.val_one,
    Nat.choose_self, one_div, logb_two_inv, logb_two_two]
  ring

private lemma inv_le_log_sub_log {n : ℕ} (hn : 2 ≤ n) :
    1 / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hnm1_pos hn_pos)
  rw [Real.log_div (ne_of_gt hnm1_pos) (ne_of_gt hn_pos), hcast] at hlog
  have hsub : ((n : ℝ) - 1) / (n : ℝ) - 1 = -(1 / (n : ℝ)) := by
    field_simp [ne_of_gt hn_pos]; ring
  rw [hsub] at hlog
  rw [hcast]
  linarith

private lemma inv_sq_le_inv_sub_inv {n : ℕ} (hn : 2 ≤ n) :
    1 / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  have hdiff : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) - 1 / (n : ℝ) ^ 2 =
      1 / (((n : ℝ) - 1) * (n : ℝ) ^ 2) := by
    have hnm1 : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp [ne_of_gt hn_pos, hnm1]; ring
  have hpos : (0 : ℝ) ≤ 1 / (((n : ℝ) - 1) * (n : ℝ) ^ 2) := by
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  linarith

private lemma sum_Icc_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (a + 1) b, (f k - f (k - 1)) = f b - f a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := by omega
      have hIcc : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : b + 1 ∉ Finset.Icc (a + 1) b := by simp
      rw [hIcc, Finset.sum_insert hnotmem, ih hab']
      simp only [Nat.add_sub_cancel]
      ring

/-- Upper bound `H(S_m) <= 2 + (1/2) log_2 m` for all `m >= 2`. -/
theorem shannonH_binomLaw_le {m : ℕ} (hm : 2 ≤ m) :
    shannonH (binomLaw m) ≤ 2 + (1 / 2) * Real.logb 2 (m : ℝ) := by
  have htele := sum_Icc_telescope (fun k => shannonH (binomLaw k)) (a := 1) (b := m) (by omega)
  have hsum_step : ∑ k ∈ Finset.Icc 2 m,
      (shannonH (binomLaw k) - shannonH (binomLaw (k - 1))) ≤
      ∑ k ∈ Finset.Icc 2 m, (1 / (2 * (k : ℝ) * Real.log 2) + 1 / (k : ℝ) ^ 2) :=
    Finset.sum_le_sum (fun k hk => shannonH_binomLaw_step_le (by
      simp only [Finset.mem_Icc] at hk; omega))
  have hsum_log : ∑ k ∈ Finset.Icc 2 m, 1 / (k : ℝ) ≤ Real.log (m : ℝ) := by
    calc
      ∑ k ∈ Finset.Icc 2 m, 1 / (k : ℝ)
          ≤ ∑ k ∈ Finset.Icc 2 m, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum (fun k hk => inv_le_log_sub_log (Finset.mem_Icc.mp hk).1)
      _ = Real.log (m : ℝ) - Real.log ((1 : ℕ) : ℝ) :=
            sum_Icc_telescope (fun k => Real.log (k : ℝ)) (a := 1) (b := m) (by omega)
      _ = Real.log (m : ℝ) := by simp
  have hsum_sq : ∑ k ∈ Finset.Icc 2 m, 1 / (k : ℝ) ^ 2 ≤ 1 := by
    calc
      ∑ k ∈ Finset.Icc 2 m, 1 / (k : ℝ) ^ 2
          ≤ ∑ k ∈ Finset.Icc 2 m, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
            Finset.sum_le_sum (fun k hk => inv_sq_le_inv_sub_inv (Finset.mem_Icc.mp hk).1)
      _ = -(∑ k ∈ Finset.Icc 2 m, (1 / (k : ℝ) - 1 / ((k - 1 : ℕ) : ℝ))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl (fun k _ => by ring)
      _ = -(1 / (m : ℝ) - 1 / ((1 : ℕ) : ℝ)) := by
            rw [sum_Icc_telescope (fun k => 1 / (k : ℝ)) (a := 1) (b := m) (by omega)]
      _ ≤ 1 := by
            have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
            have : (0 : ℝ) < 1 / (m : ℝ) := by positivity
            simp only [Nat.cast_one, div_one]
            linarith
  have hln2 : 0 < Real.log 2 := log2_pos
  have hsplit : ∑ k ∈ Finset.Icc 2 m, (1 / (2 * (k : ℝ) * Real.log 2) + 1 / (k : ℝ) ^ 2) =
      (∑ k ∈ Finset.Icc 2 m, 1 / (k : ℝ)) / (2 * Real.log 2) +
      ∑ k ∈ Finset.Icc 2 m, 1 / (k : ℝ) ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have hdiv : (∑ k ∈ Finset.Icc 2 m, 1 / (k : ℝ)) / (2 * Real.log 2) ≤
      (1 / 2) * Real.logb 2 (m : ℝ) := by
    rw [logb_two_eq]
    have := div_le_div_of_nonneg_right hsum_log (show (0 : ℝ) ≤ 2 * Real.log 2 by positivity)
    linarith [show Real.log (m : ℝ) / (2 * Real.log 2) = (1 / 2) * (Real.log (m : ℝ) / Real.log 2) by ring]
  rw [shannonH_binomLaw_one] at htele
  linarith

/-- Doubling entropy increment bound: `H(S_{2m}) - H(S_m) <= 1/2 + 1/m` for all `m >= 2`. -/
theorem shannonH_binomLaw_double_sub_le {m : ℕ} (hm : 2 ≤ m) :
    shannonH (binomLaw (2 * m)) - shannonH (binomLaw m) ≤ 1 / 2 + 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have htele := sum_Icc_telescope (fun k => shannonH (binomLaw k)) (a := m) (b := 2 * m) (by omega)
  have hsum_step : ∑ k ∈ Finset.Icc (m + 1) (2 * m),
      (shannonH (binomLaw k) - shannonH (binomLaw (k - 1))) ≤
      ∑ k ∈ Finset.Icc (m + 1) (2 * m), (1 / (2 * (k : ℝ) * Real.log 2) + 1 / (k : ℝ) ^ 2) :=
    Finset.sum_le_sum (fun k hk => shannonH_binomLaw_step_le (by
      simp only [Finset.mem_Icc] at hk; omega))
  have hsum_log : ∑ k ∈ Finset.Icc (m + 1) (2 * m), 1 / (k : ℝ) ≤ Real.log 2 := by
    calc
      ∑ k ∈ Finset.Icc (m + 1) (2 * m), 1 / (k : ℝ)
          ≤ ∑ k ∈ Finset.Icc (m + 1) (2 * m), (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum (fun k hk => inv_le_log_sub_log (by
              have := (Finset.mem_Icc.mp hk).1; omega))
      _ = Real.log ((2 * m : ℕ) : ℝ) - Real.log (m : ℝ) :=
            sum_Icc_telescope (fun k => Real.log (k : ℝ)) (a := m) (b := 2 * m) (by omega)
      _ = Real.log 2 := by
            rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (ne_of_gt hm_pos)]
            ring
  have hsum_sq : ∑ k ∈ Finset.Icc (m + 1) (2 * m), 1 / (k : ℝ) ^ 2 ≤ 1 / (m : ℝ) := by
    calc
      ∑ k ∈ Finset.Icc (m + 1) (2 * m), 1 / (k : ℝ) ^ 2
          ≤ ∑ k ∈ Finset.Icc (m + 1) (2 * m), (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
            Finset.sum_le_sum (fun k hk => inv_sq_le_inv_sub_inv (by
              have := (Finset.mem_Icc.mp hk).1; omega))
      _ = -(∑ k ∈ Finset.Icc (m + 1) (2 * m), (1 / (k : ℝ) - 1 / ((k - 1 : ℕ) : ℝ))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl (fun k _ => by ring)
      _ = -(1 / ((2 * m : ℕ) : ℝ) - 1 / (m : ℝ)) := by
            rw [sum_Icc_telescope (fun k => 1 / (k : ℝ)) (a := m) (b := 2 * m) (by omega)]
      _ ≤ 1 / (m : ℝ) := by
            have : (0 : ℝ) < 1 / ((2 * m : ℕ) : ℝ) := by positivity
            linarith
  have hln2 : 0 < Real.log 2 := log2_pos
  have hsplit : ∑ k ∈ Finset.Icc (m + 1) (2 * m),
      (1 / (2 * (k : ℝ) * Real.log 2) + 1 / (k : ℝ) ^ 2) =
      (∑ k ∈ Finset.Icc (m + 1) (2 * m), 1 / (k : ℝ)) / (2 * Real.log 2) +
      ∑ k ∈ Finset.Icc (m + 1) (2 * m), 1 / (k : ℝ) ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have hdiv : (∑ k ∈ Finset.Icc (m + 1) (2 * m), 1 / (k : ℝ)) / (2 * Real.log 2) ≤ 1 / 2 := by
    have := div_le_div_of_nonneg_right hsum_log (show (0 : ℝ) ≤ 2 * Real.log 2 by positivity)
    have heq : Real.log 2 / (2 * Real.log 2) = 1 / 2 := by field_simp [ne_of_gt hln2]
    linarith
  linarith

end BinomialLaw

/-! ## Section 2: Modular Binomial Law, Unimodal Coset Bound, and Universal Lower Bound -/

section ModularBinomial

/-- The modular binomial law `S_m mod m` on `ZMod m`. -/
noncomputable def modBinomLaw (m : ℕ) [NeZero m] : FinLaw (ZMod m) :=
  (binomLaw m).map (fun k : Fin (m + 1) => (k.val : ZMod m))

/-- The doubled modular binomial law `S_{2m} mod m` on `ZMod m`. -/
noncomputable def modBinomLaw2 (m : ℕ) [NeZero m] : FinLaw (ZMod m) :=
  (binomLaw (2 * m)).map (fun k : Fin (2 * m + 1) => (k.val : ZMod m))

lemma modBinomLaw_p_zero {m : ℕ} (hm : 2 ≤ m) [NeZero m] :
    (modBinomLaw m).p 0 = 2 / (2 : ℝ) ^ m := by
  classical
  unfold modBinomLaw
  rw [FinLaw.map_p]
  let k0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
  let km : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  have hne : k0 ≠ km := by
    intro h
    have := congrArg Fin.val h
    simp [k0, km] at this
    omega
  have hfilt : Finset.univ.filter (fun k : Fin (m + 1) => (k.val : ZMod m) = 0) = {k0, km} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, ZMod.natCast_eq_zero_iff]
    constructor
    · intro hdvd
      rcases hdvd with ⟨c, hc⟩
      have hk_le : k.val ≤ m := Nat.lt_succ_iff.mp k.isLt
      have hc_le : c ≤ 1 := by nlinarith
      interval_cases c
      · left; ext; simp [k0, hc]
      · right; ext; simp [km, hc]
    · rintro (rfl | rfl)
      · exact dvd_zero m
      · exact dvd_refl m
  rw [hfilt, Finset.sum_pair hne]
  simp only [binomLaw_p, k0, km, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
  ring

private lemma zmod_val_pos {m : ℕ} [NeZero m] {x : ZMod m} (hx : x ≠ 0) : 0 < x.val :=
  Nat.pos_of_ne_zero (fun h => hx (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero]))

lemma modBinomLaw_p_ne_zero {m : ℕ} [NeZero m] {x : ZMod m} (hx : x ≠ 0) :
    (modBinomLaw m).p x = (Nat.choose m x.val : ℝ) / (2 : ℝ) ^ m := by
  classical
  unfold modBinomLaw
  rw [FinLaw.map_p]
  have hxlt : x.val < m := ZMod.val_lt x
  have hxpos : 0 < x.val := zmod_val_pos hx
  let kx : Fin (m + 1) := ⟨x.val, by omega⟩
  have hfilt : Finset.univ.filter (fun k : Fin (m + 1) => (k.val : ZMod m) = x) = {kx} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have hmod : k.val % m = x.val := by
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast] at hv
      have hk_le : k.val ≤ m := Nat.lt_succ_iff.mp k.isLt
      have hk_ne : k.val ≠ m := by
        intro heq; rw [heq, Nat.mod_self] at hmod; omega
      have hk_lt : k.val < m := by omega
      rw [Nat.mod_eq_of_lt hk_lt] at hmod
      ext; exact hmod
    · rintro rfl
      exact ZMod.natCast_zmod_val x
  rw [hfilt, Finset.sum_singleton, binomLaw_p]

/-- Modulo reduction merges only the two endpoint atoms `0` and `m`, costing entropy `2^(1 - m)`. -/
theorem shannonH_binomLaw_sub_modBinomLaw {m : ℕ} (hm : 2 ≤ m) [NeZero m] :
    shannonH (binomLaw m) - shannonH (modBinomLaw m) = (2 : ℝ) ^ (1 - (m : ℤ)) := by
  classical
  let k0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
  let km : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  have hne : k0 ≠ km := by
    intro h; have := congrArg Fin.val h; simp [k0, km] at this; omega
  have hbin : shannonH (binomLaw m) =
      eta (1 / (2 : ℝ) ^ m) + eta (1 / (2 : ℝ) ^ m) +
        ∑ k ∈ (Finset.univ.erase k0).erase km, eta ((binomLaw m).p k) := by
    unfold shannonH
    have h1 := Finset.add_sum_erase Finset.univ (fun k => eta ((binomLaw m).p k)) (Finset.mem_univ k0)
    have hkm_mem : km ∈ Finset.univ.erase k0 :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ km⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase k0) (fun k => eta ((binomLaw m).p k)) hkm_mem
    have hp0 : (binomLaw m).p k0 = 1 / (2 : ℝ) ^ m := by
      simp [binomLaw_p, k0]
    have hpm : (binomLaw m).p km = 1 / (2 : ℝ) ^ m := by
      simp [binomLaw_p, km]
    rw [← h1, ← h2, hp0, hpm]
    ring
  have hmod : shannonH (modBinomLaw m) =
      eta (2 / (2 : ℝ) ^ m) + ∑ x ∈ Finset.univ.erase (0 : ZMod m), eta ((modBinomLaw m).p x) := by
    unfold shannonH
    have h1 := Finset.add_sum_erase Finset.univ (fun x : ZMod m => eta ((modBinomLaw m).p x))
      (Finset.mem_univ (0 : ZMod m))
    rw [← h1, modBinomLaw_p_zero hm]
  have hmid : ∑ k ∈ (Finset.univ.erase k0).erase km, eta ((binomLaw m).p k) =
      ∑ x ∈ Finset.univ.erase (0 : ZMod m), eta ((modBinomLaw m).p x) := by
    refine Finset.sum_bij (fun k _ => (k.val : ZMod m)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      rcases h0 with ⟨c, hc⟩
      have hk_le : k.val ≤ m := Nat.lt_succ_iff.mp k.isLt
      have hc_le : c ≤ 1 := by nlinarith
      interval_cases c
      · exact hk.2 (by ext; simp [k0, hc])
      · exact hk.1 (by ext; simp [km, hc])
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk₁ hk₂
      have hlt1 : k₁.val < m := by
        have := Nat.lt_succ_iff.mp k₁.isLt
        have hne1 : k₁.val ≠ m := fun h => hk₁.1 (by ext; exact h)
        omega
      have hlt2 : k₂.val < m := by
        have := Nat.lt_succ_iff.mp k₂.isLt
        have hne2 : k₂.val ≠ m := fun h => hk₂.1 (by ext; exact h)
        omega
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      exact Fin.ext hv
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
      have hxlt : x.val < m := ZMod.val_lt x
      have hxpos : 0 < x.val := zmod_val_pos hx
      refine ⟨⟨x.val, by omega⟩, ?_, ZMod.natCast_zmod_val x⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => by have := congrArg Fin.val h; dsimp [km] at this; omega,
             fun h => by have := congrArg Fin.val h; dsimp [k0] at this; omega⟩
    · intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      have hlt : k.val < m := by
        have := Nat.lt_succ_iff.mp k.isLt
        have hne1 : k.val ≠ m := fun h => hk.1 (by ext; exact h)
        omega
      have hne0 : (k.val : ZMod m) ≠ 0 := by
        intro h0
        rw [ZMod.natCast_eq_zero_iff] at h0
        have hk0 : k.val = 0 := Nat.eq_zero_of_dvd_of_lt h0 hlt
        exact hk.2 (by ext; exact hk0)
      rw [modBinomLaw_p_ne_zero hne0, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, binomLaw_p]
  rw [hbin, hmod, hmid]
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have heta1 : eta (1 / (2 : ℝ) ^ m) = (m : ℝ) / (2 : ℝ) ^ m := by
    unfold eta
    rw [logb_two_div (by norm_num) h2m_ne, logb_two_one, logb_two_pow, logb_two_two]
    ring
  have heta2 : eta (2 / (2 : ℝ) ^ m) = (2 * (m : ℝ) - 2) / (2 : ℝ) ^ m := by
    unfold eta
    rw [logb_two_div (by norm_num) h2m_ne, logb_two_two, logb_two_pow, logb_two_two]
    ring
  have hzpow : (2 : ℝ) ^ (1 - (m : ℤ)) = 2 / (2 : ℝ) ^ m := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
  rw [heta1, heta2, hzpow]
  ring

/-- Symmetry of the modular binomial law: `(-X) ~ X`. -/
lemma modBinomLaw_neg {m : ℕ} [NeZero m] : (modBinomLaw m).neg = modBinomLaw m := by
  ext x
  rw [FinLaw.neg_p]
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [modBinomLaw_p_ne_zero hnx, modBinomLaw_p_ne_zero hx]
    have hval : (-x).val = m - x.val := by
      have hxlt : x.val < m := ZMod.val_lt x
      have hnxlt : (-x).val < m := ZMod.val_lt (-x)
      have hxpos : 0 < x.val := zmod_val_pos hx
      have hnxpos : 0 < (-x).val := zmod_val_pos hnx
      have hsum0 : ((x.val + (-x).val : ℕ) : ZMod m) = 0 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
      rw [ZMod.natCast_eq_zero_iff] at hsum0
      rcases hsum0 with ⟨c, hc⟩
      have hc_ge : 1 ≤ c := by nlinarith
      have hc_le : c ≤ 1 := by nlinarith
      have hc1 : c = 1 := by omega
      subst hc1
      omega
    rw [hval, Nat.choose_symm (le_of_lt (ZMod.val_lt x))]

/-- Independent sum of two `Bin(m, 1/2)` laws is `Bin(2m, 1/2)` (Vandermonde). -/
lemma binomLaw_add_self (m : ℕ) :
    ((binomLaw m).prod (binomLaw m)).map
      (fun p : Fin (m + 1) × Fin (m + 1) => (⟨p.1.val + p.2.val, by omega⟩ : Fin (2 * m + 1))) =
      binomLaw (2 * m) := by
  classical
  ext ⟨k, hk⟩
  rw [FinLaw.map_p, binomLaw_p]
  have hterm : ∀ p : Fin (m + 1) × Fin (m + 1),
      ((binomLaw m).prod (binomLaw m)).p p =
        ((m.choose p.1.val : ℝ) * (m.choose p.2.val : ℝ)) / (2 : ℝ) ^ (2 * m) := by
    intro p
    simp only [FinLaw.prod, binomLaw_p]
    have hpow : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [← pow_add, two_mul]
    rw [div_mul_div_comm, hpow]
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  have hvand : ((2 * m).choose k : ℝ) =
      ∑ ij ∈ Finset.antidiagonal k, (m.choose ij.1 : ℝ) * (m.choose ij.2 : ℝ) := by
    have h := Nat.add_choose_eq m m k
    rw [← two_mul] at h
    exact_mod_cast h
  rw [hvand]
  let S : Finset (ℕ × ℕ) := (Finset.antidiagonal k).filter (fun ij => ij.1 ≤ m ∧ ij.2 ≤ m)
  have hsub : ∑ ij ∈ Finset.antidiagonal k, (m.choose ij.1 : ℝ) * (m.choose ij.2 : ℝ) =
      ∑ ij ∈ S, (m.choose ij.1 : ℝ) * (m.choose ij.2 : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun ij _ hnot => ?_)
    simp only [S, Finset.mem_filter, not_and] at hnot
    by_cases h1 : ij.1 ≤ m
    · have h2 : m < ij.2 := by
        have := hnot (by assumption)
        omega
      simp [Nat.choose_eq_zero_of_lt h2]
    · have h1' : m < ij.1 := by omega
      simp [Nat.choose_eq_zero_of_lt h1']
  rw [hsub]
  refine Finset.sum_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.mk.injEq] at hp
    simp only [S, Finset.mem_filter, Finset.mem_antidiagonal]
    exact ⟨hp, Nat.lt_succ_iff.mp p.1.isLt, Nat.lt_succ_iff.mp p.2.isLt⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)
  · intro ij hij
    simp only [S, Finset.mem_filter, Finset.mem_antidiagonal] at hij
    refine ⟨(⟨ij.1, Nat.lt_succ_of_le hij.2.1⟩, ⟨ij.2, Nat.lt_succ_of_le hij.2.2⟩), ?_, rfl⟩
    simp [hij.1]
  · intro _ _; rfl

/-- Sum convolution of `modBinomLaw m` with itself equals `modBinomLaw2 m`. -/
theorem modBinomLaw_convAdd (m : ℕ) [NeZero m] :
    (modBinomLaw m).convAdd (modBinomLaw m) = modBinomLaw2 m := by
  let g1 : Fin (m + 1) → ZMod m := fun k => (k.val : ZMod m)
  let g2 : Fin (2 * m + 1) → ZMod m := fun k => (k.val : ZMod m)
  let addFin : Fin (m + 1) × Fin (m + 1) → Fin (2 * m + 1) :=
    fun p => ⟨p.1.val + p.2.val, by omega⟩
  have h1 : (modBinomLaw m).convAdd (modBinomLaw m) =
      ((binomLaw m).prod (binomLaw m)).map (fun p => g1 p.1 + g1 p.2) := by
    unfold FinLaw.convAdd modBinomLaw
    rw [← FinLaw.map_prod_map, FinLaw.map_comp]
    rfl
  have h2 : modBinomLaw2 m = ((binomLaw m).prod (binomLaw m)).map (g2 ∘ addFin) := by
    unfold modBinomLaw2
    rw [← binomLaw_add_self m, FinLaw.map_comp]
  rw [h1, h2]
  congr 1
  funext p
  simp [g1, g2, addFin]

/-- Difference convolution of `modBinomLaw m` with itself also equals `modBinomLaw2 m`. -/
theorem modBinomLaw_convSub (m : ℕ) [NeZero m] :
    (modBinomLaw m).convSub (modBinomLaw m) = modBinomLaw2 m := by
  rw [FinLaw.convSub_eq_convAdd_neg, modBinomLaw_neg, modBinomLaw_convAdd]

/-- Entropy doubling bound for sum convolution on `ZMod m`. -/
theorem shannonH_modBinomLaw_convAdd_sub_le {m : ℕ} (hm : 2 ≤ m) [NeZero m] :
    shannonH ((modBinomLaw m).convAdd (modBinomLaw m)) - shannonH (modBinomLaw m) ≤
      1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ)) := by
  rw [modBinomLaw_convAdd]
  have hmap : shannonH (modBinomLaw2 m) ≤ shannonH (binomLaw (2 * m)) :=
    shannonH_map_le (binomLaw (2 * m)) _
  have hdouble := shannonH_binomLaw_double_sub_le hm
  have hloss := shannonH_binomLaw_sub_modBinomLaw hm
  linarith

/-- Entropy doubling bound for difference convolution on `ZMod m`. -/
theorem shannonH_modBinomLaw_convSub_sub_le {m : ℕ} (hm : 2 ≤ m) [NeZero m] :
    shannonH ((modBinomLaw m).convSub (modBinomLaw m)) - shannonH (modBinomLaw m) ≤
      1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ)) := by
  rw [modBinomLaw_convSub, ← modBinomLaw_convAdd]
  exact shannonH_modBinomLaw_convAdd_sub_le hm

/-! ### Central Binomial Peak Bound and Unimodal Subgroup Coset Bound -/

private lemma two_mul_add_one_mul_choose_sq_le (j : ℕ) :
    (2 * j + 1) * (Nat.choose (2 * j) j) ^ 2 ≤ 4 ^ (2 * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : (j + 1) * Nat.choose (2 * j + 2) (j + 1) =
        2 * (2 * j + 1) * Nat.choose (2 * j) j := by
      have h1 : Nat.choose (2 * j + 2) (j + 1) = 2 * Nat.choose (2 * j + 1) (j + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_symm_half]; ring
      have h2 : (j + 1) * Nat.choose (2 * j + 1) (j + 1) =
          (2 * j + 1) * Nat.choose (2 * j) j := by
        have := Nat.add_one_mul_choose_eq (2 * j) j
        linarith
      calc
        (j + 1) * Nat.choose (2 * j + 2) (j + 1)
            = 2 * ((j + 1) * Nat.choose (2 * j + 1) (j + 1)) := by rw [h1]; ring
        _ = 2 * (2 * j + 1) * Nat.choose (2 * j) j := by rw [h2]; ring
    have hmul : (j + 1) ^ 2 * ((2 * (j + 1) + 1) * (Nat.choose (2 * (j + 1)) (j + 1)) ^ 2) ≤
        (j + 1) ^ 2 * 4 ^ (2 * (j + 1)) := by
      have hsq : ((j + 1) * Nat.choose (2 * j + 2) (j + 1)) ^ 2 =
          (2 * (2 * j + 1) * Nat.choose (2 * j) j) ^ 2 := congrArg (· ^ 2) hstep
      have hlin : (2 * j + 3) * (2 * j + 1) ≤ 4 * (j + 1) ^ 2 := by nlinarith
      have hpow : 4 ^ (2 * (j + 1)) = 16 * 4 ^ (2 * j) := by
        rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]; ring
      calc
        (j + 1) ^ 2 * ((2 * (j + 1) + 1) * (Nat.choose (2 * (j + 1)) (j + 1)) ^ 2)
            = (2 * j + 3) * ((j + 1) * Nat.choose (2 * j + 2) (j + 1)) ^ 2 := by
              rw [show 2 * (j + 1) = 2 * j + 2 by ring]; ring
        _ = (2 * j + 3) * (2 * (2 * j + 1) * Nat.choose (2 * j) j) ^ 2 := by rw [hsq]
        _ = 4 * ((2 * j + 3) * (2 * j + 1)) * ((2 * j + 1) * (Nat.choose (2 * j) j) ^ 2) := by
              ring
        _ ≤ 4 * (4 * (j + 1) ^ 2) * 4 ^ (2 * j) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 4 hlin) ih
        _ = (j + 1) ^ 2 * 4 ^ (2 * (j + 1)) := by rw [hpow]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma succ_mul_choose_middle_sq_le (m : ℕ) :
    (m + 1) * (Nat.choose m (m / 2)) ^ 2 ≤ 4 ^ m := by
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h2 : j + j = 2 * j := by omega
    rw [h2, Nat.mul_div_right j (by norm_num)]
    exact two_mul_add_one_mul_choose_sq_le j
  · have hdiv : (2 * j + 1) / 2 = j := by omega
    rw [hdiv]
    have h2c : Nat.choose (2 * (j + 1)) (j + 1) = 2 * Nat.choose (2 * j + 1) j := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.choose_succ_succ,
        Nat.choose_symm_half]; ring
    have heven := two_mul_add_one_mul_choose_sq_le (j + 1)
    rw [h2c] at heven
    have hmul : 4 * ((2 * j + 1 + 1) * (Nat.choose (2 * j + 1) j) ^ 2) ≤ 4 * 4 ^ (2 * j + 1) := by
      have hpow : 4 ^ (2 * (j + 1)) = 4 * 4 ^ (2 * j + 1) := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, pow_succ]; ring
      calc
        4 * ((2 * j + 1 + 1) * (Nat.choose (2 * j + 1) j) ^ 2)
            ≤ (2 * (j + 1) + 1) * (2 * Nat.choose (2 * j + 1) j) ^ 2 := by nlinarith
        _ ≤ 4 ^ (2 * (j + 1)) := heven
        _ = 4 * 4 ^ (2 * j + 1) := hpow
    exact Nat.le_of_mul_le_mul_left hmul (by norm_num)

/-- Central binomial peak bound: `C(m, k) / 2^m <= 1 / sqrt m` for all `m >= 1` and `k`. -/
theorem choose_div_two_pow_le_inv_sqrt {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (Nat.choose m k : ℝ) / (2 : ℝ) ^ m ≤ 1 / Real.sqrt (m : ℝ) := by
  have hmid : Nat.choose m k ≤ Nat.choose m (m / 2) := Nat.choose_le_middle k m
  have hnat : m * (Nat.choose m k) ^ 2 ≤ 4 ^ m := by
    calc
      m * (Nat.choose m k) ^ 2
          ≤ (m + 1) * (Nat.choose m (m / 2)) ^ 2 :=
            Nat.mul_le_mul (Nat.le_succ m) (Nat.pow_le_pow_left hmid 2)
      _ ≤ 4 ^ m := succ_mul_choose_middle_sq_le m
  have hreal : (m : ℝ) * (Nat.choose m k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by
    have h4 : ((4 : ℕ) ^ m : ℝ) = ((2 : ℝ) ^ m) ^ 2 := by
      push_cast
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
    rw [← h4]
    exact_mod_cast hnat
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_div_iff₀ h2m_pos hsqrt_pos, one_mul]
  have hsq : ((Nat.choose m k : ℝ) * Real.sqrt (m : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hm_pos), mul_comm]
    exact hreal
  nlinarith [mul_nonneg (Nat.cast_nonneg (Nat.choose m k)) (le_of_lt hsqrt_pos)]

private lemma choose_mono_left {m a b : ℕ} (hab : a ≤ b) (hb : b ≤ m / 2) :
    m.choose a ≤ m.choose b := by
  induction hab with
  | refl => exact le_refl _
  | @step c hac ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma choose_anti_right {m a b : ℕ} (ha : m / 2 ≤ a) (hab : a ≤ b) :
    m.choose b ≤ m.choose a := by
  by_cases hbm : b ≤ m
  · rcases eq_or_lt_of_le ha with rfl | halt
    · exact Nat.choose_le_middle b m
    · have ham : a ≤ m := hab.trans hbm
      rw [← Nat.choose_symm hbm, ← Nat.choose_symm ham]
      exact choose_mono_left (Nat.sub_le_sub_left hab m) (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- Unimodal arithmetic progression sampling bound. -/
private lemma unimodal_arithmetic_sum_bound (p : ℕ → ℝ) (m peak q r s : ℕ)
    (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_zero : ∀ i, m < i → p i = 0)
    (hp_sum : ∑ i ∈ Finset.range (m + 1), p i = 1)
    (hp_inc : ∀ a b, a ≤ b → b ≤ peak → p a ≤ p b)
    (hp_dec : ∀ a b, peak ≤ a → a ≤ b → p b ≤ p a)
    (hr : 1 ≤ r) (hqr : q * r = m) :
    (r : ℝ) * (∑ j ∈ Finset.range (q + 1), p (s + j * r)) ≤ 1 + (r : ℝ) * p peak := by
  let b : ℕ → ℝ := fun j => p (s + j * r)
  have hpeak_exists : ∃ t : ℕ, t ≤ q ∧
      (∀ j, j < t → b j ≤ b (j + 1)) ∧ (∀ j, t ≤ j → j < q → b (j + 1) ≤ b j) := by
    by_cases hps : peak < s
    · refine ⟨0, Nat.zero_le q, fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ _ => ?_⟩
      exact hp_dec (s + j * r) (s + (j + 1) * r) (by omega) (by nlinarith)
    · let j0 : ℕ := (peak - s) / r
      have hj0_le : s + j0 * r ≤ peak := by
        have h1 : j0 * r ≤ peak - s := Nat.div_mul_le_self (peak - s) r
        omega
      have hj0_gt : peak < s + (j0 + 1) * r := by
        have h1 : peak - s < (j0 + 1) * r := by
          have := Nat.lt_mul_div_succ (peak - s) (by omega : 0 < r)
          simpa [j0, mul_comm] using this
        omega
      by_cases hqj0 : q ≤ j0
      · refine ⟨q, le_refl q, fun j hj => ?_, fun j hj hlt => absurd hlt (not_lt.mpr hj)⟩
        exact hp_inc (s + j * r) (s + (j + 1) * r) (by nlinarith)
          (le_trans (by nlinarith) hj0_le)
      · by_cases hcmp : b (j0 + 1) ≤ b j0
        · refine ⟨j0, by omega, fun j hj => ?_, fun j hj _ => ?_⟩
          · exact hp_inc (s + j * r) (s + (j + 1) * r) (by nlinarith)
              (le_trans (by nlinarith) hj0_le)
          · rcases eq_or_lt_of_le hj with rfl | hgt
            · exact hcmp
            · exact hp_dec (s + j * r) (s + (j + 1) * r) (by nlinarith) (by nlinarith)
        · refine ⟨j0 + 1, by omega, fun j hj => ?_, fun j hj _ => ?_⟩
          · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
            · exact le_of_lt (lt_of_not_ge hcmp)
            · exact hp_inc (s + j * r) (s + (j + 1) * r) (by nlinarith)
                (le_trans (by nlinarith) hj0_le)
          · exact hp_dec (s + j * r) (s + (j + 1) * r) (by nlinarith) (by nlinarith)
  obtain ⟨t, htq, hinc, hdec⟩ := hpeak_exists
  have hsum_split : ∑ j ∈ Finset.range (q + 1), b j =
      b t + ∑ j ∈ Finset.range q, min (b j) (b (j + 1)) := by
    have h1 : ∑ j ∈ Finset.range q, min (b j) (b (j + 1)) =
        (∑ j ∈ Finset.range t, min (b j) (b (j + 1))) +
        (∑ j ∈ Finset.Ico t q, min (b j) (b (j + 1))) :=
      (Finset.sum_range_add_sum_Ico _ htq).symm
    have hleft : ∑ j ∈ Finset.range t, min (b j) (b (j + 1)) = ∑ j ∈ Finset.range t, b j :=
      Finset.sum_congr rfl (fun j hj => min_eq_left (hinc j (Finset.mem_range.mp hj)))
    have hright : ∑ j ∈ Finset.Ico t q, min (b j) (b (j + 1)) =
        ∑ j ∈ Finset.Ico t q, b (j + 1) :=
      Finset.sum_congr rfl (fun j hj =>
        min_eq_right (hdec j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2))
    have hshift : ∑ j ∈ Finset.Ico t q, b (j + 1) = ∑ j ∈ Finset.Ico (t + 1) (q + 1), b j := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro j₁ _ j₂ _ h; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hfull : ∑ j ∈ Finset.range (q + 1), b j =
        (∑ j ∈ Finset.range (t + 1), b j) + ∑ j ∈ Finset.Ico (t + 1) (q + 1), b j :=
      (Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ htq)).symm
    rw [hfull, Finset.sum_range_succ, h1, hleft, hright, hshift]
    ring
  have hbt_le : b t ≤ p peak := by
    rcases le_total (s + t * r) peak with h | h
    · exact hp_inc _ _ h (le_refl peak)
    · exact hp_dec _ _ (le_refl peak) h
  have hblock : ∀ j ∈ Finset.range q,
      (r : ℝ) * min (b j) (b (j + 1)) ≤ ∑ u ∈ Finset.range r, p (s + j * r + u) := by
    intro j _
    have hpt : ∀ u ∈ Finset.range r, min (b j) (b (j + 1)) ≤ p (s + j * r + u) := by
      intro u hu
      have hu_lt : u < r := Finset.mem_range.mp hu
      rcases le_total (s + j * r + u) peak with hle | hge
      · exact (min_le_left _ _).trans (hp_inc (s + j * r) (s + j * r + u) (by omega) hle)
      · exact (min_le_right _ _).trans
          (hp_dec (s + j * r + u) (s + (j + 1) * r) hge (by nlinarith))
    calc
      (r : ℝ) * min (b j) (b (j + 1))
          = ∑ _u ∈ Finset.range r, min (b j) (b (j + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ u ∈ Finset.range r, p (s + j * r + u) := Finset.sum_le_sum hpt
  have hdouble : ∑ j ∈ Finset.range q, ∑ u ∈ Finset.range r, p (s + j * r + u) ≤ 1 := by
    have hflat : ∑ j ∈ Finset.range q, ∑ u ∈ Finset.range r, p (s + j * r + u) =
        ∑ v ∈ Finset.range m, p (s + v) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun ju _ => ju.1 * r + ju.2) ?_ ?_ ?_ ?_
      · intro ju hju
        simp only [Finset.mem_product, Finset.mem_range] at hju
        simp only [Finset.mem_range]
        nlinarith
      · intro ju₁ hju₁ ju₂ hju₂ heq
        simp only [Finset.mem_product, Finset.mem_range] at hju₁ hju₂
        have hq_eq : ju₁.1 = ju₂.1 := by
          have h1 : (ju₁.1 * r + ju₁.2) / r = ju₁.1 := by
            rw [mul_comm ju₁.1 r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hju₁.2, add_zero]
          have h2 : (ju₂.1 * r + ju₂.2) / r = ju₂.1 := by
            rw [mul_comm ju₂.1 r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hju₂.2, add_zero]
          rw [← h1, heq, h2]
        have hr_eq : ju₁.2 = ju₂.2 := by nlinarith
        exact Prod.ext hq_eq hr_eq
      · intro v hv
        simp only [Finset.mem_range] at hv
        refine ⟨(v / r, v % r), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range]
          exact ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega), Nat.mod_lt v (by omega)⟩
        · have := Nat.div_add_mod v r
          linarith [mul_comm r (v / r)]
      · intro ju _; congr 1; omega
    rw [hflat, ← hp_sum]
    let T := (Finset.range m).filter (fun v => s + v ≤ m)
    have hzero_out : ∑ v ∈ Finset.range m, p (s + v) = ∑ v ∈ T, p (s + v) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun v hv hnot => ?_)
      simp only [T, Finset.mem_filter, hv, true_and, not_le] at hnot
      exact hp_zero (s + v) hnot
    rw [hzero_out]
    have himg : ∑ v ∈ T, p (s + v) = ∑ i ∈ T.image (fun v => s + v), p i := by
      rw [Finset.sum_image (fun v₁ _ v₂ _ h => by omega)]
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hp_nonneg i)
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨v, hv, rfl⟩
    simp only [T, Finset.mem_filter] at hv
    exact Finset.mem_range.mpr (by omega)
  have hsum_blocks : (r : ℝ) * ∑ j ∈ Finset.range q, min (b j) (b (j + 1)) ≤ 1 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hblock).trans hdouble
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  change (r : ℝ) * ∑ j ∈ Finset.range (q + 1), b j ≤ 1 + (r : ℝ) * p peak
  rw [hsum_split, mul_add]
  nlinarith

/-- Characterization of subgroups of `ZMod m`: a subgroup `H` of order `q` and index `r = m / q`
    consists precisely of the elements whose canonical representative is divisible by `r`. -/
private lemma zmod_subgroup_mem_iff {m : ℕ} [NeZero m] (H : AddSubgroup (ZMod m)) :
    let q := Nat.card H
    let r := m / q
    (1 ≤ q ∧ q ∣ m ∧ q * r = m ∧ 1 ≤ r) ∧
      ∀ x : ZMod m, x ∈ H ↔ r ∣ x.val := by
  intro q r
  have hm_pos : 0 < m := NeZero.pos m
  have hq_pos : 0 < q := by
    have : q = (subgroupFinset H).card := (card_subgroupFinset H).symm
    rw [this]
    exact (subgroupFinset_nonempty H).card_pos
  have hq_dvd : q ∣ m := by
    have hd := AddSubgroup.card_addSubgroup_dvd_card H
    rwa [Nat.card_zmod] at hd
  have hqr : q * r = m := Nat.mul_div_cancel' hq_dvd
  have hr_pos : 0 < r := by
    by_contra h
    push Not at h
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero h
    rw [hr0, mul_zero] at hqr
    linarith
  have hsub : subgroupFinset H ⊆ Finset.univ.filter (fun x : ZMod m => r ∣ x.val) := by
    intro x hx
    rw [mem_subgroupFinset] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hnsmul : q • (⟨x, hx⟩ : H) = 0 := card_nsmul_eq_zero'
    have hzero : q • x = 0 := congrArg Subtype.val hnsmul
    have hcast : ((q * x.val : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
      exact hzero
    rw [ZMod.natCast_eq_zero_iff] at hcast
    have hqr_dvd : q * r ∣ m := by rw [hqr]
    exact (Nat.mul_dvd_mul_iff_left hq_pos).mp (hqr_dvd.trans hcast)
  have hcard_filt : (Finset.univ.filter (fun x : ZMod m => r ∣ x.val)).card = q := by
    rw [← Finset.card_range q]
    refine Finset.card_bij (fun (x : ZMod m) _ => x.val / r) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_range]
      have hxlt : x.val < q * r := by rw [hqr]; exact ZMod.val_lt x
      exact (Nat.div_lt_iff_lt_mul hr_pos).mpr (by linarith [mul_comm q r])
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hv : x₁.val = x₂.val := by
        rw [← Nat.mul_div_cancel' hx₁, ← Nat.mul_div_cancel' hx₂, heq]
      exact (ZMod.val_injective m) hv
    · intro j hj
      simp only [Finset.mem_range] at hj
      have hjr : j * r < m := by nlinarith
      refine ⟨((j * r : ℕ) : ZMod m), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjr]
        exact dvd_mul_left r j
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hjr, Nat.mul_div_cancel j hr_pos]
  have hcard_eq : (subgroupFinset H).card = (Finset.univ.filter (fun x : ZMod m => r ∣ x.val)).card := by
    rw [card_subgroupFinset, hcard_filt]
  have heq : subgroupFinset H = Finset.univ.filter (fun x : ZMod m => r ∣ x.val) :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  refine ⟨⟨hq_pos, hq_dvd, hqr, hr_pos⟩, fun x => ?_⟩
  rw [← mem_subgroupFinset, heq]
  simp

/-- Exact residue-class expansion of `cosetMass` for `modBinomLaw m`. -/
private lemma modBinomLaw_cosetMass_eq {m : ℕ} (hm : 2 ≤ m) [NeZero m]
    (H : AddSubgroup (ZMod m)) (x : ZMod m) :
    let q := Nat.card H
    let r := m / q
    cosetMass (modBinomLaw m).toSubLaw H x =
      ∑ j ∈ Finset.range (q + 1), (Nat.choose m (x.val % r + j * r) : ℝ) / (2 : ℝ) ^ m := by
  classical
  intro q r
  obtain ⟨⟨hq1, hqdvd, hqr, hr1⟩, hmem⟩ := zmod_subgroup_mem_iff H
  change 1 ≤ q at hq1
  change q ∣ m at hqdvd
  change q * r = m at hqr
  change 1 ≤ r at hr1
  set s := x.val % r
  have hs_lt : s < r := Nat.mod_lt x.val (by omega)
  have hcoset : (subgroupFinset H).image (fun h => x + h) =
      (Finset.range q).image (fun j => ((s + j * r : ℕ) : ZMod m)) := by
    have hsub : (subgroupFinset H).image (fun h => x + h) ⊆
        (Finset.range q).image (fun j => ((s + j * r : ℕ) : ZMod m)) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨h, hh, rfl⟩
      have hhdvd : r ∣ h.val := (hmem h).mp ((mem_subgroupFinset H h).mp hh)
      have hrdvd : r ∣ m := ⟨q, by linarith⟩
      have hmod : (x + h).val % r = s := by
        rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hrdvd, Nat.add_mod]
        have hh0 : h.val % r = 0 := Nat.mod_eq_zero_of_dvd hhdvd
        rw [hh0, add_zero, Nat.mod_mod]
      let j : ℕ := (x + h).val / r
      have hj_lt : j < q := by
        have hlt : (x + h).val < q * r := by rw [hqr]; exact ZMod.val_lt (x + h)
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith [mul_comm q r])
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
      have heq_nat : s + j * r = (x + h).val := by
        have := Nat.div_add_mod (x + h).val r
        rw [hmod] at this
        dsimp [j]
        linarith [mul_comm r ((x + h).val / r)]
      rw [heq_nat, ZMod.natCast_zmod_val]
    have hcard_l : ((subgroupFinset H).image (fun h => x + h)).card = q := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h), card_subgroupFinset]
    have hcard_r : ((Finset.range q).image (fun j => ((s + j * r : ℕ) : ZMod m))).card = q := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range q
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
        have hlt1 : s + j₁ * r < m := by nlinarith
        have hlt2 : s + j₂ * r < m := by nlinarith
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        nlinarith
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_l, hcard_r])
  have hsum_img : cosetMass (modBinomLaw m).toSubLaw H x =
      ∑ j ∈ Finset.range q, (modBinomLaw m).p ((s + j * r : ℕ) : ZMod m) := by
    unfold cosetMass FinLaw.toSubLaw
    simp only
    rw [← Finset.sum_image (f := fun y => (modBinomLaw m).p y) (g := fun h => x + h)
      (fun _ _ _ _ h => add_left_cancel h)]
    rw [hcoset, Finset.sum_image]
    intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hlt1 : s + j₁ * r < m := by nlinarith
    have hlt2 : s + j₂ * r < m := by nlinarith
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    nlinarith
  rw [hsum_img]
  by_cases hs0 : s = 0
  · rw [hs0]
    have h0term : (modBinomLaw m).p ((0 + 0 * r : ℕ) : ZMod m) =
        (Nat.choose m (0 + 0 * r) : ℝ) / (2 : ℝ) ^ m +
        (Nat.choose m (0 + q * r) : ℝ) / (2 : ℝ) ^ m := by
      simp only [zero_add, zero_mul, Nat.cast_zero, modBinomLaw_p_zero hm,
        Nat.choose_zero_right, Nat.cast_one]
      rw [hqr, Nat.choose_self, Nat.cast_one]
      ring
    have hrest : ∀ j ∈ Finset.Ico 1 q,
        (modBinomLaw m).p ((0 + j * r : ℕ) : ZMod m) =
          (Nat.choose m (0 + j * r) : ℝ) / (2 : ℝ) ^ m := by
      intro j hj
      simp only [Finset.mem_Ico] at hj
      have hlt : j * r < m := by nlinarith
      have hpos : 0 < j * r := by nlinarith
      have hne0 : ((0 + j * r : ℕ) : ZMod m) ≠ 0 := by
        intro h0
        rw [zero_add, ZMod.natCast_eq_zero_iff] at h0
        have := Nat.eq_zero_of_dvd_of_lt h0 hlt
        omega
      rw [modBinomLaw_p_ne_zero hne0, ZMod.val_natCast, zero_add, Nat.mod_eq_of_lt hlt]
    rw [← Finset.sum_range_add_sum_Ico _ hq1, Finset.sum_range_one, h0term,
      Finset.sum_congr rfl hrest]
    rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ hq1, Finset.sum_range_one]
    ring
  · have hlast : (Nat.choose m (s + q * r) : ℝ) / (2 : ℝ) ^ m = 0 := by
      have hgt : m < s + q * r := by omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_div]
    rw [Finset.sum_range_succ, hlast, add_zero]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj_lt : j < q := Finset.mem_range.mp hj
    have hlt : s + j * r < m := by nlinarith
    have hne0 : ((s + j * r : ℕ) : ZMod m) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.eq_zero_of_dvd_of_lt h0 hlt
      omega
    rw [modBinomLaw_p_ne_zero hne0, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Unimodal coset mass bound: for every subgroup `H <= ZMod m` of order `q` and index `r = m / q`,
    `M_X(H) <= 1 / r + 1 / sqrt m`. -/
theorem modBinomLaw_maxCosetMass_le {m : ℕ} (hm : 2 ≤ m) [NeZero m] (H : AddSubgroup (ZMod m)) :
    maxCosetMass (modBinomLaw m).toSubLaw H ≤
      1 / ((m / Nat.card H : ℕ) : ℝ) + 1 / Real.sqrt (m : ℝ) := by
  obtain ⟨x, hx⟩ := exists_maxCosetMass (modBinomLaw m).toSubLaw H
  rw [← hx, modBinomLaw_cosetMass_eq hm H x]
  obtain ⟨⟨hq1, _, hqr, hr1⟩, _⟩ := zmod_subgroup_mem_iff H
  set q := Nat.card H
  set r := m / q
  let p : ℕ → ℝ := fun i => (Nat.choose m i : ℝ) / (2 : ℝ) ^ m
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i => by dsimp [p]; positivity
  have hp_zero : ∀ i, m < i → p i = 0 := fun i hi => by
    dsimp [p]; rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, zero_div]
  have hp_sum : ∑ i ∈ Finset.range (m + 1), p i = 1 := by
    dsimp [p]; rw [← Finset.sum_div, sum_choose_two_pow, div_self (by positivity)]
  have hp_inc : ∀ a b, a ≤ b → b ≤ m / 2 → p a ≤ p b := fun a b hab hb => by
    dsimp [p]
    exact div_le_div_of_nonneg_right (by exact_mod_cast choose_mono_left hab hb) (by positivity)
  have hp_dec : ∀ a b, m / 2 ≤ a → a ≤ b → p b ≤ p a := fun a b ha hab => by
    dsimp [p]
    exact div_le_div_of_nonneg_right (by exact_mod_cast choose_anti_right ha hab) (by positivity)
  have hbound := unimodal_arithmetic_sum_bound p m (m / 2) q r (x.val % r)
    hp_nonneg hp_zero hp_sum hp_inc hp_dec hr1 hqr
  have hpeak : p (m / 2) ≤ 1 / Real.sqrt (m : ℝ) :=
    choose_div_two_pow_le_inv_sqrt (by omega) (m / 2)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul : (r : ℝ) * ∑ j ∈ Finset.range (q + 1), p (x.val % r + j * r) ≤
      1 + (r : ℝ) * (1 / Real.sqrt (m : ℝ)) :=
    hbound.trans (by nlinarith)
  rw [show 1 / (r : ℝ) + 1 / Real.sqrt (m : ℝ) = (1 + (r : ℝ) * (1 / Real.sqrt (m : ℝ))) / (r : ℝ)
    by field_simp [ne_of_gt hr_pos]]
  exact (le_div_iff₀ hr_pos).mpr (by linarith)

/-- Simplified subgroup coset mass bound `M_X(H) <= 2 sqrt(|H| / m)`. -/
theorem modBinomLaw_maxCosetMass_le_two_sqrt {m : ℕ} (hm : 2 ≤ m) [NeZero m]
    (H : AddSubgroup (ZMod m)) :
    maxCosetMass (modBinomLaw m).toSubLaw H ≤ 2 * Real.sqrt ((Nat.card H : ℝ) / (m : ℝ)) := by
  obtain ⟨⟨hq1, _, hqr, hr1⟩, _⟩ := zmod_subgroup_mem_iff H
  set q := Nat.card H
  set r := m / q
  have h1 := modBinomLaw_maxCosetMass_le hm H
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqrR : (q : ℝ) * (r : ℝ) = (m : ℝ) := by exact_mod_cast hqr
  have hinv_r : 1 / (r : ℝ) = (q : ℝ) / (m : ℝ) := by
    rw [← hqrR]; field_simp [ne_of_gt hq_pos, ne_of_gt hr_pos]
  have hqm_le_one : (q : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm_pos]
    have : q ≤ m := by nlinarith
    exact_mod_cast this
  have hqm_le_sqrt : (q : ℝ) / (m : ℝ) ≤ Real.sqrt ((q : ℝ) / (m : ℝ)) := by
    have hnonneg : 0 ≤ (q : ℝ) / (m : ℝ) := by positivity
    have hsq : ((q : ℝ) / (m : ℝ)) ^ 2 ≤ (Real.sqrt ((q : ℝ) / (m : ℝ))) ^ 2 := by
      rw [Real.sq_sqrt hnonneg]; nlinarith
    nlinarith [Real.sqrt_nonneg ((q : ℝ) / (m : ℝ))]
  have hinv_sqrt_le : 1 / Real.sqrt (m : ℝ) ≤ Real.sqrt ((q : ℝ) / (m : ℝ)) := by
    have h1q : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    rw [Real.sqrt_div (le_of_lt hq_pos)]
    exact div_le_div_of_nonneg_right (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1q)
      (Real.sqrt_nonneg (m : ℝ))
  linarith

/-- Subgroup KL lower bound for `modBinomLaw m`: `K(X) >= (1/2) log_2 m - 4`. -/
theorem subgroupKL_modBinomLaw_ge {m : ℕ} (hm : 2 ≤ m) [NeZero m] :
    (1 / 2) * Real.logb 2 (m : ℝ) - 4 ≤ subgroupKL (modBinomLaw m) := by
  refine le_subgroupKL (fun H => ?_)
  unfold klObjective
  obtain ⟨⟨hq1, _, _, _⟩, _⟩ := zmod_subgroup_mem_iff H
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < maxCosetMass (modBinomLaw m).toSubLaw H :=
    maxCosetMass_pos (modBinomLaw m).toSubLaw H
  have hM_le := modBinomLaw_maxCosetMass_le_two_sqrt hm H
  have hlogM : Real.logb 2 (maxCosetMass (modBinomLaw m).toSubLaw H) ≤
      1 + (1 / 2) * (Real.logb 2 (Nat.card H : ℝ) - Real.logb 2 (m : ℝ)) := by
    have hmono := logb_two_le_logb_two hM_pos hM_le
    have hsqrt_pos : 0 < Real.sqrt ((Nat.card H : ℝ) / (m : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos hq_pos hm_pos)
    have hrhs : Real.logb 2 (2 * Real.sqrt ((Nat.card H : ℝ) / (m : ℝ))) =
        1 + (1 / 2) * (Real.logb 2 (Nat.card H : ℝ) - Real.logb 2 (m : ℝ)) := by
      rw [logb_two_mul (by norm_num) (ne_of_gt hsqrt_pos), logb_two_two]
      rw [logb_two_eq, Real.log_sqrt (le_of_lt (div_pos hq_pos hm_pos)),
        Real.log_div (ne_of_gt hq_pos) (ne_of_gt hm_pos), logb_two_eq, logb_two_eq]
      ring
    linarith
  have hH_le : shannonH (modBinomLaw m) ≤ 2 + (1 / 2) * Real.logb 2 (m : ℝ) := by
    have hmap : shannonH (modBinomLaw m) ≤ shannonH (binomLaw m) :=
      shannonH_map_le (binomLaw m) _
    exact hmap.trans (shannonH_binomLaw_le hm)
  linarith

/-! ### Main Theorem: Universal KL Lower Bound and Asymptotics -/

/-- Explicit doubled-binomial lower bound expression from eq. (1.4) of paper.tex. -/
noncomputable def binomialLowerBound (m : ℕ) : ℝ :=
  ((1 / 2) * Real.logb 2 (m : ℝ) - 4) / (1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ)))

/-- Main theorem (Theorem 1.3, eq. (1.4) in paper.tex): for every `m >= 2`, every universal
    difference-sign, sum-sign, or combined KL constant is at least `binomialLowerBound m`. -/
theorem kl_lower_bound_binomial {m : ℕ} (hm : 2 ≤ m) :
    (∀ b, IsKLDiffCap m b →
      ((1 / 2) * Real.logb 2 (m : ℝ) - 4) / (1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ))) ≤ b) ∧
    (∀ b, IsKLSumCap m b →
      ((1 / 2) * Real.logb 2 (m : ℝ) - 4) / (1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ))) ≤ b) ∧
    (∀ b, IsKLCap m b →
      ((1 / 2) * Real.logb 2 (m : ℝ) - 4) / (1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ))) ≤ b) := by
  have : NeZero m := ⟨by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < 1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ)) := by
    have h1 : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (1 - (m : ℤ)) := zpow_pos (by norm_num) _
    linarith
  have hKL := subgroupKL_modBinomLaw_ge hm
  have hdiff_le := shannonH_modBinomLaw_convSub_sub_le hm
  have hsum_le := shannonH_modBinomLaw_convAdd_sub_le hm
  have hdiff_cap : ∀ b, IsKLDiffCap m b →
      ((1 / 2) * Real.logb 2 (m : ℝ) - 4) /
        (1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ))) ≤ b := by
    intro b hb
    have hb0 : 0 ≤ b := isKLDiffCap_nonneg hm hb
    have hcap := hb (ZMod m) (isTorsion_zmod m) (modBinomLaw m)
    have hmul : b * (shannonH ((modBinomLaw m).convSub (modBinomLaw m)) -
        shannonH (modBinomLaw m)) ≤
        b * (1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ))) :=
      mul_le_mul_of_nonneg_left hdiff_le hb0
    exact (div_le_iff₀ hden_pos).mpr (by linarith)
  have hsum_cap : ∀ b, IsKLSumCap m b →
      ((1 / 2) * Real.logb 2 (m : ℝ) - 4) /
        (1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ))) ≤ b := by
    intro b hb
    have hb0 : 0 ≤ b := isKLSumCap_nonneg hm hb
    have hcap := hb (ZMod m) (isTorsion_zmod m) (modBinomLaw m)
    have hmul : b * (shannonH ((modBinomLaw m).convAdd (modBinomLaw m)) -
        shannonH (modBinomLaw m)) ≤
        b * (1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ))) :=
      mul_le_mul_of_nonneg_left hsum_le hb0
    exact (div_le_iff₀ hden_pos).mpr (by linarith)
  exact ⟨hdiff_cap, hsum_cap, fun b hb => hdiff_cap b hb.1⟩

theorem constCKLDiff_ge_binomial {m : ℕ} (hm : 2 ≤ m)
    (hne : {b : ℝ | IsKLDiffCap m b}.Nonempty) :
    ((1 / 2) * Real.logb 2 (m : ℝ) - 4) / (1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ))) ≤
      constCKLDiff m :=
  le_csInf hne (fun b hb => (kl_lower_bound_binomial hm).1 b hb)

theorem constCKLSum_ge_binomial {m : ℕ} (hm : 2 ≤ m)
    (hne : {b : ℝ | IsKLSumCap m b}.Nonempty) :
    ((1 / 2) * Real.logb 2 (m : ℝ) - 4) / (1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ))) ≤
      constCKLSum m :=
  le_csInf hne (fun b hb => (kl_lower_bound_binomial hm).2.1 b hb)

theorem constCKL_ge_binomial {m : ℕ} (hm : 2 ≤ m)
    (hne : {b : ℝ | IsKLCap m b}.Nonempty) :
    ((1 / 2) * Real.logb 2 (m : ℝ) - 4) / (1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ))) ≤
      constCKL m :=
  le_constCKL hne (fun b hb => (kl_lower_bound_binomial hm).2.2 b hb)

private lemma tendsto_inv_sqrt_nat :
    Filter.Tendsto (fun m : ℕ => 1 / Real.sqrt (m : ℝ)) Filter.atTop (nhds 0) := by
  have hsqrt : Filter.Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨Nat.ceil (max B 0) ^ 2, fun m hm => ?_⟩
    have h1 : (max B 0) ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (max B 0) : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm
    have h3 : (max B 0) ^ 2 ≤ (m : ℝ) := by
      have hnn : 0 ≤ max B 0 := le_max_right B 0
      nlinarith
    have h4 : max B 0 ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq (le_max_right B 0)]
      exact Real.sqrt_le_sqrt h3
    exact le_trans (le_max_left B 0) h4
  have hcomp : Filter.Tendsto (fun m : ℕ => (Real.sqrt (m : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  simpa only [one_div] using hcomp

private lemma tendsto_inv_nat :
    Filter.Tendsto (fun m : ℕ => 1 / (m : ℝ)) Filter.atTop (nhds 0) := by
  have hcomp : Filter.Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [one_div] using hcomp

/-- Asymptotic expansion: `binomialLowerBound m - (log_2 m - 8) -> 0` as `m -> infty`. -/
theorem binomialLowerBound_sub_tendsto_zero :
    Filter.Tendsto
      (fun m : ℕ =>
        ((1 / 2) * Real.logb 2 (m : ℝ) - 4) / (1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ))) -
          (Real.logb 2 (m : ℝ) - 8))
      Filter.atTop (nhds 0) := by
  let g : ℕ → ℝ := fun m => 12 / (Real.log 2 * Real.sqrt (m : ℝ)) + 48 / (m : ℝ)
  have hg : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => (12 / Real.log 2) * (1 / Real.sqrt (m : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_inv_sqrt_nat.const_mul (12 / Real.log 2)
    have h2 : Filter.Tendsto (fun m : ℕ => 48 * (1 / (m : ℝ))) Filter.atTop (nhds 0) := by
      simpa using tendsto_inv_nat.const_mul 48
    have hsum : Filter.Tendsto
        (fun m : ℕ => (12 / Real.log 2) * (1 / Real.sqrt (m : ℝ)) + 48 * (1 / (m : ℝ)))
        Filter.atTop (nhds (0 + 0)) := h1.add h2
    simp only [add_zero] at hsum
    refine hsum.congr (fun m => ?_)
    dsimp [g]
    ring
  refine squeeze_zero_norm' ?_ hg
  rw [Filter.eventually_atTop]
  refine ⟨1, fun m hm => ?_⟩
  rw [Real.norm_eq_abs]
  set eps : ℝ := 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have heps_pos : 0 < eps := by
    have h1 : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (1 - (m : ℤ)) := zpow_pos (by norm_num) _
    linarith
  have hden_pos : 0 < 1 / 2 + eps := by linarith
  have hdiff : ((1 / 2) * Real.logb 2 (m : ℝ) - 4) / (1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ))) -
      (Real.logb 2 (m : ℝ) - 8) =
      -(eps / (1 / 2 + eps)) * (Real.logb 2 (m : ℝ) - 8) := by
    rw [add_assoc]
    change ((1 / 2) * Real.logb 2 (m : ℝ) - 4) / (1 / 2 + eps) - (Real.logb 2 (m : ℝ) - 8) = _
    field_simp [ne_of_gt hden_pos]; ring
  rw [hdiff, abs_mul, abs_neg, abs_of_pos (div_pos heps_pos hden_pos)]
  have heps_le : eps ≤ 3 / (m : ℝ) := by
    have hpow : (2 : ℝ) ^ (1 - (m : ℤ)) ≤ 2 / (m : ℝ) := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
      have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := m))
      exact div_le_div_of_nonneg_left (by norm_num) hm_pos hm_le_pow
    dsimp [eps]
    have hadd : 1 / (m : ℝ) + 2 / (m : ℝ) = 3 / (m : ℝ) := by ring
    linarith
  have hfrac_le : eps / (1 / 2 + eps) ≤ 6 / (m : ℝ) := by
    have h1 : eps / (1 / 2 + eps) ≤ eps / (1 / 2) :=
      div_le_div_of_nonneg_left (le_of_lt heps_pos) (by norm_num) (by linarith)
    have h2 : eps / (1 / 2) = 2 * eps := by ring
    have h3 : 2 * (3 / (m : ℝ)) = 6 / (m : ℝ) := by ring
    linarith
  have hlog_le : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    have h1 : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
      rw [Real.log_sqrt (le_of_lt hm_pos)]; ring
    linarith
  have hlogb_nonneg : 0 ≤ Real.logb 2 (m : ℝ) :=
    logb_two_nonneg (by exact_mod_cast hm)
  have hlogb_le : Real.logb 2 (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) / Real.log 2 := by
    rw [logb_two_eq]
    exact div_le_div_of_nonneg_right hlog_le (le_of_lt log2_pos)
  have habs_le : |Real.logb 2 (m : ℝ) - 8| ≤ 2 * Real.sqrt (m : ℝ) / Real.log 2 + 8 := by
    rw [abs_le]
    constructor <;> linarith
  have hmul := mul_le_mul hfrac_le habs_le (abs_nonneg _) (by positivity)
  have hsimp : (6 / (m : ℝ)) * (2 * Real.sqrt (m : ℝ) / Real.log 2 + 8) = g m := by
    dsimp [g]
    have hm_sq : (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
      (Real.mul_self_sqrt (le_of_lt hm_pos)).symm
    have hln2_ne : Real.log 2 ≠ 0 := ne_of_gt log2_pos
    have hsq_ne : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
    calc
      (6 / (m : ℝ)) * (2 * Real.sqrt (m : ℝ) / Real.log 2 + 8)
          = 12 * Real.sqrt (m : ℝ) / ((m : ℝ) * Real.log 2) + 48 / (m : ℝ) := by
            field_simp [ne_of_gt hm_pos, hln2_ne]; ring
      _ = 12 * Real.sqrt (m : ℝ) / (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) * Real.log 2) +
            48 / (m : ℝ) := by rw [← hm_sq]
      _ = 12 / (Real.log 2 * Real.sqrt (m : ℝ)) + 48 / (m : ℝ) := by
            field_simp [hsq_ne, hln2_ne]
  linarith

/-- Normalized asymptotic limit: `binomialLowerBound m / log_2 m -> 1` as `m -> infty`. -/
theorem binomialLowerBound_div_logb_tendsto_one :
    Filter.Tendsto
      (fun m : ℕ =>
        (((1 / 2) * Real.logb 2 (m : ℝ) - 4) /
          (1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ)))) / Real.logb 2 (m : ℝ))
      Filter.atTop (nhds 1) := by
  have hlogb_atTop : Filter.Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ)) Filter.atTop Filter.atTop := by
    have hlog : Filter.Tendsto (fun m : ℕ => Real.log (m : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hdiv : Filter.Tendsto (fun m : ℕ => Real.log (m : ℝ) * (Real.log 2)⁻¹)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const (inv_pos.mpr log2_pos) hlog
    simpa [logb_two_eq, div_eq_mul_inv] using hdiv
  have hinv_logb : Filter.Tendsto (fun m : ℕ => 1 / Real.logb 2 (m : ℝ)) Filter.atTop (nhds 0) := by
    have hcomp : Filter.Tendsto (fun m : ℕ => (Real.logb 2 (m : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hlogb_atTop
    simpa only [one_div] using hcomp
  have h2pow : Filter.Tendsto (fun m : ℕ => (2 : ℝ) ^ (1 - (m : ℤ))) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun m : ℕ => 2 * (1 / (m : ℝ))) Filter.atTop (nhds 0) := by
      simpa using tendsto_inv_nat.const_mul 2
    refine squeeze_zero_norm' ?_ h2
    rw [Filter.eventually_atTop]
    refine ⟨1, fun m hm => ?_⟩
    rw [Real.norm_eq_abs, abs_of_pos (zpow_pos (by norm_num) _),
      zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := m))
    calc
      2 / (2 : ℝ) ^ m ≤ 2 / (m : ℝ) := div_le_div_of_nonneg_left (by norm_num) hm_pos hm_le_pow
      _ = 2 * (1 / (m : ℝ)) := by ring
  have hnum : Filter.Tendsto (fun m : ℕ => (1 / 2 : ℝ) - 4 * (1 / Real.logb 2 (m : ℝ)))
      Filter.atTop (nhds (1 / 2)) := by
    simpa using tendsto_const_nhds.sub (hinv_logb.const_mul 4)
  have hden : Filter.Tendsto
      (fun m : ℕ => (1 / 2 : ℝ) + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ)))
      Filter.atTop (nhds (1 / 2)) := by
    simpa using (tendsto_const_nhds.add tendsto_inv_nat).add h2pow
  have hquot : Filter.Tendsto
      (fun m : ℕ => ((1 / 2 : ℝ) - 4 * (1 / Real.logb 2 (m : ℝ))) /
        ((1 / 2 : ℝ) + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ))))
      Filter.atTop (nhds ((1 / 2 : ℝ) / (1 / 2 : ℝ))) :=
    hnum.div hden (by norm_num)
  rw [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hquot
  refine hquot.congr' ?_
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨Set.Ici 2, Filter.Ici_mem_atTop 2, fun m hm => ?_⟩
  have hm2 : 2 ≤ m := hm
  have hlog_pos : 0 < Real.logb 2 (m : ℝ) := by
    rw [logb_two_eq]
    exact div_pos (Real.log_pos (by exact_mod_cast (show 1 < m by omega))) log2_pos
  have hlog_ne : Real.logb 2 (m : ℝ) ≠ 0 := ne_of_gt hlog_pos
  field_simp [hlog_ne]

end ModularBinomial

/-! ## Section 3: Small Binary Witnesses on `ZMod 2` -/

section BinaryWitnesses

/-! ### Degree-3 Rational Bounds for `Real.log` -/

private lemma log_div_ge_poly3 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3) ≤ Real.log ((1 + t) / (1 - t)) := by
  let f : ℝ → ℝ := fun s => Real.log (1 + s) - Real.log (1 - s) - 2 * (s + s ^ 3 / 3)
  have hf_deriv : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (2 * s ^ 4 / (1 - s ^ 2)) s := by
    intro s hs
    have h1p : 1 + s ≠ 0 := by linarith [hs.1]
    have h1m : 1 - s ≠ 0 := by linarith [hs.2]
    have h1m2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    have d1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + s)) s := by
      simpa using ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)).log h1p
    have d2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - s)) s := by
      simpa using ((hasDerivAt_id' s).const_sub 1).log h1m
    have d3 : HasDerivAt (fun u : ℝ => 2 * (u + u ^ 3 / 3)) (2 * (1 + s ^ 2)) s := by
      have hpow : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (s ^ 2) s := by
        have := (hasDerivAt_pow 3 s).div_const 3
        convert this using 1; ring
      have := ((hasDerivAt_id' s).add hpow).const_mul 2
      simpa using this
    have hd := (d1.sub d2).sub d3
    have hval : 1 / (1 + s) - -1 / (1 - s) - 2 * (1 + s ^ 2) = 2 * s ^ 4 / (1 - s ^ 2) := by
      field_simp [h1p, h1m, h1m2]; ring
    exact hval ▸ hd
  have hf_mono : MonotoneOn f (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun s hs => (hf_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      exact (hf_deriv s ⟨le_of_lt hs.1, hs.2⟩).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      rw [(hf_deriv s ⟨le_of_lt hs.1, hs.2⟩).deriv]
      have h1m2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      positivity
  have hle : f 0 ≤ f t := hf_mono ⟨le_refl 0, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  have hf0 : f 0 = 0 := by simp [f]
  have hlog : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  rw [hf0] at hle
  dsimp [f] at hle
  linarith

private lemma log_div_le_poly3 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3) + 2 / 5 * t ^ 5 / (1 - t ^ 2) := by
  let g : ℝ → ℝ := fun s =>
    2 * (s + s ^ 3 / 3) + 2 / 5 * s ^ 5 / (1 - s ^ 2) - (Real.log (1 + s) - Real.log (1 - s))
  have hg_deriv : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (4 / 5 * s ^ 6 / (1 - s ^ 2) ^ 2) s := by
    intro s hs
    have h1p : 1 + s ≠ 0 := by linarith [hs.1]
    have h1m : 1 - s ≠ 0 := by linarith [hs.2]
    have h1m2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    have d1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + s)) s := by
      simpa using ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id' s)).log h1p
    have d2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - s)) s := by
      simpa using ((hasDerivAt_id' s).const_sub 1).log h1m
    have d3 : HasDerivAt (fun u : ℝ => 2 * (u + u ^ 3 / 3)) (2 * (1 + s ^ 2)) s := by
      have hpow : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (s ^ 2) s := by
        have := (hasDerivAt_pow 3 s).div_const 3
        convert this using 1; ring
      have := ((hasDerivAt_id' s).add hpow).const_mul 2
      simpa using this
    have dnum : HasDerivAt (fun u : ℝ => (2 / 5 : ℝ) * u ^ 5) (2 * s ^ 4) s := by
      have := (hasDerivAt_pow 5 s).const_mul (2 / 5 : ℝ)
      convert this using 1; ring
    have dden : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_sub 1
    have d4 : HasDerivAt (fun u : ℝ => 2 / 5 * u ^ 5 / (1 - u ^ 2))
        ((2 * s ^ 4 * (1 - s ^ 2) - 2 / 5 * s ^ 5 * -(2 * s)) / (1 - s ^ 2) ^ 2) s :=
      dnum.div dden h1m2
    have hd := (d3.add d4).sub (d1.sub d2)
    have hval : 2 * (1 + s ^ 2) +
        (2 * s ^ 4 * (1 - s ^ 2) - 2 / 5 * s ^ 5 * -(2 * s)) / (1 - s ^ 2) ^ 2 -
        (1 / (1 + s) - -1 / (1 - s)) = 4 / 5 * s ^ 6 / (1 - s ^ 2) ^ 2 := by
      field_simp [h1p, h1m, h1m2]; ring
    exact hval ▸ hd
  have hg_mono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      exact (hg_deriv s ⟨le_of_lt hs.1, hs.2⟩).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      rw [(hg_deriv s ⟨le_of_lt hs.1, hs.2⟩).deriv]
      positivity
  have hle : g 0 ≤ g t := hg_mono ⟨le_refl 0, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  have hlog : Real.log ((1 + t) / (1 - t)) = Real.log (1 + t) - Real.log (1 - t) :=
    Real.log_div (by linarith) (by linarith)
  rw [hg0] at hle
  dsimp [g] at hle
  linarith

private lemma log_ge_of_ge_one {u : ℝ} (hu : 1 ≤ u) :
    let t := (u - 1) / (u + 1)
    2 * (t + t ^ 3 / 3) ≤ Real.log u := by
  intro t
  have hu_pos : 0 < u + 1 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hu_pos)
  have ht1 : t < 1 := (div_lt_one hu_pos).mpr (by linarith)
  have heq : (1 + t) / (1 - t) = u := by
    dsimp [t]; field_simp [ne_of_gt hu_pos]; ring
  rw [← heq]
  exact log_div_ge_poly3 ht0 ht1

private lemma log_le_of_ge_one {u : ℝ} (hu : 1 ≤ u) :
    let t := (u - 1) / (u + 1)
    Real.log u ≤ 2 * (t + t ^ 3 / 3) + 2 / 5 * t ^ 5 / (1 - t ^ 2) := by
  intro t
  have hu_pos : 0 < u + 1 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hu_pos)
  have ht1 : t < 1 := (div_lt_one hu_pos).mpr (by linarith)
  have heq : (1 + t) / (1 - t) = u := by
    dsimp [t]; field_simp [ne_of_gt hu_pos]; ring
  rw [← heq]
  exact log_div_le_poly3 ht0 ht1

/-! ### Bernoulli Laws on `ZMod 2` -/

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hx : x.val < 2 := ZMod.val_lt x
  interval_cases h : x.val
  · left; rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero]
  · right; rw [← ZMod.natCast_zmod_val x, h, Nat.cast_one]

private lemma sum_zmod2 (f : ZMod 2 → ℝ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

/-- Bernoulli distribution `Ber(p)` on `ZMod 2`: mass `1 - p` at `0` and `p` at `1`. -/
def berZMod2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinLaw (ZMod 2) where
  p := fun x => if x = 1 then p else 1 - p
  nonneg := fun x => by split_ifs <;> linarith
  sum_eq_one := by
    rw [sum_zmod2]
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    simp [h01]

lemma berZMod2_p_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (berZMod2 p hp0 hp1).p 0 = 1 - p := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp [berZMod2, h01]

lemma berZMod2_p_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (berZMod2 p hp0 hp1).p 1 = p := by
  simp [berZMod2]

lemma shannonH_berZMod2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    shannonH (berZMod2 p hp0 hp1) = binEntropy p := by
  unfold shannonH binEntropy
  rw [sum_zmod2, berZMod2_p_zero, berZMod2_p_one, add_comm]

lemma berZMod2_neg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (berZMod2 p hp0 hp1).neg = berZMod2 p hp0 hp1 := by
  ext x
  rw [FinLaw.neg_p]
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · simp
  · have h : (-1 : ZMod 2) = 1 := by decide
    rw [h]

lemma berZMod2_convAdd (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (berZMod2 p hp0 hp1).convAdd (berZMod2 p hp0 hp1) =
      berZMod2 (2 * p * (1 - p)) (by nlinarith) (by nlinarith) := by
  ext x
  rw [FinLaw.convAdd_p, sum_zmod2]
  have h0m1 : (0 : ZMod 2) - 1 = 1 := by decide
  have h1m1 : (1 : ZMod 2) - 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · rw [sub_zero, h0m1, berZMod2_p_zero, berZMod2_p_one, berZMod2_p_zero]; ring
  · rw [sub_zero, h1m1, berZMod2_p_one, berZMod2_p_zero, berZMod2_p_one]; ring

lemma berZMod2_convSub (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (berZMod2 p hp0 hp1).convSub (berZMod2 p hp0 hp1) =
      berZMod2 (2 * p * (1 - p)) (by nlinarith) (by nlinarith) := by
  rw [FinLaw.convSub_eq_convAdd_neg, berZMod2_neg, berZMod2_convAdd]

lemma zmod2_addSubgroup_eq_bot_or_top (H : AddSubgroup (ZMod 2)) : H = ⊥ ∨ H = ⊤ := by
  by_cases h1 : (1 : ZMod 2) ∈ H
  · right
    ext x
    simp only [AddSubgroup.mem_top, iff_true]
    rcases zmod2_eq_zero_or_one x with rfl | rfl
    · exact H.zero_mem
    · exact h1
  · left
    ext x
    simp only [AddSubgroup.mem_bot]
    rcases zmod2_eq_zero_or_one x with rfl | rfl
    · exact iff_of_true H.zero_mem rfl
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      exact iff_of_false h1 h10

lemma berZMod2_klObjective_bot (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    klObjective (berZMod2 p hp0 hp1) ⊥ = -binEntropy p - 2 * Real.logb 2 (max (1 - p) p) := by
  unfold klObjective
  rw [shannonH_berZMod2]
  have hcard : Nat.card ↥(⊥ : AddSubgroup (ZMod 2)) = 1 := by
    rw [← card_subgroupFinset]
    have hset : subgroupFinset (⊥ : AddSubgroup (ZMod 2)) = {0} := by
      ext x; rw [mem_subgroupFinset, AddSubgroup.mem_bot, Finset.mem_singleton]
    rw [hset, Finset.card_singleton]
  have hM : maxCosetMass (berZMod2 p hp0 hp1).toSubLaw ⊥ = max (1 - p) p := by
    have hset : subgroupFinset (⊥ : AddSubgroup (ZMod 2)) = {0} := by
      ext x; rw [mem_subgroupFinset, AddSubgroup.mem_bot, Finset.mem_singleton]
    have h0 : cosetMass (berZMod2 p hp0 hp1).toSubLaw ⊥ 0 = 1 - p := by
      unfold cosetMass FinLaw.toSubLaw
      simp only [hset, Finset.sum_singleton, add_zero, berZMod2_p_zero]
    have h1 : cosetMass (berZMod2 p hp0 hp1).toSubLaw ⊥ 1 = p := by
      unfold cosetMass FinLaw.toSubLaw
      simp only [hset, Finset.sum_singleton, add_zero, berZMod2_p_one]
    apply le_antisymm
    · obtain ⟨x, hx⟩ := exists_maxCosetMass (berZMod2 p hp0 hp1).toSubLaw ⊥
      rw [← hx]
      rcases zmod2_eq_zero_or_one x with rfl | rfl
      · rw [h0]; exact le_max_left _ _
      · rw [h1]; exact le_max_right _ _
    · exact max_le
        (by linarith [cosetMass_le_maxCosetMass (berZMod2 p hp0 hp1).toSubLaw ⊥ 0])
        (by linarith [cosetMass_le_maxCosetMass (berZMod2 p hp0 hp1).toSubLaw ⊥ 1])
  rw [hcard, Nat.cast_one, logb_two_one, hM]
  ring

lemma berZMod2_klObjective_top (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    klObjective (berZMod2 p hp0 hp1) ⊤ = 1 - binEntropy p := by
  unfold klObjective
  rw [shannonH_berZMod2]
  have hcard : Nat.card ↥(⊤ : AddSubgroup (ZMod 2)) = 2 := by
    rw [← card_subgroupFinset]
    have hset : subgroupFinset (⊤ : AddSubgroup (ZMod 2)) = Finset.univ := by
      ext x; rw [mem_subgroupFinset]; simp
    rw [hset, Finset.card_univ, ZMod.card]
  have hM : maxCosetMass (berZMod2 p hp0 hp1).toSubLaw ⊤ = 1 := by
    apply le_antisymm (maxCosetMass_le_one _ _)
    have h0 : cosetMass (berZMod2 p hp0 hp1).toSubLaw ⊤ 0 = 1 := by
      unfold cosetMass FinLaw.toSubLaw
      have hset : subgroupFinset (⊤ : AddSubgroup (ZMod 2)) = Finset.univ := by
        ext x; rw [mem_subgroupFinset]; simp
      rw [hset]
      simpa only [zero_add] using (berZMod2 p hp0 hp1).sum_eq_one
    linarith [cosetMass_le_maxCosetMass (berZMod2 p hp0 hp1).toSubLaw ⊤ 0]
  rw [hcard, Nat.cast_ofNat, logb_two_two, hM, logb_two_one]
  ring

lemma berZMod2_ruzsaDiff_bot (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ruzsaDiff (berZMod2 p hp0 hp1) (FinLaw.uniformSubgroup ⊥) = binEntropy p / 2 := by
  unfold ruzsaDiff
  have hunif : FinLaw.uniformSubgroup (⊥ : AddSubgroup (ZMod 2)) = FinLaw.dirac 0 := by
    classical
    ext x
    unfold FinLaw.uniformSubgroup FinLaw.dirac
    rw [FinLaw.uniform_p]
    have hset : subgroupFinset (⊥ : AddSubgroup (ZMod 2)) = {0} := by
      ext y; rw [mem_subgroupFinset, AddSubgroup.mem_bot, Finset.mem_singleton]
    simp [hset]
  have hconv : (berZMod2 p hp0 hp1).convSub (FinLaw.dirac 0) = berZMod2 p hp0 hp1 := by
    ext x
    rw [FinLaw.convSub_eq_convAdd_neg, FinLaw.convAdd_p, sum_zmod2]
    simp [FinLaw.neg_p, FinLaw.dirac]
  rw [hunif, hconv, shannonH_berZMod2, shannonH_dirac]
  ring

lemma berZMod2_ruzsaDiff_top (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ruzsaDiff (berZMod2 p hp0 hp1) (FinLaw.uniformSubgroup ⊤) = (1 - binEntropy p) / 2 := by
  unfold ruzsaDiff
  have hHtop : shannonH (FinLaw.uniformSubgroup (⊤ : AddSubgroup (ZMod 2))) = 1 := by
    rw [shannonH_uniformSubgroup]
    have hcard : Nat.card ↥(⊤ : AddSubgroup (ZMod 2)) = 2 := by
      rw [← card_subgroupFinset]
      have hset : subgroupFinset (⊤ : AddSubgroup (ZMod 2)) = Finset.univ := by
        ext x; rw [mem_subgroupFinset]; simp
      rw [hset, Finset.card_univ, ZMod.card]
    rw [hcard, Nat.cast_ofNat, logb_two_two]
  have hconv : (berZMod2 p hp0 hp1).convSub (FinLaw.uniformSubgroup ⊤) =
      FinLaw.uniformSubgroup ⊤ := by
    classical
    have hset : subgroupFinset (⊤ : AddSubgroup (ZMod 2)) = Finset.univ := by
      ext y; rw [mem_subgroupFinset]; simp
    have hpU : ∀ y : ZMod 2, (FinLaw.uniformSubgroup (⊤ : AddSubgroup (ZMod 2))).p y = 1 / 2 := by
      intro y
      unfold FinLaw.uniformSubgroup
      rw [FinLaw.uniform_p, hset, Finset.card_univ, ZMod.card]
      simp
    ext x
    rw [FinLaw.convSub_eq_convAdd_neg, FinLaw.convAdd_p, hpU x]
    simp_rw [FinLaw.neg_p, hpU, ← Finset.sum_mul]
    have hsum : ∑ y : ZMod 2, (berZMod2 p hp0 hp1).p (x - y) = 1 := by
      rw [sum_zmod2]
      have h0m1 : (0 : ZMod 2) - 1 = 1 := by decide
      have h1m1 : (1 : ZMod 2) - 1 = 0 := by decide
      rcases zmod2_eq_zero_or_one x with rfl | rfl
      · rw [sub_zero, h0m1, berZMod2_p_zero, berZMod2_p_one]; ring
      · rw [sub_zero, h1m1, berZMod2_p_one, berZMod2_p_zero]; ring
    rw [hsum, one_mul]
  rw [hconv, hHtop, shannonH_berZMod2]
  ring

lemma berZMod2_ruzsaDiff_self_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) :
    0 < ruzsaDiff (berZMod2 p (le_of_lt hp0) (le_of_lt hp1))
      (berZMod2 p (le_of_lt hp0) (le_of_lt hp1)) := by
  set P := berZMod2 p (le_of_lt hp0) (le_of_lt hp1)
  by_contra hle
  push Not at hle
  have h0 : ruzsaDiff P P = 0 := le_antisymm hle (ruzsaDiff_nonneg P P)
  rw [ruzsaDiff_eq_ruzsaSum_neg, ruzsaSum_eq_zero_iff] at h0
  rcases h0 with ⟨H, a, _, hP, _⟩
  rcases zmod2_addSubgroup_eq_bot_or_top H with rfl | rfl
  · have hset : subgroupFinset (⊥ : AddSubgroup (ZMod 2)) = {0} := by
      ext y; rw [mem_subgroupFinset, AddSubgroup.mem_bot, Finset.mem_singleton]
    have hzero : P.p (a + 1) = 0 := by
      classical
      rw [hP, FinLaw.translate_p]
      unfold FinLaw.uniformSubgroup
      rw [FinLaw.uniform_p]
      simp [hset]
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · rw [zero_add, berZMod2_p_one] at hzero; linarith
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, berZMod2_p_zero] at hzero; linarith
  · have hset : subgroupFinset (⊤ : AddSubgroup (ZMod 2)) = Finset.univ := by
      ext y; rw [mem_subgroupFinset]; simp
    have hEq : P.p 1 = 1 / 2 := by
      classical
      rw [hP, FinLaw.translate_p]
      unfold FinLaw.uniformSubgroup
      rw [FinLaw.uniform_p, hset, Finset.card_univ, ZMod.card]
      simp
    rw [berZMod2_p_one] at hEq
    exact hp_half hEq

/-! ### Explicit Witness 1: `Ber(293 / 1000)` and `c_KL(2) > 6 / 5` -/

/-- Explicit binary KL witness `Ber(293 / 1000)` on `ZMod 2`. -/
noncomputable def binaryKLWitness : FinLaw (ZMod 2) :=
  berZMod2 (293 / 1000) (by norm_num) (by norm_num)

private lemma log_293_div_1000_le : Real.log (293 / 1000 : ℝ) ≤ -613791 / 500000 := by
  have h1 : Real.log (293 / 1000 : ℝ) = Real.log (293 / 250 : ℝ) - 2 * Real.log 2 := by
    have heq : (293 / 1000 : ℝ) = (293 / 250 : ℝ) / (2 : ℝ) ^ 2 := by norm_num
    rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  have h2 := log_le_of_ge_one (u := 293 / 250) (by norm_num)
  have h3 := Real.log_two_gt_d9
  dsimp only at h2
  norm_num at h2
  linarith

private lemma log_707_div_1000_le : Real.log (707 / 1000 : ℝ) ≤ -346663 / 1000000 := by
  have h1 : Real.log (707 / 1000 : ℝ) = -Real.log (1000 / 707 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have h2 := log_ge_of_ge_one (u := 1000 / 707) (by norm_num)
  dsimp only at h2
  norm_num at h2
  linarith

private lemma log_414302_div_1000000_ge : -881161 / 1000000 ≤ Real.log (414302 / 1000000 : ℝ) := by
  have h1 : Real.log (414302 / 1000000 : ℝ) = -Real.log (250000 / 207151 : ℝ) - Real.log 2 := by
    have heq : (414302 / 1000000 : ℝ) = ((250000 / 207151 : ℝ)⁻¹) / 2 := by norm_num
    rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_inv]
  have h2 := log_le_of_ge_one (u := 250000 / 207151) (by norm_num)
  have h3 := Real.log_two_lt_d9
  dsimp only at h2
  norm_num at h2
  linarith

private lemma log_585698_div_1000000_ge : -534953 / 1000000 ≤ Real.log (585698 / 1000000 : ℝ) := by
  have h1 : Real.log (585698 / 1000000 : ℝ) = Real.log (292849 / 250000 : ℝ) - Real.log 2 := by
    have heq : (585698 / 1000000 : ℝ) = (292849 / 250000 : ℝ) / 2 := by norm_num
    rw [heq, Real.log_div (by norm_num) (by norm_num)]
  have h2 := log_ge_of_ge_one (u := 292849 / 250000) (by norm_num)
  have h3 := Real.log_two_lt_d9
  dsimp only at h2
  norm_num at h2
  linarith

private lemma binEntropy_293_ineq :
    0 < 5 + binEntropy (293 / 1000) - 6 * binEntropy (414302 / 1000000) := by
  have hln2 : 0 < Real.log 2 := log2_pos
  suffices h : 0 < 5 * Real.log 2 +
      (-(293 / 1000 : ℝ) * Real.log (293 / 1000) - (707 / 1000 : ℝ) * Real.log (707 / 1000)) -
      6 * (-(414302 / 1000000 : ℝ) * Real.log (414302 / 1000000) -
        (585698 / 1000000 : ℝ) * Real.log (585698 / 1000000)) by
    have heq : 5 + binEntropy (293 / 1000) - 6 * binEntropy (414302 / 1000000) =
        (5 * Real.log 2 +
          (-(293 / 1000 : ℝ) * Real.log (293 / 1000) - (707 / 1000 : ℝ) * Real.log (707 / 1000)) -
          6 * (-(414302 / 1000000 : ℝ) * Real.log (414302 / 1000000) -
            (585698 / 1000000 : ℝ) * Real.log (585698 / 1000000))) / Real.log 2 := by
      unfold binEntropy eta
      simp only [logb_two_eq]
      have h1 : (1 : ℝ) - 293 / 1000 = 707 / 1000 := by norm_num
      have h2 : (1 : ℝ) - 414302 / 1000000 = 585698 / 1000000 := by norm_num
      rw [h1, h2]
      field_simp [ne_of_gt hln2]
      ring
    rw [heq]
    exact div_pos h hln2
  have h1 := log_293_div_1000_le
  have h2 := log_707_div_1000_le
  have h3 := log_414302_div_1000000_ge
  have h4 := log_585698_div_1000000_ge
  have h5 := Real.log_two_gt_d9
  linarith

/-- The binary KL witness `Ber(293 / 1000)` has strictly positive doubling entropy and
    `K(P) > (6 / 5) * (H(P - P') - H(P))` (and likewise for `P + P'`). -/
theorem binary_kl_witness_bounds :
    0 < shannonH (binaryKLWitness.convSub binaryKLWitness) - shannonH binaryKLWitness ∧
    (6 / 5 : ℝ) * (shannonH (binaryKLWitness.convSub binaryKLWitness) - shannonH binaryKLWitness) <
      subgroupKL binaryKLWitness ∧
    (6 / 5 : ℝ) * (shannonH (binaryKLWitness.convAdd binaryKLWitness) - shannonH binaryKLWitness) <
      subgroupKL binaryKLWitness := by
  have hH : shannonH binaryKLWitness = binEntropy (293 / 1000) :=
    shannonH_berZMod2 (293 / 1000) (by norm_num) (by norm_num)
  have hconvAdd : binaryKLWitness.convAdd binaryKLWitness =
      berZMod2 (414302 / 1000000) (by norm_num) (by norm_num) := by
    unfold binaryKLWitness
    rw [berZMod2_convAdd]
    ext x
    simp only [berZMod2]
    split_ifs <;> norm_num
  have hconvSub : binaryKLWitness.convSub binaryKLWitness =
      binaryKLWitness.convAdd binaryKLWitness := by
    unfold binaryKLWitness
    rw [berZMod2_convSub, berZMod2_convAdd]
  have hHsum : shannonH (binaryKLWitness.convAdd binaryKLWitness) = binEntropy (414302 / 1000000) := by
    rw [hconvAdd, shannonH_berZMod2]
  have hHdiff : shannonH (binaryKLWitness.convSub binaryKLWitness) = binEntropy (414302 / 1000000) := by
    rw [hconvSub, hHsum]
  have hpos : 0 < shannonH (binaryKLWitness.convSub binaryKLWitness) - shannonH binaryKLWitness := by
    rw [← ruzsaDiff_self]
    exact berZMod2_ruzsaDiff_self_pos (by norm_num) (by norm_num) (by norm_num)
  have hKL_eq : subgroupKL binaryKLWitness = 1 - binEntropy (293 / 1000) := by
    apply le_antisymm
    · exact (subgroupKL_le binaryKLWitness ⊤).trans (by rw [binaryKLWitness, berZMod2_klObjective_top])
    · refine le_subgroupKL (fun H => ?_)
      rcases zmod2_addSubgroup_eq_bot_or_top H with rfl | rfl
      · rw [binaryKLWitness, berZMod2_klObjective_bot]
        have hmax : max (1 - (293 / 1000 : ℝ)) (293 / 1000) = 707 / 1000 := by norm_num
        rw [hmax]
        have hlog : Real.logb 2 (707 / 1000 : ℝ) ≤ -1 / 2 := by
          rw [logb_two_eq, div_le_iff₀ log2_pos]
          have hsq : Real.log ((707 / 1000 : ℝ) ^ 2) < Real.log ((2 : ℝ)⁻¹) :=
            Real.log_lt_log (by norm_num) (by norm_num)
          rw [Real.log_pow, Real.log_inv] at hsq
          push_cast at hsq
          linarith
        linarith
      · rw [binaryKLWitness, berZMod2_klObjective_top]
  have hineq := binEntropy_293_ineq
  rw [hKL_eq, hH, hHsum, hHdiff]
  exact ⟨by rwa [hH, hHdiff] at hpos, by linarith, by linarith⟩

/-- Explicit binary lower bound `B(2) = c_KL(2) > 6 / 5` for difference, sum, and combined KL caps. -/
theorem binary_kl_gt_six_fifths :
    (∀ b, IsKLDiffCap 2 b → (6 / 5 : ℝ) < b) ∧
    (∀ b, IsKLSumCap 2 b → (6 / 5 : ℝ) < b) ∧
    (∀ b, IsKLCap 2 b → (6 / 5 : ℝ) < b) := by
  obtain ⟨hpos, hsub, hadd⟩ := binary_kl_witness_bounds
  have hconv_eq : shannonH (binaryKLWitness.convAdd binaryKLWitness) - shannonH binaryKLWitness =
      shannonH (binaryKLWitness.convSub binaryKLWitness) - shannonH binaryKLWitness := by
    unfold binaryKLWitness
    rw [berZMod2_convSub, berZMod2_convAdd]
  have hdiff : ∀ b, IsKLDiffCap 2 b → (6 / 5 : ℝ) < b := by
    intro b hb
    have hcap := hb (ZMod 2) (isTorsion_zmod 2) binaryKLWitness
    nlinarith
  have hsum : ∀ b, IsKLSumCap 2 b → (6 / 5 : ℝ) < b := by
    intro b hb
    have hcap := hb (ZMod 2) (isTorsion_zmod 2) binaryKLWitness
    rw [hconv_eq] at hcap hadd
    nlinarith
  exact ⟨hdiff, hsum, fun b hb => hdiff b hb.1⟩

theorem constCKLDiff_two_gt_six_fifths (hne : {b : ℝ | IsKLDiffCap 2 b}.Nonempty) :
    (6 / 5 : ℝ) < constCKLDiff 2 := by
  obtain ⟨hpos, hsub, _⟩ := binary_kl_witness_bounds
  set r := subgroupKL binaryKLWitness /
    (shannonH (binaryKLWitness.convSub binaryKLWitness) - shannonH binaryKLWitness)
  have hr_gt : (6 / 5 : ℝ) < r := (lt_div_iff₀ hpos).mpr hsub
  have hr_le : r ≤ constCKLDiff 2 :=
    le_csInf hne (fun b hb => (div_le_iff₀ hpos).mpr (hb (ZMod 2) (isTorsion_zmod 2) binaryKLWitness))
  linarith

theorem constCKLSum_two_gt_six_fifths (hne : {b : ℝ | IsKLSumCap 2 b}.Nonempty) :
    (6 / 5 : ℝ) < constCKLSum 2 := by
  obtain ⟨hpos, _, hadd⟩ := binary_kl_witness_bounds
  have hpos' : 0 < shannonH (binaryKLWitness.convAdd binaryKLWitness) - shannonH binaryKLWitness := by
    have heq : binaryKLWitness.convAdd binaryKLWitness = binaryKLWitness.convSub binaryKLWitness := by
      unfold binaryKLWitness; rw [berZMod2_convAdd, berZMod2_convSub]
    rwa [heq]
  set r := subgroupKL binaryKLWitness /
    (shannonH (binaryKLWitness.convAdd binaryKLWitness) - shannonH binaryKLWitness)
  have hr_gt : (6 / 5 : ℝ) < r := (lt_div_iff₀ hpos').mpr hadd
  have hr_le : r ≤ constCKLSum 2 :=
    le_csInf hne (fun b hb => (div_le_iff₀ hpos').mpr (hb (ZMod 2) (isTorsion_zmod 2) binaryKLWitness))
  linarith

theorem constCKL_two_gt_six_fifths (hne : {b : ℝ | IsKLCap 2 b}.Nonempty) :
    (6 / 5 : ℝ) < constCKL 2 := by
  obtain ⟨hpos, hsub, _⟩ := binary_kl_witness_bounds
  set r := subgroupKL binaryKLWitness /
    (shannonH (binaryKLWitness.convSub binaryKLWitness) - shannonH binaryKLWitness)
  have hr_gt : (6 / 5 : ℝ) < r := (lt_div_iff₀ hpos).mpr hsub
  have hr_le : r ≤ constCKL 2 :=
    le_constCKL hne (fun b hb =>
      (div_le_iff₀ hpos).mpr (hb.1 (ZMod 2) (isTorsion_zmod 2) binaryKLWitness))
  linarith

/-! ### Explicit Witness 2: `Ber(11 / 100)` and One-Law `> 117 / 100`, Two-Law `> 117 / 50` -/

/-- Explicit binary one-law and two-law witness `Ber(11 / 100)` on `ZMod 2`. -/
noncomputable def binaryOneLawWitness : FinLaw (ZMod 2) :=
  berZMod2 (11 / 100) (by norm_num) (by norm_num)

private lemma log_11_div_100_le : Real.log (11 / 100 : ℝ) ≤ -1103637 / 500000 := by
  have h1 : Real.log (11 / 100 : ℝ) = -Real.log (25 / 22 : ℝ) - 3 * Real.log 2 := by
    have heq : (11 / 100 : ℝ) = ((25 / 22 : ℝ)⁻¹) / (2 : ℝ) ^ 3 := by norm_num
    rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_inv, Real.log_pow]
    push_cast; ring
  have h2 := log_ge_of_ge_one (u := 25 / 22) (by norm_num)
  have h3 := Real.log_two_gt_d9
  dsimp only at h2
  norm_num at h2
  linarith

private lemma log_89_div_100_le : Real.log (89 / 100 : ℝ) ≤ -116533 / 1000000 := by
  have h1 : Real.log (89 / 100 : ℝ) = -Real.log (100 / 89 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have h2 := log_ge_of_ge_one (u := 100 / 89) (by norm_num)
  dsimp only at h2
  norm_num at h2
  linarith

private lemma log_1958_div_10000_ge : -815331 / 500000 ≤ Real.log (1958 / 10000 : ℝ) := by
  have h1 : Real.log (1958 / 10000 : ℝ) = -Real.log (1250 / 979 : ℝ) - 2 * Real.log 2 := by
    have heq : (1958 / 10000 : ℝ) = ((1250 / 979 : ℝ)⁻¹) / (2 : ℝ) ^ 2 := by norm_num
    rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_inv, Real.log_pow]
    push_cast; ring
  have h2 := log_le_of_ge_one (u := 1250 / 979) (by norm_num)
  have h3 := Real.log_two_lt_d9
  dsimp only at h2
  norm_num at h2
  linarith

private lemma log_8042_div_10000_ge : -54477 / 250000 ≤ Real.log (8042 / 10000 : ℝ) := by
  have h1 : Real.log (8042 / 10000 : ℝ) = -Real.log (5000 / 4021 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have h2 := log_le_of_ge_one (u := 5000 / 4021) (by norm_num)
  dsimp only at h2
  norm_num at h2
  linarith

private lemma binEntropy_11_bot_ineq :
    0 < 167 * binEntropy (11 / 100) - 117 * binEntropy (1958 / 10000) := by
  have hln2 : 0 < Real.log 2 := log2_pos
  suffices h : 0 <
      167 * (-(11 / 100 : ℝ) * Real.log (11 / 100) - (89 / 100 : ℝ) * Real.log (89 / 100)) -
      117 * (-(1958 / 10000 : ℝ) * Real.log (1958 / 10000) -
        (8042 / 10000 : ℝ) * Real.log (8042 / 10000)) by
    have heq : 167 * binEntropy (11 / 100) - 117 * binEntropy (1958 / 10000) =
        (167 * (-(11 / 100 : ℝ) * Real.log (11 / 100) - (89 / 100 : ℝ) * Real.log (89 / 100)) -
         117 * (-(1958 / 10000 : ℝ) * Real.log (1958 / 10000) -
          (8042 / 10000 : ℝ) * Real.log (8042 / 10000))) / Real.log 2 := by
      unfold binEntropy eta
      simp only [logb_two_eq]
      have h1 : (1 : ℝ) - 11 / 100 = 89 / 100 := by norm_num
      have h2 : (1 : ℝ) - 1958 / 10000 = 8042 / 10000 := by norm_num
      rw [h1, h2]
      field_simp [ne_of_gt hln2]
      ring
    rw [heq]
    exact div_pos h hln2
  have h1 := log_11_div_100_le
  have h2 := log_89_div_100_le
  have h3 := log_1958_div_10000_ge
  have h4 := log_8042_div_10000_ge
  linarith

private lemma binEntropy_11_top_ineq :
    0 < 50 + 67 * binEntropy (11 / 100) - 117 * binEntropy (1958 / 10000) := by
  have hln2 : 0 < Real.log 2 := log2_pos
  suffices h : 0 < 50 * Real.log 2 +
      67 * (-(11 / 100 : ℝ) * Real.log (11 / 100) - (89 / 100 : ℝ) * Real.log (89 / 100)) -
      117 * (-(1958 / 10000 : ℝ) * Real.log (1958 / 10000) -
        (8042 / 10000 : ℝ) * Real.log (8042 / 10000)) by
    have heq : 50 + 67 * binEntropy (11 / 100) - 117 * binEntropy (1958 / 10000) =
        (50 * Real.log 2 +
          67 * (-(11 / 100 : ℝ) * Real.log (11 / 100) - (89 / 100 : ℝ) * Real.log (89 / 100)) -
          117 * (-(1958 / 10000 : ℝ) * Real.log (1958 / 10000) -
            (8042 / 10000 : ℝ) * Real.log (8042 / 10000))) / Real.log 2 := by
      unfold binEntropy eta
      simp only [logb_two_eq]
      have h1 : (1 : ℝ) - 11 / 100 = 89 / 100 := by norm_num
      have h2 : (1 : ℝ) - 1958 / 10000 = 8042 / 10000 := by norm_num
      rw [h1, h2]
      field_simp [ne_of_gt hln2]
      ring
    rw [heq]
    exact div_pos h hln2
  have h1 := log_11_div_100_le
  have h2 := log_89_div_100_le
  have h3 := log_1958_div_10000_ge
  have h4 := log_8042_div_10000_ge
  have h5 := Real.log_two_gt_d9
  linarith

lemma binaryOneLawWitness_ruzsaDiff_pos :
    0 < ruzsaDiff binaryOneLawWitness binaryOneLawWitness :=
  berZMod2_ruzsaDiff_self_pos (by norm_num) (by norm_num) (by norm_num)

/-- Explicit binary one-law lower bound: for `P = Ber(11 / 100)` on `ZMod 2` and every
    subgroup `H <= ZMod 2`, `d(P, U_H) > (117 / 100) * d(P, P)`. -/
theorem binary_one_law_gt_117_100 :
    ∀ H : AddSubgroup (ZMod 2),
      (117 / 100 : ℝ) * ruzsaDiff binaryOneLawWitness binaryOneLawWitness <
        ruzsaDiff binaryOneLawWitness (FinLaw.uniformSubgroup H) := by
  have hd : ruzsaDiff binaryOneLawWitness binaryOneLawWitness =
      binEntropy (1958 / 10000) - binEntropy (11 / 100) := by
    rw [ruzsaDiff_self]
    unfold binaryOneLawWitness
    rw [berZMod2_convSub, shannonH_berZMod2, shannonH_berZMod2]
    norm_num
  intro H
  rw [hd]
  rcases zmod2_addSubgroup_eq_bot_or_top H with rfl | rfl
  · rw [binaryOneLawWitness, berZMod2_ruzsaDiff_bot]
    linarith [binEntropy_11_bot_ineq]
  · rw [binaryOneLawWitness, berZMod2_ruzsaDiff_top]
    linarith [binEntropy_11_top_ineq]

/-- Explicit binary two-law lower bound: for `P = Ber(11 / 100)` on `ZMod 2` and every
    subgroup `H <= ZMod 2`, `2 * d(P, U_H) > (117 / 50) * d(P, P)`. -/
theorem binary_two_law_gt_117_50 :
    ∀ H : AddSubgroup (ZMod 2),
      (117 / 50 : ℝ) * ruzsaDiff binaryOneLawWitness binaryOneLawWitness <
        2 * ruzsaDiff binaryOneLawWitness (FinLaw.uniformSubgroup H) := by
  intro H
  linarith [binary_one_law_gt_117_100 H]

end BinaryWitnesses

end PFRShear

