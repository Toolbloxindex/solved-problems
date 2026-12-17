module

public import RefinedBMV.KernelRule
public import RefinedBMV.SplitM3
public import Mathlib.Analysis.Normed.Algebra.Exponential

@[expose] public section

/-!
# Positivity of the Upper-Anchor Kernel `Z` (Section 6, Proposition 6.1)

This file formalizes Section 6 of the paper:
- Exact degree-12 Taylor chart certificate proving `varphi(u) >= 0` for all `u >= 0` (Equation (6.5)).
- Alternating-sign derivatives up to order 4 for `H(v) = h(v^a)`, `L(v) = v^{a-1} H(v)`,
  and `P(v) = v^{a-2} H(v)` on `(0, 1]`, plus the sharp comparison `-L''' >= (1 - a) P''`.
- Strict positivity `j_M(v) > 0` on `(0, 1)` (and `j_M(1) = 0`) for all `n >= 4` (`n <= 12` and `n >= 13`).
- Three successive applications of Lemma 4.1(ii) (`KernelRule.isPSDKernel_of_right_int_rule`)
  proving **Proposition 6.1**: `Z_ker n` is PSD on `(0, 1]` for all `n >= 4`.
- Continuous extension `Z_ext n` to `[0, 1]^2` and the truncated positive-part PSD lower bound
  `Z_ext n u v >= N * ∫ r in ε..1, max (r - u) 0 * max (r - v) 0 * j_M r` (in PSD order)
  needed in Section 9 (Lemma 9.1).
-/

namespace RefinedBMV

noncomputable section

open scoped BigOperators
open Set Filter Topology

/-! ### Exact degree-12 Taylor chart certificate for `varphi(u) >= 0` (Equation (6.5)) -/

/-- Entire function `varphi(u) = (590 u - 855) e^{5u} + (19050 u + 4275) e^u - 13640 u - 3420`. -/
def varphi (u : ℝ) : ℝ :=
  (590 * u - 855) * Real.exp (5 * u) + (19050 * u + 4275) * Real.exp u - 13640 * u - 3420

/-- Scaled Taylor polynomial `A12(u) = 12! * sum_{j=0}^{12} a_j' u^j` of `varphi(u)`. -/
def A12 (u : ℝ) : ℝ :=
  2874009600000 * u + 6442571520000 * u ^ 2 - 95800320000 * u ^ 3 -
  3171389760000 * u ^ 4 - 2908338048000 * u ^ 5 - 1449179424000 * u ^ 6 -
  202245120000 * u ^ 7 + 414876924000 * u ^ 8 + 533903832000 * u ^ 9 +
  418971022800 * u ^ 10 + 259572878400 * u ^ 11 + 136963123500 * u ^ 12

/-- Exact nonnegativity of `A12(u)` on `[0, infty)` via the three explicit positive charts
covering `[0, 1)`, `[1, 2)`, and `[2, infty)`. -/
lemma A12_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ A12 u := by
  by_cases h1 : u < 1
  · -- Chart 0: `u = x / (1 + x)` with `x = u / (1 - u) >= 0`
    set x := u / (1 - u)
    have h1u : 0 < 1 - u := by linarith
    have hx : 0 ≤ x := div_nonneg hu h1u.le
    have h1x : 0 < 1 + x := by linarith
    have hu_eq : u = x / (1 + x) := by
      simp only [x]; field_simp [h1u.ne']; ring
    have hchart0 : (1 + x) ^ 12 * A12 (x / (1 + x)) =
        2874009600000 * x + 38056677120000 * x ^ 2 + 222400442880000 * x ^ 3 +
        760093709760000 * x ^ 4 + 1689803482752000 * x ^ 5 + 2562078768480000 * x ^ 6 +
        2691679370688000 * x ^ 7 + 1943169191964000 * x ^ 8 + 931070653128000 * x ^ 9 +
        275413224094800 * x ^ 10 + 44100565476000 * x ^ 11 + 3253916228700 * x ^ 12 := by
      unfold A12; field_simp [h1x.ne']; ring
    have hnn : 0 ≤ (1 + x) ^ 12 * A12 u := by
      rw [hu_eq, hchart0]; positivity
    exact nonneg_of_mul_nonneg_right hnn (pow_pos h1x 12)
  · by_cases h2 : u < 2
    · -- Chart 1: `u = 1 + x / (1 + x)` with `x = (u - 1) / (2 - u) >= 0`
      have hu1 : 1 ≤ u := not_lt.mp h1
      set x := (u - 1) / (2 - u)
      have h2u : 0 < 2 - u := by linarith
      have hx : 0 ≤ x := div_nonneg (by linarith) h2u.le
      have h1x : 0 < 1 + x := by linarith
      have hu_eq : u = 1 + x / (1 + x) := by
        simp only [x]; field_simp [h2u.ne']; ring
      have hchart1 : (1 + x) ^ 12 * A12 (1 + x / (1 + x)) =
          3253916228700 + 33993424012800 * x + 164234667999600 * x ^ 2 +
          601961986560000 * x ^ 3 + 2316547875708000 * x ^ 4 + 8337815968204800 * x ^ 5 +
          22663301238547200 * x ^ 6 + 43291166601830400 * x ^ 7 + 57271293414720000 * x ^ 8 +
          51642086470656000 * x ^ 9 + 30438706320844800 * x ^ 10 + 10619683800883200 * x ^ 11 +
          1669507781222400 * x ^ 12 := by
        unfold A12; field_simp [h1x.ne']; ring
      have hnn : 0 ≤ (1 + x) ^ 12 * A12 u := by
        rw [hu_eq, hchart1]; positivity
      exact nonneg_of_mul_nonneg_right hnn (pow_pos h1x 12)
    · -- Chart 2: `u = 2 + x` with `x = u - 2 >= 0`
      have hu2 : 2 ≤ u := not_lt.mp h2
      set x := u - 2
      have hx : 0 ≤ x := by linarith
      have hu_eq : u = 2 + x := by simp [x]
      have hchart2 : A12 (2 + x) =
          1669507781222400 + 9414409573785600 * x + 23809698071808000 * x ^ 2 +
          35954079558144000 * x ^ 3 + 36392824176192000 * x ^ 4 + 26163334710374400 * x ^ 5 +
          13745688321657600 * x ^ 6 + 5327268319296000 * x ^ 7 + 1512824067612000 * x ^ 8 +
          307074454896000 * x ^ 9 + 42287838951600 * x ^ 10 + 3546687842400 * x ^ 11 +
          136963123500 * x ^ 12 := by
        unfold A12; ring
      rw [hu_eq, hchart2]
      positivity

/-- Exact power series representation of `varphi(u)`. -/
lemma hasSum_varphi (u : ℝ) :
    HasSum (fun k : ℕ =>
      (((118 * (k : ℝ) - 855) * 5 ^ k + 19050 * (k : ℝ) + 4275 -
        (if k = 0 then (3420 : ℝ) else 0) - (if k = 1 then (13640 : ℝ) else 0)) *
        u ^ k) / (Nat.factorial k : ℝ))
      (varphi u) := by
  have hexp5 : HasSum (fun k : ℕ => (5 * u) ^ k / (Nat.factorial k : ℝ)) (Real.exp (5 * u)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (5 * u)
  have hexp1 : HasSum (fun k : ℕ => u ^ k / (Nat.factorial k : ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  -- Shifted series for `u * exp(5u)` and `u * exp(u)`
  have hshift5 : HasSum
      (fun k : ℕ => if k = 0 then (0 : ℝ) else 590 * u * ((5 * u) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)))
      (590 * u * Real.exp (5 * u)) := by
    have hmul := hexp5.mul_left (590 * u)
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one] using hmul
  have hshift1 : HasSum
      (fun k : ℕ => if k = 0 then (0 : ℝ) else 19050 * u * (u ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)))
      (19050 * u * Real.exp u) := by
    have hmul := hexp1.mul_left (19050 * u)
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one] using hmul
  have hconst5 : HasSum (fun k : ℕ => (-855 : ℝ) * ((5 * u) ^ k / (Nat.factorial k : ℝ)))
      ((-855) * Real.exp (5 * u)) := hexp5.mul_left (-855)
  have hconst1 : HasSum (fun k : ℕ => (4275 : ℝ) * (u ^ k / (Nat.factorial k : ℝ)))
      (4275 * Real.exp u) := hexp1.mul_left 4275
  have hlin0 : HasSum (fun k : ℕ => if k = 0 then (-3420 : ℝ) else 0) (-3420) :=
    hasSum_ite_eq (0 : ℕ) (-3420 : ℝ)
  have hlin1 : HasSum (fun k : ℕ => if k = 1 then (-13640 * u) else 0) (-13640 * u) :=
    hasSum_ite_eq (1 : ℕ) (-13640 * u)
  have hsum := (((((hshift5.add hconst5).add hshift1).add hconst1).add hlin0).add hlin1)
  have htarget :
      590 * u * Real.exp (5 * u) + (-855) * Real.exp (5 * u) +
      19050 * u * Real.exp u + 4275 * Real.exp u + (-3420) + (-13640 * u) = varphi u := by
    unfold varphi; ring
  rw [htarget] at hsum
  refine hsum.congr_fun fun k => ?_
  cases k with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, ↓reduceIte,
      Nat.zero_ne_one]
    ring
  | succ m =>
    have hfac : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfacm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.cast_one,
        Nat.factorial_one, ↓reduceIte, Nat.zero_add]
      ring
    · have hm1 : m + 1 ≠ 1 := by omega
      simp only [hm1, ↓reduceIte]
      rw [hfac, mul_pow, mul_pow, pow_succ (5 : ℝ) m, pow_succ u m]
      push_cast
      field_simp [hfacm_ne, hm1_ne]
      ring

/-- **Equation (6.5)**: `varphi(u) >= 0` for all `u >= 0`. -/
theorem varphi_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ varphi u := by
  set f : ℕ → ℝ := fun k =>
    (((118 * (k : ℝ) - 855) * 5 ^ k + 19050 * (k : ℝ) + 4275 -
      (if k = 0 then (3420 : ℝ) else 0) - (if k = 1 then (13640 : ℝ) else 0)) *
      u ^ k) / (Nat.factorial k : ℝ)
  have hsum : HasSum f (varphi u) := hasSum_varphi u
  have htail : HasSum (fun j => f (j + 13)) (varphi u - ∑ k ∈ Finset.range 13, f k) :=
    (hasSum_nat_add_iff' 13).mpr hsum
  have htail_nn : 0 ≤ varphi u - ∑ k ∈ Finset.range 13, f k := by
    rw [← htail.tsum_eq]
    refine tsum_nonneg fun j => ?_
    simp only [f]
    have hne0 : j + 13 ≠ 0 := by omega
    have hne1 : j + 13 ≠ 1 := by omega
    simp only [hne0, hne1, ↓reduceIte, sub_zero]
    have hcoeff_pos : 0 ≤ (118 * ((j + 13 : ℕ) : ℝ) - 855) * 5 ^ (j + 13) +
        19050 * ((j + 13 : ℕ) : ℝ) + 4275 := by
      have hj : (13 : ℝ) ≤ ((j + 13 : ℕ) : ℝ) := by exact_mod_cast (by omega : 13 ≤ j + 13)
      have h1 : 0 ≤ 118 * ((j + 13 : ℕ) : ℝ) - 855 := by linarith
      positivity
    exact div_nonneg (mul_nonneg hcoeff_pos (pow_nonneg hu _))
      (Nat.cast_nonneg _)
  have hpoly : ∑ k ∈ Finset.range 13, f k = A12 u / 479001600 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, f, A12]
    norm_num [Nat.factorial]
    ring
  have hA : 0 ≤ A12 u / 479001600 := div_nonneg (A12_nonneg hu) (by norm_num)
  linarith

/-! ### Alternating-sign derivatives of `H, L, P` and univariate helper functions on `(0, 1]` -/

/-- Auxiliary power `a = 1 / (2p) = 3 / (2n)`. -/
def aVal (n : ℕ) : ℝ := 1 / (2 * pVal n)

lemma aVal_pos {n : ℕ} (hn : 1 ≤ n) : 0 < aVal n := by
  unfold aVal; have := pVal_pos hn; positivity

lemma aVal_lt_one_eighth {n : ℕ} (hn : 13 ≤ n) : aVal n < 1 / 8 := by
  unfold aVal pVal
  have hn' : (13 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < 2 * ((n : ℝ) / 3) := by linarith
  rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 8)]
  linarith

lemma aVal_lt_one {n : ℕ} (hn : 4 ≤ n) : aVal n < 1 := by
  unfold aVal pVal
  have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < 2 * ((n : ℝ) / 3) := by linarith
  rw [div_lt_one hpos]
  linarith

/-- Functions `G, G', G''` in the `v` variable (`t = v^a`). -/
def G_fn (n : ℕ) (v : ℝ) : ℝ :=
  pVal n - (2 * pVal n + 1) * v ^ aVal n + (pVal n + 1) * v ^ (2 * aVal n) +
    v ^ (aVal n + 1 / 2) - v ^ (2 * aVal n + 1 / 2)

def G1_fn (n : ℕ) (v : ℝ) : ℝ :=
  -(2 * pVal n + 1) * aVal n * v ^ (aVal n - 1) +
    (pVal n + 1) * (2 * aVal n) * v ^ (2 * aVal n - 1) +
    (aVal n + 1 / 2) * v ^ (aVal n - 1 / 2) -
    (2 * aVal n + 1 / 2) * v ^ (2 * aVal n - 1 / 2)

def G2_fn (n : ℕ) (v : ℝ) : ℝ :=
  -(2 * pVal n + 1) * aVal n * (aVal n - 1) * v ^ (aVal n - 2) +
    (pVal n + 1) * (2 * aVal n) * (2 * aVal n - 1) * v ^ (2 * aVal n - 2) +
    (aVal n + 1 / 2) * (aVal n - 1 / 2) * v ^ (aVal n - 3 / 2) -
    (2 * aVal n + 1 / 2) * (2 * aVal n - 1 / 2) * v ^ (2 * aVal n - 3 / 2)

lemma G_fn_eq_g {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : 0 < v) :
    G_fn n v = g_m3 n (v ^ aVal n) := by
  unfold G_fn g_m3 aVal
  have hp : 0 < pVal n := pVal_pos hn
  have h1 : (v ^ (1 / (2 * pVal n))) ^ pVal n = v ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_mul hv.le]; congr 1; field_simp [hp.ne']
  have h2 : v ^ (1 / (2 * pVal n)) * v ^ (1 / (2 * pVal n)) = v ^ (2 * (1 / (2 * pVal n))) := by
    rw [← Real.rpow_add hv]; congr 1; ring
  have h3 : v ^ (1 / (2 * pVal n)) * v ^ ((1 : ℝ) / 2) = v ^ (1 / (2 * pVal n) + 1 / 2) := by
    rw [← Real.rpow_add hv]
  have h4 : v ^ (2 * (1 / (2 * pVal n))) * v ^ ((1 : ℝ) / 2) =
      v ^ (2 * (1 / (2 * pVal n)) + 1 / 2) := by
    rw [← Real.rpow_add hv]
  rw [h1]
  calc
    pVal n - (2 * pVal n + 1) * v ^ (1 / (2 * pVal n)) +
        (pVal n + 1) * v ^ (2 * (1 / (2 * pVal n))) +
        v ^ (1 / (2 * pVal n) + 1 / 2) - v ^ (2 * (1 / (2 * pVal n)) + 1 / 2)
      = pVal n - (2 * pVal n + 1) * v ^ (1 / (2 * pVal n)) +
        (pVal n + 1) * (v ^ (1 / (2 * pVal n)) * v ^ (1 / (2 * pVal n))) +
        (v ^ (1 / (2 * pVal n)) * v ^ ((1 : ℝ) / 2)) -
        ((v ^ (1 / (2 * pVal n)) * v ^ (1 / (2 * pVal n))) * v ^ ((1 : ℝ) / 2)) := by
          rw [← h4, ← h2, ← h3]
    _ = (1 - v ^ (1 / (2 * pVal n))) *
        (pVal n * (1 - v ^ (1 / (2 * pVal n))) - v ^ (1 / (2 * pVal n)) * (1 - v ^ ((1 : ℝ) / 2))) := by
          ring

lemma hasDerivAt_G_fn (n : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (G_fn n) (G1_fn n v) v := by
  unfold G_fn G1_fn
  have h1 := (Real.hasDerivAt_rpow_const (p := aVal n) (Or.inl hv.ne')).const_mul (2 * pVal n + 1)
  have h2 := (Real.hasDerivAt_rpow_const (p := 2 * aVal n) (Or.inl hv.ne')).const_mul (pVal n + 1)
  have h3 := Real.hasDerivAt_rpow_const (p := aVal n + 1 / 2) (Or.inl hv.ne')
  have h4 := Real.hasDerivAt_rpow_const (p := 2 * aVal n + 1 / 2) (Or.inl hv.ne')
  have h := (((hasDerivAt_const v (pVal n)).sub h1).add h2).add h3 |>.sub h4
  convert h using 1
  have ha1 : aVal n + 1 / 2 - 1 = aVal n - 1 / 2 := by ring
  have ha2 : 2 * aVal n + 1 / 2 - 1 = 2 * aVal n - 1 / 2 := by ring
  rw [ha1, ha2]; ring

lemma hasDerivAt_G1_fn (n : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (G1_fn n) (G2_fn n v) v := by
  unfold G1_fn G2_fn
  have h1 := (Real.hasDerivAt_rpow_const (p := aVal n - 1) (Or.inl hv.ne')).const_mul (-(2 * pVal n + 1) * aVal n)
  have h2 := (Real.hasDerivAt_rpow_const (p := 2 * aVal n - 1) (Or.inl hv.ne')).const_mul ((pVal n + 1) * (2 * aVal n))
  have h3 := (Real.hasDerivAt_rpow_const (p := aVal n - 1 / 2) (Or.inl hv.ne')).const_mul (aVal n + 1 / 2)
  have h4 := (Real.hasDerivAt_rpow_const (p := 2 * aVal n - 1 / 2) (Or.inl hv.ne')).const_mul (2 * aVal n + 1 / 2)
  have h := (h1.add h2).add h3 |>.sub h4
  convert h using 1
  have hb1 : aVal n - 1 - 1 = aVal n - 2 := by ring
  have hb2 : 2 * aVal n - 1 - 1 = 2 * aVal n - 2 := by ring
  have hb3 : aVal n - 1 / 2 - 1 = aVal n - 3 / 2 := by ring
  have hb4 : 2 * aVal n - 1 / 2 - 1 = 2 * aVal n - 3 / 2 := by ring
  rw [hb1, hb2, hb3, hb4]; ring

lemma G_fn_one (n : ℕ) : G_fn n 1 = 0 := by
  unfold G_fn; simp; ring

lemma G1_fn_one {n : ℕ} (hn : 1 ≤ n) : G1_fn n 1 = 0 := by
  unfold G1_fn aVal; simp
  have hpne : pVal n ≠ 0 := (pVal_pos hn).ne'
  field_simp [hpne]; ring

lemma hasDerivAt_F_comp {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun x => F_m3 n (x ^ aVal n)) (-(NVal n / pVal n) * G_fn n v) v := by
  have hp : 0 < pVal n := pVal_pos hn
  have ha : aVal n = 1 / (2 * pVal n) := rfl
  have hrew : ∀ x ∈ Ioi (0 : ℝ),
      F_m3 n (x ^ aVal n) =
        1 - ((n : ℝ) + 2) * x ^ (3 / 2 + aVal n) + ((n : ℝ) + 1) * x ^ (3 / 2 + 2 * aVal n) -
          NVal n * (x - 2 * x ^ (1 + aVal n) + x ^ (1 + 2 * aVal n)) := by
    intro x hx
    unfold F_m3
    have hxn1 : (x ^ aVal n) ^ (n + 1) = x ^ (3 / 2 + aVal n) := by
      rw [← Real.rpow_natCast (x ^ aVal n) (n + 1), ← Real.rpow_mul hx.le]
      congr 1; unfold aVal pVal; push_cast
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have hxn2 : (x ^ aVal n) ^ (n + 2) = x ^ (3 / 2 + 2 * aVal n) := by
      rw [← Real.rpow_natCast (x ^ aVal n) (n + 2), ← Real.rpow_mul hx.le]
      congr 1; unfold aVal pVal; push_cast
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have hx2p : (x ^ aVal n) ^ (2 * pVal n) = x := by
      rw [← Real.rpow_mul hx.le]
      have : aVal n * (2 * pVal n) = 1 := by unfold aVal; field_simp [hp.ne']
      rw [this, Real.rpow_one]
    have hxa : x ^ aVal n * x = x ^ (1 + aVal n) := by
      rw [Real.rpow_add hx, Real.rpow_one]; ring
    have hxa2 : (x ^ aVal n) ^ 2 * x = x ^ (1 + 2 * aVal n) := by
      rw [sq, Real.rpow_add hx, Real.rpow_one, ← Real.rpow_add hx]
      have : aVal n + aVal n = 2 * aVal n := by ring
      rw [this]; ring
    rw [hxn1, hxn2, hx2p]
    have hsq : (1 - x ^ aVal n) ^ 2 * x = x - 2 * (x ^ aVal n * x) + (x ^ aVal n) ^ 2 * x := by ring
    rw [mul_assoc, hsq, hxa, hxa2]
  have h1 := (Real.hasDerivAt_rpow_const (p := 3 / 2 + aVal n) (Or.inl hv.ne')).const_mul ((n : ℝ) + 2)
  have h2 := (Real.hasDerivAt_rpow_const (p := 3 / 2 + 2 * aVal n) (Or.inl hv.ne')).const_mul ((n : ℝ) + 1)
  have h3 := (((hasDerivAt_id v).sub
    ((Real.hasDerivAt_rpow_const (p := 1 + aVal n) (Or.inl hv.ne')).const_mul 2)).add
    (Real.hasDerivAt_rpow_const (p := 1 + 2 * aVal n) (Or.inl hv.ne'))).const_mul (NVal n)
  have hd := (((hasDerivAt_const v (1 : ℝ)).sub h1).add h2).sub h3
  have hd' : HasDerivAt (fun x => F_m3 n (x ^ aVal n)) _ v :=
    hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hv) hrew)
  convert hd' using 1
  have hn3p : (n : ℝ) = 3 * pVal n := (three_mul_pVal n).symm
  have hN : NVal n = (3 * pVal n + 1) * (3 * pVal n + 2) / 2 := NVal_eq_pVal n
  have he1 : 3 / 2 + aVal n - 1 = aVal n + 1 / 2 := by ring
  have he2 : 3 / 2 + 2 * aVal n - 1 = 2 * aVal n + 1 / 2 := by ring
  have he3 : 1 + aVal n - 1 = aVal n := by ring
  have he4 : 1 + 2 * aVal n - 1 = 2 * aVal n := by ring
  rw [he1, he2, he3, he4, hn3p]
  unfold G_fn aVal
  rw [hN]
  field_simp [hp.ne']
  ring

/-! ### Explicit derivatives of `H, L, P` up to order 4 on `(0, 1]` -/

/-- Factor `f(v) = 1 - v^a` and its derivatives `f', f'', f''', f''''`. -/
def f_fn (a v : ℝ) : ℝ := 1 - v ^ a
def f1_fn (a v : ℝ) : ℝ := -a * v ^ (a - 1)
def f2_fn (a v : ℝ) : ℝ := a * (1 - a) * v ^ (a - 2)
def f3_fn (a v : ℝ) : ℝ := -a * (1 - a) * (2 - a) * v ^ (a - 3)
def f4_fn (a v : ℝ) : ℝ := a * (1 - a) * (2 - a) * (3 - a) * v ^ (a - 4)

/-- Factor `q(v) = 1 - 5 v^{2/5} + 4 v^{1/2}` and its derivatives `q', q'', q''', q''''`. -/
def q_fn (v : ℝ) : ℝ := 1 - 5 * v ^ ((2 : ℝ) / 5) + 4 * v ^ ((1 : ℝ) / 2)
def q1_fn (v : ℝ) : ℝ := -2 * v ^ (-(3 : ℝ) / 5) + 2 * v ^ (-(1 : ℝ) / 2)
def q2_fn (v : ℝ) : ℝ := (6 / 5) * v ^ (-(8 : ℝ) / 5) - v ^ (-(3 : ℝ) / 2)
def q3_fn (v : ℝ) : ℝ := -(48 / 25) * v ^ (-(13 : ℝ) / 5) + (3 / 2) * v ^ (-(5 : ℝ) / 2)
def q4_fn (v : ℝ) : ℝ := (624 / 125) * v ^ (-(18 : ℝ) / 5) - (15 / 4) * v ^ (-(7 : ℝ) / 2)

lemma hasDerivAt_f_fn (a : ℝ) {v : ℝ} (hv : 0 < v) : HasDerivAt (f_fn a) (f1_fn a v) v := by
  unfold f_fn f1_fn
  have h := (hasDerivAt_const v (1 : ℝ)).sub (Real.hasDerivAt_rpow_const (p := a) (Or.inl hv.ne'))
  convert h using 1; ring

lemma hasDerivAt_f1_fn (a : ℝ) {v : ℝ} (hv : 0 < v) : HasDerivAt (f1_fn a) (f2_fn a v) v := by
  unfold f1_fn f2_fn
  have h := (Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hv.ne')).const_mul (-a)
  convert h using 1
  have : a - 1 - 1 = a - 2 := by ring
  rw [this]; ring

lemma hasDerivAt_f2_fn (a : ℝ) {v : ℝ} (hv : 0 < v) : HasDerivAt (f2_fn a) (f3_fn a v) v := by
  unfold f2_fn f3_fn
  have h := (Real.hasDerivAt_rpow_const (p := a - 2) (Or.inl hv.ne')).const_mul (a * (1 - a))
  convert h using 1
  have : a - 2 - 1 = a - 3 := by ring
  rw [this]; ring

lemma hasDerivAt_f3_fn (a : ℝ) {v : ℝ} (hv : 0 < v) : HasDerivAt (f3_fn a) (f4_fn a v) v := by
  unfold f3_fn f4_fn
  have h := (Real.hasDerivAt_rpow_const (p := a - 3) (Or.inl hv.ne')).const_mul (-a * (1 - a) * (2 - a))
  convert h using 1
  have : a - 3 - 1 = a - 4 := by ring
  rw [this]; ring

lemma hasDerivAt_q_fn {v : ℝ} (hv : 0 < v) : HasDerivAt q_fn (q1_fn v) v := by
  unfold q_fn q1_fn
  have h1 := (Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 5) (Or.inl hv.ne')).const_mul 5
  have h2 := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl hv.ne')).const_mul 4
  have h := ((hasDerivAt_const v (1 : ℝ)).sub h1).add h2
  convert h using 1
  have e1 : (2 : ℝ) / 5 - 1 = -(3 : ℝ) / 5 := by norm_num
  have e2 : (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 := by norm_num
  rw [e1, e2]; ring

lemma hasDerivAt_q1_fn {v : ℝ} (hv : 0 < v) : HasDerivAt q1_fn (q2_fn v) v := by
  unfold q1_fn q2_fn
  have h1 := (Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 5) (Or.inl hv.ne')).const_mul (-2)
  have h2 := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl hv.ne')).const_mul 2
  have h := h1.add h2
  convert h using 1
  have e1 : -(3 : ℝ) / 5 - 1 = -(8 : ℝ) / 5 := by norm_num
  have e2 : -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 := by norm_num
  rw [e1, e2]; ring

lemma hasDerivAt_q2_fn {v : ℝ} (hv : 0 < v) : HasDerivAt q2_fn (q3_fn v) v := by
  unfold q2_fn q3_fn
  have h1 := (Real.hasDerivAt_rpow_const (p := -(8 : ℝ) / 5) (Or.inl hv.ne')).const_mul (6 / 5)
  have h2 := Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 2) (Or.inl hv.ne')
  have h := h1.sub h2
  convert h using 1
  have e1 : -(8 : ℝ) / 5 - 1 = -(13 : ℝ) / 5 := by norm_num
  have e2 : -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 := by norm_num
  rw [e1, e2]; ring

lemma hasDerivAt_q3_fn {v : ℝ} (hv : 0 < v) : HasDerivAt q3_fn (q4_fn v) v := by
  unfold q3_fn q4_fn
  have h1 := (Real.hasDerivAt_rpow_const (p := -(13 : ℝ) / 5) (Or.inl hv.ne')).const_mul (-(48 / 25))
  have h2 := (Real.hasDerivAt_rpow_const (p := -(5 : ℝ) / 2) (Or.inl hv.ne')).const_mul (3 / 2)
  have h := h1.add h2
  convert h using 1
  have e1 : -(13 : ℝ) / 5 - 1 = -(18 : ℝ) / 5 := by norm_num
  have e2 : -(5 : ℝ) / 2 - 1 = -(7 : ℝ) / 2 := by norm_num
  rw [e1, e2]; ring

/-- Signs of `f, f', f'', f''', f''''` on `(0, 1]` for `0 < a < 1`. -/
lemma f_signs {a v : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    0 ≤ f_fn a v ∧ f1_fn a v ≤ 0 ∧ 0 ≤ f2_fn a v ∧ f3_fn a v ≤ 0 ∧ 0 ≤ f4_fn a v := by
  have hvp : ∀ r : ℝ, 0 < v ^ r := fun r => Real.rpow_pos_of_pos hv0 r
  have hva : v ^ a ≤ 1 := Real.rpow_le_one hv0.le hv1 ha0.le
  refine ⟨by unfold f_fn; linarith, ?_, ?_, ?_, ?_⟩
  · unfold f1_fn; nlinarith [hvp (a - 1)]
  · unfold f2_fn; have := hvp (a - 2); nlinarith [mul_pos ha0 (sub_pos.mpr ha1)]
  · unfold f3_fn
    have hp := mul_pos (mul_pos ha0 (sub_pos.mpr ha1)) (show 0 < 2 - a by linarith)
    nlinarith [hvp (a - 3)]
  · unfold f4_fn
    have hp := mul_pos (mul_pos (mul_pos ha0 (sub_pos.mpr ha1)) (show 0 < 2 - a by linarith))
      (show 0 < 3 - a by linarith)
    nlinarith [hvp (a - 4)]

/-- Signs of `q, q', q'', q''', q''''` on `(0, 1]`. -/
lemma q_signs {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    0 ≤ q_fn v ∧ q1_fn v ≤ 0 ∧ 0 ≤ q2_fn v ∧ q3_fn v ≤ 0 ∧ 0 ≤ q4_fn v := by
  set r := v ^ ((1 : ℝ) / 10)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hv0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one hv0.le hv1 (by norm_num)
  have hr4 : v ^ ((2 : ℝ) / 5) = r ^ 4 := by
    rw [← Real.rpow_natCast r 4, ← Real.rpow_mul hv0.le]; congr 1; norm_num
  have hr5 : v ^ ((1 : ℝ) / 2) = r ^ 5 := by
    rw [← Real.rpow_natCast r 5, ← Real.rpow_mul hv0.le]; congr 1; norm_num
  have hcmp : ∀ α : ℝ, v ^ (α + (1 : ℝ) / 10) = v ^ α * r := fun α => by
    rw [Real.rpow_add hv0]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold q_fn; rw [hr4, hr5]
    have hfac : 1 - 5 * r ^ 4 + 4 * r ^ 5 = (1 - r) ^ 2 * (1 + 2 * r + 3 * r ^ 2 + 4 * r ^ 3) := by ring
    rw [hfac]; positivity
  · unfold q1_fn
    have he : -(1 : ℝ) / 2 = -(3 : ℝ) / 5 + (1 : ℝ) / 10 := by norm_num
    rw [he, hcmp]
    have hvp : 0 < v ^ (-(3 : ℝ) / 5) := Real.rpow_pos_of_pos hv0 _
    nlinarith
  · unfold q2_fn
    have he : -(3 : ℝ) / 2 = -(8 : ℝ) / 5 + (1 : ℝ) / 10 := by norm_num
    rw [he, hcmp]
    have hvp : 0 < v ^ (-(8 : ℝ) / 5) := Real.rpow_pos_of_pos hv0 _
    nlinarith
  · unfold q3_fn
    have he : -(5 : ℝ) / 2 = -(13 : ℝ) / 5 + (1 : ℝ) / 10 := by norm_num
    rw [he, hcmp]
    have hvp : 0 < v ^ (-(13 : ℝ) / 5) := Real.rpow_pos_of_pos hv0 _
    nlinarith
  · unfold q4_fn
    have he : -(7 : ℝ) / 2 = -(18 : ℝ) / 5 + (1 : ℝ) / 10 := by norm_num
    rw [he, hcmp]
    have hvp : 0 < v ^ (-(18 : ℝ) / 5) := Real.rpow_pos_of_pos hv0 _
    nlinarith

/-- Product `H(v) = f(v) * q(v) = h(v^a)` and its 4 derivatives. -/
def H_fn (a v : ℝ) : ℝ := f_fn a v * q_fn v
def H1_fn (a v : ℝ) : ℝ := f1_fn a v * q_fn v + f_fn a v * q1_fn v
def H2_fn (a v : ℝ) : ℝ := f2_fn a v * q_fn v + 2 * f1_fn a v * q1_fn v + f_fn a v * q2_fn v
def H3_fn (a v : ℝ) : ℝ :=
  f3_fn a v * q_fn v + 3 * f2_fn a v * q1_fn v + 3 * f1_fn a v * q2_fn v + f_fn a v * q3_fn v
def H4_fn (a v : ℝ) : ℝ :=
  f4_fn a v * q_fn v + 4 * f3_fn a v * q1_fn v + 6 * f2_fn a v * q2_fn v +
    4 * f1_fn a v * q3_fn v + f_fn a v * q4_fn v

lemma H_fn_eq_h {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : 0 < v) :
    H_fn (aVal n) v = h_m3 n (v ^ aVal n) := by
  unfold H_fn f_fn q_fn h_m3 aVal
  have hp : 0 < pVal n := pVal_pos hn
  have h1 : (v ^ (1 / (2 * pVal n))) ^ (4 * pVal n / 5) = v ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_mul hv.le]; congr 1; field_simp [hp.ne']; ring
  have h2 : (v ^ (1 / (2 * pVal n))) ^ pVal n = v ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_mul hv.le]; congr 1; field_simp [hp.ne']
  rw [h1, h2]

lemma hasDerivAt_H_fn (a : ℝ) {v : ℝ} (hv : 0 < v) : HasDerivAt (H_fn a) (H1_fn a v) v := by
  unfold H_fn H1_fn
  exact (hasDerivAt_f_fn a hv).mul (hasDerivAt_q_fn hv)

lemma hasDerivAt_H1_fn (a : ℝ) {v : ℝ} (hv : 0 < v) : HasDerivAt (H1_fn a) (H2_fn a v) v := by
  unfold H1_fn H2_fn
  have h := ((hasDerivAt_f1_fn a hv).mul (hasDerivAt_q_fn hv)).add
    ((hasDerivAt_f_fn a hv).mul (hasDerivAt_q1_fn hv))
  convert h using 1; ring

lemma hasDerivAt_H2_fn (a : ℝ) {v : ℝ} (hv : 0 < v) : HasDerivAt (H2_fn a) (H3_fn a v) v := by
  unfold H2_fn H3_fn
  have h := (((hasDerivAt_f2_fn a hv).mul (hasDerivAt_q_fn hv)).add
    (((hasDerivAt_f1_fn a hv).const_mul 2).mul (hasDerivAt_q1_fn hv))).add
    ((hasDerivAt_f_fn a hv).mul (hasDerivAt_q2_fn hv))
  convert h using 1; ring

lemma hasDerivAt_H3_fn (a : ℝ) {v : ℝ} (hv : 0 < v) : HasDerivAt (H3_fn a) (H4_fn a v) v := by
  unfold H3_fn H4_fn
  have h := ((((hasDerivAt_f3_fn a hv).mul (hasDerivAt_q_fn hv)).add
    (((hasDerivAt_f2_fn a hv).const_mul 3).mul (hasDerivAt_q1_fn hv))).add
    (((hasDerivAt_f1_fn a hv).const_mul 3).mul (hasDerivAt_q2_fn hv))).add
    ((hasDerivAt_f_fn a hv).mul (hasDerivAt_q3_fn hv))
  convert h using 1; ring

lemma H_signs {a v : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    0 ≤ H_fn a v ∧ H1_fn a v ≤ 0 ∧ 0 ≤ H2_fn a v ∧ H3_fn a v ≤ 0 ∧ 0 ≤ H4_fn a v := by
  rcases f_signs ha0 ha1 hv0 hv1 with ⟨hf0, hf1, hf2, hf3, hf4⟩
  rcases q_signs hv0 hv1 with ⟨hq0, hq1, hq2, hq3, hq4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold H_fn; nlinarith
  · unfold H1_fn; nlinarith
  · unfold H2_fn; nlinarith
  · unfold H3_fn; nlinarith
  · unfold H4_fn; nlinarith

lemma H_one_vanish (a : ℝ) : H_fn a 1 = 0 ∧ H1_fn a 1 = 0 ∧ H2_fn a 1 = 0 := by
  have hf : f_fn a 1 = 0 := by unfold f_fn; simp
  have hq : q_fn 1 = 0 := by unfold q_fn; simp; norm_num
  have hq1 : q1_fn 1 = 0 := by unfold q1_fn; simp
  refine ⟨by unfold H_fn; rw [hf, zero_mul], by unfold H1_fn; rw [hf, hq]; ring,
    by unfold H2_fn; rw [hf, hq, hq1]; ring⟩

/-- `L(v) = v^{a-1} H(v)` and its derivatives up to order 3. -/
def L_fn (a v : ℝ) : ℝ := v ^ (a - 1) * H_fn a v
def L1_fn (a v : ℝ) : ℝ := (a - 1) * v ^ (a - 2) * H_fn a v + v ^ (a - 1) * H1_fn a v
def L2_fn (a v : ℝ) : ℝ :=
  (a - 1) * (a - 2) * v ^ (a - 3) * H_fn a v +
  2 * (a - 1) * v ^ (a - 2) * H1_fn a v +
  v ^ (a - 1) * H2_fn a v
def L3_fn (a v : ℝ) : ℝ :=
  (a - 1) * (a - 2) * (a - 3) * v ^ (a - 4) * H_fn a v +
  3 * (a - 1) * (a - 2) * v ^ (a - 3) * H1_fn a v +
  3 * (a - 1) * v ^ (a - 2) * H2_fn a v +
  v ^ (a - 1) * H3_fn a v

/-- `P(v) = v^{a-2} H(v)` and its derivatives up to order 4. -/
def P_fn (a v : ℝ) : ℝ := v ^ (a - 2) * H_fn a v
def P1_fn (a v : ℝ) : ℝ := (a - 2) * v ^ (a - 3) * H_fn a v + v ^ (a - 2) * H1_fn a v
def P2_fn (a v : ℝ) : ℝ :=
  (a - 2) * (a - 3) * v ^ (a - 4) * H_fn a v +
  2 * (a - 2) * v ^ (a - 3) * H1_fn a v +
  v ^ (a - 2) * H2_fn a v
def P3_fn (a v : ℝ) : ℝ :=
  (a - 2) * (a - 3) * (a - 4) * v ^ (a - 5) * H_fn a v +
  3 * (a - 2) * (a - 3) * v ^ (a - 4) * H1_fn a v +
  3 * (a - 2) * v ^ (a - 3) * H2_fn a v +
  v ^ (a - 2) * H3_fn a v
def P4_fn (a v : ℝ) : ℝ :=
  (a - 2) * (a - 3) * (a - 4) * (a - 5) * v ^ (a - 6) * H_fn a v +
  4 * (a - 2) * (a - 3) * (a - 4) * v ^ (a - 5) * H1_fn a v +
  6 * (a - 2) * (a - 3) * v ^ (a - 4) * H2_fn a v +
  4 * (a - 2) * v ^ (a - 3) * H3_fn a v +
  v ^ (a - 2) * H4_fn a v

lemma hasDerivAt_L_fn (a : ℝ) {v : ℝ} (hv : 0 < v) : HasDerivAt (L_fn a) (L1_fn a v) v := by
  unfold L_fn L1_fn
  have h := (Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hv.ne')).mul (hasDerivAt_H_fn a hv)
  convert h using 1
  have : a - 1 - 1 = a - 2 := by ring
  rw [this]

lemma hasDerivAt_L1_fn (a : ℝ) {v : ℝ} (hv : 0 < v) : HasDerivAt (L1_fn a) (L2_fn a v) v := by
  unfold L1_fn L2_fn
  have h1 := ((Real.hasDerivAt_rpow_const (p := a - 2) (Or.inl hv.ne')).const_mul (a - 1)).mul
    (hasDerivAt_H_fn a hv)
  have h2 := (Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hv.ne')).mul (hasDerivAt_H1_fn a hv)
  have h := h1.add h2
  convert h using 1
  have e1 : a - 2 - 1 = a - 3 := by ring
  have e2 : a - 1 - 1 = a - 2 := by ring
  rw [e1, e2]; ring

lemma hasDerivAt_L2_fn (a : ℝ) {v : ℝ} (hv : 0 < v) : HasDerivAt (L2_fn a) (L3_fn a v) v := by
  unfold L2_fn L3_fn
  have h1 := ((Real.hasDerivAt_rpow_const (p := a - 3) (Or.inl hv.ne')).const_mul ((a - 1) * (a - 2))).mul
    (hasDerivAt_H_fn a hv)
  have h2 := ((Real.hasDerivAt_rpow_const (p := a - 2) (Or.inl hv.ne')).const_mul (2 * (a - 1))).mul
    (hasDerivAt_H1_fn a hv)
  have h3 := (Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hv.ne')).mul (hasDerivAt_H2_fn a hv)
  have h := (h1.add h2).add h3
  convert h using 1
  have e1 : a - 3 - 1 = a - 4 := by ring
  have e2 : a - 2 - 1 = a - 3 := by ring
  have e3 : a - 1 - 1 = a - 2 := by ring
  rw [e1, e2, e3]; ring

lemma hasDerivAt_P_fn (a : ℝ) {v : ℝ} (hv : 0 < v) : HasDerivAt (P_fn a) (P1_fn a v) v := by
  unfold P_fn P1_fn
  have h := (Real.hasDerivAt_rpow_const (p := a - 2) (Or.inl hv.ne')).mul (hasDerivAt_H_fn a hv)
  convert h using 1
  have : a - 2 - 1 = a - 3 := by ring
  rw [this]

lemma hasDerivAt_P1_fn (a : ℝ) {v : ℝ} (hv : 0 < v) : HasDerivAt (P1_fn a) (P2_fn a v) v := by
  unfold P1_fn P2_fn
  have h1 := ((Real.hasDerivAt_rpow_const (p := a - 3) (Or.inl hv.ne')).const_mul (a - 2)).mul
    (hasDerivAt_H_fn a hv)
  have h2 := (Real.hasDerivAt_rpow_const (p := a - 2) (Or.inl hv.ne')).mul (hasDerivAt_H1_fn a hv)
  have h := h1.add h2
  convert h using 1
  have e1 : a - 3 - 1 = a - 4 := by ring
  have e2 : a - 2 - 1 = a - 3 := by ring
  rw [e1, e2]; ring

lemma hasDerivAt_P2_fn (a : ℝ) {v : ℝ} (hv : 0 < v) : HasDerivAt (P2_fn a) (P3_fn a v) v := by
  unfold P2_fn P3_fn
  have h1 := ((Real.hasDerivAt_rpow_const (p := a - 4) (Or.inl hv.ne')).const_mul ((a - 2) * (a - 3))).mul
    (hasDerivAt_H_fn a hv)
  have h2 := ((Real.hasDerivAt_rpow_const (p := a - 3) (Or.inl hv.ne')).const_mul (2 * (a - 2))).mul
    (hasDerivAt_H1_fn a hv)
  have h3 := (Real.hasDerivAt_rpow_const (p := a - 2) (Or.inl hv.ne')).mul (hasDerivAt_H2_fn a hv)
  have h := (h1.add h2).add h3
  convert h using 1
  have e1 : a - 4 - 1 = a - 5 := by ring
  have e2 : a - 3 - 1 = a - 4 := by ring
  have e3 : a - 2 - 1 = a - 3 := by ring
  rw [e1, e2, e3]; ring

lemma hasDerivAt_P3_fn (a : ℝ) {v : ℝ} (hv : 0 < v) : HasDerivAt (P3_fn a) (P4_fn a v) v := by
  unfold P3_fn P4_fn
  have h1 := ((Real.hasDerivAt_rpow_const (p := a - 5) (Or.inl hv.ne')).const_mul
    ((a - 2) * (a - 3) * (a - 4))).mul (hasDerivAt_H_fn a hv)
  have h2 := ((Real.hasDerivAt_rpow_const (p := a - 4) (Or.inl hv.ne')).const_mul
    (3 * (a - 2) * (a - 3))).mul (hasDerivAt_H1_fn a hv)
  have h3 := ((Real.hasDerivAt_rpow_const (p := a - 3) (Or.inl hv.ne')).const_mul
    (3 * (a - 2))).mul (hasDerivAt_H2_fn a hv)
  have h4 := (Real.hasDerivAt_rpow_const (p := a - 2) (Or.inl hv.ne')).mul (hasDerivAt_H3_fn a hv)
  have h := ((h1.add h2).add h3).add h4
  convert h using 1
  have e1 : a - 5 - 1 = a - 6 := by ring
  have e2 : a - 4 - 1 = a - 5 := by ring
  have e3 : a - 3 - 1 = a - 4 := by ring
  have e4 : a - 2 - 1 = a - 3 := by ring
  rw [e1, e2, e3, e4]; ring

lemma LP_one_vanish (a : ℝ) :
    L_fn a 1 = 0 ∧ L1_fn a 1 = 0 ∧ L2_fn a 1 = 0 ∧
    P_fn a 1 = 0 ∧ P1_fn a 1 = 0 ∧ P2_fn a 1 = 0 := by
  rcases H_one_vanish a with ⟨h0, h1, h2⟩
  refine ⟨by unfold L_fn; rw [h0]; ring, by unfold L1_fn; rw [h0, h1]; ring,
    by unfold L2_fn; rw [h0, h1, h2]; ring,
    by unfold P_fn; rw [h0]; ring, by unfold P1_fn; rw [h0, h1]; ring,
    by unfold P2_fn; rw [h0, h1, h2]; ring⟩

/-- Signs of `P'' >= 0`, `P''' <= 0`, `P'''' >= 0`, and comparison `-L''' >= (1 - a) * P''`. -/
lemma P_signs_and_L3_cmp {a v : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    0 ≤ P2_fn a v ∧ P3_fn a v ≤ 0 ∧ 0 ≤ P4_fn a v ∧ (1 - a) * P2_fn a v ≤ -L3_fn a v := by
  rcases H_signs ha0 ha1 hv0 hv1 with ⟨hH0, hH1, hH2, hH3, hH4⟩
  have hvp : ∀ r : ℝ, 0 < v ^ r := fun r => Real.rpow_pos_of_pos hv0 r
  have ha1' : 0 < 1 - a := by linarith
  have ha2' : 0 < 2 - a := by linarith
  have ha3' : 0 < 3 - a := by linarith
  have ha4' : 0 < 4 - a := by linarith
  have ha5' : 0 < 5 - a := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold P2_fn
    have t1 : 0 ≤ (a - 2) * (a - 3) * v ^ (a - 4) * H_fn a v := by
      have : (a - 2) * (a - 3) = (2 - a) * (3 - a) := by ring
      rw [this]; exact mul_nonneg (mul_nonneg (mul_pos ha2' ha3').le (hvp _).le) hH0
    have t2 : 0 ≤ 2 * (a - 2) * v ^ (a - 3) * H1_fn a v := by
      have : 2 * (a - 2) * v ^ (a - 3) * H1_fn a v = 2 * (2 - a) * v ^ (a - 3) * (-H1_fn a v) := by ring
      rw [this]; exact mul_nonneg (mul_nonneg (by linarith) (hvp _).le) (by linarith)
    have t3 : 0 ≤ v ^ (a - 2) * H2_fn a v := mul_nonneg (hvp _).le hH2
    linarith
  · unfold P3_fn
    have t1 : (a - 2) * (a - 3) * (a - 4) * v ^ (a - 5) * H_fn a v ≤ 0 := by
      have : (a - 2) * (a - 3) * (a - 4) = -((2 - a) * (3 - a) * (4 - a)) := by ring
      rw [this]
      have hp : 0 ≤ (2 - a) * (3 - a) * (4 - a) * v ^ (a - 5) * H_fn a v :=
        mul_nonneg (mul_nonneg (mul_pos (mul_pos ha2' ha3') ha4').le (hvp _).le) hH0
      linarith
    have t2 : 3 * (a - 2) * (a - 3) * v ^ (a - 4) * H1_fn a v ≤ 0 := by
      have : 3 * (a - 2) * (a - 3) = 3 * (2 - a) * (3 - a) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by nlinarith) (hvp _).le) hH1
    have t3 : 3 * (a - 2) * v ^ (a - 3) * H2_fn a v ≤ 0 := by
      have : 3 * (a - 2) * v ^ (a - 3) * H2_fn a v = -(3 * (2 - a) * v ^ (a - 3) * H2_fn a v) := by ring
      rw [this]
      have hp : 0 ≤ 3 * (2 - a) * v ^ (a - 3) * H2_fn a v :=
        mul_nonneg (mul_nonneg (by linarith) (hvp _).le) hH2
      linarith
    have t4 : v ^ (a - 2) * H3_fn a v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hvp _).le hH3
    linarith
  · unfold P4_fn
    have t1 : 0 ≤ (a - 2) * (a - 3) * (a - 4) * (a - 5) * v ^ (a - 6) * H_fn a v := by
      have : (a - 2) * (a - 3) * (a - 4) * (a - 5) = (2 - a) * (3 - a) * (4 - a) * (5 - a) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg (mul_pos (mul_pos (mul_pos ha2' ha3') ha4') ha5').le (hvp _).le) hH0
    have t2 : 0 ≤ 4 * (a - 2) * (a - 3) * (a - 4) * v ^ (a - 5) * H1_fn a v := by
      have : 4 * (a - 2) * (a - 3) * (a - 4) * v ^ (a - 5) * H1_fn a v =
          4 * (2 - a) * (3 - a) * (4 - a) * v ^ (a - 5) * (-H1_fn a v) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg (by nlinarith [mul_pos ha2' ha3']) (hvp _).le) (by linarith)
    have t3 : 0 ≤ 6 * (a - 2) * (a - 3) * v ^ (a - 4) * H2_fn a v := by
      have : 6 * (a - 2) * (a - 3) = 6 * (2 - a) * (3 - a) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg (by nlinarith) (hvp _).le) hH2
    have t4 : 0 ≤ 4 * (a - 2) * v ^ (a - 3) * H3_fn a v := by
      have : 4 * (a - 2) * v ^ (a - 3) * H3_fn a v = 4 * (2 - a) * v ^ (a - 3) * (-H3_fn a v) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg (by linarith) (hvp _).le) (by linarith)
    have t5 : 0 ≤ v ^ (a - 2) * H4_fn a v := mul_nonneg (hvp _).le hH4
    linarith
  · -- Exact comparison `-L''' - (1 - a) * P'' >= 0` in the nonnegative basis!
    unfold L3_fn P2_fn
    have hdiff : -((a - 1) * (a - 2) * (a - 3) * v ^ (a - 4) * H_fn a v +
          3 * (a - 1) * (a - 2) * v ^ (a - 3) * H1_fn a v +
          3 * (a - 1) * v ^ (a - 2) * H2_fn a v +
          v ^ (a - 1) * H3_fn a v) -
        (1 - a) * ((a - 2) * (a - 3) * v ^ (a - 4) * H_fn a v +
          2 * (a - 2) * v ^ (a - 3) * H1_fn a v +
          v ^ (a - 2) * H2_fn a v) =
        (1 - a) * (2 - a) * v ^ (a - 3) * (-H1_fn a v) +
        2 * (1 - a) * v ^ (a - 2) * H2_fn a v +
        v ^ (a - 1) * (-H3_fn a v) := by ring
    have h1 : 0 ≤ (1 - a) * (2 - a) * v ^ (a - 3) * (-H1_fn a v) :=
      mul_nonneg (mul_nonneg (mul_pos ha1' ha2').le (hvp _).le) (by linarith)
    have h2 : 0 ≤ 2 * (1 - a) * v ^ (a - 2) * H2_fn a v :=
      mul_nonneg (mul_nonneg (by linarith) (hvp _).le) hH2
    have h3 : 0 ≤ v ^ (a - 1) * (-H3_fn a v) :=
      mul_nonneg (hvp _).le (by linarith)
    linarith

/-! ### Kernels `M`, `T`, their jumps `j_M`, `j_T`, and strict positivity of `j_M` -/

/-- First mixed-derivative kernel `M(u, v) = T_Z(u, v) / N` on `u <= v` (Equation (6.1)). -/
def M_up (n : ℕ) (u v : ℝ) : ℝ :=
  -(G1_fn n v) / (2 * pVal n) -
    2 * cVal n * (1 - deltaVal) * (L_fn (aVal n) v + (v - u) * L1_fn (aVal n) v) -
    3 * cVal n * deltaVal * (2 * (v - u) * P_fn (aVal n) v + (v - u) ^ 2 * P1_fn (aVal n) v)

/-- Symmetric kernel `M(u, v)` on `(0, 1]^2`. -/
def M_ker (n : ℕ) (u v : ℝ) : ℝ :=
  if u ≤ v then M_up n u v else M_up n v u

/-- Diagonal jump `j_M(v)` of `M` (Equation (6.1)). -/
def jM_fn (n : ℕ) (v : ℝ) : ℝ :=
  G2_fn n v / (2 * pVal n) + 6 * cVal n * (1 - deltaVal) * L1_fn (aVal n) v +
    12 * cVal n * deltaVal * P_fn (aVal n) v

/-- Second mixed-derivative kernel `T(u, v) = T_M(u, v)` on `u <= v` (Equation (6.2)). -/
def T_up (n : ℕ) (u v : ℝ) : ℝ :=
  2 * cVal n * (1 - deltaVal) * L2_fn (aVal n) v + 12 * cVal n * deltaVal * P1_fn (aVal n) v +
    6 * cVal n * deltaVal * (v - u) * P2_fn (aVal n) v

/-- Symmetric kernel `T(u, v)` on `(0, 1]^2`. -/
def T_ker (n : ℕ) (u v : ℝ) : ℝ :=
  if u ≤ v then T_up n u v else T_up n v u

/-- Diagonal jump `j_T(v)` of `T` (Equation (6.2)). -/
def jT_fn (n : ℕ) (v : ℝ) : ℝ :=
  -2 * cVal n * (1 - deltaVal) * L3_fn (aVal n) v - 24 * cVal n * deltaVal * P2_fn (aVal n) v

/-- Third mixed-derivative kernel `T_T(u, v) = -6 c d P'''(max u v)` (Equation (6.2)). -/
def TT_ker (n : ℕ) (u v : ℝ) : ℝ :=
  -6 * cVal n * deltaVal * P3_fn (aVal n) (max u v)

/-- **Equation (6.3)**: Exact base curvature formula for `G''(v) / (2p)`. -/
lemma G2_scaled_eq {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : 0 < v) :
    let p := pVal n
    let t := v ^ aVal n
    8 * p ^ 3 * v ^ 2 / t * (G2_fn n v / (2 * p)) =
      (1 - t) * (4 * p ^ 2 - 1 - (p ^ 2 - 1) * t ^ p) + 3 * t * (1 - t ^ p) := by
  intro p t
  have hp : 0 < p := pVal_pos hn
  have hvne : v ≠ 0 := hv.ne'
  have ht0 : 0 < t := Real.rpow_pos_of_pos hv _
  have ha : aVal n = 1 / (2 * p) := rfl
  have htp : t ^ p = v ^ ((1 : ℝ) / 2) := by
    simp only [t, aVal, p]
    rw [← Real.rpow_mul hv.le]; congr 1
    have hpne : pVal n ≠ 0 := (pVal_pos hn).ne'
    field_simp [hpne]
  have hr1 : v ^ (aVal n - 2) = t / v ^ 2 := by
    rw [Real.rpow_sub hv, Real.rpow_two]
  have hr2 : v ^ (2 * aVal n - 2) = t ^ 2 / v ^ 2 := by
    rw [Real.rpow_sub hv, Real.rpow_two, mul_comm 2 (aVal n), Real.rpow_mul hv.le, Real.rpow_two]
  have hr3 : v ^ (aVal n - 3 / 2) = t * t ^ p / v ^ 2 := by
    rw [htp]
    have : aVal n - 3 / 2 = aVal n + 1 / 2 - 2 := by ring
    rw [this, Real.rpow_sub hv, Real.rpow_add hv, Real.rpow_two]
  have hr4 : v ^ (2 * aVal n - 3 / 2) = t ^ 2 * t ^ p / v ^ 2 := by
    rw [htp]
    have : 2 * aVal n - 3 / 2 = 2 * aVal n + 1 / 2 - 2 := by ring
    rw [this, Real.rpow_sub hv, Real.rpow_add hv, Real.rpow_two]
    have h2 : v ^ (2 * aVal n) = t ^ 2 := by
      simp only [t]; rw [mul_comm, Real.rpow_mul hv.le, Real.rpow_two]
    rw [h2]
  unfold G2_fn
  change 8 * p ^ 3 * v ^ 2 / t *
      ((-(2 * p + 1) * aVal n * (aVal n - 1) * v ^ (aVal n - 2) +
        (p + 1) * (2 * aVal n) * (2 * aVal n - 1) * v ^ (2 * aVal n - 2) +
        (aVal n + 1 / 2) * (aVal n - 1 / 2) * v ^ (aVal n - 3 / 2) -
        (2 * aVal n + 1 / 2) * (2 * aVal n - 1 / 2) * v ^ (2 * aVal n - 3 / 2)) / (2 * p)) = _
  rw [hr1, hr2, hr3, hr4, ha]
  field_simp [hp.ne', hvne, ht0.ne']
  ring

/-- **Strict positivity of `j_M(v)` on `(0, 1)` and `j_M(1) = 0`** for all `n >= 4`! -/
theorem jM_pos_on_Ioo {n : ℕ} (hn : 4 ≤ n) {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    0 < jM_fn n v := by
  have hn1 : 1 ≤ n := by omega
  have hp : 0 < pVal n := pVal_pos hn1
  have hp1 : 1 < pVal n := by
    unfold pVal
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set p := pVal n
  set t := v ^ aVal n
  have ht0 : 0 < t := Real.rpow_pos_of_pos hv0 _
  have ht1 : t < 1 := Real.rpow_lt_one hv0.le hv1 (aVal_pos hn1)
  have hscale_pos : 0 < 8 * p ^ 3 * v ^ 2 / t := by positivity
  suffices hscaled : 0 < 8 * p ^ 3 * v ^ 2 / t * jM_fn n v by
    exact pos_of_mul_pos_right hscaled hscale_pos.le
  by_cases hle : n ≤ 12
  · -- Case `p <= 4`: `c = 0`, so `j_M(v) = G''(v) / (2p)`
    have hc0 : cVal n = 0 := by unfold cVal; simp [hle]
    have hj : jM_fn n v = G2_fn n v / (2 * p) := by unfold jM_fn; simp [hc0, p]
    rw [hj, G2_scaled_eq hn1 hv0]
    have htp1 : t ^ p < 1 := Real.rpow_lt_one ht0.le ht1 hp
    have htp0 : 0 < t ^ p := Real.rpow_pos_of_pos ht0 p
    have hbr : 0 < 4 * p ^ 2 - 1 - (p ^ 2 - 1) * t ^ p := by
      have hle' : (p ^ 2 - 1) * t ^ p ≤ p ^ 2 - 1 :=
        mul_le_of_le_one_right (by nlinarith) htp1.le
      nlinarith
    have hterm1 : 0 < (1 - t) * (4 * p ^ 2 - 1 - (p ^ 2 - 1) * t ^ p) :=
      mul_pos (by linarith) hbr
    have hterm2 : 0 < 3 * t * (1 - t ^ p) := by nlinarith
    linarith
  · -- Case `n >= 13` (`p > 4`): `c = 19 / (200 p)`, Equation (6.4) + `varphi_nonneg`!
    have hn13 : 13 ≤ n := by omega
    have hp4 : 4 < p := by
      unfold p pVal
      have : (13 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn13
      linarith
    have hc : cVal n = 19 / (200 * p) := by unfold cVal; simp [hle, p]
    set q := t ^ (p / 5)
    have hq0 : 0 < q := Real.rpow_pos_of_pos ht0 _
    have hq1 : q < 1 := Real.rpow_lt_one ht0.le ht1 (by positivity)
    set chi := 1 - 5 * q ^ 4 + 4 * q ^ 5
    set eta := q ^ 4 * (1 - q)
    have hchi_nn : 0 ≤ chi := by
      have : chi = (1 - q) ^ 2 * (1 + 2 * q + 3 * q ^ 2 + 4 * q ^ 3) := by simp only [chi]; ring
      rw [this]; positivity
    have heta_nn : 0 ≤ eta := mul_nonneg (pow_nonneg hq0.le 4) (by linarith)
    -- Express `q_fn v`, `q1_fn v`, `v^{a-1}`, `v^{a-2}` in terms of `(p, v, t, q)`
    have hq_eq : q = v ^ ((1 : ℝ) / 10) := by
      simp only [q, t, aVal, p]
      rw [← Real.rpow_mul hv0.le]; congr 1
      have hpne : pVal n ≠ 0 := (pVal_pos hn1).ne'
      field_simp [hpne]; ring
    have hq5 : t ^ p = q ^ 5 := by
      simp only [q]; rw [← Real.rpow_natCast (t ^ (p / 5)) 5, ← Real.rpow_mul ht0.le]
      congr 1; ring
    have hqv : q_fn v = chi := by
      unfold q_fn; simp only [chi, hq_eq]
      have h4 : v ^ ((2 : ℝ) / 5) = (v ^ ((1 : ℝ) / 10)) ^ 4 := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hv0.le]; congr 1; norm_num
      have h5 : v ^ ((1 : ℝ) / 2) = (v ^ ((1 : ℝ) / 10)) ^ 5 := by
        rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hv0.le]; congr 1; norm_num
      rw [h4, h5]
    have hq1v : v * q1_fn v = -2 * eta := by
      unfold q1_fn; simp only [eta, hq_eq]
      have h1 : v * v ^ (-(3 : ℝ) / 5) = (v ^ ((1 : ℝ) / 10)) ^ 4 := by
        rw [← Real.rpow_one_add' hv0.le (by norm_num : (1 : ℝ) + -(3 : ℝ) / 5 ≠ 0)]
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hv0.le]; congr 1; norm_num
      have h2 : v * v ^ (-(1 : ℝ) / 2) = (v ^ ((1 : ℝ) / 10)) ^ 5 := by
        rw [← Real.rpow_one_add' hv0.le (by norm_num : (1 : ℝ) + -(1 : ℝ) / 2 ≠ 0)]
        rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hv0.le]; congr 1; norm_num
      calc
        v * (-2 * v ^ (-(3 : ℝ) / 5) + 2 * v ^ (-(1 : ℝ) / 2))
          = -2 * (v * v ^ (-(3 : ℝ) / 5)) + 2 * (v * v ^ (-(1 : ℝ) / 2)) := by ring
        _ = -2 * (v ^ ((1 : ℝ) / 10)) ^ 4 + 2 * (v ^ ((1 : ℝ) / 10)) ^ 5 := by rw [h1, h2]
        _ = -2 * ((v ^ ((1 : ℝ) / 10)) ^ 4 * (1 - v ^ ((1 : ℝ) / 10))) := by ring
    have hva1 : v ^ (aVal n - 1) = t / v := by rw [Real.rpow_sub hv0, Real.rpow_one]
    have hva2 : v ^ (aVal n - 2) = t / v ^ 2 := by rw [Real.rpow_sub hv0, Real.rpow_two]
    -- Exact identity (6.4)
    have hsplit : 8 * p ^ 3 * v ^ 2 / t * jM_fn n v =
        p ^ 2 * (1 - t) * (3 - 541 / 200 * chi - 4 * eta) - 171 / 80 * p * t * chi +
        (1 - t) * ((171 / 80 * p - 1) * chi + (9 / 20 * p ^ 2 - 5) * eta) +
        3 * t * (1 - q ^ 5) := by
      unfold jM_fn
      have hG := G2_scaled_eq hn1 hv0
      dsimp only at hG
      have hL1 : 8 * p ^ 3 * v ^ 2 / t * L1_fn (aVal n) v =
          4 * p ^ 2 * ((1 - 2 * p) * (1 - t) * chi - t * chi - 4 * p * (1 - t) * eta) := by
        unfold L1_fn H_fn H1_fn f_fn f1_fn
        rw [hva1, hva2, hqv]
        have hmul : v * q1_fn v = -2 * eta := hq1v
        have hq1' : q1_fn v = -2 * eta / v := by
          rw [← hmul]; field_simp [hv0.ne']
        rw [hq1']
        change 8 * p ^ 3 * v ^ 2 / t *
            ((aVal n - 1) * (t / v ^ 2) * ((1 - t) * chi) +
              t / v * (-(aVal n) * (t / v) * chi + (1 - t) * (-2 * eta / v))) = _
        have ha : aVal n = 1 / (2 * p) := rfl
        rw [ha]
        field_simp [hp.ne', hv0.ne', ht0.ne']
        ring
      have hP0 : 8 * p ^ 3 * v ^ 2 / t * P_fn (aVal n) v = 8 * p ^ 3 * (1 - t) * chi := by
        unfold P_fn H_fn f_fn
        rw [hva2, hqv]
        change 8 * p ^ 3 * v ^ 2 / t * (t / v ^ 2 * ((1 - t) * chi)) = _
        field_simp [hv0.ne', ht0.ne']
      have hcomb : 8 * p ^ 3 * v ^ 2 / t *
          (G2_fn n v / (2 * p) + 6 * cVal n * (1 - deltaVal) * L1_fn (aVal n) v +
            12 * cVal n * deltaVal * P_fn (aVal n) v) =
          (8 * p ^ 3 * v ^ 2 / t * (G2_fn n v / (2 * p))) +
          6 * cVal n * (1 - deltaVal) * (8 * p ^ 3 * v ^ 2 / t * L1_fn (aVal n) v) +
          12 * cVal n * deltaVal * (8 * p ^ 3 * v ^ 2 / t * P_fn (aVal n) v) := by ring
      rw [hcomb, hG, hL1, hP0, hc, deltaVal, hq5]
      have h1q5 : 1 - q ^ 5 = chi + 5 * eta := by simp only [chi, eta]; ring
      field_simp [hp.ne']
      simp only [chi, eta]
      ring
    rw [hsplit]
    -- Show terms 1+2 >= 0 via `varphi_nonneg`, term 3 >= 0, and term 4 > 0!
    set u := -Real.log q
    have hu_pos : 0 < u := neg_pos.mpr (Real.log_neg hq0 hq1)
    have hq_exp : q = Real.exp (-u) := by
      simp only [u, neg_neg, Real.exp_log hq0]
    have ht_exp : t = Real.exp (-5 * u / p) := by
      have h1 : t ^ (p / 5) = Real.exp (-u) := hq_exp
      have h2 : t = (t ^ (p / 5)) ^ (5 / p) := by
        rw [← Real.rpow_mul ht0.le]
        have : p / 5 * (5 / p) = 1 := by field_simp [hp.ne']
        rw [this, Real.rpow_one]
      rw [h2, h1, ← Real.exp_mul]
      congr 1; ring
    have h1t_lb : 5 * u * t ≤ p * (1 - t) := by
      have hexp : 1 + 5 * u / p ≤ Real.exp (5 * u / p) := by
        linarith [Real.add_one_le_exp (5 * u / p)]
      have hinv : Real.exp (5 * u / p) * t = 1 := by
        rw [ht_exp, ← Real.exp_add]
        have : 5 * u / p + -5 * u / p = 0 := by ring
        rw [this, Real.exp_zero]
      have hmul : (1 + 5 * u / p) * t ≤ 1 := by
        calc
          (1 + 5 * u / p) * t ≤ Real.exp (5 * u / p) * t :=
            mul_le_mul_of_nonneg_right hexp ht0.le
          _ = 1 := hinv
      have hmul' : 5 * u / p * t ≤ 1 - t := by linarith
      have := mul_le_mul_of_nonneg_left hmul' hp.le
      have heq : p * (5 * u / p * t) = 5 * u * t := by field_simp [hp.ne']
      linarith
    have hphi_eq : varphi u =
        2000 * u * Real.exp (5 * u) * (3 - 541 / 200 * chi - 4 * eta - 171 / (400 * u) * chi) := by
      unfold varphi
      simp only [chi, eta, hq_exp]
      have he4 : Real.exp (5 * u) * Real.exp (-u) ^ 4 = Real.exp u := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
      have he5 : Real.exp (5 * u) * Real.exp (-u) ^ 5 = 1 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        have : 5 * u + (5 : ℕ) * (-u) = 0 := by push_cast; ring
        rw [this, Real.exp_zero]
      have hexp_expand : 2000 * u * Real.exp (5 * u) *
          (3 - 541 / 200 * (1 - 5 * Real.exp (-u) ^ 4 + 4 * Real.exp (-u) ^ 5) -
            4 * (Real.exp (-u) ^ 4 * (1 - Real.exp (-u))) -
            171 / (400 * u) * (1 - 5 * Real.exp (-u) ^ 4 + 4 * Real.exp (-u) ^ 5)) =
          (590 * u - 855) * Real.exp (5 * u) +
            (19050 * u + 4275) * (Real.exp (5 * u) * Real.exp (-u) ^ 4) -
            (13640 * u + 3420) * (Real.exp (5 * u) * Real.exp (-u) ^ 5) := by
        field_simp [hu_pos.ne']; ring
      rw [hexp_expand, he4, he5]
      ring
    have hbracket_nn : 0 ≤ 3 - 541 / 200 * chi - 4 * eta - 171 / (400 * u) * chi := by
      have hphi := varphi_nonneg hu_pos.le
      rw [hphi_eq] at hphi
      have hfac : 0 < 2000 * u * Real.exp (5 * u) := by positivity
      exact nonneg_of_mul_nonneg_right hphi hfac
    have hterm12 : 0 ≤ p ^ 2 * (1 - t) * (3 - 541 / 200 * chi - 4 * eta) -
        171 / 80 * p * t * chi := by
      have h1 : 171 / (400 * u) * chi ≤ 3 - 541 / 200 * chi - 4 * eta := by linarith
      have h2 : p ^ 2 * (1 - t) * (171 / (400 * u) * chi) ≤
          p ^ 2 * (1 - t) * (3 - 541 / 200 * chi - 4 * eta) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : 171 / 80 * p * t * chi ≤ p ^ 2 * (1 - t) * (171 / (400 * u) * chi) := by
        have hscale : 171 / 80 * p * t * chi = p * (5 * u * t) * (171 / (400 * u) * chi) := by
          field_simp [hu_pos.ne']; ring
        rw [hscale]
        have hfac : 0 ≤ 171 / (400 * u) * chi := by positivity
        have hlt' : p * (5 * u * t) ≤ p * (p * (1 - t)) :=
          mul_le_mul_of_nonneg_left h1t_lb hp.le
        have : p * (p * (1 - t)) = p ^ 2 * (1 - t) := by ring
        rw [← this]
        exact mul_le_mul_of_nonneg_right hlt' hfac
      linarith
    have hterm3 : 0 ≤ (1 - t) * ((171 / 80 * p - 1) * chi + (9 / 20 * p ^ 2 - 5) * eta) := by
      have hc1 : 0 ≤ 171 / 80 * p - 1 := by linarith
      have hc2 : 0 ≤ 9 / 20 * p ^ 2 - 5 := by nlinarith
      have hsum : 0 ≤ (171 / 80 * p - 1) * chi + (9 / 20 * p ^ 2 - 5) * eta :=
        add_nonneg (mul_nonneg hc1 hchi_nn) (mul_nonneg hc2 heta_nn)
      exact mul_nonneg (by linarith) hsum
    have hterm4 : 0 < 3 * t * (1 - q ^ 5) := by
      have hq5_lt : q ^ 5 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
      nlinarith
    linarith

lemma jM_nonneg_on_Ioc {n : ℕ} (hn : 4 ≤ n) {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    0 ≤ jM_fn n v := by
  rcases eq_or_lt_of_le hv1 with rfl | hlt
  · -- At `v = 1`, `jM_fn n 1 = 0`!
    unfold jM_fn
    have hG2_1 : G2_fn n 1 = 0 := by
      have h := G2_scaled_eq (by omega : 1 ≤ n) zero_lt_one
      dsimp only at h
      simp only [Real.one_rpow, one_pow, mul_one, div_one, sub_self, mul_zero, zero_mul, add_zero] at h
      have hp : 0 < pVal n := pVal_pos (by omega)
      have hne : 8 * (pVal n) ^ 3 ≠ 0 := by positivity
      have hdiv0 : G2_fn n 1 / (2 * pVal n) = 0 := (mul_eq_zero.mp h).resolve_left hne
      exact (div_eq_zero_iff.mp hdiv0).resolve_right (by positivity)
    rcases LP_one_vanish (aVal n) with ⟨_, hL1, _, hP, _, _⟩
    rw [hG2_1, hL1, hP]; ring_nf; exact le_rfl
  · exact (jM_pos_on_Ioo hn hv0 hlt).le

/-! ### Applying Lemma 4.1(ii) successively: `T -> M -> Z` on `[ε, 1]^2` -/

lemma jT_nonneg {n : ℕ} (_hn : 4 ≤ n) {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    0 ≤ jT_fn n v := by
  by_cases hle : n ≤ 12
  · have hc0 : cVal n = 0 := by unfold cVal; simp [hle]
    unfold jT_fn; simp [hc0]
  · have hn13 : 13 ≤ n := by omega
    have ha0 : 0 < aVal n := aVal_pos (by omega)
    have ha8 : aVal n < 1 / 8 := aVal_lt_one_eighth hn13
    have ha1 : aVal n < 1 := by linarith
    have hc_pos : 0 < cVal n := by
      unfold cVal; simp only [hle, ↓reduceIte]; have := pVal_pos (by omega : 1 ≤ n); positivity
    rcases P_signs_and_L3_cmp ha0 ha1 hv0 hv1 with ⟨hP2, _, _, hcmp⟩
    unfold jT_fn deltaVal
    have hmargin : 24 * (1 / 16 : ℝ) ≤ 2 * (1 - 1 / 16) * (1 - aVal n) := by linarith
    have h1 : 2 * cVal n * (1 - 1 / 16) * ((1 - aVal n) * P2_fn (aVal n) v) ≤
        2 * cVal n * (1 - 1 / 16) * (-L3_fn (aVal n) v) :=
      mul_le_mul_of_nonneg_left hcmp (by positivity)
    have h2 : 24 * cVal n * (1 / 16) * P2_fn (aVal n) v ≤
        2 * cVal n * (1 - 1 / 16) * ((1 - aVal n) * P2_fn (aVal n) v) := by
      have : 2 * cVal n * (1 - 1 / 16) * ((1 - aVal n) * P2_fn (aVal n) v) =
          cVal n * (2 * (1 - 1 / 16) * (1 - aVal n)) * P2_fn (aVal n) v := by ring
      rw [this]
      have : 24 * cVal n * (1 / 16) * P2_fn (aVal n) v =
          cVal n * (24 * (1 / 16)) * P2_fn (aVal n) v := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmargin hc_pos.le) hP2
    linarith

/-- Helper: continuity of `v ↦ v ^ r` on `[ε, 1]` for `0 < ε`. -/
lemma continuousOn_rpow_Icc {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ContinuousOn (fun v : ℝ => v ^ r) (Icc ε 1) :=
  fun _ hv => (Real.continuousAt_rpow_const _ r (Or.inl (hε.trans_le hv.1).ne')).continuousWithinAt

/-- Step 1: `T_ker n` is PSD on `[ε, 1]` for every `0 < ε <= 1`. -/
theorem T_ker_isPSDKernel {n : ℕ} (hn : 4 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsPSDKernel (Icc ε 1) (T_ker n) := by
  have ha0 : 0 < aVal n := aVal_pos (by omega)
  have ha1 : aVal n < 1 := aVal_lt_one hn
  have hc_nn : 0 ≤ cVal n := by
    unfold cVal; split_ifs
    · exact le_rfl
    · have := pVal_pos (by omega : 1 ≤ n); positivity
  let d1T : ℝ → ℝ → ℝ := fun _u v => -6 * cVal n * deltaVal * P2_fn (aVal n) v
  let d2T : ℝ → ℝ → ℝ := fun u v =>
    2 * cVal n * (1 - deltaVal) * L3_fn (aVal n) v + 18 * cVal n * deltaVal * P2_fn (aVal n) v +
      6 * cVal n * deltaVal * (v - u) * P3_fn (aVal n) v
  have hTT_psd : IsPSDKernel (Icc ε 1) (TT_ker n) := by
    refine isPSDKernel_max_of_antitone (r := fun v => -6 * cVal n * deltaVal * P3_fn (aVal n) v) ?_ ?_
    · intro v hv
      have hP3 := (P_signs_and_L3_cmp ha0 ha1 (hε0.trans_le hv.1) hv.2).2.1
      unfold deltaVal; nlinarith
    · intro u hu v hv huv
      have hderiv : ∀ x ∈ Icc u v, HasDerivAt
          (fun w => -6 * cVal n * deltaVal * P3_fn (aVal n) w)
          (-6 * cVal n * deltaVal * P4_fn (aVal n) x) x := fun x hx =>
        (hasDerivAt_P3_fn (aVal n) (hε0.trans_le (hu.1.trans hx.1))).const_mul _
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc u v)
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hderiv x (interior_subset hx)).deriv]
          have hP4 := (P_signs_and_L3_cmp ha0 ha1
            (hε0.trans_le (hu.1.trans (interior_subset hx).1))
            ((interior_subset hx).2.trans hv.2)).2.2.1
          unfold deltaVal; nlinarith)
      exact hanti (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  have hP3_cont : ContinuousOn (P3_fn (aVal n)) (Icc ε 1) := by
    intro v hv
    exact (hasDerivAt_P3_fn (aVal n) (hε0.trans_le hv.1)).continuousAt.continuousWithinAt
  have hP2_cont : ContinuousOn (P2_fn (aVal n)) (Icc ε 1) := by
    intro v hv
    exact (hasDerivAt_P2_fn (aVal n) (hε0.trans_le hv.1)).continuousAt.continuousWithinAt
  have hL3_cont : ContinuousOn (L3_fn (aVal n)) (Icc ε 1) := by
    unfold L3_fn
    have hH0 : ContinuousOn (H_fn (aVal n)) (Icc ε 1) := fun v hv =>
      (hasDerivAt_H_fn (aVal n) (hε0.trans_le hv.1)).continuousAt.continuousWithinAt
    have hH1 : ContinuousOn (H1_fn (aVal n)) (Icc ε 1) := fun v hv =>
      (hasDerivAt_H1_fn (aVal n) (hε0.trans_le hv.1)).continuousAt.continuousWithinAt
    have hH2 : ContinuousOn (H2_fn (aVal n)) (Icc ε 1) := fun v hv =>
      (hasDerivAt_H2_fn (aVal n) (hε0.trans_le hv.1)).continuousAt.continuousWithinAt
    have hH3 : ContinuousOn (H3_fn (aVal n)) (Icc ε 1) := fun v hv =>
      (hasDerivAt_H3_fn (aVal n) (hε0.trans_le hv.1)).continuousAt.continuousWithinAt
    exact ((((continuousOn_const.mul (continuousOn_rpow_Icc hε0 _)).mul hH0).add
      ((continuousOn_const.mul (continuousOn_rpow_Icc hε0 _)).mul hH1)).add
      ((continuousOn_const.mul (continuousOn_rpow_Icc hε0 _)).mul hH2)).add
      ((continuousOn_rpow_Icc hε0 _).mul hH3)
  have hTT_cont : ContinuousOn (fun p : ℝ × ℝ => TT_ker n p.1 p.2) (Icc ε 1 ×ˢ Icc ε 1) := by
    unfold TT_ker
    have hmax : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
    exact continuousOn_const.mul (hP3_cont.comp hmax.continuousOn fun p hp =>
      ⟨le_max_of_le_left hp.1.1, max_le hp.1.2 hp.2.2⟩)
  refine isPSDKernel_of_right_int_rule hε1 (Q_up := T_up n) (d1Q := d1T) (d2Q := d2T) (T := TT_ker n)
    (hQ_right := fun _ _ => by
      rcases LP_one_vanish (aVal n) with ⟨_, _, hL2, _, hP1, hP2⟩
      unfold T_up; rw [hL2, hP1, hP2]; ring)
    (hd1_right := fun _ _ => by
      rcases LP_one_vanish (aVal n) with ⟨_, _, _, _, _, hP2⟩
      simp only [d1T, hP2, mul_zero])
    (hderiv_Q := fun s hs v hv => by
      have hv0 : 0 < v := hε0.trans_le (hs.1.trans hv.1)
      unfold T_up
      have h1 := (hasDerivAt_L2_fn (aVal n) hv0).const_mul (2 * cVal n * (1 - deltaVal))
      have h2 := (hasDerivAt_P1_fn (aVal n) hv0).const_mul (12 * cVal n * deltaVal)
      have h3 := (((hasDerivAt_id v).sub_const s).const_mul (6 * cVal n * deltaVal)).mul
        (hasDerivAt_P2_fn (aVal n) hv0)
      have hd := (h1.add h2).add h3
      convert hd using 1
      · funext y; simp only [Pi.add_apply, Pi.mul_apply, id_eq]
      · simp only [d2T, id_eq]; ring)
    (hderiv_d1 := fun u hu v hv => by
      have hv0 : 0 < v := hε0.trans_le (hu.1.trans hv.1)
      have hd := (hasDerivAt_P2_fn (aVal n) hv0).const_mul (-6 * cVal n * deltaVal)
      convert hd using 1
      unfold TT_ker; rw [max_eq_right hv.1])
    (hderiv_d2 := fun u _ v hv => by
      have hlin : (fun x => d2T x u) =
          fun x => (2 * cVal n * (1 - deltaVal) * L3_fn (aVal n) u +
            18 * cVal n * deltaVal * P2_fn (aVal n) u +
            6 * cVal n * deltaVal * u * P3_fn (aVal n) u) -
            (6 * cVal n * deltaVal * P3_fn (aVal n) u) * x :=
        funext fun x => by simp only [d2T]; ring
      rw [hlin]
      have hd := (hasDerivAt_const v (2 * cVal n * (1 - deltaVal) * L3_fn (aVal n) u +
          18 * cVal n * deltaVal * P2_fn (aVal n) u +
          6 * cVal n * deltaVal * u * P3_fn (aVal n) u)).sub
        ((hasDerivAt_id v).const_mul (6 * cVal n * deltaVal * P3_fn (aVal n) u))
      convert hd using 1
      · funext x; simp only [Pi.sub_apply, id_eq]
      · unfold TT_ker; rw [max_eq_right hv.2]; ring)
    (hT_symm := fun u v => by unfold TT_ker; rw [max_comm])
    (hT_cont := hTT_cont)
    (hj_cont := by
      have hj : (fun u => d1T u u - d2T u u) = jT_fn n := funext fun u => by
        simp only [d1T, d2T, jT_fn]; ring
      rw [hj]; unfold jT_fn
      exact (continuousOn_const.mul hL3_cont).sub (continuousOn_const.mul hP2_cont))
    (hT_psd := hTT_psd)
    (hj_nn := fun u hu => by
      have heq : d1T u u - d2T u u = jT_fn n u := by simp only [d1T, d2T, jT_fn]; ring
      rw [heq]; exact jT_nonneg hn (hε0.trans_le hu.1) hu.2)

/-- Continuity of `T_ker n` on `[ε, 1]^2`. -/
lemma T_ker_continuousOn {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) :
    ContinuousOn (fun p : ℝ × ℝ => T_ker n p.1 p.2) (Icc ε 1 ×ˢ Icc ε 1) := by
  have hL2 : ContinuousOn (L2_fn (aVal n)) (Icc ε 1) := fun v hv =>
    (hasDerivAt_L2_fn (aVal n) (hε0.trans_le hv.1)).continuousAt.continuousWithinAt
  have hP1 : ContinuousOn (P1_fn (aVal n)) (Icc ε 1) := fun v hv =>
    (hasDerivAt_P1_fn (aVal n) (hε0.trans_le hv.1)).continuousAt.continuousWithinAt
  have hP2 : ContinuousOn (P2_fn (aVal n)) (Icc ε 1) := fun v hv =>
    (hasDerivAt_P2_fn (aVal n) (hε0.trans_le hv.1)).continuousAt.continuousWithinAt
  have hrew : ∀ p ∈ Icc ε 1 ×ˢ Icc ε 1,
      T_ker n p.1 p.2 = T_up n (min p.1 p.2) (max p.1 p.2) := by
    intro p _
    unfold T_ker
    rcases le_total p.1 p.2 with h | h
    · simp [h]
    · by_cases heq : p.1 = p.2
      · simp [heq]
      · have hlt : p.2 < p.1 := lt_of_le_of_ne h (Ne.symm heq)
        simp [not_le.mpr hlt, min_eq_right h, max_eq_left h]
  have hmax_cont : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  have hmin_cont : Continuous (fun p : ℝ × ℝ => min p.1 p.2) := continuous_fst.min continuous_snd
  have hmax_mem : ∀ p ∈ Icc ε 1 ×ˢ Icc ε 1, max p.1 p.2 ∈ Icc ε 1 := fun p hp =>
    ⟨le_max_of_le_left hp.1.1, max_le hp.1.2 hp.2.2⟩
  have hup : ContinuousOn (fun p : ℝ × ℝ => T_up n (min p.1 p.2) (max p.1 p.2))
      (Icc ε 1 ×ˢ Icc ε 1) := by
    unfold T_up
    exact ((continuousOn_const.mul (hL2.comp hmax_cont.continuousOn hmax_mem)).add
      (continuousOn_const.mul (hP1.comp hmax_cont.continuousOn hmax_mem))).add
      ((continuousOn_const.mul (hmax_cont.sub hmin_cont).continuousOn).mul
        (hP2.comp hmax_cont.continuousOn hmax_mem))
  exact hup.congr hrew

/-- Continuity of `jM_fn n` on `[ε, 1]`. -/
lemma jM_continuousOn {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) :
    ContinuousOn (jM_fn n) (Icc ε 1) := by
  have hG2 : ContinuousOn (G2_fn n) (Icc ε 1) := by
    unfold G2_fn
    exact (((continuousOn_const.mul (continuousOn_rpow_Icc hε0 _)).add
      (continuousOn_const.mul (continuousOn_rpow_Icc hε0 _))).add
      (continuousOn_const.mul (continuousOn_rpow_Icc hε0 _))).sub
      (continuousOn_const.mul (continuousOn_rpow_Icc hε0 _))
  have hL1 : ContinuousOn (L1_fn (aVal n)) (Icc ε 1) := fun v hv =>
    (hasDerivAt_L1_fn (aVal n) (hε0.trans_le hv.1)).continuousAt.continuousWithinAt
  have hP : ContinuousOn (P_fn (aVal n)) (Icc ε 1) := fun v hv =>
    (hasDerivAt_P_fn (aVal n) (hε0.trans_le hv.1)).continuousAt.continuousWithinAt
  unfold jM_fn
  exact ((hG2.div_const _).add (continuousOn_const.mul hL1)).add (continuousOn_const.mul hP)

/-- Step 2: Right integration representation of `M_ker n` on `[ε, 1]^2`. -/
theorem M_ker_right_identity {n : ℕ} (hn : 4 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {s t : ℝ} (hs : s ∈ Icc ε 1) (ht : t ∈ Icc ε 1) :
    M_ker n s t = (∫ u in s..1, ∫ v in t..1, T_ker n u v) + ∫ u in max s t..1, jM_fn n u := by
  let d1M : ℝ → ℝ → ℝ := fun u v =>
    2 * cVal n * (1 - deltaVal) * L1_fn (aVal n) v +
      3 * cVal n * deltaVal * (2 * P_fn (aVal n) v + 2 * (v - u) * P1_fn (aVal n) v)
  let d2M : ℝ → ℝ → ℝ := fun u v =>
    -(G2_fn n v) / (2 * pVal n) -
      2 * cVal n * (1 - deltaVal) * (2 * L1_fn (aVal n) v + (v - u) * L2_fn (aVal n) v) -
      3 * cVal n * deltaVal *
        (2 * P_fn (aVal n) v + 4 * (v - u) * P1_fn (aVal n) v + (v - u) ^ 2 * P2_fn (aVal n) v)
  have hT_symm : ∀ u v, T_ker n u v = T_ker n v u := fun u v => by
    unfold T_ker
    rcases lt_trichotomy u v with h | rfl | h
    · simp [h.le, not_le.mpr h]
    · simp
    · simp [h.le, not_le.mpr h]
  have hj_eq : (fun u => d1M u u - d2M u u) = jM_fn n := funext fun u => by
    simp only [d1M, d2M, jM_fn]; ring
  have h := kernel_right_identity hε1 (Q_up := M_up n) (d1Q := d1M) (d2Q := d2M) (T := T_ker n)
    (hQ_right := fun _ _ => by
      rcases LP_one_vanish (aVal n) with ⟨hL, hL1, _, hP, hP1, _⟩
      unfold M_up; rw [G1_fn_one (by omega), hL, hL1, hP, hP1]; ring)
    (hd1_right := fun _ _ => by
      rcases LP_one_vanish (aVal n) with ⟨_, hL1, _, hP, hP1, _⟩
      simp only [d1M, hL1, hP, hP1]; ring)
    (hderiv_Q := fun s hs v hv => by
      have hv0 : 0 < v := hε0.trans_le (hs.1.trans hv.1)
      unfold M_up
      have h1 := ((hasDerivAt_G1_fn n hv0).neg).div_const (2 * pVal n)
      have h2 := ((hasDerivAt_L_fn (aVal n) hv0).add
        (((hasDerivAt_id v).sub_const s).mul (hasDerivAt_L1_fn (aVal n) hv0))).const_mul
        (2 * cVal n * (1 - deltaVal))
      have h3 := ((((hasDerivAt_id v).sub_const s).const_mul 2 |>.mul (hasDerivAt_P_fn (aVal n) hv0)).add
        ((((hasDerivAt_id v).sub_const s).pow 2).mul (hasDerivAt_P1_fn (aVal n) hv0))).const_mul
        (3 * cVal n * deltaVal)
      have hd := (h1.sub h2).sub h3
      convert hd using 1
      · funext y; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, id_eq]
      · simp only [d2M, Pi.pow_apply, id_eq]; ring)
    (hderiv_d1 := fun u hu v hv => by
      have hv0 : 0 < v := hε0.trans_le (hu.1.trans hv.1)
      have h1 := (hasDerivAt_L1_fn (aVal n) hv0).const_mul (2 * cVal n * (1 - deltaVal))
      have h2 := (((hasDerivAt_P_fn (aVal n) hv0).const_mul 2).add
        ((((hasDerivAt_id v).sub_const u).const_mul 2).mul (hasDerivAt_P1_fn (aVal n) hv0))).const_mul
        (3 * cVal n * deltaVal)
      have hd := h1.add h2
      convert hd using 1
      · funext y; simp only [d1M, Pi.add_apply, Pi.mul_apply, id_eq]
      · unfold T_ker T_up; simp only [hv.1, ↓reduceIte, id_eq]; ring)
    (hderiv_d2 := fun u _ v hv => by
      have h1 := (hasDerivAt_const v (-(G2_fn n u) / (2 * pVal n)))
      have h2 := ((hasDerivAt_const v (2 * L1_fn (aVal n) u)).add
        (((hasDerivAt_id v).const_sub u).mul_const (L2_fn (aVal n) u))).const_mul
        (2 * cVal n * (1 - deltaVal))
      have h3 := (((hasDerivAt_const v (2 * P_fn (aVal n) u)).add
        ((((hasDerivAt_id v).const_sub u).const_mul 4).mul_const (P1_fn (aVal n) u))).add
        ((((hasDerivAt_id v).const_sub u).pow 2).mul_const (P2_fn (aVal n) u))).const_mul
        (3 * cVal n * deltaVal)
      have hd := (h1.sub h2).sub h3
      convert hd using 1
      · funext x; simp only [d2M, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
      · unfold T_ker T_up; simp only [hv.2, ↓reduceIte, id_eq]; ring)
    (hT_symm := hT_symm)
    (hT_cont := T_ker_continuousOn hε0)
    (hj_cont := by rw [hj_eq]; exact jM_continuousOn hε0)
    hs ht
  rw [hj_eq] at h
  exact h

/-- Step 2 (PSDness): `M_ker n` is PSD on `[ε, 1]` for every `0 < ε <= 1`. -/
theorem M_ker_isPSDKernel {n : ℕ} (hn : 4 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsPSDKernel (Icc ε 1) (M_ker n) := by
  have hsum := isPSDKernel_add
    (isPSDKernel_double_integral_right hε1 (T_ker_continuousOn hε0) (T_ker_isPSDKernel hn hε0 hε1))
    (isPSDKernel_max_integral (jM_continuousOn hε0) fun u hu =>
      jM_nonneg_on_Ioc hn (hε0.trans_le hu.1) hu.2)
  have hsum' := isPSDKernel_iff_quadratic.mp hsum
  rw [isPSDKernel_iff_quadratic]
  refine ⟨fun s hs t ht => ?_, fun r x c hx => ?_⟩
  · rw [M_ker_right_identity hn hε0 hε1 hs ht, M_ker_right_identity hn hε0 hε1 ht hs]
    exact hsum'.1 s hs t ht
  · have heq : ∀ i j : Fin r, M_ker n (x i) (x j) =
        (∫ u in x i..1, ∫ v in x j..1, T_ker n u v) + ∫ u in max (x i) (x j)..1, jM_fn n u :=
      fun i j => M_ker_right_identity hn hε0 hε1 (hx i) (hx j)
    simp_rw [heq]
    exact hsum'.2 r x c hx

/-- Continuity of `M_ker n` on `[ε, 1]^2`. -/
lemma M_ker_continuousOn {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) :
    ContinuousOn (fun p : ℝ × ℝ => M_ker n p.1 p.2) (Icc ε 1 ×ˢ Icc ε 1) := by
  have hG1 : ContinuousOn (G1_fn n) (Icc ε 1) := fun v hv =>
    (hasDerivAt_G1_fn n (hε0.trans_le hv.1)).continuousAt.continuousWithinAt
  have hL : ContinuousOn (L_fn (aVal n)) (Icc ε 1) := fun v hv =>
    (hasDerivAt_L_fn (aVal n) (hε0.trans_le hv.1)).continuousAt.continuousWithinAt
  have hL1 : ContinuousOn (L1_fn (aVal n)) (Icc ε 1) := fun v hv =>
    (hasDerivAt_L1_fn (aVal n) (hε0.trans_le hv.1)).continuousAt.continuousWithinAt
  have hP : ContinuousOn (P_fn (aVal n)) (Icc ε 1) := fun v hv =>
    (hasDerivAt_P_fn (aVal n) (hε0.trans_le hv.1)).continuousAt.continuousWithinAt
  have hP1 : ContinuousOn (P1_fn (aVal n)) (Icc ε 1) := fun v hv =>
    (hasDerivAt_P1_fn (aVal n) (hε0.trans_le hv.1)).continuousAt.continuousWithinAt
  have hrew : ∀ p ∈ Icc ε 1 ×ˢ Icc ε 1,
      M_ker n p.1 p.2 = M_up n (min p.1 p.2) (max p.1 p.2) := by
    intro p _
    unfold M_ker
    rcases le_total p.1 p.2 with h | h
    · simp [h]
    · by_cases heq : p.1 = p.2
      · simp [heq]
      · have hlt : p.2 < p.1 := lt_of_le_of_ne h (Ne.symm heq)
        simp [not_le.mpr hlt, min_eq_right h, max_eq_left h]
  have hmax_cont : Continuous (fun p : ℝ × ℝ => max p.1 p.2) := continuous_fst.max continuous_snd
  have hmin_cont : Continuous (fun p : ℝ × ℝ => min p.1 p.2) := continuous_fst.min continuous_snd
  have hmax_mem : ∀ p ∈ Icc ε 1 ×ˢ Icc ε 1, max p.1 p.2 ∈ Icc ε 1 := fun p hp =>
    ⟨le_max_of_le_left hp.1.1, max_le hp.1.2 hp.2.2⟩
  have hup : ContinuousOn (fun p : ℝ × ℝ => M_up n (min p.1 p.2) (max p.1 p.2))
      (Icc ε 1 ×ˢ Icc ε 1) := by
    unfold M_up
    have hdiff : ContinuousOn (fun p : ℝ × ℝ => max p.1 p.2 - min p.1 p.2) (Icc ε 1 ×ˢ Icc ε 1) :=
      (hmax_cont.sub hmin_cont).continuousOn
    exact (((hG1.comp hmax_cont.continuousOn hmax_mem).neg.div_const _).sub
      (continuousOn_const.mul ((hL.comp hmax_cont.continuousOn hmax_mem).add
        (hdiff.mul (hL1.comp hmax_cont.continuousOn hmax_mem))))).sub
      (continuousOn_const.mul (((continuousOn_const.mul hdiff).mul
        (hP.comp hmax_cont.continuousOn hmax_mem)).add
        ((hdiff.pow 2).mul (hP1.comp hmax_cont.continuousOn hmax_mem))))
  exact hup.congr hrew

/-- Rewrite `Z_up n u v` in terms of `F, G, L, P` for `v > 0`. -/
lemma Z_up_eq_GLP {n : ℕ} (hn : 1 ≤ n) {u v : ℝ} (hv : 0 < v) :
    Z_up n u v =
      F_m3 n (v ^ aVal n) + (NVal n / (2 * pVal n)) * (v - u) * G_fn n v +
      NVal n * cVal n * ((1 - deltaVal) * (v - u) ^ 2 * L_fn (aVal n) v +
        deltaVal * (v - u) ^ 3 * P_fn (aVal n) v) := by
  unfold Z_up L_fn P_fn
  dsimp only
  have ha : 1 / (2 * pVal n) = aVal n := rfl
  rw [ha, ← G_fn_eq_g hn hv, ← H_fn_eq_h hn hv]
  have h1 : v ^ (aVal n - 1) = v ^ aVal n / v := by rw [Real.rpow_sub hv, Real.rpow_one]
  have h2 : v ^ (aVal n - 2) = v ^ aVal n / v ^ 2 := by rw [Real.rpow_sub hv, Real.rpow_two]
  rw [h1, h2]
  field_simp [hv.ne']
  ring

/-- Step 3: Right integration representation of `Z_ker n` on `[ε, 1]^2` (with zero diagonal jump!). -/
theorem Z_ker_right_identity {n : ℕ} (hn : 4 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {s t : ℝ} (hs : s ∈ Icc ε 1) (ht : t ∈ Icc ε 1) :
    Z_ker n s t = NVal n * ∫ u in s..1, ∫ v in t..1, M_ker n u v := by
  let Z_alt : ℝ → ℝ → ℝ := fun u v =>
    F_m3 n (v ^ aVal n) + (NVal n / (2 * pVal n)) * (v - u) * G_fn n v +
      NVal n * cVal n * ((1 - deltaVal) * (v - u) ^ 2 * L_fn (aVal n) v +
        deltaVal * (v - u) ^ 3 * P_fn (aVal n) v)
  let d1Z : ℝ → ℝ → ℝ := fun u v =>
    -(NVal n / (2 * pVal n)) * G_fn n v -
      NVal n * cVal n * (2 * (1 - deltaVal) * (v - u) * L_fn (aVal n) v +
        3 * deltaVal * (v - u) ^ 2 * P_fn (aVal n) v)
  let d2Z : ℝ → ℝ → ℝ := fun u v =>
    -(NVal n / pVal n) * G_fn n v +
      (NVal n / (2 * pVal n)) * (G_fn n v + (v - u) * G1_fn n v) +
      NVal n * cVal n *
        ((1 - deltaVal) * (2 * (v - u) * L_fn (aVal n) v + (v - u) ^ 2 * L1_fn (aVal n) v) +
          deltaVal * (3 * (v - u) ^ 2 * P_fn (aVal n) v + (v - u) ^ 3 * P1_fn (aVal n) v))
  have hM_symm : ∀ u v, NVal n * M_ker n u v = NVal n * M_ker n v u := fun u v => by
    congr 1; unfold M_ker
    rcases lt_trichotomy u v with h | rfl | h
    · simp [h.le, not_le.mpr h]
    · simp
    · simp [h.le, not_le.mpr h]
  have hj0 : (fun u => d1Z u u - d2Z u u) = fun _ => 0 := funext fun u => by
    simp only [d1Z, d2Z]; ring
  have hF1 : F_m3 n (1 ^ aVal n) = 0 := by
    unfold F_m3; simp; ring
  have h := kernel_right_identity hε1
    (Q_up := Z_alt) (d1Q := d1Z) (d2Q := d2Z) (T := fun u v => NVal n * M_ker n u v)
    (hQ_right := fun _ _ => by
      rcases LP_one_vanish (aVal n) with ⟨hL, _, _, hP, _, _⟩
      simp only [Z_alt, hF1, G_fn_one, hL, hP]; ring)
    (hd1_right := fun _ _ => by
      rcases LP_one_vanish (aVal n) with ⟨hL, _, _, hP, _, _⟩
      simp only [d1Z, G_fn_one, hL, hP]; ring)
    (hderiv_Q := fun s hs v hv => by
      have hv0 : 0 < v := hε0.trans_le (hs.1.trans hv.1)
      have h1 := hasDerivAt_F_comp (by omega : 1 ≤ n) hv0
      have h2 := (((hasDerivAt_id v).sub_const s).mul (hasDerivAt_G_fn n hv0)).const_mul
        (NVal n / (2 * pVal n))
      have h3a := ((((hasDerivAt_id v).sub_const s).pow 2).mul (hasDerivAt_L_fn (aVal n) hv0)).const_mul
        (1 - deltaVal)
      have h3b := ((((hasDerivAt_id v).sub_const s).pow 3).mul (hasDerivAt_P_fn (aVal n) hv0)).const_mul
        deltaVal
      have h3 := (h3a.add h3b).const_mul (NVal n * cVal n)
      have hd := (h1.add h2).add h3
      convert hd using 1
      · funext y; simp only [Z_alt, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, id_eq]; ring
      · simp only [d2Z, Pi.pow_apply, id_eq]; ring)
    (hderiv_d1 := fun u hu v hv => by
      have hv0 : 0 < v := hε0.trans_le (hu.1.trans hv.1)
      have h1 := (hasDerivAt_G_fn n hv0).const_mul (-(NVal n / (2 * pVal n)))
      have h2a := ((((hasDerivAt_id v).sub_const u).mul (hasDerivAt_L_fn (aVal n) hv0)).const_mul
        (2 * (1 - deltaVal)))
      have h2b := (((((hasDerivAt_id v).sub_const u).pow 2).mul (hasDerivAt_P_fn (aVal n) hv0)).const_mul
        (3 * deltaVal))
      have h2 := (h2a.add h2b).const_mul (NVal n * cVal n)
      have hd := h1.sub h2
      convert hd using 1
      · funext y; simp only [d1Z, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]; ring
      · unfold M_ker M_up; simp only [hv.1, ↓reduceIte, Pi.pow_apply, id_eq]; ring)
    (hderiv_d2 := fun u _ v hv => by
      have h1 := hasDerivAt_const v (-(NVal n / pVal n) * G_fn n u)
      have h2 := ((hasDerivAt_const v (G_fn n u)).add
        (((hasDerivAt_id v).const_sub u).mul_const (G1_fn n u))).const_mul (NVal n / (2 * pVal n))
      have h3a := (((((hasDerivAt_id v).const_sub u).const_mul 2).mul_const (L_fn (aVal n) u)).add
        ((((hasDerivAt_id v).const_sub u).pow 2).mul_const (L1_fn (aVal n) u))).const_mul (1 - deltaVal)
      have h3b := ((((((hasDerivAt_id v).const_sub u).pow 2).const_mul 3).mul_const (P_fn (aVal n) u)).add
        ((((hasDerivAt_id v).const_sub u).pow 3).mul_const (P1_fn (aVal n) u))).const_mul deltaVal
      have h3 := (h3a.add h3b).const_mul (NVal n * cVal n)
      have hd := (h1.add h2).add h3
      convert hd using 1
      · funext x; simp only [d2Z, Pi.add_apply, Pi.pow_apply, id_eq]
      · unfold M_ker M_up; simp only [hv.2, ↓reduceIte, id_eq]; ring)
    (hT_symm := hM_symm)
    (hT_cont := continuousOn_const.mul (M_ker_continuousOn hε0))
    (hj_cont := by rw [hj0]; exact continuousOn_const)
    hs ht
  have hLHS : Z_ker n s t = (if s ≤ t then Z_alt s t else Z_alt t s) := by
    unfold Z_ker
    by_cases hst : s ≤ t
    · simp only [hst, ↓reduceIte]; exact Z_up_eq_GLP (by omega) (hε0.trans_le ht.1)
    · simp only [hst, ↓reduceIte]; exact Z_up_eq_GLP (by omega) (hε0.trans_le hs.1)
  rw [hLHS, h, hj0, intervalIntegral.integral_zero, add_zero]
  simp_rw [intervalIntegral.integral_const_mul]

/-- **Proposition 6.1 (on `[ε, 1]`)**: For all `n >= 4` and `0 < ε <= 1`, `Z_ker n` is PSD on `[ε, 1]`. -/
theorem Z_ker_isPSDKernel_Icc {n : ℕ} (hn : 4 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsPSDKernel (Icc ε 1) (Z_ker n) := by
  have hD := isPSDKernel_smul (NVal_pos n).le
    (isPSDKernel_double_integral_right hε1 (M_ker_continuousOn hε0) (M_ker_isPSDKernel hn hε0 hε1))
  have hD' := isPSDKernel_iff_quadratic.mp hD
  rw [isPSDKernel_iff_quadratic]
  refine ⟨fun s hs t ht => Z_ker_symm n s t, fun r x c hx => ?_⟩
  have heq : ∀ i j : Fin r, Z_ker n (x i) (x j) =
      NVal n * ∫ u in x i..1, ∫ v in x j..1, M_ker n u v :=
    fun i j => Z_ker_right_identity hn hε0 hε1 (hx i) (hx j)
  simp_rw [heq]
  exact hD'.2 r x c hx

/-- **Proposition 6.1**: For every integer `n >= 4`, the symmetric kernel `Z_ker n`
is PSD on `(0, 1]`. -/
theorem Z_ker_isPSDKernel {n : ℕ} (hn : 4 ≤ n) :
    IsPSDKernel (Ioc 0 1) (Z_ker n) := by
  rw [isPSDKernel_iff_quadratic]
  refine ⟨fun u _ v _ => Z_ker_symm n u v, fun r x c hx => ?_⟩
  cases r with
  | zero => simp
  | succ r' =>
    obtain ⟨imin, _, hmin⟩ := Finset.univ.exists_min_image x Finset.univ_nonempty
    set ε := x imin
    have hε0 : 0 < ε := (hx imin).1
    have hε1 : ε ≤ 1 := (hx imin).2
    exact (isPSDKernel_iff_quadratic.mp (Z_ker_isPSDKernel_Icc hn hε0 hε1)).2
      (r' + 1) x c fun i => ⟨hmin i (Finset.mem_univ i), (hx i).2⟩

/-! ### Continuous extension `Z_ext` to `[0, 1]^2` and strict PSD lower bound (for Section 9) -/

/-- Continuous extension of `Z_ker n` to `[0, 1]^2` (`Z_ext n 0 0 = 1`). -/
def Z_ext (n : ℕ) (u v : ℝ) : ℝ :=
  if max u v = 0 then 1 else Z_ker n u v

lemma Z_ext_eq_Z_ker {n : ℕ} {u v : ℝ} (hpos : 0 < max u v) :
    Z_ext n u v = Z_ker n u v := by
  unfold Z_ext; simp [hpos.ne']

lemma Z_ext_symm (n : ℕ) (u v : ℝ) : Z_ext n u v = Z_ext n v u := by
  unfold Z_ext; rw [max_comm, Z_ker_symm]

/-- Helper: `F_m3 n t -> 1` as `t -> 0+`. -/
lemma tendsto_F_m3_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (F_m3 n) (𝓝[>] 0) (𝓝 1) := by
  unfold F_m3
  have hp : 0 < 2 * pVal n := by linarith [pVal_pos hn]
  have h1 : Tendsto (fun t : ℝ => ((n : ℝ) + 2) * t ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t ^ (n + 1)) (𝓝 0) (𝓝 (0 ^ (n + 1))) :=
      (continuous_pow (n + 1)).continuousAt
    rw [zero_pow (Nat.succ_ne_zero n)] at ht
    simpa using (ht.mono_left nhdsWithin_le_nhds).const_mul ((n : ℝ) + 2)
  have h2 : Tendsto (fun t : ℝ => ((n : ℝ) + 1) * t ^ (n + 2)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t ^ (n + 2)) (𝓝 0) (𝓝 (0 ^ (n + 2))) :=
      (continuous_pow (n + 2)).continuousAt
    rw [zero_pow (Nat.succ_ne_zero (n + 1))] at ht
    simpa using (ht.mono_left nhdsWithin_le_nhds).const_mul ((n : ℝ) + 1)
  have h3 : Tendsto (fun t : ℝ => NVal n * (1 - t) ^ 2 * t ^ (2 * pVal n)) (𝓝[>] 0) (𝓝 0) := by
    have ha : Tendsto (fun t : ℝ => NVal n * (1 - t) ^ 2) (𝓝[>] 0) (𝓝 (NVal n * (1 - 0) ^ 2)) :=
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousAt).mono_left
        nhdsWithin_le_nhds
    have hb : Tendsto (fun t : ℝ => t ^ (2 * pVal n)) (𝓝[>] 0) (𝓝 (0 ^ (2 * pVal n))) :=
      (Real.continuous_rpow_const hp.le).continuousAt.mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow hp.ne'] at hb
    simpa using ha.mul hb
  have h := ((tendsto_const_nhds (x := (1 : ℝ)).sub h1).add h2).sub h3
  simpa using h

/-- Continuity of `Z_ext n` on `[0, 1] × [0, 1]` (specifically: convergence along `(u_k, v_k) -> (u, v)`
in `[0, 1]^2` with `u_k, v_k > 0`). -/
lemma tendsto_Z_ker_to_Z_ext {n : ℕ} (hn : 4 ≤ n) {u v : ℝ} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1)
    {uSeq vSeq : ℝ → ℝ} {l : Filter ℝ}
    (hu_lim : Tendsto uSeq l (𝓝 u)) (hv_lim : Tendsto vSeq l (𝓝 v))
    (hu_pos : ∀ᶠ ε in l, 0 < uSeq ε) (hv_pos : ∀ᶠ ε in l, 0 < vSeq ε)
    (_hu_le : ∀ᶠ ε in l, uSeq ε ≤ 1) (_hv_le : ∀ᶠ ε in l, vSeq ε ≤ 1) :
    Tendsto (fun ε => Z_ker n (uSeq ε) (vSeq ε)) l (𝓝 (Z_ext n u v)) := by
  have hn1 : 1 ≤ n := by omega
  have hp : 0 < pVal n := pVal_pos hn1
  have ha : 0 < aVal n := aVal_pos hn1
  -- Rewrite `Z_ker n x y = Z_up n (min x y) (max x y)`.
  set m := min u v
  set M := max u v
  have hm_lim : Tendsto (fun ε => min (uSeq ε) (vSeq ε)) l (𝓝 m) := hu_lim.min hv_lim
  have hM_lim : Tendsto (fun ε => max (uSeq ε) (vSeq ε)) l (𝓝 M) := hu_lim.max hv_lim
  have hrew : ∀ ε, Z_ker n (uSeq ε) (vSeq ε) = Z_up n (min (uSeq ε) (vSeq ε)) (max (uSeq ε) (vSeq ε)) := by
    intro ε; unfold Z_ker
    rcases le_total (uSeq ε) (vSeq ε) with h | h
    · simp [h]
    · by_cases heq : uSeq ε = vSeq ε
      · simp [heq]
      · have hlt : vSeq ε < uSeq ε := lt_of_le_of_ne h (Ne.symm heq)
        simp [not_le.mpr hlt, min_eq_right h, max_eq_left h]
  simp_rw [hrew]
  by_cases hM0 : M = 0
  · -- Case `u = v = 0`: `Z_ext n 0 0 = 1`.
    have hZext : Z_ext n u v = 1 := by unfold Z_ext; simp [M, hM0]
    rw [hZext]
    have hm0 : m = 0 := le_antisymm (by linarith [min_le_max (a := u) (b := v)]) (le_min hu.1 hv.1)
    have hM_nhds : Tendsto (fun ε => max (uSeq ε) (vSeq ε)) l (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by simpa [hM0] using hM_lim,
        hu_pos.mono fun ε h => lt_of_lt_of_le h (le_max_left _ _)⟩
    have ht_lim : Tendsto (fun ε => (max (uSeq ε) (vSeq ε)) ^ aVal n) l (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, hu_pos.mono fun ε h => Real.rpow_pos_of_pos (lt_of_lt_of_le h (le_max_left _ _)) _⟩
      have hc : Tendsto (fun x : ℝ => x ^ aVal n) (𝓝 0) (𝓝 (0 ^ aVal n)) :=
        (Real.continuous_rpow_const ha.le).continuousAt.tendsto
      rw [Real.zero_rpow ha.ne'] at hc
      exact hc.comp (by simpa [hM0] using hM_lim)
    have hF_lim : Tendsto (fun ε => F_m3 n ((max (uSeq ε) (vSeq ε)) ^ aVal n)) l (𝓝 1) :=
      (tendsto_F_m3_zero hn1).comp ht_lim
    have hg_lim : Tendsto (fun ε => (NVal n / (2 * pVal n)) *
        (max (uSeq ε) (vSeq ε) - min (uSeq ε) (vSeq ε)) *
        g_m3 n ((max (uSeq ε) (vSeq ε)) ^ aVal n)) l (𝓝 0) := by
      have hg0 : Tendsto (fun t : ℝ => g_m3 n t) (𝓝 0) (𝓝 (pVal n)) := by
        unfold g_m3
        have h1 : Tendsto (fun t : ℝ => t ^ pVal n) (𝓝 0) (𝓝 0) := by
          have hc : Tendsto (fun x : ℝ => x ^ pVal n) (𝓝 0) (𝓝 (0 ^ pVal n)) :=
            (Real.continuous_rpow_const hp.le).continuousAt.tendsto
          rwa [Real.zero_rpow hp.ne'] at hc
        have h2 : Tendsto (fun t : ℝ => 1 - t) (𝓝 0) (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
        have h3 : Tendsto (fun t : ℝ => pVal n * (1 - t) - t * (1 - t ^ pVal n)) (𝓝 0) (𝓝 (pVal n)) := by
          have ha' : Tendsto (fun t : ℝ => pVal n * (1 - t)) (𝓝 0) (𝓝 (pVal n)) := by
            simpa using h2.const_mul (pVal n)
          have hb' : Tendsto (fun t : ℝ => t * (1 - t ^ pVal n)) (𝓝 0) (𝓝 0) := by
            simpa using tendsto_id.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
          simpa using ha'.sub hb'
        simpa using h2.mul h3
      have hd : Tendsto (fun ε => max (uSeq ε) (vSeq ε) - min (uSeq ε) (vSeq ε)) l (𝓝 0) := by
        simpa [hM0, hm0] using hM_lim.sub hm_lim
      have hgcomp := hg0.comp (ht_lim.mono_right nhdsWithin_le_nhds)
      simpa using (tendsto_const_nhds.mul hd).mul hgcomp
    have hcorr_lim : Tendsto (fun ε => NVal n * cVal n *
        (max (uSeq ε) (vSeq ε) - min (uSeq ε) (vSeq ε)) ^ 2 *
        ((max (uSeq ε) (vSeq ε)) ^ aVal n / max (uSeq ε) (vSeq ε)) *
        h_m3 n ((max (uSeq ε) (vSeq ε)) ^ aVal n) *
        (1 - deltaVal * (min (uSeq ε) (vSeq ε) / max (uSeq ε) (vSeq ε)))) l (𝓝 0) := by
      -- Squeeze! Since `0 <= max - min <= max`, the `|...|` is bounded by `C * max * max^a -> 0`.
      have hh_lim : Tendsto (fun ε => h_m3 n ((max (uSeq ε) (vSeq ε)) ^ aVal n)) l (𝓝 1) := by
        unfold h_m3
        have h45 : 0 < 4 * pVal n / 5 := by positivity
        have h1 : Tendsto (fun t : ℝ => t ^ (4 * pVal n / 5)) (𝓝 0) (𝓝 0) := by
          have hc : Tendsto (fun x : ℝ => x ^ (4 * pVal n / 5)) (𝓝 0) (𝓝 (0 ^ (4 * pVal n / 5))) :=
            (Real.continuous_rpow_const h45.le).continuousAt.tendsto
          rwa [Real.zero_rpow h45.ne'] at hc
        have h2 : Tendsto (fun t : ℝ => t ^ pVal n) (𝓝 0) (𝓝 0) := by
          have hc : Tendsto (fun x : ℝ => x ^ pVal n) (𝓝 0) (𝓝 (0 ^ pVal n)) :=
            (Real.continuous_rpow_const hp.le).continuousAt.tendsto
          rwa [Real.zero_rpow hp.ne'] at hc
        have h3 : Tendsto (fun t : ℝ => 1 - t) (𝓝 0) (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
        have h4 : Tendsto (fun t : ℝ => 1 - 5 * t ^ (4 * pVal n / 5) + 4 * t ^ pVal n) (𝓝 0) (𝓝 1) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (h1.const_mul 5)).add (h2.const_mul 4)
        have h34 : Tendsto (fun t : ℝ => (1 - t) * (1 - 5 * t ^ (4 * pVal n / 5) + 4 * t ^ pVal n)) (𝓝 0) (𝓝 1) := by
          simpa using h3.mul h4
        exact h34.comp (ht_lim.mono_right nhdsWithin_le_nhds)
      have hsq : Tendsto (fun ε => (max (uSeq ε) (vSeq ε) - min (uSeq ε) (vSeq ε)) ^ 2 *
          ((max (uSeq ε) (vSeq ε)) ^ aVal n / max (uSeq ε) (vSeq ε)) *
          (1 - deltaVal * (min (uSeq ε) (vSeq ε) / max (uSeq ε) (vSeq ε)))) l (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by simpa [hM0] using hM_lim.mul (ht_lim.mono_right nhdsWithin_le_nhds))
        filter_upwards [hu_pos, hv_pos] with ε huε hvε
        set aε := min (uSeq ε) (vSeq ε)
        set bε := max (uSeq ε) (vSeq ε)
        have haε : 0 < aε := lt_min huε hvε
        have hbε : 0 < bε := lt_of_lt_of_le huε (le_max_left _ _)
        have hab : aε ≤ bε := min_le_max
        have hdiff_le : bε - aε ≤ bε := by linarith
        have hdiff_nn : 0 ≤ bε - aε := sub_nonneg.mpr hab
        have hfac_le : 1 - deltaVal * (aε / bε) ≤ 1 := by
          have : 0 ≤ deltaVal * (aε / bε) := by unfold deltaVal; positivity
          linarith
        have hfac_nn : 0 ≤ 1 - deltaVal * (aε / bε) := by
          have : aε / bε ≤ 1 := (div_le_one hbε).mpr hab
          unfold deltaVal; linarith
        have hba_pos : 0 < bε ^ aVal n := Real.rpow_pos_of_pos hbε _
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hstep1 : (bε - aε) ^ 2 * (bε ^ aVal n / bε) * (1 - deltaVal * (aε / bε)) ≤
            bε ^ 2 * (bε ^ aVal n / bε) * 1 := by
          have hsq' : (bε - aε) ^ 2 ≤ bε ^ 2 := by nlinarith
          have h1 : (bε - aε) ^ 2 * (bε ^ aVal n / bε) ≤ bε ^ 2 * (bε ^ aVal n / bε) :=
            mul_le_mul_of_nonneg_right hsq' (by positivity)
          exact mul_le_mul h1 hfac_le hfac_nn (by positivity)
        have hstep2 : bε ^ 2 * (bε ^ aVal n / bε) * 1 = bε * bε ^ aVal n := by
          field_simp [hbε.ne']
        linarith
      have htot := ((tendsto_const_nhds (x := NVal n * cVal n)).mul hsq).mul hh_lim
      have heq_fn : (fun ε => NVal n * cVal n *
          (max (uSeq ε) (vSeq ε) - min (uSeq ε) (vSeq ε)) ^ 2 *
          ((max (uSeq ε) (vSeq ε)) ^ aVal n / max (uSeq ε) (vSeq ε)) *
          h_m3 n ((max (uSeq ε) (vSeq ε)) ^ aVal n) *
          (1 - deltaVal * (min (uSeq ε) (vSeq ε) / max (uSeq ε) (vSeq ε)))) =
          fun ε => (NVal n * cVal n * ((max (uSeq ε) (vSeq ε) - min (uSeq ε) (vSeq ε)) ^ 2 *
            ((max (uSeq ε) (vSeq ε)) ^ aVal n / max (uSeq ε) (vSeq ε)) *
            (1 - deltaVal * (min (uSeq ε) (vSeq ε) / max (uSeq ε) (vSeq ε))))) *
            h_m3 n ((max (uSeq ε) (vSeq ε)) ^ aVal n) := funext fun ε => by ring
      rw [heq_fn]
      simpa using htot
    unfold Z_up
    dsimp only
    change Tendsto (fun ε => F_m3 n ((max (uSeq ε) (vSeq ε)) ^ aVal n) +
        (NVal n / (2 * pVal n)) * (max (uSeq ε) (vSeq ε) - min (uSeq ε) (vSeq ε)) *
          g_m3 n ((max (uSeq ε) (vSeq ε)) ^ aVal n) +
        NVal n * cVal n * (max (uSeq ε) (vSeq ε) - min (uSeq ε) (vSeq ε)) ^ 2 *
          ((max (uSeq ε) (vSeq ε)) ^ aVal n / max (uSeq ε) (vSeq ε)) *
          h_m3 n ((max (uSeq ε) (vSeq ε)) ^ aVal n) *
          (1 - deltaVal * (min (uSeq ε) (vSeq ε) / max (uSeq ε) (vSeq ε)))) l (𝓝 1)
    simpa using (hF_lim.add hg_lim).add hcorr_lim
  · -- Case `M > 0`: `Z_up` is continuous at `(m, M)` since `M > 0`!
    have hM_pos : 0 < M := lt_of_le_of_ne (le_max_of_le_left hu.1) (Ne.symm hM0)
    have hZext : Z_ext n u v = Z_up n m M := by
      rw [Z_ext_eq_Z_ker hM_pos]
      unfold Z_ker
      rcases le_total u v with h | h
      · simp [h, m, M]
      · by_cases heq : u = v
        · simp [heq, m, M]
        · have hlt : v < u := lt_of_le_of_ne h (Ne.symm heq)
          simp [not_le.mpr hlt, m, M, min_eq_right h, max_eq_left h]
    rw [hZext]
    have ht_lim : Tendsto (fun ε => (max (uSeq ε) (vSeq ε)) ^ aVal n) l (𝓝 (M ^ aVal n)) :=
      (Real.continuousAt_rpow_const M (aVal n) (Or.inl hM_pos.ne')).tendsto.comp hM_lim
    have ht_pos : 0 < M ^ aVal n := Real.rpow_pos_of_pos hM_pos _
    have hF_lim : Tendsto (fun ε => F_m3 n ((max (uSeq ε) (vSeq ε)) ^ aVal n)) l (𝓝 (F_m3 n (M ^ aVal n))) := by
      unfold F_m3
      have h1 : ContinuousAt (fun t : ℝ => 1 - ((n : ℝ) + 2) * t ^ (n + 1) +
          ((n : ℝ) + 1) * t ^ (n + 2) - NVal n * (1 - t) ^ 2 * t ^ (2 * pVal n)) (M ^ aVal n) :=
        (((continuousAt_const.sub (continuousAt_const.mul (continuous_pow (n + 1)).continuousAt)).add
          (continuousAt_const.mul (continuous_pow (n + 2)).continuousAt)).sub
          ((continuousAt_const.mul ((continuous_const.sub continuous_id).pow 2).continuousAt).mul
            (Real.continuousAt_rpow_const _ _ (Or.inl ht_pos.ne'))))
      exact h1.tendsto.comp ht_lim
    have hg_lim : Tendsto (fun ε => g_m3 n ((max (uSeq ε) (vSeq ε)) ^ aVal n)) l (𝓝 (g_m3 n (M ^ aVal n))) := by
      unfold g_m3
      have h1 : ContinuousAt (fun t : ℝ => (1 - t) * (pVal n * (1 - t) - t * (1 - t ^ pVal n)))
          (M ^ aVal n) :=
        (continuousAt_const.sub continuousAt_id).mul
          ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).sub
            (continuousAt_id.mul (continuousAt_const.sub
              (Real.continuousAt_rpow_const _ _ (Or.inl ht_pos.ne')))))
      exact h1.tendsto.comp ht_lim
    have hh_lim : Tendsto (fun ε => h_m3 n ((max (uSeq ε) (vSeq ε)) ^ aVal n)) l (𝓝 (h_m3 n (M ^ aVal n))) := by
      unfold h_m3
      have h1 : ContinuousAt (fun t : ℝ => (1 - t) * (1 - 5 * t ^ (4 * pVal n / 5) + 4 * t ^ pVal n))
          (M ^ aVal n) :=
        (continuousAt_const.sub continuousAt_id).mul
          ((continuousAt_const.sub (continuousAt_const.mul
            (Real.continuousAt_rpow_const _ _ (Or.inl ht_pos.ne')))).add
            (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl ht_pos.ne'))))
      exact h1.tendsto.comp ht_lim
    unfold Z_up; dsimp only
    exact (hF_lim.add ((tendsto_const_nhds.mul (hM_lim.sub hm_lim)).mul hg_lim)).add
      (((((tendsto_const_nhds.mul ((hM_lim.sub hm_lim).pow 2)).mul
        (ht_lim.div hM_lim hM_pos.ne')).mul hh_lim).mul
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hm_lim.div hM_lim hM_pos.ne')))))

/-- **PSD lower bound for `Z_ext n` on `[0, 1]^2` (used in Section 9, Lemma 9.1)**:
For every `n >= 4` and every `ε in (0, 1)`, the difference
`Z_ext n u v - NVal n * ∫ r in ε..1, max (r - u) 0 * max (r - v) 0 * jM_fn n r`
is PSD on `[0, 1]^2`. -/
theorem Z_ext_sub_trunc_gram_isPSDKernel {n : ℕ} (hn : 4 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsPSDKernel (Icc 0 1) (fun u v =>
      Z_ext n u v - NVal n * ∫ r in ε..1, max (r - u) 0 * max (r - v) 0 * jM_fn n r) := by
  -- First prove PSDness on `[ε', 1]` for every `0 < ε' <= ε`.
  have hIcc : ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε →
      IsPSDKernel (Icc ε' 1) (fun u v =>
        Z_ker n u v - NVal n * ∫ r in ε..1, max (r - u) 0 * max (r - v) 0 * jM_fn n r) := by
    intro ε' hε'0 hε'ε
    have hε'1 : ε' ≤ 1 := hε'ε.trans hε1.le
    -- First show `M_ker n u v - ∫ r in max (max u v) ε..1, jM_fn n r` is PSD on `[ε', 1]`.
    have hMdiff_psd : IsPSDKernel (Icc ε' 1) (fun u v =>
        M_ker n u v - ∫ r in max (max u v) ε..1, jM_fn n r) := by
      have hT_int := isPSDKernel_double_integral_right hε'1 (T_ker_continuousOn hε'0)
        (T_ker_isPSDKernel hn hε'0 hε'1)
      -- Tail jump: `r_tail(w) = ∫ r in w..max w ε, jM_fn n r` is nonnegative and antitone on `[ε', 1]`.
      have hj_cont := jM_continuousOn (n := n) hε'0
      have hj_nn : ∀ r ∈ Icc ε' 1, 0 ≤ jM_fn n r := fun r hr =>
        jM_nonneg_on_Ioc hn (hε'0.trans_le hr.1) hr.2
      have htail_psd : IsPSDKernel (Icc ε' 1)
          (fun u v => ∫ r in max u v..max (max u v) ε, jM_fn n r) := by
        refine isPSDKernel_max_of_antitone (r := fun w => ∫ r in w..max w ε, jM_fn n r) ?_ ?_
        · intro w hw
          exact intervalIntegral.integral_nonneg (le_max_left w ε) fun r hr =>
            hj_nn r ⟨hw.1.trans hr.1, hr.2.trans (max_le hw.2 hε1.le)⟩
        · intro u hu v hv huv
          -- Split on `v <= ε` vs `ε < v`
          dsimp only
          rcases le_total v ε with hvε | hεv
          · have huε : u ≤ ε := huv.trans hvε
            rw [max_eq_right huε, max_eq_right hvε]
            have hi1 : IntervalIntegrable (jM_fn n) MeasureTheory.volume u v := by
              apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv]
              exact hj_cont.mono fun r hr => ⟨hu.1.trans hr.1, hr.2.trans hv.2⟩
            have hi2 : IntervalIntegrable (jM_fn n) MeasureTheory.volume v ε := by
              apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hvε]
              exact hj_cont.mono fun r hr => ⟨hv.1.trans hr.1, hr.2.trans hε1.le⟩
            have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
            have hnn : 0 ≤ ∫ r in u..v, jM_fn n r :=
              intervalIntegral.integral_nonneg huv fun r hr => hj_nn r ⟨hu.1.trans hr.1, hr.2.trans hv.2⟩
            linarith
          · rw [max_eq_left hεv, intervalIntegral.integral_same]
            exact intervalIntegral.integral_nonneg (le_max_left u ε) fun r hr =>
              hj_nn r ⟨hu.1.trans hr.1, hr.2.trans (max_le hu.2 hε1.le)⟩
      have hsum := isPSDKernel_add hT_int htail_psd
      have hsum' := isPSDKernel_iff_quadratic.mp hsum
      have heq_M : ∀ u ∈ Icc ε' 1, ∀ v ∈ Icc ε' 1,
          M_ker n u v - (∫ r in max (max u v) ε..1, jM_fn n r) =
            (∫ r in u..1, ∫ w in v..1, T_ker n r w) + ∫ r in max u v..max (max u v) ε, jM_fn n r := by
        intro u hu v hv
        rw [M_ker_right_identity hn hε'0 hε'1 hu hv]
        have hm1 : max u v ≤ max (max u v) ε := le_max_left _ _
        have hm2 : max (max u v) ε ≤ 1 := max_le (max_le hu.2 hv.2) hε1.le
        have hi1 : IntervalIntegrable (jM_fn n) MeasureTheory.volume (max u v) (max (max u v) ε) := by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hm1]
          exact hj_cont.mono fun r hr => ⟨(le_max_of_le_left hu.1).trans hr.1, hr.2.trans hm2⟩
        have hi2 : IntervalIntegrable (jM_fn n) MeasureTheory.volume (max (max u v) ε) 1 := by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hm2]
          exact hj_cont.mono fun r hr => ⟨(hε'ε.trans (le_max_right _ _)).trans hr.1, hr.2⟩
        linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      rw [isPSDKernel_iff_quadratic]
      refine ⟨fun u hu v hv => by rw [heq_M u hu v hv, heq_M v hv u hu]; exact hsum'.1 u hu v hv,
        fun r x c hx => ?_⟩
      have hpt : ∀ i j : Fin r,
          M_ker n (x i) (x j) - (∫ r in max (max (x i) (x j)) ε..1, jM_fn n r) =
            (∫ r in x i..1, ∫ w in x j..1, T_ker n r w) +
              ∫ r in max (x i) (x j)..max (max (x i) (x j)) ε, jM_fn n r :=
        fun i j => heq_M (x i) (hx i) (x j) (hx j)
      simp_rw [hpt]
      exact hsum'.2 r x c hx
    -- Continuity of `M_ker n u v - ∫ r in max (max u v) ε..1, jM_fn n r` on `[ε', 1]^2`
    have hK_cont : ContinuousOn (fun p : ℝ × ℝ => ∫ r in max (max p.1 p.2) ε..1, jM_fn n r)
        (Icc ε' 1 ×ˢ Icc ε' 1) := by
      have hjε : ContinuousOn (jM_fn n) (Icc ε 1) :=
        (jM_continuousOn hε'0).mono fun r hr => ⟨hε'ε.trans hr.1, hr.2⟩
      have hI : ContinuousOn (fun w : ℝ => ∫ r in w..1, jM_fn n r) (Icc ε 1) := by
        have hrew : ∀ w ∈ Icc ε 1, (∫ r in w..1, jM_fn n r) =
            (∫ r in ε..1, jM_fn n r) - ∫ r in ε..w, jM_fn n r := by
          intro w hw
          have hi1 : IntervalIntegrable (jM_fn n) MeasureTheory.volume ε w := by
            apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hw.1]
            exact hjε.mono fun r hr => ⟨hr.1, hr.2.trans hw.2⟩
          have hi2 : IntervalIntegrable (jM_fn n) MeasureTheory.volume w 1 := by
            apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hw.2]
            exact hjε.mono fun r hr => ⟨hw.1.trans hr.1, hr.2⟩
          linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        refine (continuousOn_const.sub ?_).congr hrew
        exact (intervalIntegral.continuousOn_primitive_interval' (by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hε1.le]; exact hjε)
          (left_mem_uIcc)).mono (by rw [Set.uIcc_of_le hε1.le])
      exact hI.comp ((continuous_fst.max continuous_snd).max continuous_const).continuousOn fun p hp =>
        ⟨le_max_right _ _, max_le (max_le hp.1.2 hp.2.2) hε1.le⟩
    have hMdiff_cont : ContinuousOn (fun p : ℝ × ℝ =>
        M_ker n p.1 p.2 - ∫ r in max (max p.1 p.2) ε..1, jM_fn n r) (Icc ε' 1 ×ˢ Icc ε' 1) :=
      (M_ker_continuousOn hε'0).sub hK_cont
    have hD := isPSDKernel_smul (NVal_pos n).le
      (isPSDKernel_double_integral_right hε'1 hMdiff_cont hMdiff_psd)
    have hD' := isPSDKernel_iff_quadratic.mp hD
    have hZdiff_eq : ∀ s ∈ Icc ε' 1, ∀ t ∈ Icc ε' 1,
        Z_ker n s t - NVal n * (∫ r in ε..1, max (r - s) 0 * max (r - t) 0 * jM_fn n r) =
          NVal n * ∫ u in s..1, ∫ v in t..1,
            (M_ker n u v - ∫ r in max (max u v) ε..1, jM_fn n r) := by
      intro s hs t ht
      rw [Z_ker_right_identity hn hε'0 hε'1 hs ht,
        trunc_posPart_gram_eq_double_integral hε'ε hε1.le (jM_continuousOn hε'0) hs ht,
        ← mul_sub]
      congr 1
      have hinner : ∀ u ∈ Icc ε' 1,
          (∫ v in t..1, M_ker n u v - ∫ r in max (max u v) ε..1, jM_fn n r) =
            (∫ v in t..1, M_ker n u v) - ∫ v in t..1, ∫ r in max (max u v) ε..1, jM_fn n r := by
        intro u hu
        have hi1 : IntervalIntegrable (fun v => M_ker n u v) MeasureTheory.volume t 1 := by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le ht.2]
          exact (M_ker_continuousOn hε'0).comp (continuousOn_const.prodMk continuousOn_id)
            fun v hv => ⟨hu, ⟨ht.1.trans hv.1, hv.2⟩⟩
        have hi2 : IntervalIntegrable (fun v => ∫ r in max (max u v) ε..1, jM_fn n r)
            MeasureTheory.volume t 1 := by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le ht.2]
          exact hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun v hv => ⟨hu, ⟨ht.1.trans hv.1, hv.2⟩⟩
        exact intervalIntegral.integral_sub hi1 hi2
      have hcongr : ∫ u in s..1, ∫ v in t..1,
            (M_ker n u v - ∫ r in max (max u v) ε..1, jM_fn n r) =
          ∫ u in s..1, ((∫ v in t..1, M_ker n u v) -
            ∫ v in t..1, ∫ r in max (max u v) ε..1, jM_fn n r) :=
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le hs.2] at hu
          exact hinner u ⟨hs.1.trans hu.1, hu.2⟩
      rw [hcongr]
      have ho1 : IntervalIntegrable (fun u => ∫ v in t..1, M_ker n u v) MeasureTheory.volume s 1 := by
        apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hs.2]
        have hMref : ContinuousOn (fun p : ℝ × ℝ => M_ker n p.1 (ε' + 1 - p.2))
            (Icc ε' 1 ×ˢ Icc ε' 1) :=
          (M_ker_continuousOn hε'0).comp (continuousOn_fst.prodMk (continuousOn_const.sub continuousOn_snd))
            fun p hp => by simp only [Pi.sub_apply]; exact ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
        have hcont_t : ContinuousOn (fun u => ∫ v in t..1, M_ker n u v) (Icc ε' 1) := by
          refine (continuousOn_intervalIntegral_right (T := fun u v => M_ker n u (ε' + 1 - v))
            hMref (t := ε' + 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).congr fun u _ => ?_
          have h1 := intervalIntegral.integral_comp_sub_left (fun v => M_ker n u v) (ε' + 1)
            (a := ε') (b := ε' + 1 - t)
          rw [sub_sub_cancel, add_sub_cancel_left] at h1
          exact h1.symm
        exact hcont_t.mono fun u hu => ⟨hs.1.trans hu.1, hu.2⟩
      have ho2 : IntervalIntegrable (fun u => ∫ v in t..1, ∫ r in max (max u v) ε..1, jM_fn n r)
          MeasureTheory.volume s 1 := by
        apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hs.2]
        have hKref : ContinuousOn (fun p : ℝ × ℝ => ∫ r in max (max p.1 (ε' + 1 - p.2)) ε..1, jM_fn n r)
            (Icc ε' 1 ×ˢ Icc ε' 1) :=
          hK_cont.comp (continuousOn_fst.prodMk (continuousOn_const.sub continuousOn_snd))
            fun p hp => by simp only [Pi.sub_apply]; exact ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
        have hcont_t : ContinuousOn (fun u => ∫ v in t..1, ∫ r in max (max u v) ε..1, jM_fn n r)
            (Icc ε' 1) := by
          refine (continuousOn_intervalIntegral_right
            (T := fun u v => ∫ r in max (max u (ε' + 1 - v)) ε..1, jM_fn n r)
            hKref (t := ε' + 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).congr fun u _ => ?_
          have h1 := intervalIntegral.integral_comp_sub_left
            (fun v => ∫ r in max (max u v) ε..1, jM_fn n r) (ε' + 1) (a := ε') (b := ε' + 1 - t)
          rw [sub_sub_cancel, add_sub_cancel_left] at h1
          exact h1.symm
        exact hcont_t.mono fun u hu => ⟨hs.1.trans hu.1, hu.2⟩
      exact (intervalIntegral.integral_sub ho1 ho2).symm
    rw [isPSDKernel_iff_quadratic]
    refine ⟨fun s hs t ht => by rw [hZdiff_eq s hs t ht, hZdiff_eq t ht s hs]; exact hD'.1 s hs t ht,
      fun r x c hx => ?_⟩
    have hpt : ∀ i j : Fin r,
        Z_ker n (x i) (x j) - NVal n * (∫ r in ε..1, max (r - x i) 0 * max (r - x j) 0 * jM_fn n r) =
          NVal n * ∫ u in x i..1, ∫ v in x j..1,
            (M_ker n u v - ∫ r in max (max u v) ε..1, jM_fn n r) :=
      fun i j => hZdiff_eq (x i) (hx i) (x j) (hx j)
    simp_rw [hpt]
    exact hD'.2 r x c hx
  -- Now pass to `[0, 1]^2` by approximating any node `u in [0, 1]` by `u_k = max u (1 / (k + 2))`!
  -- Better: approximate `u` by `(1 - δ) * u + δ` with `δ -> 0+` (`0 < δ <= ε`)!
  let approx : ℝ → ℝ → ℝ := fun δ u => (1 - δ) * u + δ
  have hPSD_seq : ∀ k : ℕ,
      let δ := ε / ((k : ℝ) + 2)
      IsPSDKernel (Icc 0 1) (fun u v =>
        Z_ker n (approx δ u) (approx δ v) -
          NVal n * ∫ r in ε..1, max (r - approx δ u) 0 * max (r - approx δ v) 0 * jM_fn n r) := by
    intro k δ
    have hδ0 : 0 < δ := by positivity
    have hδ_le : δ ≤ ε := by
      simp only [δ]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      nlinarith
    have hδ1 : δ < 1 := lt_of_le_of_lt hδ_le hε1
    exact isPSDKernel_comp (S := Icc 0 1) (T := Icc δ 1) (approx δ)
      (fun u hu => ⟨by simp only [approx]; nlinarith [hu.1], by simp only [approx]; nlinarith [hu.2]⟩)
      (hIcc δ hδ0 hδ_le)
  refine isPSDKernel_of_tendsto (l := atTop) hPSD_seq fun u hu v hv => ?_
  have hδ_lim : Tendsto (fun k : ℕ => ε / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hZ_lim : Tendsto (fun k : ℕ => Z_ker n (approx (ε / ((k : ℝ) + 2)) u)
      (approx (ε / ((k : ℝ) + 2)) v)) atTop (𝓝 (Z_ext n u v)) := by
    have hcont_approx : ∀ w : ℝ, Tendsto (fun δ => approx δ w) (𝓝[>] 0) (𝓝 w) := fun w => by
      have h : ContinuousAt (fun δ : ℝ => (1 - δ) * w + δ) 0 :=
        ((continuousAt_const.sub continuousAt_id).mul continuousAt_const).add continuousAt_id
      have ht := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [approx] using ht
    have h1 := tendsto_Z_ker_to_Z_ext hn hu hv
      (l := 𝓝[>] (0 : ℝ)) (uSeq := fun δ => approx δ u) (vSeq := fun δ => approx δ v)
      (hcont_approx u) (hcont_approx v)
      (by filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
          simp only [approx]; nlinarith [hu.1, hδ.1, hδ.2])
      (by filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
          simp only [approx]; nlinarith [hv.1, hδ.1, hδ.2])
      (by filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
          simp only [approx]; nlinarith [hu.2, hδ.1, hδ.2])
      (by filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
          simp only [approx]; nlinarith [hv.2, hδ.1, hδ.2])
    have hδ_pos : Tendsto (fun k : ℕ => ε / ((k : ℝ) + 2)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hδ_lim, Filter.Eventually.of_forall fun k => div_pos hε0 (by positivity)⟩
    exact h1.comp hδ_pos
  have hI_lim : Tendsto (fun k : ℕ => NVal n * ∫ r in ε..1,
      max (r - approx (ε / ((k : ℝ) + 2)) u) 0 * max (r - approx (ε / ((k : ℝ) + 2)) v) 0 * jM_fn n r)
      atTop (𝓝 (NVal n * ∫ r in ε..1, max (r - u) 0 * max (r - v) 0 * jM_fn n r)) := by
    refine tendsto_const_nhds.mul ?_
    -- Dominated convergence (or uniform convergence of the integrand on `[ε, 1]`)!
    obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc ε 1, |jM_fn n r| ≤ C := by
      rcases isCompact_Icc.exists_bound_of_continuousOn (jM_continuousOn (n := n) hε0) with ⟨B, hB⟩
      refine ⟨max B 0, le_max_right _ _, fun r hr => ?_⟩
      have hBr : |jM_fn n r| ≤ B := by simpa [Real.norm_eq_abs] using hB r hr
      exact hBr.trans (le_max_left _ _)
    rw [Metric.tendsto_atTop]
    intro η hη
    set M := 2 * C + 1
    have hM : 0 < M := by linarith
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hδ_lim) (η / M) (div_pos hη hM)
    refine ⟨K, fun k hk => ?_⟩
    set δ := ε / ((k : ℝ) + 2)
    have hδ_pos : 0 < δ := div_pos hε0 (by positivity)
    have hδ_lt : δ < η / M := by
      have := hK k hk
      rwa [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at this
    have hi1 : IntervalIntegrable (fun r => max (r - approx δ u) 0 * max (r - approx δ v) 0 * jM_fn n r)
        MeasureTheory.volume ε 1 := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hε1.le]
      exact (((continuous_id.sub continuous_const).max continuous_const).mul
        ((continuous_id.sub continuous_const).max continuous_const)).continuousOn.mul
        (jM_continuousOn hε0)
    have hi2 : IntervalIntegrable (fun r => max (r - u) 0 * max (r - v) 0 * jM_fn n r)
        MeasureTheory.volume ε 1 := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hε1.le]
      exact (((continuous_id.sub continuous_const).max continuous_const).mul
        ((continuous_id.sub continuous_const).max continuous_const)).continuousOn.mul
        (jM_continuousOn hε0)
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := ε) (b := 1)
      (f := fun r => max (r - approx δ u) 0 * max (r - approx δ v) 0 * jM_fn n r -
        max (r - u) 0 * max (r - v) 0 * jM_fn n r)
      (C := 2 * δ * C) fun r hr => by
        rw [Set.uIoc_of_le hε1.le] at hr
        have hrIcc : r ∈ Icc ε 1 := ⟨hr.1.le, hr.2⟩
        have hδ1 : δ ≤ 1 := by
          have : δ ≤ ε := by
            simp only [δ]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]; nlinarith
          exact this.trans hε1.le
        have hdu : |approx δ u - u| ≤ δ := by
          have : approx δ u - u = δ * (1 - u) := by simp only [approx]; ring
          rw [this, abs_of_nonneg (mul_nonneg hδ_pos.le (by linarith [hu.2]))]
          nlinarith [hu.1]
        have hdv : |approx δ v - v| ≤ δ := by
          have : approx δ v - v = δ * (1 - v) := by simp only [approx]; ring
          rw [this, abs_of_nonneg (mul_nonneg hδ_pos.le (by linarith [hv.2]))]
          nlinarith [hv.1]
        have hm1 : |max (r - approx δ u) 0 - max (r - u) 0| ≤ δ := by
          have := abs_max_sub_max_le_abs (r - approx δ u) (r - u) 0
          have hsub : (r - approx δ u) - (r - u) = -(approx δ u - u) := by ring
          rw [hsub, abs_neg] at this
          exact this.trans hdu
        have hm2 : |max (r - approx δ v) 0 - max (r - v) 0| ≤ δ := by
          have := abs_max_sub_max_le_abs (r - approx δ v) (r - v) 0
          have hsub : (r - approx δ v) - (r - v) = -(approx δ v - v) := by ring
          rw [hsub, abs_neg] at this
          exact this.trans hdv
        have ha_le1 : |max (r - approx δ u) 0| ≤ 1 := by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (by simp only [approx]; nlinarith [hr.2, hu.1, hδ_pos, hδ1]) zero_le_one
        have hb_le1 : |max (r - v) 0| ≤ 1 := by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [hr.2, hv.1]) zero_le_one
        have hdiff_fac :
            |max (r - approx δ u) 0 * max (r - approx δ v) 0 - max (r - u) 0 * max (r - v) 0| ≤
              2 * δ := by
          have hrew : max (r - approx δ u) 0 * max (r - approx δ v) 0 -
              max (r - u) 0 * max (r - v) 0 =
              max (r - approx δ u) 0 * (max (r - approx δ v) 0 - max (r - v) 0) +
              (max (r - approx δ u) 0 - max (r - u) 0) * max (r - v) 0 := by ring
          rw [hrew]
          calc
            |max (r - approx δ u) 0 * (max (r - approx δ v) 0 - max (r - v) 0) +
                (max (r - approx δ u) 0 - max (r - u) 0) * max (r - v) 0|
              ≤ |max (r - approx δ u) 0 * (max (r - approx δ v) 0 - max (r - v) 0)| +
                |(max (r - approx δ u) 0 - max (r - u) 0) * max (r - v) 0| := abs_add_le _ _
            _ = |max (r - approx δ u) 0| * |max (r - approx δ v) 0 - max (r - v) 0| +
                |max (r - approx δ u) 0 - max (r - u) 0| * |max (r - v) 0| := by
                  rw [abs_mul, abs_mul]
            _ ≤ 1 * δ + δ * 1 := add_le_add
                  (mul_le_mul ha_le1 hm2 (abs_nonneg _) zero_le_one)
                  (mul_le_mul hm1 hb_le1 (abs_nonneg _) hδ_pos.le)
            _ = 2 * δ := by ring
        rw [Real.norm_eq_abs]
        have hfac : max (r - approx δ u) 0 * max (r - approx δ v) 0 * jM_fn n r -
            max (r - u) 0 * max (r - v) 0 * jM_fn n r =
            (max (r - approx δ u) 0 * max (r - approx δ v) 0 - max (r - u) 0 * max (r - v) 0) *
              jM_fn n r := by ring
        rw [hfac, abs_mul]
        exact mul_le_mul hdiff_fac (hC r hrIcc) (abs_nonneg _) (by positivity)
    have habs_len : |1 - ε| = 1 - ε := abs_of_nonneg (by linarith)
    rw [Real.norm_eq_abs, habs_len] at hbd
    have hlt1 : 2 * δ * C * (1 - ε) ≤ 2 * C * δ := by
      have hδC : 0 ≤ δ * C := mul_nonneg hδ_pos.le hC0
      nlinarith
    have hlt2 : 2 * C * δ < η := by
      have : M * δ < η := (lt_div_iff₀' hM).mp hδ_lt
      nlinarith
    exact lt_of_le_of_lt (hbd.trans hlt1) hlt2
  exact hZ_lim.sub hI_lim

end
end RefinedBMV

