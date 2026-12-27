module

public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Integral Power-Series Roots for Powers of Two

Formalizes the class `IsIntegralPowerSeriesRoot N f` (the class `P_N` of Heninger, Rains,
and Sloane, *J. Combin. Theory Ser. A* 113(8), 2006) of integral formal power series
`f ∈ 1 + X ℤ[[X]]` possessing an `N`-th root in `1 + X ℤ[[X]]`, proves uniqueness of the
root, establishes the exact power-of-two characterization (Heninger-Rains-Sloane Theorem 1
for `N = 2^r`) via Catalan-series quadratic lifting and its converse, and proves the exact
binomial coefficient expansion of `(1 + X ^ d) ^ N`.
-/

@[expose] public section

namespace HeningerRainsSloane

open PowerSeries

/-- The Heninger-Rains-Sloane class `P_N` of formal power series in `1 + X ℤ[[X]]`
that are exact `N`-th powers of a series in `1 + X ℤ[[X]]`. -/
def IsIntegralPowerSeriesRoot (N : ℕ) (f : PowerSeries ℤ) : Prop :=
  constantCoeff f = 1 ∧ ∃ g : PowerSeries ℤ, constantCoeff g = 1 ∧ g ^ N = f

/-- For any `N ≥ 1` and `f ∈ 1 + X ℤ[[X]]`, having any integral `N`-th root is equivalent
to having one with constant coefficient `1`. -/
theorem isIntegralPowerSeriesRoot_iff_exists_pow {N : ℕ} (hN : 1 ≤ N)
    {f : PowerSeries ℤ} (hf : constantCoeff f = 1) :
    IsIntegralPowerSeriesRoot N f ↔ ∃ g : PowerSeries ℤ, g ^ N = f := by
  constructor
  · rintro ⟨_, g, _, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨hf, ?_⟩
    have hc : constantCoeff g ^ N = 1 := by
      simpa [map_pow] using hf
    have hdvd : constantCoeff g ∣ 1 := by
      cases N with
      | zero => omega
      | succ k =>
        refine ⟨constantCoeff g ^ k, ?_⟩
        rw [← pow_succ', hc]
    rcases Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hdvd) with h1 | hm1
    · exact ⟨g, h1, rfl⟩
    · have heven : Even N := by
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        rw [hm1, Odd.neg_one_pow hodd] at hc
        omega
      refine ⟨-g, by simp [hm1], ?_⟩
      exact heven.neg_pow g

/-- Uniqueness of an `N`-th formal power series root with constant coefficient `1`
for any `N ≥ 1`. -/
theorem eq_of_pow_eq_of_constantCoeff_eq_one {N : ℕ} (hN : 1 ≤ N)
    {g₁ g₂ : PowerSeries ℤ} (h₁ : constantCoeff g₁ = 1) (h₂ : constantCoeff g₂ = 1)
    (hpow : g₁ ^ N = g₂ ^ N) : g₁ = g₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coeff_zero_eq_constantCoeff, h₁, h₂]
    · let Q : PowerSeries ℤ := ∑ k ∈ Finset.range N, g₁ ^ k * g₂ ^ (N - 1 - k)
      have hQ0 : constantCoeff Q = (N : ℤ) := by
        simp [Q, h₁, h₂]
      have hfac : (g₁ - g₂) * Q = 0 := by
        have hgeom : (g₁ - g₂) * Q = g₁ ^ N - g₂ ^ N := by
          dsimp only [Q]
          simpa [mul_comm] using (Commute.mul_geom_sum₂ (Commute.all g₁ g₂) N)
        rw [hgeom, hpow, sub_self]
      have hcoeff : coeff n ((g₁ - g₂) * Q) = (coeff n g₁ - coeff n g₂) * (N : ℤ) := by
        rw [coeff_mul]
        rw [Finset.sum_eq_single (n, 0)]
        · rw [map_sub, coeff_zero_eq_constantCoeff, hQ0]
        · intro p hp hne
          have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
          have hlt : p.1 < n := by
            by_contra hge
            have hp1 : p.1 = n := by omega
            have hp2 : p.2 = 0 := by omega
            exact hne (Prod.ext hp1 hp2)
          rw [map_sub, ih p.1 hlt, sub_self, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hmem
      have hzero : (coeff n g₁ - coeff n g₂) * (N : ℤ) = 0 := by
        rw [← hcoeff, hfac, map_zero]
      have hNne : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hNne)

private theorem quadratic_series (b : ℤ) (h : PowerSeries ℤ)
    (hh : constantCoeff h = 0) :
    ∃ u : PowerSeries ℤ, constantCoeff u = 0 ∧ u + C b * u ^ 2 = h := by
  let s : PowerSeries ℤ := -(C b * h)
  have hs : HasSubst s := by simp [HasSubst, ← constantCoeff.eq_def, s, hh]
  let ψ : PowerSeries ℕ →+* PowerSeries ℤ := PowerSeries.map (Nat.castRingHom ℤ)
  let φ : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ := substAlgHom hs
  have hX : φ X = s := by
    rw [show φ = substAlgHom hs from rfl, coe_substAlgHom, subst_X hs]
  let v : PowerSeries ℤ := φ (ψ catalanSeries)
  have hv : v ^ 2 * s + 1 = v := by
    have e := congrArg (fun p => φ (ψ p)) catalanSeries_sq_mul_X_add_one
    have eX : ψ X = X := PowerSeries.map_X _
    simpa only [map_add, map_mul, map_one, map_pow, hX, eX, v] using e
  refine ⟨h * v, by simp [hh], ?_⟩
  have e := congrArg (h * ·) hv.symm
  dsimp [s] at e
  linear_combination e

/-- An integral series congruent to `1` modulo `2^(r+1)` is an exact `(2^r)`-th power
of a series in `1 + 2 X ℤ[[X]]`. -/
theorem power_of_two_root_near_one (r : ℕ) (h : PowerSeries ℤ)
    (hh : constantCoeff h = 0) :
    ∃ v : PowerSeries ℤ, constantCoeff v = 0 ∧
      (1 + 2 * v) ^ (2 ^ r) = 1 + 2 ^ (r + 1) * h := by
  induction r generalizing h with
  | zero =>
    exact ⟨h, hh, by simp⟩
  | succ r ih =>
    obtain ⟨u, hu, e⟩ := quadratic_series (2 ^ r) h hh
    obtain ⟨v, hv, hpow⟩ := ih u hu
    refine ⟨v, hv, ?_⟩
    rw [pow_succ (2 : ℕ), pow_mul, hpow]
    simp only [map_pow, map_ofNat] at e
    rw [← e, pow_succ (2 : PowerSeries ℤ), pow_succ (2 : PowerSeries ℤ)]
    ring

/-- Power-series divisibility by `2^(r+1)` is equivalent to coefficientwise divisibility
by `2^(r+1)`. -/
theorem two_pow_dvd_iff_coeff (k : ℕ) (p : PowerSeries ℤ) :
    (2 : PowerSeries ℤ) ^ k ∣ p ↔ ∀ i, (2 : ℤ) ^ k ∣ coeff i p := by
  have hC : C (2 : ℤ) = (2 : PowerSeries ℤ) := by
    change C ((1 : ℤ) + 1) = (2 : PowerSeries ℤ)
    rw [map_add, map_one]
    exact one_add_one_eq_two
  constructor
  · rintro ⟨q, rfl⟩ i
    rw [← hC, ← map_pow, coeff_C_mul]
    exact dvd_mul_right _ _
  · intro h
    choose a ha using h
    refine ⟨mk a, ?_⟩
    ext i
    rw [← hC, ← map_pow, coeff_C_mul, coeff_mk, ← ha i]

/-- Lifting direction of Heninger-Rains-Sloane Theorem 1 for powers of two:
if `f ≡ g^(2^r) (mod 2^(r+1))` in `1 + X ℤ[[X]]`, then `f = v^(2^r)` for some
`v ∈ 1 + X ℤ[[X]]` with `v ≡ g (mod 2)`. -/
theorem power_of_two_root_of_congruence (r : ℕ) (f g : PowerSeries ℤ)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hm : (2 : PowerSeries ℤ) ^ (r + 1) ∣ f - g ^ (2 ^ r)) :
    ∃ v : PowerSeries ℤ, constantCoeff v = 1 ∧ v ^ (2 ^ r) = f ∧
      (2 : PowerSeries ℤ) ∣ v - g := by
  obtain ⟨a, ha⟩ := hm
  have ha0 : constantCoeff a = 0 := by
    have hc := congrArg constantCoeff ha
    have htwo : constantCoeff (2 : PowerSeries ℤ) = 2 := by
      change constantCoeff ((1 : PowerSeries ℤ) + 1) = 2
      rw [map_add, map_one]
      decide
    simpa [hf, hg, htwo] using hc
  let u := invOfUnit (g ^ (2 ^ r)) 1
  have hgu : g ^ (2 ^ r) * u = 1 :=
    mul_invOfUnit _ _ (by simp [hg])
  obtain ⟨w, hw, e⟩ := power_of_two_root_near_one r (u * a) (by simp [ha0])
  refine ⟨g * (1 + 2 * w), by simp [hg, hw], ?_, ⟨g * w, by ring⟩⟩
  rw [mul_pow, e, mul_add, mul_one]
  calc
    _ = g ^ (2 ^ r) + (2 : PowerSeries ℤ) ^ (r + 1) * (g ^ (2 ^ r) * u) * a := by
      ring
    _ = f := by rw [hgu, mul_one, ← ha]; ring

/-- Coefficientwise form of the power-of-two lifting criterion. -/
theorem power_of_two_root_of_coeff_congruence (r : ℕ) (f g : PowerSeries ℤ)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hm : ∀ i, (2 : ℤ) ^ (r + 1) ∣ coeff i (f - g ^ (2 ^ r))) :
    IsIntegralPowerSeriesRoot (2 ^ r) f := by
  obtain ⟨v, hv, hpow, _⟩ :=
    power_of_two_root_of_congruence r f g hf hg ((two_pow_dvd_iff_coeff (r + 1) _).mpr hm)
  exact ⟨hf, v, hv, hpow⟩

/-- Converse lifting lemma in any commutative ring: if `2 ∣ u - v`, then
`2^(r+1) ∣ u^(2^r) - v^(2^r)`. -/
theorem dvd_pow_two_pow_sub_of_two_dvd {R : Type*} [CommRing R] (r : ℕ) {u v : R}
    (h : (2 : R) ∣ u - v) :
    (2 : R) ^ (r + 1) ∣ u ^ (2 ^ r) - v ^ (2 ^ r) := by
  induction r with
  | zero =>
    simpa using h
  | succ r ih =>
    have hsum : (2 : R) ∣ u ^ (2 ^ r) + v ^ (2 ^ r) := by
      have h2 : (2 : R) ∣ u ^ (2 ^ r) - v ^ (2 ^ r) :=
        dvd_trans (dvd_pow_self (2 : R) (Nat.succ_ne_zero r)) ih
      have heq : u ^ (2 ^ r) + v ^ (2 ^ r) = (u ^ (2 ^ r) - v ^ (2 ^ r)) + 2 * v ^ (2 ^ r) := by
        ring
      rw [heq]
      exact dvd_add h2 (dvd_mul_right 2 _)
    have hmul : (2 : R) ^ (r + 1) * 2 ∣
        (u ^ (2 ^ r) - v ^ (2 ^ r)) * (u ^ (2 ^ r) + v ^ (2 ^ r)) :=
      mul_dvd_mul ih hsum
    have hpow : (u ^ (2 ^ r) - v ^ (2 ^ r)) * (u ^ (2 ^ r) + v ^ (2 ^ r)) =
        u ^ (2 ^ (r + 1)) - v ^ (2 ^ (r + 1)) := by
      rw [pow_succ (2 : ℕ), pow_mul, pow_mul]
      ring
    rw [pow_succ, ← hpow]
    exact hmul

/-- Fixed-base equivalence: `f ≡ g^(2^r) (mod 2^(r+1))` if and only if `f` has an
integral `(2^r)`-th root congruent to `g` modulo `2`. -/
theorem pow_two_pow_congruence_iff (r : ℕ) {f g : PowerSeries ℤ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    (2 : PowerSeries ℤ) ^ (r + 1) ∣ f - g ^ (2 ^ r) ↔
      ∃ v : PowerSeries ℤ, constantCoeff v = 1 ∧ v ^ (2 ^ r) = f ∧
        (2 : PowerSeries ℤ) ∣ v - g := by
  constructor
  · exact power_of_two_root_of_congruence r f g hf hg
  · rintro ⟨v, _, rfl, hvg⟩
    exact dvd_pow_two_pow_sub_of_two_dvd r hvg

/-- Heninger-Rains-Sloane Theorem 1 for powers of two: a series `f ∈ ℤ[[X]]` lies in
`P_{2^r}` if and only if `f(0) = 1` and `f ≡ g^(2^r) (mod 2^(r+1))` for some
`g ∈ 1 + X ℤ[[X]]`. -/
theorem isIntegralPowerSeriesRoot_two_pow_iff (r : ℕ) (f : PowerSeries ℤ) :
    IsIntegralPowerSeriesRoot (2 ^ r) f ↔
      constantCoeff f = 1 ∧ ∃ g : PowerSeries ℤ, constantCoeff g = 1 ∧
        ∀ i, (2 : ℤ) ^ (r + 1) ∣ coeff i (f - g ^ (2 ^ r)) := by
  constructor
  · rintro ⟨hf, g, hg, rfl⟩
    exact ⟨hf, g, hg, fun i => by simp⟩
  · rintro ⟨hf, g, hg, hmod⟩
    exact power_of_two_root_of_coeff_congruence r f g hf hg hmod

/-- Exact coefficient formula for `(1 + X ^ d) ^ N` when `d ≥ 1`. -/
theorem coeff_one_add_X_pow_pow {d : ℕ} (hd : 1 ≤ d) (N w : ℕ) :
    coeff w (((1 : PowerSeries ℤ) + X ^ d) ^ N) =
      if d ∣ w then (N.choose (w / d) : ℤ) else 0 := by
  have hbin : ((1 : PowerSeries ℤ) + X ^ d) ^ N =
      ∑ k ∈ Finset.range (N + 1), C (N.choose k : ℤ) * X ^ (d * k) := by
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro k _
    rw [one_pow, mul_one, ← pow_mul, mul_comm, map_natCast]
  rw [hbin, map_sum]
  simp_rw [coeff_C_mul, coeff_X_pow]
  by_cases hdw : d ∣ w
  · rw [ite_eq_left hdw]
    have hw : d * (w / d) = w := Nat.mul_div_cancel' hdw
    by_cases hle : w / d ≤ N
    · rw [Finset.sum_eq_single (w / d)]
      · rw [ite_eq_left hw.symm, mul_one]
      · intro k _ hne
        have hneq : w ≠ d * k := fun h => hne (by
          rw [h, Nat.mul_div_cancel_left k (by omega)])
        rw [ite_eq_right hneq, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
    · have hgt : N < w / d := Nat.lt_of_not_ge hle
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]
      apply Finset.sum_eq_zero
      intro k hk
      have hklt : k < w / d := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hgt
      have hneq : w ≠ d * k := by
        intro h
        have : w / d = k := by rw [h, Nat.mul_div_cancel_left k (by omega)]
        omega
      rw [ite_eq_right hneq, mul_zero]
  · rw [ite_eq_right hdw]
    apply Finset.sum_eq_zero
    intro k _
    have hneq : w ≠ d * k := fun h => hdw ⟨k, h⟩
    rw [ite_eq_right hneq, mul_zero]

end HeningerRainsSloane
