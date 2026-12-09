import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The power-of-two case of the integral formal root criterion. -/

namespace BCHWeightRoots

open PowerSeries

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

/-- An integral series congruent to one modulo the critical power of two
is an integral power, with root congruent to one modulo two. -/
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

/-- The divisibility hypothesis is a congruence in the integral power-series
ring. An integral power series of constant coefficient one has an integral
root whenever it agrees with an integral power modulo the critical modulus. -/
theorem power_of_two_root_of_congruence (r : ℕ) (f g : PowerSeries ℤ)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hm : (2 : PowerSeries ℤ) ^ (r + 1) ∣ f - g ^ (2 ^ r)) :
    ∃ v : PowerSeries ℤ, constantCoeff v = 1 ∧ v ^ (2 ^ r) = f := by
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
  obtain ⟨v, hv, e⟩ := power_of_two_root_near_one r (u * a) (by simp [ha0])
  refine ⟨g * (1 + 2 * v), by simp [hg, hv], ?_⟩
  rw [mul_pow, e, mul_add, mul_one]
  calc
    _ = g ^ (2 ^ r) + (2 : PowerSeries ℤ) ^ (r + 1) * (g ^ (2 ^ r) * u) * a := by
      ring
    _ = f := by rw [hgu, mul_one, ← ha]; ring

/-- The divisibility hypothesis can equivalently be supplied coefficientwise. -/
theorem power_of_two_root_of_coeff_congruence (r : ℕ) (f g : PowerSeries ℤ)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hm : ∀ i, (2 : ℤ) ^ (r + 1) ∣ coeff i (f - g ^ (2 ^ r))) :
    ∃ v : PowerSeries ℤ, constantCoeff v = 1 ∧ v ^ (2 ^ r) = f := by
  apply power_of_two_root_of_congruence r f g hf hg
  choose a ha using hm
  refine ⟨mk a, ?_⟩
  ext i
  have hC : C (2 : ℤ) = 2 := by
    change C ((1 : ℤ) + 1) = 2
    rw [map_add, map_one]
    exact one_add_one_eq_two
  rw [← hC, ← map_pow, coeff_C_mul, coeff_mk, ← ha i]

#print axioms power_of_two_root_near_one
#print axioms power_of_two_root_of_coeff_congruence

end BCHWeightRoots
