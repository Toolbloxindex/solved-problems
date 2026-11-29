import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

-- Credit: @Toolbloxindex
-- Repeated irreducible factors are allowed by the question. A root modulo
-- p of X²+1 is a root modulo p^k of its k-th power, with an absolute lift below p.
open Polynomial
namespace SmallRoots

/-- The least absolute value of an integral root modulo q, when one exists. -/
def IsLeastRootSize (f : Polynomial ℤ) (q r : ℕ) : Prop :=
  IsLeast {k : ℕ | ∃ z : ℤ, z.natAbs = k ∧ (q : ℤ) ∣ f.eval z} r



/-- A fixed integer polynomial whose sole quadratic factor has multiplicity k. -/
noncomputable def powerPolynomial (k : ℕ) : Polynomial ℤ := (X ^ 2 + 1) ^ k

theorem powerPolynomial_no_rational_root (k : ℕ) (x : ℚ) :
    (powerPolynomial k).eval₂ (Int.castRingHom ℚ) x ≠ 0 := by
  simp only [powerPolynomial, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one]
  positivity

private theorem prime_root (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B + 9 < p ∧ ∃ s < p, p ∣ s ^ 2 + 1 := by
  let t := (B + 9).factorial
  have ht : 0 < t := Nat.factorial_pos _
  let p := (t ^ 2 + 1).minFac
  have hp : p.Prime := Nat.minFac_prime (by nlinarith)
  have hdiv : p ∣ t ^ 2 + 1 := Nat.minFac_dvd _
  have hbig : B + 9 < p := by
    by_contra! hb
    have hpt : p ∣ t := Nat.dvd_factorial hp.pos hb
    have hpow : p ∣ t ^ 2 := dvd_trans hpt (dvd_pow_self _ (by decide : 2 ≠ 0))
    have hone : p ∣ 1 := (Nat.dvd_add_iff_right hpow).mpr hdiv
    exact hp.not_dvd_one hone
  have hmod := ((Nat.mod_modEq t p).pow 2).add (Nat.ModEq.refl 1)
  exact ⟨p, hp, hbig, t % p, Nat.mod_lt _ hp.pos,
    Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))⟩

/-- Arbitrarily large prime powers achieve exponent at least k for this fixed polynomial. -/
theorem infinitely_many_large_ratios (k : ℕ) (hk : 1 < k) : Set.Infinite {q : ℕ |
    (∃ p e : ℕ, p.Prime ∧ 1 < e ∧ q = p ^ e) ∧
    ∃ r : ℕ, 1 < r ∧ IsLeastRootSize (powerPolynomial k) q r ∧
      (k : ℝ) ≤ Real.log q / Real.log r} := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p, hp, hbig, s, hsp, hs⟩ := prime_root B
  have hpp : 1 < p := hp.one_lt
  have hself : p ≤ p ^ k := Nat.le_of_dvd (by positivity) (dvd_pow_self _ (by omega : k ≠ 0))
  have hq : B < p ^ k := by omega
  let P := fun r : ℕ => ∃ z : ℤ, z.natAbs = r ∧ ((p ^ k : ℕ) : ℤ) ∣ (powerPolynomial k).eval z
  have hs' : P s := by
    refine ⟨(s : ℤ), by simp, ?_⟩
    have h := pow_dvd_pow_of_dvd hs k
    simpa [powerPolynomial] using (Int.natCast_dvd_natCast.mpr h)
  have hex : ∃ r, P r := ⟨s, hs'⟩
  let r := Nat.find hex
  have hmin : IsLeastRootSize (powerPolynomial k) (p^k) r :=
    ⟨Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩
  have hrs : r ≤ s := Nat.find_min' hex hs'
  have hrgt : 1 < r := by
    by_contra! hsmall
    obtain ⟨z,hz,hd⟩ := hmin.1
    have hzsmall : z.natAbs ≤ 1 := hz ▸ hsmall
    have hcases : z = 0 ∨ z = 1 ∨ z = -1 := by
      cases z <;> simp_all <;> omega
    have hlarge : (2 : ℤ) ^ k < (p : ℤ) ^ k :=
      pow_lt_pow_left₀ (by exact_mod_cast (show 2 < p by omega)) (by norm_num) (by omega)
    have hpos : (0 : ℤ) < 2 ^ k := by positivity
    rcases hcases with rfl | rfl | rfl
    · simp [powerPolynomial] at hd
      have := Int.le_of_dvd (by decide) hd
      have : (1 : ℤ) ≤ 2 ^ k := by omega
      omega
    all_goals
      norm_num [powerPolynomial] at hd
      have := Int.le_of_dvd hpos hd
      omega
  refine ⟨p ^ k, ⟨⟨p, k, hp, hk, rfl⟩, r, hrgt, hmin, ?_⟩, hq⟩
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hrlog : 0 < Real.log r := Real.log_pos (by exact_mod_cast hrgt)
  have hle : Real.log r ≤ Real.log p := Real.log_le_log hrpos (by exact_mod_cast (show r ≤ p by omega))
  apply (le_div_iff₀ hrlog).2
  rw [Nat.cast_pow, Real.log_pow]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- No finite absolute upper bound works uniformly for every fixed polynomial.
The polynomial may depend on the proposed bound. -/
theorem no_uniform_bound (C : ℝ) :
    ∃ f : Polynomial ℤ, (∀ x : ℚ, f.eval₂ (Int.castRingHom ℚ) x ≠ 0) ∧
      Set.Infinite {q : ℕ | (∃ p e : ℕ, p.Prime ∧ 1 < e ∧ q = p ^ e) ∧
        ∃ r : ℕ, 1 < r ∧ IsLeastRootSize f q r ∧ C < Real.log q / Real.log r} := by
  obtain ⟨m : ℕ, hm⟩ := exists_nat_gt C
  let k := m + 2
  have hk : 1 < k := by omega
  have hC : C < (k : ℝ) := lt_trans hm (by exact_mod_cast (show m < k by omega))
  refine ⟨powerPolynomial k, powerPolynomial_no_rational_root k, (infinitely_many_large_ratios k hk).mono ?_⟩
  rintro q ⟨hmod, r, hr, hmin, hlog⟩
  exact ⟨hmod, r, hr, hmin, hC.trans_le hlog⟩

end SmallRoots
