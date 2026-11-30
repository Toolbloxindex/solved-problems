/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import FirstDiscovery
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RepeatedTableaux
open PowerSeries Finset

/-- Finite expressions in divided powers times ordinary exponentials. -/
inductive ExpFormula
  | term (rate degree : ℕ)
  | difference (left right : ExpFormula) (scale : ℚ)

namespace ExpFormula

/-- Exponential coefficient, before dividing by the factorial of the label count. -/
def weight (b k n : ℕ) : ℚ := (n.choose k : ℚ) * (b : ℚ)^(n-k)

def value : ExpFormula → ℕ → ℚ
  | .term b k, n => weight b k n
  | .difference u v c, n => c * (u.value n - v.value n)

noncomputable def series : ExpFormula → PowerSeries ℚ
  | .term b k => C (1 / (k.factorial : ℚ)) * (X^k * rescale (b : ℚ) (exp ℚ))
  | .difference u v c => C c * (u.series - v.series)

/-- Solve one discovery step on a single term. At coincident rates the divided-power degree rises. -/
def integrateTerm (a b : ℕ) : ℕ → ExpFormula
  | 0 => if a = b then .term b 1
    else .difference (.term b 0) (.term a 0) ((b : ℚ) - a)⁻¹
  | k + 1 => if a = b then .term b (k+2)
    else .difference (.term b (k+1)) (integrateTerm a b k) ((b : ℚ) - a)⁻¹

def integrate (a : ℕ) : ExpFormula → ExpFormula
  | .term b k => integrateTerm a b k
  | .difference u v c => .difference (integrate a u) (integrate a v) c

private theorem weight_step (b k n : ℕ) : weight b (k+1) (n+1) =
    b * weight b (k+1) n + weight b k n := by
  simp only [weight, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]
  by_cases h : k < n
  · have hp : (b : ℚ)^(n-k) = (b : ℚ)^(n-(k+1))*b := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hp]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k+1)]
    simp

private theorem term_initial (a b k : ℕ) : (integrateTerm a b k).value 0 = 0 := by
  induction k with
  | zero => by_cases h : a = b <;> simp [integrateTerm, h, value, weight]
  | succ k ih => by_cases h : a = b <;> simp [integrateTerm, h, value, weight, ih]

private theorem term_step (a b k n : ℕ) : (integrateTerm a b k).value (n+1) =
    a * (integrateTerm a b k).value n + weight b k n := by
  by_cases h : a = b
  · subst a
    cases k <;> simp [integrateTerm, value, weight_step]
  · have hn : (b : ℚ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
    induction k with
    | zero =>
      simp only [integrateTerm, if_neg h, value, weight, Nat.choose_zero_right, Nat.cast_one,
        Nat.sub_zero, one_mul, pow_succ]
      field_simp
      ring
    | succ k ih =>
      simp only [integrateTerm, if_neg h, value, weight_step, ih]
      field_simp
      ring

theorem initial (a : ℕ) (e : ExpFormula) : (integrate a e).value 0 = 0 := by
  induction e with
  | term b k => exact term_initial .. 
  | difference u v c hu hv => simp [integrate, value, hu, hv]

theorem step (a n : ℕ) (e : ExpFormula) : (integrate a e).value (n+1) =
    a * (integrate a e).value n + e.value n := by
  induction e with
  | term b k => exact term_step ..
  | difference u v c hu hv => simp only [integrate, value, hu, hv]; ring

theorem coeff_series (e : ExpFormula) (n : ℕ) :
    coeff n e.series = e.value n / n.factorial := by
  induction e with
  | term b k =>
    simp only [series, value, weight, coeff_C_mul, coeff_X_pow_mul', coeff_rescale, coeff_exp,
      Algebra.algebraMap_self_apply]
    by_cases h : k ≤ n
    · rw [if_pos h]
      have hc : (n.choose k : ℚ) * k.factorial * (n-k).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
      field_simp
      linear_combination ((b : ℚ)^(n-k)) * hc.symm
    · simp [h, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]
  | difference u v c hu hv =>
    simp only [series, value, coeff_C_mul, map_sub, hu, hv]
    ring

private theorem ordinary_integrate (a : ℕ) (e : ExpFormula) :
    mk (integrate a e).value = (X * repeatSeries a) * mk e.value := by
  let Z := mk (integrate a e).value
  have hs : Z = X * (C (a : ℚ) * Z + mk e.value) := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [Z, coeff_zero_eq_constantCoeff, initial]
    | succ n => simp only [Z, coeff_succ_X_mul, map_add, coeff_C_mul, coeff_mk, step]
  have hr : (1 - X * C (a : ℚ)) * Z = X * mk e.value := by
    rw [sub_mul, one_mul, mul_assoc, sub_eq_iff_eq_add]
    simpa [mul_add, add_comm] using hs
  change Z = _
  calc
    Z = ((1 - X * C (a : ℚ)) * repeatSeries a) * Z := by rw [repeatSeries_inverse, one_mul]
    _ = repeatSeries a * ((1 - X * C (a : ℚ)) * Z) := by ac_rfl
    _ = _ := by rw [hr]; ac_rfl

end ExpFormula

variable {α : Type*} [DecidableEq α] [PartialOrder α] [Fintype α]

noncomputable def discoveryFormula : List α → ExpFormula
  | [] => .term 0 0
  | x :: l => ExpFormula.integrate (corners (x :: l).toFinset).card (discoveryFormula l)

private theorem discovery_value (l : List α) :
    discoveryTerm l = mk (discoveryFormula l).value := by
  induction l with
  | nil =>
    apply PowerSeries.ext
    intro n
    cases n <;> simp [discoveryTerm, discoveryFormula, ExpFormula.value, ExpFormula.weight, coeff_one]
  | cons x l ih =>
    simp only [discoveryFormula, ExpFormula.ordinary_integrate, discoveryTerm, ih]

/-- A finite exponential-polynomial formula for Dal Zovo's equation (6), coefficient by coefficient. -/
theorem exponentialSeries_first_discovery (s : Finset α) :
    (mk fun n => (count s n : ℚ) / n.factorial) =
      ∑ l ∈ extensions s, (discoveryFormula l).series := by
  apply PowerSeries.ext
  intro n
  have hc := congrArg (coeff (R := ℚ) n) (ordinarySeries_first_discovery s)
  simp only [ordinarySeries, coeff_mk, map_sum, discovery_value] at hc
  simp only [coeff_mk, map_sum, ExpFormula.coeff_series, hc, div_eq_mul_inv, Finset.sum_mul]

end RepeatedTableaux

#print axioms RepeatedTableaux.exponentialSeries_first_discovery
