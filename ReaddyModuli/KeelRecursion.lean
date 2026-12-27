module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Tactic

@[expose] public section

namespace ReaddyModuli

open Finset PowerSeries

/-- Symmetrized Keel recursion (Eq. 1): `alpha i j = dim H^{2i}(Mbar_{0, i+j+3})`.
    Well-founded recursion on `i + j` matching Readdy (2011) Theorem 2.2, Eq. (2.3). -/
def alphaAux : ℕ → ℕ → ℕ → ℚ
  | 0, _, _ => 1
  | _ + 1, 0, _ => 1
  | _ + 1, _ + 1, 0 => 1
  | n + 1, i + 1, j + 1 =>
    alphaAux n (i + 1) j + alphaAux n i (j + 1) +
      (1 / 2 : ℚ) * ∑ p : Fin (i + 1), ∑ q : Fin (j + 1),
        ((Nat.choose (i + j + 4) (p.1 + q.1 + 2) : ℚ) * alphaAux n p.1 q.1 *
          alphaAux n (i - p.1) (j - q.1))

def alpha (i j : ℕ) : ℚ := alphaAux (i + j) i j

private theorem alphaAux_eq_of_le :
    ∀ n m i j : ℕ, i + j ≤ n → i + j ≤ m → alphaAux n i j = alphaAux m i j
  | 0, m, i, j, hn, _ => by
      have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi; subst hj
      cases m <;> rfl
  | n + 1, 0, i, j, _, hm => by
      have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi; subst hj
      rfl
  | _ + 1, _ + 1, 0, _, _, _ => rfl
  | _ + 1, _ + 1, _ + 1, 0, _, _ => rfl
  | n + 1, m + 1, i + 1, j + 1, hn, hm => by
      simp only [alphaAux]
      rw [alphaAux_eq_of_le n m (i + 1) j (by omega) (by omega),
          alphaAux_eq_of_le n m i (j + 1) (by omega) (by omega)]
      congr 2
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [alphaAux_eq_of_le n m p.1 q.1 (by omega) (by omega),
          alphaAux_eq_of_le n m (i - p.1) (j - q.1) (by omega) (by omega)]

@[simp]
theorem alpha_zero_left (j : ℕ) : alpha 0 j = 1 := by
  unfold alpha; cases j <;> rfl

@[simp]
theorem alpha_zero_right (i : ℕ) : alpha i 0 = 1 := by
  unfold alpha; cases i <;> rfl

/-- Verbatim Keel recursion equation with `Finset.range` sums. -/
theorem alpha_succ_succ (i j : ℕ) :
    alpha (i + 1) (j + 1) =
      alpha (i + 1) j + alpha i (j + 1) +
        (1 / 2 : ℚ) * ∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1),
          ((Nat.choose (i + j + 4) (p + q + 2) : ℚ) * alpha p q * alpha (i - p) (j - q)) := by
  have hunf : alpha (i + 1) (j + 1) =
      alpha (i + 1) j + alpha i (j + 1) +
        (1 / 2 : ℚ) * ∑ p : Fin (i + 1), ∑ q : Fin (j + 1),
          ((Nat.choose (i + j + 4) (p.1 + q.1 + 2) : ℚ) * alpha p.1 q.1 *
            alpha (i - p.1) (j - q.1)) := by
    unfold alpha
    rw [show i + 1 + (j + 1) = (i + j + 1) + 1 by omega, alphaAux]
    rw [alphaAux_eq_of_le (i + j + 1) (i + 1 + j) (i + 1) j (by omega) (by omega),
        alphaAux_eq_of_le (i + j + 1) (i + (j + 1)) i (j + 1) (by omega) (by omega)]
    congr 2
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [alphaAux_eq_of_le (i + j + 1) (p.1 + q.1) p.1 q.1 (by omega) le_rfl,
        alphaAux_eq_of_le (i + j + 1) ((i - p.1) + (j - q.1)) (i - p.1) (j - q.1) (by omega) le_rfl]
  rw [hunf]
  congr 2
  calc
    ∑ p : Fin (i + 1), ∑ q : Fin (j + 1),
        ((Nat.choose (i + j + 4) (p.1 + q.1 + 2) : ℚ) * alpha p.1 q.1 *
          alpha (i - p.1) (j - q.1))
      = ∑ p : Fin (i + 1), ∑ q ∈ range (j + 1),
          ((Nat.choose (i + j + 4) (p.1 + q + 2) : ℚ) * alpha p.1 q *
            alpha (i - p.1) (j - q)) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        exact Fin.sum_univ_eq_sum_range
          (fun q => (Nat.choose (i + j + 4) (p.1 + q + 2) : ℚ) * alpha p.1 q *
            alpha (i - p.1) (j - q)) (j + 1)
    _ = ∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1),
          ((Nat.choose (i + j + 4) (p + q + 2) : ℚ) * alpha p q * alpha (i - p) (j - q)) :=
        Fin.sum_univ_eq_sum_range
          (fun p => ∑ q ∈ range (j + 1),
            (Nat.choose (i + j + 4) (p + q + 2) : ℚ) * alpha p q * alpha (i - p) (j - q))
          (i + 1)

/-- Diagonal exponential generating function `f_j(x) = ∑_{i ≥ 0} alpha(i, j) x^{i+2}/(i+2)!`. -/
noncomputable def fSeries (j : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    match n with
    | 0 => 0
    | 1 => 0
    | i + 2 => alpha i j / ((i + 2).factorial : ℚ)

@[simp]
theorem coeff_fSeries_zero (j : ℕ) : PowerSeries.coeff 0 (fSeries j) = 0 := by
  simp [fSeries]

@[simp]
theorem coeff_fSeries_one (j : ℕ) : PowerSeries.coeff 1 (fSeries j) = 0 := by
  simp [fSeries]

@[simp]
theorem coeff_fSeries_add_two (i j : ℕ) :
    PowerSeries.coeff (i + 2) (fSeries j) = alpha i j / ((i + 2).factorial : ℚ) := by
  simp [fSeries]

/-- Formal zero-constant integration operator `I(h)(x) = ∫_0^x h(y) dy` on `ℚ[[x]]`. -/
noncomputable def psInt (h : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    match n with
    | 0 => 0
    | m + 1 => PowerSeries.coeff m h / ((m + 1 : ℕ) : ℚ)

@[simp]
theorem coeff_psInt_zero (h : PowerSeries ℚ) : PowerSeries.coeff 0 (psInt h) = 0 := by
  simp [psInt]

@[simp]
theorem constantCoeff_psInt (h : PowerSeries ℚ) : PowerSeries.constantCoeff (psInt h) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_psInt_zero h

@[simp]
theorem coeff_psInt_succ (h : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff (m + 1) (psInt h) = PowerSeries.coeff m h / ((m + 1 : ℕ) : ℚ) := by
  simp [psInt]

theorem psInt_add (h₁ h₂ : PowerSeries ℚ) : psInt (h₁ + h₂) = psInt h₁ + psInt h₂ := by
  ext n
  cases n with
  | zero => simp
  | succ m => simp [add_div]

theorem psInt_smul (c : ℚ) (h : PowerSeries ℚ) : psInt (c • h) = c • psInt h := by
  ext n
  cases n with
  | zero => simp
  | succ m => simp [mul_div_assoc]

@[simp]
theorem derivative_psInt (h : PowerSeries ℚ) : PowerSeries.derivative (psInt h) = h := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_psInt_succ]
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

theorem psInt_derivative {h : PowerSeries ℚ} (h0 : PowerSeries.constantCoeff h = 0) :
    psInt (PowerSeries.derivative h) = h := by
  ext n
  cases n with
  | zero =>
    rw [coeff_psInt_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  | succ m =>
    rw [coeff_psInt_succ, PowerSeries.coeff_derivative]
    have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp

/-- Iterated integral coefficients of `fSeries j`:
    `[x^n] I^k(f_j) = alpha(n - k - 2, j) / n!` for `n ≥ k + 2`, and `0` otherwise. -/
theorem coeff_iterate_psInt_fSeries (k j n : ℕ) :
    PowerSeries.coeff n (psInt^[k] (fSeries j)) =
      if n < k + 2 then 0 else alpha (n - k - 2) j / (n.factorial : ℚ) := by
  induction k generalizing n with
  | zero =>
    match n with
    | 0 => simp
    | 1 => simp
    | i + 2 =>
      have hlt : ¬ (i + 2 < 0 + 2) := by omega
      simp [hlt]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases n with
    | zero =>
      simp
    | succ m =>
      rw [coeff_psInt_succ, ih m]
      by_cases hm : m < k + 2
      · have hm' : m + 1 < k + 1 + 2 := by omega
        simp [hm, hm']
      · have hm' : ¬ (m + 1 < k + 1 + 2) := by omega
        have hsub : m + 1 - (k + 1) - 2 = m - k - 2 := by omega
        simp only [hm, hm', ↓reduceIte, hsub]
        rw [Nat.factorial_succ, Nat.cast_mul, div_div, mul_comm ((m + 1 : ℕ) : ℚ)]

/-- Iterated integral series `g_j(x) := I^j(f_j)(x)`. -/
noncomputable def gSeries (j : ℕ) : PowerSeries ℚ :=
  psInt^[j] (fSeries j)

theorem coeff_gSeries (j n : ℕ) :
    PowerSeries.coeff n (gSeries j) =
      if n < j + 2 then 0 else alpha (n - j - 2) j / (n.factorial : ℚ) :=
  coeff_iterate_psInt_fSeries j j n

@[simp]
theorem constantCoeff_gSeries (j : ℕ) : PowerSeries.constantCoeff (gSeries j) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_gSeries]
  simp

theorem coeff_gSeries_add_two (i j : ℕ) :
    PowerSeries.coeff (i + j + 2) (gSeries j) = alpha i j / ((i + j + 2).factorial : ℚ) := by
  rw [coeff_gSeries]
  have hlt : ¬ (i + j + 2 < j + 2) := by omega
  have hsub : i + j + 2 - j - 2 = i := by omega
  simp [hlt, hsub]

/-- Convolution of two `gSeries` terms in the quadratic sum of Readdy's Lemma 2.3. -/
private theorem coeff_mul_gSeries_eq (j q n : ℕ) (hq : q ≤ j) :
    PowerSeries.coeff n (gSeries q * gSeries (j - q)) =
      if n < j + 4 then 0
      else
        (∑ p ∈ range (n - j - 3),
          ((Nat.choose n (p + q + 2) : ℚ) * alpha p q * alpha (n - j - 4 - p) (j - q))) /
        (n.factorial : ℚ) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  split_ifs with h
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [coeff_gSeries, coeff_gSeries]
    by_cases ha : a < q + 2
    · simp [ha]
    · have hb : n - a < j - q + 2 := by omega
      simp [hb]
  · set i := n - j - 4
    have hn : n = i + j + 4 := by omega
    have hi : n - j - 3 = i + 1 := by omega
    rw [hi, Finset.sum_div]
    have hsub : Finset.Icc (q + 2) (i + q + 2) ⊆ range (n + 1) := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun a _ => a - (q + 2)) ?_ ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_Icc] at ha
        rw [Finset.mem_range]
        omega
      · intro a₁ ha₁ a₂ ha₂ heq
        rw [Finset.mem_Icc] at ha₁ ha₂
        omega
      · intro p hp
        rw [Finset.mem_range] at hp
        exact ⟨p + (q + 2), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a ha
        rw [Finset.mem_Icc] at ha
        set p := a - (q + 2)
        have ha_eq : a = p + q + 2 := by omega
        have hb_eq : n - a = (i - p) + (j - q) + 2 := by omega
        have ha_not : ¬ (a < q + 2) := by omega
        have hb_not : ¬ (n - a < j - q + 2) := by omega
        have hpa : a - q - 2 = p := by omega
        have hpb : n - a - (j - q) - 2 = i - p := by omega
        rw [coeff_gSeries, coeff_gSeries, ite_eq_right ha_not, ite_eq_right hb_not, hpa, hpb]
        have hle : p + q + 2 ≤ n := by omega
        have hfac : (Nat.choose n (p + q + 2) : ℚ) * ((p + q + 2).factorial : ℚ) *
            ((n - (p + q + 2)).factorial : ℚ) = (n.factorial : ℚ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
        have hfac1 : ((p + q + 2).factorial : ℚ) ≠ 0 := by positivity
        have hfac2 : ((n - a).factorial : ℚ) ≠ 0 := by positivity
        have hfac3 : (n.factorial : ℚ) ≠ 0 := by positivity
        rw [← ha_eq] at hfac ⊢
        field_simp [hfac1, hfac2, hfac3]
        linear_combination (alpha p q * alpha (i - p) (j - q)) * hfac.symm
    · intro a _ hnot
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
      rw [coeff_gSeries, coeff_gSeries]
      rcases hnot with h1 | h2
      · simp [h1]
      · have hb : n - a < j - q + 2 := by omega
        simp [hb]

/-- Readdy Lemma 2.3 (Eq. 3): iterated integral operator recurrence for `f_j`. -/
theorem readdy_lemma23 (j : ℕ) :
    psInt^[j + 1] (fSeries (j + 1)) =
      psInt^[j + 2] (fSeries (j + 1)) + psInt^[j + 1] (fSeries j) +
        (1 / 2 : ℚ) • ∑ q ∈ range (j + 1),
          psInt^[q] (fSeries q) * psInt^[j - q] (fSeries (j - q)) := by
  ext n
  simp only [map_add, map_smul, map_sum, smul_eq_mul]
  change PowerSeries.coeff n (psInt^[j + 1] (fSeries (j + 1))) =
    PowerSeries.coeff n (psInt^[j + 2] (fSeries (j + 1))) +
      PowerSeries.coeff n (psInt^[j + 1] (fSeries j)) +
      (1 / 2 : ℚ) * ∑ q ∈ range (j + 1), PowerSeries.coeff n (gSeries q * gSeries (j - q))
  rw [coeff_iterate_psInt_fSeries, coeff_iterate_psInt_fSeries, coeff_iterate_psInt_fSeries]
  by_cases h1 : n < j + 3
  · have h2 : n < j + 4 := by omega
    have hsum : ∑ q ∈ range (j + 1), PowerSeries.coeff n (gSeries q * gSeries (j - q)) = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [coeff_mul_gSeries_eq j q n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)), ite_eq_left h2]
    simp [h1, h2, hsum]
  · by_cases h2 : n < j + 4
    · have hn : n = j + 3 := by omega
      subst hn
      have hsum : ∑ q ∈ range (j + 1), PowerSeries.coeff (j + 3) (gSeries q * gSeries (j - q)) = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        rw [coeff_mul_gSeries_eq j q (j + 3) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]
        simp
      have hlt2 : j + 3 < j + 2 + 2 := by omega
      simp [hlt2, hsum]
    · set i := n - j - 4
      have hn : n = i + j + 4 := by omega
      have hnot1 : ¬ (n < j + 1 + 2) := by omega
      have hnot2 : ¬ (n < j + 2 + 2) := by omega
      have hsub1 : n - (j + 1) - 2 = i + 1 := by omega
      have hsub2 : n - (j + 2) - 2 = i := by omega
      rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot1, hsub1, hsub2]
      have hsum :
          ∑ q ∈ range (j + 1), PowerSeries.coeff n (gSeries q * gSeries (j - q)) =
            (∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1),
              ((Nat.choose (i + j + 4) (p + q + 2) : ℚ) * alpha p q *
                alpha (i - p) (j - q))) / (n.factorial : ℚ) := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [coeff_mul_gSeries_eq j q n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)), ite_eq_right h2]
        have hi : n - j - 3 = i + 1 := by omega
        rw [hi]
        congr 1
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [hn]
          have hsub : i + j + 4 - j - 4 - p = i - p := by omega
          rw [hsub]
      rw [hsum, alpha_succ_succ i j]
      ring

end ReaddyModuli
