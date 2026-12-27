module

public import SkewMergedLIS.Enumeration
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Basic.Real.Basic

/-!
# Hypergeometric Normalization, Correction Bounds, and Strict Log-Concavity (Theorem 1.2)

This module proves:
1. Exact binomial representation of `markedCount (a + b + 1) (a + 1)` via an elementary
   factorial-Vandermonde induction (avoiding formal power series overhead).
2. Proposition 3.1 (`skewMergedLisCount_normalized`):
   `s_{a + b, a} = (C(a + b, a)^2 / (a + b)) * (a - δ_{a, b})`, where `δ_{a, b}` is the
   hypergeometric expectation `∑_{t=1}^{min(a,b)} p_t * t / (2t - 1)`.
3. Lemma 3.2 (`deltaCorr_nonneg`, `deltaCorr_le_one`, `deltaCorr_le_five_sixths`):
   `0 ≤ δ_{a, b} ≤ 1` universally and `δ_{a, b} ≤ 5/6` whenever `a ≥ 2` and `b ≥ 5`.
4. **Theorem 1.2** (`strict_log_concave`, settling Conjecture 3.3 of Bona, Lackner, and Sagan
   2017 in strict form): for every `n ≥ 1` and `2 ≤ k ≤ n - 1`,
   `skewMergedLisCount n (k - 1) * skewMergedLisCount n (k + 1) < skewMergedLisCount n k ^ 2`.
-/

@[expose] public section

namespace SkewMergedLIS

open Finset

private lemma choose_mul_add_one (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  by_cases hkn : k ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkn)
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub] at h2
    have hpos : 0 < k.factorial * (n - k).factorial :=
      mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (n + 1) * n.choose k * (k.factorial * (n - k).factorial)
        = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by ring
      _ = (n + 1) * n.factorial := by rw [h1]
      _ = (n + 1).factorial := (Nat.factorial_succ n).symm
      _ = (n + 1).choose (k + 1) * (k + 1).factorial * (n - k).factorial := h2.symm
      _ = (n + 1).choose (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := by
            rw [Nat.factorial_succ]
      _ = (n + 1).choose (k + 1) * (k + 1) * (k.factorial * (n - k).factorial) := by ring
  · have hlt1 : n < k := by omega
    have hlt2 : n + 1 < k + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
    simp

private lemma choose_succ_mul (n k : ℕ) (hk : k ≤ n) :
    n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := by
  by_cases hlt : k + 1 ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial hk
    have h2 := Nat.choose_mul_factorial_mul_factorial hlt
    have hpos : 0 < k.factorial * (n - (k + 1)).factorial :=
      mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hfac : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc n.choose (k + 1) * (k + 1) * (k.factorial * (n - (k + 1)).factorial)
        = n.choose (k + 1) * ((k + 1) * k.factorial) * (n - (k + 1)).factorial := by ring
      _ = n.choose (k + 1) * (k + 1).factorial * (n - (k + 1)).factorial := by
            rw [Nat.factorial_succ]
      _ = n.factorial := h2
      _ = n.choose k * k.factorial * (n - k).factorial := h1.symm
      _ = n.choose k * k.factorial * ((n - k) * (n - (k + 1)).factorial) := by rw [hfac]
      _ = n.choose k * (n - k) * (k.factorial * (n - (k + 1)).factorial) := by ring
  · have heq : k = n := by omega
    subst heq
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.sub_self]
    simp

/-! ## 1. Elementary Vandermonde & Factorial Representation of `markedCount` -/

/-- The `s`-th binomial summand for `z_{a, b} = markedCount (a + b + 1) (a + 1)`. -/
def zTerm (a b s : ℕ) : ℕ :=
  (2 * s).choose s * (a + b + 1).choose (2 * s + 1) * (a + b - 2 * s).choose (a - s)

/-- Closed-form single-sum expression for `markedCount (a + b + 1) (a + 1)`. -/
def zSum (a b : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (min a b + 1), zTerm a b s

/-- Vandermonde convolution in symmetric form:
`∑_{s=0}^{min(a,b)} C(a, s) * C(b, s) = C(a + b, a)`. -/
lemma vandermonde_min (a b : ℕ) :
    ∑ s ∈ Finset.range (min a b + 1), a.choose s * b.choose s = (a + b).choose a := by
  have h1 : ∑ s ∈ Finset.range (min a b + 1), a.choose s * b.choose s =
      ∑ s ∈ Finset.range (a + 1), a.choose s * b.choose s := by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left a b)))
    intro s hs hnot
    simp only [Finset.mem_range, not_lt] at hs hnot
    have hgt : b < s := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]; simp
  rw [h1]
  have h2 : ∑ s ∈ Finset.range (a + 1), a.choose s * b.choose s =
      ∑ p ∈ Finset.antidiagonal a, a.choose p.1 * b.choose p.2 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← Finset.sum_range_reflect (fun s => a.choose s * b.choose s) (a + 1)]
    apply Finset.sum_congr rfl
    intro s hs
    have hsa : s ≤ a := by simp only [Finset.mem_range] at hs; omega
    rw [show a + 1 - 1 - s = a - s by omega, Nat.choose_symm hsa]
  rw [h2, ← Nat.add_choose_eq a b a]

/-- Key factorial identity for `zTerm a b s` when `s ≤ a` and `s ≤ b`:
`zTerm a b s * (2*s + 1) * (a - s)! * (b - s)! * (s!)^2 = (a + b + 1)!`. -/
lemma zTerm_mul_factorials {a b s : ℕ} (hsa : s ≤ a) (hsb : s ≤ b) :
    zTerm a b s * (2 * s + 1) * (a - s).factorial * (b - s).factorial * (s.factorial ^ 2) =
      (a + b + 1).factorial := by
  unfold zTerm
  have h1 : (2 * s).choose s * s.factorial * s.factorial = (2 * s).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show s ≤ 2 * s by omega)
    simpa [show 2 * s - s = s by omega, mul_assoc] using this
  have h2 : (a + b + 1).choose (2 * s + 1) * (2 * s + 1).factorial * (a + b - 2 * s).factorial =
      (a + b + 1).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show 2 * s + 1 ≤ a + b + 1 by omega)
    simpa [show a + b + 1 - (2 * s + 1) = a + b - 2 * s by omega, mul_assoc] using this
  have h3 : (a + b - 2 * s).choose (a - s) * (a - s).factorial * (b - s).factorial =
      (a + b - 2 * s).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show a - s ≤ a + b - 2 * s by omega)
    simpa [show a + b - 2 * s - (a - s) = b - s by omega, mul_assoc] using this
  have hfac_pos : 0 < (2 * s).factorial * (a + b - 2 * s).factorial :=
    mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hfac_pos
  have h2s1 : (2 * s + 1).factorial = (2 * s + 1) * (2 * s).factorial :=
    Nat.factorial_succ (2 * s)
  calc
    (2 * s).choose s * (a + b + 1).choose (2 * s + 1) * (a + b - 2 * s).choose (a - s) *
        (2 * s + 1) * (a - s).factorial * (b - s).factorial * s.factorial ^ 2 *
        ((2 * s).factorial * (a + b - 2 * s).factorial)
      = ((2 * s).choose s * s.factorial * s.factorial) *
        ((a + b + 1).choose (2 * s + 1) * ((2 * s + 1) * (2 * s).factorial) * (a + b - 2 * s).factorial) *
        ((a + b - 2 * s).choose (a - s) * (a - s).factorial * (b - s).factorial) := by ring
    _ = (2 * s).factorial * (a + b + 1).factorial * (a + b - 2 * s).factorial := by
        rw [h1, ← h2s1, h2, h3]
    _ = (a + b + 1).factorial * ((2 * s).factorial * (a + b - 2 * s).factorial) := by ring

/-- Key factorial identity for the Vandermonde summand `C(a + b, a) * C(a, s) * C(b, s)`. -/
lemma vandermonde_term_mul_factorials {a b s : ℕ} (hsa : s ≤ a) (hsb : s ≤ b) :
    (a + b).choose a * a.choose s * b.choose s *
        (a - s).factorial * (b - s).factorial * (s.factorial ^ 2) = (a + b).factorial := by
  have h1 : (a + b).choose a * a.factorial * b.factorial = (a + b).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + b by omega)
    simpa [Nat.add_sub_cancel_left, mul_assoc] using this
  have h2 : a.choose s * s.factorial * (a - s).factorial = a.factorial := by
    simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hsa
  have h3 : b.choose s * s.factorial * (b - s).factorial = b.factorial := by
    simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hsb
  calc
    (a + b).choose a * a.choose s * b.choose s *
        (a - s).factorial * (b - s).factorial * s.factorial ^ 2
      = (a + b).choose a * (a.choose s * s.factorial * (a - s).factorial) *
        (b.choose s * s.factorial * (b - s).factorial) := by ring
    _ = (a + b).choose a * a.factorial * b.factorial := by rw [h2, h3]
    _ = (a + b).factorial := h1

/-- Pascal-type recurrence for `zSum`:
`zSum (a + 1) (b + 1) = C(a + b + 2, a + 1)^2 + zSum a (b + 1) + zSum (a + 1) b`. -/
lemma zSum_rec (a b : ℕ) :
    zSum (a + 1) (b + 1) =
      ((a + b + 2).choose (a + 1)) ^ 2 + zSum a (b + 1) + zSum (a + 1) b := by
  let zFull (u v s : ℕ) : ℕ := if s ≤ u ∧ s ≤ v then zTerm u v s else 0
  have hz_eq : ∀ u v m, min u v ≤ m →
      zSum u v = ∑ s ∈ Finset.range (m + 1), zFull u v s := by
    intro u v m hm
    unfold zSum
    have hcongr : ∑ s ∈ Finset.range (min u v + 1), zTerm u v s =
        ∑ s ∈ Finset.range (min u v + 1), zFull u v s :=
      Finset.sum_congr rfl fun s hs => by
        have : s ≤ min u v := by simp only [Finset.mem_range] at hs; omega
        dsimp only [zFull]
        rw [ite_eq_left ⟨by omega, by omega⟩]
    rw [hcongr]
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))
    intro s _ hnot
    simp only [Finset.mem_range, not_lt] at hnot
    simp only [zFull, ite_eq_right_iff]
    intro ⟨h1, h2⟩; omega
  have hterm : ∀ s ∈ Finset.range (min (a + 1) (b + 1) + 1),
      zTerm (a + 1) (b + 1) s =
        (a + b + 2).choose (a + 1) * (a + 1).choose s * (b + 1).choose s +
          zFull a (b + 1) s + zFull (a + 1) b s := by
    intro s hs
    have hsmin : s ≤ min (a + 1) (b + 1) := by simp only [Finset.mem_range] at hs; omega
    have hsa : s ≤ a + 1 := le_trans hsmin (min_le_left _ _)
    have hsb : s ≤ b + 1 := le_trans hsmin (min_le_right _ _)
    let D := (2 * s + 1) * (a + 1 - s).factorial * (b + 1 - s).factorial * (s.factorial ^ 2)
    have hDpos : 0 < D := by
      dsimp only [D]
      positivity
    apply Nat.eq_of_mul_eq_mul_right hDpos
    have hLHS : zTerm (a + 1) (b + 1) s * D = (a + b + 3).factorial := by
      have h := zTerm_mul_factorials hsa hsb
      have hsum : a + 1 + (b + 1) + 1 = a + b + 3 := by omega
      rw [hsum] at h
      calc zTerm (a + 1) (b + 1) s * D
          = zTerm (a + 1) (b + 1) s * (2 * s + 1) * (a + 1 - s).factorial *
              (b + 1 - s).factorial * s.factorial ^ 2 := by dsimp only [D]; ring
        _ = (a + b + 3).factorial := h
    have hR1 : (a + b + 2).choose (a + 1) * (a + 1).choose s * (b + 1).choose s * D =
        (2 * s + 1) * (a + b + 2).factorial := by
      have h := vandermonde_term_mul_factorials hsa hsb
      have hsum : a + 1 + (b + 1) = a + b + 2 := by omega
      rw [hsum] at h
      calc (a + b + 2).choose (a + 1) * (a + 1).choose s * (b + 1).choose s * D
          = (2 * s + 1) * ((a + b + 2).choose (a + 1) * (a + 1).choose s * (b + 1).choose s *
              (a + 1 - s).factorial * (b + 1 - s).factorial * s.factorial ^ 2) := by
              dsimp only [D]; ring
        _ = (2 * s + 1) * (a + b + 2).factorial := by rw [h]
    have hR2 : zFull a (b + 1) s * D = (a + 1 - s) * (a + b + 2).factorial := by
      by_cases hsa' : s ≤ a
      · simp only [zFull, hsa', hsb, and_self, ↓reduceIte]
        have h := zTerm_mul_factorials hsa' hsb
        have hsum : a + (b + 1) + 1 = a + b + 2 := by omega
        rw [hsum] at h
        have hfac : (a + 1 - s).factorial = (a + 1 - s) * (a - s).factorial := by
          rw [show a + 1 - s = (a - s) + 1 by omega, Nat.factorial_succ]
        calc zTerm a (b + 1) s * D
            = (a + 1 - s) * (zTerm a (b + 1) s * (2 * s + 1) * (a - s).factorial *
                (b + 1 - s).factorial * s.factorial ^ 2) := by dsimp only [D]; rw [hfac]; ring
          _ = (a + 1 - s) * (a + b + 2).factorial := by rw [h]
      · have heq : a + 1 - s = 0 := by omega
        simp [zFull, hsa', heq]
    have hR3 : zFull (a + 1) b s * D = (b + 1 - s) * (a + b + 2).factorial := by
      by_cases hsb' : s ≤ b
      · simp only [zFull, hsa, hsb', and_self, ↓reduceIte]
        have h := zTerm_mul_factorials hsa hsb'
        have hsum : a + 1 + b + 1 = a + b + 2 := by omega
        rw [hsum] at h
        have hfac : (b + 1 - s).factorial = (b + 1 - s) * (b - s).factorial := by
          rw [show b + 1 - s = (b - s) + 1 by omega, Nat.factorial_succ]
        calc zTerm (a + 1) b s * D
            = (b + 1 - s) * (zTerm (a + 1) b s * (2 * s + 1) * (a + 1 - s).factorial *
                (b - s).factorial * s.factorial ^ 2) := by dsimp only [D]; rw [hfac]; ring
          _ = (b + 1 - s) * (a + b + 2).factorial := by rw [h]
      · have heq : b + 1 - s = 0 := by omega
        simp [zFull, hsb', heq]
    rw [add_mul, add_mul, hLHS, hR1, hR2, hR3, ← add_mul, ← add_mul,
      show 2 * s + 1 + (a + 1 - s) + (b + 1 - s) = a + b + 3 by omega,
      ← Nat.factorial_succ (a + b + 2)]
  calc zSum (a + 1) (b + 1)
      = ∑ s ∈ Finset.range (min (a + 1) (b + 1) + 1),
          ((a + b + 2).choose (a + 1) * (a + 1).choose s * (b + 1).choose s +
            zFull a (b + 1) s + zFull (a + 1) b s) := Finset.sum_congr rfl hterm
    _ = (∑ s ∈ Finset.range (min (a + 1) (b + 1) + 1),
          (a + b + 2).choose (a + 1) * ((a + 1).choose s * (b + 1).choose s)) +
        (∑ s ∈ Finset.range (min (a + 1) (b + 1) + 1), zFull a (b + 1) s) +
        (∑ s ∈ Finset.range (min (a + 1) (b + 1) + 1), zFull (a + 1) b s) := by
        simp only [Finset.sum_add_distrib, mul_assoc]
    _ = ((a + b + 2).choose (a + 1)) ^ 2 + zSum a (b + 1) + zSum (a + 1) b := by
        rw [← Finset.mul_sum, vandermonde_min (a + 1) (b + 1),
          show a + 1 + (b + 1) = a + b + 2 by omega, ← sq,
          ← hz_eq a (b + 1) (min (a + 1) (b + 1)) (by omega),
          ← hz_eq (a + 1) b (min (a + 1) (b + 1)) (by omega)]

/-- Exact identification: `markedCount (a + b + 1) (a + 1) = zSum a b` for all `a, b : ℕ`. -/
theorem markedCount_eq_zSum (a b : ℕ) :
    markedCount (a + b + 1) (a + 1) = zSum a b := by
  -- Induct on s = a + b
  suffices h : ∀ s a b : ℕ, a + b = s → markedCount (a + b + 1) (a + 1) = zSum a b from
    h (a + b) a b rfl
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    have hrec := markedCount_rec 1 1 (by omega) (by omega)
    simp [markedCount, zSum, zTerm] at hrec ⊢
    exact hrec
  | succ s ih =>
    intro a b hab
    cases a with
    | zero =>
      -- markedCount (b + 1) 1 = b + 1 = zSum 0 b
      have hrec := markedCount_rec (b + 1) 1 (by omega) (by omega)
      simp only [zero_add, Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right, one_pow,
        markedCount_eq_zero_of_zero, add_zero] at hrec ⊢
      cases b with
      | zero => omega
      | succ b' =>
        have hprev := ih 0 b' (by omega)
        simp only [zero_add, zSum, Nat.min_eq_left (Nat.zero_le _), Finset.range_one,
          Finset.sum_singleton, zTerm, mul_zero, Nat.choose_zero_right, one_mul, Nat.sub_zero,
          Nat.choose_one_right] at hprev ⊢
        omega
    | succ a' =>
      cases b with
      | zero =>
        have hrec := markedCount_rec (a' + 1 + 1) (a' + 1 + 1) (by omega) (by omega)
        rw [show a' + 1 + 1 - 1 = a' + 1 by omega] at hrec
        rw [markedCount_eq_zero_of_gt (by omega : a' + 1 < a' + 1 + 1)] at hrec
        simp only [Nat.choose_self, one_pow, add_zero] at hrec
        have hprev := ih a' 0 (by omega)
        simp only [add_zero, zSum, Nat.min_eq_right (Nat.zero_le _), zero_add, Finset.range_one,
          Finset.sum_singleton, zTerm, mul_zero, one_mul, Nat.sub_zero,
          Nat.choose_one_right, Nat.choose_self] at hprev ⊢
        omega
      | succ b' =>
        have hrec := markedCount_rec (a' + 1 + (b' + 1) + 1) (a' + 2) (by omega) (by omega)
        have h1 : a' + 1 + (b' + 1) + 1 - 1 = a' + (b' + 1) + 1 := by omega
        have h2 : a' + 1 + (b' + 1) + 1 - 1 = (a' + 1) + b' + 1 := by omega
        have h3 : a' + 2 - 1 = a' + 1 := by omega
        rw [h3] at hrec
        have ih1 := ih a' (b' + 1) (by omega)
        have ih2 := ih (a' + 1) b' (by omega)
        rw [zSum_rec a' b', ← ih1, ← ih2]
        rw [hrec]
        have hc : (a' + 1 + (b' + 1) + 1 - 1) = a' + b' + 2 := by omega
        have hm1 : markedCount (a' + 1 + (b' + 1) + 1 - 1) (a' + 2) =
            markedCount (a' + 1 + b' + 1) (a' + 2) := by rw [h2]
        have hm2 : markedCount (a' + 1 + (b' + 1) + 1 - 1) (a' + 1) =
            markedCount (a' + (b' + 1) + 1) (a' + 1) := by rw [h1]
        rw [hm1, hm2, hc]
        ring

/-! ## 2. Hypergeometric Expectation and Normalized Formula (Proposition 3.1) -/

/-- Hypergeometric probability mass `p_t = C(a, t) C(b, t) / C(a + b, a)`. -/
noncomputable def hypProb (a b t : ℕ) : ℝ :=
  ((a.choose t : ℝ) * (b.choose t : ℝ)) / ((a + b).choose a : ℝ)

/-- Hypergeometric correction term `δ_{a, b} = ∑_{t=1}^{min(a,b)} p_t * t / (2t - 1)`. -/
noncomputable def deltaCorr (a b : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 (min a b), hypProb a b t * ((t : ℝ) / (2 * (t : ℝ) - 1))

lemma choose_add_pos (a b : ℕ) : (0 : ℝ) < ((a + b).choose a : ℝ) := by
  exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)

lemma hypProb_nonneg (a b t : ℕ) : 0 ≤ hypProb a b t := by
  unfold hypProb; positivity

lemma hypProb_sum_eq_one (a b : ℕ) :
    ∑ t ∈ Finset.range (min a b + 1), hypProb a b t = 1 := by
  unfold hypProb
  rw [← Finset.sum_div]
  have hv : (∑ t ∈ Finset.range (min a b + 1), (a.choose t : ℝ) * (b.choose t : ℝ)) =
      ((a + b).choose a : ℝ) := by
    exact_mod_cast vandermonde_min a b
  rw [hv, div_self (ne_of_gt (choose_add_pos a b))]

/-- Hypergeometric mean identity:
`∑_{t=1}^{min(a,b)} t * C(a, t) * C(b, t) = a * C(a + b - 1, b - 1)` for `a, b ≥ 1`. -/
lemma hyp_mean_nat {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∑ t ∈ Finset.Icc 1 (min a b), t * a.choose t * b.choose t =
      a * (a + b - 1).choose (b - 1) := by
  have hterm : ∀ t ∈ Finset.Icc 1 (min a b),
      t * a.choose t * b.choose t = a * ((a - 1).choose (t - 1) * b.choose t) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hmul : a.choose t * t = a * (a - 1).choose (t - 1) := by
      have h1 := choose_mul_add_one (a - 1) (t - 1)
      rw [show a - 1 + 1 = a by omega, show t - 1 + 1 = t by omega] at h1
      linarith
    calc t * a.choose t * b.choose t = (a.choose t * t) * b.choose t := by ring
      _ = a * (a - 1).choose (t - 1) * b.choose t := by rw [hmul]
      _ = a * ((a - 1).choose (t - 1) * b.choose t) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  -- Reindex u = t - 1 over range (min a b), apply Vandermonde to (a - 1) + b = a + b - 1
  have hreindex : ∑ t ∈ Finset.Icc 1 (min a b), (a - 1).choose (t - 1) * b.choose t =
      ∑ u ∈ Finset.range (b), (a - 1).choose u * b.choose (b - 1 - u) := by
    have h1 : ∑ t ∈ Finset.Icc 1 (min a b), (a - 1).choose (t - 1) * b.choose t =
        ∑ u ∈ Finset.range (min a b), (a - 1).choose u * b.choose (u + 1) := by
      refine Finset.sum_nbij' (fun t => t - 1) (fun u => u + 1) ?_ ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
      · intro u hu; simp only [Finset.mem_range] at hu; simp only [Finset.mem_Icc]; omega
      · intro t ht; simp only [Finset.mem_Icc] at ht; omega
      · intro u _; omega
      · intro t ht; simp only [Finset.mem_Icc] at ht; rw [show t - 1 + 1 = t by omega]
    rw [h1]
    have h2 : ∑ u ∈ Finset.range (min a b), (a - 1).choose u * b.choose (u + 1) =
        ∑ u ∈ Finset.range b, (a - 1).choose u * b.choose (u + 1) := by
      apply Finset.sum_subset (Finset.range_mono (min_le_right a b))
      intro u hu hnot
      simp only [Finset.mem_range, not_lt] at hu hnot
      have hgt : a - 1 < u := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]; simp
    rw [h2]
    apply Finset.sum_congr rfl
    intro u hu
    have hub : u + 1 ≤ b := by simp only [Finset.mem_range] at hu; omega
    rw [← Nat.choose_symm hub, show b - (u + 1) = b - 1 - u by omega]
  rw [hreindex]
  have hsum : ∑ u ∈ Finset.range b, (a - 1).choose u * b.choose (b - 1 - u) =
      ∑ p ∈ Finset.antidiagonal (b - 1), (a - 1).choose p.1 * b.choose p.2 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
      show b - 1 + 1 = b by omega]
  rw [hsum, ← Nat.add_choose_eq (a - 1) b (b - 1), show a - 1 + b = a + b - 1 by omega]

lemma hypProb_mean {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∑ t ∈ Finset.Icc 1 (min a b), (t : ℝ) * hypProb a b t =
      ((a : ℝ) * (b : ℝ)) / ((a + b : ℕ) : ℝ) := by
  unfold hypProb
  have h1 : ∑ t ∈ Finset.Icc 1 (min a b), (t : ℝ) * (((a.choose t : ℝ) * (b.choose t : ℝ)) / ((a + b).choose a : ℝ)) =
      (∑ t ∈ Finset.Icc 1 (min a b), ((t * a.choose t * b.choose t : ℕ) : ℝ)) / ((a + b).choose a : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    push_cast; ring
  rw [h1]
  have hm : (∑ t ∈ Finset.Icc 1 (min a b), ((t * a.choose t * b.choose t : ℕ) : ℝ)) =
      (a : ℝ) * ((a + b - 1).choose (b - 1) : ℝ) := by
    exact_mod_cast hyp_mean_nat ha hb
  rw [hm]
  have hbin : ((a + b : ℕ) : ℝ) * ((a + b - 1).choose (b - 1) : ℝ) =
      (b : ℝ) * ((a + b).choose a : ℝ) := by
    have hnat : (a + b) * (a + b - 1).choose (b - 1) = b * (a + b).choose a := by
      have h := choose_mul_add_one (a + b - 1) (b - 1)
      rw [show a + b - 1 + 1 = a + b by omega, show b - 1 + 1 = b by omega] at h
      rw [mul_comm b ((a + b).choose a), ← Nat.choose_symm (Nat.le_add_right a b),
        Nat.add_sub_cancel_left]
      linarith
    exact_mod_cast hnat
  have hch_ne : ((a + b).choose a : ℝ) ≠ 0 := ne_of_gt (choose_add_pos a b)
  have hab_ne : ((a + b : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hch_ne hab_ne]
  linear_combination (a : ℝ) * hbin

/-- Relation between `zTerm (a - 1) (b - 1) (t - 1)` and `hypProb a b t` in `ℕ`. -/
lemma zTerm_mul_eq_choose {a b t : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ht1 : 1 ≤ t)
    (hta : t ≤ a) (htb : t ≤ b) :
    zTerm (a - 1) (b - 1) (t - 1) * (a + b) * (2 * t - 1) =
      t ^ 2 * (a + b).choose a * a.choose t * b.choose t := by
  have h1 := zTerm_mul_factorials (show t - 1 ≤ a - 1 by omega) (show t - 1 ≤ b - 1 by omega)
  have h2 := vandermonde_term_mul_factorials hta htb
  rw [show a - 1 + (b - 1) + 1 = a + b - 1 by omega,
    show 2 * (t - 1) + 1 = 2 * t - 1 by omega,
    show a - 1 - (t - 1) = a - t by omega,
    show b - 1 - (t - 1) = b - t by omega] at h1
  have hfac_t : t.factorial = t * (t - 1).factorial := by
    rw [show t = (t - 1) + 1 by omega, Nat.factorial_succ]; simp
  have hfac_ab : (a + b).factorial = (a + b) * (a + b - 1).factorial := by
    rw [show a + b = (a + b - 1) + 1 by omega, Nat.factorial_succ]; simp
  have hpos : 0 < (a - t).factorial * (b - t).factorial * (t.factorial ^ 2) := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc zTerm (a - 1) (b - 1) (t - 1) * (a + b) * (2 * t - 1) *
        ((a - t).factorial * (b - t).factorial * t.factorial ^ 2)
      = t ^ 2 * (a + b) *
        (zTerm (a - 1) (b - 1) (t - 1) * (2 * t - 1) * (a - t).factorial *
          (b - t).factorial * (t - 1).factorial ^ 2) := by rw [hfac_t]; ring
    _ = t ^ 2 * ((a + b) * (a + b - 1).factorial) := by rw [h1]; ring
    _ = t ^ 2 * (a + b).factorial := by rw [hfac_ab]
    _ = t ^ 2 * ((a + b).choose a * a.choose t * b.choose t *
        (a - t).factorial * (b - t).factorial * t.factorial ^ 2) := by rw [h2]
    _ = t ^ 2 * (a + b).choose a * a.choose t * b.choose t *
        ((a - t).factorial * (b - t).factorial * t.factorial ^ 2) := by ring

/-- **Proposition 3.1 (Normalized hypergeometric formula):**
For all `a ≥ 1` and `b ≥ 0`,
`s_{a + b, a} = (C(a + b, a)^2 / (a + b)) * (a - δ_{a, b})`. -/
theorem skewMergedLisCount_normalized (a b : ℕ) (ha : 1 ≤ a) :
    (skewMergedLisCount (a + b) a : ℝ) =
      (((a + b).choose a : ℝ) ^ 2 / ((a + b : ℕ) : ℝ)) * ((a : ℝ) - deltaCorr a b) := by
  have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
  have hch_pos : (0 : ℝ) < ((a + b).choose a : ℝ) := choose_add_pos a b
  cases b with
  | zero =>
    have h2 := two_coloring_identity a a ha ha le_rfl
    have hch0 : (a - 1).choose a = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hmk0 : markedCount (a - 1) a = 0 := markedCount_eq_zero_of_gt (by omega)
    rw [hch0, hmk0] at h2
    simp only [Nat.choose_self, one_pow, zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] at h2
    have hs1 : skewMergedLisCount a a = 1 := by omega
    have hdel : deltaCorr a 0 = 0 := by simp [deltaCorr]
    simp only [add_zero, hs1, Nat.choose_self, Nat.cast_one, one_pow, hdel, sub_zero]
    field_simp [ne_of_gt (by exact_mod_cast ha : (0 : ℝ) < (a : ℝ))]
  | succ b' =>
    set b := b' + 1
    have hb : 1 ≤ b := Nat.succ_pos b'
    -- Express 2 * markedCount (a + b - 1) a in terms of hypProb
    have hmk_eq : markedCount (a + b - 1) a = zSum (a - 1) (b - 1) := by
      have h := markedCount_eq_zSum (a - 1) (b - 1)
      rwa [show a - 1 + (b - 1) + 1 = a + b - 1 by omega, show a - 1 + 1 = a by omega] at h
    have h2Z : 2 * (markedCount (a + b - 1) a : ℝ) =
        (((a + b).choose a : ℝ) ^ 2 / ((a + b : ℕ) : ℝ)) *
          (((a : ℝ) * (b : ℝ)) / ((a + b : ℕ) : ℝ) + deltaCorr a b) := by
      rw [hmk_eq]
      unfold zSum
      have hreindex : (∑ s ∈ Finset.range (min (a - 1) (b - 1) + 1), (zTerm (a - 1) (b - 1) s : ℝ)) =
          ∑ t ∈ Finset.Icc 1 (min a b), (zTerm (a - 1) (b - 1) (t - 1) : ℝ) := by
        refine Finset.sum_nbij' (fun s => s + 1) (fun t => t - 1) ?_ ?_ ?_ ?_ ?_
        · intro s hs; simp only [Finset.mem_range] at hs; simp only [Finset.mem_Icc]; omega
        · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
        · intro s _; omega
        · intro t ht; simp only [Finset.mem_Icc] at ht; omega
        · intro s _; simp
      rw [Nat.cast_sum, hreindex, Finset.mul_sum]
      have hterm : ∀ t ∈ Finset.Icc 1 (min a b),
          2 * (zTerm (a - 1) (b - 1) (t - 1) : ℝ) =
            (((a + b).choose a : ℝ) ^ 2 / ((a + b : ℕ) : ℝ)) *
              ((t : ℝ) * hypProb a b t + hypProb a b t * ((t : ℝ) / (2 * (t : ℝ) - 1))) := by
        intro t ht
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        have htmin : t ≤ min a b := (Finset.mem_Icc.mp ht).2
        have hnat := zTerm_mul_eq_choose ha hb ht1 (le_trans htmin (min_le_left _ _))
          (le_trans htmin (min_le_right _ _))
        have hcast : (zTerm (a - 1) (b - 1) (t - 1) : ℝ) * ((a + b : ℕ) : ℝ) * (2 * (t : ℝ) - 1) =
            (t : ℝ) ^ 2 * ((a + b).choose a : ℝ) * (a.choose t : ℝ) * (b.choose t : ℝ) := by
          have hc := congrArg (Nat.cast (R := ℝ)) hnat
          push_cast [Nat.cast_sub (show 1 ≤ 2 * t by omega)] at hc ⊢
          linarith
        have h2t1 : (2 * (t : ℝ) - 1) ≠ 0 := by
          have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
          linarith
        unfold hypProb
        field_simp [ne_of_gt hab_pos, ne_of_gt hch_pos, h2t1]
        linear_combination 2 * hcast
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, hypProb_mean ha hb]
      rfl
    -- Express C(a + b - 1, a) = (b / (a + b)) * C(a + b, a)
    have hprev_ch : ((a + b - 1).choose a : ℝ) =
        ((b : ℝ) / ((a + b : ℕ) : ℝ)) * ((a + b).choose a : ℝ) := by
      have hnat : (a + b) * (a + b - 1).choose a = b * (a + b).choose a := by
        have h := choose_mul_add_one (a + b - 1) (b - 1)
        rw [show a + b - 1 + 1 = a + b by omega, show b - 1 + 1 = b by omega] at h
        rw [← Nat.choose_symm (show a ≤ a + b - 1 by omega),
          show a + b - 1 - a = b - 1 by omega,
          ← Nat.choose_symm (Nat.le_add_right a b), Nat.add_sub_cancel_left]
        linarith
      have hcast : ((a + b : ℕ) : ℝ) * ((a + b - 1).choose a : ℝ) =
          (b : ℝ) * ((a + b).choose a : ℝ) := by exact_mod_cast hnat
      field_simp [ne_of_gt hab_pos]
      linarith
    have h2c := two_coloring_identity (a + b) a (by omega) ha (Nat.le_add_right a b)
    have h2c_real : ((a + b).choose a : ℝ) ^ 2 =
        (skewMergedLisCount (a + b) a : ℝ) + ((a + b - 1).choose a : ℝ) ^ 2 +
          2 * (markedCount (a + b - 1) a : ℝ) := by exact_mod_cast h2c
    rw [hprev_ch, h2Z] at h2c_real
    have hab_cast : ((a + b : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) := by push_cast; ring
    have hne : ((a + b : ℕ) : ℝ) ≠ 0 := ne_of_gt hab_pos
    -- Solve for skewMergedLisCount (a + b) a
    have hstep : (skewMergedLisCount (a + b) a : ℝ) =
        ((a + b).choose a : ℝ) ^ 2 -
          (((b : ℝ) / ((a + b : ℕ) : ℝ)) * ((a + b).choose a : ℝ)) ^ 2 -
          (((a + b).choose a : ℝ) ^ 2 / ((a + b : ℕ) : ℝ)) *
            (((a : ℝ) * (b : ℝ)) / ((a + b : ℕ) : ℝ) + deltaCorr a b) := by linarith
    rw [hstep]
    field_simp [hne]
    rw [hab_cast]
    ring

/-! ## 3. Correction Bounds (`Lemma 3.2`) and Algebraic Gap Certificates -/

/-- Exact linear-programming bound on the hypergeometric correction (from `Bounds.lean`). -/
theorem correction_bound (p1 p2 rest correction : ℝ)
    (hrest : 0 ≤ rest) (hmass : p1 + p2 + rest ≤ 1) (horder : p1 ≤ p2)
    (hcorrection : correction ≤ p1 + (2 / 3) * (p2 + rest)) :
    correction ≤ 5 / 6 := by
  linarith

lemma deltaCorr_nonneg (a b : ℕ) : 0 ≤ deltaCorr a b := by
  unfold deltaCorr
  apply Finset.sum_nonneg
  intro t ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
  exact mul_nonneg (hypProb_nonneg a b t) (div_nonneg (by linarith) (by linarith))

lemma deltaCorr_le_one (a b : ℕ) : deltaCorr a b ≤ 1 := by
  unfold deltaCorr
  calc ∑ t ∈ Finset.Icc 1 (min a b), hypProb a b t * ((t : ℝ) / (2 * (t : ℝ) - 1))
      ≤ ∑ t ∈ Finset.Icc 1 (min a b), hypProb a b t := by
        apply Finset.sum_le_sum
        intro t ht
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
        have hfrac : (t : ℝ) / (2 * (t : ℝ) - 1) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        simpa using mul_le_mul_of_nonneg_left hfrac (hypProb_nonneg a b t)
    _ ≤ ∑ t ∈ Finset.range (min a b + 1), hypProb a b t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
        · intro t _ _; exact hypProb_nonneg a b t
    _ = 1 := hypProb_sum_eq_one a b

/-- **Lemma 3.2 (Tight correction bound):** Whenever `a ≥ 2` and `b ≥ 5`, `δ_{a, b} ≤ 5/6`. -/
theorem deltaCorr_le_five_sixths {a b : ℕ} (ha : 2 ≤ a) (hb : 5 ≤ b) :
    deltaCorr a b ≤ 5 / 6 := by
  have hmin2 : 2 ≤ min a b := by omega
  let p1 := hypProb a b 1
  let p2 := hypProb a b 2
  let rest := ∑ t ∈ Finset.Icc 3 (min a b), hypProb a b t
  have hrest : 0 ≤ rest := Finset.sum_nonneg fun t _ => hypProb_nonneg a b t
  have hsplit_Icc : Finset.Icc 1 (min a b) = insert 1 (insert 2 (Finset.Icc 3 (min a b))) := by
    ext t; simp only [Finset.mem_Icc, mem_insert]; omega
  have h1not : (1 : ℕ) ∉ insert 2 (Finset.Icc 3 (min a b)) := by simp
  have h2not : (2 : ℕ) ∉ Finset.Icc 3 (min a b) := by simp
  have hmass : p1 + p2 + rest ≤ 1 := by
    have hsum_Icc : p1 + p2 + rest = ∑ t ∈ Finset.Icc 1 (min a b), hypProb a b t := by
      rw [hsplit_Icc, Finset.sum_insert h1not, Finset.sum_insert h2not]; ring
    rw [hsum_Icc, ← hypProb_sum_eq_one a b]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
    · intro t _ _; exact hypProb_nonneg a b t
  have horder : p1 ≤ p2 := by
    unfold p1 p2 hypProb
    apply div_le_div_of_nonneg_right _ (le_of_lt (choose_add_pos a b))
    -- Show 4 * C(a,1) * C(b,1) ≤ 4 * C(a,2) * C(b,2)
    have hnat : a.choose 1 * b.choose 1 ≤ a.choose 2 * b.choose 2 := by
      have ha2 : 2 * a.choose 2 = a * (a - 1) := by
        rw [Nat.choose_two_right]
        have heven : 2 ∣ a * (a - 1) := Nat.even_mul_pred_self a |>.two_dvd
        exact Nat.mul_div_cancel' heven
      have hb2 : 2 * b.choose 2 = b * (b - 1) := by
        rw [Nat.choose_two_right]
        have heven : 2 ∣ b * (b - 1) := Nat.even_mul_pred_self b |>.two_dvd
        exact Nat.mul_div_cancel' heven
      have h4 : 4 * (a.choose 1 * b.choose 1) ≤ 4 * (a.choose 2 * b.choose 2) := by
        rw [Nat.choose_one_right, Nat.choose_one_right]
        have hprod : 4 * (a.choose 2 * b.choose 2) = (2 * a.choose 2) * (2 * b.choose 2) := by ring
        rw [hprod, ha2, hb2]
        have h1 : 1 ≤ a - 1 := by omega
        have h2 : 4 ≤ b - 1 := by omega
        calc 4 * (a * b) = a * b * (1 * 4) := by ring
          _ ≤ a * b * ((a - 1) * (b - 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
          _ = a * (a - 1) * (b * (b - 1)) := by ring
      omega
    exact_mod_cast hnat
  have hcorr : deltaCorr a b ≤ p1 + (2 / 3) * (p2 + rest) := by
    unfold deltaCorr
    rw [hsplit_Icc, Finset.sum_insert h1not, Finset.sum_insert h2not]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    have ht1 : hypProb a b 1 * ((1 : ℝ) / (2 * (1 : ℝ) - 1)) = p1 := by
      dsimp only [p1]; norm_num
    have ht2 : hypProb a b 2 * ((2 : ℝ) / (2 * (2 : ℝ) - 1)) = (2 / 3) * p2 := by
      dsimp only [p2]; ring
    have hrest_le : ∑ t ∈ Finset.Icc 3 (min a b), hypProb a b t * ((t : ℝ) / (2 * (t : ℝ) - 1)) ≤
        (2 / 3) * rest := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t ht
      have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
      have hfrac : (t : ℝ) / (2 * (t : ℝ) - 1) ≤ 2 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]
        linarith
      calc hypProb a b t * ((t : ℝ) / (2 * (t : ℝ) - 1))
          ≤ hypProb a b t * (2 / 3) := mul_le_mul_of_nonneg_left hfrac (hypProb_nonneg a b t)
        _ = 2 / 3 * hypProb a b t := by ring
    rw [ht1, ht2]
    linarith
  exact correction_bound p1 p2 rest (deltaCorr a b) hrest hmass horder hcorr

private theorem small_gap (a b : ℝ) (ha : 2 ≤ a) (hb : 1 ≤ b) (hb4 : b ≤ 4) :
    (a ^ 2 - 1) * (a * b / ((a + 1) * (b + 1))) ^ 2 < (a - 1) ^ 2 := by
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have hden : 0 < ((a + 1) * (b + 1)) ^ 2 := by positivity
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ hden]
  have ha2 : 0 ≤ a ^ 2 - 4 := by
    nlinarith [mul_nonneg (show 0 ≤ a - 2 by linarith) (show 0 ≤ a + 2 by linarith)]
  have hinner : 0 < (a ^ 2 - 1) * (b + 1) ^ 2 - a ^ 2 * b ^ 2 := by
    calc
      0 < (a ^ 2 - 4) * (2 * b + 1) + b * (6 - b) + 3 := by
        have h₁ := mul_nonneg ha2 (show 0 ≤ 2 * b + 1 by linarith)
        have h₂ := mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ 6 - b by linarith)
        linarith
      _ = _ := by ring
  have ha3 : 0 < a ^ 2 - 1 := by linarith
  have hproduct := mul_pos ha3 hinner
  nlinarith only [hproduct]

private theorem large_gap (a b : ℝ) (ha : 2 ≤ a) (hb : 1 ≤ b) :
    (a ^ 2 - 1) * (a * b / ((a + 1) * (b + 1))) ^ 2 < (a - 5 / 6) ^ 2 := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have ha2 : 0 ≤ a ^ 2 - 1 := by
    nlinarith [mul_nonneg (show 0 ≤ a - 2 by linarith) (show 0 ≤ a + 2 by linarith)]
  have hratio : a * b / ((a + 1) * (b + 1)) ≤ a / (a + 1) := by
    apply (div_le_div_iff₀ (mul_pos ha1 hb1) ha1).2
    have hprod := mul_nonneg ha0 (le_of_lt ha1)
    nlinarith only [hprod]
  calc
    _ ≤ (a ^ 2 - 1) * (a / (a + 1)) ^ 2 := by
      gcongr
    _ < _ := by
      rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (a + 1) ^ 2)]
      have hshift : 0 ≤ a - 2 := by linarith
      have hpoly : 0 < 12 * (a - 2) ^ 3 + 49 * (a - 2) ^ 2 + 42 * (a - 2) + 9 := by positivity
      nlinarith only [hpoly]

/-- The normalized hypergeometric bounds suffice for the exact strict inequality
(from `Bounds.lean`). -/
theorem strict_of_bounds (a b center left right scale : ℝ)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hscale : 0 < scale)
    (hright0 : 0 ≤ right)
    (hleft : left ≤ scale * (a - 1) * (a / (b + 1)) ^ 2)
    (hright : right ≤ scale * (a + 1) * (b / (a + 1)) ^ 2)
    (hcenterSmall : scale * (a - 1) ≤ center)
    (hcenterLarge : 5 ≤ b → scale * (a - 5 / 6) ≤ center)
    (hbCases : b ≤ 4 ∨ 5 ≤ b) : left * right < center ^ 2 := by
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have ha2 : 0 ≤ a - 1 := by linarith
  have ha3 : 0 ≤ a - 5 / 6 := by linarith
  have hprod := mul_le_mul hleft hright hright0
    (by positivity : 0 ≤ scale * (a - 1) * (a / (b + 1)) ^ 2)
  have hbase : left * right ≤ scale ^ 2 * ((a ^ 2 - 1) * (a * b / ((a + 1) * (b + 1))) ^ 2) := by
    calc
      _ ≤ _ := hprod
      _ = _ := by
        field_simp [ne_of_gt ha1, ne_of_gt hb1]
        ring
  rcases hbCases with hb4 | hb5
  · calc
      _ ≤ _ := hbase
      _ < scale ^ 2 * (a - 1) ^ 2 := mul_lt_mul_of_pos_left (small_gap a b ha hb hb4) (by positivity)
      _ = (scale * (a - 1)) ^ 2 := by ring
      _ ≤ _ := by gcongr
  · have hcl := hcenterLarge hb5
    have hcl0 : 0 ≤ scale * (a - 5 / 6) := mul_nonneg hscale.le ha3
    calc
      _ ≤ _ := hbase
      _ < scale ^ 2 * (a - 5 / 6) ^ 2 := mul_lt_mul_of_pos_left (large_gap a b ha hb) (by positivity)
      _ = (scale * (a - 5 / 6)) ^ 2 := by ring
      _ ≤ _ := by gcongr

/-! ## 4. Theorem 1.2: Strict Log-Concavity for All `n` and All Interior `k` -/

/-- **Theorem 1.2 (Conjecture 3.3 of Bona, Lackner, and Sagan 2017, strict form):**
For every integer `n ≥ 1` and every interior index `2 ≤ k ≤ n - 1`,
`skewMergedLisCount n (k - 1) * skewMergedLisCount n (k + 1) < skewMergedLisCount n k ^ 2`. -/
theorem strict_log_concave (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) :
    skewMergedLisCount n (k - 1) * skewMergedLisCount n (k + 1) <
      skewMergedLisCount n k ^ 2 := by
  set a := k
  set b := n - k
  have hab : a + b = n := by omega
  have ha2 : 2 ≤ a := hk2
  have hb1 : 1 ≤ b := by omega
  have hreal : (skewMergedLisCount n (a - 1) : ℝ) * (skewMergedLisCount n (a + 1) : ℝ) <
      (skewMergedLisCount n a : ℝ) ^ 2 := by
    let scale : ℝ := ((n.choose a : ℝ) ^ 2) / (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hch_pos : (0 : ℝ) < (n.choose a : ℝ) := by
      rw [← hab]; exact choose_add_pos a b
    have hscale_pos : 0 < scale := div_pos (sq_pos_of_pos hch_pos) hn_pos
    -- Consecutive binomial ratios
    have hratio_left : (n.choose (a - 1) : ℝ) = ((a : ℝ) / ((b : ℝ) + 1)) * (n.choose a : ℝ) := by
      have hnat : n.choose (a - 1) * (b + 1) = n.choose a * a := by
        have h := choose_succ_mul n (a - 1) (by omega)
        rw [show a - 1 + 1 = a by omega, show n - (a - 1) = b + 1 by omega] at h
        linarith
      have hcast : (n.choose (a - 1) : ℝ) * ((b : ℝ) + 1) = (n.choose a : ℝ) * (a : ℝ) := by
        exact_mod_cast hnat
      have hb1_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
      field_simp [ne_of_gt hb1_pos]
      linarith
    have hratio_right : (n.choose (a + 1) : ℝ) = ((b : ℝ) / ((a : ℝ) + 1)) * (n.choose a : ℝ) := by
      have hnat : n.choose (a + 1) * (a + 1) = n.choose a * b := by
        have h := choose_succ_mul n a (by omega)
        rw [show n - a = b by omega] at h
        linarith
      have hcast : (n.choose (a + 1) : ℝ) * ((a : ℝ) + 1) = (n.choose a : ℝ) * (b : ℝ) := by
        exact_mod_cast hnat
      have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      field_simp [ne_of_gt ha1_pos]
      linarith
    -- Apply normalized formula to a - 1, a, a + 1
    have hnorm_mid : (skewMergedLisCount n a : ℝ) = scale * ((a : ℝ) - deltaCorr a b) := by
      have h := skewMergedLisCount_normalized a b (by omega)
      rwa [hab] at h
    have hnorm_left : (skewMergedLisCount n (a - 1) : ℝ) =
        (((n.choose (a - 1) : ℝ) ^ 2) / (n : ℝ)) * (((a - 1 : ℕ) : ℝ) - deltaCorr (a - 1) (b + 1)) := by
      have h := skewMergedLisCount_normalized (a - 1) (b + 1) (by omega)
      rwa [show a - 1 + (b + 1) = n by omega] at h
    have hnorm_right : (skewMergedLisCount n (a + 1) : ℝ) =
        (((n.choose (a + 1) : ℝ) ^ 2) / (n : ℝ)) * (((a + 1 : ℕ) : ℝ) - deltaCorr (a + 1) (b - 1)) := by
      have h := skewMergedLisCount_normalized (a + 1) (b - 1) (by omega)
      rwa [show a + 1 + (b - 1) = n by omega] at h
    have hleft : (skewMergedLisCount n (a - 1) : ℝ) ≤
        scale * ((a : ℝ) - 1) * ((a : ℝ) / ((b : ℝ) + 1)) ^ 2 := by
      rw [hnorm_left, hratio_left]
      have hdel0 : 0 ≤ deltaCorr (a - 1) (b + 1) := deltaCorr_nonneg _ _
      have ha_sub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ a)]; simp
      rw [ha_sub]
      have hcoef : ((((a : ℝ) / ((b : ℝ) + 1) * (n.choose a : ℝ)) ^ 2) / (n : ℝ)) =
          scale * ((a : ℝ) / ((b : ℝ) + 1)) ^ 2 := by
        dsimp only [scale]; ring
      rw [hcoef]
      have hnonneg : 0 ≤ scale * ((a : ℝ) / ((b : ℝ) + 1)) ^ 2 := by positivity
      calc scale * ((a : ℝ) / ((b : ℝ) + 1)) ^ 2 * ((a : ℝ) - 1 - deltaCorr (a - 1) (b + 1))
          ≤ scale * ((a : ℝ) / ((b : ℝ) + 1)) ^ 2 * ((a : ℝ) - 1) := by
            apply mul_le_mul_of_nonneg_left (by linarith) hnonneg
        _ = scale * ((a : ℝ) - 1) * ((a : ℝ) / ((b : ℝ) + 1)) ^ 2 := by ring
    have hright : (skewMergedLisCount n (a + 1) : ℝ) ≤
        scale * ((a : ℝ) + 1) * ((b : ℝ) / ((a : ℝ) + 1)) ^ 2 := by
      rw [hnorm_right, hratio_right]
      have hdel0 : 0 ≤ deltaCorr (a + 1) (b - 1) := deltaCorr_nonneg _ _
      have ha_add : ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
      rw [ha_add]
      have hcoef : ((((b : ℝ) / ((a : ℝ) + 1) * (n.choose a : ℝ)) ^ 2) / (n : ℝ)) =
          scale * ((b : ℝ) / ((a : ℝ) + 1)) ^ 2 := by
        dsimp only [scale]; ring
      rw [hcoef]
      have hnonneg : 0 ≤ scale * ((b : ℝ) / ((a : ℝ) + 1)) ^ 2 := by positivity
      calc scale * ((b : ℝ) / ((a : ℝ) + 1)) ^ 2 * ((a : ℝ) + 1 - deltaCorr (a + 1) (b - 1))
          ≤ scale * ((b : ℝ) / ((a : ℝ) + 1)) ^ 2 * ((a : ℝ) + 1) := by
            apply mul_le_mul_of_nonneg_left (by linarith) hnonneg
        _ = scale * ((a : ℝ) + 1) * ((b : ℝ) / ((a : ℝ) + 1)) ^ 2 := by ring
    have hcenterSmall : scale * ((a : ℝ) - 1) ≤ (skewMergedLisCount n a : ℝ) := by
      rw [hnorm_mid]
      have := deltaCorr_le_one a b
      exact mul_le_mul_of_nonneg_left (by linarith) hscale_pos.le
    have hcenterLarge : (5 : ℝ) ≤ (b : ℝ) → scale * ((a : ℝ) - 5 / 6) ≤ (skewMergedLisCount n a : ℝ) := by
      intro hb5r
      have hb5 : 5 ≤ b := by exact_mod_cast hb5r
      rw [hnorm_mid]
      have := deltaCorr_le_five_sixths ha2 hb5
      exact mul_le_mul_of_nonneg_left (by linarith) hscale_pos.le
    have hbCases : (b : ℝ) ≤ 4 ∨ 5 ≤ (b : ℝ) := by
      rcases le_or_gt b 4 with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast (show 5 ≤ b by omega)
    exact strict_of_bounds (a : ℝ) (b : ℝ) (skewMergedLisCount n a : ℝ)
      (skewMergedLisCount n (a - 1) : ℝ) (skewMergedLisCount n (a + 1) : ℝ) scale
      (by exact_mod_cast ha2) (by exact_mod_cast hb1) hscale_pos
      (Nat.cast_nonneg _) hleft hright hcenterSmall hcenterLarge hbCases
  exact_mod_cast hreal

end SkewMergedLIS
