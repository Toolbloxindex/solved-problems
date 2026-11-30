import Claim

namespace OMA.A089677

open Finset S_oeis_a089677

def transform (s : ℚ) (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℚ) * f k * s ^ (n - k)

theorem transform_linear (s c : ℚ) (f g : ℕ → ℚ) (n : ℕ) :
    transform s (fun k => f k + c * g k) n =
      transform s f n + c * transform s g n := by
  simp only [transform, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro k hk
  ring

theorem transform_succ (s : ℚ) (f : ℕ → ℚ) (n : ℕ) :
    transform s f (n + 1) = transform s (fun k => f (k + 1) + s * f k) n := by
  unfold transform
  rw [sum_range_succ']
  simp only [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add,
    add_mul, sum_add_distrib, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  have h :
      (∑ k ∈ range (n + 1), (n.choose k : ℚ) * (s * f k) * s ^ (n - k)) =
        (∑ k ∈ range (n + 1), (n.choose (k + 1) : ℚ) * f (k + 1) * s ^ (n - k)) +
          f 0 * s ^ (n + 1) := by
    rw [sum_range_succ' (fun k => (n.choose k : ℚ) * (s * f k) * s ^ (n - k)) n,
      sum_range_succ (fun k => (n.choose (k + 1) : ℚ) * f (k + 1) * s ^ (n - k)) n]
    simp only [Nat.choose_zero_right, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
      Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero, Nat.sub_zero]
    rw [pow_succ]
    congr 1
    · apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      have he : n - k = (n - (k + 1)) + 1 := by omega
      conv_rhs => rw [he, pow_succ]
      ring
    · ring
  simp only [mul_add, add_mul, sum_add_distrib]
  rw [h, add_assoc]

theorem transform_comp (s t : ℚ) (f : ℕ → ℚ) (n : ℕ) :
    transform s (transform t f) n = transform (s + t) f n := by
  induction n generalizing f with
  | zero => simp [transform]
  | succ n ih =>
    rw [transform_succ s, transform_succ (s + t), ← ih]
    congr 1
    funext k
    rw [transform_succ t, ← transform_linear]
    congr 1
    funext j
    ring

theorem transform_zero (f : ℕ → ℚ) (n : ℕ) : transform 0 f n = f n := by
  unfold transform
  rw [sum_range_succ]
  have h : (∑ k ∈ range n, (n.choose k : ℚ) * f k * 0 ^ (n - k)) = 0 := by
    apply sum_eq_zero
    intro k hk
    rw [zero_pow (by have := mem_range.mp hk; omega), mul_zero]
  rw [h]
  simp

def stir (i n : ℕ) : ℚ := n.stirlingSecond i

theorem transform_stir (n i : ℕ) : transform 1 (stir i) n = stir (i + 1) (n + 1) := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [transform, stir, Nat.stirlingSecond_self]
    | succ i =>
      simp [transform, stir, Nat.stirlingSecond_zero_succ,
        Nat.stirlingSecond_eq_zero_of_lt (show 1 < i.succ + 1 by omega)]
  | succ n ih =>
    rw [transform_succ]
    cases i with
    | zero =>
      have h : (fun k => stir 0 (k + 1) + 1 * stir 0 k) = stir 0 := by
        funext k
        simp [stir, Nat.stirlingSecond_succ_zero]
      rw [h, ih]
      simp [stir, Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_succ_zero]
    | succ i =>
      have h : (fun k => stir (i + 1) (k + 1) + 1 * stir (i + 1) k) =
          (fun k => stir i k + ((i : ℚ) + 2) * stir (i + 1) k) := by
        funext k
        simp only [stir, Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        ring
      change transform 1 (fun k => stir (i + 1) (k + 1) + 1 * stir (i + 1) k) n =
        stir (i + 1 + 1) (n + 1 + 1)
      rw [h, transform_linear, ih, ih]
      simp only [stir, Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      ring

def delta (n : ℕ) : ℚ := if n = 0 then 1 else 0

theorem transform_delta (s : ℚ) (n : ℕ) : transform s delta n = s ^ n := by
  unfold transform
  rw [sum_eq_single 0]
  · simp [delta]
  · intro k _ hk
    simp [delta, hk]
  · simp

theorem bell_sum (k n : ℕ) (h : k ≤ n) :
    (orderedBell k : ℚ) = ∑ i ∈ range (n + 1), (i.factorial : ℚ) * stir i k := by
  simp only [orderedBell, stir, Nat.cast_sum, Nat.cast_mul]
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  have hki : k < i := by
    rw [mem_range] at hi
    omega
  rw [Nat.stirlingSecond_eq_zero_of_lt hki, Nat.cast_zero, mul_zero]

theorem transform_bell (n : ℕ) :
    transform 1 (fun k => (orderedBell k : ℚ)) n + delta n = 2 * (orderedBell n : ℚ) := by
  have hsum :
      transform 1 (fun k => (orderedBell k : ℚ)) n =
        ∑ i ∈ range (n + 1), (i.factorial : ℚ) * stir (i + 1) (n + 1) := by
    simp only [transform, one_pow, mul_one]
    calc
      _ = ∑ k ∈ range (n + 1), ∑ i ∈ range (n + 1),
          (n.choose k : ℚ) * ((i.factorial : ℚ) * stir i k) := by
        apply sum_congr rfl
        intro k hk
        have hkn : k ≤ n := by
          have := mem_range.mp hk
          omega
        rw [bell_sum k n hkn, mul_sum]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [← transform_stir]
        simp only [transform, one_pow, mul_one, mul_sum]
        apply sum_congr rfl
        intro k _
        ring
  have hterm (i : ℕ) :
      (i.factorial : ℚ) * stir (i + 1) (n + 1) =
        ((i + 1).factorial : ℚ) * stir (i + 1) n + (i.factorial : ℚ) * stir i n := by
    simp only [stir, Nat.stirlingSecond_succ_succ, Nat.factorial_succ, Nat.cast_add, Nat.cast_mul]
    ring
  have hshift :
      (∑ i ∈ range (n + 1), ((i + 1).factorial : ℚ) * stir (i + 1) n) + delta n =
        (orderedBell n : ℚ) := by
    have hzero : ((0 : ℕ).factorial : ℚ) * stir 0 n = delta n := by
      cases n <;> simp [stir, delta, Nat.stirlingSecond_succ_zero]
    have htop : ((n + 1).factorial : ℚ) * stir (n + 1) n = 0 := by
      simp [stir, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
    rw [← hzero, ← sum_range_succ' (fun i => (i.factorial : ℚ) * stir i n) (n + 1),
      sum_range_succ _ (n + 1), htop, add_zero, ← bell_sum n n le_rfl]
  rw [hsum]
  simp only [hterm, sum_add_distrib, ← bell_sum n n le_rfl]
  linarith

end OMA.A089677

open OMA.S_oeis_a089677 OMA.A089677

theorem OMA.solution : OMA.S_oeis_a089677.claim := by
  intro n
  have hinput : (fun k => (orderedBell k : ℚ)) =
      (fun k => (convolutionInput k : ℚ) + 1 * delta k) := by
    funext k
    by_cases hk : k = 0
    · subst k
      simp [orderedBell, convolutionInput, delta]
    · simp [convolutionInput, delta, hk]
  have ha : transform (-1) (fun k => (convolutionInput k : ℚ)) n = (a n : ℚ) := by
    simp only [transform, a, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
  have hbell : (fun k => transform 1 (fun j => (orderedBell j : ℚ)) k + 1 * delta k) =
      (fun k => (orderedBell k : ℚ) + 1 * (orderedBell k : ℚ)) := by
    funext k
    simpa only [one_mul, two_mul] using transform_bell k
  have h := congrArg (fun f : ℕ → ℚ => transform (-1) f n) hbell
  rw [transform_linear, transform_linear, transform_comp, neg_add_cancel, transform_zero,
    transform_delta, one_mul, one_mul] at h
  have halt : transform (-1) (fun k => (orderedBell k : ℚ)) n =
      (a n : ℚ) + (-1 : ℚ) ^ n := by
    rw [hinput, transform_linear, ha, transform_delta, one_mul]
  rw [halt] at h
  linarith
