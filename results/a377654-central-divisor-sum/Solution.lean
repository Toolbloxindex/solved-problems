import DivisorSumSource
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import MathlibCompatSplitBy
import Mathlib.Data.Nat.GCD.Basic
import MathlibCompatNatNth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
Proof of both OEIS A377654 conjectures.

Reuses the definitions and divisor-gap counting proof in the Left to Solve
A244579 statement and proof at 5e1a65e1a62661c03269f7793e9c95e727930e45, under the
Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The original proof credited in the Left to Solve repository is at
https://github.com/lefttosolve2/open-math-agents/blob/5e1a65e1a62661c03269f7793e9c95e727930e45/proofs/oeis-a244579.lean.
Here its cardinality lemma is exposed for the connection with A377654.
-/


namespace OMA.S_oeis_a244579

/-- OEIS A003056(`j`): largest `c` with `c * (c + 1) <= 2 * j`. -/
def srsRowLen (j : ℕ) : ℕ :=
  (Nat.sqrt (8 * j + 1) - 1) / 2

/-- OEIS A235791(`j`, `k`) = `ceil((j + 1) / k - (k + 1) / 2)` for `1 <= k <= srsRowLen j`,
and `0` otherwise. -/
def srsLegTail (j k : ℕ) : ℕ :=
  if 1 ≤ k ∧ k * (k + 1) ≤ 2 * j then
    (2 * (j + 1) - k * (k + 1) + 2 * k - 1) / (2 * k)
  else
    0

/-- OEIS A237048(`j`, `i`): `1` if `i` is odd and `i | j`, or `i` is even and `i | (j - i / 2)`;
otherwise `0`. -/
def a237048 (j i : ℕ) : ℤ :=
  if i % 2 = 1 then
    if i ∣ j then 1 else 0
  else
    if i ∣ (j - i / 2) then 1 else 0

/-- OEIS A249223(`j`, `k`): width of the `k`-th leg of `SRS(j)`. -/
def srsLegWidth (j k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i)

/-- The left half (length `j`) of the full width list of `SRS(j)` (OEIS A249351),
repeating each leg width `srsLegWidth j k` by its leg length `srsLegTail j k - srsLegTail j (k + 1)`. -/
def srsWidthsHalf (j : ℕ) : List ℤ :=
  ((List.range (srsRowLen j)).map fun idx =>
    let k := idx + 1
    List.replicate (srsLegTail j k - srsLegTail j (k + 1)) (srsLegWidth j k)).flatten

/-- The full palindromic width list (length `2 * j - 1`) of `SRS(j)` (OEIS A249351). -/
def srsWidthsFull (j : ℕ) : List ℤ :=
  let h := srsWidthsHalf j
  h ++ h.reverse.tail

/-- Count the number of maximal contiguous runs of strictly positive entries in a list. -/
def countPosRunsAux (inRun : Bool) : List ℤ → ℕ
  | [] => 0
  | x :: xs =>
      if 0 < x then
        (if inRun then 0 else 1) + countPosRunsAux true xs
      else
        countPosRunsAux false xs

/-- Number of parts in the symmetric representation of `sigma(j)` (OEIS A237271). -/
def srsNumParts (j : ℕ) : ℕ :=
  countPosRunsAux false (srsWidthsFull j)

/-- Sorted list of positive divisors of `j`. -/
def sortedDivisors (j : ℕ) : List ℕ :=
  (List.range (j + 1)).filter fun d => 1 ≤ d ∧ d ∣ j

/-- Number of maximal 2-dense sublists of the sorted divisors of `j` (OEIS A174973):
`1` plus the number of consecutive divisor pairs `(d_i, d_{i+1})` with `d_{i+1} > 2 * d_i`. -/
def countDenseGaps : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if 2 * a < b then 1 else 0) + countDenseGaps (b :: rest)

/-- Number of 2-dense sublists of positive divisors of `j`. -/
def numTwoDenseSublists (j : ℕ) : ℕ :=
  if j = 0 then 0 else 1 + countDenseGaps (sortedDivisors j)

end OMA.S_oeis_a244579

namespace A377654

open OMA.S_oeis_a377654
open scoped BigOperators

/-- The row index is the largest index with triangular number at most `n`. -/
theorem row_spec {n : ℕ} (hn : 0 < n) :
    0 < row n ∧ row n * (row n + 1) ≤ 2 * n ∧
      2 * n < (row n + 1) * (row n + 2) := by
  unfold row
  set s := Nat.sqrt (8 * n + 1)
  have hs := Nat.sqrt_le (8 * n + 1)
  have hs' := Nat.lt_succ_sqrt (8 * n + 1)
  change s * s ≤ 8 * n + 1 at hs
  change 8 * n + 1 < (s + 1) * (s + 1) at hs'
  have hs3 : 3 ≤ s := by
    by_contra h
    have : s ≤ 2 := by omega
    nlinarith only [hs', hn, this]
  set r := (s - 1) / 2
  have hlo : 2 * r + 1 ≤ s := by omega
  have hhi : s ≤ 2 * r + 2 := by omega
  exact ⟨by omega, by nlinarith only [hs, hlo], by nlinarith only [hs', hhi]⟩

/-- Signed width increment in the source. -/
def widthStep (n k : ℕ) : ℤ :=
  if ((n : ℤ) - (k * (k + 1) / 2 : ℕ)) % (k : ℤ) = 0 then
    if k % 2 = 1 then 1 else -1
  else 0

private theorem scan_sum (f : ℕ → ℤ) (hf : f 1 = 1) (r : ℕ) :
    ((List.range r).map (· + 2)).scanl (fun w k => w + f k) 1 =
      (List.range (r + 1)).map (fun i => ∑ k ∈ Finset.Icc 1 (i + 1), f k) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range]
    induction i with
    | zero => simp [hf]
    | succ i ih =>
      rw [List.getElem_succ_scanl, ih (by omega)
        (by simpa only [List.length_map, List.length_range] using
          (Nat.lt_trans (Nat.lt_succ_self i) (by simpa using hj) : i < r + 1))]
      simp only [List.getElem_map, List.getElem_range]
      have hset : Finset.Icc 1 (i + 1 + 1) = insert (i + 2) (Finset.Icc 1 (i + 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hset, Finset.sum_insert (by simp), add_comm]

/-- Replace the defining scan of A377654 by finite sums of width increments. -/
theorem widths_eq_sum {n : ℕ} (hn : 0 < n) :
    widths n = (List.range (row n)).map
      (fun i => ∑ k ∈ Finset.Icc 1 (i + 1), widthStep n k) := by
  have hrow : row n - 1 + 1 = row n := by have := (row_spec hn).1; omega
  have hstep : widthStep n 1 = 1 := by simp [widthStep]
  unfold widths
  rw [ite_eq_right (by omega : n ≠ 0), ← hrow]
  convert scan_sum (widthStep n) hstep (row n - 1) using 1
  · rw [hrow]
    congr 1
    funext w k
    unfold widthStep
    split <;> simp_all

private theorem dvd_remove_multiple (a b t : ℤ) : a ∣ b - a * t ↔ a ∣ b := by
  have h : a ∣ a * t := ⟨t, rfl⟩
  exact ⟨fun hd => by simpa using Int.dvd_add hd h, fun hd => Int.dvd_sub hd h⟩

/-- Odd starts and even ends, in the natural subtraction convention used by A244579. -/
theorem widthStep_eq {n k : ℕ} (hle : k ≤ 2 * n) :
    widthStep n k =
      if k % 2 = 1 then (if k ∣ n then 1 else 0)
      else (if k ∣ (n - k / 2) then -1 else 0) := by
  unfold widthStep
  simp only [← Int.dvd_iff_emod_eq_zero]
  by_cases h : k % 2 = 1
  · have hk : k + 1 = 2 * ((k + 1) / 2) := by omega
    have htri : k * (k + 1) / 2 = k * ((k + 1) / 2) := by
      calc k * (k + 1) / 2 = (k * ((k + 1) / 2) * 2) / 2 := by
             congr 1
             calc k * (k + 1) = k * (2 * ((k + 1) / 2)) := congrArg (k * ·) hk
                  _ = _ := by ring
           _ = _ := by omega
    simp only [htri, Nat.cast_mul, dvd_remove_multiple, Int.natCast_dvd_natCast, h,
      ite_true]
  · have hk : k = 2 * (k / 2) := by omega
    have htri : k * (k + 1) / 2 = k * (k / 2) + k / 2 := by
      calc k * (k + 1) / 2 = ((k * (k / 2) + k / 2) * 2) / 2 := by
             congr 1
             calc k * (k + 1) = (k + 1) * (2 * (k / 2)) := by
                    calc k * (k + 1) = (k + 1) * k := Nat.mul_comm _ _
                         _ = _ := congrArg ((k + 1) * ·) hk
                  _ = _ := by ring
           _ = _ := by omega
    have hsub : k / 2 ≤ n := by omega
    have heq : (n : ℤ) - ((k * (k / 2) + k / 2 : ℕ) : ℤ) =
        ((n - k / 2 : ℕ) : ℤ) - (k : ℤ) * (k / 2 : ℕ) := by
      push_cast [hsub]
      ring
    simp only [htri, heq, dvd_remove_multiple, Int.natCast_dvd_natCast, h, ite_false]


end A377654

/-! The signed congruence scan in A377654 and the width sum in A244579 give
identical lists on positive inputs. This lets a subsequent proof transfer
width results from the earlier A244579 formalization without rechecking
its event arithmetic against a second definition. -/

namespace A377654

open scoped BigOperators

/-- The row-wise width list agrees with the earlier A244579 representation. -/
theorem widths_eq_sibling {n : ℕ} (hn : 0 < n) :
    OMA.S_oeis_a377654.widths n =
      (List.range (OMA.S_oeis_a244579.srsRowLen n)).map
        (fun i => OMA.S_oeis_a244579.srsLegWidth n (i + 1)) := by
  rw [widths_eq_sum hn]
  change (List.range (OMA.S_oeis_a377654.row n)).map
      (fun i => ∑ k ∈ Finset.Icc 1 (i + 1), widthStep n k) =
    (List.range (OMA.S_oeis_a377654.row n)).map _
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have hRow := (row_spec hn).2.1
  unfold OMA.S_oeis_a244579.srsLegWidth
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := (Finset.mem_Icc.mp hk).2
  have hle : k ≤ 2 * n := by nlinarith only [hi', hRow, hk']
  rw [widthStep_eq hle]
  by_cases h : k % 2 = 1 <;>
    simp [h, OMA.S_oeis_a244579.a237048, neg_ite]


end A377654

/-! The private event lemmas are reproduced from the prior Apache-2.0
LeftToSolve proof `proofs/oeis-a244579.lean` at
5e1a65e1a62661c03269f7793e9c95e727930e45. Only the conversion of the two
counts to an interval count and the A377654 scan conclusion are added. -/

namespace A377654

open OMA.S_oeis_a244579
open scoped BigOperators

private lemma exists_two_pow_mul_odd (k : ℕ) (hk : 1 ≤ k) :
    ∃ m q : ℕ, Odd q ∧ k = 2 ^ m * q := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hev : k % 2 = 0
    · rcases ih (k / 2) (by omega) (by omega) with ⟨m, q, hq, hEq⟩
      refine ⟨m + 1, q, hq, ?_⟩
      rw [pow_succ', mul_assoc, ← hEq]
      omega
    · exact ⟨0, k, ⟨k / 2, by omega⟩, by simp⟩

private lemma two_pow_mul_odd_inj {a b q1 q2 : ℕ} (h1 : Odd q1) (h2 : Odd q2)
    (heq : 2 ^ a * q1 = 2 ^ b * q2) : a = b ∧ q1 = q2 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using heq
    | succ b' =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h1 with ⟨t, rfl⟩; omega
  | succ a' ih =>
    cases b with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h2 with ⟨t, rfl⟩; omega
    | succ b' =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at heq
      rcases ih (b := b') (by omega) with ⟨hab, hq⟩
      exact ⟨by omega, hq⟩

private lemma a237048_odd {j m q i : ℕ} (_hq : Odd q) (hj : j = 2 ^ m * q) (hi_odd : i % 2 = 1) :
    a237048 j i = if i ∣ q then 1 else 0 := by
  unfold a237048
  simp only [hi_odd, ↓reduceIte]
  have hiff : i ∣ j ↔ i ∣ q := by
    rw [hj]
    constructor
    · intro hdvd
      have hcop : Nat.Coprime i (2 ^ m) :=
        Nat.Coprime.pow_right m (Nat.coprime_two_right.mpr ⟨i / 2, by omega⟩)
      exact hcop.dvd_of_dvd_mul_left hdvd
    · exact fun hdvd => dvd_mul_of_dvd_right hdvd (2 ^ m)
  by_cases h : i ∣ q
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma a237048_even {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hi1 : 1 ≤ i) (hi_even : i % 2 = 0) (hi_le : i ≤ 2 * j) :
    a237048 j i = if (2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q) then 1 else 0 := by
  unfold a237048
  simp only [show ¬ (i % 2 = 1) by omega, ↓reduceIte]
  have hiff : i ∣ (j - i / 2) ↔ 2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q := by
    set B := 2 ^ (m + 1)
    have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
    constructor
    · intro hdvd
      set r := i / 2
      have hir : i = 2 * r := by omega
      have hr1 : 1 ≤ r := by omega
      have hrj : r ≤ j := by omega
      rcases hdvd with ⟨u, hu⟩
      have hjeq : j = r * (2 * u + 1) := by
        have h1 : j - r = 2 * r * u := by change j - r = i * u at hu; rw [hir] at hu; exact hu
        have h2 : r * (2 * u + 1) = 2 * r * u + r := by ring
        omega
      rcases exists_two_pow_mul_odd r hr1 with ⟨a, d, hd_odd, hr_eq⟩
      have hprod_odd : Odd (d * (2 * u + 1)) := Odd.mul hd_odd ⟨u, rfl⟩
      have hcomb : 2 ^ m * q = 2 ^ a * (d * (2 * u + 1)) := by
        rw [← hj, hjeq, hr_eq]; ring
      rcases two_pow_mul_odd_inj hq hprod_odd hcomb with ⟨hma, hqeq⟩
      have hi_eq : i = B * d := by rw [hir, hr_eq, ← hma]; dsimp only [B]; rw [pow_succ']; ring
      refine ⟨⟨d, hi_eq⟩, ?_⟩
      rw [hi_eq, Nat.mul_div_right d hB_pos]
      exact ⟨2 * u + 1, hqeq⟩
    · rintro ⟨⟨d, hi_eq⟩, hdvd⟩
      rw [hi_eq, Nat.mul_div_right d hB_pos] at hdvd
      rcases hdvd with ⟨t, ht⟩
      have ht_odd : Odd t := by
        rcases hq with ⟨s, hs⟩
        refine ⟨t / 2, ?_⟩
        by_contra hne
        have hev : t % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, hev, mul_zero, Nat.zero_mod]
        omega
      rcases ht_odd with ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      have hdiv2 : i / 2 = 2 ^ m * d := by
        rw [hi_eq]; dsimp only [B]; rw [pow_succ', mul_assoc]; omega
      rw [hdiv2, hj, ht, hi_eq]
      dsimp only [B]
      have hcalc : 2 ^ m * (d * (2 * u + 1)) = 2 ^ m * d + 2 ^ (m + 1) * d * u := by
        rw [pow_succ']; ring
      omega
  by_cases h : 2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma srsLegWidth_eq_card_sub {j m q k : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hk : k ≤ 2 * j) :
    srsLegWidth j k =
      ((q.divisors.filter (· ≤ k)).card : ℤ) -
      ((q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k)).card : ℤ) := by
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  set B := 2 ^ (m + 1)
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  have hBeven : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
  unfold srsLegWidth
  -- Split Icc 1 k into odd and even indices
  have hsplit : ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i) =
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i) -
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i) := by
    have hdisj : Disjoint ((Finset.Icc 1 k).filter (fun i => i % 2 = 1))
        ((Finset.Icc 1 k).filter (fun i => i % 2 = 0)) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hunion : (Finset.Icc 1 k).filter (fun i => i % 2 = 1) ∪
        (Finset.Icc 1 k).filter (fun i => i % 2 = 0) = Finset.Icc 1 k := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h1 : x % 2 = 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, by omega⟩
    calc ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i)
        = ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1) ∪
            (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i) := by rw [hunion]
      _ = (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) +
          (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) := Finset.sum_union hdisj
      _ = (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i) -
          (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i) := by
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [hi.2]
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [show ¬ (i % 2 = 1) by omega]
  rw [hsplit]
  congr 1
  · -- Odd sum = (q.divisors.filter (· ≤ k)).card
    have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), if i ∣ q then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter] at hi
      exact a237048_odd hq hj hi.2
    rw [h1, Finset.sum_boole]
    congr 2
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨_, hle⟩, _⟩, hdvd⟩
      exact ⟨⟨hdvd, hq0⟩, hle⟩
    · rintro ⟨⟨hdvd, _⟩, hle⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdodd : d % 2 = 1 := by
        rcases hdvd with ⟨t, ht⟩
        rcases hq with ⟨u, hu⟩
        by_contra h
        have h2 : d % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, h2, zero_mul, Nat.zero_mod]
        omega
      exact ⟨⟨⟨hd1, hle⟩, hdodd⟩, hdvd⟩
  · -- Even sum = (q.divisors.filter (fun e => B * e ≤ k)).card
    have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
          if (B ∣ i ∧ (i / B) ∣ q) then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hi
      exact a237048_even hq hj hi.1.1 hi.2 (by omega)
    rw [h1, Finset.sum_boole]
    congr 1
    symm
    refine Finset.card_bij (fun e _ => B * e) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at he ⊢
      have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos he.1.1 (by omega)
      have hBe_even : (B * e) % 2 = 0 := by rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]
      refine ⟨⟨⟨by nlinarith only [hB2, he1], he.2⟩, hBe_even⟩, ⟨e, rfl⟩, ?_⟩
      rw [Nat.mul_div_right e (by omega)]
      exact he.1.1
    · intro e1 _ e2 _ hEq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) hEq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hi ⊢
      refine ⟨i / B, ⟨⟨hi.2.2, hq0⟩, ?_⟩, Nat.mul_div_cancel' hi.2.1⟩
      rw [Nat.mul_div_cancel' hi.2.1]
      exact hi.1.1.2

private theorem card_sub_eq_interval (s : Finset ℕ) (k L : ℕ) (hL : 1 ≤ L) :
    ((s.filter (· ≤ k)).card : ℤ) - ((s.filter (fun d => L * d ≤ k)).card : ℤ) =
      ((s.filter (fun d => d ≤ k ∧ k < L * d)).card : ℤ) := by
  have hsub : s.filter (fun d => L * d ≤ k) ⊆ s.filter (· ≤ k) := by
    intro d hd
    simp only [Finset.mem_filter] at hd ⊢
    exact ⟨hd.1, (Nat.le_mul_of_pos_left d (by omega : 0 < L)).trans hd.2⟩
  have hdiff : s.filter (· ≤ k) \ s.filter (fun d => L * d ≤ k) =
      s.filter (fun d => d ≤ k ∧ k < L * d) := by
    ext d
    by_cases hd : d ∈ s <;> simp [hd, not_le]
  rw [← Int.ofNat_sub (Finset.card_le_card hsub), ← Finset.card_sdiff_of_subset hsub, hdiff]

/-- Each A377654 width counts its covering odd-divisor intervals. -/
theorem widths_eq_interval_counts {n v q : ℕ} (hn : 0 < n) (hq : Odd q)
    (heq : n = 2 ^ v * q) :
    OMA.S_oeis_a377654.widths n =
      (List.range (OMA.S_oeis_a377654.row n)).map (fun i =>
        ((q.divisors.filter (fun d => d ≤ i + 1 ∧ i + 1 < 2 ^ (v + 1) * d)).card : ℤ)) := by
  rw [widths_eq_sibling hn]
  change (List.range (OMA.S_oeis_a377654.row n)).map _ = _
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have hRow := (row_spec hn).2.1
  have hle : i + 1 ≤ 2 * n := by nlinarith only [hi', hRow]
  rw [srsLegWidth_eq_card_sub hq heq hle]
  exact card_sub_eq_interval q.divisors (i + 1) (2 ^ (v + 1)) (Nat.one_le_pow _ _ (by decide))


end A377654

namespace A377654

open OMA.S_oeis_a377654

/-- The row of a positive square reaches its root and ends before twice the root. -/
theorem square_row_bounds {m : ℕ} (hm : 0 < m) :
    m ≤ row (m ^ 2) ∧ row (m ^ 2) < 2 * m := by
  have hs := row_spec (n := m ^ 2) (by positivity)
  constructor
  · by_contra! h
    have hp := Nat.mul_le_mul (by omega : row (m ^ 2) + 1 ≤ m)
      (by omega : row (m ^ 2) + 2 ≤ m + 1)
    nlinarith only [hp, hs.2.2, hm]
  · by_contra! h
    have hp := Nat.mul_le_mul h (by omega : 2 * m + 1 ≤ row (m ^ 2) + 1)
    nlinarith only [hp, hs.2.1, hm]

/-- Read the exact source width using its one-based column index. -/
theorem odd_square_width_at {m k : ℕ} (ho : Odd m) (hk : 0 < k)
    (hle : k ≤ row (m ^ 2)) :
    (widths (m ^ 2)).getD (k - 1) 0 =
      (((m ^ 2).divisors.filter (fun d => d ≤ k ∧ k < 2 * d)).card : ℤ) := by
  have hm : 0 < m := by rcases ho with ⟨t, rfl⟩; omega
  have heq : m ^ 2 = 2 ^ 0 * m ^ 2 := by simp
  rw [widths_eq_interval_counts (by positivity) (ho.pow) heq]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega)]
  simp [show k - 1 + 1 = k by omega]

/-- With no close square divisor below the root, the entire central half has
width one and is separated from the next component by a width-zero column. -/
theorem odd_square_center_widths {m : ℕ} (ho : Odd m)
    (hgap : ∀ d, d ∣ m ^ 2 → d < m → 2 * d ≤ m) :
    (∀ k, m ≤ k → k ≤ row (m ^ 2) → (widths (m ^ 2)).getD (k - 1) 0 = 1) ∧
    (1 < m → (widths (m ^ 2)).getD (m - 2) 0 = 0) := by
  have hm : 0 < m := by rcases ho with ⟨t, rfl⟩; omega
  have hrow := square_row_bounds hm
  have hno : ∀ d, d ∣ m ^ 2 → m < d → d < 2 * m → False := by
    intro d hd hmd hd2
    rcases hd with ⟨e, he⟩
    have hepos : 0 < e := by
      by_contra! h
      have he0 : e = 0 := by omega
      rw [he0, mul_zero] at he
      exact (Nat.ne_of_gt (by positivity : 0 < m ^ 2)) he
    have he_lt : e < m := by
      by_contra! h
      have h1 := Nat.mul_le_mul_left d h
      have h2 := Nat.mul_lt_mul_of_pos_right hmd hm
      nlinarith only [h1, h2, he]
    have hedvd : e ∣ m ^ 2 := ⟨d, he.trans (Nat.mul_comm d e)⟩
    have h2e := hgap e hedvd he_lt
    have h1 := Nat.mul_le_mul_left d h2e
    have h2 := Nat.mul_lt_mul_of_pos_right hd2 hm
    nlinarith only [h1, h2, he]
  constructor
  · intro k hmk hkr
    rw [odd_square_width_at ho (by omega) hkr]
    have h : (m ^ 2).divisors.filter (fun d => d ≤ k ∧ k < 2 * d) = {m} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hd, _⟩, hdk, hk2d⟩
        by_contra hdm
        rcases lt_or_gt_of_ne hdm with hlt | hgt
        · have := hgap d hd hlt
          omega
        · exact hno d hd hgt (by omega)
      · intro hdm
        subst d
        exact ⟨⟨dvd_pow_self m (by decide), by positivity⟩, hmk, by omega⟩
    simp [h]
  · intro hm1
    have he : m - 2 = (m - 1) - 1 := by omega
    rw [he, odd_square_width_at ho (by omega : 0 < m - 1) (by omega)]
    have h : (m ^ 2).divisors.filter (fun d => d ≤ m - 1 ∧ m - 1 < 2 * d) = ∅ := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hd, _⟩, hdm, hlt⟩
      have hg := hgap d hd (by omega)
      rcases ho with ⟨t, ht⟩
      omega
    simp [h]


end A377654

namespace A377654

/-- A divisor of `m²` within a factor of two below `m` is equivalent to a
pair of distinct divisors of `m` within a factor of two of one another. -/
theorem close_square_divisor_iff (m : ℕ) (hm : 0 < m) :
    (∃ d : ℕ, d ∣ m ^ 2 ∧ d < m ∧ m < 2 * d) ↔
      ∃ a b : ℕ, a ∣ m ∧ b ∣ m ∧ a < b ∧ b < 2 * a := by
  constructor
  · rintro ⟨d, hdm, hlt, hgt⟩
    let g := d.gcd m
    let a := d / g
    let b := m / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_right d hm
    have hd : a * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d m)
    have hb : b * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_right d m)
    have hc : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
    have hadvd : a ∣ g * b ^ 2 := by
      apply Nat.dvd_of_mul_dvd_mul_right hg
      have hright : (g * b ^ 2) * g = m ^ 2 := by
        rw [← hb]
        simp only [pow_two]
        ac_rfl
      rwa [hd, hright]
    have hag : a ∣ g := (hc.pow_right 2).dvd_of_dvd_mul_right hadvd
    refine ⟨a, b, hag.trans (Nat.gcd_dvd_right d m), ⟨g, hb.symm⟩, ?_, ?_⟩
    · apply (Nat.mul_lt_mul_right hg).mp
      rwa [hd, hb]
    · apply (Nat.mul_lt_mul_right hg).mp
      rwa [Nat.mul_assoc, hd, hb]
  · rintro ⟨a, b, ham, ⟨g, hmg⟩, hab, hba⟩
    have hg : 0 < g := by
      by_contra! hg
      simp [Nat.eq_zero_of_le_zero hg] at hmg
      omega
    have hgm : g ∣ m := ⟨b, hmg.trans (Nat.mul_comm b g)⟩
    refine ⟨a * g, ?_, ?_, ?_⟩
    · simpa [pow_two] using Nat.mul_dvd_mul ham hgm
    · rw [hmg]
      exact Nat.mul_lt_mul_of_pos_right hab hg
    · rw [hmg, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hba hg


end A377654

/-!
# Run and central-width bridge for A377654

The source definitions below are copied from `statements/oeis-a377654.lean`
at Left to Solve revision `5e1a65e1a62661c03269f7793e9c95e727930e45`.
-/

namespace OMA.S_oeis_a377654

private theorem runsBy_cons_exists {β : Type} [BEq β] (key : ℤ → β) (x : ℤ)
    (xs : List ℤ) : ∃ ys gs, runsBy key (x :: xs) = (x :: ys) :: gs := by
  induction xs generalizing x with
  | nil => exact ⟨[], [], rfl⟩
  | cons y ys ih =>
    obtain ⟨zs, gs, h⟩ := ih y
    rw [runsBy, h, prependRun]
    split
    · exact ⟨y :: zs, gs, rfl⟩
    · exact ⟨[], (y :: zs) :: gs, rfl⟩

theorem runsBy_eq_splitBy {β : Type} [BEq β] (key : ℤ → β) (xs : List ℤ) :
    runsBy key xs = xs.splitBy (fun x y => key x == key y) := by
  let r := fun x y => key x == key y
  change runsBy key xs = xs.splitBy r
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      obtain ⟨zs, gs, h⟩ := runsBy_cons_exists key y ys
      have hs : (y :: ys).splitBy r = (y :: zs) :: gs := ih.symm.trans h
      obtain ⟨hf, hn, hc, hb⟩ := List.splitBy_eq_iff.mp hs
      rw [runsBy, h, prependRun]
      change (if r x y then (x :: y :: zs) :: gs else [x] :: (y :: zs) :: gs) =
        (x :: y :: ys).splitBy r
      split
      · rename_i hr
        symm
        apply List.splitBy_eq_iff.mpr
        refine ⟨by simpa using congrArg (List.cons x) hf, by simpa using hn, ?_, ?_⟩
        · simp only [List.mem_cons]
          rintro g (rfl | hg)
          · exact List.isChain_cons_cons.mpr ⟨hr, hc _ (by simp)⟩
          · exact hc _ (by simp [hg])
        · simp only [List.isChain_cons] at hb ⊢
          refine ⟨?_, hb.2⟩
          intro g hg
          obtain ⟨ha, hg', e⟩ := hb.1 _ hg
          exact ⟨by simp, hg', by simpa using e⟩
      · rename_i hr
        symm
        apply List.splitBy_eq_iff.mpr
        refine ⟨by simpa using congrArg (List.cons x) hf, by simpa using hn, ?_, ?_⟩
        · simp only [List.mem_cons]
          rintro g (rfl | hg)
          · exact List.isChain_singleton _
          · exact hc _ (List.mem_cons.mpr hg)
        · apply List.isChain_cons.mpr
          refine ⟨?_, hb⟩
          intro g hg
          have e : y :: zs = g := by simpa using hg
          subst g
          exact ⟨by simp, by simp, Bool.eq_false_iff.mpr hr⟩

private theorem key_eq_of_chain {β : Type} [BEq β] [LawfulBEq β] {key : ℤ → β}
    {x : ℤ} {xs : List ℤ} (h : (x :: xs).IsChain fun a b => (key a == key b) = true) :
    ∀ y ∈ x :: xs, key y = key x := by
  induction xs generalizing x with
  | nil => simp
  | cons z zs ih =>
    rw [List.isChain_cons_cons] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · exact (ih h.2 y hy).trans (beq_iff_eq.mp h.1).symm

private theorem splitBy_reverse_key {β : Type} [BEq β] [LawfulBEq β] (key : ℤ → β)
    (xs : List ℤ) :
    xs.reverse.splitBy (fun a b => key a == key b) =
      (xs.splitBy (fun a b => key a == key b)).reverse.map List.reverse := by
  let r := fun a b => key a == key b
  let gs := xs.splitBy r
  have hs : gs.flatten = xs := List.flatten_splitBy r xs
  apply List.splitBy_eq_iff.mpr
  refine ⟨by change xs.reverse = (gs.reverse.map List.reverse).flatten
             rw [List.map_reverse, ← List.reverse_flatten, hs], ?_, ?_, ?_⟩
  · simp [List.mem_map]
  · intro g hg
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
    rw [List.isChain_reverse]
    exact (List.isChain_of_mem_splitBy (r := r) (List.mem_reverse.mp hh)).imp
      (fun a b hab => (Bool.beq_comm (a := key b)).trans hab)
  · rw [List.isChain_map, List.isChain_reverse]
    apply (List.isChain_getLast_head_splitBy r xs).imp
    rintro a b ⟨ha, hb, h⟩
    refine ⟨by simpa, by simpa, ?_⟩
    rw [List.getLast_reverse, List.head_reverse]
    exact (Bool.beq_comm (a := key (b.head hb))).trans h

/-- Splits a reflected half at its final run, with one merged group in the middle. -/
theorem runsBy_reflect_append {β : Type} [BEq β] [LawfulBEq β] (key : ℤ → β)
    (p c : List ℤ) (hc : c ≠ []) (hchain : c.IsChain fun x y => (key x == key y) = true)
    (hb : ∀ x ∈ p.getLast?, ∀ y ∈ c.head?, key x ≠ key y) :
    runsBy key ((p ++ c) ++ (p ++ c).reverse) =
      runsBy key p ++ (c ++ c.reverse) :: ((runsBy key p).reverse.map List.reverse) := by
  let r := fun x y => key x == key y
  have hcR : c.reverse.IsChain fun x y => r x y := by
    rw [List.isChain_reverse]
    exact hchain.imp fun a b hab => (Bool.beq_comm (a := key b)).trans hab
  have hcc : (c ++ c.reverse).IsChain fun x y => r x y := by
    refine hchain.append hcR ?_
    intro x hx y hy
    have hx' := List.getLast_of_mem_getLast? hx
    have hy' := List.head_of_mem_head? hy
    rw [List.head_reverse] at hy'
    have hxy : x = y := hx'.symm.trans hy'
    simp [hxy]
  have hbL : ∀ x ∈ p.getLast?, ∀ y ∈ (c ++ c.reverse).head?, r x y = false := by
    intro x hx y hy
    apply Bool.eq_false_iff.mpr
    exact fun he => hb x hx y (by simpa [List.head?_append, hc] using hy) (beq_iff_eq.mp he)
  have hbR : ∀ x ∈ (c ++ c.reverse).getLast?, ∀ y ∈ p.reverse.head?, r x y = false := by
    intro x hx y hy
    rw [List.getLast?_append, List.getLast?_reverse] at hx
    rw [List.head?_reverse] at hy
    apply Bool.eq_false_iff.mpr
    apply fun he => hb y hy x ?_ (beq_iff_eq.mp he).symm
    cases c with
    | nil => contradiction
    | cons z zs => simpa using hx
  simp only [runsBy_eq_splitBy, List.reverse_append]
  change ((p ++ c) ++ (c.reverse ++ p.reverse)).splitBy r = _
  rw [List.append_assoc p, ← List.append_assoc c, List.splitBy_append]
  · rw [List.splitBy_append hbR, List.splitBy_of_isChain (by simp [hc]) hcc,
      splitBy_reverse_key]
    rfl
  · intro x hx y hy
    apply hbL x hx y
    simpa [List.head?_append, hc] using hy

/-- A list with equally many entries on each side has the indicated middle entry. -/
theorem getD_middle {α : Type} (before after : List α) (middle fallback : α)
    (h : before.length = after.length) :
    (before ++ middle :: after).getD (((before ++ middle :: after).length - 1) / 2)
      fallback = middle := by
  have hi : ((before ++ middle :: after).length - 1) / 2 = before.length := by
    simp only [List.length_append, List.length_cons]
    omega
  rw [hi]
  simp [List.getD_eq_getElem?_getD]

/-- The compression used by the source's width pattern. -/
def compressWidths (l : List ℤ) : List ℤ := (runsBy id l).map (fun g => g.headD 0)

private theorem compressWidths_append (a b : List ℤ)
    (h : ∀ x ∈ a.getLast?, ∀ y ∈ b.head?, x ≠ y) :
    compressWidths (a ++ b) = compressWidths a ++ compressWidths b := by
  simp only [compressWidths, runsBy_eq_splitBy, id_eq]
  rw [List.splitBy_append, List.map_append]
  intro x hx y hy
  simpa using h x hx y hy

private theorem headD_eq_getLastD_of_eq_chain {l : List ℤ}
    (h : l.IsChain fun x y => (x == y) = true) : l.headD 0 = l.getLastD 0 := by
  cases l with
  | nil => rfl
  | cons x xs =>
    have hl := List.getLast_mem (l := x :: xs) (by simp)
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]
    exact (key_eq_of_chain (key := id) h _ hl).symm

private theorem compressWidths_reverse (l : List ℤ) :
    compressWidths l.reverse = (compressWidths l).reverse := by
  simp only [compressWidths, runsBy_eq_splitBy]
  rw [splitBy_reverse_key, ← List.map_reverse, List.map_map]
  apply List.map_congr_left
  intro g hg
  have hh := List.isChain_of_mem_splitBy (List.mem_reverse.mp hg)
  cases g with
  | nil => rfl
  | cons x xs =>
    change (x :: xs).reverse.headD 0 = (x :: xs).headD 0
    rw [List.headD_eq_head?_getD, List.head?_reverse, ← List.getLastD_eq_getLast?]
    exact (headD_eq_getLastD_of_eq_chain hh).symm

private theorem head?_compressWidths (l : List ℤ) :
    (compressWidths l).head? = l.head? := by
  cases l with
  | nil => rfl
  | cons x xs =>
    obtain ⟨ys, gs, h⟩ := runsBy_cons_exists id x xs
    simp [compressWidths, h]

private theorem getLast?_compressWidths (l : List ℤ) :
    (compressWidths l).getLast? = l.getLast? := by
  rw [← List.head?_reverse, ← compressWidths_reverse, head?_compressWidths, List.head?_reverse]

private theorem mem_compressWidths (l : List ℤ) (x : ℤ) :
    x ∈ compressWidths l ↔ x ∈ l := by
  simp only [compressWidths, runsBy_eq_splitBy, List.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hn := List.ne_nil_of_mem_splitBy (r := fun a b : ℤ => id a == id b) hg
    rw [← List.flatten_splitBy (fun a b : ℤ => id a == id b) l]
    apply List.mem_flatten.mpr
    exact ⟨g, hg, by cases g <;> simp_all⟩
  · intro hx
    have hxl : x ∈ (l.splitBy (fun a b : ℤ => id a == id b)).flatten := by simpa using hx
    obtain ⟨g, hg, hxg⟩ := List.mem_flatten.mp hxl
    cases g with
    | nil => simp at hxg
    | cons y ys =>
      have hk := key_eq_of_chain (key := id) (List.isChain_of_mem_splitBy hg) x hxg
      exact ⟨y :: ys, hg, hk.symm⟩

private theorem compressWidths_reflect_parts {β : Type} [BEq β] [LawfulBEq β]
    (key : ℤ → β) (p c : List ℤ) (hc : c ≠ [])
    (hb : ∀ x ∈ p.getLast?, ∀ y ∈ c.head?, key x ≠ key y) :
    compressWidths ((p ++ c) ++ (p ++ c).reverse) =
      compressWidths p ++ (compressWidths (c ++ c.reverse) ++ (compressWidths p).reverse) := by
  have hbL : ∀ x ∈ p.getLast?, ∀ y ∈ (c ++ c.reverse ++ p.reverse).head?,
      key x ≠ key y := by
    intro x hx y hy
    apply hb x hx y
    cases c with
    | nil => contradiction
    | cons z zs => simpa using hy
  have hbR : ∀ x ∈ (c ++ c.reverse).getLast?, ∀ y ∈ p.reverse.head?, key x ≠ key y := by
    intro x hx y hy he
    rw [List.getLast?_append, List.getLast?_reverse] at hx
    rw [List.head?_reverse] at hy
    apply hb y hy x _ he.symm
    cases c with
    | nil => contradiction
    | cons z zs => simpa using hx
  rw [List.reverse_append, List.append_assoc p, ← List.append_assoc c,
    compressWidths_append _ _ (fun x hx y hy e => hbL x hx y hy (congrArg key e)),
    compressWidths_append _ _ (fun x hx y hy e => hbR x hx y hy (congrArg key e)),
    compressWidths_reverse]

/-- Compressing equal widths preserves the middle group of the coarser run partition,
up to compression of the entries within that group. -/
theorem compressed_reflect_middle {β : Type} [BEq β] [LawfulBEq β]
    (key : ℤ → β) (p c : List ℤ) (hc : c ≠ [])
    (hchain : c.IsChain fun x y => (key x == key y) = true)
    (hb : ∀ x ∈ p.getLast?, ∀ y ∈ c.head?, key x ≠ key y) :
    let gs := runsBy key (compressWidths ((p ++ c) ++ (p ++ c).reverse))
    gs.getD ((gs.length - 1) / 2) [] = compressWidths (c ++ c.reverse) := by
  dsimp only
  rw [compressWidths_reflect_parts key p c hc hb]
  let r := fun x y => key x == key y
  have hbL : ∀ x ∈ (compressWidths p).getLast?,
      ∀ y ∈ (compressWidths (c ++ c.reverse) ++ (compressWidths p).reverse).head?,
        r x y = false := by
    intro x hx y hy
    rw [getLast?_compressWidths] at hx
    rw [List.head?_append, head?_compressWidths] at hy
    apply Bool.eq_false_iff.mpr
    intro he
    apply hb x hx y _ (beq_iff_eq.mp he)
    cases c with
    | nil => contradiction
    | cons z zs => simpa using hy
  have hbR : ∀ x ∈ (compressWidths (c ++ c.reverse)).getLast?,
       ∀ y ∈ (compressWidths p).reverse.head?, r x y = false := by
    intro x hx y hy
    rw [getLast?_compressWidths, List.getLast?_append, List.getLast?_reverse] at hx
    rw [List.head?_reverse, getLast?_compressWidths] at hy
    apply Bool.eq_false_iff.mpr
    intro he
    apply hb y hy x _ (beq_iff_eq.mp he).symm
    cases c with
    | nil => contradiction
    | cons z zs => simpa using hx
  have hn : compressWidths (c ++ c.reverse) ≠ [] := by
    cases c with
    | nil => contradiction
    | cons z zs =>
      intro h
      have hz := (mem_compressWidths _ z).mpr (by simp : z ∈ (z :: zs) ++ (z :: zs).reverse)
      rw [h] at hz
      exact List.not_mem_nil hz
  have hcc : (compressWidths (c ++ c.reverse)).IsChain fun x y => r x y := by
    cases c with
    | nil => contradiction
    | cons z zs =>
      have hall : ∀ x ∈ compressWidths ((z :: zs) ++ (z :: zs).reverse), key x = key z := by
        intro x hx
        apply key_eq_of_chain hchain x
        have hxm := (mem_compressWidths _ x).mp hx
        exact (List.mem_append.mp hxm).elim id List.mem_reverse.mp
      rw [List.isChain_iff_getElem]
      intro i hi
      have e₁ := hall _ (List.getElem_mem (n := i) (by omega))
      have e₂ := hall _ (List.getElem_mem (n := i + 1) hi)
      exact beq_iff_eq.mpr (e₁.trans e₂.symm)
  simp only [runsBy_eq_splitBy]
  change let gs := (compressWidths p ++
    (compressWidths (c ++ c.reverse) ++ (compressWidths p).reverse)).splitBy r
    gs.getD ((gs.length - 1) / 2) [] = _
  rw [List.splitBy_append hbL, List.splitBy_append hbR,
    List.splitBy_of_isChain hn hcc, splitBy_reverse_key]
  apply getD_middle
  simp [r]

/-- Every entry of a nonempty terminal run of nonzero widths is one if
the source accepts its compressed central width. -/
theorem centralWidthOne_terminal {n : ℕ} {p c : List ℤ}
    (hw : widths n = p ++ c) (hc : c ≠ []) (hnz : ∀ x ∈ c, x ≠ 0)
    (hb : ∀ x ∈ p.getLast?, x = 0) (h : centralWidthOne n = true) :
    ∀ x ∈ c, x = 1 := by
  let key := fun x : ℤ => x != 0
  have hchain : c.IsChain fun x y => (key x == key y) = true := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have h₁ := hnz _ (List.getElem_mem (n := i) (by omega))
    have h₂ := hnz _ (List.getElem_mem (n := i + 1) hi)
    have e₁ : key c[i] = true := bne_iff_ne.mpr h₁
    have e₂ : key c[i + 1] = true := bne_iff_ne.mpr h₂
    simp [e₁, e₂]
  have hboundary : ∀ x ∈ p.getLast?, ∀ y ∈ c.head?, key x ≠ key y := by
    intro x hx y hy
    simp [key, hb x hx, hnz y (List.mem_of_mem_head? hy)]
  have hmiddle := compressed_reflect_middle key p c hc hchain hboundary
  change (let gs := runsBy key (compressWidths (widths n ++ (widths n).reverse))
    (gs.getD ((gs.length - 1) / 2) [] == [1]) = true) at h
  dsimp only at h
  rw [hw] at h
  rw [beq_iff_eq, hmiddle] at h
  intro x hx
  have hxm : x ∈ compressWidths (c ++ c.reverse) :=
    (mem_compressWidths _ x).mpr (List.mem_append_left _ hx)
  simpa [h] using hxm

/-- A nonempty terminal run consisting solely of ones passes the source's
central-width test. -/
theorem centralWidthOne_of_terminal_ones {n : ℕ} {p c : List ℤ}
    (hw : widths n = p ++ c) (hc : c ≠ []) (hones : ∀ x ∈ c, x = 1)
    (hb : ∀ x ∈ p.getLast?, x = 0) : centralWidthOne n = true := by
  let key := fun x : ℤ => x != 0
  have hchain : c.IsChain fun x y => (key x == key y) = true := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [hones _ (List.getElem_mem (n := i) (by omega)),
      hones _ (List.getElem_mem (n := i + 1) hi)]
    rfl
  have hboundary : ∀ x ∈ p.getLast?, ∀ y ∈ c.head?, key x ≠ key y := by
    intro x hx y hy
    simp [key, hb x hx, hones y (List.mem_of_mem_head? hy)]
  have hmiddle := compressed_reflect_middle key p c hc hchain hboundary
  change (let gs := runsBy key (compressWidths (widths n ++ (widths n).reverse))
    (gs.getD ((gs.length - 1) / 2) [] == [1]) = true)
  dsimp only
  rw [hw, beq_iff_eq, hmiddle]
  have hall : ∀ x ∈ c ++ c.reverse, x = 1 := by
    intro x hx
    exact (List.mem_append.mp hx).elim (hones x) (fun h => hones x (List.mem_reverse.mp h))
  have hconst : (c ++ c.reverse).IsChain fun x y => (id x == id y) = true := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [hall _ (List.getElem_mem (n := i) (by omega)),
      hall _ (List.getElem_mem (n := i + 1) hi)]
    rfl
  rw [compressWidths, runsBy_eq_splitBy, List.splitBy_of_isChain (by simp [hc]) hconst]
  have hh : (c ++ c.reverse).headD 0 = 1 := by
    cases c with
    | nil => contradiction
    | cons x xs => exact hones x (by simp)
  simp only [List.map_cons, List.map_nil, hh]

private theorem exists_terminal_key_run {β : Type} [BEq β] [LawfulBEq β]
    (key : ℤ → β) {l : List ℤ} (hl : l ≠ []) :
    ∃ p c : List ℤ, l = p ++ c ∧ c ≠ [] ∧
      (c.IsChain fun x y => (key x == key y) = true) ∧
      (∀ x ∈ p.getLast?, ∀ y ∈ c.head?, key x ≠ key y) := by
  let r := fun x y => key x == key y
  obtain hnil | ⟨gs, c, hgs⟩ := (l.splitBy r).eq_nil_or_concat'
  · exact (hl (List.splitBy_eq_nil.mp hnil)).elim
  have hs : l.splitBy r = gs ++ [c] := hgs
  obtain ⟨hf, hn, hc, hb⟩ := List.splitBy_eq_iff.mp hs
  refine ⟨gs.flatten, c, by simpa using hf, ?_, hc c (by simp), ?_⟩
  · intro e
    exact hn (by simp [e])
  · intro x hx y hy he
    obtain hnil | ⟨ps, g, hg⟩ := gs.eq_nil_or_concat'
    · simp [hnil] at hx
    · subst gs
      have hgn : g ≠ [] := fun e => hn (by simp [e])
      have hxg : x ∈ g.getLast? := by
        simpa [List.getLast?_eq_some_getLast hgn] using hx
      obtain ⟨_, hc', hfalse⟩ := hb.rel_getLast_head_of_append
        (l₁ := ps ++ [g]) (l₂ := [c]) (by simp) (by simp)
      have hx' := List.getLast_of_mem_getLast? hxg
      have hy' := List.head_of_mem_head? hy
      simp only [List.getLast_append_singleton, List.head_cons] at hfalse
      change (key (g.getLast hgn) == key (c.head hc')) = false at hfalse
      rw [hx', hy', he, beq_self_eq_true] at hfalse
      contradiction

/-- If the source accepts the central width, the last width of the half is one. -/
theorem centralWidthOne_getLastD {n : ℕ} (h : centralWidthOne n = true) :
    (widths n).getLastD 0 = 1 := by
  let key := fun x : ℤ => x != 0
  have hw : widths n ≠ [] := by
    intro e
    simp [centralWidthOne, widthPattern, e, runsBy] at h
  obtain ⟨p, c, e, hc, hchain, hb⟩ := exists_terminal_key_run key hw
  have hm := compressed_reflect_middle key p c hc hchain hb
  change (let gs := runsBy key (compressWidths (widths n ++ (widths n).reverse))
    (gs.getD ((gs.length - 1) / 2) [] == [1]) = true) at h
  dsimp only at h
  rw [e, beq_iff_eq, hm] at h
  have hmLast : c.getLast hc ∈ compressWidths (c ++ c.reverse) :=
    (mem_compressWidths _ _).mpr (List.mem_append_left _ (List.getLast_mem hc))
  rw [h] at hmLast
  rw [e, List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_eq_some_getLast hc]
  simpa using hmLast

private theorem modify_at_append_length {α : Type} (left right : List α) (middle : α)
    (f : α → α) :
    (left ++ middle :: right).modify left.length f = left ++ f middle :: right := by
  induction left with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- The computed parts are the sums of the prefix runs, the corrected terminal
run area, and the prefix sums in reverse order. -/
theorem partsSRS_terminal_mirror {n : ℕ} {p c : List ℤ}
    (hw : List.zipWith (· * ·) (widths n) (legs n) = p ++ c)
    (hc : c ≠ []) (hnz : ∀ x ∈ c, x ≠ 0) (hb : ∀ x ∈ p.getLast?, x = 0) :
    let left := ((runsBy (fun x => x != 0) p).filter
      (fun g => g.headD 0 != 0)).map List.sum
    partsSRS n = left ++ (2 * c.sum - (widths n).getLastD 0) :: left.reverse := by
  intro left
  let key := fun x : ℤ => x != 0
  let keep := fun g : List ℤ => key (g.headD 0)
  let gs := runsBy key p
  have hleft : left = (gs.filter keep).map List.sum := rfl
  have hchain : c.IsChain fun x y => (key x == key y) = true := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have e₁ : key c[i] = true := bne_iff_ne.mpr (hnz _ (List.getElem_mem (n := i) (by omega)))
    have e₂ : key c[i + 1] = true := bne_iff_ne.mpr (hnz _ (List.getElem_mem hi))
    simp [e₁, e₂]
  have hboundary : ∀ x ∈ p.getLast?, ∀ y ∈ c.head?, key x ≠ key y := by
    intro x hx y hy
    simp [key, hb x hx, hnz y (List.mem_of_mem_head? hy)]
  have hkeep : keep (c ++ c.reverse) = true := by
    cases c with
    | nil => contradiction
    | cons x xs => exact bne_iff_ne.mpr (hnz x (by simp))
  have hkeepRev : ∀ g ∈ gs.reverse, keep g.reverse = keep g := by
    intro g hg
    have hg' : g ∈ p.splitBy (fun x y => key x == key y) := by
      simpa [gs, runsBy_eq_splitBy] using List.mem_reverse.mp hg
    cases g with
    | nil => rfl
    | cons x xs =>
      have e := key_eq_of_chain (key := key) (List.isChain_of_mem_splitBy hg')
        _ (List.getLast_mem (l := x :: xs) (by simp))
      change key ((x :: xs).reverse.headD 0) = key x
      rw [List.headD_eq_head?_getD, List.head?_reverse,
        List.getLast?_eq_some_getLast (by simp)]
      exact e
  have hright :
      (((gs.reverse.map List.reverse).filter keep).map List.sum) = left.reverse := by
    have he : gs.reverse.filter (keep ∘ List.reverse) = gs.reverse.filter keep :=
      List.filter_congr hkeepRev
    rw [List.filter_map, he, List.map_map, List.filter_reverse]
    change ((gs.filter keep).reverse.map (List.sum ∘ List.reverse)) =
      ((gs.filter keep).map List.sum).reverse
    rw [List.map_reverse]
    exact congrArg List.reverse (List.map_congr_left (fun g _ => List.sum_reverse g))
  have hsum : (c ++ c.reverse).sum = 2 * c.sum := by
    simp [List.sum_append, List.sum_reverse, two_mul]
  have hparts : partsSRS n =
      (left ++ (2 * c.sum) :: left.reverse).modify
        (((left ++ (2 * c.sum) :: left.reverse).length - 1) / 2)
        (fun s => s - (widths n).getLastD 0) := by
    unfold partsSRS
    dsimp only
    rw [hw, runsBy_reflect_append key p c hc hchain hboundary]
    let groupAreas := ((gs ++ (c ++ c.reverse) :: gs.reverse.map List.reverse).filter keep).map List.sum
    change groupAreas.modify ((groupAreas.length - 1) / 2) _ = _
    dsimp only [groupAreas]
    simp only [List.filter_append, List.filter_cons, hkeep, ite_true, List.map_append,
      List.map_cons, hright, hsum, ← hleft]
  have hi : ((left ++ (2 * c.sum) :: left.reverse).length - 1) / 2 = left.length := by
    simp only [List.length_append, List.length_cons, List.length_reverse]
    omega
  rw [hparts, hi, modify_at_append_length]

/-- The middle nonzero run contributes twice its half sum, minus the final width. -/
theorem centralArea_terminal {n : ℕ} {p c : List ℤ}
    (hw : List.zipWith (· * ·) (widths n) (legs n) = p ++ c)
    (hc : c ≠ []) (hnz : ∀ x ∈ c, x ≠ 0) (hb : ∀ x ∈ p.getLast?, x = 0) :
    centralArea n = 2 * c.sum - (widths n).getLastD 0 := by
  unfold centralArea
  dsimp only
  have h := partsSRS_terminal_mirror hw hc hnz hb
  dsimp only at h
  rw [h]
  apply getD_middle
  simp

/-- The source's central data at the square of the smallest positive root. -/
theorem central_control_one :
    centralWidthOne (1 ^ 2) = true ∧ centralArea (1 ^ 2) = 1 ∧ partsSRS (1 ^ 2) = [1] := by
  repeat' constructor <;> decide +kernel


end OMA.S_oeis_a377654

namespace OMA.S_oeis_a377654

def legEndpoint (n k : ℕ) : ℤ :=
  Int.ceil (((n : ℚ) + 1) / (k : ℚ) - ((k : ℚ) + 1) / 2)

theorem legEndpoint_eq_tail_of_in_row {n k : ℕ} (hk : 1 ≤ k)
    (h : k * (k + 1) ≤ 2 * n) :
    legEndpoint n k = OMA.S_oeis_a244579.srsLegTail n k := by
  rw [OMA.S_oeis_a244579.srsLegTail, ite_eq_left ⟨hk, h⟩]
  let a := 2 * (n + 1) - k * (k + 1) + 2 * k - 1
  let q := a / (2 * k)
  change legEndpoint n k = (q : ℤ)
  have hdiv := Nat.div_add_mod a (2 * k)
  have hmod := Nat.mod_lt a (show 0 < 2 * k by omega)
  have ha : a + k * (k + 1) = 2 * (n + 1) + 2 * k - 1 := by
    dsimp [a]
    omega
  have hq₁ : 2 * k * q + k * (k + 1) < 2 * (n + 1) + 2 * k := by
    change 2 * k * (a / (2 * k)) + k * (k + 1) < _
    omega
  have hq₂ : 2 * (n + 1) ≤ 2 * k * q + k * (k + 1) := by
    change _ ≤ 2 * k * (a / (2 * k)) + k * (k + 1)
    omega
  have hq₁' : 2 * (k : ℚ) * q + (k : ℚ) * (k + 1) < 2 * (n + 1) + 2 * (k : ℚ) := by
    exact_mod_cast hq₁
  have hq₂' : (2 : ℚ) * (n + 1) ≤ 2 * (k : ℚ) * q + (k : ℚ) * (k + 1) := by
    exact_mod_cast hq₂
  have hk' : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  apply Int.ceil_eq_iff.mpr
  push_cast
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hk']
    nlinarith only [hq₁']
  · rw [sub_le_iff_le_add, div_le_iff₀ hk']
    nlinarith only [hq₂']


theorem le_row_iff {n k : ℕ} : k ≤ row n ↔ k * (k + 1) ≤ 2 * n := by
  have hs : 1 ≤ Nat.sqrt (8 * n + 1) := Nat.le_sqrt.mpr (by omega)
  calc
    k ≤ row n ↔ 2 * k + 1 ≤ Nat.sqrt (8 * n + 1) := by unfold row; omega
    _ ↔ (2 * k + 1) * (2 * k + 1) ≤ 8 * n + 1 := Nat.le_sqrt
    _ ↔ k * (k + 1) ≤ 2 * n := by constructor <;> intro h <;> nlinarith only [h]

theorem legEndpoint_at_seam (n : ℕ) : legEndpoint n (row n + 1) = 0 := by
  let k := row n + 1
  have hupper : 2 * n < k * (k + 1) := by
    exact lt_of_not_ge (fun h => by have := le_row_iff.mpr h; dsimp [k] at this; omega)
  have hlower : row n * (row n + 1) ≤ 2 * n := le_row_iff.mp le_rfl
  have h₁ : (2 : ℚ) * (n + 1) ≤ (k : ℚ) * (k + 1) := by
    have hp : (k * (k + 1)) % 2 = 0 := by
      rw [Nat.mul_mod, Nat.add_mod k 1 2]
      have := Nat.mod_lt k (by decide : 0 < 2)
      have hp : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hp with hp | hp <;> simp [hp]
    exact_mod_cast (show 2 * (n + 1) ≤ k * (k + 1) by omega)
  have h₂ : (row n : ℚ) * ((row n : ℚ) + 1) ≤ 2 * (n : ℚ) := by
    exact_mod_cast hlower
  have hk : (0 : ℚ) < k := by dsimp [k]; positivity
  change legEndpoint n k = 0
  apply Int.ceil_eq_iff.mpr
  push_cast
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hk]
    dsimp [k]
    push_cast
    nlinarith only [h₂]
  · rw [sub_le_iff_le_add, div_le_iff₀ hk]
    nlinarith only [h₁]

theorem legEndpoint_eq_tail_at_seam (n : ℕ) :
    legEndpoint n (row n + 1) = OMA.S_oeis_a244579.srsLegTail n (row n + 1) := by
  rw [legEndpoint_at_seam, OMA.S_oeis_a244579.srsLegTail, ite_eq_right]
  · rfl
  · exact fun h => Nat.not_succ_le_self _ (le_row_iff.mpr h.2)

theorem legEndpoint_eq_tail {n k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ row n + 1) :
    legEndpoint n k = OMA.S_oeis_a244579.srsLegTail n k := by
  by_cases h : k ≤ row n
  · exact legEndpoint_eq_tail_of_in_row hk (le_row_iff.mp h)
  · obtain rfl : k = row n + 1 := by omega
    exact legEndpoint_eq_tail_at_seam n

theorem legs_eq_endpoint_differences (n : ℕ) :
    legs n = (List.range (row n)).map
      (fun i => legEndpoint n (i + 1) - legEndpoint n (i + 2)) := by
  unfold legs
  apply List.map_congr_left
  intro i _
  unfold legEndpoint
  push_cast
  congr 2; ring

theorem legs_eq_tail_differences (n : ℕ) :
    legs n = (List.range (row n)).map
      (fun i => (OMA.S_oeis_a244579.srsLegTail n (i + 1) : ℤ) -
        OMA.S_oeis_a244579.srsLegTail n (i + 2)) := by
  rw [legs_eq_endpoint_differences]
  apply List.map_congr_left
  intro i hi
  have hir := List.mem_range.mp hi
  rw [legEndpoint_eq_tail (by omega : 1 ≤ i + 1) (by omega),
    legEndpoint_eq_tail (by omega : 1 ≤ i + 2) (by omega)]

theorem legEndpoint_sub_pos {n k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ row n) :
    0 < legEndpoint n k - legEndpoint n (k + 1) := by
  have hkpos : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk₁ : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  have hkr' : (k : ℚ) * ((k : ℚ) + 1) ≤ 2 * (n : ℚ) := by
    exact_mod_cast le_row_iff.mp hkr
  let x : ℚ := (n + 1 : ℚ) / k - ((k : ℚ) + 1) / 2
  let y : ℚ := (n + 1 : ℚ) / ((k : ℚ) + 1) - ((k : ℚ) + 2) / 2
  have hxy : y + 1 ≤ x := by
    dsimp [x, y]
    field_simp
    nlinarith only [hkr']
  have hmono := Int.ceil_mono hxy
  unfold legEndpoint
  push_cast
  rw [show (k : ℚ) + 1 + 1 = (k : ℚ) + 2 by ring]
  change 0 < Int.ceil x - Int.ceil y
  rw [← Int.cast_one (R := ℚ), Int.ceil_add_intCast] at hmono
  omega


@[simp]
theorem legs_length (n : ℕ) : (legs n).length = row n := by
  simp [legs]

theorem getElem_legs (n i : ℕ) (hi : i < (legs n).length) :
    (legs n)[i] = legEndpoint n (i + 1) - legEndpoint n (i + 2) := by
  simp [legs_eq_endpoint_differences]

theorem leg_pos_of_mem {n : ℕ} {l : ℤ} (h : l ∈ legs n) : 0 < l := by
  rw [legs_eq_endpoint_differences] at h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have hir := List.mem_range.mp hi
  exact legEndpoint_sub_pos (by omega) (by omega)

theorem tail_natSub_eq_endpoint_sub {n k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ row n) :
    ((OMA.S_oeis_a244579.srsLegTail n k - OMA.S_oeis_a244579.srsLegTail n (k + 1) : ℕ) : ℤ)
      = legEndpoint n k - legEndpoint n (k + 1) := by
  have h₁ := legEndpoint_eq_tail hk (show k ≤ row n + 1 by omega)
  have h₂ := legEndpoint_eq_tail (show 1 ≤ k + 1 by omega) (show k + 1 ≤ row n + 1 by omega)
  have hpos := legEndpoint_sub_pos hk hkr
  rw [h₁, h₂] at hpos
  rw [h₁, h₂, Nat.cast_sub]
  exact_mod_cast le_of_lt (sub_pos.mp hpos)

theorem legs_eq_nat_lengths (n : ℕ) :
    legs n = (List.range (row n)).map
      (fun i => ((OMA.S_oeis_a244579.srsLegTail n (i + 1) -
        OMA.S_oeis_a244579.srsLegTail n (i + 2) : ℕ) : ℤ)) := by
  rw [legs_eq_endpoint_differences]
  apply List.map_congr_left
  intro i hi
  have hir := List.mem_range.mp hi
  exact (tail_natSub_eq_endpoint_sub (by omega : 1 ≤ i + 1) (by omega)).symm

open scoped BigOperators in
theorem sum_legEndpoint_sub (n d length : ℕ) :
    (∑ i ∈ Finset.range length, (legEndpoint n (d + i) - legEndpoint n (d + i + 1))) =
      legEndpoint n d - legEndpoint n (d + length) := by
  induction length with
  | zero => simp
  | succ length ih => rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]; omega

open scoped BigOperators in
theorem sum_legEndpoint_sub_to_seam {n d : ℕ} (hd : d ≤ row n + 1) :
    (∑ i ∈ Finset.range (row n + 1 - d), (legEndpoint n (d + i) -
      legEndpoint n (d + i + 1))) = legEndpoint n d := by
  rw [sum_legEndpoint_sub, show d + (row n + 1 - d) = row n + 1 by omega,
    legEndpoint_at_seam, sub_zero]

theorem legEndpoint_at_odd_square_root {m : ℕ} (hm : m % 2 = 1) :
    2 * legEndpoint (m ^ 2) m = (m : ℤ) + 1 := by
  let t := m / 2
  have hmt : m = 2 * t + 1 := by dsimp [t]; omega
  have hmq : (m : ℚ) = 2 * (t : ℚ) + 1 := by exact_mod_cast hmt
  have hmpos : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hceil : legEndpoint (m ^ 2) m = (t : ℤ) + 1 := by
    apply Int.ceil_eq_iff.mpr
    push_cast
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hmpos]
      rw [hmq]
      nlinarith only
    · rw [sub_le_iff_le_add, div_le_iff₀ hmpos]
      rw [hmq]
      nlinarith only [show (0 : ℚ) ≤ t by positivity]
  rw [hceil]
  omega

end OMA.S_oeis_a377654

namespace OMA.S_oeis_a377654

theorem centralArea_mem_of_rootQualifies {m : ℕ} (hm : rootQualifies m = true) :
    centralArea (m ^ 2) ∈ partsSRS (m ^ 2) := by
  have hroot : (0 < m ∧ centralWidthOne (m ^ 2) = true) ∧
      centralArea (m ^ 2) = (m : ℤ) := by
    simpa [rootQualifies, Bool.and_eq_true] using hm
  have hlen : 0 < (partsSRS (m ^ 2)).length := by
    by_contra! h
    have hnil : partsSRS (m ^ 2) = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    have harea := hroot.2
    simp [centralArea, hnil] at harea
    omega
  have hi : ((partsSRS (m ^ 2)).length - 1) / 2 < (partsSRS (m ^ 2)).length := by omega
  unfold centralArea
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _

/-- The two source claims follow from the corresponding rootwise assertions. -/
theorem main_of_rootwise
    (hpred : ∀ m, rootQualifies m = true ↔ qualifiesA244579 m = true)
    (hinf : (Set.ofPred (fun m => rootQualifies m = true)).Infinite)
    (hmin : ∀ m, rootQualifies m = true → ∀ s ∈ partsSRS (m ^ 2),
      s ≠ centralArea (m ^ 2) → centralArea (m ^ 2) < s) :
    (∀ n : ℕ, 1 ≤ n →
      IsLeast {s : ℤ | s ∈ partsSRS (a n)} (centralArea (a n))) ∧
    (∀ n : ℕ, 1 ≤ n → a n = (b n) ^ 2) := by
  constructor
  · intro n _
    let m := Nat.nth (fun m => rootQualifies m = true) (n - 1)
    have hm : rootQualifies m = true := Nat.nth_mem_of_infinite hinf _
    change IsLeast {s : ℤ | s ∈ partsSRS (m ^ 2)} (centralArea (m ^ 2))
    refine ⟨centralArea_mem_of_rootQualifies hm, ?_⟩
    intro s hs
    by_cases heq : s = centralArea (m ^ 2)
    · exact heq.ge
    · exact (hmin m hm s hs heq).le
  · intro n _
    have hp : (fun m => rootQualifies m = true) = (fun m => qualifiesA244579 m = true) := by
      funext m
      exact propext (hpred m)
    simp [a, b, hp]

/-- Qualifying odd primes suffice to make the root enumeration infinite. -/
theorem rootQualifies_infinite_of_odd_primes
    (hprime : ∀ p : ℕ, p.Prime → Odd p → rootQualifies p = true) :
    (Set.ofPred (fun m => rootQualifies m = true)).Infinite := by
  intro hfinite
  obtain ⟨N, hN⟩ := hfinite.bddAbove
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (max (N + 1) 3)
  have hpodd := hpp.odd_of_ne_two (by omega)
  have hmem : p ∈ Set.ofPred (fun m => rootQualifies m = true) := hprime p hpp hpodd
  have hpN := hN hmem
  omega

end OMA.S_oeis_a377654

/-!
# Exact part count for A377654

The append and replication lemmas for `countPosRunsAux` below are from the
Apache-2.0 Left to Solve proof `proofs/oeis-a244579.lean` at
`5e1a65e1a62661c03269f7793e9c95e727930e45`.
-/

namespace A377654

open OMA.S_oeis_a377654 OMA.S_oeis_a244579
private lemma countPosRunsAux_append (b : Bool) (l1 l2 : List ℤ) :
    countPosRunsAux b (l1 ++ l2) =
      countPosRunsAux b l1 +
      countPosRunsAux (match l1.getLast? with | none => b | some x => decide (0 < x)) l2 := by
  induction l1 generalizing b with
  | nil => simp [countPosRunsAux]
  | cons x xs ih =>
    simp only [List.cons_append, countPosRunsAux]
    cases xs with
    | nil =>
      by_cases hx : 0 < x <;> simp [countPosRunsAux, hx]
    | cons y ys =>
      have hlast : (x :: y :: ys).getLast? = (y :: ys).getLast? := rfl
      have hsome : (y :: ys).getLast? = some ((y :: ys).getLast (by simp)) :=
        List.getLast?_eq_getLast_of_ne_nil (by simp)
      rw [hlast]
      by_cases hx : 0 < x
      · simp only [hx, ↓reduceIte, ih true, hsome, add_assoc]
      · simp only [hx, ↓reduceIte, ih false, hsome]

private lemma countPosRunsAux_replicate (b : Bool) {n : ℕ} (hn : 1 ≤ n) (x : ℤ) :
    countPosRunsAux b (List.replicate n x) = countPosRunsAux b [x] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, countPosRunsAux]
    by_cases hx : 0 < x
    · rw [ite_eq_left hx, ih true]; simp [countPosRunsAux, hx]
    · rw [ite_eq_right hx, ih false]; simp [countPosRunsAux, hx]

private lemma countPosRunsAux_flatten_replicate (b : Bool) (L : List (ℕ × ℤ))
    (hpos : ∀ p ∈ L, 1 ≤ p.1) :
    countPosRunsAux b (L.map (fun p => List.replicate p.1 p.2)).flatten =
    countPosRunsAux b (L.map Prod.snd) := by
  induction L generalizing b with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, countPosRunsAux_append]
    have hp1 : 1 ≤ p.1 := hpos p (by simp)
    rw [countPosRunsAux_replicate b hp1 p.2]
    have hlast : (List.replicate p.1 p.2).getLast? = some p.2 := by
      obtain ⟨m, hm⟩ : ∃ m, p.1 = m + 1 := ⟨p.1 - 1, by omega⟩
      rw [hm, List.replicate_succ', List.getLast?_append_of_ne_nil _ (by simp)]
      rfl
    rw [hlast]
    have hih := ih (decide (0 < p.2)) (fun q hq => hpos q (List.mem_cons_of_mem p hq))
    rw [hih]
    by_cases h : 0 < p.2 <;> simp [countPosRunsAux, h]

private theorem runsBy_nonzero_cons (x : ℤ) (xs : List ℤ) :
    ∃ ys gs, runsBy (fun x => x != 0) (x :: xs) = (x :: ys) :: gs := by
  induction xs generalizing x with
  | nil => exact ⟨[], [], rfl⟩
  | cons y ys ih =>
    obtain ⟨zs, gs, h⟩ := ih y
    rw [runsBy, h, prependRun]
    split
    · exact ⟨y :: zs, gs, rfl⟩
    · exact ⟨[], (y :: zs) :: gs, rfl⟩

/-- For a nonnegative list, counting the source's nonzero groups agrees with
counting strictly positive runs in the sibling source. -/
theorem countPosRunsAux_eq_nonzero_runs (xs : List ℤ) (hn : ∀ x ∈ xs, 0 ≤ x) (b : Bool) :
    countPosRunsAux b xs + (if b = true ∧ 0 < xs.headD 0 then 1 else 0) =
      ((runsBy (fun x => x != 0) xs).filter (fun g => g.headD 0 != 0)).length := by
  induction xs generalizing b with
  | nil => simp [countPosRunsAux, runsBy]
  | cons x xs ih =>
    have hx : 0 ≤ x := hn x (by simp)
    have hbx : (x != 0) = decide (0 < x) := by
      by_cases hp : 0 < x
      · simp [hp, ne_of_gt hp]
      · simp [show x = 0 by omega]
    have htail := fun y hy => hn y (List.mem_cons_of_mem x hy)
    cases xs with
    | nil =>
      cases b <;> by_cases h : 0 < x <;>
        simp [countPosRunsAux, runsBy, prependRun, h, hbx]
    | cons y ys =>
      have hy : 0 ≤ y := htail y (by simp)
      have hby : (y != 0) = decide (0 < y) := by
        by_cases hp : 0 < y
        · simp [hp, ne_of_gt hp]
        · simp [show y = 0 by omega]
      obtain ⟨zs, gs, hr⟩ := runsBy_nonzero_cons y ys
      have ht := ih htail (decide (0 < x))
      rw [hr] at ht
      rw [runsBy, hr, prependRun, countPosRunsAux]
      cases b <;> by_cases hx' : 0 < x <;> by_cases hy' : 0 < y <;>
        simp [hbx, hby, hx', hy'] at ht ⊢ <;> omega

private theorem countPosRunsAux_eq_of_pos_profiles (a b : List ℤ) (state : Bool)
    (h : a.map (fun x => decide (0 < x)) = b.map (fun x => decide (0 < x))) :
    countPosRunsAux state a = countPosRunsAux state b := by
  induction a generalizing b state with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq, decide_eq_decide] at h
      by_cases hx : 0 < x
      · simp [countPosRunsAux, hx, h.1.mp hx, ih ys true h.2]
      · simp [countPosRunsAux, hx, mt h.1.mpr hx, ih ys false h.2]

private theorem countPosRunsAux_mirror_tail (xs : List ℤ) :
    countPosRunsAux false (xs ++ xs.reverse.tail) =
      countPosRunsAux false (xs ++ xs.reverse) := by
  cases he : xs.reverse with
  | nil => simp
  | cons x ys =>
    have hl : xs.getLast? = some x := by rw [← List.head?_reverse, he]; rfl
    rw [List.tail_cons, countPosRunsAux_append, countPosRunsAux_append, hl]
    by_cases hx : 0 < x <;> simp [countPosRunsAux, hx]

private theorem mirror_replicates (xs : List (ℕ × ℤ)) :
    ((xs.map (fun p => List.replicate p.1 p.2)).flatten).reverse =
      (xs.reverse.map (fun p => List.replicate p.1 p.2)).flatten := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp [List.reverse_append, List.reverse_cons, List.map_append,
      List.flatten_append, List.reverse_replicate, ih]

private theorem widths_nonneg {n : ℕ} (hn : 0 < n) : ∀ w ∈ widths n, 0 ≤ w := by
  have he : ∃ v q : ℕ, Odd q ∧ n = 2 ^ v * q := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h : n % 2 = 0
      · obtain ⟨v, q, hq, he⟩ := ih (n / 2) (by omega) (by omega)
        exact ⟨v + 1, q, hq, by rw [pow_succ', mul_assoc, ← he]; omega⟩
      · exact ⟨0, n, ⟨n / 2, by omega⟩, by simp⟩
  obtain ⟨v, q, hq, he⟩ := he
  rw [widths_eq_interval_counts hn hq he]
  rintro _ hw
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw
  exact Int.natCast_nonneg _

/-- The source's grouped area list counts the positive runs of the mirrored
list of unweighted leg widths. -/
theorem partsSRS_length_eq_mirrored_runs {n : ℕ} (hn : 0 < n) :
    (partsSRS n).length = countPosRunsAux false (widths n ++ (widths n).reverse) := by
  let w := widths n
  let l := legs n
  let half := List.zipWith (· * ·) w l
  have hw : ∀ x ∈ w, 0 ≤ x := widths_nonneg hn
  have hl : ∀ x ∈ l, 0 < x := fun _ hx => leg_pos_of_mem hx
  have hlen : w.length = l.length := by
    simp [w, l, widths_eq_sibling hn, legs_length, srsRowLen, row]
  have hhalf_len : half.length = w.length := by simp [half, hlen]
  have hhalf : ∀ x ∈ half, 0 ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_zipWith]
    exact mul_nonneg (hw _ (List.getElem_mem _)) (le_of_lt (hl _ (List.getElem_mem _)))
  have hmap : half.map (fun x => decide (0 < x)) = w.map (fun x => decide (0 < x)) := by
    apply List.ext_getElem (by simpa using hhalf_len)
    intro i hi hj
    simp only [List.getElem_map, half, List.getElem_zipWith, decide_eq_decide]
    exact mul_pos_iff_of_pos_right (hl _ (List.getElem_mem _))
  have hmir : ∀ x ∈ half ++ half.reverse, 0 ≤ x := by
    intro x hx
    exact (List.mem_append.mp hx).elim (hhalf x) (fun h => hhalf x (List.mem_reverse.mp h))
  simp only [partsSRS, List.length_modify, List.length_map]
  change ((runsBy (fun x => x != 0) (half ++ half.reverse)).filter
    (fun g => g.headD 0 != 0)).length = _
  have he := countPosRunsAux_eq_nonzero_runs (half ++ half.reverse) hmir false
  simp only [Bool.false_eq_true, false_and, ite_false, add_zero] at he
  rw [← he]
  apply countPosRunsAux_eq_of_pos_profiles
  change (half ++ half.reverse).map _ = (w ++ w.reverse).map _
  simp [List.map_append, List.map_reverse, hmap]

/-- The literal A377654 part count equals the earlier A244579 part count. -/
theorem partsSRS_length_eq_srsNumParts {n : ℕ} (hn : 0 < n) :
    (partsSRS n).length = srsNumParts n := by
  rw [partsSRS_length_eq_mirrored_runs hn, srsNumParts, srsWidthsFull,
    countPosRunsAux_mirror_tail]
  let pairs := (List.range (srsRowLen n)).map (fun i =>
    (srsLegTail n (i + 1) - srsLegTail n (i + 2), srsLegWidth n (i + 1)))
  have hp : ∀ p ∈ pairs, 1 ≤ p.1 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hir : i + 1 ≤ row n := by
      have := List.mem_range.mp hi
      change i < row n at this
      omega
    have he := tail_natSub_eq_endpoint_sub (n := n) (k := i + 1) (by omega) hir
    have hpos := legEndpoint_sub_pos (n := n) (k := i + 1) (by omega) hir
    rw [← Nat.add_assoc i 1 1]
    omega
  have hhalf : srsWidthsHalf n = (pairs.map (fun p => List.replicate p.1 p.2)).flatten := by
    unfold srsWidthsHalf
    simp only [pairs, List.map_map, Function.comp_def]
  rw [hhalf, mirror_replicates, ← List.flatten_append, ← List.map_append,
    countPosRunsAux_flatten_replicate]
  · simp [pairs, widths_eq_sibling hn, List.map_append, List.map_reverse, Function.comp_def]
  · intro p he
    exact (List.mem_append.mp he).elim (hp p) (fun h => hp p (List.mem_reverse.mp h))


end A377654

namespace OMA.A244579Proof
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open OMA.S_oeis_a244579

private lemma exists_two_pow_mul_odd (k : ℕ) (hk : 1 ≤ k) :
    ∃ m q : ℕ, Odd q ∧ k = 2 ^ m * q := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hev : k % 2 = 0
    · rcases ih (k / 2) (by omega) (by omega) with ⟨m, q, hq, hEq⟩
      refine ⟨m + 1, q, hq, ?_⟩
      rw [pow_succ', mul_assoc, ← hEq]
      omega
    · exact ⟨0, k, ⟨k / 2, by omega⟩, by simp⟩

private lemma two_pow_mul_odd_inj {a b q1 q2 : ℕ} (h1 : Odd q1) (h2 : Odd q2)
    (heq : 2 ^ a * q1 = 2 ^ b * q2) : a = b ∧ q1 = q2 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using heq
    | succ b' =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h1 with ⟨t, rfl⟩; omega
  | succ a' ih =>
    cases b with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      rcases h2 with ⟨t, rfl⟩; omega
    | succ b' =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at heq
      rcases ih (b := b') (by omega) with ⟨hab, hq⟩
      exact ⟨by omega, hq⟩

private lemma srsRowLen_spec {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ srsRowLen j ∧ srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧
    2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  set s := Nat.sqrt (8 * j + 1)
  have hs1 : s * s ≤ 8 * j + 1 := Nat.sqrt_le (8 * j + 1)
  have hs2 : 8 * j + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * j + 1)
  have hs3 : 3 ≤ s := by
    by_contra h
    have : s ≤ 2 := by omega
    nlinarith only [hs2, hj, this]
  set c := (s - 1) / 2
  have hc1 : 1 ≤ c := by omega
  have hsc1 : 2 * c + 1 ≤ s := by omega
  have hsc2 : s ≤ 2 * c + 2 := by omega
  refine ⟨hc1, ?_, ?_⟩
  · nlinarith only [hs1, hsc1]
  · nlinarith only [hs2, hsc2]

private lemma srsRowLen_eq_of {j c : ℕ} (hj : 1 ≤ j)
    (h1 : c * (c + 1) ≤ 2 * j) (h2 : 2 * j < (c + 1) * (c + 2)) :
    srsRowLen j = c := by
  rcases srsRowLen_spec hj with ⟨_, ha, hb⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (srsRowLen j + 1) * (srsRowLen j + 2) ≤ c * (c + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · have : (c + 1) * (c + 2) ≤ srsRowLen j * (srsRowLen j + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

private lemma srsLegTail_one {j : ℕ} (hj : 1 ≤ j) : srsLegTail j 1 = j := by
  unfold srsLegTail
  have h : 1 ≤ 1 ∧ 1 * (1 + 1) ≤ 2 * j := by omega
  simp only [h, and_self, ↓reduceIte]
  omega

private lemma srsLegTail_succ_rowLen {j : ℕ} (hj : 1 ≤ j) :
    srsLegTail j (srsRowLen j + 1) = 0 := by
  rcases srsRowLen_spec hj with ⟨_, _, hlt⟩
  unfold srsLegTail
  have hnot : ¬ (1 ≤ srsRowLen j + 1 ∧ (srsRowLen j + 1) * (srsRowLen j + 1 + 1) ≤ 2 * j) := by
    rw [show srsRowLen j + 1 + 1 = srsRowLen j + 2 by omega]
    omega
  rw [ite_eq_right hnot]

private lemma srsLegTail_pos {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k ≤ srsRowLen j) :
    1 ≤ srsLegTail j k := by
  rcases srsRowLen_spec hj with ⟨_, hle, _⟩
  have hkle : k * (k + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul hkc (by omega)) hle
  unfold srsLegTail
  simp only [hk1, hkle, and_self, ↓reduceIte]
  have hnum : 2 * k ≤ 2 * (j + 1) - k * (k + 1) + 2 * k - 1 := by omega
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr (by omega)

private lemma srsLegTail_strict_anti {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k < srsRowLen j) :
    srsLegTail j (k + 1) < srsLegTail j k := by
  rcases srsRowLen_spec hj with ⟨_, hle, _⟩
  have hkle1 : k * (k + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul (by omega) (by omega)) hle
  have hkle2 : (k + 1) * (k + 1 + 1) ≤ 2 * j :=
    le_trans (Nat.mul_le_mul (by omega) (by omega)) hle
  unfold srsLegTail
  simp only [hk1, hkle1, show 1 ≤ k + 1 by omega, hkle2, and_self, ↓reduceIte]
  set A := 2 * (j + 1) - k * (k + 1)
  set A' := 2 * (j + 1) - (k + 1) * (k + 1 + 1)
  have hA' : A' + 2 * (k + 1) = A := by
    have hdiff : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    dsimp only [A, A']
    omega
  have hA2 : 2 ≤ A := by omega
  set q' := (A' + 2 * (k + 1) - 1) / (2 * (k + 1))
  have hq'_mul : q' * (2 * (k + 1)) ≤ A' + 2 * (k + 1) - 1 :=
    Nat.div_mul_le_self _ _
  have hstep : (q' + 1) * (2 * k) ≤ A + 2 * k - 1 := by
    have h1 : q' * (2 * k) * (k + 1) ≤ (A - 1) * k := by
      have : q' * (2 * k) * (k + 1) = q' * (2 * (k + 1)) * k := by ring
      rw [this]
      have h2 : A' + 2 * (k + 1) - 1 = A - 1 := by omega
      rw [h2] at hq'_mul
      exact Nat.mul_le_mul_right k hq'_mul
    have h2 : (A - 1) * k < (A - 1) * (k + 1) := by
      have hA1 : 1 ≤ A - 1 := by omega
      nlinarith only [hA1]
    have h3 : q' * (2 * k) < A - 1 := by nlinarith only [h1, h2]
    have h4 : (q' + 1) * (2 * k) = q' * (2 * k) + 2 * k := by ring
    omega
  have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr hstep
  omega

private lemma srsLegTail_sub_pos {j k : ℕ} (hj : 1 ≤ j) (hk1 : 1 ≤ k) (hkc : k ≤ srsRowLen j) :
    1 ≤ srsLegTail j k - srsLegTail j (k + 1) := by
  by_cases hlt : k < srsRowLen j
  · have := srsLegTail_strict_anti hj hk1 hlt; omega
  · have heq : k = srsRowLen j := by omega
    subst heq
    rw [srsLegTail_succ_rowLen hj]
    have := srsLegTail_pos hj hk1 le_rfl
    omega

private lemma srsWidthsHalf_len {j : ℕ} (hj : 1 ≤ j) :
    (srsWidthsHalf j).length = j := by
  unfold srsWidthsHalf
  rw [List.length_flatten, List.map_map]
  have htel : ∀ n, n ≤ srsRowLen j →
      ((List.range n).map fun idx =>
        (List.replicate (srsLegTail j (idx + 1) - srsLegTail j (idx + 1 + 1))
          (srsLegWidth j (idx + 1))).length).sum =
      srsLegTail j 1 - srsLegTail j (n + 1) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
      simp only [List.map_singleton, List.sum_singleton, List.length_replicate]
      have hmono1 : srsLegTail j (n + 1 + 1) ≤ srsLegTail j (n + 1) := by
        have := srsLegTail_sub_pos hj (by omega) hn
        omega
      have hmono2 : srsLegTail j (n + 1) ≤ srsLegTail j 1 := by
        clear ih hmono1
        induction n with
        | zero => exact le_rfl
        | succ m ihm =>
          have h1 := srsLegTail_strict_anti hj (by omega) (by omega : m + 1 < srsRowLen j)
          exact le_trans (le_of_lt h1) (ihm (by omega))
      omega
  simp only [Function.comp_def]
  rw [htel (srsRowLen j) le_rfl, srsLegTail_one hj, srsLegTail_succ_rowLen hj, Nat.sub_zero]


/-! ### Part 2: Exact formula for `srsLegWidth` and center-meeting equivalence -/

private lemma a237048_odd {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q) (hi_odd : i % 2 = 1) :
    a237048 j i = if i ∣ q then 1 else 0 := by
  unfold a237048
  simp only [hi_odd, ↓reduceIte]
  have hiff : i ∣ j ↔ i ∣ q := by
    rw [hj]
    constructor
    · intro hdvd
      have hcop : Nat.Coprime i (2 ^ m) :=
        Nat.Coprime.pow_right m (Nat.coprime_two_right.mpr ⟨i / 2, by omega⟩)
      exact hcop.dvd_of_dvd_mul_left hdvd
    · exact fun hdvd => dvd_mul_of_dvd_right hdvd (2 ^ m)
  by_cases h : i ∣ q
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma a237048_even {j m q i : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hi1 : 1 ≤ i) (hi_even : i % 2 = 0) (hi_le : i ≤ 2 * j) :
    a237048 j i = if (2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q) then 1 else 0 := by
  unfold a237048
  simp only [show ¬ (i % 2 = 1) by omega, ↓reduceIte]
  have hiff : i ∣ (j - i / 2) ↔ 2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q := by
    set B := 2 ^ (m + 1)
    have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
    constructor
    · intro hdvd
      set r := i / 2
      have hir : i = 2 * r := by omega
      have hr1 : 1 ≤ r := by omega
      have hrj : r ≤ j := by omega
      rcases hdvd with ⟨u, hu⟩
      have hjeq : j = r * (2 * u + 1) := by
        have h1 : j - r = 2 * r * u := by change j - r = i * u at hu; rw [hir] at hu; exact hu
        have h2 : r * (2 * u + 1) = 2 * r * u + r := by ring
        omega
      rcases exists_two_pow_mul_odd r hr1 with ⟨a, d, hd_odd, hr_eq⟩
      have hprod_odd : Odd (d * (2 * u + 1)) := Odd.mul hd_odd ⟨u, rfl⟩
      have hcomb : 2 ^ m * q = 2 ^ a * (d * (2 * u + 1)) := by
        rw [← hj, hjeq, hr_eq]; ring
      rcases two_pow_mul_odd_inj hq hprod_odd hcomb with ⟨hma, hqeq⟩
      have hi_eq : i = B * d := by rw [hir, hr_eq, ← hma]; dsimp only [B]; rw [pow_succ']; ring
      refine ⟨⟨d, hi_eq⟩, ?_⟩
      rw [hi_eq, Nat.mul_div_right d hB_pos]
      exact ⟨2 * u + 1, hqeq⟩
    · rintro ⟨⟨d, hi_eq⟩, hdvd⟩
      rw [hi_eq, Nat.mul_div_right d hB_pos] at hdvd
      rcases hdvd with ⟨t, ht⟩
      have ht_odd : Odd t := by
        rcases hq with ⟨s, hs⟩
        refine ⟨t / 2, ?_⟩
        by_contra hne
        have hev : t % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, hev, mul_zero, Nat.zero_mod]
        omega
      rcases ht_odd with ⟨u, rfl⟩
      refine ⟨u, ?_⟩
      have hdiv2 : i / 2 = 2 ^ m * d := by
        rw [hi_eq]; dsimp only [B]; rw [pow_succ', mul_assoc]; omega
      rw [hdiv2, hj, ht, hi_eq]
      dsimp only [B]
      have hcalc : 2 ^ m * (d * (2 * u + 1)) = 2 ^ m * d + 2 ^ (m + 1) * d * u := by
        rw [pow_succ']; ring
      omega
  by_cases h : 2 ^ (m + 1) ∣ i ∧ (i / 2 ^ (m + 1)) ∣ q
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma srsLegWidth_eq_card_sub {j m q k : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hk : k ≤ 2 * j) :
    srsLegWidth j k =
      ((q.divisors.filter (· ≤ k)).card : ℤ) -
      ((q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k)).card : ℤ) := by
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  set B := 2 ^ (m + 1)
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  have hBeven : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
  unfold srsLegWidth
  -- Split Icc 1 k into odd and even indices
  have hsplit : ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i) =
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i) -
      (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i) := by
    have hdisj : Disjoint ((Finset.Icc 1 k).filter (fun i => i % 2 = 1))
        ((Finset.Icc 1 k).filter (fun i => i % 2 = 0)) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hunion : (Finset.Icc 1 k).filter (fun i => i % 2 = 1) ∪
        (Finset.Icc 1 k).filter (fun i => i % 2 = 0) = Finset.Icc 1 k := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h1 : x % 2 = 1
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, by omega⟩
    calc ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i)
        = ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1) ∪
            (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i) := by rw [hunion]
      _ = (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) +
          (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
            (if i % 2 = 1 then a237048 j i else -a237048 j i)) := Finset.sum_union hdisj
      _ = (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i) -
          (∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i) := by
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [hi.2]
          · refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_filter] at hi; simp [show ¬ (i % 2 = 1) by omega]
  rw [hsplit]
  congr 1
  · -- Odd sum = (q.divisors.filter (· ≤ k)).card
    have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), a237048 j i =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 1), if i ∣ q then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter] at hi
      exact a237048_odd hq hj hi.2
    rw [h1, Finset.sum_boole]
    congr 2
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨_, hle⟩, _⟩, hdvd⟩
      exact ⟨⟨hdvd, hq0⟩, hle⟩
    · rintro ⟨⟨hdvd, _⟩, hle⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdodd : d % 2 = 1 := by
        rcases hdvd with ⟨t, ht⟩
        rcases hq with ⟨u, hu⟩
        by_contra h
        have h2 : d % 2 = 0 := by omega
        have : (d * t) % 2 = 0 := by rw [Nat.mul_mod, h2, zero_mul, Nat.zero_mod]
        omega
      exact ⟨⟨⟨hd1, hle⟩, hdodd⟩, hdvd⟩
  · -- Even sum = (q.divisors.filter (fun e => B * e ≤ k)).card
    have h1 : ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0), a237048 j i =
        ∑ i ∈ (Finset.Icc 1 k).filter (fun i => i % 2 = 0),
          if (B ∣ i ∧ (i / B) ∣ q) then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hi
      exact a237048_even hq hj hi.1.1 hi.2 (by omega)
    rw [h1, Finset.sum_boole]
    congr 1
    symm
    refine Finset.card_bij (fun e _ => B * e) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at he ⊢
      have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos he.1.1 (by omega)
      have hBe_even : (B * e) % 2 = 0 := by rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]
      refine ⟨⟨⟨by nlinarith only [hB2, he1], he.2⟩, hBe_even⟩, ⟨e, rfl⟩, ?_⟩
      rw [Nat.mul_div_right e (by omega)]
      exact he.1.1
    · intro e1 _ e2 _ hEq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) hEq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hi ⊢
      refine ⟨i / B, ⟨⟨hi.2.2, hq0⟩, ?_⟩, Nat.mul_div_cancel' hi.2.1⟩
      rw [Nat.mul_div_cancel' hi.2.1]
      exact hi.1.1.2

private lemma srsLegWidth_nonneg {j k : ℕ} (hj : 1 ≤ j) (hk : k ≤ 2 * j) :
    0 ≤ srsLegWidth j k := by
  rcases exists_two_pow_mul_odd j hj with ⟨m, q, hq, hjeq⟩
  rw [srsLegWidth_eq_card_sub hq hjeq hk]
  have hsub : q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k) ⊆ q.divisors.filter (· ≤ k) := by
    intro e he
    simp only [Finset.mem_filter] at he ⊢
    have hB2 : 2 ≤ 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [pow_succ']; omega
    exact ⟨he.1, by nlinarith only [hB2, he.2]⟩
  have hle := Finset.card_le_card hsub
  omega

private lemma srsLegWidth_eq_zero_iff {j m q k : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q)
    (hk : k ≤ 2 * j) :
    srsLegWidth j k = 0 ↔ ∀ d ∈ q.divisors, d ≤ k → 2 ^ (m + 1) * d ≤ k := by
  rw [srsLegWidth_eq_card_sub hq hj hk]
  set S1 := q.divisors.filter (fun e => 2 ^ (m + 1) * e ≤ k)
  set S2 := q.divisors.filter (· ≤ k)
  have hsub : S1 ⊆ S2 := by
    intro e he
    simp only [S1, S2, Finset.mem_filter] at he ⊢
    have hB2 : 2 ≤ 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [pow_succ']; omega
    exact ⟨he.1, by nlinarith only [hB2, he.2]⟩
  constructor
  · intro h0 d hd hdk
    have hcard : S1.card = S2.card := by omega
    have heq : S1 = S2 := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hmem : d ∈ S1 := by rw [heq]; exact Finset.mem_filter.mpr ⟨hd, hdk⟩
    exact (Finset.mem_filter.mp hmem).2
  · intro hall
    have heq : S1 = S2 := by
      ext d
      simp only [S1, S2, Finset.mem_filter]
      constructor
      · intro h; exact ⟨h.1, (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr h))).2⟩
      · intro h; exact ⟨h.1, hall d h.1 h.2⟩
    rw [heq, sub_self]


/-! ### Part 3: `srsNumParts j = numTwoDenseSublists j` (Andrews-Mercer / Hoft theorem) -/

private lemma countPosRunsAux_append (b : Bool) (l1 l2 : List ℤ) :
    countPosRunsAux b (l1 ++ l2) =
      countPosRunsAux b l1 +
      countPosRunsAux (match l1.getLast? with | none => b | some x => decide (0 < x)) l2 := by
  induction l1 generalizing b with
  | nil => simp [countPosRunsAux]
  | cons x xs ih =>
    simp only [List.cons_append, countPosRunsAux]
    cases xs with
    | nil =>
      by_cases hx : 0 < x <;> simp [countPosRunsAux, hx]
    | cons y ys =>
      have hlast : (x :: y :: ys).getLast? = (y :: ys).getLast? := rfl
      have hsome : (y :: ys).getLast? = some ((y :: ys).getLast (by simp)) :=
        List.getLast?_eq_getLast_of_ne_nil (by simp)
      rw [hlast]
      by_cases hx : 0 < x
      · simp only [hx, ↓reduceIte, ih true, hsome, add_assoc]
      · simp only [hx, ↓reduceIte, ih false, hsome]

private lemma countPosRunsAux_replicate (b : Bool) {n : ℕ} (hn : 1 ≤ n) (x : ℤ) :
    countPosRunsAux b (List.replicate n x) = countPosRunsAux b [x] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, countPosRunsAux]
    by_cases hx : 0 < x
    · rw [ite_eq_left hx, ih true]; simp [countPosRunsAux, hx]
    · rw [ite_eq_right hx, ih false]; simp [countPosRunsAux, hx]

private lemma countPosRunsAux_flatten_replicate (b : Bool) (L : List (ℕ × ℤ))
    (hpos : ∀ p ∈ L, 1 ≤ p.1) :
    countPosRunsAux b (L.map (fun p => List.replicate p.1 p.2)).flatten =
    countPosRunsAux b (L.map Prod.snd) := by
  induction L generalizing b with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, countPosRunsAux_append]
    have hp1 : 1 ≤ p.1 := hpos p (by simp)
    rw [countPosRunsAux_replicate b hp1 p.2]
    have hlast : (List.replicate p.1 p.2).getLast? = some p.2 := by
      obtain ⟨m, hm⟩ : ∃ m, p.1 = m + 1 := ⟨p.1 - 1, by omega⟩
      rw [hm, List.replicate_succ', List.getLast?_append_of_ne_nil _ (by simp)]
      rfl
    rw [hlast]
    have hih := ih (decide (0 < p.2)) (fun q hq => hpos q (List.mem_cons_of_mem p hq))
    rw [hih]
    by_cases h : 0 < p.2 <;> simp [countPosRunsAux, h]

private def countPosToZero : List ℤ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if 0 < x ∧ y = 0 then 1 else 0) + countPosToZero (y :: rest)

private def countZeroToPos : List ℤ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if x = 0 ∧ 0 < y then 1 else 0) + countZeroToPos (y :: rest)

private lemma countPosRunsAux_eq_countZeroToPos_of_nonneg (l : List ℤ)
    (hnn : ∀ x ∈ l, 0 ≤ x) :
    ∀ b : Bool,
      countPosRunsAux b l =
        (match l with
         | [] => 0
         | x :: _ => (if !b ∧ 0 < x then 1 else 0) + countZeroToPos l) := by
  induction l with
  | nil => intro b; rfl
  | cons x xs ih =>
    intro b
    cases xs with
    | nil =>
      simp only [countPosRunsAux, countZeroToPos, add_zero]
      cases b <;> by_cases hx : 0 < x <;> simp [hx]
    | cons y ys =>
      have hnn' : ∀ z ∈ y :: ys, 0 ≤ z := fun z hz => hnn z (List.mem_cons_of_mem x hz)
      have hx0 : 0 ≤ x := hnn x (by simp)
      have hy0 : 0 ≤ y := hnn y (by simp)
      rw [countPosRunsAux, countZeroToPos]
      by_cases hx : 0 < x
      · rw [ite_eq_left hx, ih hnn' true]
        cases b <;> by_cases hy : 0 < y <;> simp [hx, hy, show x ≠ 0 by omega]
        all_goals omega
      · have hx_eq0 : x = 0 := by omega
        rw [ite_eq_right hx, ih hnn' false]
        cases b <;> by_cases hy : 0 < y <;> simp [hx, hx_eq0, hy]
        all_goals omega

private lemma countZeroToPos_append (l1 l2 : List ℤ) :
    countZeroToPos (l1 ++ l2) =
      countZeroToPos l1 + countZeroToPos l2 +
      match l1.getLast?, l2.head? with
      | some x, some y => if x = 0 ∧ 0 < y then 1 else 0
      | _, _ => 0 := by
  induction l1 with
  | nil => simp [countZeroToPos]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l2 with
      | nil => simp [countZeroToPos]
      | cons y ys => simp [countZeroToPos]; omega
    | cons z zs =>
      simp only [List.cons_append, countZeroToPos] at ih ⊢
      have hlast : (x :: z :: zs).getLast? = (z :: zs).getLast? := rfl
      rw [hlast, ih]
      omega

private lemma countZeroToPos_reverse (l : List ℤ) :
    countZeroToPos l.reverse = countPosToZero l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, countZeroToPos_append, ih]
    cases xs with
    | nil => simp [countPosToZero, countZeroToPos]
    | cons y ys =>
      have hlast : (y :: ys).reverse.getLast? = some y := by
        rw [List.getLast?_reverse]; rfl
      simp only [hlast, List.head?_cons, countZeroToPos, countPosToZero, add_zero]
      by_cases h1 : 0 < x ∧ y = 0
      · simp [h1.1, h1.2]; omega
      · by_cases h2 : y = 0 ∧ 0 < x
        · exact absurd ⟨h2.2, h2.1⟩ h1
        · simp [h1, h2]

private lemma countZeroToPos_palindrome {W : List ℤ} (hW_ne : W ≠ []) :
    countZeroToPos (W ++ W.reverse.tail) = countPosToZero W + countZeroToPos W := by
  obtain ⟨u, l, hW⟩ : ∃ u l, W = l ++ [u] := by
    refine ⟨W.getLast hW_ne, W.dropLast, (List.dropLast_append_getLast hW_ne).symm⟩
  rw [hW]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.tail_cons]
  rw [countZeroToPos_append, countZeroToPos_reverse]
  cases l with
  | nil => simp [countZeroToPos, countPosToZero]
  | cons a as =>
    have hlast_lu : ((a :: as) ++ [u]).getLast? = some u := by
      rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl
    have hhead_rev : (a :: as).reverse.head? = some ((a :: as).getLast (by simp)) := by
      rw [List.head?_reverse, List.getLast?_eq_getLast_of_ne_nil (by simp)]
    rw [hlast_lu, hhead_rev]
    have hpos_app : countPosToZero ((a :: as) ++ [u]) =
        countPosToZero (a :: as) +
        if 0 < (a :: as).getLast (by simp) ∧ u = 0 then 1 else 0 := by
      -- Prove via countZeroToPos_reverse!
      rw [← countZeroToPos_reverse, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
      cases hrev : (a :: as).reverse with
      | nil =>
        have := congrArg List.length hrev; simp at this
      | cons v vs =>
        have hv : v = (a :: as).getLast (by simp) := by
          have h := List.head?_reverse (l := a :: as)
          rw [hrev, List.getLast?_eq_getLast_of_ne_nil (by simp)] at h
          exact Option.some.inj h
        simp only [countZeroToPos]
        rw [← hrev, countZeroToPos_reverse, hv]
        by_cases h1 : u = 0 ∧ 0 < (a :: as).getLast (by simp)
        · simp [h1.1, h1.2]; omega
        · by_cases h2 : 0 < (a :: as).getLast (by simp) ∧ u = 0
          · exact absurd ⟨h2.2, h2.1⟩ h1
          · simp [h1, h2]
    rw [hpos_app]
    by_cases h1 : u = 0 ∧ 0 < (a :: as).getLast (by simp)
    · simp [h1.1, h1.2]; omega
    · by_cases h2 : 0 < (a :: as).getLast (by simp) ∧ u = 0
      · exact absurd ⟨h2.2, h2.1⟩ h1
      · simp [h1, h2]; omega

private lemma countPosToZero_eq_card_filter (f : ℕ → ℤ) (c : ℕ) (hc : 1 ≤ c) :
    countPosToZero ((List.range c).map (fun i => f (i + 1))) =
    ((Finset.Icc 2 c).filter (fun k => 0 < f (k - 1) ∧ f k = 0)).card := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases hc0 : c = 0
    · subst hc0; simp [countPosToZero]
    · have hc1 : 1 ≤ c := by omega
      rw [List.range_succ, List.map_append, List.map_singleton]
      -- Compute countPosToZero (L ++ [x]) via reverse
      have hstep : countPosToZero (((List.range c).map fun i => f (i + 1)) ++ [f (c + 1)]) =
          countPosToZero ((List.range c).map fun i => f (i + 1)) +
          if 0 < f c ∧ f (c + 1) = 0 then 1 else 0 := by
        rw [← countZeroToPos_reverse, List.reverse_append, List.reverse_singleton,
          List.singleton_append]
        have hne : ((List.range c).map fun i => f (i + 1)).reverse ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        cases hrev : ((List.range c).map fun i => f (i + 1)).reverse with
        | nil => exact absurd hrev hne
        | cons v vs =>
          have hv : v = f c := by
            have h := List.head?_reverse (l := (List.range c).map fun i => f (i + 1))
            rw [hrev] at h
            have hlast : ((List.range c).map fun i => f (i + 1)).getLast? = some (f c) := by
              rw [show c = (c - 1) + 1 by omega, List.range_succ, List.map_append,
                List.map_singleton, List.getLast?_append_of_ne_nil _ (by simp)]
              simp [show c - 1 + 1 = c by omega]
            rw [hlast] at h
            exact Option.some.inj h
          simp only [countZeroToPos]
          rw [← hrev, countZeroToPos_reverse, hv]
          by_cases h1 : f (c + 1) = 0 ∧ 0 < f c
          · simp [h1.1, h1.2]; omega
          · by_cases h2 : 0 < f c ∧ f (c + 1) = 0
            · exact absurd ⟨h2.2, h2.1⟩ h1
            · simp [h1, h2]
      rw [hstep, ih hc1]
      have hIcc : Finset.Icc 2 (c + 1) = insert (c + 1) (Finset.Icc 2 c) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.filter_insert]
      have hnotmem : c + 1 ∉ (Finset.Icc 2 c).filter (fun k => 0 < f (k - 1) ∧ f k = 0) := by
        simp
      by_cases hcond : 0 < f c ∧ f (c + 1) = 0
      · simp [hcond, Finset.card_insert_of_notMem hnotmem]
      · simp [hcond]

private lemma countZeroToPos_eq_card_filter (f : ℕ → ℤ) (c : ℕ) (hc : 1 ≤ c) :
    countZeroToPos ((List.range c).map (fun i => f (i + 1))) =
    ((Finset.Icc 2 c).filter (fun k => f (k - 1) = 0 ∧ 0 < f k)).card := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases hc0 : c = 0
    · subst hc0; simp [countZeroToPos]
    · have hc1 : 1 ≤ c := by omega
      rw [List.range_succ, List.map_append, List.map_singleton, countZeroToPos_append]
      have hlast : ((List.range c).map fun i => f (i + 1)).getLast? = some (f c) := by
        rw [show c = (c - 1) + 1 by omega, List.range_succ, List.map_append,
          List.map_singleton, List.getLast?_append_of_ne_nil _ (by simp)]
        simp [show c - 1 + 1 = c by omega]
      simp only [hlast, List.head?_cons, countZeroToPos, add_zero]
      rw [ih hc1]
      have hIcc : Finset.Icc 2 (c + 1) = insert (c + 1) (Finset.Icc 2 c) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.filter_insert]
      have hnotmem : c + 1 ∉ (Finset.Icc 2 c).filter (fun k => f (k - 1) = 0 ∧ 0 < f k) := by
        simp
      by_cases hcond : f c = 0 ∧ 0 < f (c + 1)
      · simp [hcond, Finset.card_insert_of_notMem hnotmem]
      · simp [hcond]

theorem countDenseGaps_eq_card (j : ℕ) (hj : 1 ≤ j) :
    countDenseGaps (sortedDivisors j) =
    (j.divisors.filter (fun x => x < j ∧ ∀ y ∈ j.divisors, ¬ (x < y ∧ y ≤ 2 * x))).card := by
  set L := sortedDivisors j
  have hpw : L.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hmem : ∀ x, x ∈ L ↔ x ∈ j.divisors := by
    intro x
    simp only [L, sortedDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Nat.mem_divisors]
    constructor
    · rintro ⟨_, _, hdvd⟩; exact ⟨hdvd, by omega⟩
    · rintro ⟨hdvd, _⟩
      have hx1 : 1 ≤ x := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hxj : x ≤ j := Nat.le_of_dvd (by omega) hdvd
      exact ⟨by omega, hx1, hdvd⟩
  have hlast_eq : L.getLast? = some j := by
    have hj_mem : j ∈ L := (hmem j).mpr (Nat.mem_divisors.mpr ⟨dvd_refl j, by omega⟩)
    have hne : L ≠ [] := List.ne_nil_of_mem hj_mem
    rw [List.getLast?_eq_getLast_of_ne_nil hne]
    congr 1
    have hle : L.getLast hne ≤ j :=
      Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors ((hmem _).mp (List.getLast_mem hne)))
    rcases List.getElem_of_mem hj_mem with ⟨idx, hidx, hval⟩
    rw [List.getLast_eq_getElem] at hle ⊢
    by_cases hlast : idx = L.length - 1
    · rw [← hval]; congr 1; omega
    · have hlt := List.pairwise_iff_getElem.mp hpw idx (L.length - 1) hidx (by omega) (by omega)
      rw [hval] at hlt
      omega
  -- Prove for any strictly sorted list l ending with j:
  -- countDenseGaps l = (l.filter (fun x => x < j ∧ ∀ y ∈ l, ¬ (x < y ∧ y ≤ 2 * x))).length
  have hgen : ∀ l : List ℕ, l.Pairwise (· < ·) → (l = [] ∨ l.getLast? = some j) →
      countDenseGaps l =
      (l.filter (fun x => decide (x < j ∧ ∀ y ∈ l, ¬ (x < y ∧ y ≤ 2 * x)))).length := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a rest ih =>
      intro hpw_l hlast_l
      cases rest with
      | nil =>
        have haj : a = j := by
          rcases hlast_l with h | h
          · simp at h
          · simp at h; exact h
        subst haj
        simp [countDenseGaps]
      | cons b bs =>
        have hpw_rest : (b :: bs).Pairwise (· < ·) := (List.pairwise_cons.mp hpw_l).2
        have hab : a < b := (List.pairwise_cons.mp hpw_l).1 b (by simp)
        have hlast_rest : (b :: bs).getLast? = some j := by
          rcases hlast_l with h | h
          · simp at h
          · exact h
        have hbj : b ≤ j := by
          have hj_mem : j ∈ b :: bs := List.mem_of_getLast? hlast_rest
          rcases List.mem_cons.mp hj_mem with rfl | hj_bs
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_cons.mp hpw_rest).1 j hj_bs)
        have haj : a < j := lt_of_lt_of_le hab hbj
        -- Note: ∀ y ∈ a :: b :: bs, ¬ (a < y ∧ y ≤ 2 * a) ↔ 2 * a < b!
        have ha_cond : (a < j ∧ ∀ y ∈ a :: b :: bs, ¬ (a < y ∧ y ≤ 2 * a)) ↔ 2 * a < b := by
          constructor
          · intro ⟨_, hall⟩
            have := hall b (by simp)
            omega
          · intro h2ab
            refine ⟨haj, ?_⟩
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy_rest
            · omega
            · rcases List.mem_cons.mp hy_rest with rfl | hy_bs
              · omega
              · have hby : b < y := (List.pairwise_cons.mp hpw_rest).1 y hy_bs
                omega
        -- For x ∈ b :: bs, `∀ y ∈ a :: b :: bs, ¬(x < y ∧ y ≤ 2*x)` ↔ `∀ y ∈ b :: bs, ¬(x < y ∧ y ≤ 2*x)`
        have hrest_filter :
            ((b :: bs).filter (fun x => decide (x < j ∧ ∀ y ∈ a :: b :: bs, ¬ (x < y ∧ y ≤ 2 * x)))) =
            ((b :: bs).filter (fun x => decide (x < j ∧ ∀ y ∈ b :: bs, ¬ (x < y ∧ y ≤ 2 * x)))) := by
          refine List.filter_congr ?_
          intro x hx
          have hax : a < x := (List.pairwise_cons.mp hpw_l).1 x hx
          simp only [decide_eq_decide]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨h1, fun y hy => h2 y (List.mem_cons_of_mem a hy)⟩
          · intro ⟨h1, h2⟩
            refine ⟨h1, fun y hy => ?_⟩
            rcases List.mem_cons.mp hy with rfl | hy'
            · omega
            · exact h2 y hy'
        rw [countDenseGaps, List.filter_cons, hrest_filter, ih hpw_rest (Or.inr hlast_rest)]
        by_cases h2ab : 2 * a < b
        · have htrue : a < j ∧ ∀ y ∈ a :: b :: bs, ¬ (a < y ∧ y ≤ 2 * a) := ha_cond.mpr h2ab
          rw [ite_eq_left h2ab, ite_eq_left (decide_eq_true htrue), List.length_cons]; omega
        · have hfalse : ¬ (a < j ∧ ∀ y ∈ a :: b :: bs, ¬ (a < y ∧ y ≤ 2 * a)) :=
            mt ha_cond.mp h2ab
          rw [ite_eq_right h2ab, ite_eq_right (by rw [decide_eq_false hfalse]; decide), zero_add]
  rw [hgen L hpw (Or.inr hlast_eq)]
  have hnodup : L.Nodup := hpw.imp (fun h => ne_of_lt h)
  have hfin : (L.filter (fun x => decide (x < j ∧ ∀ y ∈ L, ¬ (x < y ∧ y ≤ 2 * x)))).toFinset =
      j.divisors.filter (fun x => x < j ∧ ∀ y ∈ j.divisors, ¬ (x < y ∧ y ≤ 2 * x)) := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter, hmem]
  rw [← hfin, List.toFinset_card_of_nodup (hnodup.filter _)]

private lemma denseGaps_eq_odd_gaps {j m q : ℕ} (hq : Odd q) (hj : j = 2 ^ m * q) :
    (j.divisors.filter (fun x => x < j ∧ ∀ y ∈ j.divisors, ¬ (x < y ∧ y ≤ 2 * x))).card =
    (q.divisors.filter (fun d => d < q ∧ ∀ d' ∈ q.divisors, ¬ (d < d' ∧ d' ≤ 2 ^ (m + 1) * d))).card := by
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  have hj0 : j ≠ 0 := by rw [hj]; positivity
  have h2m_pos : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
  symm
  refine Finset.card_bij (fun d _ => 2 ^ m * d) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    rcases hd with ⟨⟨hd_dvd, _⟩, hdlt, hall⟩
    refine ⟨⟨by rw [hj]; exact mul_dvd_mul_left (2 ^ m) hd_dvd, hj0⟩, ?_, ?_⟩
    · rw [hj]; exact Nat.mul_lt_mul_of_pos_left hdlt h2m_pos
    · intro y hy ⟨hgt, hle⟩
      have hy_dvd : y ∣ j := hy.1
      have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos hy_dvd (by omega)
      rcases exists_two_pow_mul_odd y hy1 with ⟨a, d', hd'_odd, rfl⟩
      have hd'_dvd : d' ∣ q := by
        have h1 : d' ∣ 2 ^ m * q := dvd_trans (dvd_mul_left d' (2 ^ a)) (hj ▸ hy_dvd)
        exact (Nat.Coprime.pow_right m (Nat.coprime_two_right.mpr hd'_odd)).dvd_of_dvd_mul_left h1
      have ha_le : a ≤ m := by
        have h1 : 2 ^ a ∣ 2 ^ m * q := dvd_trans (dvd_mul_right (2 ^ a) d') (hj ▸ hy_dvd)
        have h2 : 2 ^ a ∣ 2 ^ m :=
          (Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hq)).dvd_of_dvd_mul_right h1
        exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h2
      have h2a_le : 2 ^ a ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) ha_le
      have hd'_gt : d < d' := by
        by_contra hle_d
        push Not at hle_d
        have := Nat.mul_le_mul h2a_le hle_d
        omega
      have hd'_le : d' ≤ 2 ^ (m + 1) * d := by
        have h2a1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
        have hB : 2 ^ (m + 1) * d = 2 * (2 ^ m * d) := by rw [pow_succ']; ring
        nlinarith only [hle, h2a1, hB]
      exact hall d' ⟨hd'_dvd, hq0⟩ ⟨hd'_gt, hd'_le⟩
  · intro d1 _ d2 _ hEq
    exact Nat.eq_of_mul_eq_mul_left h2m_pos hEq
  · intro x hx
    simp only [Finset.mem_filter, Nat.mem_divisors] at hx ⊢
    rcases hx with ⟨⟨hx_dvd, _⟩, hxlt, hall⟩
    have hx1 : 1 ≤ x := Nat.pos_of_dvd_of_pos hx_dvd (by omega)
    rcases exists_two_pow_mul_odd x hx1 with ⟨a, d, hd_odd, rfl⟩
    have hd_dvd : d ∣ q := by
      have h1 : d ∣ 2 ^ m * q := dvd_trans (dvd_mul_left d (2 ^ a)) (hj ▸ hx_dvd)
      exact (Nat.Coprime.pow_right m (Nat.coprime_two_right.mpr hd_odd)).dvd_of_dvd_mul_left h1
    have ha_le : a ≤ m := by
      have h1 : 2 ^ a ∣ 2 ^ m * q := dvd_trans (dvd_mul_right (2 ^ a) d) (hj ▸ hx_dvd)
      have h2 : 2 ^ a ∣ 2 ^ m :=
        (Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hq)).dvd_of_dvd_mul_right h1
      exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h2
    -- Show a = m (otherwise 2^(a+1)*d is a divisor in (x, 2*x]!)
    have ha_eq : a = m := by
      by_contra hne
      have hlt : a + 1 ≤ m := by omega
      have h2x_dvd : (2 ^ (a + 1) * d) ∣ j := by
        rw [hj]; exact mul_dvd_mul (Nat.pow_dvd_pow 2 hlt) hd_dvd
      have h2x_eq : 2 ^ (a + 1) * d = 2 * (2 ^ a * d) := by rw [pow_succ']; ring
      exact hall (2 ^ (a + 1) * d) ⟨h2x_dvd, hj0⟩ ⟨by omega, by omega⟩
    subst a
    refine ⟨d, ⟨⟨hd_dvd, hq0⟩, ?_, ?_⟩, rfl⟩
    · rw [hj] at hxlt; exact Nat.lt_of_mul_lt_mul_left hxlt
    · intro d' hd' ⟨hgt, hle⟩
      have hd'_dvd : d' ∣ q := hd'.1
      -- Multiply d' by smallest power of 2 <= 2^m to land in (2^m * d, 2^(m+1) * d]!
      have h2md' : 2 ^ m * d < 2 ^ m * d' := Nat.mul_lt_mul_of_pos_left hgt h2m_pos
      have hcross : ∀ n, n ≤ m → 2 ^ m * d < 2 ^ n * d' →
          ∃ b ≤ n, 2 ^ m * d < 2 ^ b * d' ∧ 2 ^ b * d' ≤ 2 * (2 ^ m * d) := by
        intro n
        induction n with
        | zero =>
          intro _ hlt
          have hB : 2 ^ (m + 1) * d = 2 * (2 ^ m * d) := by rw [pow_succ']; ring
          exact ⟨0, le_rfl, hlt, by simpa [hB] using hle⟩
        | succ n ih =>
          intro hnm hlt
          by_cases hprev : 2 ^ m * d < 2 ^ n * d'
          · rcases ih (by omega) hprev with ⟨b, hbn, h1, h2⟩
            exact ⟨b, by omega, h1, h2⟩
          · refine ⟨n + 1, le_rfl, hlt, ?_⟩
            rw [pow_succ', mul_assoc]; omega
      rcases hcross m le_rfl h2md' with ⟨b, hbm, h1, h2⟩
      have hy_dvd : (2 ^ b * d') ∣ j := by
        rw [hj]; exact mul_dvd_mul (Nat.pow_dvd_pow 2 hbm) hd'_dvd
      exact hall (2 ^ b * d') ⟨hy_dvd, hj0⟩ ⟨h1, h2⟩

private lemma srsNumParts_eq_numTwoDenseSublists {j : ℕ} (hj : 1 ≤ j) :
    srsNumParts j = numTwoDenseSublists j := by
  rcases exists_two_pow_mul_odd j hj with ⟨m, q, hq, hjeq⟩
  have hq0 : q ≠ 0 := by rcases hq with ⟨t, rfl⟩; omega
  set c := srsRowLen j
  set B := 2 ^ (m + 1)
  rcases srsRowLen_spec hj with ⟨hc1, hcle, hclt⟩
  have hc_le_2j : c ≤ 2 * j := by nlinarith only [hcle, hc1]
  have hB2 : 2 ≤ B := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [B]; rw [pow_succ']; omega
  have hBeven : B % 2 = 0 := by dsimp only [B]; rw [pow_succ']; omega
  -- Step 1: Remove stuttering from srsWidthsFull j to W ++ W.reverse.tail
  set W := (List.range c).map (fun i => srsLegWidth j (i + 1))
  have hW_ne : W ≠ [] := by
    intro h; have := congrArg List.length h; simp [W] at this; omega
  have hW_nn : ∀ x ∈ W, 0 ≤ x := by
    intro x hx
    simp only [W, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    exact srsLegWidth_nonneg hj (by omega)
  have hW_head : W.head hW_ne = 1 := by
    have h0 : W[0]'(by simp [W]; omega) = srsLegWidth j 1 := by simp [W]
    rw [← List.head_eq_getElem_zero hW_ne] at h0
    rw [h0]
    unfold srsLegWidth a237048
    simp
  have hparts_W : srsNumParts j = 1 + countPosToZero W + countZeroToPos W := by
    -- Express srsWidthsFull j as flatten of positive-length replicates matching W ++ W.reverse.tail!
    set Lhalf : List (ℕ × ℤ) := (List.range c).map fun idx =>
      (srsLegTail j (idx + 1) - srsLegTail j (idx + 1 + 1), srsLegWidth j (idx + 1))
    have hLhalf_pos : ∀ p ∈ Lhalf, 1 ≤ p.1 := by
      intro p hp
      simp only [Lhalf, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨idx, hidx, rfl⟩
      exact srsLegTail_sub_pos hj (by omega) (by omega)
    have hhalf_eq : srsWidthsHalf j = (Lhalf.map (fun p => List.replicate p.1 p.2)).flatten := by
      unfold srsWidthsHalf; simp [Lhalf, Function.comp_def]; rfl
    -- Also express (srsWidthsHalf j).reverse.tail via Lhalf.reverse!
    have htail_eq : (srsWidthsHalf j).reverse.tail =
        (((Lhalf.reverse).map (fun p => List.replicate p.1 p.2)).flatten).tail := by
      rw [hhalf_eq]
      congr 1
      -- (L.map (replicate p.1 p.2)).flatten.reverse = (L.reverse.map (replicate p.1 p.2)).flatten
      have hrev : ∀ L : List (ℕ × ℤ),
          ((L.map (fun p => List.replicate p.1 p.2)).flatten).reverse =
          (L.reverse.map (fun p => List.replicate p.1 p.2)).flatten := by
        intro L
        induction L with
        | nil => rfl
        | cons p ps ih =>
          simp [List.reverse_append, List.reverse_cons, List.map_append,
            List.flatten_append, List.reverse_replicate, ih]
      exact hrev Lhalf
    -- Notice: if last block of Lhalf has length >= 2, tail reduces its length by 1 (>= 1);
    -- if last block has length 1, tail drops the last block!
    -- Even simpler: (srsWidthsHalf j) ++ (srsWidthsHalf j).reverse has the SAME countPosRunsAux
    -- as srsWidthsFull j (because duplicating the center element doesn't change countPosRunsAux!)
    have hdup_center : srsNumParts j =
        countPosRunsAux false (srsWidthsHalf j ++ (srsWidthsHalf j).reverse) := by
      unfold srsNumParts srsWidthsFull
      set h := srsWidthsHalf j
      have hh_ne : h ≠ [] := by
        intro hnil; have := srsWidthsHalf_len hj; change h.length = j at this
        rw [hnil] at this; simp at this; omega
      cases hrev : h.reverse with
      | nil =>
        have := congrArg List.length hrev; simp at this
        exact absurd this hh_ne
      | cons z zs =>
        have hlast_h : h.getLast? = some z := by
          rw [← List.head?_reverse, hrev]; rfl
        dsimp only
        rw [hrev, List.tail_cons, countPosRunsAux_append, countPosRunsAux_append, hlast_h]
        congr 1
        by_cases hz : 0 < z <;> simp [countPosRunsAux, hz]
    rw [hdup_center, hhalf_eq]
    have hrev_flat : ((Lhalf.map (fun p => List.replicate p.1 p.2)).flatten).reverse =
        (Lhalf.reverse.map (fun p => List.replicate p.1 p.2)).flatten := by
      have hrev : ∀ L : List (ℕ × ℤ),
          ((L.map (fun p => List.replicate p.1 p.2)).flatten).reverse =
          (L.reverse.map (fun p => List.replicate p.1 p.2)).flatten := by
        intro L
        induction L with
        | nil => rfl
        | cons p ps ih =>
          simp [List.reverse_append, List.reverse_cons, List.map_append,
            List.flatten_append, List.reverse_replicate, ih]
      exact hrev Lhalf
    rw [hrev_flat, ← List.flatten_append, ← List.map_append]
    rw [countPosRunsAux_flatten_replicate false (Lhalf ++ Lhalf.reverse) (by
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hLhalf_pos p h1
      · exact hLhalf_pos p (List.mem_reverse.mp h2))]
    have hmap_eq : (Lhalf ++ Lhalf.reverse).map Prod.snd = W ++ W.reverse := by
      simp [Lhalf, W, List.map_append, List.map_reverse, Function.comp_def]
    rw [hmap_eq]
    -- Similarly countPosRunsAux false (W ++ W.reverse) = countPosRunsAux false (W ++ W.reverse.tail)
    have hdup_W : countPosRunsAux false (W ++ W.reverse) =
        countPosRunsAux false (W ++ W.reverse.tail) := by
      cases hrev : W.reverse with
      | nil =>
        have := congrArg List.length hrev; simp at this
        exact absurd this hW_ne
      | cons z zs =>
        have hlast_W : W.getLast? = some z := by
          rw [← List.head?_reverse, hrev]; rfl
        simp only [List.tail_cons, countPosRunsAux_append, hlast_W]
        congr 1
        by_cases hz : 0 < z <;> simp [countPosRunsAux, hz]
    rw [hdup_W]
    have hpal_nn : ∀ x ∈ W ++ W.reverse.tail, 0 ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hW_nn x h1
      · exact hW_nn x (List.mem_reverse.mp (List.mem_of_mem_tail h2))
    have hpal_head : ∃ rest, W ++ W.reverse.tail = 1 :: rest := by
      cases hW_cons : W with
      | nil => exact absurd hW_cons hW_ne
      | cons w0 ws =>
        have hw0 : w0 = 1 := by simpa [hW_cons] using hW_head
        exact ⟨ws ++ (w0 :: ws).reverse.tail, by rw [hw0, List.cons_append]⟩
    rcases hpal_head with ⟨rest, hrest⟩
    have hrest_nn : ∀ x ∈ (1 :: rest : List ℤ), 0 ≤ x := by rwa [← hrest]
    rw [hrest, countPosRunsAux_eq_countZeroToPos_of_nonneg (1 :: rest) hrest_nn false]
    simp only [Bool.not_false, show (0 : ℤ) < 1 by decide, and_self, ↓reduceIte]
    rw [← hrest, countZeroToPos_palindrome hW_ne]
    omega
  -- Step 2: Express countPosToZero W and countZeroToPos W as subsets of odd gaps!
  set Gaps := q.divisors.filter (fun d => d < q ∧ ∀ d' ∈ q.divisors, ¬ (d < d' ∧ d' ≤ B * d))
  have hPZ : countPosToZero W = (Gaps.filter (fun d => B * d ≤ c)).card := by
    rw [countPosToZero_eq_card_filter (srsLegWidth j) c hc1]
    symm
    refine Finset.card_bij (fun d _ => B * d) ?_ ?_ ?_
    · intro d hd
      simp only [Gaps, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
      rcases hd with ⟨⟨⟨hd_dvd, _⟩, hdlt, hall⟩, hBdle⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hBd2 : 2 ≤ B * d := by nlinarith only [hB2, hd1]
      have hw0 : srsLegWidth j (B * d) = 0 := by
        rw [srsLegWidth_eq_zero_iff hq hjeq (by omega)]
        intro e he hele
        by_contra hgt
        change ¬ B * e ≤ B * d at hgt
        have he_gt : d < e := by nlinarith only [hgt, hB2]
        exact hall e (Nat.mem_divisors.mp he) ⟨he_gt, hele⟩
      have ha1 : a237048 j (B * d) = 1 := by
        rw [a237048_even hq hjeq (by omega)
          (by rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]) (by omega)]
        rw [Nat.mul_div_right d (by omega)]
        simp [B, hd_dvd]
      have hdiff : srsLegWidth j (B * d) = srsLegWidth j (B * d - 1) - a237048 j (B * d) := by
        unfold srsLegWidth
        have hIcc : Finset.Icc 1 (B * d) = insert (B * d) (Finset.Icc 1 (B * d - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
        have hev : ¬ ((B * d) % 2 = 1) := by
          rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]; decide
        simp [hev, sub_eq_add_neg]
      refine ⟨⟨hBd2, hBdle⟩, ?_, hw0⟩
      omega
    · intro d1 _ d2 _ hEq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) hEq
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc, Gaps, Nat.mem_divisors] at hk ⊢
      rcases hk with ⟨⟨hk2, hkc⟩, hw_prev, hw0⟩
      have hdiff : srsLegWidth j k = srsLegWidth j (k - 1) +
          (if k % 2 = 1 then a237048 j k else -a237048 j k) := by
        unfold srsLegWidth
        have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
      have ha_nn : 0 ≤ a237048 j k := by unfold a237048; split_ifs <;> decide
      have hk_even : k % 2 = 0 := by
        by_contra hodd
        have h1 : k % 2 = 1 := by omega
        simp only [h1, ↓reduceIte] at hdiff; omega
      have ha_eq1 : a237048 j k = 1 := by
        simp only [show ¬ (k % 2 = 1) by omega, ↓reduceIte] at hdiff
        unfold a237048 at hdiff ⊢
        simp only [show ¬ (k % 2 = 1) by omega, ↓reduceIte] at hdiff ⊢
        split_ifs at hdiff ⊢ <;> omega
      rw [a237048_even hq hjeq (by omega) hk_even (by omega)] at ha_eq1
      have hBk : B ∣ k ∧ (k / B) ∣ q := by
        by_contra h
        simp only [show ¬ (2 ^ (m + 1) ∣ k ∧ k / 2 ^ (m + 1) ∣ q) from h, ↓reduceIte] at ha_eq1
        omega
      set d := k / B
      have hk_eq : B * d = k := Nat.mul_div_cancel' hBk.1
      have hdk_le : B * d ≤ c := by omega
      have hd_lt_q : d < q := by
        have h1 : (B * d) * (B * d + 1) ≤ B * q := by
          have h2 : c * (c + 1) ≤ B * q := by
            have : 2 * j = B * q := by rw [hjeq]; dsimp only [B]; rw [pow_succ']; ring
            have hcle' : c * (c + 1) ≤ 2 * j := hcle
            omega
          exact le_trans (Nat.mul_le_mul hdk_le (by omega)) h2
        have h1' : B * (d * (B * d + 1)) ≤ B * q := by simpa [mul_assoc] using h1
        have h1'' : d * (B * d + 1) ≤ q := Nat.le_of_mul_le_mul_left h1' (by omega)
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hBk.2 (by omega)
        have h3 : 3 ≤ B * d + 1 := by nlinarith only [hB2, hd1]
        nlinarith only [h1'', h3, hd1]
      have hall := (srsLegWidth_eq_zero_iff hq hjeq (by omega)).mp hw0
      refine ⟨d, ⟨⟨⟨hBk.2, hq0⟩, hd_lt_q, ?_⟩, hdk_le⟩, hk_eq⟩
      intro d' hd' ⟨hgt, hle⟩
      have h2 : B * d' ≤ k := hall d' (Nat.mem_divisors.mpr hd') (by omega)
      nlinarith only [h2, hk_eq, hgt, hB2]
  -- Step 3: countZeroToPos W = (Gaps.filter (fun d => ¬ (B * d ≤ c))).card via mirror d ↦ q / d!
  have hZP : countZeroToPos W = (Gaps.filter (fun d => ¬ (B * d ≤ c))).card := by
    rw [countZeroToPos_eq_card_filter (srsLegWidth j) c hc1]
    -- First show countZeroToPos W = card of d' ∈ q.divisors with 2 <= d' <= c and ∀ d | q, d < d' → B * d < d'
    -- Then map each such d' to e := q / d' ∈ Gaps with ¬ (B * e ≤ c)!
    refine Finset.card_bij (fun k _ => q / k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc, Gaps, Nat.mem_divisors] at hk ⊢
      rcases hk with ⟨⟨hk2, hkc⟩, hw_prev0, hw_pos⟩
      have hdiff : srsLegWidth j k = srsLegWidth j (k - 1) +
          (if k % 2 = 1 then a237048 j k else -a237048 j k) := by
        unfold srsLegWidth
        have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
      have ha_nn : 0 ≤ a237048 j k := by unfold a237048; split_ifs <;> decide
      have hk_odd : k % 2 = 1 := by
        by_contra hev
        simp only [hev, ↓reduceIte] at hdiff; omega
      have ha_eq1 : a237048 j k = 1 := by
        simp only [hk_odd, ↓reduceIte] at hdiff
        unfold a237048 at hdiff ⊢
        simp only [hk_odd, ↓reduceIte] at hdiff ⊢
        split_ifs at hdiff ⊢ <;> omega
      rw [a237048_odd hq hjeq hk_odd] at ha_eq1
      have hk_dvd : k ∣ q := by by_contra h; simp [h] at ha_eq1
      have hkmul : k * (q / k) = q := Nat.mul_div_cancel' hk_dvd
      have hq_div_lt : q / k < q := Nat.div_lt_self (by omega) (by omega)
      have hall_prev := (srsLegWidth_eq_zero_iff hq hjeq (by omega)).mp hw_prev0
      refine ⟨⟨⟨Nat.div_dvd_of_dvd hk_dvd, hq0⟩, hq_div_lt, ?_⟩, ?_⟩
      · intro d' hd' ⟨hgt, hle⟩
        have hd'_dvd : d' ∣ q := hd'.1
        have hd'_mul : d' * (q / d') = q := Nat.mul_div_cancel' hd'_dvd
        have hqd'_lt : q / d' < k := by nlinarith only [hkmul, hd'_mul, hgt, hk2]
        have hBqd' : B * (q / d') ≤ k - 1 :=
          hall_prev (q / d') (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd'_dvd, hq0⟩) (by omega)
        have hd'_pos : 1 ≤ d' := Nat.pos_of_dvd_of_pos hd'_dvd (by omega)
        have hBqd'_lt : B * (q / d') < k := by omega
        have h1 : B * q < d' * k := by
          calc B * q = B * (d' * (q / d')) := by rw [hd'_mul]
            _ = d' * (B * (q / d')) := by ring
            _ < d' * k := Nat.mul_lt_mul_of_pos_left hBqd'_lt (by omega)
        have h2 : d' * k ≤ B * q := by
          calc d' * k ≤ (B * (q / k)) * k := Nat.mul_le_mul_right k hle
            _ = B * (k * (q / k)) := by ring
            _ = B * q := by rw [hkmul]
        omega
      · -- Show ¬ (B * (q / k) ≤ c): since k <= c, k * (k + 1) <= B * q = B * k * (q / k),
        -- so k + 1 <= B * (q / k), hence (B*(q/k))*(B*(q/k)+1) > k * (B*(q/k)) = B * q = 2 * j!
        intro hBle
        have h1 : k * (k + 1) ≤ B * q := by
          have : 2 * j = B * q := by rw [hjeq]; dsimp only [B]; rw [pow_succ']; ring
          have hcle' : c * (c + 1) ≤ 2 * j := hcle
          exact le_trans (Nat.mul_le_mul hkc (by omega : k + 1 ≤ c + 1)) (by omega)
        have hBq_eq : B * q = k * (B * (q / k)) := by
          calc B * q = B * (k * (q / k)) := by rw [hkmul]
            _ = k * (B * (q / k)) := by ring
        have h2 : k + 1 ≤ B * (q / k) := by
          rw [hBq_eq] at h1
          exact Nat.le_of_mul_le_mul_left h1 (by omega)
        have h3 : (B * (q / k)) * (B * (q / k) + 1) ≤ B * q := by
          have : 2 * j = B * q := by rw [hjeq]; dsimp only [B]; rw [pow_succ']; ring
          have hcle' : c * (c + 1) ≤ 2 * j := hcle
          exact le_trans (Nat.mul_le_mul hBle (by omega : B * (q / k) + 1 ≤ c + 1)) (by omega)
        have hpos_e : 1 ≤ q / k := Nat.div_pos (Nat.le_of_dvd (by omega) hk_dvd) (by omega)
        nlinarith only [h2, h3, hBq_eq, hB2, hpos_e]
    · intro k1 hk1 k2 hk2 hEq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
      have hdvd_of : ∀ k, 2 ≤ k → k ≤ c → srsLegWidth j (k - 1) = 0 → 0 < srsLegWidth j k → k ∣ q := by
        intro k hk2 hkc hp0 hpos
        have hdiff : srsLegWidth j k = srsLegWidth j (k - 1) +
            (if k % 2 = 1 then a237048 j k else -a237048 j k) := by
          unfold srsLegWidth
          have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
        have ha_nn : 0 ≤ a237048 j k := by unfold a237048; split_ifs <;> decide
        have hk_odd : k % 2 = 1 := by by_contra hev; simp only [hev, ↓reduceIte] at hdiff; omega
        have ha1 : a237048 j k = 1 := by
          simp only [hk_odd, ↓reduceIte] at hdiff
          unfold a237048 at hdiff ⊢; simp only [hk_odd, ↓reduceIte] at hdiff ⊢
          split_ifs at hdiff ⊢ <;> omega
        rw [a237048_odd hq hjeq hk_odd] at ha1
        by_contra h; simp [h] at ha1
      have hd1 := hdvd_of k1 hk1.1.1 hk1.1.2 hk1.2.1 hk1.2.2
      have hd2 := hdvd_of k2 hk2.1.1 hk2.1.2 hk2.2.1 hk2.2.2
      have hm1 := Nat.mul_div_cancel' hd1
      have hm2 := Nat.mul_div_cancel' hd2
      have hp1 : 0 < q / k1 := Nat.div_pos (Nat.le_of_dvd (by omega) hd1) (by omega)
      rw [hEq] at hm1 hp1
      nlinarith only [hm1, hm2, hp1]
    · intro e he
      simp only [Gaps, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at he ⊢
      rcases he with ⟨⟨⟨he_dvd, _⟩, helt, hall⟩, hBgt⟩
      set k := q / e
      have hk_dvd : k ∣ q := Nat.div_dvd_of_dvd he_dvd
      have hke : e * k = q := Nat.mul_div_cancel' he_dvd
      have hk_ge2 : 2 ≤ k := by
        have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd (by omega)
        by_contra hlt2
        have hk1 : k = 1 := by
          have : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) he_dvd) (by omega)
          omega
        rw [hk1, mul_one] at hke; omega
      -- Show k <= c! Since B * e > c, (B*e)*(B*e+1) >= (c+1)*(c+2) > 2*j = B*q = B*e*k,
      -- so B*e + 1 > k; since B*e even and k odd, k <= B*e - 1, hence k*(k+1) <= k*(B*e) = B*q = 2*j!
      have hk_odd : k % 2 = 1 := by
        rcases hq with ⟨u, hu⟩
        by_contra h
        have h2 : k % 2 = 0 := by omega
        have : (e * k) % 2 = 0 := by rw [Nat.mul_mod, h2, mul_zero, Nat.zero_mod]
        omega
      have hk_lt_Be : k < B * e := by
        have h1 : B * q < (B * e) * (B * e + 1) := by
          have h2 : 2 * j = B * q := by rw [hjeq]; dsimp only [B]; rw [pow_succ']; ring
          have h3 : (c + 1) * (c + 2) ≤ (B * e) * (B * e + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hclt' : 2 * j < (c + 1) * (c + 2) := hclt
          omega
        have h4 : B * q = (B * e) * k := by rw [← hke]; ring
        have hBe_pos : 0 < B * e := by
          have : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd (by omega)
          nlinarith only [hB2, this]
        have h5 : k < B * e + 1 := Nat.lt_of_mul_lt_mul_left (h4 ▸ h1)
        have hBe_even : (B * e) % 2 = 0 := by rw [Nat.mul_mod, hBeven, zero_mul, Nat.zero_mod]
        omega
      have hkc : k ≤ c := by
        have h1 : k * (k + 1) ≤ 2 * j := by
          have h2 : 2 * j = B * q := by rw [hjeq]; dsimp only [B]; rw [pow_succ']; ring
          rw [h2, ← hke]
          calc k * (k + 1) ≤ k * (B * e) := Nat.mul_le_mul_left k (by omega)
            _ = B * (e * k) := by ring
        by_contra hgt
        have h3 : (c + 1) * (c + 2) ≤ k * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
        have hclt' : 2 * j < (c + 1) * (c + 2) := hclt
        omega
      have hw_prev0 : srsLegWidth j (k - 1) = 0 := by
        rw [srsLegWidth_eq_zero_iff hq hjeq (by omega)]
        intro d hd hdle
        have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
        have hdmul : d * (q / d) = q := Nat.mul_div_cancel' hd_dvd
        have hd_lt_k : d < k := by omega
        have hqd_pos : 1 ≤ q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_mem_divisors hd)
        have hqd_gt : e < q / d := by nlinarith only [hke, hdmul, hd_lt_k, hqd_pos]
        have hnot := hall (q / d) ⟨Nat.div_dvd_of_dvd hd_dvd, hq0⟩
        have hqd_gt_Be : B * e < q / d := by omega
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hlt_k : B * d < k := by nlinarith only [hke, hdmul, hqd_gt_Be, hd_pos]
        change B * d ≤ k - 1
        omega
      have ha1 : a237048 j k = 1 := by
        rw [a237048_odd hq hjeq hk_odd]; simp [hk_dvd]
      have hw_pos : 0 < srsLegWidth j k := by
        have hdiff : srsLegWidth j k = srsLegWidth j (k - 1) +
            (if k % 2 = 1 then a237048 j k else -a237048 j k) := by
          unfold srsLegWidth
          have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
        simp only [hk_odd, ↓reduceIte] at hdiff
        omega
      exact ⟨k, ⟨⟨hk_ge2, hkc⟩, hw_prev0, hw_pos⟩, Nat.div_div_self he_dvd (by omega)⟩
  -- Combine Step 1, Step 2, Step 3!
  rw [hparts_W, hPZ, hZP]
  unfold numTwoDenseSublists
  rw [ite_eq_right (by omega : j ≠ 0), countDenseGaps_eq_card j hj, denseGaps_eq_odd_gaps hq hjeq]
  have hpart_card : (Gaps.filter (fun d => B * d ≤ c)).card +
      (Gaps.filter (fun d => ¬ (B * d ≤ c))).card = Gaps.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  dsimp only [Gaps, B] at hpart_card ⊢
  omega


/-! ### Part 4: Main Theorem -/

theorem main_proof :
    ∀ k : ℕ, 1 ≤ k →
      (srsNumParts k = k.divisors.card ↔ numTwoDenseSublists k = k.divisors.card) := by
  intro k hk
  rw [srsNumParts_eq_numTwoDenseSublists hk]

end OMA.A244579Proof

/-! The prior A244579 proof gives both the part-count equivalence and a
cardinality formula for dense gaps. Exposing its private cardinality lemma
allows this module to pass from consecutive gaps to arbitrary divisor pairs. -/

namespace A377654

open OMA.S_oeis_a377654 OMA.S_oeis_a244579

private theorem parts_card_iff_no_weak_close_pair {m : ℕ} (hm : 1 ≤ m) :
    (partsSRS m).length = m.divisors.card ↔
      ¬ ∃ a b, a ∣ m ∧ b ∣ m ∧ a < b ∧ b ≤ 2 * a := by
  classical
  rw [partsSRS_length_eq_srsNumParts (by omega : 0 < m),
    OMA.A244579Proof.main_proof m hm, numTwoDenseSublists, ite_eq_right (by omega),
    OMA.A244579Proof.countDenseGaps_eq_card m hm]
  let good := m.divisors.filter (fun x => x < m ∧ ∀ y ∈ m.divisors, ¬ (x < y ∧ y ≤ 2 * x))
  have hmem : ∀ a, a ∈ m.divisors ↔ a ∣ m := fun a => by
    simp [Nat.mem_divisors, show m ≠ 0 by omega]
  have hself : m ∈ m.divisors := (hmem m).2 dvd_rfl
  have hnot : m ∉ good := by simp [good]
  have hsubset : insert m good ⊆ m.divisors :=
    Finset.insert_subset_iff.mpr ⟨hself, Finset.filter_subset _ _⟩
  have hcard : (insert m good).card = 1 + good.card := by
    rw [Finset.card_insert_of_notMem hnot, Nat.add_comm]
  change 1 + good.card = m.divisors.card ↔ _
  rw [← hcard]
  constructor
  · intro he
    have hs : insert m good = m.divisors :=
      Finset.eq_of_subset_of_card_le hsubset he.ge
    rintro ⟨a, b, ha, hb, hab, hclose⟩
    have hbm := Nat.le_of_dvd (by omega : 0 < m) hb
    have hag : a ∈ good := by
      have ha' : a ∈ insert m good := hs ▸ (hmem a).2 ha
      exact (Finset.mem_insert.mp ha').resolve_left (by omega)
    exact (Finset.mem_filter.mp hag).2.2 b ((hmem b).2 hb) ⟨hab, hclose⟩
  · intro h
    apply congrArg Finset.card
    apply Finset.Subset.antisymm hsubset
    intro a ha
    by_cases he : a = m
    · simp [he]
    · have ham := Nat.le_of_dvd (by omega : 0 < m) ((hmem a).1 ha)
      apply Finset.mem_insert_of_mem
      refine Finset.mem_filter.mpr ⟨ha, by omega, ?_⟩
      intro b hb hab
      exact h ⟨a, b, (hmem a).1 ha, (hmem b).1 hb, hab.1, hab.2⟩

/-- A244579 membership is exactly oddness with no strictly close divisor pair. -/
theorem qualifiesA244579_iff_odd_no_close {m : ℕ} :
    qualifiesA244579 m = true ↔ Odd m ∧
      ¬ ∃ a b, a ∣ m ∧ b ∣ m ∧ a < b ∧ b < 2 * a := by
  constructor
  · intro h
    simp only [qualifiesA244579, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have hm : 0 < m := h.1
    have hc := (parts_card_iff_no_weak_close_pair (by omega : 1 ≤ m)).1 h.2
    refine ⟨?_, ?_⟩
    · by_contra hodd
      have htwo : 2 ∣ m := by
        refine ⟨m / 2, ?_⟩
        have hn : m % 2 ≠ 1 := fun he => hodd ⟨m / 2, by omega⟩
        omega
      exact hc ⟨1, 2, one_dvd _, htwo, by decide, by decide⟩
    · rintro ⟨a, b, ha, hb, hab, hlt⟩
      exact hc ⟨a, b, ha, hb, hab, hlt.le⟩
  · rintro ⟨hodd, h⟩
    have hm : 0 < m := by obtain ⟨_, hq⟩ := hodd; omega
    have hc := (parts_card_iff_no_weak_close_pair (by omega : 1 ≤ m)).2
      (by
        rintro ⟨a, b, ha, hb, hab, hle⟩
        have hne : b ≠ 2 * a := by
          intro he
          have htwo : 2 ∣ m := dvd_trans ⟨a, he⟩ hb
          obtain ⟨t, ht⟩ := htwo
          obtain ⟨v, hv⟩ := hodd
          omega
        exact h ⟨a, b, ha, hb, hab, lt_of_le_of_ne hle hne⟩)
    simp [qualifiesA244579, hm, hc]


end A377654

namespace A377654

open OMA.S_oeis_a377654
open scoped BigOperators

private theorem widths_length {n : ℕ} (hn : 0 < n) : (widths n).length = row n := by
  simp [widths_eq_sum hn]

private theorem getD_take_last {l : List ℤ} {k : ℕ} (hk : k ≤ l.length)
    (hz : 0 < k → l.getD (k - 1) 0 = 0) :
    ∀ x ∈ (l.take k).getLast?, x = 0 := by
  intro x hx
  by_cases hk0 : k = 0
  · simp [hk0] at hx
  · rw [List.getLast?_eq_getElem?, List.length_take, min_eq_left hk,
      List.getElem?_take_of_lt (by omega)] at hx
    have h := hz (by omega)
    simpa [List.getD_eq_getElem?_getD, show l[k - 1]? = some x from hx] using h

private theorem terminal_split (l : List ℤ) (hl : l.getLastD 0 ≠ 0) :
    ∃ p c : List ℤ, l = p ++ c ∧ c ≠ [] ∧ (∀ x ∈ c, x ≠ 0) ∧
      (∀ x ∈ p.getLast?, x = 0) := by
  induction l with
  | nil => simp at hl
  | cons x l ih =>
    by_cases hnil : l = []
    · subst l
      exact ⟨[], [x], rfl, by simp, by simpa using hl, by simp⟩
    · have hlast : l.getLastD 0 ≠ 0 := by
        simpa only [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hnil] using hl
      obtain ⟨p,c,hpc,hc,hnz,hb⟩ := ih hlast
      cases p with
      | nil =>
        simp only [List.nil_append] at hpc
        by_cases hx : x = 0
        · exact ⟨[x],c,by simp [hpc],hc,hnz,by simpa using hx⟩
        · exact ⟨[],x::c,by simp [hpc],by simp,(fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hx) (hnz z)),by simp⟩
      | cons y ys =>
        exact ⟨x::y::ys,c,by simp [hpc],hc,hnz,by simpa using hb⟩

private theorem center_on_ones {n k : ℕ} (hn : 0 < n) (hk : k < row n)
    (hones : ∀ x ∈ (widths n).drop k, x = 1)
    (hb : ∀ x ∈ ((widths n).take k).getLast?, x = 0) :
    centralWidthOne n = true ∧ centralArea n = 2 * ((legs n).drop k).sum - 1 := by
  have hwlen := widths_length hn
  have hw := List.take_append_drop k (widths n)
  have hleg := List.take_append_drop k (legs n)
  have hc : (widths n).drop k ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [hwlen] at this
    omega
  have hwidth := centralWidthOne_of_terminal_ones hw.symm hc hones hb
  refine ⟨hwidth, ?_⟩
  let p := List.zipWith (· * ·) ((widths n).take k) ((legs n).take k)
  have hzip : List.zipWith (· * ·) (widths n) (legs n) = p ++ (legs n).drop k := by
    nth_rw 1 [← hw]
    nth_rw 1 [← hleg]
    rw [List.zipWith_append (by simp [hwlen])]
    congr 1
    apply List.ext_getElem
    · simp [hwlen]
    · intro i hi hj
      have hiw : i < ((widths n).drop k).length := by simpa [hwlen] using hj
      rw [List.getElem_zipWith, hones _ (List.getElem_mem hiw), one_mul]
  have hcnil : (legs n).drop k ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have hcnz : ∀ x ∈ (legs n).drop k, x ≠ 0 :=
    fun x hx => (leg_pos_of_mem (List.mem_of_mem_drop hx)).ne'
  have hpb : ∀ x ∈ p.getLast?, x = 0 := by
    intro x hx
    by_cases he : k = 0
    · simp [p, he] at hx
    · have hk0 : 0 < k := by omega
      have hp : p.length = k := by simp [p, hwlen, Nat.min_eq_left (by omega : k ≤ row n)]
      have hwtake : ((widths n).take k).length = k := by simp [hwlen, Nat.min_eq_left (by omega : k ≤ row n)]
      have htake : ((widths n).take k)[k - 1]'(by omega) = 0 := by
        apply hb
        have hh : ((widths n).take k).getLast? =
            some (((widths n).take k)[k - 1]'(by omega)) := by
          simp only [List.getLast?_eq_getElem?, hwtake]
          exact List.getElem?_eq_getElem (by omega)
        simp only [hh, Option.mem_def]
      rw [List.getLast?_eq_getElem?, hp, List.getElem?_eq_getElem (by omega)] at hx
      have hx' : p[k-1]'(by omega) = x := Option.some.inj hx
      have hval : p[k-1]'(by omega) = 0 := by
        simp only [p, List.getElem_zipWith]
        rw [htake, zero_mul]
      exact hx'.symm.trans hval
  rw [centralArea_terminal hzip hcnil hcnz hpb, centralWidthOne_getLastD hwidth]

private theorem exists_ones_cut {n : ℕ} (hw : centralWidthOne n = true) :
    ∃ k < (widths n).length,
      (∀ x ∈ (widths n).drop k, x = 1) ∧ (∀ x ∈ ((widths n).take k).getLast?, x = 0) := by
  obtain ⟨p,c,hpc,hc,hnz,hb⟩ := terminal_split (widths n) (by rw [centralWidthOne_getLastD hw]; decide)
  have hones := centralWidthOne_terminal hpc hc hnz hb hw
  refine ⟨p.length, ?_, ?_, ?_⟩
  · rw [hpc, List.length_append]; exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hc)
  · simpa [hpc]
  · simpa [hpc]

/-- The exact center-width-and-area membership test forces an odd root. -/
theorem odd_of_rootQualifies {m : ℕ} (hm : rootQualifies m = true) : Odd m := by
  simp only [rootQualifies, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  obtain ⟨⟨hm,hw⟩,ha⟩ := hm
  obtain ⟨k, hk, hones, hb⟩ := exists_ones_cut hw
  have hp : 0 < m ^ 2 := by positivity
  rw [widths_length hp] at hk
  have hArea := (center_on_ones hp hk hones hb).2
  rw [ha] at hArea
  refine ⟨m / 2, ?_⟩
  omega

/-- An odd root has no other divisor of its square between half the root and the root. -/
def NoCloseSquare (m : ℕ) : Prop := ∀ d, d ∣ m ^ 2 → d < m → 2 * d ≤ m

private theorem width_at_least_one {m k : ℕ} (ho : Odd m) (hm : 0 < m)
    (hmk : m ≤ k) (hkr : k ≤ row (m^2)) : 1 ≤ (widths (m^2)).getD (k-1) 0 := by
  rw [odd_square_width_at ho (by omega) hkr]
  have hmem : m ∈ (m^2).divisors.filter (fun d => d ≤ k ∧ k < 2*d) := by
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨dvd_pow_self m (by decide), by positivity⟩, hmk,
      lt_of_le_of_lt hkr (square_row_bounds hm).2⟩
  exact_mod_cast Finset.card_pos.mpr ⟨m, hmem⟩

/-- A qualifying root has the divisor gap needed for the square's central run. -/
theorem noCloseSquare_of_rootQualifies {m : ℕ} (h : rootQualifies m = true) :
    NoCloseSquare m := by
  have ho := odd_of_rootQualifies h
  have hm : 0 < m := by rcases ho with ⟨t, rfl⟩; omega
  have hp : 0 < m^2 := by positivity
  have hlen := widths_length hp
  have hr := square_row_bounds hm
  have hw : centralWidthOne (m^2) = true := by
    simp only [rootQualifies, Bool.and_eq_true] at h
    exact h.1.2
  obtain ⟨k,hk,hones,hb⟩ := exists_ones_cut hw
  have hk' : k ≤ m - 1 := by
    by_contra! hkm
    have hz : (widths (m^2)).getD (k-1) 0 = 0 := by
      have htake : ((widths (m^2)).take k).getLast? = (widths (m^2))[k-1]? := by
        rw [List.getLast?_eq_getElem?, List.length_take, min_eq_left (by omega : k ≤ (widths (m^2)).length),
          List.getElem?_take_of_lt (by omega)]
      rw [List.getD_eq_getElem?_getD]
      cases he : (widths (m^2))[k-1]? with
      | none => rfl
      | some x => exact hb x (htake.trans he)
    have := width_at_least_one ho hm (show m ≤ k by omega) (show k ≤ row (m^2) by omega)
    omega
  have hidx : m-1 < (widths (m^2)).length := by omega
  have hone : (widths (m^2)).getD (m-1) 0 = 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    apply hones
    apply List.mem_drop_iff_getElem.mpr
    refine ⟨m-1-k, by omega, ?_⟩
    simp only [show k + (m - 1 - k) = m - 1 by omega, Option.getD_some]
  rw [odd_square_width_at ho hm hr.1] at hone
  intro d hd hdm
  by_contra! hsmall
  let u := (m^2).divisors.filter (fun d => d ≤ m ∧ m < 2*d)
  have hdm' : d ∈ u := by
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hd, hp.ne'⟩, hdm.le, hsmall⟩
  have hm' : m ∈ u := by
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨dvd_pow_self m (by decide), hp.ne'⟩, le_rfl, by omega⟩
  have he : u = {m} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hm')
    have hu : (u.card : ℤ) = 1 := hone
    simp; omega
  have : d = m := by simpa [he] using hdm'
  omega

private theorem sum_range_list (f : ℕ → ℤ) (a l : ℕ) :
    ((List.range' a l).map f).sum = ∑ i ∈ Finset.range l, f (a+i) := by
  induction l generalizing a with
  | zero => simp
  | succ l ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih, Finset.sum_range_succ']
    simp [Nat.add_left_comm, Nat.add_comm, Int.add_comm]

private theorem sum_leg_drop (n k : ℕ) (hk : k ≤ row n) :
    ((legs n).drop k).sum = legEndpoint n (k+1) := by
  rw [legs_eq_endpoint_differences, ← List.map_drop, List.range_eq_range', List.drop_range']
  simp only [Nat.mul_one, Nat.zero_add]
  rw [sum_range_list]
  have h := sum_legEndpoint_sub_to_seam (n := n) (d := k+1) (by omega)
  rw [show row n+1-(k+1) = row n-k by omega] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- The gap is sufficient for exact source membership at every odd root. -/
theorem rootQualifies_of_odd_gap {m : ℕ} (ho : Odd m) (hg : NoCloseSquare m) :
    rootQualifies m = true := by
  have hm : 0 < m := by rcases ho with ⟨t,rfl⟩; omega
  have hp : 0 < m^2 := by positivity
  have hr := (square_row_bounds hm).1
  have hl := widths_length hp
  have hw := odd_square_center_widths ho hg
  let k := m-1
  have hk : k < row (m^2) := by dsimp [k]; omega
  have hones : ∀ x ∈ (widths (m^2)).drop k, x = 1 := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := List.mem_drop_iff_getElem.mp hx
    have hval := hw.1 (k+j+1) (by dsimp [k]; omega) (by omega)
    rw [show k+j+1-1=k+j by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)] at hval
    exact hx.symm.trans hval
  have hb := getD_take_last (l := widths (m^2)) (k := k) (by omega) (fun h => by
    dsimp [k]
    rw [show m-1-1=m-2 by omega, hw.2 (by dsimp [k] at h; omega)])
  obtain ⟨hc,ha⟩ := center_on_ones hp hk hones hb
  rw [sum_leg_drop _ _ (by omega), show k+1=m by dsimp [k]; omega] at ha
  have he := legEndpoint_at_odd_square_root (m := m) (by rcases ho with ⟨t,ht⟩; omega)
  have ha' : centralArea (m^2) = (m : ℤ) := by omega
  simp [rootQualifies, hm, hc, ha']

/-- The exact root predicate is equivalent to oddness and the divisor gap. -/
theorem rootQualifies_iff_odd_gap (m : ℕ) :
    rootQualifies m = true ↔ Odd m ∧ NoCloseSquare m :=
  ⟨fun h => ⟨odd_of_rootQualifies h, noCloseSquare_of_rootQualifies h⟩,
    fun h => rootQualifies_of_odd_gap h.1 h.2⟩


end A377654

namespace A377654

open OMA.S_oeis_a377654

/-- The two independent source predicates select exactly the same roots. -/
theorem sourcePredicates_agree (m : ℕ) :
    rootQualifies m = true ↔ qualifiesA244579 m = true := by
  rw [rootQualifies_iff_odd_gap, qualifiesA244579_iff_odd_no_close]
  apply and_congr_right
  intro ho
  have hm : 0 < m := by obtain ⟨k, rfl⟩ := ho; omega
  rw [← close_square_divisor_iff m hm]
  push Not
  exact Iff.rfl

/-- This is the second conjunct of the merged catalogue statement. -/
theorem squared_enumeration : ∀ n : ℕ, 1 ≤ n → a n = (b n)^2 := by
  intro n _
  have h : (fun m => rootQualifies m = true) = (fun m => qualifiesA244579 m = true) :=
    funext fun m => propext (sourcePredicates_agree m)
  simp [a, b, h]

/-- Every odd prime occurs as a qualifying root, so neither enumeration runs out. -/
theorem rootQualifies_infinite : (Set.ofPred (fun m => rootQualifies m = true)).Infinite := by
  apply rootQualifies_infinite_of_odd_primes
  intro p hp ho
  apply (sourcePredicates_agree p).2
  apply qualifiesA244579_iff_odd_no_close.2
  refine ⟨ho, ?_⟩
  rintro ⟨u, v, hu, hv, huv, hvu⟩
  rcases (Nat.dvd_prime hp).mp hu with rfl | rfl <;>
    rcases (Nat.dvd_prime hp).mp hv with rfl | rfl <;>
    have := hp.two_le <;> omega


end A377654

namespace A377654Area

/-- The ceiling whose successive differences give the source legs. -/
def endpoint (n k : ℕ) : ℤ :=
  Int.ceil (((n : ℚ) + 1) / (k : ℚ) - ((k : ℚ) + 1) / 2)

/-- The contribution of the width-one divisor interval `[d, 2*d)`. -/
theorem divisor_interval_area {d e : ℕ} (hd : Odd d) (he : Odd e) :
    2 * (endpoint (d * e) d - endpoint (d * e) (2 * d)) = (d : ℤ) + e := by
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := he
  have hdpos : (0 : ℚ) < d := by
    exact_mod_cast (show 0 < d by omega)
  have hdq : (d : ℚ) = 2 * (a : ℚ) + 1 := by exact_mod_cast (show d = 2 * a + 1 by omega)
  have heq : (e : ℚ) = 2 * (b : ℚ) + 1 := by exact_mod_cast (show e = 2 * b + 1 by omega)
  have h₁ : endpoint (d * e) d = (e : ℤ) - a := by
    unfold endpoint
    apply Int.ceil_eq_iff.mpr
    push_cast
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hdpos]
      rw [hdq, heq]
      nlinarith [show (0 : ℚ) ≤ a by positivity]
    · rw [sub_le_iff_le_add, div_le_iff₀ hdpos]
      rw [hdq, heq]
      nlinarith [show (0 : ℚ) ≤ a by positivity]
  have h₂ : endpoint (d * e) (2 * d) = (b : ℤ) - d + 1 := by
    unfold endpoint
    apply Int.ceil_eq_iff.mpr
    push_cast
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity : (0 : ℚ) < 2 * (d : ℚ))]
      rw [hdq, heq]
      nlinarith [show (0 : ℚ) ≤ a by positivity]
    · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : (0 : ℚ) < 2 * (d : ℚ))]
      rw [hdq, heq]
      nlinarith [show (0 : ℚ) ≤ a by positivity]
  rw [h₁, h₂]
  omega

theorem divisor_pair_gt_root {m d e : ℕ} (hd : d < m) (h : d * e = m ^ 2) :
    2 * m < d + e := by
  by_contra! hbound
  have hr : (d : ℤ) * e = (m : ℤ) ^ 2 := by exact_mod_cast h
  have hgap : 0 < (m : ℤ) - d := by omega
  have hsq := mul_pos hgap hgap
  have hmul := mul_nonneg (show (0 : ℤ) ≤ d by positivity)
    (show 0 ≤ 2 * (m : ℤ) - d - e by omega)
  nlinarith only [hr, hsq, hmul]

end A377654Area

namespace A377654

open OMA.S_oeis_a377654
open scoped BigOperators

/-- The divisor interval contributes one unit of width at each covered column. -/
theorem square_width_pos_of_interval {m d k : ℕ} (ho : Odd m) (hd : d ∣ m^2)
    (hk : 0 < k) (hr : k ≤ row (m^2)) (hdk : d ≤ k) (hkd : k < 2*d) :
    1 ≤ (widths (m^2)).getD (k-1) 0 := by
  rw [odd_square_width_at ho hk hr]
  have hm : 0 < m := by obtain ⟨t, rfl⟩ := ho; omega
  have hmem : d ∈ (m^2).divisors.filter (fun v => v ≤ k ∧ k < 2*v) := by
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hd, by positivity⟩, hdk, hkd⟩
  exact_mod_cast Finset.card_pos.mpr ⟨d, hmem⟩

/-- Every complete noncentral divisor interval alone contributes more
than the central area, measured in the half-diagram. -/
theorem square_interval_half_area_gt {m d : ℕ} (ho : Odd m) (hg : NoCloseSquare m)
    (hd : d ∣ m ^ 2) (hdm : d < m) :
    (m : ℤ) < ∑ i ∈ Finset.range d, (widths (m^2)).getD (d-1+i) 0 *
      (legEndpoint (m^2) (d+i) - legEndpoint (m^2) (d+i+1)) := by
  have hm : 0 < m := by obtain ⟨k, rfl⟩ := ho; omega
  have hp : 0 < m ^ 2 := by positivity
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hp
  have htop := hg d hd hdm
  have hrow := (square_row_bounds hm).1
  obtain ⟨e, he⟩ := hd
  have ho2 : Odd (m ^ 2) := ho.pow
  rw [he] at ho2
  obtain ⟨hdo, heo⟩ := Nat.odd_mul.mp ho2
  have hsum : (∑ i ∈ Finset.range d, (legEndpoint (m^2) (d+i) -
      legEndpoint (m^2) (d+i+1))) = legEndpoint (m^2) d -
        legEndpoint (m^2) (2*d) := by
    simpa only [two_mul] using sum_legEndpoint_sub (m^2) d d
  have harea := A377654Area.divisor_interval_area hdo heo
  change 2 * (legEndpoint (d*e) d - legEndpoint (d*e) (2*d)) = _ at harea
  rw [← he, ← hsum] at harea
  have hpair := A377654Area.divisor_pair_gt_root hdm he.symm
  have hfirst : (m : ℤ) < ∑ i ∈ Finset.range d,
      (legEndpoint (m^2) (d+i) - legEndpoint (m^2) (d+i+1)) := by
    omega
  refine lt_of_lt_of_le hfirst (Finset.sum_le_sum ?_)
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hk : d+i ≤ row (m^2) := by omega
  have hd' : d ∣ m ^ 2 := ⟨e, he⟩
  have hwidth : 1 ≤ (widths (m^2)).getD (d-1+i) 0 := by
    rw [show d-1+i = (d+i)-1 by omega]
    exact square_width_pos_of_interval ho hd' (by omega) hk (by omega) (by omega)
  have hleg := legEndpoint_sub_pos (by omega : 1 ≤ d+i) hk
  simpa using mul_le_mul_of_nonneg_right hwidth hleg.le

/-- A positive column left of the center lies in a full divisor interval
which stays strictly left of the center. -/
theorem exists_left_divisor_interval {m k : ℕ} (ho : Odd m) (hg : NoCloseSquare m)
    (hk : 1 ≤ k) (hkm : k < m) (hw : 0 < (widths (m^2)).getD (k-1) 0) :
    ∃ d, d ∣ m^2 ∧ d ≤ k ∧ k < 2*d ∧ 2*d ≤ m := by
  have hm : 0 < m := by omega
  have hr := (square_row_bounds hm).1
  rw [odd_square_width_at ho hk (by omega)] at hw
  have hcard : 0 < ((m^2).divisors.filter (fun d => d ≤ k ∧ k < 2*d)).card := by
    exact_mod_cast hw
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hcard
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  exact ⟨d, hd.1.1, hd.2.1, hd.2.2, hg d hd.1.1 (by omega)⟩


end A377654

namespace A377654

open OMA.S_oeis_a377654
open scoped BigOperators

private def nz (x : ℤ) : Bool := x != 0

private theorem run_ne_zero {p g : List ℤ} (hg : g ∈ runsBy nz p)
    (hn : g.headD 0 != 0) : ∀ x ∈ g, x ≠ 0 := by
  rw [runsBy_eq_splitBy] at hg
  have hchain := List.isChain_of_mem_splitBy hg
  have aux : ∀ l : List ℤ, (l.IsChain fun x y => (nz x == nz y) = true) →
      l.headD 0 ≠ 0 → ∀ x ∈ l, x ≠ 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hc ha x hx
      change a ≠ 0 at ha
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      cases l with
      | nil => simp at hx
      | cons b l =>
        have h := hc.rel_head? (y := b) (by simp)
        have ha' : nz a = true := bne_iff_ne.mpr ha
        have hb : b ≠ 0 := bne_iff_ne.mp ((beq_iff_eq.mp h).symm.trans ha')
        exact ih hc.tail hb x hx
  exact aux g hchain (bne_iff_ne.mp hn)

private theorem run_factor {p g : List ℤ} (hg : g ∈ runsBy nz p)
    (hn : g.headD 0 != 0) :
    ∃ l r : List ℤ, p = l ++ g ++ r ∧
      (∀ x ∈ l.getLast?, x = 0) ∧ (∀ x ∈ r.head?, x = 0) := by
  have hpos := run_ne_zero hg hn
  rw [runsBy_eq_splitBy] at hg
  obtain ⟨l, r, hr⟩ := List.append_of_mem hg
  have hflat := List.flatten_splitBy (fun x y => nz x == nz y) p
  rw [hr, List.flatten_append, List.flatten_cons] at hflat
  have hc := List.isChain_getLast_head_splitBy (fun x y => nz x == nz y) p
  rw [hr] at hc
  have hn' : [] ∉ l ++ g :: r := hr ▸ List.nil_notMem_splitBy _ p
  refine ⟨l.flatten, r.flatten, by simpa only [List.append_assoc] using hflat.symm, ?_, ?_⟩
  · intro x hx
    induction l using List.reverseRecOn with
    | nil => simp at hx
    | append_singleton l z ih =>
      have hz : z ≠ [] := fun h => hn' (by simp [h])
      rw [List.flatten_append, List.flatten_singleton, List.getLast?_append, List.getLast?_eq_some_getLast hz] at hx
      have hx' : z.getLast hz = x := by simpa using hx
      have hboundary := (List.isChain_append.mp hc).2.2 z (by simp) g (by simp)
      obtain ⟨hza, hga, he⟩ := hboundary
      have hgkey : nz (g.head hga) = true := bne_iff_ne.mpr (hpos _ (List.head_mem hga))
      rw [hgkey, hx'] at he
      exact not_not.mp (fun h => by simp [nz, h] at he)
  · intro x hx
    cases r with
    | nil => simp at hx
    | cons z r =>
      have hz : z ≠ [] := fun h => hn' (by simp [h])
      rw [List.flatten_cons, List.head?_append, List.head?_eq_some_head hz] at hx
      have hx' : z.head hz = x := by simpa using hx
      have hboundary := (List.isChain_append.mp hc).2.1.rel_head? (y := z) (by simp)
      obtain ⟨hga, hza, he⟩ := hboundary
      have hgkey : nz (g.getLast hga) = true := bne_iff_ne.mpr (hpos _ (List.getLast_mem hga))
      rw [hgkey, hx'] at he
      exact not_not.mp (fun h => by simp [nz, h] at he)

/-- Consecutive nonzero positions through the first element of a positive run
cannot cross either boundary of that run. -/
theorem nonzero_interval_stays_in_run {p g : List ℤ} (hg : g ∈ runsBy nz p)
    (hn : g.headD 0 != 0) :
    ∃ l r : List ℤ, p = l ++ g ++ r ∧ g ≠ [] ∧
      ∀ a b : ℕ, a ≤ l.length → l.length < b → b ≤ p.length →
        (∀ i, a ≤ i → i < b → p.getD i 0 ≠ 0) →
        l.length ≤ a ∧ b ≤ l.length + g.length := by
  obtain ⟨l, r, hp, hl, hr⟩ := run_factor hg hn
  have hgn : g ≠ [] := by intro he; simp [he] at hn
  refine ⟨l, r, hp, hgn, ?_⟩
  intro a b hla hlb hb ht
  constructor
  · by_contra! he
    have hidx : l.length - 1 < l.length := by omega
    have hval : l.getD (l.length - 1) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      apply hl
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hidx]
      rfl
    apply ht (l.length - 1) (by omega) (by omega)
    rw [hp, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_left hidx, ← List.getD_eq_getElem?_getD]
    exact hval
  · by_contra! he
    have hrlen : 0 < r.length := by rw [hp] at hb; simp only [List.length_append] at hb; omega
    have hval : r.getD 0 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrlen]
      apply hr
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hrlen]
      rfl
    apply ht (l.length + g.length) (by omega) (by omega)
    rw [hp, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [List.length_append]),
      List.length_append, Nat.sub_self, ← List.getD_eq_getElem?_getD]
    exact hval

end A377654

namespace A377654

open OMA.S_oeis_a377654
open scoped BigOperators

private def half (n : ℕ) : List ℤ := List.zipWith (· * ·) (widths n) (legs n)

private theorem half_length {n : ℕ} (hn : 0 < n) : (half n).length = row n := by
  unfold half
  simp [List.length_zipWith, widths_eq_sum hn]

private theorem half_at {n j : ℕ} (hn : 0 < n) (hj : j < row n) :
    (half n).getD j 0 = (widths n).getD j 0 *
      (legEndpoint n (j+1) - legEndpoint n (j+2)) := by
  have hh : j < (half n).length := by rwa [half_length hn]
  have hw : j < (widths n).length := by simpa [widths_eq_sum hn] using hj
  have hleg : (legs n).getD j 0 = legEndpoint n (j+1) - legEndpoint n (j+2) := by
    rw [legs_eq_endpoint_differences, List.getD_eq_getElem _ _ (by simpa using hj),
      List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ hh, List.getD_eq_getElem _ _ hw,
      ← hleg, List.getD_eq_getElem _ _ (by simpa using hj)]
  exact List.getElem_zipWith

private theorem getD_take_eq {p : List ℤ} {k j : ℕ} (hj : j < k) :
    (p.take k).getD j 0 = p.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, hj]

private theorem sum_eq_index_sum (g : List ℤ) :
    g.sum = ∑ i ∈ Finset.range g.length, g.getD i 0 := by
  induction g with
  | nil => simp
  | cons x g ih => simp [Finset.sum_range_succ', ih, add_comm]

private theorem run_sum_eq_interval (l g r : List ℤ) :
    g.sum = ∑ i ∈ Finset.Ico l.length (l.length + g.length), (l ++ g ++ r).getD i 0 := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_eq_index_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi']

private theorem left_run_area {m : ℕ} (ho : Odd m) (hg : NoCloseSquare m)
    {g : List ℤ} (hmem : g ∈ runsBy (fun x => x != 0) ((half (m^2)).take (m-1)))
    (hhead : g.headD 0 != 0) : (m : ℤ) < g.sum := by
  let p := (half (m^2)).take (m-1)
  have hm : 0 < m := by obtain ⟨t, rfl⟩ := ho; omega
  have hp : 0 < m^2 := by positivity
  have hmrow := (square_row_bounds hm).1
  have hplen : p.length = m-1 := by simp [p, half_length hp, min_eq_left (by omega : m-1 ≤ row (m^2))]
  obtain ⟨l, r, hsplit, hgn, hcontain⟩ := nonzero_interval_stays_in_run hmem hhead
  change p = l ++ g ++ r at hsplit
  have hglen : 0 < g.length := List.length_pos_iff.mpr hgn
  have hstart : l.length < m-1 := by rw [hsplit] at hplen; simp only [List.length_append] at hplen; omega
  have hhead' : p.getD l.length 0 = g.headD 0 := by
    rw [hsplit, List.append_assoc]
    simp [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_eq_getElem?,
      List.getElem?_append_right, List.getElem?_append_left hglen]
  have hstart_area : p.getD l.length 0 ≠ 0 := hhead'.trans_ne (bne_iff_ne.mp hhead)
  have hstart_area' : (half (m^2)).getD l.length 0 ≠ 0 := by
    rwa [getD_take_eq hstart] at hstart_area
  have hstart_width : 0 < (widths (m^2)).getD l.length 0 := by
    rw [half_at hp (by omega)] at hstart_area'
    have hne := (mul_ne_zero_iff.mp hstart_area').1
    have hnonneg : 0 ≤ (widths (m^2)).getD l.length 0 := by
      rw [← show l.length+1-1=l.length by omega,
        odd_square_width_at ho (k := l.length+1) (by omega) (by omega)]
      exact Int.natCast_nonneg _
    exact lt_of_le_of_ne hnonneg hne.symm
  obtain ⟨d, hd, hdl, hld, hdm⟩ := exists_left_divisor_interval ho hg
    (k := l.length+1) (by omega) (by omega) (by simpa using hstart_width)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hp
  have hinterval : ∀ i, d-1 ≤ i → i < 2*d-1 → p.getD i 0 ≠ 0 := by
    intro i hi₁ hi₂
    change ((half (m^2)).take (m-1)).getD i 0 ≠ 0
    rw [getD_take_eq (by omega), half_at hp (by omega)]
    have hw := square_width_pos_of_interval ho hd (k := i+1) (by omega) (by omega) (by omega) (by omega)
    have hl := legEndpoint_sub_pos (n := m^2) (k := i+1) (by omega) (by omega)
    apply mul_ne_zero (by simpa using (lt_of_lt_of_le Int.zero_lt_one hw).ne')
    exact hl.ne'
  have hbound : 2*d-1 ≤ p.length := by omega
  obtain ⟨hlo,hhi⟩ := hcontain (d-1) (2*d-1) (by omega) (by omega) hbound hinterval
  have hsum : (m : ℤ) < ∑ i ∈ Finset.Ico (d-1) (2*d-1), p.getD i 0 := by
    rw [Finset.sum_Ico_eq_sum_range, show 2*d-1-(d-1) = d by omega]
    apply lt_of_lt_of_eq (square_interval_half_area_gt ho hg hd (by omega))
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    change _ = ((half (m^2)).take (m-1)).getD (d-1+i) 0
    rw [getD_take_eq (by omega), half_at hp (by omega)]
    rw [show d-1+i+1=d+i by omega, show d-1+i+2=d+i+1 by omega]
  refine lt_of_lt_of_le hsum ?_
  rw [run_sum_eq_interval l g r, ← hsplit]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hlo hhi) ?_
  intro i hi _
  have hi' := Finset.mem_Ico.mp hi
  have hirow : i < m-1 := by rw [hsplit] at hplen; simp only [List.length_append] at hplen; omega
  change 0 ≤ ((half (m^2)).take (m-1)).getD i 0
  rw [getD_take_eq hirow, half_at hp (by omega), ← show i + 1 - 1 = i by omega,
    odd_square_width_at ho (k := i+1) (by omega) (by omega)]
  exact mul_nonneg (Int.natCast_nonneg _) (legEndpoint_sub_pos (by omega) (by omega)).le

/-- For a qualifying square, each noncentral area exceeds the central area. -/
theorem rootwise_minimum (m : ℕ) (h : rootQualifies m = true) :
    ∀ s ∈ partsSRS (m ^ 2), s ≠ centralArea (m ^ 2) → centralArea (m ^ 2) < s := by
  obtain ⟨ho,hg⟩ := (rootQualifies_iff_odd_gap m).mp h
  have hm : 0 < m := by obtain ⟨t, rfl⟩ := ho; omega
  have hp : 0 < m^2 := by positivity
  have hrow := (square_row_bounds hm).1
  have hw := odd_square_center_widths ho hg
  let p := (half (m^2)).take (m-1)
  let c := (half (m^2)).drop (m-1)
  let left := ((runsBy (fun x => x != 0) p).filter (fun g => g.headD 0 != 0)).map List.sum
  have hsplit : List.zipWith (· * ·) (widths (m^2)) (legs (m^2)) = p ++ c :=
    (List.take_append_drop _ _).symm
  have hc : c ≠ [] := by simp [c, half_length hp, show ¬ row (m^2) ≤ m-1 by omega]
  have hpos : ∀ x ∈ c, x ≠ 0 := by
    intro x hx
    obtain ⟨j, hj, he⟩ := List.mem_drop_iff_getElem.mp hx
    have hjrow : m-1+j < row (m^2) := by rw [half_length hp] at hj; omega
    rw [← List.getD_eq_getElem _ 0, half_at hp hjrow, ← show (m-1+j+1)-1 = m-1+j by omega,
      hw.1 _ (by omega) (by omega), one_mul] at he
    rw [← he]
    exact (legEndpoint_sub_pos (by omega) (by omega)).ne'
  have hb : ∀ x ∈ p.getLast?, x = 0 := by
    intro x hx
    by_cases hm1 : m = 1
    · simp [p,hm1] at hx
    have hplen : p.length = m-1 := by simp [p, half_length hp, min_eq_left (by omega : m-1 ≤ row (m^2))]
    rw [List.getLast?_eq_getElem?, hplen, show m-1-1=m-2 by omega] at hx
    have hx' : p.getD (m-2) 0 = x := by simp [List.getD_eq_getElem?_getD, show p[m-2]? = some x from hx]
    change ((half (m^2)).take (m-1)).getD (m-2) 0 = x at hx'
    rw [getD_take_eq (by omega), half_at hp (by omega), hw.2 (by omega), zero_mul] at hx'
    exact hx'.symm
  have hl : ∀ x ∈ left, (m : ℤ) < x := by
    intro x hx
    obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hx
    have hg'' := List.mem_filter.mp hg'
    exact left_run_area ho hg hg''.1 hg''.2
  have hparts := partsSRS_terminal_mirror hsplit hc hpos hb
  change partsSRS (m^2) = left ++ (2*c.sum - (widths (m^2)).getLastD 0) :: left.reverse at hparts
  rw [← centralArea_terminal hsplit hc hpos hb] at hparts
  have harea : centralArea (m^2) = (m : ℤ) := by
    simp only [rootQualifies, Bool.and_eq_true, beq_iff_eq] at h
    exact h.2
  intro x hx hne
  rw [hparts] at hx
  simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hx
  rcases hx with hx | he | hx
  · exact harea ▸ hl x hx
  · exact (hne he).elim
  · exact harea ▸ hl x hx


end A377654

/-- Both conjectures in the merged A377654 statement. -/
theorem OMA.solution :
    (∀ n : ℕ, 1 ≤ n →
      IsLeast {s : ℤ | s ∈ OMA.S_oeis_a377654.partsSRS (OMA.S_oeis_a377654.a n)}
        (OMA.S_oeis_a377654.centralArea (OMA.S_oeis_a377654.a n))) ∧
    (∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a377654.a n = (OMA.S_oeis_a377654.b n) ^ 2) :=
  OMA.S_oeis_a377654.main_of_rootwise A377654.sourcePredicates_agree
    A377654.rootQualifies_infinite A377654.rootwise_minimum

#print axioms OMA.solution
