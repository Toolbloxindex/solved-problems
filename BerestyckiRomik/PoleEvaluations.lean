module

public import BerestyckiRomik.Defs
public import BerestyckiRomik.FormalResidues
public import BerestyckiRomik.Lemma3

@[expose] public section

open Finset Polynomial

namespace BerestyckiRomik

/-!
# Pole Evaluations and Normalized Residues (Section 4 of `DYADIC-KERNEL.md`)

This module proves all pole evaluations of `P_poly b` at the `2b + 1` simple roots of `D_poly b`
for every `b ≥ 2`, without using `Real.Gamma` or `RatFunc`:
- Unified mixed-binomial identity (`ascFact_mul_mixedBinom`) covering both eq. (12)–(14) and eq. (15)
- Computable `fourPowChooseHalf` proving integrality of `4 ^ j * Ring.choose (m + 1/2) j`
- Cleared basis polynomials `F_tilde b k` and `G_tilde b k` with exact vanishing and residue ratios
- Vanishing at `0` (`P_poly_eval_zero`) and positive integers `1 ≤ r ≤ (b + 1) / 2` (`P_poly_eval_pos_int`)
- Exact residue formula at negative integers `-s` (`P_poly_eval_neg_int`, eq. 14)
- Exact residue formula at positive half-integers `t + 1/2` (`P_poly_eval_half_int`, eq. 15)
-/

/-! ### Elementary product and factorial helpers -/

lemma ascFact_add {R : Type*} [CommRing R] (x : R) (m n : ℕ) :
    ascFact x (m + n) = ascFact x m * ascFact (x + (m : R)) n := by
  unfold ascFact
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  push_cast; ring

lemma descFact_add {R : Type*} [CommRing R] (x : R) (m n : ℕ) :
    descFact x (m + n) = descFact x m * descFact (x - (m : R)) n := by
  unfold descFact
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  push_cast; ring

lemma descFact_neg_even (x : ℚ) (m : ℕ) :
    descFact x (2 * m) = ascFact (-x) (2 * m) := by
  unfold descFact ascFact
  calc
    ∏ i ∈ Finset.range (2 * m), (x - (i : ℚ))
        = ∏ i ∈ Finset.range (2 * m), ((-1 : ℚ) * (-x + (i : ℚ))) :=
          Finset.prod_congr rfl fun i _ => by ring
    _ = (-1 : ℚ) ^ (2 * m) * ∏ i ∈ Finset.range (2 * m), (-x + (i : ℚ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ = ∏ i ∈ Finset.range (2 * m), (-x + (i : ℚ)) := by
          rw [pow_mul]; norm_num

lemma ascFact_nat_succ (m d : ℕ) :
    ascFact ((m + 1 : ℕ) : ℚ) d = ((m + d).factorial : ℚ) / (m.factorial : ℚ) := by
  induction d with
  | zero =>
    simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  | succ d ih =>
    rw [ascFact_succ, ih, show m + (d + 1) = (m + d) + 1 by omega, Nat.factorial_succ]
    push_cast; ring

lemma descFact_eq_zero_of_lt_nat (n d : ℕ) (h : n < d) :
    descFact (n : ℚ) d = 0 := by
  unfold descFact
  exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self _)

lemma Ring_choose_nat (n k : ℕ) :
    Ring.choose (n : ℚ) k = (Nat.choose n k : ℚ) := by
  rw [Ring_choose_eq_descFact_div]
  by_cases hkn : k ≤ n
  · have h1 := descFact_nat_add (n - k) k
    rw [Nat.sub_add_cancel hkn] at h1
    rw [h1]
    have hch := Nat.choose_mul_factorial_mul_factorial hkn
    have hch_q : (Nat.choose n k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast hch
    have hne1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hne2 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_div, div_eq_iff (mul_ne_zero hne2 hne1)]
    linarith
  · rw [descFact_eq_zero_of_lt_nat n k (by omega), zero_div, Nat.choose_eq_zero_of_lt (by omega),
      Nat.cast_zero]

private lemma ascFact_eq_Icc_prod (a : ℚ) (p : ℤ) (d : ℕ) :
    ascFact (a + (p : ℚ)) d = ∏ k ∈ Finset.Icc p (p + (d : ℤ) - 1), (a + (k : ℚ)) := by
  unfold ascFact
  refine Finset.prod_bij (fun i _ => p + (i : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
  · intro i1 _ i2 _ h; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨(k - p).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · omega
  · intro i _; push_cast; ring

private lemma descFact_eq_Icc_prod (a : ℚ) (r : ℤ) (d : ℕ) :
    descFact (a + (r : ℚ)) d = ∏ k ∈ Finset.Icc (r - (d : ℤ) + 1) r, (a + (k : ℚ)) := by
  unfold descFact
  refine Finset.prod_bij (fun i _ => r - (i : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
  · intro i1 _ i2 _ h; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨(r - k).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · omega
  · intro i _; push_cast; ring

private lemma interval_prod_swap {R : Type*} [CommRing R] (f : ℤ → R)
    (p q r s : ℤ) (hps : p ≤ s + 1) (hqr : q ≤ r + 1) (hpr : p ≤ r + 1) (hqs : q ≤ s + 1) :
    (∏ k ∈ Finset.Icc q s, f k) * (∏ k ∈ Finset.Icc p r, f k) =
      (∏ k ∈ Finset.Icc p s, f k) * (∏ k ∈ Finset.Icc q r, f k) := by
  by_cases hpq : p ≤ q
  · have hps_split : Finset.Icc p s = Finset.Icc p (q - 1) ∪ Finset.Icc q s := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hpr_split : Finset.Icc p r = Finset.Icc p (q - 1) ∪ Finset.Icc q r := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Icc p (q - 1)) (Finset.Icc q s) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hd2 : Disjoint (Finset.Icc p (q - 1)) (Finset.Icc q r) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hps_split, hpr_split, Finset.prod_union hd1, Finset.prod_union hd2]; ring
  · have hqs_split : Finset.Icc q s = Finset.Icc q (p - 1) ∪ Finset.Icc p s := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hqr_split : Finset.Icc q r = Finset.Icc q (p - 1) ∪ Finset.Icc p r := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Icc q (p - 1)) (Finset.Icc p s) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hd2 : Disjoint (Finset.Icc q (p - 1)) (Finset.Icc p r) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hqs_split, hqr_split, Finset.prod_union hd1, Finset.prod_union hd2]; ring

/-- Odd double factorial `∏_{k=0}^{n-1} (2k + 1)` over `ℚ`. -/
def oddDoubleFact (n : ℕ) : ℚ :=
  ∏ k ∈ Finset.range n, (2 * (k : ℚ) + 1)

@[simp] lemma oddDoubleFact_zero : oddDoubleFact 0 = 1 := by simp [oddDoubleFact]

lemma oddDoubleFact_succ (n : ℕ) :
    oddDoubleFact (n + 1) = (2 * (n : ℚ) + 1) * oddDoubleFact n := by
  simp [oddDoubleFact, Finset.prod_range_succ, mul_comm]

lemma oddDoubleFact_mul_two_pow_factorial (n : ℕ) :
    oddDoubleFact n * ((2 : ℚ) ^ n * (n.factorial : ℚ)) = ((2 * n).factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [oddDoubleFact_succ, pow_succ, Nat.factorial_succ,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    calc
      (2 * (n : ℚ) + 1) * oddDoubleFact n * ((2 : ℚ) ^ n * 2 * (((n : ℚ) + 1) * (n.factorial : ℚ)))
          = (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) *
            (oddDoubleFact n * ((2 : ℚ) ^ n * (n.factorial : ℚ))) := by ring
      _ = (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * ((2 * n).factorial : ℚ) := by rw [ih]
      _ = _ := by ring

lemma oddDoubleFact_prod_Icc (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, (2 * (k : ℚ) + 1) = oddDoubleFact (n + 1) := by
  induction n with
  | zero =>
    simp [oddDoubleFact]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (n + 1) ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.prod_insert hnot, ih, oddDoubleFact_succ (n + 1)]

lemma prod_Icc_two_split {R : Type*} [CommRing R] (b : ℕ) (f : ℕ → R) :
    ∏ m ∈ Finset.Icc 2 (b + 1), f m =
      (∏ r ∈ Finset.Icc 1 ((b + 1) / 2), f (2 * r)) *
        (∏ t ∈ Finset.Icc 1 (b / 2), f (2 * t + 1)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hIcc : Finset.Icc 2 (b + 1 + 1) = insert (b + 2) (Finset.Icc 2 (b + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (b + 2) ∉ Finset.Icc 2 (b + 1) := by simp
    rw [hIcc, Finset.prod_insert hnot, ih]
    rcases Nat.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hb : b = 2 * m := by omega
      subst hb
      have h1 : (2 * m + 1) / 2 = m := by omega
      have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h3 : (2 * m) / 2 = m := by omega
      rw [h1, h2, h3]
      have hIcc' : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot' : (m + 1) ∉ Finset.Icc 1 m := by simp
      rw [hIcc', Finset.prod_insert hnot', show 2 * (m + 1) = 2 * m + 2 by omega]
      ring
    · have hb : b = 2 * m + 1 := by omega
      subst hb
      have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h2 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
      have h3 : (2 * m + 1) / 2 = m := by omega
      rw [h1, h2, h3]
      have hIcc' : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot' : (m + 1) ∉ Finset.Icc 1 m := by simp
      have hprod2 : ∏ t ∈ Finset.Icc 1 (m + 1), f (2 * t + 1) =
          f (2 * m + 1 + 2) * ∏ t ∈ Finset.Icc 1 m, f (2 * t + 1) := by
        rw [hIcc', Finset.prod_insert hnot', show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega]
      rw [hprod2]
      ring

/-! ### Unified mixed-binomial identity (eqs. 12–15) and computable half-integer binomials -/

/-- Mixed binomial combination `ℬ(q, n) = ∑_{i=0}^3 c_i choose(q, n - i)` with
`(c_0, c_1, c_2, c_3) = (2, 3, -3, -2)`. -/
noncomputable def mixedBinom (q : ℚ) (n : ℕ) : ℚ :=
  2 * Ring.choose q n +
    (if 1 ≤ n then 3 * Ring.choose q (n - 1) else 0) +
    (if 2 ≤ n then -3 * Ring.choose q (n - 2) else 0) +
    (if 3 ≤ n then -2 * Ring.choose q (n - 3) else 0)

/-- Computable integer version of `mixedBinom` for natural arguments `q : ℕ`. -/
def mixedBinomInt (q n : ℕ) : ℤ :=
  2 * (Nat.choose q n : ℤ) +
    (if 1 ≤ n then 3 * (Nat.choose q (n - 1) : ℤ) else 0) +
    (if 2 ≤ n then -3 * (Nat.choose q (n - 2) : ℤ) else 0) +
    (if 3 ≤ n then -2 * (Nat.choose q (n - 3) : ℤ) else 0)

lemma mixedBinomInt_cast (q n : ℕ) :
    (mixedBinomInt q n : ℚ) = mixedBinom (q : ℚ) n := by
  unfold mixedBinomInt mixedBinom
  push_cast
  simp only [Ring_choose_nat]

/-- Elementary cubic identity (eq. 13 of `DYADIC-KERNEL.md`). -/
lemma cubic_falling_identity (A B : ℚ) :
    (A - B) * (A + 2 * B - 2) * (2 * A + B - 2) =
      2 * descFact A 3 + 3 * descFact A 2 * descFact B 1 -
        3 * descFact A 1 * descFact B 2 - 2 * descFact B 3 := by
  simp only [descFact, Finset.prod_range_succ, Finset.prod_range_zero]
  push_cast
  ring

private lemma ascFact_mul_descFact_choose_term (h : ℚ) (n i : ℕ) (hi : i ≤ 3) :
    ascFact h (n + 3) * (n.factorial : ℚ) *
        (if i ≤ n then Ring.choose (h - 1 + 2 * (n : ℚ)) (n - i) else 0) =
      ascFact h (2 * n) * descFact (h + (n : ℚ) + 2) (3 - i) * descFact (n : ℚ) i := by
  by_cases hin : i ≤ n
  · rw [ite_eq_left hin, Ring_choose_eq_descFact_div]
    have hfac_n : descFact (n : ℚ) i * ((n - i).factorial : ℚ) = (n.factorial : ℚ) := by
      have h1 := descFact_nat_add (n - i) i
      rw [Nat.sub_add_cancel hin] at h1
      have hne : ((n - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [h1, div_mul_cancel₀ _ hne]
    have hasc_split1 : ascFact h (n + 3) =
        ascFact h (n + i) * descFact (h + (n : ℚ) + 2) (3 - i) := by
      rw [show n + 3 = (n + i) + (3 - i) by omega, ascFact_add]
      congr 1
      have h3i : 3 - i = 0 ∨ 3 - i = 1 ∨ 3 - i = 2 ∨ 3 - i = 3 := by omega
      rcases h3i with h0 | h1 | h2 | h3
      · rw [h0]; simp
      · have hi2 : i = 2 := by omega
        subst hi2; rw [h1]; simp [ascFact, descFact]; ring
      · have hi1 : i = 1 := by omega
        subst hi1; rw [h2]; simp [ascFact, descFact, Finset.prod_range_succ]; ring
      · have hi0 : i = 0 := by omega
        subst hi0; rw [h3]; simp [ascFact, descFact, Finset.prod_range_succ]; ring
    have hasc_split2 : ascFact h (n + i) * descFact (h - 1 + 2 * (n : ℚ)) (n - i) =
        ascFact h (2 * n) := by
      by_cases hni : n = i
      · subst hni; simp [show n + n = 2 * n by omega]
      · have hn1 : 1 ≤ n := by omega
        conv_rhs => rw [show 2 * n = (n + i) + (n - i) by omega, ascFact_add]
        congr 1
        have heq1 : descFact (h - 1 + 2 * (n : ℚ)) (n - i) =
            ∏ k ∈ Finset.Icc ((n + i : ℕ) : ℤ) ((2 * n - 1 : ℕ) : ℤ), (h + (k : ℚ)) := by
          have h1 := descFact_eq_Icc_prod h ((2 * n - 1 : ℕ) : ℤ) (n - i)
          have harg : h + (((2 * n - 1 : ℕ) : ℤ) : ℚ) = h - 1 + 2 * (n : ℚ) := by
            have h2n : 1 ≤ 2 * n := by omega
            push_cast [Nat.cast_sub h2n]; ring
          have hlo : ((2 * n - 1 : ℕ) : ℤ) - ((n - i : ℕ) : ℤ) + 1 = ((n + i : ℕ) : ℤ) := by
            omega
          rw [harg, hlo] at h1
          exact h1
        have heq2 : ascFact (h + ((n + i : ℕ) : ℚ)) (n - i) =
            ∏ k ∈ Finset.Icc ((n + i : ℕ) : ℤ) ((2 * n - 1 : ℕ) : ℤ), (h + (k : ℚ)) := by
          have h1 := ascFact_eq_Icc_prod h ((n + i : ℕ) : ℤ) (n - i)
          have hhi : ((n + i : ℕ) : ℤ) + ((n - i : ℕ) : ℤ) - 1 = ((2 * n - 1 : ℕ) : ℤ) := by
            omega
          rw [hhi] at h1
          simpa using h1
        rw [heq1, ← heq2]
    have hne : ((n - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← hfac_n, hasc_split1]
    calc
      ascFact h (n + i) * descFact (h + (n : ℚ) + 2) (3 - i) *
          (descFact (n : ℚ) i * ((n - i).factorial : ℚ)) *
          (descFact (h - 1 + 2 * (n : ℚ)) (n - i) / ((n - i).factorial : ℚ))
          = (ascFact h (n + i) * descFact (h - 1 + 2 * (n : ℚ)) (n - i)) *
            descFact (h + (n : ℚ) + 2) (3 - i) * descFact (n : ℚ) i *
            (((n - i).factorial : ℚ) / ((n - i).factorial : ℚ)) := by ring
      _ = ascFact h (2 * n) * descFact (h + (n : ℚ) + 2) (3 - i) * descFact (n : ℚ) i := by
            rw [hasc_split2, div_self hne, mul_one]
  · rw [ite_eq_right hin, mul_zero, descFact_eq_zero_of_lt_nat n i (by omega), mul_zero]

/-- **Unified mixed-binomial identity** powering BOTH eq. (12)→(14) (`h = 3s - 1`) and
eq. (15) (`h = 3t - 3/2`) for ALL `h : ℚ` and ALL `n : ℕ`. -/
lemma ascFact_mul_mixedBinom (h : ℚ) (n : ℕ) :
    ascFact h (n + 3) * (n.factorial : ℚ) * mixedBinom (h - 1 + 2 * (n : ℚ)) n =
      ascFact h (2 * n) * (h + 2) * (h + 3 * (n : ℚ)) * (2 * h + 3 * (n : ℚ) + 2) := by
  have h0 := ascFact_mul_descFact_choose_term h n 0 (by omega)
  have h1 := ascFact_mul_descFact_choose_term h n 1 (by omega)
  have h2 := ascFact_mul_descFact_choose_term h n 2 (by omega)
  have h3 := ascFact_mul_descFact_choose_term h n 3 (by omega)
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, descFact_zero, mul_one] at h0
  simp only [show 3 - 1 = 2 by rfl] at h1
  simp only [show 3 - 2 = 1 by rfl] at h2
  simp only [Nat.sub_self, descFact_zero, mul_one] at h3
  have hcub := cubic_falling_identity (h + (n : ℚ) + 2) (n : ℚ)
  have hcub_lhs : ((h + (n : ℚ) + 2) - (n : ℚ)) * ((h + (n : ℚ) + 2) + 2 * (n : ℚ) - 2) *
      (2 * (h + (n : ℚ) + 2) + (n : ℚ) - 2) =
      (h + 2) * (h + 3 * (n : ℚ)) * (2 * h + 3 * (n : ℚ) + 2) := by ring
  rw [hcub_lhs] at hcub
  unfold mixedBinom
  have hexpand :
      ascFact h (n + 3) * (n.factorial : ℚ) *
        (2 * Ring.choose (h - 1 + 2 * (n : ℚ)) n +
          (if 1 ≤ n then 3 * Ring.choose (h - 1 + 2 * (n : ℚ)) (n - 1) else 0) +
          (if 2 ≤ n then -3 * Ring.choose (h - 1 + 2 * (n : ℚ)) (n - 2) else 0) +
          (if 3 ≤ n then -2 * Ring.choose (h - 1 + 2 * (n : ℚ)) (n - 3) else 0)) =
      2 * (ascFact h (n + 3) * (n.factorial : ℚ) * Ring.choose (h - 1 + 2 * (n : ℚ)) n) +
        3 * (ascFact h (n + 3) * (n.factorial : ℚ) *
          (if 1 ≤ n then Ring.choose (h - 1 + 2 * (n : ℚ)) (n - 1) else 0)) -
        3 * (ascFact h (n + 3) * (n.factorial : ℚ) *
          (if 2 ≤ n then Ring.choose (h - 1 + 2 * (n : ℚ)) (n - 2) else 0)) -
        2 * (ascFact h (n + 3) * (n.factorial : ℚ) *
          (if 3 ≤ n then Ring.choose (h - 1 + 2 * (n : ℚ)) (n - 3) else 0)) := by
    split_ifs <;> ring
  rw [hexpand, h0, h1, h2, h3]
  calc
    2 * (ascFact h (2 * n) * descFact (h + (n : ℚ) + 2) 3) +
        3 * (ascFact h (2 * n) * descFact (h + (n : ℚ) + 2) 2 * descFact (n : ℚ) 1) -
        3 * (ascFact h (2 * n) * descFact (h + (n : ℚ) + 2) 1 * descFact (n : ℚ) 2) -
        2 * (ascFact h (2 * n) * descFact (n : ℚ) 3)
        = ascFact h (2 * n) *
          (2 * descFact (h + (n : ℚ) + 2) 3 +
            3 * descFact (h + (n : ℚ) + 2) 2 * descFact (n : ℚ) 1 -
            3 * descFact (h + (n : ℚ) + 2) 1 * descFact (n : ℚ) 2 -
            2 * descFact (n : ℚ) 3) := by ring
    _ = ascFact h (2 * n) * ((h + 2) * (h + 3 * (n : ℚ)) * (2 * h + 3 * (n : ℚ) + 2)) := by
          rw [← hcub]
    _ = _ := by ring

/-- Computable integer value of `4 ^ k * Ring.choose (1 / 2) k`. -/
def fourPowChooseHalf0 : ℕ → ℤ
  | 0 => 1
  | k + 1 => (-1 : ℤ) ^ k * 2 * (catalan k : ℤ)

lemma fourPowChooseHalf0_cast (k : ℕ) :
    (fourPowChooseHalf0 k : ℚ) = (4 : ℚ) ^ k * Ring.choose (1 / 2 : ℚ) k := by
  cases k with
  | zero => simp [fourPowChooseHalf0]
  | succ k =>
    rw [four_pow_choose_half (k + 1) (by omega)]
    simp [fourPowChooseHalf0]

/-- Computable `O(j)` integer formula for `4 ^ j * Ring.choose (m + 1 / 2) j` via Vandermonde. -/
def fourPowChooseHalf (m j : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (j + 1),
    (Nat.choose m r : ℤ) * (4 : ℤ) ^ r * fourPowChooseHalf0 (j - r)

lemma fourPowChooseHalf_cast (m j : ℕ) :
    (fourPowChooseHalf m j : ℚ) = (4 : ℚ) ^ j * Ring.choose ((m : ℚ) + 1 / 2) j := by
  have hmul : PowerSeries.binomialSeries ℚ ((m : ℚ) + 1 / 2) =
      PowerSeries.binomialSeries ℚ (m : ℚ) * PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) :=
    PowerSeries.binomialSeries_add (m : ℚ) (1 / 2 : ℚ)
  have hcoeff := congrArg (PowerSeries.coeff j) hmul
  rw [PowerSeries.binomialSeries_coeff, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a (PowerSeries.binomialSeries ℚ (m : ℚ)) *
      PowerSeries.coeff b (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)))] at hcoeff
  simp only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, Ring_choose_nat] at hcoeff
  rw [hcoeff, Finset.mul_sum]
  unfold fourPowChooseHalf
  push_cast
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [Finset.mem_range] at hr
  rw [fourPowChooseHalf0_cast]
  have hpow : (4 : ℚ) ^ j = (4 : ℚ) ^ r * (4 : ℚ) ^ (j - r) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [hpow]; ring

/-- Computable integer value of `4 ^ n * mixedBinom (m + 1 / 2) n`. -/
def fourPowMixedBinomHalf (m n : ℕ) : ℤ :=
  2 * fourPowChooseHalf m n +
    (if 1 ≤ n then 12 * fourPowChooseHalf m (n - 1) else 0) +
    (if 2 ≤ n then -48 * fourPowChooseHalf m (n - 2) else 0) +
    (if 3 ≤ n then -128 * fourPowChooseHalf m (n - 3) else 0)

lemma fourPowMixedBinomHalf_cast (m n : ℕ) :
    (fourPowMixedBinomHalf m n : ℚ) = (4 : ℚ) ^ n * mixedBinom ((m : ℚ) + 1 / 2) n := by
  unfold fourPowMixedBinomHalf mixedBinom
  have h0 : (fourPowChooseHalf m n : ℚ) = (4 : ℚ) ^ n * Ring.choose ((m : ℚ) + 1 / 2) n :=
    fourPowChooseHalf_cast m n
  have h1 : (if 1 ≤ n then (12 : ℚ) * (fourPowChooseHalf m (n - 1) : ℚ) else 0) =
      (4 : ℚ) ^ n * (if 1 ≤ n then 3 * Ring.choose ((m : ℚ) + 1 / 2) (n - 1) else 0) := by
    split_ifs with hn
    · rw [fourPowChooseHalf_cast]
      have hp : (4 : ℚ) ^ n = 4 * (4 : ℚ) ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        ring
      rw [hp]; ring
    · ring
  have h2 : (if 2 ≤ n then (-48 : ℚ) * (fourPowChooseHalf m (n - 2) : ℚ) else 0) =
      (4 : ℚ) ^ n * (if 2 ≤ n then -3 * Ring.choose ((m : ℚ) + 1 / 2) (n - 2) else 0) := by
    split_ifs with hn
    · rw [fourPowChooseHalf_cast]
      have hp : (4 : ℚ) ^ n = 16 * (4 : ℚ) ^ (n - 2) := by
        conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
        norm_num; ring
      rw [hp]; ring
    · ring
  have h3 : (if 3 ≤ n then (-128 : ℚ) * (fourPowChooseHalf m (n - 3) : ℚ) else 0) =
      (4 : ℚ) ^ n * (if 3 ≤ n then -2 * Ring.choose ((m : ℚ) + 1 / 2) (n - 3) else 0) := by
    split_ifs with hn
    · rw [fourPowChooseHalf_cast]
      have hp : (4 : ℚ) ^ n = 64 * (4 : ℚ) ^ (n - 3) := by
        conv_lhs => rw [show n = (n - 3) + 3 by omega, pow_add]
        norm_num; ring
      rw [hp]; ring
    · ring
  have hcast :
      ((2 * fourPowChooseHalf m n +
          (if 1 ≤ n then 12 * fourPowChooseHalf m (n - 1) else 0) +
          (if 2 ≤ n then -48 * fourPowChooseHalf m (n - 2) else 0) +
          (if 3 ≤ n then -128 * fourPowChooseHalf m (n - 3) else 0) : ℤ) : ℚ) =
      2 * (fourPowChooseHalf m n : ℚ) +
        (if 1 ≤ n then (12 : ℚ) * (fourPowChooseHalf m (n - 1) : ℚ) else 0) +
        (if 2 ≤ n then (-48 : ℚ) * (fourPowChooseHalf m (n - 2) : ℚ) else 0) +
        (if 3 ≤ n then (-128 : ℚ) * (fourPowChooseHalf m (n - 3) : ℚ) else 0) := by
    push_cast; rfl
  rw [hcast, h0, h1, h2, h3]; ring

/-! ### Normalized integer residue tables `d_res` (eq. 14) and `e_res` (eq. 15) -/

/-- Normalized integer residue `d_s(b)` at the negative-integer pole `a = -s` (eq. 14). -/
def d_res (b s : ℕ) : ℤ :=
  let n := b - s
  if n = 0 then (if Even s then 1 else 0)
  else if n = 1 then -3 * (2 * (s : ℤ) + 1) - (-1 : ℤ) ^ s
  else (-1 : ℤ) ^ n * (4 : ℤ) ^ (n - 1) * mixedBinomInt (3 * s + 2 * n - 2) n

/-- Normalized integer residue `e_t(b)` at the positive half-integer pole `a = t + 1/2` (eq. 15). -/
def e_res (b t : ℕ) : ℤ :=
  let n := b - 2 * t
  (-1 : ℤ) ^ (t + 1 + n) * (2 : ℤ) ^ (2 * t - 2) * fourPowMixedBinomHalf (3 * t + 2 * n - 3) n

lemma e_res_base (t : ℕ) (ht : 1 ≤ t) :
    e_res (2 * t) t = (-1 : ℤ) ^ (t + 1) * (2 : ℤ) ^ (2 * t - 1) := by
  unfold e_res
  simp only [Nat.sub_self, add_zero, fourPowMixedBinomHalf, Nat.not_le.mpr (by omega : 0 < 1),
    Nat.not_le.mpr (by omega : 0 < 2), Nat.not_le.mpr (by omega : 0 < 3), ↓reduceIte,
    fourPowChooseHalf, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.choose_zero_right, pow_zero, fourPowChooseHalf0, Nat.cast_one, mul_one]
  have hp : (2 : ℤ) ^ (2 * t - 1) = (2 : ℤ) ^ (2 * t - 2) * 2 := by
    conv_lhs => rw [show 2 * t - 1 = (2 * t - 2) + 1 by omega, pow_succ]
  rw [hp]; ring

lemma e_res_cast (b t : ℕ) (ht : 1 ≤ t) :
    (e_res b t : ℚ) =
      (-1 : ℚ) ^ (t + 1 + (b - 2 * t)) * (2 : ℚ) ^ (2 * t - 2) * (4 : ℚ) ^ (b - 2 * t) *
        mixedBinom (3 * (t : ℚ) + 2 * ((b - 2 * t : ℕ) : ℚ) - 5 / 2) (b - 2 * t) := by
  unfold e_res
  push_cast
  rw [fourPowMixedBinomHalf_cast]
  have harg : ((3 * t + 2 * (b - 2 * t) - 3 : ℕ) : ℚ) + 1 / 2 =
      3 * (t : ℚ) + 2 * ((b - 2 * t : ℕ) : ℚ) - 5 / 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  rw [harg]; ring

/-! ### Cleared basis polynomials `F_tilde` and `G_tilde` and triangular ratios `u_seq` -/

/-- Universal triangular residue-ratio sequence `[x^j] √(1 - 4x)`: `u_0 = 1`, `u_{m+1} = -2 C_m`. -/
def u_seq : ℕ → ℤ
  | 0 => 1
  | m + 1 => -2 * (catalan m : ℤ)

lemma u_seq_eq_prod_div (j : ℕ) :
    (u_seq j : ℚ) * (j.factorial : ℚ) =
      (2 : ℚ) ^ j * ∏ r ∈ Finset.Icc 1 j, (2 * (r : ℚ) - 3) := by
  cases j with
  | zero => simp [u_seq]
  | succ m =>
    have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 (m + 1) := by simp
    rw [hsplit, Finset.prod_insert hnot]
    have hshift : ∏ r ∈ Finset.Icc 2 (m + 1), (2 * (r : ℚ) - 3) = oddDoubleFact m := by
      unfold oddDoubleFact
      refine Finset.prod_bij (fun r _ => r - 2) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
      · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_Icc] at hr1 hr2; omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨k + 2, ?_, ?_⟩
        · simp only [Finset.mem_Icc]; omega
        · omega
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hshift]
    have hcat := catalan_eq_factorial m
    have hodd := oddDoubleFact_mul_two_pow_factorial m
    have hne1 : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [u_seq, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast, Nat.cast_one]
    rw [hcat, pow_succ]
    calc
      -2 * (((2 * m).factorial : ℚ) / (((m + 1).factorial : ℚ) * (m.factorial : ℚ))) *
          ((m + 1).factorial : ℚ)
          = -2 * (((2 * m).factorial : ℚ) / (m.factorial : ℚ)) := by
            field_simp [hne1, hne2]
      _ = -2 * ((oddDoubleFact m * ((2 : ℚ) ^ m * (m.factorial : ℚ))) / (m.factorial : ℚ)) := by
            rw [← hodd]
      _ = (2 : ℚ) ^ m * 2 * ((2 * 1 - 3) * oddDoubleFact m) := by
            field_simp [hne2]; ring

noncomputable section ClearedBasis

/-- Cleared forward-shift polynomial `F_tilde b k = D_poly b * F_basis k` for `1 ≤ k ≤ b`. -/
def F_tilde (b k : ℕ) : Polynomial ℚ :=
  C ((2 : ℚ) ^ k) *
    (∏ i ∈ Finset.Icc 1 k, (C 2 * X + C (2 * (i : ℚ) - 3))) *
    X *
    (∏ v ∈ Finset.Icc (k + 1) b, (X + C (v : ℚ))) *
    (∏ m ∈ Finset.Icc 2 (b + 1), (C 2 * X - C (m : ℚ)))

/-- Cleared backward-shift polynomial `G_tilde b k = D_poly b * G_basis k` for `1 ≤ k ≤ b / 2`. -/
def G_tilde (b k : ℕ) : Polynomial ℚ :=
  C ((8 : ℚ) ^ k) *
    (∏ i ∈ Finset.Icc 1 k, (X + C (1 - (i : ℚ)))) *
    (∏ s ∈ Finset.range (b + 1), (X + C (s : ℚ))) *
    (∏ r ∈ Finset.Icc 1 ((b + 1) / 2), (C 2 * X - C (2 * (r : ℚ)))) *
    (∏ u ∈ Finset.Icc (k + 1) (b / 2), (C 2 * X - C (2 * (u : ℚ) + 1)))

lemma F_tilde_eval_eq (b k : ℕ) (hk : k ≤ b) (a : ℚ)
    (hden : ∏ i ∈ Finset.Icc 1 k, (a + (i : ℚ)) ≠ 0) :
    (F_tilde b k).eval a = (D_poly b).eval a * F_basis k a := by
  have hsplit : Finset.range (b + 1) = insert 0 (Finset.Icc 1 k ∪ Finset.Icc (k + 1) b) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    omega
  have hnot0 : (0 : ℕ) ∉ Finset.Icc 1 k ∪ Finset.Icc (k + 1) b := by simp
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) b) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  simp only [F_tilde, D_poly, F_basis, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [hsplit, Finset.prod_insert hnot0, Finset.prod_union hdisj, Nat.cast_zero, add_zero]
  have hcast : ∏ x ∈ Finset.Icc 1 k, (2 * a + (2 * (x : ℚ) - 3)) =
      ∏ x ∈ Finset.Icc 1 k, (2 * a + 2 * (x : ℚ) - 3) :=
    Finset.prod_congr rfl fun x _ => by ring
  rw [hcast]
  calc
    (2 : ℚ) ^ k * (∏ x ∈ Finset.Icc 1 k, (2 * a + 2 * (x : ℚ) - 3)) * a *
        (∏ x ∈ Finset.Icc (k + 1) b, (a + (x : ℚ))) *
        ∏ x ∈ Finset.Icc 2 (b + 1), (2 * a - (x : ℚ))
        = (a * (∏ x ∈ Finset.Icc (k + 1) b, (a + (x : ℚ))) *
            (∏ x ∈ Finset.Icc 2 (b + 1), (2 * a - (x : ℚ)))) *
          ((2 : ℚ) ^ k * ∏ x ∈ Finset.Icc 1 k, (2 * a + 2 * (x : ℚ) - 3)) *
          ((∏ x ∈ Finset.Icc 1 k, (a + (x : ℚ))) / (∏ x ∈ Finset.Icc 1 k, (a + (x : ℚ)))) := by
          rw [div_self hden, mul_one]; ring
    _ = _ := by ring

lemma G_tilde_eval_eq (b k : ℕ) (hk : k ≤ b / 2) (a : ℚ)
    (hden : ∏ i ∈ Finset.Icc 1 k, (2 * a - 2 * (i : ℚ) - 1) ≠ 0) :
    (G_tilde b k).eval a = (D_poly b).eval a * G_basis k a := by
  have hsplit_odds : Finset.Icc 1 (b / 2) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (b / 2) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (b / 2)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  simp only [G_tilde, D_poly, G_basis, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [prod_Icc_two_split b (fun m => 2 * a - (m : ℚ)), hsplit_odds, Finset.prod_union hdisj]
  have hcast1 : ∏ r ∈ Finset.Icc 1 ((b + 1) / 2), (2 * a - ((2 * r : ℕ) : ℚ)) =
      ∏ r ∈ Finset.Icc 1 ((b + 1) / 2), (2 * a - 2 * (r : ℚ)) :=
    Finset.prod_congr rfl fun r _ => by push_cast; ring
  have hcast2 : ∏ i ∈ Finset.Icc 1 k, (2 * a - ((2 * i + 1 : ℕ) : ℚ)) =
      ∏ i ∈ Finset.Icc 1 k, (2 * a - 2 * (i : ℚ) - 1) :=
    Finset.prod_congr rfl fun i _ => by push_cast; ring
  have hcast3 : ∏ u ∈ Finset.Icc (k + 1) (b / 2), (2 * a - ((2 * u + 1 : ℕ) : ℚ)) =
      ∏ u ∈ Finset.Icc (k + 1) (b / 2), (2 * a - (2 * (u : ℚ) + 1)) :=
    Finset.prod_congr rfl fun u _ => by push_cast; ring
  have hcast4 : ∏ i ∈ Finset.Icc 1 k, (a + (1 - (i : ℚ))) =
      ∏ i ∈ Finset.Icc 1 k, (a + 1 - (i : ℚ)) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [hcast1, hcast2, hcast3, hcast4]
  calc
    (8 : ℚ) ^ k * (∏ i ∈ Finset.Icc 1 k, (a + 1 - (i : ℚ))) *
        (∏ s ∈ Finset.range (b + 1), (a + (s : ℚ))) *
        (∏ r ∈ Finset.Icc 1 ((b + 1) / 2), (2 * a - 2 * (r : ℚ))) *
        (∏ u ∈ Finset.Icc (k + 1) (b / 2), (2 * a - (2 * (u : ℚ) + 1)))
        = ((8 : ℚ) ^ k * (∏ i ∈ Finset.Icc 1 k, (a + 1 - (i : ℚ))) *
            (∏ s ∈ Finset.range (b + 1), (a + (s : ℚ))) *
            (∏ r ∈ Finset.Icc 1 ((b + 1) / 2), (2 * a - 2 * (r : ℚ))) *
            (∏ u ∈ Finset.Icc (k + 1) (b / 2), (2 * a - (2 * (u : ℚ) + 1)))) *
          ((∏ i ∈ Finset.Icc 1 k, (2 * a - 2 * (i : ℚ) - 1)) /
            (∏ i ∈ Finset.Icc 1 k, (2 * a - 2 * (i : ℚ) - 1))) := by
          rw [div_self hden, mul_one]
    _ = _ := by ring

lemma F_tilde_eval_zero (b k : ℕ) : (F_tilde b k).eval 0 = 0 := by
  simp [F_tilde]

lemma F_tilde_eval_pos_int (b k r : ℕ) (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ b + 1) :
    (F_tilde b k).eval (r : ℚ) = 0 := by
  simp only [F_tilde, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X]
  have h0 : ∏ m ∈ Finset.Icc 2 (b + 1), (2 * (r : ℚ) - (m : ℚ)) = 0 :=
    Finset.prod_eq_zero (i := 2 * r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by push_cast; ring)
  rw [h0, mul_zero]

lemma F_tilde_eval_half_int (b k t : ℕ) (ht1 : 1 ≤ t) (ht2 : 2 * t ≤ b) :
    (F_tilde b k).eval ((t : ℚ) + 1 / 2) = 0 := by
  simp only [F_tilde, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X]
  have h0 : ∏ m ∈ Finset.Icc 2 (b + 1), (2 * ((t : ℚ) + 1 / 2) - (m : ℚ)) = 0 :=
    Finset.prod_eq_zero (i := 2 * t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by push_cast; ring)
  rw [h0, mul_zero]

lemma F_tilde_eval_neg_int_of_lt (b k s : ℕ) (hks : k < s) (hsb : s ≤ b) :
    (F_tilde b k).eval (-(s : ℚ)) = 0 := by
  simp only [F_tilde, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X]
  have h0 : ∏ v ∈ Finset.Icc (k + 1) b, (-(s : ℚ) + (v : ℚ)) = 0 :=
    Finset.prod_eq_zero (i := s) (Finset.mem_Icc.mpr ⟨by omega, hsb⟩) (by ring)
  rw [h0, mul_zero, zero_mul]

lemma G_tilde_eval_zero (b k : ℕ) : (G_tilde b k).eval 0 = 0 := by
  simp only [G_tilde, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X]
  have h0 : ∏ s ∈ Finset.range (b + 1), ((0 : ℚ) + (s : ℚ)) = 0 :=
    Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (by omega)) (by simp)
  rw [h0, mul_zero, zero_mul, zero_mul]

lemma G_tilde_eval_neg_int (b k s : ℕ) (hsb : s ≤ b) :
    (G_tilde b k).eval (-(s : ℚ)) = 0 := by
  simp only [G_tilde, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X]
  have h0 : ∏ v ∈ Finset.range (b + 1), (-(s : ℚ) + (v : ℚ)) = 0 :=
    Finset.prod_eq_zero (i := s) (Finset.mem_range.mpr (by omega)) (by ring)
  rw [h0, mul_zero, zero_mul, zero_mul]

lemma G_tilde_eval_pos_int (b k r : ℕ) (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ b + 1) :
    (G_tilde b k).eval (r : ℚ) = 0 := by
  simp only [G_tilde, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X]
  have h0 : ∏ v ∈ Finset.Icc 1 ((b + 1) / 2), (2 * (r : ℚ) - 2 * (v : ℚ)) = 0 :=
    Finset.prod_eq_zero (i := r) (Finset.mem_Icc.mpr ⟨hr1, by omega⟩) (by ring)
  rw [h0, mul_zero, zero_mul]

lemma G_tilde_eval_half_int_of_lt (b k t : ℕ) (hkt : k < t) (htb : 2 * t ≤ b) :
    (G_tilde b k).eval ((t : ℚ) + 1 / 2) = 0 := by
  simp only [G_tilde, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X]
  have h0 : ∏ u ∈ Finset.Icc (k + 1) (b / 2), (2 * ((t : ℚ) + 1 / 2) - (2 * (u : ℚ) + 1)) = 0 :=
    Finset.prod_eq_zero (i := t) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by ring)
  rw [h0, mul_zero]

/-- Universal triangular ratio for `F_tilde` at `a = -s`. -/
lemma F_tilde_ratio_neg_int (b s j : ℕ) (hsj : s + j ≤ b) :
    (F_tilde b (s + j)).eval (-(s : ℚ)) = (u_seq j : ℚ) * (F_tilde b s).eval (-(s : ℚ)) := by
  have hne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  apply mul_right_cancel₀ hne
  rw [mul_assoc, mul_comm ((F_tilde b s).eval (-(s : ℚ))), ← mul_assoc, u_seq_eq_prod_div]
  simp only [F_tilde, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  have hIcc1 : Finset.Icc 1 (s + j) = Finset.Icc 1 s ∪ Finset.Icc (s + 1) (s + j) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Icc 1 s) (Finset.Icc (s + 1) (s + j)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hIcc2 : Finset.Icc (s + 1) b = Finset.Icc (s + 1) (s + j) ∪ Finset.Icc (s + j + 1) b := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd2 : Disjoint (Finset.Icc (s + 1) (s + j)) (Finset.Icc (s + j + 1) b) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hextra1 : ∏ i ∈ Finset.Icc (s + 1) (s + j), (2 * -(s : ℚ) + (2 * (i : ℚ) - 3)) =
      ∏ r ∈ Finset.Icc 1 j, (2 * (r : ℚ) - 3) := by
    refine Finset.prod_bij (fun i _ => i - s) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Icc] at hi1 hi2; omega
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      exact ⟨s + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [Nat.cast_sub (by omega)]; ring
  have hextra2 : ∏ v ∈ Finset.Icc (s + 1) (s + j), (-(s : ℚ) + (v : ℚ)) = (j.factorial : ℚ) := by
    have hbij : ∏ v ∈ Finset.Icc (s + 1) (s + j), (-(s : ℚ) + (v : ℚ)) =
        ∏ r ∈ Finset.range j, ((r : ℚ) + 1) := by
      refine Finset.prod_bij (fun v _ => v - s - 1) ?_ ?_ ?_ ?_
      · intro v hv; simp only [Finset.mem_Icc] at hv; simp only [Finset.mem_range]; omega
      · intro v1 hv1 v2 hv2 h; simp only [Finset.mem_Icc] at hv1 hv2; omega
      · intro r hr
        simp only [Finset.mem_range] at hr
        exact ⟨s + r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro v hv
        simp only [Finset.mem_Icc] at hv
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hbij]
    have hfac := ascFact_nat_succ 0 j
    simpa [ascFact, add_comm] using hfac
  rw [hIcc1, Finset.prod_union hd1, hextra1, hIcc2, Finset.prod_union hd2, hextra2, pow_add]
  ring

/-- Universal triangular ratio for `G_tilde` at `a = t + 1 / 2`. -/
lemma G_tilde_ratio_half_int (b t j : ℕ) (htj : t + j ≤ b / 2) :
    (G_tilde b (t + j)).eval ((t : ℚ) + 1 / 2) =
      (u_seq j : ℚ) * (G_tilde b t).eval ((t : ℚ) + 1 / 2) := by
  have hne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  apply mul_right_cancel₀ hne
  rw [mul_assoc, mul_comm ((G_tilde b t).eval ((t : ℚ) + 1 / 2)), ← mul_assoc, u_seq_eq_prod_div]
  simp only [G_tilde, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  have hIcc1 : Finset.Icc 1 (t + j) = Finset.Icc 1 t ∪ Finset.Icc (t + 1) (t + j) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Icc 1 t) (Finset.Icc (t + 1) (t + j)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hIcc2 : Finset.Icc (t + 1) (b / 2) =
      Finset.Icc (t + 1) (t + j) ∪ Finset.Icc (t + j + 1) (b / 2) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd2 : Disjoint (Finset.Icc (t + 1) (t + j)) (Finset.Icc (t + j + 1) (b / 2)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hextra1 : (2 : ℚ) ^ j * ∏ i ∈ Finset.Icc (t + 1) (t + j), ((t : ℚ) + 1 / 2 + (1 - (i : ℚ))) =
      (-1 : ℚ) ^ j * ∏ r ∈ Finset.Icc 1 j, (2 * (r : ℚ) - 3) := by
    have hbij : ∏ i ∈ Finset.Icc (t + 1) (t + j), ((t : ℚ) + 1 / 2 + (1 - (i : ℚ))) =
        ∏ r ∈ Finset.Icc 1 j, ((3 - 2 * (r : ℚ)) / 2) := by
      refine Finset.prod_bij (fun i _ => i - t) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Icc] at hi1 hi2; omega
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        exact ⟨t + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        rw [Nat.cast_sub (by omega)]; ring
    rw [hbij]
    calc
      (2 : ℚ) ^ j * ∏ r ∈ Finset.Icc 1 j, ((3 - 2 * (r : ℚ)) / 2)
          = (∏ _r ∈ Finset.Icc 1 j, (2 : ℚ)) * ∏ r ∈ Finset.Icc 1 j, ((3 - 2 * (r : ℚ)) / 2) := by
            rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
      _ = ∏ r ∈ Finset.Icc 1 j, ((-1 : ℚ) * (2 * (r : ℚ) - 3)) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun r _ => by ring
      _ = (-1 : ℚ) ^ j * ∏ r ∈ Finset.Icc 1 j, (2 * (r : ℚ) - 3) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hextra2 : ∏ u ∈ Finset.Icc (t + 1) (t + j), (2 * ((t : ℚ) + 1 / 2) - (2 * (u : ℚ) + 1)) =
      (-1 : ℚ) ^ j * (2 : ℚ) ^ j * (j.factorial : ℚ) := by
    have hbij : ∏ u ∈ Finset.Icc (t + 1) (t + j), (2 * ((t : ℚ) + 1 / 2) - (2 * (u : ℚ) + 1)) =
        ∏ r ∈ Finset.range j, ((-2 : ℚ) * ((r : ℚ) + 1)) := by
      refine Finset.prod_bij (fun u _ => u - t - 1) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_Icc] at hu; simp only [Finset.mem_range]; omega
      · intro u1 hu1 u2 hu2 h; simp only [Finset.mem_Icc] at hu1 hu2; omega
      · intro r hr
        simp only [Finset.mem_range] at hr
        exact ⟨t + r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u hu
        simp only [Finset.mem_Icc] at hu
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hfac : ∏ r ∈ Finset.range j, ((r : ℚ) + 1) = (j.factorial : ℚ) := by
      simpa [ascFact, add_comm] using ascFact_nat_succ 0 j
    rw [hfac, show (-2 : ℚ) ^ j = (-1 : ℚ) ^ j * (2 : ℚ) ^ j by rw [← mul_pow]; norm_num]
  have h8 : (8 : ℚ) ^ (t + j) = (8 : ℚ) ^ t * (4 : ℚ) ^ j * (2 : ℚ) ^ j := by
    rw [pow_add, show (8 : ℚ) ^ j = (4 : ℚ) ^ j * (2 : ℚ) ^ j by rw [← mul_pow]; norm_num]; ring
  have hsign : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by rw [← mul_pow]; norm_num
  have h42 : (2 : ℚ) ^ j * (2 : ℚ) ^ j = (4 : ℚ) ^ j := by rw [← mul_pow]; norm_num
  rw [hIcc1, Finset.prod_union hd1, hIcc2, Finset.prod_union hd2, hextra2, h8]
  set A := ∏ i ∈ Finset.Icc 1 t, ((t : ℚ) + 1 / 2 + (1 - (i : ℚ)))
  set B := ∏ s ∈ Finset.range (b + 1), ((t : ℚ) + 1 / 2 + (s : ℚ))
  set C1 := ∏ r ∈ Finset.Icc 1 ((b + 1) / 2), (2 * ((t : ℚ) + 1 / 2) - 2 * (r : ℚ))
  set C2 := ∏ u ∈ Finset.Icc (t + j + 1) (b / 2), (2 * ((t : ℚ) + 1 / 2) - (2 * (u : ℚ) + 1))
  set P1 := ∏ i ∈ Finset.Icc (t + 1) (t + j), ((t : ℚ) + 1 / 2 + (1 - (i : ℚ)))
  calc
    (8 : ℚ) ^ t * (4 : ℚ) ^ j * (2 : ℚ) ^ j * (A * P1) * B * C1 * C2 * (j.factorial : ℚ)
        = (8 : ℚ) ^ t * (4 : ℚ) ^ j * ((2 : ℚ) ^ j * P1) * A * B * C1 * C2 * (j.factorial : ℚ) := by
          ring
    _ = (8 : ℚ) ^ t * (4 : ℚ) ^ j * ((-1 : ℚ) ^ j * ∏ r ∈ Finset.Icc 1 j, (2 * (r : ℚ) - 3)) *
          A * B * C1 * C2 * (j.factorial : ℚ) := by rw [hextra1]
    _ = ((2 : ℚ) ^ j * (2 : ℚ) ^ j) * ((-1 : ℚ) ^ j * (j.factorial : ℚ)) *
          ((8 : ℚ) ^ t * A * B * C1 * C2 * ∏ r ∈ Finset.Icc 1 j, (2 * (r : ℚ) - 3)) := by
          rw [← h42]; ring
    _ = (2 : ℚ) ^ j * (∏ r ∈ Finset.Icc 1 j, (2 * (r : ℚ) - 3)) *
          ((8 : ℚ) ^ t * A * B * C1 * (((-1 : ℚ) ^ j * (2 : ℚ) ^ j * (j.factorial : ℚ)) * C2)) := by
          ring

/-- Step formula for `G_tilde b t` as `b → b + 1` (valid for all `b ≥ 2 * t` and all `a`). -/
lemma G_tilde_succ_eval (b t : ℕ) (hbt : 2 * t ≤ b) (a : ℚ) :
    (G_tilde (b + 1) t).eval a =
      (a + (b : ℚ) + 1) * (2 * a - (b : ℚ) - 2) * (G_tilde b t).eval a := by
  simp only [G_tilde, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  rw [Finset.prod_range_succ (fun s => a + (s : ℚ)) (b + 1)]
  rcases Nat.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hb : b = 2 * m := by omega
    subst hb
    have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h3 : (2 * m) / 2 = m := by omega
    rw [h1, h2, h3]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (m + 1) ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.prod_insert hnot]
    push_cast; ring
  · have hb : b = 2 * m + 1 := by omega
    subst hb
    have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h2 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
    have h3 : (2 * m + 1) / 2 = m := by omega
    have htm : t ≤ m := by omega
    rw [h1, h2, h3]
    have hIcc : Finset.Icc (t + 1) (m + 1) = insert (m + 1) (Finset.Icc (t + 1) m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (m + 1) ∉ Finset.Icc (t + 1) m := by simp
    rw [hIcc, Finset.prod_insert hnot]
    push_cast; ring

end ClearedBasis

/-! ### Pole evaluation 1: Zero and positive integers -/

/-- `(P_poly b).eval 0 = 0` for every `b ≥ 2`. -/
theorem P_poly_eval_zero (b : ℕ) (_hb : 2 ≤ b) : (P_poly b).eval 0 = 0 := by
  simp only [P_poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_finsetSum, Polynomial.eval_prod,
    Polynomial.eval_sub, X1_poly_eval, descFact_eval, mul_zero, zero_mul, zero_add]
  refine Finset.sum_eq_zero fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  by_cases hj1 : j = 1
  · subst hj1
    have hx : X1 0 1 = 0 := by simp [X1]
    simp [hx]
  · have h0 : ∏ s ∈ Finset.range (j - 1), (s : ℚ) = 0 :=
      Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (by omega)) (by simp)
    rw [h0, mul_zero, zero_mul]

private lemma P_poly_eval_expand (b : ℕ) (a : ℚ) :
    (P_poly b).eval a =
      3 * (2 : ℚ) ^ (2 * b - 1) * a * (a + 1) * descFact (a - 1) (2 * b - 2) +
      ∑ j ∈ Finset.Icc 1 (b - 1),
        (-1 : ℚ) ^ (j + 1) * (4 : ℚ) ^ (b - j - 1) *
          ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 2 *
          X1 a j *
          descFact (a - (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) *
          (∏ s ∈ Finset.range (j - 1), (a + (s : ℚ))) *
          (∏ m ∈ Finset.Icc 2 (j + 1), (2 * a - (m : ℚ))) := by
  simp only [P_poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_finsetSum, Polynomial.eval_prod,
    Polynomial.eval_sub, X1_poly_eval, descFact_eval]

/-- Vanishing at every positive integer root `1 ≤ r ≤ (b + 1) / 2` of `D_poly b` (`b ≥ 2`). -/
theorem P_poly_eval_pos_int (b r : ℕ) (hb : 2 ≤ b) (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ b + 1) :
    (P_poly b).eval (r : ℚ) = 0 := by
  rw [P_poly_eval_expand]
  have hlead0 : descFact ((r : ℚ) - 1) (2 * b - 2) = 0 := by
    have hcast : (r : ℚ) - 1 = ((r - 1 : ℕ) : ℚ) := by rw [Nat.cast_sub hr1]; norm_num
    rw [hcast]
    exact descFact_eq_zero_of_lt_nat (r - 1) (2 * b - 2) (by omega)
  rw [hlead0, mul_zero, zero_add]
  by_cases hr_eq1 : r = 1
  · subst hr_eq1
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    have h0 : ∏ m ∈ Finset.Icc 2 (j + 1), (2 * ((1 : ℕ) : ℚ) - (m : ℚ)) = 0 :=
      Finset.prod_eq_zero (i := 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by norm_num)
    rw [h0, mul_zero]
  · have hr2' : 2 ≤ r := by omega
    have hsub_le : 2 * r - 2 ≤ b - 1 := by omega
    have htrunc :
        ∑ j ∈ Finset.Icc 1 (b - 1),
            (-1 : ℚ) ^ (j + 1) * (4 : ℚ) ^ (b - j - 1) *
              ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 2 *
              X1 (r : ℚ) j *
              descFact ((r : ℚ) - (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) *
              (∏ s ∈ Finset.range (j - 1), ((r : ℚ) + (s : ℚ))) *
              (∏ m ∈ Finset.Icc 2 (j + 1), (2 * (r : ℚ) - (m : ℚ))) =
        ∑ j ∈ Finset.Icc 1 (2 * r - 2),
            (-1 : ℚ) ^ (j + 1) * (4 : ℚ) ^ (b - j - 1) *
              ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 2 *
              X1 (r : ℚ) j *
              descFact ((r : ℚ) - (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) *
              (∏ s ∈ Finset.range (j - 1), ((r : ℚ) + (s : ℚ))) *
              (∏ m ∈ Finset.Icc 2 (j + 1), (2 * (r : ℚ) - (m : ℚ))) := by
      have hsplit : Finset.Icc 1 (b - 1) =
          Finset.Icc 1 (2 * r - 2) ∪ Finset.Icc (2 * r - 1) (b - 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (2 * r - 2)) (Finset.Icc (2 * r - 1) (b - 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have htail : ∑ j ∈ Finset.Icc (2 * r - 1) (b - 1),
          (-1 : ℚ) ^ (j + 1) * (4 : ℚ) ^ (b - j - 1) *
            ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 2 *
            X1 (r : ℚ) j *
            descFact ((r : ℚ) - (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) *
            (∏ s ∈ Finset.range (j - 1), ((r : ℚ) + (s : ℚ))) *
            (∏ m ∈ Finset.Icc 2 (j + 1), (2 * (r : ℚ) - (m : ℚ))) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_Icc] at hj
        have h0 : ∏ m ∈ Finset.Icc 2 (j + 1), (2 * (r : ℚ) - (m : ℚ)) = 0 :=
          Finset.prod_eq_zero (i := 2 * r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by push_cast; ring)
        rw [h0, mul_zero]
      rw [htail, add_zero]
    rw [htrunc]
    set pref : ℚ := -3 * (2 : ℚ) ^ (2 * b - 3) * ((2 * b - r - 2).factorial : ℚ) *
      ((2 * r - 2).factorial : ℚ) / ((r - 1).factorial : ℚ)
    have hterm : ∀ j ∈ Finset.Icc 1 (2 * r - 2),
        (-1 : ℚ) ^ (j + 1) * (4 : ℚ) ^ (b - j - 1) *
            ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 2 *
            X1 (r : ℚ) j *
            descFact ((r : ℚ) - (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) *
            (∏ s ∈ Finset.range (j - 1), ((r : ℚ) + (s : ℚ))) *
            (∏ m ∈ Finset.Icc 2 (j + 1), (2 * (r : ℚ) - (m : ℚ))) =
        pref *
          ((-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 (r : ℚ) j /
            ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1)) *
            Ring.choose ((r + j - 2 : ℕ) : ℚ) (2 * r - 2 - j)) := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      by_cases h2jr : 2 * j < r
      · have hd0 : descFact ((r : ℚ) - (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) = 0 := by
          have hc : (r : ℚ) - (2 * (j : ℚ) + 1) = ((r - 2 * j - 1 : ℕ) : ℚ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          rw [hc]
          exact descFact_eq_zero_of_lt_nat (r - 2 * j - 1) (2 * b - 2 * j - 2) (by omega)
        have hc0 : Ring.choose ((r + j - 2 : ℕ) : ℚ) (2 * r - 2 - j) = 0 := by
          rw [Ring_choose_nat, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
        rw [hd0, hc0]; ring
      · have hge : r ≤ 2 * j := by omega
        have hp1 : descFact ((r : ℚ) - (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) =
            ((2 * b - r - 2).factorial : ℚ) / ((2 * j - r).factorial : ℚ) := by
          rw [show 2 * b - 2 * j - 2 = 2 * (b - j - 1) by omega, descFact_neg_even]
          have harg : -((r : ℚ) - (2 * (j : ℚ) + 1)) = (((2 * j - r) + 1 : ℕ) : ℚ) := by
            push_cast [Nat.cast_sub hge]; ring
          rw [harg, ascFact_nat_succ, show (2 * j - r) + 2 * (b - j - 1) = 2 * b - r - 2 by omega]
        have hp2 : ∏ s ∈ Finset.range (j - 1), ((r : ℚ) + (s : ℚ)) =
            ((r + j - 2).factorial : ℚ) / ((r - 1).factorial : ℚ) := by
          have h1 := ascFact_nat_succ (r - 1) (j - 1)
          rw [show (r - 1) + (j - 1) = r + j - 2 by omega, show (r - 1) + 1 = r by omega] at h1
          exact h1
        have hp3 : ∏ m ∈ Finset.Icc 2 (j + 1), (2 * (r : ℚ) - (m : ℚ)) =
            ((2 * r - 2).factorial : ℚ) / ((2 * r - 2 - j).factorial : ℚ) := by
          have h1 : ∏ m ∈ Finset.Icc 2 (j + 1), (2 * (r : ℚ) - (m : ℚ)) =
              descFact ((2 * r - 2 : ℕ) : ℚ) j := by
            unfold descFact
            refine Finset.prod_bij (fun m _ => m - 2) ?_ ?_ ?_ ?_
            · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
            · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_Icc] at hm1 hm2; omega
            · intro i hi
              simp only [Finset.mem_range] at hi
              exact ⟨i + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro m hm
              simp only [Finset.mem_Icc] at hm
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          rw [h1]
          have h2 := descFact_nat_add (2 * r - 2 - j) j
          rw [Nat.sub_add_cancel (by omega)] at h2
          exact h2
        have hch : Ring.choose ((r + j - 2 : ℕ) : ℚ) (2 * r - 2 - j) =
            ((r + j - 2).factorial : ℚ) /
              (((2 * r - 2 - j).factorial : ℚ) * ((2 * j - r).factorial : ℚ)) := by
          rw [Ring_choose_nat]
          have hnat := Nat.choose_mul_factorial_mul_factorial (show 2 * r - 2 - j ≤ r + j - 2 by omega)
          rw [show (r + j - 2) - (2 * r - 2 - j) = 2 * j - r by omega] at hnat
          have hq : (Nat.choose (r + j - 2) (2 * r - 2 - j) : ℚ) *
              ((2 * r - 2 - j).factorial : ℚ) * ((2 * j - r).factorial : ℚ) =
              ((r + j - 2).factorial : ℚ) := by exact_mod_cast hnat
          have hne1 : ((2 * r - 2 - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne2 : ((2 * j - r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [eq_div_iff (mul_ne_zero hne1 hne2)]; linarith
        have hcat := catalan_linear_comb j hj.1
        have hpow : (4 : ℚ) ^ (b - j - 1) * (4 : ℚ) ^ j = 2 * (2 : ℚ) ^ (2 * b - 3) := by
          rw [← pow_add, show (b - j - 1) + j = b - 1 by omega,
            show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul,
            show 2 * (b - 1) = (2 * b - 3) + 1 by omega, pow_succ]
          ring
        have hne4 : (4 : ℚ) ^ j ≠ 0 := by positivity
        have hne2j : 2 * (j : ℚ) - 1 ≠ 0 := by
          have : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj.1
          linarith
        have hne_f1 : ((r - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne_f2 : ((2 * j - r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne_f3 : ((2 * r - 2 - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hcat' : ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) =
            3 * ((j : ℚ) * (catalan j : ℚ) / (2 * (j : ℚ) - 1)) := by linarith
        rw [hp1, hp2, hp3, hch, hcat']
        dsimp only [pref]
        rw [pow_succ (-1 : ℚ) j]
        have h4div : (4 : ℚ) ^ (b - j - 1) = 2 * (2 : ℚ) ^ (2 * b - 3) / (4 : ℚ) ^ j := by
          rw [eq_div_iff hne4]; exact hpow
        rw [h4div]
        field_simp [hne4, hne2j, hne_f1, hne_f2, hne_f3]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, lemma3_pos_int r hr2', mul_zero]

/-! ### Pole evaluation 2: Negative integers `-s` (eqs. 12–14) -/

private lemma F_tilde_eval_neg_int_exact (b s : ℕ) (hs1 : 1 ≤ s) (hsb : s ≤ b) :
    (F_tilde b s).eval (-(s : ℚ)) =
      (-1 : ℚ) ^ (s + b + 1) * (s : ℚ) * ((b - s).factorial : ℚ) *
        ((2 * s + b + 1).factorial : ℚ) / (s.factorial : ℚ) := by
  simp only [F_tilde, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  have hp1 : ∏ i ∈ Finset.Icc 1 s, (2 * -(s : ℚ) + (2 * (i : ℚ) - 3)) =
      (-1 : ℚ) ^ s * oddDoubleFact (s + 1) := by
    rw [← oddDoubleFact_prod_Icc]
    have hbij : ∏ i ∈ Finset.Icc 1 s, (2 * -(s : ℚ) + (2 * (i : ℚ) - 3)) =
        ∏ k ∈ Finset.Icc 1 s, ((-1 : ℚ) * (2 * (k : ℚ) + 1)) := by
      refine Finset.prod_bij (fun i _ => s + 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Icc] at hi1 hi2; omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        exact ⟨s + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hp2 : ∏ v ∈ Finset.Icc (s + 1) b, (-(s : ℚ) + (v : ℚ)) = ((b - s).factorial : ℚ) := by
    have hbij : ∏ v ∈ Finset.Icc (s + 1) b, (-(s : ℚ) + (v : ℚ)) =
        ∏ r ∈ Finset.range (b - s), ((r : ℚ) + 1) := by
      refine Finset.prod_bij (fun v _ => v - s - 1) ?_ ?_ ?_ ?_
      · intro v hv; simp only [Finset.mem_Icc] at hv; simp only [Finset.mem_range]; omega
      · intro v1 hv1 v2 hv2 h; simp only [Finset.mem_Icc] at hv1 hv2; omega
      · intro r hr
        simp only [Finset.mem_range] at hr
        exact ⟨s + r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro v hv
        simp only [Finset.mem_Icc] at hv
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hbij]
    simpa [ascFact, add_comm] using ascFact_nat_succ 0 (b - s)
  have hp3 : ∏ m ∈ Finset.Icc 2 (b + 1), (2 * -(s : ℚ) - (m : ℚ)) =
      (-1 : ℚ) ^ b * (((2 * s + b + 1).factorial : ℚ) / ((2 * s + 1).factorial : ℚ)) := by
    have hbij : ∏ m ∈ Finset.Icc 2 (b + 1), (2 * -(s : ℚ) - (m : ℚ)) =
        ∏ i ∈ Finset.range b, ((-1 : ℚ) * (((2 * s + 1) + 1 : ℕ) + (i : ℚ))) := by
      refine Finset.prod_bij (fun m _ => m - 2) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
      · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_Icc] at hm1 hm2; omega
      · intro i hi
        simp only [Finset.mem_range] at hi
        exact ⟨i + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    have h1 := ascFact_nat_succ (2 * s + 1) b
    rw [show 2 * s + 1 + b = 2 * s + b + 1 by omega] at h1
    exact h1
  have hodd : (2 : ℚ) ^ s * oddDoubleFact (s + 1) =
      ((2 * s + 1).factorial : ℚ) / (s.factorial : ℚ) := by
    have h1 := oddDoubleFact_mul_two_pow_factorial s
    rw [oddDoubleFact_succ, Nat.factorial_succ (2 * s)]
    have hne : (s.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    rw [eq_div_iff hne]
    calc
      (2 : ℚ) ^ s * ((2 * (s : ℚ) + 1) * oddDoubleFact s) * (s.factorial : ℚ)
          = (2 * (s : ℚ) + 1) * (oddDoubleFact s * ((2 : ℚ) ^ s * (s.factorial : ℚ))) := by ring
      _ = (2 * (s : ℚ) + 1) * ((2 * s).factorial : ℚ) := by rw [h1]
      _ = _ := by push_cast; ring
  have hne1 : ((2 * s + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (s.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hp1, hp2, hp3]
  have hpow : (-1 : ℚ) ^ (s + b + 1) = -((-1 : ℚ) ^ s * (-1 : ℚ) ^ b) := by
    rw [pow_add, pow_add]; norm_num
  rw [hpow]
  calc
    (2 : ℚ) ^ s * ((-1 : ℚ) ^ s * oddDoubleFact (s + 1)) * -(s : ℚ) *
        ((b - s).factorial : ℚ) *
        ((-1 : ℚ) ^ b * (((2 * s + b + 1).factorial : ℚ) / ((2 * s + 1).factorial : ℚ)))
        = -((-1 : ℚ) ^ s * (-1 : ℚ) ^ b) * ((2 : ℚ) ^ s * oddDoubleFact (s + 1)) *
          (s : ℚ) * ((b - s).factorial : ℚ) *
          (((2 * s + b + 1).factorial : ℚ) / ((2 * s + 1).factorial : ℚ)) := by ring
    _ = -((-1 : ℚ) ^ s * (-1 : ℚ) ^ b) * (((2 * s + 1).factorial : ℚ) / (s.factorial : ℚ)) *
          (s : ℚ) * ((b - s).factorial : ℚ) *
          (((2 * s + b + 1).factorial : ℚ) / ((2 * s + 1).factorial : ℚ)) := by rw [hodd]
    _ = _ := by field_simp [hne1, hne2]

private lemma P_poly_eval_neg_int_bracket (b s : ℕ) (hb : 2 ≤ b) (hs1 : 1 ≤ s) (hsb : s ≤ b) :
    (P_poly b).eval (-(s : ℚ)) =
      (3 * (2 : ℚ) ^ (2 * b - 3) * ((s + 2 * b - 2).factorial : ℚ) * (s.factorial : ℚ) /
        ((2 * s + 1).factorial : ℚ)) *
      ((2 / 3 : ℚ) * X1 (-(s : ℚ)) (-1) * Ring.choose ((2 * s : ℕ) : ℚ) (s + 2) +
        ∑ j ∈ Finset.Icc 1 (min (b - 1) (s + 1)),
          (-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 (-(s : ℚ)) j /
            ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1)) *
            Ring.choose ((2 * s + j + 1 : ℕ) : ℚ) (s + 1 - j)) := by
  rw [P_poly_eval_expand]
  set pref : ℚ := 3 * (2 : ℚ) ^ (2 * b - 3) * ((s + 2 * b - 2).factorial : ℚ) *
    (s.factorial : ℚ) / ((2 * s + 1).factorial : ℚ)
  have hlead :
      3 * (2 : ℚ) ^ (2 * b - 1) * -(s : ℚ) * (-(s : ℚ) + 1) * descFact (-(s : ℚ) - 1) (2 * b - 2) =
      pref * ((2 / 3 : ℚ) * X1 (-(s : ℚ)) (-1) * Ring.choose ((2 * s : ℕ) : ℚ) (s + 2)) := by
    have hdesc : descFact (-(s : ℚ) - 1) (2 * b - 2) =
        ((s + 2 * b - 2).factorial : ℚ) / (s.factorial : ℚ) := by
      rw [show 2 * b - 2 = 2 * (b - 1) by omega, descFact_neg_even]
      have harg : -(-(s : ℚ) - 1) = ((s + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [harg, ascFact_nat_succ, show s + 2 * (b - 1) = s + 2 * b - 2 by omega]
    rw [hdesc, X1_neg_one, Ring_choose_nat]
    by_cases hs_eq1 : s = 1
    · subst hs_eq1; norm_num
    · have hs2 : 2 ≤ s := by omega
      have hch := Nat.choose_mul_factorial_mul_factorial (show s + 2 ≤ 2 * s by omega)
      rw [show 2 * s - (s + 2) = s - 2 by omega] at hch
      have hch_q : (Nat.choose (2 * s) (s + 2) : ℚ) * ((s + 2).factorial : ℚ) *
          ((s - 2).factorial : ℚ) = ((2 * s).factorial : ℚ) := by exact_mod_cast hch
      have hfac_s2 : ((s + 2).factorial : ℚ) = ((s : ℚ) + 2) * ((s : ℚ) + 1) * (s.factorial : ℚ) := by
        rw [Nat.factorial_succ (s + 1), Nat.factorial_succ s]; push_cast; ring
      have hfac_sm2 : (s.factorial : ℚ) = (s : ℚ) * ((s : ℚ) - 1) * ((s - 2).factorial : ℚ) := by
        have h1 : s = (s - 2) + 2 := by omega
        conv_lhs => rw [h1, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; rw [Nat.cast_sub hs2]; push_cast; ring
      have hfac_2s1 : ((2 * s + 1).factorial : ℚ) = (2 * (s : ℚ) + 1) * ((2 * s).factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have h2pow : (2 : ℚ) ^ (2 * b - 1) = 4 * (2 : ℚ) ^ (2 * b - 3) := by
        conv_lhs => rw [show 2 * b - 1 = (2 * b - 3) + 2 by omega, pow_add]
        norm_num; ring
      have hne_sf : (s.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      have hne_sm2 : ((s - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne_s2 : ((s + 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne_2s1 : ((2 * s + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hch_div : (Nat.choose (2 * s) (s + 2) : ℚ) =
          ((2 * s).factorial : ℚ) / (((s + 2).factorial : ℚ) * ((s - 2).factorial : ℚ)) := by
        rw [eq_div_iff (mul_ne_zero hne_s2 hne_sm2)]; linarith
      rw [hch_div, h2pow]
      dsimp only [pref]
      rw [hfac_2s1, hfac_s2]
      have hs1_ne : (s : ℚ) + 1 ≠ 0 := by positivity
      have hs2_ne : (s : ℚ) + 2 ≠ 0 := by positivity
      have h2s1_ne : 2 * (s : ℚ) + 1 ≠ 0 := by positivity
      have h2sf_ne : ((2 * s).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hne_sf, hne_sm2, hs1_ne, hs2_ne, h2s1_ne, h2sf_ne]
      rw [hfac_sm2]; ring
  have htrunc :
      ∑ j ∈ Finset.Icc 1 (b - 1),
          (-1 : ℚ) ^ (j + 1) * (4 : ℚ) ^ (b - j - 1) *
            ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 2 *
            X1 (-(s : ℚ)) j *
            descFact (-(s : ℚ) - (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) *
            (∏ v ∈ Finset.range (j - 1), (-(s : ℚ) + (v : ℚ))) *
            (∏ m ∈ Finset.Icc 2 (j + 1), (2 * -(s : ℚ) - (m : ℚ))) =
      ∑ j ∈ Finset.Icc 1 (min (b - 1) (s + 1)),
          (-1 : ℚ) ^ (j + 1) * (4 : ℚ) ^ (b - j - 1) *
            ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 2 *
            X1 (-(s : ℚ)) j *
            descFact (-(s : ℚ) - (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) *
            (∏ v ∈ Finset.range (j - 1), (-(s : ℚ) + (v : ℚ))) *
            (∏ m ∈ Finset.Icc 2 (j + 1), (2 * -(s : ℚ) - (m : ℚ))) := by
    by_cases hle : b - 1 ≤ s + 1
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (by omega)]
      have hsplit : Finset.Icc 1 (b - 1) =
          Finset.Icc 1 (s + 1) ∪ Finset.Icc (s + 2) (b - 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (s + 1)) (Finset.Icc (s + 2) (b - 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have htail : ∑ j ∈ Finset.Icc (s + 2) (b - 1),
          (-1 : ℚ) ^ (j + 1) * (4 : ℚ) ^ (b - j - 1) *
            ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 2 *
            X1 (-(s : ℚ)) j *
            descFact (-(s : ℚ) - (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) *
            (∏ v ∈ Finset.range (j - 1), (-(s : ℚ) + (v : ℚ))) *
            (∏ m ∈ Finset.Icc 2 (j + 1), (2 * -(s : ℚ) - (m : ℚ))) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_Icc] at hj
        have h0 : ∏ v ∈ Finset.range (j - 1), (-(s : ℚ) + (v : ℚ)) = 0 :=
          Finset.prod_eq_zero (i := s) (Finset.mem_range.mpr (by omega)) (by ring)
        rw [h0, mul_zero, zero_mul]
      rw [htail, add_zero]
  have hterm : ∀ j ∈ Finset.Icc 1 (min (b - 1) (s + 1)),
      (-1 : ℚ) ^ (j + 1) * (4 : ℚ) ^ (b - j - 1) *
          ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 2 *
          X1 (-(s : ℚ)) j *
          descFact (-(s : ℚ) - (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) *
          (∏ v ∈ Finset.range (j - 1), (-(s : ℚ) + (v : ℚ))) *
          (∏ m ∈ Finset.Icc 2 (j + 1), (2 * -(s : ℚ) - (m : ℚ))) =
      pref *
        ((-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 (-(s : ℚ)) j /
          ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1)) *
          Ring.choose ((2 * s + j + 1 : ℕ) : ℚ) (s + 1 - j)) := by
    intro j hj
    simp only [Finset.mem_Icc, le_min_iff] at hj
    have hj1 : 1 ≤ j := hj.1
    have hjb : j ≤ b - 1 := hj.2.1
    have hjs : j ≤ s + 1 := hj.2.2
    have hp1 : descFact (-(s : ℚ) - (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) =
        ((s + 2 * b - 2).factorial : ℚ) / ((s + 2 * j).factorial : ℚ) := by
      rw [show 2 * b - 2 * j - 2 = 2 * (b - j - 1) by omega, descFact_neg_even]
      have harg : -(-(s : ℚ) - (2 * (j : ℚ) + 1)) = (((s + 2 * j) + 1 : ℕ) : ℚ) := by
        push_cast; ring
      rw [harg, ascFact_nat_succ, show (s + 2 * j) + 2 * (b - j - 1) = s + 2 * b - 2 by omega]
    have hp2 : ∏ v ∈ Finset.range (j - 1), (-(s : ℚ) + (v : ℚ)) =
        (-1 : ℚ) ^ (j - 1) * ((s.factorial : ℚ) / ((s + 1 - j).factorial : ℚ)) := by
      have h1 : ∏ v ∈ Finset.range (j - 1), (-(s : ℚ) + (v : ℚ)) =
          (-1 : ℚ) ^ (j - 1) * descFact (s : ℚ) (j - 1) := by
        unfold descFact
        calc
          ∏ v ∈ Finset.range (j - 1), (-(s : ℚ) + (v : ℚ))
              = ∏ v ∈ Finset.range (j - 1), ((-1 : ℚ) * ((s : ℚ) - (v : ℚ))) :=
                Finset.prod_congr rfl fun v _ => by ring
          _ = (-1 : ℚ) ^ (j - 1) * ∏ v ∈ Finset.range (j - 1), ((s : ℚ) - (v : ℚ)) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [h1]
      congr 1
      have h2 := descFact_nat_add (s + 1 - j) (j - 1)
      rw [show (s + 1 - j) + (j - 1) = s by omega] at h2
      exact h2
    have hp3 : ∏ m ∈ Finset.Icc 2 (j + 1), (2 * -(s : ℚ) - (m : ℚ)) =
        (-1 : ℚ) ^ j * (((2 * s + j + 1).factorial : ℚ) / ((2 * s + 1).factorial : ℚ)) := by
      have hbij : ∏ m ∈ Finset.Icc 2 (j + 1), (2 * -(s : ℚ) - (m : ℚ)) =
          ∏ i ∈ Finset.range j, ((-1 : ℚ) * (((2 * s + 1) + 1 : ℕ) + (i : ℚ))) := by
        refine Finset.prod_bij (fun m _ => m - 2) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
        · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_Icc] at hm1 hm2; omega
        · intro i hi
          simp only [Finset.mem_range] at hi
          exact ⟨i + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      congr 1
      have h1 := ascFact_nat_succ (2 * s + 1) j
      rw [show 2 * s + 1 + j = 2 * s + j + 1 by omega] at h1
      exact h1
    have hch : Ring.choose ((2 * s + j + 1 : ℕ) : ℚ) (s + 1 - j) =
        ((2 * s + j + 1).factorial : ℚ) /
          (((s + 1 - j).factorial : ℚ) * ((s + 2 * j).factorial : ℚ)) := by
      rw [Ring_choose_nat]
      have hnat := Nat.choose_mul_factorial_mul_factorial (show s + 1 - j ≤ 2 * s + j + 1 by omega)
      rw [show (2 * s + j + 1) - (s + 1 - j) = s + 2 * j by omega] at hnat
      have hq : (Nat.choose (2 * s + j + 1) (s + 1 - j) : ℚ) *
          ((s + 1 - j).factorial : ℚ) * ((s + 2 * j).factorial : ℚ) =
          ((2 * s + j + 1).factorial : ℚ) := by exact_mod_cast hnat
      have hne1 : ((s + 1 - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((s + 2 * j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [eq_div_iff (mul_ne_zero hne1 hne2)]; linarith
    have hcat := catalan_linear_comb j hj1
    have hcat' : ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) =
        3 * ((j : ℚ) * (catalan j : ℚ) / (2 * (j : ℚ) - 1)) := by linarith
    have hsign : (-1 : ℚ) ^ (j + 1) * (-1 : ℚ) ^ (j - 1) * (-1 : ℚ) ^ j = (-1 : ℚ) ^ j := by
      have h2j : (-1 : ℚ) ^ (j + 1) * (-1 : ℚ) ^ (j - 1) = 1 := by
        rw [← pow_add, show (j + 1) + (j - 1) = 2 * j by omega, pow_mul]; norm_num
      rw [h2j, one_mul]
    have h4div : (4 : ℚ) ^ (b - j - 1) = 2 * (2 : ℚ) ^ (2 * b - 3) / (4 : ℚ) ^ j := by
      have hne4 : (4 : ℚ) ^ j ≠ 0 := by positivity
      rw [eq_div_iff hne4, ← pow_add, show (b - j - 1) + j = b - 1 by omega,
        show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul,
        show 2 * (b - 1) = (2 * b - 3) + 1 by omega, pow_succ]
      ring
    have hne4 : (4 : ℚ) ^ j ≠ 0 := by positivity
    have hne2j : 2 * (j : ℚ) - 1 ≠ 0 := by
      have : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj1
      linarith
    have hne_f1 : ((s + 2 * j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_f2 : ((s + 1 - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_f3 : ((2 * s + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hp1, hp2, hp3, hch, hcat', h4div]
    dsimp only [pref]
    calc
      (-1 : ℚ) ^ (j + 1) * (2 * (2 : ℚ) ^ (2 * b - 3) / (4 : ℚ) ^ j) *
          (3 * ((j : ℚ) * (catalan j : ℚ) / (2 * (j : ℚ) - 1))) / 2 *
          X1 (-(s : ℚ)) j *
          (((s + 2 * b - 2).factorial : ℚ) / ((s + 2 * j).factorial : ℚ)) *
          ((-1 : ℚ) ^ (j - 1) * ((s.factorial : ℚ) / ((s + 1 - j).factorial : ℚ))) *
          ((-1 : ℚ) ^ j * (((2 * s + j + 1).factorial : ℚ) / ((2 * s + 1).factorial : ℚ)))
          = ((-1 : ℚ) ^ (j + 1) * (-1 : ℚ) ^ (j - 1) * (-1 : ℚ) ^ j) *
            (3 * (2 : ℚ) ^ (2 * b - 3) * ((s + 2 * b - 2).factorial : ℚ) * (s.factorial : ℚ) /
              ((2 * s + 1).factorial : ℚ)) *
            ((j : ℚ) * (catalan j : ℚ) * X1 (-(s : ℚ)) j / ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1)) *
              (((2 * s + j + 1).factorial : ℚ) /
                (((s + 1 - j).factorial : ℚ) * ((s + 2 * j).factorial : ℚ)))) := by
            field_simp [hne4, hne2j, hne_f1, hne_f2, hne_f3]
      _ = _ := by rw [hsign]; ring
  rw [hlead, htrunc, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_add]

private lemma neg_pole_T_s (s : ℕ) (hs : 1 ≤ s) :
    (-1 : ℚ) ^ s * (s : ℚ) * (catalan s : ℚ) * X1 (-(s : ℚ)) s /
        ((4 : ℚ) ^ s * (2 * (s : ℚ) - 1)) *
        Ring.choose ((2 * s + s + 1 : ℕ) : ℚ) (s + 1 - s) =
      (-1 : ℚ) ^ s * 4 * (s : ℚ) * (3 * (s : ℚ) + 1) *
        ((Nat.centralBinom s : ℕ) : ℚ) / (4 : ℚ) ^ s := by
  have hx : X1 (-(s : ℚ)) s = 4 * (2 * (s : ℚ) - 1) * ((s : ℚ) + 1) := by simp [X1]; ring
  have hch : Ring.choose ((2 * s + s + 1 : ℕ) : ℚ) (s + 1 - s) = 3 * (s : ℚ) + 1 := by
    rw [show s + 1 - s = 1 by omega, Ring_choose_nat, Nat.choose_one_right]; push_cast; ring
  have hcb : ((s : ℚ) + 1) * (catalan s : ℚ) = ((Nat.centralBinom s : ℕ) : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom s
  have hne4 : (4 : ℚ) ^ s ≠ 0 := by positivity
  have hne2 : 2 * (s : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs
    linarith
  rw [hx, hch]
  apply mul_left_cancel₀ (mul_ne_zero hne4 hne2)
  have h1 : ((4 : ℚ) ^ s * (2 * (s : ℚ) - 1)) *
      ((-1 : ℚ) ^ s * (s : ℚ) * (catalan s : ℚ) * (4 * (2 * (s : ℚ) - 1) * ((s : ℚ) + 1)) /
        ((4 : ℚ) ^ s * (2 * (s : ℚ) - 1)) * (3 * (s : ℚ) + 1)) =
      (-1 : ℚ) ^ s * (s : ℚ) * (catalan s : ℚ) * (4 * (2 * (s : ℚ) - 1) * ((s : ℚ) + 1)) *
        (3 * (s : ℚ) + 1) := by
    rw [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hne4 hne2)]
  have h2 : ((4 : ℚ) ^ s * (2 * (s : ℚ) - 1)) *
      ((-1 : ℚ) ^ s * 4 * (s : ℚ) * (3 * (s : ℚ) + 1) *
        ((Nat.centralBinom s : ℕ) : ℚ) / (4 : ℚ) ^ s) =
      (2 * (s : ℚ) - 1) * ((-1 : ℚ) ^ s * 4 * (s : ℚ) * (3 * (s : ℚ) + 1) *
        ((Nat.centralBinom s : ℕ) : ℚ)) := by
    rw [mul_comm ((4 : ℚ) ^ s), mul_assoc, mul_div_cancel₀ _ hne4]
  rw [h1, h2, ← hcb]; ring

private lemma neg_pole_T_s_succ (s : ℕ) (_hs : 1 ≤ s) :
    (-1 : ℚ) ^ (s + 1) * ((s + 1 : ℕ) : ℚ) * (catalan (s + 1) : ℚ) *
        X1 (-(s : ℚ)) ((s + 1 : ℕ) : ℚ) /
        ((4 : ℚ) ^ (s + 1) * (2 * ((s + 1 : ℕ) : ℚ) - 1)) *
        Ring.choose ((2 * s + (s + 1) + 1 : ℕ) : ℚ) (s + 1 - (s + 1)) =
      (-1 : ℚ) ^ s * 2 * (s : ℚ) * ((Nat.centralBinom s : ℕ) : ℚ) / (4 : ℚ) ^ s := by
  have hx : X1 (-(s : ℚ)) ((s + 1 : ℕ) : ℚ) = -4 * (s : ℚ) * ((s : ℚ) + 2) := by
    simp [X1]; ring
  have hch : Ring.choose ((2 * s + (s + 1) + 1 : ℕ) : ℚ) (s + 1 - (s + 1)) = 1 := by
    rw [Nat.sub_self, Ring.choose_zero_right]
  have hr := catalan_succ_ratio s
  have hcb : ((s : ℚ) + 1) * (catalan s : ℚ) = ((Nat.centralBinom s : ℕ) : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom s
  have hne4 : (4 : ℚ) ^ s ≠ 0 := by positivity
  rw [hx, hch, pow_succ (-1 : ℚ) s, pow_succ (4 : ℚ) s]
  have h2s1 : 2 * ((s + 1 : ℕ) : ℚ) - 1 = 2 * (s : ℚ) + 1 := by push_cast; ring
  rw [h2s1]
  have hden : (4 : ℚ) ^ s * 4 * (2 * (s : ℚ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hden
  have h1 : ((4 : ℚ) ^ s * 4 * (2 * (s : ℚ) + 1)) *
      ((-1 : ℚ) ^ s * -1 * ((s + 1 : ℕ) : ℚ) * (catalan (s + 1) : ℚ) *
        (-4 * (s : ℚ) * ((s : ℚ) + 2)) / ((4 : ℚ) ^ s * 4 * (2 * (s : ℚ) + 1)) * 1) =
      (-1 : ℚ) ^ s * -1 * ((s + 1 : ℕ) : ℚ) * (catalan (s + 1) : ℚ) *
        (-4 * (s : ℚ) * ((s : ℚ) + 2)) := by
    rw [mul_one, mul_div_cancel₀ _ hden]
  have h2 : ((4 : ℚ) ^ s * 4 * (2 * (s : ℚ) + 1)) *
      ((-1 : ℚ) ^ s * 2 * (s : ℚ) * ((Nat.centralBinom s : ℕ) : ℚ) / (4 : ℚ) ^ s) =
      4 * (2 * (s : ℚ) + 1) * ((-1 : ℚ) ^ s * 2 * (s : ℚ) * ((Nat.centralBinom s : ℕ) : ℚ)) := by
    rw [show (4 : ℚ) ^ s * 4 * (2 * (s : ℚ) + 1) = 4 * (2 * (s : ℚ) + 1) * (4 : ℚ) ^ s by ring,
      mul_assoc, mul_div_cancel₀ _ hne4]
  rw [h1, h2]
  push_cast at hr ⊢
  calc
    (-1 : ℚ) ^ s * -1 * ((s : ℚ) + 1) * (catalan (s + 1) : ℚ) * (-4 * (s : ℚ) * ((s : ℚ) + 2))
        = (-1 : ℚ) ^ s * 4 * (s : ℚ) * ((s : ℚ) + 1) *
          (((s : ℚ) + 2) * (catalan (s + 1) : ℚ)) := by ring
    _ = (-1 : ℚ) ^ s * 4 * (s : ℚ) * ((s : ℚ) + 1) *
          (2 * (2 * (s : ℚ) + 1) * (catalan s : ℚ)) := by rw [hr]
    _ = (-1 : ℚ) ^ s * 8 * (s : ℚ) * (2 * (s : ℚ) + 1) *
          (((s : ℚ) + 1) * (catalan s : ℚ)) := by ring
    _ = _ := by rw [hcb]; ring

/-- **Negative-integer pole evaluation (eq. 14)**: for all `b ≥ 2` and `1 ≤ s ≤ b`,
`(3(-s) - 1)(3b - 1)(-s - b) P_b(-s) = 3 d_s(b) F_tilde(b, s)(-s)`. -/
theorem P_poly_eval_neg_int (b s : ℕ) (hb : 2 ≤ b) (hs1 : 1 ≤ s) (hsb : s ≤ b) :
    (3 * (-(s : ℚ)) - 1) * (3 * (b : ℚ) - 1) * (-(s : ℚ) - (b : ℚ)) * (P_poly b).eval (-(s : ℚ)) =
      3 * (d_res b s : ℚ) * (F_tilde b s).eval (-(s : ℚ)) := by
  rw [P_poly_eval_neg_int_bracket b s hb hs1 hsb, F_tilde_eval_neg_int_exact b s hs1 hsb]
  set T : ℕ → ℚ := fun j =>
    (-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 (-(s : ℚ)) j /
      ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1)) *
      Ring.choose ((2 * s + j + 1 : ℕ) : ℚ) (s + 1 - j)
  have hL3 : (2 / 3 : ℚ) * X1 (-(s : ℚ)) (-1) * Ring.choose ((2 * s : ℕ) : ℚ) (s + 2) +
      ∑ j ∈ Finset.Icc 1 (s + 1), T j =
      -6 * (s : ℚ) * (2 * (s : ℚ) + 1) * ((Nat.centralBinom s : ℕ) : ℚ) / (4 : ℚ) ^ s := by
    rw [add_comm]
    exact lemma3_neg_int s hs1
  have hcb_fac : ((Nat.centralBinom s : ℕ) : ℚ) * (s.factorial : ℚ) * (s.factorial : ℚ) =
      ((2 * s).factorial : ℚ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show s ≤ 2 * s by omega)
    rw [show 2 * s - s = s by omega] at hnat
    exact_mod_cast hnat
  have hne_sf : (s.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hne_2s1f : ((2 * s + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_4s : (4 : ℚ) ^ s ≠ 0 := by positivity
  have h2s1_fac : ((2 * s + 1).factorial : ℚ) = (2 * (s : ℚ) + 1) * ((2 * s).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  set n : ℕ := b - s
  have hb_eq : b = s + n := by omega
  by_cases hn0 : n = 0
  · have hbs : b = s := by omega
    rw [hbs]
    have hs2 : 2 ≤ s := by omega
    have hmin : min (s - 1) (s + 1) = s - 1 := by omega
    rw [hmin]
    have hsum_split : ∑ j ∈ Finset.Icc 1 (s + 1), T j =
        (∑ j ∈ Finset.Icc 1 (s - 1), T j) + T s + T (s + 1) := by
      have h1 : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 1 s = insert s (Finset.Icc 1 (s - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    have hbr : (2 / 3 : ℚ) * X1 (-(s : ℚ)) (-1) * Ring.choose ((2 * s : ℕ) : ℚ) (s + 2) +
        ∑ j ∈ Finset.Icc 1 (s - 1), T j =
        -6 * (s : ℚ) * (2 * (s : ℚ) + 1) * (1 + (-1 : ℚ) ^ s) *
          ((Nat.centralBinom s : ℕ) : ℚ) / (4 : ℚ) ^ s := by
      have hTs : T s = (-1 : ℚ) ^ s * 4 * (s : ℚ) * (3 * (s : ℚ) + 1) *
          ((Nat.centralBinom s : ℕ) : ℚ) / (4 : ℚ) ^ s := neg_pole_T_s s hs1
      have hTs1 : T (s + 1) = (-1 : ℚ) ^ s * 2 * (s : ℚ) *
          ((Nat.centralBinom s : ℕ) : ℚ) / (4 : ℚ) ^ s := neg_pole_T_s_succ s hs1
      rw [hsum_split] at hL3
      calc
        (2 / 3 : ℚ) * X1 (-(s : ℚ)) (-1) * Ring.choose ((2 * s : ℕ) : ℚ) (s + 2) +
            ∑ j ∈ Finset.Icc 1 (s - 1), T j
            = -6 * (s : ℚ) * (2 * (s : ℚ) + 1) * ((Nat.centralBinom s : ℕ) : ℚ) / (4 : ℚ) ^ s -
              T s - T (s + 1) := by linarith
        _ = _ := by rw [hTs, hTs1]; ring
    change (3 * -(s : ℚ) - 1) * (3 * (s : ℚ) - 1) * (-(s : ℚ) - (s : ℚ)) *
        ((3 * (2 : ℚ) ^ (2 * s - 3) * ((s + 2 * s - 2).factorial : ℚ) * (s.factorial : ℚ) /
          ((2 * s + 1).factorial : ℚ)) *
        ((2 / 3 : ℚ) * X1 (-(s : ℚ)) (-1) * Ring.choose ((2 * s : ℕ) : ℚ) (s + 2) +
          ∑ j ∈ Finset.Icc 1 (s - 1), T j)) = _
    rw [hbr]
    have hd_val : (d_res s s : ℚ) = (1 + (-1 : ℚ) ^ s) / 2 := by
      unfold d_res
      simp only [Nat.sub_self, ↓reduceIte]
      rcases Nat.even_or_odd s with hev | hodd
      · rw [ite_eq_left hev, Even.neg_one_pow hev]; norm_num
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), Odd.neg_one_pow hodd]; norm_num
    rw [hd_val]
    have hfac_3s : ((2 * s + s + 1).factorial : ℚ) =
        (3 * (s : ℚ) + 1) * (3 * (s : ℚ)) * (3 * (s : ℚ) - 1) * ((s + 2 * s - 2).factorial : ℚ) := by
      have h1 : 2 * s + s + 1 = (s + 2 * s - 2) + 3 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      have hc : ((s + 2 * s - 2 : ℕ) : ℚ) = 3 * (s : ℚ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      push_cast; rw [hc]; ring
    have hsign_s : (-1 : ℚ) ^ (s + s + 1) = -1 := by
      rw [show s + s + 1 = 2 * s + 1 by omega, pow_succ, pow_mul]; norm_num
    have hpow2 : (2 : ℚ) ^ (2 * s - 3) * 8 = (4 : ℚ) ^ s := by
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul,
        show 2 * s = (2 * s - 3) + 3 by omega, pow_add]; norm_num
    rw [hfac_3s, hsign_s, hn0, Nat.factorial_zero, Nat.cast_one, h2s1_fac, ← hcb_fac]
    have hne_cb : ((Nat.centralBinom s : ℕ) : ℚ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.centralBinom_pos s))
    have hne_2s1 : 2 * (s : ℚ) + 1 ≠ 0 := by positivity
    rw [← hpow2]
    have hne_2p : (2 : ℚ) ^ (2 * s - 3) ≠ 0 := by positivity
    field_simp [hne_sf, hne_cb, hne_2s1, hne_2p]
    ring
  · by_cases hn1 : n = 1
    · have hbs : b = s + 1 := by omega
      subst hbs
      have hmin : min (s + 1 - 1) (s + 1) = s := by omega
      rw [hmin]
      have hsum_split : ∑ j ∈ Finset.Icc 1 (s + 1), T j =
          (∑ j ∈ Finset.Icc 1 s, T j) + T (s + 1) := by
        have h1 : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp)]; ring
      have hbr : (2 / 3 : ℚ) * X1 (-(s : ℚ)) (-1) * Ring.choose ((2 * s : ℕ) : ℚ) (s + 2) +
          ∑ j ∈ Finset.Icc 1 s, T j =
          2 * (s : ℚ) * (-3 * (2 * (s : ℚ) + 1) - (-1 : ℚ) ^ s) *
            ((Nat.centralBinom s : ℕ) : ℚ) / (4 : ℚ) ^ s := by
        have hTs1 : T (s + 1) = (-1 : ℚ) ^ s * 2 * (s : ℚ) *
            ((Nat.centralBinom s : ℕ) : ℚ) / (4 : ℚ) ^ s := neg_pole_T_s_succ s hs1
        rw [hsum_split] at hL3
        calc
          (2 / 3 : ℚ) * X1 (-(s : ℚ)) (-1) * Ring.choose ((2 * s : ℕ) : ℚ) (s + 2) +
              ∑ j ∈ Finset.Icc 1 s, T j
              = -6 * (s : ℚ) * (2 * (s : ℚ) + 1) * ((Nat.centralBinom s : ℕ) : ℚ) / (4 : ℚ) ^ s -
                T (s + 1) := by linarith
          _ = _ := by rw [hTs1]; ring
      change (3 * -(s : ℚ) - 1) * (3 * ((s + 1 : ℕ) : ℚ) - 1) * (-(s : ℚ) - ((s + 1 : ℕ) : ℚ)) *
          ((3 * (2 : ℚ) ^ (2 * (s + 1) - 3) * ((s + 2 * (s + 1) - 2).factorial : ℚ) * (s.factorial : ℚ) /
            ((2 * s + 1).factorial : ℚ)) *
          ((2 / 3 : ℚ) * X1 (-(s : ℚ)) (-1) * Ring.choose ((2 * s : ℕ) : ℚ) (s + 2) +
            ∑ j ∈ Finset.Icc 1 s, T j)) = _
      rw [hbr]
      have hd_val : (d_res (s + 1) s : ℚ) = -3 * (2 * (s : ℚ) + 1) - (-1 : ℚ) ^ s := by
        unfold d_res
        simp only [show s + 1 - s = 1 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
        push_cast; ring
      rw [hd_val]
      have hfac_3s : ((2 * s + (s + 1) + 1).factorial : ℚ) =
          (3 * (s : ℚ) + 2) * (3 * (s : ℚ) + 1) * ((s + 2 * (s + 1) - 2).factorial : ℚ) := by
        have h1 : 2 * s + (s + 1) + 1 = (s + 2 * (s + 1) - 2) + 2 := by omega
        rw [h1, Nat.factorial_succ, Nat.factorial_succ]
        have hc : ((s + 2 * (s + 1) - 2 : ℕ) : ℚ) = 3 * (s : ℚ) := by
          have : s + 2 * (s + 1) - 2 = 3 * s := by omega
          exact_mod_cast this
        push_cast; rw [hc]; ring
      have hsign_s : (-1 : ℚ) ^ (s + (s + 1) + 1) = 1 := by
        rw [show s + (s + 1) + 1 = 2 * (s + 1) by omega, pow_mul]; norm_num
      have hpow2 : (2 : ℚ) ^ (2 * (s + 1) - 3) * 2 = (4 : ℚ) ^ s := by
        rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul,
          show 2 * s = (2 * (s + 1) - 3) + 1 by omega, pow_succ]
      rw [hfac_3s, hsign_s, hn1, Nat.factorial_one, Nat.cast_one,
        h2s1_fac, ← hcb_fac, ← hpow2]
      have hne_cb : ((Nat.centralBinom s : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.centralBinom_pos s))
      have hne_2s1 : 2 * (s : ℚ) + 1 ≠ 0 := by positivity
      have hne_2p : (2 : ℚ) ^ (2 * (s + 1) - 3) ≠ 0 := by positivity
      push_cast
      field_simp [hne_sf, hne_cb, hne_2s1, hne_2p]
      ring
    · have hn2 : 2 ≤ n := by omega
      have hmin : min (b - 1) (s + 1) = s + 1 := by omega
      rw [hmin]
      change (3 * -(s : ℚ) - 1) * (3 * (b : ℚ) - 1) * (-(s : ℚ) - (b : ℚ)) *
          ((3 * (2 : ℚ) ^ (2 * b - 3) * ((s + 2 * b - 2).factorial : ℚ) * (s.factorial : ℚ) /
            ((2 * s + 1).factorial : ℚ)) *
          ((2 / 3 : ℚ) * X1 (-(s : ℚ)) (-1) * Ring.choose ((2 * s : ℕ) : ℚ) (s + 2) +
            ∑ j ∈ Finset.Icc 1 (s + 1), T j)) = _
      rw [hL3]
      have hd_val : (d_res b s : ℚ) =
          (-1 : ℚ) ^ n * (4 : ℚ) ^ (n - 1) * mixedBinom ((3 * s + 2 * n - 2 : ℕ) : ℚ) n := by
        unfold d_res
        have hne0 : b - s ≠ 0 := hn0
        have hne1 : b - s ≠ 1 := hn1
        simp only [hne0, hne1, ↓reduceIte]
        push_cast [mixedBinomInt_cast]
        rfl
      rw [hd_val]
      have hmb := ascFact_mul_mixedBinom (3 * (s : ℚ) - 1) n
      have harg_mb : 3 * (s : ℚ) - 1 - 1 + 2 * (n : ℚ) = ((3 * s + 2 * n - 2 : ℕ) : ℚ) := by
        have hsub_cast : ((3 * s + 2 * n - 2 : ℕ) : ℚ) = ((3 * s + 2 * n : ℕ) : ℚ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [hsub_cast]; push_cast; ring
      rw [harg_mb] at hmb
      have hasc1 : ascFact (3 * (s : ℚ) - 1) (n + 3) =
          ((2 * s + b + 1).factorial : ℚ) / ((3 * s - 2).factorial : ℚ) := by
        have h1 := ascFact_nat_succ (3 * s - 2) (n + 3)
        rw [show (3 * s - 2) + (n + 3) = 2 * s + b + 1 by omega] at h1
        have h2 : (((3 * s - 2) + 1 : ℕ) : ℚ) = 3 * (s : ℚ) - 1 := by
          rw [show (3 * s - 2) + 1 = 3 * s - 1 by omega, Nat.cast_sub (by omega)]; push_cast; ring
        rw [h2] at h1
        exact h1
      have hasc2 : ascFact (3 * (s : ℚ) - 1) (2 * n) =
          ((s + 2 * b - 2).factorial : ℚ) / ((3 * s - 2).factorial : ℚ) := by
        have h1 := ascFact_nat_succ (3 * s - 2) (2 * n)
        rw [show (3 * s - 2) + 2 * n = s + 2 * b - 2 by omega] at h1
        have h2 : (((3 * s - 2) + 1 : ℕ) : ℚ) = 3 * (s : ℚ) - 1 := by
          rw [show (3 * s - 2) + 1 = 3 * s - 1 by omega, Nat.cast_sub (by omega)]; push_cast; ring
        rw [h2] at h1
        exact h1
      rw [hasc1, hasc2] at hmb
      have hne_3s2 : ((3 * s - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmb' : ((2 * s + b + 1).factorial : ℚ) * (n.factorial : ℚ) *
            mixedBinom ((3 * s + 2 * n - 2 : ℕ) : ℚ) n =
          ((s + 2 * b - 2).factorial : ℚ) *
            (3 * (s : ℚ) + 1) * (3 * (b : ℚ) - 1) * (3 * ((s : ℚ) + (b : ℚ))) := by
        have hmul := congrArg (fun x => ((3 * s - 2).factorial : ℚ) * x) hmb
        have hbl : (b : ℚ) = (s : ℚ) + (n : ℚ) := by exact_mod_cast hb_eq
        rw [hbl]
        field_simp [hne_3s2] at hmul ⊢
        linarith
      have hsign : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (s + b + 1) = -1 := by
        rw [← pow_add, show n + (s + b + 1) = 2 * b + 1 by omega, pow_succ, pow_mul]; norm_num
      have hpow4 : (2 : ℚ) ^ (2 * b - 3) * 2 = (4 : ℚ) ^ s * (4 : ℚ) ^ (n - 1) := by
        rw [← pow_add, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul,
          show 2 * (s + (n - 1)) = (2 * b - 3) + 1 by omega, pow_succ]
      have hne_cb : ((Nat.centralBinom s : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.centralBinom_pos s))
      have hne_2s1 : 2 * (s : ℚ) + 1 ≠ 0 := by positivity
      have hne_nf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hne_4n : (4 : ℚ) ^ (n - 1) ≠ 0 := by positivity
      have hne_2p : (2 : ℚ) ^ (2 * b - 3) ≠ 0 := by positivity
      have h2b_eq : (2 : ℚ) ^ (2 * b - 3) = (4 : ℚ) ^ s * (4 : ℚ) ^ (n - 1) / 2 := by linarith
      rw [h2s1_fac, ← hcb_fac, h2b_eq]
      change _ = 3 * ((-1 : ℚ) ^ n * (4 : ℚ) ^ (n - 1) * mixedBinom ((3 * s + 2 * n - 2 : ℕ) : ℚ) n) *
        ((-1 : ℚ) ^ (s + b + 1) * (s : ℚ) * (n.factorial : ℚ) * ((2 * s + b + 1).factorial : ℚ) /
          (s.factorial : ℚ))
      calc
        (3 * -(s : ℚ) - 1) * (3 * (b : ℚ) - 1) * (-(s : ℚ) - (b : ℚ)) *
            (3 * ((4 : ℚ) ^ s * (4 : ℚ) ^ (n - 1) / 2) * ((s + 2 * b - 2).factorial : ℚ) *
                (s.factorial : ℚ) /
              ((2 * (s : ℚ) + 1) * (((Nat.centralBinom s : ℕ) : ℚ) * (s.factorial : ℚ) *
                (s.factorial : ℚ))) *
              (-6 * (s : ℚ) * (2 * (s : ℚ) + 1) * ((Nat.centralBinom s : ℕ) : ℚ) / (4 : ℚ) ^ s))
            = -3 * (4 : ℚ) ^ (n - 1) * (s : ℚ) / (s.factorial : ℚ) *
              (((s + 2 * b - 2).factorial : ℚ) *
                (3 * (s : ℚ) + 1) * (3 * (b : ℚ) - 1) * (3 * ((s : ℚ) + (b : ℚ)))) := by
              field_simp [hne_sf, hne_cb, hne_2s1, hne_4s]; ring
        _ = -3 * (4 : ℚ) ^ (n - 1) * (s : ℚ) / (s.factorial : ℚ) *
              (((2 * s + b + 1).factorial : ℚ) * (n.factorial : ℚ) *
                mixedBinom ((3 * s + 2 * n - 2 : ℕ) : ℚ) n) := by rw [← hmb']
        _ = 3 * (((-1 : ℚ) ^ n * (-1 : ℚ) ^ (s + b + 1)) * (4 : ℚ) ^ (n - 1) *
              mixedBinom ((3 * s + 2 * n - 2 : ℕ) : ℚ) n * (s : ℚ) * (n.factorial : ℚ) *
              ((2 * s + b + 1).factorial : ℚ) / (s.factorial : ℚ)) := by
              rw [hsign]; ring
        _ = _ := by ring

/-! ### Pole evaluation 3: Positive half-integers `t + 1 / 2` (eq. 15) -/

private lemma G_tilde_eval_half_base (t : ℕ) (ht : 1 ≤ t) :
    (G_tilde (2 * t) t).eval ((t : ℚ) + 1 / 2) =
      (4 : ℚ) ^ t * oddDoubleFact (t + 1) * oddDoubleFact t *
        ascFact ((t : ℚ) + 1 / 2) (2 * t - 2) *
        (3 * (t : ℚ) - 3 / 2) * (3 * (t : ℚ) - 1 / 2) * (3 * (t : ℚ) + 1 / 2) := by
  simp only [G_tilde, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  have hdiv1 : (2 * t + 1) / 2 = t := by omega
  have hdiv2 : (2 * t) / 2 = t := by omega
  rw [hdiv1, hdiv2]
  have hempty : Finset.Icc (t + 1) t = ∅ := Finset.Icc_eq_empty (by omega)
  rw [hempty, Finset.prod_empty, mul_one]
  have hp1 : (2 : ℚ) ^ t * ∏ i ∈ Finset.Icc 1 t, ((t : ℚ) + 1 / 2 + (1 - (i : ℚ))) =
      oddDoubleFact (t + 1) := by
    rw [← oddDoubleFact_prod_Icc]
    have hbij : ∏ i ∈ Finset.Icc 1 t, ((t : ℚ) + 1 / 2 + (1 - (i : ℚ))) =
        ∏ k ∈ Finset.Icc 1 t, ((2 * (k : ℚ) + 1) / 2) := by
      refine Finset.prod_bij (fun i _ => t + 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Icc] at hi1 hi2; omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        exact ⟨t + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hbij]
    calc
      (2 : ℚ) ^ t * ∏ k ∈ Finset.Icc 1 t, ((2 * (k : ℚ) + 1) / 2)
          = (∏ _k ∈ Finset.Icc 1 t, (2 : ℚ)) * ∏ k ∈ Finset.Icc 1 t, ((2 * (k : ℚ) + 1) / 2) := by
            rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
      _ = ∏ k ∈ Finset.Icc 1 t, (2 * (k : ℚ) + 1) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ => by ring
  have hp2 : ∏ s ∈ Finset.range (2 * t + 1), ((t : ℚ) + 1 / 2 + (s : ℚ)) =
      ascFact ((t : ℚ) + 1 / 2) (2 * t - 2) *
        (3 * (t : ℚ) - 3 / 2) * (3 * (t : ℚ) - 1 / 2) * (3 * (t : ℚ) + 1 / 2) := by
    change ascFact ((t : ℚ) + 1 / 2) (2 * t + 1) = _
    rw [show 2 * t + 1 = (2 * t - 2) + 3 by omega, ascFact_add]
    simp only [ascFact, Finset.prod_range_succ, Finset.prod_range_zero]
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have hp3 : ∏ r ∈ Finset.Icc 1 t, (2 * ((t : ℚ) + 1 / 2) - 2 * (r : ℚ)) = oddDoubleFact t := by
    unfold oddDoubleFact
    refine Finset.prod_bij (fun r _ => t - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
    · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_Icc] at hr1 hr2; omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact ⟨t - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      rw [Nat.cast_sub hr.2]; ring
  have h8 : (8 : ℚ) ^ t = (4 : ℚ) ^ t * (2 : ℚ) ^ t := by rw [← mul_pow]; norm_num
  rw [hp2, hp3, h8]
  calc
    (4 : ℚ) ^ t * (2 : ℚ) ^ t * (∏ i ∈ Finset.Icc 1 t, ((t : ℚ) + 1 / 2 + (1 - (i : ℚ)))) *
        (ascFact ((t : ℚ) + 1 / 2) (2 * t - 2) * (3 * (t : ℚ) - 3 / 2) * (3 * (t : ℚ) - 1 / 2) *
          (3 * (t : ℚ) + 1 / 2)) * oddDoubleFact t
        = (4 : ℚ) ^ t * ((2 : ℚ) ^ t * ∏ i ∈ Finset.Icc 1 t, ((t : ℚ) + 1 / 2 + (1 - (i : ℚ)))) *
          oddDoubleFact t * ascFact ((t : ℚ) + 1 / 2) (2 * t - 2) *
          (3 * (t : ℚ) - 3 / 2) * (3 * (t : ℚ) - 1 / 2) * (3 * (t : ℚ) + 1 / 2) := by ring
    _ = _ := by rw [hp1]

private lemma P_poly_eval_half_base (t : ℕ) (ht : 1 ≤ t) :
    (3 * ((t : ℚ) + 1 / 2) - 1) * (3 * ((2 * t : ℕ) : ℚ) - 1) * (((t : ℚ) + 1 / 2) - ((2 * t : ℕ) : ℚ)) *
        (P_poly (2 * t)).eval ((t : ℚ) + 1 / 2) =
      3 * (e_res (2 * t) t : ℚ) * (G_tilde (2 * t) t).eval ((t : ℚ) + 1 / 2) := by
  set a : ℚ := (t : ℚ) + 1 / 2
  rw [P_poly_eval_expand]
  set pref : ℚ := 3 * (2 : ℚ) ^ (4 * t - 3) * ((2 * t - 1).factorial : ℚ) * ascFact a (2 * t - 2)
  have hlead :
      3 * (2 : ℚ) ^ (2 * (2 * t) - 1) * a * (a + 1) * descFact (a - 1) (2 * (2 * t) - 2) =
      -pref * ((2 / 3 : ℚ) * X1 a (-1) * Ring.choose ((t : ℚ) - 5 / 2) (2 * t)) := by
    have hdesc_split' : descFact (a - 1) (2 * (2 * t) - 2) =
        -(a - 1) * ascFact a (2 * t - 2) * descFact (a - 1) (2 * t - 1) := by
      rw [show 2 * (2 * t) - 2 = (2 * t - 1) + (2 * t - 1) by omega, descFact_add]
      have harg : a - 1 - ((2 * t - 1 : ℕ) : ℚ) = -(a - 1) := by
        rw [Nat.cast_sub (by omega)]; push_cast; dsimp only [a]; ring
      rw [harg]
      have h2 : descFact (-(a - 1)) (2 * t - 1) = -(a - 1) * ascFact a (2 * t - 2) := by
        rw [show 2 * t - 1 = (2 * t - 2) + 1 by omega, descFact_succ',
          show -(a - 1) - 1 = -a by ring, show 2 * t - 2 = 2 * (t - 1) by omega,
          descFact_neg_even, neg_neg]
      rw [h2]; ring
    have hrat_eq : ((2 * t - 1).factorial : ℚ) *
        ((2 / 3 : ℚ) * X1 a (-1) * Ring.choose ((t : ℚ) - 5 / 2) (2 * t)) =
        4 * a * (a + 1) * (a - 1) * descFact (a - 1) (2 * t - 1) := by
      rw [X1_neg_one, Ring_choose_eq_descFact_div]
      have h2t_fac : ((2 * t).factorial : ℚ) = (2 * (t : ℚ)) * ((2 * t - 1).factorial : ℚ) := by
        conv_lhs => rw [show 2 * t = (2 * t - 1) + 1 by omega, Nat.factorial_succ]
        push_cast; rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hdesc2 : (a - 1) * (a - 2) * descFact ((t : ℚ) - 5 / 2) (2 * t) =
          descFact (a - 1) (2 * t - 1) * (-(a - 1) * a * (a + 1)) := by
        have h1 : descFact (a - 1) (2 * t + 2) =
            (a - 1) * (a - 2) * descFact ((t : ℚ) - 5 / 2) (2 * t) := by
          rw [show 2 * t + 2 = 2 + 2 * t by omega, descFact_add]
          simp only [descFact, Finset.prod_range_succ, Finset.prod_range_zero]
          have hsub : a - 1 - 2 = (t : ℚ) - 5 / 2 := by dsimp only [a]; ring
          push_cast; rw [hsub]; ring
        have h2 : descFact (a - 1) (2 * t + 2) =
            descFact (a - 1) (2 * t - 1) * (-(a - 1) * a * (a + 1)) := by
          rw [show 2 * t + 2 = (2 * t - 1) + 3 by omega, descFact_add]
          simp only [descFact, Finset.prod_range_succ, Finset.prod_range_zero]
          rw [Nat.cast_sub (by omega)]
          push_cast; dsimp only [a]; ring
        rw [← h1, h2]
      have hne_f : ((2 * t - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne_t : (t : ℚ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
      have h2a1 : 2 * a - 1 = 2 * (t : ℚ) := by dsimp only [a]; ring
      rw [h2t_fac, h2a1]
      calc
        ((2 * t - 1).factorial : ℚ) *
            (2 / 3 * (-6 * (a - 2) * (a - 1) * (2 * (t : ℚ))) *
              (descFact ((t : ℚ) - 5 / 2) (2 * t) / (2 * (t : ℚ) * ((2 * t - 1).factorial : ℚ))))
            = -4 * ((a - 1) * (a - 2) * descFact ((t : ℚ) - 5 / 2) (2 * t)) := by
              field_simp [hne_f, hne_t]; ring
        _ = -4 * (descFact (a - 1) (2 * t - 1) * (-(a - 1) * a * (a + 1))) := by rw [hdesc2]
        _ = 4 * a * (a + 1) * (a - 1) * descFact (a - 1) (2 * t - 1) := by ring
    have hpow2 : (2 : ℚ) ^ (2 * (2 * t) - 1) = 4 * (2 : ℚ) ^ (4 * t - 3) := by
      conv_lhs => rw [show 2 * (2 * t) - 1 = (4 * t - 3) + 2 by omega, pow_add]
      norm_num; ring
    rw [hdesc_split', hpow2]
    dsimp only [pref]
    calc
      3 * (4 * (2 : ℚ) ^ (4 * t - 3)) * a * (a + 1) *
          (-(a - 1) * ascFact a (2 * t - 2) * descFact (a - 1) (2 * t - 1))
          = -(3 * (2 : ℚ) ^ (4 * t - 3) * ascFact a (2 * t - 2)) *
            (4 * a * (a + 1) * (a - 1) * descFact (a - 1) (2 * t - 1)) := by ring
      _ = -(3 * (2 : ℚ) ^ (4 * t - 3) * ascFact a (2 * t - 2)) *
            (((2 * t - 1).factorial : ℚ) *
              ((2 / 3 : ℚ) * X1 a (-1) * Ring.choose ((t : ℚ) - 5 / 2) (2 * t))) := by rw [← hrat_eq]
      _ = _ := by ring
  have hterm : ∀ j ∈ Finset.Icc 1 (2 * t - 1),
      (-1 : ℚ) ^ (j + 1) * (4 : ℚ) ^ (2 * t - j - 1) *
          ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 2 *
          X1 a j *
          descFact (a - (2 * (j : ℚ) + 1)) (2 * (2 * t) - 2 * j - 2) *
          (∏ s ∈ Finset.range (j - 1), (a + (s : ℚ))) *
          (∏ m ∈ Finset.Icc 2 (j + 1), (2 * a - (m : ℚ))) =
      -pref *
        ((-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 a j /
          ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1)) *
          Ring.choose ((t : ℚ) + (j : ℚ) - 3 / 2) (2 * t - 1 - j)) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hprod12 :
        descFact (a - (2 * (j : ℚ) + 1)) (2 * (2 * t) - 2 * j - 2) *
          (∏ s ∈ Finset.range (j - 1), (a + (s : ℚ))) =
        ascFact a (2 * t - 2) * descFact ((t : ℚ) + (j : ℚ) - 3 / 2) (2 * t - 1 - j) := by
      rw [show 2 * (2 * t) - 2 * j - 2 = 2 * (2 * t - j - 1) by omega, descFact_neg_even]
      have harg1 : -(a - (2 * (j : ℚ) + 1)) = a + (((2 * (j : ℤ) - 2 * (t : ℤ)) : ℤ) : ℚ) := by
        dsimp only [a]; push_cast; ring
      have h1 := ascFact_eq_Icc_prod a (2 * (j : ℤ) - 2 * (t : ℤ)) (2 * (2 * t - j - 1))
      rw [show (2 * (j : ℤ) - 2 * (t : ℤ)) + ((2 * (2 * t - j - 1) : ℕ) : ℤ) - 1 =
          2 * (t : ℤ) - 3 by omega] at h1
      have h2 := ascFact_eq_Icc_prod a 0 (j - 1)
      rw [show (0 : ℤ) + ((j - 1 : ℕ) : ℤ) - 1 = (j : ℤ) - 2 by omega] at h2
      have h3 := ascFact_eq_Icc_prod a 0 (2 * t - 2)
      rw [show (0 : ℤ) + ((2 * t - 2 : ℕ) : ℤ) - 1 = 2 * (t : ℤ) - 3 by omega] at h3
      have h4 := descFact_eq_Icc_prod a ((j : ℤ) - 2) (2 * t - 1 - j)
      rw [show ((j : ℤ) - 2) - ((2 * t - 1 - j : ℕ) : ℤ) + 1 = 2 * (j : ℤ) - 2 * (t : ℤ) by omega] at h4
      have harg4 : a + (((j : ℤ) - 2 : ℤ) : ℚ) = (t : ℚ) + (j : ℚ) - 3 / 2 := by
        dsimp only [a]; push_cast; ring
      rw [harg1, h1]
      change (∏ k ∈ Finset.Icc (2 * (j : ℤ) - 2 * (t : ℤ)) (2 * (t : ℤ) - 3), (a + (k : ℚ))) *
          ascFact a (j - 1) = _
      have h2' : ascFact a (j - 1) = ∏ k ∈ Finset.Icc (0 : ℤ) ((j : ℤ) - 2), (a + (k : ℚ)) := by
        simpa using h2
      have h3' : ascFact a (2 * t - 2) = ∏ k ∈ Finset.Icc (0 : ℤ) (2 * (t : ℤ) - 3), (a + (k : ℚ)) := by
        simpa using h3
      rw [harg4] at h4
      rw [h2', h3', h4]
      exact interval_prod_swap (fun k => a + (k : ℚ)) 0 (2 * (j : ℤ) - 2 * (t : ℤ))
        ((j : ℤ) - 2) (2 * (t : ℤ) - 3) (by omega) (by omega) (by omega) (by omega)
    have hp3 : ∏ m ∈ Finset.Icc 2 (j + 1), (2 * a - (m : ℚ)) =
        ((2 * t - 1).factorial : ℚ) / ((2 * t - 1 - j).factorial : ℚ) := by
      have hbij : ∏ m ∈ Finset.Icc 2 (j + 1), (2 * a - (m : ℚ)) =
          descFact ((2 * t - 1 : ℕ) : ℚ) j := by
        unfold descFact
        refine Finset.prod_bij (fun m _ => m - 2) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
        · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_Icc] at hm1 hm2; omega
        · intro i hi
          simp only [Finset.mem_range] at hi
          exact ⟨i + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; dsimp only [a]; ring
      rw [hbij]
      have h2 := descFact_nat_add (2 * t - 1 - j) j
      rw [Nat.sub_add_cancel (by omega)] at h2
      exact h2
    have hcat := catalan_linear_comb j hj.1
    have hcat' : ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) =
        3 * ((j : ℚ) * (catalan j : ℚ) / (2 * (j : ℚ) - 1)) := by linarith
    have h4div : (4 : ℚ) ^ (2 * t - j - 1) = 2 * (2 : ℚ) ^ (4 * t - 3) / (4 : ℚ) ^ j := by
      have hne4 : (4 : ℚ) ^ j ≠ 0 := by positivity
      rw [eq_div_iff hne4, ← pow_add, show (2 * t - j - 1) + j = 2 * t - 1 by omega,
        show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul,
        show 2 * (2 * t - 1) = (4 * t - 3) + 1 by omega, pow_succ]
      ring
    have hne4 : (4 : ℚ) ^ j ≠ 0 := by positivity
    have hne2j : 2 * (j : ℚ) - 1 ≠ 0 := by
      have : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj.1
      linarith
    have hne_f : ((2 * t - 1 - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Ring_choose_eq_descFact_div, hp3, hcat', h4div, pow_succ (-1 : ℚ) j]
    dsimp only [pref]
    calc
      (-1 : ℚ) ^ j * -1 * (2 * (2 : ℚ) ^ (4 * t - 3) / (4 : ℚ) ^ j) *
          (3 * ((j : ℚ) * (catalan j : ℚ) / (2 * (j : ℚ) - 1))) / 2 *
          X1 a j *
          descFact (a - (2 * (j : ℚ) + 1)) (2 * (2 * t) - 2 * j - 2) *
          (∏ s ∈ Finset.range (j - 1), (a + (s : ℚ))) *
          (((2 * t - 1).factorial : ℚ) / ((2 * t - 1 - j).factorial : ℚ))
          = -(3 * (2 : ℚ) ^ (4 * t - 3) * ((2 * t - 1).factorial : ℚ)) *
            ((-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 a j /
              ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1))) *
            (descFact (a - (2 * (j : ℚ) + 1)) (2 * (2 * t) - 2 * j - 2) *
              (∏ s ∈ Finset.range (j - 1), (a + (s : ℚ)))) /
            ((2 * t - 1 - j).factorial : ℚ) := by
            field_simp [hne4, hne2j, hne_f]
      _ = -(3 * (2 : ℚ) ^ (4 * t - 3) * ((2 * t - 1).factorial : ℚ)) *
            ((-1 : ℚ) ^ j * (j : ℚ) * (catalan j : ℚ) * X1 a j /
              ((4 : ℚ) ^ j * (2 * (j : ℚ) - 1))) *
            (ascFact a (2 * t - 2) * descFact ((t : ℚ) + (j : ℚ) - 3 / 2) (2 * t - 1 - j)) /
            ((2 * t - 1 - j).factorial : ℚ) := by rw [hprod12]
      _ = _ := by field_simp [hne4, hne2j, hne_f]
  rw [hlead, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_add, add_comm]
  rw [lemma3_half_int t ht, G_tilde_eval_half_base t ht, e_res_base t ht]
  -- Simplify `((2*t - 1)! * Ring.choose (-1/2) t)` in terms of `oddDoubleFact t ^ 2`
  have hcb_odd : ((2 * t - 1).factorial : ℚ) * (2 * (t : ℚ)) * Ring.choose (-1 / 2 : ℚ) t =
      (-1 : ℚ) ^ t * oddDoubleFact t * oddDoubleFact t := by
    rw [choose_neg_half t]
    have h2t_fac : ((2 * t - 1).factorial : ℚ) * (2 * (t : ℚ)) = ((2 * t).factorial : ℚ) := by
      conv_rhs => rw [show 2 * t = (2 * t - 1) + 1 by omega, Nat.factorial_succ]
      push_cast; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hcb_fac : ((Nat.centralBinom t : ℕ) : ℚ) * (t.factorial : ℚ) * (t.factorial : ℚ) =
        ((2 * t).factorial : ℚ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (show t ≤ 2 * t by omega)
      rw [show 2 * t - t = t by omega] at hnat
      exact_mod_cast hnat
    have hodd := oddDoubleFact_mul_two_pow_factorial t
    have hne_4t : (4 : ℚ) ^ t ≠ 0 := by positivity
    have hne_tf : (t.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    have h4 : (4 : ℚ) ^ t = (2 : ℚ) ^ t * (2 : ℚ) ^ t := by rw [← mul_pow]; norm_num
    rw [h2t_fac]
    apply mul_left_cancel₀ (mul_ne_zero hne_tf hne_tf)
    rw [mul_assoc, mul_comm ((2 * t).factorial : ℚ), ← mul_assoc]
    calc
      ((t.factorial : ℚ) * (t.factorial : ℚ)) *
          (((-1 : ℚ) ^ t * ((Nat.centralBinom t : ℕ) : ℚ) / (4 : ℚ) ^ t) * ((2 * t).factorial : ℚ))
          = (-1 : ℚ) ^ t * (((Nat.centralBinom t : ℕ) : ℚ) * (t.factorial : ℚ) * (t.factorial : ℚ)) *
            ((2 * t).factorial : ℚ) / (4 : ℚ) ^ t := by ring
      _ = (-1 : ℚ) ^ t * ((2 * t).factorial : ℚ) * ((2 * t).factorial : ℚ) / (4 : ℚ) ^ t := by
            rw [hcb_fac]
      _ = (-1 : ℚ) ^ t * (oddDoubleFact t * ((2 : ℚ) ^ t * (t.factorial : ℚ))) *
            (oddDoubleFact t * ((2 : ℚ) ^ t * (t.factorial : ℚ))) /
            ((2 : ℚ) ^ t * (2 : ℚ) ^ t) := by rw [← hodd, h4]
      _ = ((t.factorial : ℚ) * (t.factorial : ℚ)) *
            ((-1 : ℚ) ^ t * oddDoubleFact t * oddDoubleFact t) := by
            have hne_2t : (2 : ℚ) ^ t ≠ 0 := by positivity
            field_simp [hne_2t]
  have hpow_match : (2 : ℚ) ^ (4 * t - 3) * 4 = (2 : ℚ) ^ (2 * t - 1) * (4 : ℚ) ^ t := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; omega
  have hpref_fac :
      (3 * ((t : ℚ) + 1 / 2) - 1) * (3 * (2 * (t : ℚ)) - 1) *
          (((t : ℚ) + 1 / 2) - 2 * (t : ℚ)) =
      -(2 / 3 : ℚ) * (3 * (t : ℚ) - 3 / 2) * (3 * (t : ℚ) - 1 / 2) * (3 * (t : ℚ) + 1 / 2) := by
    ring
  dsimp only [pref, a]
  push_cast
  rw [hpref_fac, oddDoubleFact_succ t, pow_succ (-1 : ℚ) t]
  calc
    (-(2 / 3 : ℚ) * (3 * (t : ℚ) - 3 / 2) * (3 * (t : ℚ) - 1 / 2) * (3 * (t : ℚ) + 1 / 2)) *
        (-(3 * (2 : ℚ) ^ (4 * t - 3) * ((2 * t - 1).factorial : ℚ) *
            ascFact ((t : ℚ) + 1 / 2) (2 * t - 2)) *
          (-12 * (t : ℚ) * (2 * (t : ℚ) + 1) * Ring.choose (-1 / 2 : ℚ) t))
        = -3 * ((2 : ℚ) ^ (4 * t - 3) * 4) * (2 * (t : ℚ) + 1) *
          (((2 * t - 1).factorial : ℚ) * (2 * (t : ℚ)) * Ring.choose (-1 / 2 : ℚ) t) *
          ascFact ((t : ℚ) + 1 / 2) (2 * t - 2) * (3 * (t : ℚ) - 3 / 2) * (3 * (t : ℚ) - 1 / 2) *
          (3 * (t : ℚ) + 1 / 2) := by ring
    _ = -3 * ((2 : ℚ) ^ (2 * t - 1) * (4 : ℚ) ^ t) * (2 * (t : ℚ) + 1) *
          ((-1 : ℚ) ^ t * oddDoubleFact t * oddDoubleFact t) *
          ascFact ((t : ℚ) + 1 / 2) (2 * t - 2) * (3 * (t : ℚ) - 3 / 2) * (3 * (t : ℚ) - 1 / 2) *
          (3 * (t : ℚ) + 1 / 2) := by rw [hpow_match, hcb_odd]
    _ = _ := by ring

private lemma P_poly_eval_half_step (b t : ℕ) (ht : 1 ≤ t) (hbt : 2 * t ≤ b) :
    (P_poly (b + 1)).eval ((t : ℚ) + 1 / 2) =
      4 * (((t : ℚ) + 1 / 2) - 2 * (b : ℚ) + 1) * (((t : ℚ) + 1 / 2) - 2 * (b : ℚ)) *
        (P_poly b).eval ((t : ℚ) + 1 / 2) := by
  set a : ℚ := (t : ℚ) + 1 / 2
  rw [P_poly_eval_expand (b + 1) a, P_poly_eval_expand b a]
  have hIcc : Finset.Icc 1 (b + 1 - 1) = insert b (Finset.Icc 1 (b - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : b ∉ Finset.Icc 1 (b - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnot]
  have hnew0 : ∏ m ∈ Finset.Icc 2 (b + 1), (2 * a - (m : ℚ)) = 0 :=
    Finset.prod_eq_zero (i := 2 * t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (by dsimp only [a]; push_cast; ring)
  rw [hnew0, mul_zero, zero_add]
  conv_rhs => rw [mul_add, Finset.mul_sum]
  congr 1
  · have hp : (2 : ℚ) ^ (2 * (b + 1) - 1) = 4 * (2 : ℚ) ^ (2 * b - 1) := by
      conv_lhs => rw [show 2 * (b + 1) - 1 = (2 * b - 1) + 2 by omega, pow_add]
      norm_num; ring
    have hd : descFact (a - 1) (2 * (b + 1) - 2) =
        descFact (a - 1) (2 * b - 2) * (a - 2 * (b : ℚ) + 1) * (a - 2 * (b : ℚ)) := by
      rw [show 2 * (b + 1) - 2 = (2 * b - 2) + 2 by omega, descFact_add]
      simp only [descFact, Finset.prod_range_succ, Finset.prod_range_zero]
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hp, hd]; ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    have hp : (4 : ℚ) ^ (b + 1 - j - 1) = 4 * (4 : ℚ) ^ (b - j - 1) := by
      conv_lhs => rw [show b + 1 - j - 1 = (b - j - 1) + 1 by omega, pow_succ]
      ring
    have hd : descFact (a - (2 * (j : ℚ) + 1)) (2 * (b + 1) - 2 * j - 2) =
        descFact (a - (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) *
          (a - 2 * (b : ℚ) + 1) * (a - 2 * (b : ℚ)) := by
      rw [show 2 * (b + 1) - 2 * j - 2 = (2 * b - 2 * j - 2) + 2 by omega, descFact_add]
      simp only [descFact, Finset.prod_range_succ, Finset.prod_range_zero]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hp, hd]; ring

private lemma e_res_step_identity (t n : ℕ) (ht : 1 ≤ t) :
    (e_res (2 * t + n + 1) t : ℚ) *
        (3 * ((2 * t + n : ℕ) : ℚ) - 1) * (((t : ℚ) + 1 / 2) - ((2 * t + n : ℕ) : ℚ)) *
        (((t : ℚ) + 1 / 2) + ((2 * t + n : ℕ) : ℚ) + 1) *
        (2 * ((t : ℚ) + 1 / 2) - ((2 * t + n : ℕ) : ℚ) - 2) =
      (e_res (2 * t + n) t : ℚ) *
        (3 * ((2 * t + n + 1 : ℕ) : ℚ) - 1) * (((t : ℚ) + 1 / 2) - ((2 * t + n + 1 : ℕ) : ℚ)) *
        (4 * (((t : ℚ) + 1 / 2) - 2 * ((2 * t + n : ℕ) : ℚ) + 1) *
          (((t : ℚ) + 1 / 2) - 2 * ((2 * t + n : ℕ) : ℚ))) := by
  rw [e_res_cast (2 * t + n + 1) t ht, e_res_cast (2 * t + n) t ht]
  simp only [show 2 * t + n + 1 - 2 * t = n + 1 by omega, show 2 * t + n - 2 * t = n by omega]
  set h : ℚ := 3 * (t : ℚ) - 3 / 2
  have hmb_n := ascFact_mul_mixedBinom h n
  have hmb_s := ascFact_mul_mixedBinom h (n + 1)
  have harg_n : h - 1 + 2 * (n : ℚ) = 3 * (t : ℚ) + 2 * (n : ℚ) - 5 / 2 := by dsimp only [h]; ring
  have harg_s : h - 1 + 2 * ((n + 1 : ℕ) : ℚ) = 3 * (t : ℚ) + 2 * ((n + 1 : ℕ) : ℚ) - 5 / 2 := by
    dsimp only [h]; push_cast; ring
  rw [harg_n] at hmb_n
  rw [harg_s] at hmb_s
  have hasc_pos : ∀ k : ℕ, ascFact h k ≠ 0 := by
    intro k
    unfold ascFact
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    have htq : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
    have hiq : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
    dsimp only [h]; linarith
  have hne_asc : ascFact h (n + 1 + 3) ≠ 0 := hasc_pos (n + 1 + 3)
  have hne_fac : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_asc_n : ascFact h (n + 3) ≠ 0 := hasc_pos (n + 3)
  have hne_fac_n : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmb_s_div : mixedBinom (3 * (t : ℚ) + 2 * ((n + 1 : ℕ) : ℚ) - 5 / 2) (n + 1) =
      ascFact h (2 * (n + 1)) * (h + 2) * (h + 3 * ((n + 1 : ℕ) : ℚ)) *
        (2 * h + 3 * ((n + 1 : ℕ) : ℚ) + 2) / (ascFact h (n + 1 + 3) * ((n + 1).factorial : ℚ)) := by
    rw [eq_div_iff (mul_ne_zero hne_asc hne_fac)]; linarith
  have hmb_n_div : mixedBinom (3 * (t : ℚ) + 2 * (n : ℚ) - 5 / 2) n =
      ascFact h (2 * n) * (h + 2) * (h + 3 * (n : ℚ)) *
        (2 * h + 3 * (n : ℚ) + 2) / (ascFact h (n + 3) * (n.factorial : ℚ)) := by
    rw [eq_div_iff (mul_ne_zero hne_asc_n hne_fac_n)]; linarith
  have hasc_2s : ascFact h (2 * (n + 1)) =
      ascFact h (2 * n) * (h + 2 * (n : ℚ)) * (h + 2 * (n : ℚ) + 1) := by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, ascFact_add]
    simp only [ascFact, Finset.prod_range_succ, Finset.prod_range_zero]; push_cast; ring
  have hasc_s3 : ascFact h (n + 1 + 3) = ascFact h (n + 3) * (h + (n : ℚ) + 3) := by
    rw [show n + 1 + 3 = (n + 3) + 1 by omega, ascFact_succ]; push_cast; ring
  have hfac_s : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hne_hn3 : h + (n : ℚ) + 3 ≠ 0 := by
    have htq : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
    have hnq : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    dsimp only [h]; linarith
  have hne_n1 : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [hmb_s_div, hmb_n_div, hasc_2s, hasc_s3, hfac_s,
    show t + 1 + (n + 1) = (t + 1 + n) + 1 by omega, pow_succ (-1 : ℚ), pow_succ (4 : ℚ)]
  field_simp [hne_asc_n, hne_fac_n, hne_hn3, hne_n1]
  dsimp only [h]; push_cast; ring

/-- **Positive half-integer pole evaluation (eq. 15)**: for all `t ≥ 1` and `b ≥ 2 * t`,
`(3(t + 1/2) - 1)(3b - 1)(t + 1/2 - b) P_b(t + 1/2) = 3 e_t(b) G_tilde(b, t)(t + 1/2)`. -/
theorem P_poly_eval_half_int (b t : ℕ) (ht : 1 ≤ t) (hbt : 2 * t ≤ b) :
    (3 * ((t : ℚ) + 1 / 2) - 1) * (3 * (b : ℚ) - 1) * (((t : ℚ) + 1 / 2) - (b : ℚ)) *
        (P_poly b).eval ((t : ℚ) + 1 / 2) =
      3 * (e_res b t : ℚ) * (G_tilde b t).eval ((t : ℚ) + 1 / 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, b = 2 * t + n := ⟨b - 2 * t, by omega⟩
  clear hbt
  induction n with
  | zero =>
    simpa using P_poly_eval_half_base t ht
  | succ n ih =>
    rw [show 2 * t + (n + 1) = (2 * t + n) + 1 by omega]
    set m := 2 * t + n
    have hm : 2 * t ≤ m := by omega
    set a : ℚ := (t : ℚ) + 1 / 2
    rw [P_poly_eval_half_step m t ht hm, G_tilde_succ_eval m t hm a]
    have hne1 : 3 * (m : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 2 ≤ m)
      linarith
    have hne2 : a - (m : ℚ) ≠ 0 := by
      have : (2 : ℚ) * (t : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
      have : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
      dsimp only [a]; linarith
    apply mul_left_cancel₀ (mul_ne_zero hne1 hne2)
    have hstep := e_res_step_identity t n ht
    change (e_res (m + 1) t : ℚ) * (3 * (m : ℚ) - 1) * (a - (m : ℚ)) *
        (a + (m : ℚ) + 1) * (2 * a - (m : ℚ) - 2) =
      (e_res m t : ℚ) * (3 * ((m + 1 : ℕ) : ℚ) - 1) * (a - ((m + 1 : ℕ) : ℚ)) *
        (4 * (a - 2 * (m : ℚ) + 1) * (a - 2 * (m : ℚ))) at hstep
    calc
      (3 * (m : ℚ) - 1) * (a - (m : ℚ)) *
          ((3 * a - 1) * (3 * ((m + 1 : ℕ) : ℚ) - 1) * (a - ((m + 1 : ℕ) : ℚ)) *
            (4 * (a - 2 * (m : ℚ) + 1) * (a - 2 * (m : ℚ)) * (P_poly m).eval a))
          = ((3 * ((m + 1 : ℕ) : ℚ) - 1) * (a - ((m + 1 : ℕ) : ℚ)) *
              (4 * (a - 2 * (m : ℚ) + 1) * (a - 2 * (m : ℚ)))) *
            ((3 * a - 1) * (3 * (m : ℚ) - 1) * (a - (m : ℚ)) * (P_poly m).eval a) := by ring
      _ = ((3 * ((m + 1 : ℕ) : ℚ) - 1) * (a - ((m + 1 : ℕ) : ℚ)) *
              (4 * (a - 2 * (m : ℚ) + 1) * (a - 2 * (m : ℚ)))) *
            (3 * (e_res m t : ℚ) * (G_tilde m t).eval a) := by rw [ih]
      _ = 3 * ((e_res m t : ℚ) * (3 * ((m + 1 : ℕ) : ℚ) - 1) * (a - ((m + 1 : ℕ) : ℚ)) *
            (4 * (a - 2 * (m : ℚ) + 1) * (a - 2 * (m : ℚ)))) * (G_tilde m t).eval a := by ring
      _ = 3 * ((e_res (m + 1) t : ℚ) * (3 * (m : ℚ) - 1) * (a - (m : ℚ)) *
            (a + (m : ℚ) + 1) * (2 * a - (m : ℚ) - 2)) * (G_tilde m t).eval a := by rw [← hstep]
      _ = (3 * (m : ℚ) - 1) * (a - (m : ℚ)) *
            (3 * (e_res (m + 1) t : ℚ) *
              ((a + (m : ℚ) + 1) * (2 * a - (m : ℚ) - 2) * (G_tilde m t).eval a)) := by ring

end BerestyckiRomik
