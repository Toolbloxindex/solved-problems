module

public import ReaddyModuli.ExplicitK2
public import Mathlib.Tactic

@[expose] public section

namespace ReaddyModuli

open Finset PowerSeries MvPolynomial

/-! ## Section 1: Pole-Line Non-Divisibility and Complete Disproof of Conjecture 4.1 -/

/-- Theorem 2(b): Non-divisibility of `R_k(s, t)` by all `⌊3k/2⌋ - 1` simple pole lines
    `s = i` (`⌈k/2⌉ ≤ i < k`) and `t = j` (`1 ≤ j < k`) for every `k ≥ 2`. -/
theorem R_poly_not_dvd_pole_lines (k : ℕ) (_hk : 2 ≤ k) :
    (∀ i : ℕ, (k + 1) / 2 ≤ i → i < k →
      ¬ (MvPolynomial.X 0 - MvPolynomial.C (i : ℚ)) ∣ R_poly k) ∧
    (∀ j : ℕ, 1 ≤ j → j < k →
      ¬ (MvPolynomial.X 1 - MvPolynomial.C (j : ℚ)) ∣ R_poly k) := by
  constructor
  · intro i hi_lo _hi_hi hdvd
    rcases hdvd with ⟨P, hP⟩
    have h0 : evalS (i : ℚ) (R_poly k) = 0 := by
      rw [hP, map_mul]
      have hl : evalS (i : ℚ) (MvPolynomial.X 0 - MvPolynomial.C (i : ℚ)) = 0 := by
        unfold evalS; simp
      rw [hl, zero_mul]
    have hcoeff : (coeffT (2 * k) (R_poly k)).eval (i : ℚ) = 0 := by
      rw [← coeff_evalS_eq_eval_coeffT, h0, Polynomial.coeff_zero]
    have hpos : 0 < (coeffT (2 * k) (R_poly k)).eval (i : ℚ) :=
      (R_poly_coeffT_2k_pos k i hi_lo).2
    linarith
  · intro j hj_lo _hj_hi hdvd
    rcases hdvd with ⟨P, hP⟩
    have h0 : evalT (j : ℚ) (R_poly k) = 0 := by
      rw [hP, map_mul]
      have hl : evalT (j : ℚ) (MvPolynomial.X 1 - MvPolynomial.C (j : ℚ)) = 0 := by
        unfold evalT; simp
      rw [hl, zero_mul]
    have hcoeff : (coeffS (2 * k) (R_poly k)).eval (j : ℚ) = 0 := by
      rw [← coeff_evalT_eq_eval_coeffS, h0, Polynomial.coeff_zero]
    rw [R_poly_coeffS_2k k, Polynomial.eval_monomial] at hcoeff
    have hpos : 0 < ((10 : ℚ) ^ k / ((3 : ℚ) ^ k * (k.factorial : ℚ))) * (j : ℚ) ^ k := by
      have hjpos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (by omega : 0 < j)
      positivity
    linarith

private theorem descFactorial_mul_sub_factorial (n k : ℕ) (hk : k ≤ n) :
    n.descFactorial k * (n - k).factorial = n.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hfac : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
      conv_lhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub]
    calc
      (n - k) * n.descFactorial k * (n - (k + 1)).factorial
        = n.descFactorial k * ((n - k) * (n - (k + 1)).factorial) := by ring
      _ = n.descFactorial k * (n - k).factorial := by rw [hfac]
      _ = n.factorial := ih (by omega)

private theorem eval_descPochhammer_nat (n k : ℕ) :
    (descPochhammer ℚ k).eval (n : ℚ) = (n.descFactorial k : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, Nat.descFactorial_succ]
    by_cases hkn : k ≤ n
    · rw [Nat.cast_mul, Nat.cast_sub hkn]; ring
    · have hgt : n < k := by omega
      have h0 : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hgt
      have h1 : n - k = 0 := by omega
      simp [h0, h1]

private theorem readdyScale_eq_unshiftedScale (k s t : ℕ) (hs : k ≤ s) (ht : k ≤ t) :
    readdyScale k s t =
      unshiftedScale k s t *
        ((2 : ℚ) ^ k * (s.descFactorial k : ℚ) * (t.descFactorial k : ℚ)) := by
  unfold readdyScale unshiftedScale
  have h2s : (2 : ℚ) ^ s = (2 : ℚ) ^ k * (2 : ℚ) ^ (s - k) := by
    rw [← pow_add, Nat.add_sub_of_le hs]
  have hfs : (s.factorial : ℚ) = (s.descFactorial k : ℚ) * ((s - k).factorial : ℚ) := by
    exact_mod_cast (descFactorial_mul_sub_factorial s k hs).symm
  have hft : (t.factorial : ℚ) = (t.descFactorial k : ℚ) * ((t - k).factorial : ℚ) := by
    exact_mod_cast (descFactorial_mul_sub_factorial t k ht).symm
  have hds_ne : (s.descFactorial k : ℚ) ≠ 0 := by
    have : 0 < s.descFactorial k := Nat.descFactorial_pos.mpr hs
    positivity
  have hdt_ne : (t.descFactorial k : ℚ) ≠ 0 := by
    have : 0 < t.descFactorial k := Nat.descFactorial_pos.mpr ht
    positivity
  have h2k_ne : (2 : ℚ) ^ k ≠ 0 := by positivity
  have h2sk_ne : (2 : ℚ) ^ (s - k) ≠ 0 := by positivity
  have hfsk_ne : ((s - k).factorial : ℚ) ≠ 0 := by positivity
  have hftk_ne : ((t - k).factorial : ℚ) ≠ 0 := by positivity
  rw [h2s, hfs, hft]
  field_simp [hds_ne, hdt_ne, h2k_ne, h2sk_ne, hfsk_ne, hftk_ne]

private theorem linear_dvd_fallingMv (v : Fin 2) (k j : ℕ) (hj : j < k) :
    (MvPolynomial.X v - MvPolynomial.C (j : ℚ)) ∣ fallingMv v k := by
  induction k with
  | zero => omega
  | succ m ih =>
    have hstep : fallingMv v (m + 1) =
        fallingMv v m * (MvPolynomial.X v - MvPolynomial.C (m : ℚ)) := by
      unfold fallingMv
      rw [descPochhammer_succ_right, map_mul, map_sub, Polynomial.aeval_X, map_natCast,
        map_natCast]
    rw [hstep]
    by_cases hjm : j = m
    · subst hjm; exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (ih (by omega)) _

private theorem unshiftedScale_ne_zero (k s t : ℕ) (ht : 1 ≤ t) :
    unshiftedScale k s t ≠ 0 := by
  unfold unshiftedScale
  have ht0 : (t : ℚ) ≠ 0 := by positivity
  have hnum : ((-1 : ℚ) ^ s) * ((t : ℚ) ^ ((2 * s + 2 * t : ℤ) - 2 * k - 2)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero s (by norm_num)) (zpow_ne_zero _ ht0)
  have hden : ((2 : ℚ) ^ s) * (s.factorial : ℚ) * (t.factorial : ℚ) ≠ 0 := by positivity
  exact div_ne_zero hnum hden

/-- Complete disproof of Readdy's Conjecture 4.1 (even without degree bound) for all `k ≥ 2`. -/
theorem disproof_readdy_conjecture (k : ℕ) (hk : 2 ≤ k) :
    ¬ ReaddyConjectureAnyDeg k := by
  rintro ⟨Q, hQ⟩
  have hpoly :
      MvPolynomial.C ((2 : ℚ) ^ k) * fallingMv 0 k * fallingMv 1 k * Q - R_poly k = 0 := by
    apply mvPoly_eq_zero_of_vanish_grid k (max k 1)
    intro s t hs ht
    have hmem : (s, t) ∈ Lambda k := ⟨hs, ht⟩
    have ht1 : 1 ≤ t := le_trans (le_max_right k 1) ht
    have htk : k ≤ t := le_trans (le_max_left k 1) ht
    have h2s : k ≤ 2 * s := by omega
    have heq := (hQ s t hmem).unique (R_poly_hasExpPolyCoeff k s t ht1 h2s)
    rw [readdyScale_eq_unshiftedScale k s t hs htk, mul_assoc] at heq
    have hcancel := mul_left_cancel₀ (unshiftedScale_ne_zero k s t ht1) heq
    have heval_lhs :
        evalNat (MvPolynomial.C ((2 : ℚ) ^ k) * fallingMv 0 k * fallingMv 1 k * Q) s t =
          (2 : ℚ) ^ k * (s.descFactorial k : ℚ) * (t.descFactorial k : ℚ) * evalNat Q s t := by
      unfold evalNat
      rw [map_mul, map_mul, map_mul, MvPolynomial.eval_C]
      have h0 : MvPolynomial.eval ![((s : ℚ)), ((t : ℚ))] (fallingMv 0 k) = (s.descFactorial k : ℚ) := by
        simpa [evalNat] using (evalNat_fallingMv 0 k s t).trans (eval_descPochhammer_nat s k)
      have h1 : MvPolynomial.eval ![((s : ℚ)), ((t : ℚ))] (fallingMv 1 k) = (t.descFactorial k : ℚ) := by
        simpa [evalNat] using (evalNat_fallingMv 1 k s t).trans (eval_descPochhammer_nat t k)
      rw [h0, h1]
    unfold evalNat
    rw [map_sub]
    change evalNat (MvPolynomial.C ((2 : ℚ) ^ k) * fallingMv 0 k * fallingMv 1 k * Q) s t -
      evalNat (R_poly k) s t = 0
    rw [heval_lhs, hcancel, sub_self]
  have hR_eq : R_poly k = MvPolynomial.C ((2 : ℚ) ^ k) * fallingMv 0 k * fallingMv 1 k * Q :=
    (sub_eq_zero.mp hpoly).symm
  have hdvd_f1 : (MvPolynomial.X 1 - MvPolynomial.C (1 : ℚ)) ∣ fallingMv 1 k := by
    simpa using linear_dvd_fallingMv 1 k 1 (by omega)
  have hdvd_R : (MvPolynomial.X 1 - MvPolynomial.C (1 : ℚ)) ∣ R_poly k := by
    rw [hR_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd_f1 _) Q
  exact (R_poly_not_dvd_pole_lines k hk).2 1 le_rfl (by omega) hdvd_R

/-! ## Section 2: Positive Cases `k = 0, 1` and Exact Polynomiality Dichotomy -/

/-- Readdy Theorem 2.7: Conjecture 4.1 holds at `k = 0` with `Q_0(s, t) = 1`. -/
theorem readdy_conjecture_at_zero : ReaddyConjectureAt 0 := by
  refine ⟨1, by simp, ?_⟩
  intro s t hmem
  have ht1 : 1 ≤ t := le_trans (le_max_right 0 1) hmem.2
  have hbase := R_poly_hasExpPolyCoeff 0 s t ht1 (Nat.zero_le _)
  have hEq : unshiftedScale 0 s t * evalNat (R_poly 0) s t =
      readdyScale 0 s t * evalNat 1 s t := by
    rw [R_poly_zero_closed]
    unfold unshiftedScale readdyScale evalNat
    simp
  rwa [hEq] at hbase

/-- Readdy Theorem 2.9: Conjecture 4.1 holds at `k = 1` with `Q_1(s, t) = (5 s + 9 t - 8) / 3`. -/
theorem readdy_conjecture_at_one : ReaddyConjectureAt 1 := by
  let Q1 : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.C (1 / 3 : ℚ) *
      (MvPolynomial.C (5 : ℚ) * MvPolynomial.X 0 + MvPolynomial.C (9 : ℚ) * MvPolynomial.X 1 -
        MvPolynomial.C (8 : ℚ))
  refine ⟨Q1, ?_, ?_⟩
  · have hdeg : Q1.totalDegree ≤ 1 := by
      dsimp only [Q1]
      have h5 : (MvPolynomial.C (5 : ℚ) * MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
      have h9 : (MvPolynomial.C (9 : ℚ) * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
      have h8 : (MvPolynomial.C (8 : ℚ) : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 := by
        rw [MvPolynomial.totalDegree_C]; omega
      have hlin : (MvPolynomial.C (5 : ℚ) * MvPolynomial.X 0 +
          MvPolynomial.C (9 : ℚ) * MvPolynomial.X 1 -
          MvPolynomial.C (8 : ℚ) : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_sub _ _).trans
          (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le h5 h9)) h8)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hlin)
    exact hdeg
  · intro s t hmem
    have hs1 : 1 ≤ s := hmem.1
    have ht1 : 1 ≤ t := le_trans (le_max_right 1 1) hmem.2
    have hbase := R_poly_hasExpPolyCoeff 1 s t ht1 (by omega)
    have hEq : unshiftedScale 1 s t * evalNat (R_poly 1) s t =
        readdyScale 1 s t * evalNat Q1 s t := by
      rw [readdyScale_eq_unshiftedScale 1 s t hs1 ht1, R_poly_one_closed]
      dsimp only [Q1]
      unfold evalNat
      simp only [map_mul, map_add, map_sub, map_ofNat, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, Nat.descFactorial_one]
      ring
    rwa [hEq] at hbase

/-- Theorem 2(a) part 1: Exact polynomiality dichotomy without degree restriction
    (`ReaddyConjectureAnyDeg k ↔ k = 0 ∨ k = 1`). -/
theorem readdy_conjecture_dichotomy (k : ℕ) :
    ReaddyConjectureAnyDeg k ↔ k = 0 ∨ k = 1 := by
  constructor
  · intro h
    by_contra hne
    have hk2 : 2 ≤ k := by omega
    exact disproof_readdy_conjecture k hk2 h
  · rintro (rfl | rfl)
    · rcases readdy_conjecture_at_zero with ⟨Q, _, hQ⟩
      exact ⟨Q, hQ⟩
    · rcases readdy_conjecture_at_one with ⟨Q, _, hQ⟩
      exact ⟨Q, hQ⟩

/-- Theorem 2(a) part 2: Exact polynomiality dichotomy for verbatim Conjecture 4.1
    (`ReaddyConjectureAt k ↔ k = 0 ∨ k = 1`). -/
theorem readdy_conjecture_iff (k : ℕ) :
    ReaddyConjectureAt k ↔ k = 0 ∨ k = 1 := by
  constructor
  · intro ⟨Q, _, hQ⟩
    exact (readdy_conjecture_dichotomy k).mp ⟨Q, hQ⟩
  · rintro (rfl | rfl)
    · exact readdy_conjecture_at_zero
    · exact readdy_conjecture_at_one

/-! ## Section 3: Concrete Non-Vacuity and Table 1 / Table 2 Verification Controls -/

/-- Total cohomology dimension `σ_n = ∑_{i=0}^n α(i, n - i) = dim H^*(Mbar_{0, n+3})`. -/
def sigma (n : ℕ) : ℚ :=
  ∑ i ∈ range (n + 1), alpha i (n - i)

/-- Symmetry `alpha i j = alpha j i` of Keel's recursion (Poincare duality on `Mbar_{0, n}`). -/
theorem alpha_symm (i j : ℕ) : alpha i j = alpha j i := by
  induction h : i + j using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    match i, j with
    | 0, j => simp [alpha_zero_left, alpha_zero_right]
    | i + 1, 0 => simp [alpha_zero_left, alpha_zero_right]
    | i + 1, j + 1 =>
      rw [alpha_succ_succ, alpha_succ_succ]
      have h1 : alpha (i + 1) j = alpha j (i + 1) := ih (i + 1 + j) (by omega) (i + 1) j rfl
      have h2 : alpha i (j + 1) = alpha (j + 1) i := ih (i + (j + 1)) (by omega) i (j + 1) rfl
      rw [h1, h2]
      have hsum :
          (∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1),
              ((Nat.choose (i + j + 4) (p + q + 2) : ℚ) * alpha p q * alpha (i - p) (j - q))) =
          (∑ q ∈ range (j + 1), ∑ p ∈ range (i + 1),
              ((Nat.choose (j + i + 4) (q + p + 2) : ℚ) * alpha q p * alpha (j - q) (i - p))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_range] at hp hq
        have hpq : alpha p q = alpha q p := ih (p + q) (by omega) p q rfl
        have hrem : alpha (i - p) (j - q) = alpha (j - q) (i - p) :=
          ih ((i - p) + (j - q)) (by omega) (i - p) (j - q) rfl
        rw [hpq, hrem, show i + j + 4 = j + i + 4 by omega, show p + q + 2 = q + p + 2 by omega]
      rw [hsum]
      ring

private theorem alpha_1_1 : alpha 1 1 = 5 := by
  rw [alpha_succ_succ]; simp; norm_num [Nat.choose]

private theorem alpha_1_2 : alpha 1 2 = 16 := by
  rw [alpha_succ_succ]; simp [Finset.sum_range_succ, alpha_1_1]; norm_num [Nat.choose]

private theorem alpha_2_1 : alpha 2 1 = 16 := by
  rw [alpha_symm, alpha_1_2]

private theorem alpha_1_3 : alpha 1 3 = 42 := by
  rw [alpha_succ_succ]; simp [Finset.sum_range_succ, alpha_1_2]; norm_num [Nat.choose]

private theorem alpha_3_1 : alpha 3 1 = 42 := by
  rw [alpha_symm, alpha_1_3]

private theorem alpha_2_2 : alpha 2 2 = 127 := by
  rw [alpha_succ_succ]
  simp [Finset.sum_range_succ, alpha_1_1, alpha_1_2, alpha_2_1]
  norm_num [Nat.choose]

private theorem alpha_1_4 : alpha 1 4 = 99 := by
  rw [alpha_succ_succ]; simp [Finset.sum_range_succ, alpha_1_3]; norm_num [Nat.choose]

private theorem alpha_4_1 : alpha 4 1 = 99 := by
  rw [alpha_symm, alpha_1_4]

private theorem alpha_2_3 : alpha 2 3 = 715 := by
  rw [alpha_succ_succ]
  simp [Finset.sum_range_succ, alpha_1_1, alpha_1_2, alpha_1_3, alpha_2_2]
  norm_num [Nat.choose]

private theorem alpha_3_2 : alpha 3 2 = 715 := by
  rw [alpha_symm, alpha_2_3]

private theorem alpha_1_5 : alpha 1 5 = 219 := by
  rw [alpha_succ_succ]; simp [Finset.sum_range_succ, alpha_1_4]; norm_num [Nat.choose]

private theorem alpha_5_1 : alpha 5 1 = 219 := by
  rw [alpha_symm, alpha_1_5]

private theorem alpha_2_4 : alpha 2 4 = 3292 := by
  rw [alpha_succ_succ]
  simp [Finset.sum_range_succ, alpha_1_1, alpha_1_2, alpha_1_3, alpha_1_4, alpha_2_3]
  norm_num [Nat.choose]

private theorem alpha_4_2 : alpha 4 2 = 3292 := by
  rw [alpha_symm, alpha_2_4]

private theorem alpha_3_3 : alpha 3 3 = 7723 := by
  rw [alpha_succ_succ]
  simp [Finset.sum_range_succ, alpha_1_1, alpha_1_2, alpha_2_1, alpha_2_2, alpha_2_3, alpha_3_2]
  norm_num [Nat.choose]

/-- Concrete Keel cohomology dimension checks (Paper Table 1): `σ_0, ..., σ_6`. -/
theorem sigma_0 : sigma 0 = 1 := by
  unfold sigma; simp

theorem sigma_1 : sigma 1 = 2 := by
  unfold sigma; simp [Finset.sum_range_succ]; norm_num

theorem sigma_2 : sigma 2 = 7 := by
  unfold sigma; simp [Finset.sum_range_succ, alpha_1_1]; norm_num

theorem sigma_3 : sigma 3 = 34 := by
  unfold sigma; simp [Finset.sum_range_succ, alpha_1_2, alpha_2_1]; norm_num

theorem sigma_4 : sigma 4 = 213 := by
  unfold sigma; simp [Finset.sum_range_succ, alpha_1_3, alpha_2_2, alpha_3_1]; norm_num

theorem sigma_5 : sigma 5 = 1630 := by
  unfold sigma
  simp [Finset.sum_range_succ, alpha_1_4, alpha_2_3, alpha_3_2, alpha_4_1]
  norm_num

theorem sigma_6 : sigma 6 = 14747 := by
  unfold sigma
  simp [Finset.sum_range_succ, alpha_1_5, alpha_2_4, alpha_3_3, alpha_4_2, alpha_5_1]
  norm_num

/-- Concrete `k = 2` rational pole witnesses along `t = 2` (Paper Table 2), linked directly to
    `HasExpPolyCoeff (fSeries (s + 1)) (2 * s - 2) 2`. -/
theorem Q2_witness_6_2 :
    HasExpPolyCoeff (fSeries 7) 10 2 (readdyScale 2 6 2 * (2758 / 15 : ℚ)) ∧
    5 ∣ (2758 / 15 : ℚ).den := by
  constructor
  · have h := Q2_line_t2 6 (by omega)
    have hval : ((50 * (6 : ℚ) ^ 2 + 197 * (6 : ℚ) + 288) / 18) + 11 / ((6 : ℚ) - 1) =
        2758 / 15 := by norm_num
    simpa [hval] using h
  · have hp := Q2_prime_pole_witness 5 (by norm_num) (by omega) (by omega) (by omega)
    dsimp only at hp
    have hval : ((50 * ((5 + 1 : ℕ) : ℚ) ^ 2 + 197 * ((5 + 1 : ℕ) : ℚ) + 288) / 18) +
        11 / (((5 + 1 : ℕ) : ℚ) - 1) = 2758 / 15 := by norm_num
    rwa [hval] at hp

theorem Q2_witness_8_2 :
    HasExpPolyCoeff (fSeries 9) 14 2 (readdyScale 2 8 2 * (5941 / 21 : ℚ)) ∧
    7 ∣ (5941 / 21 : ℚ).den := by
  constructor
  · have h := Q2_line_t2 8 (by omega)
    have hval : ((50 * (8 : ℚ) ^ 2 + 197 * (8 : ℚ) + 288) / 18) + 11 / ((8 : ℚ) - 1) =
        5941 / 21 := by norm_num
    simpa [hval] using h
  · have hp := Q2_prime_pole_witness 7 (by norm_num) (by omega) (by omega) (by omega)
    dsimp only at hp
    have hval : ((50 * ((7 + 1 : ℕ) : ℚ) ^ 2 + 197 * ((7 + 1 : ℕ) : ℚ) + 288) / 18) +
        11 / (((7 + 1 : ℕ) : ℚ) - 1) = 5941 / 21 := by norm_num
    rwa [hval] at hp

theorem Q2_witness_14_2 :
    HasExpPolyCoeff (fSeries 15) 26 2 (readdyScale 2 14 2 * (27866 / 39 : ℚ)) ∧
    13 ∣ (27866 / 39 : ℚ).den := by
  constructor
  · have h := Q2_line_t2 14 (by omega)
    have hval : ((50 * (14 : ℚ) ^ 2 + 197 * (14 : ℚ) + 288) / 18) + 11 / ((14 : ℚ) - 1) =
        27866 / 39 := by norm_num
    simpa [hval] using h
  · have hp := Q2_prime_pole_witness 13 (by norm_num) (by omega) (by omega) (by omega)
    dsimp only at hp
    have hval : ((50 * ((13 + 1 : ℕ) : ℚ) ^ 2 + 197 * ((13 + 1 : ℕ) : ℚ) + 288) / 18) +
        11 / (((13 + 1 : ℕ) : ℚ) - 1) = 27866 / 39 := by norm_num
    rwa [hval] at hp

theorem Q2_witness_18_2 :
    HasExpPolyCoeff (fSeries 19) 34 2 (readdyScale 2 18 2 * (18932 / 17 : ℚ)) ∧
    17 ∣ (18932 / 17 : ℚ).den := by
  constructor
  · have h := Q2_line_t2 18 (by omega)
    have hval : ((50 * (18 : ℚ) ^ 2 + 197 * (18 : ℚ) + 288) / 18) + 11 / ((18 : ℚ) - 1) =
        18932 / 17 := by norm_num
    simpa [hval] using h
  · have hp := Q2_prime_pole_witness 17 (by norm_num) (by omega) (by omega) (by omega)
    dsimp only at hp
    have hval : ((50 * ((17 + 1 : ℕ) : ℚ) ^ 2 + 197 * ((17 + 1 : ℕ) : ℚ) + 288) / 18) +
        11 / (((17 + 1 : ℕ) : ℚ) - 1) = 18932 / 17 := by norm_num
    rwa [hval] at hp

theorem Q2_witness_20_2 :
    HasExpPolyCoeff (fSeries 21) 38 2 (readdyScale 2 20 2 * (25585 / 19 : ℚ)) ∧
    19 ∣ (25585 / 19 : ℚ).den := by
  constructor
  · have h := Q2_line_t2 20 (by omega)
    have hval : ((50 * (20 : ℚ) ^ 2 + 197 * (20 : ℚ) + 288) / 18) + 11 / ((20 : ℚ) - 1) =
        25585 / 19 := by norm_num
    simpa [hval] using h
  · have hp := Q2_prime_pole_witness 19 (by norm_num) (by omega) (by omega) (by omega)
    dsimp only at hp
    have hval : ((50 * ((19 + 1 : ℕ) : ℚ) ^ 2 + 197 * ((19 + 1 : ℕ) : ℚ) + 288) / 18) +
        11 / (((19 + 1 : ℕ) : ℚ) - 1) = 25585 / 19 := by norm_num
    rwa [hval] at hp

/-- Non-vacuity of the conjecture index domain `Lambda k`. -/
theorem Lambda_nonempty (k : ℕ) : (Lambda k).Nonempty :=
  ⟨(k, max k 1), le_rfl, le_rfl⟩

/-- Uniqueness of exponential-polynomial coefficient extraction (direct consequence of
    `expPolyToPS_injective`). -/
theorem HasExpPolyCoeff_unique {f : PowerSeries ℚ} {m t : ℕ} {c₁ c₂ : ℚ}
    (h₁ : HasExpPolyCoeff f m t c₁) (h₂ : HasExpPolyCoeff f m t c₂) : c₁ = c₂ :=
  h₁.unique h₂

end ReaddyModuli
