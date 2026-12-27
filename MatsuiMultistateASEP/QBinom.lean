module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic

@[expose] public section

namespace MatsuiMultistateASEP

open Finset

/-!
# Symmetric `q`-Calculus, Lemmas 2.1 & 5.1, and Triangular `q`-Binomial Inversion

Defines singularity-free symmetric `q`-integers `qIntNat`, `qInt`, `q`-factorials `qFact`,
`q`-binomial coefficients `qBinom` and `qBinomInt`, the sign-rectified boundary functionals
`L_si` / `L_top`, and the simplicial extreme rays `extremeRay`. Proves Lemma 2.1 (Cauchy
`q`-binomial theorem, subset weight sum, alternating `q`-binomial vanishing) and Lemma 5.1
(exact triangular `q`-binomial inversion and top-row duality via formal power series).
-/

/-- Singularity-free symmetric `q`-integer `[n]_q` for `n : ℕ` and `q : ℝ`.
Automatically satisfies `[n]_1 = n`, `[n]_{q⁻¹} = [n]_q`, and `[n]_q > 0` for `q > 0, n ≥ 1`
with zero `0 / 0` case split at `q = 1`. -/
noncomputable def qIntNat (q : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, q ^ (2 * (j : ℤ) + 1 - (n : ℤ))

/-- Signed symmetric `q`-integer `[n]_q` for `n : ℤ`, matching `[0]_q = 0` and `[-n]_q = -[n]_q`. -/
noncomputable def qInt (q : ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then qIntNat q n.toNat else -qIntNat q (-n).toNat

/-- Symmetric `q`-factorial `[n]_q! = ∏_{j=1}^n [j]_q`. -/
noncomputable def qFact (q : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 n, qIntNat q j

/-- Symmetric `q`-binomial coefficient `[n; k]_q`, defined to be `0` when `k > n`. -/
noncomputable def qBinom (q : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then qFact q n / (qFact q k * qFact q (n - k)) else 0

/-- Integer-indexed symmetric `q`-binomial coefficient, vanishing for `k < 0` or `k > n`. -/
noncomputable def qBinomInt (q : ℝ) (n : ℕ) (k : ℤ) : ℝ :=
  if 0 ≤ k then qBinom q n k.toNat else 0

/-- Sign-rectified boundary linear functional `L_{s, i}(c; u)` (0-based `i < l - s`
corresponding to 1-based `i' = i + 1 ∈ {1, ..., l - s}`, with `c ⟨r - 1, _⟩ = c_r`). -/
noncomputable def L_si (l : ℕ) (s i : ℕ) (c : Fin l → ℝ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (s + 1),
    (-1 : ℝ) ^ k * u ^ (-(((l - s + 1) * k : ℕ) : ℤ)) * qBinom u s k *
      (if h : i + k < l then c ⟨i + k, h⟩ else 0)

/-- Top-row facet functional `L_{l - 1 - i, i}(c; u)` for 0-based `i : Fin l`
(corresponding to 1-based `i' = i.val + 1`, `s = l - i'`). -/
noncomputable def L_top (l : ℕ) (i : Fin l) (c : Fin l → ℝ) (u : ℝ) : ℝ :=
  L_si l (l - 1 - i.val) i.val c u

/-- Extreme ray vector `c^{(m)}(u) ∈ ℝ^l` for 0-based `m : Fin l` (1-based `m' = m.val + 1`). -/
noncomputable def extremeRay (l : ℕ) (u : ℝ) (m : Fin l) : Fin l → ℝ :=
  fun i =>
    if i.val ≤ m.val then
      u ^ (-(((m.val + 1) * (m.val - i.val) : ℕ) : ℤ)) * qBinom u (l - 1 - i.val) (m.val - i.val)
    else 0

private theorem sub_inv_ne_zero {q : ℝ} (hq : 0 < q) (h1 : q ≠ 1) : q - q⁻¹ ≠ 0 := by
  intro heq
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hsq : q * q = 1 := by
    have := congrArg (q * ·) heq
    field_simp at this
    linarith
  have hfac : (q - 1) * (q + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h | h
  · exact h1 (sub_eq_zero.mp h)
  · linarith

/-! ### Basic properties of `qIntNat` and `qInt` -/

@[simp] theorem qIntNat_zero (q : ℝ) : qIntNat q 0 = 0 := by
  simp [qIntNat]

@[simp] theorem qIntNat_one (q : ℝ) : qIntNat q 1 = 1 := by
  simp [qIntNat]

theorem qIntNat_two (q : ℝ) : qIntNat q 2 = q⁻¹ + q := by
  simp [qIntNat, Finset.sum_range_succ]

@[simp] theorem qIntNat_at_one (n : ℕ) : qIntNat 1 n = (n : ℝ) := by
  simp [qIntNat]

theorem qIntNat_pos {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 0 < n) : 0 < qIntNat q n := by
  unfold qIntNat
  apply Finset.sum_pos
  · intro j _
    exact zpow_pos hq _
  · exact ⟨0, Finset.mem_range.mpr hn⟩

theorem qIntNat_nonneg {q : ℝ} (hq : 0 < q) (n : ℕ) : 0 ≤ qIntNat q n := by
  cases n with
  | zero => simp
  | succ k => exact le_of_lt (qIntNat_pos hq (Nat.succ_pos k))

theorem qIntNat_ne_zero {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 0 < n) : qIntNat q n ≠ 0 :=
  ne_of_gt (qIntNat_pos hq hn)

theorem qIntNat_inv (q : ℝ) (n : ℕ) : qIntNat q⁻¹ n = qIntNat q n := by
  unfold qIntNat
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < n := Finset.mem_range.mp hj
  rw [inv_zpow']
  congr 1
  omega

theorem qIntNat_succ_right {q : ℝ} (hq : q ≠ 0) (n : ℕ) :
    qIntNat q (n + 1) = q * qIntNat q n + q ^ (-(n : ℤ)) := by
  unfold qIntNat
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [← zpow_one_add₀ hq]
    congr 1
    push_cast
    ring
  · congr 1
    push_cast
    ring

theorem qIntNat_succ_left {q : ℝ} (hq : q ≠ 0) (n : ℕ) :
    qIntNat q (n + 1) = q⁻¹ * qIntNat q n + q ^ (n : ℤ) := by
  have h := qIntNat_succ_right (inv_ne_zero hq) n
  rw [qIntNat_inv, qIntNat_inv, inv_zpow', neg_neg] at h
  exact h

theorem qIntNat_strictMono {q : ℝ} (hq : 0 < q) : StrictMono (qIntNat q) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hq0 : q ≠ 0 := ne_of_gt hq
  rcases le_or_gt 1 q with h1 | h1
  · rw [qIntNat_succ_right hq0]
    have hnn : 0 ≤ qIntNat q n := qIntNat_nonneg hq n
    have hmul : qIntNat q n ≤ q * qIntNat q n := by nlinarith
    linarith [zpow_pos hq (-(n : ℤ))]
  · rw [qIntNat_succ_left hq0]
    have hnn : 0 ≤ qIntNat q n := qIntNat_nonneg hq n
    have hinv : 1 ≤ q⁻¹ := (one_le_inv₀ hq).mpr (le_of_lt h1)
    have hmul : qIntNat q n ≤ q⁻¹ * qIntNat q n := by nlinarith
    linarith [zpow_pos hq (n : ℤ)]

theorem qIntNat_mul_sub {q : ℝ} (hq : q ≠ 0) (n : ℕ) :
    (q - q⁻¹) * qIntNat q n = q ^ (n : ℤ) - q ^ (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qIntNat_succ_right hq, mul_add]
    have h1 : (q - q⁻¹) * (q * qIntNat q n) = q * ((q - q⁻¹) * qIntNat q n) := by ring
    rw [h1, ih]
    have hp1 : q * q ^ (n : ℤ) = q ^ ((n + 1 : ℕ) : ℤ) := by
      rw [← zpow_one_add₀ hq]; congr 1; push_cast; ring
    have hp3 : q⁻¹ * q ^ (-(n : ℤ)) = q ^ (-((n + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hq]; congr 1; push_cast; ring
    calc
      q * (q ^ (n : ℤ) - q ^ (-(n : ℤ))) + (q - q⁻¹) * q ^ (-(n : ℤ))
          = q * q ^ (n : ℤ) - q⁻¹ * q ^ (-(n : ℤ)) := by ring
      _ = q ^ ((n + 1 : ℕ) : ℤ) - q ^ (-((n + 1 : ℕ) : ℤ)) := by rw [hp1, hp3]

@[simp] theorem qInt_zero (q : ℝ) : qInt q 0 = 0 := by
  simp [qInt]

@[simp] theorem qInt_ofNat (q : ℝ) (n : ℕ) : qInt q (n : ℤ) = qIntNat q n := by
  simp [qInt]

theorem qInt_neg (q : ℝ) (n : ℤ) : qInt q (-n) = -qInt q n := by
  unfold qInt
  by_cases h : n = 0
  · subst h; simp
  · by_cases hpos : 0 ≤ n
    · have hlt : ¬ (0 ≤ -n) := by omega
      rw [ite_eq_right hlt, ite_eq_left hpos, neg_neg]
    · have hgt : 0 ≤ -n := by omega
      rw [ite_eq_left hgt, ite_eq_right hpos, neg_neg]

@[simp] theorem qInt_at_one (n : ℤ) : qInt 1 n = (n : ℝ) := by
  unfold qInt
  split_ifs with h
  · rw [qIntNat_at_one]
    exact_mod_cast Int.toNat_of_nonneg h
  · rw [qIntNat_at_one]
    have h' : 0 ≤ -n := by omega
    have hcast : (((-n).toNat : ℕ) : ℝ) = (-n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h'
    linarith

theorem qInt_inv (q : ℝ) (n : ℤ) : qInt q⁻¹ n = qInt q n := by
  unfold qInt
  split_ifs <;> simp [qIntNat_inv]

theorem qInt_mul_sub {q : ℝ} (hq : q ≠ 0) (n : ℤ) :
    (q - q⁻¹) * qInt q n = q ^ n - q ^ (-n) := by
  unfold qInt
  split_ifs with h
  · rw [qIntNat_mul_sub hq, Int.toNat_of_nonneg h]
  · rw [mul_neg, qIntNat_mul_sub hq]
    have h' : 0 ≤ -n := by omega
    rw [Int.toNat_of_nonneg h', neg_neg]
    ring

theorem qInt_strictMono {q : ℝ} (hq : 0 < q) : StrictMono (qInt q) := by
  intro a b hab
  unfold qInt
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp only [ha, hb, ↓reduceIte]
    exact qIntNat_strictMono hq (by omega)
  · omega
  · simp only [ha, hb, ↓reduceIte]
    have h1 : 0 < qIntNat q (-a).toNat := qIntNat_pos hq (by omega)
    have h2 : 0 ≤ qIntNat q b.toNat := qIntNat_nonneg hq _
    linarith
  · simp only [ha, hb, ↓reduceIte]
    have hlt : (-b).toNat < (-a).toNat := by omega
    linarith [qIntNat_strictMono hq hlt]

theorem qInt_pos {q : ℝ} (hq : 0 < q) {n : ℤ} (hn : 0 < n) : 0 < qInt q n := by
  simpa [qInt_zero] using qInt_strictMono hq hn

theorem qInt_add {q : ℝ} (hq : 0 < q) (a b : ℤ) :
    qInt q (a + b) = q ^ b * qInt q a + q ^ (-a) * qInt q b := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  by_cases h1 : q = 1
  · subst h1; simp
  · have hsub : q - q⁻¹ ≠ 0 := sub_inv_ne_zero hq h1
    apply mul_left_cancel₀ hsub
    rw [qInt_mul_sub hq0, mul_add]
    have ha : (q - q⁻¹) * (q ^ b * qInt q a) = q ^ b * ((q - q⁻¹) * qInt q a) := by ring
    have hb : (q - q⁻¹) * (q ^ (-a) * qInt q b) = q ^ (-a) * ((q - q⁻¹) * qInt q b) := by ring
    rw [ha, hb, qInt_mul_sub hq0, qInt_mul_sub hq0]
    simp only [mul_sub, ← zpow_add₀ hq0]
    have e1 : b + a = a + b := by ring
    have e2 : b + -a = -a + b := by ring
    have e3 : -a + -b = -(a + b) := by ring
    rw [e1, e2, e3]
    ring

theorem qInt_add' {q : ℝ} (hq : 0 < q) (a b : ℤ) :
    qInt q (a + b) = q ^ (-b) * qInt q a + q ^ a * qInt q b := by
  have h := qInt_add (inv_pos.mpr hq) a b
  simpa [qInt_inv, inv_zpow'] using h

/-- Commutator identity `[a - b]_q [b + 1]_q - [b]_q [a - b + 1]_q = [a - 2b]_q` for all `q > 0`. -/
theorem qInt_comm_id {q : ℝ} (hq : 0 < q) (a b : ℤ) :
    qInt q (a - b) * qInt q (b + 1) - qInt q b * qInt q (a - b + 1) = qInt q (a - 2 * b) := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  by_cases h1 : q = 1
  · subst h1; simp; ring
  · have hsub : q - q⁻¹ ≠ 0 := sub_inv_ne_zero hq h1
    apply mul_left_cancel₀ (mul_ne_zero hsub hsub)
    have hlhs :
        (q - q⁻¹) * (q - q⁻¹) * (qInt q (a - b) * qInt q (b + 1) - qInt q b * qInt q (a - b + 1)) =
          ((q - q⁻¹) * qInt q (a - b)) * ((q - q⁻¹) * qInt q (b + 1)) -
          ((q - q⁻¹) * qInt q b) * ((q - q⁻¹) * qInt q (a - b + 1)) := by ring
    have hrhs :
        (q - q⁻¹) * (q - q⁻¹) * qInt q (a - 2 * b) =
          (q ^ (1 : ℤ) - q ^ (-1 : ℤ)) * ((q - q⁻¹) * qInt q (a - 2 * b)) := by
      simp only [zpow_one, zpow_neg_one]; ring
    rw [hlhs, hrhs, qInt_mul_sub hq0, qInt_mul_sub hq0, qInt_mul_sub hq0,
      qInt_mul_sub hq0, qInt_mul_sub hq0]
    simp only [sub_mul, mul_sub, ← zpow_add₀ hq0]
    have e1 : a - b + (b + 1) = a + 1 := by ring
    have e2 : a - b + -(b + 1) = a - 2 * b - 1 := by ring
    have e3 : -(a - b) + (b + 1) = -(a - 2 * b) + 1 := by ring
    have e4 : -(a - b) + -(b + 1) = -(a + 1) := by ring
    have e5 : b + (a - b + 1) = a + 1 := by ring
    have e6 : b + -(a - b + 1) = -(a - 2 * b) - 1 := by ring
    have e7 : -b + (a - b + 1) = a - 2 * b + 1 := by ring
    have e8 : -b + -(a - b + 1) = -(a + 1) := by ring
    have e9 : (1 : ℤ) + (a - 2 * b) = a - 2 * b + 1 := by ring
    have e10 : (1 : ℤ) + -(a - 2 * b) = -(a - 2 * b) + 1 := by ring
    have e11 : (-1 : ℤ) + (a - 2 * b) = a - 2 * b - 1 := by ring
    have e12 : (-1 : ℤ) + -(a - 2 * b) = -(a - 2 * b) - 1 := by ring
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
    ring

/-- Sum identity `∑_{j=0}^{n-1} [2(M - j)]_q = [n]_q [2M - n + 1]_q`, uniform in `q > 0`. -/
theorem qInt_sum_step {q : ℝ} (hq : 0 < q) (M : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range n, qInt q (2 * (M - (j : ℤ))) =
      qIntNat q n * qInt q (2 * M - (n : ℤ) + 1) := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h1 : q = 1
    · subst h1; simp; ring
    · have hsub : q - q⁻¹ ≠ 0 := sub_inv_ne_zero hq h1
      apply mul_left_cancel₀ (mul_ne_zero hsub hsub)
      have hlhs :
          (q - q⁻¹) * (q - q⁻¹) *
            (qIntNat q n * qInt q (2 * M - (n : ℤ) + 1) + qInt q (2 * (M - (n : ℤ)))) =
            ((q - q⁻¹) * qIntNat q n) * ((q - q⁻¹) * qInt q (2 * M - (n : ℤ) + 1)) +
            (q ^ (1 : ℤ) - q ^ (-1 : ℤ)) * ((q - q⁻¹) * qInt q (2 * (M - (n : ℤ)))) := by
        simp only [zpow_one, zpow_neg_one]; ring
      have hrhs :
          (q - q⁻¹) * (q - q⁻¹) * (qIntNat q (n + 1) * qInt q (2 * M - ((n + 1 : ℕ) : ℤ) + 1)) =
            ((q - q⁻¹) * qIntNat q (n + 1)) *
              ((q - q⁻¹) * qInt q (2 * M - ((n + 1 : ℕ) : ℤ) + 1)) := by ring
      rw [hlhs, hrhs, qIntNat_mul_sub hq0, qIntNat_mul_sub hq0,
        qInt_mul_sub hq0, qInt_mul_sub hq0, qInt_mul_sub hq0]
      simp only [sub_mul, mul_sub, ← zpow_add₀ hq0]
      push_cast
      have e1 : (n : ℤ) + (2 * M - n + 1) = 2 * M + 1 := by ring
      have e2 : (n : ℤ) + -(2 * M - n + 1) = 2 * n - 2 * M - 1 := by ring
      have e3 : -(n : ℤ) + (2 * M - n + 1) = 2 * M - 2 * n + 1 := by ring
      have e4 : -(n : ℤ) + -(2 * M - n + 1) = -(2 * M + 1) := by ring
      have e5 : (1 : ℤ) + (2 * M - 2 * n) = 2 * M - 2 * n + 1 := by ring
      have e6 : (1 : ℤ) + -(2 * M - 2 * n) = 2 * n - 2 * M + 1 := by ring
      have e7 : (-1 : ℤ) + (2 * M - 2 * n) = 2 * M - 2 * n - 1 := by ring
      have e8 : (-1 : ℤ) + -(2 * M - 2 * n) = 2 * n - 2 * M - 1 := by ring
      have e9 : (n : ℤ) + 1 + (2 * M - (n + 1) + 1) = 2 * M + 1 := by ring
      have e10 : (n : ℤ) + 1 + -(2 * M - (n + 1) + 1) = 2 * n - 2 * M + 1 := by ring
      have e11 : -((n : ℤ) + 1) + (2 * M - (n + 1) + 1) = 2 * M - 2 * n - 1 := by ring
      have e12 : -((n : ℤ) + 1) + -(2 * M - (n + 1) + 1) = -(2 * M + 1) := by ring
      rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
      ring

/-! ### Basic properties of `qFact`, `qBinom`, and `qBinomInt` -/

@[simp] theorem qFact_zero (q : ℝ) : qFact q 0 = 1 := by
  simp [qFact]

theorem qFact_succ (q : ℝ) (n : ℕ) : qFact q (n + 1) = qFact q n * qIntNat q (n + 1) := by
  unfold qFact
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]

@[simp] theorem qFact_one (q : ℝ) : qFact q 1 = 1 := by
  rw [qFact_succ, qFact_zero, qIntNat_one, mul_one]

theorem qFact_pos {q : ℝ} (hq : 0 < q) (n : ℕ) : 0 < qFact q n := by
  unfold qFact
  apply Finset.prod_pos
  intro j hj
  exact qIntNat_pos hq (Finset.mem_Icc.mp hj).1

theorem qFact_ne_zero {q : ℝ} (hq : 0 < q) (n : ℕ) : qFact q n ≠ 0 :=
  ne_of_gt (qFact_pos hq n)

theorem qFact_inv (q : ℝ) (n : ℕ) : qFact q⁻¹ n = qFact q n := by
  unfold qFact
  apply Finset.prod_congr rfl
  intro j _
  exact qIntNat_inv q j

@[simp] theorem qFact_at_one (n : ℕ) : qFact 1 n = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFact_succ, ih, qIntNat_at_one, Nat.factorial_succ]
    push_cast
    ring

@[simp] theorem qBinom_zero_right {q : ℝ} (hq : 0 < q) (n : ℕ) : qBinom q n 0 = 1 := by
  unfold qBinom
  simp [qFact_ne_zero hq]

@[simp] theorem qBinom_self {q : ℝ} (hq : 0 < q) (n : ℕ) : qBinom q n n = 1 := by
  unfold qBinom
  simp [qFact_ne_zero hq]

theorem qBinom_eq_zero_of_lt (q : ℝ) {n k : ℕ} (h : n < k) : qBinom q n k = 0 := by
  unfold qBinom
  simp [Nat.not_le.mpr h]

theorem qBinom_one_right {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 1 ≤ n) :
    qBinom q n 1 = qIntNat q n := by
  unfold qBinom
  rw [ite_eq_left hn, qFact_one, one_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, qFact_succ, mul_div_cancel_left₀ _ (qFact_ne_zero hq m)]

theorem qBinom_symm (q : ℝ) {n k : ℕ} (hk : k ≤ n) : qBinom q n (n - k) = qBinom q n k := by
  unfold qBinom
  have h1 : n - k ≤ n := Nat.sub_le n k
  have h2 : n - (n - k) = k := Nat.sub_sub_self hk
  simp [hk, h1, h2, mul_comm]

theorem qBinom_pos {q : ℝ} (hq : 0 < q) {n k : ℕ} (hk : k ≤ n) : 0 < qBinom q n k := by
  unfold qBinom
  rw [ite_eq_left hk]
  exact div_pos (qFact_pos hq n) (mul_pos (qFact_pos hq k) (qFact_pos hq (n - k)))

theorem qBinom_nonneg {q : ℝ} (hq : 0 < q) (n k : ℕ) : 0 ≤ qBinom q n k := by
  by_cases hk : k ≤ n
  · exact le_of_lt (qBinom_pos hq hk)
  · rw [qBinom_eq_zero_of_lt q (Nat.lt_of_not_le hk)]

theorem qBinom_ne_zero {q : ℝ} (hq : 0 < q) {n k : ℕ} (hk : k ≤ n) : qBinom q n k ≠ 0 :=
  ne_of_gt (qBinom_pos hq hk)

theorem qBinom_inv (q : ℝ) (n k : ℕ) : qBinom q⁻¹ n k = qBinom q n k := by
  unfold qBinom
  simp [qFact_inv]

@[simp] theorem qBinom_at_one (n k : ℕ) : qBinom 1 n k = (n.choose k : ℝ) := by
  unfold qBinom
  split_ifs with h
  · rw [qFact_at_one, qFact_at_one, qFact_at_one]
    have hnat : n.choose k * (k.factorial * (n - k).factorial) = n.factorial := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial h
    have hmul : (n.choose k : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
        (n.factorial : ℝ) := by
      exact_mod_cast hnat
    have hne : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)))
    exact ((eq_div_iff hne).mpr hmul).symm
  · have hlt : n < k := Nat.lt_of_not_le h
    simp [Nat.choose_eq_zero_of_lt hlt]

theorem qBinom_pascal_right {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    qBinom q (n + 1) (k + 1) =
      q ^ ((k + 1 : ℕ) : ℤ) * qBinom q n (k + 1) +
      q ^ ((k : ℤ) - (n : ℤ)) * qBinom q n k := by
  by_cases hkn : k < n
  · have h1 : k + 1 ≤ n := hkn
    have h2 : k ≤ n := le_of_lt hkn
    have h3 : k + 1 ≤ n + 1 := Nat.succ_le_succ h2
    have hsub1 : n + 1 - (k + 1) = n - k := by omega
    have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
    unfold qBinom
    rw [ite_eq_left h3, ite_eq_left h1, ite_eq_left h2, hsub1]
    have hf1 : qFact q (n + 1) = qFact q n * qIntNat q (n + 1) := qFact_succ q n
    have hf2 : qFact q (k + 1) = qFact q k * qIntNat q (k + 1) := qFact_succ q k
    have hf3 : qFact q (n - k) = qFact q (n - (k + 1)) * qIntNat q (n - k) := by
      conv_lhs => rw [hsub2, qFact_succ, ← hsub2]
    have hadd : qIntNat q (n + 1) =
        q ^ ((k + 1 : ℕ) : ℤ) * qIntNat q (n - k) +
        q ^ ((k : ℤ) - (n : ℤ)) * qIntNat q (k + 1) := by
      have he1 : ((n - k : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) := by omega
      have h' := qInt_add hq ((n - k : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ)
      rw [he1, qInt_ofNat, qInt_ofNat, qInt_ofNat] at h'
      have he2 : -((n - k : ℕ) : ℤ) = (k : ℤ) - (n : ℤ) := by omega
      rw [he2] at h'
      exact h'
    have hfk : qFact q k ≠ 0 := qFact_ne_zero hq k
    have hfnk : qFact q (n - (k + 1)) ≠ 0 := qFact_ne_zero hq (n - (k + 1))
    have hik : qIntNat q (k + 1) ≠ 0 := qIntNat_ne_zero hq (Nat.succ_pos k)
    have hink : qIntNat q (n - k) ≠ 0 := qIntNat_ne_zero hq (by omega)
    rw [hf1, hf2, hf3, hadd]
    field_simp
  · by_cases heq : k = n
    · subst heq
      rw [qBinom_self hq, qBinom_eq_zero_of_lt q (Nat.lt_succ_self k), qBinom_self hq]
      simp
    · have hgt : n < k := by omega
      rw [qBinom_eq_zero_of_lt q (by omega), qBinom_eq_zero_of_lt q (by omega),
        qBinom_eq_zero_of_lt q hgt]
      ring

theorem qBinom_pascal_left {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    qBinom q (n + 1) (k + 1) =
      q ^ (-((k + 1 : ℕ) : ℤ)) * qBinom q n (k + 1) +
      q ^ ((n : ℤ) - (k : ℤ)) * qBinom q n k := by
  have h := qBinom_pascal_right (inv_pos.mpr hq) n k
  rw [qBinom_inv, qBinom_inv, qBinom_inv, inv_zpow', inv_zpow'] at h
  rw [h]
  have he : -((k : ℤ) - (n : ℤ)) = (n : ℤ) - (k : ℤ) := by ring
  rw [he]

theorem qBinom_mul_qBinom {q : ℝ} (hq : 0 < q) {n k r : ℕ} (hrk : r ≤ k) (hkn : k ≤ n) :
    qBinom q n k * qBinom q k r = qBinom q n r * qBinom q (n - r) (k - r) := by
  have hrn : r ≤ n := le_trans hrk hkn
  have hkr : k - r ≤ n - r := Nat.sub_le_sub_right hkn r
  have hsub : n - r - (k - r) = n - k := by omega
  unfold qBinom
  rw [ite_eq_left hkn, ite_eq_left hrk, ite_eq_left hrn, ite_eq_left hkr, hsub]
  have h1 := qFact_ne_zero hq k
  have h2 := qFact_ne_zero hq (n - k)
  have h3 := qFact_ne_zero hq r
  have h4 := qFact_ne_zero hq (k - r)
  have h5 := qFact_ne_zero hq (n - r)
  field_simp

theorem qBinom_mul_qBinom_boundary {q : ℝ} (hq : 0 < q) {l i s k : ℕ}
    (his : i + s ≤ l) (hks : k ≤ s) :
    qBinom q l (i + k) * qBinom q (i + k) i * qBinom q (l - (i + k)) (s - k) =
      qBinom q l i * qBinom q (l - i) s * qBinom q s k := by
  have h1 : i + k ≤ l := by omega
  have h2 : i ≤ i + k := by omega
  have h3 : s - k ≤ l - (i + k) := by omega
  have h4 : i ≤ l := by omega
  have h5 : s ≤ l - i := by omega
  have hsub1 : i + k - i = k := by omega
  have hsub2 : l - (i + k) - (s - k) = l - i - s := by omega
  unfold qBinom
  rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_left h5, ite_eq_left hks, hsub1, hsub2]
  have f1 := qFact_ne_zero hq (i + k)
  have f2 := qFact_ne_zero hq (l - (i + k))
  have f3 := qFact_ne_zero hq i
  have f4 := qFact_ne_zero hq k
  have f5 := qFact_ne_zero hq (s - k)
  have f6 := qFact_ne_zero hq (l - i - s)
  have f7 := qFact_ne_zero hq (l - i)
  have f8 := qFact_ne_zero hq s
  field_simp

@[simp] theorem qBinomInt_ofNat (q : ℝ) (n k : ℕ) : qBinomInt q n (k : ℤ) = qBinom q n k := by
  simp [qBinomInt]

theorem qBinomInt_eq_zero_of_neg (q : ℝ) (n : ℕ) {k : ℤ} (hk : k < 0) :
    qBinomInt q n k = 0 := by
  unfold qBinomInt
  rw [ite_eq_right (not_le.mpr hk)]

theorem qBinomInt_eq_zero_of_gt (q : ℝ) (n : ℕ) {k : ℤ} (hk : (n : ℤ) < k) :
    qBinomInt q n k = 0 := by
  unfold qBinomInt
  split_ifs with h
  · exact qBinom_eq_zero_of_lt q (by omega)
  · rfl

theorem qBinomInt_inv (q : ℝ) (n : ℕ) (k : ℤ) : qBinomInt q⁻¹ n k = qBinomInt q n k := by
  unfold qBinomInt
  split_ifs <;> simp [qBinom_inv]

theorem qBinomInt_nonneg {q : ℝ} (hq : 0 < q) (n : ℕ) (k : ℤ) : 0 ≤ qBinomInt q n k := by
  unfold qBinomInt
  split_ifs
  · exact qBinom_nonneg hq n _
  · exact le_refl 0

/-! ### Lemma 2.1: Cauchy `q`-binomial theorem, subset weight sum, and alternating vanishing -/

/-- Lemma 2.1, Eq. (2.1): Symmetric Cauchy `q`-binomial theorem in `Polynomial ℝ`. -/
theorem lemma2_1_cauchy_poly (n : ℕ) (q : ℝ) (hq : 0 < q) :
    ∏ j ∈ Finset.range n, (1 + Polynomial.C (q ^ (2 * j)) * Polynomial.X) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (q ^ (k * (n - 1)) * qBinom q n k) * Polynomial.X ^ k := by
  induction n with
  | zero =>
    simp [qBinom_self hq]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    ext d
    have hmul :
        ((∑ k ∈ Finset.range (n + 1),
            Polynomial.C (q ^ (k * (n - 1)) * qBinom q n k) * Polynomial.X ^ k) *
          (1 + Polynomial.C (q ^ (2 * n)) * Polynomial.X)).coeff d =
          (∑ k ∈ Finset.range (n + 1),
            Polynomial.C (q ^ (k * (n - 1)) * qBinom q n k) * Polynomial.X ^ k).coeff d +
          q ^ (2 * n) *
            (if d = 0 then 0 else
              (∑ k ∈ Finset.range (n + 1),
                Polynomial.C (q ^ (k * (n - 1)) * qBinom q n k) * Polynomial.X ^ k).coeff (d - 1)) := by
      rw [mul_add, mul_one, Polynomial.coeff_add]
      congr 1
      have hassoc :
          (∑ k ∈ Finset.range (n + 1),
              Polynomial.C (q ^ (k * (n - 1)) * qBinom q n k) * Polynomial.X ^ k) *
            (Polynomial.C (q ^ (2 * n)) * Polynomial.X) =
          Polynomial.C (q ^ (2 * n)) *
            ((∑ k ∈ Finset.range (n + 1),
              Polynomial.C (q ^ (k * (n - 1)) * qBinom q n k) * Polynomial.X ^ k) *
              Polynomial.X) := by ring
      rw [hassoc, Polynomial.coeff_C_mul]
      cases d with
      | zero => simp
      | succ d => simp [Polynomial.coeff_mul_X]
    rw [hmul]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    have hq0 : q ≠ 0 := ne_of_gt hq
    cases d with
    | zero =>
      simp [qBinom_zero_right hq]
    | succ d =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hd : d < n + 1
      · rw [ite_eq_left (Nat.succ_lt_succ hd), ite_eq_left hd]
        by_cases hdn : d + 1 < n + 1
        · rw [ite_eq_left hdn]
          have hpas' := qBinom_pascal_left hq n d
          rw [hpas']
          have hn1 : 1 ≤ n := by omega
          have he1 : q ^ ((d + 1) * n) * q ^ (-((d + 1 : ℕ) : ℤ)) = q ^ ((d + 1) * (n - 1)) := by
            rw [← zpow_natCast, ← zpow_add₀ hq0, ← zpow_natCast]
            congr 1; zify [hn1]; ring
          have he2 : q ^ ((d + 1) * n) * q ^ ((n : ℤ) - (d : ℤ)) = q ^ (2 * n) * q ^ (d * (n - 1)) := by
            rw [← zpow_natCast, ← zpow_add₀ hq0, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq0]
            congr 1; zify [hn1]; ring
          calc
            q ^ ((d + 1) * (n - 1)) * qBinom q n (d + 1) +
                q ^ (2 * n) * (q ^ (d * (n - 1)) * qBinom q n d)
                = (q ^ ((d + 1) * n) * q ^ (-((d + 1 : ℕ) : ℤ))) * qBinom q n (d + 1) +
                  (q ^ ((d + 1) * n) * q ^ ((n : ℤ) - (d : ℤ))) * qBinom q n d := by
                    rw [he1, he2]; ring
            _ = q ^ ((d + 1) * n) * (q ^ (-((d + 1 : ℕ) : ℤ)) * qBinom q n (d + 1) +
                  q ^ ((n : ℤ) - (d : ℤ)) * qBinom q n d) := by ring
        · have hdeq : d = n := by omega
          subst hdeq
          rw [ite_eq_right (by omega), zero_add, qBinom_self hq, qBinom_self hq, mul_one, mul_one]
          cases d with
          | zero => simp
          | succ m =>
            rw [← pow_add, Nat.add_sub_cancel]
            congr 1
            ring
      · rw [ite_eq_right (by omega), ite_eq_right hd, ite_eq_right (by omega)]
        ring

/-- Lemma 2.1, Eq. (2.1): Cauchy's symmetric `q`-binomial identity evaluated at `x : ℝ`. -/
theorem lemma2_1_cauchy_qbinom (n : ℕ) (q x : ℝ) (hq : 0 < q) :
    ∏ j ∈ Finset.range n, (1 + x * q ^ (2 * j)) =
      ∑ k ∈ Finset.range (n + 1), q ^ (k * (n - 1)) * qBinom q n k * x ^ k := by
  have h := congrArg (Polynomial.eval x) (lemma2_1_cauchy_poly n q hq)
  simp only [Polynomial.eval_prod, Polynomial.eval_finsetSum, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow] at h
  convert h using 2 with j _
  ring

/-- Lemma 2.1, Eq. (2.2): Subset position-sum generating identity. -/
theorem lemma2_1_subset_qbinom (n k : ℕ) (q : ℝ) (hq : 0 < q) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        q ^ (2 * ∑ p ∈ S, (p.val + 1)) =
      q ^ (k * (n + 1)) * qBinom q n k := by
  have hprod_eq :
      ∏ p : Fin n, (1 + Polynomial.C (q ^ (2 * (p.val + 1))) * Polynomial.X) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          Polynomial.C (q ^ (2 * ∑ p ∈ S, (p.val + 1))) * Polynomial.X ^ S.card := by
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [Finset.mul_sum]
  have hpoly_cauchy :
      ∏ p : Fin n, (1 + Polynomial.C (q ^ (2 * (p.val + 1))) * Polynomial.X) =
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.C (q ^ (j * (n + 1)) * qBinom q n j) * Polynomial.X ^ j := by
    have hcomp := congrArg (Polynomial.comp · (Polynomial.C (q ^ 2) * Polynomial.X))
      (lemma2_1_cauchy_poly n q hq)
    simp only [Polynomial.prod_comp, Polynomial.sum_comp, Polynomial.add_comp,
      Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.pow_comp] at hcomp
    have hlhs :
        ∏ p : Fin n, (1 + Polynomial.C (q ^ (2 * (p.val + 1))) * Polynomial.X) =
          ∏ j ∈ Finset.range n,
            (1 + Polynomial.C (q ^ (2 * j)) * (Polynomial.C (q ^ 2) * Polynomial.X)) := by
      rw [← Fin.prod_univ_eq_prod_range (fun j => 1 + Polynomial.C (q ^ (2 * j)) *
        (Polynomial.C (q ^ 2) * Polynomial.X)) n]
      apply Finset.prod_congr rfl
      intro p _
      rw [← mul_assoc, ← map_mul, ← pow_add]
      congr 3
    rw [hlhs, hcomp]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul, ← pow_mul]
    congr 1
    by_cases hjn : j ≤ n
    · by_cases hn0 : n = 0
      · subst hn0
        have hj0 : j = 0 := by omega
        subst hj0; simp
      · congr 1
        have hexp : j * (n - 1) + 2 * j = j * (n + 1) := by
          zify [Nat.one_le_iff_ne_zero.mpr hn0]; ring
        calc
          q ^ (j * (n - 1)) * qBinom q n j * q ^ (2 * j)
              = (q ^ (j * (n - 1)) * q ^ (2 * j)) * qBinom q n j := by ring
          _ = q ^ (j * (n + 1)) * qBinom q n j := by rw [← pow_add, hexp]
    · rw [qBinom_eq_zero_of_lt q (Nat.lt_of_not_le hjn)]
      simp
  have hcoeff := congrArg (fun P => P.coeff k) (hprod_eq.symm.trans hpoly_cauchy)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range] at hcoeff
  have hlhs_filter :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          (if k = S.card then q ^ (2 * ∑ p ∈ S, (p.val + 1)) else 0) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          q ^ (2 * ∑ p ∈ S, (p.val + 1)) := by
    rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : k = S.card
    · simp [h]
    · have h' : S.card ≠ k := Ne.symm h
      simp [h, h']
  rw [hlhs_filter] at hcoeff
  rw [hcoeff]
  split_ifs with h
  · rfl
  · rw [qBinom_eq_zero_of_lt q (by omega), mul_zero]

/-- Lemma 2.1, Eq. (2.4): Alternating symmetric `q`-binomial sum vanishes for `n ≥ 1`. -/
theorem lemma2_1_alt_qbinom_zero (n : ℕ) (q : ℝ) (hq : 0 < q) (ε : Bool) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * q ^ ((if ε then (1 : ℤ) else -1) * (k * (n - 1) : ℤ)) * qBinom q n k =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    simp [qBinom_self hq]
  | succ m =>
    have hm_ne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    rw [ite_eq_right hm_ne]
    cases ε with
    | true =>
      have h := lemma2_1_cauchy_qbinom (m + 1) q (-1) hq
      have hlhs :
          ∑ k ∈ Finset.range (m + 1 + 1),
              (-1 : ℝ) ^ k * q ^ ((1 : ℤ) * ((k : ℤ) * (((m + 1 : ℕ) : ℤ) - 1))) *
                qBinom q (m + 1) k =
            ∑ k ∈ Finset.range (m + 1 + 1),
              q ^ (k * m) * qBinom q (m + 1) k * (-1 : ℝ) ^ k := by
        apply Finset.sum_congr rfl
        intro k _
        have he : (1 : ℤ) * ((k : ℤ) * (((m + 1 : ℕ) : ℤ) - 1)) = ((k * m : ℕ) : ℤ) := by
          push_cast; ring
        rw [he, zpow_natCast]
        ring
      simp only [↓reduceIte]
      rw [hlhs]
      simpa [Nat.add_sub_cancel] using
        h.symm.trans (Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos m)) (by simp))
    | false =>
      have h := lemma2_1_cauchy_qbinom (m + 1) q⁻¹ (-1) (inv_pos.mpr hq)
      have hlhs :
          ∑ k ∈ Finset.range (m + 1 + 1),
              (-1 : ℝ) ^ k * q ^ ((-1 : ℤ) * ((k : ℤ) * (((m + 1 : ℕ) : ℤ) - 1))) *
                qBinom q (m + 1) k =
            ∑ k ∈ Finset.range (m + 1 + 1),
              (q⁻¹) ^ (k * m) * qBinom q⁻¹ (m + 1) k * (-1 : ℝ) ^ k := by
        apply Finset.sum_congr rfl
        intro k _
        have he : (-1 : ℤ) * ((k : ℤ) * (((m + 1 : ℕ) : ℤ) - 1)) = -((k * m : ℕ) : ℤ) := by
          push_cast; ring
        rw [he, qBinom_inv, zpow_neg, zpow_natCast, inv_pow]
        ring
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hlhs]
      simpa [Nat.add_sub_cancel] using
        h.symm.trans (Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos m)) (by simp))

/-! ### Lemma 5.1: Formal Power Series Proof of Triangular `q`-Binomial Inversion -/

/-- Shifted negative `q`-binomial formal power series
`P_{s, h}(t) = ∑_{d=0}^∞ u^{(h + s) d} [h - s + d; h - s]_u t^d` (for `s ≤ h`),
representing `∏_{j=s}^h (1 - u^{2j} t)^{-1}` without any convergence hypotheses. -/
private noncomputable def negQBinomPS (u : ℝ) (s h : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun d => u ^ ((h + s) * d) * qBinom u (h - s + d) (h - s)

private theorem one_sub_mul_negQBinomPS_succ {u : ℝ} (hu : 0 < u) (s m : ℕ) :
    (1 - PowerSeries.C (u ^ (2 * (s + m + 1))) * PowerSeries.X) * negQBinomPS u s (s + m + 1) =
      negQBinomPS u s (s + m) := by
  have hu0 : u ≠ 0 := ne_of_gt hu
  ext d
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  cases d with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero]
    simp [negQBinomPS, qBinom_self hu]
  | succ d =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [negQBinomPS, PowerSeries.coeff_mk]
    have hsub1 : s + m + 1 - s = m + 1 := by omega
    have hsub2 : s + m - s = m := by omega
    rw [hsub1, hsub2]
    have hpas := qBinom_pascal_right hu (m + d + 1) m
    have heq1 : m + 1 + (d + 1) = (m + d + 1) + 1 := by omega
    have heq2 : m + (d + 1) = m + d + 1 := by omega
    have heq3 : m + 1 + d = m + d + 1 := by omega
    rw [heq1, heq2, heq3, hpas]
    have hp1 :
        u ^ ((s + m + 1 + s) * (d + 1)) * u ^ ((m + 1 : ℕ) : ℤ) =
          u ^ (2 * (s + m + 1)) * u ^ ((s + m + 1 + s) * d) := by
      rw [← zpow_natCast, ← zpow_add₀ hu0, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hu0]
      congr 1; push_cast; ring
    have hp2 :
        u ^ ((s + m + 1 + s) * (d + 1)) * u ^ ((m : ℤ) - ((m + d + 1 : ℕ) : ℤ)) =
          u ^ ((s + m + s) * (d + 1)) := by
      rw [← zpow_natCast, ← zpow_add₀ hu0, ← zpow_natCast]
      congr 1; push_cast; ring
    calc
      u ^ ((s + m + 1 + s) * (d + 1)) *
          (u ^ ((m + 1 : ℕ) : ℤ) * qBinom u (m + d + 1) (m + 1) +
            u ^ ((m : ℤ) - ((m + d + 1 : ℕ) : ℤ)) * qBinom u (m + d + 1) m) -
          u ^ (2 * (s + m + 1)) * (u ^ ((s + m + 1 + s) * d) * qBinom u (m + d + 1) (m + 1))
          = (u ^ ((s + m + 1 + s) * (d + 1)) * u ^ ((m + 1 : ℕ) : ℤ)) *
              qBinom u (m + d + 1) (m + 1) +
            (u ^ ((s + m + 1 + s) * (d + 1)) * u ^ ((m : ℤ) - ((m + d + 1 : ℕ) : ℤ))) *
              qBinom u (m + d + 1) m -
            (u ^ (2 * (s + m + 1)) * u ^ ((s + m + 1 + s) * d)) *
              qBinom u (m + d + 1) (m + 1) := by ring
      _ = u ^ ((s + m + s) * (d + 1)) * qBinom u (m + d + 1) m := by
            rw [hp1, hp2]; ring

private theorem prod_linear_mul_negQBinomPS {u : ℝ} (hu : 0 < u) (s h : ℕ) (hsh : s ≤ h) :
    (∏ j ∈ Finset.Icc s h, (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X)) *
      negQBinomPS u s h = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hsh
  induction m with
  | zero =>
    ext d
    simp only [Nat.add_zero, Finset.Icc_self, Finset.prod_singleton, sub_mul, one_mul,
      map_sub, mul_assoc, PowerSeries.coeff_C_mul]
    cases d with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero]
      simp [negQBinomPS, qBinom_self hu]
    | succ d =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero d)]
      simp only [negQBinomPS, PowerSeries.coeff_mk, Nat.sub_self, zero_add,
        qBinom_zero_right hu, mul_one]
      rw [← pow_add]
      have hexp : (s + s) * (d + 1) = 2 * s + (s + s) * d := by ring
      rw [hexp, sub_self]
  | succ m ih =>
    have hstep :
        ∏ j ∈ Finset.Icc s (s + (m + 1)), (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X) =
          (∏ j ∈ Finset.Icc s (s + m), (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X)) *
            (1 - PowerSeries.C (u ^ (2 * (s + m + 1))) * PowerSeries.X) := by
      rw [← Nat.add_assoc, Finset.prod_Icc_succ_top (by omega : s ≤ s + m + 1)]
    rw [hstep, mul_assoc, ← Nat.add_assoc, one_sub_mul_negQBinomPS_succ hu s m]
    exact ih (Nat.le_add_right s m)

private theorem prod_range_cauchy_PS (u : ℝ) (hu : 0 < u) (s : ℕ) :
    (∏ j ∈ Finset.range s, (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X)) =
      ∑ k ∈ Finset.range (s + 1),
        PowerSeries.C ((-1 : ℝ) ^ k * u ^ (k * (s - 1)) * qBinom u s k) * PowerSeries.X ^ k := by
  have hpoly := congrArg (Polynomial.comp · (-Polynomial.X)) (lemma2_1_cauchy_poly s u hu)
  simp only [Polynomial.prod_comp, Polynomial.sum_comp, Polynomial.add_comp,
    Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    Polynomial.pow_comp, mul_neg, ← sub_eq_add_neg] at hpoly
  have hcoe := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) hpoly
  simp only [map_prod, map_sum, map_sub, map_one, map_mul, map_pow, map_neg,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at hcoe
  have hlhs :
      ∏ j ∈ Finset.range s, (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X) =
        ∏ j ∈ Finset.range s, (1 - PowerSeries.C u ^ (2 * j) * PowerSeries.X) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [map_pow]
  rw [hlhs, hcoe]
  apply Finset.sum_congr rfl
  intro k _
  have hneg1 : (-PowerSeries.X : PowerSeries ℝ) ^ k =
      PowerSeries.C ((-1 : ℝ) ^ k) * PowerSeries.X ^ k := by
    rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
  rw [hneg1, ← map_pow, ← map_mul]
  calc
    PowerSeries.C (u ^ (k * (s - 1)) * qBinom u s k) *
        (PowerSeries.C ((-1 : ℝ) ^ k) * PowerSeries.X ^ k)
        = (PowerSeries.C ((-1 : ℝ) ^ k) * PowerSeries.C (u ^ (k * (s - 1)) * qBinom u s k)) *
            PowerSeries.X ^ k := by ring
    _ = PowerSeries.C ((-1 : ℝ) ^ k * u ^ (k * (s - 1)) * qBinom u s k) * PowerSeries.X ^ k := by
          rw [← map_mul]; congr 2; ring

private theorem negQBinomPS_range_mul {u : ℝ} (hu : 0 < u) (s h : ℕ) :
    (∏ j ∈ Finset.range s, (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X)) *
      negQBinomPS u 0 h =
      if s ≤ h then negQBinomPS u s h
      else ∏ j ∈ Finset.Ico (h + 1) s, (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X) := by
  have h0 := prod_linear_mul_negQBinomPS hu 0 h (Nat.zero_le h)
  have hIcc0 : Finset.Icc 0 h = Finset.range (h + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [hIcc0] at h0
  split_ifs with hsh
  · have hsplit :
        ∏ j ∈ Finset.range (h + 1), (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X) =
          (∏ j ∈ Finset.range s, (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X)) *
            (∏ j ∈ Finset.Icc s h, (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X)) := by
      rw [← Finset.prod_union]
      · congr 1
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_range] at hj1
        simp only [Finset.mem_Icc] at hj2
        omega
    have hsh_prod := prod_linear_mul_negQBinomPS hu s h hsh
    calc
      (∏ j ∈ Finset.range s, (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X)) *
          negQBinomPS u 0 h
          = ((∏ j ∈ Finset.range s, (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X)) *
              negQBinomPS u 0 h) *
              ((∏ j ∈ Finset.Icc s h, (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X)) *
                negQBinomPS u s h) := by rw [hsh_prod, mul_one]
      _ = ((∏ j ∈ Finset.range (h + 1), (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X)) *
              negQBinomPS u 0 h) * negQBinomPS u s h := by rw [hsplit]; ring
      _ = negQBinomPS u s h := by rw [h0, one_mul]
  · have hsplit :
        ∏ j ∈ Finset.range s, (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X) =
          (∏ j ∈ Finset.Ico (h + 1) s, (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X)) *
            (∏ j ∈ Finset.range (h + 1), (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X)) := by
      rw [← Finset.prod_union]
      · congr 1
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_Ico] at hj1
        simp only [Finset.mem_range] at hj2
        omega
    rw [hsplit, mul_assoc, h0, mul_one]

/-- Lemma 5.1, Eq. (5.1): Exact triangular `q`-binomial inversion on extreme rays `c^{(m)}(u)`. -/
theorem lemma5_1_triangular_inversion (l : ℕ) (hl : 1 ≤ l) (u : ℝ) (hu : 0 < u)
    (m : Fin l) (s i : ℕ) (hs : s < l) (hi : i < l - s) :
    L_si l s i (extremeRay l u m) u =
      if i ≤ m.val ∧ m.val < l - s then
        u ^ (-(((m.val + 1 - s : ℤ) * (m.val - i : ℤ)))) * qBinom u (l - 1 - i - s) (m.val - i)
      else 0 := by
  have _ := hl
  have hu0 : u ≠ 0 := ne_of_gt hu
  by_cases him : i ≤ m.val
  · set d : ℕ := m.val - i
    set h : ℕ := l - 1 - m.val
    have hm_lt : m.val < l := m.isLt
    have hsum_hd : h + d = l - 1 - i := by omega
    have hs_le : s ≤ h + d := by omega
    have hLHS :
        L_si l s i (extremeRay l u m) u =
          u ^ (-(((m.val + 1 + h : ℕ) * d : ℕ) : ℤ)) *
            PowerSeries.coeff d
              ((∏ j ∈ Finset.range s, (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X)) *
                negQBinomPS u 0 h) := by
      rw [prod_range_cauchy_PS u hu s, PowerSeries.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hL :
          L_si l s i (extremeRay l u m) u =
            ∑ k ∈ Finset.range (d + 1),
              (-1 : ℝ) ^ k * u ^ (-(((l - s + 1) * k : ℕ) : ℤ)) * qBinom u s k *
                (u ^ (-(((m.val + 1) * (d - k) : ℕ) : ℤ)) * qBinom u (h + (d - k)) h) := by
        unfold L_si
        have h1 :
            ∑ k ∈ Finset.range (s + 1),
                (-1 : ℝ) ^ k * u ^ (-(((l - s + 1) * k : ℕ) : ℤ)) * qBinom u s k *
                  (if hk : i + k < l then extremeRay l u m ⟨i + k, hk⟩ else 0) =
              ∑ k ∈ Finset.range (min s d + 1),
                (-1 : ℝ) ^ k * u ^ (-(((l - s + 1) * k : ℕ) : ℤ)) * qBinom u s k *
                  (u ^ (-(((m.val + 1) * (d - k) : ℕ) : ℤ)) * qBinom u (h + (d - k)) h) := by
          rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left s d)))]
          · apply Finset.sum_congr rfl
            intro k hk
            have hk_le : k ≤ min s d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hk_d : k ≤ d := le_trans hk_le (Nat.min_le_right s d)
            have hik : i + k < l := by omega
            have hikm : i + k ≤ m.val := by omega
            rw [dite_eq_left hik]
            unfold extremeRay
            rw [ite_eq_left hikm]
            have he1 : m.val - (i + k) = d - k := by omega
            have he2 : l - 1 - (i + k) = h + (d - k) := by omega
            have hsym : qBinom u (h + (d - k)) (d - k) = qBinom u (h + (d - k)) h := by
              have hsub : h + (d - k) - (d - k) = h := Nat.add_sub_cancel h (d - k)
              simpa [hsub] using (qBinom_symm u (n := h + (d - k)) (k := d - k) (by omega)).symm
            rw [he1, he2, hsym]
          · intro k hk hnot
            have hk_gt : min s d < k := by
              rw [Finset.mem_range] at hnot; omega
            have hk_le_s : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hk_gt_d : d < k := by omega
            split_ifs with hik
            · unfold extremeRay
              have hnotle : ¬ ((⟨i + k, hik⟩ : Fin l).val ≤ m.val) := by
                change ¬ (i + k ≤ m.val); omega
              rw [ite_eq_right hnotle, mul_zero]
            · rw [mul_zero]
        have h2 :
            ∑ k ∈ Finset.range (d + 1),
                (-1 : ℝ) ^ k * u ^ (-(((l - s + 1) * k : ℕ) : ℤ)) * qBinom u s k *
                  (u ^ (-(((m.val + 1) * (d - k) : ℕ) : ℤ)) * qBinom u (h + (d - k)) h) =
              ∑ k ∈ Finset.range (min s d + 1),
                (-1 : ℝ) ^ k * u ^ (-(((l - s + 1) * k : ℕ) : ℤ)) * qBinom u s k *
                  (u ^ (-(((m.val + 1) * (d - k) : ℕ) : ℤ)) * qBinom u (h + (d - k)) h) := by
          symm
          apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_right s d)))
          intro k hk hnot
          have hk_le_d : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hk_gt : min s d < k := by
            rw [Finset.mem_range] at hnot; omega
          have hk_gt_s : s < k := by omega
          rw [qBinom_eq_zero_of_lt u hk_gt_s]
          ring
        rw [h1, h2]
      rw [hL, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk_d : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_range, negQBinomPS, PowerSeries.coeff_mk,
        Nat.add_zero, Nat.sub_zero]
      by_cases hks : k ≤ s
      · rw [ite_eq_left (Nat.lt_succ_of_le hks)]
        have hexp :
            u ^ (-(((l - s + 1) * k : ℕ) : ℤ)) * u ^ (-(((m.val + 1) * (d - k) : ℕ) : ℤ)) =
              u ^ (-(((m.val + 1 + h : ℕ) * d : ℕ) : ℤ)) *
                (u ^ (k * (s - 1)) * u ^ (h * (d - k))) := by
          rw [← zpow_add₀ hu0, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hu0, ← zpow_add₀ hu0]
          congr 1
          by_cases hs0 : s = 0
          · subst hs0
            have hk0 : k = 0 := by omega
            subst hk0
            simp only [Nat.sub_zero, mul_zero, zero_mul, Nat.cast_zero, neg_zero, zero_add]
            push_cast; ring
          · have hs1 : 1 ≤ s := by omega
            have hls : s ≤ l := by omega
            zify [hs1, hls, hk_d]
            have hl_eq : (l : ℤ) = (m.val : ℤ) + 1 + (h : ℤ) := by omega
            rw [hl_eq]
            ring
        calc
          (-1 : ℝ) ^ k * u ^ (-(((l - s + 1) * k : ℕ) : ℤ)) * qBinom u s k *
              (u ^ (-(((m.val + 1) * (d - k) : ℕ) : ℤ)) * qBinom u (h + (d - k)) h)
              = (-1 : ℝ) ^ k * (u ^ (-(((l - s + 1) * k : ℕ) : ℤ)) *
                  u ^ (-(((m.val + 1) * (d - k) : ℕ) : ℤ))) *
                qBinom u s k * qBinom u (h + (d - k)) h := by ring
          _ = u ^ (-(((m.val + 1 + h : ℕ) * d : ℕ) : ℤ)) *
                ((-1 : ℝ) ^ k * u ^ (k * (s - 1)) * qBinom u s k *
                  (u ^ (h * (d - k)) * qBinom u (h + (d - k)) h)) := by rw [hexp]; ring
      · rw [ite_eq_right (by omega), qBinom_eq_zero_of_lt u (by omega)]
        ring
    rw [hLHS, negQBinomPS_range_mul hu s h]
    by_cases hsh : s ≤ h
    · have hcond : i ≤ m.val ∧ m.val < l - s := ⟨him, by omega⟩
      rw [ite_eq_left hsh, ite_eq_left hcond]
      simp only [negQBinomPS, PowerSeries.coeff_mk]
      have hsym : qBinom u (h - s + d) (h - s) = qBinom u (l - 1 - i - s) (m.val - i) := by
        have he1 : h - s + d = l - 1 - i - s := by omega
        have he2 : h - s + d - (h - s) = m.val - i := by omega
        rw [← qBinom_symm u (n := h - s + d) (k := h - s) (by omega), he2, he1]
      rw [hsym, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hu0]
      congr 2
      have hd_cast : ((d : ℕ) : ℤ) = (m.val : ℤ) - (i : ℤ) := by omega
      push_cast
      rw [hd_cast]
      ring
    · have hcond : ¬ (i ≤ m.val ∧ m.val < l - s) := by omega
      rw [ite_eq_right hsh, ite_eq_right hcond]
      let P : Polynomial ℝ :=
        ∏ j ∈ Finset.Ico (h + 1) s, (1 - Polynomial.C (u ^ (2 * j)) * Polynomial.X)
      have hP_coe :
          (P : PowerSeries ℝ) =
            ∏ j ∈ Finset.Ico (h + 1) s, (1 - PowerSeries.C (u ^ (2 * j)) * PowerSeries.X) := by
        change Polynomial.coeToPowerSeries.ringHom P = _
        simp only [P, map_prod, map_sub, map_one, map_mul, map_pow,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
      rw [← hP_coe, Polynomial.coeff_coe]
      have hdeg : P.natDegree < d := by
        calc
          P.natDegree ≤ ∑ j ∈ Finset.Ico (h + 1) s,
              (1 - Polynomial.C (u ^ (2 * j)) * Polynomial.X).natDegree :=
            Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _j ∈ Finset.Ico (h + 1) s, 1 := by
            apply Finset.sum_le_sum
            intro j _
            have hle1 : (1 - Polynomial.C (u ^ (2 * j)) * Polynomial.X).natDegree ≤
                max (1 : Polynomial ℝ).natDegree
                  (Polynomial.C (u ^ (2 * j)) * Polynomial.X).natDegree :=
              Polynomial.natDegree_sub_le _ _
            have hle2 : (Polynomial.C (u ^ (2 * j)) * Polynomial.X).natDegree ≤ 1 := by
              calc
                (Polynomial.C (u ^ (2 * j)) * Polynomial.X).natDegree
                    ≤ (Polynomial.C (u ^ (2 * j))).natDegree + Polynomial.X.natDegree :=
                  Polynomial.natDegree_mul_le
                _ ≤ 0 + 1 := by simp
                _ = 1 := by omega
            simp only [Polynomial.natDegree_one] at hle1
            omega
          _ = (Finset.Ico (h + 1) s).card := by simp
          _ = s - (h + 1) := by rw [Nat.card_Ico]
          _ < d := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
  · have hcond : ¬ (i ≤ m.val ∧ m.val < l - s) := by omega
    rw [ite_eq_right hcond]
    unfold L_si
    apply Finset.sum_eq_zero
    intro k _
    split_ifs with hik
    · unfold extremeRay
      have hnotle : ¬ ((⟨i + k, hik⟩ : Fin l).val ≤ m.val) := by
        change ¬ (i + k ≤ m.val); omega
      rw [ite_eq_right hnotle, mul_zero]
    · rw [mul_zero]

/-- Lemma 5.1, Eq. (5.2): Exact top-row duality `L_{l - 1 - i, i}(c^{(m)}(u); u) = δ_{i, m}`. -/
theorem lemma5_1_top_duality (l : ℕ) (hl : 1 ≤ l) (u : ℝ) (hu : 0 < u) (i m : Fin l) :
    L_top l i (extremeRay l u m) u = if i = m then 1 else 0 := by
  unfold L_top
  have hs : l - 1 - i.val < l := by omega
  have hi : i.val < l - (l - 1 - i.val) := by omega
  rw [lemma5_1_triangular_inversion l hl u hu m (l - 1 - i.val) i.val hs hi]
  by_cases him : i = m
  · subst him
    have hcond : i.val ≤ i.val ∧ i.val < l - (l - 1 - i.val) := ⟨le_refl _, by omega⟩
    rw [ite_eq_left hcond, ite_eq_left rfl]
    simp [qBinom_zero_right hu]
  · have hcond : ¬ (i.val ≤ m.val ∧ m.val < l - (l - 1 - i.val)) := by
      intro ⟨h1, h2⟩
      apply him
      ext
      omega
    rw [ite_eq_right hcond, ite_eq_right him]

/-! ### Linearity of `L_si` / `L_top` and unique conical decomposition -/

theorem L_si_add (l s i : ℕ) (c d : Fin l → ℝ) (u : ℝ) :
    L_si l s i (c + d) u = L_si l s i c u + L_si l s i d u := by
  unfold L_si
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp [mul_add]

theorem L_si_smul (l s i : ℕ) (a : ℝ) (c : Fin l → ℝ) (u : ℝ) :
    L_si l s i (a • c) u = a * L_si l s i c u := by
  unfold L_si
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul]; ring
  · simp

theorem L_si_sub (l s i : ℕ) (c d : Fin l → ℝ) (u : ℝ) :
    L_si l s i (c - d) u = L_si l s i c u - L_si l s i d u := by
  rw [sub_eq_add_neg, show -d = (-1 : ℝ) • d by ext j; simp, L_si_add, L_si_smul]
  ring

theorem L_si_sum {ι : Type*} (S : Finset ι) (l s i : ℕ) (f : ι → Fin l → ℝ) (u : ℝ) :
    L_si l s i (∑ m ∈ S, f m) u = ∑ m ∈ S, L_si l s i (f m) u := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp [L_si]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, L_si_add, ih]

theorem L_top_add (l : ℕ) (i : Fin l) (c d : Fin l → ℝ) (u : ℝ) :
    L_top l i (c + d) u = L_top l i c u + L_top l i d u :=
  L_si_add l (l - 1 - i.val) i.val c d u

theorem L_top_smul (l : ℕ) (i : Fin l) (a : ℝ) (c : Fin l → ℝ) (u : ℝ) :
    L_top l i (a • c) u = a * L_top l i c u :=
  L_si_smul l (l - 1 - i.val) i.val a c u

theorem L_top_sub (l : ℕ) (i : Fin l) (c d : Fin l → ℝ) (u : ℝ) :
    L_top l i (c - d) u = L_top l i c u - L_top l i d u :=
  L_si_sub l (l - 1 - i.val) i.val c d u

theorem L_top_sum {ι : Type*} (S : Finset ι) (l : ℕ) (i : Fin l) (f : ι → Fin l → ℝ) (u : ℝ) :
    L_top l i (∑ m ∈ S, f m) u = ∑ m ∈ S, L_top l i (f m) u :=
  L_si_sum S l (l - 1 - i.val) i.val f u

/-- Injectivity of the top-row functional map `c ↦ (L_top l i c u)_i` by backward induction. -/
theorem eq_zero_of_L_top_eq_zero {l : ℕ} {u : ℝ} (hu : 0 < u) {c : Fin l → ℝ}
    (hc : ∀ i : Fin l, L_top l i c u = 0) : c = 0 := by
  have hback : ∀ t : ℕ, ∀ ht : t < l, c ⟨l - 1 - t, by omega⟩ = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      let idx : Fin l := ⟨l - 1 - t, by omega⟩
      have hL := hc idx
      unfold L_top L_si at hL
      have hs : l - 1 - idx.val = t := by simp only [idx]; omega
      rw [hs, Finset.sum_range_succ'] at hL
      have hrest :
          ∑ k ∈ Finset.range t,
              (-1 : ℝ) ^ (k + 1) * u ^ (-(((l - t + 1) * (k + 1) : ℕ) : ℤ)) *
                qBinom u t (k + 1) *
                (if h : idx.val + (k + 1) < l then c ⟨idx.val + (k + 1), h⟩ else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkt : k < t := Finset.mem_range.mp hk
        have hlt : idx.val + (k + 1) < l := by simp only [idx]; omega
        rw [dite_eq_left hlt]
        have hidx_eq : (⟨idx.val + (k + 1), hlt⟩ : Fin l) =
            ⟨l - 1 - (t - 1 - k), by omega⟩ := by
          ext; simp only [idx]; omega
        rw [hidx_eq, ih (t - 1 - k) (by omega) (by omega), mul_zero]
      rw [hrest, zero_add] at hL
      have hlt0 : idx.val + 0 < l := by simp only [add_zero]; exact idx.isLt
      rw [dite_eq_left hlt0] at hL
      simp only [pow_zero, mul_zero, Nat.cast_zero, neg_zero, zpow_zero, qBinom_zero_right hu,
        mul_one, one_mul] at hL
      exact hL
  ext i
  have h := hback (l - 1 - i.val) (by omega)
  have heq : (⟨l - 1 - (l - 1 - i.val), by omega⟩ : Fin l) = i := by
    apply Fin.ext
    dsimp
    omega
  rw [heq] at h
  exact h

/-- Unique decomposition of any vector `c : Fin l → ℝ` in the extreme-ray basis `extremeRay l u`. -/
theorem conical_expansion_of_L_top (l : ℕ) (hl : 1 ≤ l) (u : ℝ) (hu : 0 < u) (c : Fin l → ℝ) :
    c = ∑ m : Fin l, L_top l m c u • extremeRay l u m := by
  have hdiff : c - ∑ m : Fin l, L_top l m c u • extremeRay l u m = 0 := by
    apply eq_zero_of_L_top_eq_zero hu
    intro i
    rw [L_top_sub, L_top_sum]
    have hsum :
        ∑ m : Fin l, L_top l i (L_top l m c u • extremeRay l u m) u = L_top l i c u := by
      calc
        ∑ m : Fin l, L_top l i (L_top l m c u • extremeRay l u m) u
            = ∑ m : Fin l, L_top l m c u * L_top l i (extremeRay l u m) u := by
              apply Finset.sum_congr rfl
              intro m _
              exact L_top_smul l i (L_top l m c u) (extremeRay l u m) u
        _ = ∑ m : Fin l, L_top l m c u * (if i = m then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro m _
              rw [lemma5_1_top_duality l hl u hu i m]
        _ = L_top l i c u := by
              simp [mul_ite]
    rw [hsum, sub_self]
  exact sub_eq_zero.mp hdiff

end MatsuiMultistateASEP
