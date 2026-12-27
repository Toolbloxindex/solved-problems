module

public import CrampeVinetZaimi.AlgebraCore
public import CrampeVinetZaimi.SpinCombinatorics
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# AskeyWilsonDef: Literal Presentations and Explicit Centralizer Matrices

This module defines the exact Askey-Wilson algebra presentations from Crampé, Vinet, and Zaimi
(*Ann. Henri Poincaré* **22**, 2021, 3499-3528, `arXiv:2008.04905`) over any field `K` equipped
with a unit `q : Kˣ` that is not a root of unity, together with the explicit tridiagonal matrix
centralizer representation and surjective canonical homomorphisms:

1. **Quantum parameters:** `NotRootOfUnity q`, `mu q n = q^n + q^(-n)`, `qBr q n = q^n - q^(-n)`,
   `chi q tj = mu q (tj + 1)`, `T q = chi q 0`, `tq q = qBr q 1`, `Delta q = qBr q 2`, and the
   Askey-Wilson structure constants `awA0, awB0, awC0` and Casimir scalar `awOmegaVal`.
2. **Abstract `AW(3)` elimination and Casimir centrality:** over any `K`-algebra `R`, relations
   `(2.16)-(2.18)` are equivalent to the eliminated cubic relations `(3a)-(3b)` and imply exact
   centrality of the Askey-Wilson Casimir `awOmega`.
3. **Literal `FreeAlgebra` quotient presentations:**
   - `AWBlock K q tj₁ tj₂ tj₃ tk`: Definition 4.2 (`(2.16)-(2.19)` and `(4.28)-(4.30)`),
   - `AWBlockRepaired K q tj₁ tj₂ tj₃ tk`: Definition 4.2 with Casimir relation `(4.17)` adjoined,
   - `AWFull K q tj₁ tj₂ tj₃`: Definition 4.1 (`K` central, `(2.16)-(2.19)`, `(4.17)`, `(4.12)-(4.16)`).
4. **Explicit tridiagonal matrices `(awAmat, awBmat, awDmat, awDpmat)`:** verified directly to
   satisfy `(2.16)-(2.19)`, `(4.17)`, and exact characteristic polynomials (via 1-step Darboux
   factorization and `AlgebraCore.tridiag_charpoly_eq_of_prod_eq`), giving surjective canonical
   homomorphisms `φ_aw_block`, `φ_aw_repaired`, `φ_aw_sector`, and `φ_aw_full`.
-/

namespace CrampeVinetZaimi

open Polynomial
open CrampeVinetZaimi.AlgebraCore

/-! ## 1. Quantum Parameter Calculus over Arbitrary Fields -/

section QuantumParams

variable {K : Type*} [Field K]

/-- `q : Kˣ` is not a root of unity: `q^n ≠ 1` for every positive integer `n`. -/
def NotRootOfUnity (q : Kˣ) : Prop :=
  ∀ n : ℕ, 0 < n → (q : K) ^ n ≠ 1

/-- Symmetric quantum sum `μ(n) = q^n + q^(-n)` for `n : ℤ`. -/
def mu (q : Kˣ) (n : ℤ) : K := (q : K) ^ n + (q : K) ^ (-n)

/-- Symmetric quantum difference `[n]_q = q^n - q^(-n)` for `n : ℤ`. -/
def qBrZ (q : Kˣ) (n : ℤ) : K := (q : K) ^ n - (q : K) ^ (-n)

/-- Symmetric quantum difference `[n]_q = q^n - q^(-n)` for `n : ℕ`. -/
def qBr (q : Kˣ) (n : ℕ) : K := qBrZ q (n : ℤ)

/-- Quantum `U_q(sl_2)` Casimir eigenvalue `χ_j = q^(2j+1) + q^(-2j-1)` in doubled-spin `tj = 2j`. -/
def chi (q : Kˣ) (tj : ℕ) : K := mu q ((tj : ℤ) + 1)

/-- `T = χ_0 = q + q⁻¹`. -/
def T (q : Kˣ) : K := chi q 0

/-- `t_q = q - q⁻¹`. -/
def tq (q : Kˣ) : K := qBr q 1

/-- `Δ = q² - q⁻²`. -/
def Delta (q : Kˣ) : K := qBr q 2

/-- Pure scalar helper `sMu x = x + x⁻¹`. -/
def sMu (x : K) : K := x + x⁻¹

/-- Pure scalar helper `sBr x = x - x⁻¹`. -/
def sBr (x : K) : K := x - x⁻¹

theorem mu_eq_sMu (q : Kˣ) (n : ℤ) : mu q n = sMu ((q : K) ^ n) := by
  simp only [mu, sMu, zpow_neg]

theorem qBrZ_eq_sBr (q : Kˣ) (n : ℤ) : qBrZ q n = sBr ((q : K) ^ n) := by
  simp only [qBrZ, sBr, zpow_neg]

theorem qBr_eq_sBr (q : Kˣ) (n : ℕ) : qBr q n = sBr ((q : K) ^ (n : ℤ)) :=
  qBrZ_eq_sBr q (n : ℤ)

theorem mu_neg (q : Kˣ) (n : ℤ) : mu q (-n) = mu q n := by
  simp only [mu, neg_neg, add_comm]

theorem mu_zero (q : Kˣ) : mu q 0 = 2 := by
  simp only [mu, neg_zero, zpow_zero]; ring

theorem T_eq (q : Kˣ) : T q = (q : K) + (q : K)⁻¹ := by
  simp [T, chi, mu]

theorem tq_eq (q : Kˣ) : tq q = (q : K) - (q : K)⁻¹ := by
  simp [tq, qBr, qBrZ]

theorem Delta_eq (q : Kˣ) : Delta q = (q : K) ^ 2 - ((q : K) ^ 2)⁻¹ := by
  simp [Delta, qBr, qBrZ, zpow_neg]

theorem Delta_eq_tq_mul_T (q : Kˣ) : Delta q = tq q * T q := by
  have hq : (q : K) ≠ 0 := q.ne_zero
  rw [Delta_eq, tq_eq, T_eq]
  field_simp [hq]
  ring

theorem zpow_ne_one_of_ne_zero {q : Kˣ} (hq : NotRootOfUnity q) {n : ℤ} (hn : n ≠ 0) :
    (q : K) ^ n ≠ 1 := by
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hm : 0 < (-n).toNat := by omega
    have heq : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    intro h1
    have hinv : (q : K) ^ (-n) = 1 := by rw [zpow_neg, h1, inv_one]
    rw [← heq, zpow_natCast] at hinv
    exact hq (-n).toNat hm hinv
  · have hm : 0 < n.toNat := by omega
    have heq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    intro h1
    rw [← heq, zpow_natCast] at h1
    exact hq n.toNat hm h1

theorem qBrZ_ne_zero {q : Kˣ} (hq : NotRootOfUnity q) {n : ℤ} (hn : n ≠ 0) : qBrZ q n ≠ 0 := by
  intro h0
  simp only [qBrZ, sub_eq_zero] at h0
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have h2 : (q : K) ^ (2 * n) = 1 := by
    calc
      (q : K) ^ (2 * n) = (q : K) ^ (n + n) := by congr 1; ring
      _ = (q : K) ^ n * (q : K) ^ n := zpow_add₀ hq0 n n
      _ = (q : K) ^ (-n) * (q : K) ^ n := by rw [h0]
      _ = (q : K) ^ (-n + n) := (zpow_add₀ hq0 (-n) n).symm
      _ = 1 := by simp
  exact zpow_ne_one_of_ne_zero hq (by omega) h2

theorem qBr_ne_zero {q : Kˣ} (hq : NotRootOfUnity q) {n : ℕ} (hn : 0 < n) : qBr q n ≠ 0 :=
  qBrZ_ne_zero hq (by omega)

theorem tq_ne_zero {q : Kˣ} (hq : NotRootOfUnity q) : tq q ≠ 0 :=
  qBr_ne_zero hq (by omega)

theorem Delta_ne_zero {q : Kˣ} (hq : NotRootOfUnity q) : Delta q ≠ 0 :=
  qBr_ne_zero hq (by omega)

theorem T_ne_zero {q : Kˣ} (hq : NotRootOfUnity q) : T q ≠ 0 := by
  intro h0
  have hD := Delta_ne_zero hq
  rw [Delta_eq_tq_mul_T, h0, mul_zero] at hD
  exact hD rfl

theorem mu_sub_mu_ne_zero {q : Kˣ} (hq : NotRootOfUnity q) {a b : ℤ}
    (h1 : a ≠ b) (h2 : a ≠ -b) : mu q a - mu q b ≠ 0 := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hfac : mu q a - mu q b =
      (q : K) ^ b * ((q : K) ^ (a - b) - 1) * (1 - (q : K) ^ (-(a + b))) := by
    simp only [mu]
    have e1 : (q : K) ^ b * (q : K) ^ (a - b) = (q : K) ^ a := by
      rw [← zpow_add₀ hq0]; congr 1; ring
    have e2 : (q : K) ^ a * (q : K) ^ (-(a + b)) = (q : K) ^ (-b) := by
      rw [← zpow_add₀ hq0]; congr 1; ring
    have e3 : (q : K) ^ b * (q : K) ^ (-(a + b)) = (q : K) ^ (-a) := by
      rw [← zpow_add₀ hq0]; congr 1; ring
    calc
      (q : K) ^ a + (q : K) ^ (-a) - ((q : K) ^ b + (q : K) ^ (-b))
          = (q : K) ^ a - (q : K) ^ b - (q : K) ^ (-b) + (q : K) ^ (-a) := by ring
      _ = (q : K) ^ b * (q : K) ^ (a - b) - (q : K) ^ b -
            (q : K) ^ a * (q : K) ^ (-(a + b)) + (q : K) ^ b * (q : K) ^ (-(a + b)) := by
            rw [e1, e2, e3]
      _ = ((q : K) ^ b * (q : K) ^ (a - b) - (q : K) ^ b) * (1 - (q : K) ^ (-(a + b))) := by
            rw [← e1]; ring
      _ = (q : K) ^ b * ((q : K) ^ (a - b) - 1) * (1 - (q : K) ^ (-(a + b))) := by ring
  rw [hfac]
  refine mul_ne_zero (mul_ne_zero (zpow_ne_zero b hq0) ?_) ?_
  · exact sub_ne_zero.mpr (zpow_ne_one_of_ne_zero hq (by omega))
  · exact sub_ne_zero.mpr (zpow_ne_one_of_ne_zero hq (by omega)).symm

theorem chi_injective {q : Kˣ} (hq : NotRootOfUnity q) : Function.Injective (chi q) := by
  intro a b hab
  by_contra hne
  have h0 : mu q ((a : ℤ) + 1) - mu q ((b : ℤ) + 1) = 0 := sub_eq_zero.mpr hab
  exact mu_sub_mu_ne_zero hq (by omega) (by omega) h0

theorem chi_sq_sub_T_sq (q : Kˣ) (j : ℕ) :
    chi q j ^ 2 - T q ^ 2 = qBr q j * qBr q (j + 2) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  simp only [chi, T, mu, qBr, qBrZ, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_ofNat]
  have e1 : (q : K) ^ ((j : ℤ) + 1) = (q : K) ^ (j : ℤ) * (q : K) := by
    rw [zpow_add₀ hq0, zpow_one]
  have e2 : (q : K) ^ ((j : ℤ) + 2) = (q : K) ^ (j : ℤ) * (q : K) ^ 2 := by
    rw [zpow_add₀ hq0, zpow_ofNat]
  simp only [zpow_neg, e1, e2, zpow_one]
  have hu : (q : K) ^ (j : ℤ) ≠ 0 := zpow_ne_zero _ hq0
  field_simp [hq0, hu]
  ring

private lemma zpow_step1 (q : Kˣ) (n : ℤ) :
    (q : K) ^ (n + 1) = (q : K) * (q : K) ^ n := by
  rw [zpow_add₀ q.ne_zero, zpow_one, mul_comm]

private lemma zpow_step2 (q : Kˣ) (n : ℤ) :
    (q : K) ^ (n + 2) = (q : K) ^ 2 * (q : K) ^ n := by
  rw [zpow_add₀ q.ne_zero, zpow_ofNat, mul_comm]

private lemma zpow_step2_nat (q : Kˣ) (n : ℕ) :
    (q : K) ^ (((n + 2 : ℕ) : ℤ) + 1) = (q : K) ^ 2 * (q : K) ^ ((n : ℤ) + 1) := by
  rw [show (((n + 2 : ℕ) : ℤ) + 1) = ((n : ℤ) + 1) + 2 by omega]
  exact zpow_step2 q _

private lemma zpow_step3_nat (q : Kˣ) (n : ℕ) :
    (q : K) ^ ((n + 3 : ℕ) : ℤ) = (q : K) ^ 2 * (q : K) ^ ((n : ℤ) + 1) := by
  rw [show ((n + 3 : ℕ) : ℤ) = ((n : ℤ) + 1) + 2 by omega]
  exact zpow_step2 q _

theorem chi_sq_sub_T_sq_ne_zero {q : Kˣ} (hq : NotRootOfUnity q) {j : ℕ} (hj : 0 < j) :
    chi q j ^ 2 - T q ^ 2 ≠ 0 := by
  rw [chi_sq_sub_T_sq]
  exact mul_ne_zero (qBr_ne_zero hq hj) (qBr_ne_zero hq (by omega))

/-- Structure constants `a_0, b_0, c_0` of `AW(3)` in sector `(tj₁, tj₂, tj₃, tk)`. -/
def awA0 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : K :=
  chi q tj₁ * chi q tj₂ + chi q tj₃ * chi q tk

def awB0 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : K :=
  chi q tj₂ * chi q tj₃ + chi q tj₁ * chi q tk

def awC0 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : K :=
  chi q tj₁ * chi q tj₃ + chi q tj₂ * chi q tk

/-- Prescribed Casimir scalar `ω_k` of equation (4.17) in `arXiv:2008.04905`. -/
def awOmegaVal (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : K :=
  chi q tj₁ ^ 2 + chi q tj₂ ^ 2 + chi q tj₃ ^ 2 + chi q tk ^ 2 +
    chi q tj₁ * chi q tj₂ * chi q tj₃ * chi q tk - T q ^ 2

/-- Quantum `q`-commutator `[X, Y]_q = q X Y - q⁻¹ Y X`. -/
def qComm {R : Type*} [Ring R] [Algebra K R] (q : Kˣ) (X Y : R) : R :=
  (q : K) • (X * Y) - (q : K)⁻¹ • (Y * X)

/-- Askey-Wilson Casimir element `Ω` of equation (2.20) in `arXiv:2008.04905`. -/
def awOmega {R : Type*} [Ring R] [Algebra K R] (q : Kˣ) (a₀ b₀ c₀ : K) (A B D : R) : R :=
  ((q : K) * a₀) • A + ((q : K)⁻¹ * b₀) • B + ((q : K) * c₀) • D -
    ((q : K) ^ 2) • (A * A) - (((q : K) ^ 2)⁻¹) • (B * B) - ((q : K) ^ 2) • (D * D) -
    (q : K) • (A * B * D)

end QuantumParams

/-! ## 2. Abstract `AW(3)` Elimination and Casimir Centrality -/

section AbstractAW3

variable {K : Type*} [Field K] {R : Type*} [Ring R] [Algebra K R]

/-- Elimination of `D` from `(2.17)` and `(2.18)` yields equation `(3a)` of `RESULT.md`. -/
theorem aw_elim_3a {q : Kˣ} (hq : NotRootOfUnity q) (b₀ c₀ : K) (A B D : R)
    (h17 : B + (Delta q)⁻¹ • qComm q D A = (b₀ / T q) • 1)
    (h18 : D + (Delta q)⁻¹ • qComm q A B = (c₀ / T q) • 1) :
    ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (A * B * A) - B * (A * A) - A * A * B =
      (tq q ^ 2) • ((T q ^ 2) • B + c₀ • A - (T q * b₀) • 1) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hD : Delta q ≠ 0 := Delta_ne_zero hq
  have hT : T q ≠ 0 := T_ne_zero hq
  have hD_eq : D = (c₀ / T q) • 1 - (Delta q)⁻¹ • qComm q A B := by
    rw [← h18]; abel
  have h17' : (Delta q) • B + qComm q D A = (Delta q * (b₀ / T q)) • 1 := by
    have := congrArg ((Delta q) • ·) h17
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hD, one_smul] at this
    exact this
  rw [hD_eq] at h17'
  have hqCA : qComm q ((c₀ / T q) • 1 - (Delta q)⁻¹ • qComm q A B) A =
      (tq q * (c₀ / T q)) • A - (Delta q)⁻¹ • (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (A * B * A) -
        B * (A * A) - A * A * B) := by
    have h1 : qComm q ((c₀ / T q) • (1 : R)) A = (tq q * (c₀ / T q)) • A := by
      simp only [qComm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, ← sub_smul,
        tq_eq]
      congr 1; ring
    have h2 : qComm q (qComm q A B) A =
        ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (A * B * A) - B * (A * A) - A * A * B := by
      simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul]
      have hqq : (q : K) * (q : K) = (q : K) ^ 2 := (sq _).symm
      have hqiq : (q : K) * (q : K)⁻¹ = 1 := mul_inv_cancel₀ hq0
      have hqqi : (q : K)⁻¹ * (q : K) = 1 := inv_mul_cancel₀ hq0
      have hqi2 : (q : K)⁻¹ * (q : K)⁻¹ = ((q : K) ^ 2)⁻¹ := by field_simp [hq0]
      simp only [hqq, hqiq, hqqi, hqi2, one_smul, add_smul, mul_assoc]
      abel
    have hlin : qComm q ((c₀ / T q) • 1 - (Delta q)⁻¹ • qComm q A B) A =
        qComm q ((c₀ / T q) • (1 : R)) A - (Delta q)⁻¹ • qComm q (qComm q A B) A := by
      simp only [qComm, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
      have hc : ∀ c : K, (q : K) * ((Delta q)⁻¹ * c) = (Delta q)⁻¹ * ((q : K) * c) := fun _ => by ring
      have hc' : ∀ c : K, (q : K)⁻¹ * ((Delta q)⁻¹ * c) = (Delta q)⁻¹ * ((q : K)⁻¹ * c) := fun _ => by ring
      simp only [hc, hc']
      abel
    rw [hlin, h1, h2]
  rw [hqCA] at h17'
  have hmul := congrArg ((Delta q) • ·) h17'
  simp only [smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hD, one_smul] at hmul
  have hc0 : Delta q * ((Delta q)⁻¹ * ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹)) =
      (q : K) ^ 2 + ((q : K) ^ 2)⁻¹ := by
    rw [← mul_assoc, mul_inv_cancel₀ hD, one_mul]
  have hc1 : Delta q * Delta q = tq q ^ 2 * T q ^ 2 := by
    rw [Delta_eq_tq_mul_T]; ring
  have hc2 : Delta q * (tq q * (c₀ / T q)) = tq q ^ 2 * c₀ := by
    rw [Delta_eq_tq_mul_T]; field_simp [hT]
  have hc3 : Delta q * (Delta q * (b₀ / T q)) = tq q ^ 2 * (T q * b₀) := by
    rw [Delta_eq_tq_mul_T]; field_simp [hT]
  rw [hc0, hc1, hc2, hc3] at hmul
  simp only [smul_add, smul_sub, smul_smul]
  rw [← hmul]
  abel

/-- Converse: `(2.18)` and `(3a)` together imply `(2.17)`. -/
theorem aw_rel217_of_3a {q : Kˣ} (hq : NotRootOfUnity q) (b₀ c₀ : K) (A B D : R)
    (h18 : D = (c₀ / T q) • 1 - (Delta q)⁻¹ • qComm q A B)
    (h3a : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (A * B * A) - B * (A * A) - A * A * B =
      (tq q ^ 2) • ((T q ^ 2) • B + c₀ • A - (T q * b₀) • 1)) :
    B + (Delta q)⁻¹ • qComm q D A = (b₀ / T q) • 1 := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hD : Delta q ≠ 0 := Delta_ne_zero hq
  have hT : T q ≠ 0 := T_ne_zero hq
  have hqCA : qComm q D A =
      (tq q * (c₀ / T q)) • A - (Delta q)⁻¹ • (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (A * B * A) -
        B * (A * A) - A * A * B) := by
    rw [h18]
    have h1 : qComm q ((c₀ / T q) • (1 : R)) A = (tq q * (c₀ / T q)) • A := by
      simp only [qComm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, ← sub_smul,
        tq_eq]
      congr 1; ring
    have h2 : qComm q (qComm q A B) A =
        ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (A * B * A) - B * (A * A) - A * A * B := by
      simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul]
      have hqq : (q : K) * (q : K) = (q : K) ^ 2 := (sq _).symm
      have hqiq : (q : K) * (q : K)⁻¹ = 1 := mul_inv_cancel₀ hq0
      have hqqi : (q : K)⁻¹ * (q : K) = 1 := inv_mul_cancel₀ hq0
      have hqi2 : (q : K)⁻¹ * (q : K)⁻¹ = ((q : K) ^ 2)⁻¹ := by field_simp [hq0]
      simp only [hqq, hqiq, hqqi, hqi2, one_smul, add_smul, mul_assoc]
      abel
    have hlin : qComm q ((c₀ / T q) • 1 - (Delta q)⁻¹ • qComm q A B) A =
        qComm q ((c₀ / T q) • (1 : R)) A - (Delta q)⁻¹ • qComm q (qComm q A B) A := by
      simp only [qComm, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
      have hc : ∀ c : K, (q : K) * ((Delta q)⁻¹ * c) = (Delta q)⁻¹ * ((q : K) * c) := fun _ => by ring
      have hc' : ∀ c : K, (q : K)⁻¹ * ((Delta q)⁻¹ * c) = (Delta q)⁻¹ * ((q : K)⁻¹ * c) := fun _ => by ring
      simp only [hc, hc']
      abel
    rw [hlin, h1, h2]
  rw [hqCA, h3a]
  simp only [smul_sub, smul_add, smul_smul]
  have hc1 : (Delta q)⁻¹ * ((Delta q)⁻¹ * (tq q ^ 2 * T q ^ 2)) = 1 := by
    rw [Delta_eq_tq_mul_T]; field_simp [tq_ne_zero hq, hT]
  have hc2 : (Delta q)⁻¹ * (tq q * (c₀ / T q)) = (Delta q)⁻¹ * ((Delta q)⁻¹ * (tq q ^ 2 * c₀)) := by
    rw [Delta_eq_tq_mul_T]; field_simp [tq_ne_zero hq, hT]
  have hc3 : (Delta q)⁻¹ * ((Delta q)⁻¹ * (tq q ^ 2 * (T q * b₀))) = b₀ / T q := by
    rw [Delta_eq_tq_mul_T]; field_simp [tq_ne_zero hq, hT]
  rw [hc1, hc2, hc3, one_smul]
  abel

/-- Elimination of `D` from `(2.16)` and `(2.18)` yields equation `(3b)` of `RESULT.md`. -/
theorem aw_elim_3b {q : Kˣ} (hq : NotRootOfUnity q) (a₀ c₀ : K) (A B D : R)
    (h16 : A + (Delta q)⁻¹ • qComm q B D = (a₀ / T q) • 1)
    (h18 : D + (Delta q)⁻¹ • qComm q A B = (c₀ / T q) • 1) :
    ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (B * A * B) - B * B * A - A * (B * B) =
      (tq q ^ 2) • ((T q ^ 2) • A + c₀ • B - (T q * a₀) • 1) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hD : Delta q ≠ 0 := Delta_ne_zero hq
  have hT : T q ≠ 0 := T_ne_zero hq
  have hD_eq : D = (c₀ / T q) • 1 - (Delta q)⁻¹ • qComm q A B := by
    rw [← h18]; abel
  have h16' : (Delta q) • A + qComm q B D = (Delta q * (a₀ / T q)) • 1 := by
    have := congrArg ((Delta q) • ·) h16
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hD, one_smul] at this
    exact this
  rw [hD_eq] at h16'
  have hqCB : qComm q B ((c₀ / T q) • 1 - (Delta q)⁻¹ • qComm q A B) =
      (tq q * (c₀ / T q)) • B - (Delta q)⁻¹ • (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (B * A * B) -
        B * B * A - A * (B * B)) := by
    have h1 : qComm q B ((c₀ / T q) • (1 : R)) = (tq q * (c₀ / T q)) • B := by
      simp only [qComm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, ← sub_smul,
        tq_eq]
      congr 1; ring
    have h2 : qComm q B (qComm q A B) =
        ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (B * A * B) - B * B * A - A * (B * B) := by
      simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul]
      have hqq : (q : K) * (q : K) = (q : K) ^ 2 := (sq _).symm
      have hqiq : (q : K) * (q : K)⁻¹ = 1 := mul_inv_cancel₀ hq0
      have hqqi : (q : K)⁻¹ * (q : K) = 1 := inv_mul_cancel₀ hq0
      have hqi2 : (q : K)⁻¹ * (q : K)⁻¹ = ((q : K) ^ 2)⁻¹ := by field_simp [hq0]
      simp only [hqq, hqiq, hqqi, hqi2, one_smul, add_smul, mul_assoc]
      abel
    have hlin : qComm q B ((c₀ / T q) • 1 - (Delta q)⁻¹ • qComm q A B) =
        qComm q B ((c₀ / T q) • (1 : R)) - (Delta q)⁻¹ • qComm q B (qComm q A B) := by
      simp only [qComm, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
      have hc : ∀ c : K, (q : K) * ((Delta q)⁻¹ * c) = (Delta q)⁻¹ * ((q : K) * c) := fun _ => by ring
      have hc' : ∀ c : K, (q : K)⁻¹ * ((Delta q)⁻¹ * c) = (Delta q)⁻¹ * ((q : K)⁻¹ * c) := fun _ => by ring
      simp only [hc, hc']
      abel
    rw [hlin, h1, h2]
  rw [hqCB] at h16'
  have hmul := congrArg ((Delta q) • ·) h16'
  simp only [smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hD, one_smul] at hmul
  have hc0 : Delta q * ((Delta q)⁻¹ * ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹)) =
      (q : K) ^ 2 + ((q : K) ^ 2)⁻¹ := by
    rw [← mul_assoc, mul_inv_cancel₀ hD, one_mul]
  have hc1 : Delta q * Delta q = tq q ^ 2 * T q ^ 2 := by
    rw [Delta_eq_tq_mul_T]; ring
  have hc2 : Delta q * (tq q * (c₀ / T q)) = tq q ^ 2 * c₀ := by
    rw [Delta_eq_tq_mul_T]; field_simp [hT]
  have hc3 : Delta q * (Delta q * (a₀ / T q)) = tq q ^ 2 * (T q * a₀) := by
    rw [Delta_eq_tq_mul_T]; field_simp [hT]
  rw [hc0, hc1, hc2, hc3] at hmul
  simp only [smul_add, smul_sub, smul_smul]
  rw [← hmul]
  abel

/-- Converse: `(2.18)` and `(3b)` together imply `(2.16)`. -/
theorem aw_rel216_of_3b {q : Kˣ} (hq : NotRootOfUnity q) (a₀ c₀ : K) (A B D : R)
    (h18 : D = (c₀ / T q) • 1 - (Delta q)⁻¹ • qComm q A B)
    (h3b : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (B * A * B) - B * B * A - A * (B * B) =
      (tq q ^ 2) • ((T q ^ 2) • A + c₀ • B - (T q * a₀) • 1)) :
    A + (Delta q)⁻¹ • qComm q B D = (a₀ / T q) • 1 := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hD : Delta q ≠ 0 := Delta_ne_zero hq
  have hT : T q ≠ 0 := T_ne_zero hq
  have hqCB : qComm q B D =
      (tq q * (c₀ / T q)) • B - (Delta q)⁻¹ • (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (B * A * B) -
        B * B * A - A * (B * B)) := by
    rw [h18]
    have h1 : qComm q B ((c₀ / T q) • (1 : R)) = (tq q * (c₀ / T q)) • B := by
      simp only [qComm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, ← sub_smul,
        tq_eq]
      congr 1; ring
    have h2 : qComm q B (qComm q A B) =
        ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (B * A * B) - B * B * A - A * (B * B) := by
      simp only [qComm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul]
      have hqq : (q : K) * (q : K) = (q : K) ^ 2 := (sq _).symm
      have hqiq : (q : K) * (q : K)⁻¹ = 1 := mul_inv_cancel₀ hq0
      have hqqi : (q : K)⁻¹ * (q : K) = 1 := inv_mul_cancel₀ hq0
      have hqi2 : (q : K)⁻¹ * (q : K)⁻¹ = ((q : K) ^ 2)⁻¹ := by field_simp [hq0]
      simp only [hqq, hqiq, hqqi, hqi2, one_smul, add_smul, mul_assoc]
      abel
    have hlin : qComm q B ((c₀ / T q) • 1 - (Delta q)⁻¹ • qComm q A B) =
        qComm q B ((c₀ / T q) • (1 : R)) - (Delta q)⁻¹ • qComm q B (qComm q A B) := by
      simp only [qComm, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
      have hc : ∀ c : K, (q : K) * ((Delta q)⁻¹ * c) = (Delta q)⁻¹ * ((q : K) * c) := fun _ => by ring
      have hc' : ∀ c : K, (q : K)⁻¹ * ((Delta q)⁻¹ * c) = (Delta q)⁻¹ * ((q : K)⁻¹ * c) := fun _ => by ring
      simp only [hc, hc']
      abel
    rw [hlin, h1, h2]
  rw [hqCB, h3b]
  simp only [smul_sub, smul_add, smul_smul]
  have hc1 : (Delta q)⁻¹ * ((Delta q)⁻¹ * (tq q ^ 2 * T q ^ 2)) = 1 := by
    rw [Delta_eq_tq_mul_T]; field_simp [tq_ne_zero hq, hT]
  have hc2 : (Delta q)⁻¹ * (tq q * (c₀ / T q)) = (Delta q)⁻¹ * ((Delta q)⁻¹ * (tq q ^ 2 * c₀)) := by
    rw [Delta_eq_tq_mul_T]; field_simp [tq_ne_zero hq, hT]
  have hc3 : (Delta q)⁻¹ * ((Delta q)⁻¹ * (tq q ^ 2 * (T q * a₀))) = a₀ / T q := by
    rw [Delta_eq_tq_mul_T]; field_simp [tq_ne_zero hq, hT]
  rw [hc1, hc2, hc3, one_smul]
  abel

/-- Cyclic invariance of `awOmega`: `Ω(A, B, D) = Ω(B, D, A)` under `(2.17)-(2.18)`. -/
theorem awOmega_cyclic {q : Kˣ} (hq : NotRootOfUnity q) (a₀ b₀ c₀ : K) (A B D : R)
    (h17 : B + (Delta q)⁻¹ • qComm q D A = (b₀ / T q) • 1)
    (h18 : D + (Delta q)⁻¹ • qComm q A B = (c₀ / T q) • 1) :
    awOmega q a₀ b₀ c₀ A B D = awOmega q b₀ c₀ a₀ B D A := by
  have hD : Delta q ≠ 0 := Delta_ne_zero hq
  have hT : T q ≠ 0 := T_ne_zero hq
  have hR2 : qComm q D A + (Delta q) • B - (Delta q * (b₀ / T q)) • 1 = 0 := by
    have := congrArg ((Delta q) • ·) h17
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hD, one_smul] at this
    rw [← sub_eq_zero] at this
    rw [← this]; abel
  have hR3 : qComm q A B + (Delta q) • D - (Delta q * (c₀ / T q)) • 1 = 0 := by
    have := congrArg ((Delta q) • ·) h18
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hD, one_smul] at this
    rw [← sub_eq_zero] at this
    rw [← this]; abel
  have hzero : -(qComm q A B + (Delta q) • D - (Delta q * (c₀ / T q)) • 1) * D +
      B * (qComm q D A + (Delta q) • B - (Delta q * (b₀ / T q)) • 1) = 0 := by
    rw [hR3, hR2, neg_zero, zero_mul, mul_zero, add_zero]
  rw [← sub_eq_zero, ← hzero]
  simp only [awOmega, qComm, add_mul, mul_add, sub_mul, mul_sub, neg_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
  have hDT_b : Delta q * (b₀ / T q) = ((q : K) - (q : K)⁻¹) * b₀ := by
    rw [Delta_eq_tq_mul_T, tq_eq]; field_simp [hT]
  have hDT_c : Delta q * (c₀ / T q) = ((q : K) - (q : K)⁻¹) * c₀ := by
    rw [Delta_eq_tq_mul_T, tq_eq]; field_simp [hT]
  have hD_eq : Delta q = (q : K) ^ 2 - ((q : K) ^ 2)⁻¹ := Delta_eq q
  rw [hDT_b, hDT_c, hD_eq]
  simp only [sub_mul, sub_smul]
  abel

/-- `A` commutes with `awOmega` under `(2.17)-(2.18)`. -/
theorem awOmega_comm_A {q : Kˣ} (hq : NotRootOfUnity q) (a₀ b₀ c₀ : K) (A B D : R)
    (h17 : B + (Delta q)⁻¹ • qComm q D A = (b₀ / T q) • 1)
    (h18 : D + (Delta q)⁻¹ • qComm q A B = (c₀ / T q) • 1) :
    A * awOmega q a₀ b₀ c₀ A B D = awOmega q a₀ b₀ c₀ A B D * A := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hD : Delta q ≠ 0 := Delta_ne_zero hq
  have hT : T q ≠ 0 := T_ne_zero hq
  have hR2 : qComm q D A + (Delta q) • B - (Delta q * (b₀ / T q)) • 1 = 0 := by
    have := congrArg ((Delta q) • ·) h17
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hD, one_smul] at this
    rw [← sub_eq_zero] at this
    rw [← this]; abel
  have hR3 : qComm q A B + (Delta q) • D - (Delta q * (c₀ / T q)) • 1 = 0 := by
    have := congrArg ((Delta q) • ·) h18
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hD, one_smul] at this
    rw [← sub_eq_zero] at this
    rw [← this]; abel
  let R2 := qComm q D A + (Delta q) • B - (Delta q * (b₀ / T q)) • 1
  let R3 := qComm q A B + (Delta q) • D - (Delta q * (c₀ / T q)) • 1
  have hid : A * awOmega q b₀ c₀ a₀ B D A - awOmega q a₀ b₀ c₀ A B D * A +
      ((q : K) • (R3 * B) + (q : K)⁻¹ • (B * R3) - (q : K)⁻¹ • (R2 * D) - (q : K) • (D * R2) -
        b₀ • R3 + c₀ • R2) = 0 := by
    simp only [awOmega, R2, R3, qComm, add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, one_mul, mul_one, mul_assoc]
    have hqq : (q : K) * (q : K) = (q : K) ^ 2 := (sq _).symm
    have hqiq : (q : K) * (q : K)⁻¹ = 1 := mul_inv_cancel₀ hq0
    have hqqi : (q : K)⁻¹ * (q : K) = 1 := inv_mul_cancel₀ hq0
    have hqi2 : (q : K)⁻¹ * (q : K)⁻¹ = ((q : K) ^ 2)⁻¹ := by field_simp [hq0]
    have hDT_b : Delta q * (b₀ / T q) = ((q : K) - (q : K)⁻¹) * b₀ := by
      rw [Delta_eq_tq_mul_T, tq_eq]; field_simp [hT]
    have hDT_c : Delta q * (c₀ / T q) = ((q : K) - (q : K)⁻¹) * c₀ := by
      rw [Delta_eq_tq_mul_T, tq_eq]; field_simp [hT]
    have h1_cancel :
        b₀ * (Delta q * (c₀ / T q)) - c₀ * (Delta q * (b₀ / T q)) = 0 := by ring
    have hq_b0 : (q : K) * b₀ = b₀ * (q : K) := mul_comm _ _
    have hqi_b0 : (q : K)⁻¹ * b₀ = b₀ * (q : K)⁻¹ := mul_comm _ _
    have hq_c0 : (q : K) * c₀ = c₀ * (q : K) := mul_comm _ _
    have hqi_c0 : (q : K)⁻¹ * c₀ = c₀ * (q : K)⁻¹ := mul_comm _ _
    simp only [hqq, hqiq, hqqi, hqi2, one_smul]
    have hB_term : ((q : K) * b₀) • (A * B) - ((q : K)⁻¹ * b₀) • (B * A) +
        ((q : K)⁻¹ * c₀) • (A * D) - ((q : K) * c₀) • (D * A) -
        ((q : K) * (Delta q * (c₀ / T q))) • B - ((q : K)⁻¹ * (Delta q * (c₀ / T q))) • B +
        ((q : K)⁻¹ * (Delta q * (b₀ / T q))) • D + ((q : K) * (Delta q * (b₀ / T q))) • D -
        (b₀ * (q : K)) • (A * B) + (b₀ * (q : K)⁻¹) • (B * A) - (b₀ * Delta q) • D +
        (b₀ * (Delta q * (c₀ / T q))) • (1 : R) +
        (c₀ * (q : K)) • (D * A) - (c₀ * (q : K)⁻¹) • (A * D) + (c₀ * Delta q) • B -
        (c₀ * (Delta q * (b₀ / T q))) • (1 : R) =
        (-(q : K) * (Delta q * (c₀ / T q)) - (q : K)⁻¹ * (Delta q * (c₀ / T q)) + c₀ * Delta q) • B +
        ((q : K)⁻¹ * (Delta q * (b₀ / T q)) + (q : K) * (Delta q * (b₀ / T q)) - b₀ * Delta q) • D +
        (b₀ * (Delta q * (c₀ / T q)) - c₀ * (Delta q * (b₀ / T q))) • (1 : R) := by
      simp only [add_smul, sub_smul, neg_mul, neg_smul, hq_b0, hqi_b0, hq_c0, hqi_c0]
      abel
    have hB_zero :
        -(q : K) * (Delta q * (c₀ / T q)) - (q : K)⁻¹ * (Delta q * (c₀ / T q)) + c₀ * Delta q = 0 := by
      rw [hDT_c, Delta_eq]; field_simp [hq0]; ring
    have hD_zero :
        (q : K)⁻¹ * (Delta q * (b₀ / T q)) + (q : K) * (Delta q * (b₀ / T q)) - b₀ * Delta q = 0 := by
      rw [hDT_b, Delta_eq]; field_simp [hq0]; ring
    rw [hB_zero, hD_zero, h1_cancel, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hB_term
    rw [← hB_term]
    abel
  have hzero : (q : K) • (R3 * B) + (q : K)⁻¹ • (B * R3) - (q : K)⁻¹ • (R2 * D) -
      (q : K) • (D * R2) - b₀ • R3 + c₀ • R2 = 0 := by
    simp only [R2, R3, hR2, hR3, zero_mul, mul_zero, smul_zero, add_zero, sub_zero]
  rw [hzero, add_zero, sub_eq_zero] at hid
  conv_lhs => rw [awOmega_cyclic hq a₀ b₀ c₀ A B D h17 h18]
  exact hid

/-- `B` commutes with `awOmega` under `(2.16)-(2.18)`. -/
theorem awOmega_comm_B {q : Kˣ} (hq : NotRootOfUnity q) (a₀ b₀ c₀ : K) (A B D : R)
    (h16 : A + (Delta q)⁻¹ • qComm q B D = (a₀ / T q) • 1)
    (h17 : B + (Delta q)⁻¹ • qComm q D A = (b₀ / T q) • 1)
    (h18 : D + (Delta q)⁻¹ • qComm q A B = (c₀ / T q) • 1) :
    B * awOmega q a₀ b₀ c₀ A B D = awOmega q a₀ b₀ c₀ A B D * B := by
  rw [awOmega_cyclic hq a₀ b₀ c₀ A B D h17 h18]
  exact awOmega_comm_A hq b₀ c₀ a₀ B D A h18 h16

/-- `D` commutes with `awOmega` under `(2.16)-(2.18)`. -/
theorem awOmega_comm_D {q : Kˣ} (hq : NotRootOfUnity q) (a₀ b₀ c₀ : K) (A B D : R)
    (h16 : A + (Delta q)⁻¹ • qComm q B D = (a₀ / T q) • 1)
    (h17 : B + (Delta q)⁻¹ • qComm q D A = (b₀ / T q) • 1)
    (h18 : D + (Delta q)⁻¹ • qComm q A B = (c₀ / T q) • 1) :
    D * awOmega q a₀ b₀ c₀ A B D = awOmega q a₀ b₀ c₀ A B D * D := by
  rw [awOmega_cyclic hq a₀ b₀ c₀ A B D h17 h18,
    awOmega_cyclic hq b₀ c₀ a₀ B D A h18 h16]
  exact awOmega_comm_A hq c₀ a₀ b₀ D A B h16 h17

end AbstractAW3

/-! ## 3. Literal `FreeAlgebra` Presentations (Definitions 4.1, 4.2, and Repaired 4.2) -/

section LiteralPresentations

variable (K : Type*) [Field K]

/-- Generators `A, B, D, D'` of the block presentations (`AWBlock`, `AWBlockRepaired`). -/
noncomputable def awGenA : FreeAlgebra K (Fin 4) := FreeAlgebra.ι K 0
noncomputable def awGenB : FreeAlgebra K (Fin 4) := FreeAlgebra.ι K 1
noncomputable def awGenD : FreeAlgebra K (Fin 4) := FreeAlgebra.ι K 2
noncomputable def awGenDp : FreeAlgebra K (Fin 4) := FreeAlgebra.ι K 3

/-- Literal defining relations of Definition 4.2 (`(2.16)-(2.19)` and `(4.28)-(4.30)` in
Crampé-Vinet-Zaimi, `arXiv:2008.04905`). Note that the Casimir relation `(4.17)` is absent. -/
noncomputable def relSetAWBlock (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : Set (FreeAlgebra K (Fin 4)) :=
  let A := awGenA K; let B := awGenB K; let D := awGenD K; let Dp := awGenDp K
  let a₀ := awA0 q tj₁ tj₂ tj₃ tk
  let b₀ := awB0 q tj₁ tj₂ tj₃ tk
  let c₀ := awC0 q tj₁ tj₂ tj₃ tk
  { A + (Delta q)⁻¹ • qComm q B D - (a₀ / T q) • 1,
    B + (Delta q)⁻¹ • qComm q D A - (b₀ / T q) • 1,
    D + (Delta q)⁻¹ • qComm q A B - (c₀ / T q) • 1,
    Dp + (Delta q)⁻¹ • qComm q B A - (c₀ / T q) • 1,
    Polynomial.aeval A (splitPoly (channelA tj₁ tj₂ tj₃ tk) (chi q)),
    Polynomial.aeval B (splitPoly (channelB tj₁ tj₂ tj₃ tk) (chi q)),
    Polynomial.aeval D (splitPoly (channelD tj₁ tj₂ tj₃ tk) (chi q)),
    Polynomial.aeval Dp (splitPoly (channelD tj₁ tj₂ tj₃ tk) (chi q)) }

/-- Literal Definition 4.2 block quotient algebra `AW̄^k(tj₁/2, tj₂/2, tj₃/2)`. -/
abbrev AWBlock (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :=
  FreeAlgebra K (Fin 4) ⧸ (TwoSidedIdeal.span (relSetAWBlock K q tj₁ tj₂ tj₃ tk)).asIdeal

noncomputable def mkAWBlock (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    FreeAlgebra K (Fin 4) →ₐ[K] AWBlock K q tj₁ tj₂ tj₃ tk :=
  Ideal.Quotient.mkₐ K (TwoSidedIdeal.span (relSetAWBlock K q tj₁ tj₂ tj₃ tk)).asIdeal

noncomputable def awbA (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : AWBlock K q tj₁ tj₂ tj₃ tk :=
  mkAWBlock K q tj₁ tj₂ tj₃ tk (awGenA K)
noncomputable def awbB (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : AWBlock K q tj₁ tj₂ tj₃ tk :=
  mkAWBlock K q tj₁ tj₂ tj₃ tk (awGenB K)
noncomputable def awbD (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : AWBlock K q tj₁ tj₂ tj₃ tk :=
  mkAWBlock K q tj₁ tj₂ tj₃ tk (awGenD K)
noncomputable def awbDp (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : AWBlock K q tj₁ tj₂ tj₃ tk :=
  mkAWBlock K q tj₁ tj₂ tj₃ tk (awGenDp K)

/-- Defining relations of the repaired block presentation: Definition 4.2 plus `(4.17)`. -/
noncomputable def relSetAWBlockRepaired (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    Set (FreeAlgebra K (Fin 4)) :=
  insert
    (awOmega q (awA0 q tj₁ tj₂ tj₃ tk) (awB0 q tj₁ tj₂ tj₃ tk) (awC0 q tj₁ tj₂ tj₃ tk)
      (awGenA K) (awGenB K) (awGenD K) - awOmegaVal q tj₁ tj₂ tj₃ tk • 1)
    (relSetAWBlock K q tj₁ tj₂ tj₃ tk)

/-- Repaired block quotient algebra (Definition 4.2 with `(4.17)` adjoined, Theorem 4). -/
abbrev AWBlockRepaired (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :=
  FreeAlgebra K (Fin 4) ⧸
    (TwoSidedIdeal.span (relSetAWBlockRepaired K q tj₁ tj₂ tj₃ tk)).asIdeal

noncomputable def mkAWBlockRepaired (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    FreeAlgebra K (Fin 4) →ₐ[K] AWBlockRepaired K q tj₁ tj₂ tj₃ tk :=
  Ideal.Quotient.mkₐ K
    (TwoSidedIdeal.span (relSetAWBlockRepaired K q tj₁ tj₂ tj₃ tk)).asIdeal

noncomputable def awrA (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : AWBlockRepaired K q tj₁ tj₂ tj₃ tk :=
  mkAWBlockRepaired K q tj₁ tj₂ tj₃ tk (awGenA K)
noncomputable def awrB (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : AWBlockRepaired K q tj₁ tj₂ tj₃ tk :=
  mkAWBlockRepaired K q tj₁ tj₂ tj₃ tk (awGenB K)
noncomputable def awrD (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : AWBlockRepaired K q tj₁ tj₂ tj₃ tk :=
  mkAWBlockRepaired K q tj₁ tj₂ tj₃ tk (awGenD K)
noncomputable def awrDp (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) : AWBlockRepaired K q tj₁ tj₂ tj₃ tk :=
  mkAWBlockRepaired K q tj₁ tj₂ tj₃ tk (awGenDp K)

/-- Generators `A, B, D, D', K` of the full Definition 4.1 quotient `AWFull`. -/
noncomputable def awfGenA : FreeAlgebra K (Fin 5) := FreeAlgebra.ι K 0
noncomputable def awfGenB : FreeAlgebra K (Fin 5) := FreeAlgebra.ι K 1
noncomputable def awfGenD : FreeAlgebra K (Fin 5) := FreeAlgebra.ι K 2
noncomputable def awfGenDp : FreeAlgebra K (Fin 5) := FreeAlgebra.ι K 3
noncomputable def awfGenK : FreeAlgebra K (Fin 5) := FreeAlgebra.ι K 4

open Classical in
/-- Joint-difference eigenvalue set `{χ_k - χ_j | (j, k) ∈ admissiblePairs a b c}` for `(4.14)-(4.16)`. -/
noncomputable def awDiffSet {K : Type*} [Field K] (q : Kˣ) (a b c : ℕ) : Finset K :=
  (admissiblePairs a b c).image (fun p => chi q p.2 - chi q p.1)

/-- Literal defining relations of Definition 4.1 (`K` central, `(2.16)-(2.19)`, `(4.17)`, and
`(4.12)-(4.16)` of Crampé-Vinet-Zaimi, `arXiv:2008.04905`). -/
noncomputable def relSetAWFull (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) : Set (FreeAlgebra K (Fin 5)) :=
  let A := awfGenA K; let B := awfGenB K; let D := awfGenD K
  let Dp := awfGenDp K; let fK := awfGenK K
  let α₁ := chi q tj₁; let α₂ := chi q tj₂; let α₃ := chi q tj₃
  let fA0 := (α₁ * α₂) • (1 : FreeAlgebra K (Fin 5)) + α₃ • fK
  let fB0 := (α₂ * α₃) • (1 : FreeAlgebra K (Fin 5)) + α₁ • fK
  let fC0 := (α₁ * α₃) • (1 : FreeAlgebra K (Fin 5)) + α₂ • fK
  let fOm := (q : K) • (fA0 * A) + (q : K)⁻¹ • (fB0 * B) + (q : K) • (fC0 * D) -
    ((q : K) ^ 2) • (A * A) - (((q : K) ^ 2)⁻¹) • (B * B) - ((q : K) ^ 2) • (D * D) -
    (q : K) • (A * B * D)
  let fOmVal := (α₁ ^ 2 + α₂ ^ 2 + α₃ ^ 2 - T q ^ 2) • (1 : FreeAlgebra K (Fin 5)) +
    fK * fK + (α₁ * α₂ * α₃) • fK
  { fK * A - A * fK,
    fK * B - B * fK,
    fK * D - D * fK,
    fK * Dp - Dp * fK,
    A + (Delta q)⁻¹ • qComm q B D - (T q)⁻¹ • fA0,
    B + (Delta q)⁻¹ • qComm q D A - (T q)⁻¹ • fB0,
    D + (Delta q)⁻¹ • qComm q A B - (T q)⁻¹ • fC0,
    Dp + (Delta q)⁻¹ • qComm q B A - (T q)⁻¹ • fC0,
    fOm - fOmVal,
    Polynomial.aeval fK (splitPoly (totalSpins tj₁ tj₂ tj₃) (chi q)),
    Polynomial.aeval A (splitPoly (couple tj₁ tj₂) (chi q)),
    Polynomial.aeval B (splitPoly (couple tj₂ tj₃) (chi q)),
    Polynomial.aeval D (splitPoly (couple tj₁ tj₃) (chi q)),
    Polynomial.aeval Dp (splitPoly (couple tj₁ tj₃) (chi q)),
    Polynomial.aeval (fK - A) (splitPoly (awDiffSet q tj₁ tj₂ tj₃) id),
    Polynomial.aeval (fK - B) (splitPoly (awDiffSet q tj₂ tj₃ tj₁) id),
    Polynomial.aeval (fK - D) (splitPoly (awDiffSet q tj₁ tj₃ tj₂) id),
    Polynomial.aeval (fK - Dp) (splitPoly (awDiffSet q tj₁ tj₃ tj₂) id) }

/-- Literal Definition 4.1 full quotient algebra `AW̄(tj₁/2, tj₂/2, tj₃/2)`. -/
abbrev AWFull (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :=
  FreeAlgebra K (Fin 5) ⧸ (TwoSidedIdeal.span (relSetAWFull K q tj₁ tj₂ tj₃)).asIdeal

noncomputable def mkAWFull (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :
    FreeAlgebra K (Fin 5) →ₐ[K] AWFull K q tj₁ tj₂ tj₃ :=
  Ideal.Quotient.mkₐ K (TwoSidedIdeal.span (relSetAWFull K q tj₁ tj₂ tj₃)).asIdeal

noncomputable def awfA (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) : AWFull K q tj₁ tj₂ tj₃ :=
  mkAWFull K q tj₁ tj₂ tj₃ (awfGenA K)
noncomputable def awfB (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) : AWFull K q tj₁ tj₂ tj₃ :=
  mkAWFull K q tj₁ tj₂ tj₃ (awfGenB K)
noncomputable def awfD (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) : AWFull K q tj₁ tj₂ tj₃ :=
  mkAWFull K q tj₁ tj₂ tj₃ (awfGenD K)
noncomputable def awfDp (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) : AWFull K q tj₁ tj₂ tj₃ :=
  mkAWFull K q tj₁ tj₂ tj₃ (awfGenDp K)
noncomputable def awfK (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) : AWFull K q tj₁ tj₂ tj₃ :=
  mkAWFull K q tj₁ tj₂ tj₃ (awfGenK K)

end LiteralPresentations

/-! ## 4. Explicit Quantum Tridiagonal Matrix Centralizer Representation -/

section QuantumMatrices

variable {K : Type*} [Field K]

/-- Diagonal entry `β_j` of `awBmat` at doubled intermediate spin `j`. -/
def awDiagB (q : Kˣ) (tj₁ tj₂ tj₃ tk j : ℕ) : K :=
  if j = 0 then chi q tj₁ * chi q tj₃ / T q
  else (awC0 q tj₁ tj₂ tj₃ tk * chi q j - T q * awB0 q tj₁ tj₂ tj₃ tk) /
    (chi q j ^ 2 - T q ^ 2)

/-- Four-factor quadratic polynomial in `μ(M)` for the pair `(a, b)`. -/
def awP4 (q : Kˣ) (a b : ℕ) (M : ℤ) : K :=
  (mu q ((a : ℤ) + b + 2) - mu q M) * (mu q M - mu q ((a : ℤ) - b))

/-- Numerator of `awRho` evaluated at integer midpoint `M`. -/
def awRhoNum (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) (M : ℤ) : K :=
  awP4 q tj₁ tj₂ M * awP4 q tj₃ tk M

/-- Subdiagonal entry `ρ_j` of `awBmat` for the edge `j → j + 2`. -/
def awRho (q : Kˣ) (tj₁ tj₂ tj₃ tk j : ℕ) : K :=
  awRhoNum q tj₁ tj₂ tj₃ tk ((j : ℤ) + 2) /
    (qBr q (j + 2) ^ 2 * qBr q (j + 1) * qBr q (j + 3))

theorem awP4_comm (q : Kˣ) (a b : ℕ) (M : ℤ) : awP4 q a b M = awP4 q b a M := by
  simp only [awP4]
  have h1 : (a : ℤ) + b + 2 = (b : ℤ) + a + 2 := by omega
  have h2 : mu q ((a : ℤ) - b) = mu q ((b : ℤ) - a) := by
    rw [← mu_neg]; congr 1; omega
  rw [h1, h2]

theorem awRhoNum_comm_12 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) (M : ℤ) :
    awRhoNum q tj₁ tj₂ tj₃ tk M = awRhoNum q tj₂ tj₁ tj₃ tk M := by
  simp only [awRhoNum, awP4_comm q tj₁ tj₂ M]

theorem awRho_comm_12 (q : Kˣ) (tj₁ tj₂ tj₃ tk j : ℕ) :
    awRho q tj₁ tj₂ tj₃ tk j = awRho q tj₂ tj₁ tj₃ tk j := by
  simp only [awRho, awRhoNum_comm_12]

theorem awRho_ne_zero {q : Kˣ} (hq : NotRootOfUnity q) {tj₁ tj₂ tj₃ tk j : ℕ}
    (hlo : lowA tj₁ tj₂ tj₃ tk ≤ j) (hhi : j + 2 ≤ highA tj₁ tj₂ tj₃ tk) :
    awRho q tj₁ tj₂ tj₃ tk j ≠ 0 := by
  have h1 : absDiff tj₁ tj₂ ≤ j := le_trans (le_max_left _ _) hlo
  have h2 : absDiff tj₃ tk ≤ j := le_trans (le_max_right _ _) hlo
  have h3 : j + 2 ≤ tj₁ + tj₂ := le_trans hhi (min_le_left _ _)
  have h4 : j + 2 ≤ tj₃ + tk := le_trans hhi (min_le_right _ _)
  simp only [absDiff] at h1 h2
  simp only [awRho, awRhoNum, awP4]
  refine div_ne_zero ?_ ?_
  · refine mul_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_)
    · exact mu_sub_mu_ne_zero hq (by omega) (by omega)
    · exact mu_sub_mu_ne_zero hq (by omega) (by omega)
    · exact mu_sub_mu_ne_zero hq (by omega) (by omega)
    · exact mu_sub_mu_ne_zero hq (by omega) (by omega)
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (qBr_ne_zero hq (by omega)))
      (qBr_ne_zero hq (by omega))) (qBr_ne_zero hq (by omega))

theorem awRhoNum_zero_of_lowA (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    awRhoNum q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk : ℤ) = 0 := by
  simp only [awRhoNum, awP4]
  rcases max_choice (absDiff tj₁ tj₂) (absDiff tj₃ tk) with heq | heq
  · change lowA tj₁ tj₂ tj₃ tk = absDiff tj₁ tj₂ at heq
    rw [heq]; simp only [absDiff]
    by_cases h12 : tj₁ ≤ tj₂
    · have hmu : mu q ((max tj₁ tj₂ - min tj₁ tj₂ : ℕ) : ℤ) = mu q ((tj₁ : ℤ) - tj₂) := by
        rw [← mu_neg]; congr 1; omega
      rw [hmu, sub_self, mul_zero, zero_mul]
    · have hmu : mu q ((max tj₁ tj₂ - min tj₁ tj₂ : ℕ) : ℤ) = mu q ((tj₁ : ℤ) - tj₂) := by
        congr 1; omega
      rw [hmu, sub_self, mul_zero, zero_mul]
  · change lowA tj₁ tj₂ tj₃ tk = absDiff tj₃ tk at heq
    rw [heq]; simp only [absDiff]
    by_cases h3k : tj₃ ≤ tk
    · have hmu : mu q ((max tj₃ tk - min tj₃ tk : ℕ) : ℤ) = mu q ((tj₃ : ℤ) - tk) := by
        rw [← mu_neg]; congr 1; omega
      rw [hmu, sub_self, mul_zero, mul_zero]
    · have hmu : mu q ((max tj₃ tk - min tj₃ tk : ℕ) : ℤ) = mu q ((tj₃ : ℤ) - tk) := by
        congr 1; omega
      rw [hmu, sub_self, mul_zero, mul_zero]

theorem awRho_zero_of_highA (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    awRho q tj₁ tj₂ tj₃ tk (highA tj₁ tj₂ tj₃ tk) = 0 := by
  simp only [awRho, awRhoNum, awP4]
  rcases min_choice (tj₁ + tj₂) (tj₃ + tk) with heq | heq
  · change highA tj₁ tj₂ tj₃ tk = tj₁ + tj₂ at heq
    rw [heq]
    have heq' : ((tj₁ + tj₂ : ℕ) : ℤ) + 2 = (tj₁ : ℤ) + tj₂ + 2 := by omega
    rw [heq', sub_self, zero_mul, zero_mul, zero_div]
  · change highA tj₁ tj₂ tj₃ tk = tj₃ + tk at heq
    rw [heq]
    have heq' : ((tj₃ + tk : ℕ) : ℤ) + 2 = (tj₃ : ℤ) + tk + 2 := by omega
    rw [heq', sub_self, zero_mul, mul_zero, zero_div]

/-- Explicit diagonal matrix `A` on sector `(tj₁, tj₂, tj₃, tk)`. -/
def awAmat (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K :=
  Matrix.diagonal fun i => chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val)

/-- Explicit tridiagonal matrix `B` on sector `(tj₁, tj₂, tj₃, tk)`. -/
def awBmat (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K :=
  tridiagMatrix
    (fun i => awDiagB q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i))
    (fun _ => 1)
    (fun i => awRho q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i))

/-- Explicit matrix `D = (c_0 / T) • 1 - [A, B]_q / Δ` on sector `(tj₁, tj₂, tj₃, tk)`. -/
def awDmat (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K :=
  (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 -
    (Delta q)⁻¹ • qComm q (awAmat q tj₁ tj₂ tj₃ tk) (awBmat q tj₁ tj₂ tj₃ tk)

/-- Explicit matrix `D' = (c_0 / T) • 1 - [B, A]_q / Δ` on sector `(tj₁, tj₂, tj₃, tk)`. -/
def awDpmat (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K :=
  (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 -
    (Delta q)⁻¹ • qComm q (awBmat q tj₁ tj₂ tj₃ tk) (awAmat q tj₁ tj₂ tj₃ tk)

/-! ### Pure Field-Variable Rational Identities (Fast `field_simp; ring`) -/

/-- Pure rational identity for the `(i, i+1)` step equation of `(3b)`. -/
private theorem aw_step_3b_core {q z₁ z₂ z₃ zₖ u : K}
    (hq : q ≠ 0) (hu : u ≠ 0)
    (hd0 : sMu u ^ 2 - sMu q ^ 2 ≠ 0) (hd2 : sMu (q ^ 2 * u) ^ 2 - sMu q ^ 2 ≠ 0) :
    let α₁ := sMu z₁; let α₂ := sMu z₂; let α₃ := sMu z₃; let χₖ := sMu zₖ
    let b₀ := α₂ * α₃ + α₁ * χₖ; let c₀ := α₁ * α₃ + α₂ * χₖ
    let β₀ := (c₀ * sMu u - sMu q * b₀) / (sMu u ^ 2 - sMu q ^ 2)
    let β₂ := (c₀ * sMu (q ^ 2 * u) - sMu q * b₀) / (sMu (q ^ 2 * u) ^ 2 - sMu q ^ 2)
    ((q ^ 2 + (q ^ 2)⁻¹) * sMu u - sMu u - sMu (q ^ 2 * u)) * β₀ +
      ((q ^ 2 + (q ^ 2)⁻¹) * sMu (q ^ 2 * u) - sMu u - sMu (q ^ 2 * u)) * β₂ =
      sBr q ^ 2 * c₀ := by
  dsimp only
  generalize sMu z₁ = A1
  generalize sMu z₂ = A2
  generalize sMu z₃ = A3
  generalize sMu zₖ = AK
  field_simp [hd0, hd2]
  simp only [sMu, sBr]
  field_simp [hq, hu]
  ring

/-- Pure rational identity for the `(0, 1)` step equation of `(3b)` at `u = q` (`j = 0`). -/
private theorem aw_step_3b_zero_core {q z₁ z₃ : K}
    (hq : q ≠ 0)
    (hT : sMu q ≠ 0) (hd2 : sMu (q ^ 3) ^ 2 - sMu q ^ 2 ≠ 0) :
    let α₁ := sMu z₁; let α₃ := sMu z₃
    let c₀ := 2 * α₁ * α₃
    let β₀ := α₁ * α₃ / sMu q
    let β₂ := (c₀ * sMu (q ^ 3) - sMu q * c₀) / (sMu (q ^ 3) ^ 2 - sMu q ^ 2)
    ((q ^ 2 + (q ^ 2)⁻¹) * sMu q - sMu q - sMu (q ^ 3)) * β₀ +
      ((q ^ 2 + (q ^ 2)⁻¹) * sMu (q ^ 3) - sMu q - sMu (q ^ 3)) * β₂ =
      sBr q ^ 2 * c₀ := by
  dsimp only
  generalize sMu z₁ = A1
  generalize sMu z₃ = A3
  field_simp [hT, hd2]
  simp only [sMu, sBr]
  field_simp [hq]
  ring

/-- Pure rational identity for the diagonal of `(3b)` at `j ≥ 1`. -/
theorem aw_diag_3b_core {q z₁ z₂ z₃ zₖ u : K}
    (hq : q ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) (hzₖ : zₖ ≠ 0) (hu : u ≠ 0)
    (hbm : sBr (q⁻¹ * u) ≠ 0) (hb0 : sBr u ≠ 0) (hbp : sBr (q * u) ≠ 0)
    (hb2 : sBr (q ^ 2 * u) ≠ 0) (hd : sMu u ^ 2 - sMu q ^ 2 ≠ 0) :
    let α₁ := sMu z₁; let α₂ := sMu z₂; let α₃ := sMu z₃; let χₖ := sMu zₖ
    let a₀ := α₁ * α₂ + α₃ * χₖ; let b₀ := α₂ * α₃ + α₁ * χₖ; let c₀ := α₁ * α₃ + α₂ * χₖ
    let P4 (a b v : K) := (sMu (a * b) - sMu v) * (sMu v - sMu (a * b⁻¹))
    let termPrev := -(sBr (q ^ 2)) * P4 z₁ z₂ (q⁻¹ * u) * P4 z₃ zₖ (q⁻¹ * u) /
      (sBr (q⁻¹ * u) ^ 2 * sBr u)
    let termNext := sBr (q ^ 2) * sBr (q ^ 2 * u) * (P4 z₁ z₂ (q * u) * P4 z₃ zₖ (q * u) /
      (sBr (q * u) ^ 2 * sBr u * sBr (q ^ 2 * u)))
    let β := (c₀ * sMu u - sMu q * b₀) / (sMu u ^ 2 - sMu q ^ 2)
    termPrev + termNext + sBr q ^ 2 * sMu u * β ^ 2 =
      sBr q ^ 2 * (sMu q ^ 2 * sMu u + c₀ * β - sMu q * a₀) := by
  dsimp only
  have hd_eq : sMu u ^ 2 - sMu q ^ 2 = sBr (q⁻¹ * u) * sBr (q * u) := by
    simp only [sMu, sBr]; field_simp [hq, hu]; ring
  rw [hd_eq] at hd ⊢
  have hnext : sBr (q ^ 2) * sBr (q ^ 2 * u) *
      ((sMu (z₁ * z₂) - sMu (q * u)) * (sMu (q * u) - sMu (z₁ * z₂⁻¹)) *
        ((sMu (z₃ * zₖ) - sMu (q * u)) * (sMu (q * u) - sMu (z₃ * zₖ⁻¹))) /
        (sBr (q * u) ^ 2 * sBr u * sBr (q ^ 2 * u))) =
      sBr (q ^ 2) *
      ((sMu (z₁ * z₂) - sMu (q * u)) * (sMu (q * u) - sMu (z₁ * z₂⁻¹)) *
        ((sMu (z₃ * zₖ) - sMu (q * u)) * (sMu (q * u) - sMu (z₃ * zₖ⁻¹)))) /
        (sBr (q * u) ^ 2 * sBr u) := by
    rw [mul_div_assoc', mul_right_comm (sBr (q ^ 2)), mul_div_mul_right _ _ hb2]
  rw [hnext]
  have hP4 : ∀ {a b x : K}, a ≠ 0 → b ≠ 0 →
      (sMu (a * b) - x) * (x - sMu (a * b⁻¹)) =
        (4 - x ^ 2) + (sMu a * sMu b) * x - (sMu a ^ 2 + sMu b ^ 2) := by
    intro a b x ha hb; simp only [sMu]; field_simp [ha, hb]; ring
  rw [hP4 hz₁ hz₂, hP4 hz₃ hzₖ, hP4 hz₁ hz₂, hP4 hz₃ hzₖ]
  generalize sMu z₁ = A1
  generalize sMu z₂ = A2
  generalize sMu z₃ = A3
  generalize sMu zₖ = AK
  set K1 : K := -(sBr (q ^ 2)) / (sBr (q⁻¹ * u) ^ 2 * sBr u)
  set K2 : K := sBr (q ^ 2) / (sBr (q * u) ^ 2 * sBr u)
  set xm : K := sMu (q⁻¹ * u)
  set xp : K := sMu (q * u)
  set M : K := sMu u
  set T : K := sMu q
  set d : K := sBr (q⁻¹ * u) * sBr (q * u)
  have hquad : sBr q ^ 2 * M * (((A1 * A3 + A2 * AK) * M - T * (A2 * A3 + A1 * AK)) / d) ^ 2 -
      sBr q ^ 2 * ((A1 * A3 + A2 * AK) *
        (((A1 * A3 + A2 * AK) * M - T * (A2 * A3 + A1 * AK)) / d)) =
      sBr q ^ 2 * M * T ^ 2 / d ^ 2 * ((A1 ^ 2 + A2 ^ 2) * (A3 ^ 2 + AK ^ 2) + 4 * (A1 * A2) * (A3 * AK)) -
      sBr q ^ 2 * T * (M ^ 2 + T ^ 2) / d ^ 2 *
        ((A1 * A2) * (A3 ^ 2 + AK ^ 2) + (A3 * AK) * (A1 ^ 2 + A2 ^ 2)) := by
    have hdm : d = M ^ 2 - T ^ 2 := hd_eq.symm
    have hde : M ^ 2 - T ^ 2 ≠ 0 := hdm ▸ hd
    rw [hdm]; field_simp [hde]; ring
  have hc1 : K1 * (4 - xm ^ 2) ^ 2 + K2 * (4 - xp ^ 2) ^ 2 = sBr q ^ 2 * T ^ 2 * M := by
    simp only [K1, K2, xm, xp, M, T]
    generalize hbm_d : sBr (q⁻¹ * u) = bm at hbm ⊢
    generalize hb0_d : sBr u = b0 at hb0 ⊢
    generalize hbp_d : sBr (q * u) = bp at hbp ⊢
    field_simp [hbm, hb0, hbp]; rw [← hbm_d, ← hb0_d, ← hbp_d]; simp only [sMu, sBr]; field_simp [hq, hu]; ring
  have hc2 : K1 * (4 - xm ^ 2) * xm + K2 * (4 - xp ^ 2) * xp = -(sBr q ^ 2 * T) := by
    simp only [K1, K2, xm, xp, T]
    generalize hbm_d : sBr (q⁻¹ * u) = bm at hbm ⊢
    generalize hb0_d : sBr u = b0 at hb0 ⊢
    generalize hbp_d : sBr (q * u) = bp at hbp ⊢
    field_simp [hbm, hb0, hbp]; rw [← hbm_d, ← hb0_d, ← hbp_d]; simp only [sMu, sBr]; field_simp [hq, hu]; ring
  have hc3 : K1 * (4 - xm ^ 2) + K2 * (4 - xp ^ 2) = 0 := by
    simp only [K1, K2, xm, xp]
    generalize hbm_d : sBr (q⁻¹ * u) = bm at hbm ⊢
    generalize hb0_d : sBr u = b0 at hb0 ⊢
    generalize hbp_d : sBr (q * u) = bp at hbp ⊢
    field_simp [hbm, hb0, hbp]; rw [← hbm_d, ← hb0_d, ← hbp_d]; simp only [sMu, sBr]; field_simp [hq, hu]; ring
  have hc4 : K1 * xm ^ 2 + K2 * xp ^ 2 + 4 * (sBr q ^ 2 * M * T ^ 2 / d ^ 2) = 0 := by
    simp only [K1, K2, xm, xp, M, T, d]
    generalize hbm_d : sBr (q⁻¹ * u) = bm at hbm ⊢
    generalize hb0_d : sBr u = b0 at hb0 ⊢
    generalize hbp_d : sBr (q * u) = bp at hbp ⊢
    field_simp [hbm, hb0, hbp]; rw [← hbm_d, ← hb0_d, ← hbp_d]; simp only [sMu, sBr]; field_simp [hq, hu]; ring
  have hc5 : K1 + K2 + sBr q ^ 2 * M * T ^ 2 / d ^ 2 = 0 := by
    simp only [K1, K2, M, T, d]
    generalize hbm_d : sBr (q⁻¹ * u) = bm at hbm ⊢
    generalize hb0_d : sBr u = b0 at hb0 ⊢
    generalize hbp_d : sBr (q * u) = bp at hbp ⊢
    field_simp [hbm, hb0, hbp]; rw [← hbm_d, ← hb0_d, ← hbp_d]; simp only [sMu, sBr]; field_simp [hq, hu]; ring
  have hc6 : -(K1 * xm) - K2 * xp - sBr q ^ 2 * T * (M ^ 2 + T ^ 2) / d ^ 2 = 0 := by
    simp only [K1, K2, xm, xp, M, T, d]
    generalize hbm_d : sBr (q⁻¹ * u) = bm at hbm ⊢
    generalize hb0_d : sBr u = b0 at hb0 ⊢
    generalize hbp_d : sBr (q * u) = bp at hbp ⊢
    field_simp [hbm, hb0, hbp]; rw [← hbm_d, ← hb0_d, ← hbp_d]; simp only [sMu, sBr]; field_simp [hq, hu]; ring
  have hK1 : -(sBr (q ^ 2)) * ((4 - xm ^ 2 + A1 * A2 * xm - (A1 ^ 2 + A2 ^ 2)) *
      (4 - xm ^ 2 + A3 * AK * xm - (A3 ^ 2 + AK ^ 2))) / (sBr (q⁻¹ * u) ^ 2 * sBr u) =
      K1 * ((4 - xm ^ 2 + A1 * A2 * xm - (A1 ^ 2 + A2 ^ 2)) *
        (4 - xm ^ 2 + A3 * AK * xm - (A3 ^ 2 + AK ^ 2))) := by
    simp only [K1]; ring
  have hK2 : sBr (q ^ 2) * ((4 - xp ^ 2 + A1 * A2 * xp - (A1 ^ 2 + A2 ^ 2)) *
      (4 - xp ^ 2 + A3 * AK * xp - (A3 ^ 2 + AK ^ 2))) / (sBr (q * u) ^ 2 * sBr u) =
      K2 * ((4 - xp ^ 2 + A1 * A2 * xp - (A1 ^ 2 + A2 ^ 2)) *
        (4 - xp ^ 2 + A3 * AK * xp - (A3 ^ 2 + AK ^ 2))) := by
    simp only [K2]; ring
  linear_combination hquad + hc1 + (A1 * A2 + A3 * AK) * hc2 - (A1 ^ 2 + A2 ^ 2 + A3 ^ 2 + AK ^ 2) * hc3 +
    (A1 * A2 * (A3 * AK)) * hc4 + ((A1 ^ 2 + A2 ^ 2) * (A3 ^ 2 + AK ^ 2)) * hc5 +
    (A1 * A2 * (A3 ^ 2 + AK ^ 2) + A3 * AK * (A1 ^ 2 + A2 ^ 2)) * hc6 + hK1 + hK2

/-- Pure rational identity for the diagonal of `(3b)` at `j = 0` (`u = q`, `z₁ = z₂`, `z₃ = zₖ`). -/
theorem aw_diag_3b_zero_core {q z₁ z₃ : K}
    (hq : q ≠ 0) (hz₁ : z₁ ≠ 0) (hz₃ : z₃ ≠ 0)
    (hT : sMu q ≠ 0) (hb1 : sBr q ≠ 0) (hb2 : sBr (q ^ 2) ≠ 0) (hb3 : sBr (q ^ 3) ≠ 0) :
    let α₁ := sMu z₁; let α₃ := sMu z₃
    let a₀ := α₁ ^ 2 + α₃ ^ 2; let c₀ := 2 * α₁ * α₃
    let P4 (a v : K) := (sMu (a * a) - sMu v) * (sMu v - sMu (a * a⁻¹))
    let termNext := sBr (q ^ 2) * sBr (q ^ 3) * (P4 z₁ (q ^ 2) * P4 z₃ (q ^ 2) /
      (sBr (q ^ 2) ^ 2 * sBr q * sBr (q ^ 3)))
    let β := α₁ * α₃ / sMu q
    termNext + sBr q ^ 2 * sMu q * β ^ 2 =
      sBr q ^ 2 * (sMu q ^ 2 * sMu q + c₀ * β - sMu q * a₀) := by
  dsimp only
  have hP4 : ∀ {a x : K}, a ≠ 0 →
      (sMu (a * a) - x) * (x - sMu (a * a⁻¹)) =
        -x ^ 2 + sMu a ^ 2 * x - (2 * sMu a ^ 2 - 4) := by
    intro a x ha; simp only [sMu]; field_simp [ha]; ring
  rw [hP4 hz₁, hP4 hz₃]
  generalize sMu z₁ = A1
  generalize sMu z₃ = A3
  field_simp [hT, hb1, hb2, hb3]
  simp only [sMu, sBr]
  field_simp [hq]
  ring

/-- Pure rational identity for the diagonal of `awOmega` at `j ≥ 1`. -/
theorem aw_om_diag_core {q z₁ z₂ z₃ zₖ u : K}
    (hq : q ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) (hzₖ : zₖ ≠ 0) (hu : u ≠ 0)
    (hT : sMu q ≠ 0) (hbm : sBr (q⁻¹ * u) ≠ 0) (hb0 : sBr u ≠ 0) (hbp : sBr (q * u) ≠ 0)
    (hb2 : sBr (q ^ 2 * u) ≠ 0) :
    let α₁ := sMu z₁; let α₂ := sMu z₂; let α₃ := sMu z₃; let χₖ := sMu zₖ
    let a₀ := α₁ * α₂ + α₃ * χₖ; let b₀ := α₂ * α₃ + α₁ * χₖ; let c₀ := α₁ * α₃ + α₂ * χₖ
    let P4 (a b v : K) := (sMu (a * b) - sMu v) * (sMu v - sMu (a * b⁻¹))
    let β := (c₀ * sMu u - sMu q * b₀) / (sMu u ^ 2 - sMu q ^ 2)
    let δ := (c₀ - sMu u * β) / sMu q
    let Wp := q ^ 2 * u ^ 2 - (q ^ 2)⁻¹
    let termPrev := -(u⁻¹) * P4 z₁ z₂ (q⁻¹ * u) * P4 z₃ zₖ (q⁻¹ * u) /
      (sBr (q⁻¹ * u) ^ 2 * sBr u)
    let termNext := Wp * (P4 z₁ z₂ (q * u) * P4 z₃ zₖ (q * u) /
      (sBr (q * u) ^ 2 * sBr u * sBr (q ^ 2 * u)))
    q * a₀ * sMu u + q⁻¹ * b₀ * β + q * c₀ * δ - q ^ 2 * sMu u ^ 2 -
      (q ^ 2)⁻¹ * β ^ 2 - q ^ 2 * δ ^ 2 - q * sMu u * β * δ + termPrev + termNext =
      α₁ ^ 2 + α₂ ^ 2 + α₃ ^ 2 + χₖ ^ 2 + α₁ * α₂ * α₃ * χₖ - sMu q ^ 2 := by
  dsimp only
  have hd_eq : sMu u ^ 2 - sMu q ^ 2 = sBr (q⁻¹ * u) * sBr (q * u) := by
    simp only [sMu, sBr]; field_simp [hq, hu]; ring
  rw [hd_eq]
  have hWp : q ^ 2 * u ^ 2 - (q ^ 2)⁻¹ = u * sBr (q ^ 2 * u) := by
    simp only [sBr]; field_simp [hq, hu]
  rw [hWp]
  have hnext : u * sBr (q ^ 2 * u) *
      ((sMu (z₁ * z₂) - sMu (q * u)) * (sMu (q * u) - sMu (z₁ * z₂⁻¹)) *
        ((sMu (z₃ * zₖ) - sMu (q * u)) * (sMu (q * u) - sMu (z₃ * zₖ⁻¹))) /
        (sBr (q * u) ^ 2 * sBr u * sBr (q ^ 2 * u))) =
      u * ((sMu (z₁ * z₂) - sMu (q * u)) * (sMu (q * u) - sMu (z₁ * z₂⁻¹)) *
        ((sMu (z₃ * zₖ) - sMu (q * u)) * (sMu (q * u) - sMu (z₃ * zₖ⁻¹)))) /
        (sBr (q * u) ^ 2 * sBr u) := by
    rw [mul_div_assoc', mul_right_comm u, mul_div_mul_right _ _ hb2]
  rw [hnext]
  have hP4 : ∀ {a b x : K}, a ≠ 0 → b ≠ 0 →
      (sMu (a * b) - x) * (x - sMu (a * b⁻¹)) =
        (4 - x ^ 2) + (sMu a * sMu b) * x - (sMu a ^ 2 + sMu b ^ 2) := by
    intro a b x ha hb; simp only [sMu]; field_simp [ha, hb]; ring
  rw [hP4 hz₁ hz₂, hP4 hz₃ hzₖ, hP4 hz₁ hz₂, hP4 hz₃ hzₖ]
  generalize sMu z₁ = A1
  generalize sMu z₂ = A2
  generalize sMu z₃ = A3
  generalize sMu zₖ = AK
  set L1 : K := -(u⁻¹) / (sBr (q⁻¹ * u) ^ 2 * sBr u)
  set L2 : K := u / (sBr (q * u) ^ 2 * sBr u)
  set xm : K := sMu (q⁻¹ * u)
  set xp : K := sMu (q * u)
  set M : K := sMu u
  set T : K := sMu q
  set d : K := sBr (q⁻¹ * u) * sBr (q * u)
  set C_Q : K := (T ^ 2 - (q ^ 2)⁻¹ * M ^ 2) / d ^ 2
  set C_R : K := (T * M * (M ^ 2 - T ^ 2) + 2 * ((q ^ 2)⁻¹ + q ^ 2) * M * T - q * M * (M ^ 2 + T ^ 2)) / d ^ 2
  have hquad :
      let b0 := A2 * A3 + A1 * AK
      let c0 := A1 * A3 + A2 * AK
      let β := (c0 * M - T * b0) / d
      let δ := (c0 - M * β) / T
      q⁻¹ * b0 * β + q * c0 * δ - (q ^ 2)⁻¹ * β ^ 2 - q ^ 2 * δ ^ 2 - q * M * β * δ =
      C_Q * ((A1 ^ 2 + A2 ^ 2) * (A3 ^ 2 + AK ^ 2) + 4 * (A1 * A2) * (A3 * AK)) +
      C_R * ((A1 * A2) * (A3 ^ 2 + AK ^ 2) + (A3 * AK) * (A1 ^ 2 + A2 ^ 2)) := by
    dsimp only
    have hdm : d = M ^ 2 - T ^ 2 := hd_eq.symm
    have hde : M ^ 2 - T ^ 2 ≠ 0 := hdm ▸ mul_ne_zero hbm hbp
    have hTeq : T = q + q⁻¹ := rfl
    simp only [C_Q, C_R, hdm]
    field_simp [hT, hde]
    rw [hTeq]; field_simp [hq]; ring
  dsimp only at hquad
  have hc1 : -(q ^ 2 * M ^ 2) + L1 * (4 - xm ^ 2) ^ 2 + L2 * (4 - xp ^ 2) ^ 2 = -(T ^ 2) := by
    simp only [L1, L2, xm, xp, M, T]
    generalize hbm_d : sBr (q⁻¹ * u) = bm at hbm ⊢
    generalize hb0_d : sBr u = b0 at hb0 ⊢
    generalize hbp_d : sBr (q * u) = bp at hbp ⊢
    field_simp [hbm, hb0, hbp]; rw [← hbm_d, ← hb0_d, ← hbp_d]; simp only [sMu, sBr]; field_simp [hq, hu]; ring
  have hc2 : q * M + L1 * (4 - xm ^ 2) * xm + L2 * (4 - xp ^ 2) * xp = 0 := by
    simp only [L1, L2, xm, xp, M]
    generalize hbm_d : sBr (q⁻¹ * u) = bm at hbm ⊢
    generalize hb0_d : sBr u = b0 at hb0 ⊢
    generalize hbp_d : sBr (q * u) = bp at hbp ⊢
    field_simp [hbm, hb0, hbp]; rw [← hbm_d, ← hb0_d, ← hbp_d]; simp only [sMu, sBr]; field_simp [hq, hu]; ring
  have hc3 : -(L1 * (4 - xm ^ 2)) - L2 * (4 - xp ^ 2) = 1 := by
    simp only [L1, L2, xm, xp]
    generalize hbm_d : sBr (q⁻¹ * u) = bm at hbm ⊢
    generalize hb0_d : sBr u = b0 at hb0 ⊢
    generalize hbp_d : sBr (q * u) = bp at hbp ⊢
    field_simp [hbm, hb0, hbp]; rw [← hbm_d, ← hb0_d, ← hbp_d]; simp only [sMu, sBr]; field_simp [hq, hu]; ring
  have hc4 : 4 * C_Q + L1 * xm ^ 2 + L2 * xp ^ 2 = 1 := by
    simp only [C_Q, L1, L2, xm, xp, M, T, d]
    generalize hbm_d : sBr (q⁻¹ * u) = bm at hbm ⊢
    generalize hb0_d : sBr u = b0 at hb0 ⊢
    generalize hbp_d : sBr (q * u) = bp at hbp ⊢
    field_simp [hbm, hb0, hbp]; rw [← hbm_d, ← hb0_d, ← hbp_d]; simp only [sMu, sBr]; field_simp [hq, hu]; ring
  have hc5 : C_Q + L1 + L2 = 0 := by
    simp only [C_Q, L1, L2, M, T, d]
    generalize hbm_d : sBr (q⁻¹ * u) = bm at hbm ⊢
    generalize hb0_d : sBr u = b0 at hb0 ⊢
    generalize hbp_d : sBr (q * u) = bp at hbp ⊢
    field_simp [hbm, hb0, hbp]; rw [← hbm_d, ← hb0_d, ← hbp_d]; simp only [sMu, sBr]; field_simp [hq, hu]; ring
  have hc6 : C_R - L1 * xm - L2 * xp = 0 := by
    simp only [C_R, L1, L2, xm, xp, M, T, d]
    generalize hbm_d : sBr (q⁻¹ * u) = bm at hbm ⊢
    generalize hb0_d : sBr u = b0 at hb0 ⊢
    generalize hbp_d : sBr (q * u) = bp at hbp ⊢
    field_simp [hbm, hb0, hbp]; rw [← hbm_d, ← hb0_d, ← hbp_d]; simp only [sMu, sBr]; field_simp [hq, hu]; ring
  have hL1 : -(u⁻¹) * ((4 - xm ^ 2 + A1 * A2 * xm - (A1 ^ 2 + A2 ^ 2)) *
      (4 - xm ^ 2 + A3 * AK * xm - (A3 ^ 2 + AK ^ 2))) / (sBr (q⁻¹ * u) ^ 2 * sBr u) =
      L1 * ((4 - xm ^ 2 + A1 * A2 * xm - (A1 ^ 2 + A2 ^ 2)) *
        (4 - xm ^ 2 + A3 * AK * xm - (A3 ^ 2 + AK ^ 2))) := by
    simp only [L1]; ring
  have hL2 : u * ((4 - xp ^ 2 + A1 * A2 * xp - (A1 ^ 2 + A2 ^ 2)) *
      (4 - xp ^ 2 + A3 * AK * xp - (A3 ^ 2 + AK ^ 2))) / (sBr (q * u) ^ 2 * sBr u) =
      L2 * ((4 - xp ^ 2 + A1 * A2 * xp - (A1 ^ 2 + A2 ^ 2)) *
        (4 - xp ^ 2 + A3 * AK * xp - (A3 ^ 2 + AK ^ 2))) := by
    simp only [L2]; ring
  linear_combination hquad + hc1 + (A1 * A2 + A3 * AK) * hc2 + (A1 ^ 2 + A2 ^ 2 + A3 ^ 2 + AK ^ 2) * hc3 +
    (A1 * A2 * (A3 * AK)) * hc4 + ((A1 ^ 2 + A2 ^ 2) * (A3 ^ 2 + AK ^ 2)) * hc5 +
    (A1 * A2 * (A3 ^ 2 + AK ^ 2) + A3 * AK * (A1 ^ 2 + A2 ^ 2)) * hc6 + hL1 + hL2

/-- Pure rational identity for the diagonal of `awOmega` at `j = 0` (`u = q`, `z₁ = z₂`, `z₃ = zₖ`). -/
theorem aw_om_diag_zero_core {q z₁ z₃ : K}
    (hq : q ≠ 0) (hz₁ : z₁ ≠ 0) (hz₃ : z₃ ≠ 0)
    (hT : sMu q ≠ 0) (hb1 : sBr q ≠ 0) (hb2 : sBr (q ^ 2) ≠ 0) (hb3 : sBr (q ^ 3) ≠ 0) :
    let α₁ := sMu z₁; let α₃ := sMu z₃
    let a₀ := α₁ ^ 2 + α₃ ^ 2; let b₀ := 2 * α₁ * α₃
    let P4 (a v : K) := (sMu (a * a) - sMu v) * (sMu v - sMu (a * a⁻¹))
    let β := α₁ * α₃ / sMu q
    let Wp := q ^ 2 * q ^ 2 - (q ^ 2)⁻¹
    let termNext := Wp * (P4 z₁ (q ^ 2) * P4 z₃ (q ^ 2) /
      (sBr (q ^ 2) ^ 2 * sBr q * sBr (q ^ 3)))
    q * a₀ * sMu q + q⁻¹ * b₀ * β + q * b₀ * β - q ^ 2 * sMu q ^ 2 -
      (q ^ 2)⁻¹ * β ^ 2 - q ^ 2 * β ^ 2 - q * sMu q * β * β + termNext =
      2 * α₁ ^ 2 + 2 * α₃ ^ 2 + α₁ ^ 2 * α₃ ^ 2 - sMu q ^ 2 := by
  dsimp only
  have hP4 : ∀ {a x : K}, a ≠ 0 →
      (sMu (a * a) - x) * (x - sMu (a * a⁻¹)) =
        -x ^ 2 + sMu a ^ 2 * x - (2 * sMu a ^ 2 - 4) := by
    intro a x ha; simp only [sMu]; field_simp [ha]; ring
  rw [hP4 hz₁, hP4 hz₃]
  generalize sMu z₁ = A1
  generalize sMu z₃ = A3
  field_simp [hT, hb1, hb2, hb3]
  simp only [sMu, sBr]
  field_simp [hq]
  ring

/-! ### Verification of `(3a)`, `(3b)`, `(2.16)-(2.19)`, and `(4.17)` on `(awAmat, awBmat, awDmat)` -/

theorem awAB_rel3a {q : Kˣ} (hq : NotRootOfUnity q) {tj₁ tj₂ tj₃ tk : ℕ} :
    let A := awAmat q tj₁ tj₂ tj₃ tk
    let B := awBmat q tj₁ tj₂ tj₃ tk
    let b₀ := awB0 q tj₁ tj₂ tj₃ tk
    let c₀ := awC0 q tj₁ tj₂ tj₃ tk
    ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (A * B * A) - B * (A * A) - A * A * B =
      (tq q ^ 2) • ((T q ^ 2) • B + c₀ • A - (T q * b₀) • 1) := by
  dsimp only
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  let m := blockDim tj₁ tj₂ tj₃ tk
  let lo := lowA tj₁ tj₂ tj₃ tk
  let A := awAmat q tj₁ tj₂ tj₃ tk
  let B := awBmat q tj₁ tj₂ tj₃ tk
  change ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (A * B * A) - B * (A * A) - A * A * B =
    (tq q ^ 2) • ((T q ^ 2) • B + awC0 q tj₁ tj₂ tj₃ tk • A -
      (T q * awB0 q tj₁ tj₂ tj₃ tk) • 1)
  ext i j
  have hABA : (A * B * A) i j = chi q (lo + 2 * i.val) * chi q (lo + 2 * j.val) * B i j := by
    simp only [A, awAmat, Matrix.mul_diagonal, Matrix.diagonal_mul, lo]; ring
  have hBAA : (B * (A * A)) i j = chi q (lo + 2 * j.val) ^ 2 * B i j := by
    have : A * A = Matrix.diagonal fun r => chi q (lo + 2 * r.val) ^ 2 := by
      simp [A, awAmat, Matrix.diagonal_mul_diagonal, pow_two, lo]
    rw [this, Matrix.mul_diagonal]; ring
  have hAAB : (A * A * B) i j = chi q (lo + 2 * i.val) ^ 2 * B i j := by
    have : A * A = Matrix.diagonal fun r => chi q (lo + 2 * r.val) ^ 2 := by
      simp [A, awAmat, Matrix.diagonal_mul_diagonal, pow_two, lo]
    rw [this, Matrix.diagonal_mul]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    hABA, hBAA, hAAB]
  simp only [A, awAmat, Matrix.diagonal_apply, lo]
  by_cases h0 : i.val = j.val
  · have hij : i = j := Fin.ext h0
    subst hij
    simp only [↓reduceIte, mul_one, B, awBmat, tridiagMatrix_apply_diag]
    by_cases hlj : lowA tj₁ tj₂ tj₃ tk + 2 * i.val = 0
    · have hlo0 : lowA tj₁ tj₂ tj₃ tk = 0 := by omega
      have h12 : tj₁ = tj₂ := by
        have := le_max_left (absDiff tj₁ tj₂) (absDiff tj₃ tk)
        change absDiff tj₁ tj₂ ≤ lowA tj₁ tj₂ tj₃ tk at this
        simp only [absDiff] at this; omega
      have h3k : tj₃ = tk := by
        have := le_max_right (absDiff tj₁ tj₂) (absDiff tj₃ tk)
        change absDiff tj₃ tk ≤ lowA tj₁ tj₂ tj₃ tk at this
        simp only [absDiff] at this; omega
      rw [hlj, h12, h3k]
      simp only [awB0, awC0, chi, T, tq, mu, qBr, qBrZ, Nat.cast_zero, Nat.cast_one, zero_add,
        zpow_one, zpow_neg]
      field_simp [hq0]
      ring
    · have hd : chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) ^ 2 - T q ^ 2 ≠ 0 :=
        chi_sq_sub_T_sq_ne_zero hq (by omega)
      simp only [awDiagB, hlj, ↓reduceIte]
      have hq2 : (q : K) ^ 2 + ((q : K) ^ 2)⁻¹ - 2 = tq q ^ 2 := by
        rw [tq_eq]; field_simp [hq0]; ring
      have hL : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) *
          (chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) * chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) *
            ((awC0 q tj₁ tj₂ tj₃ tk * chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) -
                T q * awB0 q tj₁ tj₂ tj₃ tk) /
              (chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) ^ 2 - T q ^ 2))) -
          chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) ^ 2 *
            ((awC0 q tj₁ tj₂ tj₃ tk * chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) -
                T q * awB0 q tj₁ tj₂ tj₃ tk) /
              (chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) ^ 2 - T q ^ 2)) -
          chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) ^ 2 *
            ((awC0 q tj₁ tj₂ tj₃ tk * chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) -
                T q * awB0 q tj₁ tj₂ tj₃ tk) /
              (chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) ^ 2 - T q ^ 2)) =
          tq q ^ 2 * chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) ^ 2 *
            ((awC0 q tj₁ tj₂ tj₃ tk * chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) -
                T q * awB0 q tj₁ tj₂ tj₃ tk) /
              (chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) ^ 2 - T q ^ 2)) := by
        rw [← hq2]; ring
      rw [hL]
      field_simp [hd]
      ring
  · have hne : i ≠ j := fun h => h0 (congrArg Fin.val h)
    simp only [hne, ↓reduceIte, mul_zero, add_zero, sub_zero]
    have hadj : ∀ r : ℕ, ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * (chi q r * chi q (r + 2)) -
        chi q (r + 2) ^ 2 - chi q r ^ 2 = tq q ^ 2 * T q ^ 2 := by
      intro r
      have hu : (q : K) ^ ((r : ℤ) + 1) ≠ 0 := zpow_ne_zero _ hq0
      have hstep : (q : K) ^ (((r + 2 : ℕ) : ℤ) + 1) = (q : K) ^ 2 * (q : K) ^ ((r : ℤ) + 1) :=
        zpow_step2_nat q r
      simp only [chi, mu, T, tq, qBr, qBrZ, zpow_neg, hstep, Nat.cast_zero, Nat.cast_one,
        zero_add, zpow_one]
      field_simp [hq0, hu]
      ring
    by_cases h1 : i.val + 1 = j.val
    · have heq : lowA tj₁ tj₂ tj₃ tk + 2 * j.val = (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) + 2 := by omega
      rw [heq]
      linear_combination (B i j) * hadj (lowA tj₁ tj₂ tj₃ tk + 2 * i.val)
    · by_cases h2 : j.val + 1 = i.val
      · have heq : lowA tj₁ tj₂ tj₃ tk + 2 * i.val = (lowA tj₁ tj₂ tj₃ tk + 2 * j.val) + 2 := by omega
        rw [heq]
        linear_combination (B i j) * hadj (lowA tj₁ tj₂ tj₃ tk + 2 * j.val)
      · have hB0 : B i j = 0 := tridiagMatrix_apply_zero _ _ _ i j h0 h1 h2
        rw [hB0]; ring

theorem awAB_rel3b {q : Kˣ} (hq : NotRootOfUnity q) {tj₁ tj₂ tj₃ tk : ℕ}
    (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    let A := awAmat q tj₁ tj₂ tj₃ tk
    let B := awBmat q tj₁ tj₂ tj₃ tk
    let a₀ := awA0 q tj₁ tj₂ tj₃ tk
    let c₀ := awC0 q tj₁ tj₂ tj₃ tk
    ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (B * A * B) - B * B * A - A * (B * B) =
      (tq q ^ 2) • ((T q ^ 2) • A + c₀ • B - (T q * a₀) • 1) := by
  dsimp only
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  let m := blockDim tj₁ tj₂ tj₃ tk
  let lo := lowA tj₁ tj₂ tj₃ tk
  let A := awAmat q tj₁ tj₂ tj₃ tk
  let B := awBmat q tj₁ tj₂ tj₃ tk
  have hhi_eq : lo + 2 * (m - 1) = highA tj₁ tj₂ tj₃ tk := by
    have hle := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
    have hev := highA_sub_lowA_even hk
    simp only [m, lo, blockDim]; omega
  have hzero_lo : ∀ j, lo ≤ j → j = 0 → tj₁ = tj₂ ∧ tj₃ = tk := fun j hlj hj0 => by
    have hlo0 : lo = 0 := by omega
    have h12 : absDiff tj₁ tj₂ = 0 := by
      have := le_max_left (absDiff tj₁ tj₂) (absDiff tj₃ tk)
      change absDiff tj₁ tj₂ ≤ lo at this; omega
    have h3k : absDiff tj₃ tk = 0 := by
      have := le_max_right (absDiff tj₁ tj₂) (absDiff tj₃ tk)
      change absDiff tj₃ tk ≤ lo at this; omega
    simp only [absDiff] at h12 h3k; omega
  change ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (B * A * B) - B * B * A - A * (B * B) =
    (tq q ^ 2) • ((T q ^ 2) • A + awC0 q tj₁ tj₂ tj₃ tk • B -
      (T q * awA0 q tj₁ tj₂ tj₃ tk) • 1)
  ext i j
  have hlhs : (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) • (B * A * B) - B * B * A - A * (B * B)) i j =
      ∑ r : Fin m, (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * r.val) -
        chi q (lo + 2 * i.val) - chi q (lo + 2 * j.val)) * B i r * B r j := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hBAB : (B * A * B) i j = ∑ r : Fin m, chi q (lo + 2 * r.val) * B i r * B r j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hBA : (B * A) i r = B i r * chi q (lo + 2 * r.val) := by
        simp [A, awAmat, Matrix.mul_diagonal, lo]
      rw [hBA]; ring
    have hBBA : (B * B * A) i j = ∑ r : Fin m, chi q (lo + 2 * j.val) * B i r * B r j := by
      have : (B * B * A) i j = (B * B) i j * chi q (lo + 2 * j.val) := by
        simp [A, awAmat, Matrix.mul_diagonal, lo]
      rw [this, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hABB : (A * (B * B)) i j = ∑ r : Fin m, chi q (lo + 2 * i.val) * B i r * B r j := by
      have : (A * (B * B)) i j = chi q (lo + 2 * i.val) * (B * B) i j := by
        simp [A, awAmat, Matrix.diagonal_mul, lo]
      rw [this, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hBAB, hBBA, hABB, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hlhs]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    A, awAmat, Matrix.diagonal_apply, lo]
  -- Case split on the band |i - j|.
  by_cases h0 : i.val = j.val
  · have hij : i = j := Fin.ext h0
    subst hij
    simp only [↓reduceIte, mul_one]
    let jv := lo + 2 * i.val
    let termPrev : K :=
      if h : 0 < i.val then
        (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * (i.val - 1)) - 2 * chi q jv) *
          awRho q tj₁ tj₂ tj₃ tk (lo + 2 * (i.val - 1))
      else 0
    let termNext : K :=
      if h : i.val + 1 < m then
        (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * (i.val + 1)) - 2 * chi q jv) *
          awRho q tj₁ tj₂ tj₃ tk jv
      else 0
    have hdiag_sum :
        (∑ r : Fin m, (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * r.val) -
            chi q (lo + 2 * i.val) - chi q (lo + 2 * i.val)) * B i r * B r i) =
        termPrev + termNext +
          tq q ^ 2 * chi q jv * awDiagB q tj₁ tj₂ tj₃ tk jv ^ 2 := by
      have hdisj1 : Disjoint ({i} : Finset (Fin m))
          (Finset.univ.filter fun r : Fin m => r.val + 1 = i.val) := by
        rw [Finset.disjoint_singleton_left, Finset.mem_filter]; omega
      have hdisj2 : Disjoint ({i} ∪ Finset.univ.filter fun r : Fin m => r.val + 1 = i.val)
          (Finset.univ.filter fun r : Fin m => i.val + 1 = r.val) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and] at hr1 hr2
        rcases hr1 with rfl | hr1 <;> omega
      rw [← Finset.sum_subset (Finset.subset_univ _), Finset.sum_union hdisj2,
        Finset.sum_union hdisj1, Finset.sum_singleton]
      · have hdiag : (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * i.val) -
            chi q (lo + 2 * i.val) - chi q (lo + 2 * i.val)) * B i i * B i i =
            tq q ^ 2 * chi q jv * awDiagB q tj₁ tj₂ tj₃ tk jv ^ 2 := by
          have hBii : B i i = awDiagB q tj₁ tj₂ tj₃ tk jv := by
            simp only [B, awBmat, tridiagMatrix_apply_diag, jv, lo]
          rw [hBii, tq_eq]; field_simp [hq0]; ring
        have hprev : (∑ r ∈ Finset.univ.filter fun r : Fin m => r.val + 1 = i.val,
            (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * r.val) -
              chi q (lo + 2 * i.val) - chi q (lo + 2 * i.val)) * B i r * B r i) = termPrev := by
          by_cases hi0 : 0 < i.val
          · have hf : (Finset.univ.filter fun r : Fin m => r.val + 1 = i.val) =
                {⟨i.val - 1, by omega⟩} := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.ext_iff]; omega
            rw [hf, Finset.sum_singleton]
            simp only [termPrev, hi0, ↓reduceDIte]
            have hsub : B i ⟨i.val - 1, by omega⟩ =
                awRho q tj₁ tj₂ tj₃ tk (lo + 2 * (i.val - 1)) := by
              simp only [B, awBmat, lo]
              exact tridiagMatrix_apply_sub _ _ _ i ⟨i.val - 1, by omega⟩ (by dsimp; omega)
            have hsup : B ⟨i.val - 1, by omega⟩ i = 1 := by
              simp only [B, awBmat]
              exact tridiagMatrix_apply_sup _ _ _ ⟨i.val - 1, by omega⟩ i (by dsimp; omega)
            rw [hsub, hsup]; simp only [jv]; ring
          · have hf : (Finset.univ.filter fun r : Fin m => r.val + 1 = i.val) = ∅ := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false]; omega
            rw [hf, Finset.sum_empty]; simp [termPrev, hi0]
        have hnext : (∑ r ∈ Finset.univ.filter fun r : Fin m => i.val + 1 = r.val,
            (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * r.val) -
              chi q (lo + 2 * i.val) - chi q (lo + 2 * i.val)) * B i r * B r i) = termNext := by
          by_cases him : i.val + 1 < m
          · have hf : (Finset.univ.filter fun r : Fin m => i.val + 1 = r.val) =
                {⟨i.val + 1, him⟩} := by
              ext r; simp [Fin.ext_iff, eq_comm]
            rw [hf, Finset.sum_singleton]
            simp only [termNext, him, ↓reduceDIte]
            have hsup : B i ⟨i.val + 1, him⟩ = 1 := by
              simp only [B, awBmat]
              exact tridiagMatrix_apply_sup _ _ _ i ⟨i.val + 1, him⟩ rfl
            have hsub : B ⟨i.val + 1, him⟩ i = awRho q tj₁ tj₂ tj₃ tk jv := by
              simp only [B, awBmat, jv, lo]
              exact tridiagMatrix_apply_sub _ _ _ ⟨i.val + 1, him⟩ i rfl
            rw [hsup, hsub]; simp only [jv]; ring
          · have hf : (Finset.univ.filter fun r : Fin m => i.val + 1 = r.val) = ∅ := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false]; omega
            rw [hf, Finset.sum_empty]; simp [termNext, him]
        rw [hdiag, hprev, hnext]; ring
      · intro r _ hr
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and, not_or] at hr
        have h0' : i.val ≠ r.val := fun h => hr.1.1 (Fin.ext h.symm)
        have hB0 : B i r = 0 := tridiagMatrix_apply_zero _ _ _ i r h0' hr.2 hr.1.2
        rw [hB0, mul_zero, zero_mul]
    rw [hdiag_sum]
    have hBii : B i i = awDiagB q tj₁ tj₂ tj₃ tk jv := by
      simp only [B, awBmat, tridiagMatrix_apply_diag, jv, lo]
    rw [hBii]
    change termPrev + termNext + tq q ^ 2 * chi q jv * awDiagB q tj₁ tj₂ tj₃ tk jv ^ 2 =
      tq q ^ 2 * (T q ^ 2 * chi q jv + awC0 q tj₁ tj₂ tj₃ tk * awDiagB q tj₁ tj₂ tj₃ tk jv -
        T q * awA0 q tj₁ tj₂ tj₃ tk)
    by_cases hj0 : jv = 0
    · obtain ⟨h12, h3k⟩ := hzero_lo jv (by simp only [jv]; omega) hj0
      have hi0 : i.val = 0 := by simp only [jv] at hj0; omega
      have hlo0 : lo = 0 := by simp only [jv] at hj0; omega
      have hprev0 : termPrev = 0 := by simp [termPrev, hi0]
      have hnext_eq : termNext = Delta q * qBr q 3 * awRho q tj₁ tj₂ tj₃ tk 0 := by
        by_cases him : i.val + 1 < m
        · simp only [termNext, dite_eq_left him, hj0, hi0, hlo0]
          have hEp : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q 2 - 2 * chi q 0 =
              Delta q * qBr q 3 := by
            simp only [chi, mu, Delta, qBr, qBrZ, Nat.cast_zero, Nat.cast_ofNat, zero_add,
              zpow_neg, zpow_ofNat]
            norm_num
            field_simp [hq0]; ring
          rw [show (0 + 2 * (0 + 1) : ℕ) = 2 by omega, hEp]
        · simp only [termNext, him, ↓reduceDIte]
          have hhi0 : highA tj₁ tj₂ tj₃ tk = 0 := by omega
          have h0_eq : (0 : ℕ) = highA tj₁ tj₂ tj₃ tk := hhi0.symm
          rw [h0_eq, awRho_zero_of_highA, mul_zero]
      rw [hprev0, zero_add, hnext_eq, hj0]
      subst h12; subst h3k
      have hcore := aw_diag_3b_zero_core (q := (q : K))
        (z₁ := (q : K) ^ ((tj₁ : ℤ) + 1)) (z₃ := (q : K) ^ ((tj₃ : ℤ) + 1))
        hq0 (zpow_ne_zero _ hq0) (zpow_ne_zero _ hq0)
        (by simpa [T, chi, mu_eq_sMu] using T_ne_zero hq)
        (by simpa [tq, qBr_eq_sBr] using tq_ne_zero hq)
        (by simpa [Delta, qBr_eq_sBr] using Delta_ne_zero hq)
        (by simpa [qBr_eq_sBr] using qBr_ne_zero hq (show 0 < 3 by omega))
      dsimp only at hcore
      have h1 : chi q tj₁ = sMu ((q : K) ^ ((tj₁ : ℤ) + 1)) := mu_eq_sMu q _
      have h3 : chi q tj₃ = sMu ((q : K) ^ ((tj₃ : ℤ) + 1)) := mu_eq_sMu q _
      have hT_eq : T q = sMu (q : K) := by simp [T, chi, mu_eq_sMu]
      have htq_eq : tq q = sBr (q : K) := by simp [tq, qBr_eq_sBr]
      have hD_eq : Delta q = sBr ((q : K) ^ 2) := by simp [Delta, qBr_eq_sBr]
      have hb3_eq : qBr q 3 = sBr ((q : K) ^ 3) := by simp [qBr_eq_sBr]
      have hb1_eq : qBr q 1 = sBr (q : K) := by simp [qBr_eq_sBr]
      have hb2_eq : qBr q 2 = sBr ((q : K) ^ 2) := by simp [qBr_eq_sBr]
      have hchi0 : chi q 0 = sMu (q : K) := by simp [chi, mu_eq_sMu]
      have hp4_1 : awP4 q tj₁ tj₁ 2 =
          (sMu ((q : K) ^ ((tj₁ : ℤ) + 1) * (q : K) ^ ((tj₁ : ℤ) + 1)) - sMu ((q : K) ^ 2)) *
          (sMu ((q : K) ^ 2) - sMu ((q : K) ^ ((tj₁ : ℤ) + 1) * ((q : K) ^ ((tj₁ : ℤ) + 1))⁻¹)) := by
        simp only [awP4, mu_eq_sMu]
        have e1 : (q : K) ^ ((tj₁ : ℤ) + tj₁ + 2) =
            (q : K) ^ ((tj₁ : ℤ) + 1) * (q : K) ^ ((tj₁ : ℤ) + 1) := by
          rw [← zpow_add₀ hq0]; congr 1; omega
        have e2 : (q : K) ^ ((tj₁ : ℤ) - tj₁) =
            (q : K) ^ ((tj₁ : ℤ) + 1) * ((q : K) ^ ((tj₁ : ℤ) + 1))⁻¹ := by
          rw [sub_self, zpow_zero, mul_inv_cancel₀ (zpow_ne_zero _ hq0)]
        rw [e1, e2, zpow_ofNat]
      have hp4_3 : awP4 q tj₃ tj₃ 2 =
          (sMu ((q : K) ^ ((tj₃ : ℤ) + 1) * (q : K) ^ ((tj₃ : ℤ) + 1)) - sMu ((q : K) ^ 2)) *
          (sMu ((q : K) ^ 2) - sMu ((q : K) ^ ((tj₃ : ℤ) + 1) * ((q : K) ^ ((tj₃ : ℤ) + 1))⁻¹)) := by
        simp only [awP4, mu_eq_sMu]
        have e1 : (q : K) ^ ((tj₃ : ℤ) + tj₃ + 2) =
            (q : K) ^ ((tj₃ : ℤ) + 1) * (q : K) ^ ((tj₃ : ℤ) + 1) := by
          rw [← zpow_add₀ hq0]; congr 1; omega
        have e2 : (q : K) ^ ((tj₃ : ℤ) - tj₃) =
            (q : K) ^ ((tj₃ : ℤ) + 1) * ((q : K) ^ ((tj₃ : ℤ) + 1))⁻¹ := by
          rw [sub_self, zpow_zero, mul_inv_cancel₀ (zpow_ne_zero _ hq0)]
        rw [e1, e2, zpow_ofNat]
      simp only [awRho, awRhoNum, awDiagB, ↓reduceIte, awA0, awC0, Nat.cast_zero, zero_add,
        hp4_1, hp4_3, hD_eq, hb1_eq, hb2_eq, hb3_eq, hT_eq, htq_eq, hchi0, h1, h3]
      convert hcore using 2
      ring
    · -- Positive vertex `jv ≥ 1`.
      have hjpos : 0 < jv := by omega
      have hprev_eq : termPrev = -(Delta q) * awRhoNum q tj₁ tj₂ tj₃ tk (jv : ℤ) /
          (qBr q jv ^ 2 * qBr q (jv + 1)) := by
        by_cases hi0 : 0 < i.val
        · simp only [termPrev, hi0, ↓reduceDIte]
          have hjm2 : lo + 2 * (i.val - 1) + 2 = jv := by simp only [jv]; omega
          have hjm1 : lo + 2 * (i.val - 1) + 1 = jv - 1 := by simp only [jv]; omega
          have hjm3 : lo + 2 * (i.val - 1) + 3 = jv + 1 := by simp only [jv]; omega
          have hEm : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * (i.val - 1)) -
              2 * chi q jv = -(Delta q) * qBr q (jv - 1) := by
            have e0 : (q : K) ^ (((lo + 2 * (i.val - 1) : ℕ) : ℤ) + 1) =
                (q : K) ^ ((jv : ℤ) - 1) := by congr 1; omega
            have e1 : (q : K) ^ ((jv : ℤ) + 1) = (q : K) ^ 2 * (q : K) ^ ((jv : ℤ) - 1) := by
              rw [show ((jv : ℤ) + 1) = ((jv : ℤ) - 1) + 2 by omega]; exact zpow_step2 q _
            have e2 : (q : K) ^ ((jv - 1 : ℕ) : ℤ) = (q : K) ^ ((jv : ℤ) - 1) := by
              congr 1; omega
            simp only [chi, mu, Delta, qBr, qBrZ, zpow_neg, e0, e1, e2, Nat.cast_ofNat, zpow_ofNat]
            have hu : (q : K) ^ ((jv : ℤ) - 1) ≠ 0 := zpow_ne_zero _ hq0
            field_simp [hq0, hu]; ring
          have hb_ne : qBr q (jv - 1) ≠ 0 := qBr_ne_zero hq (by omega)
          rw [hEm]
          simp only [awRho, hjm1, hjm2, hjm3]
          have hcast : ((lo + 2 * (i.val - 1) : ℕ) : ℤ) + 2 = (jv : ℤ) := by omega
          rw [hcast]
          field_simp [hb_ne]
        · have hi0' : i.val = 0 := by omega
          have hlo_eq : jv = lo := by simp only [jv, hi0', mul_zero, add_zero]
          simp only [termPrev, hi0, ↓reduceDIte, hlo_eq, lo, awRhoNum_zero_of_lowA, mul_zero,
            zero_div]
      have hnext_eq : termNext = Delta q * qBr q (jv + 3) * awRho q tj₁ tj₂ tj₃ tk jv := by
        by_cases him : i.val + 1 < m
        · simp only [termNext, him, ↓reduceDIte]
          have hjp2 : lo + 2 * (i.val + 1) = jv + 2 := by simp only [jv]; omega
          rw [hjp2]
          have hEp : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (jv + 2) - 2 * chi q jv =
              Delta q * qBr q (jv + 3) := by
            have e1 : (q : K) ^ (((jv + 2 : ℕ) : ℤ) + 1) =
                (q : K) ^ 2 * (q : K) ^ ((jv : ℤ) + 1) := zpow_step2_nat q jv
            have e2 : (q : K) ^ ((jv + 3 : ℕ) : ℤ) =
                (q : K) ^ 2 * (q : K) ^ ((jv : ℤ) + 1) := zpow_step3_nat q jv
            simp only [chi, mu, Delta, qBr, qBrZ, zpow_neg, e1, e2, Nat.cast_ofNat, zpow_ofNat]
            have hu : (q : K) ^ ((jv : ℤ) + 1) ≠ 0 := zpow_ne_zero _ hq0
            field_simp [hq0, hu]; ring
          rw [hEp]
        · simp only [termNext, him, ↓reduceDIte]
          have htop : jv = highA tj₁ tj₂ tj₃ tk := by
            have := i.isLt; simp only [jv]; omega
          rw [htop, awRho_zero_of_highA, mul_zero]
      rw [hprev_eq, hnext_eq]
      let u : K := (q : K) ^ ((jv : ℤ) + 1)
      have hu : u ≠ 0 := zpow_ne_zero _ hq0
      have hcore := aw_diag_3b_core (q := (q : K))
        (z₁ := (q : K) ^ ((tj₁ : ℤ) + 1)) (z₂ := (q : K) ^ ((tj₂ : ℤ) + 1))
        (z₃ := (q : K) ^ ((tj₃ : ℤ) + 1)) (zₖ := (q : K) ^ ((tk : ℤ) + 1)) (u := u)
        hq0 (zpow_ne_zero _ hq0) (zpow_ne_zero _ hq0) (zpow_ne_zero _ hq0) (zpow_ne_zero _ hq0) hu
        (by
          have : (q : K)⁻¹ * u = (q : K) ^ (jv : ℤ) := by
            simp only [u]; rw [← zpow_neg_one, ← zpow_add₀ hq0]; congr 1; omega
          rw [this, ← qBr_eq_sBr]; exact qBr_ne_zero hq hjpos)
        (by
          have h := qBr_ne_zero hq (show 0 < jv + 1 by omega)
          rwa [qBr_eq_sBr, Nat.cast_add, Nat.cast_one] at h)
        (by
          have : (q : K) * u = (q : K) ^ ((jv + 2 : ℕ) : ℤ) := by
            simp only [u]; rw [show ((jv + 2 : ℕ) : ℤ) = ((jv : ℤ) + 1) + 1 by omega]
            exact (zpow_step1 q _).symm
          rw [this, ← qBr_eq_sBr]; exact qBr_ne_zero hq (by omega))
        (by
          have : (q : K) ^ 2 * u = (q : K) ^ ((jv + 3 : ℕ) : ℤ) := (zpow_step3_nat q jv).symm
          rw [this, ← qBr_eq_sBr]; exact qBr_ne_zero hq (by omega))
        (by
          have h1 : sMu u = chi q jv := (mu_eq_sMu q _).symm
          have h2 : sMu (q : K) = T q := by simp [T, chi, mu_eq_sMu]
          rw [h1, h2]; exact chi_sq_sub_T_sq_ne_zero hq hjpos)
      dsimp only at hcore
      have hqmu : (q : K)⁻¹ * u = (q : K) ^ (jv : ℤ) := by
        simp only [u]; rw [← zpow_neg_one, ← zpow_add₀ hq0]; congr 1; omega
      have hqu : (q : K) * u = (q : K) ^ ((jv : ℤ) + 2) := by
        simp only [u]; rw [show ((jv : ℤ) + 2) = ((jv : ℤ) + 1) + 1 by omega]
        exact (zpow_step1 q _).symm
      have hq2u : (q : K) ^ 2 * u = (q : K) ^ ((jv : ℤ) + 3) := by
        simp only [u]; rw [show ((jv : ℤ) + 3) = ((jv : ℤ) + 1) + 2 by omega, zpow_step2]
      have hP4_conv : ∀ (a b : ℕ) (M : ℤ),
          awP4 q a b M = (sMu ((q : K) ^ ((a : ℤ) + 1) * (q : K) ^ ((b : ℤ) + 1)) -
            sMu ((q : K) ^ M)) *
            (sMu ((q : K) ^ M) -
              sMu ((q : K) ^ ((a : ℤ) + 1) * ((q : K) ^ ((b : ℤ) + 1))⁻¹)) := by
        intro a b M
        simp only [awP4, mu_eq_sMu]
        have e1 : (q : K) ^ ((a : ℤ) + b + 2) =
            (q : K) ^ ((a : ℤ) + 1) * (q : K) ^ ((b : ℤ) + 1) := by
          rw [← zpow_add₀ hq0]; congr 1; omega
        have e2 : (q : K) ^ ((a : ℤ) - b) =
            (q : K) ^ ((a : ℤ) + 1) * ((q : K) ^ ((b : ℤ) + 1))⁻¹ := by
          rw [← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
        rw [e1, e2]
      have hT_eq : T q = sMu (q : K) := by simp [T, chi, mu_eq_sMu]
      have htq_eq : tq q = sBr (q : K) := by simp [tq, qBr_eq_sBr]
      have hD_eq : Delta q = sBr ((q : K) ^ 2) := by simp [Delta, qBr_eq_sBr]
      have hbj : qBr q jv = sBr ((q : K)⁻¹ * u) := by rw [hqmu, qBr_eq_sBr]
      have hbjp1 : qBr q (jv + 1) = sBr u := by
        simp only [qBr_eq_sBr, u, Nat.cast_add, Nat.cast_one]
      have hbjp2 : qBr q (jv + 2) = sBr ((q : K) * u) := by
        rw [hqu, qBr_eq_sBr]; congr 2
      have hbjp3 : qBr q (jv + 3) = sBr ((q : K) ^ 2 * u) := by
        rw [hq2u, qBr_eq_sBr]; congr 2
      simp only [awDiagB, hj0, ↓reduceIte, awRho, awRhoNum, hP4_conv, ← hqmu, ← hqu,
        awA0, awB0, awC0, hD_eq, hbj, hbjp1, hbjp2, hbjp3, hT_eq, htq_eq,
        chi, mu_eq_sMu]
      convert hcore using 2
      ring
  · -- Off-diagonal `i ≠ j`.
    have hne : i ≠ j := fun h => h0 (congrArg Fin.val h)
    simp only [hne, ↓reduceIte, mul_zero, zero_add, sub_zero]
    by_cases h1 : i.val + 1 = j.val
    · -- Superdiagonal `j = i + 1`: sum picks up `r = i` and `r = j`.
      have hsum : (∑ r : Fin m, (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * r.val) -
            chi q (lo + 2 * i.val) - chi q (lo + 2 * j.val)) * B i r * B r j) =
          (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * i.val) -
            chi q (lo + 2 * i.val) - chi q (lo + 2 * j.val)) * B i i +
          (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * j.val) -
            chi q (lo + 2 * i.val) - chi q (lo + 2 * j.val)) * B j j := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin m))),
          Finset.sum_pair hne]
        · have hBij : B i j = 1 := tridiagMatrix_apply_sup _ _ _ i j h1
          rw [hBij, mul_one, mul_one]
        · intro r _ hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          have hri : i.val ≠ r.val := fun h => hr.1 (Fin.ext h.symm)
          have hrj : r.val ≠ j.val := fun h => hr.2 (Fin.ext h)
          by_cases hri1 : r.val + 1 = i.val
          · have hBrj : B r j = 0 :=
              tridiagMatrix_apply_zero _ _ _ r j hrj (by omega) (by omega)
            rw [hBrj, mul_zero]
          · have hBir : B i r = 0 :=
              tridiagMatrix_apply_zero _ _ _ i r hri (by omega) hri1
            rw [hBir, mul_zero, zero_mul]
      rw [hsum]
      have hBij : B i j = 1 := tridiagMatrix_apply_sup _ _ _ i j h1
      have hBii : B i i = awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) :=
        tridiagMatrix_apply_diag _ _ _ i
      have hBjj : B j j = awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * j.val) :=
        tridiagMatrix_apply_diag _ _ _ j
      have hj_eq : lo + 2 * j.val = (lo + 2 * i.val) + 2 := by omega
      rw [hBij, mul_one, hBii, hBjj, hj_eq]
      let jv := lo + 2 * i.val
      change (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q jv - chi q jv - chi q (jv + 2)) *
          awDiagB q tj₁ tj₂ tj₃ tk jv +
        (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (jv + 2) - chi q jv - chi q (jv + 2)) *
          awDiagB q tj₁ tj₂ tj₃ tk (jv + 2) = tq q ^ 2 * awC0 q tj₁ tj₂ tj₃ tk
      by_cases hj0 : jv = 0
      · obtain ⟨h12, h3k⟩ := hzero_lo jv (by simp only [jv]; omega) hj0
        rw [hj0]; subst h12; subst h3k
        have hcore := aw_step_3b_zero_core (q := (q : K))
          (z₁ := (q : K) ^ ((tj₁ : ℤ) + 1)) (z₃ := (q : K) ^ ((tj₃ : ℤ) + 1))
          hq0
          (by simpa [T, chi, mu_eq_sMu] using T_ne_zero hq)
          (by
            have h1 : sMu ((q : K) ^ 3) = chi q 2 := by simp [chi, mu_eq_sMu]
            have h2 : sMu (q : K) = T q := by simp [T, chi, mu_eq_sMu]
            rw [h1, h2]; exact chi_sq_sub_T_sq_ne_zero hq (by omega))
        dsimp only at hcore
        have hT_eq : T q = sMu (q : K) := by simp [T, chi, mu_eq_sMu]
        have htq_eq : tq q = sBr (q : K) := by simp [tq, qBr_eq_sBr]
        have h2ne : (2 : ℕ) ≠ 0 := by omega
        simp only [zero_add, awDiagB, ↓reduceIte, h2ne, awB0, awC0, hT_eq, htq_eq, chi, mu_eq_sMu,
          Nat.cast_zero, Nat.cast_ofNat, zpow_one]
        rw [show ((2 : ℤ) + 1) = (3 : ℕ) by omega, zpow_natCast]
        convert hcore using 2 <;> ring
      · have hjpos : 0 < jv := by omega
        have hjp2 : jv + 2 ≠ 0 := by omega
        let u : K := (q : K) ^ ((jv : ℤ) + 1)
        have hu : u ≠ 0 := zpow_ne_zero _ hq0
        have hq2u : (q : K) ^ 2 * u = (q : K) ^ (((jv + 2 : ℕ) : ℤ) + 1) :=
          (zpow_step2_nat q jv).symm
        have hcore := aw_step_3b_core (q := (q : K))
          (z₁ := (q : K) ^ ((tj₁ : ℤ) + 1)) (z₂ := (q : K) ^ ((tj₂ : ℤ) + 1))
          (z₃ := (q : K) ^ ((tj₃ : ℤ) + 1)) (zₖ := (q : K) ^ ((tk : ℤ) + 1)) (u := u)
          hq0 hu
          (by
            have h1 : sMu u = chi q jv := (mu_eq_sMu q _).symm
            have h2 : sMu (q : K) = T q := by simp [T, chi, mu_eq_sMu]
            rw [h1, h2]; exact chi_sq_sub_T_sq_ne_zero hq hjpos)
          (by
            have h1 : sMu ((q : K) ^ 2 * u) = chi q (jv + 2) := by
              rw [hq2u]; exact (mu_eq_sMu q _).symm
            have h2 : sMu (q : K) = T q := by simp [T, chi, mu_eq_sMu]
            rw [h1, h2]; exact chi_sq_sub_T_sq_ne_zero hq (by omega))
        dsimp only at hcore
        have hT_eq : T q = sMu (q : K) := by simp [T, chi, mu_eq_sMu]
        have htq_eq : tq q = sBr (q : K) := by simp [tq, qBr_eq_sBr]
        have hchij : chi q jv = sMu u := mu_eq_sMu q _
        have hchij2 : chi q (jv + 2) = sMu ((q : K) ^ 2 * u) := by rw [hq2u, chi, mu_eq_sMu]
        simp only [awDiagB, hj0, hjp2, ↓reduceIte, awB0, awC0, hT_eq, htq_eq]
        rw [hchij, hchij2]
        simp only [chi, mu_eq_sMu]
        exact hcore
    · by_cases h2 : j.val + 1 = i.val
      · -- Subdiagonal `i = j + 1`: identical step identity multiplied by `B i j = ρ_j`.
        have hsum : (∑ r : Fin m, (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * r.val) -
              chi q (lo + 2 * i.val) - chi q (lo + 2 * j.val)) * B i r * B r j) =
            ((((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * j.val) -
              chi q (lo + 2 * j.val) - chi q (lo + 2 * i.val)) * B j j +
            (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * i.val) -
              chi q (lo + 2 * j.val) - chi q (lo + 2 * i.val)) * B i i) * B i j := by
          rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin m))),
            Finset.sum_pair hne]
          · ring
          · intro r _ hr
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
            have hri : i.val ≠ r.val := fun h => hr.1 (Fin.ext h.symm)
            have hrj : r.val ≠ j.val := fun h => hr.2 (Fin.ext h)
            by_cases hrj1 : j.val + 1 = r.val
            · exact (hri (by omega)).elim
            · by_cases hri1 : i.val + 1 = r.val
              · have hBrj : B r j = 0 :=
                  tridiagMatrix_apply_zero _ _ _ r j hrj (by omega) (by omega)
                rw [hBrj, mul_zero]
              · have hBir : B i r = 0 :=
                  tridiagMatrix_apply_zero _ _ _ i r hri hri1 (by omega)
                rw [hBir, mul_zero, zero_mul]
        rw [hsum]
        have hBii : B i i = awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) :=
          tridiagMatrix_apply_diag _ _ _ i
        have hBjj : B j j = awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * j.val) :=
          tridiagMatrix_apply_diag _ _ _ j
        have hi_eq : lo + 2 * i.val = (lo + 2 * j.val) + 2 := by omega
        rw [hBii, hBjj, hi_eq]
        suffices hstep :
            (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * j.val) -
                chi q (lo + 2 * j.val) - chi q (lo + 2 * j.val + 2)) *
              awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * j.val) +
            (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * j.val + 2) -
                chi q (lo + 2 * j.val) - chi q (lo + 2 * j.val + 2)) *
              awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * j.val + 2) = tq q ^ 2 * awC0 q tj₁ tj₂ tj₃ tk by
          rw [hstep]; ring
        let jv := lo + 2 * j.val
        change (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q jv - chi q jv - chi q (jv + 2)) *
            awDiagB q tj₁ tj₂ tj₃ tk jv +
          (((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (jv + 2) - chi q jv - chi q (jv + 2)) *
            awDiagB q tj₁ tj₂ tj₃ tk (jv + 2) = tq q ^ 2 * awC0 q tj₁ tj₂ tj₃ tk
        by_cases hj0 : jv = 0
        · obtain ⟨h12, h3k⟩ := hzero_lo jv (by simp only [jv]; omega) hj0
          rw [hj0]; subst h12; subst h3k
          have hcore := aw_step_3b_zero_core (q := (q : K))
            (z₁ := (q : K) ^ ((tj₁ : ℤ) + 1)) (z₃ := (q : K) ^ ((tj₃ : ℤ) + 1))
            hq0
            (by simpa [T, chi, mu_eq_sMu] using T_ne_zero hq)
            (by
              have h1 : sMu ((q : K) ^ 3) = chi q 2 := by simp [chi, mu_eq_sMu]
              have h2 : sMu (q : K) = T q := by simp [T, chi, mu_eq_sMu]
              rw [h1, h2]; exact chi_sq_sub_T_sq_ne_zero hq (by omega))
          dsimp only at hcore
          have hT_eq : T q = sMu (q : K) := by simp [T, chi, mu_eq_sMu]
          have htq_eq : tq q = sBr (q : K) := by simp [tq, qBr_eq_sBr]
          have h2ne : (2 : ℕ) ≠ 0 := by omega
          simp only [zero_add, awDiagB, ↓reduceIte, h2ne, awB0, awC0, hT_eq, htq_eq, chi, mu_eq_sMu,
            Nat.cast_zero, Nat.cast_ofNat, zpow_one]
          rw [show ((2 : ℤ) + 1) = (3 : ℕ) by omega, zpow_natCast]
          convert hcore using 2 <;> ring
        · have hjpos : 0 < jv := by omega
          have hjp2 : jv + 2 ≠ 0 := by omega
          let u : K := (q : K) ^ ((jv : ℤ) + 1)
          have hu : u ≠ 0 := zpow_ne_zero _ hq0
          have hq2u : (q : K) ^ 2 * u = (q : K) ^ (((jv + 2 : ℕ) : ℤ) + 1) :=
            (zpow_step2_nat q jv).symm
          have hcore := aw_step_3b_core (q := (q : K))
            (z₁ := (q : K) ^ ((tj₁ : ℤ) + 1)) (z₂ := (q : K) ^ ((tj₂ : ℤ) + 1))
            (z₃ := (q : K) ^ ((tj₃ : ℤ) + 1)) (zₖ := (q : K) ^ ((tk : ℤ) + 1)) (u := u)
            hq0 hu
            (by
              have h1 : sMu u = chi q jv := (mu_eq_sMu q _).symm
              have h2 : sMu (q : K) = T q := by simp [T, chi, mu_eq_sMu]
              rw [h1, h2]; exact chi_sq_sub_T_sq_ne_zero hq hjpos)
            (by
              have h1 : sMu ((q : K) ^ 2 * u) = chi q (jv + 2) := by
                rw [hq2u]; exact (mu_eq_sMu q _).symm
              have h2 : sMu (q : K) = T q := by simp [T, chi, mu_eq_sMu]
              rw [h1, h2]; exact chi_sq_sub_T_sq_ne_zero hq (by omega))
          dsimp only at hcore
          have hT_eq : T q = sMu (q : K) := by simp [T, chi, mu_eq_sMu]
          have htq_eq : tq q = sBr (q : K) := by simp [tq, qBr_eq_sBr]
          have hchij : chi q jv = sMu u := mu_eq_sMu q _
          have hchij2 : chi q (jv + 2) = sMu ((q : K) ^ 2 * u) := by rw [hq2u, chi, mu_eq_sMu]
          simp only [awDiagB, hj0, hjp2, ↓reduceIte, awB0, awC0, hT_eq, htq_eq]
          rw [hchij, hchij2]
          simp only [chi, mu_eq_sMu]
          exact hcore
      · -- `|i - j| ≥ 2`: `B i j = 0`, and for `|i - j| = 2` the midpoint coefficient vanishes!
        have hBij0 : B i j = 0 := tridiagMatrix_apply_zero _ _ _ i j h0 h1 h2
        rw [hBij0, mul_zero, mul_zero]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hri : i.val + 1 = r.val ∧ r.val + 1 = j.val
        · have heq1 : lo + 2 * r.val = (lo + 2 * i.val) + 2 := by omega
          have heq2 : lo + 2 * j.val = (lo + 2 * i.val) + 4 := by omega
          rw [heq1, heq2]
          have hcoeff : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * i.val + 2) -
              chi q (lo + 2 * i.val) - chi q (lo + 2 * i.val + 4) = 0 := by
            let u : K := (q : K) ^ (((lo + 2 * i.val : ℕ) : ℤ) + 1)
            have hu : u ≠ 0 := zpow_ne_zero _ hq0
            have e2 : (q : K) ^ (((lo + 2 * i.val + 2 : ℕ) : ℤ) + 1) = (q : K) ^ 2 * u :=
              zpow_step2_nat q (lo + 2 * i.val)
            have e4 : (q : K) ^ (((lo + 2 * i.val + 4 : ℕ) : ℤ) + 1) = (q : K) ^ 4 * u := by
              simp only [u]; rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; omega
            simp only [chi, mu, zpow_neg, e2, e4]
            change ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * ((q : K) ^ 2 * u + ((q : K) ^ 2 * u)⁻¹) -
              (u + u⁻¹) - ((q : K) ^ 4 * u + ((q : K) ^ 4 * u)⁻¹) = 0
            field_simp [hq0, hu]; ring
          rw [hcoeff, zero_mul, zero_mul]
        · by_cases hrj : j.val + 1 = r.val ∧ r.val + 1 = i.val
          · have heq1 : lo + 2 * r.val = (lo + 2 * j.val) + 2 := by omega
            have heq2 : lo + 2 * i.val = (lo + 2 * j.val) + 4 := by omega
            rw [heq1, heq2]
            have hcoeff : ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * chi q (lo + 2 * j.val + 2) -
                chi q (lo + 2 * j.val + 4) - chi q (lo + 2 * j.val) = 0 := by
              let u : K := (q : K) ^ (((lo + 2 * j.val : ℕ) : ℤ) + 1)
              have hu : u ≠ 0 := zpow_ne_zero _ hq0
              have e2 : (q : K) ^ (((lo + 2 * j.val + 2 : ℕ) : ℤ) + 1) = (q : K) ^ 2 * u :=
                zpow_step2_nat q (lo + 2 * j.val)
              have e4 : (q : K) ^ (((lo + 2 * j.val + 4 : ℕ) : ℤ) + 1) = (q : K) ^ 4 * u := by
                simp only [u]; rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; omega
              simp only [chi, mu, zpow_neg, e2, e4]
              change ((q : K) ^ 2 + ((q : K) ^ 2)⁻¹) * ((q : K) ^ 2 * u + ((q : K) ^ 2 * u)⁻¹) -
                ((q : K) ^ 4 * u + ((q : K) ^ 4 * u)⁻¹) - (u + u⁻¹) = 0
              field_simp [hq0, hu]; ring
            rw [hcoeff, zero_mul, zero_mul]
          · by_cases hBir0 : i.val ≠ r.val ∧ i.val + 1 ≠ r.val ∧ r.val + 1 ≠ i.val
            · have hB0 : B i r = 0 :=
                tridiagMatrix_apply_zero _ _ _ i r hBir0.1 hBir0.2.1 hBir0.2.2
              rw [hB0, mul_zero, zero_mul]
            · have hBrj0 : B r j = 0 :=
                tridiagMatrix_apply_zero _ _ _ r j (by omega) (by omega) (by omega)
              rw [hBrj0, mul_zero]

theorem awABD_rel216 {q : Kˣ} (hq : NotRootOfUnity q) {tj₁ tj₂ tj₃ tk : ℕ}
    (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    awAmat q tj₁ tj₂ tj₃ tk +
        (Delta q)⁻¹ • qComm q (awBmat q tj₁ tj₂ tj₃ tk) (awDmat q tj₁ tj₂ tj₃ tk) =
      (awA0 q tj₁ tj₂ tj₃ tk / T q) • 1 :=
  aw_rel216_of_3b hq _ _ _ _ _ rfl (awAB_rel3b hq hk)

theorem awABD_rel217 {q : Kˣ} (hq : NotRootOfUnity q) {tj₁ tj₂ tj₃ tk : ℕ} :
    awBmat q tj₁ tj₂ tj₃ tk +
        (Delta q)⁻¹ • qComm q (awDmat q tj₁ tj₂ tj₃ tk) (awAmat q tj₁ tj₂ tj₃ tk) =
      (awB0 q tj₁ tj₂ tj₃ tk / T q) • 1 :=
  aw_rel217_of_3a hq _ _ _ _ _ rfl (awAB_rel3a hq)

theorem awABD_rel218 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    awDmat q tj₁ tj₂ tj₃ tk +
        (Delta q)⁻¹ • qComm q (awAmat q tj₁ tj₂ tj₃ tk) (awBmat q tj₁ tj₂ tj₃ tk) =
      (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 := by
  simp only [awDmat]; abel

theorem awABD_rel219 (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    awDpmat q tj₁ tj₂ tj₃ tk +
        (Delta q)⁻¹ • qComm q (awBmat q tj₁ tj₂ tj₃ tk) (awAmat q tj₁ tj₂ tj₃ tk) =
      (awC0 q tj₁ tj₂ tj₃ tk / T q) • 1 := by
  simp only [awDpmat]; abel

/-- Explicit tridiagonal matrix form of `awDmat`. -/
theorem awDmat_eq_tridiag {q : Kˣ} (hq : NotRootOfUnity q) (tj₁ tj₂ tj₃ tk : ℕ) :
    awDmat q tj₁ tj₂ tj₃ tk =
      tridiagMatrix
        (fun i => awDiagB q tj₂ tj₁ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i))
        (fun i => -((q : K) ^ (((lowA tj₁ tj₂ tj₃ tk + 2 * i : ℕ) : ℤ) + 2))⁻¹)
        (fun i => -((q : K) ^ (((lowA tj₁ tj₂ tj₃ tk + 2 * i : ℕ) : ℤ) + 2)) *
          awRho q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i)) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hT : T q ≠ 0 := T_ne_zero hq
  have hD : Delta q ≠ 0 := Delta_ne_zero hq
  let lo := lowA tj₁ tj₂ tj₃ tk
  ext i j
  simp only [awDmat, qComm, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    awAmat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : i.val = j.val
  · have hij : i = j := Fin.ext h0
    subst hij
    simp only [↓reduceIte, mul_one, awBmat, tridiagMatrix_apply_diag]
    have hcoeff : ((q : K) * (chi q (lo + 2 * i.val) * awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * i.val)) -
        (q : K)⁻¹ * (awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) * chi q (lo + 2 * i.val))) =
        tq q * chi q (lo + 2 * i.val) * awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) := by
      rw [tq_eq]; ring
    rw [hcoeff]
    have htD : (Delta q)⁻¹ * (tq q * chi q (lo + 2 * i.val) *
        awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * i.val)) =
        chi q (lo + 2 * i.val) * awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) / T q := by
      rw [Delta_eq_tq_mul_T]; field_simp [tq_ne_zero hq, hT]
    rw [htD]
    by_cases hlj : lo + 2 * i.val = 0
    · have hlo0 : lo = 0 := by omega
      have h12 : tj₁ = tj₂ := by
        have := le_max_left (absDiff tj₁ tj₂) (absDiff tj₃ tk)
        change absDiff tj₁ tj₂ ≤ lo at this
        simp only [absDiff] at this; omega
      have h3k : tj₃ = tk := by
        have := le_max_right (absDiff tj₁ tj₂) (absDiff tj₃ tk)
        change absDiff tj₃ tk ≤ lo at this
        simp only [absDiff] at this; omega
      rw [hlj, h12, h3k]
      simp only [awDiagB, ↓reduceIte, awC0, T, chi]
      field_simp [hT]; ring
    · have hd : chi q (lo + 2 * i.val) ^ 2 - T q ^ 2 ≠ 0 :=
        chi_sq_sub_T_sq_ne_zero hq (by omega)
      simp only [lo] at hlj hd ⊢
      simp only [awDiagB, hlj, ↓reduceIte, awB0, awC0]
      field_simp [hT, hd]; ring
  · have hne : i ≠ j := fun h => h0 (congrArg Fin.val h)
    simp only [hne, ↓reduceIte, mul_zero, zero_sub]
    by_cases h1 : i.val + 1 = j.val
    · rw [tridiagMatrix_apply_sup _ _ _ i j h1]
      have hBij : awBmat q tj₁ tj₂ tj₃ tk i j = 1 := tridiagMatrix_apply_sup _ _ _ i j h1
      rw [hBij, mul_one, one_mul]
      have hj_eq : lo + 2 * j.val = (lo + 2 * i.val) + 2 := by omega
      rw [hj_eq]
      let u : K := (q : K) ^ (((lo + 2 * i.val : ℕ) : ℤ) + 1)
      have hu : u ≠ 0 := zpow_ne_zero _ hq0
      have hq2u : (q : K) ^ (((lo + 2 * i.val + 2 : ℕ) : ℤ) + 1) = (q : K) ^ 2 * u :=
        zpow_step2_nat q (lo + 2 * i.val)
      have hqu : (q : K) ^ (((lo + 2 * i.val : ℕ) : ℤ) + 2) = (q : K) * u := by
        simp only [u]; rw [show (((lo + 2 * i.val : ℕ) : ℤ) + 2) = (((lo + 2 * i.val : ℕ) : ℤ) + 1) + 1 by omega]
        exact zpow_step1 q _
      rw [hqu]
      have hchi0 : chi q (lo + 2 * i.val) = u + u⁻¹ := by rw [chi, mu, zpow_neg]
      have hchi2 : chi q (lo + 2 * i.val + 2) = (q : K) ^ 2 * u + ((q : K) ^ 2 * u)⁻¹ := by
        rw [chi, mu, zpow_neg, hq2u]
      have hD_eq : Delta q = (q : K) ^ 2 - ((q : K) ^ 2)⁻¹ := Delta_eq q
      rw [hchi0, hchi2]
      field_simp [hD]
      rw [hD_eq]; field_simp [hq0, hu]; ring
    · by_cases h2 : j.val + 1 = i.val
      · rw [tridiagMatrix_apply_sub _ _ _ i j h2]
        have hBij : awBmat q tj₁ tj₂ tj₃ tk i j = awRho q tj₁ tj₂ tj₃ tk (lo + 2 * j.val) :=
          tridiagMatrix_apply_sub _ _ _ i j h2
        rw [hBij]
        have hi_eq : lo + 2 * i.val = (lo + 2 * j.val) + 2 := by omega
        rw [hi_eq]
        let u : K := (q : K) ^ (((lo + 2 * j.val : ℕ) : ℤ) + 1)
        have hu : u ≠ 0 := zpow_ne_zero _ hq0
        have hq2u : (q : K) ^ (((lo + 2 * j.val + 2 : ℕ) : ℤ) + 1) = (q : K) ^ 2 * u :=
          zpow_step2_nat q (lo + 2 * j.val)
        have hqu : (q : K) ^ (((lo + 2 * j.val : ℕ) : ℤ) + 2) = (q : K) * u := by
          simp only [u]; rw [show (((lo + 2 * j.val : ℕ) : ℤ) + 2) = (((lo + 2 * j.val : ℕ) : ℤ) + 1) + 1 by omega]
          exact zpow_step1 q _
        rw [hqu]
        have hsc : -((Delta q)⁻¹ * ((q : K) * chi q (lo + 2 * j.val + 2) -
            (q : K)⁻¹ * chi q (lo + 2 * j.val))) = -((q : K) * u) := by
          have hchi0 : chi q (lo + 2 * j.val) = u + u⁻¹ := by rw [chi, mu, zpow_neg]
          have hchi2 : chi q (lo + 2 * j.val + 2) = (q : K) ^ 2 * u + ((q : K) ^ 2 * u)⁻¹ := by
            rw [chi, mu, zpow_neg, hq2u]
          have hD_eq : Delta q = (q : K) ^ 2 - ((q : K) ^ 2)⁻¹ := Delta_eq q
          rw [hchi0, hchi2]
          field_simp [hD]
          rw [hD_eq]; field_simp [hq0, hu]; ring
        linear_combination (awRho q tj₁ tj₂ tj₃ tk (lo + 2 * j.val)) * hsc
      · rw [tridiagMatrix_apply_zero _ _ _ i j h0 h1 h2]
        have hBij0 : awBmat q tj₁ tj₂ tj₃ tk i j = 0 := tridiagMatrix_apply_zero _ _ _ i j h0 h1 h2
        rw [hBij0]; ring

/-- Explicit tridiagonal matrix form of `awDpmat`. -/
theorem awDpmat_eq_tridiag {q : Kˣ} (hq : NotRootOfUnity q) (tj₁ tj₂ tj₃ tk : ℕ) :
    awDpmat q tj₁ tj₂ tj₃ tk =
      tridiagMatrix
        (fun i => awDiagB q tj₂ tj₁ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i))
        (fun i => -((q : K) ^ (((lowA tj₁ tj₂ tj₃ tk + 2 * i : ℕ) : ℤ) + 2)))
        (fun i => -((q : K) ^ (((lowA tj₁ tj₂ tj₃ tk + 2 * i : ℕ) : ℤ) + 2))⁻¹ *
          awRho q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i)) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hT : T q ≠ 0 := T_ne_zero hq
  have hD : Delta q ≠ 0 := Delta_ne_zero hq
  let lo := lowA tj₁ tj₂ tj₃ tk
  ext i j
  simp only [awDpmat, qComm, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    awAmat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : i.val = j.val
  · have hij : i = j := Fin.ext h0
    subst hij
    simp only [↓reduceIte, mul_one, awBmat, tridiagMatrix_apply_diag]
    have hcoeff : ((q : K) * (awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) * chi q (lo + 2 * i.val)) -
        (q : K)⁻¹ * (chi q (lo + 2 * i.val) * awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * i.val))) =
        tq q * chi q (lo + 2 * i.val) * awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) := by
      rw [tq_eq]; ring
    rw [hcoeff]
    have htD : (Delta q)⁻¹ * (tq q * chi q (lo + 2 * i.val) *
        awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * i.val)) =
        chi q (lo + 2 * i.val) * awDiagB q tj₁ tj₂ tj₃ tk (lo + 2 * i.val) / T q := by
      rw [Delta_eq_tq_mul_T]; field_simp [tq_ne_zero hq, hT]
    rw [htD]
    by_cases hlj : lo + 2 * i.val = 0
    · have hlo0 : lo = 0 := by omega
      have h12 : tj₁ = tj₂ := by
        have := le_max_left (absDiff tj₁ tj₂) (absDiff tj₃ tk)
        change absDiff tj₁ tj₂ ≤ lo at this
        simp only [absDiff] at this; omega
      have h3k : tj₃ = tk := by
        have := le_max_right (absDiff tj₁ tj₂) (absDiff tj₃ tk)
        change absDiff tj₃ tk ≤ lo at this
        simp only [absDiff] at this; omega
      rw [hlj, h12, h3k]
      simp only [awDiagB, ↓reduceIte, awC0, T, chi]
      field_simp [hT]; ring
    · have hd : chi q (lo + 2 * i.val) ^ 2 - T q ^ 2 ≠ 0 :=
        chi_sq_sub_T_sq_ne_zero hq (by omega)
      simp only [lo] at hlj hd ⊢
      simp only [awDiagB, hlj, ↓reduceIte, awB0, awC0]
      field_simp [hT, hd]; ring
  · have hne : i ≠ j := fun h => h0 (congrArg Fin.val h)
    simp only [hne, ↓reduceIte, mul_zero, zero_sub]
    by_cases h1 : i.val + 1 = j.val
    · rw [tridiagMatrix_apply_sup _ _ _ i j h1]
      have hBij : awBmat q tj₁ tj₂ tj₃ tk i j = 1 := tridiagMatrix_apply_sup _ _ _ i j h1
      rw [hBij, mul_one, one_mul]
      have hj_eq : lo + 2 * j.val = (lo + 2 * i.val) + 2 := by omega
      rw [hj_eq]
      let u : K := (q : K) ^ (((lo + 2 * i.val : ℕ) : ℤ) + 1)
      have hu : u ≠ 0 := zpow_ne_zero _ hq0
      have hq2u : (q : K) ^ (((lo + 2 * i.val + 2 : ℕ) : ℤ) + 1) = (q : K) ^ 2 * u :=
        zpow_step2_nat q (lo + 2 * i.val)
      have hqu : (q : K) ^ (((lo + 2 * i.val : ℕ) : ℤ) + 2) = (q : K) * u := by
        simp only [u]; rw [show (((lo + 2 * i.val : ℕ) : ℤ) + 2) = (((lo + 2 * i.val : ℕ) : ℤ) + 1) + 1 by omega]
        exact zpow_step1 q _
      rw [hqu]
      have hchi0 : chi q (lo + 2 * i.val) = u + u⁻¹ := by rw [chi, mu, zpow_neg]
      have hchi2 : chi q (lo + 2 * i.val + 2) = (q : K) ^ 2 * u + ((q : K) ^ 2 * u)⁻¹ := by
        rw [chi, mu, zpow_neg, hq2u]
      have hD_eq : Delta q = (q : K) ^ 2 - ((q : K) ^ 2)⁻¹ := Delta_eq q
      rw [hchi0, hchi2]
      field_simp [hD]
      rw [hD_eq]; field_simp [hq0, hu]; ring
    · by_cases h2 : j.val + 1 = i.val
      · rw [tridiagMatrix_apply_sub _ _ _ i j h2]
        have hBij : awBmat q tj₁ tj₂ tj₃ tk i j = awRho q tj₁ tj₂ tj₃ tk (lo + 2 * j.val) :=
          tridiagMatrix_apply_sub _ _ _ i j h2
        rw [hBij]
        have hi_eq : lo + 2 * i.val = (lo + 2 * j.val) + 2 := by omega
        rw [hi_eq]
        let u : K := (q : K) ^ (((lo + 2 * j.val : ℕ) : ℤ) + 1)
        have hu : u ≠ 0 := zpow_ne_zero _ hq0
        have hq2u : (q : K) ^ (((lo + 2 * j.val + 2 : ℕ) : ℤ) + 1) = (q : K) ^ 2 * u :=
          zpow_step2_nat q (lo + 2 * j.val)
        have hqu : (q : K) ^ (((lo + 2 * j.val : ℕ) : ℤ) + 2) = (q : K) * u := by
          simp only [u]; rw [show (((lo + 2 * j.val : ℕ) : ℤ) + 2) = (((lo + 2 * j.val : ℕ) : ℤ) + 1) + 1 by omega]
          exact zpow_step1 q _
        rw [hqu]
        have hsc : -((Delta q)⁻¹ * ((q : K) * chi q (lo + 2 * j.val) -
            (q : K)⁻¹ * chi q (lo + 2 * j.val + 2))) = -((q : K) * u)⁻¹ := by
          have hchi0 : chi q (lo + 2 * j.val) = u + u⁻¹ := by rw [chi, mu, zpow_neg]
          have hchi2 : chi q (lo + 2 * j.val + 2) = (q : K) ^ 2 * u + ((q : K) ^ 2 * u)⁻¹ := by
            rw [chi, mu, zpow_neg, hq2u]
          have hD_eq : Delta q = (q : K) ^ 2 - ((q : K) ^ 2)⁻¹ := Delta_eq q
          rw [hchi0, hchi2]
          field_simp [hD]
          rw [hD_eq]; field_simp [hq0, hu]; ring
        linear_combination (awRho q tj₁ tj₂ tj₃ tk (lo + 2 * j.val)) * hsc
      · rw [tridiagMatrix_apply_zero _ _ _ i j h0 h1 h2]
        have hBij0 : awBmat q tj₁ tj₂ tj₃ tk i j = 0 := tridiagMatrix_apply_zero _ _ _ i j h0 h1 h2
        rw [hBij0]; ring

/-- Verification of Casimir relation `(4.17)` on `(awAmat, awBmat, awDmat)` via centrality of
`awOmega` and direct evaluation of the `(0, 0)` corner. -/
theorem awABD_rel417 {q : Kˣ} (hq : NotRootOfUnity q) {tj₁ tj₂ tj₃ tk : ℕ}
    (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    awOmega q (awA0 q tj₁ tj₂ tj₃ tk) (awB0 q tj₁ tj₂ tj₃ tk) (awC0 q tj₁ tj₂ tj₃ tk)
      (awAmat q tj₁ tj₂ tj₃ tk) (awBmat q tj₁ tj₂ tj₃ tk) (awDmat q tj₁ tj₂ tj₃ tk) =
      awOmegaVal q tj₁ tj₂ tj₃ tk • 1 := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  let m := blockDim tj₁ tj₂ tj₃ tk
  let lo := lowA tj₁ tj₂ tj₃ tk
  let A := awAmat q tj₁ tj₂ tj₃ tk
  let B := awBmat q tj₁ tj₂ tj₃ tk
  let D := awDmat q tj₁ tj₂ tj₃ tk
  let M := awOmega q (awA0 q tj₁ tj₂ tj₃ tk) (awB0 q tj₁ tj₂ tj₃ tk) (awC0 q tj₁ tj₂ tj₃ tk) A B D
  have hm_pos : 0 < m := blockDim_pos tj₁ tj₂ tj₃ tk
  have hcommA : A * M = M * A :=
    awOmega_comm_A hq _ _ _ A B D (awABD_rel217 hq) (awABD_rel218 q _ _ _ _)
  have hcommB : B * M = M * B :=
    awOmega_comm_B hq _ _ _ A B D (awABD_rel216 hq hk) (awABD_rel217 hq) (awABD_rel218 q _ _ _ _)
  -- Because `A` is diagonal with distinct entries, `M` is diagonal.
  have hM_off : ∀ i j : Fin m, i ≠ j → M i j = 0 := by
    intro i j hij
    have h := congrFun (congrFun hcommA i) j
    simp only [A, awAmat, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    have hne : chi q (lo + 2 * i.val) - chi q (lo + 2 * j.val) ≠ 0 := by
      intro h0
      have := chi_injective hq (sub_eq_zero.mp h0)
      exact hij (Fin.ext (by omega))
    have hprod : (chi q (lo + 2 * i.val) - chi q (lo + 2 * j.val)) * M i j = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hprod).resolve_left hne
  -- Because `B` has superdiagonal `1`, all diagonal entries of `M` equal `M 0 0`.
  have hM_diag : ∀ i : Fin m, M i i = M ⟨0, hm_pos⟩ ⟨0, hm_pos⟩ := by
    intro i
    suffices ∀ n (hn : n < m), M ⟨n, hn⟩ ⟨n, hn⟩ = M ⟨0, hm_pos⟩ ⟨0, hm_pos⟩ by
      exact this i.val i.isLt
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      let i0 : Fin m := ⟨n, by omega⟩
      let i1 : Fin m := ⟨n + 1, hn⟩
      have h := congrFun (congrFun hcommB i0) i1
      simp only [Matrix.mul_apply] at h
      have hL : (∑ r : Fin m, B i0 r * M r i1) = M i1 i1 := by
        rw [Finset.sum_eq_single i1]
        · have hB01 : B i0 i1 = 1 := tridiagMatrix_apply_sup _ _ _ i0 i1 rfl
          rw [hB01, one_mul]
        · intro r _ hr; rw [hM_off r i1 hr, mul_zero]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      have hR : (∑ r : Fin m, M i0 r * B r i1) = M i0 i0 := by
        rw [Finset.sum_eq_single i0]
        · have hB01 : B i0 i1 = 1 := tridiagMatrix_apply_sup _ _ _ i0 i1 rfl
          rw [hB01, mul_one]
        · intro r _ hr; rw [hM_off i0 r hr.symm, zero_mul]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      rw [hL, hR] at h
      rw [h, ih (by omega)]
  -- Evaluate the `(0, 0)` diagonal entry of `M`.
  have hM00 : M ⟨0, hm_pos⟩ ⟨0, hm_pos⟩ = awOmegaVal q tj₁ tj₂ tj₃ tk := by
    let z : Fin m := ⟨0, hm_pos⟩
    have hD_tr := awDmat_eq_tridiag hq tj₁ tj₂ tj₃ tk
    have hAA0 : (A * A) z z = chi q lo ^ 2 := by
      simp [A, awAmat, pow_two, z, lo]
    have hB00 : B z z = awDiagB q tj₁ tj₂ tj₃ tk lo := by
      simp [B, awBmat, tridiagMatrix_apply_diag, z, lo]
    have hD00 : D z z = (awC0 q tj₁ tj₂ tj₃ tk - chi q lo * awDiagB q tj₁ tj₂ tj₃ tk lo) / T q := by
      simp only [D, awDmat, qComm, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, ↓reduceIte, mul_one, awAmat, Matrix.diagonal_mul, Matrix.mul_diagonal,
        awBmat, tridiagMatrix_apply_diag, z, lo]
      have hT : T q ≠ 0 := T_ne_zero hq
      have htq : tq q ≠ 0 := tq_ne_zero hq
      have hqsub : (q : K) * (chi q (lowA tj₁ tj₂ tj₃ tk + 2 * 0) * awDiagB q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * 0)) -
          (q : K)⁻¹ * (awDiagB q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * 0) * chi q (lowA tj₁ tj₂ tj₃ tk + 2 * 0)) =
          tq q * chi q (lowA tj₁ tj₂ tj₃ tk) * awDiagB q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk) := by
        rw [tq_eq]; simp only [mul_zero, add_zero]; ring
      rw [hqsub, Delta_eq_tq_mul_T]
      field_simp [hT, htq]
    have hBB0 : (B * B) z z = B z z ^ 2 +
        if 1 < m then awRho q tj₁ tj₂ tj₃ tk lo else 0 := by
      rw [Matrix.mul_apply]
      by_cases hm1 : 1 < m
      · let o : Fin m := ⟨1, hm1⟩
        have hzo : z ≠ o := by intro h; have := congrArg Fin.val h; simp [z, o] at this
        rw [← Finset.sum_subset (Finset.subset_univ ({z, o} : Finset (Fin m))),
          Finset.sum_pair hzo, ite_eq_left hm1]
        · have hB01 : B z o = 1 := tridiagMatrix_apply_sup _ _ _ z o rfl
          have hB10 : B o z = awRho q tj₁ tj₂ tj₃ tk lo := by
            simpa [B, awBmat, z, lo] using
              tridiagMatrix_apply_sub (fun i => awDiagB q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i))
                (fun _ => (1 : K)) (fun i => awRho q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i)) o z rfl
          rw [hB01, hB10, one_mul, pow_two]
        · intro r _ hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          have hB0r : B z r = 0 := tridiagMatrix_apply_zero _ _ _ z r
            (fun h => hr.1 (Fin.ext h.symm)) (fun h => hr.2 (Fin.ext h.symm)) (by simp [z])
          rw [hB0r, zero_mul]
      · rw [Finset.sum_eq_single z, ite_eq_right hm1, add_zero, pow_two]
        · intro r _ hr; exact (hr (Fin.ext (by have := r.isLt; simp [z]; omega))).elim
        · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hDD0 : (D * D) z z = D z z ^ 2 +
        if 1 < m then awRho q tj₁ tj₂ tj₃ tk lo else 0 := by
      rw [Matrix.mul_apply]
      by_cases hm1 : 1 < m
      · let o : Fin m := ⟨1, hm1⟩
        have hzo : z ≠ o := by intro h; have := congrArg Fin.val h; simp [z, o] at this
        rw [← Finset.sum_subset (Finset.subset_univ ({z, o} : Finset (Fin m))),
          Finset.sum_pair hzo, ite_eq_left hm1]
        · have hD01 : D z o = -((q : K) ^ ((lo : ℤ) + 2))⁻¹ := by
            simp only [D, hD_tr]
            rw [tridiagMatrix_apply_sup _ _ _ z o rfl]
            simp [z, lo]
          have hD10 : D o z = -((q : K) ^ ((lo : ℤ) + 2)) * awRho q tj₁ tj₂ tj₃ tk lo := by
            simp only [D, hD_tr]
            rw [tridiagMatrix_apply_sub _ _ _ o z rfl]
            simp [z, lo]
          rw [hD01, hD10, pow_two]
          have hqu : (q : K) ^ ((lo : ℤ) + 2) ≠ 0 := zpow_ne_zero _ hq0
          field_simp [hqu]
        · intro r _ hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          have hD0r : D z r = 0 := by
            simp only [D, hD_tr]
            exact tridiagMatrix_apply_zero _ _ _ z r
              (fun h => hr.1 (Fin.ext h.symm)) (fun h => hr.2 (Fin.ext h.symm)) (by simp [z])
          rw [hD0r, zero_mul]
      · rw [Finset.sum_eq_single z, ite_eq_right hm1, add_zero, pow_two]
        · intro r _ hr; exact (hr (Fin.ext (by have := r.isLt; simp [z]; omega))).elim
        · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hABD0 : (A * B * D) z z = chi q lo * (B z z * D z z +
        if 1 < m then -((q : K) ^ ((lo : ℤ) + 2)) * awRho q tj₁ tj₂ tj₃ tk lo else 0) := by
      have hAB : (A * B * D) z z = chi q lo * (B * D) z z := by
        simp only [A, awAmat, mul_assoc, Matrix.diagonal_mul, z, lo, mul_zero, add_zero]
      rw [hAB]; congr 1
      rw [Matrix.mul_apply]
      by_cases hm1 : 1 < m
      · let o : Fin m := ⟨1, hm1⟩
        have hzo : z ≠ o := by intro h; have := congrArg Fin.val h; simp [z, o] at this
        rw [← Finset.sum_subset (Finset.subset_univ ({z, o} : Finset (Fin m))),
          Finset.sum_pair hzo, ite_eq_left hm1]
        · have hB01 : B z o = 1 := tridiagMatrix_apply_sup _ _ _ z o rfl
          have hD10 : D o z = -((q : K) ^ ((lo : ℤ) + 2)) * awRho q tj₁ tj₂ tj₃ tk lo := by
            simp only [D, hD_tr]
            rw [tridiagMatrix_apply_sub _ _ _ o z rfl]
            simp [z, lo]
          rw [hB01, hD10, one_mul]
        · intro r _ hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          have hB0r : B z r = 0 := tridiagMatrix_apply_zero _ _ _ z r
            (fun h => hr.1 (Fin.ext h.symm)) (fun h => hr.2 (Fin.ext h.symm)) (by simp [z])
          rw [hB0r, zero_mul]
      · rw [Finset.sum_eq_single z, ite_eq_right hm1, add_zero]
        · intro r _ hr; exact (hr (Fin.ext (by have := r.isLt; simp [z]; omega))).elim
        · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hrho_if : (if 1 < m then awRho q tj₁ tj₂ tj₃ tk lo else 0) =
        awRho q tj₁ tj₂ tj₃ tk lo := by
      split_ifs with hm1
      · rfl
      · have hle := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
        have hev := highA_sub_lowA_even hk
        have htop : lo = highA tj₁ tj₂ tj₃ tk := by simp only [m, lo, blockDim] at hm1 ⊢; omega
        rw [htop, awRho_zero_of_highA]
    have hrho_if' : (if 1 < m then -((q : K) ^ ((lo : ℤ) + 2)) * awRho q tj₁ tj₂ tj₃ tk lo else 0) =
        -((q : K) ^ ((lo : ℤ) + 2)) * awRho q tj₁ tj₂ tj₃ tk lo := by
      split_ifs with hm1
      · rfl
      · have hle := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
        have hev := highA_sub_lowA_even hk
        have htop : lo = highA tj₁ tj₂ tj₃ tk := by simp only [m, lo, blockDim] at hm1 ⊢; omega
        rw [htop, awRho_zero_of_highA, mul_zero]
    rw [hrho_if] at hBB0 hDD0
    rw [hrho_if'] at hABD0
    have hM_expand : M z z =
        (q : K) * awA0 q tj₁ tj₂ tj₃ tk * A z z +
          (q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk * B z z +
          (q : K) * awC0 q tj₁ tj₂ tj₃ tk * D z z -
          (q : K) ^ 2 * (A * A) z z -
          ((q : K) ^ 2)⁻¹ * (B * B) z z -
          (q : K) ^ 2 * (D * D) z z -
          (q : K) * (A * B * D) z z := by
      simp only [M, awOmega, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hA00 : A z z = chi q lo := by simp [A, awAmat, z, lo]
    change M z z = awOmegaVal q tj₁ tj₂ tj₃ tk
    rw [hM_expand, hA00, hAA0, hBB0, hDD0, hABD0]
    let u : K := (q : K) ^ ((lo : ℤ) + 1)
    have hu : u ≠ 0 := zpow_ne_zero _ hq0
    have hqu : (q : K) ^ ((lo : ℤ) + 2) = (q : K) * u := by
      simp only [u]; rw [show ((lo : ℤ) + 2) = ((lo : ℤ) + 1) + 1 by omega]; exact zpow_step1 q _
    have hWp_comb : -(((q : K) ^ 2)⁻¹ * awRho q tj₁ tj₂ tj₃ tk lo) -
        (q : K) ^ 2 * awRho q tj₁ tj₂ tj₃ tk lo -
        (q : K) * (chi q lo * (-((q : K) ^ ((lo : ℤ) + 2)) * awRho q tj₁ tj₂ tj₃ tk lo)) =
        ((q : K) ^ 2 * u ^ 2 - ((q : K) ^ 2)⁻¹) * awRho q tj₁ tj₂ tj₃ tk lo := by
      rw [hqu]
      have hchi : chi q lo = u + u⁻¹ := by
        simp only [chi, mu, u, zpow_neg]
      rw [hchi]; field_simp [hq0, hu]; ring
    have hrew_M :
        (q : K) * awA0 q tj₁ tj₂ tj₃ tk * chi q lo +
          (q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk * B z z +
          (q : K) * awC0 q tj₁ tj₂ tj₃ tk * D z z -
          (q : K) ^ 2 * chi q lo ^ 2 -
          ((q : K) ^ 2)⁻¹ * (B z z ^ 2 + awRho q tj₁ tj₂ tj₃ tk lo) -
          (q : K) ^ 2 * (D z z ^ 2 + awRho q tj₁ tj₂ tj₃ tk lo) -
          (q : K) * (chi q lo * (B z z * D z z +
            -((q : K) ^ ((lo : ℤ) + 2)) * awRho q tj₁ tj₂ tj₃ tk lo)) =
        (q : K) * awA0 q tj₁ tj₂ tj₃ tk * chi q lo +
          (q : K)⁻¹ * awB0 q tj₁ tj₂ tj₃ tk * B z z +
          (q : K) * awC0 q tj₁ tj₂ tj₃ tk * D z z -
          (q : K) ^ 2 * chi q lo ^ 2 -
          ((q : K) ^ 2)⁻¹ * B z z ^ 2 -
          (q : K) ^ 2 * D z z ^ 2 -
          (q : K) * chi q lo * B z z * D z z +
          ((q : K) ^ 2 * u ^ 2 - ((q : K) ^ 2)⁻¹) * awRho q tj₁ tj₂ tj₃ tk lo := by
      linear_combination hWp_comb
    rw [hrew_M, hD00, hB00]
    by_cases hlo0 : lo = 0
    · have h12 : tj₁ = tj₂ := by
        have := le_max_left (absDiff tj₁ tj₂) (absDiff tj₃ tk)
        change absDiff tj₁ tj₂ ≤ lo at this; simp only [absDiff] at this; omega
      have h3k : tj₃ = tk := by
        have := le_max_right (absDiff tj₁ tj₂) (absDiff tj₃ tk)
        change absDiff tj₃ tk ≤ lo at this; simp only [absDiff] at this; omega
      subst h12; subst h3k
      have hu_q : u = (q : K) := by simp [u, hlo0]
      rw [hlo0, hu_q]
      have hcore := aw_om_diag_zero_core (q := (q : K))
        (z₁ := (q : K) ^ ((tj₁ : ℤ) + 1)) (z₃ := (q : K) ^ ((tj₃ : ℤ) + 1))
        hq0 (zpow_ne_zero _ hq0) (zpow_ne_zero _ hq0)
        (by simpa [T, chi, mu_eq_sMu] using T_ne_zero hq)
        (by simpa [tq, qBr_eq_sBr] using tq_ne_zero hq)
        (by simpa [Delta, qBr_eq_sBr] using Delta_ne_zero hq)
        (by simpa [qBr_eq_sBr] using qBr_ne_zero hq (show 0 < 3 by omega))
      dsimp only at hcore
      have h1 : chi q tj₁ = sMu ((q : K) ^ ((tj₁ : ℤ) + 1)) := mu_eq_sMu q _
      have h3 : chi q tj₃ = sMu ((q : K) ^ ((tj₃ : ℤ) + 1)) := mu_eq_sMu q _
      have hT_eq : T q = sMu (q : K) := by simp [T, chi, mu_eq_sMu]
      have hchi0 : chi q 0 = sMu (q : K) := by simp [chi, mu_eq_sMu]
      have hb1_eq : qBr q 1 = sBr (q : K) := by simp [qBr_eq_sBr]
      have hb2_eq : qBr q 2 = sBr ((q : K) ^ 2) := by simp [qBr_eq_sBr]
      have hb3_eq : qBr q 3 = sBr ((q : K) ^ 3) := by simp [qBr_eq_sBr]
      have hD_eq : (awC0 q tj₁ tj₁ tj₃ tj₃ - chi q 0 * awDiagB q tj₁ tj₁ tj₃ tj₃ 0) / T q =
          chi q tj₁ * chi q tj₃ / T q := by
        have hT0 : chi q 0 ≠ 0 := T_ne_zero hq
        simp only [awC0, awDiagB, ↓reduceIte, T]
        field_simp [hT0]; ring
      rw [hD_eq]
      have hp4_1 : awP4 q tj₁ tj₁ 2 =
          (sMu ((q : K) ^ ((tj₁ : ℤ) + 1) * (q : K) ^ ((tj₁ : ℤ) + 1)) - sMu ((q : K) ^ 2)) *
          (sMu ((q : K) ^ 2) - sMu ((q : K) ^ ((tj₁ : ℤ) + 1) * ((q : K) ^ ((tj₁ : ℤ) + 1))⁻¹)) := by
        simp only [awP4, mu_eq_sMu]
        have e1 : (q : K) ^ ((tj₁ : ℤ) + tj₁ + 2) =
            (q : K) ^ ((tj₁ : ℤ) + 1) * (q : K) ^ ((tj₁ : ℤ) + 1) := by
          rw [← zpow_add₀ hq0]; congr 1; omega
        have e2 : (q : K) ^ ((tj₁ : ℤ) - tj₁) =
            (q : K) ^ ((tj₁ : ℤ) + 1) * ((q : K) ^ ((tj₁ : ℤ) + 1))⁻¹ := by
          rw [sub_self, zpow_zero, mul_inv_cancel₀ (zpow_ne_zero _ hq0)]
        rw [e1, e2, zpow_ofNat]
      have hp4_3 : awP4 q tj₃ tj₃ 2 =
          (sMu ((q : K) ^ ((tj₃ : ℤ) + 1) * (q : K) ^ ((tj₃ : ℤ) + 1)) - sMu ((q : K) ^ 2)) *
          (sMu ((q : K) ^ 2) - sMu ((q : K) ^ ((tj₃ : ℤ) + 1) * ((q : K) ^ ((tj₃ : ℤ) + 1))⁻¹)) := by
        simp only [awP4, mu_eq_sMu]
        have e1 : (q : K) ^ ((tj₃ : ℤ) + tj₃ + 2) =
            (q : K) ^ ((tj₃ : ℤ) + 1) * (q : K) ^ ((tj₃ : ℤ) + 1) := by
          rw [← zpow_add₀ hq0]; congr 1; omega
        have e2 : (q : K) ^ ((tj₃ : ℤ) - tj₃) =
            (q : K) ^ ((tj₃ : ℤ) + 1) * ((q : K) ^ ((tj₃ : ℤ) + 1))⁻¹ := by
          rw [sub_self, zpow_zero, mul_inv_cancel₀ (zpow_ne_zero _ hq0)]
        rw [e1, e2, zpow_ofNat]
      simp only [awOmegaVal, awRho, awRhoNum, awDiagB, ↓reduceIte, awA0, awB0, awC0,
        Nat.cast_zero, zero_add, hp4_1, hp4_3, hb1_eq, hb2_eq, hb3_eq, hT_eq, hchi0, h1, h3]
      convert hcore using 2 <;> ring
    · have hlopos : 0 < lo := by omega
      have hcore := aw_om_diag_core (q := (q : K))
        (z₁ := (q : K) ^ ((tj₁ : ℤ) + 1)) (z₂ := (q : K) ^ ((tj₂ : ℤ) + 1))
        (z₃ := (q : K) ^ ((tj₃ : ℤ) + 1)) (zₖ := (q : K) ^ ((tk : ℤ) + 1)) (u := u)
        hq0 (zpow_ne_zero _ hq0) (zpow_ne_zero _ hq0) (zpow_ne_zero _ hq0) (zpow_ne_zero _ hq0) hu
        (by simpa [T, chi, mu_eq_sMu] using T_ne_zero hq)
        (by
          have : (q : K)⁻¹ * u = (q : K) ^ (lo : ℤ) := by
            simp only [u]; rw [← zpow_neg_one, ← zpow_add₀ hq0]; congr 1; omega
          rw [this, ← qBr_eq_sBr]; exact qBr_ne_zero hq hlopos)
        (by
          have h := qBr_ne_zero hq (show 0 < lo + 1 by omega)
          rwa [qBr_eq_sBr, Nat.cast_add, Nat.cast_one] at h)
        (by
          have : (q : K) * u = (q : K) ^ ((lo + 2 : ℕ) : ℤ) := by
            simp only [u]; rw [show ((lo + 2 : ℕ) : ℤ) = ((lo : ℤ) + 1) + 1 by omega]
            exact (zpow_step1 q _).symm
          rw [this, ← qBr_eq_sBr]; exact qBr_ne_zero hq (by omega))
        (by
          have : (q : K) ^ 2 * u = (q : K) ^ ((lo + 3 : ℕ) : ℤ) := (zpow_step3_nat q lo).symm
          rw [this, ← qBr_eq_sBr]; exact qBr_ne_zero hq (by omega))
      dsimp only at hcore
      have hqmu : (q : K)⁻¹ * u = (q : K) ^ (lo : ℤ) := by
        simp only [u]; rw [← zpow_neg_one, ← zpow_add₀ hq0]; congr 1; omega
      have hq2u : (q : K) ^ 2 * u = (q : K) ^ ((lo : ℤ) + 3) := by
        simp only [u]; rw [show ((lo : ℤ) + 3) = ((lo : ℤ) + 1) + 2 by omega, zpow_step2]
      have hP4_conv : ∀ (a b : ℕ) (M : ℤ),
          awP4 q a b M = (sMu ((q : K) ^ ((a : ℤ) + 1) * (q : K) ^ ((b : ℤ) + 1)) -
            sMu ((q : K) ^ M)) *
            (sMu ((q : K) ^ M) -
              sMu ((q : K) ^ ((a : ℤ) + 1) * ((q : K) ^ ((b : ℤ) + 1))⁻¹)) := by
        intro a b M
        simp only [awP4, mu_eq_sMu]
        have e1 : (q : K) ^ ((a : ℤ) + b + 2) =
            (q : K) ^ ((a : ℤ) + 1) * (q : K) ^ ((b : ℤ) + 1) := by
          rw [← zpow_add₀ hq0]; congr 1; omega
        have e2 : (q : K) ^ ((a : ℤ) - b) =
            (q : K) ^ ((a : ℤ) + 1) * ((q : K) ^ ((b : ℤ) + 1))⁻¹ := by
          rw [← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
        rw [e1, e2]
      -- The `termPrev` in `hcore` is `0` because `awRhoNum ... lo = 0`!
      have hprev0 :
          (sMu ((q : K) ^ ((tj₁ : ℤ) + 1) * (q : K) ^ ((tj₂ : ℤ) + 1)) - sMu ((q : K)⁻¹ * u)) *
          (sMu ((q : K)⁻¹ * u) - sMu ((q : K) ^ ((tj₁ : ℤ) + 1) * ((q : K) ^ ((tj₂ : ℤ) + 1))⁻¹)) *
          ((sMu ((q : K) ^ ((tj₃ : ℤ) + 1) * (q : K) ^ ((tk : ℤ) + 1)) - sMu ((q : K)⁻¹ * u)) *
          (sMu ((q : K)⁻¹ * u) - sMu ((q : K) ^ ((tj₃ : ℤ) + 1) * ((q : K) ^ ((tk : ℤ) + 1))⁻¹))) = 0 := by
        rw [hqmu, ← hP4_conv tj₁ tj₂ (lo : ℤ), ← hP4_conv tj₃ tk (lo : ℤ)]
        exact awRhoNum_zero_of_lowA q tj₁ tj₂ tj₃ tk
      have hprev0' :
          -(u⁻¹) *
            ((sMu ((q : K) ^ ((tj₁ : ℤ) + 1) * (q : K) ^ ((tj₂ : ℤ) + 1)) - sMu ((q : K)⁻¹ * u)) *
            (sMu ((q : K)⁻¹ * u) - sMu ((q : K) ^ ((tj₁ : ℤ) + 1) * ((q : K) ^ ((tj₂ : ℤ) + 1))⁻¹))) *
            ((sMu ((q : K) ^ ((tj₃ : ℤ) + 1) * (q : K) ^ ((tk : ℤ) + 1)) - sMu ((q : K)⁻¹ * u)) *
            (sMu ((q : K)⁻¹ * u) - sMu ((q : K) ^ ((tj₃ : ℤ) + 1) * ((q : K) ^ ((tk : ℤ) + 1))⁻¹))) /
            (sBr ((q : K)⁻¹ * u) ^ 2 * sBr u) = 0 := by
        rw [mul_assoc (-(u⁻¹)), hprev0, mul_zero, zero_div]
      rw [hprev0', add_zero] at hcore
      have hT_eq : T q = sMu (q : K) := by simp [T, chi, mu_eq_sMu]
      have hchilo : chi q lo = sMu u := mu_eq_sMu q _
      have hb1 : qBr q (lo + 1) = sBr u := by simp [qBr_eq_sBr, u]
      have hb2 : qBr q (lo + 2) = sBr ((q : K) * u) := by
        rw [← hqu, qBr_eq_sBr]; congr 2
      have hb3 : qBr q (lo + 3) = sBr ((q : K) ^ 2 * u) := by
        rw [hq2u, qBr_eq_sBr]; congr 2
      simp only [awOmegaVal, awDiagB, hlo0, ↓reduceIte, awRho, awRhoNum, hP4_conv, hqu,
        awA0, awB0, awC0, hT_eq, hb1, hb2, hb3]
      rw [hchilo]
      simp only [chi, mu_eq_sMu]
      exact hcore
  -- Assemble `M = awOmegaVal • 1`.
  change M = awOmegaVal q tj₁ tj₂ tj₃ tk • 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, mul_one, hM_diag i, hM00]
  · rw [ite_eq_right hij, mul_zero, hM_off i j hij]

/-! ### Exact Characteristic Polynomials via 1-Step Quantum Darboux Factorization -/

/-- Case 1 quantum Darboux factors (`H_B = tj₂ + tj₃`). -/
def awDarbouxA1 (q : Kˣ) (tj₁ tj₂ tj₃ tk j : ℕ) : K :=
  -((chi q tj₁ - mu q ((tj₂ : ℤ) - j - 1)) * (chi q tk - mu q ((tj₃ : ℤ) - j - 1))) /
    (qBr q (j + 1) * qBr q (j + 2))

def awDarbouxB1 (q : Kˣ) (tj₁ tj₂ tj₃ tk j : ℕ) : K :=
  if j = 0 then 0
  else -((mu q ((tj₂ : ℤ) + j + 1) - chi q tj₁) * (mu q ((tj₃ : ℤ) + j + 1) - chi q tk)) /
    (qBr q j * qBr q (j + 1))

/-- Case 2 quantum Darboux factors (`H_B = tj₁ + tk`): swap `(tj₁, tj₂)` and `(tj₃, tk)`. -/
def awDarbouxA2 (q : Kˣ) (tj₁ tj₂ tj₃ tk j : ℕ) : K :=
  awDarbouxA1 q tj₂ tj₁ tk tj₃ j

def awDarbouxB2 (q : Kˣ) (tj₁ tj₂ tj₃ tk j : ℕ) : K :=
  awDarbouxB1 q tj₂ tj₁ tk tj₃ j

private theorem awDarbouxA1_ne_zero {q : Kˣ} (hq : NotRootOfUnity q) {tj₁ tj₂ tj₃ tk j : ℕ}
    (hlo : lowA tj₁ tj₂ tj₃ tk ≤ j) (hhi : j + 2 ≤ highA tj₁ tj₂ tj₃ tk) :
    awDarbouxA1 q tj₁ tj₂ tj₃ tk j ≠ 0 := by
  have h1 : absDiff tj₁ tj₂ ≤ j := le_trans (le_max_left _ _) hlo
  have h2 : absDiff tj₃ tk ≤ j := le_trans (le_max_right _ _) hlo
  have h3 : j + 2 ≤ tj₁ + tj₂ := le_trans hhi (min_le_left _ _)
  have h4 : j + 2 ≤ tj₃ + tk := le_trans hhi (min_le_right _ _)
  simp only [absDiff] at h1 h2
  simp only [awDarbouxA1, chi]
  refine div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ?_ ?_))
    (mul_ne_zero (qBr_ne_zero hq (by omega)) (qBr_ne_zero hq (by omega)))
  · exact mu_sub_mu_ne_zero hq (by omega) (by omega)
  · exact mu_sub_mu_ne_zero hq (by omega) (by omega)

private theorem awDarbouxA2_ne_zero {q : Kˣ} (hq : NotRootOfUnity q) {tj₁ tj₂ tj₃ tk j : ℕ}
    (hlo : lowA tj₁ tj₂ tj₃ tk ≤ j) (hhi : j + 2 ≤ highA tj₁ tj₂ tj₃ tk) :
    awDarbouxA2 q tj₁ tj₂ tj₃ tk j ≠ 0 := by
  have hlo' : lowA tj₂ tj₁ tk tj₃ ≤ j := by
    have : lowA tj₂ tj₁ tk tj₃ = lowA tj₁ tj₂ tj₃ tk := by
      simp only [lowA, absDiff, max_comm, min_comm]
    omega
  have hhi' : j + 2 ≤ highA tj₂ tj₁ tk tj₃ := by
    have : highA tj₂ tj₁ tk tj₃ = highA tj₁ tj₂ tj₃ tk := by
      simp only [highA, add_comm]
    omega
  exact awDarbouxA1_ne_zero hq hlo' hhi'

private theorem awDarboux_c1_id1_core {q z₁ z₂ z₃ zₖ u : K}
    (hq : q ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) (hzₖ : zₖ ≠ 0) (hu : u ≠ 0)
    (hbm : sBr (q⁻¹ * u) ≠ 0) (hb0 : sBr u ≠ 0) (hbp : sBr (q * u) ≠ 0) :
    let dA := -((sMu z₁ - sMu (z₂ * (q * u)⁻¹)) * (sMu zₖ - sMu (z₃ * (q * u)⁻¹))) /
      (sBr u * sBr (q * u))
    let dB := -((sMu (z₂ * u * q⁻¹) - sMu z₁) * (sMu (z₃ * u * q⁻¹) - sMu zₖ)) /
      (sBr (q⁻¹ * u) * sBr u)
    let b₀ := sMu z₂ * sMu z₃ + sMu z₁ * sMu zₖ
    let c₀ := sMu z₁ * sMu z₃ + sMu z₂ * sMu zₖ
    dA + dB = (c₀ * sMu u - sMu q * b₀) / (sMu u ^ 2 - sMu q ^ 2) - sMu (z₂ * z₃ * q⁻¹) := by
  dsimp only
  have hd_eq : sMu u ^ 2 - sMu q ^ 2 = sBr (q⁻¹ * u) * sBr (q * u) := by
    simp only [sMu, sBr]; field_simp [hq, hu]; ring
  rw [hd_eq]
  generalize hbm_d : sBr (q⁻¹ * u) = bm at hbm ⊢
  generalize hb0_d : sBr u = b0 at hb0 ⊢
  generalize hbp_d : sBr (q * u) = bp at hbp ⊢
  field_simp [hbm, hb0, hbp]
  rw [← hbm_d, ← hb0_d, ← hbp_d]
  simp only [sMu, sBr]
  field_simp [hq, hz₁, hz₂, hz₃, hzₖ, hu]
  ring

private theorem awDarboux_c1_id1_zero_core {q z₁ z₃ : K}
    (hq : q ≠ 0) (hz₁ : z₁ ≠ 0) (hz₃ : z₃ ≠ 0)
    (hT : sMu q ≠ 0) (hb1 : sBr q ≠ 0) (hb2 : sBr (q ^ 2) ≠ 0) :
    -((sMu z₁ - sMu (z₁ * (q ^ 2)⁻¹)) * (sMu z₃ - sMu (z₃ * (q ^ 2)⁻¹))) /
      (sBr q * sBr (q ^ 2)) =
    sMu z₁ * sMu z₃ / sMu q - sMu (z₁ * z₃ * q⁻¹) := by
  field_simp [hT, hb1, hb2]
  simp only [sMu, sBr]
  field_simp [hq, hz₁, hz₃]
  ring

private theorem awDarboux_c1_id2_core {q z₁ z₂ z₃ zₖ u : K}
    (hq : q ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) (hzₖ : zₖ ≠ 0) (hu : u ≠ 0)
    (hb0 : sBr u ≠ 0) (hbp : sBr (q * u) ≠ 0) (hb2 : sBr (q ^ 2 * u) ≠ 0) :
    let dA := -((sMu z₁ - sMu (z₂ * (q * u)⁻¹)) * (sMu zₖ - sMu (z₃ * (q * u)⁻¹))) /
      (sBr u * sBr (q * u))
    let dB2 := -((sMu (z₂ * q * u) - sMu z₁) * (sMu (z₃ * q * u) - sMu zₖ)) /
      (sBr (q * u) * sBr (q ^ 2 * u))
    let z₂' := z₂ * q⁻¹; let z₃' := z₃ * q⁻¹
    let b₀' := sMu z₂' * sMu z₃' + sMu z₁ * sMu zₖ
    let c₀' := sMu z₁ * sMu z₃' + sMu z₂' * sMu zₖ
    dA + dB2 = (c₀' * sMu (q * u) - sMu q * b₀') / (sMu (q * u) ^ 2 - sMu q ^ 2) -
      sMu (z₂ * z₃ * q⁻¹) := by
  dsimp only
  have hd_eq : sMu (q * u) ^ 2 - sMu q ^ 2 = sBr u * sBr (q ^ 2 * u) := by
    simp only [sMu, sBr]; field_simp [hq, hu]; ring
  rw [hd_eq]
  field_simp [hb0, hbp, hb2]
  simp only [sMu, sBr]
  field_simp [hq, hz₁, hz₂, hz₃, hzₖ, hu]
  ring

private theorem awDarboux_c1_id3_core {z₁ z₂ v : K} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hv : v ≠ 0) :
    (sMu z₁ - sMu (z₂ * v⁻¹)) * (sMu (z₂ * v) - sMu z₁) =
      (sMu (z₁ * z₂) - sMu v) * (sMu v - sMu (z₁ * z₂⁻¹)) := by
  simp only [sMu]; field_simp [hz₁, hz₂, hv]; ring

private theorem awDarboux_c1_id4_core {q z₁ z₂ v : K}
    (hq : q ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hv : v ≠ 0) :
    (sMu (z₁ * z₂) - sMu v) * (sMu v - sMu (z₁ * z₂⁻¹)) *
      (sMu z₁ - sMu (z₂ * (q ^ 2 * v)⁻¹)) =
    (sMu (z₁ * (z₂ * q⁻¹)) - sMu (q * v)) * (sMu (q * v) - sMu (z₁ * (z₂ * q⁻¹)⁻¹)) *
      (sMu z₁ - sMu (z₂ * v⁻¹)) := by
  simp only [sMu]; field_simp [hq, hz₁, hz₂, hv]; ring

private theorem awDarboux_case1_ids {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk j : ℕ) (hb : 1 ≤ tj₂) (hc : 1 ≤ tj₃)
    (hzero : j = 0 → tj₁ = tj₂ ∧ tj₃ = tk) :
    awDarbouxA1 q tj₁ tj₂ tj₃ tk j + awDarbouxB1 q tj₁ tj₂ tj₃ tk j =
      awDiagB q tj₁ tj₂ tj₃ tk j - chi q (tj₂ + tj₃) ∧
    awDarbouxA1 q tj₁ tj₂ tj₃ tk j + awDarbouxB1 q tj₁ tj₂ tj₃ tk (j + 2) =
      awDiagB q tj₁ (tj₂ - 1) (tj₃ - 1) tk (j + 1) - chi q (tj₂ + tj₃) ∧
    awDarbouxA1 q tj₁ tj₂ tj₃ tk j * awDarbouxB1 q tj₁ tj₂ tj₃ tk (j + 2) =
      awRho q tj₁ tj₂ tj₃ tk j ∧
    (j + 2 ≤ highA tj₁ tj₂ tj₃ tk → lowA tj₁ tj₂ tj₃ tk ≤ j →
      awRho q tj₁ tj₂ tj₃ tk j * awDarbouxA1 q tj₁ tj₂ tj₃ tk (j + 2) /
        awDarbouxA1 q tj₁ tj₂ tj₃ tk j =
      awRho q tj₁ (tj₂ - 1) (tj₃ - 1) tk (j + 1)) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  let z₁ : K := (q : K) ^ ((tj₁ : ℤ) + 1)
  let z₂ : K := (q : K) ^ ((tj₂ : ℤ) + 1)
  let z₃ : K := (q : K) ^ ((tj₃ : ℤ) + 1)
  let zₖ : K := (q : K) ^ ((tk : ℤ) + 1)
  let u : K := (q : K) ^ ((j : ℤ) + 1)
  have hz₁ : z₁ ≠ 0 := zpow_ne_zero _ hq0
  have hz₂ : z₂ ≠ 0 := zpow_ne_zero _ hq0
  have hz₃ : z₃ ≠ 0 := zpow_ne_zero _ hq0
  have hzₖ : zₖ ≠ 0 := zpow_ne_zero _ hq0
  have hu : u ≠ 0 := zpow_ne_zero _ hq0
  have hqu : (q : K) * u = (q : K) ^ ((j : ℤ) + 2) := by
    simp only [u]; rw [show ((j : ℤ) + 2) = ((j : ℤ) + 1) + 1 by omega]
    exact (zpow_step1 q _).symm
  have hq2u : (q : K) ^ 2 * u = (q : K) ^ ((j : ℤ) + 3) := by
    simp only [u]; rw [show ((j : ℤ) + 3) = ((j : ℤ) + 1) + 2 by omega, zpow_step2]
  have hq3u : (q : K) ^ 3 * u = (q : K) ^ ((j : ℤ) + 4) := by
    simp only [u]; rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; omega
  have hqmu : (q : K)⁻¹ * u = (q : K) ^ (j : ℤ) := by
    simp only [u]; rw [← zpow_neg_one, ← zpow_add₀ hq0]; congr 1; omega
  have hz₂' : (q : K) ^ (((tj₂ - 1 : ℕ) : ℤ) + 1) = z₂ * (q : K)⁻¹ := by
    simp only [z₂]; rw [← zpow_neg_one, ← zpow_add₀ hq0]; congr 1; omega
  have hz₃' : (q : K) ^ (((tj₃ - 1 : ℕ) : ℤ) + 1) = z₃ * (q : K)⁻¹ := by
    simp only [z₃]; rw [← zpow_neg_one, ← zpow_add₀ hq0]; congr 1; omega
  have hHB : (q : K) ^ (((tj₂ + tj₃ : ℕ) : ℤ) + 1) = z₂ * z₃ * (q : K)⁻¹ := by
    simp only [z₂, z₃]; rw [← zpow_add₀ hq0, ← zpow_neg_one, ← zpow_add₀ hq0]; congr 1; omega
  have he_m2 : (q : K) ^ ((tj₂ : ℤ) - j - 1) = z₂ * ((q : K) * u)⁻¹ := by
    rw [hqu, ← zpow_neg]; simp only [z₂]; rw [← zpow_add₀ hq0]; congr 1; omega
  have he_m3 : (q : K) ^ ((tj₃ : ℤ) - j - 1) = z₃ * ((q : K) * u)⁻¹ := by
    rw [hqu, ← zpow_neg]; simp only [z₃]; rw [← zpow_add₀ hq0]; congr 1; omega
  have he_p2 : (q : K) ^ ((tj₂ : ℤ) + j + 1) = z₂ * u * (q : K)⁻¹ := by
    simp only [z₂, u]; rw [← zpow_add₀ hq0, ← zpow_neg_one, ← zpow_add₀ hq0]; congr 1; omega
  have he_p3 : (q : K) ^ ((tj₃ : ℤ) + j + 1) = z₃ * u * (q : K)⁻¹ := by
    simp only [z₃, u]; rw [← zpow_add₀ hq0, ← zpow_neg_one, ← zpow_add₀ hq0]; congr 1; omega
  have he_p2' : (q : K) ^ ((tj₂ : ℤ) + ((j + 2 : ℕ) : ℤ) + 1) = z₂ * ((q : K) * u) := by
    rw [hqu]; simp only [z₂]; rw [← zpow_add₀ hq0]; congr 1; omega
  have he_p3' : (q : K) ^ ((tj₃ : ℤ) + ((j + 2 : ℕ) : ℤ) + 1) = z₃ * ((q : K) * u) := by
    rw [hqu]; simp only [z₃]; rw [← zpow_add₀ hq0]; congr 1; omega
  have hb0 : qBr q (j + 1) = sBr u := by simp [qBr_eq_sBr, u]
  have hbp : qBr q (j + 2) = sBr ((q : K) * u) := by rw [hqu, qBr_eq_sBr]; congr 2
  have hb2 : qBr q (j + 3) = sBr ((q : K) ^ 2 * u) := by rw [hq2u, qBr_eq_sBr]; congr 2
  have hb3 : qBr q (j + 4) = sBr ((q : K) ^ 3 * u) := by rw [hq3u, qBr_eq_sBr]; congr 2
  have hT_eq : T q = sMu (q : K) := by simp [T, chi, mu_eq_sMu]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Identity 1: `a₁(j) + b₁(j) = β(j) - χ(tj₂ + tj₃)`.
    by_cases hj : j = 0
    · subst hj
      obtain ⟨h12, h3k⟩ := hzero rfl
      subst h12; subst h3k
      have hcore := awDarboux_c1_id1_zero_core (q := (q : K)) (z₁ := z₁) (z₃ := z₃)
        hq0 hz₁ hz₃ (by simpa [hT_eq] using T_ne_zero hq)
        (by simpa [tq, qBr_eq_sBr] using tq_ne_zero hq)
        (by simpa [Delta, qBr_eq_sBr] using Delta_ne_zero hq)
      have hu_q : u = (q : K) := by simp [u]
      simp only [awDarbouxA1, awDarbouxB1, awDiagB, ↓reduceIte, add_zero, chi, mu_eq_sMu,
        he_m2, he_m3, hHB, hT_eq, hb0, hbp, hu_q]
      simpa only [z₁, z₂, z₃, zₖ, sq] using hcore
    · have hjpos : 0 < j := by omega
      have hbm : qBr q j = sBr ((q : K)⁻¹ * u) := by rw [hqmu, qBr_eq_sBr]
      have hcore := awDarboux_c1_id1_core (q := (q : K)) (z₁ := z₁) (z₂ := z₂) (z₃ := z₃)
        (zₖ := zₖ) (u := u) hq0 hz₁ hz₂ hz₃ hzₖ hu
        (by rw [← hbm]; exact qBr_ne_zero hq hjpos)
        (by rw [← hb0]; exact qBr_ne_zero hq (by omega))
        (by rw [← hbp]; exact qBr_ne_zero hq (by omega))
      simp only [awDarbouxA1, awDarbouxB1, awDiagB, hj, ↓reduceIte, awB0, awC0, chi, mu_eq_sMu,
        he_m2, he_m3, he_p2, he_p3, hHB, hT_eq, hbm, hb0, hbp]
      exact hcore
  · -- Identity 2: `a₁(j) + b₁(j + 2) = β'(j + 1) - χ(tj₂ + tj₃)`.
    have hjp1 : j + 1 ≠ 0 := by omega
    have hjp2 : j + 2 ≠ 0 := by omega
    have hcore := awDarboux_c1_id2_core (q := (q : K)) (z₁ := z₁) (z₂ := z₂) (z₃ := z₃)
      (zₖ := zₖ) (u := u) hq0 hz₁ hz₂ hz₃ hzₖ hu
      (by rw [← hb0]; exact qBr_ne_zero hq (by omega))
      (by rw [← hbp]; exact qBr_ne_zero hq (by omega))
      (by rw [← hb2]; exact qBr_ne_zero hq (by omega))
    have hqjp1 : (q : K) ^ (((j + 1 : ℕ) : ℤ) + 1) = (q : K) * u := by rw [hqu]; congr 1
    have hmul2 : z₂ * ((q : K) * u) = z₂ * (q : K) * u := by ring
    have hmul3 : z₃ * ((q : K) * u) = z₃ * (q : K) * u := by ring
    simp only [awDarbouxA1, awDarbouxB1, awDiagB, hjp1, hjp2, ↓reduceIte, awB0, awC0, chi,
      mu_eq_sMu, he_m2, he_m3, he_p2', he_p3', hmul2, hmul3, hHB, hT_eq, hz₂', hz₃', hqjp1,
      hb0, hbp, hb2]
    exact hcore
  · -- Identity 3: `a₁(j) * b₁(j + 2) = ρ(j)`.
    have hjp2 : j + 2 ≠ 0 := by omega
    have h12 := awDarboux_c1_id3_core (z₁ := z₁) (z₂ := z₂) (v := (q : K) * u) hz₁ hz₂
      (mul_ne_zero hq0 hu)
    have h3k := awDarboux_c1_id3_core (z₁ := zₖ) (z₂ := z₃) (v := (q : K) * u) hzₖ hz₃
      (mul_ne_zero hq0 hu)
    have hp4_12 : awP4 q tj₁ tj₂ ((j : ℤ) + 2) =
        (sMu (z₁ * z₂) - sMu ((q : K) * u)) * (sMu ((q : K) * u) - sMu (z₁ * z₂⁻¹)) := by
      simp only [awP4, mu_eq_sMu, hqu]
      have e1 : (q : K) ^ ((tj₁ : ℤ) + tj₂ + 2) = z₁ * z₂ := by
        simp only [z₁, z₂]; rw [← zpow_add₀ hq0]; congr 1; omega
      have e2 : (q : K) ^ ((tj₁ : ℤ) - tj₂) = z₁ * z₂⁻¹ := by
        simp only [z₁, z₂]; rw [← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
      rw [e1, e2]
    have hp4_3k : awP4 q tj₃ tk ((j : ℤ) + 2) =
        (sMu (zₖ * z₃) - sMu ((q : K) * u)) * (sMu ((q : K) * u) - sMu (zₖ * z₃⁻¹)) := by
      rw [awP4_comm]
      simp only [awP4, mu_eq_sMu, hqu]
      have e1 : (q : K) ^ ((tk : ℤ) + tj₃ + 2) = zₖ * z₃ := by
        simp only [zₖ, z₃]; rw [← zpow_add₀ hq0]; congr 1; omega
      have e2 : (q : K) ^ ((tk : ℤ) - tj₃) = zₖ * z₃⁻¹ := by
        simp only [zₖ, z₃]; rw [← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
      rw [e1, e2]
    simp only [awDarbouxA1, awDarbouxB1, awRho, awRhoNum, hjp2, ↓reduceIte, chi, mu_eq_sMu,
      he_m2, he_m3, he_p2', he_p3', hp4_12, hp4_3k, ← h12, ← h3k, hb0, hbp, hb2]
    rw [div_mul_div_comm]
    congr 1 <;> ring
  · -- Identity 4: `ρ(j) * a₁(j + 2) / a₁(j) = ρ'(j + 1)`.
    intro hhi hlo
    have hAne : awDarbouxA1 q tj₁ tj₂ tj₃ tk j ≠ 0 := awDarbouxA1_ne_zero hq hlo hhi
    rw [div_eq_iff hAne]
    let v : K := (q : K) * u
    have hv : v ≠ 0 := mul_ne_zero hq0 hu
    have h12 := awDarboux_c1_id4_core (q := (q : K)) (z₁ := z₁) (z₂ := z₂) (v := v) hq0 hz₁ hz₂ hv
    have h3k := awDarboux_c1_id4_core (q := (q : K)) (z₁ := zₖ) (z₂ := z₃) (v := v) hq0 hzₖ hz₃ hv
    have he_m2' : (q : K) ^ ((tj₂ : ℤ) - ((j + 2 : ℕ) : ℤ) - 1) = z₂ * ((q : K) ^ 2 * v)⁻¹ := by
      simp only [v, u, z₂]
      have hq3 : (q : K) ^ 2 * ((q : K) * (q : K) ^ ((j : ℤ) + 1)) = (q : K) ^ ((j : ℤ) + 4) := by
        rw [← mul_assoc, ← pow_succ, ← zpow_natCast, ← zpow_add₀ hq0]; congr 1; omega
      rw [hq3, ← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
    have he_m3' : (q : K) ^ ((tj₃ : ℤ) - ((j + 2 : ℕ) : ℤ) - 1) = z₃ * ((q : K) ^ 2 * v)⁻¹ := by
      simp only [v, u, z₃]
      have hq3 : (q : K) ^ 2 * ((q : K) * (q : K) ^ ((j : ℤ) + 1)) = (q : K) ^ ((j : ℤ) + 4) := by
        rw [← mul_assoc, ← pow_succ, ← zpow_natCast, ← zpow_add₀ hq0]; congr 1; omega
      rw [hq3, ← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
    have hp4_12 : awP4 q tj₁ tj₂ ((j : ℤ) + 2) =
        (sMu (z₁ * z₂) - sMu v) * (sMu v - sMu (z₁ * z₂⁻¹)) := by
      simp only [awP4, mu_eq_sMu, v, hqu]
      have e1 : (q : K) ^ ((tj₁ : ℤ) + tj₂ + 2) = z₁ * z₂ := by
        simp only [z₁, z₂]; rw [← zpow_add₀ hq0]; congr 1; omega
      have e2 : (q : K) ^ ((tj₁ : ℤ) - tj₂) = z₁ * z₂⁻¹ := by
        simp only [z₁, z₂]; rw [← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
      rw [e1, e2]
    have hp4_3k : awP4 q tj₃ tk ((j : ℤ) + 2) =
        (sMu (zₖ * z₃) - sMu v) * (sMu v - sMu (zₖ * z₃⁻¹)) := by
      rw [awP4_comm]
      simp only [awP4, mu_eq_sMu, v, hqu]
      have e1 : (q : K) ^ ((tk : ℤ) + tj₃ + 2) = zₖ * z₃ := by
        simp only [zₖ, z₃]; rw [← zpow_add₀ hq0]; congr 1; omega
      have e2 : (q : K) ^ ((tk : ℤ) - tj₃) = zₖ * z₃⁻¹ := by
        simp only [zₖ, z₃]; rw [← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
      rw [e1, e2]
    have hp4_12' : awP4 q tj₁ (tj₂ - 1) (((j + 1 : ℕ) : ℤ) + 2) =
        (sMu (z₁ * (z₂ * (q : K)⁻¹)) - sMu ((q : K) * v)) *
          (sMu ((q : K) * v) - sMu (z₁ * (z₂ * (q : K)⁻¹)⁻¹)) := by
      have hqv : (q : K) * v = (q : K) ^ (((j + 1 : ℕ) : ℤ) + 2) := by
        simp only [v]; rw [← mul_assoc, ← sq, hq2u]; congr 1
      simp only [awP4, mu_eq_sMu, hqv]
      have e1 : (q : K) ^ ((tj₁ : ℤ) + (tj₂ - 1 : ℕ) + 2) = z₁ * (z₂ * (q : K)⁻¹) := by
        rw [← hz₂']; simp only [z₁]; rw [← zpow_add₀ hq0]; congr 1; omega
      have e2 : (q : K) ^ ((tj₁ : ℤ) - (tj₂ - 1 : ℕ)) = z₁ * (z₂ * (q : K)⁻¹)⁻¹ := by
        rw [← hz₂']; simp only [z₁]; rw [← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
      rw [e1, e2]
    have hp4_3k' : awP4 q (tj₃ - 1) tk (((j + 1 : ℕ) : ℤ) + 2) =
        (sMu (zₖ * (z₃ * (q : K)⁻¹)) - sMu ((q : K) * v)) *
          (sMu ((q : K) * v) - sMu (zₖ * (z₃ * (q : K)⁻¹)⁻¹)) := by
      rw [awP4_comm]
      have hqv : (q : K) * v = (q : K) ^ (((j + 1 : ℕ) : ℤ) + 2) := by
        simp only [v]; rw [← mul_assoc, ← sq, hq2u]; congr 1
      simp only [awP4, mu_eq_sMu, hqv]
      have e1 : (q : K) ^ ((tk : ℤ) + (tj₃ - 1 : ℕ) + 2) = zₖ * (z₃ * (q : K)⁻¹) := by
        rw [← hz₃']; simp only [zₖ]; rw [← zpow_add₀ hq0]; congr 1; omega
      have e2 : (q : K) ^ ((tk : ℤ) - (tj₃ - 1 : ℕ)) = zₖ * (z₃ * (q : K)⁻¹)⁻¹ := by
        rw [← hz₃']; simp only [zₖ]; rw [← zpow_neg, ← zpow_add₀ hq0]; congr 1; omega
      rw [e1, e2]
    have hnum_eq :
        ((sMu (z₁ * z₂) - sMu v) * (sMu v - sMu (z₁ * z₂⁻¹)) *
          ((sMu (zₖ * z₃) - sMu v) * (sMu v - sMu (zₖ * z₃⁻¹)))) *
        -((sMu z₁ - sMu (z₂ * ((q : K) ^ 2 * v)⁻¹)) *
          (sMu zₖ - sMu (z₃ * ((q : K) ^ 2 * v)⁻¹))) =
        ((sMu (z₁ * (z₂ * (q : K)⁻¹)) - sMu ((q : K) * v)) *
          (sMu ((q : K) * v) - sMu (z₁ * (z₂ * (q : K)⁻¹)⁻¹)) *
          ((sMu (zₖ * (z₃ * (q : K)⁻¹)) - sMu ((q : K) * v)) *
          (sMu ((q : K) * v) - sMu (zₖ * (z₃ * (q : K)⁻¹)⁻¹)))) *
        -((sMu z₁ - sMu (z₂ * v⁻¹)) * (sMu zₖ - sMu (z₃ * v⁻¹))) := by
      have hprod := congrArg₂ (· * ·) h12 h3k
      linear_combination -hprod
    simp only [awDarbouxA1, awRho, awRhoNum, chi, mu_eq_sMu, hp4_12, hp4_3k, hp4_12', hp4_3k',
      he_m2, he_m3, he_m2', he_m3', show j + 2 + 1 = j + 3 by omega,
      show j + 2 + 2 = j + 4 by omega, show j + 1 + 1 = j + 2 by omega, hb0, hbp, hb2, hb3]
    rw [div_mul_div_comm, div_mul_div_comm]
    congr 1
    ring

private theorem awDarboux_case2_ids {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk j : ℕ) (ha : 1 ≤ tj₁) (hk1 : 1 ≤ tk)
    (hzero : j = 0 → tj₁ = tj₂ ∧ tj₃ = tk) :
    awDarbouxA2 q tj₁ tj₂ tj₃ tk j + awDarbouxB2 q tj₁ tj₂ tj₃ tk j =
      awDiagB q tj₁ tj₂ tj₃ tk j - chi q (tj₁ + tk) ∧
    awDarbouxA2 q tj₁ tj₂ tj₃ tk j + awDarbouxB2 q tj₁ tj₂ tj₃ tk (j + 2) =
      awDiagB q (tj₁ - 1) tj₂ tj₃ (tk - 1) (j + 1) - chi q (tj₁ + tk) ∧
    awDarbouxA2 q tj₁ tj₂ tj₃ tk j * awDarbouxB2 q tj₁ tj₂ tj₃ tk (j + 2) =
      awRho q tj₁ tj₂ tj₃ tk j ∧
    (j + 2 ≤ highA tj₁ tj₂ tj₃ tk → lowA tj₁ tj₂ tj₃ tk ≤ j →
      awRho q tj₁ tj₂ tj₃ tk j * awDarbouxA2 q tj₁ tj₂ tj₃ tk (j + 2) /
        awDarbouxA2 q tj₁ tj₂ tj₃ tk j =
      awRho q (tj₁ - 1) tj₂ tj₃ (tk - 1) (j + 1)) := by
  have h1 := awDarboux_case1_ids hq tj₂ tj₁ tk tj₃ j ha hk1
    (fun h => let ⟨h12, h3k⟩ := hzero h; ⟨h12.symm, h3k.symm⟩)
  have hdiag_sym : ∀ a b c d r, r ≠ 0 → awDiagB q b a d c r = awDiagB q a b c d r := by
    intro a b c d r hr
    simp only [awDiagB, hr, ↓reduceIte, awB0, awC0]; ring
  have hrho_sym : ∀ a b c d r, awRho q b a d c r = awRho q a b c d r := by
    intro a b c d r
    simp only [awRho, awRhoNum, awP4_comm q b a, awP4_comm q d c]
  have hlow_sym : lowA tj₂ tj₁ tk tj₃ = lowA tj₁ tj₂ tj₃ tk := by
    simp only [lowA, absDiff, max_comm, min_comm]
  have hhigh_sym : highA tj₂ tj₁ tk tj₃ = highA tj₁ tj₂ tj₃ tk := by
    simp only [highA, add_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := h1.1
    by_cases hj : j = 0
    · subst hj; obtain ⟨h12, h3k⟩ := hzero rfl; subst h12; subst h3k; exact h
    · rw [hdiag_sym tj₁ tj₂ tj₃ tk j hj] at h; exact h
  · have h := h1.2.1
    have hdiag' : awDiagB q tj₂ (tj₁ - 1) (tk - 1) tj₃ (j + 1) =
        awDiagB q (tj₁ - 1) tj₂ tj₃ (tk - 1) (j + 1) := by
      simp only [awDiagB, Nat.succ_ne_zero, ↓reduceIte, awB0, awC0]; ring
    rw [hdiag'] at h; exact h
  · have h := h1.2.2.1
    rw [hrho_sym tj₁ tj₂ tj₃ tk j] at h; exact h
  · intro hhi hlo
    have h := h1.2.2.2 (by omega) (by omega)
    rw [hrho_sym tj₁ tj₂ tj₃ tk j, hrho_sym (tj₁ - 1) tj₂ tj₃ (tk - 1) (j + 1)] at h
    exact h

private theorem awDarbouxA_highA_zero (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :
    awDarbouxA1 q tj₁ tj₂ tj₃ tk (highA tj₁ tj₂ tj₃ tk) = 0 ∧
    awDarbouxA2 q tj₁ tj₂ tj₃ tk (highA tj₁ tj₂ tj₃ tk) = 0 := by
  have h1 : ∀ a b c d, awDarbouxA1 q a b c d (highA a b c d) = 0 := by
    intro a b c d
    simp only [awDarbouxA1, chi]
    rcases min_choice (a + b) (c + d) with heq | heq
    · change highA a b c d = a + b at heq
      rw [heq]
      have hmu : mu q ((b : ℤ) - ((a + b : ℕ) : ℤ) - 1) = mu q ((a : ℤ) + 1) := by
        rw [← mu_neg]; congr 1; omega
      rw [hmu, sub_self, zero_mul, neg_zero, zero_div]
    · change highA a b c d = c + d at heq
      rw [heq]
      have hmu : mu q ((c : ℤ) - ((c + d : ℕ) : ℤ) - 1) = mu q ((d : ℤ) + 1) := by
        rw [← mu_neg]; congr 1; omega
      rw [hmu, sub_self, mul_zero, neg_zero, zero_div]
  refine ⟨h1 tj₁ tj₂ tj₃ tk, ?_⟩
  have hsym : highA tj₂ tj₁ tk tj₃ = highA tj₁ tj₂ tj₃ tk := by simp only [highA, add_comm]
  rw [← hsym]
  exact h1 tj₂ tj₁ tk tj₃

private theorem awDarbouxB1_lowA_zero (q : Kˣ) {tj₁ tj₂ tj₃ tk : ℕ} (hle : tj₂ + tj₃ ≤ tj₁ + tk) :
    awDarbouxB1 q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk) = 0 := by
  by_cases h0 : lowA tj₁ tj₂ tj₃ tk = 0
  · simp [awDarbouxB1, h0]
  · simp only [awDarbouxB1, h0, ↓reduceIte, chi]
    rcases max_choice (absDiff tj₁ tj₂) (absDiff tj₃ tk) with heq | heq
    · change lowA tj₁ tj₂ tj₃ tk = absDiff tj₁ tj₂ at heq
      by_cases h12 : tj₂ ≤ tj₁
      · have heq' : lowA tj₁ tj₂ tj₃ tk = tj₁ - tj₂ := by
          rw [heq]; simp only [absDiff]; omega
        rw [heq']
        have hmu : mu q ((tj₂ : ℤ) + ((tj₁ - tj₂ : ℕ) : ℤ) + 1) = mu q ((tj₁ : ℤ) + 1) := by
          congr 1; omega
        rw [hmu, sub_self, zero_mul, neg_zero, zero_div]
      · -- `tj₁ < tj₂` and `absDiff tj₃ tk ≤ tj₂ - tj₁` with `tj₂ + tj₃ ≤ tj₁ + tk` forces `tk - tj₃ = tj₂ - tj₁`!
        have h3k_le : absDiff tj₃ tk ≤ tj₂ - tj₁ := by
          have := le_max_right (absDiff tj₁ tj₂) (absDiff tj₃ tk)
          change absDiff tj₃ tk ≤ lowA tj₁ tj₂ tj₃ tk at this
          rw [heq] at this; simp only [absDiff] at this ⊢; omega
        simp only [absDiff] at h3k_le
        have heq' : lowA tj₁ tj₂ tj₃ tk = tk - tj₃ := by
          rw [heq]; simp only [absDiff]; omega
        rw [heq']
        have hmu : mu q ((tj₃ : ℤ) + ((tk - tj₃ : ℕ) : ℤ) + 1) = mu q ((tk : ℤ) + 1) := by
          congr 1; omega
        rw [hmu, sub_self, mul_zero, neg_zero, zero_div]
    · change lowA tj₁ tj₂ tj₃ tk = absDiff tj₃ tk at heq
      by_cases h3k : tj₃ ≤ tk
      · have heq' : lowA tj₁ tj₂ tj₃ tk = tk - tj₃ := by
          rw [heq]; simp only [absDiff]; omega
        rw [heq']
        have hmu : mu q ((tj₃ : ℤ) + ((tk - tj₃ : ℕ) : ℤ) + 1) = mu q ((tk : ℤ) + 1) := by
          congr 1; omega
        rw [hmu, sub_self, mul_zero, neg_zero, zero_div]
      · have h12_le : absDiff tj₁ tj₂ ≤ tj₃ - tk := by
          have := le_max_left (absDiff tj₁ tj₂) (absDiff tj₃ tk)
          change absDiff tj₁ tj₂ ≤ lowA tj₁ tj₂ tj₃ tk at this
          rw [heq] at this; simp only [absDiff] at this ⊢; omega
        simp only [absDiff] at h12_le
        have heq' : lowA tj₁ tj₂ tj₃ tk = tj₁ - tj₂ := by
          rw [heq]; simp only [absDiff]; omega
        rw [heq']
        have hmu : mu q ((tj₂ : ℤ) + ((tj₁ - tj₂ : ℕ) : ℤ) + 1) = mu q ((tj₁ : ℤ) + 1) := by
          congr 1; omega
        rw [hmu, sub_self, zero_mul, neg_zero, zero_div]

private theorem awDarbouxB2_lowA_zero (q : Kˣ) {tj₁ tj₂ tj₃ tk : ℕ} (hlt : tj₁ + tk < tj₂ + tj₃) :
    awDarbouxB2 q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk) = 0 := by
  have hsym : lowA tj₂ tj₁ tk tj₃ = lowA tj₁ tj₂ tj₃ tk := by
    simp only [lowA, absDiff, max_comm, min_comm]
  rw [← hsym]
  exact awDarbouxB1_lowA_zero q (by omega)

/-- Exact characteristic polynomial of `awBmat` for every spin quadruple `(tj₁, tj₂, tj₃, tk)`
and every non-root of unity `q : Kˣ`, proved by induction on `blockDim` via 1-step Darboux
factorization (`AlgebraCore.charpoly_of_darboux_factorization`). -/
theorem awBmat_charpoly {q : Kˣ} (hq : NotRootOfUnity q) :
    ∀ (d tj₁ tj₂ tj₃ tk : ℕ), tk ∈ totalSpins tj₁ tj₂ tj₃ →
      blockDim tj₁ tj₂ tj₃ tk = d →
      (awBmat q tj₁ tj₂ tj₃ tk).charpoly = splitPoly (channelB tj₁ tj₂ tj₃ tk) (chi q) := by
  intro d
  induction d with
  | zero =>
    intro tj₁ tj₂ tj₃ tk _ hdim
    have := blockDim_pos tj₁ tj₂ tj₃ tk
    omega
  | succ k ih =>
    intro tj₁ tj₂ tj₃ tk hk hdim
    cases k with
    | zero =>
      -- `blockDim = 1`: `awBmat` is 1×1 with unique diagonal entry equal to the unique `channelB` eigenvalue!
      have hb_ch := channelB_eq_singleton_of_dim_one hk hdim
      let b := highA tj₂ tj₃ tj₁ tk
      let e1 : Fin (blockDim tj₁ tj₂ tj₃ tk) ≃ Fin 1 := finCongr hdim
      have hre : (awBmat q tj₁ tj₂ tj₃ tk).charpoly =
          ((awBmat q tj₁ tj₂ tj₃ tk).submatrix e1.symm e1.symm).charpoly :=
        (Matrix.charpoly_reindex e1 (awBmat q tj₁ tj₂ tj₃ tk)).symm
      rw [hre, hb_ch, splitPoly, Finset.prod_singleton]
      have hmat1 : (awBmat q tj₁ tj₂ tj₃ tk).submatrix e1.symm e1.symm =
          Matrix.diagonal (fun _ : Fin 1 => awDiagB q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk)) := by
        ext i j
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        subst hi; subst hj
        simp [awBmat, e1, tridiagMatrix_apply_diag]
      rw [hmat1, Matrix.charpoly_diagonal, Fin.prod_univ_one]
      congr 1; congr 1
      have hzero_lo : lowA tj₁ tj₂ tj₃ tk = 0 → tj₁ = tj₂ ∧ tj₃ = tk := fun h0 => by
        have h12 : absDiff tj₁ tj₂ = 0 := by
          have := le_max_left (absDiff tj₁ tj₂) (absDiff tj₃ tk)
          change absDiff tj₁ tj₂ ≤ lowA tj₁ tj₂ tj₃ tk at this; omega
        have h3k : absDiff tj₃ tk = 0 := by
          have := le_max_right (absDiff tj₁ tj₂) (absDiff tj₃ tk)
          change absDiff tj₃ tk ≤ lowA tj₁ tj₂ tj₃ tk at this; omega
        simp only [absDiff] at h12 h3k; omega
      have hhi_eq : highA tj₁ tj₂ tj₃ tk = lowA tj₁ tj₂ tj₃ tk := by
        have := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
        have := highA_sub_lowA_even hk
        simp only [blockDim] at hdim; omega
      change awDiagB q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk) = chi q b
      rcases le_or_gt (tj₂ + tj₃) (tj₁ + tk) with hle | hlt
      · have hb_eq : b = tj₂ + tj₃ := by simp [b, highA, min_eq_left hle]
        rw [hb_eq]
        by_cases hj2 : 1 ≤ tj₂ ∧ 1 ≤ tj₃
        · have hid := (awDarboux_case1_ids hq tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk)
            hj2.1 hj2.2 hzero_lo).1
          rw [← hhi_eq, (awDarbouxA_highA_zero q tj₁ tj₂ tj₃ tk).1, hhi_eq,
            awDarbouxB1_lowA_zero q hle, zero_add] at hid
          exact (sub_eq_zero.mp hid.symm)
        · rcases Nat.eq_zero_or_pos tj₂ with rfl | h2p
          · have hlow_eq : lowA tj₁ 0 tj₃ tk = tj₁ := by
              have := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
              have hle1 : absDiff tj₁ 0 ≤ lowA tj₁ 0 tj₃ tk := le_max_left _ _
              have hle2 : highA tj₁ 0 tj₃ tk ≤ tj₁ + 0 := min_le_left _ _
              simp only [absDiff] at hle1; omega
            rw [hlow_eq]
            by_cases h10 : tj₁ = 0
            · subst h10
              have h3k : tj₃ = tk := (hzero_lo hlow_eq).2
              subst h3k
              simp only [awDiagB, ↓reduceIte, zero_add]
              have hT0 : chi q 0 ≠ 0 := T_ne_zero hq
              simp only [T]; field_simp [hT0]
            · have hd : chi q tj₁ ^ 2 - T q ^ 2 ≠ 0 := chi_sq_sub_T_sq_ne_zero hq (by omega)
              simp only [awDiagB, h10, ↓reduceIte, awB0, awC0, zero_add]
              rw [div_eq_iff hd]
              change (chi q tj₁ * chi q tj₃ + T q * chi q tk) * chi q tj₁ -
                T q * (T q * chi q tj₃ + chi q tj₁ * chi q tk) =
                chi q tj₃ * (chi q tj₁ ^ 2 - T q ^ 2)
              ring
          · have h30 : tj₃ = 0 := by omega
            subst h30
            have hlow_eq : lowA tj₁ tj₂ 0 tk = tk := by
              have := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
              have hle1 : absDiff 0 tk ≤ lowA tj₁ tj₂ 0 tk := le_max_right _ _
              have hle2 : highA tj₁ tj₂ 0 tk ≤ 0 + tk := min_le_right _ _
              simp only [absDiff] at hle1; omega
            rw [hlow_eq]
            by_cases hk0 : tk = 0
            · subst hk0
              have h12 : tj₁ = tj₂ := (hzero_lo hlow_eq).1
              subst h12
              simp only [awDiagB, ↓reduceIte, add_zero]
              have hT0 : chi q 0 ≠ 0 := T_ne_zero hq
              simp only [T]; field_simp [hT0]
            · have hd : chi q tk ^ 2 - T q ^ 2 ≠ 0 := chi_sq_sub_T_sq_ne_zero hq (by omega)
              simp only [awDiagB, hk0, ↓reduceIte, awB0, awC0, add_zero]
              rw [div_eq_iff hd]
              change (chi q tj₁ * T q + chi q tj₂ * chi q tk) * chi q tk -
                T q * (chi q tj₂ * T q + chi q tj₁ * chi q tk) =
                chi q tj₂ * (chi q tk ^ 2 - T q ^ 2)
              ring
      · have hb_eq : b = tj₁ + tk := by simp [b, highA, min_eq_right (le_of_lt hlt)]
        rw [hb_eq]
        by_cases hj1 : 1 ≤ tj₁ ∧ 1 ≤ tk
        · have hid := (awDarboux_case2_ids hq tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk)
            hj1.1 hj1.2 hzero_lo).1
          rw [← hhi_eq, (awDarbouxA_highA_zero q tj₁ tj₂ tj₃ tk).2, hhi_eq,
            awDarbouxB2_lowA_zero q hlt, zero_add] at hid
          exact (sub_eq_zero.mp hid.symm)
        · rcases Nat.eq_zero_or_pos tj₁ with rfl | h1p
          · have hlow_eq : lowA 0 tj₂ tj₃ tk = tj₂ := by
              have := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
              have hle1 : absDiff 0 tj₂ ≤ lowA 0 tj₂ tj₃ tk := le_max_left _ _
              have hle2 : highA 0 tj₂ tj₃ tk ≤ 0 + tj₂ := min_le_left _ _
              simp only [absDiff] at hle1; omega
            rw [hlow_eq]
            by_cases h20 : tj₂ = 0
            · subst h20
              have h3k : tj₃ = tk := (hzero_lo hlow_eq).2
              subst h3k
              simp only [awDiagB, ↓reduceIte, zero_add]
              have hT0 : chi q 0 ≠ 0 := T_ne_zero hq
              simp only [T]; field_simp [hT0]
            · have hd : chi q tj₂ ^ 2 - T q ^ 2 ≠ 0 := chi_sq_sub_T_sq_ne_zero hq (by omega)
              simp only [awDiagB, h20, ↓reduceIte, awB0, awC0, zero_add]
              rw [div_eq_iff hd]
              change (T q * chi q tj₃ + chi q tj₂ * chi q tk) * chi q tj₂ -
                T q * (chi q tj₂ * chi q tj₃ + T q * chi q tk) =
                chi q tk * (chi q tj₂ ^ 2 - T q ^ 2)
              ring
          · have hk0 : tk = 0 := by omega
            subst hk0
            have hlow_eq : lowA tj₁ tj₂ tj₃ 0 = tj₃ := by
              have := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
              have hle1 : absDiff tj₃ 0 ≤ lowA tj₁ tj₂ tj₃ 0 := le_max_right _ _
              have hle2 : highA tj₁ tj₂ tj₃ 0 ≤ tj₃ + 0 := min_le_right _ _
              simp only [absDiff] at hle1; omega
            rw [hlow_eq]
            by_cases h30 : tj₃ = 0
            · subst h30
              have h12 : tj₁ = tj₂ := (hzero_lo hlow_eq).1
              subst h12
              simp only [awDiagB, ↓reduceIte, add_zero]
              have hT0 : chi q 0 ≠ 0 := T_ne_zero hq
              simp only [T]; field_simp [hT0]
            · have hd : chi q tj₃ ^ 2 - T q ^ 2 ≠ 0 := chi_sq_sub_T_sq_ne_zero hq (by omega)
              simp only [awDiagB, h30, ↓reduceIte, awB0, awC0, add_zero]
              rw [div_eq_iff hd]
              change (chi q tj₁ * chi q tj₃ + chi q tj₂ * T q) * chi q tj₃ -
                T q * (chi q tj₂ * chi q tj₃ + chi q tj₁ * T q) =
                chi q tj₁ * (chi q tj₃ ^ 2 - T q ^ 2)
              ring
    | succ k =>
      -- `blockDim = m + 1 ≥ 2`: 1-step Darboux factorization!
      let m := k + 1
      have hdim_ge2 : 2 ≤ blockDim tj₁ tj₂ tj₃ tk := by omega
      have hzero_lo : ∀ j, lowA tj₁ tj₂ tj₃ tk ≤ j → j = 0 → tj₁ = tj₂ ∧ tj₃ = tk := fun j hlj hj0 => by
        have hlo0 : lowA tj₁ tj₂ tj₃ tk = 0 := by omega
        have h12 : absDiff tj₁ tj₂ = 0 := by
          have := le_max_left (absDiff tj₁ tj₂) (absDiff tj₃ tk)
          change absDiff tj₁ tj₂ ≤ lowA tj₁ tj₂ tj₃ tk at this; omega
        have h3k : absDiff tj₃ tk = 0 := by
          have := le_max_right (absDiff tj₁ tj₂) (absDiff tj₃ tk)
          change absDiff tj₃ tk ≤ lowA tj₁ tj₂ tj₃ tk at this; omega
        simp only [absDiff] at h12 h3k; omega
      have hdarboux_step :
          ∀ (tj₁' tj₂' tj₃' tk' top : ℕ) (a_fn b_fn : ℕ → K),
            tk' ∈ totalSpins tj₁' tj₂' tj₃' →
            lowA tj₁' tj₂' tj₃' tk' = lowA tj₁ tj₂ tj₃ tk + 1 →
            blockDim tj₁' tj₂' tj₃' tk' = m →
            channelB tj₁ tj₂ tj₃ tk = insert top (channelB tj₁' tj₂' tj₃' tk') →
            top ∉ channelB tj₁' tj₂' tj₃' tk' →
            (∀ i : Fin m, a_fn (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) ≠ 0) →
            b_fn (lowA tj₁ tj₂ tj₃ tk) = 0 →
            a_fn (lowA tj₁ tj₂ tj₃ tk + 2 * m) = 0 →
            (∀ i : Fin (m + 1), a_fn (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) +
              b_fn (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) =
              awDiagB q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) - chi q top) →
            (∀ i : Fin m, a_fn (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) +
              b_fn (lowA tj₁ tj₂ tj₃ tk + 2 * i.val + 2) =
              awDiagB q tj₁' tj₂' tj₃' tk' (lowA tj₁ tj₂ tj₃ tk + 2 * i.val + 1) - chi q top) →
            (∀ i : Fin m, a_fn (lowA tj₁ tj₂ tj₃ tk + 2 * i.val) *
              b_fn (lowA tj₁ tj₂ tj₃ tk + 2 * i.val + 2) =
              awRho q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i.val)) →
            (∀ i : ℕ, i + 1 < m →
              awRho q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i) *
                a_fn (lowA tj₁ tj₂ tj₃ tk + 2 * i + 2) /
                a_fn (lowA tj₁ tj₂ tj₃ tk + 2 * i) =
              awRho q tj₁' tj₂' tj₃' tk' (lowA tj₁ tj₂ tj₃ tk + 2 * i + 1)) →
            (awBmat q tj₁ tj₂ tj₃ tk).charpoly = splitPoly (channelB tj₁ tj₂ tj₃ tk) (chi q) := by
        intro tj₁' tj₂' tj₃' tk' top a_fn b_fn hk' hlow' hdim' hins hnot ha_ne hb0 ham
          hLU_d hUL_d hprod hrho'
        let lo := lowA tj₁ tj₂ tj₃ tk
        let e1 : Fin (blockDim tj₁ tj₂ tj₃ tk) ≃ Fin (m + 1) := finCongr hdim
        let e2 : Fin (blockDim tj₁' tj₂' tj₃' tk') ≃ Fin m := finCongr hdim'
        let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
          (awBmat q tj₁ tj₂ tj₃ tk).submatrix e1.symm e1.symm
        let M' : Matrix (Fin m) (Fin m) K :=
          tridiagMatrix
            (fun i => awDiagB q tj₁' tj₂' tj₃' tk' (lo + 1 + 2 * i))
            (fun i => a_fn (lo + 2 * (i + 1)) * (a_fn (lo + 2 * i))⁻¹)
            (fun i => awRho q tj₁ tj₂ tj₃ tk (lo + 2 * i))
        let L : Matrix (Fin (m + 1)) (Fin m) K := Matrix.of fun i r =>
          if i.val = r.val then a_fn (lo + 2 * r.val)
          else if i.val = r.val + 1 then awRho q tj₁ tj₂ tj₃ tk (lo + 2 * r.val)
          else 0
        let U : Matrix (Fin m) (Fin (m + 1)) K := Matrix.of fun r j =>
          if r.val = j.val then 1
          else if r.val + 1 = j.val then (a_fn (lo + 2 * r.val))⁻¹
          else 0
        have hLU : M - chi q top • 1 = L * U := by
          ext i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            Matrix.mul_apply, M, Matrix.submatrix_apply, e1, finCongr_symm, finCongr_apply,
            awBmat, L, U, Matrix.of_apply]
          by_cases h0 : i.val = j.val
          · have hij : i = j := Fin.ext h0
            subst hij
            simp only [↓reduceIte, mul_one, tridiagMatrix_apply_diag, Fin.val_cast]
            rw [← hLU_d i]
            have h1 : (∑ r : Fin m, (if i.val = r.val then a_fn (lo + 2 * r.val)
                else if i.val = r.val + 1 then awRho q tj₁ tj₂ tj₃ tk (lo + 2 * r.val) else 0) *
                (if r.val = i.val then (1 : K)
                else if r.val + 1 = i.val then (a_fn (lo + 2 * r.val))⁻¹ else 0)) =
                (if hi : i.val < m then a_fn (lo + 2 * i.val) else 0) +
                (if hi0 : 0 < i.val then
                  awRho q tj₁ tj₂ tj₃ tk (lo + 2 * (i.val - 1)) * (a_fn (lo + 2 * (i.val - 1)))⁻¹
                else 0) := by
              have hdisj : Disjoint (Finset.univ.filter fun r : Fin m => r.val = i.val)
                  (Finset.univ.filter fun r : Fin m => r.val + 1 = i.val) := by
                rw [Finset.disjoint_left]; intro r hr1 hr2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2; omega
              rw [← Finset.sum_subset (Finset.subset_univ _), Finset.sum_union hdisj]
              · congr 1
                · by_cases hi : i.val < m
                  · have hfilt : (Finset.univ.filter fun r : Fin m => r.val = i.val) = {⟨i.val, hi⟩} := by
                      ext r; simp [Fin.ext_iff]
                    rw [hfilt, Finset.sum_singleton]; simp [hi]
                  · have hfilt : (Finset.univ.filter fun r : Fin m => r.val = i.val) = ∅ := by
                      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.notMem_empty, iff_false]; omega
                    rw [hfilt, Finset.sum_empty]; simp [hi]
                · by_cases hi0 : 0 < i.val
                  · have hlt : i.val - 1 < m := by omega
                    have hfilt : (Finset.univ.filter fun r : Fin m => r.val + 1 = i.val) = {⟨i.val - 1, hlt⟩} := by
                      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_singleton, Fin.ext_iff]; omega
                    rw [hfilt, Finset.sum_singleton]
                    have hne1 : i.val ≠ i.val - 1 := by omega
                    have heq1 : i.val = i.val - 1 + 1 := by omega
                    have hne2 : i.val - 1 ≠ i.val := by omega
                    dsimp only
                    rw [ite_eq_right hne1, ite_eq_left heq1, ite_eq_right hne2, ite_eq_left heq1.symm, dite_eq_left hi0]
                  · have hfilt : (Finset.univ.filter fun r : Fin m => r.val + 1 = i.val) = ∅ := by
                      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.notMem_empty, iff_false]; omega
                    rw [hfilt, Finset.sum_empty]; simp [hi0]
              · intro r _ hr
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                  not_or] at hr
                have hne1 : i.val ≠ r.val := fun h => hr.1 h.symm
                have hne2 : i.val ≠ r.val + 1 := fun h => hr.2 h.symm
                simp [hne1, hne2]
            rw [h1]
            congr 1
            · split_ifs with hi
              · rfl
              · have him : i.val = m := by omega
                rw [him, ham]
            · split_ifs with hi0
              · let im : Fin m := ⟨i.val - 1, by omega⟩
                have ha0 : a_fn (lo + 2 * (i.val - 1)) ≠ 0 := ha_ne im
                have hpr : a_fn (lo + 2 * (i.val - 1)) * b_fn (lo + 2 * (i.val - 1) + 2) =
                    awRho q tj₁ tj₂ tj₃ tk (lo + 2 * (i.val - 1)) := hprod im
                have heq : lo + 2 * (i.val - 1) + 2 = lo + 2 * i.val := by omega
                rw [heq] at hpr
                rw [← hpr]; field_simp [ha0]; rfl
              · have hi0' : i.val = 0 := by omega
                rw [hi0', mul_zero, add_zero, hb0]
          · have hij : i ≠ j := fun h => h0 (congrArg Fin.val h)
            simp only [hij, ↓reduceIte, mul_zero, sub_zero]
            by_cases h1 : i.val + 1 = j.val
            · rw [tridiagMatrix_apply_sup _ _ _ _ _ (by simp [h1])]
              have him : i.val < m := by omega
              rw [Finset.sum_eq_single ⟨i.val, him⟩]
              · have hne : i.val ≠ j.val := by omega
                dsimp only
                rw [ite_eq_left rfl, ite_eq_right hne, ite_eq_left h1]
                exact (mul_inv_cancel₀ (ha_ne ⟨i.val, him⟩)).symm
              · intro r _ hr
                have hne : i.val ≠ r.val := fun h => hr (Fin.ext h.symm)
                have hne2 : ¬ (r.val + 1 = j.val) := by omega
                by_cases hrj : r.val = j.val
                · have : i.val ≠ r.val + 1 := by omega
                  simp [hne, this]
                · simp [hrj, hne2]
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            · by_cases h2 : j.val + 1 = i.val
              · rw [tridiagMatrix_apply_sub _ _ _ _ _ (by simp [h2])]
                have hjm : j.val < m := by omega
                rw [Finset.sum_eq_single ⟨j.val, hjm⟩]
                · have hne : i.val ≠ j.val := by omega
                  dsimp only
                  rw [ite_eq_right hne, ite_eq_left h2.symm, ite_eq_left rfl, mul_one]
                  rfl
                · intro r _ hr
                  have hne : r.val ≠ j.val := fun h => hr (Fin.ext h)
                  by_cases hr1 : r.val + 1 = j.val
                  · have hne1 : i.val ≠ r.val := by omega
                    have hne2 : i.val ≠ r.val + 1 := by omega
                    simp [hne1, hne2]
                  · simp [hne, hr1]
                · intro hmem; exact (hmem (Finset.mem_univ _)).elim
              · rw [tridiagMatrix_apply_zero _ _ _ _ _ (by simp [h0]) (by simp [h1]) (by simp [h2])]
                symm
                refine Finset.sum_eq_zero fun r _ => ?_
                by_cases hr1 : i.val = r.val
                · have : r.val ≠ j.val := by omega
                  have : r.val + 1 ≠ j.val := by omega
                  simp [‹r.val ≠ j.val›, ‹r.val + 1 ≠ j.val›]
                · by_cases hr2 : i.val = r.val + 1
                  · have : r.val ≠ j.val := by omega
                    have : r.val + 1 ≠ j.val := by omega
                    simp [‹r.val ≠ j.val›, ‹r.val + 1 ≠ j.val›]
                  · simp [hr1, hr2]
        have hUL : U * L = M' - chi q top • 1 := by
          ext r c
          simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, U, L, M', Matrix.of_apply]
          by_cases h0 : r.val = c.val
          · have hrc : r = c := Fin.ext h0
            subst hrc
            simp only [↓reduceIte, mul_one, tridiagMatrix_apply_diag]
            have hsum : (∑ t : Fin (m + 1),
                (if r.val = t.val then (1 : K)
                 else if r.val + 1 = t.val then (a_fn (lo + 2 * r.val))⁻¹ else 0) *
                (if t.val = r.val then a_fn (lo + 2 * r.val)
                 else if t.val = r.val + 1 then awRho q tj₁ tj₂ tj₃ tk (lo + 2 * r.val) else 0)) =
                a_fn (lo + 2 * r.val) +
                  (a_fn (lo + 2 * r.val))⁻¹ * awRho q tj₁ tj₂ tj₃ tk (lo + 2 * r.val) := by
              let t0 : Fin (m + 1) := ⟨r.val, by omega⟩
              let t1 : Fin (m + 1) := ⟨r.val + 1, by omega⟩
              have hne : t0 ≠ t1 := by intro h; have := congrArg Fin.val h; dsimp [t0, t1] at this; omega
              rw [← Finset.sum_subset (Finset.subset_univ ({t0, t1} : Finset (Fin (m + 1))))]
              · rw [Finset.sum_pair hne]
                have hne1 : r.val ≠ r.val + 1 := by omega
                have hne2 : r.val + 1 ≠ r.val := by omega
                simp only [t0, t1, hne1, hne2, ↓reduceIte, one_mul]
              · intro t _ ht
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
                have hne1 : r.val ≠ t.val := fun h => ht.1 (Fin.ext h.symm)
                have hne2 : r.val + 1 ≠ t.val := fun h => ht.2 (Fin.ext h.symm)
                simp [hne1, hne2]
            rw [hsum, ← hprod r]
            have ha0 : a_fn (lo + 2 * r.val) ≠ 0 := ha_ne r
            have hstep : a_fn (lo + 2 * r.val) +
                (a_fn (lo + 2 * r.val))⁻¹ *
                  (a_fn (lo + 2 * r.val) * b_fn (lo + 2 * r.val + 2)) =
                a_fn (lo + 2 * r.val) + b_fn (lo + 2 * r.val + 2) := by
              field_simp [ha0]
            rw [hstep, hUL_d r]
            congr 2; omega
          · have hrc : r ≠ c := fun h => h0 (congrArg Fin.val h)
            simp only [hrc, ↓reduceIte, mul_zero, sub_zero]
            by_cases h1 : r.val + 1 = c.val
            · rw [tridiagMatrix_apply_sup _ _ _ r c h1]
              rw [Finset.sum_eq_single (⟨c.val, by omega⟩ : Fin (m + 1))]
              · have hne : r.val ≠ c.val := by omega
                dsimp only
                rw [ite_eq_right hne, ite_eq_left h1, ite_eq_left rfl, mul_comm]
                have hc_eq : lo + 2 * c.val = lo + 2 * (r.val + 1) := by omega
                rw [hc_eq]
              · intro t _ ht
                have hne : t.val ≠ c.val := fun h => ht (Fin.ext h)
                by_cases ht1 : t.val = c.val + 1
                · have hne1 : r.val ≠ t.val := by omega
                  have hne2 : r.val + 1 ≠ t.val := by omega
                  simp [hne1, hne2]
                · simp [hne, ht1]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · by_cases h2 : c.val + 1 = r.val
              · rw [tridiagMatrix_apply_sub _ _ _ r c h2]
                rw [Finset.sum_eq_single (⟨r.val, by omega⟩ : Fin (m + 1))]
                · have hne : r.val ≠ c.val := by omega
                  dsimp only
                  rw [ite_eq_left rfl, ite_eq_right hne, ite_eq_left h2.symm, one_mul]
                · intro t _ ht
                  have hne : r.val ≠ t.val := fun h => ht (Fin.ext h.symm)
                  by_cases ht1 : r.val + 1 = t.val
                  · have hne1 : t.val ≠ c.val := by omega
                    have hne2 : t.val ≠ c.val + 1 := by omega
                    simp [hne1, hne2]
                  · simp [hne, ht1]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · rw [tridiagMatrix_apply_zero _ _ _ r c h0 h1 h2]
                refine Finset.sum_eq_zero fun t _ => ?_
                by_cases ht1 : r.val = t.val
                · have : t.val ≠ c.val := by omega
                  have : t.val ≠ c.val + 1 := by omega
                  simp [‹t.val ≠ c.val›, ‹t.val ≠ c.val + 1›]
                · by_cases ht2 : r.val + 1 = t.val
                  · have : t.val ≠ c.val := by omega
                    have : t.val ≠ c.val + 1 := by omega
                    simp [‹t.val ≠ c.val›, ‹t.val ≠ c.val + 1›]
                  · simp [ht1, ht2]
        have hM'_char : M'.charpoly = (awBmat q tj₁' tj₂' tj₃' tk').charpoly := by
          let M'' : Matrix (Fin m) (Fin m) K :=
            (awBmat q tj₁' tj₂' tj₃' tk').submatrix e2.symm e2.symm
          have hM''_eq : M'' = tridiagMatrix
              (fun i => awDiagB q tj₁' tj₂' tj₃' tk' (lo + 1 + 2 * i))
              (fun _ => 1)
              (fun i => awRho q tj₁' tj₂' tj₃' tk' (lo + 1 + 2 * i)) := by
            ext r c
            simp only [M'', Matrix.submatrix_apply, e2, finCongr_symm, finCongr_apply,
              awBmat, tridiagMatrix, Matrix.of_apply, Fin.val_cast, hlow', lo]
          have hsim : M'.charpoly = M''.charpoly := by
            rw [hM''_eq]
            apply tridiag_charpoly_eq_of_prod_eq
            · intro i hi
              rw [one_mul]
              have hstep := hrho' i hi
              have heq1 : lo + 2 * i + 2 = lo + 2 * (i + 1) := by omega
              have heq2 : lo + 2 * i + 1 = lo + 1 + 2 * i := by omega
              rw [heq1, heq2] at hstep
              rw [← hstep]; ring
            · intro i hi
              exact mul_ne_zero (ha_ne ⟨i + 1, hi⟩) (inv_ne_zero (ha_ne ⟨i, by omega⟩))
            · intro _ _; exact one_ne_zero
          rw [hsim]
          exact Matrix.charpoly_reindex e2 (awBmat q tj₁' tj₂' tj₃' tk')
        have hM_char : (awBmat q tj₁ tj₂ tj₃ tk).charpoly = M.charpoly :=
          (Matrix.charpoly_reindex e1 (awBmat q tj₁ tj₂ tj₃ tk)).symm
        rw [hM_char, charpoly_of_darboux_factorization M M' L U (chi q top) hLU hUL,
          hM'_char, ih tj₁' tj₂' tj₃' tk' hk' hdim', hins]
        simp only [splitPoly, Finset.prod_insert hnot]
      by_cases hle : tj₂ + tj₃ ≤ tj₁ + tk
      · obtain ⟨hb, hc, hk', hlow', hhigh', hdim', _, hins, hnot⟩ :=
          darboux_shift_case1 hk hdim_ge2 hle
        have hhi_eq : lowA tj₁ tj₂ tj₃ tk + 2 * m = highA tj₁ tj₂ tj₃ tk := by
          have h1 := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
          have h2 := highA_sub_lowA_even hk
          simp only [blockDim] at hdim; omega
        refine hdarboux_step tj₁ (tj₂ - 1) (tj₃ - 1) tk (tj₂ + tj₃)
          (awDarbouxA1 q tj₁ tj₂ tj₃ tk) (awDarbouxB1 q tj₁ tj₂ tj₃ tk)
          hk' hlow' (by omega) hins hnot ?_ (awDarbouxB1_lowA_zero q hle) ?_ ?_ ?_ ?_ ?_
        · intro i
          exact awDarbouxA1_ne_zero hq (by omega) (by have := i.isLt; omega)
        · rw [hhi_eq]; exact (awDarbouxA_highA_zero q tj₁ tj₂ tj₃ tk).1
        · intro i
          exact (awDarboux_case1_ids hq tj₁ tj₂ tj₃ tk _ hb hc (hzero_lo _ (by omega))).1
        · intro i
          exact (awDarboux_case1_ids hq tj₁ tj₂ tj₃ tk _ hb hc (hzero_lo _ (by omega))).2.1
        · intro i
          exact (awDarboux_case1_ids hq tj₁ tj₂ tj₃ tk _ hb hc (hzero_lo _ (by omega))).2.2.1
        · intro i hi
          exact (awDarboux_case1_ids hq tj₁ tj₂ tj₃ tk _ hb hc (hzero_lo _ (by omega))).2.2.2
            (by omega) (by omega)
      · push Not at hle
        obtain ⟨ha, hk1, hk', hlow', hhigh', hdim', _, hins, hnot⟩ :=
          darboux_shift_case2 hk hdim_ge2 hle
        have hhi_eq : lowA tj₁ tj₂ tj₃ tk + 2 * m = highA tj₁ tj₂ tj₃ tk := by
          have h1 := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
          have h2 := highA_sub_lowA_even hk
          simp only [blockDim] at hdim; omega
        refine hdarboux_step (tj₁ - 1) tj₂ tj₃ (tk - 1) (tj₁ + tk)
          (awDarbouxA2 q tj₁ tj₂ tj₃ tk) (awDarbouxB2 q tj₁ tj₂ tj₃ tk)
          hk' hlow' (by omega) hins hnot ?_ (awDarbouxB2_lowA_zero q hle) ?_ ?_ ?_ ?_ ?_
        · intro i
          exact awDarbouxA2_ne_zero hq (by omega) (by have := i.isLt; omega)
        · rw [hhi_eq]; exact (awDarbouxA_highA_zero q tj₁ tj₂ tj₃ tk).2
        · intro i
          exact (awDarboux_case2_ids hq tj₁ tj₂ tj₃ tk _ ha hk1 (hzero_lo _ (by omega))).1
        · intro i
          exact (awDarboux_case2_ids hq tj₁ tj₂ tj₃ tk _ ha hk1 (hzero_lo _ (by omega))).2.1
        · intro i
          exact (awDarboux_case2_ids hq tj₁ tj₂ tj₃ tk _ ha hk1 (hzero_lo _ (by omega))).2.2.1
        · intro i hi
          exact (awDarboux_case2_ids hq tj₁ tj₂ tj₃ tk _ ha hk1 (hzero_lo _ (by omega))).2.2.2
            (by omega) (by omega)

/-- Exact characteristic polynomial of `awDmat` via diagonal similarity to `awBmat q tj₂ tj₁ tj₃ tk`. -/
theorem awDmat_charpoly {q : Kˣ} (hq : NotRootOfUnity q) {tj₁ tj₂ tj₃ tk : ℕ}
    (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    (awDmat q tj₁ tj₂ tj₃ tk).charpoly = splitPoly (channelD tj₁ tj₂ tj₃ tk) (chi q) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hk_swap : tk ∈ totalSpins tj₂ tj₁ tj₃ := by rwa [totalSpins_comm_12]
  have hdim_eq : blockDim tj₁ tj₂ tj₃ tk = blockDim tj₂ tj₁ tj₃ tk :=
    (blockDim_comm_12 tj₁ tj₂ tj₃ tk).symm
  have hlow_eq : lowA tj₂ tj₁ tj₃ tk = lowA tj₁ tj₂ tj₃ tk := lowA_comm_12 tj₁ tj₂ tj₃ tk
  let e : Fin (blockDim tj₁ tj₂ tj₃ tk) ≃ Fin (blockDim tj₂ tj₁ tj₃ tk) := finCongr hdim_eq
  have hBswap : (awBmat q tj₂ tj₁ tj₃ tk).submatrix e e =
      tridiagMatrix
        (fun i => awDiagB q tj₂ tj₁ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i))
        (fun _ => 1)
        (fun i => awRho q tj₂ tj₁ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i)) := by
    ext i j
    simp only [Matrix.submatrix_apply, e, finCongr_apply, awBmat, tridiagMatrix, Matrix.of_apply,
      Fin.val_cast, hlow_eq]
  have hchar_eq : (awDmat q tj₁ tj₂ tj₃ tk).charpoly =
      ((awBmat q tj₂ tj₁ tj₃ tk).submatrix e e).charpoly := by
    rw [awDmat_eq_tridiag hq, hBswap]
    apply tridiag_charpoly_eq_of_prod_eq
    · intro i _
      have hne : (q : K) ^ (((lowA tj₁ tj₂ tj₃ tk + 2 * i : ℕ) : ℤ) + 2) ≠ 0 := zpow_ne_zero _ hq0
      rw [one_mul, awRho_comm_12 q tj₁ tj₂ tj₃ tk]
      field_simp [hne]
    · intro i _
      exact neg_ne_zero.mpr (inv_ne_zero (zpow_ne_zero _ hq0))
    · intro _ _; exact one_ne_zero
  have hre : ((awBmat q tj₂ tj₁ tj₃ tk).submatrix e e).charpoly =
      (awBmat q tj₂ tj₁ tj₃ tk).charpoly :=
    Matrix.charpoly_reindex e.symm (awBmat q tj₂ tj₁ tj₃ tk)
  rw [hchar_eq, hre, awBmat_charpoly hq (blockDim tj₂ tj₁ tj₃ tk) tj₂ tj₁ tj₃ tk hk_swap rfl]
  rfl

/-- Exact characteristic polynomial of `awDpmat` via diagonal similarity to `awBmat q tj₂ tj₁ tj₃ tk`. -/
theorem awDpmat_charpoly {q : Kˣ} (hq : NotRootOfUnity q) {tj₁ tj₂ tj₃ tk : ℕ}
    (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    (awDpmat q tj₁ tj₂ tj₃ tk).charpoly = splitPoly (channelD tj₁ tj₂ tj₃ tk) (chi q) := by
  have hq0 : (q : K) ≠ 0 := q.ne_zero
  have hk_swap : tk ∈ totalSpins tj₂ tj₁ tj₃ := by rwa [totalSpins_comm_12]
  have hdim_eq : blockDim tj₁ tj₂ tj₃ tk = blockDim tj₂ tj₁ tj₃ tk :=
    (blockDim_comm_12 tj₁ tj₂ tj₃ tk).symm
  have hlow_eq : lowA tj₂ tj₁ tj₃ tk = lowA tj₁ tj₂ tj₃ tk := lowA_comm_12 tj₁ tj₂ tj₃ tk
  let e : Fin (blockDim tj₁ tj₂ tj₃ tk) ≃ Fin (blockDim tj₂ tj₁ tj₃ tk) := finCongr hdim_eq
  have hBswap : (awBmat q tj₂ tj₁ tj₃ tk).submatrix e e =
      tridiagMatrix
        (fun i => awDiagB q tj₂ tj₁ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i))
        (fun _ => 1)
        (fun i => awRho q tj₂ tj₁ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i)) := by
    ext i j
    simp only [Matrix.submatrix_apply, e, finCongr_apply, awBmat, tridiagMatrix, Matrix.of_apply,
      Fin.val_cast, hlow_eq]
  have hchar_eq : (awDpmat q tj₁ tj₂ tj₃ tk).charpoly =
      ((awBmat q tj₂ tj₁ tj₃ tk).submatrix e e).charpoly := by
    rw [awDpmat_eq_tridiag hq, hBswap]
    apply tridiag_charpoly_eq_of_prod_eq
    · intro i _
      have hne : (q : K) ^ (((lowA tj₁ tj₂ tj₃ tk + 2 * i : ℕ) : ℤ) + 2) ≠ 0 := zpow_ne_zero _ hq0
      rw [one_mul, awRho_comm_12 q tj₁ tj₂ tj₃ tk]
      field_simp [hne]
    · intro i _
      exact neg_ne_zero.mpr (zpow_ne_zero _ hq0)
    · intro _ _; exact one_ne_zero
  have hre : ((awBmat q tj₂ tj₁ tj₃ tk).submatrix e e).charpoly =
      (awBmat q tj₂ tj₁ tj₃ tk).charpoly :=
    Matrix.charpoly_reindex e.symm (awBmat q tj₂ tj₁ tj₃ tk)
  rw [hchar_eq, hre, awBmat_charpoly hq (blockDim tj₂ tj₁ tj₃ tk) tj₂ tj₁ tj₃ tk hk_swap rfl]
  rfl

theorem awAmat_charpoly (q : Kˣ) {tj₁ tj₂ tj₃ tk : ℕ} (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    (awAmat q tj₁ tj₂ tj₃ tk).charpoly = splitPoly (channelA tj₁ tj₂ tj₃ tk) (chi q) := by
  rw [awAmat, Matrix.charpoly_diagonal, channelA_eq_image_fin hk, splitPoly, Finset.prod_image]
  intro i _ j _ hij; dsimp at hij; ext; omega

/-! ## 5. Canonical Surjective Centralizer Homomorphisms -/

theorem aeval_smul_one_aw {A : Type*} [Ring A] [Algebra K A] (c : K) (p : K[X]) :
    Polynomial.aeval (c • (1 : A)) p = p.eval c • (1 : A) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, Polynomial.eval_add, add_smul, hp, hr]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_pow, one_pow, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]

/-- Canonical centralizer homomorphism out of Definition 4.2 block `AWBlock`. -/
noncomputable def φ_aw_block {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    AWBlock K q tj₁ tj₂ tj₃ tk →ₐ[K]
      Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K := by
  let f : FreeAlgebra K (Fin 4) →ₐ[K]
      Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K :=
    FreeAlgebra.lift K fun i => match i with
      | 0 => awAmat q tj₁ tj₂ tj₃ tk
      | 1 => awBmat q tj₁ tj₂ tj₃ tk
      | 2 => awDmat q tj₁ tj₂ tj₃ tk
      | 3 => awDpmat q tj₁ tj₂ tj₃ tk
  refine liftAlgHomSpan f ?_
  intro r hr
  have hfA : f (awGenA K) = awAmat q tj₁ tj₂ tj₃ tk := by simp [f, awGenA]
  have hfB : f (awGenB K) = awBmat q tj₁ tj₂ tj₃ tk := by simp [f, awGenB]
  have hfD : f (awGenD K) = awDmat q tj₁ tj₂ tj₃ tk := by simp [f, awGenD]
  have hfDp : f (awGenDp K) = awDpmat q tj₁ tj₂ tj₃ tk := by simp [f, awGenDp]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [qComm, map_sub, map_add, map_mul, map_smul, map_one, hfA, hfB, hfD]
    exact sub_eq_zero.mpr (awABD_rel216 hq hk)
  · simp only [qComm, map_sub, map_add, map_mul, map_smul, map_one, hfA, hfB, hfD]
    exact sub_eq_zero.mpr (awABD_rel217 hq)
  · simp only [qComm, map_sub, map_add, map_mul, map_smul, map_one, hfA, hfB, hfD]
    exact sub_eq_zero.mpr (awABD_rel218 q tj₁ tj₂ tj₃ tk)
  · simp only [qComm, map_sub, map_add, map_mul, map_smul, map_one, hfA, hfB, hfDp]
    exact sub_eq_zero.mpr (awABD_rel219 q tj₁ tj₂ tj₃ tk)
  · rw [← Polynomial.aeval_algHom_apply, hfA, ← awAmat_charpoly q hk, Matrix.aeval_self_charpoly]
  · rw [← Polynomial.aeval_algHom_apply, hfB, ← awBmat_charpoly hq _ tj₁ tj₂ tj₃ tk hk rfl,
      Matrix.aeval_self_charpoly]
  · rw [← Polynomial.aeval_algHom_apply, hfD, ← awDmat_charpoly hq hk, Matrix.aeval_self_charpoly]
  · rw [← Polynomial.aeval_algHom_apply, hfDp, ← awDpmat_charpoly hq hk, Matrix.aeval_self_charpoly]

@[simp]
theorem φ_aw_block_awbA {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    φ_aw_block hq tj₁ tj₂ tj₃ tk hk (awbA K q tj₁ tj₂ tj₃ tk) = awAmat q tj₁ tj₂ tj₃ tk := by
  unfold φ_aw_block awbA mkAWBlock; rw [liftAlgHomSpan_mk]; simp [awGenA]

@[simp]
theorem φ_aw_block_awbB {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    φ_aw_block hq tj₁ tj₂ tj₃ tk hk (awbB K q tj₁ tj₂ tj₃ tk) = awBmat q tj₁ tj₂ tj₃ tk := by
  unfold φ_aw_block awbB mkAWBlock; rw [liftAlgHomSpan_mk]; simp [awGenB]

theorem φ_aw_block_surjective {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    Function.Surjective (φ_aw_block hq tj₁ tj₂ tj₃ tk hk) := by
  apply tridiag_surjective_of_distinct_diag (φ_aw_block hq tj₁ tj₂ tj₃ tk hk)
    (fun i => chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val))
    (fun i j hij => by have := chi_injective hq hij; ext; omega)
    (fun i => awDiagB q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i))
    (fun _ => 1)
    (fun i => awRho q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i))
    (fun _ _ => one_ne_zero)
    (fun i hi => by
      have hle := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
      have hev := highA_sub_lowA_even hk
      simp only [blockDim] at hi
      exact awRho_ne_zero hq (by omega) (by omega))
    ⟨awbA K q tj₁ tj₂ tj₃ tk, φ_aw_block_awbA hq tj₁ tj₂ tj₃ tk hk⟩
    ⟨awbB K q tj₁ tj₂ tj₃ tk, φ_aw_block_awbB hq tj₁ tj₂ tj₃ tk hk⟩

/-- Canonical centralizer homomorphism out of the repaired block `AWBlockRepaired`. -/
noncomputable def φ_aw_repaired {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    AWBlockRepaired K q tj₁ tj₂ tj₃ tk →ₐ[K]
      Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K := by
  let f : FreeAlgebra K (Fin 4) →ₐ[K]
      Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K :=
    FreeAlgebra.lift K fun i => match i with
      | 0 => awAmat q tj₁ tj₂ tj₃ tk
      | 1 => awBmat q tj₁ tj₂ tj₃ tk
      | 2 => awDmat q tj₁ tj₂ tj₃ tk
      | 3 => awDpmat q tj₁ tj₂ tj₃ tk
  refine liftAlgHomSpan f ?_
  intro r hr
  have hfA : f (awGenA K) = awAmat q tj₁ tj₂ tj₃ tk := by simp [f, awGenA]
  have hfB : f (awGenB K) = awBmat q tj₁ tj₂ tj₃ tk := by simp [f, awGenB]
  have hfD : f (awGenD K) = awDmat q tj₁ tj₂ tj₃ tk := by simp [f, awGenD]
  have hfDp : f (awGenDp K) = awDpmat q tj₁ tj₂ tj₃ tk := by simp [f, awGenDp]
  rcases hr with rfl | hr
  · simp only [awOmega, map_sub, map_add, map_mul, map_smul, map_one, hfA, hfB, hfD]
    exact sub_eq_zero.mpr (awABD_rel417 hq hk)
  · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [qComm, map_sub, map_add, map_mul, map_smul, map_one, hfA, hfB, hfD]
      exact sub_eq_zero.mpr (awABD_rel216 hq hk)
    · simp only [qComm, map_sub, map_add, map_mul, map_smul, map_one, hfA, hfB, hfD]
      exact sub_eq_zero.mpr (awABD_rel217 hq)
    · simp only [qComm, map_sub, map_add, map_mul, map_smul, map_one, hfA, hfB, hfD]
      exact sub_eq_zero.mpr (awABD_rel218 q tj₁ tj₂ tj₃ tk)
    · simp only [qComm, map_sub, map_add, map_mul, map_smul, map_one, hfA, hfB, hfDp]
      exact sub_eq_zero.mpr (awABD_rel219 q tj₁ tj₂ tj₃ tk)
    · rw [← Polynomial.aeval_algHom_apply, hfA, ← awAmat_charpoly q hk, Matrix.aeval_self_charpoly]
    · rw [← Polynomial.aeval_algHom_apply, hfB, ← awBmat_charpoly hq _ tj₁ tj₂ tj₃ tk hk rfl,
        Matrix.aeval_self_charpoly]
    · rw [← Polynomial.aeval_algHom_apply, hfD, ← awDmat_charpoly hq hk, Matrix.aeval_self_charpoly]
    · rw [← Polynomial.aeval_algHom_apply, hfDp, ← awDpmat_charpoly hq hk, Matrix.aeval_self_charpoly]

@[simp]
theorem φ_aw_repaired_awrA {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    φ_aw_repaired hq tj₁ tj₂ tj₃ tk hk (awrA K q tj₁ tj₂ tj₃ tk) = awAmat q tj₁ tj₂ tj₃ tk := by
  unfold φ_aw_repaired awrA mkAWBlockRepaired; rw [liftAlgHomSpan_mk]; simp [awGenA]

@[simp]
theorem φ_aw_repaired_awrB {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    φ_aw_repaired hq tj₁ tj₂ tj₃ tk hk (awrB K q tj₁ tj₂ tj₃ tk) = awBmat q tj₁ tj₂ tj₃ tk := by
  unfold φ_aw_repaired awrB mkAWBlockRepaired; rw [liftAlgHomSpan_mk]; simp [awGenB]

theorem φ_aw_repaired_surjective {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    Function.Surjective (φ_aw_repaired hq tj₁ tj₂ tj₃ tk hk) := by
  apply tridiag_surjective_of_distinct_diag (φ_aw_repaired hq tj₁ tj₂ tj₃ tk hk)
    (fun i => chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val))
    (fun i j hij => by have := chi_injective hq hij; ext; omega)
    (fun i => awDiagB q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i))
    (fun _ => 1)
    (fun i => awRho q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i))
    (fun _ _ => one_ne_zero)
    (fun i hi => by
      have hle := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
      have hev := highA_sub_lowA_even hk
      simp only [blockDim] at hi
      exact awRho_ne_zero hq (by omega) (by omega))
    ⟨awrA K q tj₁ tj₂ tj₃ tk, φ_aw_repaired_awrA hq tj₁ tj₂ tj₃ tk hk⟩
    ⟨awrB K q tj₁ tj₂ tj₃ tk, φ_aw_repaired_awrB hq tj₁ tj₂ tj₃ tk hk⟩

/-- Canonical sector homomorphism out of Definition 4.1 `AWFull` onto `Mat_{d_k}(K)`. -/
noncomputable def φ_aw_sector {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    AWFull K q tj₁ tj₂ tj₃ →ₐ[K]
      Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K := by
  let f : FreeAlgebra K (Fin 5) →ₐ[K]
      Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K :=
    FreeAlgebra.lift K fun i => match i with
      | 0 => awAmat q tj₁ tj₂ tj₃ tk
      | 1 => awBmat q tj₁ tj₂ tj₃ tk
      | 2 => awDmat q tj₁ tj₂ tj₃ tk
      | 3 => awDpmat q tj₁ tj₂ tj₃ tk
      | 4 => chi q tk • 1
  refine liftAlgHomSpan f ?_
  intro r hr
  have hfA : f (awfGenA K) = awAmat q tj₁ tj₂ tj₃ tk := by simp [f, awfGenA]
  have hfB : f (awfGenB K) = awBmat q tj₁ tj₂ tj₃ tk := by simp [f, awfGenB]
  have hfD : f (awfGenD K) = awDmat q tj₁ tj₂ tj₃ tk := by simp [f, awfGenD]
  have hfDp : f (awfGenDp K) = awDpmat q tj₁ tj₂ tj₃ tk := by simp [f, awfGenDp]
  have hfK : f (awfGenK K) = chi q tk • 1 := by simp [f, awfGenK]
  have haeval_sub : ∀ {M : Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K}
      {s t : Finset ℕ}, s ⊆ t → M.charpoly = splitPoly s (chi q) →
      Polynomial.aeval M (splitPoly t (chi q)) = 0 := by
    intro M s t hst hch
    have hdvd : splitPoly s (chi q) ∣ splitPoly t (chi q) := by
      simp only [splitPoly]
      exact Finset.prod_dvd_prod_of_subset s t _ hst
    rcases hdvd with ⟨p, hp⟩
    rw [hp, map_mul, ← hch, Matrix.aeval_self_charpoly, zero_mul]
  have haeval_diff : ∀ {M : Matrix (Fin (blockDim tj₁ tj₂ tj₃ tk)) (Fin (blockDim tj₁ tj₂ tj₃ tk)) K}
      {s : Finset ℕ} {Dset : Finset K},
      (∀ j ∈ s, chi q tk - chi q j ∈ Dset) → M.charpoly = splitPoly s (chi q) →
      Polynomial.aeval (chi q tk • 1 - M) (splitPoly Dset id) = 0 := by
    intro M s Dset hsub hch
    have hcomp : Polynomial.aeval (chi q tk • 1 - M) (splitPoly Dset id) =
        Polynomial.aeval M ((splitPoly Dset id).comp (C (chi q tk) - X)) := by
      rw [Polynomial.aeval_comp]
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hcomp]
    have hdvd : splitPoly s (chi q) ∣ (splitPoly Dset id).comp (C (chi q tk) - X) := by
      apply prod_X_sub_C_dvd_of_eval_zero s (chi q) (Set.injOn_of_injective (chi_injective hq))
      intro j hj
      rw [Polynomial.eval_comp, eval_sub, eval_C, eval_X]
      simp only [splitPoly, eval_prod, eval_sub, eval_X, eval_C, id_eq]
      exact Finset.prod_eq_zero (hsub j hj) (sub_self _)
    rcases hdvd with ⟨p, hp⟩
    rw [hp, map_mul, ← hch, Matrix.aeval_self_charpoly, zero_mul]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
  · simp [hfA, hfK]
  · simp [hfB, hfK]
  · simp [hfD, hfK]
  · simp [hfDp, hfK]
  · simp only [qComm, map_sub, map_add, map_mul, map_smul, map_one, hfA, hfB, hfD, hfK,
      smul_smul, ← add_smul]
    have h16 := awABD_rel216 hq hk
    rw [awA0, div_eq_inv_mul] at h16
    exact sub_eq_zero.mpr (by simpa [qComm, smul_smul] using h16)
  · simp only [qComm, map_sub, map_add, map_mul, map_smul, map_one, hfA, hfB, hfD, hfK,
      smul_smul, ← add_smul]
    have h17 := awABD_rel217 hq (tj₁ := tj₁) (tj₂ := tj₂) (tj₃ := tj₃) (tk := tk)
    rw [awB0, div_eq_inv_mul] at h17
    exact sub_eq_zero.mpr (by simpa [qComm, smul_smul] using h17)
  · simp only [qComm, map_sub, map_add, map_mul, map_smul, map_one, hfA, hfB, hfD, hfK,
      smul_smul, ← add_smul]
    have h18 := awABD_rel218 q tj₁ tj₂ tj₃ tk
    rw [awC0, div_eq_inv_mul] at h18
    exact sub_eq_zero.mpr (by simpa [qComm, smul_smul] using h18)
  · simp only [qComm, map_sub, map_add, map_mul, map_smul, map_one, hfA, hfB, hfDp, hfK,
      smul_smul, ← add_smul]
    have h19 := awABD_rel219 q tj₁ tj₂ tj₃ tk
    rw [awC0, div_eq_inv_mul] at h19
    exact sub_eq_zero.mpr (by simpa [qComm, smul_smul] using h19)
  · simp only [map_sub, map_add, map_mul, map_smul, map_one, hfA, hfB, hfD, hfK]
    have h417 := awABD_rel417 hq hk
    simp only [awOmega, awA0, awB0, awC0, awOmegaVal] at h417
    rw [← sub_eq_zero] at h417
    rw [← h417]
    simp only [smul_mul_assoc, one_mul, smul_smul, smul_pow, one_pow, ← add_smul, ← pow_two]
    congr 1; congr 1; ring
  · rw [← Polynomial.aeval_algHom_apply, hfK, aeval_smul_one_aw]
    have hev : (splitPoly (totalSpins tj₁ tj₂ tj₃) (chi q)).eval (chi q tk) = 0 := by
      simp only [splitPoly, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero hk (sub_self _)
    rw [hev, zero_smul]
  · rw [← Polynomial.aeval_algHom_apply, hfA]
    exact haeval_sub (Finset.filter_subset _ _) (awAmat_charpoly q hk)
  · rw [← Polynomial.aeval_algHom_apply, hfB]
    exact haeval_sub (Finset.filter_subset _ _) (awBmat_charpoly hq _ tj₁ tj₂ tj₃ tk hk rfl)
  · rw [← Polynomial.aeval_algHom_apply, hfD]
    exact haeval_sub (Finset.filter_subset _ _) (awDmat_charpoly hq hk)
  · rw [← Polynomial.aeval_algHom_apply, hfDp]
    exact haeval_sub (Finset.filter_subset _ _) (awDpmat_charpoly hq hk)
  · rw [← Polynomial.aeval_algHom_apply, map_sub, hfK, hfA]
    refine haeval_diff (fun r hr => ?_) (awAmat_charpoly q hk)
    classical
    rw [awDiffSet, Finset.mem_image]
    exact ⟨(r, tk), mem_admissiblePairs_iff.mpr (Finset.mem_filter.mp hr), rfl⟩
  · rw [← Polynomial.aeval_algHom_apply, map_sub, hfK, hfB]
    refine haeval_diff (fun r hr => ?_) (awBmat_charpoly hq _ tj₁ tj₂ tj₃ tk hk rfl)
    classical
    rw [awDiffSet, Finset.mem_image]
    exact ⟨(r, tk), mem_admissiblePairs_iff.mpr (Finset.mem_filter.mp hr), rfl⟩
  · rw [← Polynomial.aeval_algHom_apply, map_sub, hfK, hfD]
    refine haeval_diff (fun r hr => ?_) (awDmat_charpoly hq hk)
    classical
    rw [awDiffSet, Finset.mem_image]
    exact ⟨(r, tk), mem_admissiblePairs_iff.mpr (Finset.mem_filter.mp hr), rfl⟩
  · rw [← Polynomial.aeval_algHom_apply, map_sub, hfK, hfDp]
    refine haeval_diff (fun r hr => ?_) (awDpmat_charpoly hq hk)
    classical
    rw [awDiffSet, Finset.mem_image]
    exact ⟨(r, tk), mem_admissiblePairs_iff.mpr (Finset.mem_filter.mp hr), rfl⟩

@[simp]
theorem φ_aw_sector_awfA {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    φ_aw_sector hq tj₁ tj₂ tj₃ tk hk (awfA K q tj₁ tj₂ tj₃) = awAmat q tj₁ tj₂ tj₃ tk := by
  unfold φ_aw_sector awfA mkAWFull; rw [liftAlgHomSpan_mk]; simp [awfGenA]

@[simp]
theorem φ_aw_sector_awfB {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    φ_aw_sector hq tj₁ tj₂ tj₃ tk hk (awfB K q tj₁ tj₂ tj₃) = awBmat q tj₁ tj₂ tj₃ tk := by
  unfold φ_aw_sector awfB mkAWFull; rw [liftAlgHomSpan_mk]; simp [awfGenB]

@[simp]
theorem φ_aw_sector_awfK {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    φ_aw_sector hq tj₁ tj₂ tj₃ tk hk (awfK K q tj₁ tj₂ tj₃) = chi q tk • 1 := by
  unfold φ_aw_sector awfK mkAWFull; rw [liftAlgHomSpan_mk]; simp [awfGenK]

theorem φ_aw_sector_surjective {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    Function.Surjective (φ_aw_sector hq tj₁ tj₂ tj₃ tk hk) := by
  apply tridiag_surjective_of_distinct_diag (φ_aw_sector hq tj₁ tj₂ tj₃ tk hk)
    (fun i => chi q (lowA tj₁ tj₂ tj₃ tk + 2 * i.val))
    (fun i j hij => by have := chi_injective hq hij; ext; omega)
    (fun i => awDiagB q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i))
    (fun _ => 1)
    (fun i => awRho q tj₁ tj₂ tj₃ tk (lowA tj₁ tj₂ tj₃ tk + 2 * i))
    (fun _ _ => one_ne_zero)
    (fun i hi => by
      have hle := (mem_totalSpins_iff_lowA_le_highA.mp hk).1
      have hev := highA_sub_lowA_even hk
      simp only [blockDim] at hi
      exact awRho_ne_zero hq (by omega) (by omega))
    ⟨awfA K q tj₁ tj₂ tj₃, φ_aw_sector_awfA hq tj₁ tj₂ tj₃ tk hk⟩
    ⟨awfB K q tj₁ tj₂ tj₃, φ_aw_sector_awfB hq tj₁ tj₂ tj₃ tk hk⟩

/-- Full canonical centralizer homomorphism of Conjecture 4.1 (`AWFull → ∏_k Mat_{d_k}(K)`). -/
noncomputable def φ_aw_full {q : Kˣ} (hq : NotRootOfUnity q) (tj₁ tj₂ tj₃ : ℕ) :
    AWFull K q tj₁ tj₂ tj₃ →ₐ[K]
      ∀ k : totalSpins tj₁ tj₂ tj₃,
        Matrix (Fin (blockDim tj₁ tj₂ tj₃ k.val)) (Fin (blockDim tj₁ tj₂ tj₃ k.val)) K :=
  AlgHom.pi fun k => φ_aw_sector hq tj₁ tj₂ tj₃ k.val k.property

theorem φ_aw_full_surjective {q : Kˣ} (hq : NotRootOfUnity q) (tj₁ tj₂ tj₃ : ℕ) :
    Function.Surjective (φ_aw_full hq tj₁ tj₂ tj₃) := by
  intro F
  have hhit : ∀ k : totalSpins tj₁ tj₂ tj₃, ∃ x : AWFull K q tj₁ tj₂ tj₃,
      φ_aw_sector hq tj₁ tj₂ tj₃ k.val k.property x = F k :=
    fun k => φ_aw_sector_surjective hq tj₁ tj₂ tj₃ k.val k.property (F k)
  choose x hx using hhit
  let e : ℕ → AWFull K q tj₁ tj₂ tj₃ :=
    fun k => lagrangeIdem (totalSpins tj₁ tj₂ tj₃) (chi q) (awfK K q tj₁ tj₂ tj₃) k
  refine ⟨∑ k : totalSpins tj₁ tj₂ tj₃, e k.val * x k, ?_⟩
  funext k
  have hK_eval : ∀ r : ℕ, φ_aw_sector hq tj₁ tj₂ tj₃ k.val k.property (e r) =
      if r = k.val then 1 else 0 := by
    intro r
    simp only [e, lagrangeIdem, ← Polynomial.aeval_algHom_apply, φ_aw_sector_awfK,
      aeval_smul_one_aw]
    by_cases hrk : r = k.val
    · subst hrk
      rw [ite_eq_left rfl, Lagrange.eval_basis_self (Set.injOn_of_injective (chi_injective hq))
        k.property, one_smul]
    · rw [ite_eq_right hrk, Lagrange.eval_basis_of_ne hrk k.property, zero_smul]
  change (φ_aw_sector hq tj₁ tj₂ tj₃ k.val k.property)
    (∑ r : totalSpins tj₁ tj₂ tj₃, e r.val * x r) = F k
  rw [map_sum, Finset.sum_eq_single k]
  · rw [map_mul, hK_eval k.val, ite_eq_left rfl, one_mul, hx k]
  · intro r _ hrk
    have hne : r.val ≠ k.val := fun h => hrk (Subtype.ext h)
    rw [map_mul, hK_eval r.val, ite_eq_right hne, zero_mul]
  · intro hk'; exact (hk' (Finset.mem_univ k)).elim

end QuantumMatrices

end CrampeVinetZaimi
