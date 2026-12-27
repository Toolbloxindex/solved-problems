module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.RingTheory.Binomial
public import Mathlib.Tactic

@[expose] public section

open Finset Polynomial

namespace BerestyckiRomik

/-!
# Core Definitions and Elementary Catalan / Factorial Identities

Verbatim formalization of:
- `X1` (eq. 5.3 of arXiv:2611.26570v1)
- `H_inf` (eq. 5.28 of arXiv:2611.26570v1, antisymmetrized)
- `K`, `P_poly`, `D_poly`, `R_func`, `F_basis`, `G_basis` (eqs. 1, 2, 11 of DYADIC-KERNEL.md)
- Exact bridge between `K` (from 5.28) and `R_func` (eqs. 1–2)
- Catalan recurrence ratios and Catalan parity characterization (`Odd (catalan n) ↔ ∃ d, n = 2^d - 1`)
-/

/-- Falling factorial `x * (x - 1) * ... * (x - d + 1)`. -/
def descFact {R : Type*} [CommRing R] (x : R) (d : ℕ) : R :=
  ∏ i ∈ Finset.range d, (x - (i : R))

/-- Ascending factorial `x * (x + 1) * ... * (x + d - 1)`. -/
def ascFact {R : Type*} [CommRing R] (x : R) (d : ℕ) : R :=
  ∏ i ∈ Finset.range d, (x + (i : R))

/-- Computable product of consecutive integers `∏_{k = lo}^{hi} k` over `ℚ` (empty product = 1). -/
def intProd (lo hi : ℤ) : ℚ :=
  ∏ i ∈ Finset.range (hi - lo + 1).toNat, ((lo + (i : ℤ) : ℤ) : ℚ)

lemma intProd_eq_Icc (lo hi : ℤ) :
    intProd lo hi = ∏ k ∈ Finset.Icc lo hi, (k : ℚ) := by
  unfold intProd
  refine Finset.prod_bij (fun i _ => lo + (i : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi'
    simp only [Finset.mem_range] at hi'
    simp only [Finset.mem_Icc]
    omega
  · intro i1 _ i2 _ h
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨(k - lo).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro i _
    rfl

@[simp] lemma descFact_zero {R : Type*} [CommRing R] (x : R) : descFact x 0 = 1 := by
  simp [descFact]

lemma descFact_succ {R : Type*} [CommRing R] (x : R) (d : ℕ) :
    descFact x (d + 1) = descFact x d * (x - (d : R)) := by
  simp [descFact, Finset.prod_range_succ]

lemma descFact_succ' {R : Type*} [CommRing R] (x : R) (d : ℕ) :
    descFact x (d + 1) = x * descFact (x - 1) d := by
  simp only [descFact, Finset.prod_range_succ']
  simp only [Nat.cast_zero, sub_zero, mul_comm x]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  push_cast
  ring

@[simp] lemma ascFact_zero {R : Type*} [CommRing R] (x : R) : ascFact x 0 = 1 := by
  simp [ascFact]

lemma ascFact_succ {R : Type*} [CommRing R] (x : R) (d : ℕ) :
    ascFact x (d + 1) = ascFact x d * (x + (d : R)) := by
  simp [ascFact, Finset.prod_range_succ]

lemma ascFact_succ' {R : Type*} [CommRing R] (x : R) (d : ℕ) :
    ascFact x (d + 1) = x * ascFact (x + 1) d := by
  simp only [ascFact, Finset.prod_range_succ']
  simp only [Nat.cast_zero, add_zero, mul_comm x]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  push_cast
  ring

lemma descFact_eval (p : Polynomial ℚ) (d : ℕ) (a : ℚ) :
    (descFact p d).eval a = descFact (p.eval a) d := by
  simp [descFact, Polynomial.eval_prod]

lemma ascFact_eval (p : Polynomial ℚ) (d : ℕ) (a : ℚ) :
    (ascFact p d).eval a = ascFact (p.eval a) d := by
  simp [ascFact, Polynomial.eval_prod]

lemma descFact_eq_intProd (n : ℤ) (d : ℕ) :
    descFact (n : ℚ) d = intProd (n - d + 1) n := by
  rw [intProd_eq_Icc]
  induction d with
  | zero =>
    simp [descFact]
  | succ d ih =>
    rw [descFact_succ, ih]
    have hlo : n - ↑(d + 1) + 1 = (n - ↑d + 1) - 1 := by omega
    rw [hlo]
    have hsplit : Finset.Icc (n - ↑d + 1 - 1) n =
        insert (n - ↑d) (Finset.Icc (n - ↑d + 1) n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem : (n - ↑d) ∉ Finset.Icc (n - ↑d + 1) n := by
      simp
    rw [hsplit, Finset.prod_insert hmem, mul_comm]
    push_cast
    ring

lemma descFact_nat_add (n m : ℕ) :
    descFact ((n + m : ℕ) : ℚ) m = ((n + m).factorial : ℚ) / (n.factorial : ℚ) := by
  induction m with
  | zero =>
    simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  | succ m ih =>
    rw [Nat.add_succ, descFact_succ']
    have hsub : ((n + m + 1 : ℕ) : ℚ) - 1 = ((n + m : ℕ) : ℚ) := by push_cast; ring
    rw [hsub, ih, Nat.factorial_succ]
    push_cast; ring

lemma Ring_choose_eq_descFact_div (r : ℚ) (n : ℕ) :
    Ring.choose r n = descFact r n / (n.factorial : ℚ) := by
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_div_iff hfac, mul_comm]
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r n
  rw [nsmul_eq_mul] at h1
  rw [← h1]
  clear h1 hfac
  induction n with
  | zero => simp [descFact]
  | succ n ih =>
    rw [descPochhammer_succ_right, descFact_succ, Polynomial.smeval_mul, ih]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]

/-- Polynomial `X_1(a, j)` from eq. (5.3) of `arXiv:2611.26570v1`. -/
def X1 (a j : ℚ) : ℚ :=
  -12 * a ^ 3 - 6 * a ^ 2 * (4 * j - 3) - 2 * a * (12 * j ^ 2 - 10 * j - 1) -
    2 * (3 * j + 2) * (2 * j - 1) * (j - 1)

/-- Coefficients `(x_0, x_1, x_2, x_3)` of `X_1(a, j)` in increasing powers of `j`. -/
def xCoeff (a : ℚ) : Fin 4 → ℚ
  | ⟨0, _⟩ => -12 * a ^ 3 + 18 * a ^ 2 + 2 * a - 4
  | ⟨1, _⟩ => -24 * a ^ 2 + 20 * a + 6
  | ⟨2, _⟩ => 10 - 24 * a
  | ⟨3, _⟩ => -12

lemma X1_eq_sum_xCoeff (a j : ℚ) :
    X1 a j = ∑ i : Fin 4, xCoeff a i * j ^ (i : ℕ) := by
  simp [Fin.sum_univ_four, xCoeff, X1]
  ring

lemma X1_neg_one (a : ℚ) : X1 a (-1) = -6 * (a - 2) * (a - 1) * (2 * a - 1) := by
  simp [X1]
  ring

/-- Verbatim half-plane inverse-Kasteleyn kernel `H_∞(a, b)` for `a > b ≥ 1`,
eq. (5.28) of `arXiv:2611.26570v1`. -/
def H_inf_gt (a b : ℕ) : ℚ :=
  let Q : ℚ :=
    (-1 : ℚ) ^ (a - 1) * ((3 * (a : ℚ) - 1) * (3 * (b : ℚ) - 1) * ((a : ℚ) - b)) /
      (2 * ((a + b).factorial : ℚ)) * ((4 : ℚ) ^ (a - 1))⁻¹
  let lead : ℚ := ((a : ℚ) + 1) * intProd ((a : ℤ) - 2 * b + 2) (2 * a - b - 2)
  let sumPart : ℚ :=
    ∑ j ∈ Finset.Icc 1 (b - 1),
      (-1 : ℚ) ^ (j + 1) * (catalan (a - 1) : ℚ) * (j : ℚ) *
        ((2 * a - b - 2).factorial : ℚ) * ((a + j - 2).factorial : ℚ) * ((2 * j).factorial : ℚ) /
        (4 * ((j + 1).factorial : ℚ) * ((2 * a - j - 2).factorial : ℚ) * (j.factorial : ℚ) *
          (2 * (j : ℚ) - 1)) *
        (X1 a j / 4) * ((4 : ℚ) ^ (j - 1))⁻¹ *
        intProd ((a : ℤ) - 2 * b + 2) ((a : ℤ) - 2 * j - 1)
  Q * (lead + sumPart)

/-- Antisymmetric half-plane kernel `H_∞(a, b)` for all `a, b : ℕ`. -/
def H_inf (a b : ℕ) : ℚ :=
  if b < a then H_inf_gt a b
  else if a < b then -H_inf_gt b a
  else 0

lemma H_inf_antisymm (a b : ℕ) : H_inf a b = -H_inf b a := by
  unfold H_inf
  by_cases h1 : b < a
  · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h1, neg_neg]
  · by_cases h2 : a < b
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1, neg_zero]

lemma H_inf_diag (a : ℕ) : H_inf a a = 0 := by
  simp [H_inf]

/-- Scaled kernel `K(a, b) = 2^{2a + 2b - 2} H_∞(a, b)` (Theorem 1 / Conjecture 6.1). -/
def K (a b : ℕ) : ℚ :=
  (2 : ℚ) ^ (2 * a + 2 * b - 2) * H_inf a b

/-- Forward Catalan-shift basis rational function `F_k(a)` from eq. (11). -/
def F_basis (k : ℕ) (a : ℚ) : ℚ :=
  (2 : ℚ) ^ k * (∏ i ∈ Finset.Icc 1 k, (2 * a + 2 * (i : ℚ) - 3)) /
    (∏ i ∈ Finset.Icc 1 k, (a + (i : ℚ)))

/-- Backward Catalan-shift basis rational function `G_k(a)` from eq. (11). -/
def G_basis (k : ℕ) (a : ℚ) : ℚ :=
  (8 : ℚ) ^ k * (∏ i ∈ Finset.Icc 1 k, (a + 1 - (i : ℚ))) /
    (∏ i ∈ Finset.Icc 1 k, (2 * a - 2 * (i : ℚ) - 1))

noncomputable section PolyDefs

/-- `X_1(a, j)` viewed as a polynomial in `a` for fixed `j`. -/
def X1_poly (j : ℚ) : Polynomial ℚ :=
  C (-12) * X ^ 3 - C (6 * (4 * j - 3)) * X ^ 2 - C (2 * (12 * j ^ 2 - 10 * j - 1)) * X -
    C (2 * (3 * j + 2) * (2 * j - 1) * (j - 1))

lemma X1_poly_eval (j a : ℚ) : (X1_poly j).eval a = X1 a j := by
  simp [X1_poly, X1]
  ring

/-- Denominator polynomial `D_b(a) = ∏_{s=0}^b (a + s) * ∏_{m=2}^{b+1} (2a - m)`. -/
def D_poly (b : ℕ) : Polynomial ℚ :=
  (∏ s ∈ Finset.range (b + 1), (X + C (s : ℚ))) *
    (∏ m ∈ Finset.Icc 2 (b + 1), (C 2 * X - C (m : ℚ)))

/-- Numerator polynomial `P_b(a)` from eq. (2) of `DYADIC-KERNEL.md`. -/
def P_poly (b : ℕ) : Polynomial ℚ :=
  C (3 * (2 : ℚ) ^ (2 * b - 1)) * X * (X + 1) * descFact (X - 1) (2 * b - 2) +
    ∑ j ∈ Finset.Icc 1 (b - 1),
      C ((-1 : ℚ) ^ (j + 1) * (4 : ℚ) ^ (b - j - 1) *
          ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 2) *
        X1_poly j *
        descFact (X - C (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) *
        (∏ s ∈ Finset.range (j - 1), (X + C (s : ℚ))) *
        (∏ m ∈ Finset.Icc 2 (j + 1), (C 2 * X - C (m : ℚ)))

/-- Rational function `R_b(a)` from eq. (1) of `DYADIC-KERNEL.md`. -/
def R_func (b : ℕ) (a : ℚ) : ℚ :=
  (3 * a - 1) * (3 * (b : ℚ) - 1) * (a - b) * (P_poly b).eval a /
    (3 * (D_poly b).eval a)

end PolyDefs

/-! ### Elementary Catalan identities -/

lemma catalan_eq_factorial (n : ℕ) :
    (catalan n : ℚ) = ((2 * n).factorial : ℚ) / (((n + 1).factorial : ℚ) * (n.factorial : ℚ)) := by
  have h1 : ((n + 1 : ℕ) : ℚ) * (catalan n : ℚ) = ((Nat.centralBinom n : ℕ) : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have h2 : (Nat.centralBinom n : ℚ) * ((n.factorial : ℚ) * (n.factorial : ℚ)) =
      ((2 * n).factorial : ℚ) := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hc
    change (Nat.choose (2 * n) n : ℚ) * ((n.factorial : ℚ) * (n.factorial : ℚ)) = _
    have hc' : (Nat.choose (2 * n) n : ℚ) * (n.factorial : ℚ) * (n.factorial : ℚ) =
        ((2 * n).factorial : ℚ) := by exact_mod_cast hc
    linarith
  have hfac : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ n
  have hne1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne2 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hfac, eq_div_iff (by positivity)]
  calc
    (catalan n : ℚ) * (↑(n + 1) * ↑n.factorial * ↑n.factorial)
        = (↑(n + 1) * (catalan n : ℚ)) * (↑n.factorial * ↑n.factorial) := by ring
    _ = (Nat.centralBinom n : ℚ) * (↑n.factorial * ↑n.factorial) := by rw [h1]
    _ = ((2 * n).factorial : ℚ) := h2

lemma catalan_succ_ratio (n : ℕ) :
    ((n + 2 : ℕ) : ℚ) * (catalan (n + 1) : ℚ) = 2 * (2 * (n : ℚ) + 1) * (catalan n : ℚ) := by
  have h1 : ((n + 2 : ℕ) : ℚ) * (catalan (n + 1) : ℚ) = (Nat.centralBinom (n + 1) : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 : ((n + 1 : ℕ) : ℚ) * (catalan n : ℚ) = (Nat.centralBinom n : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have h3 : ((n + 1 : ℕ) : ℚ) * (Nat.centralBinom (n + 1) : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) := by
    have hnat := Nat.succ_mul_centralBinom_succ n
    have hq : ((n + 1 : ℕ) : ℚ) * (Nat.centralBinom (n + 1) : ℚ) =
        ((2 * (2 * n + 1) : ℕ) : ℚ) * (Nat.centralBinom n : ℚ) := by
      exact_mod_cast hnat
    push_cast at hq ⊢
    linarith
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  rw [h1, h3, ← h2]
  ring

lemma catalan_linear_comb (j : ℕ) (hj : 1 ≤ j) :
    (j : ℚ) * (catalan j : ℚ) / (2 * (j : ℚ) - 1) =
      ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hr := catalan_succ_ratio m
  have hne : 2 * ((m + 1 : ℕ) : ℚ) - 1 ≠ 0 := by
    push_cast; linarith
  rw [div_eq_div_iff hne (by norm_num : (3 : ℚ) ≠ 0)]
  change ((m + 1 : ℕ) : ℚ) * (catalan (m + 1) : ℚ) * 3 =
    ((catalan (m + 1) : ℚ) + 2 * (catalan m : ℚ)) * (2 * ((m + 1 : ℕ) : ℚ) - 1)
  push_cast at hr ⊢
  linarith

lemma catalan_mul_F_basis (a k : ℕ) (ha : 1 ≤ a) :
    (catalan (a - 1) : ℚ) * F_basis k a = (catalan (a + k - 1) : ℚ) := by
  induction k with
  | zero =>
    unfold F_basis
    simp
  | succ k ih =>
    unfold F_basis at ih ⊢
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (k + 1) ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.prod_insert hnot, Finset.prod_insert hnot, pow_succ]
    have hstep :
        (catalan (a - 1) : ℚ) *
          ((2 : ℚ) ^ k * 2 *
              ((2 * (a : ℚ) + 2 * ((k + 1 : ℕ) : ℚ) - 3) *
                ∏ x ∈ Finset.Icc 1 k, (2 * (a : ℚ) + 2 * (x : ℚ) - 3)) /
            (((a : ℚ) + ((k + 1 : ℕ) : ℚ)) * ∏ x ∈ Finset.Icc 1 k, ((a : ℚ) + (x : ℚ)))) =
        ((catalan (a - 1) : ℚ) *
          ((2 : ℚ) ^ k * (∏ x ∈ Finset.Icc 1 k, (2 * (a : ℚ) + 2 * (x : ℚ) - 3)) /
            ∏ x ∈ Finset.Icc 1 k, ((a : ℚ) + (x : ℚ)))) *
          (2 * (2 * (a : ℚ) + 2 * ((k + 1 : ℕ) : ℚ) - 3) / ((a : ℚ) + ((k + 1 : ℕ) : ℚ))) := by
      have h1 : (a : ℚ) + ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have h2 : ∏ x ∈ Finset.Icc 1 k, ((a : ℚ) + (x : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun x _ => by positivity
      field_simp [h1, h2]
    rw [hstep, ih]
    have hr := catalan_succ_ratio (a + k - 1)
    have hidx1 : a + k - 1 + 1 = a + (k + 1) - 1 := by omega
    have hidx2 : ((a + k - 1 + 2 : ℕ) : ℚ) = (a : ℚ) + ((k + 1 : ℕ) : ℚ) := by
      have : a + k - 1 + 2 = a + (k + 1) := by omega
      exact_mod_cast this
    have hidx3 : 2 * ((a + k - 1 : ℕ) : ℚ) + 1 = 2 * (a : ℚ) + 2 * ((k + 1 : ℕ) : ℚ) - 3 := by
      have hsub : ((a + k - 1 : ℕ) : ℚ) = (a : ℚ) + (k : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub]; push_cast; ring
    rw [hidx1, hidx2, hidx3] at hr
    have hden : (a : ℚ) + ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [mul_div_assoc', div_eq_iff hden, mul_comm (catalan (a + (k + 1) - 1) : ℚ)]
    linarith

lemma catalan_mul_G_basis (a k : ℕ) (hak : k < a) :
    (catalan (a - 1) : ℚ) * G_basis k a = (16 : ℚ) ^ k * (catalan (a - k - 1) : ℚ) := by
  induction k with
  | zero =>
    unfold G_basis
    simp
  | succ k ih =>
    have hak' : k < a := by omega
    specialize ih hak'
    unfold G_basis at ih ⊢
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (k + 1) ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.prod_insert hnot, Finset.prod_insert hnot, pow_succ]
    have hden : 2 * (a : ℚ) - 2 * ((k + 1 : ℕ) : ℚ) - 1 ≠ 0 := by
      have hlt : ((k + 1 + 1 : ℕ) : ℚ) ≤ (a : ℚ) := by exact_mod_cast (show k + 1 + 1 ≤ a by omega)
      push_cast at hlt ⊢; linarith
    have hden_prod : ∏ x ∈ Finset.Icc 1 k, (2 * (a : ℚ) - 2 * (x : ℚ) - 1) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
      simp only [Finset.mem_Icc] at hx
      have hlt : ((x + 1 : ℕ) : ℚ) ≤ (a : ℚ) := by exact_mod_cast (show x + 1 ≤ a by omega)
      push_cast at hlt ⊢; linarith
    have hstep :
        (catalan (a - 1) : ℚ) *
          ((8 : ℚ) ^ k * 8 *
              (((a : ℚ) + 1 - ((k + 1 : ℕ) : ℚ)) *
                ∏ x ∈ Finset.Icc 1 k, ((a : ℚ) + 1 - (x : ℚ))) /
            ((2 * (a : ℚ) - 2 * ((k + 1 : ℕ) : ℚ) - 1) *
              ∏ x ∈ Finset.Icc 1 k, (2 * (a : ℚ) - 2 * (x : ℚ) - 1))) =
        ((catalan (a - 1) : ℚ) *
          ((8 : ℚ) ^ k * (∏ x ∈ Finset.Icc 1 k, ((a : ℚ) + 1 - (x : ℚ))) /
            ∏ x ∈ Finset.Icc 1 k, (2 * (a : ℚ) - 2 * (x : ℚ) - 1))) *
          (8 * ((a : ℚ) + 1 - ((k + 1 : ℕ) : ℚ)) / (2 * (a : ℚ) - 2 * ((k + 1 : ℕ) : ℚ) - 1)) := by
      field_simp [hden, hden_prod]
    rw [hstep, ih]
    have hr := catalan_succ_ratio (a - (k + 1) - 1)
    have hidx1 : a - (k + 1) - 1 + 1 = a - k - 1 := by omega
    have hidx2 : ((a - (k + 1) - 1 + 2 : ℕ) : ℚ) = (a : ℚ) + 1 - ((k + 1 : ℕ) : ℚ) := by
      have : a - (k + 1) - 1 + 2 = a - k := by omega
      rw [this, Nat.cast_sub (by omega)]
      push_cast; ring
    have hidx3 : 2 * ((a - (k + 1) - 1 : ℕ) : ℚ) + 1 =
        2 * (a : ℚ) - 2 * ((k + 1 : ℕ) : ℚ) - 1 := by
      have hsub : ((a - (k + 1) - 1 : ℕ) : ℚ) = (a : ℚ) - ((k + 1 : ℕ) : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hsub]; ring
    rw [hidx1, hidx2, hidx3] at hr
    rw [pow_succ, mul_assoc, mul_div_assoc', ← mul_div_assoc, eq_comm, eq_div_iff hden]
    calc
      (16 : ℚ) ^ k * 16 * (catalan (a - (k + 1) - 1) : ℚ) *
          (2 * (a : ℚ) - 2 * ((k + 1 : ℕ) : ℚ) - 1)
          = (16 : ℚ) ^ k * 8 *
            (2 * (2 * (a : ℚ) - 2 * ((k + 1 : ℕ) : ℚ) - 1) *
              (catalan (a - (k + 1) - 1) : ℚ)) := by ring
      _ = (16 : ℚ) ^ k * 8 * (((a : ℚ) + 1 - ((k + 1 : ℕ) : ℚ)) * (catalan (a - k - 1) : ℚ)) := by
            rw [← hr]
      _ = (16 : ℚ) ^ k * ((catalan (a - k - 1) : ℚ) * (8 * ((a : ℚ) + 1 - ((k + 1 : ℕ) : ℚ)))) := by
            ring

/-! ### Exact bridge from verbatim eq. (5.28) (`K`) to eqs. (1)–(2) (`R_func`) -/

private lemma prod_add_eq_factorial_div (a m : ℕ) (ha : 1 ≤ a) :
    ∏ s ∈ Finset.range m, ((a : ℚ) + (s : ℚ)) =
      ((a + m - 1).factorial : ℚ) / ((a - 1).factorial : ℚ) := by
  induction m with
  | zero =>
    simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a - 1))]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : a + (m + 1) - 1 = (a + m - 1) + 1 := by omega
    rw [h1, Nat.factorial_succ]
    have h2 : ((a + m - 1 : ℕ) : ℚ) + 1 = (a : ℚ) + (m : ℚ) := by
      have : (a + m - 1) + 1 = a + m := by omega
      exact_mod_cast this
    push_cast
    rw [h2]
    ring

private lemma prod_two_sub_eq_factorial_div (a k : ℕ) (hk : k + 1 ≤ 2 * a - 1) :
    ∏ m ∈ Finset.Icc 2 (k + 1), (2 * (a : ℚ) - (m : ℚ)) =
      ((2 * a - 2).factorial : ℚ) / ((2 * a - k - 2).factorial : ℚ) := by
  induction k with
  | zero =>
    have hne : ((2 * a - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [hne]
  | succ k ih =>
    have hIcc : Finset.Icc 2 (k + 1 + 1) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (k + 2) ∉ Finset.Icc 2 (k + 1) := by simp
    rw [hIcc, Finset.prod_insert hnot, ih (by omega)]
    have h1 : 2 * a - k - 2 = (2 * a - (k + 1) - 2) + 1 := by omega
    rw [h1, Nat.factorial_succ]
    have h2 : ((2 * a - (k + 1) - 2 : ℕ) : ℚ) + 1 = 2 * (a : ℚ) - ((k : ℚ) + 2) := by
      have h3 : (2 * a - (k + 1) - 2) + 1 = 2 * a - (k + 2) := by omega
      have h4 : (((2 * a - (k + 1) - 2) + 1 : ℕ) : ℚ) = ((2 * a - (k + 2) : ℕ) : ℚ) := by
        exact_mod_cast h3
      rw [Nat.cast_sub (by omega)] at h4
      push_cast at h4 ⊢
      linarith
    have hne : 2 * (a : ℚ) - ((k : ℚ) + 2) ≠ 0 := by
      rw [← h2]; positivity
    push_cast
    rw [h2]
    field_simp [hne]

lemma D_poly_eval_nat (a b : ℕ) (hab : b < a) :
    (D_poly b).eval (a : ℚ) =
      (((a + b).factorial : ℚ) / ((a - 1).factorial : ℚ)) *
      (((2 * a - 2).factorial : ℚ) / ((2 * a - b - 2).factorial : ℚ)) := by
  simp only [D_poly, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [prod_add_eq_factorial_div a (b + 1) (by omega),
    prod_two_sub_eq_factorial_div a b (by omega)]
  have h1 : a + (b + 1) - 1 = a + b := by omega
  rw [h1]

lemma D_poly_eval_nat_ne_zero (a b : ℕ) (hab : b < a) : (D_poly b).eval (a : ℚ) ≠ 0 := by
  rw [D_poly_eval_nat a b hab]
  positivity

/-- Exact identity `K(a, 1) = (-1)^{a-1} C_{a-1} * 2(3a - 1)` for `a ≥ 2` (§6.2). -/
lemma K_col_one (a : ℕ) (ha : 2 ≤ a) :
    K a 1 = (-1 : ℚ) ^ (a - 1) * (catalan (a - 1) : ℚ) * (2 * (3 * (a : ℚ) - 1)) := by
  unfold K H_inf
  rw [ite_eq_left (by omega : 1 < a)]
  unfold H_inf_gt
  have hempty : Finset.Icc 1 (1 - 1) = ∅ := by decide
  simp only [hempty, Finset.sum_empty, add_zero, Nat.cast_one]
  have hprod : intProd ((a : ℤ) - 2 * 1 + 2) (2 * (a : ℤ) - 1 - 2) =
      ((2 * a - 3).factorial : ℚ) / ((a - 1).factorial : ℚ) := by
    have hlo : (a : ℤ) - 2 * 1 + 2 = (a : ℤ) := by omega
    have hhi : 2 * (a : ℤ) - 1 - 2 = ((2 * a - 3 : ℕ) : ℤ) := by omega
    rw [hlo, hhi]
    have hdesc := descFact_eq_intProd ((2 * a - 3 : ℕ) : ℤ) (a - 2)
    have hlo' : ((2 * a - 3 : ℕ) : ℤ) - ↑(a - 2) + 1 = (a : ℤ) := by omega
    rw [hlo'] at hdesc
    rw [← hdesc]
    have hcast : ((((2 * a - 3 : ℕ) : ℤ)) : ℚ) = ((2 * a - 3 : ℕ) : ℚ) := by norm_cast
    rw [hcast]
    have heq : 2 * a - 3 = (a - 1) + (a - 2) := by omega
    rw [heq, descFact_nat_add (a - 1) (a - 2)]
  rw [hprod, catalan_eq_factorial (a - 1)]
  have h2a2 : 2 * (a - 1) = (2 * a - 3) + 1 := by omega
  have ha1 : a - 1 + 1 = a := by omega
  have ha_fac : a.factorial = a * (a - 1).factorial := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, Nat.factorial_succ]
    rw [ha1]
  rw [h2a2, ha1, Nat.factorial_succ (2 * a - 3), Nat.factorial_succ a, ha_fac]
  have hpow : (2 : ℚ) ^ (2 * a) * ((4 : ℚ) ^ (a - 1))⁻¹ = 4 := by
    have h4 : (4 : ℚ) ^ (a - 1) = (2 : ℚ) ^ (2 * a - 2) := by
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
      congr 1; omega
    rw [h4, show 2 * a = (2 * a - 2) + 2 by omega, pow_add]
    have hne : (2 : ℚ) ^ (2 * a - 2) ≠ 0 := by positivity
    field_simp [hne]; norm_num
  have hne1 : ((a - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hne3 : (a : ℚ) + 1 ≠ 0 := by positivity
  have h2a3_cast : ((2 * a - 3 : ℕ) : ℚ) + 1 = 2 * ((a : ℚ) - 1) := by
    have : (2 * a - 3) + 1 = 2 * a - 2 := by omega
    have hq : (((2 * a - 3) + 1 : ℕ) : ℚ) = ((2 * a - 2 : ℕ) : ℚ) := by exact_mod_cast this
    rw [Nat.cast_sub (by omega)] at hq
    push_cast at hq ⊢; linarith
  have h2a_exp : 2 * a + 2 * 1 - 2 = 2 * a := by omega
  rw [h2a_exp]
  push_cast
  rw [h2a3_cast]
  have hfact_lhs : (2 : ℚ) ^ (2 * a) *
      ((-1 : ℚ) ^ (a - 1) * ((3 * (a : ℚ) - 1) * (3 * 1 - 1) * ((a : ℚ) - 1)) /
        (2 * (((a : ℚ) + 1) * ((a : ℚ) * ((a - 1).factorial : ℚ)))) *
        ((4 : ℚ) ^ (a - 1))⁻¹ *
        (((a : ℚ) + 1) * (((2 * a - 3).factorial : ℚ) / ((a - 1).factorial : ℚ)))) =
      ((2 : ℚ) ^ (2 * a) * ((4 : ℚ) ^ (a - 1))⁻¹) *
        ((-1 : ℚ) ^ (a - 1) * ((3 * (a : ℚ) - 1) * (3 * 1 - 1) * ((a : ℚ) - 1)) *
          ((a : ℚ) + 1) * ((2 * a - 3).factorial : ℚ) /
          (2 * (((a : ℚ) + 1) * ((a : ℚ) * ((a - 1).factorial : ℚ))) *
            ((a - 1).factorial : ℚ))) := by
    field_simp [hne1, hne2, hne3]
  rw [hfact_lhs, hpow]
  field_simp [hne1, hne2, hne3]
  ring

/-- Exact bridge identity `K(a, b) = (-1)^{a-1} C_{a-1} R_b(a)` for all `2 ≤ b < a`. -/
lemma K_eq_catalan_mul_R (a b : ℕ) (hb : 2 ≤ b) (hab : b < a) :
    K a b = (-1 : ℚ) ^ (a - 1) * (catalan (a - 1) : ℚ) * R_func b a := by
  unfold K H_inf
  rw [ite_eq_left hab]
  unfold H_inf_gt R_func
  have hD := D_poly_eval_nat a b hab
  have hDne : (D_poly b).eval (a : ℚ) ≠ 0 := D_poly_eval_nat_ne_zero a b hab
  have hpow : (2 : ℚ) ^ (2 * a + 2 * b - 2) * ((4 : ℚ) ^ (a - 1))⁻¹ = (2 : ℚ) ^ (2 * b) := by
    have h4 : (4 : ℚ) ^ (a - 1) = (2 : ℚ) ^ (2 * a - 2) := by
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
      congr 1; omega
    rw [h4, show 2 * a + 2 * b - 2 = (2 * a - 2) + 2 * b by omega, pow_add]
    have hne : (2 : ℚ) ^ (2 * a - 2) ≠ 0 := by positivity
    field_simp [hne]
  have hPeval : (P_poly b).eval (a : ℚ) =
      3 * (2 : ℚ) ^ (2 * b - 1) * (a : ℚ) * ((a : ℚ) + 1) * descFact ((a : ℚ) - 1) (2 * b - 2) +
      ∑ j ∈ Finset.Icc 1 (b - 1),
        (-1 : ℚ) ^ (j + 1) * (4 : ℚ) ^ (b - j - 1) *
          ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 2 *
          X1 a j *
          descFact ((a : ℚ) - (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) *
          (∏ s ∈ Finset.range (j - 1), ((a : ℚ) + (s : ℚ))) *
          (∏ m ∈ Finset.Icc 2 (j + 1), (2 * (a : ℚ) - (m : ℚ))) := by
    simp only [P_poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_finsetSum, Polynomial.eval_prod,
      Polynomial.eval_sub, X1_poly_eval, descFact_eval]
  have hlead :
      (2 : ℚ) ^ (2 * b) / (2 * ((a + b).factorial : ℚ)) *
        (((a : ℚ) + 1) * intProd ((a : ℤ) - 2 * b + 2) (2 * a - b - 2)) =
      (catalan (a - 1) : ℚ) *
        (3 * (2 : ℚ) ^ (2 * b - 1) * (a : ℚ) * ((a : ℚ) + 1) *
          descFact ((a : ℚ) - 1) (2 * b - 2)) / (3 * (D_poly b).eval (a : ℚ)) := by
    have hsplit_int : intProd ((a : ℤ) - 2 * b + 2) (2 * a - b - 2) =
        descFact ((a : ℚ) - 1) (2 * b - 2) *
          (((2 * a - b - 2).factorial : ℚ) / ((a - 1).factorial : ℚ)) := by
      have hdesc := descFact_eq_intProd ((a : ℤ) - 1) (2 * b - 2)
      have hlo1 : (a : ℤ) - 1 - ↑(2 * b - 2) + 1 = (a : ℤ) - 2 * b + 2 := by omega
      rw [hlo1] at hdesc
      have hhi2 : intProd (a : ℤ) (2 * a - b - 2) =
          ((2 * a - b - 2).factorial : ℚ) / ((a - 1).factorial : ℚ) := by
        have hhi_eq : 2 * (a : ℤ) - (b : ℤ) - 2 = ((2 * a - b - 2 : ℕ) : ℤ) := by omega
        rw [hhi_eq]
        have hdesc2 := descFact_eq_intProd ((2 * a - b - 2 : ℕ) : ℤ) (a - b - 1)
        have hlo2 : ((2 * a - b - 2 : ℕ) : ℤ) - ↑(a - b - 1) + 1 = (a : ℤ) := by omega
        rw [hlo2] at hdesc2
        rw [← hdesc2]
        have hcast : ((((2 * a - b - 2 : ℕ) : ℤ)) : ℚ) = ((2 * a - b - 2 : ℕ) : ℚ) := by norm_cast
        rw [hcast]
        have heq2 : 2 * a - b - 2 = (a - 1) + (a - b - 1) := by omega
        rw [heq2, descFact_nat_add (a - 1) (a - b - 1)]
      have hcomb : intProd ((a : ℤ) - 2 * b + 2) (2 * a - b - 2) =
          intProd ((a : ℤ) - 2 * b + 2) ((a : ℤ) - 1) * intProd (a : ℤ) (2 * a - b - 2) := by
        rw [intProd_eq_Icc, intProd_eq_Icc, intProd_eq_Icc, ← Finset.prod_union]
        · congr 1
          ext k
          simp only [Finset.mem_Icc, Finset.mem_union]
          omega
        · rw [Finset.disjoint_left]
          intro k hk1 hk2
          simp only [Finset.mem_Icc] at hk1 hk2
          omega
      rw [hcomb, ← hdesc, hhi2]
      push_cast; ring
    rw [hsplit_int, hD, catalan_eq_factorial (a - 1)]
    have h2a2 : 2 * (a - 1) = 2 * a - 2 := by omega
    have ha1 : a - 1 + 1 = a := by omega
    have ha_fac : a.factorial = a * (a - 1).factorial := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, Nat.factorial_succ]
      rw [ha1]
    rw [h2a2, ha1, ha_fac]
    have h2b : (2 : ℚ) ^ (2 * b) = 2 * (2 : ℚ) ^ (2 * b - 1) := by
      conv_lhs => rw [show 2 * b = (2 * b - 1) + 1 by omega, pow_succ]
      ring
    rw [h2b]
    have hne1 : ((a - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((a + b).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : ((2 * a - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne4 : ((2 * a - b - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne5 : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    push_cast
    field_simp [hne1, hne2, hne3, hne4, hne5]
  have hsum_term : ∀ j ∈ Finset.Icc 1 (b - 1),
      (2 : ℚ) ^ (2 * b) / (2 * ((a + b).factorial : ℚ)) *
        ((-1 : ℚ) ^ (j + 1) * (catalan (a - 1) : ℚ) * (j : ℚ) *
          ((2 * a - b - 2).factorial : ℚ) * ((a + j - 2).factorial : ℚ) * ((2 * j).factorial : ℚ) /
          (4 * ((j + 1).factorial : ℚ) * ((2 * a - j - 2).factorial : ℚ) * (j.factorial : ℚ) *
            (2 * (j : ℚ) - 1)) *
          (X1 a j / 4) * ((4 : ℚ) ^ (j - 1))⁻¹ *
          intProd ((a : ℤ) - 2 * b + 2) ((a : ℤ) - 2 * j - 1)) =
      (catalan (a - 1) : ℚ) *
        ((-1 : ℚ) ^ (j + 1) * (4 : ℚ) ^ (b - j - 1) *
          ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 2 *
          X1 a j *
          descFact ((a : ℚ) - (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) *
          (∏ s ∈ Finset.range (j - 1), ((a : ℚ) + (s : ℚ))) *
          (∏ m ∈ Finset.Icc 2 (j + 1), (2 * (a : ℚ) - (m : ℚ)))) /
        (3 * (D_poly b).eval (a : ℚ)) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hdesc := descFact_eq_intProd ((a : ℤ) - 2 * j - 1) (2 * b - 2 * j - 2)
    have hlo : (a : ℤ) - 2 * j - 1 - ↑(2 * b - 2 * j - 2) + 1 = (a : ℤ) - 2 * b + 2 := by omega
    rw [hlo] at hdesc
    have hdesc' : descFact ((a : ℚ) - (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) =
        intProd ((a : ℤ) - 2 * b + 2) ((a : ℤ) - 2 * j - 1) := by
      rw [← hdesc]
      congr 1
      push_cast; ring
    rw [hdesc', prod_add_eq_factorial_div a (j - 1) (by omega),
      prod_two_sub_eq_factorial_div a j (by omega), hD]
    have haj : a + (j - 1) - 1 = a + j - 2 := by omega
    rw [haj]
    have hcat_j := catalan_eq_factorial j
    have hlin_j := catalan_linear_comb j hj.1
    have hpow_j : (2 : ℚ) ^ (2 * b) * ((4 : ℚ) ^ (j - 1))⁻¹ / 32 = (4 : ℚ) ^ (b - j - 1) / 2 := by
      have h24 : (2 : ℚ) ^ (2 * b) = (4 : ℚ) ^ b := by
        rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h24]
      conv_lhs => rw [show b = (b - j - 1) + (j - 1) + 2 by omega, pow_add, pow_add]
      have hne : (4 : ℚ) ^ (j - 1) ≠ 0 := by positivity
      field_simp [hne]; norm_num
    have hne1 : ((a - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((a + b).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : ((2 * a - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne4 : ((2 * a - b - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne5 : ((2 * a - j - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne6 : ((j + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne7 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne8 : 2 * (j : ℚ) - 1 ≠ 0 := by
      have : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj.1
      linarith
    have hne9 : (4 : ℚ) ^ (j - 1) ≠ 0 := by positivity
    have hcj : (j : ℚ) * ((2 * j).factorial : ℚ) /
        (((j + 1).factorial : ℚ) * (j.factorial : ℚ) * (2 * (j : ℚ) - 1)) =
        ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 3 := by
      rw [← hlin_j, hcat_j]
      field_simp [hne6, hne7, hne8]
    calc
      (2 : ℚ) ^ (2 * b) / (2 * ↑(a + b).factorial) *
          ((-1) ^ (j + 1) * ↑(catalan (a - 1)) * ↑j * ↑(2 * a - b - 2).factorial *
              ↑(a + j - 2).factorial * ↑(2 * j).factorial /
            (4 * ↑(j + 1).factorial * ↑(2 * a - j - 2).factorial * ↑j.factorial * (2 * ↑j - 1)) *
            (X1 ↑a ↑j / 4) * ((4 : ℚ) ^ (j - 1))⁻¹ *
            intProd (↑a - 2 * ↑b + 2) (↑a - 2 * ↑j - 1))
          = ((2 : ℚ) ^ (2 * b) * ((4 : ℚ) ^ (j - 1))⁻¹ / 32) *
            ((j : ℚ) * ↑(2 * j).factorial / (↑(j + 1).factorial * ↑j.factorial * (2 * ↑j - 1))) *
            ((-1) ^ (j + 1) * ↑(catalan (a - 1)) * X1 ↑a ↑j *
              intProd (↑a - 2 * ↑b + 2) (↑a - 2 * ↑j - 1) *
              ↑(2 * a - b - 2).factorial * ↑(a + j - 2).factorial /
              (↑(a + b).factorial * ↑(2 * a - j - 2).factorial)) := by
            field_simp [hne2, hne5, hne6, hne7, hne8, hne9]; ring
      _ = ((4 : ℚ) ^ (b - j - 1) / 2) *
          (((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 3) *
          ((-1) ^ (j + 1) * ↑(catalan (a - 1)) * X1 ↑a ↑j *
            intProd (↑a - 2 * ↑b + 2) (↑a - 2 * ↑j - 1) *
            ↑(2 * a - b - 2).factorial * ↑(a + j - 2).factorial /
            (↑(a + b).factorial * ↑(2 * a - j - 2).factorial)) := by
            rw [hpow_j, hcj]
      _ = ↑(catalan (a - 1)) *
          ((-1) ^ (j + 1) * 4 ^ (b - j - 1) * (↑(catalan j) + 2 * ↑(catalan (j - 1))) / 2 *
            X1 ↑a ↑j * intProd (↑a - 2 * ↑b + 2) (↑a - 2 * ↑j - 1) *
            (↑(a + j - 2).factorial / ↑(a - 1).factorial) *
            (↑(2 * a - 2).factorial / ↑(2 * a - j - 2).factorial)) /
          (3 * (↑(a + b).factorial / ↑(a - 1).factorial *
            (↑(2 * a - 2).factorial / ↑(2 * a - b - 2).factorial))) := by
            field_simp [hne1, hne2, hne3, hne4, hne5]
  rw [hPeval]
  set pref : ℚ := (-1 : ℚ) ^ (a - 1) * ((3 * (a : ℚ) - 1) * (3 * (b : ℚ) - 1) * ((a : ℚ) - b))
  set leadTerm : ℚ := ((a : ℚ) + 1) * intProd ((a : ℤ) - 2 * b + 2) (2 * a - b - 2)
  set sumTerm : ℚ :=
    ∑ j ∈ Finset.Icc 1 (b - 1),
      (-1 : ℚ) ^ (j + 1) * (catalan (a - 1) : ℚ) * (j : ℚ) *
        ((2 * a - b - 2).factorial : ℚ) * ((a + j - 2).factorial : ℚ) * ((2 * j).factorial : ℚ) /
        (4 * ((j + 1).factorial : ℚ) * ((2 * a - j - 2).factorial : ℚ) * (j.factorial : ℚ) *
          (2 * (j : ℚ) - 1)) *
        (X1 a j / 4) * ((4 : ℚ) ^ (j - 1))⁻¹ *
        intProd ((a : ℤ) - 2 * b + 2) ((a : ℤ) - 2 * j - 1)
  have hfactor :
      (2 : ℚ) ^ (2 * a + 2 * b - 2) *
        (pref / (2 * ((a + b).factorial : ℚ)) * ((4 : ℚ) ^ (a - 1))⁻¹ * (leadTerm + sumTerm)) =
      pref *
        ((2 : ℚ) ^ (2 * b) / (2 * ((a + b).factorial : ℚ)) * leadTerm +
          (2 : ℚ) ^ (2 * b) / (2 * ((a + b).factorial : ℚ)) * sumTerm) := by
    have h1 : (2 : ℚ) ^ (2 * a + 2 * b - 2) *
        (pref / (2 * ((a + b).factorial : ℚ)) * ((4 : ℚ) ^ (a - 1))⁻¹ * (leadTerm + sumTerm)) =
        pref * (((2 : ℚ) ^ (2 * a + 2 * b - 2) * ((4 : ℚ) ^ (a - 1))⁻¹) /
          (2 * ((a + b).factorial : ℚ)) * (leadTerm + sumTerm)) := by ring
    rw [h1, hpow]
    ring
  rw [hfactor]
  dsimp only [leadTerm, sumTerm]
  rw [Finset.mul_sum, hlead, Finset.sum_congr rfl hsum_term]
  rw [← Finset.sum_div, ← Finset.mul_sum, ← add_div, ← mul_add]
  dsimp only [pref]
  ring

/-! ### Catalan parity theorem (mod 2 Segner recurrence) -/

lemma catalan_even_of_even_pos (m : ℕ) (hm : 1 ≤ m) : Even (catalan (2 * m)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, catalan_succ]
  have hsum : ∑ i : Fin (2 * k + 2), catalan i * catalan (2 * k + 1 - i) =
      2 * ∑ i ∈ Finset.range (k + 1), catalan i * catalan (2 * k + 1 - i) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (2 * k + 1 - i))]
    rw [show 2 * k + 2 = (k + 1) + (k + 1) by omega, Finset.sum_range_add]
    have hrev : ∑ i ∈ Finset.range (k + 1),
        catalan (k + 1 + i) * catalan (2 * k + 1 - (k + 1 + i)) =
        ∑ i ∈ Finset.range (k + 1), catalan i * catalan (2 * k + 1 - i) := by
      refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_range] at hi1 hi2; omega
      · intro j hj
        refine ⟨k - j, ?_, ?_⟩
        · simp only [Finset.mem_range] at hj ⊢; omega
        · simp only [Finset.mem_range] at hj; omega
      · intro i hi
        simp only [Finset.mem_range] at hi
        rw [show 2 * k + 1 - (k + 1 + i) = k - i by omega,
          show 2 * k + 1 - (k - i) = k + 1 + i by omega, mul_comm]
    rw [hrev]
    omega
  rw [hsum]
  exact even_two_mul _

lemma catalan_odd_step (m : ℕ) : catalan (2 * m + 1) % 2 = catalan m % 2 := by
  rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (2 * m - i))]
  rw [show (2 * m).succ = (m + 1) + m by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have hrev : ∑ i ∈ Finset.range m, catalan (m + 1 + i) * catalan (2 * m - (m + 1 + i)) =
      ∑ i ∈ Finset.range m, catalan i * catalan (2 * m - i) := by
    refine Finset.sum_bij (fun i _ => m - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
    · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_range] at hi1 hi2; omega
    · intro j hj
      refine ⟨m - 1 - j, ?_, ?_⟩
      · simp only [Finset.mem_range] at hj ⊢; omega
      · simp only [Finset.mem_range] at hj; omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      rw [show 2 * m - (m + 1 + i) = m - 1 - i by omega,
        show 2 * m - (m - 1 - i) = m + 1 + i by omega, mul_comm]
  rw [hrev, show 2 * m - m = m by omega]
  have hring : (∑ x ∈ Finset.range m, catalan x * catalan (2 * m - x)) +
      catalan m * catalan m +
      (∑ x ∈ Finset.range m, catalan x * catalan (2 * m - x)) =
      catalan m * catalan m + 2 * ∑ x ∈ Finset.range m, catalan x * catalan (2 * m - x) := by
    ring
  rw [hring, Nat.add_mul_mod_self_left, Nat.mul_mod]
  have hmod : catalan m % 2 = 0 ∨ catalan m % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  rcases hmod with h | h <;> simp [h]

lemma odd_catalan_iff (n : ℕ) : Odd (catalan n) ↔ ∃ d : ℕ, n = 2 ^ d - 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | n
    · simp only [catalan_zero, odd_one, true_iff]
      exact ⟨0, by norm_num⟩
    · rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm' : n + 1 = 2 * m := by omega
        have hmpos : 1 ≤ m := by omega
        rw [hm']
        constructor
        · intro hodd
          have hev := catalan_even_of_even_pos m hmpos
          exact absurd hev (Nat.not_even_iff_odd.mpr hodd)
        · rintro ⟨d, hd⟩
          rcases d with _ | d
          · omega
          · have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
            omega
      · rw [hm, Nat.odd_iff, catalan_odd_step m, ← Nat.odd_iff, ih m (by omega)]
        constructor
        · rintro ⟨d, hd⟩
          refine ⟨d + 1, ?_⟩
          have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
          rw [pow_succ']
          omega
        · rintro ⟨d, hd⟩
          rcases d with _ | d
          · omega
          · refine ⟨d, ?_⟩
            have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
            rw [pow_succ'] at hd
            omega

/-! ### Exact control checks on `H_inf` -/

lemma H_inf_2_1 : H_inf 2 1 = -5 / 8 := by
  have h1 := K_col_one 2 (by omega)
  unfold K at h1
  norm_num [catalan_one] at h1
  linarith

lemma H_inf_3_2 : H_inf 3 2 = -1 / 4 := by
  have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
  simp only [H_inf, show 2 < 3 by omega, ↓reduceIte, H_inf_gt, hIcc, Finset.sum_singleton,
    intProd, X1, Nat.factorial]
  have hc2 : catalan 2 = 2 := catalan_two
  norm_num [hc2, show (2 : ℤ).toNat = 2 from rfl, Finset.prod_range_succ]

lemma H_inf_4_2 : H_inf 4 2 = 253 / 1024 := by
  have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
  simp only [H_inf, show 2 < 4 by omega, ↓reduceIte, H_inf_gt, hIcc, Finset.sum_singleton,
    intProd, X1, Nat.factorial]
  have hc3 : catalan 3 = 5 := catalan_three
  norm_num [hc3, show (3 : ℤ).toNat = 3 from rfl, Finset.prod_range_succ]

end BerestyckiRomik
