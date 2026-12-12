module

public import SendovGap.Defs

/-!
# Exact Integer Schur-Cohn Stability Criterion and Certified Finite-Degree Witnesses (Part 2)

This module formalizes Section 3 and Part (2) of Theorem 1 of the manuscript:
1. Lemma 3.1 (`lemma_3_1_schur_cohn_step`): exact `ℤ[z]` Schur-Cohn degree-reduction step
   proved from the polynomial Rouche theorem (`rouche_unitDisc_of_degree_le`).
2. Pure-kernel Bareiss-divided integer Schur-Cohn stability checker (`schurCohnBareissCheck`)
   and its soundness theorem (`all_roots_in_unitDisc_of_schurCohn`), using exact integer
   divisibility without `Nat.gcd`, checked purely in the kernel via `decide`.
3. Certified finite-degree witnesses:
   - Part (2a): degree-30 witness `p_30` at `a = 45399/50000`, proving
     `c_30 ≤ 235458217/835523196 < 141/500 < 7600/26477`.
   - Part (2b): degree-9 witness `p_9` at `a = 66597/100000`, proving
     `c_9 ≤ 739995707/2224539591 < 1/3`.
-/

@[expose] public section

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open scoped Polynomial BigOperators
open Polynomial Complex

namespace SendovGap

/-! ## Section 1: Irreducible Real Quadratic Root Distance Lemma -/

/-- If `w : ℂ` satisfies `w^2 - 2 u w + r = 0` with real `u, r` and `u^2 < r`, then
`w.re = u`, `w.im^2 = r - u^2`, `‖w‖^2 = r`, and `‖w - a‖^2 = a^2 - 2 a u + r`. -/
theorem quad_root_props {u r a : ℝ} (hdisc : u ^ 2 < r) {w : ℂ}
    (hw : w ^ 2 - 2 * (u : ℂ) * w + (r : ℂ) = 0) :
    w.re = u ∧ w.im ^ 2 = r - u ^ 2 ∧ ‖w‖ ^ 2 = r ∧ ‖w - (a : ℂ)‖ ^ 2 = a ^ 2 - 2 * a * u + r := by
  have hre := congrArg Complex.re hw
  have him := congrArg Complex.im hw
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, sq, Complex.zero_re, zero_mul, sub_zero, mul_zero,
    Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.zero_im, add_zero] at hre him
  have hwim_ne : w.im ≠ 0 := by
    intro h0
    rw [h0] at hre
    nlinarith [sq_nonneg (w.re - u)]
  have hwre : w.re = u := by
    have hfac : 2 * w.im * (w.re - u) = 0 := by linarith
    have : w.re - u = 0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) hwim_ne)
    linarith
  have hwim_sq : w.im ^ 2 = r - u ^ 2 := by
    rw [hwre] at hre
    nlinarith
  have hnorm_w : ‖w‖ ^ 2 = r := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [hwre, hwim_sq]
  have hnorm_wa : ‖w - (a : ℂ)‖ ^ 2 = a ^ 2 - 2 * a * u + r := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    nlinarith [hwre, hwim_sq]
  exact ⟨hwre, hwim_sq, hnorm_w, hnorm_wa⟩

/-! ## Section 2: Integer-List Polynomial Arithmetic -/

/-- Complex polynomial associated to an ascending list of integer coefficients `[c_0, ..., c_d]`. -/
noncomputable def polyOfIntList : List ℤ → ℂ[X]
  | [] => 0
  | c :: cs => C (c : ℂ) + X * polyOfIntList cs

theorem polyOfIntList_coeff (cs : List ℤ) (k : ℕ) :
    (polyOfIntList cs).coeff k = ((cs.getD k 0 : ℤ) : ℂ) := by
  induction cs generalizing k with
  | nil => simp [polyOfIntList]
  | cons c cs ih =>
    cases k with
    | zero => simp [polyOfIntList]
    | succ k =>
      simp only [polyOfIntList, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih, List.getD_cons_succ]

theorem polyOfIntList_natDegree_le (cs : List ℤ) :
    (polyOfIntList cs).natDegree ≤ cs.length - 1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [polyOfIntList_coeff]
  have hk_ge : cs.length ≤ k := by omega
  have hget : cs.getD k 0 = 0 := by
    simp [List.getD, List.getElem?_eq_none hk_ge]
  rw [hget]
  simp

theorem polyOfIntList_ne_zero_of_last {cs : List ℤ}
    (hlast : cs.getD (cs.length - 1) 0 ≠ 0) :
    polyOfIntList cs ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : ℂ[X] => p.coeff (cs.length - 1)) h0
  rw [polyOfIntList_coeff, Polynomial.coeff_zero] at hc
  exact hlast (Int.cast_eq_zero.mp hc)

theorem polyOfIntList_natDegree_of_last {cs : List ℤ}
    (hlast : cs.getD (cs.length - 1) 0 ≠ 0) :
    (polyOfIntList cs).natDegree = cs.length - 1 := by
  apply le_antisymm (polyOfIntList_natDegree_le cs)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [polyOfIntList_coeff]
  exact Int.cast_ne_zero.mpr hlast

theorem polyOfIntList_map_mul (s : ℤ) (cs : List ℤ) :
    polyOfIntList (cs.map (s * ·)) = C (s : ℂ) * polyOfIntList cs := by
  induction cs with
  | nil => simp [polyOfIntList]
  | cons c cs ih =>
    simp only [List.map_cons, polyOfIntList, ih, Int.cast_mul, map_mul]
    ring

theorem polyOfIntList_eval_conj (cs : List ℤ) (z : ℂ) :
    (polyOfIntList cs).eval (star z) = star ((polyOfIntList cs).eval z) := by
  induction cs with
  | nil => simp [polyOfIntList]
  | cons c cs ih =>
    simp only [polyOfIntList, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, ih, star_add, star_mul']
    simp

/-- Exact integer list addition (ascending). -/
def intPolyAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: intPolyAdd xs ys

theorem polyOfIntList_add (xs ys : List ℤ) :
    polyOfIntList (intPolyAdd xs ys) = polyOfIntList xs + polyOfIntList ys := by
  induction xs generalizing ys with
  | nil => simp [intPolyAdd, polyOfIntList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [intPolyAdd, polyOfIntList]
    | cons y ys =>
      simp only [intPolyAdd, polyOfIntList, ih, Int.cast_add, map_add]
      ring

/-- Exact integer list multiplication (ascending). -/
def intPolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => intPolyAdd (ys.map (x * ·)) (0 :: intPolyMul xs ys)

theorem polyOfIntList_mul (xs ys : List ℤ) :
    polyOfIntList (intPolyMul xs ys) = polyOfIntList xs * polyOfIntList ys := by
  induction xs with
  | nil => simp [intPolyMul, polyOfIntList]
  | cons x xs ih =>
    simp only [intPolyMul, polyOfIntList_add, polyOfIntList_map_mul, polyOfIntList, ih,
      Int.cast_zero, map_zero, zero_add]
    ring

/-- Exact integer list power. -/
def intPolyPow (xs : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => intPolyMul xs (intPolyPow xs n)

theorem polyOfIntList_pow (xs : List ℤ) (n : ℕ) :
    polyOfIntList (intPolyPow xs n) = (polyOfIntList xs) ^ n := by
  induction n with
  | zero => simp [intPolyPow, polyOfIntList]
  | succ n ih => simp [intPolyPow, polyOfIntList_mul, ih, pow_succ']

/-- Exact integer list formal derivative. -/
def intPolyDeriv : List ℤ → List ℤ
  | [] => []
  | _ :: cs => (List.range cs.length).map (fun k => ((k + 1 : ℕ) : ℤ) * cs.getD k 0)

theorem polyOfIntList_deriv (cs : List ℤ) :
    polyOfIntList (intPolyDeriv cs) = Polynomial.derivative (polyOfIntList cs) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext ?_)
  intro k
  rw [Polynomial.coeff_derivative, polyOfIntList_coeff, polyOfIntList_coeff]
  cases cs with
  | nil => simp [intPolyDeriv]
  | cons c tail =>
    simp only [intPolyDeriv, List.getD_cons_succ]
    by_cases hk : k < tail.length
    · have hget : ((List.range tail.length).map (fun j => ((j + 1 : ℕ) : ℤ) * tail.getD j 0)).getD k 0 =
          ((k + 1 : ℕ) : ℤ) * tail.getD k 0 := by
        simp [List.getD, List.getElem?_map, List.getElem?_range hk]
      rw [hget]
      push_cast
      ring
    · have hge : tail.length ≤ k := Nat.le_of_not_lt hk
      have h1 : ((List.range tail.length).map (fun j => ((j + 1 : ℕ) : ℤ) * tail.getD j 0)).getD k 0 = 0 := by
        rw [List.getD, List.getElem?_eq_none (by simpa using hge)]
        rfl
      have h2 : tail.getD k 0 = 0 := by
        rw [List.getD, List.getElem?_eq_none hge]
        rfl
      rw [h1, h2]
      simp

/-- Exact homogeneous evaluation `q^(len - 1) * P(p / q)` in `ℤ`. -/
def intPolyEvalHomogAux : List ℤ → ℤ → ℤ → ℤ → ℤ
  | [], _, _, _ => 0
  | [c], _, _, qpow => c * qpow
  | c :: cs, p, q, qpow => c * qpow + p * intPolyEvalHomogAux cs p q (qpow * q)

/-- Exact homogeneous evaluation `∑_{k=0}^{d} c_k * p^k * q^{d - k}` via Horner from the top. -/
def intPolyEvalHomog (cs : List ℤ) (p q : ℤ) : ℤ :=
  (cs.reverse.foldl (fun (acc : ℤ × ℤ) c => (acc.1 * p + c * acc.2, acc.2 * q)) (0, 1)).1

private theorem foldl_homog_spec (rs : List ℤ) (p q a b : ℤ) :
    (rs.foldl (fun (acc : ℤ × ℤ) c => (acc.1 * p + c * acc.2, acc.2 * q)) (a, b)).1 =
      a * p ^ rs.length + b * ∑ j ∈ Finset.range rs.length,
        rs.getD j 0 * p ^ (rs.length - 1 - j) * q ^ j ∧
    (rs.foldl (fun (acc : ℤ × ℤ) c => (acc.1 * p + c * acc.2, acc.2 * q)) (a, b)).2 =
      b * q ^ rs.length := by
  induction rs generalizing a b with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h := ih (a * p + r * b) (b * q)
    refine ⟨?_, ?_⟩
    · rw [h.1, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero, pow_zero, mul_one,
        Nat.succ_sub_succ_eq_sub]
      rw [Finset.mul_sum]
      have hsum : ∑ x ∈ Finset.range rs.length,
          b * q * (rs.getD x 0 * p ^ (rs.length - 1 - x) * q ^ x) =
          b * ∑ x ∈ Finset.range rs.length,
          (rs.getD x 0 * p ^ (rs.length - (x + 1)) * q ^ (x + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsub : rs.length - 1 - x = rs.length - (x + 1) := by omega
        rw [hsub, pow_succ]; ring
      rw [hsum, pow_succ']
      ring
    · rw [h.2, pow_succ']; ring

theorem polyOfIntList_eval_div_eq_zero_of_homog {cs : List ℤ} {p q : ℤ} (hq : q ≠ 0)
    (hhomog : intPolyEvalHomog cs p q = 0) :
    (polyOfIntList cs).eval ((p : ℂ) / (q : ℂ)) = 0 := by
  cases cs with
  | nil => simp [polyOfIntList]
  | cons c₀ tail =>
    set cs := c₀ :: tail
    have hlen : 0 < cs.length := by simp [cs]
    have hspec := (foldl_homog_spec cs.reverse p q 0 1).1
    simp only [zero_mul, zero_add, one_mul, List.length_reverse] at hspec
    have hsum0 : ∑ j ∈ Finset.range cs.length,
        cs.reverse.getD j 0 * p ^ (cs.length - 1 - j) * q ^ j = 0 := by
      have : intPolyEvalHomog cs p q = _ := hspec
      rw [hhomog] at this
      exact this.symm
    have hqC : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq
    have hdeg_le : (polyOfIntList cs).natDegree ≤ cs.length - 1 := polyOfIntList_natDegree_le cs
    have heval : (q : ℂ) ^ (cs.length - 1) * (polyOfIntList cs).eval ((p : ℂ) / (q : ℂ)) =
        ((∑ j ∈ Finset.range cs.length,
          cs.reverse.getD j 0 * p ^ (cs.length - 1 - j) * q ^ j : ℤ) : ℂ) := by
      rw [Polynomial.eval_eq_sum_range' (show (polyOfIntList cs).natDegree < cs.length by omega)]
      rw [Finset.mul_sum, Int.cast_sum]
      rw [← Finset.sum_range_reflect (fun j => ((cs.reverse.getD j 0 * p ^ (cs.length - 1 - j) * q ^ j : ℤ) : ℂ)) cs.length]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < cs.length := Finset.mem_range.mp hk
      have hidx : cs.length - 1 - (cs.length - 1 - k) = k := by omega
      have hrev : cs.reverse.getD (cs.length - 1 - k) 0 = cs.getD k 0 := by
        simp only [List.getD]
        have hlt1 : cs.length - 1 - k < cs.reverse.length := by rw [List.length_reverse]; omega
        rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hk_lt, List.getElem_reverse]
        have heq : cs.length - 1 - (cs.length - 1 - k) = k := by omega
        simp [heq]
      rw [polyOfIntList_coeff, hrev, hidx]
      push_cast
      rw [div_pow]
      have hsplit : cs.length - 1 = k + (cs.length - 1 - k) := by omega
      have hqpow : (q : ℂ) ^ (cs.length - 1) * ((p : ℂ) ^ k / (q : ℂ) ^ k) =
          (p : ℂ) ^ k * (q : ℂ) ^ (cs.length - 1 - k) := by
        conv_lhs => rw [hsplit, pow_add]
        have hqk : (q : ℂ) ^ k ≠ 0 := pow_ne_zero k hqC
        field_simp [hqk]
      calc (q : ℂ) ^ (cs.length - 1) * ((cs.getD k 0 : ℂ) * ((p : ℂ) ^ k / (q : ℂ) ^ k))
          = (cs.getD k 0 : ℂ) * ((q : ℂ) ^ (cs.length - 1) * ((p : ℂ) ^ k / (q : ℂ) ^ k)) := by ring
        _ = (cs.getD k 0 : ℂ) * ((p : ℂ) ^ k * (q : ℂ) ^ (cs.length - 1 - k)) := by rw [hqpow]
        _ = (cs.getD k 0 : ℂ) * (p : ℂ) ^ k * (q : ℂ) ^ (cs.length - 1 - k) := by ring
    rw [hsum0, Int.cast_zero] at heval
    exact (mul_eq_zero.mp heval).resolve_left (pow_ne_zero _ hqC)

/-! ## Section 3: Exact `ℤ[z]` Schur-Cohn Criterion (Lemma 3.1) -/

/-- Exact Schur-Cohn step polynomial coefficients `P_next = (b_d P - b_0 P^*) / z`. -/
def schurCohnRawStep (cs : List ℤ) : List ℤ :=
  let d := cs.length - 1
  let lead := cs.getD d 0
  let const := cs.getD 0 0
  (List.range d).map (fun k => lead * cs.getD (k + 1) 0 - const * cs.getD (d - 1 - k) 0)

/-- **Lemma 3.1 (Exact `ℤ[z]` Schur-Cohn stability step)**:
If `P = polyOfIntList cs` has degree `d ≥ 1`, positive leading coefficient `b_d > 0`,
`b_0^2 < b_d^2`, and every root of `P_next = polyOfIntList (schurCohnRawStep cs)` lies
strictly inside the open unit disk `‖z‖ < 1`, then every root of `P` lies strictly inside
the open unit disk `‖z‖ < 1`. -/
theorem lemma_3_1_schur_cohn_step (cs : List ℤ) (hlen : 2 ≤ cs.length)
    (hlead : 0 < cs.getD (cs.length - 1) 0)
    (hdom : (cs.getD 0 0) ^ 2 < (cs.getD (cs.length - 1) 0) ^ 2)
    (hnext : ∀ z : ℂ, 1 ≤ ‖z‖ → (polyOfIntList (schurCohnRawStep cs)).eval z ≠ 0) :
    ∀ z : ℂ, 1 ≤ ‖z‖ → (polyOfIntList cs).eval z ≠ 0 := by
  set d := cs.length - 1
  have hd_pos : 1 ≤ d := by omega
  set lead := cs.getD d 0
  set const := cs.getD 0 0
  set P := polyOfIntList cs
  set Pstar := revPoly d P
  set Pnext := polyOfIntList (schurCohnRawStep cs)
  set Q := X * Pnext
  have hraw_len : (schurCohnRawStep cs).length = d := by simp [schurCohnRawStep, d]
  have hP_deg : P.natDegree = d := polyOfIntList_natDegree_of_last hlead.ne'
  -- Step 1: Q = lead * P - const * Pstar
  have hQ_eq : Q = C (lead : ℂ) * P - C (const : ℂ) * Pstar := by
    refine AddMonoidAlgebra.ext (Finsupp.ext ?_)
    intro j
    have hPstar_coeff : Pstar.coeff j = if j ≤ d then P.coeff (d - j) else 0 := by
      simp only [Pstar, revPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases hj : j ≤ d
      · rw [ite_eq_left hj, Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right hj]
        apply Finset.sum_eq_zero
        intro k hk
        have hlt : k < d + 1 := Finset.mem_range.mp hk
        have hne : j ≠ k := by omega
        simp [hne]
    simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hPstar_coeff]
    cases j with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, P,
        polyOfIntList_coeff, lead, const]
      ring
    | succ k =>
      rw [Polynomial.coeff_X_mul]
      by_cases hk : k < d
      · have hle : k + 1 ≤ d := by omega
        rw [ite_eq_left hle]
        simp only [Pnext, P, polyOfIntList_coeff, schurCohnRawStep]
        have hget : ((List.range d).map (fun i => lead * cs.getD (i + 1) 0 - const * cs.getD (d - 1 - i) 0)).getD k 0 =
            lead * cs.getD (k + 1) 0 - const * cs.getD (d - 1 - k) 0 := by
          simp [List.getD, List.getElem?_map, List.getElem?_range hk]
        rw [hget]
        have hsub : d - (k + 1) = d - 1 - k := by omega
        rw [hsub]
        push_cast
        ring
      · have hgt : ¬ k + 1 ≤ d := by omega
        rw [ite_eq_right hgt, mul_zero, sub_zero]
        have hPnext0 : Pnext.coeff k = 0 := by
          rw [polyOfIntList_coeff]
          have hge : (schurCohnRawStep cs).length ≤ k := by rw [hraw_len]; omega
          simp [List.getD, List.getElem?_eq_none hge]
        have hP0 : P.coeff (k + 1) = 0 := by
          rw [polyOfIntList_coeff]
          have hge : cs.length ≤ k + 1 := by omega
          simp [List.getD, List.getElem?_eq_none hge]
        rw [hPnext0, hP0, mul_zero]
  -- Step 2: Q has exact degree d with leading coefficient lead^2 - const^2 > 0
  have hQ_lead : Q.coeff d = ((lead ^ 2 - const ^ 2 : ℤ) : ℂ) := by
    rw [hQ_eq, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have hPstar_d : Pstar.coeff d = P.coeff 0 := by
      simp only [Pstar, revPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single d]
      · simp
      · intro k _ hkd; simp [hkd.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
    rw [hPstar_d]
    simp only [P, polyOfIntList_coeff, lead, const]
    push_cast
    ring
  have hQ_deg_le : Q.natDegree ≤ d := by
    have hPn_le : Pnext.natDegree ≤ d - 1 := by
      have h1 : Pnext.natDegree ≤ (schurCohnRawStep cs).length - 1 :=
        polyOfIntList_natDegree_le (schurCohnRawStep cs)
      omega
    calc Q.natDegree ≤ X.natDegree + Pnext.natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 + (d - 1) := by simp; omega
      _ = d := by omega
  have hdiff_pos : (0 : ℤ) < lead ^ 2 - const ^ 2 := by omega
  have hQ_deg : Q.natDegree = d := by
    apply le_antisymm hQ_deg_le
    apply Polynomial.le_natDegree_of_ne_zero
    rw [hQ_lead]
    exact Int.cast_ne_zero.mpr hdiff_pos.ne'
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℂ[X] => p.coeff d) h0
    rw [hQ_lead, Polynomial.coeff_zero] at hc
    exact hdiff_pos.ne' (Int.cast_eq_zero.mp hc)
  -- Step 3: Qstar = lead * Pstar - const * P
  set Qstar := revPoly d Q
  have hQstar_eq : Qstar = C (lead : ℂ) * Pstar - C (const : ℂ) * P := by
    refine AddMonoidAlgebra.ext (Finsupp.ext ?_)
    intro j
    have hrev_coeff : ∀ (R : ℂ[X]), (revPoly d R).coeff j = if j ≤ d then R.coeff (d - j) else 0 := by
      intro R
      simp only [revPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hj : j ≤ d
      · rw [ite_eq_left hj, Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right hj]
        apply Finset.sum_eq_zero
        intro k hk
        have hlt : k < d + 1 := Finset.mem_range.mp hk
        have hne : j ≠ k := by omega
        simp [hne]
    rw [hrev_coeff Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      hrev_coeff P]
    by_cases hj : j ≤ d
    · rw [ite_eq_left hj, ite_eq_left hj, hQ_eq, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul]
      have hPstar_dj : Pstar.coeff (d - j) = P.coeff j := by
        simp only [Pstar, revPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single (d - j)]
        · have : d - (d - j) = j := by omega
          simp [this]
        · intro k _ hk; simp [hk.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [hPstar_dj]
    · rw [ite_eq_right hj, ite_eq_right hj, mul_zero, zero_sub]
      have hPj0 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hPj0]
  -- Step 4: Elimination identity (lead^2 - const^2) * P = lead * Q + const * Qstar
  have helim : C ((lead ^ 2 - const ^ 2 : ℤ) : ℂ) * P =
      C (lead : ℂ) * Q + C (const : ℂ) * Qstar := by
    rw [hQ_eq, hQstar_eq]
    simp only [Int.cast_sub, Int.cast_pow, map_sub, map_pow]
    ring
  -- Step 5: Apply polynomial Rouche theorem to f = lead * Q and h = (lead^2 - const^2) * P
  set f : ℂ[X] := C (lead : ℂ) * Q
  set h : ℂ[X] := C ((lead ^ 2 - const ^ 2 : ℤ) : ℂ) * P
  have hf_ne : f ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (Int.cast_ne_zero.mpr hlead.ne')) hQ_ne
  have hf_deg : f.natDegree = d := by
    rw [Polynomial.natDegree_C_mul (Int.cast_ne_zero.mpr hlead.ne'), hQ_deg]
  have hh_deg : h.natDegree ≤ f.natDegree := by
    rw [hf_deg]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq hP_deg)
  have hf_roots : ∀ z : ℂ, 1 ≤ ‖z‖ → f.eval z ≠ 0 := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
    simp only [f, Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hlead.ne') (mul_ne_zero hz0 (hnext z hz))
  have hQ_conj : ∀ z : ℂ, Q.eval (star z) = star (Q.eval z) := by
    intro z
    simp only [Q, Pnext, Polynomial.eval_mul, Polynomial.eval_X, polyOfIntList_eval_conj, star_mul']
  have h_circle : ∀ z : ℂ, ‖z‖ = 1 → ‖h.eval z - f.eval z‖ < ‖f.eval z‖ := by
    intro z hz
    have hsub : h - f = C (const : ℂ) * Qstar := by
      simp only [h, f, helim]; ring
    have hsub_eval : h.eval z - f.eval z = (const : ℂ) * Qstar.eval z := by
      have := congrArg (Polynomial.eval z) hsub
      simpa using this
    rw [hsub_eval]
    have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
    have hz_inv : z⁻¹ = star z := by
      have hmul : z * star z = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
          Complex.ofReal_one]
      exact inv_eq_of_mul_eq_one_right hmul
    have hQstar_norm : ‖Qstar.eval z‖ = ‖Q.eval z‖ := by
      rw [revPoly_eval_of_ne_zero hQ_deg_le hz0, hz_inv, hQ_conj z, norm_mul, norm_pow, hz,
        one_pow, one_mul, norm_star]
    have hQz_pos : 0 < ‖Q.eval z‖ := by
      have h1 : f.eval z ≠ 0 := hf_roots z (le_of_eq hz.symm)
      simp only [f, Polynomial.eval_mul, Polynomial.eval_C] at h1
      exact norm_pos_iff.mpr (right_ne_zero_of_mul h1)
    have hconst_lt : |(const : ℝ)| < (lead : ℝ) := by
      have h1 : ((const : ℝ) ^ 2) < ((lead : ℝ) ^ 2) := by exact_mod_cast hdom
      have h2 : (0 : ℝ) < (lead : ℝ) := by exact_mod_cast hlead
      nlinarith [sq_abs (const : ℝ), abs_nonneg (const : ℝ)]
    simp only [f, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, hQstar_norm,
      Complex.norm_intCast]
    rw [abs_of_pos (show (0 : ℝ) < (lead : ℝ) by exact_mod_cast hlead)]
    exact mul_lt_mul_of_pos_right hconst_lt hQz_pos
  have hh_roots := rouche_unitDisc_of_degree_le hf_ne hh_deg hf_roots h_circle
  intro z hz
  have hhz := hh_roots z hz
  simp only [h, Polynomial.eval_mul, Polynomial.eval_C] at hhz
  exact right_ne_zero_of_mul hhz

/-! ## Section 4: Pure-Kernel Bareiss Schur-Cohn Checker -/

/-- Exact Bareiss-divided integer Schur-Cohn stability checker (zero `Nat.gcd`).
`d1` is the previous-previous leading coefficient dividing the current raw step;
`d2` is the previous leading coefficient passed to the next step. -/
def schurCohnBareissCheck : ℕ → List ℤ → ℤ → ℤ → Bool
  | 0, cs, _, _ =>
      match cs with
      | [c] => decide (0 < c)
      | _ => false
  | fuel + 1, cs, d1, d2 =>
      if cs.length = 1 then
        decide (0 < cs.getD 0 0)
      else if cs.length < 2 then false
      else
        let d := cs.length - 1
        let lead := cs.getD d 0
        let const := cs.getD 0 0
        if decide (0 < lead) && decide (const * const < lead * lead) && decide (0 < d1) then
          let raw := schurCohnRawStep cs
          if raw.all (fun c => decide (c % d1 = 0)) then
            let nxt := raw.map (fun c => c / d1)
            let nxtLead := nxt.getD (nxt.length - 1) 0
            schurCohnBareissCheck fuel nxt d2 nxtLead
          else false
        else false

theorem all_roots_in_unitDisc_of_schurCohn :
    ∀ (fuel : ℕ) (cs : List ℤ) (d1 d2 : ℤ),
      schurCohnBareissCheck fuel cs d1 d2 = true →
      ∀ z : ℂ, 1 ≤ ‖z‖ → (polyOfIntList cs).eval z ≠ 0
  | 0, cs, d1, d2, hchk => by
    cases cs with
    | nil => simp [schurCohnBareissCheck] at hchk
    | cons c tail =>
      cases tail with
      | nil =>
        have hc : 0 < c := of_decide_eq_true (by simpa [schurCohnBareissCheck] using hchk)
        intro z _
        simp [polyOfIntList, Int.cast_ne_zero.mpr hc.ne']
      | cons _ _ => simp [schurCohnBareissCheck] at hchk
  | fuel + 1, cs, d1, d2, hchk => by
    unfold schurCohnBareissCheck at hchk
    dsimp only at hchk
    split_ifs at hchk with hlen1 hlen2 hcond hdiv
    · cases cs with
      | nil => simp at hlen1
      | cons c tail =>
        have htail : tail = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
        subst htail
        have hc : 0 < c := of_decide_eq_true (by simpa using hchk)
        intro z _
        simp [polyOfIntList, Int.cast_ne_zero.mpr hc.ne']
    · have hlen_ge2 : 2 ≤ cs.length := by omega
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hlead, hdom_mul⟩, hd1_pos⟩ := hcond
      have hdom : (cs.getD 0 0) ^ 2 < (cs.getD (cs.length - 1) 0) ^ 2 := by
        simpa [sq] using hdom_mul
      set raw := schurCohnRawStep cs
      set nxt := raw.map (fun c => c / d1)
      have hraw_eq : schurCohnRawStep cs = nxt.map (d1 * ·) := by
        simp only [nxt, List.map_map]
        apply List.ext_getElem (by simp [raw])
        intro i hi1 _
        simp only [List.getElem_map, Function.comp_apply]
        have hmem : (schurCohnRawStep cs)[i] ∈ schurCohnRawStep cs := List.getElem_mem hi1
        have hmod0 : (schurCohnRawStep cs)[i] % d1 = 0 :=
          of_decide_eq_true (List.all_eq_true.mp hdiv _ hmem)
        exact (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod0)).symm
      have hih := all_roots_in_unitDisc_of_schurCohn fuel nxt d2 (nxt.getD (nxt.length - 1) 0) hchk
      apply lemma_3_1_schur_cohn_step cs hlen_ge2 hlead hdom
      intro z hz
      rw [hraw_eq, polyOfIntList_map_mul, Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hd1_pos.ne') (hih z hz)

/-! ## Section 5: Part (2a) Certified Degree-30 Witness (`c_30 < 141/500`) -/

/-- Primitive integer polynomial coefficients of `p_30` (ascending degree 0 to 30). -/
def p30_intCoeffs : List ℤ :=
  [ -89631523500438090523454965643456999119428056625211261381858395947707500442491264010603867121449066690091548172370415871013158128264685782741992322623,
    645209422916620825548337589520617250640895217855327988589688300356071587840000000000000000000000000000000000000000000000000000,
    59857488639627866961067524883271547866723016019596600248002833909170023956480000000000000000000000000000000000000000000000000000,
    3493534995702882118541258903842560107330653741836858102437036031309060558028800000000000000000000000000000000000000000000000000000,
    144434759758676590640148106678096563866307334339843800348291424688806840762368000000000000000000000000000000000000000000000000000000,
    4519845182640444009312487604002710580073121022910632484091345694478278720487424000000000000000000000000000000000000000000000000000000,
    111806223172631814953984692483711595685883921227184622477040146950525135355904000000000000000000000000000000000000000000000000000000000,
    2255874162283409530000019239680260874279979684324462983102463064773315132391424000000000000000000000000000000000000000000000000000000000,
    38027660812203717333209708929532125702386701229438916587875755911501185065943040000000000000000000000000000000000000000000000000000000000,
    545782757051838053661413027172491571502806016274779077058740583619956853597798400000000000000000000000000000000000000000000000000000000000,
    6769263918001630687651331414992593952379160383876688321633629217489028365523353600000000000000000000000000000000000000000000000000000000000,
    73404055550757555058124560315441716235587165725543638629887970898061945733120000000000000000000000000000000000000000000000000000000000000000,
    702197077228830044506265869418836562703886159102070444001633920212166246400000000000000000000000000000000000000000000000000000000000000000000,
    5966447090594405251734632135775836363520587381874771148868974839595008000000000000000000000000000000000000000000000000000000000000000000000000,
    45253576157000859620240759922670528448608072377595046932628061388800000000000000000000000000000000000000000000000000000000000000000000000000000,
    307429311266582328433369914811964634897851107855120338762166210560000000000000000000000000000000000000000000000000000000000000000000000000000000,
    1874352652710049098387704935609445053701587526805731065804118000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    10262359971046370941072224750033958635702477573927027217185000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    50423333251691924358180984556886844543907184612433985750781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    221869168548169603983050846441357014895962739985149230957031250000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    871083886193234963402251764405881169857714175970420646667480468750000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    3034971322950309806795026001432141419841470391035079956054687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    9312247943114475549110046326542085202043077349662780761718750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    24901593217328803297024250038892270238876342773437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    57234277205002462297244858648938603699207305908203125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    111003778303723243715836638927912712097167968750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    177809748957392633361605219542980194091796875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    229295448092235113412141799926757812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    240067577049348335713148117065429687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    203970431154593825340270996093750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    177216804586350917816162109375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ]

def p30_lead : ℤ :=
  177216804586350917816162109375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def p30_derivScale : ℤ :=
  163453651988250624000000000000000000000000000000000000000000000000000

/-- Monic degree-30 witness polynomial `p_30 ∈ ℂ[X]` from Theorem 1(2a). -/
noncomputable def p30_poly : ℂ[X] :=
  C ((p30_lead : ℂ)⁻¹) * polyOfIntList p30_intCoeffs

private theorem p30_schurCohn_ok : schurCohnBareissCheck 30 p30_intCoeffs 1 1 = true := by
  decide

private theorem p30_eval_a_homog : intPolyEvalHomog p30_intCoeffs 45399 50000 = 0 := by
  decide

private theorem p30_deriv_int_eq :
    intPolyDeriv p30_intCoeffs =
      (intPolyMul
        (intPolyMul (intPolyPow [214, 3125] 11) (intPolyPow [1644, 5295, 50000] 8))
        [57203, -48788, 100000]).map ((30 * p30_derivScale) * ·) := by
  decide

private theorem p30_lead_eq_scaled :
    p30_lead = p30_derivScale * (3125 ^ 11 * 50000 ^ 8 * 100000) := by
  decide

/-- Exact derivative factorization of `p_30` matching Theorem 1(2a) verbatim. -/
theorem p30_derivative_eq :
    Polynomial.derivative p30_poly =
      C (30 : ℂ) *
        (X + C ((214 / 3125 : ℝ) : ℂ)) ^ 11 *
        (X ^ 2 + C ((1059 / 10000 : ℝ) : ℂ) * X + C ((411 / 12500 : ℝ) : ℂ)) ^ 8 *
        (X ^ 2 - C ((12197 / 25000 : ℝ) : ℂ) * X + C ((57203 / 100000 : ℝ) : ℂ)) := by
  have hLne : (p30_lead : ℂ) ≠ 0 := by
    have : p30_lead ≠ 0 := by decide
    exact Int.cast_ne_zero.mpr this
  have h1 : Polynomial.derivative p30_poly =
      C ((p30_lead : ℂ)⁻¹) * polyOfIntList (intPolyDeriv p30_intCoeffs) := by
    simp only [p30_poly, Polynomial.derivative_C_mul, polyOfIntList_deriv]
  rw [h1, p30_deriv_int_eq, polyOfIntList_map_mul, polyOfIntList_mul, polyOfIntList_mul,
    polyOfIntList_pow, polyOfIntList_pow]
  have hf1 : polyOfIntList [214, 3125] = C (3125 : ℂ) * (X + C ((214 / 3125 : ℝ) : ℂ)) := by
    simp only [polyOfIntList]
    have hc1 : C (3125 : ℂ) * C ((214 / 3125 : ℝ) : ℂ) = C (214 : ℂ) := by
      rw [← map_mul]; congr 1; push_cast; norm_num
    calc C (214 : ℂ) + X * (C (3125 : ℂ) + X * 0)
        = C (3125 : ℂ) * X + C (214 : ℂ) := by ring
      _ = C (3125 : ℂ) * X + C (3125 : ℂ) * C ((214 / 3125 : ℝ) : ℂ) := by rw [hc1]
      _ = C (3125 : ℂ) * (X + C ((214 / 3125 : ℝ) : ℂ)) := by ring
  have hf2 : polyOfIntList [1644, 5295, 50000] =
      C (50000 : ℂ) * (X ^ 2 + C ((1059 / 10000 : ℝ) : ℂ) * X + C ((411 / 12500 : ℝ) : ℂ)) := by
    simp only [polyOfIntList]
    have hc1 : C (50000 : ℂ) * C ((1059 / 10000 : ℝ) : ℂ) = C (5295 : ℂ) := by
      rw [← map_mul]; congr 1; push_cast; norm_num
    have hc2 : C (50000 : ℂ) * C ((411 / 12500 : ℝ) : ℂ) = C (1644 : ℂ) := by
      rw [← map_mul]; congr 1; push_cast; norm_num
    calc C (1644 : ℂ) + X * (C (5295 : ℂ) + X * (C (50000 : ℂ) + X * 0))
        = C (50000 : ℂ) * X ^ 2 + C (5295 : ℂ) * X + C (1644 : ℂ) := by ring
      _ = C (50000 : ℂ) * X ^ 2 + (C (50000 : ℂ) * C ((1059 / 10000 : ℝ) : ℂ)) * X +
          C (50000 : ℂ) * C ((411 / 12500 : ℝ) : ℂ) := by rw [hc1, hc2]
      _ = C (50000 : ℂ) * (X ^ 2 + C ((1059 / 10000 : ℝ) : ℂ) * X + C ((411 / 12500 : ℝ) : ℂ)) := by ring
  have hf3 : polyOfIntList [57203, -48788, 100000] =
      C (100000 : ℂ) * (X ^ 2 - C ((12197 / 25000 : ℝ) : ℂ) * X + C ((57203 / 100000 : ℝ) : ℂ)) := by
    simp only [polyOfIntList]
    have hc1 : C (100000 : ℂ) * C ((12197 / 25000 : ℝ) : ℂ) = C (48788 : ℂ) := by
      rw [← map_mul]; congr 1; push_cast; norm_num
    have hc2 : C (100000 : ℂ) * C ((57203 / 100000 : ℝ) : ℂ) = C (57203 : ℂ) := by
      rw [← map_mul]; congr 1; push_cast; norm_num
    calc C (57203 : ℂ) + X * (C ((-48788 : ℤ) : ℂ) + X * (C (100000 : ℂ) + X * 0))
        = C (100000 : ℂ) * X ^ 2 - C (48788 : ℂ) * X + C (57203 : ℂ) := by
          simp only [Int.cast_neg, Int.cast_ofNat, map_neg]; ring
      _ = C (100000 : ℂ) * X ^ 2 - (C (100000 : ℂ) * C ((12197 / 25000 : ℝ) : ℂ)) * X +
          C (100000 : ℂ) * C ((57203 / 100000 : ℝ) : ℂ) := by rw [hc1, hc2]
      _ = C (100000 : ℂ) * (X ^ 2 - C ((12197 / 25000 : ℝ) : ℂ) * X + C ((57203 / 100000 : ℝ) : ℂ)) := by ring
  rw [hf1, hf2, hf3, mul_pow, mul_pow]
  have hscale : (p30_lead : ℂ)⁻¹ * (((30 * p30_derivScale : ℤ) : ℂ) *
      ((3125 : ℂ) ^ 11 * (50000 : ℂ) ^ 8 * (100000 : ℂ))) = (30 : ℂ) := by
    have hcast : (p30_lead : ℂ) = (p30_derivScale : ℂ) *
        ((3125 : ℂ) ^ 11 * (50000 : ℂ) ^ 8 * (100000 : ℂ)) := by
      exact_mod_cast p30_lead_eq_scaled
    rw [Int.cast_mul]
    have hL : (p30_lead : ℂ)⁻¹ * (p30_lead : ℂ) = 1 := inv_mul_cancel₀ hLne
    calc (p30_lead : ℂ)⁻¹ * (((30 : ℤ) : ℂ) * (p30_derivScale : ℂ) *
            ((3125 : ℂ) ^ 11 * (50000 : ℂ) ^ 8 * (100000 : ℂ)))
        = (30 : ℂ) * ((p30_lead : ℂ)⁻¹ * ((p30_derivScale : ℂ) *
            ((3125 : ℂ) ^ 11 * (50000 : ℂ) ^ 8 * (100000 : ℂ)))) := by push_cast; ring
      _ = (30 : ℂ) * ((p30_lead : ℂ)⁻¹ * (p30_lead : ℂ)) := by rw [← hcast]
      _ = (30 : ℂ) := by rw [hL, mul_one]
  have hCpow : ∀ (c : ℂ) (k : ℕ), C c ^ k = C (c ^ k) := fun c k => (map_pow C c k).symm
  rw [hCpow, hCpow]
  have hCscale : C ((p30_lead : ℂ)⁻¹) * C ((30 * p30_derivScale : ℤ) : ℂ) *
      C ((3125 : ℂ) ^ 11) * C ((50000 : ℂ) ^ 8) * C (100000 : ℂ) = C (30 : ℂ) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    simpa [mul_assoc] using hscale
  calc C (p30_lead : ℂ)⁻¹ *
        (C ((30 * p30_derivScale : ℤ) : ℂ) *
          (C ((3125 : ℂ) ^ 11) * (X + C ((214 / 3125 : ℝ) : ℂ)) ^ 11 *
            (C ((50000 : ℂ) ^ 8) *
              (X ^ 2 + C ((1059 / 10000 : ℝ) : ℂ) * X + C ((411 / 12500 : ℝ) : ℂ)) ^ 8) *
            (C (100000 : ℂ) *
              (X ^ 2 - C ((12197 / 25000 : ℝ) : ℂ) * X + C ((57203 / 100000 : ℝ) : ℂ)))))
      = (C ((p30_lead : ℂ)⁻¹) * C ((30 * p30_derivScale : ℤ) : ℂ) *
          C ((3125 : ℂ) ^ 11) * C ((50000 : ℂ) ^ 8) * C (100000 : ℂ)) *
        (X + C ((214 / 3125 : ℝ) : ℂ)) ^ 11 *
        (X ^ 2 + C ((1059 / 10000 : ℝ) : ℂ) * X + C ((411 / 12500 : ℝ) : ℂ)) ^ 8 *
        (X ^ 2 - C ((12197 / 25000 : ℝ) : ℂ) * X + C ((57203 / 100000 : ℝ) : ℂ)) := by ring
    _ = C (30 : ℂ) *
        (X + C ((214 / 3125 : ℝ) : ℂ)) ^ 11 *
        (X ^ 2 + C ((1059 / 10000 : ℝ) : ℂ) * X + C ((411 / 12500 : ℝ) : ℂ)) ^ 8 *
        (X ^ 2 - C ((12197 / 25000 : ℝ) : ℂ) * X + C ((57203 / 100000 : ℝ) : ℂ)) := by
        rw [hCscale]

theorem p30_strictSendov : IsStrictSendovPoly 30 (45399 / 50000) p30_poly := by
  have hlen : p30_intCoeffs.length = 31 := by decide
  have hlast : p30_intCoeffs.getD 30 0 = p30_lead := by decide
  have hLne_int : p30_lead ≠ 0 := by decide
  have hLne : (p30_lead : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hLne_int
  have hdeg_raw : (polyOfIntList p30_intCoeffs).natDegree = 30 := by
    have hlast_ne : p30_intCoeffs.getD (p30_intCoeffs.length - 1) 0 ≠ 0 := by
      rw [hlen]; exact hlast.symm ▸ hLne_int
    have := polyOfIntList_natDegree_of_last hlast_ne
    omega
  have hdeg : p30_poly.natDegree = 30 := by
    simp only [p30_poly]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hLne), hdeg_raw]
  have hmonic : p30_poly.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp only [p30_poly, Polynomial.coeff_C_mul, polyOfIntList_coeff, hlast]
    exact inv_mul_cancel₀ hLne
  have heval_a : p30_poly.eval ((45399 / 50000 : ℝ) : ℂ) = 0 := by
    simp only [p30_poly, Polynomial.eval_mul, Polynomial.eval_C]
    have h0 := polyOfIntList_eval_div_eq_zero_of_homog (p := 45399) (q := 50000)
      (by decide) p30_eval_a_homog
    have hcast : ((45399 / 50000 : ℝ) : ℂ) = ((45399 : ℤ) : ℂ) / ((50000 : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hcast, h0, mul_zero]
  have hroots : ∀ z : ℂ, p30_poly.eval z = 0 → ‖z‖ < 1 := by
    intro z hz
    simp only [p30_poly, Polynomial.eval_mul, Polynomial.eval_C] at hz
    have hz' : (polyOfIntList p30_intCoeffs).eval z = 0 :=
      (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hLne)
    by_contra hge
    push Not at hge
    exact all_roots_in_unitDisc_of_schurCohn 30 p30_intCoeffs 1 1 p30_schurCohn_ok z hge hz'
  exact ⟨hmonic, hdeg, heval_a, hroots⟩

theorem p30_critDist_sq :
    (critDist p30_poly (45399 / 50000)) ^ 2 = 1191828453 / 1250000000 ∧
      (9764541783 / 10000000000 : ℝ) ≤ critDist p30_poly (45399 / 50000) := by
  have hS := p30_strictSendov
  set a : ℝ := 45399 / 50000
  have hd_lower : ∀ w : ℂ, (Polynomial.derivative p30_poly).eval w = 0 →
      (1191828453 / 1250000000 : ℝ) ≤ ‖w - (a : ℂ)‖ ^ 2 := by
    intro w hw
    rw [p30_derivative_eq] at hw
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X, mul_eq_zero] at hw
    rcases hw with ((h30 | hlin) | hq1) | hq2
    · norm_num at h30
    · have h0 : w + ((214 / 3125 : ℝ) : ℂ) = 0 := eq_zero_of_pow_eq_zero hlin
      have hw_eq : w = ((-214 / 3125 : ℝ) : ℂ) := by
        have : w = -((214 / 3125 : ℝ) : ℂ) := eq_neg_of_add_eq_zero_left h0
        simpa [neg_div] using this
      rw [hw_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      norm_num [a]
    · have h0 : w ^ 2 + ((1059 / 10000 : ℝ) : ℂ) * w + ((411 / 12500 : ℝ) : ℂ) = 0 :=
        eq_zero_of_pow_eq_zero hq1
      have hform : w ^ 2 - 2 * ((-1059 / 20000 : ℝ) : ℂ) * w + ((411 / 12500 : ℝ) : ℂ) = 0 := by
        convert h0 using 1; push_cast; ring
      have hq := (quad_root_props (a := a) (by norm_num : (-1059 / 20000 : ℝ) ^ 2 < 411 / 12500) hform).2.2.2
      rw [hq]
      norm_num [a]
    · have hform : w ^ 2 - 2 * ((12197 / 50000 : ℝ) : ℂ) * w + ((57203 / 100000 : ℝ) : ℂ) = 0 := by
        convert hq2 using 1; push_cast; ring
      have hq := (quad_root_props (a := a) (by norm_num : (12197 / 50000 : ℝ) ^ 2 < 57203 / 100000) hform).2.2.2
      rw [hq]
      norm_num [a]
  -- Exhibit the exact achieving critical point from the second quadratic factor
  let v₁ : ℝ := Real.sqrt (411 / 12500 - (-1059 / 20000 : ℝ) ^ 2)
  let w₁ : ℂ := ⟨-1059 / 20000, v₁⟩
  have hv₁_sq : v₁ ^ 2 = 411 / 12500 - (-1059 / 20000 : ℝ) ^ 2 :=
    Real.sq_sqrt (by norm_num)
  have hw₁_root : (Polynomial.derivative p30_poly).eval w₁ = 0 := by
    rw [p30_derivative_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X]
    have hq0 : w₁ ^ 2 + ((1059 / 10000 : ℝ) : ℂ) * w₁ + ((411 / 12500 : ℝ) : ℂ) = 0 := by
      apply Complex.ext
      · simp only [w₁, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.zero_re]
        nlinarith [hv₁_sq]
      · simp only [w₁, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.zero_im]
        ring
    rw [hq0, zero_pow (by decide), mul_zero, zero_mul]
  have hw₁_dist_sq : ‖w₁ - (a : ℂ)‖ ^ 2 = 1191828453 / 1250000000 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [w₁, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    nlinarith [hv₁_sq, show a = 45399 / 50000 from rfl]
  have hcd_eq : critDist p30_poly a = ‖w₁ - (a : ℂ)‖ := by
    apply critDist_eq_of_min hS.1 (hS.2.1 ▸ by decide) hw₁_root
    intro w hw
    have hsq : ‖w₁ - (a : ℂ)‖ ^ 2 ≤ ‖w - (a : ℂ)‖ ^ 2 := hw₁_dist_sq.symm ▸ hd_lower w hw
    nlinarith [norm_nonneg (w₁ - (a : ℂ)), norm_nonneg (w - (a : ℂ))]
  have hsq_eq : (critDist p30_poly a) ^ 2 = 1191828453 / 1250000000 := by
    rw [hcd_eq, hw₁_dist_sq]
  have hlo : (9764541783 / 10000000000 : ℝ) ≤ critDist p30_poly a := by
    have hnonneg : 0 ≤ critDist p30_poly a := critDist_nonneg _ _
    have hsq_le : (9764541783 / 10000000000 : ℝ) ^ 2 ≤ (critDist p30_poly a) ^ 2 := by
      rw [hsq_eq]; norm_num
    nlinarith
  exact ⟨hsq_eq, hlo⟩

/-- **Theorem 1, Part (2a)**: Certified degree-30 witness yielding
`c_30 ≤ 235458217/835523196 < 141/500 < 7600/26477`. -/
theorem theorem_1_part2a_c30 :
    IsStrictSendovPoly 30 (45399 / 50000) p30_poly ∧
      (critDist p30_poly (45399 / 50000)) ^ 2 = 1191828453 / 1250000000 ∧
      sendovGapConst 30 ≤ 235458217 / 835523196 ∧
      (235458217 / 835523196 : ℝ) < 141 / 500 ∧
      (141 / 500 : ℝ) < 7600 / 26477 := by
  have hS := p30_strictSendov
  have hcd := p30_critDist_sq
  have hle := sendovGapConst_le_of_witness (n := 30) (a := 45399 / 50000)
    (R := 9764541783 / 10000000000) (by decide) ⟨by norm_num, by norm_num⟩ hS.isSendovPoly hcd.2
  have hval : (1 - (9764541783 / 10000000000 : ℝ)) / ((45399 / 50000) * (1 - 45399 / 50000)) =
      235458217 / 835523196 := by norm_num
  rw [hval] at hle
  exact ⟨hS, hcd.1, hle, by norm_num, by norm_num⟩

/-! ## Section 6: Part (2b) Certified Degree-9 Witness (`c_9 < 1/3`) -/

/-- Primitive integer polynomial coefficients of `p_9` (ascending degree 0 to 9). -/
def p9_intCoeffs : List ℤ :=
  [ -197484809443649255051641501080044820423599403,
    2526064149016522265625000000000000000000000,
    16872153317311258125000000000000000000000000,
    72900195611660361375000000000000000000000000,
    205965365257799308800000000000000000000000000,
    385222909478886669690000000000000000000000000,
    447752617069005000000000000000000000000000000,
    334193717250000000000000000000000000000000000,
    239709375000000000000000000000000000000000000,
    312500000000000000000000000000000000000000000 ]

def p9_lead : ℤ := 312500000000000000000000000000000000000000000

def p9_derivScale : ℤ := 3125000000000000000000000

/-- Monic degree-9 witness polynomial `p_9 ∈ ℂ[X]` from Theorem 1(2b). -/
noncomputable def p9_poly : ℂ[X] :=
  C ((p9_lead : ℂ)⁻¹) * polyOfIntList p9_intCoeffs

private theorem p9_schurCohn_ok : schurCohnBareissCheck 9 p9_intCoeffs 1 1 = true := by
  decide

private theorem p9_eval_a_homog : intPolyEvalHomog p9_intCoeffs 66597 100000 = 0 := by
  decide

private theorem p9_deriv_int_eq :
    intPolyDeriv p9_intCoeffs =
      (intPolyMul (intPolyPow [9985, 47166, 100000] 3) [90221, -73314, 100000]).map
        ((9 * p9_derivScale) * ·) := by
  decide

private theorem p9_lead_eq_scaled : p9_lead = p9_derivScale * (100000 ^ 4) := by
  decide

/-- Exact derivative factorization of `p_9` matching Theorem 1(2b) verbatim. -/
theorem p9_derivative_eq :
    Polynomial.derivative p9_poly =
      C (9 : ℂ) *
        (X ^ 2 + C ((23583 / 50000 : ℝ) : ℂ) * X + C ((1997 / 20000 : ℝ) : ℂ)) ^ 3 *
        (X ^ 2 - C ((36657 / 50000 : ℝ) : ℂ) * X + C ((90221 / 100000 : ℝ) : ℂ)) := by
  have hLne : (p9_lead : ℂ) ≠ 0 := by
    have : p9_lead ≠ 0 := by decide
    exact Int.cast_ne_zero.mpr this
  have h1 : Polynomial.derivative p9_poly =
      C ((p9_lead : ℂ)⁻¹) * polyOfIntList (intPolyDeriv p9_intCoeffs) := by
    simp only [p9_poly, Polynomial.derivative_C_mul, polyOfIntList_deriv]
  rw [h1, p9_deriv_int_eq, polyOfIntList_map_mul, polyOfIntList_mul, polyOfIntList_pow]
  have hf1 : polyOfIntList [9985, 47166, 100000] =
      C (100000 : ℂ) * (X ^ 2 + C ((23583 / 50000 : ℝ) : ℂ) * X + C ((1997 / 20000 : ℝ) : ℂ)) := by
    simp only [polyOfIntList]
    have hc1 : C (100000 : ℂ) * C ((23583 / 50000 : ℝ) : ℂ) = C (47166 : ℂ) := by
      rw [← map_mul]; congr 1; push_cast; norm_num
    have hc2 : C (100000 : ℂ) * C ((1997 / 20000 : ℝ) : ℂ) = C (9985 : ℂ) := by
      rw [← map_mul]; congr 1; push_cast; norm_num
    calc C (9985 : ℂ) + X * (C (47166 : ℂ) + X * (C (100000 : ℂ) + X * 0))
        = C (100000 : ℂ) * X ^ 2 + C (47166 : ℂ) * X + C (9985 : ℂ) := by ring
      _ = C (100000 : ℂ) * X ^ 2 + (C (100000 : ℂ) * C ((23583 / 50000 : ℝ) : ℂ)) * X +
          C (100000 : ℂ) * C ((1997 / 20000 : ℝ) : ℂ) := by rw [hc1, hc2]
      _ = C (100000 : ℂ) * (X ^ 2 + C ((23583 / 50000 : ℝ) : ℂ) * X + C ((1997 / 20000 : ℝ) : ℂ)) := by ring
  have hf2 : polyOfIntList [90221, -73314, 100000] =
      C (100000 : ℂ) * (X ^ 2 - C ((36657 / 50000 : ℝ) : ℂ) * X + C ((90221 / 100000 : ℝ) : ℂ)) := by
    simp only [polyOfIntList]
    have hc1 : C (100000 : ℂ) * C ((36657 / 50000 : ℝ) : ℂ) = C (73314 : ℂ) := by
      rw [← map_mul]; congr 1; push_cast; norm_num
    have hc2 : C (100000 : ℂ) * C ((90221 / 100000 : ℝ) : ℂ) = C (90221 : ℂ) := by
      rw [← map_mul]; congr 1; push_cast; norm_num
    calc C (90221 : ℂ) + X * (C ((-73314 : ℤ) : ℂ) + X * (C (100000 : ℂ) + X * 0))
        = C (100000 : ℂ) * X ^ 2 - C (73314 : ℂ) * X + C (90221 : ℂ) := by
          simp only [Int.cast_neg, Int.cast_ofNat, map_neg]; ring
      _ = C (100000 : ℂ) * X ^ 2 - (C (100000 : ℂ) * C ((36657 / 50000 : ℝ) : ℂ)) * X +
          C (100000 : ℂ) * C ((90221 / 100000 : ℝ) : ℂ) := by rw [hc1, hc2]
      _ = C (100000 : ℂ) * (X ^ 2 - C ((36657 / 50000 : ℝ) : ℂ) * X + C ((90221 / 100000 : ℝ) : ℂ)) := by ring
  rw [hf1, hf2, mul_pow]
  have hCpow : C (100000 : ℂ) ^ 3 = C ((100000 : ℂ) ^ 3) := (map_pow C _ 3).symm
  rw [hCpow]
  have hscale : (p9_lead : ℂ)⁻¹ * (((9 * p9_derivScale : ℤ) : ℂ) *
      ((100000 : ℂ) ^ 3 * (100000 : ℂ))) = (9 : ℂ) := by
    have hcast : (p9_lead : ℂ) = (p9_derivScale : ℂ) * ((100000 : ℂ) ^ 4) := by
      exact_mod_cast p9_lead_eq_scaled
    rw [Int.cast_mul]
    have hL : (p9_lead : ℂ)⁻¹ * (p9_lead : ℂ) = 1 := inv_mul_cancel₀ hLne
    calc (p9_lead : ℂ)⁻¹ * (((9 : ℤ) : ℂ) * (p9_derivScale : ℂ) *
            ((100000 : ℂ) ^ 3 * (100000 : ℂ)))
        = (9 : ℂ) * ((p9_lead : ℂ)⁻¹ * ((p9_derivScale : ℂ) * ((100000 : ℂ) ^ 4))) := by
            push_cast; ring
      _ = (9 : ℂ) * ((p9_lead : ℂ)⁻¹ * (p9_lead : ℂ)) := by rw [← hcast]
      _ = (9 : ℂ) := by rw [hL, mul_one]
  have hCscale : C ((p9_lead : ℂ)⁻¹) * C ((9 * p9_derivScale : ℤ) : ℂ) *
      C ((100000 : ℂ) ^ 3) * C (100000 : ℂ) = C (9 : ℂ) := by
    rw [← map_mul, ← map_mul, ← map_mul]
    congr 1
    simpa [mul_assoc] using hscale
  calc C (p9_lead : ℂ)⁻¹ *
        (C ((9 * p9_derivScale : ℤ) : ℂ) *
          (C ((100000 : ℂ) ^ 3) *
            (X ^ 2 + C ((23583 / 50000 : ℝ) : ℂ) * X + C ((1997 / 20000 : ℝ) : ℂ)) ^ 3 *
            (C (100000 : ℂ) *
              (X ^ 2 - C ((36657 / 50000 : ℝ) : ℂ) * X + C ((90221 / 100000 : ℝ) : ℂ)))))
      = (C ((p9_lead : ℂ)⁻¹) * C ((9 * p9_derivScale : ℤ) : ℂ) *
          C ((100000 : ℂ) ^ 3) * C (100000 : ℂ)) *
        (X ^ 2 + C ((23583 / 50000 : ℝ) : ℂ) * X + C ((1997 / 20000 : ℝ) : ℂ)) ^ 3 *
        (X ^ 2 - C ((36657 / 50000 : ℝ) : ℂ) * X + C ((90221 / 100000 : ℝ) : ℂ)) := by ring
    _ = C (9 : ℂ) *
        (X ^ 2 + C ((23583 / 50000 : ℝ) : ℂ) * X + C ((1997 / 20000 : ℝ) : ℂ)) ^ 3 *
        (X ^ 2 - C ((36657 / 50000 : ℝ) : ℂ) * X + C ((90221 / 100000 : ℝ) : ℂ)) := by
        rw [hCscale]

theorem p9_strictSendov : IsStrictSendovPoly 9 (66597 / 100000) p9_poly := by
  have hlen : p9_intCoeffs.length = 10 := by decide
  have hlast : p9_intCoeffs.getD 9 0 = p9_lead := by decide
  have hLne_int : p9_lead ≠ 0 := by decide
  have hLne : (p9_lead : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hLne_int
  have hdeg_raw : (polyOfIntList p9_intCoeffs).natDegree = 9 := by
    have hlast_ne : p9_intCoeffs.getD (p9_intCoeffs.length - 1) 0 ≠ 0 := by
      rw [hlen]; exact hlast.symm ▸ hLne_int
    have := polyOfIntList_natDegree_of_last hlast_ne
    omega
  have hdeg : p9_poly.natDegree = 9 := by
    simp only [p9_poly]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hLne), hdeg_raw]
  have hmonic : p9_poly.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp only [p9_poly, Polynomial.coeff_C_mul, polyOfIntList_coeff, hlast]
    exact inv_mul_cancel₀ hLne
  have heval_a : p9_poly.eval ((66597 / 100000 : ℝ) : ℂ) = 0 := by
    simp only [p9_poly, Polynomial.eval_mul, Polynomial.eval_C]
    have h0 := polyOfIntList_eval_div_eq_zero_of_homog (p := 66597) (q := 100000)
      (by decide) p9_eval_a_homog
    have hcast : ((66597 / 100000 : ℝ) : ℂ) = ((66597 : ℤ) : ℂ) / ((100000 : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hcast, h0, mul_zero]
  have hroots : ∀ z : ℂ, p9_poly.eval z = 0 → ‖z‖ < 1 := by
    intro z hz
    simp only [p9_poly, Polynomial.eval_mul, Polynomial.eval_C] at hz
    have hz' : (polyOfIntList p9_intCoeffs).eval z = 0 :=
      (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hLne)
    by_contra hge
    push Not at hge
    exact all_roots_in_unitDisc_of_schurCohn 9 p9_intCoeffs 1 1 p9_schurCohn_ok z hge hz'
  exact ⟨hmonic, hdeg, heval_a, hroots⟩

theorem p9_critDist_sq :
    (critDist p9_poly (66597 / 100000)) ^ 2 = 8574767951 / 10000000000 ∧
      (9260004293 / 10000000000 : ℝ) ≤ critDist p9_poly (66597 / 100000) := by
  have hS := p9_strictSendov
  set a : ℝ := 66597 / 100000
  have hd_lower : ∀ w : ℂ, (Polynomial.derivative p9_poly).eval w = 0 →
      (8574767951 / 10000000000 : ℝ) ≤ ‖w - (a : ℂ)‖ ^ 2 := by
    intro w hw
    rw [p9_derivative_eq] at hw
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X, mul_eq_zero] at hw
    rcases hw with (h9 | hq1) | hq2
    · norm_num at h9
    · have h0 : w ^ 2 + ((23583 / 50000 : ℝ) : ℂ) * w + ((1997 / 20000 : ℝ) : ℂ) = 0 :=
        eq_zero_of_pow_eq_zero hq1
      have hform : w ^ 2 - 2 * ((-23583 / 100000 : ℝ) : ℂ) * w + ((1997 / 20000 : ℝ) : ℂ) = 0 := by
        convert h0 using 1; push_cast; ring
      have hq := (quad_root_props (a := a) (by norm_num : (-23583 / 100000 : ℝ) ^ 2 < 1997 / 20000) hform).2.2.2
      rw [hq]
      norm_num [a]
    · have hform : w ^ 2 - 2 * ((36657 / 100000 : ℝ) : ℂ) * w + ((90221 / 100000 : ℝ) : ℂ) = 0 := by
        convert hq2 using 1; push_cast; ring
      have hq := (quad_root_props (a := a) (by norm_num : (36657 / 100000 : ℝ) ^ 2 < 90221 / 100000) hform).2.2.2
      rw [hq]
      norm_num [a]
  -- Exhibit the exact achieving critical point from the second quadratic factor
  let v₂ : ℝ := Real.sqrt (90221 / 100000 - (36657 / 100000 : ℝ) ^ 2)
  let w₂ : ℂ := ⟨36657 / 100000, v₂⟩
  have hv₂_sq : v₂ ^ 2 = 90221 / 100000 - (36657 / 100000 : ℝ) ^ 2 :=
    Real.sq_sqrt (by norm_num)
  have hw₂_root : (Polynomial.derivative p9_poly).eval w₂ = 0 := by
    rw [p9_derivative_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X]
    have hq0 : w₂ ^ 2 - ((36657 / 50000 : ℝ) : ℂ) * w₂ + ((90221 / 100000 : ℝ) : ℂ) = 0 := by
      apply Complex.ext
      · simp only [w₂, sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
        nlinarith [hv₂_sq]
      · simp only [w₂, sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im]
        ring
    rw [hq0, mul_zero]
  have hw₂_dist_sq : ‖w₂ - (a : ℂ)‖ ^ 2 = 8574767951 / 10000000000 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [w₂, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    nlinarith [hv₂_sq, show a = 66597 / 100000 from rfl]
  have hcd_eq : critDist p9_poly a = ‖w₂ - (a : ℂ)‖ := by
    apply critDist_eq_of_min hS.1 (hS.2.1 ▸ by decide) hw₂_root
    intro w hw
    have hsq : ‖w₂ - (a : ℂ)‖ ^ 2 ≤ ‖w - (a : ℂ)‖ ^ 2 := hw₂_dist_sq.symm ▸ hd_lower w hw
    nlinarith [norm_nonneg (w₂ - (a : ℂ)), norm_nonneg (w - (a : ℂ))]
  have hsq_eq : (critDist p9_poly a) ^ 2 = 8574767951 / 10000000000 := by
    rw [hcd_eq, hw₂_dist_sq]
  have hlo : (9260004293 / 10000000000 : ℝ) ≤ critDist p9_poly a := by
    have hnonneg : 0 ≤ critDist p9_poly a := critDist_nonneg _ _
    have hsq_le : (9260004293 / 10000000000 : ℝ) ^ 2 ≤ (critDist p9_poly a) ^ 2 := by
      rw [hsq_eq]; norm_num
    nlinarith
  exact ⟨hsq_eq, hlo⟩

/-- **Theorem 1, Part (2b)**: Certified degree-9 witness separating `c_9` below `1/3`:
`c_9 ≤ 739995707/2224539591 < 1/3`. -/
theorem theorem_1_part2b_c9 :
    IsStrictSendovPoly 9 (66597 / 100000) p9_poly ∧
      (critDist p9_poly (66597 / 100000)) ^ 2 = 8574767951 / 10000000000 ∧
      sendovGapConst 9 ≤ 739995707 / 2224539591 ∧
      (739995707 / 2224539591 : ℝ) < 1 / 3 := by
  have hS := p9_strictSendov
  have hcd := p9_critDist_sq
  have hle := sendovGapConst_le_of_witness (n := 9) (a := 66597 / 100000)
    (R := 9260004293 / 10000000000) (by decide) ⟨by norm_num, by norm_num⟩ hS.isSendovPoly hcd.2
  have hval : (1 - (9260004293 / 10000000000 : ℝ)) / ((66597 / 100000) * (1 - 66597 / 100000)) =
      739995707 / 2224539591 := by norm_num
  rw [hval] at hle
  exact ⟨hS, hcd.1, hle, by norm_num⟩

/-- **Theorem 1, Part (2)**: Combined certified finite-degree records at `n = 30` and `n = 9`. -/
theorem theorem_1_part2_finite_records :
    (sendovGapConst 30 ≤ 235458217 / 835523196 ∧
      (235458217 / 835523196 : ℝ) < 141 / 500 ∧
      (141 / 500 : ℝ) < 7600 / 26477) ∧
    (sendovGapConst 9 ≤ 739995707 / 2224539591 ∧
      (739995707 / 2224539591 : ℝ) < 1 / 3) := by
  have h30 := theorem_1_part2a_c30
  have h9 := theorem_1_part2b_c9
  exact ⟨⟨h30.2.2.1, h30.2.2.2.1, h30.2.2.2.2⟩, ⟨h9.2.2.1, h9.2.2.2⟩⟩

end SendovGap
