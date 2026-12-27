module

public import EGZBelow4.Defs
public import EGZBelow4.GroupRing
public import EGZBelow4.Peeling
public import EGZBelow4.Submult
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 5 (`thm:weighted`): Truncated-Logarithm Basis for Weighted Zero-Sum Constants

This file proves:
1. 1-variable truncated-logarithm and truncated-exponential polynomials `logPoly p`, `expPoly p a`
   in `Polynomial (ZMod p)`, and the exact truncated identity `(1 + t)^{a.val} = sum_{k < p}
   (a^k / k!) • z^k` whenever `t^p = 0` (`one_add_pow_eq_exp_log`), proved cleanly via the
   formal differential equation `(1 + X) H'(X) === a H(X) (mod X^{p-1})`.
2. Linear independence of reduced monomial functions on `Fin n -> ZMod p`
   (`eval_redMonom_linearIndependent`, also reused in `Hollow.lean`).
3. The degree-filtration-preserving truncated-logarithm automorphism `logAut` of
   `GroupRing p (Fin n -> ZMod p)` sending `T_i |-> Z_i` (`logAut_augIdealF_pow`),
   the exact `Z`-monomial expansions `Xbasis_eq_sum_ZmonomF` and `weightedElem_eq_sum_ZmonomF`,
   and the exact reduced moment rank `finrank_span_weightedElem_quot` (`= bW p n W c D`).
4. **Theorem 5 (`thm:weighted`)**: The weighted EGZ bound `sWeightedConst p n W <=
   1 + 2(p - 1) bW p n W c (Dp p n)` (`sWeightedConst_le_bW`), subgroup-coset uniform averaging
   (`momentSum_coset_uniform_ne_zero_iff`), and the concrete signed-weight witnesses
   `s_{+-1}(F_3^2) <= 5`, `s_{+-1}(F_5^4) <= 89`, and `s_{+-1}(F_7^4) <= 133`.
-/

@[expose] public section

namespace EGZBelow4

section TruncatedLog1D

/-- Truncated logarithm polynomial `sum_{j=1}^{p-1} (-1)^{j-1} j^{-1} X^j` in `(ZMod p)[X]`. -/
noncomputable def logPoly (p : ℕ) : Polynomial (ZMod p) :=
  ∑ j ∈ Finset.Ico 1 p, (((-1 : ZMod p) ^ (j - 1) * ((j : ZMod p)⁻¹)) • Polynomial.X ^ j)

/-- Truncated exponential polynomial `sum_{k=0}^{p-1} (a^k / k!) X^k` in `(ZMod p)[X]`. -/
noncomputable def expPoly (p : ℕ) (a : ZMod p) : Polynomial (ZMod p) :=
  ∑ k ∈ Finset.range p, ((a ^ k * (((k.factorial : ℕ) : ZMod p)⁻¹)) • Polynomial.X ^ k)

/-- Truncated exponential without constant term: `sum_{k=1}^{p-1} (1 / k!) X^k`. -/
noncomputable def expPolyNoConst (p : ℕ) : Polynomial (ZMod p) :=
  ∑ k ∈ Finset.Ico 1 p, ((((k.factorial : ℕ) : ZMod p)⁻¹) • Polynomial.X ^ k)

lemma natCast_ne_zero_of_pos_lt_prime {p k : ℕ} [Fact p.Prime] (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
  have hle := Nat.le_of_dvd (by omega : 0 < k) hdvd
  omega

lemma factorial_ne_zero_of_lt_prime {p k : ℕ} [Fact p.Prime] (hkp : k < p) :
    ((k.factorial : ℕ) : ZMod p) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (natCast_ne_zero_of_pos_lt_prime (by omega) hkp) (ih (by omega))

lemma poly_coeff_smul {R : Type*} [CommSemiring R] (c : R) (P : Polynomial R) (m : ℕ) :
    (c • P).coeff m = c * P.coeff m := by
  rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]

lemma poly_coeff_X_mul {R : Type*} [CommSemiring R] (P : Polynomial R) (m : ℕ) :
    (Polynomial.X * P).coeff m = if m = 0 then 0 else P.coeff (m - 1) := by
  cases m with
  | zero => simp
  | succ m => simp [Polynomial.coeff_X_mul]

lemma aeval_eq_sum_range_of_pow_eq_zero {p : ℕ} {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    {t : A} (ht : t ^ p = 0) (P : Polynomial (ZMod p)) :
    Polynomial.aeval t P = ∑ m ∈ Finset.range p, P.coeff m • t ^ m := by
  have hP : P = ∑ m ∈ P.support, P.coeff m • (Polynomial.X : Polynomial (ZMod p)) ^ m := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow P]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.smul_eq_C_mul]
  conv_lhs => rw [hP]
  rw [map_sum]
  have hterm : ∀ m, Polynomial.aeval t (P.coeff m • (Polynomial.X : Polynomial (ZMod p)) ^ m) =
      P.coeff m • t ^ m := fun m => by
    rw [map_smul, map_pow, Polynomial.aeval_X]
  simp_rw [hterm]
  have hvanish : ∀ m, p ≤ m → P.coeff m • t ^ m = 0 := fun m hm => by
    have hsplit : m = p + (m - p) := by omega
    rw [hsplit, pow_add, ht, zero_mul, smul_zero]
  have hsub : P.support ∪ Finset.range p = P.support ∪ Finset.range p := rfl
  rw [Finset.sum_subset Finset.subset_union_left, ← Finset.sum_subset Finset.subset_union_right]
  · intro m _ hm_not
    by_cases hmp : m < p
    · exact (hm_not (Finset.mem_range.mpr hmp)).elim
    · exact hvanish m (by omega)
  · intro m _ hm_not
    have h0 : P.coeff m = 0 := Polynomial.notMem_support_iff.mp hm_not
    rw [h0, zero_smul]

lemma coeff_mul_eq_of_eq_lt {R : Type*} [CommSemiring R] {N : ℕ}
    {P₁ P₂ Q₁ Q₂ : Polynomial R}
    (hP : ∀ m < N, P₁.coeff m = P₂.coeff m)
    (hQ : ∀ m < N, Q₁.coeff m = Q₂.coeff m) :
    ∀ m < N, (P₁ * Q₁).coeff m = (P₂ * Q₂).coeff m := by
  intro m hm
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hsum := Finset.mem_antidiagonal.mp hij
  rw [hP ij.1 (by omega), hQ ij.2 (by omega)]

lemma coeff_logPoly {p m : ℕ} :
    (logPoly p).coeff m =
      if 1 ≤ m ∧ m < p then (-1 : ZMod p) ^ (m - 1) * ((m : ZMod p)⁻¹) else 0 := by
  unfold logPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [poly_coeff_smul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : 1 ≤ m ∧ m < p
  · rw [Finset.sum_eq_single m]
    · simp [hm]
    · intro j _ hjm; exact ite_eq_right (Ne.symm hjm)
    · intro h; exact (h (Finset.mem_Ico.mpr hm)).elim
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjm : m ≠ j := by
      rintro rfl
      exact hm (Finset.mem_Ico.mp hj)
    exact ite_eq_right hjm

lemma coeff_expPoly {p m : ℕ} (a : ZMod p) :
    (expPoly p a).coeff m =
      if m < p then a ^ m * (((m.factorial : ℕ) : ZMod p)⁻¹) else 0 := by
  unfold expPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [poly_coeff_smul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m < p
  · rw [Finset.sum_eq_single m]
    · simp [hm]
    · intro j _ hjm; exact ite_eq_right (Ne.symm hjm)
    · intro h; exact (h (Finset.mem_range.mpr hm)).elim
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjm : m ≠ j := by
      rintro rfl
      exact hm (Finset.mem_range.mp hj)
    exact ite_eq_right hjm

lemma X_dvd_logPoly (p : ℕ) : (Polynomial.X : Polynomial (ZMod p)) ∣ logPoly p := by
  rw [Polynomial.X_dvd_iff, coeff_logPoly]
  simp

lemma coeff_logPoly_pow_eq_zero {p k m : ℕ} (hmk : m < k) :
    ((logPoly p) ^ k).coeff m = 0 := by
  rcases pow_dvd_pow_of_dvd (X_dvd_logPoly p) k with ⟨Q, hQ⟩
  rw [hQ, Polynomial.coeff_X_pow_mul']
  exact ite_eq_right (by omega)

lemma deriv_logPoly {p : ℕ} [Fact p.Prime] :
    Polynomial.derivative (logPoly p) =
      ∑ k ∈ Finset.range (p - 1), ((-1 : ZMod p) ^ k • Polynomial.X ^ k) := by
  have hp : p.Prime := Fact.out
  unfold logPoly
  rw [map_sum]
  have hstep : ∀ j ∈ Finset.Ico 1 p,
      Polynomial.derivative (((-1 : ZMod p) ^ (j - 1) * (j : ZMod p)⁻¹) •
        (Polynomial.X : Polynomial (ZMod p)) ^ j) =
      (-1 : ZMod p) ^ (j - 1) • (Polynomial.X : Polynomial (ZMod p)) ^ (j - 1) := by
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjp⟩
    rw [map_smul, Polynomial.derivative_X_pow, ← Polynomial.smul_eq_C_mul, smul_smul]
    have hmul : ((-1 : ZMod p) ^ (j - 1) * (j : ZMod p)⁻¹) * (j : ZMod p) =
        (-1 : ZMod p) ^ (j - 1) := by
      rw [mul_assoc, inv_mul_cancel₀ (natCast_ne_zero_of_pos_lt_prime hj1 hjp), mul_one]
    rw [hmul]
  rw [Finset.sum_congr rfl hstep]
  refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjp⟩
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ hEq
    rcases Finset.mem_Ico.mp hj₁ with ⟨h1, _⟩
    rcases Finset.mem_Ico.mp hj₂ with ⟨h2, _⟩
    dsimp only at hEq
    omega
  · intro k hk
    have hkp : k < p - 1 := Finset.mem_range.mp hk
    exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
  · intro j _; rfl

lemma coeff_deriv_logPoly {p m : ℕ} [Fact p.Prime] :
    (Polynomial.derivative (logPoly p)).coeff m =
      if m < p - 1 then (-1 : ZMod p) ^ m else 0 := by
  rw [deriv_logPoly, Polynomial.finsetSum_coeff]
  simp_rw [poly_coeff_smul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m < p - 1
  · rw [Finset.sum_eq_single m]
    · simp [hm]
    · intro k _ hkm; exact ite_eq_right (Ne.symm hkm)
    · intro h; exact (h (Finset.mem_range.mpr hm)).elim
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkm : m ≠ k := by rintro rfl; exact hm (Finset.mem_range.mp hk)
    exact ite_eq_right hkm

lemma coeff_one_add_X_mul_deriv_logPoly {p m : ℕ} [Fact p.Prime] (hm : m < p - 1) :
    ((1 + Polynomial.X) * Polynomial.derivative (logPoly p)).coeff m =
      (1 : Polynomial (ZMod p)).coeff m := by
  rw [add_mul, one_mul, Polynomial.coeff_add, poly_coeff_X_mul]
  cases m with
  | zero =>
    simp [coeff_deriv_logPoly, hm]
  | succ m =>
    simp only [↓reduceIte, Nat.add_sub_cancel, coeff_deriv_logPoly, hm,
      show m < p - 1 by omega, Polynomial.coeff_one, show m + 1 ≠ 0 by omega]
    rw [pow_succ]
    ring

lemma deriv_expPoly {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    Polynomial.derivative (expPoly p a) =
      a • (expPoly p a - (a ^ (p - 1) * (((p - 1).factorial : ℕ) : ZMod p)⁻¹) •
        (Polynomial.X : Polynomial (ZMod p)) ^ (p - 1)) := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_le
  have hrange : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
    have hEq : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hEq, Finset.range_add_one]
  have hnotmem : p - 1 ∉ Finset.range (p - 1) := by simp
  have hrhs :
      expPoly p a - (a ^ (p - 1) * (((p - 1).factorial : ℕ) : ZMod p)⁻¹) •
        (Polynomial.X : Polynomial (ZMod p)) ^ (p - 1) =
      ∑ k ∈ Finset.range (p - 1),
        (a ^ k * (((k.factorial : ℕ) : ZMod p)⁻¹)) • (Polynomial.X : Polynomial (ZMod p)) ^ k := by
    unfold expPoly
    rw [hrange, Finset.sum_insert hnotmem, add_sub_cancel_left]
  rw [hrhs, Finset.smul_sum]
  unfold expPoly
  rw [map_sum]
  have hrange0 : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange0, Finset.sum_insert (by simp)]
  have h0 : Polynomial.derivative ((a ^ 0 * (((Nat.factorial 0 : ℕ) : ZMod p)⁻¹)) •
      (Polynomial.X : Polynomial (ZMod p)) ^ 0) = 0 := by
    simp
  rw [h0, zero_add]
  refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkp⟩
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ hEq
    rcases Finset.mem_Ico.mp hk₁ with ⟨h1, _⟩
    rcases Finset.mem_Ico.mp hk₂ with ⟨h2, _⟩
    dsimp only at hEq
    omega
  · intro k hk
    have hkp : k < p - 1 := Finset.mem_range.mp hk
    exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
  · intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkp⟩
    rw [map_smul, Polynomial.derivative_X_pow, ← Polynomial.smul_eq_C_mul, smul_smul, smul_smul]
    congr 1
    have hfac : k.factorial = k * (k - 1).factorial := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      rw [← this]
    have hpow : a ^ k = a * a ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [hfac, Nat.cast_mul, mul_inv, hpow]
    have hk_ne : (k : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt_prime hk1 hkp
    calc
      a * a ^ (k - 1) * ((k : ZMod p)⁻¹ * (((k - 1).factorial : ℕ) : ZMod p)⁻¹) * (k : ZMod p)
          = a * (a ^ (k - 1) * (((k - 1).factorial : ℕ) : ZMod p)⁻¹) *
              ((k : ZMod p)⁻¹ * (k : ZMod p)) := by ring
      _ = a * (a ^ (k - 1) * (((k - 1).factorial : ℕ) : ZMod p)⁻¹) := by
          rw [inv_mul_cancel₀ hk_ne, mul_one]

/-- **Core 1-variable polynomial truncation identity**:
For prime `p`, `a : ZMod p`, and every `m < p`,
`((expPoly p a).comp (logPoly p)).coeff m = ((1 + X) ^ a.val).coeff m`. -/
theorem coeff_expPoly_comp_logPoly {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ∀ m < p, ((expPoly p a).comp (logPoly p)).coeff m =
      ((1 + (Polynomial.X : Polynomial (ZMod p))) ^ a.val).coeff m := by
  have hp : p.Prime := Fact.out
  set F := (expPoly p a).comp (logPoly p)
  set G := (1 + (Polynomial.X : Polynomial (ZMod p))) ^ a.val
  set H := F - G
  have hF0 : F.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, show F = (expPoly p a).comp (logPoly p) from rfl,
      Polynomial.eval_comp]
    have hlog0 : (logPoly p).eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_logPoly]; simp
    rw [hlog0, ← Polynomial.coeff_zero_eq_eval_zero, coeff_expPoly]
    simp [hp.pos]
  have hG0 : G.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [G]
  have hH0 : H.coeff 0 = 0 := by
    simp [H, hF0, hG0]
  have hode_F : ∀ m < p - 1, ((1 + Polynomial.X) * Polynomial.derivative F).coeff m = (a • F).coeff m := by
    intro m hm
    have hderivF : Polynomial.derivative F =
        ((Polynomial.derivative (expPoly p a)).comp (logPoly p)) * Polynomial.derivative (logPoly p) := by
      rw [show F = (expPoly p a).comp (logPoly p) from rfl, Polynomial.derivative_comp, mul_comm]
    rw [hderivF, ← mul_assoc, mul_comm (1 + Polynomial.X), mul_assoc]
    have hcomp_eq : ∀ k < p - 1,
        ((Polynomial.derivative (expPoly p a)).comp (logPoly p)).coeff k = (a • F).coeff k := by
      intro k hk
      rw [deriv_expPoly, Polynomial.smul_comp, Polynomial.sub_comp, Polynomial.smul_comp,
        Polynomial.pow_comp, Polynomial.X_comp, poly_coeff_smul, Polynomial.coeff_sub,
        poly_coeff_smul, coeff_logPoly_pow_eq_zero hk, mul_zero, sub_zero, poly_coeff_smul]
    have hmul_eq := coeff_mul_eq_of_eq_lt
      (N := p - 1)
      hcomp_eq
      (fun k hk => coeff_one_add_X_mul_deriv_logPoly hk)
      m hm
    simpa only [mul_one] using hmul_eq
  have hode_G : (1 + Polynomial.X) * Polynomial.derivative G = a • G := by
    cases ha : a.val with
    | zero =>
      have ha0 : a = 0 := by
        rw [← ZMod.natCast_zmod_val a, ha]; simp
      simp [G, ha0]
    | succ r =>
      have hG_eq : G = (1 + (Polynomial.X : Polynomial (ZMod p))) ^ (r + 1) := by
        simp [G, ha]
      have hderivG : Polynomial.derivative G =
          ((r + 1 : ℕ) : ZMod p) • (1 + (Polynomial.X : Polynomial (ZMod p))) ^ r := by
        rw [hG_eq, Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_one,
          Polynomial.derivative_X, zero_add, mul_one, Nat.add_sub_cancel, ← Polynomial.smul_eq_C_mul]
      have ha_cast : ((r + 1 : ℕ) : ZMod p) = a := by
        rw [← ha, ZMod.natCast_zmod_val]
      rw [hderivG, ha_cast, mul_smul_comm, hG_eq, ← pow_succ']
  have hode_H : ∀ m < p - 1, ((1 + Polynomial.X) * Polynomial.derivative H).coeff m = (a • H).coeff m := by
    intro m hm
    have hsplit : (1 + Polynomial.X) * Polynomial.derivative H =
        (1 + Polynomial.X) * Polynomial.derivative F - (1 + Polynomial.X) * Polynomial.derivative G := by
      simp [H, mul_sub]
    rw [hsplit, Polynomial.coeff_sub, hode_F m hm, hode_G, poly_coeff_smul,
      poly_coeff_smul, poly_coeff_smul, Polynomial.coeff_sub, mul_sub]
  have hH_zero : ∀ m < p, H.coeff m = 0 := by
    intro m
    induction m with
    | zero => intro _; exact hH0
    | succ m ih =>
      intro hm
      have hrec := hode_H m (by omega)
      rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative,
        poly_coeff_X_mul, poly_coeff_smul] at hrec
      have hprev : H.coeff m = 0 := ih (by omega)
      have hXterm : (if m = 0 then (0 : ZMod p) else (Polynomial.derivative H).coeff (m - 1)) = 0 := by
        split_ifs with hm0
        · rfl
        · rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ m), hprev, zero_mul]
      rw [hXterm, add_zero, hprev, mul_zero] at hrec
      have hne : ((m + 1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt_prime (by omega) hm
      have hmul0 : H.coeff (m + 1) * ((m + 1 : ℕ) : ZMod p) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using hrec
      exact (mul_eq_zero.mp hmul0).resolve_right hne
  intro m hm
  have h0 := hH_zero m hm
  simp only [H, Polynomial.coeff_sub, sub_eq_zero] at h0
  exact h0

/-- **Exact truncated-logarithm exponential identity in any commutative `F_p`-algebra**:
If `t^p = 0` and `z = log(1 + t) = aeval t (logPoly p)`, then for every `a : ZMod p`,
`(1 + t)^{a.val} = sum_{k < p} (a^k / k!) • z^k`. -/
theorem one_add_pow_eq_exp_log {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    {t : A} (ht : t ^ p = 0) (a : ZMod p) :
    (1 + t) ^ a.val =
      ∑ k ∈ Finset.range p, (a ^ k * (((k.factorial : ℕ) : ZMod p)⁻¹)) •
        (Polynomial.aeval t (logPoly p)) ^ k := by
  have hL : Polynomial.aeval t ((1 + (Polynomial.X : Polynomial (ZMod p))) ^ a.val) = (1 + t) ^ a.val := by
    simp
  have hR : Polynomial.aeval t ((expPoly p a).comp (logPoly p)) =
      ∑ k ∈ Finset.range p, (a ^ k * (((k.factorial : ℕ) : ZMod p)⁻¹)) •
        (Polynomial.aeval t (logPoly p)) ^ k := by
    rw [Polynomial.aeval_comp]
    unfold expPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_pow, Polynomial.aeval_X]
  rw [← hL, ← hR, aeval_eq_sum_range_of_pow_eq_zero ht, aeval_eq_sum_range_of_pow_eq_zero ht]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [coeff_expPoly_comp_logPoly a m (Finset.mem_range.mp hm)]

/-- Specialization `a = 1`: `t = aeval (log(1 + t)) (expPolyNoConst p)` whenever `t^p = 0`. -/
lemma self_eq_expNoConst_log {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    {t : A} (ht : t ^ p = 0) :
    Polynomial.aeval (Polynomial.aeval t (logPoly p)) (expPolyNoConst p) = t := by
  have hp : p.Prime := Fact.out
  have h1 := one_add_pow_eq_exp_log ht (1 : ZMod p)
  have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  rw [hval1, pow_one] at h1
  have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    have hp2 : 2 ≤ p := hp.two_le
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp)] at h1
  simp only [one_pow, one_mul, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul] at h1
  have hEq : Polynomial.aeval (Polynomial.aeval t (logPoly p)) (expPolyNoConst p) =
      ∑ k ∈ Finset.Ico 1 p, (((k.factorial : ℕ) : ZMod p)⁻¹) •
        (Polynomial.aeval t (logPoly p)) ^ k := by
    unfold expPolyNoConst
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_pow, Polynomial.aeval_X]
  rw [hEq]
  exact (add_left_cancel h1).symm

end TruncatedLog1D

section ReducedMonomialIndependence

/-- **Linear independence of reduced monomial evaluation functions on `F_p^n`**:
If `sum_{alpha in redExpBox (fun _ => p)} u alpha * prod_i (a i)^(alpha i) = 0` for all
`a : Fin n -> ZMod p`, then `u alpha = 0` for every `alpha in redExpBox (fun _ => p)`.
(Also used in `Hollow.lean` for polynomial evaluation codes.) -/
theorem eval_redMonom_eq_zero_of_forall {p n : ℕ} [Fact p.Prime]
    (u : (Fin n → ℕ) → ZMod p)
    (hzero : ∀ a : Fin n → ZMod p,
      ∑ α ∈ redExpBox (fun _ : Fin n => p), u α * ∏ i : Fin n, (a i) ^ (α i) = 0) :
    ∀ α ∈ redExpBox (fun _ : Fin n => p), u α = 0 := by
  have hp : p.Prime := Fact.out
  induction n with
  | zero =>
    intro α hα
    have hbox : redExpBox (fun _ : Fin 0 => p) = {α} := by
      ext β
      simp only [mem_redExpBox, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · rintro rfl; intro i; exact Fin.elim0 i
    have h0 := hzero Fin.elim0
    rw [hbox, Finset.sum_singleton] at h0
    simpa using h0
  | succ n ih =>
    intro α hα
    have hα_lt : ∀ i, α i < p := mem_redExpBox.mp hα
    -- Fix the first coordinate `k < p` and view the sum as a univariate polynomial in `a 0`.
    let coeffFun : ℕ → (Fin n → ZMod p) → ZMod p := fun k x =>
      ∑ α' ∈ redExpBox (fun _ : Fin n => p),
        u (Fin.cons k α') * ∏ i : Fin n, (x i) ^ (α' i)
    have hcoeff_zero : ∀ (x : Fin n → ZMod p) (k : ℕ), k < p → coeffFun k x = 0 := by
      intro x
      let P : Polynomial (ZMod p) :=
        ∑ k ∈ Finset.range p, coeffFun k x • (Polynomial.X : Polynomial (ZMod p)) ^ k
      have hP_coeff : ∀ k, P.coeff k = if k < p then coeffFun k x else 0 := by
        intro k
        unfold P
        rw [Polynomial.finsetSum_coeff]
        simp_rw [poly_coeff_smul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        by_cases hk : k < p
        · rw [Finset.sum_eq_single k]
          · simp [hk]
          · intro j _ hjk; exact ite_eq_right (Ne.symm hjk)
          · intro h; exact (h (Finset.mem_range.mpr hk)).elim
        · rw [ite_eq_right hk]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjk : k ≠ j := by rintro rfl; exact hk (Finset.mem_range.mp hj)
          exact ite_eq_right hjk
      have hP_eval : ∀ t : ZMod p, P.eval t = 0 := by
        intro t
        have hbox_equiv :
            ∑ β ∈ redExpBox (fun _ : Fin (n + 1) => p),
              u β * ∏ i : Fin (n + 1), (Fin.cons t x i) ^ (β i) =
            ∑ k ∈ Finset.range p,
              ∑ α' ∈ redExpBox (fun _ : Fin n => p),
                u (Fin.cons k α') * (t ^ k * ∏ i : Fin n, (x i) ^ (α' i)) := by
          rw [← Finset.sum_product']
          refine Finset.sum_nbij (fun β => (β 0, fun i : Fin n => β i.succ)) ?_ ?_ ?_ ?_
          · intro β hβ
            have hlt := mem_redExpBox.mp hβ
            exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hlt 0),
              mem_redExpBox.mpr fun i => hlt i.succ⟩
          · intro β₁ _ β₂ _ hEq
            have h0 := congrArg Prod.fst hEq
            have htl := congrArg Prod.snd hEq
            ext i
            refine Fin.cases ?_ ?_ i
            · exact h0
            · intro j; exact congrFun htl j
          · rintro ⟨k, α'⟩ hmem
            rcases Finset.mem_product.mp hmem with ⟨hk, hα'⟩
            refine ⟨Fin.cons k α', mem_redExpBox.mpr fun i => ?_, ?_⟩
            · refine Fin.cases ?_ ?_ i
              · simpa using Finset.mem_range.mp hk
              · intro j; simpa using (mem_redExpBox.mp hα') j
            · ext <;> simp
          · intro β _
            have hcons : Fin.cons (β 0) (fun i : Fin n => β i.succ) = β := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [hcons, Fin.prod_univ_succ]
            simp
        have hPeval_eq : P.eval t =
            ∑ k ∈ Finset.range p, coeffFun k x * t ^ k := by
          unfold P
          change Polynomial.evalRingHom t _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          change (coeffFun k x • (Polynomial.X : Polynomial (ZMod p)) ^ k).eval t = _
          simp [Polynomial.smul_eq_C_mul]
        rw [hPeval_eq]
        have hstep := hzero (Fin.cons t x)
        rw [hbox_equiv] at hstep
        rw [← hstep]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold coeffFun
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α' _ => ?_
        ring
      have hP0 : P = 0 := by
        by_contra hne
        have hdeg : P.natDegree < p := by
          apply lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
          rw [Finset.fold_max_lt]
          refine ⟨hp.pos, fun k hk => ?_⟩
          have hklt := Finset.mem_range.mp hk
          exact (Polynomial.natDegree_smul_le _ _).trans_lt
            ((Polynomial.natDegree_X_pow_le k).trans_lt hklt)
        have hsub : (Finset.univ : Finset (ZMod p)).val ⊆ P.roots := by
          intro t _
          exact (Polynomial.mem_roots hne).mpr (hP_eval t)
        have hle := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
        have hroots_le := Polynomial.card_roots' P
        have hcard_zmod : (Finset.univ : Finset (ZMod p)).val.card = p := by
          simp [ZMod.card]
        omega
      intro k hk
      have hc := hP_coeff k
      rw [hP0, Polynomial.coeff_zero, ite_eq_left hk] at hc
      exact hc.symm
    -- Now apply the inductive hypothesis to `u' α' := u (Fin.cons (α 0) α')`.
    have hα0_lt : α 0 < p := hα_lt 0
    have hα'_mem : (fun i : Fin n => α i.succ) ∈ redExpBox (fun _ : Fin n => p) :=
      mem_redExpBox.mpr fun i => hα_lt i.succ
    have hcons : Fin.cons (α 0) (fun i : Fin n => α i.succ) = α := by
      ext i; refine Fin.cases rfl (fun _ => rfl) i
    have hres := ih (fun α' => u (Fin.cons (α 0) α')) (fun x => hcoeff_zero x (α 0) hα0_lt)
      (fun i => α i.succ) hα'_mem
    rwa [hcons] at hres

end ReducedMonomialIndependence

section TruncatedLogAutomorphism

/-- Canonical `AddEquiv` between `PGroup p (fun _ : Fin n => 1)` and `Fin n -> ZMod p`. -/
def pgroupOneEquiv (p n : ℕ) : PGroup p (fun _ : Fin n => 1) ≃+ (Fin n → ZMod p) :=
  AddEquiv.piCongrRight fun _ => (ZMod.ringEquivCongr (pow_one p)).toAddEquiv

/-- Induced `ZMod p`-algebra equivalence `GroupRing p (PGroup p 1) ≃ₐ[ZMod p] GroupRing p (Fin n -> ZMod p)`. -/
noncomputable def groupRingOneEquiv (p n : ℕ) :
    GroupRing p (PGroup p (fun _ : Fin n => 1)) ≃ₐ[ZMod p] GroupRing p (Fin n → ZMod p) :=
  AddMonoidAlgebra.domCongr (ZMod p) (ZMod p) (pgroupOneEquiv p n)

/-- Coordinate generator `X_i` in `GroupRing p (Fin n -> ZMod p)`. -/
noncomputable def XgenF (p n : ℕ) (i : Fin n) : GroupRing p (Fin n → ZMod p) :=
  Xbasis (Pi.single i (1 : ZMod p))

/-- Nilpotent generator `T_i = X_i - 1` in `GroupRing p (Fin n -> ZMod p)`. -/
noncomputable def TgenF (p n : ℕ) (i : Fin n) : GroupRing p (Fin n → ZMod p) :=
  XgenF p n i - 1

/-- Monomial `T^alpha = prod_i T_i^{alpha i}` in `GroupRing p (Fin n -> ZMod p)`. -/
noncomputable def TmonomF (p n : ℕ) (α : Fin n → ℕ) : GroupRing p (Fin n → ZMod p) :=
  ∏ i : Fin n, (TgenF p n i) ^ (α i)

/-- Truncated-logarithm generator `Z_i = sum_{j=1}^{p-1} (-1)^{j-1} j^{-1} T_i^j`. -/
noncomputable def ZgenF (p n : ℕ) (i : Fin n) : GroupRing p (Fin n → ZMod p) :=
  Polynomial.aeval (TgenF p n i) (logPoly p)

/-- Logarithmic monomial `Z^alpha = prod_i Z_i^{alpha i}`. -/
noncomputable def ZmonomF (p n : ℕ) (α : Fin n → ℕ) : GroupRing p (Fin n → ZMod p) :=
  ∏ i : Fin n, (ZgenF p n i) ^ (α i)

/-- Augmentation ideal `J = ker(augHom)` in `GroupRing p (Fin n -> ZMod p)`. -/
noncomputable def augIdealF (p n : ℕ) : Ideal (GroupRing p (Fin n → ZMod p)) :=
  RingHom.ker (augHom p (Fin n → ZMod p))

lemma groupRingOneEquiv_Xbasis (p n : ℕ) (g : PGroup p (fun _ : Fin n => 1)) :
    groupRingOneEquiv p n (Xbasis g) = Xbasis (pgroupOneEquiv p n g) := by
  simp [groupRingOneEquiv, Xbasis]

lemma groupRingOneEquiv_Tgen (p n : ℕ) (i : Fin n) :
    groupRingOneEquiv p n (Tgen p (fun _ : Fin n => 1) i) = TgenF p n i := by
  unfold Tgen Xgen TgenF XgenF
  rw [map_sub, map_one, groupRingOneEquiv_Xbasis]
  congr 2
  ext j
  by_cases hji : j = i
  · subst hji; simp [pgroupOneEquiv]
  · simp [pgroupOneEquiv, Pi.single_eq_of_ne hji]

lemma groupRingOneEquiv_Tmonom (p n : ℕ) (α : Fin n → ℕ) :
    groupRingOneEquiv p n (Tmonom p (fun _ : Fin n => 1) α) = TmonomF p n α := by
  unfold Tmonom TmonomF
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, groupRingOneEquiv_Tgen]

lemma augHom_comp_groupRingOneEquiv (p n : ℕ) (x : GroupRing p (PGroup p (fun _ : Fin n => 1))) :
    augHom p (Fin n → ZMod p) (groupRingOneEquiv p n x) =
      augHom p (PGroup p (fun _ : Fin n => 1)) x := by
  induction x using AddMonoidAlgebra.induction_on with
  | of g =>
    change augHom p (Fin n → ZMod p) (groupRingOneEquiv p n (Xbasis g)) =
      augHom p (PGroup p (fun _ : Fin n => 1)) (Xbasis g)
    rw [groupRingOneEquiv_Xbasis, augHom_Xbasis, augHom_Xbasis]
  | add x y ihx ihy => simp [ihx, ihy]
  | smul r x ihx => simp [map_smul, ihx]

lemma mem_ideal_map_algEquiv {R A B : Type*} [CommSemiring R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (I : Ideal A) (y : B) :
    y ∈ Ideal.map (e : A →+* B) I ↔ e.symm y ∈ I := by
  constructor
  · intro hy
    have h1 : y ∈ Ideal.map e.toRingHom I := hy
    rcases (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp h1 with ⟨x, hx, hxy⟩
    have hx' : e.symm y = x := by
      apply e.injective
      simpa using hxy.symm
    rwa [hx']
  · intro hy
    have h1 : e (e.symm y) ∈ Ideal.map e.toRingHom I := Ideal.mem_map_of_mem e.toRingHom hy
    simpa using h1

lemma groupRingOneEquiv_augIdeal_pow {p n : ℕ} [Fact p.Prime] (d : ℕ) :
    Ideal.map (groupRingOneEquiv p n : _ →+* _) (augIdeal p (fun _ : Fin n => 1) ^ d) =
      augIdealF p n ^ d := by
  rw [Ideal.map_pow]
  congr 1
  ext y
  rw [mem_ideal_map_algEquiv, augIdeal_eq_ker_augHom, RingHom.mem_ker, augIdealF, RingHom.mem_ker]
  have h := augHom_comp_groupRingOneEquiv p n ((groupRingOneEquiv p n).symm y)
  rw [(groupRingOneEquiv p n).apply_symm_apply] at h
  rw [h]
  rfl

lemma TgenF_pow_eq_zero {p n : ℕ} [Fact p.Prime] (i : Fin n) :
    (TgenF p n i) ^ p = 0 := by
  rw [← groupRingOneEquiv_Tgen, ← map_pow]
  have h0 := Tgen_pow_eq_zero (p := p) (fun _ : Fin n => 1) i
  simp only [pow_one] at h0
  rw [h0, map_zero]

lemma ZgenF_pow_eq_zero {p n : ℕ} [Fact p.Prime] (i : Fin n) :
    (ZgenF p n i) ^ p = 0 := by
  rcases X_dvd_logPoly p with ⟨Q, hQ⟩
  unfold ZgenF
  rw [hQ, map_mul, Polynomial.aeval_X, mul_pow, TgenF_pow_eq_zero, zero_mul]

lemma linearIndependent_TmonomF {p n : ℕ} [Fact p.Prime] :
    LinearIndependent (ZMod p)
      (fun α : {α : Fin n → ℕ // α ∈ redExpBox (fun _ : Fin n => p)} => TmonomF p n α.1) := by
  have hq : qOf p (fun _ : Fin n => 1) = fun _ => p := by ext i; simp [qOf]
  have hli := (linearIndependent_Tmonom (p := p) (fun _ : Fin n => 1)).map'
    (groupRingOneEquiv p n).toLinearMap (groupRingOneEquiv p n).toLinearEquiv.ker
  have hfun : (fun α : {α : Fin n → ℕ // α ∈ redExpBox (fun _ : Fin n => p)} => TmonomF p n α.1) =
      (fun α : {α : Fin n → ℕ // α ∈ redExpBox (qOf p (fun _ : Fin n => 1))} =>
        (groupRingOneEquiv p n).toLinearMap (Tmonom p (fun _ : Fin n => 1) α.1)) ∘
        (fun α => ⟨α.1, by rw [hq]; exact α.2⟩) := by
    funext α
    exact (groupRingOneEquiv_Tmonom p n α.1).symm
  rw [hfun]
  exact hli.comp _ (fun a b h => Subtype.ext (Subtype.mk.inj h))

lemma span_TmonomF_eq_top {p n : ℕ} [Fact p.Prime] :
    Submodule.span (ZMod p) (Set.range fun α : {α : Fin n → ℕ // α ∈ redExpBox (fun _ : Fin n => p)} =>
      TmonomF p n α.1) = ⊤ := by
  have hp : p.Prime := Fact.out
  have hcard : Fintype.card {α : Fin n → ℕ // α ∈ redExpBox (fun _ : Fin n => p)} =
      Module.finrank (ZMod p) (GroupRing p (Fin n → ZMod p)) := by
    rw [Fintype.card_coe, card_redExpBox, finrank_groupRing]
    simp [ZMod.card]
  exact Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card linearIndependent_TmonomF).trans hcard)

lemma augIdealF_pow_eq_span {p n : ℕ} [Fact p.Prime] (d : ℕ) :
    (augIdealF p n ^ d).restrictScalars (ZMod p) =
      Submodule.span (ZMod p)
        (TmonomF p n '' {α : Fin n → ℕ | α ∈ redExpBox (fun _ : Fin n => p) ∧ d ≤ expDeg α}) := by
  have hq : qOf p (fun _ : Fin n => 1) = fun _ => p := by ext i; simp [qOf]
  have hmap := groupRingOneEquiv_augIdeal_pow (p := p) (n := n) d
  have hspan := augIdeal_pow_eq_span (p := p) (fun _ : Fin n => 1) d
  ext y
  change y ∈ augIdealF p n ^ d ↔ _
  rw [← hmap, mem_ideal_map_algEquiv]
  constructor
  · intro hx
    have hx' : (groupRingOneEquiv p n).symm y ∈ (augIdeal p (fun _ : Fin n => 1) ^ d).restrictScalars (ZMod p) := hx
    rw [hspan] at hx'
    have hmem : (groupRingOneEquiv p n).toLinearMap ((groupRingOneEquiv p n).symm y) ∈
        Submodule.map (groupRingOneEquiv p n).toLinearMap
          (Submodule.span (ZMod p)
            (Tmonom p (fun _ : Fin n => 1) ''
              {α : Fin n → ℕ | α ∈ redExpBox (qOf p (fun _ : Fin n => 1)) ∧ d ≤ expDeg α})) :=
      Submodule.mem_map_of_mem hx'
    rw [Submodule.map_span] at hmem
    have himg : (groupRingOneEquiv p n).toLinearMap ''
        (Tmonom p (fun _ : Fin n => 1) ''
          {α : Fin n → ℕ | α ∈ redExpBox (qOf p (fun _ : Fin n => 1)) ∧ d ≤ expDeg α}) =
        TmonomF p n '' {α : Fin n → ℕ | α ∈ redExpBox (fun _ : Fin n => p) ∧ d ≤ expDeg α} := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, hq]
      constructor
      · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
        exact ⟨α, hα, (groupRingOneEquiv_Tmonom p n α).symm⟩
      · rintro ⟨α, hα, rfl⟩
        exact ⟨Tmonom p (fun _ : Fin n => 1) α, ⟨α, hα, rfl⟩,
          groupRingOneEquiv_Tmonom p n α⟩
    rw [himg] at hmem
    simpa using hmem
  · intro hy
    change (groupRingOneEquiv p n).symm y ∈ (augIdeal p (fun _ : Fin n => 1) ^ d).restrictScalars (ZMod p)
    rw [hspan]
    have hmem : (groupRingOneEquiv p n).symm.toLinearMap y ∈
        Submodule.map (groupRingOneEquiv p n).symm.toLinearMap
          (Submodule.span (ZMod p)
            (TmonomF p n '' {α : Fin n → ℕ | α ∈ redExpBox (fun _ : Fin n => p) ∧ d ≤ expDeg α})) :=
      Submodule.mem_map_of_mem hy
    rw [Submodule.map_span] at hmem
    have himg : (groupRingOneEquiv p n).symm.toLinearMap ''
        (TmonomF p n '' {α : Fin n → ℕ | α ∈ redExpBox (fun _ : Fin n => p) ∧ d ≤ expDeg α}) =
        Tmonom p (fun _ : Fin n => 1) ''
          {α : Fin n → ℕ | α ∈ redExpBox (qOf p (fun _ : Fin n => 1)) ∧ d ≤ expDeg α} := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, hq]
      constructor
      · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
        refine ⟨α, hα, ?_⟩
        exact (groupRingOneEquiv p n).injective
          (by simp [groupRingOneEquiv_Tmonom])
      · rintro ⟨α, hα, rfl⟩
        exact ⟨TmonomF p n α, ⟨α, hα, rfl⟩,
          (groupRingOneEquiv p n).injective (by simp [groupRingOneEquiv_Tmonom])⟩
    rwa [himg] at hmem

/-- Helper: constructing an `AlgHom` on `GroupRing p (Fin n -> ZMod p)` by specifying
`p`-nilpotent images for the generators `T_i`. -/
noncomputable def groupRingLift {p n : ℕ} [Fact p.Prime]
    (v : Fin n → GroupRing p (Fin n → ZMod p)) (hv : ∀ i, (v i) ^ p = 0) :
    GroupRing p (Fin n → ZMod p) →ₐ[ZMod p] GroupRing p (Fin n → ZMod p) := by
  have hp : p.Prime := Fact.out
  haveI : CharP (GroupRing p (Fin n → ZMod p)) p := charP_groupRing p (Fin n → ZMod p)
  have h1pow : ∀ i : Fin n, (1 + v i) ^ p = 1 := fun i => by
    rw [add_pow_char, one_pow, hv i, add_zero]
  have hpow_add : ∀ (i : Fin n) (x y : ZMod p),
      (1 + v i) ^ (x + y).val = (1 + v i) ^ x.val * (1 + v i) ^ y.val := by
    intro i x y
    rw [← pow_add, ZMod.val_add]
    have hdiv := (Nat.div_add_mod (x.val + y.val) p).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, h1pow i, one_pow, one_mul]
  let f : Multiplicative (Fin n → ZMod p) →* GroupRing p (Fin n → ZMod p) :=
    { toFun := fun a => ∏ i : Fin n, (1 + v i) ^ (Multiplicative.toAdd a i).val
      map_one' := by simp
      map_mul' := fun a b => by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        exact hpow_add i (Multiplicative.toAdd a i) (Multiplicative.toAdd b i) }
  exact AddMonoidAlgebra.lift (ZMod p) (GroupRing p (Fin n → ZMod p)) (Fin n → ZMod p) f

lemma groupRingLift_TgenF {p n : ℕ} [Fact p.Prime]
    (v : Fin n → GroupRing p (Fin n → ZMod p)) (hv : ∀ i, (v i) ^ p = 0) (i : Fin n) :
    groupRingLift v hv (TgenF p n i) = v i := by
  have hp : p.Prime := Fact.out
  unfold TgenF XgenF Xbasis groupRingLift
  rw [map_sub, map_one, AddMonoidAlgebra.lift_single, one_smul]
  change (∏ j : Fin n, (1 + v j) ^ ((Pi.single i (1 : ZMod p) : Fin n → ZMod p) j).val) - 1 = v i
  rw [Finset.prod_eq_single i]
  · simp only [Pi.single_eq_same, ZMod.val_one, pow_one, add_sub_cancel_left]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro h
    exact (h (Finset.mem_univ i)).elim

lemma groupRing_algHom_ext {p n : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (f g : GroupRing p (Fin n → ZMod p) →ₐ[ZMod p] A)
    (h : ∀ i : Fin n, f (TgenF p n i) = g (TgenF p n i)) : f = g := by
  apply AlgHom.ext
  intro x
  have hx : x ∈ Submodule.span (ZMod p)
      (Set.range fun α : {α : Fin n → ℕ // α ∈ redExpBox (fun _ : Fin n => p)} =>
        TmonomF p n α.1) := by
    rw [span_TmonomF_eq_top]; trivial
  have hlin : f x = g x := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨α, rfl⟩
      unfold TmonomF
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow, h i]
    · simp
    · intro a b _ _ iha ihb; rw [map_add, map_add, iha, ihb]
    · intro r a _ iha; rw [map_smul, map_smul, iha]
  exact hlin

/-- Forward truncated-logarithm algebra endomorphism `T_i |-> Z_i`. -/
noncomputable def logHom (p n : ℕ) [Fact p.Prime] :
    GroupRing p (Fin n → ZMod p) →ₐ[ZMod p] GroupRing p (Fin n → ZMod p) :=
  groupRingLift (ZgenF p n) (ZgenF_pow_eq_zero (p := p) (n := n))

/-- Inverse truncated-exponential algebra endomorphism `T_i |-> sum_{k=1}^{p-1} (1/k!) T_i^k`. -/
noncomputable def expHom (p n : ℕ) [Fact p.Prime] :
    GroupRing p (Fin n → ZMod p) →ₐ[ZMod p] GroupRing p (Fin n → ZMod p) :=
  groupRingLift
    (fun i => Polynomial.aeval (TgenF p n i) (expPolyNoConst p))
    (fun i => by
      have hXdvd : (Polynomial.X : Polynomial (ZMod p)) ∣ expPolyNoConst p := by
        rw [Polynomial.X_dvd_iff]
        unfold expPolyNoConst
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        rw [poly_coeff_smul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
      rcases hXdvd with ⟨Q, hQ⟩
      rw [hQ, map_mul, Polynomial.aeval_X, mul_pow, TgenF_pow_eq_zero, zero_mul])

/-- **Theorem 5 truncated-logarithm automorphism `logAut : R ≃ₐ[F_p] R`** sending `T_i |-> Z_i`. -/
noncomputable def logAut (p n : ℕ) [Fact p.Prime] :
    GroupRing p (Fin n → ZMod p) ≃ₐ[ZMod p] GroupRing p (Fin n → ZMod p) := by
  have hcomp : (logHom p n).comp (expHom p n) = AlgHom.id (ZMod p) _ := by
    apply groupRing_algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    unfold expHom
    rw [groupRingLift_TgenF]
    have hmap : logHom p n (Polynomial.aeval (TgenF p n i) (expPolyNoConst p)) =
        Polynomial.aeval (logHom p n (TgenF p n i)) (expPolyNoConst p) := by
      rw [← Polynomial.aeval_algHom_apply]
    rw [hmap]
    unfold logHom
    rw [groupRingLift_TgenF]
    exact self_eq_expNoConst_log (TgenF_pow_eq_zero (p := p) (n := n) i)
  have hsurj : Function.Surjective (logHom p n).toLinearMap := fun y =>
    ⟨expHom p n y, by
      have := AlgHom.congr_fun hcomp y
      simpa using this⟩
  have hinj : Function.Injective (logHom p n).toLinearMap :=
    LinearMap.injective_iff_surjective.mpr hsurj
  have hleft : ∀ x, expHom p n (logHom p n x) = x := fun x => by
    apply hinj
    have := AlgHom.congr_fun hcomp (logHom p n x)
    simpa using this
  have hright : ∀ y, logHom p n (expHom p n y) = y := fun y => by
    have := AlgHom.congr_fun hcomp y
    simpa using this
  exact AlgEquiv.ofAlgHom (logHom p n) (expHom p n)
    (AlgHom.ext hright) (AlgHom.ext hleft)

lemma logAut_TgenF {p n : ℕ} [Fact p.Prime] (i : Fin n) :
    logAut p n (TgenF p n i) = ZgenF p n i := by
  change logHom p n (TgenF p n i) = ZgenF p n i
  exact groupRingLift_TgenF _ _ i

lemma logAut_TmonomF {p n : ℕ} [Fact p.Prime] (α : Fin n → ℕ) :
    logAut p n (TmonomF p n α) = ZmonomF p n α := by
  unfold TmonomF ZmonomF
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, logAut_TgenF]

lemma ZgenF_mem_augIdealF {p n : ℕ} [Fact p.Prime] (i : Fin n) :
    ZgenF p n i ∈ augIdealF p n := by
  rw [augIdealF, RingHom.mem_ker]
  have hT0 : augHom p (Fin n → ZMod p) (TgenF p n i) = 0 := by
    unfold TgenF XgenF
    simp [augHom_Xbasis]
  rcases X_dvd_logPoly p with ⟨Q, hQ⟩
  unfold ZgenF
  rw [hQ, map_mul, Polynomial.aeval_X, map_mul, hT0, zero_mul]

/-- `logAut` preserves every power `J^d` of the augmentation ideal! -/
theorem logAut_augIdealF_pow {p n : ℕ} [Fact p.Prime] (d : ℕ) :
    Ideal.map (logAut p n : _ →+* _) (augIdealF p n ^ d) = augIdealF p n ^ d := by
  have hT_mem : ∀ i, TgenF p n i ∈ augIdealF p n := fun i => by
    rw [augIdealF, RingHom.mem_ker]; unfold TgenF XgenF; simp [augHom_Xbasis]
  have hlog_le : Ideal.map (logAut p n : _ →+* _) (augIdealF p n) ≤ augIdealF p n := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change logAut p n x ∈ augIdealF p n
    have hx' : x ∈ (augIdealF p n ^ 1).restrictScalars (ZMod p) := by simpa using hx
    rw [augIdealF_pow_eq_span 1] at hx'
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨α, ⟨_, hdeg⟩, rfl⟩
      rw [logAut_TmonomF]
      have hex : ∃ i : Fin n, 1 ≤ α i := by
        by_contra h0
        push Not at h0
        have : expDeg α = 0 := by
          unfold expDeg
          refine Finset.sum_eq_zero fun i _ => ?_
          have := h0 i; omega
        omega
      rcases hex with ⟨i, hi⟩
      unfold ZmonomF
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hpow : (ZgenF p n i) ^ (α i) = ZgenF p n i * (ZgenF p n i) ^ (α i - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hi]
      rw [hpow, mul_assoc]
      exact Ideal.mul_mem_right _ _ (ZgenF_mem_augIdealF i)
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
    · intro r a _ ha; rw [map_smul, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ ha
  have hexp_mem : ∀ i, (logAut p n).symm (TgenF p n i) ∈ augIdealF p n := fun i => by
    change expHom p n (TgenF p n i) ∈ augIdealF p n
    unfold expHom
    rw [groupRingLift_TgenF]
    have hXdvd : (Polynomial.X : Polynomial (ZMod p)) ∣ expPolyNoConst p := by
      rw [Polynomial.X_dvd_iff]
      unfold expPolyNoConst
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      rw [poly_coeff_smul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]
    rcases hXdvd with ⟨Q, hQ⟩
    rw [hQ, map_mul, Polynomial.aeval_X]
    exact Ideal.mul_mem_right _ _ (hT_mem i)
  have hexp_le : ∀ x ∈ augIdealF p n, (logAut p n).symm x ∈ augIdealF p n := by
    intro x hx
    have hx' : x ∈ (augIdealF p n ^ 1).restrictScalars (ZMod p) := by simpa using hx
    rw [augIdealF_pow_eq_span 1] at hx'
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨α, ⟨_, hdeg⟩, rfl⟩
      unfold TmonomF
      rw [map_prod]
      have hex : ∃ i : Fin n, 1 ≤ α i := by
        by_contra h0
        push Not at h0
        have : expDeg α = 0 := by
          unfold expDeg
          refine Finset.sum_eq_zero fun i _ => ?_
          have := h0 i; omega
        omega
      rcases hex with ⟨i, hi⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), map_pow]
      have hpow : ((logAut p n).symm (TgenF p n i)) ^ (α i) =
          (logAut p n).symm (TgenF p n i) * ((logAut p n).symm (TgenF p n i)) ^ (α i - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hi]
      rw [hpow, mul_assoc]
      exact Ideal.mul_mem_right _ _ (hexp_mem i)
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
    · intro r a _ ha; rw [map_smul, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ ha
  have h1 : Ideal.map (logAut p n : _ →+* _) (augIdealF p n) = augIdealF p n := by
    apply le_antisymm hlog_le
    intro y hy
    rw [mem_ideal_map_algEquiv]
    exact hexp_le y hy
  rw [Ideal.map_pow, h1]

lemma linearIndependent_ZmonomF {p n : ℕ} [Fact p.Prime] :
    LinearIndependent (ZMod p)
      (fun α : {α : Fin n → ℕ // α ∈ redExpBox (fun _ : Fin n => p)} => ZmonomF p n α.1) := by
  have hli := linearIndependent_TmonomF (p := p) (n := n)
  have hmap := hli.map' (logAut p n).toLinearMap (logAut p n).toLinearEquiv.ker
  have heq : (fun α : {α : Fin n → ℕ // α ∈ redExpBox (fun _ : Fin n => p)} => ZmonomF p n α.1) =
      (fun α => (logAut p n).toLinearMap (TmonomF p n α.1)) := by
    funext α; exact (logAut_TmonomF (p := p) α.1).symm
  rwa [heq]

lemma augIdealF_pow_eq_span_ZmonomF {p n : ℕ} [Fact p.Prime] (d : ℕ) :
    (augIdealF p n ^ d).restrictScalars (ZMod p) =
      Submodule.span (ZMod p)
        (ZmonomF p n '' {α : Fin n → ℕ | α ∈ redExpBox (fun _ : Fin n => p) ∧ d ≤ expDeg α}) := by
  have hmap := logAut_augIdealF_pow (p := p) (n := n) d
  have hT := augIdealF_pow_eq_span (p := p) (n := n) d
  ext y
  change y ∈ augIdealF p n ^ d ↔ _
  rw [← hmap, mem_ideal_map_algEquiv]
  constructor
  · intro hx
    have hx' : (logAut p n).symm y ∈ (augIdealF p n ^ d).restrictScalars (ZMod p) := hx
    rw [hT] at hx'
    have hmem : (logAut p n).toLinearMap ((logAut p n).symm y) ∈
        Submodule.map (logAut p n).toLinearMap
          (Submodule.span (ZMod p)
            (TmonomF p n '' {α : Fin n → ℕ | α ∈ redExpBox (fun _ : Fin n => p) ∧ d ≤ expDeg α})) :=
      Submodule.mem_map_of_mem hx'
    rw [Submodule.map_span] at hmem
    have himg : (logAut p n).toLinearMap ''
        (TmonomF p n '' {α : Fin n → ℕ | α ∈ redExpBox (fun _ : Fin n => p) ∧ d ≤ expDeg α}) =
        ZmonomF p n '' {α : Fin n → ℕ | α ∈ redExpBox (fun _ : Fin n => p) ∧ d ≤ expDeg α} := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
        exact ⟨α, hα, (logAut_TmonomF (p := p) α).symm⟩
      · rintro ⟨α, hα, rfl⟩
        exact ⟨TmonomF p n α, ⟨α, hα, rfl⟩, logAut_TmonomF (p := p) α⟩
    rw [himg] at hmem
    simpa using hmem
  · intro hy
    change (logAut p n).symm y ∈ (augIdealF p n ^ d).restrictScalars (ZMod p)
    rw [hT]
    have hmem : (logAut p n).symm.toLinearMap y ∈
        Submodule.map (logAut p n).symm.toLinearMap
          (Submodule.span (ZMod p)
            (ZmonomF p n '' {α : Fin n → ℕ | α ∈ redExpBox (fun _ : Fin n => p) ∧ d ≤ expDeg α})) :=
      Submodule.mem_map_of_mem hy
    rw [Submodule.map_span] at hmem
    have himg : (logAut p n).symm.toLinearMap ''
        (ZmonomF p n '' {α : Fin n → ℕ | α ∈ redExpBox (fun _ : Fin n => p) ∧ d ≤ expDeg α}) =
        TmonomF p n '' {α : Fin n → ℕ | α ∈ redExpBox (fun _ : Fin n => p) ∧ d ≤ expDeg α} := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
        exact ⟨α, hα, (logAut p n).injective (by simp [logAut_TmonomF])⟩
      · rintro ⟨α, hα, rfl⟩
        exact ⟨ZmonomF p n α, ⟨α, hα, rfl⟩,
          (logAut p n).injective (by simp [logAut_TmonomF])⟩
    rwa [himg] at hmem

/-- Exact `Z`-basis expansion of `X^a` in `GroupRing p (Fin n -> ZMod p)`:
`X^a = sum_{alpha in redExpBox} (prod_i (a_i^{alpha_i} / alpha_i!)) • Z^alpha`. -/
theorem Xbasis_eq_sum_ZmonomF {p n : ℕ} [Fact p.Prime] (a : Fin n → ZMod p) :
    (Xbasis a : GroupRing p (Fin n → ZMod p)) =
      ∑ α ∈ redExpBox (fun _ : Fin n => p),
        (∏ i : Fin n, (a i) ^ (α i) * (((α i).factorial : ℕ) : ZMod p)⁻¹) • ZmonomF p n α := by
  have hsum : a = ∑ i : Fin n, (a i).val • (Pi.single i (1 : ZMod p) : Fin n → ZMod p) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hprod : (Xbasis a : GroupRing p (Fin n → ZMod p)) =
      ∏ i : Fin n, (1 + TgenF p n i) ^ (a i).val := by
    conv_lhs => rw [hsum]
    rw [Xbasis_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Xbasis_nsmul]
    have hXT : XgenF p n i = 1 + TgenF p n i := by unfold TgenF; ring
    exact congrArg (· ^ (a i).val) hXT
  rw [hprod]
  have hfac : ∀ i : Fin n, (1 + TgenF p n i) ^ (a i).val =
      ∑ k ∈ Finset.range p,
        ((a i) ^ k * (((k.factorial : ℕ) : ZMod p)⁻¹)) • (ZgenF p n i) ^ k := fun i =>
    one_add_pow_eq_exp_log (TgenF_pow_eq_zero (p := p) (n := n) i) (a i)
  calc
    ∏ i : Fin n, (1 + TgenF p n i) ^ (a i).val
        = ∏ i : Fin n, ∑ k ∈ Finset.range p,
            ((a i) ^ k * (((k.factorial : ℕ) : ZMod p)⁻¹)) • (ZgenF p n i) ^ k :=
      Finset.prod_congr rfl fun i _ => hfac i
    _ = ∑ α ∈ redExpBox (fun _ : Fin n => p),
          ∏ i : Fin n, ((a i) ^ (α i) * (((α i).factorial : ℕ) : ZMod p)⁻¹) •
            (ZgenF p n i) ^ (α i) := by
      unfold redExpBox
      exact Finset.prod_univ_sum (t := fun _ => Finset.range p)
        (f := fun i k => ((a i) ^ k * (((k.factorial : ℕ) : ZMod p)⁻¹)) • (ZgenF p n i) ^ k)
    _ = ∑ α ∈ redExpBox (fun _ : Fin n => p),
          (∏ i : Fin n, (a i) ^ (α i) * (((α i).factorial : ℕ) : ZMod p)⁻¹) • ZmonomF p n α := by
      refine Finset.sum_congr rfl fun α _ => ?_
      unfold ZmonomF
      exact prod_smul_alg Finset.univ _ _

end TruncatedLogAutomorphism

section WeightedRankAndBound

/-- Weighted group-ring element `Y_a = sum_{w in W} c_w • X^{w a}` in `F_p[F_p^n]`. -/
noncomputable def weightedElem (p n : ℕ) (W : Finset (ZMod p)) (c : ZMod p → ZMod p)
    (a : Fin n → ZMod p) : GroupRing p (Fin n → ZMod p) :=
  ∑ w ∈ W, c w • Xbasis (w • a)

/-- Moment sum `lambda_j = sum_{w in W} c_w * w^j`. -/
def momentSum {p : ℕ} (W : Finset (ZMod p)) (c : ZMod p → ZMod p) (j : ℕ) : ZMod p :=
  ∑ w ∈ W, c w * w ^ j

/-- Weighted reduced monomial rank `b_W(D; c) = sum_{0 <= j <= D, lambda_j != 0} A_p(n, j)`. -/
def bW (p n : ℕ) (W : Finset (ZMod p)) (c : ZMod p → ZMod p) (D : ℕ) : ℕ :=
  ∑ j ∈ (Finset.range (D + 1)).filter (fun j => momentSum W c j ≠ 0),
    layerCount (fun _ : Fin n => p) j

lemma augHom_weightedElem {p n : ℕ} (W : Finset (ZMod p)) (c : ZMod p → ZMod p)
    (hc : ∑ w ∈ W, c w = 1) (a : Fin n → ZMod p) :
    augHom p (Fin n → ZMod p) (weightedElem p n W c a) = 1 := by
  unfold weightedElem
  rw [map_sum]
  have h1 : ∀ w ∈ W, augHom p (Fin n → ZMod p) (c w • Xbasis (w • a)) = c w := fun w _ => by
    rw [map_smul, augHom_Xbasis, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl h1, hc]

lemma mem_support_weightedElem {p n : ℕ} {W : Finset (ZMod p)} {c : ZMod p → ZMod p}
    {a g : Fin n → ZMod p} (hg : g ∈ (weightedElem p n W c a).coeff.support) :
    ∃ w ∈ W, g = w • a := by
  by_contra hnot
  push Not at hnot
  have hcoeff0 : (weightedElem p n W c a).coeff g = 0 := by
    unfold weightedElem
    have hlin : ∀ s : Finset (ZMod p),
        (∑ w ∈ s, c w • (Xbasis (w • a) : GroupRing p (Fin n → ZMod p))).coeff g =
          ∑ w ∈ s, c w * (Xbasis (p := p) (w • a)).coeff g := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert w s hw ihs =>
        rw [Finset.sum_insert hw, Finset.sum_insert hw, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, ihs]
    rw [hlin]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hne : w • a ≠ g := Ne.symm (hnot w hw)
    simp only [Xbasis, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hne, mul_zero]
  exact (Finsupp.mem_support_iff.mp hg) hcoeff0

/-- Exact `Z`-basis expansion of `Y_a`:
`[Z^alpha] Y_a = lambda_{|alpha|} * prod_i (a_i^{alpha_i} / alpha_i!)`. -/
theorem weightedElem_eq_sum_ZmonomF {p n : ℕ} [Fact p.Prime]
    (W : Finset (ZMod p)) (c : ZMod p → ZMod p) (a : Fin n → ZMod p) :
    weightedElem p n W c a =
      ∑ α ∈ redExpBox (fun _ : Fin n => p),
        (momentSum W c (expDeg α) *
          ∏ i : Fin n, (a i) ^ (α i) * (((α i).factorial : ℕ) : ZMod p)⁻¹) • ZmonomF p n α := by
  unfold weightedElem
  simp_rw [Xbasis_eq_sum_ZmonomF, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  unfold momentSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hprod_w : ∏ i : Fin n, ((w • a) i) ^ (α i) * (((α i).factorial : ℕ) : ZMod p)⁻¹ =
      w ^ expDeg α * ∏ i : Fin n, (a i) ^ (α i) * (((α i).factorial : ℕ) : ZMod p)⁻¹ := by
    have h1 : ∀ i : Fin n, ((w • a) i) ^ (α i) * (((α i).factorial : ℕ) : ZMod p)⁻¹ =
        w ^ (α i) * ((a i) ^ (α i) * (((α i).factorial : ℕ) : ZMod p)⁻¹) := fun i => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_assoc]
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod_w, mul_assoc]

/-- **Theorem 5 (`thm:weighted`), exact reduced moment rank**:
In `R / J^{D + 1}`, the span of `{Y_a mod J^{D + 1} : a in F_p^n}` has EXACT dimension
`b_W(D; c) = sum_{0 <= j <= D, lambda_j != 0} A_p(n, j)`. -/
theorem finrank_span_weightedElem_quot {p n : ℕ} [Fact p.Prime]
    (W : Finset (ZMod p)) (c : ZMod p → ZMod p) (D : ℕ) :
    Module.finrank (ZMod p)
      (Submodule.span (ZMod p)
        (Set.range fun a : Fin n → ZMod p =>
          Submodule.Quotient.mk (p := (augIdealF p n ^ (D + 1)).restrictScalars (ZMod p))
            (weightedElem p n W c a))) = bW p n W c D := by
  let I : Submodule (ZMod p) (GroupRing p (Fin n → ZMod p)) :=
    (augIdealF p n ^ (D + 1)).restrictScalars (ZMod p)
  let mk : GroupRing p (Fin n → ZMod p) →ₗ[ZMod p] (GroupRing p (Fin n → ZMod p) ⧸ I) :=
    Submodule.mkQ I
  let B_D : Finset (Fin n → ℕ) :=
    (redExpBox (fun _ : Fin n => p)).filter (fun α => expDeg α ≤ D)
  let B_act : Finset (Fin n → ℕ) :=
    B_D.filter (fun α => momentSum W c (expDeg α) ≠ 0)
  have hcard_act : B_act.card = bW p n W c D := by
    unfold bW layerCount
    have hEq : B_act =
        ((Finset.range (D + 1)).filter (fun j => momentSum W c j ≠ 0)).biUnion
          (fun j => (redExpBox (fun _ : Fin n => p)).filter (fun α => expDeg α = j)) := by
      ext α
      simp only [B_act, B_D, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨hbox, hle⟩, hnz⟩
        exact ⟨expDeg α, ⟨by omega, hnz⟩, hbox, rfl⟩
      · rintro ⟨j, ⟨hjlt, hnz⟩, hbox, rfl⟩
        exact ⟨⟨hbox, by omega⟩, hnz⟩
    rw [hEq, Finset.card_biUnion]
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro α h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    exact hne (e1.symm.trans e2)
  -- `mk ∘ ZmonomF` is linearly independent on `B_D`.
  have hli_BD : LinearIndependent (ZMod p) (fun α : B_D => mk (ZmonomF p n α.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum_mem : ∑ α : B_D, g α • ZmonomF p n α.1 ∈ I := by
      have hmk0 : mk (∑ α : B_D, g α • ZmonomF p n α.1) = 0 := by
        rw [map_sum]; simpa only [map_smul] using hg
      exact (Submodule.Quotient.mk_eq_zero I).mp hmk0
    rw [show I = (augIdealF p n ^ (D + 1)).restrictScalars (ZMod p) from rfl,
      augIdealF_pow_eq_span_ZmonomF (D + 1)] at hsum_mem
    let B_hi : Finset (Fin n → ℕ) :=
      (redExpBox (fun _ : Fin n => p)).filter (fun α => D + 1 ≤ expDeg α)
    have himg : ZmonomF p n '' {α : Fin n → ℕ | α ∈ redExpBox (fun _ : Fin n => p) ∧ D + 1 ≤ expDeg α} =
        Set.range (fun α : B_hi => ZmonomF p n α.1) := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, B_hi, Finset.mem_filter]
      exact ⟨fun ⟨α, hα, hz⟩ => ⟨α, hα, hz⟩, fun ⟨α, hα, hz⟩ => ⟨α, hα, hz⟩⟩
    rw [himg, Submodule.mem_span_range_iff_exists_fun] at hsum_mem
    rcases hsum_mem with ⟨h, hh⟩
    -- Combine into a zero linear combination over the whole `redExpBox`.
    let coeffAll : {α : Fin n → ℕ // α ∈ redExpBox (fun _ : Fin n => p)} → ZMod p := fun α =>
      if h1 : α.1 ∈ B_D then g ⟨α.1, h1⟩
      else if h2 : α.1 ∈ B_hi then -h ⟨α.1, h2⟩ else 0
    have hzero_all : ∑ α : {α : Fin n → ℕ // α ∈ redExpBox (fun _ : Fin n => p)},
        coeffAll α • ZmonomF p n α.1 = 0 := by
      have hdisj : Disjoint B_D B_hi := by
        rw [Finset.disjoint_left]
        intro α h1 h2
        have d1 := (Finset.mem_filter.mp h1).2
        have d2 := (Finset.mem_filter.mp h2).2
        omega
      have hunion : B_D ∪ B_hi = redExpBox (fun _ : Fin n => p) := by
        ext α
        simp only [Finset.mem_union, B_D, B_hi, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hle : expDeg α ≤ D
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, by omega⟩
      have hsum_box : ∀ f : (Fin n → ℕ) → GroupRing p (Fin n → ZMod p),
          ∑ α : {α : Fin n → ℕ // α ∈ redExpBox (fun _ : Fin n => p)}, f α.1 =
            ∑ α ∈ redExpBox (fun _ : Fin n => p), f α := fun f =>
        Finset.sum_coe_sort (redExpBox (fun _ : Fin n => p)) f
      have hsum_BD : ∀ f : (Fin n → ℕ) → GroupRing p (Fin n → ZMod p),
          ∑ α : B_D, f α.1 = ∑ α ∈ B_D, f α := fun f => Finset.sum_coe_sort B_D f
      have hsum_Bhi : ∀ f : (Fin n → ℕ) → GroupRing p (Fin n → ZMod p),
          ∑ α : B_hi, f α.1 = ∑ α ∈ B_hi, f α := fun f => Finset.sum_coe_sort B_hi f
      let cF : (Fin n → ℕ) → ZMod p := fun α =>
        if h1 : α ∈ B_D then g ⟨α, h1⟩
        else if h2 : α ∈ B_hi then -h ⟨α, h2⟩ else 0
      change ∑ α : {α : Fin n → ℕ // α ∈ redExpBox (fun _ : Fin n => p)}, cF α.1 • ZmonomF p n α.1 = 0
      rw [Finset.sum_coe_sort (redExpBox (fun _ : Fin n => p)) (fun α => cF α • ZmonomF p n α),
        ← hunion, Finset.sum_union hdisj]
      have hpart1 : ∑ α ∈ B_D, cF α • ZmonomF p n α = ∑ α : B_D, g α • ZmonomF p n α.1 := by
        rw [← Finset.sum_coe_sort B_D]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp [cF, α.2]
      have hpart2 : ∑ α ∈ B_hi, cF α • ZmonomF p n α = -(∑ α : B_hi, h α • ZmonomF p n α.1) := by
        rw [← Finset.sum_coe_sort B_hi, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hnot : α.1 ∉ B_D := Finset.disjoint_right.mp hdisj α.2
        simp [cF, hnot, α.2]
      rw [hpart1, hpart2, hh, add_neg_cancel]
    have hcoeff0 := (Fintype.linearIndependent_iff.mp (linearIndependent_ZmonomF (p := p) (n := n)))
      coeffAll hzero_all
    intro α
    have hbox : α.1 ∈ redExpBox (fun _ : Fin n => p) := (Finset.mem_filter.mp α.2).1
    have h0 := hcoeff0 ⟨α.1, hbox⟩
    simpa [coeffAll, α.2] using h0
  -- Express `mk (weightedElem p n W c a)` over `B_act`.
  have hmk_Y : ∀ a : Fin n → ZMod p,
      mk (weightedElem p n W c a) =
        ∑ α ∈ B_act,
          (momentSum W c (expDeg α) *
            ∏ i : Fin n, (a i) ^ (α i) * (((α i).factorial : ℕ) : ZMod p)⁻¹) •
            mk (ZmonomF p n α) := by
    intro a
    rw [weightedElem_eq_sum_ZmonomF, map_sum]
    simp_rw [map_smul]
    have hsub : B_act ⊆ redExpBox (fun _ : Fin n => p) :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    rw [← Finset.sum_subset hsub]
    intro α hα hnot
    by_cases hle : expDeg α ≤ D
    · have hmom0 : momentSum W c (expDeg α) = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hα, hle⟩, hne⟩)
      rw [hmom0, zero_mul, zero_smul]
    · have hmemI : ZmonomF p n α ∈ I := by
        change ZmonomF p n α ∈ (augIdealF p n ^ (D + 1)).restrictScalars (ZMod p)
        rw [augIdealF_pow_eq_span_ZmonomF (D + 1)]
        exact Submodule.subset_span ⟨α, ⟨hα, by omega⟩, rfl⟩
      have hmk0 : mk (ZmonomF p n α) = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hmemI
      rw [hmk0, smul_zero]
  let SpanY : Submodule (ZMod p) (GroupRing p (Fin n → ZMod p) ⧸ I) :=
    Submodule.span (ZMod p) (Set.range fun a : Fin n → ZMod p => mk (weightedElem p n W c a))
  let SpanZ : Submodule (ZMod p) (GroupRing p (Fin n → ZMod p) ⧸ I) :=
    Submodule.span (ZMod p) (Set.range fun α : B_act => mk (ZmonomF p n α.1))
  have hY_le_Z : SpanY ≤ SpanZ := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, hmk_Y a]
    refine Submodule.sum_mem SpanZ fun α hα => ?_
    exact Submodule.smul_mem SpanZ _ (Submodule.subset_span ⟨⟨α, hα⟩, rfl⟩)
  have hZ_le_Y : SpanZ ≤ SpanY := by
    by_contra hnot_le
    rw [IsConcreteLE.not_le_iff_exists] at hnot_le
    rcases hnot_le with ⟨v, hvZ, hvY⟩
    -- Build a linear functional `φ : (R / I) -> ZMod p` vanishing on `SpanY` with `φ v != 0`.
    let qv := Submodule.mkQ SpanY v
    have hqv_ne : qv ≠ 0 := fun h0 => hvY ((Submodule.Quotient.mk_eq_zero SpanY).mp h0)
    let b := Module.Free.chooseBasis (ZMod p) ((GroupRing p (Fin n → ZMod p) ⧸ I) ⧸ SpanY)
    have hex_i : ∃ i, b.repr qv i ≠ 0 := by
      by_contra hall
      push Not at hall
      have hr0 : b.repr qv = 0 := Finsupp.ext hall
      exact hqv_ne (b.repr.injective (by simp [hr0]))
    rcases hex_i with ⟨i₀, hi₀⟩
    let φ : (GroupRing p (Fin n → ZMod p) ⧸ I) →ₗ[ZMod p] ZMod p :=
      (Finsupp.lapply i₀).comp (b.repr.toLinearMap.comp (Submodule.mkQ SpanY))
    have hφY : ∀ y ∈ SpanY, φ y = 0 := fun y hy => by
      simp [φ, (Submodule.Quotient.mk_eq_zero SpanY).mpr hy]
    have hφv : φ v ≠ 0 := hi₀
    -- Evaluate `φ` on every `mk (weightedElem p n W c a)` to get a vanishing polynomial on `F_p^n`.
    let u : (Fin n → ℕ) → ZMod p := fun α =>
      if α ∈ B_act then
        φ (mk (ZmonomF p n α)) * momentSum W c (expDeg α) *
          ∏ i : Fin n, (((α i).factorial : ℕ) : ZMod p)⁻¹
      else 0
    have hu_zero_eval : ∀ a : Fin n → ZMod p,
        ∑ α ∈ redExpBox (fun _ : Fin n => p), u α * ∏ i : Fin n, (a i) ^ (α i) = 0 := by
      intro a
      have h0 : φ (mk (weightedElem p n W c a)) = 0 :=
        hφY _ (Submodule.subset_span ⟨a, rfl⟩)
      rw [hmk_Y a, map_sum] at h0
      rw [← h0]
      have hsub : B_act ⊆ redExpBox (fun _ : Fin n => p) :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun α hα => ?_
        rw [map_smul, smul_eq_mul, Finset.prod_mul_distrib]
        simp only [u, ite_eq_left hα]
        ring
      · intro α _ hnot; simp [u, ite_eq_right hnot]
    have hu_all0 := eval_redMonom_eq_zero_of_forall u hu_zero_eval
    have hφZ : ∀ α ∈ B_act, φ (mk (ZmonomF p n α)) = 0 := by
      intro α hα
      have hbox : α ∈ redExpBox (fun _ : Fin n => p) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).1
      have h0 := hu_all0 α hbox
      simp only [u, ite_eq_left hα] at h0
      have hmom_ne : momentSum W c (expDeg α) ≠ 0 := (Finset.mem_filter.mp hα).2
      have hfac_ne : (∏ i : Fin n, (((α i).factorial : ℕ) : ZMod p)⁻¹) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i _
        exact inv_ne_zero (factorial_ne_zero_of_lt_prime ((mem_redExpBox.mp hbox) i))
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hfac_ne)).resolve_right hmom_ne
    have hφ_spanZ : ∀ z ∈ SpanZ, φ z = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨α, rfl⟩; exact hφZ α.1 α.2
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro r x _ hx; rw [map_smul, hx, smul_zero]
    exact hφv (hφ_spanZ v hvZ)
  have hEq : SpanY = SpanZ := le_antisymm hY_le_Z hZ_le_Y
  have hli_act : LinearIndependent (ZMod p) (fun α : B_act => mk (ZmonomF p n α.1)) :=
    hli_BD.comp (fun α : B_act => (⟨α.1, (Finset.mem_filter.mp α.2).1⟩ : B_D))
      (fun a b h => Subtype.ext (Subtype.mk.inj h))
  change Module.finrank (ZMod p) SpanY = bW p n W c D
  rw [hEq, finrank_span_eq_card hli_act, Fintype.card_coe, hcard_act]

/-- **Theorem 5 (`thm:weighted`), eq. (5.1)**:
Weighted EGZ upper bound via the truncated-logarithm rank:
for any prime `p`, `n >= 1`, `W : Finset (ZMod p)`, and weights `c : ZMod p -> ZMod p`
with `sum_{w in W} c w = 1`,
`s_W(F_p^n) <= 1 + 2 * (p - 1) * b_W(D_p; c)`. -/
theorem sWeightedConst_le_bW {p n : ℕ} [Fact p.Prime] (W : Finset (ZMod p)) (c : ZMod p → ZMod p)
    (hc : ∑ w ∈ W, c w = 1) :
    sWeightedConst p n W ≤ 1 + 2 * (p - 1) * bW p n W c (Dp p n) := by
  have hp : p.Prime := Fact.out
  set D := Dp p n
  set b := bW p n W c D
  set N := 1 + 2 * (p - 1) * b
  apply sWeightedConst_le
  intro seq
  let Y : Fin N → GroupRing p (Fin n → ZMod p) := fun i => weightedElem p n W c (seq i)
  have haug : ∀ i, augHom p (Fin n → ZMod p) (Y i) = 1 := fun i => augHom_weightedElem W c hc (seq i)
  have htors : ∀ i, ∀ g ∈ (Y i).coeff.support, (p ^ 1) • g = 0 := by
    intro i g _
    ext idx
    simp
  let I0 : Submodule (ZMod p) (GroupRing p (Fin n → ZMod p)) :=
    (augIdealF p n ^ (D + 1)).restrictScalars (ZMod p)
  let I : Fin (2 * p ^ 1 - 2) → Submodule (ZMod p) (GroupRing p (Fin n → ZMod p)) := fun _ => I0
  let bj : Fin (2 * p ^ 1 - 2) → ℕ := fun _ => b
  have hI_prod : ∀ E : Finset (Fin (2 * p ^ 1 - 2)), E.card = p ^ 1 →
      ∀ y : Fin (2 * p ^ 1 - 2) → GroupRing p (Fin n → ZMod p),
        (∀ j ∈ E, y j ∈ I j) → ∏ j ∈ E, y j = 0 := by
    intro E hEcard y hy
    have hprod_mem : ∏ j ∈ E, y j ∈ augIdealF p n ^ (p * (D + 1)) := by
      have haux : ∀ s : Finset (Fin (2 * p ^ 1 - 2)),
          (∀ j ∈ s, y j ∈ augIdealF p n ^ (D + 1)) →
          ∏ j ∈ s, y j ∈ augIdealF p n ^ (s.card * (D + 1)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert j s hj ihs =>
          intro hs
          rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, add_mul, one_mul, add_comm, pow_add]
          exact Ideal.mul_mem_mul (hs j (Finset.mem_insert_self j s))
            (ihs fun k hk => hs k (Finset.mem_insert_of_mem hk))
      have hmem := haux E (fun j hj => hy j hj)
      have hE' : E.card = p := by simpa using hEcard
      rwa [hE'] at hmem
    have hge : n * (p - 1) + 1 ≤ p * (D + 1) := by
      unfold D Dp
      have hlt := Nat.lt_div_mul_add hp.pos (a := n * (p - 1))
      have hmul : p * (n * (p - 1) / p + 1) = n * (p - 1) / p * p + p := by ring
      omega
    have hpow_bot : augIdealF p n ^ (n * (p - 1) + 1) = ⊥ := by
      have hmap := groupRingOneEquiv_augIdeal_pow (p := p) (n := n) (n * (p - 1) + 1)
      have hS : olsonCap (qOf p (fun _ : Fin n => 1)) = n * (p - 1) := by
        unfold olsonCap qOf; simp
      have hbot := augIdeal_pow_olsonCap_succ_eq_bot (p := p) (fun _ : Fin n => 1)
      rw [hS] at hbot
      rw [← hmap, hbot, Ideal.map_bot]
    have hmem_bot : ∏ j ∈ E, y j ∈ (⊥ : Ideal (GroupRing p (Fin n → ZMod p))) :=
      hpow_bot ▸ (Ideal.pow_le_pow_right hge hprod_mem)
    exact Ideal.mem_bot.mp hmem_bot
  have hbj : ∀ j : Fin (2 * p ^ 1 - 2),
      Module.finrank (ZMod p)
        (Submodule.span (ZMod p)
          (Set.range fun i => Submodule.Quotient.mk (p := I j) (Y i))) ≤ bj j := by
    intro j
    have hsub : Submodule.span (ZMod p)
        (Set.range fun i => Submodule.Quotient.mk (p := I0) (Y i)) ≤
        Submodule.span (ZMod p)
          (Set.range fun a : Fin n → ZMod p => Submodule.Quotient.mk (p := I0) (weightedElem p n W c a)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨seq i, rfl⟩
    exact (Submodule.finrank_mono hsub).trans (finrank_span_weightedElem_quot W c D).le
  have hN_ge : 1 + ∑ j : Fin (2 * p ^ 1 - 2), bj j ≤ N := by
    simp only [bj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_one, N]
    have h1 : 2 * p - 2 = 2 * (p - 1) := by have := hp.two_le; omega
    rw [h1]
  rcases unequal_subspace_extraction (p := p) (k := 1) Y haug htors I hI_prod bj hbj hN_ge with
    ⟨Sidx, g, hScard, hg_supp, hg_sum⟩
  rw [pow_one] at hScard
  have hex_w : ∀ i : Fin N, i ∈ Sidx → ∃ w ∈ W, g i = w • seq i := fun i hi =>
    mem_support_weightedElem (hg_supp i hi)
  have hW_ne : W.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hc
    exact zero_ne_one hc
  rcases hW_ne with ⟨w₀, hw₀⟩
  let w : Fin N → ZMod p := fun i =>
    if hi : i ∈ Sidx then Classical.choose (hex_w i hi) else w₀
  refine ⟨Sidx, w, hScard, ?_, ?_⟩
  · intro i hi
    simp only [w, dite_eq_left hi]
    exact (Classical.choose_spec (hex_w i hi)).1
  · rw [← hg_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [w, dite_eq_left hi]
    exact (Classical.choose_spec (hex_w i hi)).2.symm

/-- **Subgroup-coset uniform averaging (Theorem 5)**:
If `H <= (ZMod p)ˣ` is a multiplicative subgroup of order `l = Nat.card H` and `W` contains
the coset `u • H`, then taking `c w = (l : ZMod p)⁻¹` on the coset and `0` elsewhere gives
`sum_{w in W} c w = 1` AND `momentSum W c j != 0 ↔ l ∣ j`! -/
theorem coset_uniform_averaging {p : ℕ} [Fact p.Prime] (H : Subgroup (ZMod p)ˣ)
    (u : (ZMod p)ˣ) (W : Finset (ZMod p))
    (hsub : ∀ h ∈ H, ((u * h : (ZMod p)ˣ) : ZMod p) ∈ W) :
    let l := Nat.card H
    ∃ c : ZMod p → ZMod p,
      (∑ w ∈ W, c w = 1) ∧
      (∀ j : ℕ, momentSum W c j ≠ 0 ↔ l ∣ j) := by
  have hp : p.Prime := Fact.out
  let : Fintype H := Fintype.ofFinite H
  set l := Nat.card H
  have hl_eq : l = Fintype.card H := Nat.card_eq_fintype_card
  have hl_pos : 0 < l := by rw [hl_eq]; exact Fintype.card_pos
  have hl_dvd : l ∣ p - 1 := by
    have hd := Subgroup.card_subgroup_dvd_card H
    rwa [Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units] at hd
  have hl_lt : l < p := by
    have hle := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p - 1) hl_dvd
    have := hp.two_le
    omega
  have hl_ne : (l : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt_prime hl_pos hl_lt
  let emb : H → ZMod p := fun h => ((u * h.1 : (ZMod p)ˣ) : ZMod p)
  have hemb_inj : Function.Injective emb := by
    intro h₁ h₂ hEq
    apply Subtype.ext
    apply mul_left_cancel (a := u)
    exact Units.ext hEq
  let coset : Finset (ZMod p) := Finset.univ.image emb
  have hcoset_sub : coset ⊆ W := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨h, _, rfl⟩
    exact hsub h.1 h.2
  have hcoset_card : coset.card = l := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, ← hl_eq]
  let c : ZMod p → ZMod p := fun w => if w ∈ coset then (l : ZMod p)⁻¹ else 0
  refine ⟨c, ?_, ?_⟩
  · rw [← Finset.sum_subset hcoset_sub]
    · have hc1 : ∀ w ∈ coset, c w = (l : ZMod p)⁻¹ := fun w hw => ite_eq_left hw
      rw [Finset.sum_congr rfl hc1, Finset.sum_const, hcoset_card, nsmul_eq_mul,
        mul_inv_cancel₀ hl_ne]
    · intro w _ hnot; exact ite_eq_right hnot
  · intro j
    have hmom_eq : momentSum W c j =
        (l : ZMod p)⁻¹ * ((u : ZMod p) ^ j * ∑ h : H, ((h.1 : (ZMod p)ˣ) : ZMod p) ^ j) := by
      unfold momentSum
      rw [← Finset.sum_subset hcoset_sub]
      · have h1 : ∀ w ∈ coset, c w * w ^ j = (l : ZMod p)⁻¹ * w ^ j := fun w hw => by
          simp [c, hw]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
          Finset.sum_image (fun a _ b _ h => hemb_inj h)]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [emb, Units.val_mul, mul_pow]
      · intro w _ hnot; simp [c, hnot]
    have hinv_ne : (l : ZMod p)⁻¹ ≠ 0 := inv_ne_zero hl_ne
    have hu_ne : (u : ZMod p) ^ j ≠ 0 := pow_ne_zero j u.ne_zero
    have hiff_nz : momentSum W c j ≠ 0 ↔ (∑ h : H, ((h.1 : (ZMod p)ˣ) : ZMod p) ^ j) ≠ 0 := by
      rw [hmom_eq, mul_ne_zero_iff, mul_ne_zero_iff]
      exact ⟨fun h => h.2.2, fun h => ⟨hinv_ne, hu_ne, h⟩⟩
    rw [hiff_nz]
    constructor
    · intro hsum_ne
      by_contra hndvd
      -- Write `j = q * l + r` with `0 < r < l`; every `h ∈ H` has `h^j = h^r`.
      -- If `∀ h ∈ H, h^r = 1`, then `X^r - 1` has `l > r` distinct roots, contradiction!
      set r := j % l
      have hr_pos : 0 < r := by
        by_contra h0
        exact hndvd (Nat.dvd_of_mod_eq_zero (by omega))
      have hr_lt : r < l := Nat.mod_lt j hl_pos
      have hex_ne1 : ∃ h₀ : H, ((h₀.1 : (ZMod p)ˣ) : ZMod p) ^ j ≠ 1 := by
        by_contra hall
        push Not at hall
        let P : Polynomial (ZMod p) := Polynomial.X ^ r - 1
        have hP_ne : P ≠ 0 := by
          intro h0
          have hc := congrArg (fun Q : Polynomial (ZMod p) => Q.coeff r) h0
          simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            Polynomial.coeff_one, ite_eq_right (by omega : r ≠ 0), sub_zero, Polynomial.coeff_zero] at hc
          exact one_ne_zero hc
        have hdeg : P.natDegree ≤ r := by
          have h1 : (Polynomial.X ^ r : Polynomial (ZMod p)).natDegree ≤ r :=
            Polynomial.natDegree_X_pow_le r
          have h2 : (1 : Polynomial (ZMod p)).natDegree ≤ r := by simp
          simpa using Polynomial.natDegree_sub_le_of_le h1 h2
        let Sroots : Finset (ZMod p) := Finset.univ.image (fun h : H => ((h.1 : (ZMod p)ˣ) : ZMod p))
        have hScard : Sroots.card = l := by
          rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Units.ext h)),
            Finset.card_univ, ← hl_eq]
        have hsub_roots : Sroots.val ⊆ P.roots := by
          intro x hx
          rcases Finset.mem_image.mp (Finset.mem_def.mp hx) with ⟨h, _, rfl⟩
          rw [Polynomial.mem_roots hP_ne]
          have hpow_l : ((h.1 : (ZMod p)ˣ) : ZMod p) ^ l = 1 := by
            have hord : h ^ l = 1 := by rw [hl_eq]; exact pow_card_eq_one (x := h)
            have hval : (h ^ l).1 = h.1 ^ l := rfl
            rw [← Units.val_pow_eq_pow_val, ← hval, hord]
            rfl
          have hpow_r : ((h.1 : (ZMod p)ˣ) : ZMod p) ^ r = 1 := by
            have hj_eq : j = l * (j / l) + r := (Nat.div_add_mod j l).symm
            have h1 := hall h
            rw [hj_eq, pow_add, pow_mul, hpow_l, one_pow, one_mul] at h1
            exact h1
          simp [P, hpow_r]
        have hle := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub_roots)
        have hroots_le := Polynomial.card_roots' P
        have : Sroots.val.card = l := hScard
        omega
      rcases hex_ne1 with ⟨h₀, hh₀⟩
      have hshift : ((h₀.1 : (ZMod p)ˣ) : ZMod p) ^ j * ∑ h : H, ((h.1 : (ZMod p)ˣ) : ZMod p) ^ j =
          ∑ h : H, ((h.1 : (ZMod p)ˣ) : ZMod p) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun h : H => h₀ * h) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ hab => mul_left_cancel hab)
          (fun b _ => ⟨h₀⁻¹ * b, Finset.mem_univ _, by simp⟩) (fun h _ => ?_)
        have hval : ((h₀ * h : H).1 : ZMod p) = ((h₀.1 : (ZMod p)ˣ) : ZMod p) * ((h.1 : (ZMod p)ˣ) : ZMod p) := rfl
        rw [hval, mul_pow]
      have hmul0 : (((h₀.1 : (ZMod p)ˣ) : ZMod p) ^ j - 1) *
          (∑ h : H, ((h.1 : (ZMod p)ˣ) : ZMod p) ^ j) = 0 := by
        rw [sub_mul, one_mul, hshift, sub_self]
      have hne_sub : ((h₀.1 : (ZMod p)ˣ) : ZMod p) ^ j - 1 ≠ 0 := sub_ne_zero.mpr hh₀
      exact hsum_ne ((mul_eq_zero.mp hmul0).resolve_left hne_sub)
    · rintro ⟨k, rfl⟩
      have h1 : ∀ h : H, ((h.1 : (ZMod p)ˣ) : ZMod p) ^ (l * k) = 1 := fun h => by
        rw [pow_mul]
        have hpow_l : ((h.1 : (ZMod p)ˣ) : ZMod p) ^ l = 1 := by
          have hord : h ^ l = 1 := by rw [hl_eq]; exact pow_card_eq_one (x := h)
          have hval : (h ^ l).1 = h.1 ^ l := rfl
          rw [← Units.val_pow_eq_pow_val, ← hval, hord]
          rfl
        rw [hpow_l, one_pow]
      rw [Finset.sum_congr rfl fun h _ => h1 h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, ← hl_eq]
      exact hl_ne

end WeightedRankAndBound

section SignedWeightWitnesses

/-- Signed weights `W = {1, -1} ⊆ ZMod p` for odd prime `p`: kills all odd degrees `j`! -/
theorem sWeightedConst_signed_le {p n : ℕ} [Fact p.Prime] (hp_odd : 3 ≤ p) :
    sWeightedConst p n ({1, -1} : Finset (ZMod p)) ≤
      1 + 2 * (p - 1) *
        ∑ j ∈ (Finset.range (Dp p n + 1)).filter Even, layerCount (fun _ : Fin n => p) j := by
  have hp : p.Prime := Fact.out
  have h2_ne : (2 : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt_prime (p := p) (k := 2) (by omega) (by omega)
  have h1_ne_neg1 : (1 : ZMod p) ≠ -1 := by
    intro h
    have h20 : (2 : ZMod p) = 0 := by
      calc
        (2 : ZMod p) = 1 + 1 := by ring
        _ = 1 + (-1) := by nth_rw 2 [h]
        _ = 0 := by ring
    exact h2_ne h20
  let c : ZMod p → ZMod p := fun _ => (2 : ZMod p)⁻¹
  have hc : ∑ w ∈ ({1, -1} : Finset (ZMod p)), c w = 1 := by
    rw [Finset.sum_pair h1_ne_neg1]
    simp only [c]
    have : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 2 * (2 : ZMod p)⁻¹ := by ring
    rw [this, mul_inv_cancel₀ h2_ne]
  have hbound := sWeightedConst_le_bW (p := p) (n := n) ({1, -1} : Finset (ZMod p)) c hc
  have hbW_eq : bW p n ({1, -1} : Finset (ZMod p)) c (Dp p n) =
      ∑ j ∈ (Finset.range (Dp p n + 1)).filter Even, layerCount (fun _ : Fin n => p) j := by
    unfold bW
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    unfold momentSum
    rw [Finset.sum_pair h1_ne_neg1]
    simp only [c, one_pow, mul_one]
    rcases Nat.even_or_odd j with hev | hodd
    · rw [hev.neg_one_pow]
      have h1 : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ * 1 = 1 := by
        have : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ * 1 = 2 * (2 : ZMod p)⁻¹ := by ring
        rw [this, mul_inv_cancel₀ h2_ne]
      rw [h1]
      exact ⟨fun _ => hev, fun _ => one_ne_zero⟩
    · rw [hodd.neg_one_pow]
      have h0 : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ * (-1) = 0 := by ring
      rw [h0]
      exact ⟨fun h => (h rfl).elim, fun hev => (Nat.not_even_iff_odd.mpr hodd hev).elim⟩
  rwa [hbW_eq] at hbound

/-- Helper: `layerCount (fun _ : Fin 4 => p) 2 = 10` for every `p >= 3` (stars and bars). -/
lemma layerCount_fin4_deg2 {p : ℕ} (hp : 3 ≤ p) :
    layerCount (fun _ : Fin 4 => p) 2 = 10 := by
  have hbox2 : boxCount (fun _ : Fin 4 => p) 2 = (4 + 2).choose 2 := by
    change MCount p 4 2 = (4 + 2).choose 2
    exact MCount_eq_choose_of_lt (by omega)
  have hbox1 : boxCount (fun _ : Fin 4 => p) 1 = (4 + 1).choose 1 := by
    change MCount p 4 1 = (4 + 1).choose 1
    exact MCount_eq_choose_of_lt (by omega)
  have hstep := boxCount_succ (fun _ : Fin 4 => p) 1
  change boxCount (fun _ : Fin 4 => p) 2 = boxCount (fun _ : Fin 4 => p) 1 +
    layerCount (fun _ : Fin 4 => p) 2 at hstep
  have hc2 : (4 + 2).choose 2 = 15 := by decide
  have hc1 : (4 + 1).choose 1 = 5 := by decide
  omega

/-- Concrete signed-weight witness 1 (Remark after Theorem 5): `s_{+-1}(F_3^2) <= 5`. -/
theorem witness_signed_F3_2 :
    sWeightedConst 3 2 ({1, -1} : Finset (ZMod 3)) ≤ 5 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hbound := sWeightedConst_signed_le (p := 3) (n := 2) (by omega)
  have hD : Dp 3 2 = 1 := by unfold Dp; norm_num
  have hfilt : (Finset.range (Dp 3 2 + 1)).filter Even = {0} := by
    rw [hD]
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · rfl
      · exact (Nat.not_even_one h2).elim
    · rintro rfl; exact ⟨by omega, ⟨0, rfl⟩⟩
  have hL0 : layerCount (fun _ : Fin 2 => 3) 0 = 1 := layerCount_zero (fun _ => by omega)
  rw [hfilt, Finset.sum_singleton, hL0] at hbound
  exact hbound.trans (by norm_num)

/-- Concrete signed-weight witness 2 (Remark after Theorem 5): `s_{+-1}(F_5^4) <= 89`. -/
theorem witness_signed_F5_4 :
    sWeightedConst 5 4 ({1, -1} : Finset (ZMod 5)) ≤ 89 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hbound := sWeightedConst_signed_le (p := 5) (n := 4) (by omega)
  have hD : Dp 5 4 = 3 := by unfold Dp; norm_num
  have hfilt : (Finset.range (Dp 5 4 + 1)).filter Even = {0, 2} := by
    rw [hD]
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h2 with ⟨k, rfl⟩
      omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, ⟨0, rfl⟩⟩
      · exact ⟨by omega, ⟨1, rfl⟩⟩
  have hL0 : layerCount (fun _ : Fin 4 => 5) 0 = 1 := layerCount_zero (fun _ => by omega)
  have hL2 : layerCount (fun _ : Fin 4 => 5) 2 = 10 := layerCount_fin4_deg2 (by omega)
  rw [hfilt, Finset.sum_pair (by omega : (0 : ℕ) ≠ 2), hL0, hL2] at hbound
  exact hbound.trans (by norm_num)

/-- Concrete signed-weight witness 3 (Remark after Theorem 5): `s_{+-1}(F_7^4) <= 133`. -/
theorem witness_signed_F7_4 :
    sWeightedConst 7 4 ({1, -1} : Finset (ZMod 7)) ≤ 133 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hbound := sWeightedConst_signed_le (p := 7) (n := 4) (by omega)
  have hD : Dp 7 4 = 3 := by unfold Dp; norm_num
  have hfilt : (Finset.range (Dp 7 4 + 1)).filter Even = {0, 2} := by
    rw [hD]
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h2 with ⟨k, rfl⟩
      omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, ⟨0, rfl⟩⟩
      · exact ⟨by omega, ⟨1, rfl⟩⟩
  have hL0 : layerCount (fun _ : Fin 4 => 7) 0 = 1 := layerCount_zero (fun _ => by omega)
  have hL2 : layerCount (fun _ : Fin 4 => 7) 2 = 10 := layerCount_fin4_deg2 (by omega)
  rw [hfilt, Finset.sum_pair (by omega : (0 : ℕ) ≠ 2), hL0, hL2] at hbound
  exact hbound.trans (by norm_num)

end SignedWeightWitnesses

end EGZBelow4
