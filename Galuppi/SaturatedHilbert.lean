module

public import Galuppi.PolynomialMult
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Saturated Ideals, Affine Charts on `ℙ^{n-1}`, Hilbert Function `h_Z(k)`, and Boundary Cases

This module constructs:
1. The Laurent ring `ℂ[x_0^{±1}, ..., x_{n-1}^{±1}]`, standard affine chart subrings `ChartRing n S`,
   degree-`t` subspaces `LaurentDeg n t S`, and the polynomial-ring isomorphism
   `ChartRing n {i} ≃ₐ[ℂ] ℂ[y_j]_{j ≠ i}` (yielding Noetherianity and Nullstellensatz on every chart).
2. The saturated homogeneous ideal `satIdeal F = (I(F) : 𝔪^∞)`, its exact equivalence with
   per-chart dehomogenized ideals `chartIdeal F hF i`, Čech global sections `CechH0O F hF k`,
   and the exact Hilbert function identity `dim im(R_k → H^0(Z, O_Z(k))) = h_Z(k)`.
3. The scheme-theoretic linear span `[CFGL26, Def. 2.8]` and `dim Span_sch(Z) = h_Z(1)`.
4. Unconditional monotonicity `h_Z(k₁) ≤ h_Z(k₂)` for `1 ≤ k₁ ≤ k₂` (in particular
   `h_Z(1) ≤ h_Z(d - 1)` for `d ≥ 2`) via associated primes and infinite-field subspace avoidance.
5. Unconditional exact boundary cases `theorem1_n_one` (`n = 1`) and `theorem1_d_one` (`d = 1`).
-/

@[expose] public section

noncomputable section

open MvPolynomial Ideal
open scoped Pointwise

namespace Galuppi

/-! ## 1. Laurent ring and standard affine charts on `ℙ^{n-1}` -/

/-- Exponent vectors for Laurent polynomials in `n` variables. -/
abbrev LaurentExp (n : ℕ) := Fin n → ℤ

/-- The Laurent polynomial ring `ℂ[x_0^{±1}, ..., x_{n-1}^{±1}]`. -/
abbrev LaurentPoly (n : ℕ) := AddMonoidAlgebra ℂ (LaurentExp n)

/-- Total degree of a Laurent exponent vector. -/
def laurentDeg {n : ℕ} (α : LaurentExp n) : ℤ := ∑ i : Fin n, α i

lemma laurentDeg_zero (n : ℕ) : laurentDeg (0 : LaurentExp n) = 0 := by
  simp [laurentDeg]

lemma laurentDeg_add {n : ℕ} (α β : LaurentExp n) :
    laurentDeg (α + β) = laurentDeg α + laurentDeg β := by
  simp [laurentDeg, Finset.sum_add_distrib]

lemma laurentDeg_neg {n : ℕ} (α : LaurentExp n) :
    laurentDeg (-α) = -laurentDeg α := by
  simp [laurentDeg, Finset.sum_neg_distrib]

lemma laurentDeg_zsmul {n : ℕ} (k : ℤ) (α : LaurentExp n) :
    laurentDeg (k • α) = k * laurentDeg α := by
  simp [laurentDeg, Finset.mul_sum]

/-- Standard basis exponent `e_i ∈ ℤ^n`. -/
def stdExp {n : ℕ} (i : Fin n) : LaurentExp n := Pi.single i 1

lemma laurentDeg_stdExp {n : ℕ} (i : Fin n) : laurentDeg (stdExp i) = 1 := by
  simp [laurentDeg, stdExp]

/-- The Laurent indeterminate `x_i`. -/
def laurentX {n : ℕ} (i : Fin n) : LaurentPoly n :=
  AddMonoidAlgebra.single (stdExp i) 1

/-- The Laurent monomial `x_i^k` for `k : ℤ`. -/
def laurentXPow {n : ℕ} (i : Fin n) (k : ℤ) : LaurentPoly n :=
  AddMonoidAlgebra.single (k • stdExp i) 1

lemma laurentXPow_add {n : ℕ} (i : Fin n) (a b : ℤ) :
    laurentXPow i a * laurentXPow i b = laurentXPow i (a + b) := by
  simp only [laurentXPow, AddMonoidAlgebra.single_mul_single, mul_one, add_smul]

lemma laurentXPow_zero {n : ℕ} (i : Fin n) : laurentXPow i 0 = 1 := by
  simp [laurentXPow, AddMonoidAlgebra.one_def]

lemma laurentX_pow_nat {n : ℕ} (i : Fin n) (k : ℕ) :
    (laurentX i) ^ k = laurentXPow i (k : ℤ) := by
  induction k with
  | zero => simp [laurentXPow_zero]
  | succ k ih =>
    rw [pow_succ, ih, laurentX]
    have h1 : AddMonoidAlgebra.single (stdExp i) (1 : ℂ) = laurentXPow i 1 := by
      simp [laurentXPow]
    rw [h1, laurentXPow_add]
    push_cast
    rfl

/-- Canonical embedding `ℂ[x_0, ..., x_{n-1}] →ₐ[ℂ] ℂ[x_0^{±1}, ..., x_{n-1}^{±1}]`. -/
def formToLaurent (n : ℕ) : FormRing n →ₐ[ℂ] LaurentPoly n :=
  MvPolynomial.aeval laurentX

/-- Cast a nonnegative exponent `Finsupp` into `LaurentExp n`. -/
def finsuppToLaurentExp {n : ℕ} (m : Fin n →₀ ℕ) : LaurentExp n := fun i => (m i : ℤ)

lemma finsuppToLaurentExp_injective {n : ℕ} :
    Function.Injective (@finsuppToLaurentExp n) := by
  intro a b h
  ext i
  exact Int.ofNat.inj (congr_fun h i)

lemma laurentDeg_finsuppToLaurentExp {n : ℕ} (m : Fin n →₀ ℕ) :
    laurentDeg (finsuppToLaurentExp m) = (m.degree : ℤ) := by
  rw [finsupp_degree_eq_sum]
  simp [laurentDeg, finsuppToLaurentExp]

lemma formToLaurent_monomial {n : ℕ} (m : Fin n →₀ ℕ) (c : ℂ) :
    formToLaurent n (MvPolynomial.monomial m c) =
      AddMonoidAlgebra.single (finsuppToLaurentExp m) c := by
  rw [formToLaurent, MvPolynomial.aeval_monomial]
  have hprod : m.prod (fun i e => (laurentX i) ^ e) =
      AddMonoidAlgebra.single (finsuppToLaurentExp m) (1 : ℂ) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have h1 : ∀ s : Finset (Fin n),
        ∏ i ∈ s, (laurentX i) ^ m i =
          AddMonoidAlgebra.single (∑ i ∈ s, (m i : ℤ) • stdExp i) (1 : ℂ) := by
      intro s
      induction s using Finset.induction with
      | empty => simp [AddMonoidAlgebra.one_def]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, laurentX_pow_nat,
          laurentXPow, AddMonoidAlgebra.single_mul_single, mul_one]
    rw [h1 Finset.univ]
    congr 1
    ext j
    simp [finsuppToLaurentExp, stdExp, Finset.sum_apply, Pi.single_apply]
  rw [hprod]
  have halg : algebraMap ℂ (LaurentPoly n) c = AddMonoidAlgebra.single 0 c := rfl
  rw [halg, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

lemma formToLaurent_coeff {n : ℕ} (p : FormRing n) (α : LaurentExp n) :
    (formToLaurent n p).coeff α =
      if ∀ i, 0 ≤ α i then
        p.coeff (Finsupp.equivFunOnFinite.symm fun i => (α i).toNat)
      else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [formToLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · subst h1
      have hmeq : Finsupp.equivFunOnFinite.symm (fun i => (finsuppToLaurentExp m i).toNat) = m := by
        ext i; simp [finsuppToLaurentExp]
      rw [hmeq, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · exfalso; apply h2; intro i; rw [← h1]; exact Int.natCast_nonneg _
    · rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      apply h1
      ext i
      have hi := DFunLike.congr_fun heq i
      have hdef : (Finsupp.equivFunOnFinite.symm fun j => (α j).toNat) i = (α i).toNat := rfl
      rw [hdef] at hi
      simp only [finsuppToLaurentExp, hi]
      exact Int.toNat_of_nonneg (h2 i)
    · rfl
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    split_ifs <;> simp

lemma formToLaurent_injective (n : ℕ) : Function.Injective (formToLaurent n) := by
  intro p q hpq
  ext m
  have h1 := congr_arg (fun r : LaurentPoly n => r.coeff (finsuppToLaurentExp m)) hpq
  rw [formToLaurent_coeff, formToLaurent_coeff] at h1
  have hnn : ∀ i, 0 ≤ finsuppToLaurentExp m i := fun i => Int.natCast_nonneg _
  rw [ite_eq_left hnn, ite_eq_left hnn] at h1
  have hmeq : Finsupp.equivFunOnFinite.symm (fun i => (finsuppToLaurentExp m i).toNat) = m := by
    ext i; simp [finsuppToLaurentExp]
  rwa [hmeq] at h1

lemma mem_range_formToLaurent_iff {n : ℕ} (p : LaurentPoly n) :
    (∃ q : FormRing n, formToLaurent n q = p) ↔
      ∀ α ∈ p.coeff.support, ∀ i : Fin n, 0 ≤ α i := by
  constructor
  · rintro ⟨q, rfl⟩ α hα i
    rw [Finsupp.mem_support_iff, formToLaurent_coeff] at hα
    by_contra hneg
    have hnot : ¬ ∀ j, 0 ≤ α j := fun h => hneg (h i)
    rw [ite_eq_right hnot] at hα
    exact hα rfl
  · intro hnn
    refine ⟨∑ α ∈ p.coeff.support, MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i => (α i).toNat) (p.coeff α), ?_⟩
    rw [map_sum]
    ext β
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hβ : β ∈ p.coeff.support
    · rw [Finset.sum_eq_single β]
      · rw [formToLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left]
        ext i; simp [finsuppToLaurentExp, Int.toNat_of_nonneg (hnn β hβ i)]
      · intro α hα hne
        rw [formToLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
        intro heq
        apply hne
        ext i
        have hi := congr_fun heq i
        change ((α i).toNat : ℤ) = β i at hi
        rw [Int.toNat_of_nonneg (hnn α hα i)] at hi
        exact hi
      · intro h; exact absurd hβ h
    · rw [Finsupp.notMem_support_iff.mp hβ]
      refine Finset.sum_eq_zero fun α hα => ?_
      rw [formToLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
      intro heq
      apply hβ
      have hαβ : α = β := by
        ext i
        have hi := congr_fun heq i
        change ((α i).toNat : ℤ) = β i at hi
        rw [Int.toNat_of_nonneg (hnn α hα i)] at hi
        exact hi
      exact hαβ ▸ hα

/-- Standard chart subring `A_S = (R[(∏_{i ∈ S} x_i)^{-1}])_0 ⊆ LaurentPoly n`. -/
def ChartRing (n : ℕ) (S : Finset (Fin n)) : Subalgebra ℂ (LaurentPoly n) where
  carrier := { p | ∀ α ∈ p.coeff.support, laurentDeg α = 0 ∧ ∀ j, j ∉ S → 0 ≤ α j }
  mul_mem' {p q} hp hq α hα := by
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset p q hα)
    exact ⟨by rw [laurentDeg_add, (hp a ha).1, (hq b hb).1, add_zero],
      fun j hj => add_nonneg ((hp a ha).2 j hj) ((hq b hb).2 j hj)⟩
  one_mem' α hα := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hα
    have hα0 : α = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hα)
    subst hα0
    exact ⟨laurentDeg_zero n, fun _ _ => le_rfl⟩
  add_mem' {p q} hp hq α hα := by
    rw [AddMonoidAlgebra.coeff_add] at hα
    rcases Finset.mem_union.mp (Finsupp.support_add hα) with h | h
    · exact hp α h
    · exact hq α h
  zero_mem' α hα := by simp at hα
  algebraMap_mem' c α hα := by
    have halg : algebraMap ℂ (LaurentPoly n) c = AddMonoidAlgebra.single (0 : LaurentExp n) c := rfl
    rw [halg, AddMonoidAlgebra.coeff_single] at hα
    have hα0 : α = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hα)
    subst hα0
    exact ⟨laurentDeg_zero n, fun _ _ => le_rfl⟩

/-- Degree-`t` Laurent subspace `(R_S)_t ⊆ LaurentPoly n` on `U_S = D_+(∏_{i ∈ S} x_i)`. -/
def LaurentDeg (n : ℕ) (t : ℤ) (S : Finset (Fin n)) : Submodule ℂ (LaurentPoly n) where
  carrier := { p | ∀ α ∈ p.coeff.support, laurentDeg α = t ∧ ∀ j, j ∉ S → 0 ≤ α j }
  add_mem' {p q} hp hq α hα := by
    rw [AddMonoidAlgebra.coeff_add] at hα
    rcases Finset.mem_union.mp (Finsupp.support_add hα) with h | h
    · exact hp α h
    · exact hq α h
  zero_mem' α hα := by simp at hα
  smul_mem' c {p} hp α hα := by
    rw [AddMonoidAlgebra.coeff_smul] at hα
    exact hp α (Finsupp.support_smul hα)

lemma chartRing_mono {n : ℕ} {S₁ S₂ : Finset (Fin n)} (h : S₁ ⊆ S₂) :
    ChartRing n S₁ ≤ ChartRing n S₂ :=
  fun _ hp α hα => ⟨(hp α hα).1, fun j hj => (hp α hα).2 j (fun hj1 => hj (h hj1))⟩

lemma laurentDeg_mono {n : ℕ} (t : ℤ) {S₁ S₂ : Finset (Fin n)} (h : S₁ ⊆ S₂) :
    LaurentDeg n t S₁ ≤ LaurentDeg n t S₂ :=
  fun _ hp α hα => ⟨(hp α hα).1, fun j hj => (hp α hα).2 j (fun hj1 => hj (h hj1))⟩

lemma chartRing_mul_laurentDeg {n : ℕ} {t : ℤ} {S : Finset (Fin n)}
    {a p : LaurentPoly n} (ha : a ∈ ChartRing n S) (hp : p ∈ LaurentDeg n t S) :
    a * p ∈ LaurentDeg n t S := by
  intro α hα
  obtain ⟨u, hu, v, hv, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset a p hα)
  exact ⟨by rw [laurentDeg_add, (ha u hu).1, (hp v hv).1, zero_add],
    fun j hj => add_nonneg ((ha u hu).2 j hj) ((hp v hv).2 j hj)⟩

lemma formToLaurent_mem_laurentDeg {n k : ℕ} {p : FormRing n} (hp : p.IsHomogeneous k)
    (S : Finset (Fin n)) : formToLaurent n p ∈ LaurentDeg n (k : ℤ) S := by
  intro α hα
  rw [Finsupp.mem_support_iff, formToLaurent_coeff] at hα
  split_ifs at hα with hnn
  · refine ⟨?_, fun j _ => hnn j⟩
    have hw : (Finsupp.equivFunOnFinite.symm fun i => (α i).toNat).degree = k := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp hα
    have hdeg := laurentDeg_finsuppToLaurentExp (Finsupp.equivFunOnFinite.symm fun i => (α i).toNat)
    have hαeq : finsuppToLaurentExp (Finsupp.equivFunOnFinite.symm fun i => (α i).toNat) = α := by
      ext i; simp [finsuppToLaurentExp, Int.toNat_of_nonneg (hnn i)]
    rw [hαeq, hw] at hdeg
    exact hdeg
  · exact absurd rfl hα

/-- Dehomogenization `p ↦ p / x_i^k` as a `ℂ`-linear map `FormRing n → LaurentPoly n`. -/
def dehomog {n : ℕ} (i : Fin n) (k : ℕ) : FormRing n →ₗ[ℂ] LaurentPoly n where
  toFun p := formToLaurent n p * laurentXPow i (-(k : ℤ))
  map_add' p q := by rw [map_add, add_mul]
  map_smul' c p := by simp

lemma dehomog_mem_chartRing {n : ℕ} (i : Fin n) (k : ℕ) {p : FormRing n}
    (hp : p.IsHomogeneous k) : dehomog i k p ∈ ChartRing n {i} := by
  intro α hα
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset (formToLaurent n p) (laurentXPow i (-(k : ℤ))) hα)
  have hu' := formToLaurent_mem_laurentDeg hp {i} u hu
  rw [laurentXPow, AddMonoidAlgebra.coeff_single] at hv
  have hv_eq : v = (-(k : ℤ)) • stdExp i :=
    Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
  subst hv_eq
  refine ⟨?_, fun j hj => ?_⟩
  · rw [laurentDeg_add, hu'.1, laurentDeg_zsmul, laurentDeg_stdExp, mul_one, add_neg_cancel]
  · have hji : j ≠ i := by simpa using hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdExp, Pi.single_eq_of_ne hji,
      mul_zero, add_zero]
    exact hu'.2 j hj

/-- Dehomogenization landing in `ChartRing n {i}`. -/
def dehomogChart {n : ℕ} (i : Fin n) (k : ℕ) (p : FormRing n) (hp : p.IsHomogeneous k) :
    ChartRing n {i} :=
  ⟨dehomog i k p, dehomog_mem_chartRing i k hp⟩

/-- Algebra isomorphism `ChartRing n {i} ≃ₐ[ℂ] ℂ[y_j]_{j ≠ i}` sending `x_j/x_i ↔ y_j`. -/
def chartRingEquivMvPoly {n : ℕ} (i : Fin n) :
    ChartRing n {i} ≃ₐ[ℂ] MvPolynomial { j : Fin n // j ≠ i } ℂ := by
  let yExp : { j : Fin n // j ≠ i } → LaurentExp n := fun j => stdExp j.1 - stdExp i
  have hy_mem : ∀ j : { j : Fin n // j ≠ i },
      AddMonoidAlgebra.single (yExp j) (1 : ℂ) ∈ ChartRing n {i} := by
    intro j α hα
    rw [AddMonoidAlgebra.coeff_single] at hα
    have hαeq : α = yExp j := Finset.mem_singleton.mp (Finsupp.support_single_subset hα)
    subst hαeq
    refine ⟨?_, fun k hk => ?_⟩
    · simp [yExp, sub_eq_add_neg, laurentDeg_add, laurentDeg_neg, laurentDeg_stdExp]
    · have hki : k ≠ i := by simpa using hk
      simp only [yExp, Pi.sub_apply, stdExp, Pi.single_eq_of_ne hki, sub_zero]
      by_cases hkj : k = j.1
      · subst hkj; simp
      · simp [Pi.single_eq_of_ne hkj]
  let invHom : MvPolynomial { j : Fin n // j ≠ i } ℂ →ₐ[ℂ] ChartRing n {i} :=
    MvPolynomial.aeval fun j => (⟨AddMonoidAlgebra.single (yExp j) 1, hy_mem j⟩ : ChartRing n {i})
  let toFinsupp : LaurentExp n → ({ j : Fin n // j ≠ i } →₀ ℕ) :=
    fun α => Finsupp.equivFunOnFinite.symm fun j => (α j.1).toNat
  let fromFinsupp : ({ j : Fin n // j ≠ i } →₀ ℕ) → LaurentExp n :=
    fun m k => if h : k = i then -(∑ j : { j : Fin n // j ≠ i }, (m j : ℤ)) else (m ⟨k, h⟩ : ℤ)
  have hinv_mono : ∀ m : { j : Fin n // j ≠ i } →₀ ℕ, ∀ c : ℂ,
      (invHom (MvPolynomial.monomial m c) : LaurentPoly n) =
        AddMonoidAlgebra.single (fromFinsupp m) c := by
    intro m c
    change ((ChartRing n {i}).val.comp invHom) (MvPolynomial.monomial m c) = _
    have hcomp : (ChartRing n {i}).val.comp invHom =
        MvPolynomial.aeval (fun j => AddMonoidAlgebra.single (yExp j) (1 : ℂ)) := by
      ext j; simp [invHom]
    rw [hcomp, MvPolynomial.aeval_monomial]
    have hprod : m.prod (fun j e => (AddMonoidAlgebra.single (yExp j) (1 : ℂ)) ^ e) =
        AddMonoidAlgebra.single (fromFinsupp m) 1 := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      have hpow : ∀ (j : { j : Fin n // j ≠ i }) (e : ℕ),
          (AddMonoidAlgebra.single (yExp j) (1 : ℂ)) ^ e =
            AddMonoidAlgebra.single ((e : ℤ) • yExp j) 1 := by
        intro j e
        induction e with
        | zero => simp [AddMonoidAlgebra.one_def]
        | succ e ih =>
          rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one]
          congr 1; push_cast; rw [add_smul, one_smul]
      simp_rw [hpow]
      have hsum : ∀ s : Finset { j : Fin n // j ≠ i },
          ∏ j ∈ s, AddMonoidAlgebra.single ((m j : ℤ) • yExp j) (1 : ℂ) =
            AddMonoidAlgebra.single (∑ j ∈ s, (m j : ℤ) • yExp j) 1 := by
        intro s
        induction s using Finset.induction with
        | empty => simp [AddMonoidAlgebra.one_def]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            AddMonoidAlgebra.single_mul_single, mul_one]
      rw [hsum Finset.univ]
      congr 1
      ext k
      simp only [fromFinsupp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, yExp, Pi.sub_apply,
        stdExp]
      split_ifs with hki
      · subst hki
        have hterm : ∀ j : { j : Fin n // j ≠ k },
            (m j : ℤ) * ((Pi.single j.1 (1 : ℤ) : Fin n → ℤ) k -
              (Pi.single k (1 : ℤ) : Fin n → ℤ) k) = -(m j : ℤ) := by
          intro j
          rw [Pi.single_eq_of_ne j.2.symm, Pi.single_eq_same]
          ring
        rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_neg_distrib]
      · rw [Finset.sum_eq_single (⟨k, hki⟩ : { j : Fin n // j ≠ i })]
        · simp [Pi.single_eq_of_ne hki]
        · intro j _ hjk
          have hne : k ≠ j.1 := fun h => hjk (Subtype.ext h.symm)
          simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hki]
        · intro h; exact absurd (Finset.mem_univ (⟨k, hki⟩ : { j : Fin n // j ≠ i })) h
    rw [hprod]
    have halg : algebraMap ℂ (LaurentPoly n) c = AddMonoidAlgebra.single 0 c := rfl
    rw [halg, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  have hfrom_to : ∀ α : LaurentExp n,
      laurentDeg α = 0 → (∀ k, k ≠ i → 0 ≤ α k) → fromFinsupp (toFinsupp α) = α := by
    intro α hdeg hnn
    ext k
    simp only [fromFinsupp]
    split_ifs with hki
    · subst hki
      have hsum : ∑ j : { j : Fin n // j ≠ k }, ((toFinsupp α j : ℕ) : ℤ) =
          ∑ j ∈ Finset.univ.erase k, α j := by
        refine Finset.sum_bij (fun j _ => j.1)
          (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
          (fun a _ b _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ => by
            change ((α j.1).toNat : ℤ) = α j.1
            exact Int.toNat_of_nonneg (hnn j.1 j.2))
      rw [hsum]
      have htot := Finset.add_sum_erase Finset.univ α (Finset.mem_univ k)
      change α k + ∑ j ∈ Finset.univ.erase k, α j = laurentDeg α at htot
      rw [hdeg] at htot
      omega
    · change ((α k).toNat : ℤ) = α k
      exact Int.toNat_of_nonneg (hnn k hki)
  have hto_from : ∀ m : { j : Fin n // j ≠ i } →₀ ℕ, toFinsupp (fromFinsupp m) = m := by
    intro m
    ext j
    change (fromFinsupp m j.1).toNat = m j
    simp [fromFinsupp, j.2]
  have hinv_bij : Function.Bijective invHom := by
    constructor
    · intro p q hpq
      have hval : (invHom p : LaurentPoly n) = (invHom q : LaurentPoly n) :=
        congr_arg Subtype.val hpq
      ext m
      have hm_eq : ∀ r : MvPolynomial { j : Fin n // j ≠ i } ℂ,
          (invHom r : LaurentPoly n).coeff (fromFinsupp m) = r.coeff m := by
        intro r
        induction r using MvPolynomial.induction_on' with
        | monomial m' c =>
          rw [hinv_mono, AddMonoidAlgebra.coeff_single, MvPolynomial.coeff_monomial]
          by_cases h : m' = m
          · subst h; simp
          · have hne : fromFinsupp m' ≠ fromFinsupp m := fun he => by
              have := congr_arg toFinsupp he
              rw [hto_from, hto_from] at this
              exact h this
            simp [h, hne]
        | add r₁ r₂ h₁ h₂ =>
          rw [map_add, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            h₁, h₂, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      rw [← hm_eq p, ← hm_eq q, hval]
    · intro ⟨p, hp⟩
      refine ⟨∑ α ∈ p.coeff.support, MvPolynomial.monomial (toFinsupp α) (p.coeff α), Subtype.ext ?_⟩
      rw [map_sum, AddSubmonoidClass.coe_finsetSum]
      ext β
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      by_cases hβ : β ∈ p.coeff.support
      · rw [Finset.sum_eq_single β]
        · rw [hinv_mono, hfrom_to β (hp β hβ).1 (fun k hk => (hp β hβ).2 k (by simpa using hk)),
            AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_left rfl]
        · intro α hα hne
          rw [hinv_mono, hfrom_to α (hp α hα).1 (fun k hk => (hp α hα).2 k (by simpa using hk)),
            AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hne]
        · intro h; exact absurd hβ h
      · rw [Finsupp.notMem_support_iff.mp hβ]
        refine Finset.sum_eq_zero fun α hα => ?_
        rw [hinv_mono, hfrom_to α (hp α hα).1 (fun k hk => (hp α hα).2 k (by simpa using hk)),
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          ite_eq_right (by intro he; exact hβ (he ▸ hα))]
  exact (AlgEquiv.ofBijective invHom hinv_bij).symm

instance instIsNoetherianRingChartRing {n : ℕ} (i : Fin n) :
    IsNoetherianRing (ChartRing n {i}) :=
  isNoetherianRing_of_ringEquiv (MvPolynomial { j : Fin n // j ≠ i } ℂ)
    (chartRingEquivMvPoly i).symm.toRingEquiv

/-- Evaluating a chart element `p ∈ ChartRing n {i}` at a point `z : Fin n → ℂ` with `z i ≠ 0`. -/
def chartEval {n : ℕ} (i : Fin n) (z : Fin n → ℂ) (_hz : z i ≠ 0) :
    ChartRing n {i} →ₐ[ℂ] ℂ :=
  (MvPolynomial.aeval fun j : { j : Fin n // j ≠ i } => z j.1 / z i).comp
    (chartRingEquivMvPoly i).toAlgHom

/-- Weak Nullstellensatz on the standard affine chart `ChartRing n {i}`: every maximal ideal
is the kernel of `chartEval i z hz` for a closed point `z : Fin n → ℂ` with `z i = 1`. -/
lemma exists_closedPoint_of_isMaximal_chartRing {n : ℕ} (i : Fin n)
    {M : Ideal (ChartRing n {i})} (hM : M.IsMaximal) :
    ∃ (z : Fin n → ℂ) (hz : z i = 1),
      M = RingHom.ker (chartEval i z (by rw [hz]; exact one_ne_zero)).toRingHom := by
  let e := chartRingEquivMvPoly i
  let M' : Ideal (MvPolynomial { j : Fin n // j ≠ i } ℂ) := M.map e.toRingHom
  have hM' : M'.IsMaximal := Ideal.map_isMaximal_of_equiv e.toRingEquiv
  obtain ⟨y, hy⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hM'
  let z : Fin n → ℂ := fun k => if h : k = i then 1 else y ⟨k, h⟩
  have hzi : z i = 1 := dite_eq_left rfl
  refine ⟨z, hzi, ?_⟩
  ext a
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have haM : a ∈ M ↔ e a ∈ M' := by
    constructor
    · intro ha; exact Ideal.mem_map_of_mem _ ha
    · intro hea
      rcases (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hea with ⟨b, hb, hba⟩
      exact (e.injective hba) ▸ hb
  rw [haM, hy, MvPolynomial.mem_vanishingIdeal_singleton_iff]
  have hev : chartEval i z (by rw [hzi]; exact one_ne_zero) a = MvPolynomial.aeval y (e a) := by
    simp only [chartEval, AlgHom.coe_comp, Function.comp_apply]
    congr 1
    ext j
    simp [z, hzi, j.2]
  rw [hev]

/-! ## 2. Dehomogenized chart ideals, saturated ideal, and exact Hilbert function `h_Z(k)` -/

/-- Dehomogenized ideal `I_i(F) ◁ ChartRing n {i}` on the affine chart `D_+(x_i)`. -/
def chartIdeal {n d : ℕ} (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d)
    (i : Fin n) : Ideal (ChartRing n {i}) :=
  Ideal.span (Set.range fun b => dehomogChart i d (F b) (hF b))

/-- Coordinate ring `B_i = A_i / I_i(F)` of the affine chart `Z ∩ D_+(x_i)`. -/
abbrev ChartQuot {n d : ℕ} (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d)
    (i : Fin n) := ChartRing n {i} ⧸ chartIdeal F hF i

instance instIsNoetherianRingChartQuot {n d : ℕ} (F : Fin n → FormRing n)
    (hF : ∀ b, (F b).IsHomogeneous d) (i : Fin n) :
    IsNoetherianRing (ChartQuot F hF i) :=
  Ideal.Quotient.isNoetherianRing _

lemma homogeneousComponent_self_of_isHomogeneous {n k : ℕ} {p : FormRing n}
    (hp : p.IsHomogeneous k) :
    MvPolynomial.homogeneousComponent k p = p := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases hm : m.degree = k
  · rw [ite_eq_left hm]
  · rw [ite_eq_right hm]
    symm
    by_contra hne
    have hw := hp hne
    rw [Finsupp.degree_eq_weight_one] at hm
    exact hm hw

/-- Exact equivalence between vanishing on chart `D_+(x_i)` and annihilation by a power of `x_i`. -/
lemma dehomogChart_mem_chartIdeal_iff {n d k : ℕ} {F : Fin n → FormRing n}
    (hF : ∀ b, (F b).IsHomogeneous d) (i : Fin n) {g : FormRing n} (hg : g.IsHomogeneous k) :
    dehomogChart i k g hg ∈ chartIdeal F hF i ↔
      ∃ M : ℕ, (MvPolynomial.X i) ^ M * g ∈ formIdeal F := by
  constructor
  · intro hmem
    rw [chartIdeal, Ideal.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    let maxNeg : ℕ :=
      Finset.univ.sup fun b : Fin n =>
        ((c b : LaurentPoly n).coeff.support).sup fun α => Int.toNat (-(α i))
    let N : ℕ := max (max k d) (d + maxNeg)
    have hNk : k ≤ N := le_trans (le_max_left k d) (le_max_left _ _)
    have hNd : d ≤ N := le_trans (le_max_right k d) (le_max_left _ _)
    have hNneg : d + maxNeg ≤ N := le_max_right _ _
    have hcb_nn : ∀ b : Fin n, ∃ q : FormRing n,
        formToLaurent n q = (c b : LaurentPoly n) * laurentXPow i ((N - d : ℕ) : ℤ) := by
      intro b
      rw [mem_range_formToLaurent_iff]
      intro α hα j
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp
        (AddMonoidAlgebra.support_coeff_mul_subset (c b : LaurentPoly n)
          (laurentXPow i ((N - d : ℕ) : ℤ)) hα)
      rw [laurentXPow, AddMonoidAlgebra.coeff_single] at hv
      have hv_eq : v = ((N - d : ℕ) : ℤ) • stdExp i :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
      subst hv_eq
      by_cases hji : j = i
      · subst hji
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdExp, Pi.single_eq_same, mul_one]
        have hle1 : Int.toNat (-(u j)) ≤ maxNeg := by
          calc Int.toNat (-(u j))
              ≤ ((c b : LaurentPoly n).coeff.support).sup (fun α => Int.toNat (-(α j))) :=
                Finset.le_sup (f := fun α : LaurentExp n => Int.toNat (-(α j))) hu
          _ ≤ maxNeg := Finset.le_sup (f := fun b : Fin n =>
                ((c b : LaurentPoly n).coeff.support).sup fun α => Int.toNat (-(α j)))
                (Finset.mem_univ b)
        omega
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdExp, Pi.single_eq_of_ne hji,
          mul_zero, add_zero]
        exact ((c b).2 u hu).2 j (by simpa using hji)
    choose q hq using hcb_nn
    refine ⟨N - k, ?_⟩
    have hval := congr_arg Subtype.val hc
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, dehomogChart, dehomog,
      LinearMap.coe_mk, AddHom.coe_mk] at hval
    have hmul := congr_arg (fun r => r * laurentXPow i (N : ℤ)) hval
    have hlhs : formToLaurent n ((MvPolynomial.X i) ^ (N - k) * g) =
        formToLaurent n g * laurentXPow i (-(k : ℤ)) * laurentXPow i (N : ℤ) := by
      rw [map_mul, map_pow, formToLaurent, MvPolynomial.aeval_X, laurentX_pow_nat,
        mul_assoc, laurentXPow_add, mul_comm (laurentXPow i _)]
      congr 2
      omega
    have hrhs : formToLaurent n (∑ b : Fin n, q b * F b) =
        (∑ b : Fin n, (c b : LaurentPoly n) * (formToLaurent n (F b) * laurentXPow i (-(d : ℤ)))) *
          laurentXPow i (N : ℤ) := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, hq b]
      have hexp : laurentXPow i (-(d : ℤ)) * laurentXPow i (N : ℤ) =
          laurentXPow i ((N - d : ℕ) : ℤ) := by
        rw [laurentXPow_add]; congr 1; omega
      calc (c b : LaurentPoly n) * laurentXPow i ((N - d : ℕ) : ℤ) * formToLaurent n (F b)
          = (c b : LaurentPoly n) * (formToLaurent n (F b) *
              (laurentXPow i (-(d : ℤ)) * laurentXPow i (N : ℤ))) := by
            rw [hexp]; ring
      _ = (c b : LaurentPoly n) * (formToLaurent n (F b) * laurentXPow i (-(d : ℤ))) *
            laurentXPow i (N : ℤ) := by ring
    have heq : (MvPolynomial.X i) ^ (N - k) * g = ∑ b : Fin n, q b * F b :=
      formToLaurent_injective n (by rw [hlhs, hrhs]; exact hmul.symm)
    rw [heq, formIdeal, Ideal.mem_span_range_iff_exists_fun]
    exact ⟨q, rfl⟩
  · rintro ⟨M, hM⟩
    rw [formIdeal, Ideal.mem_span_range_iff_exists_fun] at hM
    obtain ⟨q, hq⟩ := hM
    have hXpow_hom : ((MvPolynomial.X i : FormRing n) ^ M).IsHomogeneous M := by
      simpa [one_mul] using (MvPolynomial.isHomogeneous_X ℂ i).pow M
    have hhom_lhs : ((MvPolynomial.X i : FormRing n) ^ M * g).IsHomogeneous (M + k) :=
      hXpow_hom.mul hg
    by_cases hlt : M + k < d
    · have hcomp := congr_arg (MvPolynomial.homogeneousComponent (M + k)) hq
      rw [homogeneousComponent_self_of_isHomogeneous hhom_lhs, map_sum] at hcomp
      have hzero : ∑ b : Fin n, MvPolynomial.homogeneousComponent (M + k) (q b * F b) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        ext m
        rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        split_ifs with hm
        · rw [MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun ab hab => ?_
          by_cases hb : (F b).coeff ab.2 = 0
          · simp [hb]
          · exfalso
            have hd2 : ab.2.degree = d := by
              rw [Finsupp.degree_eq_weight_one]; exact hF b hb
            have hsum := Finset.mem_antidiagonal.mp hab
            have hdeg_m : ab.1.degree + ab.2.degree = M + k := by
              rw [← map_add, hsum, hm]
            omega
        · rfl
      rw [hzero] at hcomp
      have hg0 : g = 0 := by
        have hXne : (MvPolynomial.X i : FormRing n) ^ M ≠ 0 :=
          pow_ne_zero M (MvPolynomial.X_ne_zero i)
        exact (mul_eq_zero.mp hcomp.symm).resolve_left hXne
      have hdg0 : dehomogChart i k g hg = 0 := Subtype.ext (by simp [dehomogChart, hg0])
      rw [hdg0]
      exact Ideal.zero_mem _
    · push Not at hlt
      have hcomp := congr_arg (MvPolynomial.homogeneousComponent (M + k)) hq
      rw [homogeneousComponent_self_of_isHomogeneous hhom_lhs, map_sum] at hcomp
      have hterm : ∀ b : Fin n,
          MvPolynomial.homogeneousComponent (M + k) (q b * F b) =
            MvPolynomial.homogeneousComponent (M + k - d) (q b) * F b := by
        intro b
        ext m
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul]
        split_ifs with hm
        · rw [MvPolynomial.coeff_mul]
          refine Finset.sum_congr rfl fun ab hab => ?_
          rw [MvPolynomial.coeff_homogeneousComponent]
          by_cases hb : (F b).coeff ab.2 = 0
          · simp [hb]
          · have hd2 : ab.2.degree = d := by
              rw [Finsupp.degree_eq_weight_one]; exact hF b hb
            have hsum := Finset.mem_antidiagonal.mp hab
            have hdeg_m : ab.1.degree + ab.2.degree = M + k := by
              rw [← map_add, hsum, hm]
            rw [ite_eq_left (by omega)]
        · symm
          rw [MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun ab hab => ?_
          rw [MvPolynomial.coeff_homogeneousComponent]
          split_ifs with ha
          · by_cases hb : (F b).coeff ab.2 = 0
            · simp [hb]
            · exfalso
              have hd2 : ab.2.degree = d := by
                rw [Finsupp.degree_eq_weight_one]; exact hF b hb
              have hsum := Finset.mem_antidiagonal.mp hab
              apply hm
              rw [← hsum, map_add, ha, hd2]
              omega
          · simp
      simp_rw [hterm] at hcomp
      rw [chartIdeal, Ideal.mem_span_range_iff_exists_fun]
      refine ⟨fun b => dehomogChart i (M + k - d)
        (MvPolynomial.homogeneousComponent (M + k - d) (q b))
        (MvPolynomial.homogeneousComponent_isHomogeneous _ _), Subtype.ext ?_⟩
      simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, dehomogChart, dehomog,
        LinearMap.coe_mk, AddHom.coe_mk]
      have happly := congr_arg (dehomog i (M + k)) hcomp
      simp only [dehomog, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, map_pow] at happly
      have hlhs : formToLaurent n (MvPolynomial.X i) ^ M * formToLaurent n g *
          laurentXPow i (-((M + k : ℕ) : ℤ)) =
          formToLaurent n g * laurentXPow i (-(k : ℤ)) := by
        have hX : formToLaurent n (MvPolynomial.X i) = laurentX i := by
          simp [formToLaurent]
        rw [hX, laurentX_pow_nat]
        calc laurentXPow i (M : ℤ) * formToLaurent n g * laurentXPow i (-((M + k : ℕ) : ℤ))
            = formToLaurent n g * (laurentXPow i (M : ℤ) * laurentXPow i (-((M + k : ℕ) : ℤ))) := by
              ring
        _ = formToLaurent n g * laurentXPow i (-(k : ℤ)) := by
              rw [laurentXPow_add]; congr 2; push_cast; ring
      rw [hlhs] at happly
      rw [← happly]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hexp : laurentXPow i (-((M + k - d : ℕ) : ℤ)) * laurentXPow i (-(d : ℤ)) =
          laurentXPow i (-((M + k : ℕ) : ℤ)) := by
        rw [laurentXPow_add]; congr 1; omega
      calc formToLaurent n (MvPolynomial.homogeneousComponent (M + k - d) (q b)) *
            laurentXPow i (-((M + k - d : ℕ) : ℤ)) *
            (formToLaurent n (F b) * laurentXPow i (-(d : ℤ)))
          = formToLaurent n (MvPolynomial.homogeneousComponent (M + k - d) (q b)) *
              formToLaurent n (F b) *
              (laurentXPow i (-((M + k - d : ℕ) : ℤ)) * laurentXPow i (-(d : ℤ))) := by ring
      _ = formToLaurent n (MvPolynomial.homogeneousComponent (M + k - d) (q b)) *
            formToLaurent n (F b) * laurentXPow i (-((M + k : ℕ) : ℤ)) := by rw [hexp]

/-- The saturated homogeneous ideal `I_Z^{sat} = (I(F) : 𝔪^∞)` (`paper.tex` eq. (1)). -/
def satIdeal {n : ℕ} (F : Fin n → FormRing n) : Ideal (FormRing n) :=
  ⨆ N : ℕ, (formIdeal F).colon ((irrelIdeal n ^ N : Ideal (FormRing n)) : Set (FormRing n))

lemma satIdeal_chain_mono {n : ℕ} (F : Fin n → FormRing n) :
    Monotone (fun N : ℕ =>
      (formIdeal F).colon ((irrelIdeal n ^ N : Ideal (FormRing n)) : Set (FormRing n))) := by
  intro a b hab
  exact Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right hab)

lemma mem_satIdeal_iff {n : ℕ} (F : Fin n → FormRing n) (g : FormRing n) :
    g ∈ satIdeal F ↔ ∃ N : ℕ, ∀ p ∈ irrelIdeal n ^ N, g * p ∈ formIdeal F := by
  rw [satIdeal, Submodule.mem_iSup_of_directed _ (satIdeal_chain_mono F).directed_le]
  simp only [Submodule.mem_colon, smul_eq_mul, SetLike.mem_coe]

/-- Characterization of `satIdeal F` via individual variable powers `x_i^{M_i} g ∈ I(F)`. -/
theorem mem_satIdeal_iff_forall_X_pow {n : ℕ} (F : Fin n → FormRing n) (g : FormRing n) :
    g ∈ satIdeal F ↔ ∀ i : Fin n, ∃ M : ℕ, (MvPolynomial.X i) ^ M * g ∈ formIdeal F := by
  rw [mem_satIdeal_iff]
  constructor
  · rintro ⟨N, hN⟩ i
    refine ⟨N, ?_⟩
    rw [mul_comm]
    have hXi : (MvPolynomial.X i : FormRing n) ∈ irrelIdeal n := Ideal.subset_span ⟨i, rfl⟩
    exact hN _ (Ideal.pow_mem_pow hXi N)
  · intro hX
    choose M hM using hX
    let N : ℕ := (∑ i : Fin n, M i) + 1
    refine ⟨N, fun p hp => ?_⟩
    have hstep : ∀ (k : ℕ), irrelIdeal n ^ k ≤
        Ideal.span { m : FormRing n | ∃ f : Fin k → Fin n, m = ∏ a : Fin k, MvPolynomial.X (f a) } := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
        exact Ideal.subset_span ⟨Fin.elim0, by simp⟩
      | succ k ih =>
        rw [pow_succ]
        refine le_trans (Ideal.mul_mono ih le_rfl) ?_
        rw [irrelIdeal, Ideal.span_mul_span, Ideal.span_le]
        rintro _ ⟨_, ⟨f, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
        exact Ideal.subset_span (s := { m : FormRing n |
          ∃ f : Fin (k + 1) → Fin n, m = ∏ a : Fin (k + 1), MvPolynomial.X (f a) })
          ⟨Fin.snoc f j, by rw [Fin.prod_univ_castSucc]; simp⟩
    have hgen : irrelIdeal n ^ N ≤
        Ideal.span (Set.range fun i : Fin n => (MvPolynomial.X i : FormRing n) ^ M i) := by
      refine le_trans (hstep N) (Ideal.span_le.mpr ?_)
      rintro _ ⟨f, rfl⟩
      have hsum_card : ∑ i : Fin n, (Finset.univ.filter fun a : Fin N => f a = i).card = N := by
        have h := Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin n)))
          (f := f) (fun _ _ => Finset.mem_univ _)
        simpa using h.symm
      have hex : ∃ i : Fin n, M i ≤ (Finset.univ.filter fun a : Fin N => f a = i).card := by
        by_contra hall
        push Not at hall
        have hle : ∑ i : Fin n, (Finset.univ.filter fun a : Fin N => f a = i).card ≤
            ∑ i : Fin n, M i :=
          Finset.sum_le_sum fun i _ => le_of_lt (hall i)
        omega
      obtain ⟨i, hi⟩ := hex
      have hdiv : (MvPolynomial.X i : FormRing n) ^ M i ∣ ∏ a : Fin N, MvPolynomial.X (f a) := by
        let s := Finset.univ.filter fun a : Fin N => f a = i
        have hprod_split : ∏ a : Fin N, (MvPolynomial.X (f a) : FormRing n) =
            (∏ a ∈ s, (MvPolynomial.X (f a) : FormRing n)) *
              (∏ a ∈ sᶜ, (MvPolynomial.X (f a) : FormRing n)) :=
          (Finset.prod_mul_prod_compl s (fun a : Fin N => (MvPolynomial.X (f a) : FormRing n))).symm
        have hs_eq : ∏ a ∈ s, (MvPolynomial.X (f a) : FormRing n) = (MvPolynomial.X i) ^ s.card := by
          rw [← Finset.prod_const]
          exact Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
        rw [hprod_split, hs_eq]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _
      obtain ⟨r, hr⟩ := hdiv
      rw [hr]
      exact Ideal.mul_mem_right r _ (Ideal.subset_span ⟨i, rfl⟩)
    have hmem_span := hgen hp
    rw [Ideal.mem_span_range_iff_exists_fun] at hmem_span
    obtain ⟨c, rfl⟩ := hmem_span
    rw [Finset.mul_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    have hmul : g * (c i * (MvPolynomial.X i) ^ M i) = c i * ((MvPolynomial.X i) ^ M i * g) := by
      ring
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (hM i)

lemma formIdeal_le_satIdeal {n : ℕ} (F : Fin n → FormRing n) :
    formIdeal F ≤ satIdeal F := by
  intro g hg
  rw [mem_satIdeal_iff]
  exact ⟨0, fun p _ => Ideal.mul_mem_right p _ hg⟩

/-- For homogeneous `g ∈ R_k`, `g ∈ I_Z^{sat}` iff its dehomogenization vanishes on every chart. -/
theorem mem_satIdeal_iff_forall_dehomog {n d k : ℕ} {F : Fin n → FormRing n}
    (hF : ∀ b, (F b).IsHomogeneous d) {g : FormRing n} (hg : g.IsHomogeneous k) :
    g ∈ satIdeal F ↔ ∀ i : Fin n, dehomogChart i k g hg ∈ chartIdeal F hF i := by
  rw [mem_satIdeal_iff_forall_X_pow]
  exact forall_congr' fun i => (dehomogChart_mem_chartIdeal_iff hF i hg).symm

/-- Overlap ideal `I_{ij}(F) ◁ ChartRing n {i, j}` on `D_+(x_i x_j)`. -/
def overlapIdeal {n d : ℕ} (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d)
    (i j : Fin n) : Ideal (ChartRing n {i, j}) :=
  Ideal.span (Set.range fun b =>
    ⟨dehomog i d (F b), chartRing_mono (by simp) (dehomog_mem_chartRing i d (hF b))⟩)

/-- Ratio `x_j / x_i` as an element of `ChartRing n {i, j}`. -/
def chartRatio {n : ℕ} (i j : Fin n) : ChartRing n {i, j} :=
  ⟨AddMonoidAlgebra.single (stdExp j - stdExp i) 1, by
    intro α hα
    rw [AddMonoidAlgebra.coeff_single] at hα
    have hαeq : α = stdExp j - stdExp i := Finset.mem_singleton.mp (Finsupp.support_single_subset hα)
    subst hαeq
    refine ⟨?_, fun k hk => ?_⟩
    · simp [sub_eq_add_neg, laurentDeg_add, laurentDeg_neg, laurentDeg_stdExp]
    · have hki : k ≠ i := fun h => hk (by simp [h])
      have hkj : k ≠ j := fun h => hk (by simp [h])
      simp [stdExp, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]⟩

lemma chartRatio_pow_eq {n : ℕ} (i j : Fin n) (k : ℕ) :
    (chartRatio i j : LaurentPoly n) ^ k =
      AddMonoidAlgebra.single ((k : ℤ) • (stdExp j - stdExp i)) 1 := by
  induction k with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih]
    change AddMonoidAlgebra.single _ 1 * AddMonoidAlgebra.single _ 1 = _
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; push_cast; rw [add_smul, one_smul]

lemma chartRatio_pow_mul_dehomog {n k : ℕ} (i j : Fin n) {g : FormRing n}
    (hg : g.IsHomogeneous k) :
    (chartRatio i j : LaurentPoly n) ^ k * (dehomogChart j k g hg : LaurentPoly n) =
      (dehomogChart i k g hg : LaurentPoly n) := by
  rw [chartRatio_pow_eq]
  simp only [dehomogChart, dehomog, LinearMap.coe_mk, AddHom.coe_mk, laurentXPow]
  rw [mul_left_comm, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 2
  ext a
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Transition map from `ChartRing n {i}` to `ChartRing n {i, j}` quotiented by `overlapIdeal`. -/
def chartToOverlapQuot {n d : ℕ} (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d)
    (i j : Fin n) : ChartQuot F hF i →ₐ[ℂ] (ChartRing n {i, j} ⧸ overlapIdeal F hF i j) := by
  let incl : ChartRing n {i} →ₐ[ℂ] ChartRing n {i, j} :=
    Subalgebra.inclusion (chartRing_mono (by simp))
  refine Ideal.Quotient.liftₐ (chartIdeal F hF i)
    ((Ideal.Quotient.mkₐ ℂ (overlapIdeal F hF i j)).comp incl) ?_
  intro a ha
  rw [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  have hle : (chartIdeal F hF i).map incl.toRingHom ≤ overlapIdeal F hF i j := by
    rw [chartIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨b, rfl⟩
  exact hle (Ideal.mem_map_of_mem incl.toRingHom ha)

/-- Transition map from `ChartRing n {j}` to `ChartRing n {i, j} ⧸ overlapIdeal F hF i j`. -/
def chartRightToOverlapQuot {n d : ℕ} (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d)
    (i j : Fin n) : ChartQuot F hF j →ₐ[ℂ] (ChartRing n {i, j} ⧸ overlapIdeal F hF i j) := by
  let incl : ChartRing n {j} →ₐ[ℂ] ChartRing n {i, j} :=
    Subalgebra.inclusion (chartRing_mono (by simp))
  refine Ideal.Quotient.liftₐ (chartIdeal F hF j)
    ((Ideal.Quotient.mkₐ ℂ (overlapIdeal F hF i j)).comp incl) ?_
  intro a ha
  rw [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  have hle : (chartIdeal F hF j).map incl.toRingHom ≤ overlapIdeal F hF i j := by
    rw [chartIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    let rji : ChartRing n {i, j} :=
      ⟨(chartRatio j i : LaurentPoly n),
        chartRing_mono (by intro x hx; simpa [Finset.pair_comm] using hx) (chartRatio j i).2⟩
    let fi : ChartRing n {i, j} :=
      ⟨dehomog i d (F b), chartRing_mono (by simp) (dehomog_mem_chartRing i d (hF b))⟩
    have hmul : incl (dehomogChart j d (F b) (hF b)) = rji ^ d * fi := by
      apply Subtype.ext
      change (dehomogChart j d (F b) (hF b) : LaurentPoly n) =
        (chartRatio j i : LaurentPoly n) ^ d * (dehomogChart i d (F b) (hF b) : LaurentPoly n)
      exact (chartRatio_pow_mul_dehomog j i (hF b)).symm
    change incl (dehomogChart j d (F b) (hF b)) ∈ overlapIdeal F hF i j
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨b, rfl⟩)
  exact hle (Ideal.mem_map_of_mem incl.toRingHom ha)

/-- Čech global sections `H^0(Z, O_Z(k))` on the standard affine open cover `{D_+(x_i) ∩ Z}`. -/
def CechH0O {n d : ℕ} (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d) (k : ℕ) :
    Submodule ℂ (∀ i : Fin n, ChartQuot F hF i) where
  carrier := { t | ∀ i j : Fin n,
    Ideal.Quotient.mk (overlapIdeal F hF i j) (chartRatio i j ^ k) *
      chartRightToOverlapQuot F hF i j (t j) =
      chartToOverlapQuot F hF i j (t i) }
  add_mem' {t₁ t₂} h₁ h₂ i j := by
    change Ideal.Quotient.mk (overlapIdeal F hF i j) (chartRatio i j ^ k) *
      (chartRightToOverlapQuot F hF i j).toLinearMap (t₁ j + t₂ j) =
      (chartToOverlapQuot F hF i j).toLinearMap (t₁ i + t₂ i)
    rw [LinearMap.map_add, LinearMap.map_add, mul_add]
    exact congr_arg₂ (· + ·) (h₁ i j) (h₂ i j)
  zero_mem' i j := by
    change Ideal.Quotient.mk (overlapIdeal F hF i j) (chartRatio i j ^ k) *
      (chartRightToOverlapQuot F hF i j).toLinearMap 0 =
      (chartToOverlapQuot F hF i j).toLinearMap 0
    rw [LinearMap.map_zero, LinearMap.map_zero, mul_zero]
  smul_mem' c {t} ht i j := by
    change Ideal.Quotient.mk (overlapIdeal F hF i j) (chartRatio i j ^ k) *
      (chartRightToOverlapQuot F hF i j).toLinearMap (c • t j) =
      (chartToOverlapQuot F hF i j).toLinearMap (c • t i)
    rw [LinearMap.map_smul, LinearMap.map_smul, mul_smul_comm]
    exact congr_arg (c • ·) (ht i j)

/-- Restriction map `R_k → H^0(Z, O_Z(k))` (`paper.tex` eq. (1)). -/
def resO {n d : ℕ} (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d) (k : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin n) ℂ k →ₗ[ℂ] CechH0O F hF k where
  toFun g :=
    ⟨fun i => Ideal.Quotient.mk (chartIdeal F hF i) (dehomogChart i k g.1 g.2), fun i j => by
      have hL : chartRightToOverlapQuot F hF i j
          (Ideal.Quotient.mk (chartIdeal F hF j) (dehomogChart j k g.1 g.2)) =
          Ideal.Quotient.mk (overlapIdeal F hF i j)
            (Subalgebra.inclusion (chartRing_mono (by simp)) (dehomogChart j k g.1 g.2)) := rfl
      have hR : chartToOverlapQuot F hF i j
          (Ideal.Quotient.mk (chartIdeal F hF i) (dehomogChart i k g.1 g.2)) =
          Ideal.Quotient.mk (overlapIdeal F hF i j)
            (Subalgebra.inclusion (chartRing_mono (by simp)) (dehomogChart i k g.1 g.2)) := rfl
      rw [hL, hR, ← map_mul]
      congr 1
      apply Subtype.ext
      simpa [Subalgebra.coe_mul, Subalgebra.coe_pow] using chartRatio_pow_mul_dehomog i j g.2⟩
  map_add' g₁ g₂ := by
    ext i
    simp only [Submodule.coe_add, Pi.add_apply, ← map_add]
    congr 1
    apply Subtype.ext
    simp [dehomogChart, map_add]
  map_smul' c g := by
    ext i
    simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply]
    change Ideal.Quotient.mk _ _ = c • Ideal.Quotient.mk _ _
    rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, ← map_smul]
    congr 1
    apply Subtype.ext
    simp [dehomogChart, map_smul]

/-- Degree-`k` homogeneous piece `(I_Z^{sat})_k` as a `ℂ`-subspace of `R_k`. -/
def satIdealDeg {n : ℕ} (F : Fin n → FormRing n) (k : ℕ) :
    Submodule ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :=
  ((satIdeal F).restrictScalars ℂ).comap (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k).subtype

/-- Saturated Hilbert function `h_Z(k) = dim_ℂ (R / I_Z^{sat})_k` (`paper.tex` eq. (1)). -/
def hZ {n : ℕ} (F : Fin n → FormRing n) (k : ℕ) : ℕ :=
  Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k ⧸ satIdealDeg F k)

/-- Explicit `ℂ`-linear isomorphism between `(MonoIdx n k → ℂ)` and `R_k`. -/
def homogeneousSubmoduleEquiv (n k : ℕ) :
    (MonoIdx n k → ℂ) ≃ₗ[ℂ] MvPolynomial.homogeneousSubmodule (Fin n) ℂ k where
  toFun c := ⟨∑ α : MonoIdx n k, MvPolynomial.C (c α) * monoPoly α, by
    refine (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k).sum_mem fun α _ => ?_
    rw [MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.C_mul']
    exact (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k).smul_mem (c α)
      (monoPoly_isHomogeneous α)⟩
  invFun p α := p.1.coeff (monoToFinsupp α)
  map_add' c₁ c₂ := by apply Subtype.ext; simp [Finset.sum_add_distrib, add_mul]
  map_smul' a c := by
    apply Subtype.ext
    change ∑ α : MonoIdx n k, MvPolynomial.C (a * c α) * monoPoly α =
      a • ∑ α : MonoIdx n k, MvPolynomial.C (c α) * monoPoly α
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_assoc]
  left_inv c := by
    ext β
    change (∑ α : MonoIdx n k, MvPolynomial.C (c α) * monoPoly α).coeff (monoToFinsupp β) = c β
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single β]
    · rw [MvPolynomial.coeff_C_mul, coeff_monoPoly, ite_eq_left rfl, mul_one]
    · intro α _ hα; rw [MvPolynomial.coeff_C_mul, coeff_monoPoly, ite_eq_right hα, mul_zero]
    · intro h; exact absurd (Finset.mem_univ β) h
  right_inv p := by
    apply Subtype.ext; ext m
    change (∑ α : MonoIdx n k, MvPolynomial.C (p.1.coeff (monoToFinsupp α)) *
          monoPoly α).coeff m = p.1.coeff m
    rw [MvPolynomial.coeff_sum]
    by_cases hm : m.degree = k
    · let β : MonoIdx n k := ⟨fun j => m j, (finsupp_degree_eq_sum m).symm.trans hm⟩
      have hβ : monoToFinsupp β = m := by ext j; rfl
      rw [Finset.sum_eq_single β]
      · rw [MvPolynomial.coeff_C_mul, monoPoly, MvPolynomial.coeff_monomial, ite_eq_left hβ, mul_one, hβ]
      · intro α _ hα
        have hne : monoToFinsupp α ≠ m := fun he => hα (monoToFinsupp_injective (he.trans hβ.symm))
        rw [MvPolynomial.coeff_C_mul, monoPoly, MvPolynomial.coeff_monomial, ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ β) h
    · rw [Finset.sum_eq_zero]
      · symm; by_contra hne
        have hw := p.2 hne
        rw [Finsupp.degree_eq_weight_one] at hm
        exact hm hw
      · intro α _
        have hne : monoToFinsupp α ≠ m := fun he => hm (he ▸ monoToFinsupp_degree α)
        rw [MvPolynomial.coeff_C_mul, monoPoly, MvPolynomial.coeff_monomial, ite_eq_right hne, mul_zero]

instance instFiniteDimensionalHomogeneousSubmodule (n k : ℕ) :
    FiniteDimensional ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :=
  Module.Finite.of_basis ((Pi.basisFun ℂ (MonoIdx n k)).map (homogeneousSubmoduleEquiv n k))

/-- Exact kernel of `resO`: `ker (R_k → H^0(Z, O_Z(k))) = (I_Z^{sat})_k`. -/
theorem ker_resO_eq_satIdealDeg {n d : ℕ} (F : Fin n → FormRing n)
    (hF : ∀ b, (F b).IsHomogeneous d) (k : ℕ) :
    LinearMap.ker (resO F hF k) = satIdealDeg F k := by
  ext g
  simp only [LinearMap.mem_ker, satIdealDeg, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.restrictScalars_mem]
  rw [mem_satIdeal_iff_forall_dehomog hF g.2]
  constructor
  · intro h0 i
    have hi := congr_fun (congr_arg Subtype.val h0) i
    exact Ideal.Quotient.eq_zero_iff_mem.mp hi
  · intro hall
    apply Subtype.ext
    ext i
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hall i)

private lemma finrank_range_eq_finrank_quotKer {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (f : V →ₗ[ℂ] W) :
    Module.finrank ℂ (LinearMap.range f) = Module.finrank ℂ (V ⧸ LinearMap.ker f) := by
  let g : (V ⧸ LinearMap.ker f) →ₗ[ℂ] LinearMap.range f :=
    { toFun := fun x => Quotient.liftOn' x (fun u : V => (⟨f u, u, rfl⟩ : LinearMap.range f))
        (fun u v huv => Subtype.ext <| by
          have hmk : (Submodule.Quotient.mk u : V ⧸ LinearMap.ker f) = Submodule.Quotient.mk v :=
            Quotient.sound' huv
          rw [Submodule.Quotient.eq, LinearMap.mem_ker] at hmk
          calc f u = f ((u - v) + v) := by rw [sub_add_cancel]
          _ = f (u - v) + f v := map_add f _ _
          _ = 0 + f v := by rw [hmk]
          _ = f v := zero_add _)
      map_add' := fun x y => by
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact Subtype.ext (map_add f u v)
      map_smul' := fun c x => by
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact Subtype.ext (map_smul f c u) }
  have hbij : Function.Bijective g := by
    constructor
    · intro x y hxy
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [Submodule.Quotient.eq]
      have hfg : f u = f v := congr_arg Subtype.val hxy
      rw [LinearMap.mem_ker]
      calc f (u - v) = f (u + -v) := by rw [sub_eq_add_neg]
      _ = f u + f (-v) := map_add f u (-v)
      _ = f v + f (-v) := by rw [hfg]
      _ = f (v + -v) := (map_add f v (-v)).symm
      _ = f 0 := by rw [add_neg_cancel]
      _ = 0 := map_zero f
    · rintro ⟨_, u, rfl⟩
      exact ⟨Submodule.Quotient.mk u, rfl⟩
  exact (LinearEquiv.ofBijective g hbij).finrank_eq.symm

/-- Verbatim equation (1) of `paper.tex`:
`dim_ℂ im(R_k → H^0(Z, O_Z(k))) = dim_ℂ (R / I_Z^{sat})_k = h_Z(k)`. -/
theorem finrank_range_resO_eq_hZ {n d : ℕ} (F : Fin n → FormRing n)
    (hF : ∀ b, (F b).IsHomogeneous d) (k : ℕ) :
    Module.finrank ℂ (LinearMap.range (resO F hF k)) = hZ F k := by
  rw [hZ, ← ker_resO_eq_satIdealDeg F hF k]
  exact finrank_range_eq_finrank_quotKer (resO F hF k)

/-- Off the resultant hypersurface (`¬ HasNontrivialZero F`), `I_Z^{sat} = R` and `h_Z(k) = 0`. -/
theorem hZ_eq_zero_of_no_zero {n : ℕ} {F : Fin n → FormRing n}
    (hno : ¬ HasNontrivialZero F) (k : ℕ) : hZ F k = 0 := by
  have htop : satIdeal F = ⊤ := by
    rw [Ideal.eq_top_iff_one, mem_satIdeal_iff_forall_X_pow]
    intro i
    obtain ⟨N, hN⟩ := exists_X_pow_mem_formIdeal_of_no_zero hno i
    exact ⟨N, by simpa using hN⟩
  have hdeg_top : satIdealDeg F k = ⊤ := by
    ext g; simp [satIdealDeg, htop]
  rw [hZ, hdeg_top]
  have : Subsingleton (↥(MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) ⧸ (⊤ : Submodule ℂ _)) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

/-! ## 3. Scheme-theoretic linear span (`[CFGL26, Definition 2.8]`) -/

/-- Canonical `ℂ`-linear isomorphism between `(Fin n → ℂ)` and degree-1 homogeneous forms `R_1`. -/
def linearFormEquiv (n : ℕ) :
    (Fin n → ℂ) ≃ₗ[ℂ] MvPolynomial.homogeneousSubmodule (Fin n) ℂ 1 where
  toFun c := ⟨∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i, by
    refine (MvPolynomial.homogeneousSubmodule (Fin n) ℂ 1).sum_mem fun i _ => ?_
    rw [MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.C_mul']
    exact (MvPolynomial.homogeneousSubmodule (Fin n) ℂ 1).smul_mem (c i)
      (MvPolynomial.isHomogeneous_X ℂ i)⟩
  invFun ℓ i := ℓ.1.coeff (Finsupp.single i 1)
  map_add' c₁ c₂ := by
    apply Subtype.ext
    simp [Finset.sum_add_distrib, add_mul]
  map_smul' a c := by
    apply Subtype.ext
    change ∑ i : Fin n, MvPolynomial.C (a * c i) * MvPolynomial.X i =
      a • ∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_assoc]
  left_inv c := by
    ext i
    change (∑ j : Fin n, MvPolynomial.C (c j) * MvPolynomial.X j).coeff (Finsupp.single i 1) = c i
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i]
    · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    · intro j _ hji
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        ite_eq_right (fun h => hji (Finsupp.single_left_injective one_ne_zero h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  right_inv ℓ := by
    apply Subtype.ext
    ext m
    change (∑ j : Fin n, MvPolynomial.C (ℓ.1.coeff (Finsupp.single j 1)) *
          MvPolynomial.X j).coeff m = ℓ.1.coeff m
    rw [MvPolynomial.coeff_sum]
    by_cases hm : m.degree = 1
    · have hex : ∃ i : Fin n, m = Finsupp.single i 1 := by
        have hsum : ∑ i : Fin n, m i = 1 := (finsupp_degree_eq_sum m).symm.trans hm
        obtain ⟨i, hi⟩ : ∃ i : Fin n, m i ≠ 0 := by
          by_contra hall; push Not at hall; simp [hall] at hsum
        refine ⟨i, ?_⟩
        ext j
        rw [Finsupp.single_apply]
        have hle : m i ≤ 1 := by
          calc m i ≤ ∑ k, m k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          _ = 1 := hsum
        split_ifs with hij
        · subst hij
          exact Nat.le_antisymm hle (Nat.pos_of_ne_zero hi)
        · have hpair : m i + m j ≤ ∑ k, m k := by
            calc m i + m j = ∑ k ∈ ({i, j} : Finset (Fin n)), m k := (Finset.sum_pair hij).symm
            _ ≤ ∑ k, m k := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          exact Nat.eq_zero_of_le_zero
            (Nat.le_of_add_le_add_left (le_trans (Nat.add_le_add_right (Nat.pos_of_ne_zero hi) (m j))
              (hpair.trans_eq hsum)))
      obtain ⟨i, rfl⟩ := hex
      rw [Finset.sum_eq_single i]
      · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      · intro j _ hji
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          ite_eq_right (fun h => hji (Finsupp.single_left_injective one_ne_zero h)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [Finset.sum_eq_zero]
      · symm
        by_contra hne
        have hw := ℓ.2 hne
        rw [Finsupp.degree_eq_weight_one] at hm
        exact hm hw
      · intro j _
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right, mul_zero]
        intro h
        apply hm
        rw [← h, Finsupp.degree_single]

lemma eval_linearFormEquiv {n : ℕ} (c v : Fin n → ℂ) :
    MvPolynomial.eval v (linearFormEquiv n c).1 = dotProduct c v := by
  simp [linearFormEquiv, dotProduct]

/-- The affine scheme-theoretic linear span of `Z` in `ℂ^n` (`[CFGL26, Definition 2.8]`):
the vanishing locus of all degree-1 forms in the saturated ideal `I_Z^{sat}`. -/
def schemeLinearSpan {n : ℕ} (F : Fin n → FormRing n) : Submodule ℂ (Fin n → ℂ) where
  carrier := { v | ∀ ℓ : MvPolynomial.homogeneousSubmodule (Fin n) ℂ 1,
    ℓ ∈ satIdealDeg F 1 → MvPolynomial.eval v ℓ.1 = 0 }
  add_mem' {u v} hu hv ℓ hℓ := by
    have hlin : ∀ (w : Fin n → ℂ),
        MvPolynomial.eval w ℓ.1 = dotProduct ((linearFormEquiv n).symm ℓ) w := fun w => by
      have := eval_linearFormEquiv ((linearFormEquiv n).symm ℓ) w
      simpa using this
    rw [hlin (u + v), dotProduct_add, ← hlin u, ← hlin v, hu ℓ hℓ, hv ℓ hℓ, add_zero]
  zero_mem' ℓ _ := by
    have := eval_linearFormEquiv ((linearFormEquiv n).symm ℓ) 0
    simpa using this
  smul_mem' a {v} hv ℓ hℓ := by
    have hlin : ∀ (w : Fin n → ℂ),
        MvPolynomial.eval w ℓ.1 = dotProduct ((linearFormEquiv n).symm ℓ) w := fun w => by
      have := eval_linearFormEquiv ((linearFormEquiv n).symm ℓ) w
      simpa using this
    rw [hlin (a • v), dotProduct_smul, ← hlin v, hv ℓ hℓ, smul_zero]

/-- Exact dimension of the scheme-theoretic linear span: `dim_ℂ Span_sch(Z) = h_Z(1)`. -/
theorem finrank_schemeLinearSpan_eq_hZ_one {n : ℕ} (F : Fin n → FormRing n) :
    Module.finrank ℂ (schemeLinearSpan F) = hZ F 1 := by
  let U : Submodule ℂ (Fin n → ℂ) :=
    (satIdealDeg F 1).map (linearFormEquiv n).symm.toLinearMap
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
  let e := Submodule.prodEquivOfIsCompl U W hW
  let proj : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    U.subtype.comp ((LinearMap.fst ℂ U W).comp e.symm.toLinearMap)
  have hrange_proj : LinearMap.range proj = U := by
    ext c
    constructor
    · rintro ⟨x, rfl⟩
      exact ((LinearMap.fst ℂ U W) (e.symm x)).2
    · intro hc
      refine ⟨c, ?_⟩
      have he : e.symm c = (⟨c, hc⟩, 0) := by
        apply e.injective
        rw [LinearEquiv.apply_symm_apply]
        change c = c + 0
        exact (add_zero c).symm
      simp [proj, he]
  let P : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' proj
  have hP_mul : P.mulVecLin = proj := by
    change Matrix.toLin' (LinearMap.toMatrix' proj) = proj
    exact Matrix.toLin'_toMatrix' proj
  have hker_Pt : LinearMap.ker P.transpose.mulVecLin = schemeLinearSpan F := by
    ext v
    rw [LinearMap.mem_ker]
    have hdot : ∀ x : Fin n → ℂ, dotProduct (proj x) v = dotProduct x (P.transpose.mulVec v) := by
      intro x
      rw [← hP_mul]
      change dotProduct (P.mulVec x) v = dotProduct x (P.transpose.mulVec v)
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    constructor
    · intro hv ℓ hℓ
      change P.transpose.mulVec v = 0 at hv
      have hcU : (linearFormEquiv n).symm ℓ ∈ U := ⟨ℓ, hℓ, rfl⟩
      rw [← hrange_proj] at hcU
      obtain ⟨x, hx⟩ := hcU
      have hev : MvPolynomial.eval v ℓ.1 = dotProduct ((linearFormEquiv n).symm ℓ) v := by
        simpa using eval_linearFormEquiv ((linearFormEquiv n).symm ℓ) v
      rw [hev, ← hx, hdot x, hv, dotProduct_zero]
    · intro hv
      ext i
      have hpi : proj (Pi.single i 1) ∈ U := hrange_proj ▸ ⟨Pi.single i 1, rfl⟩
      obtain ⟨ℓ, hℓ, hℓeq⟩ := hpi
      have hev : MvPolynomial.eval v ℓ.1 = dotProduct (proj (Pi.single i 1)) v := by
        have h1 := eval_linearFormEquiv ((linearFormEquiv n).symm ℓ) v
        have h2 : (linearFormEquiv n ((linearFormEquiv n).symm ℓ)).1 = ℓ.1 :=
          congr_arg Subtype.val ((linearFormEquiv n).apply_symm_apply ℓ)
        rw [h2] at h1
        rw [h1, ← hℓeq]
        rfl
      have h0 : dotProduct (Pi.single i 1) (P.transpose.mulVec v) = 0 := by
        rw [← hdot (Pi.single i 1), ← hev]
        exact hv ℓ hℓ
      change P.transpose.mulVec v i = 0
      simpa only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] using h0
  have hrank_P : P.rank = Module.finrank ℂ (satIdealDeg F 1) := by
    have h1 : P.rank = Module.finrank ℂ U := by
      rw [← Matrix.finrank_range_mulVecLin]
      rw [hP_mul, hrange_proj]
    rw [h1]
    exact (Submodule.equivMapOfInjective (linearFormEquiv n).symm.toLinearMap
      (linearFormEquiv n).symm.injective (satIdealDeg F 1)).finrank_eq.symm
  have hrank_Pt : P.transpose.rank = Module.finrank ℂ (satIdealDeg F 1) := by
    rw [Matrix.rank_transpose, hrank_P]
  have hrn := LinearMap.finrank_range_add_finrank_ker P.transpose.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, hker_Pt, Module.finrank_fin_fun] at hrn
  rw [hrank_Pt] at hrn
  have hquot := Submodule.finrank_quotient_add_finrank (satIdealDeg F 1)
  have hfinR1 : Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ 1) = n := by
    rw [← (linearFormEquiv n).finrank_eq, Module.finrank_fin_fun]
  rw [hfinR1] at hquot
  change hZ F 1 + Module.finrank ℂ (satIdealDeg F 1) = n at hquot
  omega

/-! ## 4. Unconditional monotonicity `h_Z(k₁) ≤ h_Z(k₂)` for `1 ≤ k₁ ≤ k₂` -/

/-- Infinite-field subspace avoidance: a finite family of proper `ℂ`-subspaces cannot cover `V`. -/
lemma exists_not_mem_biUnion_proper_subspaces {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Finset (Submodule ℂ V)) (hS : ∀ W ∈ S, W ≠ ⊤) :
    ∃ v : V, ∀ W ∈ S, v ∉ W := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert W₀ S hW₀ ih =>
    obtain ⟨v, hv⟩ := ih (fun W hW => hS W (Finset.mem_insert_of_mem hW))
    by_cases hv0 : v ∈ W₀
    · have hne_top : W₀ ≠ ⊤ := hS W₀ (Finset.mem_insert_self W₀ S)
      obtain ⟨w, hw⟩ : ∃ w : V, w ∉ W₀ := by
        by_contra hall; push Not at hall
        exact hne_top (eq_top_iff.mpr fun x _ => hall x)
      have hatmost : ∀ W ∈ insert W₀ S,
          ∀ k₁ k₂ : ℕ, v + ((k₁ + 1 : ℕ) : ℂ) • w ∈ W → v + ((k₂ + 1 : ℕ) : ℂ) • w ∈ W →
            k₁ = k₂ := by
        intro W hW k₁ k₂ h1 h2
        by_contra hne
        have hdiff : (((k₁ + 1 : ℕ) : ℂ) - ((k₂ + 1 : ℕ) : ℂ)) • w ∈ W := by
          have := W.sub_mem h1 h2
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
        have hcne : (((k₁ + 1 : ℕ) : ℂ) - ((k₂ + 1 : ℕ) : ℂ)) ≠ 0 := by
          intro h0
          have heq : ((k₁ + 1 : ℕ) : ℂ) = ((k₂ + 1 : ℕ) : ℂ) := sub_eq_zero.mp h0
          have heq' : k₁ + 1 = k₂ + 1 := Nat.cast_injective heq
          omega
        have hwW : w ∈ W := by
          have := W.smul_mem ((((k₁ + 1 : ℕ) : ℂ) - ((k₂ + 1 : ℕ) : ℂ))⁻¹) hdiff
          rwa [smul_smul, inv_mul_cancel₀ hcne, one_smul] at this
        rcases Finset.mem_insert.mp hW with rfl | hWS
        · exact hw hwW
        · have hvW : v ∈ W := by
            have := W.sub_mem h1 (W.smul_mem ((k₁ + 1 : ℕ) : ℂ) hwW)
            simpa using this
          exact hv W hWS hvW
      let bad : Finset ℕ := (insert W₀ S).biUnion fun W =>
        (Finset.range ((insert W₀ S).card + 1)).filter fun k => v + ((k + 1 : ℕ) : ℂ) • w ∈ W
      have hcard_le : bad.card ≤ (insert W₀ S).card := by
        calc bad.card
            ≤ ∑ W ∈ insert W₀ S,
                ((Finset.range ((insert W₀ S).card + 1)).filter
                  fun k => v + ((k + 1 : ℕ) : ℂ) • w ∈ W).card := Finset.card_biUnion_le
        _ ≤ ∑ _W ∈ insert W₀ S, 1 := by
              refine Finset.sum_le_sum fun W hW => Finset.card_le_one.mpr ?_
              intro a ha b hb
              exact hatmost W hW a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        _ = (insert W₀ S).card := by simp
      have hne_sdiff : (Finset.range ((insert W₀ S).card + 1) \ bad).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have hsub : Finset.range ((insert W₀ S).card + 1) ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range] at hle
        omega
      obtain ⟨k, hk⟩ := hne_sdiff
      rw [Finset.mem_sdiff, Finset.mem_range] at hk
      refine ⟨v + ((k + 1 : ℕ) : ℂ) • w, fun W hW hmem => hk.2 ?_⟩
      exact Finset.mem_biUnion.mpr ⟨W, hW, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, hmem⟩⟩
    · refine ⟨v, fun W hW => ?_⟩
      rcases Finset.mem_insert.mp hW with rfl | hWS
      · exact hv0
      · exact hv W hWS

/-- The saturated ideal `I_Z^{sat}` is itself saturated: `irrelIdeal n` is never contained in an
associated prime of `R / I_Z^{sat}`. -/
lemma irrelIdeal_not_le_associatedPrime {n : ℕ} (F : Fin n → FormRing n)
    {P : Ideal (FormRing n)} (hP : P ∈ associatedPrimes (FormRing n) (FormRing n ⧸ satIdeal F)) :
    ¬ irrelIdeal n ≤ P := by
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hP
  obtain ⟨hPprime, x, hx⟩ := hP
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  intro hle
  have hg_sat : g ∈ satIdeal F := by
    rw [mem_satIdeal_iff_forall_X_pow]
    intro i
    have hXiP : (MvPolynomial.X i : FormRing n) ∈ P := hle (Ideal.subset_span ⟨i, rfl⟩)
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot] at hXiP
    have hmul0 : Ideal.Quotient.mk (satIdeal F) (MvPolynomial.X i * g) = 0 := hXiP
    have hmul_sat : MvPolynomial.X i * g ∈ satIdeal F := Ideal.Quotient.eq_zero_iff_mem.mp hmul0
    obtain ⟨M, hM⟩ := (mem_satIdeal_iff_forall_X_pow F _).mp hmul_sat i
    refine ⟨M + 1, ?_⟩
    rwa [pow_succ, mul_assoc]
  apply hPprime.ne_top
  rw [hx, eq_top_iff]
  intro r _
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
  have hg0 : Ideal.Quotient.mk (satIdeal F) g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg_sat
  simp [hg0]

/-- There always exists a linear form `ℓ ∈ R_1` that is a nonzerodivisor modulo `I_Z^{sat}`. -/
theorem exists_nonzerodivisor_linear_form {n : ℕ} (F : Fin n → FormRing n) :
    ∃ ℓ : MvPolynomial.homogeneousSubmodule (Fin n) ℂ 1,
      ∀ g : FormRing n, ℓ.1 * g ∈ satIdeal F → g ∈ satIdeal F := by
  classical
  let Q := FormRing n ⧸ satIdeal F
  have hfin : (associatedPrimes (FormRing n) Q).Finite := associatedPrimes.finite (FormRing n) Q
  let assFinset : Finset (Ideal (FormRing n)) := hfin.toFinset
  let subspaces : Finset (Submodule ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ 1)) :=
    assFinset.image fun P =>
      (P.restrictScalars ℂ).comap (MvPolynomial.homogeneousSubmodule (Fin n) ℂ 1).subtype
  have hproper : ∀ W ∈ subspaces, W ≠ ⊤ := by
    intro W hW htop
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hW
    have hPass : P ∈ associatedPrimes (FormRing n) Q := hfin.mem_toFinset.mp hP
    apply irrelIdeal_not_le_associatedPrime F hPass
    rw [irrelIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hXi : (⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩ :
        MvPolynomial.homogeneousSubmodule (Fin n) ℂ 1) ∈
        ((P.restrictScalars ℂ).comap (MvPolynomial.homogeneousSubmodule (Fin n) ℂ 1).subtype) := by
      rw [htop]; trivial
    exact hXi
  obtain ⟨ℓ, hℓ⟩ := exists_not_mem_biUnion_proper_subspaces subspaces hproper
  refine ⟨ℓ, fun g hlg => ?_⟩
  by_contra hg
  have hgne : Ideal.Quotient.mk (satIdeal F) g ≠ 0 := by
    intro h0; exact hg (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨P, hPass, hleP⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing (FormRing n)
    (Ideal.Quotient.mk (satIdeal F) g) hgne
  have hℓP : ℓ.1 ∈ P := by
    apply hleP
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    have : ℓ.1 • Ideal.Quotient.mk (satIdeal F) g = Ideal.Quotient.mk (satIdeal F) (ℓ.1 * g) := rfl
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact hlg
  have hPmem : P ∈ assFinset := hfin.mem_toFinset.mpr hPass
  exact hℓ _ (Finset.mem_image.mpr ⟨P, hPmem, rfl⟩) hℓP

/-- Unconditional monotonicity of the saturated Hilbert function:
for all `n`, `F`, and `k₁ ≤ k₂`, `h_Z(k₁) ≤ h_Z(k₂)`. -/
theorem hZ_mono {n : ℕ} (F : Fin n → FormRing n) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    hZ F k₁ ≤ hZ F k₂ := by
  obtain ⟨ℓ, hℓ⟩ := exists_nonzerodivisor_linear_form F
  have hℓpow : ∀ m : ℕ, ∀ g : FormRing n, ℓ.1 ^ m * g ∈ satIdeal F → g ∈ satIdeal F := by
    intro m
    induction m with
    | zero => intro g hg; simpa using hg
    | succ m ih =>
      intro g hg
      rw [pow_succ', mul_assoc] at hg
      exact ih g (hℓ _ hg)
  let m : ℕ := k₂ - k₁
  have hpow_hom : (ℓ.1 ^ m).IsHomogeneous m := by
    have h := ℓ.2.pow m
    simpa [one_mul] using h
  let mulMap : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k₁ →ₗ[ℂ]
      (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k₂ ⧸ satIdealDeg F k₂) :=
    { toFun := fun g =>
        Submodule.Quotient.mk ⟨ℓ.1 ^ m * g.1, by
          have hm : m + k₁ = k₂ := Nat.sub_add_cancel hle
          rw [← hm]
          exact hpow_hom.mul g.2⟩
      map_add' := fun g₁ g₂ => by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; simp [mul_add]
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; simp }
  have hker : satIdealDeg F k₁ ≤ LinearMap.ker mulMap := by
    intro g hg
    rw [LinearMap.mem_ker]
    dsimp only [mulMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_left (satIdeal F) (ℓ.1 ^ m) hg
  let lifted : (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k₁ ⧸ satIdealDeg F k₁) →ₗ[ℂ]
      (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k₂ ⧸ satIdealDeg F k₂) :=
    Submodule.liftQ (satIdealDeg F k₁) mulMap hker
  have hinj : Function.Injective lifted := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker, Submodule.liftQ_apply] at hx
    dsimp only [mulMap, LinearMap.coe_mk, AddHom.coe_mk] at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact hℓpow m g.1 hx
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- For every `d ≥ 2`, `h_Z(1) ≤ h_Z(d - 1)`. -/
theorem hZ_one_le_hZ_pred {n d : ℕ} (hd : 2 ≤ d) (F : Fin n → FormRing n) :
    hZ F 1 ≤ hZ F (d - 1) :=
  hZ_mono F (by omega)

/-! ## 5. Unconditional boundary cases: `n = 1` and `d = 1` -/

/-- Exact Theorem 1 in the boundary case `n = 1` (for all `d ≥ 1` and all `k ≥ 1`). -/
theorem theorem1_n_one {d k : ℕ} (hd : 1 ≤ d) (_hk : 1 ≤ k)
    (R : MacaulayResultant 1 d)
    (F : Fin 1 → FormRing 1) (hF : ∀ i, (F i).IsHomogeneous d) :
    polyMult (formsToCoeffs d F) R.poly = hZ F k := by
  rw [MacaulayResultant.polyMult_eq le_rfl hd R (macaulayResultant_n_one d)]
  let a : ℂ := formsToCoeffs d F (0, monoIdxOne d)
  have hF0 : F 0 = MvPolynomial.C a * (MvPolynomial.X 0) ^ d := by
    have hrec := congr_fun (coeffsToForms_formsToCoeffs F hF) 0
    rw [← hrec, coeffsToForms]
    have huniv : (Finset.univ : Finset (MonoIdx 1 d)) = {monoIdxOne d} := by
      ext α; simp [monoIdxOne_eq d α]
    rw [huniv, Finset.sum_singleton]
    congr 1
    have hmono : monoToFinsupp (monoIdxOne d) = Finsupp.single 0 d := by
      apply Finsupp.ext; intro j; fin_cases j; simp [monoToFinsupp, monoIdxOne]
    rw [monoPoly, MvPolynomial.X_pow_eq_monomial, hmono]
  by_cases ha : a = 0
  · have hmult : polyMult (formsToCoeffs d F) (macaulayResultant_n_one d).poly = 1 := by
      have hX_ne : (macaulayResultant_n_one d).poly ≠ 0 := (macaulayResultant_n_one d).ne_zero
      have htr : translatePoly (formsToCoeffs d F) (macaulayResultant_n_one d).poly =
          MvPolynomial.X (0, monoIdxOne d) := by
        simp only [macaulayResultant_n_one, translatePoly, MvPolynomial.aeval_X]
        change MvPolynomial.X (0, monoIdxOne d) + MvPolynomial.C a = MvPolynomial.X (0, monoIdxOne d)
        rw [ha, map_zero, add_zero]
      have hge1 : 1 ≤ polyMult (formsToCoeffs d F) (macaulayResultant_n_one d).poly := by
        rw [le_polyMult_iff hX_ne, hasOrderAtLeast_one_iff]
        simpa [macaulayResultant_n_one] using ha
      have hle1 : polyMult (formsToCoeffs d F) (macaulayResultant_n_one d).poly ≤ 1 := by
        have hmem : Finsupp.single ((0 : Fin 1), monoIdxOne d) 1 ∈
            (translatePoly (formsToCoeffs d F) (macaulayResultant_n_one d).poly).support := by
          rw [htr, MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, ite_eq_left rfl]
          exact one_ne_zero
        have := hasOrderAtLeast_polyMult hX_ne _ hmem
        simpa [Finsupp.degree_single] using this
      omega
    have hFzero : formIdeal F = ⊥ := by
      rw [formIdeal, eq_bot_iff, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      simp [hF0, ha]
    have hsat0 : satIdeal F = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      obtain ⟨M, hM⟩ := (mem_satIdeal_iff_forall_X_pow F g).mp hg 0
      rw [hFzero, Ideal.mem_bot] at hM
      exact (mul_eq_zero.mp hM).resolve_left (pow_ne_zero M (MvPolynomial.X_ne_zero 0))
    have hdeg0 : satIdealDeg F k = ⊥ := by
      ext g; simp [satIdealDeg, hsat0]
    have hdimRk : Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 1) ℂ k) = 1 := by
      let e : ℂ ≃ₗ[ℂ] MvPolynomial.homogeneousSubmodule (Fin 1) ℂ k :=
        { toFun := fun c => ⟨MvPolynomial.C c * (MvPolynomial.X 0) ^ k, by
            rw [MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.C_mul']
            have hpow : ((MvPolynomial.X (0 : Fin 1) : FormRing 1) ^ k).IsHomogeneous k := by
              simpa [one_mul] using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 1)).pow k
            exact (MvPolynomial.homogeneousSubmodule _ ℂ _).smul_mem c hpow⟩
          invFun := fun p => p.1.coeff (Finsupp.single 0 k)
          map_add' := fun c₁ c₂ => by apply Subtype.ext; simp [add_mul]
          map_smul' := fun r c => by apply Subtype.ext; simp [Algebra.smul_def, mul_assoc]
          left_inv := fun c => by
            simp [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial]
          right_inv := fun p => by
            apply Subtype.ext; ext m
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.coeff_monomial]
            by_cases hm : m = Finsupp.single 0 k
            · subst hm; simp
            · rw [ite_eq_right (Ne.symm hm), mul_zero]
              symm; by_contra hne
              have hw : m.degree = k := by
                rw [Finsupp.degree_eq_weight_one]; exact p.2 hne
              rw [finsupp_degree_eq_sum] at hw
              simp only [Fin.sum_univ_one] at hw
              apply hm; apply Finsupp.ext; intro j; fin_cases j
              simpa using hw }
      rw [← e.finrank_eq, Module.finrank_self]
    rw [hmult, hZ, hdeg0, (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq, hdimRk]
  · have hmult : polyMult (formsToCoeffs d F) (macaulayResultant_n_one d).poly = 0 :=
      (polyMult_eq_zero_iff (macaulayResultant_n_one d).ne_zero).mpr
        (by simpa [macaulayResultant_n_one] using ha)
    have hno : ¬ HasNontrivialZero F := by
      rintro ⟨x, hx, hfx⟩
      have hx0 : x 0 ≠ 0 := fun h0 => hx (by ext i; fin_cases i; exact h0)
      have h0 := hfx 0
      rw [hF0, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X] at h0
      exact (mul_eq_zero.mp h0).elim ha (pow_ne_zero d hx0)
    rw [hmult, hZ_eq_zero_of_no_zero hno k]

/-- Exact Theorem 1 in the boundary case `d = 1` (for all `n ≥ 1`):
`mult_f Res = h_Z(1) = corank M(f)`. -/
theorem theorem1_d_one {n : ℕ} (hn : 1 ≤ n)
    (R : MacaulayResultant n 1)
    (F : Fin n → FormRing n) (hF : ∀ i, (F i).IsHomogeneous 1) :
    polyMult (formsToCoeffs 1 F) R.poly = hZ F 1 := by
  rw [MacaulayResultant.polyMult_eq hn le_rfl R (macaulayResultant_d_one n hn)]
  change polyMult (formsToCoeffs 1 F) (genericLinearMatrix n).det = hZ F 1
  rw [polyMult_genericLinearMatrix_det_eq_corank hn (formsToCoeffs 1 F),
    ← finrank_schemeLinearSpan_eq_hZ_one F]
  let M : Matrix (Fin n) (Fin n) ℂ := linearCoeffMatrix (formsToCoeffs 1 F)
  have hF_eval : ∀ (x : Fin n → ℂ) (i : Fin n), MvPolynomial.eval x (F i) = M.mulVec x i := by
    intro x i
    have hrec := congr_fun (coeffsToForms_formsToCoeffs F hF) i
    rw [← hrec, coeffsToForms_d_one_eval]
  have hspan_eq : schemeLinearSpan F = LinearMap.ker M.mulVecLin := by
    ext v
    rw [LinearMap.mem_ker]
    constructor
    · intro hv
      ext i
      have hFi_sat : (⟨F i, hF i⟩ : MvPolynomial.homogeneousSubmodule (Fin n) ℂ 1) ∈
          satIdealDeg F 1 :=
        formIdeal_le_satIdeal F (Ideal.subset_span ⟨i, rfl⟩)
      have h0 := hv ⟨F i, hF i⟩ hFi_sat
      rwa [hF_eval v i] at h0
    · intro hMv ℓ hℓ
      by_cases hv0 : v = 0
      · subst hv0
        have := eval_linearFormEquiv ((linearFormEquiv n).symm ℓ) 0
        simpa using this
      · obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
          by_contra hall; push Not at hall; exact hv0 (funext hall)
        obtain ⟨N, hN⟩ := (mem_satIdeal_iff_forall_X_pow F ℓ.1).mp hℓ i
        have hev_ideal : ∀ p ∈ formIdeal F, MvPolynomial.eval v p = 0 := by
          intro p hp
          rw [formIdeal, Ideal.mem_span_range_iff_exists_fun] at hp
          obtain ⟨q, rfl⟩ := hp
          rw [map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [map_mul, hF_eval v j]
          have hj : M.mulVec v j = 0 := congr_fun hMv j
          rw [hj, mul_zero]
        have h0 := hev_ideal _ hN
        rw [map_mul, map_pow, MvPolynomial.eval_X] at h0
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero N hi)
  rw [hspan_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hfin : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
  have hrank_le : M.rank ≤ n := by
    calc M.rank = Module.finrank ℂ (LinearMap.range M.mulVecLin) := (Matrix.finrank_range_mulVecLin M).symm
    _ ≤ Module.finrank ℂ (Fin n → ℂ) := Submodule.finrank_le _
    _ = n := Module.finrank_fin_fun ℂ
  rw [Matrix.finrank_range_mulVecLin, hfin] at hrn
  change n - M.rank = Module.finrank ℂ (LinearMap.ker M.mulVecLin)
  omega

end Galuppi
