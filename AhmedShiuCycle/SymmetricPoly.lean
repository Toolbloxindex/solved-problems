module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Elementary Symmetric Polynomials and Vandermonde-Derivative Identities

This module defines `esymmOf`, the `k`-th elementary symmetric polynomial of a family
`f : ι → R` over an arbitrary `Finset ι` in a commutative ring `R`, and establishes:
- Pascal / insertion / erasure laws and the universal erase-power identity `esymmOf_erase_eq_sum`;
- generating-polynomial identities and the disjoint-union convolution law `esymmOf_union_disjoint`;
- partial-derivative rules `pderiv_prod` and `pderiv_esymmOf`;
- the exact Vandermonde-esymm determinant formula `det_esymmOf_erase_matrix`.
-/

@[expose] public section

namespace AhmedShiuCycle

open scoped BigOperators Matrix

/-- The `k`-th elementary symmetric polynomial of `f : ι → R` over a finite index set `s`. -/
def esymmOf {ι R : Type*} [CommRing R] (s : Finset ι) (f : ι → R) (k : ℕ) : R :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, f i

section BasicEsymm

variable {ι ι' R S : Type*} [CommRing R] [CommRing S]

@[simp]
theorem esymmOf_zero (s : Finset ι) (f : ι → R) : esymmOf s f 0 = 1 := by
  simp [esymmOf]

theorem esymmOf_one (s : Finset ι) (f : ι → R) : esymmOf s f 1 = ∑ i ∈ s, f i := by
  simp [esymmOf, Finset.powersetCard_one]

theorem esymmOf_card (s : Finset ι) (f : ι → R) : esymmOf s f s.card = ∏ i ∈ s, f i := by
  simp [esymmOf, Finset.powersetCard_self]

theorem esymmOf_eq_zero_of_lt (s : Finset ι) (f : ι → R) {k : ℕ} (hk : s.card < k) :
    esymmOf s f k = 0 := by
  simp [esymmOf, Finset.powersetCard_eq_empty.mpr hk]

theorem esymmOf_empty (f : ι → R) (k : ℕ) :
    esymmOf (∅ : Finset ι) f k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact esymmOf_eq_zero_of_lt ∅ f (Nat.succ_pos k)

theorem esymmOf_congr {s t : Finset ι} {f g : ι → R} {k : ℕ}
    (hs : s = t) (hf : ∀ i ∈ s, f i = g i) : esymmOf s f k = esymmOf t g k := by
  subst hs
  unfold esymmOf
  refine Finset.sum_congr rfl fun u hu => ?_
  have hus : u ⊆ s := (Finset.mem_powersetCard.mp hu).1
  exact Finset.prod_congr rfl fun i hi => hf i (hus hi)

theorem map_esymmOf (φ : R →+* S) (s : Finset ι) (f : ι → R) (k : ℕ) :
    φ (esymmOf s f k) = esymmOf s (φ ∘ f) k := by
  simp [esymmOf, map_sum, map_prod]

theorem esymmOf_map (e : ι ↪ ι') (s : Finset ι) (f : ι' → R) (k : ℕ) :
    esymmOf (s.map e) f k = esymmOf s (f ∘ e) k := by
  unfold esymmOf
  rw [Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [Finset.prod_map]

/-- Pascal identity for `esymmOf`: inserting a new element `a ∉ s`. -/
theorem esymmOf_insert [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∉ s) (f : ι → R) (k : ℕ) :
    esymmOf (insert a s) f (k + 1) = esymmOf s f (k + 1) + f a * esymmOf s f k := by
  unfold esymmOf
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · rw [Finset.sum_image, Finset.mul_sum]
    · congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have hts : t ⊆ s := (Finset.mem_powersetCard.mp ht).1
      have hat : a ∉ t := fun h => ha (hts h)
      rw [Finset.prod_insert hat]
    · intro t₁ ht₁ t₂ ht₂ hEq
      have hat₁ : a ∉ t₁ := fun h => ha ((Finset.mem_powersetCard.mp ht₁).1 h)
      have hat₂ : a ∉ t₂ := fun h => ha ((Finset.mem_powersetCard.mp ht₂).1 h)
      have h := congrArg (fun u => u.erase a) hEq
      simpa [Finset.erase_insert hat₁, Finset.erase_insert hat₂] using h
  · rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_image.mp hu₂ with ⟨t, _, rfl⟩
    exact ha ((Finset.mem_powersetCard.mp hu₁).1 (Finset.mem_insert_self a t))

theorem esymmOf_erase_add [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∈ s) (f : ι → R) (k : ℕ) :
    esymmOf s f (k + 1) = esymmOf (s.erase a) f (k + 1) + f a * esymmOf (s.erase a) f k := by
  conv_lhs => rw [← Finset.insert_erase ha]
  exact esymmOf_insert (Finset.notMem_erase a s) f k

/-- Universal erase-power identity: expresses `e_r(s \ {a})` as a polynomial in `-f a`
with coefficients `e_{r-k}(s)`. -/
theorem esymmOf_erase_eq_sum [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∈ s) (f : ι → R) :
    ∀ r : ℕ, esymmOf (s.erase a) f r =
      ∑ k ∈ Finset.range (r + 1), esymmOf s f (r - k) * (-f a) ^ k
  | 0 => by simp
  | r + 1 => by
      have hrec := esymmOf_erase_add ha f r
      have hih := esymmOf_erase_eq_sum ha f r
      have hsub : esymmOf (s.erase a) f (r + 1) =
          esymmOf s f (r + 1) + (-f a) * esymmOf (s.erase a) f r := by
        rw [hrec]; ring
      rw [hsub, hih, Finset.mul_sum,
        Finset.sum_range_succ' (fun k => esymmOf s f (r + 1 - k) * (-f a) ^ k) (r + 1)]
      simp only [Nat.sub_zero, pow_zero, mul_one, Nat.add_sub_add_right]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']
      ring

/-- Symmetric difference identity: deleting `a` versus deleting `b` from `s`. -/
theorem esymmOf_erase_sub_erase [DecidableEq ι] {s : Finset ι} {a b : ι}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (f : ι → R) (k : ℕ) :
    esymmOf (s.erase a) f (k + 1) - esymmOf (s.erase b) f (k + 1) =
      (f b - f a) * esymmOf ((s.erase a).erase b) f k := by
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have ha' : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
  rw [esymmOf_erase_add hb' f k, esymmOf_erase_add ha' f k, Finset.erase_right_comm]
  ring

theorem esymmOf_erase_eq_of_eq [DecidableEq ι] {s : Finset ι} {a b : ι}
    (ha : a ∈ s) (hb : b ∈ s) (f : ι → R) (hfab : f a = f b) (r : ℕ) :
    esymmOf (s.erase a) f r = esymmOf (s.erase b) f r := by
  by_cases hab : a = b
  · subst hab; rfl
  · cases r with
    | zero => simp
    | succ k =>
        have h := esymmOf_erase_sub_erase ha hb hab f k
        rw [hfab, sub_self, zero_mul] at h
        exact sub_eq_zero.mp h

end BasicEsymm

section GeneratingPoly

variable {ι R : Type*} [CommRing R]

/-- Generating polynomial identity: the `k`-th coefficient of `∏ i ∈ s, (1 + f i * X)`
is `esymmOf s f k`. -/
theorem coeff_prod_one_add_C_mul_X [DecidableEq ι] (s : Finset ι) (f : ι → R) (k : ℕ) :
    (∏ i ∈ s, (1 + Polynomial.C (f i) * Polynomial.X)).coeff k = esymmOf s f k := by
  induction s using Finset.induction generalizing k with
  | empty =>
      simp [esymmOf_empty, Polynomial.coeff_one]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, add_mul, one_mul, Polynomial.coeff_add,
        mul_assoc, Polynomial.coeff_C_mul]
      cases k with
      | zero =>
          simp [ih 0]
      | succ k =>
          rw [Polynomial.coeff_X_mul, ih (k + 1), ih k, esymmOf_insert ha]

/-- Disjoint-union convolution identity for `esymmOf`. -/
theorem esymmOf_union_disjoint [DecidableEq ι] {s t : Finset ι} (hst : Disjoint s t)
    (f : ι → R) (r : ℕ) :
    esymmOf (s ∪ t) f r =
      ∑ k ∈ Finset.range (r + 1), esymmOf s f k * esymmOf t f (r - k) := by
  rw [← coeff_prod_one_add_C_mul_X, Finset.prod_union hst, Polynomial.coeff_mul]
  have hant := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b =>
      (∏ i ∈ s, (1 + Polynomial.C (f i) * Polynomial.X)).coeff a *
      (∏ i ∈ t, (1 + Polynomial.C (f i) * Polynomial.X)).coeff b) r
  rw [hant]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_prod_one_add_C_mul_X, coeff_prod_one_add_C_mul_X]

/-- Monic polynomial expansion `∏ i ∈ s, (X + C (f i))` in terms of `esymmOf`. -/
theorem prod_X_add_C_eq_sum_esymmOf [DecidableEq ι] (s : Finset ι) (f : ι → R) :
    ∏ i ∈ s, (Polynomial.X + Polynomial.C (f i)) =
      ∑ k ∈ Finset.range (s.card + 1),
        Polynomial.C (esymmOf s f k) * Polynomial.X ^ (s.card - k) := by
  induction s using Finset.induction with
  | empty =>
      simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha]
      rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      have h1 :
          ∑ x ∈ Finset.range (s.card + 1),
            Polynomial.X * (Polynomial.C (esymmOf s f x) * Polynomial.X ^ (s.card - x)) =
          ∑ x ∈ Finset.range (s.card + 1),
            Polynomial.C (esymmOf s f x) * Polynomial.X ^ (s.card + 1 - x) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxs : x ≤ s.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        have hpow : s.card + 1 - x = (s.card - x) + 1 := by omega
        rw [hpow, pow_succ']
        ring
      have h2 :
          ∑ x ∈ Finset.range (s.card + 1),
            Polynomial.C (f a) * (Polynomial.C (esymmOf s f x) * Polynomial.X ^ (s.card - x)) =
          ∑ x ∈ Finset.range (s.card + 1),
            Polynomial.C (f a * esymmOf s f x) * Polynomial.X ^ (s.card - x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← mul_assoc, ← map_mul]
      rw [h1, h2]
      rw [Finset.sum_range_succ' _ (s.card + 1)]
      rw [Finset.sum_range_succ' (fun x => Polynomial.C (esymmOf s f x) * Polynomial.X ^ (s.card + 1 - x)) s.card]
      rw [Finset.sum_range_succ (fun x => Polynomial.C (f a * esymmOf s f x) * Polynomial.X ^ (s.card - x)) s.card]
      simp only [Nat.sub_zero, esymmOf_zero, map_one, one_mul, Nat.succ_sub_succ_eq_sub,
        Nat.sub_self, pow_zero, mul_one]
      have hlast : esymmOf (insert a s) f (s.card + 1) = f a * esymmOf s f s.card := by
        rw [esymmOf_insert ha, esymmOf_eq_zero_of_lt s f (Nat.lt_succ_self s.card), zero_add]
      have hmid :
          ∑ k ∈ Finset.range s.card,
            Polynomial.C (esymmOf (insert a s) f (k + 1)) * Polynomial.X ^ (s.card - k) =
          (∑ k ∈ Finset.range s.card,
            Polynomial.C (esymmOf s f (k + 1)) * Polynomial.X ^ (s.card - k)) +
          (∑ k ∈ Finset.range s.card,
            Polynomial.C (f a * esymmOf s f k) * Polynomial.X ^ (s.card - k)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [esymmOf_insert ha, map_add, add_mul]
      rw [Finset.sum_range_succ (fun k =>
          Polynomial.C (esymmOf (insert a s) f (k + 1)) * Polynomial.X ^ (s.card - k)) s.card]
      simp only [Nat.sub_self, pow_zero, mul_one]
      rw [hmid, hlast]
      ring

/-- Evaluation expansion of `∏ i ∈ s, (f i - y)` in any commutative ring `R`. -/
theorem prod_sub_eq_sum_esymmOf [DecidableEq ι] (s : Finset ι) (f : ι → R) (y : R) :
    ∏ i ∈ s, (f i - y) =
      ∑ r ∈ Finset.range (s.card + 1), (-1 : R) ^ r * esymmOf s f (s.card - r) * y ^ r := by
  have hev := congrArg (Polynomial.eval (-y)) (prod_X_add_C_eq_sum_esymmOf s f)
  simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow] at hev
  have hprod : ∏ i ∈ s, (-y + f i) = ∏ i ∈ s, (f i - y) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [hprod] at hev
  rw [hev, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrs : r ≤ s.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  simp only [Nat.add_sub_cancel]
  have hsub : s.card - (s.card - r) = r := Nat.sub_sub_self hrs
  rw [hsub, neg_eq_neg_one_mul, mul_pow]
  ring

end GeneratingPoly

section PDerivRules

variable {ι σ R : Type*} [CommRing R]

/-- Product rule for `MvPolynomial.pderiv` over an arbitrary `Finset`. -/
theorem pderiv_prod [DecidableEq ι] (v : σ) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    MvPolynomial.pderiv v (∏ i ∈ s, f i) =
      ∑ i ∈ s, MvPolynomial.pderiv v (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul,
        Finset.mul_sum, Finset.sum_insert ha, Finset.erase_insert ha, add_comm]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
        ring

@[simp]
theorem pderiv_esymmOf_zero (v : σ) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    MvPolynomial.pderiv v (esymmOf s f 0) = 0 := by
  simp

/-- Chain rule for partial derivatives of `esymmOf`. -/
theorem pderiv_esymmOf [DecidableEq ι] (v : σ) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    ∀ k : ℕ, MvPolynomial.pderiv v (esymmOf s f (k + 1)) =
      ∑ i ∈ s, MvPolynomial.pderiv v (f i) * esymmOf (s.erase i) f k := by
  induction s using Finset.induction with
  | empty =>
      intro k
      simp [esymmOf_empty]
  | @insert a s ha ih =>
      intro k
      rw [esymmOf_insert ha, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih k,
        Finset.sum_insert ha, Finset.erase_insert ha]
      cases k with
      | zero =>
          simp only [esymmOf_zero, Derivation.map_one_eq_zero, mul_zero, mul_one]
          ring
      | succ m =>
          rw [ih m]
          have hmerge :
              (∑ i ∈ s, MvPolynomial.pderiv v (f i) * esymmOf (s.erase i) f (m + 1)) +
              (∑ i ∈ s, f a * (MvPolynomial.pderiv v (f i) * esymmOf (s.erase i) f m)) =
              ∑ i ∈ s, MvPolynomial.pderiv v (f i) * esymmOf ((insert a s).erase i) f (m + 1) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hia : i ≠ a := fun h => ha (h ▸ hi)
            have ha' : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
            rw [Finset.erase_insert_of_ne hia.symm, esymmOf_insert ha']
            ring
          calc
            (∑ i ∈ s, MvPolynomial.pderiv v (f i) * esymmOf (s.erase i) f (m + 1)) +
              (f a * ∑ i ∈ s, MvPolynomial.pderiv v (f i) * esymmOf (s.erase i) f m +
                esymmOf s f (m + 1) * MvPolynomial.pderiv v (f a))
              = MvPolynomial.pderiv v (f a) * esymmOf s f (m + 1) +
                ((∑ i ∈ s, MvPolynomial.pderiv v (f i) * esymmOf (s.erase i) f (m + 1)) +
                 (∑ i ∈ s, f a * (MvPolynomial.pderiv v (f i) * esymmOf (s.erase i) f m))) := by
                rw [Finset.mul_sum]; ring
            _ = MvPolynomial.pderiv v (f a) * esymmOf s f (m + 1) +
                ∑ i ∈ s, MvPolynomial.pderiv v (f i) * esymmOf ((insert a s).erase i) f (m + 1) := by
                rw [hmerge]

end PDerivRules

section VandermondeDet

variable {ι R : Type*} [CommRing R]

/-- Exact Vandermonde-esymm determinant: for any `m` elements `g j ∈ s`, the `m × m` matrix
`(e_r(s \ {g j}))_{0 ≤ r, j < m}` has determinant `∏_{i < j} (f (g i) - f (g j))`, independent of
the remaining elements of `s`. -/
theorem det_esymmOf_erase_matrix [DecidableEq ι] (m : ℕ) (s : Finset ι)
    (g : Fin m → ι) (hg : ∀ j, g j ∈ s) (f : ι → R) :
    (Matrix.of fun (r j : Fin m) => esymmOf (s.erase (g j)) f r.val).det =
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (f (g i) - f (g j)) := by
  let L : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun r k => if k.val ≤ r.val then esymmOf s f (r.val - k.val) else 0
  let V : Matrix (Fin m) (Fin m) R := (Matrix.vandermonde (fun j : Fin m => -f (g j)))ᵀ
  have hfac : (Matrix.of fun (r j : Fin m) => esymmOf (s.erase (g j)) f r.val) = L * V := by
    ext r j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply, L, V]
    rw [esymmOf_erase_eq_sum (hg j) f r.val]
    have hsum :
        ∑ k : Fin m, (if k.val ≤ r.val then esymmOf s f (r.val - k.val) else 0) * (-f (g j)) ^ k.val =
        ∑ k ∈ Finset.range (r.val + 1), esymmOf s f (r.val - k) * (-f (g j)) ^ k := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m => k.val ≤ r.val)]
      have hzero :
          ∑ k ∈ Finset.univ.filter (fun k : Fin m => ¬ k.val ≤ r.val),
            (if k.val ≤ r.val then esymmOf s f (r.val - k.val) else 0) * (-f (g j)) ^ k.val = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hnk : ¬ k.val ≤ r.val := (Finset.mem_filter.mp hk).2
          simp [hnk]
      rw [hzero, add_zero]
      refine Finset.sum_nbij (fun k : Fin m => k.val) ?_ ?_ ?_ ?_
      · intro k hk
        have hle : k.val ≤ r.val := (Finset.mem_filter.mp hk).2
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
      · intro k₁ _ k₂ _ hEq
        exact Fin.ext hEq
      · intro k hk
        have hkr : k < r.val + 1 := Finset.mem_range.mp hk
        have hkm : k < m := lt_of_lt_of_le hkr (Nat.succ_le_of_lt r.isLt)
        exact ⟨⟨k, hkm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp hkr⟩, rfl⟩
      · intro k hk
        have hle : k.val ≤ r.val := (Finset.mem_filter.mp hk).2
        simp [hle]
    exact hsum.symm
  have hL_tri : L.IsLowerTriangular := by
    intro r k hrk
    have hrk' : r < k := OrderDual.toDual_lt_toDual.mp hrk
    simp [L, not_le.mpr hrk']
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun r _ => ?_
    simp [L]
  rw [hfac, Matrix.det_mul, hL_det, one_mul]
  simp only [V, Matrix.det_transpose, Matrix.det_vandermonde]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  ring

end VandermondeDet

end AhmedShiuCycle
