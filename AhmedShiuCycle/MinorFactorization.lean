module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import AhmedShiuCycle.Model

/-!
# Exact Signed Global Minor Factorization and Irreducibility of `P_m` (Theorem 1.2)

This module proves all three parts of Theorem 1.2 from first principles with zero divisions:
- `minorPolyP`: the homogeneous degree-(m-1) polynomial `P_m(x_1,...,x_m; y)`.
- `MinorIdx`, `minorRowMap`, `minorColEquiv`, `minorSubmatrixPoly`: the `(n+1) × (n+1)`
  Jacobian submatrix `M` for `Leak = {p}` (`2 ≤ p ≤ n`), ordered identically to Theorem 1.2.
- `theorem_1_2_a`: exact signed polynomial identity for `det M` in `ℤ[θ]`, proved via four
  unimodular block-triangular reductions over `ℤ[θ]` without fraction fields.
- `theorem_1_2_b`: exact specialization of `det M` on the hyperplane `H_{a,p} = {y = x_a}`.
- `theorem_1_2_c_irreducible`: elementary proof of irreducibility of `P_m(x_1,...,x_m; y)` in
  `ℂ[x_1,...,x_m, y]` for all `m ≥ 2`.
- `theorem_1_2_c_singularLocus_p_eq_n`: exact defining hypersurface equation of the full
  singular locus `SingularLocus n n {n}` for all `n ≥ 3`.
-/

@[expose] public section

namespace AhmedShiuCycle

open scoped BigOperators Matrix

/-- Polynomial `P_m(x_1,...,x_m; y) = ∑_{r=0}^{m-1} (-1)^r e_{m-1-r}(x) y^r`. -/
noncomputable def minorPolyP {R : Type*} [CommRing R] (m : ℕ) (x : Fin m → R) (y : R) : R :=
  ∑ r ∈ Finset.range m, (-1 : R) ^ r * esymmOf Finset.univ x (m - 1 - r) * y ^ r

section MinorPolyPProperties

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_minorPolyP (φ : R →+* S) (m : ℕ) (x : Fin m → R) (y : R) :
    φ (minorPolyP m x y) = minorPolyP m (φ ∘ x) (φ y) := by
  unfold minorPolyP
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_esymmOf, map_pow]

/-- Exact specialization `P_m(x_1,...,x_m; x_a) = ∏_{i ≠ a} x_i`. -/
theorem minorPolyP_eval_self (m : ℕ) (x : Fin m → R) (a : Fin m) :
    minorPolyP m x (x a) = ∏ i ∈ Finset.univ.erase a, x i := by
  have hm : 1 ≤ m := by have := a.isLt; omega
  have hcard : (Finset.univ.erase a).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  have hprod : esymmOf (Finset.univ.erase a) x (m - 1) = ∏ i ∈ Finset.univ.erase a, x i := by
    rw [← hcard, esymmOf_card]
  rw [← hprod, esymmOf_erase_eq_sum (Finset.mem_univ a) x (m - 1)]
  unfold minorPolyP
  have hrange : m - 1 + 1 = m := by omega
  rw [hrange]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [neg_pow]
  ring

/-- Linear recurrence in `x 0`:
`P_{m+1}(x_0, ..., x_m; y) = (∏_{i=1}^m x_i) + (x_0 - y) * P_m(x_1, ..., x_m; y)`. -/
theorem minorPolyP_succ_decomp (m : ℕ) (_hm : 1 ≤ m) (x : Fin (m + 1) → R) (y : R) :
    minorPolyP (m + 1) x y =
      (∏ i : Fin m, x i.succ) + (x 0 - y) * minorPolyP m (x ∘ Fin.succ) y := by
  have hesymm_succ : ∀ k : ℕ,
      esymmOf Finset.univ x (k + 1) =
        esymmOf Finset.univ (x ∘ Fin.succ) (k + 1) + x 0 * esymmOf Finset.univ (x ∘ Fin.succ) k := by
    intro k
    have huniv : (Finset.univ : Finset (Fin (m + 1))) =
        insert 0 ((Finset.univ : Finset (Fin m)).map (Fin.succEmb m)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j, rfl⟩
    have h0not : (0 : Fin (m + 1)) ∉ (Finset.univ : Finset (Fin m)).map (Fin.succEmb m) := by
      simp [Fin.succEmb]
    rw [huniv, esymmOf_insert h0not, esymmOf_map, esymmOf_map]
    rfl
  have hP_lhs : minorPolyP (m + 1) x y =
      (∑ r ∈ Finset.range m, (-1 : R) ^ r * esymmOf Finset.univ (x ∘ Fin.succ) (m - r) * y ^ r) +
      x 0 * minorPolyP m (x ∘ Fin.succ) y + (-1 : R) ^ m * y ^ m := by
    unfold minorPolyP
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, esymmOf_zero, mul_one]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r < m := Finset.mem_range.mp hr
    have hsub : m - r = (m - 1 - r) + 1 := by omega
    rw [hsub, hesymm_succ (m - 1 - r)]
    ring
  have hP_tail :
      (∑ r ∈ Finset.range m, (-1 : R) ^ r * esymmOf Finset.univ (x ∘ Fin.succ) (m - r) * y ^ r) +
        (-1 : R) ^ m * y ^ m =
      (∏ i : Fin m, x i.succ) - y * minorPolyP m (x ∘ Fin.succ) y := by
    have hcard : esymmOf Finset.univ (x ∘ Fin.succ) m = ∏ i : Fin m, x i.succ := by
      have hc := esymmOf_card (Finset.univ : Finset (Fin m)) (x ∘ Fin.succ)
      simpa [Finset.card_univ, Fintype.card_fin] using hc
    have hshift :
        (∑ r ∈ Finset.range (m + 1),
          (-1 : R) ^ r * esymmOf Finset.univ (x ∘ Fin.succ) (m - r) * y ^ r) =
        (∏ i : Fin m, x i.succ) - y * minorPolyP m (x ∘ Fin.succ) y := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, one_mul, mul_one, hcard]
      unfold minorPolyP
      rw [Finset.mul_sum, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsub : m - (r + 1) = m - 1 - r := by omega
      rw [hsub, pow_succ, pow_succ]
      ring
    rw [← hshift, Finset.sum_range_succ]
    simp only [Nat.sub_self, esymmOf_zero, mul_one]
  rw [hP_lhs]
  calc
    (∑ r ∈ Finset.range m, (-1 : R) ^ r * esymmOf Finset.univ (x ∘ Fin.succ) (m - r) * y ^ r) +
        x 0 * minorPolyP m (x ∘ Fin.succ) y + (-1 : R) ^ m * y ^ m
      = ((∑ r ∈ Finset.range m, (-1 : R) ^ r * esymmOf Finset.univ (x ∘ Fin.succ) (m - r) * y ^ r) +
          (-1 : R) ^ m * y ^ m) + x 0 * minorPolyP m (x ∘ Fin.succ) y := by ring
    _ = ((∏ i : Fin m, x i.succ) - y * minorPolyP m (x ∘ Fin.succ) y) +
          x 0 * minorPolyP m (x ∘ Fin.succ) y := by rw [hP_tail]
    _ = (∏ i : Fin m, x i.succ) + (x 0 - y) * minorPolyP m (x ∘ Fin.succ) y := by ring

end MinorPolyPProperties

section GlobalMinorFactorization

/-- Index type for the `(n + 1) × (n + 1)` Jacobian submatrix `M` when `Leak = {p}`. -/
abbrev MinorIdx (n p : ℕ) := Fin (p - 1) ⊕ Unit ⊕ Unit ⊕ Fin (n - p)

theorem p_sub_one_lt {n p : ℕ} (hp2 : 2 ≤ p) (hpn : p ≤ n) : p - 1 < n :=
  Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hp2) Nat.zero_lt_one) hpn

theorem fin_p_sub_one_lt {n p : ℕ} (hpn : p ≤ n) (i : Fin (p - 1)) : i.val < n :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le p 1)) hpn

theorem p_add_fin_lt {n p : ℕ} (hpn : p ≤ n) (j : Fin (n - p)) : p + j.val < n :=
  Nat.lt_of_lt_of_eq (Nat.add_lt_add_left j.isLt p) (Nat.add_sub_of_le hpn)

theorem n_sub_one_lt_of_hp2 {n p : ℕ} (hp2 : 2 ≤ p) (hpn : p ≤ n) : n - 1 < n :=
  Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_trans hp2 hpn)) Nat.zero_lt_one

theorem n_sub_one_lt {n : ℕ} (hn : 3 ≤ n) : n - 1 < n :=
  Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_trans (Nat.le_succ 2) hn)) Nat.zero_lt_one

theorem fin_n_sub_one_lt {n : ℕ} (i : Fin (n - 1)) : i.val < n :=
  Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)

/-- Row selection map `MinorIdx n p → CoeffIdx n p` matching Theorem 1.2:
`(e_1, ..., e_{p-1}, κ, e_n - ∏ k, e_1^* κ, ..., e_{n-p}^* κ)`. -/
def minorRowMap (n p : ℕ) (hp2 : 2 ≤ p) (hpn : p ≤ n) : MinorIdx n p → CoeffIdx n p
  | Sum.inl i => Sum.inl ⟨i.val, fin_p_sub_one_lt hpn i⟩
  | Sum.inr (Sum.inl ()) => Sum.inr ⟨0, Nat.succ_pos (n - p)⟩
  | Sum.inr (Sum.inr (Sum.inl ())) => Sum.inl ⟨n - 1, n_sub_one_lt_of_hp2 hp2 hpn⟩
  | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inr ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- Column map `MinorIdx n p → ParamIdx n {pFin}` matching Theorem 1.2:
`(x_1, ..., x_{p-1}, k_{p+1,p}, k_{0p}, z_1, ..., z_{n-p})`. -/
def minorColMap (n p : ℕ) (hp2 : 2 ≤ p) (hpn : p ≤ n) :
    MinorIdx n p → ParamIdx n {⟨p - 1, p_sub_one_lt hp2 hpn⟩}
  | Sum.inl i => Sum.inl ⟨i.val, fin_p_sub_one_lt hpn i⟩
  | Sum.inr (Sum.inl ()) => Sum.inl ⟨p - 1, p_sub_one_lt hp2 hpn⟩
  | Sum.inr (Sum.inr (Sum.inl ())) =>
      Sum.inr ⟨⟨p - 1, p_sub_one_lt hp2 hpn⟩, Finset.mem_singleton_self _⟩
  | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inl ⟨p + j.val, p_add_fin_lt hpn j⟩

/-- Column ordering equivalence `MinorIdx n p ≃ ParamIdx n {pFin}` matching Theorem 1.2:
`(x_1, ..., x_{p-1}, k_{p+1,p}, k_{0p}, z_1, ..., z_{n-p})`. -/
def minorColEquiv (n p : ℕ) (hp2 : 2 ≤ p) (hpn : p ≤ n) :
    MinorIdx n p ≃ ParamIdx n {⟨p - 1, by omega⟩} where
  toFun := minorColMap n p hp2 hpn
  invFun
    | Sum.inl k =>
        if h1 : k.val < p - 1 then Sum.inl ⟨k.val, h1⟩
        else if h2 : k.val = p - 1 then Sum.inr (Sum.inl ())
        else Sum.inr (Sum.inr (Sum.inr ⟨k.val - p, by omega⟩))
    | Sum.inr _ => Sum.inr (Sum.inr (Sum.inl ()))
  left_inv c := by
    cases c with
    | inl i =>
        simp [minorColMap, i.isLt]
    | inr c =>
        cases c with
        | inl u =>
            cases u
            simp [minorColMap]
        | inr c =>
            cases c with
            | inl u =>
                cases u
                rfl
            | inr j =>
                dsimp [minorColMap]
                have h1 : ¬ p + j.val < p - 1 := by omega
                have h2 : ¬ p + j.val = p - 1 := by omega
                simp only [h1, ↓reduceDIte, h2]
                exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inr t))) (Fin.ext (by dsimp; omega))
  right_inv c := by
    cases c with
    | inl k =>
        dsimp [minorColMap]
        by_cases h1 : k.val < p - 1
        · simp [h1]
        · by_cases h2 : k.val = p - 1
          · simp only [h1, ↓reduceDIte]
            simp only [h2, ↓reduceDIte]
            apply congrArg Sum.inl
            exact Fin.ext h2.symm
          · simp only [h1, ↓reduceDIte, h2]
            apply congrArg Sum.inl
            exact Fin.ext (by dsimp; omega)
    | inr l =>
        have hl : l.1 = ⟨p - 1, by omega⟩ := Finset.mem_singleton.mp l.2
        exact congrArg Sum.inr (Subtype.ext hl.symm)

/-- Submatrix `M` of `jacobianPoly` for `Leak = {p}`, ordered identically to Theorem 1.2. -/
noncomputable def minorSubmatrixPoly (n p : ℕ) (hp2 : 2 ≤ p) (hpn : p ≤ n) :
    Matrix (MinorIdx n p) (MinorIdx n p)
      (MvPolynomial (ParamIdx n {⟨p - 1, p_sub_one_lt hp2 hpn⟩}) ℤ) :=
  (jacobianPoly n p {⟨p - 1, p_sub_one_lt hp2 hpn⟩}).submatrix
    (minorRowMap n p hp2 hpn) (minorColMap n p hp2 hpn)

/-- Core `(m + 1) × (m + 1)` Vandermonde-product matrix `J_core` over an arbitrary commutative ring:
rows `0..m-1` are `e_r(w \ {w_c})` and last row is `(∏_{j ≠ i} x_j, ..., 0)`. -/
def coreEsymmMatrix {R : Type*} [CommRing R] (m : ℕ) (x : Fin m → R) (y : R) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) R :=
  let w : Fin m ⊕ Unit → R := Sum.elim x (fun _ => y)
  Matrix.of fun r c =>
    match r with
    | Sum.inl k => esymmOf (Finset.univ.erase c) w k.val
    | Sum.inr () =>
        match c with
        | Sum.inl i => ∏ j ∈ Finset.univ.erase i, x j
        | Sum.inr () => 0

private theorem det_core_esymm_matrix {R : Type*} [CommRing R] (m : ℕ) (hm : 1 ≤ m)
    (x : Fin m → R) (y : R) :
    (coreEsymmMatrix m x y).det =
      -(∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) * minorPolyP m x y := by
  let w : Fin m ⊕ Unit → R := Sum.elim x (fun _ => y)
  let Jc : Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) R := coreEsymmMatrix m x y
  change Jc.det = _
  let L_xy : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun r k => if k.val ≤ r.val then esymmOf Finset.univ w (r.val - k.val) else 0
  let W : Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) R :=
    Matrix.of fun r c =>
      match r with
      | Sum.inl k => (-w c) ^ k.val
      | Sum.inr () =>
          match c with
          | Sum.inl i => ∏ j ∈ Finset.univ.erase i, x j
          | Sum.inr () => 0
  have hfac1 : Jc = Matrix.fromBlocks L_xy 0 0 (1 : Matrix Unit Unit R) * W := by
    ext r c
    cases r with
    | inl r =>
        simp only [Jc, coreEsymmMatrix, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, W, L_xy, w]
        rw [esymmOf_erase_eq_sum (Finset.mem_univ c) (Sum.elim x (fun _ : Unit => y)) r.val]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m => k.val ≤ r.val)]
        have hzero :
            ∑ k ∈ Finset.univ.filter (fun k : Fin m => ¬ k.val ≤ r.val),
              (if k.val ≤ r.val then esymmOf Finset.univ (Sum.elim x (fun _ : Unit => y)) (r.val - k.val) else 0) *
                (-Sum.elim x (fun _ : Unit => y) c) ^ k.val = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hnk : ¬ k.val ≤ r.val := (Finset.mem_filter.mp hk).2
            simp [hnk]
        rw [hzero, add_zero]
        symm
        refine Finset.sum_nbij (fun k : Fin m => k.val) ?_ ?_ ?_ ?_
        · intro k hk
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
        · intro k₁ _ k₂ _ hEq; exact Fin.ext hEq
        · intro k hk
          have hkr : k < r.val + 1 := Finset.mem_range.mp hk
          have hkm : k < m := lt_of_lt_of_le hkr (Nat.succ_le_of_lt r.isLt)
          exact ⟨⟨k, hkm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp hkr⟩, rfl⟩
        · intro k hk
          have hle : k.val ≤ r.val := (Finset.mem_filter.mp hk).2
          simp [hle]
    | inr u =>
        cases u
        simp [Jc, coreEsymmMatrix, W, Matrix.mul_apply, Fintype.sum_sum_type]
  have hLxy_tri : L_xy.IsLowerTriangular := by
    intro r k hrk
    have hrk' : r < k := OrderDual.toDual_lt_toDual.mp hrk
    simp [L_xy, not_le.mpr hrk']
  have hLxy_det : L_xy.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L_xy hLxy_tri]
    refine Finset.prod_eq_one fun r _ => by simp [L_xy]
  have hdet1 : Jc.det = W.det := by
    rw [hfac1, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, hLxy_det, Matrix.det_one, mul_one,
      one_mul]
  let C_clear : Matrix Unit (Fin m) R :=
    Matrix.of fun _ k => -esymmOf Finset.univ x (m - 1 - k.val)
  let L_clear : Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) R :=
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 C_clear (1 : Matrix Unit Unit R)
  have hLclear_det : L_clear.det = 1 := by
    simp [L_clear, Matrix.det_fromBlocks_zero₁₂]
  let V : Matrix (Fin m) (Fin m) R := (Matrix.vandermonde (fun i : Fin m => -x i))ᵀ
  let B_top : Matrix (Fin m) Unit R := Matrix.of fun k _ => (-y) ^ k.val
  let D_bot : Matrix Unit Unit R := Matrix.of fun _ _ => -minorPolyP m x y
  have hfac2 : L_clear * W = Matrix.fromBlocks V B_top 0 D_bot := by
    ext r c
    cases r with
    | inl k =>
        cases c with
        | inl i =>
            simp [L_clear, W, V, w, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
        | inr u =>
            cases u
            simp [L_clear, W, B_top, w, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    | inr u =>
        cases u
        cases c with
        | inl i =>
            simp only [L_clear, W, C_clear, Matrix.mul_apply, Fintype.sum_sum_type,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
              Matrix.one_apply_eq, one_mul, Finset.univ_unique, Finset.sum_singleton,
              Matrix.zero_apply, w, Sum.elim_inl]
            have hcard : (Finset.univ.erase i).card = m - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            have hprod : ∏ j ∈ Finset.univ.erase i, x j = esymmOf (Finset.univ.erase i) x (m - 1) := by
              rw [← hcard, esymmOf_card]
            rw [hprod, esymmOf_erase_eq_sum (Finset.mem_univ i) x (m - 1)]
            have hrange : m - 1 + 1 = m := by omega
            rw [hrange, ← Fin.sum_univ_eq_sum_range]
            simp only [neg_mul, Finset.sum_neg_distrib, neg_add_cancel]
        | inr u =>
            cases u
            simp only [L_clear, W, C_clear, D_bot, Matrix.mul_apply, Fintype.sum_sum_type,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
              Matrix.one_apply_eq, mul_zero, add_zero, Finset.univ_unique, Finset.sum_singleton,
              w, Sum.elim_inr]
            unfold minorPolyP
            rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [neg_pow]
            ring
  have hdet2 : W.det = V.det * (-minorPolyP m x y) := by
    have h := congrArg Matrix.det hfac2
    rw [Matrix.det_mul, hLclear_det, one_mul, Matrix.det_fromBlocks_zero₂₁] at h
    rw [h]
    congr 1
    simp [D_bot, Matrix.det_unique]
  rw [hdet1, hdet2]
  simp only [V, Matrix.det_transpose, Matrix.det_vandermonde]
  have hvand :
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (-x j - -x i) =
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j) :=
    Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring
  rw [hvand]
  ring

/-- Theorem 1.2(a): Exact signed global minor factorization in `ℤ[k_{21},...,k_{1n},k_{0p}]`. -/
theorem theorem_1_2_a (n p : ℕ) (hn : 3 ≤ n) (hp2 : 2 ≤ p) (hpn : p ≤ n) :
    let pFin : Fin n := ⟨p - 1, by omega⟩
    let x : Fin (p - 1) → MvPolynomial (ParamIdx n {pFin}) ℤ :=
      fun i => MvPolynomial.X (Sum.inl ⟨i.val, by omega⟩)
    let y : MvPolynomial (ParamIdx n {pFin}) ℤ :=
      MvPolynomial.X (Sum.inl pFin) + MvPolynomial.X (Sum.inr ⟨pFin, Finset.mem_singleton_self _⟩)
    let z : Fin (n - p) → MvPolynomial (ParamIdx n {pFin}) ℤ :=
      fun j => MvPolynomial.X (Sum.inl ⟨p + j.val, by omega⟩)
    (minorSubmatrixPoly n p hp2 hpn).det =
      -(kappaPoly n p {pFin}) ^ (n - p + 1) *
      (∏ j : Fin (n - p), z j) *
      (∏ i : Fin (n - p), ∏ j ∈ Finset.Ioi i, (z i - z j)) *
      (∏ i : Fin (p - 1), ∏ j ∈ Finset.Ioi i, (x i - x j)) *
      minorPolyP (p - 1) x y := by
  intro pFin x y z
  let R := MvPolynomial (ParamIdx n {pFin}) ℤ
  let Leak : Finset (Fin n) := {pFin}
  let pSub : {l : Fin n // l ∈ Leak} := ⟨pFin, Finset.mem_singleton_self pFin⟩
  let d : Fin n → R := exitRatePoly n Leak
  let κ : R := kappaPoly n p Leak
  let S_up : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val + 1 < p)
  let S_xy : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < p)
  let S_ret : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n => p ≤ i.val + 1 ∧ i.val + 1 ≠ p)
  have hd_x : ∀ i : Fin (p - 1), d ⟨i.val, by omega⟩ = x i := by
    intro i
    have hnot : (⟨i.val, by omega⟩ : Fin n) ∉ Leak := by
      simp only [Leak, Finset.mem_singleton]
      intro h; have := congrArg Fin.val h; dsimp [pFin] at this; omega
    simp [d, exitRatePoly, hnot, x]
  have hd_p : d pFin = y := by
    simp [d, exitRatePoly, Leak, y]
  have hd_z : ∀ j : Fin (n - p), d ⟨p + j.val, by omega⟩ = z j := by
    intro j
    have hnot : (⟨p + j.val, by omega⟩ : Fin n) ∉ Leak := by
      simp only [Leak, Finset.mem_singleton]
      intro h; have := congrArg Fin.val h; dsimp [pFin] at this; omega
    simp [d, exitRatePoly, hnot, z]
  have hprod_erase_pFin :
      ∏ i ∈ Finset.univ.erase pFin, (MvPolynomial.X (Sum.inl i) : R) =
        κ * ∏ j : Fin (n - p), z j := by
    have hunion : Finset.univ.erase pFin = S_up ∪ S_ret := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and, S_up, S_ret]
      constructor
      · intro hne
        have hv : i.val ≠ p - 1 := fun h => hne (Fin.ext h)
        omega
      · rintro (h | ⟨h1, h2⟩) <;>
          (intro h; have := congrArg Fin.val h; dsimp [pFin] at this; omega)
    have hdisj : Disjoint S_up S_ret := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp hi2).2
      omega
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    symm
    refine Finset.prod_nbij (fun j : Fin (n - p) => (⟨p + j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; omega, by dsimp; omega⟩⟩
    · intro j₁ _ j₂ _ hEq
      have hv := congrArg Fin.val hEq
      dsimp at hv
      exact Fin.ext (by omega)
    · intro i hi
      have h1 := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.val - p, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro j _; rfl
  -- Step 1: Reindex `MinorIdx n p ≃ ((Fin (p-1) ⊕ Unit) ⊕ Fin (n-p)) ⊕ Unit` putting `k_{0p}` last
  let e1 : ((Fin (p - 1) ⊕ Unit) ⊕ Fin (n - p)) ⊕ Unit ≃ MinorIdx n p :=
    { toFun := fun
        | Sum.inl (Sum.inl (Sum.inl i)) => Sum.inl i
        | Sum.inl (Sum.inl (Sum.inr ())) => Sum.inr (Sum.inl ())
        | Sum.inl (Sum.inr j) => Sum.inr (Sum.inr (Sum.inr j))
        | Sum.inr () => Sum.inr (Sum.inr (Sum.inl ()))
      invFun := fun
        | Sum.inl i => Sum.inl (Sum.inl (Sum.inl i))
        | Sum.inr (Sum.inl ()) => Sum.inl (Sum.inl (Sum.inr ()))
        | Sum.inr (Sum.inr (Sum.inl ())) => Sum.inr ()
        | Sum.inr (Sum.inr (Sum.inr j)) => Sum.inl (Sum.inr j)
      left_inv := fun c => by rcases c with ((i | ⟨⟩) | j) | ⟨⟩ <;> rfl
      right_inv := fun c => by rcases c with i | (⟨⟩ | (⟨⟩ | j)) <;> rfl }
  let M1 : Matrix (((Fin (p - 1) ⊕ Unit) ⊕ Fin (n - p)) ⊕ Unit)
                  (((Fin (p - 1) ⊕ Unit) ⊕ Fin (n - p)) ⊕ Unit) R :=
    (minorSubmatrixPoly n p hp2 hpn).submatrix e1 e1
  have hdet_e1 : (minorSubmatrixPoly n p hp2 hpn).det = M1.det := by
    exact (Matrix.det_reindex_self e1.symm (minorSubmatrixPoly n p hp2 hpn)).symm
  let cP : ((Fin (p - 1) ⊕ Unit) ⊕ Fin (n - p)) ⊕ Unit := Sum.inl (Sum.inl (Sum.inr ()))
  let U1 : Matrix (((Fin (p - 1) ⊕ Unit) ⊕ Fin (n - p)) ⊕ Unit)
                  (((Fin (p - 1) ⊕ Unit) ⊕ Fin (n - p)) ⊕ Unit) R :=
    Matrix.fromBlocks (1 : Matrix ((Fin (p - 1) ⊕ Unit) ⊕ Fin (n - p)) _ R)
      (Matrix.of fun r _ => if r = Sum.inl (Sum.inr ()) then (-1 : R) else 0)
      0 (1 : Matrix Unit Unit R)
  have hU1_det : U1.det = 1 := by
    simp [U1, Matrix.det_fromBlocks_zero₂₁]
  let N1 : Matrix ((Fin (p - 1) ⊕ Unit) ⊕ Fin (n - p))
                  ((Fin (p - 1) ⊕ Unit) ⊕ Fin (n - p)) R :=
    Matrix.of fun r c => M1 (Sum.inl r) (Sum.inl c)
  let R_bot : Matrix Unit ((Fin (p - 1) ⊕ Unit) ⊕ Fin (n - p)) R :=
    Matrix.of fun _ c => M1 (Sum.inr ()) (Sum.inl c)
  let D_last : Matrix Unit Unit R :=
    Matrix.of fun _ _ => κ * ∏ j : Fin (n - p), z j
  have hM1_U1 : M1 * U1 = Matrix.fromBlocks N1 0 R_bot D_last := by
    refine Matrix.ext fun r c => ?_
    cases c with
    | inl c =>
        cases r with
        | inl r =>
            simp [U1, N1, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
        | inr u =>
            cases u
            simp [U1, R_bot, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    | inr u =>
        cases u
        have hcol_sub : (M1 * U1) r (Sum.inr ()) = M1 r (Sum.inr ()) - M1 r cP := by
          simp only [Matrix.mul_apply, Fintype.sum_sum_type, U1, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.one_apply_eq, mul_one,
            Finset.univ_unique, Finset.sum_singleton, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, cP]
          ring
        rw [hcol_sub]
        cases r with
        | inl r =>
            simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
            cases r with
            | inl r =>
                cases r with
                | inl i =>
                    have hlt : i.val + 1 < n := by omega
                    change MvPolynomial.pderiv (Sum.inr pSub) (coeffPoly n p Leak (Sum.inl ⟨i.val, by omega⟩)) -
                      MvPolynomial.pderiv (Sum.inl pFin) (coeffPoly n p Leak (Sum.inl ⟨i.val, by omega⟩)) = 0
                    simp only [coeffPoly, hlt, ↓reduceIte, pderiv_esymmOf_exitRate_inr,
                      pderiv_esymmOf_exitRate_inl, Finset.mem_univ, pSub, sub_self]
                | inr u =>
                    cases u
                    have hp_not : pFin ∉ S_up := by
                      simp only [S_up, Finset.mem_filter, Finset.mem_univ, true_and, pFin]
                      omega
                    change MvPolynomial.pderiv (Sum.inr pSub) (coeffPoly n p Leak (Sum.inr ⟨0, by omega⟩)) -
                      MvPolynomial.pderiv (Sum.inl pFin) (coeffPoly n p Leak (Sum.inr ⟨0, by omega⟩)) = 0
                    simp only [coeffPoly, esymmOf_zero, one_mul, kappaPoly, pderiv_prod_X_inr,
                      pderiv_prod_X_inl]
                    change (0 : R) - (if pFin ∈ S_up then _ else 0) = 0
                    simp [hp_not]
            | inr j =>
                have hp_not_ret : pFin ∉ Finset.univ.filter (fun i : Fin n => p ≤ i.val + 1 ∧ i.val + 1 ≠ p) := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, pFin]
                  omega
                have hp_not_up : pFin ∉ Finset.univ.filter (fun i : Fin n => i.val + 1 < p) := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, pFin]
                  omega
                change MvPolynomial.pderiv (Sum.inr pSub) (coeffPoly n p Leak (Sum.inr ⟨j.val + 1, by omega⟩)) -
                  MvPolynomial.pderiv (Sum.inl pFin) (coeffPoly n p Leak (Sum.inr ⟨j.val + 1, by omega⟩)) = 0
                simp only [coeffPoly, Derivation.leibniz, smul_eq_mul, kappaPoly,
                  pderiv_esymmOf_exitRate_inr, pderiv_esymmOf_exitRate_inl,
                  pderiv_prod_X_inr, pderiv_prod_X_inl, pSub, hp_not_ret, hp_not_up, ↓reduceIte,
                  mul_zero, add_zero, sub_self]
        | inr u =>
            cases u
            simp only [Matrix.fromBlocks_apply₂₂, D_last, Matrix.of_apply]
            have hnotlt : ¬ (n - 1 + 1 < n) := by omega
            change MvPolynomial.pderiv (Sum.inr pSub) (coeffPoly n p Leak (Sum.inl ⟨n - 1, by omega⟩)) -
              MvPolynomial.pderiv (Sum.inl pFin) (coeffPoly n p Leak (Sum.inl ⟨n - 1, by omega⟩)) =
              κ * ∏ j : Fin (n - p), z j
            simp only [coeffPoly, hnotlt, ↓reduceIte, map_sub]
            have he1 := pderiv_esymmOf_exitRate_inr n Leak Finset.univ pSub (n - 1)
            have he2 := pderiv_esymmOf_exitRate_inl n Leak Finset.univ pFin (n - 1)
            rw [show n - 1 + 1 = n by omega] at he1 he2
            rw [he1, he2, pderiv_prod_X_inr, pderiv_prod_X_inl]
            simp only [Finset.mem_univ, ↓reduceIte, pSub]
            rw [← hprod_erase_pFin]
            ring
  have hdet_step1 : M1.det = N1.det * (κ * ∏ j : Fin (n - p), z j) := by
    have h := congrArg Matrix.det hM1_U1
    rw [Matrix.det_mul, hU1_det, mul_one, Matrix.det_fromBlocks_zero₁₂] at h
    rw [h]
    congr 1
    simp [D_last, Matrix.det_unique]
  -- Step 2: Block-decouple Type IV rows (`z`) from `(x, y)` inside `N1`
  let C2 : Matrix (Fin (n - p)) (Fin (p - 1) ⊕ Unit) R :=
    Matrix.of fun j c =>
      match c with
      | Sum.inl _ => 0
      | Sum.inr () => -esymmOf S_ret d (j.val + 1)
  let L2 : Matrix ((Fin (p - 1) ⊕ Unit) ⊕ Fin (n - p))
                  ((Fin (p - 1) ⊕ Unit) ⊕ Fin (n - p)) R :=
    Matrix.fromBlocks (1 : Matrix (Fin (p - 1) ⊕ Unit) _ R) 0 C2 (1 : Matrix (Fin (n - p)) _ R)
  have hL2_det : L2.det = 1 := by
    simp [L2, Matrix.det_fromBlocks_zero₁₂]
  let A_mat : Matrix (Fin (p - 1) ⊕ Unit) (Fin (p - 1) ⊕ Unit) R :=
    Matrix.of fun r c => N1 (Sum.inl r) (Sum.inl c)
  let B2 : Matrix (Fin (p - 1) ⊕ Unit) (Fin (n - p)) R :=
    Matrix.of fun r c => N1 (Sum.inl r) (Sum.inr c)
  let Eq_mat : Matrix (Fin (n - p)) (Fin (n - p)) R :=
    Matrix.of fun j l => esymmOf (S_ret.erase ⟨p + l.val, by omega⟩) d j.val
  have hL2_N1 : L2 * N1 = Matrix.fromBlocks A_mat B2 0 (κ • Eq_mat) := by
    refine Matrix.ext fun r c => ?_
    cases r with
    | inl r =>
        cases c with
        | inl c => simp [L2, A_mat, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
        | inr c => simp [L2, B2, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    | inr j =>
        have hrow_sub : (L2 * N1) (Sum.inr j) c =
            N1 (Sum.inr j) c - esymmOf S_ret d (j.val + 1) * N1 (Sum.inl (Sum.inr ())) c := by
          simp only [Matrix.mul_apply, Fintype.sum_sum_type, L2, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, C2, Matrix.of_apply, zero_mul, Finset.sum_const_zero,
            Finset.univ_unique, Finset.sum_singleton, zero_add, Matrix.one_apply, ite_mul,
            one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
        rw [hrow_sub]
        cases c with
        | inl c =>
            simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
            cases c with
            | inl i =>
                have hi_not_ret : (⟨i.val, by omega⟩ : Fin n) ∉ S_ret := by
                  simp only [S_ret, Finset.mem_filter, Finset.mem_univ, true_and]; omega
                change MvPolynomial.pderiv (Sum.inl ⟨i.val, by omega⟩) (esymmOf S_ret d (j.val + 1) * κ) -
                  esymmOf S_ret d (j.val + 1) *
                    MvPolynomial.pderiv (Sum.inl ⟨i.val, by omega⟩) (esymmOf S_ret d 0 * κ) = 0
                rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, esymmOf_zero, one_mul,
                  pderiv_esymmOf_exitRate_inl]
                simp only [hi_not_ret, ↓reduceIte, mul_zero, add_zero]
                ring
            | inr u =>
                cases u
                have hp_not_ret : pFin ∉ S_ret := by
                  simp only [S_ret, Finset.mem_filter, Finset.mem_univ, true_and, pFin]; omega
                change MvPolynomial.pderiv (Sum.inl pFin) (esymmOf S_ret d (j.val + 1) * κ) -
                  esymmOf S_ret d (j.val + 1) *
                    MvPolynomial.pderiv (Sum.inl pFin) (esymmOf S_ret d 0 * κ) = 0
                rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, esymmOf_zero, one_mul,
                  pderiv_esymmOf_exitRate_inl]
                simp only [hp_not_ret, ↓reduceIte, mul_zero, add_zero]
                ring
        | inr l =>
            simp only [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, Eq_mat,
              Matrix.of_apply]
            have hl_mem_ret : (⟨p + l.val, by omega⟩ : Fin n) ∈ S_ret := by
              simp only [S_ret, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            change MvPolynomial.pderiv (Sum.inl ⟨p + l.val, by omega⟩) (esymmOf S_ret d (j.val + 1) * κ) -
              esymmOf S_ret d (j.val + 1) *
                MvPolynomial.pderiv (Sum.inl ⟨p + l.val, by omega⟩) (esymmOf S_ret d 0 * κ) =
              κ * esymmOf (S_ret.erase ⟨p + l.val, by omega⟩) d j.val
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, esymmOf_zero, one_mul,
              pderiv_esymmOf_exitRate_inl]
            simp only [hl_mem_ret, ↓reduceIte]
            ring
  have hEq_det : Eq_mat.det = ∏ i : Fin (n - p), ∏ j ∈ Finset.Ioi i, (z i - z j) := by
    have hg : ∀ l : Fin (n - p), (⟨p + l.val, by omega⟩ : Fin n) ∈ S_ret := fun l => by
      simp only [S_ret, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have h := det_esymmOf_erase_matrix (n - p) S_ret (fun l => ⟨p + l.val, by omega⟩) hg d
    rw [h]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [hd_z i, hd_z j]
  have hdet_step2 : N1.det =
      A_mat.det * (κ ^ (n - p) * ∏ i : Fin (n - p), ∏ j ∈ Finset.Ioi i, (z i - z j)) := by
    have h := congrArg Matrix.det hL2_N1
    rw [Matrix.det_mul, hL2_det, one_mul, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_smul, Fintype.card_fin, hEq_det] at h
    exact h
  -- Step 3: Toeplitz reduction from `A_mat` to `J_core`
  let uMap : Fin (p - 1) ⊕ Unit → Fin n
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr () => pFin
  let w : Fin (p - 1) ⊕ Unit → R := Sum.elim x (fun _ => y)
  have hu_inj : Function.Injective uMap := by
    intro a b hab
    cases a with
    | inl i =>
        cases b with
        | inl j => exact congrArg Sum.inl (Fin.ext (by simpa [uMap] using congrArg Fin.val hab))
        | inr u =>
            cases u
            have := congrArg Fin.val hab; dsimp [uMap, pFin] at this; omega
    | inr u =>
        cases u
        cases b with
        | inl j => have := congrArg Fin.val hab; dsimp [uMap, pFin] at this; omega
        | inr v => cases v; rfl
  have hu_mem : ∀ c, uMap c ∈ S_xy := by
    intro c
    cases c with
    | inl i => simp only [uMap, S_xy, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    | inr u => cases u; simp only [uMap, pFin, S_xy, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hu_img : (Finset.univ : Finset (Fin (p - 1) ⊕ Unit)).map ⟨uMap, hu_inj⟩ = S_xy := by
    ext k
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      S_xy, Finset.mem_filter]
    constructor
    · rintro ⟨c, rfl⟩
      exact (Finset.mem_filter.mp (hu_mem c)).2
    · intro hk
      by_cases hlt : k.val < p - 1
      · exact ⟨Sum.inl ⟨k.val, hlt⟩, Fin.ext rfl⟩
      · exact ⟨Sum.inr (), Fin.ext (by dsimp [uMap, pFin]; omega)⟩
  have hd_u : ∀ c, d (uMap c) = w c := by
    intro c
    cases c with
    | inl i => exact hd_x i
    | inr u => cases u; exact hd_p
  have herase_xy : ∀ c (k : ℕ),
      esymmOf (S_xy.erase (uMap c)) d k = esymmOf (Finset.univ.erase c) w k := by
    intro c k
    have hmap_erase : ((Finset.univ : Finset (Fin (p - 1) ⊕ Unit)).erase c).map ⟨uMap, hu_inj⟩ =
        S_xy.erase (uMap c) := by
      ext t
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
        Function.Embedding.coeFn_mk]
      rw [← hu_img, Finset.mem_map]
      constructor
      · rintro ⟨a, hac, rfl⟩
        exact ⟨fun h => hac (hu_inj h), ⟨a, Finset.mem_univ _, rfl⟩⟩
      · rintro ⟨htne, ⟨a, _, rfl⟩⟩
        exact ⟨a, fun h => htne (congrArg uMap h), rfl⟩
    rw [← hmap_erase, esymmOf_map]
    exact esymmOf_congr rfl fun a _ => hd_u a
  let Jc : Matrix (Fin (p - 1) ⊕ Unit) (Fin (p - 1) ⊕ Unit) R :=
    coreEsymmMatrix (p - 1) x y
  let L_toep : Matrix (Fin (p - 1)) (Fin (p - 1)) R :=
    Matrix.of fun r k => if k.val ≤ r.val then esymmOf S_ret d (r.val - k.val) else 0
  have hLtoep_tri : L_toep.IsLowerTriangular := by
    intro r k hrk
    have hrk' : r < k := OrderDual.toDual_lt_toDual.mp hrk
    simp [L_toep, not_le.mpr hrk']
  have hLtoep_det : L_toep.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L_toep hLtoep_tri]
    refine Finset.prod_eq_one fun r _ => by simp [L_toep]
  have hA_fac : A_mat = Matrix.fromBlocks L_toep 0 0 (1 : Matrix Unit Unit R) * Jc := by
    refine Matrix.ext fun r c => ?_
    cases r with
    | inl r =>
        have hlt : r.val + 1 < n := by omega
        have hA_entry : A_mat (Sum.inl r) c = esymmOf (Finset.univ.erase (uMap c)) d r.val := by
          cases c with
          | inl i =>
              change MvPolynomial.pderiv (Sum.inl ⟨i.val, by omega⟩)
                (coeffPoly n p Leak (Sum.inl ⟨r.val, by omega⟩)) = _
              simp [coeffPoly, hlt, pderiv_esymmOf_exitRate_inl, uMap, d]
          | inr u =>
              cases u
              change MvPolynomial.pderiv (Sum.inl pFin)
                (coeffPoly n p Leak (Sum.inl ⟨r.val, by omega⟩)) = _
              simp [coeffPoly, hlt, pderiv_esymmOf_exitRate_inl, uMap, d]
        rw [hA_entry]
        have hunion : Finset.univ.erase (uMap c) = S_xy.erase (uMap c) ∪ S_ret := by
          ext t
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            S_xy, S_ret, Finset.mem_filter, true_and]
          have huc : (uMap c).val < p := (Finset.mem_filter.mp (hu_mem c)).2
          constructor
          · intro hne
            by_cases ht : t.val < p
            · exact Or.inl ⟨hne, ht⟩
            · exact Or.inr ⟨by omega, by omega⟩
          · rintro (⟨hne, _⟩ | ⟨h1, h2⟩)
            · exact hne
            · intro h; rw [h] at h1 h2; omega
        have hdisj : Disjoint (S_xy.erase (uMap c)) S_ret := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          have h1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht1)).2
          have h2 := (Finset.mem_filter.mp ht2).2
          omega
        rw [hunion, esymmOf_union_disjoint hdisj]
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
          L_toep, Jc, coreEsymmMatrix, Matrix.of_apply]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (p - 1) => k.val ≤ r.val)]
        have hzero :
            ∑ k ∈ Finset.univ.filter (fun k : Fin (p - 1) => ¬ k.val ≤ r.val),
              (if k.val ≤ r.val then esymmOf S_ret d (r.val - k.val) else 0) *
                esymmOf (Finset.univ.erase c) w k.val = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hnk : ¬ k.val ≤ r.val := (Finset.mem_filter.mp hk).2
            simp [hnk]
        rw [hzero, add_zero]
        symm
        refine Finset.sum_nbij (fun k : Fin (p - 1) => k.val) ?_ ?_ ?_ ?_
        · intro k hk
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
        · intro k₁ _ k₂ _ hEq; exact Fin.ext hEq
        · intro k hk
          have hkr : k < r.val + 1 := Finset.mem_range.mp hk
          have hkm : k < p - 1 := lt_of_lt_of_le hkr (Nat.succ_le_of_lt r.isLt)
          exact ⟨⟨k, hkm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp hkr⟩, rfl⟩
        · intro k hk
          have hle : k.val ≤ r.val := (Finset.mem_filter.mp hk).2
          simp only [hle, ↓reduceIte, herase_xy]
          ring
    | inr u =>
        cases u
        cases c with
        | inl i =>
            have hi_mem : (⟨i.val, by omega⟩ : Fin n) ∈ S_up := by
              simp only [S_up, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have hA_entry : A_mat (Sum.inr ()) (Sum.inl i) =
                ∏ t ∈ S_up.erase ⟨i.val, by omega⟩, (MvPolynomial.X (Sum.inl t) : R) := by
              change MvPolynomial.pderiv (Sum.inl ⟨i.val, by omega⟩) (esymmOf S_ret d 0 * κ) = _
              rw [esymmOf_zero, one_mul]
              unfold κ kappaPoly
              rw [pderiv_prod_X_inl]
              change (if (⟨i.val, by omega⟩ : Fin n) ∈ S_up then _ else 0) = _
              simp only [hi_mem, ↓reduceIte]
              rfl
            rw [hA_entry]
            simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
              Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
              zero_add, Matrix.one_apply_eq, one_mul, Finset.univ_unique, Finset.sum_singleton,
              Jc, coreEsymmMatrix, Matrix.of_apply]
            symm
            refine Finset.prod_nbij (fun j : Fin (p - 1) => (⟨j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
            · intro j hj
              have hji : j ≠ i := Finset.ne_of_mem_erase hj
              exact Finset.mem_erase.mpr
                ⟨fun h => hji (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)),
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
            · intro j₁ _ j₂ _ hEq
              exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hEq)
            · intro t ht
              have htne : t ≠ ⟨i.val, by omega⟩ := Finset.ne_of_mem_erase ht
              have htlt : t.val + 1 < p := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ht)).2
              refine ⟨⟨t.val, by omega⟩, Finset.mem_erase.mpr
                ⟨fun h => htne (Fin.ext (congrArg (Fin.val : Fin (p - 1) → ℕ) h)), Finset.mem_univ _⟩,
                Fin.ext rfl⟩
            · intro j _; rfl
        | inr v =>
            cases v
            have hp_not_up : pFin ∉ S_up := by
              simp only [S_up, Finset.mem_filter, Finset.mem_univ, true_and, pFin]; omega
            have hA_entry : A_mat (Sum.inr ()) (Sum.inr ()) = 0 := by
              change MvPolynomial.pderiv (Sum.inl pFin) (esymmOf S_ret d 0 * κ) = 0
              rw [esymmOf_zero, one_mul]
              unfold κ kappaPoly
              rw [pderiv_prod_X_inl]
              change (if pFin ∈ S_up then _ else 0) = 0
              simp [hp_not_up]
            rw [hA_entry]
            simp [Jc, coreEsymmMatrix, Matrix.mul_apply, Fintype.sum_sum_type]
  have hA_det : A_mat.det =
      -(∏ i : Fin (p - 1), ∏ j ∈ Finset.Ioi i, (x i - x j)) * minorPolyP (p - 1) x y := by
    rw [hA_fac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, hLtoep_det, Matrix.det_one,
      mul_one, one_mul]
    exact det_core_esymm_matrix (p - 1) (by omega) x y
  rw [hdet_e1, hdet_step1, hdet_step2, hA_det, pow_succ]
  ring

theorem sub_one_lt_of_ge_two {n p : ℕ} (hp2 : 2 ≤ p) (hpn : p ≤ n) : p - 1 < n := by
  omega

/-- Theorem 1.2(b): Exact specialization of `det M` on `H_{a,p} = {y = x_a}`. -/
theorem theorem_1_2_b (n p : ℕ) (hn : 3 ≤ n) (hp2 : 2 ≤ p) (hpn : p ≤ n)
    (a : Fin (p - 1)) (θ : Param n {⟨p - 1, sub_one_lt_of_ge_two hp2 hpn⟩})
    (hH : θ ∈ Hyperplane n {⟨p - 1, sub_one_lt_of_ge_two hp2 hpn⟩} ⟨a.val, by omega⟩
                ⟨⟨p - 1, sub_one_lt_of_ge_two hp2 hpn⟩, Finset.mem_singleton_self _⟩) :
    let x : Fin (p - 1) → ℝ := fun i => θ (Sum.inl ⟨i.val, by omega⟩)
    let z : Fin (n - p) → ℝ := fun j => θ (Sum.inl ⟨p + j.val, by omega⟩)
    let κ : ℝ := ∏ i : Fin (p - 1), x i
    ((minorSubmatrixPoly n p hp2 hpn).map (MvPolynomial.aeval θ)).det =
      -(κ ^ (n - p + 1) * (∏ i ∈ Finset.univ.erase a, x i)) *
      (∏ j : Fin (n - p), z j) *
      (∏ i : Fin (n - p), ∏ j ∈ Finset.Ioi i, (z i - z j)) *
      (∏ i : Fin (p - 1), ∏ j ∈ Finset.Ioi i, (x i - x j)) := by
  intro x z κ
  let pFin : Fin n := ⟨p - 1, sub_one_lt_of_ge_two hp2 hpn⟩
  have h12a := theorem_1_2_a n p hn hp2 hpn
  have hmap := congrArg (MvPolynomial.aeval θ).toRingHom h12a
  have hev_kappa : (MvPolynomial.aeval θ).toRingHom (kappaPoly n p {pFin}) = κ := by
    unfold kappaPoly κ
    rw [map_prod]
    symm
    refine Finset.prod_nbij (fun j : Fin (p - 1) => (⟨j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro j₁ _ j₂ _ hEq; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hEq)
    · intro i hi
      have hlt : i.val + 1 < p := (Finset.mem_filter.mp hi).2
      exact ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _; simp [x]
  have hev_y :
      (MvPolynomial.aeval θ).toRingHom
        ((MvPolynomial.X (Sum.inl pFin) +
          MvPolynomial.X (Sum.inr ⟨pFin, Finset.mem_singleton_self _⟩)) :
            MvPolynomial (ParamIdx n {pFin}) ℤ) = x a := by
    simp only [map_add, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
    exact hH
  have hdet_eq : ((minorSubmatrixPoly n p hp2 hpn).map (MvPolynomial.aeval θ)).det =
      (MvPolynomial.aeval θ).toRingHom (minorSubmatrixPoly n p hp2 hpn).det := by
    simpa using (RingHom.map_det (MvPolynomial.aeval θ).toRingHom (minorSubmatrixPoly n p hp2 hpn)).symm
  rw [hdet_eq, hmap]
  simp only [map_mul, map_neg, map_pow, map_prod, map_sub, map_minorPolyP]
  have hcomp_x :
      ((MvPolynomial.aeval θ).toRingHom ∘
        fun i : Fin (p - 1) => (MvPolynomial.X (Sum.inl ⟨i.val, by omega⟩) :
          MvPolynomial (ParamIdx n {pFin}) ℤ)) = x := by
    ext i; simp [x]
  have hmap_x : ∀ i : Fin (p - 1),
      (MvPolynomial.aeval θ).toRingHom
        (MvPolynomial.X (Sum.inl ⟨i.val, by omega⟩) : MvPolynomial (ParamIdx n {pFin}) ℤ) = x i := by
    intro i; simp [x]
  have hmap_z : ∀ j : Fin (n - p),
      (MvPolynomial.aeval θ).toRingHom
        (MvPolynomial.X (Sum.inl ⟨p + j.val, by omega⟩) : MvPolynomial (ParamIdx n {pFin}) ℤ) = z j := by
    intro j; simp [z]
  simp only [hcomp_x, hmap_x, hmap_z]
  rw [hev_kappa, hev_y, minorPolyP_eval_self (p - 1) x a]
  ring

end GlobalMinorFactorization

section IrreducibilityAndFullSingularLocus

/-- Every nonzero multivariate polynomial over a field with `degreeOf v = 0` for all `v`
is a unit. -/
private theorem isUnit_of_forall_degreeOf_zero {σ K : Type*} [Field K]
    (p : MvPolynomial σ K) (hp : p ≠ 0) (hdeg : ∀ v, p.degreeOf v = 0) :
    IsUnit p := by
  have htd : p.totalDegree = 0 := by
    rw [MvPolynomial.totalDegree]
    apply Finset.sup_eq_zero.mpr
    intro s hs
    have hs0 : ∀ v ∈ s.support, s v = 0 := fun v _ => by
      have hle : s v ≤ p.degreeOf v := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun m : σ →₀ ℕ => m v) hs
      rw [hdeg v] at hle
      exact Nat.le_zero.mp hle
    exact Finset.sum_eq_zero hs0
  have hC : p = MvPolynomial.C (p.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
  have hc0 : p.coeff 0 ≠ 0 := by
    intro h0
    apply hp
    rw [hC, h0, map_zero]
  rw [hC]
  exact (IsUnit.mk0 (p.coeff 0) hc0).map MvPolynomial.C

/-- Evaluation of `P_m(x_1,...,x_m; y)` at `x = 0, y = 1` equals `(-1)^(m - 1)`. -/
private theorem minorPolyP_zero_one {R : Type*} [CommRing R] (m : ℕ) (hm : 1 ≤ m) :
    minorPolyP m (fun _ : Fin m => (0 : R)) (1 : R) = (-1 : R) ^ (m - 1) := by
  unfold minorPolyP
  have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (m - 1)]
  · simp
  · intro r hr hne
    have hpos : 0 < m - 1 - r := by
      have := Finset.mem_range.mp hr; omega
    have hzero : esymmOf (Finset.univ : Finset (Fin m)) (fun _ => (0 : R)) (m - 1 - r) = 0 := by
      unfold esymmOf
      refine Finset.sum_eq_zero fun t ht => ?_
      have hcard : t.card = m - 1 - r := (Finset.mem_powersetCard.mp ht).2
      have hne_t : t.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne_t with ⟨i, hi⟩
      exact Finset.prod_eq_zero hi rfl
    simp [hzero]
  · intro hnot; exact absurd hmem hnot

/-- Equivalence peeling off variable `v` from `σ` as `Option {w : σ // w ≠ v}`. -/
private def equivOptionSubtypeNe {σ : Type*} [DecidableEq σ] (v : σ) :
    σ ≃ Option {w : σ // w ≠ v} where
  toFun w := if h : w = v then none else some ⟨w, h⟩
  invFun
    | none => v
    | some w => w.1
  left_inv w := by by_cases h : w = v <;> simp [h]
  right_inv
    | none => by simp
    | some w => by simp [w.2]

/-- Algebra equivalence `MvPolynomial σ R ≃ₐ[R] Polynomial (MvPolynomial {w // w ≠ v} R)`
isolating a single variable `v`. -/
private noncomputable def peelVarEquiv {σ R : Type*} [CommRing R] [DecidableEq σ] (v : σ) :
    MvPolynomial σ R ≃ₐ[R] Polynomial (MvPolynomial {w : σ // w ≠ v} R) :=
  (MvPolynomial.renameEquiv R (equivOptionSubtypeNe v)).trans
    (MvPolynomial.optionEquivLeft R {w : σ // w ≠ v})

private theorem peelVarEquiv_X_self {σ R : Type*} [CommRing R] [DecidableEq σ] (v : σ) :
    peelVarEquiv (R := R) v (MvPolynomial.X v) = Polynomial.X := by
  simp [peelVarEquiv, equivOptionSubtypeNe]

private theorem peelVarEquiv_X_ne {σ R : Type*} [CommRing R] [DecidableEq σ] {v w : σ}
    (hw : w ≠ v) :
    peelVarEquiv (R := R) v (MvPolynomial.X w) = Polynomial.C (MvPolynomial.X ⟨w, hw⟩) := by
  simp [peelVarEquiv, equivOptionSubtypeNe, hw]

private theorem degreeOf_rename_subtype_ne {σ R : Type*} [CommRing R] [Nontrivial R] [DecidableEq σ]
    (v : σ) (g : MvPolynomial {w : σ // w ≠ v} R) :
    (MvPolynomial.rename (Subtype.val : {w : σ // w ≠ v} → σ) g).degreeOf v = 0 := by
  induction g using MvPolynomial.induction_on with
  | C a =>
      simp
  | add p q hp hq =>
      rw [map_add]
      exact Nat.le_zero.mp (le_trans (MvPolynomial.degreeOf_add_le v _ _) (by simp [hp, hq]))
  | mul_X p w hp =>
      rw [map_mul, MvPolynomial.rename_X]
      have hX : (MvPolynomial.X w.1 : MvPolynomial σ R).degreeOf v = 0 := by
        rw [MvPolynomial.degreeOf_X]
        simp [Ne.symm w.2]
      exact Nat.le_zero.mp (le_trans (MvPolynomial.degreeOf_mul_le v _ _) (by simp [hp, hX]))

private theorem peelVarEquiv_symm_C {σ R : Type*} [CommRing R] [DecidableEq σ]
    (v : σ) (g : MvPolynomial {w : σ // w ≠ v} R) :
    (peelVarEquiv (R := R) v).symm (Polynomial.C g) =
      MvPolynomial.rename (Subtype.val : {w : σ // w ≠ v} → σ) g := by
  induction g using MvPolynomial.induction_on with
  | C a =>
      simp [peelVarEquiv]
  | add p q hp hq =>
      simp [map_add, hp, hq]
  | mul_X p w hp =>
      simp only [map_mul, hp, MvPolynomial.rename_X]
      congr 1
      have h := peelVarEquiv_X_ne (R := R) w.2
      exact (peelVarEquiv v).symm_apply_eq.mpr h.symm

private theorem peelVarEquiv_natDegree_pos_of_degreeOf_pos {σ R : Type*} [CommRing R]
    [Nontrivial R] [DecidableEq σ] (v : σ) (p : MvPolynomial σ R) (hpos : 0 < p.degreeOf v) :
    0 < (peelVarEquiv v p).natDegree := by
  by_contra hle
  have hdeg0 : (peelVarEquiv v p).natDegree = 0 := Nat.eq_zero_of_not_pos hle
  have hC : peelVarEquiv v p = Polynomial.C ((peelVarEquiv v p).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hp : p = MvPolynomial.rename (Subtype.val : {w : σ // w ≠ v} → σ)
      ((peelVarEquiv v p).coeff 0) := by
    have h := congrArg (peelVarEquiv v).symm hC
    simpa [peelVarEquiv_symm_C] using h
  rw [hp, degreeOf_rename_subtype_ne] at hpos
  exact lt_irrefl 0 hpos

/-- Theorem 1.2(c), Part 1: Irreducibility of `P_m(x_1,...,x_m; y)` in `ℂ[x_1,...,x_m, y]`
for every `m ≥ 2`. -/
theorem theorem_1_2_c_irreducible (m : ℕ) (hm : 2 ≤ m) :
    Irreducible (minorPolyP m
      (fun i : Fin m => (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Unit) ℂ))
      (MvPolynomial.X (Sum.inr ()))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  let P : MvPolynomial (Fin (k + 1) ⊕ Unit) ℂ :=
    minorPolyP (k + 1)
      (fun i : Fin (k + 1) => (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin (k + 1) ⊕ Unit) ℂ))
      (MvPolynomial.X (Sum.inr ()))
  let v0 : Fin (k + 1) ⊕ Unit := Sum.inl 0
  let Φ := peelVarEquiv (R := ℂ) v0
  let subIdx : Fin k → {w : Fin (k + 1) ⊕ Unit // w ≠ v0} := fun i =>
    ⟨Sum.inl i.succ, by intro h; exact Fin.succ_ne_zero i (Sum.inl.inj h)⟩
  let subY : {w : Fin (k + 1) ⊕ Unit // w ≠ v0} := ⟨Sum.inr (), Sum.inr_ne_inl⟩
  let B : MvPolynomial {w : Fin (k + 1) ⊕ Unit // w ≠ v0} ℂ :=
    minorPolyP k (fun i => MvPolynomial.X (subIdx i)) (MvPolynomial.X subY)
  let A : MvPolynomial {w : Fin (k + 1) ⊕ Unit // w ≠ v0} ℂ :=
    (∏ i : Fin k, MvPolynomial.X (subIdx i)) - MvPolynomial.X subY * B
  have hΦP : Φ P = Polynomial.C A + Polynomial.C B * Polynomial.X := by
    have hdecomp := minorPolyP_succ_decomp k hk
      (fun i : Fin (k + 1) => (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin (k + 1) ⊕ Unit) ℂ))
      (MvPolynomial.X (Sum.inr ()))
    change Φ (minorPolyP (k + 1) _ _) = _
    rw [hdecomp, map_add, map_mul, map_sub, map_prod, peelVarEquiv_X_self,
      peelVarEquiv_X_ne (show (Sum.inr () : Fin (k + 1) ⊕ Unit) ≠ v0 from Sum.inr_ne_inl)]
    have hprod_eq :
        ∏ i : Fin k, Φ (MvPolynomial.X (Sum.inl i.succ)) =
        Polynomial.C (∏ i : Fin k, MvPolynomial.X (subIdx i)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact peelVarEquiv_X_ne (subIdx i).2
    have hB_eq :
        Φ (minorPolyP k
            ((fun i : Fin (k + 1) =>
                (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin (k + 1) ⊕ Unit) ℂ)) ∘ Fin.succ)
            (MvPolynomial.X (Sum.inr ()))) =
        Polynomial.C B := by
      let Φ_hom : MvPolynomial (Fin (k + 1) ⊕ Unit) ℂ →+*
          Polynomial (MvPolynomial {w : Fin (k + 1) ⊕ Unit // w ≠ v0} ℂ) := Φ.toRingHom
      let C_hom : MvPolynomial {w : Fin (k + 1) ⊕ Unit // w ≠ v0} ℂ →+*
          Polynomial (MvPolynomial {w : Fin (k + 1) ⊕ Unit // w ≠ v0} ℂ) := Polynomial.C
      change Φ_hom (minorPolyP k _ _) = C_hom B
      rw [map_minorPolyP Φ_hom, map_minorPolyP C_hom]
      refine congrArg₂ (minorPolyP k) ?_ ?_
      · funext i; exact peelVarEquiv_X_ne (subIdx i).2
      · exact peelVarEquiv_X_ne (show (Sum.inr () : Fin (k + 1) ⊕ Unit) ≠ v0 from Sum.inr_ne_inl)
    rw [hprod_eq, hB_eq]
    simp only [A, map_sub, map_mul]
    ring
  let ev01 : {w : Fin (k + 1) ⊕ Unit // w ≠ v0} → ℂ := fun w =>
    match w.1 with
    | Sum.inl _ => 0
    | Sum.inr () => 1
  have hB_ev01 : MvPolynomial.aeval ev01 B = (-1 : ℂ) ^ (k - 1) := by
    let φ : MvPolynomial {w : Fin (k + 1) ⊕ Unit // w ≠ v0} ℂ →+* ℂ :=
      (MvPolynomial.aeval (R := ℂ) ev01).toRingHom
    change φ B = _
    unfold B
    rw [map_minorPolyP φ]
    have hx : (φ ∘ fun i => MvPolynomial.X (subIdx i)) =
        fun _ : Fin k => (0 : ℂ) := by
      ext i; simp [φ, ev01, subIdx]
    have hy : φ (MvPolynomial.X subY) = (1 : ℂ) := by
      simp [φ, ev01, subY]
    rw [hx, hy]
    exact minorPolyP_zero_one k hk
  have hB_ne : B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hB_ev01
    have hne : ((-1 : ℂ) ^ (k - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact hne hB_ev01.symm
  have hΦP_deg : (Φ P).natDegree = 1 := by
    rw [hΦP, add_comm (Polynomial.C A), Polynomial.natDegree_add_C,
      Polynomial.natDegree_C_mul_X _ hB_ne]
  have hΦP_ne : Φ P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hΦP_deg
    exact Nat.zero_ne_one hΦP_deg
  have hunit_of_dvd : ∀ f₀ : MvPolynomial {w : Fin (k + 1) ⊕ Unit // w ≠ v0} ℂ,
      f₀ ∣ A → f₀ ∣ B → IsUnit f₀ := by
    intro f₀ hfA hfB
    have hf_ne : f₀ ≠ 0 := fun h0 => by
      rcases hfB with ⟨q, hq⟩; rw [h0, zero_mul] at hq; exact hB_ne hq
    have hf_prod : f₀ ∣ ∏ i : Fin k, MvPolynomial.X (subIdx i) := by
      have h1 : ∏ i : Fin k, MvPolynomial.X (subIdx i) = A + MvPolynomial.X subY * B := by
        simp [A]
      rw [h1]
      exact dvd_add hfA (dvd_mul_of_dvd_right hfB _)
    rcases hf_prod with ⟨h, hh⟩
    by_contra hnotu
    have hex_deg : ∃ v : {w : Fin (k + 1) ⊕ Unit // w ≠ v0}, 0 < f₀.degreeOf v := by
      by_contra hall
      push Not at hall
      exact hnotu (isUnit_of_forall_degreeOf_zero f₀ hf_ne fun v => Nat.le_zero.mp (hall v))
    rcases hex_deg with ⟨v, hv_pos⟩
    let Ψ := peelVarEquiv (R := ℂ) v
    have hprod_ne : (∏ i : Fin k, (MvPolynomial.X (subIdx i) :
        MvPolynomial {w : Fin (k + 1) ⊕ Unit // w ≠ v0} ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero _
    have hh_ne : h ≠ 0 := fun h0 => by rw [h0, mul_zero] at hh; exact hprod_ne hh
    have hΨf_ne : Ψ f₀ ≠ 0 := fun h0 => hf_ne (Ψ.injective (by rw [h0, map_zero]))
    have hΨh_ne : Ψ h ≠ 0 := fun h0 => hh_ne (Ψ.injective (by rw [h0, map_zero]))
    have hdeg_add : (Ψ (f₀ * h)).natDegree = (Ψ f₀).natDegree + (Ψ h).natDegree := by
      rw [map_mul, Polynomial.natDegree_mul hΨf_ne hΨh_ne]
    have hΨf_pos : 0 < (Ψ f₀).natDegree :=
      peelVarEquiv_natDegree_pos_of_degreeOf_pos v f₀ hv_pos
    by_cases hvY : v = subY
    · have hdeg0 : (Ψ (∏ i : Fin k, MvPolynomial.X (subIdx i))).natDegree = 0 := by
        have hC : Ψ (∏ i : Fin k, MvPolynomial.X (subIdx i)) =
            Polynomial.C (∏ i : Fin k, MvPolynomial.X
              ⟨subIdx i, fun heq => by
                rw [hvY] at heq
                exact Sum.inl_ne_inr (congrArg Subtype.val heq)⟩) := by
          rw [map_prod, map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          exact peelVarEquiv_X_ne (fun heq => by
            rw [hvY] at heq; exact Sum.inl_ne_inr (congrArg Subtype.val heq))
        rw [hC, Polynomial.natDegree_C]
      rw [hh] at hdeg0
      omega
    · have hex_j : ∃ j : Fin k, v = subIdx j := by
        rcases v with ⟨w, hw⟩
        cases w with
        | inl t =>
            cases t using Fin.cases with
            | zero => exact absurd rfl hw
            | succ j => exact ⟨j, Subtype.ext rfl⟩
        | inr u =>
            cases u
            exact absurd (Subtype.ext rfl) hvY
      rcases hex_j with ⟨j, rfl⟩
      let q_other : MvPolynomial {w : {u : Fin (k + 1) ⊕ Unit // u ≠ v0} // w ≠ subIdx j} ℂ :=
        ∏ i ∈ (Finset.univ.erase j).attach,
          MvPolynomial.X ⟨subIdx i.1, fun heq =>
            (Finset.ne_of_mem_erase i.2)
              (Fin.succ_injective _ (Sum.inl.inj (congrArg Subtype.val heq)))⟩
      have hq_other_ne : q_other ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ => MvPolynomial.X_ne_zero _
      have hΨprod : Ψ (∏ i : Fin k, MvPolynomial.X (subIdx i)) =
          Polynomial.X * Polynomial.C q_other := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), map_mul,
          peelVarEquiv_X_self, map_prod]
        congr 1
        rw [show Polynomial.C q_other =
            ∏ i ∈ (Finset.univ.erase j).attach,
              Polynomial.C (MvPolynomial.X ⟨subIdx i.1, fun heq =>
                (Finset.ne_of_mem_erase i.2)
                  (Fin.succ_injective _ (Sum.inl.inj (congrArg Subtype.val heq)))⟩) from
          map_prod Polynomial.C _ _]
        rw [← Finset.prod_attach (Finset.univ.erase j) (fun i => Ψ (MvPolynomial.X (subIdx i)))]
        refine Finset.prod_congr rfl fun i _ => ?_
        exact peelVarEquiv_X_ne (fun heq =>
          (Finset.ne_of_mem_erase i.2)
            (Fin.succ_injective _ (Sum.inl.inj (congrArg Subtype.val heq))))
      have hdeg1 : (Ψ (∏ i : Fin k, MvPolynomial.X (subIdx i))).natDegree = 1 := by
        rw [hΨprod, mul_comm, Polynomial.natDegree_C_mul_X _ hq_other_ne]
      rw [hh] at hdeg1
      have hΨh_deg0 : (Ψ h).natDegree = 0 := by omega
      have hΨh_C : Ψ h = Polynomial.C ((Ψ h).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hΨh_deg0
      have hh0_ne : (Ψ h).coeff 0 ≠ 0 := fun h0 => hΨh_ne (by rw [hΨh_C, h0, map_zero])
      have hΨf_c0 : (Ψ f₀).coeff 0 = 0 := by
        have hEq := hΨprod
        rw [hh, map_mul, hΨh_C] at hEq
        have hEq0 := congrArg (fun p => p.coeff 0) hEq
        simp only [Polynomial.coeff_mul_C, Polynomial.coeff_X_zero, zero_mul] at hEq0
        exact (mul_eq_zero.mp hEq0).resolve_right hh0_ne
      have hΨB_c0 : (Ψ B).coeff 0 = 0 := by
        rcases hfB with ⟨qB, hqB⟩
        have hEq := congrArg (fun p => p.coeff 0) (show Ψ B = Ψ f₀ * Ψ qB by rw [hqB, map_mul])
        rw [Polynomial.mul_coeff_zero, hΨf_c0, zero_mul] at hEq
        exact hEq
      let ev_rest : {w : {u : Fin (k + 1) ⊕ Unit // u ≠ v0} // w ≠ subIdx j} → ℂ :=
        fun w => ev01 w.1
      let E : Polynomial (MvPolynomial {w : {u : Fin (k + 1) ⊕ Unit // u ≠ v0} // w ≠ subIdx j} ℂ) →+* ℂ :=
        Polynomial.eval₂RingHom (MvPolynomial.aeval ev_rest).toRingHom (0 : ℂ)
      have hcomp : E.comp Ψ.toRingHom = (MvPolynomial.aeval ev01).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change E (Ψ (MvPolynomial.C c)) = MvPolynomial.aeval ev01 (MvPolynomial.C c)
          have hΨC : Ψ (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
            simp [Ψ, peelVarEquiv]
          rw [hΨC]
          simp [E]
        · intro w
          change E (Ψ (MvPolynomial.X w)) = MvPolynomial.aeval ev01 (MvPolynomial.X w)
          rw [MvPolynomial.aeval_X]
          by_cases hwj : w = subIdx j
          · subst hwj
            rw [peelVarEquiv_X_self]
            simp [E, ev01, subIdx]
          · rw [peelVarEquiv_X_ne hwj]
            simp [E, ev_rest]
      have hB_zero : MvPolynomial.aeval ev01 B = 0 := by
        have h1 := congrArg (fun φ : MvPolynomial _ ℂ →+* ℂ => φ B) hcomp
        change E (Ψ B) = MvPolynomial.aeval ev01 B at h1
        rw [← h1]
        change Polynomial.eval₂ (MvPolynomial.aeval ev_rest).toRingHom 0 (Ψ B) = 0
        rw [Polynomial.eval₂_at_zero, hΨB_c0, map_zero]
      rw [hB_ev01] at hB_zero
      exact pow_ne_zero (k - 1) (by norm_num : (-1 : ℂ) ≠ 0) hB_zero
  refine ⟨?_, ?_⟩
  · intro hu
    have hu' : IsUnit (Φ P) := hu.map Φ.toRingHom
    have hdeg0 : (Φ P).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu'
    omega
  · intro f g hfg
    have hfg' : P = f * g := hfg
    have hΦfg : Φ P = Φ f * Φ g := by rw [hfg', map_mul]
    have hΦf_ne : Φ f ≠ 0 := fun h0 => by rw [h0, zero_mul] at hΦfg; exact hΦP_ne hΦfg
    have hΦg_ne : Φ g ≠ 0 := fun h0 => by rw [h0, mul_zero] at hΦfg; exact hΦP_ne hΦfg
    have hdeg_sum : (Φ f).natDegree + (Φ g).natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hΦf_ne hΦg_ne, ← hΦfg, hΦP_deg]
    by_cases hf0 : (Φ f).natDegree = 0
    · left
      have hfC : Φ f = Polynomial.C ((Φ f).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hf0
      have hdvdA : (Φ f).coeff 0 ∣ A := by
        refine ⟨(Φ g).coeff 0, ?_⟩
        have hc := congrArg (fun q => q.coeff 0) hΦfg
        rw [hΦP, hfC] at hc
        simpa [Polynomial.coeff_C_mul] using hc
      have hdvdB : (Φ f).coeff 0 ∣ B := by
        refine ⟨(Φ g).coeff 1, ?_⟩
        have hc := congrArg (fun q => q.coeff 1) hΦfg
        rw [hΦP, hfC] at hc
        simpa [Polynomial.coeff_C_mul] using hc
      have huC : IsUnit (Φ f) := by
        rw [hfC]
        exact (hunit_of_dvd _ hdvdA hdvdB).map Polynomial.C
      have hu := huC.map Φ.symm.toRingHom
      change IsUnit (Φ.symm (Φ f)) at hu
      rwa [AlgEquiv.symm_apply_apply] at hu
    · right
      have hg0 : (Φ g).natDegree = 0 := by omega
      have hgC : Φ g = Polynomial.C ((Φ g).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg0
      have hdvdA : (Φ g).coeff 0 ∣ A := by
        refine ⟨(Φ f).coeff 0, ?_⟩
        have hc := congrArg (fun q => q.coeff 0) hΦfg
        rw [hΦP, hgC, Polynomial.coeff_add, Polynomial.coeff_C_zero,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, add_zero,
          Polynomial.coeff_mul_C] at hc
        rw [hc, mul_comm]
      have hdvdB : (Φ g).coeff 0 ∣ B := by
        refine ⟨(Φ f).coeff 1, ?_⟩
        have hc := congrArg (fun q => q.coeff 1) hΦfg
        rw [hΦP, hgC, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
          Polynomial.coeff_mul_X, Polynomial.coeff_C_zero, Polynomial.coeff_mul_C] at hc
        rw [hc, mul_comm]
      have huC : IsUnit (Φ g) := by
        rw [hgC]
        exact (hunit_of_dvd _ hdvdA hdvdB).map Polynomial.C
      have hu := huC.map Φ.symm.toRingHom
      change IsUnit (Φ.symm (Φ g)) at hu
      rwa [AlgEquiv.symm_apply_apply] at hu

/-- Row equivalence `MinorIdx n n ≃ CoeffIdx n n` when `p = n`. -/
def minorRowEquivPeqN (n : ℕ) (hn : 3 ≤ n) : MinorIdx n n ≃ CoeffIdx n n where
  toFun := minorRowMap n n (by omega) (le_refl n)
  invFun
    | Sum.inl r =>
        if h : r.val < n - 1 then Sum.inl ⟨r.val, h⟩
        else Sum.inr (Sum.inr (Sum.inl ()))
    | Sum.inr _ => Sum.inr (Sum.inl ())
  left_inv c := by
    cases c with
    | inl i =>
        simp [minorRowMap, i.isLt]
    | inr c =>
        cases c with
        | inl u => cases u; rfl
        | inr c =>
            cases c with
            | inl u =>
                cases u
                simp [minorRowMap]
            | inr j =>
                exact absurd j.isLt (by omega)
  right_inv c := by
    cases c with
    | inl r =>
        dsimp
        by_cases h : r.val < n - 1
        · simp [minorRowMap, h]
        · simp only [h, ↓reduceDIte, minorRowMap]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    | inr s =>
        dsimp [minorRowMap]
        exact congrArg Sum.inr (Fin.ext (by dsimp; have := s.isLt; omega))

/-- Theorem 1.2(c), Part 2: Complete singular locus hypersurface for `p = n`, `Leak = {n}`. -/
theorem theorem_1_2_c_singularLocus_p_eq_n (n : ℕ) (hn : 3 ≤ n)
    (θ : Param n {⟨n - 1, sub_one_lt_of_ge_two (by omega) (le_refl n)⟩}) :
    let nFin : Fin n := ⟨n - 1, sub_one_lt_of_ge_two (by omega) (le_refl n)⟩
    let x : Fin (n - 1) → ℝ := fun i => θ (Sum.inl ⟨i.val, by omega⟩)
    let y : ℝ := θ (Sum.inl nFin) + θ (Sum.inr ⟨nFin, Finset.mem_singleton_self _⟩)
    θ ∈ SingularLocus n n {nFin} ↔
      (∏ i : Fin (n - 1), x i) *
      (∏ i : Fin (n - 1), ∏ j ∈ Finset.Ioi i, (x i - x j)) *
      minorPolyP (n - 1) x y = 0 := by
  intro nFin x y
  let M_real : Matrix (MinorIdx n n) (MinorIdx n n) ℝ :=
    (minorSubmatrixPoly n n (by omega) (le_refl n)).map (MvPolynomial.aeval θ)
  have hM_sub : M_real =
      (jacobian n n {nFin} θ).submatrix
        (minorRowEquivPeqN n hn) (minorColEquiv n n (by omega) (le_refl n)) := by
    ext r c; rfl
  have h12a := theorem_1_2_a n n hn (by omega) (le_refl n)
  have hmap := congrArg (MvPolynomial.aeval θ).toRingHom h12a
  have hev_kappa : (MvPolynomial.aeval θ).toRingHom (kappaPoly n n {nFin}) =
      ∏ i : Fin (n - 1), x i := by
    unfold kappaPoly
    rw [map_prod]
    symm
    refine Finset.prod_nbij (fun j : Fin (n - 1) => (⟨j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro j₁ _ j₂ _ hEq; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hEq)
    · intro i hi
      have hlt : i.val + 1 < n := (Finset.mem_filter.mp hi).2
      exact ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _; simp [x]
  have hdet_eq : M_real.det =
      -((∏ i : Fin (n - 1), x i) *
        (∏ i : Fin (n - 1), ∏ j ∈ Finset.Ioi i, (x i - x j)) *
        minorPolyP (n - 1) x y) := by
    have hdet' : M_real.det =
        (MvPolynomial.aeval θ).toRingHom (minorSubmatrixPoly n n (by omega) (le_refl n)).det := by
      simpa [M_real] using
        (RingHom.map_det (MvPolynomial.aeval θ).toRingHom
          (minorSubmatrixPoly n n (by omega) (le_refl n))).symm
    rw [hdet', hmap]
    simp only [map_mul, map_neg, map_prod, map_sub, map_minorPolyP, Nat.sub_self, zero_add,
      pow_one]
    have hprod_empty :
        (∏ j : Fin (n - n), (MvPolynomial.aeval θ).toRingHom
          (MvPolynomial.X (Sum.inl ⟨n + j.val, by omega⟩) :
            MvPolynomial (ParamIdx n {nFin}) ℤ)) = 1 := by
      have : IsEmpty (Fin (n - n)) := by rw [Nat.sub_self]; infer_instance
      exact Finset.prod_of_isEmpty _
    have hprod_empty2 :
        (∏ i : Fin (n - n), ∏ j ∈ Finset.Ioi i,
          ((MvPolynomial.aeval θ).toRingHom
            (MvPolynomial.X (Sum.inl ⟨n + i.val, by omega⟩) :
              MvPolynomial (ParamIdx n {nFin}) ℤ) -
           (MvPolynomial.aeval θ).toRingHom
            (MvPolynomial.X (Sum.inl ⟨n + j.val, by omega⟩) :
              MvPolynomial (ParamIdx n {nFin}) ℤ))) = 1 := by
      have : IsEmpty (Fin (n - n)) := by rw [Nat.sub_self]; infer_instance
      exact Finset.prod_of_isEmpty _
    rw [hprod_empty, hprod_empty2]
    have hcomp_x :
        ((MvPolynomial.aeval θ).toRingHom ∘
          fun i : Fin (n - 1) => (MvPolynomial.X (Sum.inl ⟨i.val, by omega⟩) :
            MvPolynomial (ParamIdx n {nFin}) ℤ)) = x := by
      ext i; simp [x]
    have hmap_x : ∀ i : Fin (n - 1),
        (MvPolynomial.aeval θ).toRingHom
          (MvPolynomial.X (Sum.inl ⟨i.val, by omega⟩) : MvPolynomial (ParamIdx n {nFin}) ℤ) = x i := by
      intro i; simp [x]
    have hmap_y :
        (MvPolynomial.aeval θ).toRingHom
          ((MvPolynomial.X (Sum.inl nFin) +
            MvPolynomial.X (Sum.inr ⟨nFin, Finset.mem_singleton_self _⟩)) :
              MvPolynomial (ParamIdx n {nFin}) ℤ) = y := by
      simp [y]
    simp only [hcomp_x, hmap_x]
    rw [hev_kappa, hmap_y]
    ring
  have hiff_det : θ ∈ SingularLocus n n {nFin} ↔ M_real.det = 0 := by
    rw [mem_singularLocus_iff_exists_nullvec, ← Matrix.exists_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨v, hv_ne, hv_zero⟩
      refine ⟨v ∘ minorColEquiv n n (by omega) (le_refl n), ?_, ?_⟩
      · intro h0
        apply hv_ne
        ext c
        have := congrFun h0 ((minorColEquiv n n (by omega) (le_refl n)).symm c)
        simpa using this
      · ext r
        rw [hM_sub]
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
          Pi.zero_apply]
        have hrow := congrFun hv_zero (minorRowEquivPeqN n hn r)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
        rw [← hrow]
        exact Fintype.sum_equiv (minorColEquiv n n (by omega) (le_refl n)) _ _ (fun _ => rfl)
    · rintro ⟨w, hw_ne, hw_zero⟩
      refine ⟨w ∘ (minorColEquiv n n (by omega) (le_refl n)).symm, ?_, ?_⟩
      · intro h0
        apply hw_ne
        ext c
        have := congrFun h0 (minorColEquiv n n (by omega) (le_refl n) c)
        simpa using this
      · ext r
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Pi.zero_apply]
        have hrow := congrFun hw_zero ((minorRowEquivPeqN n hn).symm r)
        rw [hM_sub] at hrow
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply,
          Equiv.apply_symm_apply] at hrow
        rw [← hrow]
        exact (Fintype.sum_equiv (minorColEquiv n n (by omega) (le_refl n)) _ _ (fun c => by
          simp)).symm
  rw [hiff_det, hdet_eq, neg_eq_zero]

end IrreducibilityAndFullSingularLocus

end AhmedShiuCycle
