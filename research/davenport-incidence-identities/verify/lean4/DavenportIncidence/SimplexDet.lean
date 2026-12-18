module

public import DavenportIncidence.CharP
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Exact 4t x 4t Simplex Interpolation Determinant (Lemma 4.1)

This module formalizes **Lemma 4.1 (`lem:det`)** of
*Coding-Theoretic Zero-Sum Incidence Identities, Characteristic-p Exactness,
and Exact Thresholds for Elementary Abelian 2-Groups*:

For every integer `m ≥ 3` and `t ≥ 1`, putting `q = 2^(m - 2)`, the `4t × 4t` integer
interpolation matrix `M_{m, t}` obtained by evaluating the `4t` functions
- `C_A`: `choose(y, j)` (`0 ≤ j ≤ t`)
- `C_B`: `a * choose(y, j)` (`0 ≤ j ≤ t - 1`)
- `C_C`: `w * choose(y, j)` (`0 ≤ j ≤ t - 1`)
- `C_D`: `choose(a, 2) * choose(y, j)` (`0 ≤ j ≤ t - 2`)
at the `4t` triples `(a, w, y)` in four blocks of size `t` (`0 ≤ k ≤ t - 1`):
- `R_0`: `(0, 0, 2k)`
- `R_1`: `(1, 2q - 2, 2k + 1)`
- `R_2`: `(2, 2q - 2, 2k)`
- `R_3`: `(0, 2q, 2k)`
satisfies
`|det(M_{m, t})| = 2 ^ (2 * t^2 + (m - 3) * t + 1)`.
-/

@[expose] public section

namespace DavenportIncidence

open Finset Matrix Polynomial

section SimplexMatrixDef

/-- The `4t` evaluation triples `(a, w, y)` arranged in four blocks `R_0, R_1, R_2, R_3`
of size `t`, with `q = 2^(m - 2)`. -/
def simplexRowTriple (m t : ℕ) (r : Fin (4 * t)) : ℕ × ℕ × ℕ :=
  let q := 2 ^ (m - 2)
  if r.val < t then
    (0, 0, 2 * r.val)
  else if r.val < 2 * t then
    (1, 2 * q - 2, 2 * (r.val - t) + 1)
  else if r.val < 3 * t then
    (2, 2 * q - 2, 2 * (r.val - 2 * t))
  else
    (0, 2 * q, 2 * (r.val - 3 * t))

/-- Evaluation of the `c`-th basis function (`C_A, C_B, C_C, C_D`) at `(a, w, y)`. -/
def simplexColEval (t : ℕ) (c : Fin (4 * t)) (a w y : ℕ) : ℤ :=
  if c.val < t + 1 then
    (y.choose c.val : ℤ)
  else if c.val < 2 * t + 1 then
    (a : ℤ) * (y.choose (c.val - (t + 1)) : ℤ)
  else if c.val < 3 * t + 1 then
    (w : ℤ) * (y.choose (c.val - (2 * t + 1)) : ℤ)
  else
    (a.choose 2 : ℤ) * (y.choose (c.val - (3 * t + 1)) : ℤ)

/-- The `4t × 4t` integer simplex interpolation matrix `M_{m, t}` of Lemma 4.1. -/
def simplexMatrix (m t : ℕ) : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ :=
  Matrix.of fun r c =>
    let triple := simplexRowTriple m t r
    simplexColEval t c triple.1 triple.2.1 triple.2.2

end SimplexMatrixDef

section DeterminantHelpers

/-- Reindexing rows and columns of a square matrix by arbitrary bijections preserves `|det|`. -/
lemma abs_det_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix β β ℚ) (eR eC : α ≃ β) :
    |(M.submatrix eR eC).det| = |M.det| := by
  let σ : Equiv.Perm α := eC.trans eR.symm
  have hsub : M.submatrix eR eC = (M.submatrix eR eR).submatrix id σ := by
    ext i j
    simp [Matrix.submatrix, σ]
  rw [hsub, Matrix.det_permute' σ (M.submatrix eR eR)]
  have hre : (M.submatrix eR eR).det = M.det := by
    change (Matrix.reindex eR.symm eR.symm M).det = M.det
    exact Matrix.det_reindex_self eR.symm M
  rw [hre, abs_mul]
  have hsign : |(Equiv.Perm.sign σ : ℚ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul]

/-- The `t × t` even-argument binomial matrix `T_t(k, j) = choose(2k, j)` over `ℚ`. -/
def evenBinomMat (t : ℕ) : Matrix (Fin t) (Fin t) ℚ :=
  Matrix.of fun k j => ((2 * k.val).choose j.val : ℚ)

/-- `det(T_t) = 2 ^ (t * (t - 1) / 2)`. -/
lemma det_evenBinomMat {t : ℕ} (ht : 1 ≤ t) :
    (evenBinomMat t).det = (2 : ℚ) ^ (t * (t - 1) / 2) := by
  let e : Fin t ≃ Fin ((t - 1) + 1) := finCongr (by omega)
  have hsub : evenBinomMat t =
      ((Matrix.of fun k j : Fin ((t - 1) + 1) =>
        ((2 * k.val).choose j.val : ℤ)).map (Int.castRingHom ℚ)).submatrix e e := by
    ext k j
    simp [evenBinomMat, e]
  rw [hsub]
  have hre : ((Matrix.of fun k j : Fin ((t - 1) + 1) =>
        ((2 * k.val).choose j.val : ℤ)).map (Int.castRingHom ℚ)).submatrix e e =
      Matrix.reindex e.symm e.symm
        ((Matrix.of fun k j : Fin ((t - 1) + 1) =>
          ((2 * k.val).choose j.val : ℤ)).map (Int.castRingHom ℚ)) := rfl
  rw [hre, Matrix.det_reindex_self]
  change ((Int.castRingHom ℚ).mapMatrix
      (Matrix.of fun k j : Fin ((t - 1) + 1) => ((2 * k.val).choose j.val : ℤ))).det = _
  rw [← RingHom.map_det, det_binomial_scaled 2 (t - 1)]
  have hexp : (t - 1) * ((t - 1) + 1) / 2 = t * (t - 1) / 2 := by
    have : (t - 1) + 1 = t := by omega
    rw [this, mul_comm]
  rw [hexp]
  norm_cast

/-- Falling factorial polynomial `∏_{u < j} (X - u)` over `ℚ`. -/
noncomputable def fallingPolyQ (j : ℕ) : Polynomial ℚ :=
  ∏ u ∈ Finset.range j, (Polynomial.X - Polynomial.C (u : ℚ))

lemma fallingPolyQ_monic (j : ℕ) : (fallingPolyQ j).Monic :=
  prod_linear_monic (Finset.range j) (fun u => (u : ℚ))

lemma fallingPolyQ_natDegree (j : ℕ) : (fallingPolyQ j).natDegree = j := by
  rw [fallingPolyQ, prod_linear_natDegree, Finset.card_range]

lemma coeff_prod_X_sub_pred {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℚ) :
    (∏ u ∈ Finset.range n, (Polynomial.X - Polynomial.C (f u))).coeff (n - 1) =
      - ∑ u ∈ Finset.range n, f u := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel]
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      let P := ∏ u ∈ Finset.range k, (Polynomial.X - Polynomial.C (f u))
      have hPdeg : P.natDegree = k := by rw [prod_linear_natDegree, Finset.card_range]
      have hPmon : P.Monic := prod_linear_monic _ _
      have hPk : P.coeff k = 1 := by
        have hlc := hPmon.leadingCoeff
        rw [Polynomial.leadingCoeff, hPdeg] at hlc
        exact hlc
      have hPpred : P.coeff (k - 1) = - ∑ u ∈ Finset.range k, f u := ih hk1
      have hPX : (P * Polynomial.X).coeff k = P.coeff (k - 1) := by
        have hks : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hks]
        exact Polynomial.coeff_mul_X P (k - 1)
      change (P * (Polynomial.X - Polynomial.C (f k))).coeff k = _
      rw [mul_sub, Polynomial.coeff_sub, hPX, Polynomial.coeff_mul_C, hPpred, hPk]
      ring

lemma fallingPolyQ_coeff_pred {t : ℕ} (ht : 1 ≤ t) :
    (fallingPolyQ t).coeff (t - 1) = - ((t * (t - 1) / 2 : ℕ) : ℚ) := by
  rw [fallingPolyQ, coeff_prod_X_sub_pred ht]
  congr 1
  rw [← Nat.cast_sum, Finset.sum_range_id]

/-- Modified Vandermonde determinant with last column `x_k ^ t` instead of `x_k ^ (t - 1)`:
`det [1, x, ..., x^{t-2}, x^t] = (∑ k, x_k) * ∏_{i < j} (x_j - x_i)`. -/
lemma det_vandermonde_shifted {t : ℕ} (ht : 1 ≤ t) (x : Fin t → ℚ) :
    (Matrix.of fun k j : Fin t =>
      if j.val < t - 1 then (x k) ^ j.val else (x k) ^ t).det =
    (∑ k : Fin t, x k) * ∏ i : Fin t, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  let v : Fin (t + 1) → Polynomial ℚ :=
    fun i => if h : i.val < t then Polynomial.C (x ⟨i.val, h⟩) else Polynomial.X
  have hv_cast : ∀ k : Fin t, v k.castSucc = Polynomial.C (x k) := fun k => by
    simp [v, k.isLt]
  have hv_last : v (Fin.last t) = Polynomial.X := by simp [v]
  have hdet_factored : (Matrix.vandermonde v).det =
      Polynomial.C (∏ i : Fin t, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
        ∏ k : Fin t, (Polynomial.X - Polynomial.C (x k)) := by
    rw [Matrix.det_vandermonde v, Fin.prod_univ_castSucc]
    have hlast_empty : (Finset.Ioi (Fin.last t)).prod (fun j => v j - v (Fin.last t)) = 1 := by
      have : Finset.Ioi (Fin.last t) = ∅ := by
        ext j; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
        exact Fin.le_last j
      rw [this, Finset.prod_empty]
    rw [hlast_empty, mul_one]
    have hinner : ∀ i : Fin t,
        ∏ j ∈ Finset.Ioi i.castSucc, (v j - v i.castSucc) =
          (Polynomial.X - Polynomial.C (x i)) *
            ∏ j ∈ Finset.Ioi i, Polynomial.C (x j - x i) := by
      intro i
      have hsplit : Finset.Ioi i.castSucc =
          insert (Fin.last t) ((Finset.Ioi i).map Fin.castSuccEmb) := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro hij
          by_cases hlast : j = Fin.last t
          · exact Or.inl hlast
          · right
            refine ⟨⟨j.val, by
              have := j.isLt; have : j.val ≠ t := fun h => hlast (Fin.ext h); omega⟩, ?_, ?_⟩
            · exact hij
            · exact Fin.ext rfl
        · rintro (rfl | ⟨k, hk, rfl⟩)
          · exact Fin.castSucc_lt_last i
          · exact hk
      have hnotmem : Fin.last t ∉ (Finset.Ioi i).map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Finset.mem_Ioi, Fin.castSuccEmb_apply, not_exists, not_and]
        intro k _; exact Fin.castSucc_ne_last k
      rw [hsplit, Finset.prod_insert hnotmem, hv_last, hv_cast i, Finset.prod_map]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by
        simp only [Fin.castSuccEmb_apply, hv_cast, map_sub]
    simp_rw [hinner]
    rw [Finset.prod_mul_distrib, mul_comm]
    congr 1
    simp only [map_prod]
  have hcoeff_rhs : ((Matrix.vandermonde v).det).coeff (t - 1) =
      - (∑ k : Fin t, x k) * ∏ i : Fin t, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
    rw [hdet_factored, Polynomial.coeff_C_mul]
    have hprod_eq : ∏ k : Fin t, (Polynomial.X - Polynomial.C (x k)) =
        ∏ u ∈ Finset.range t, (Polynomial.X - Polynomial.C (if h : u < t then x ⟨u, h⟩ else 0)) := by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun k _ => by simp [k.isLt]
    rw [hprod_eq, coeff_prod_X_sub_pred ht]
    have hsum_eq : ∑ u ∈ Finset.range t, (if h : u < t then x ⟨u, h⟩ else 0) = ∑ k : Fin t, x k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by simp [k.isLt]
    rw [hsum_eq]
    ring
  have hcoeff_lhs : ((Matrix.vandermonde v).det).coeff (t - 1) =
      - (Matrix.of fun k j : Fin t =>
          if j.val < t - 1 then (x k) ^ j.val else (x k) ^ t).det := by
    let colPred : Fin (t + 1) := ⟨t - 1, by omega⟩
    rw [Matrix.det_apply]
    change (Polynomial.lcoeff ℚ (t - 1)) _ = _
    rw [map_sum]
    have hterm_coeff : ∀ σ : Equiv.Perm (Fin (t + 1)),
        (Polynomial.lcoeff ℚ (t - 1))
          (Equiv.Perm.sign σ • ∏ i : Fin (t + 1), Matrix.vandermonde v (σ i) i) =
        if σ.symm (Fin.last t) = colPred then
          (Equiv.Perm.sign σ : ℚ) *
            ∏ k : Fin t, (x k) ^ (σ.symm k.castSucc).val
        else 0 := by
      intro σ
      change (Equiv.Perm.sign σ • ∏ i : Fin (t + 1), Matrix.vandermonde v (σ i) i).coeff (t - 1) = _
      have hre : ∏ i : Fin (t + 1), Matrix.vandermonde v (σ i) i =
          ∏ r : Fin (t + 1), Matrix.vandermonde v r (σ.symm r) :=
        Fintype.prod_equiv σ _ _ fun i => by simp
      rw [hre, Fin.prod_univ_castSucc]
      simp only [Matrix.vandermonde, Matrix.of_apply, hv_cast, hv_last, ← map_pow, ← map_prod]
      rw [Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : σ.symm (Fin.last t) = colPred
      · rw [h]
        simp only [colPred, ↓reduceIte, mul_one]
      · have hne : t - 1 ≠ (σ.symm (Fin.last t)).val := fun heq => h (Fin.ext heq.symm)
        simp [h, hne]
    rw [Finset.sum_congr rfl fun σ _ => hterm_coeff σ, Finset.sum_ite, Finset.sum_const_zero,
        add_zero]
    let colEmbed : Fin t ↪ Fin (t + 1) :=
      ⟨fun j => if j.val < t - 1 then j.castSucc else Fin.last t,
       fun a b hab => by
         dsimp at hab
         split_ifs at hab with ha hb hb
         · exact Fin.castSucc_injective t hab
         · exfalso; have := congrArg Fin.val hab; simp at this; omega
         · exfalso; have := congrArg Fin.val hab; simp at this; omega
         · exact Fin.ext (by omega)⟩
    let sw : Equiv.Perm (Fin (t + 1)) := Equiv.swap colPred (Fin.last t)
    have hsw_ne : colPred ≠ Fin.last t := by
      intro h; have := congrArg Fin.val h; simp [colPred] at this; omega
    have hsw_sign : Equiv.Perm.sign sw = -1 := Equiv.Perm.sign_swap hsw_ne
    have hsw_inv : ∀ y : Fin (t + 1), sw (sw y) = y := Equiv.swap_apply_self colPred (Fin.last t)
    have hsw_cast : ∀ j : Fin t, sw j.castSucc = colEmbed j := by
      intro j
      change sw j.castSucc = if j.val < t - 1 then j.castSucc else Fin.last t
      by_cases hj : j.val < t - 1
      · have h1 : j.castSucc ≠ colPred := fun h => by
          have := congrArg Fin.val h; simp [colPred] at this; omega
        have h2 : j.castSucc ≠ Fin.last t := Fin.castSucc_ne_last j
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp only [hj, ↓reduceIte]
      · have h1 : j.castSucc = colPred := Fin.ext (by simp [colPred]; omega)
        rw [h1, Equiv.swap_apply_left]
        simp only [hj, ↓reduceIte]
    have hsw_last : sw (Fin.last t) = colPred := Equiv.swap_apply_right colPred (Fin.last t)
    let liftP (τ : Equiv.Perm (Fin t)) : Equiv.Perm (Fin (t + 1)) :=
      { toFun := fun i => if h : i.val < t then (τ ⟨i.val, h⟩).castSucc else Fin.last t
        invFun := fun i => if h : i.val < t then (τ.symm ⟨i.val, h⟩).castSucc else Fin.last t
        left_inv := fun i => by
          by_cases h : i.val < t
          · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]
            exact Fin.ext rfl
          · have hi : i = Fin.last t := Fin.ext (by have := i.isLt; simp; omega)
            simp [hi]
        right_inv := fun i => by
          by_cases h : i.val < t
          · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Equiv.apply_symm_apply]
            exact Fin.ext rfl
          · have hi : i = Fin.last t := Fin.ext (by have := i.isLt; simp; omega)
            simp [hi] }
    have hliftP_cast : ∀ (τ : Equiv.Perm (Fin t)) (k : Fin t),
        liftP τ k.castSucc = (τ k).castSucc := fun τ k => by simp [liftP, k.isLt]
    have hliftP_last : ∀ τ : Equiv.Perm (Fin t), liftP τ (Fin.last t) = Fin.last t :=
      fun τ => by simp [liftP]
    have hliftP_symm : ∀ τ : Equiv.Perm (Fin t), (liftP τ).symm = liftP τ.symm :=
      fun τ => by ext i; rfl
    have hliftP_mul : ∀ τ₁ τ₂ : Equiv.Perm (Fin t), liftP (τ₁ * τ₂) = liftP τ₁ * liftP τ₂ := by
      intro τ₁ τ₂; ext i
      by_cases h : i.val < t <;> simp [liftP, h]
    have hliftP_sign : ∀ τ : Equiv.Perm (Fin t), Equiv.Perm.sign (liftP τ) = Equiv.Perm.sign τ := by
      intro τ
      induction τ using Equiv.Perm.swap_induction_on with
      | one =>
        have h1 : liftP 1 = 1 := by
          ext i; by_cases h : i.val < t
          · simp [liftP, h]
          · have hi : i = Fin.last t := Fin.ext (by have := i.isLt; simp; omega)
            simp [liftP, hi]
        rw [h1, map_one, map_one]
      | swap_mul f a b hab ih =>
        rw [hliftP_mul, map_mul, map_mul, ih]
        congr 1
        have hswp : liftP (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
          ext i
          by_cases h : i.val < t
          · let j : Fin t := ⟨i.val, h⟩
            have hi : i = j.castSucc := Fin.ext rfl
            rw [hi, hliftP_cast]
            by_cases ha : j = a
            · subst ha; simp
            · by_cases hb : j = b
              · subst hb; simp
              · have ha' : j.castSucc ≠ a.castSucc := fun hc => ha (Fin.castSucc_injective t hc)
                have hb' : j.castSucc ≠ b.castSucc := fun hc => hb (Fin.castSucc_injective t hc)
                rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne ha' hb']
          · have hi : i = Fin.last t := Fin.ext (by have := i.isLt; simp; omega)
            rw [hi, hliftP_last, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm
              (Fin.castSucc_ne_last b).symm]
        rw [hswp, Equiv.Perm.sign_swap hab,
            Equiv.Perm.sign_swap (fun hc => hab (Fin.castSucc_injective t hc))]
    let restrictP (σ : Equiv.Perm (Fin (t + 1))) (hσ : σ.symm (Fin.last t) = colPred) :
        Equiv.Perm (Fin t) :=
      { toFun := fun k => ⟨(σ (sw k.castSucc)).val, by
          have hne : σ (sw k.castSucc) ≠ Fin.last t := by
            intro heq
            have h1 : sw k.castSucc = σ.symm (Fin.last t) := (Equiv.eq_symm_apply σ).mpr heq
            rw [hσ, ← hsw_last] at h1
            exact Fin.castSucc_ne_last k (sw.injective h1)
          have := (σ (sw k.castSucc)).isLt
          have hval : (σ (sw k.castSucc)).val ≠ t := fun hv => hne (Fin.ext hv)
          omega⟩
        invFun := fun k => ⟨(sw (σ.symm k.castSucc)).val, by
          have hne : sw (σ.symm k.castSucc) ≠ Fin.last t := by
            intro heq
            have h1 : σ.symm k.castSucc = colPred := by
              have := congrArg sw heq
              simpa [sw, Equiv.swap_apply_right] using this
            rw [← hσ] at h1
            exact Fin.castSucc_ne_last k (σ.symm.injective h1)
          have := (sw (σ.symm k.castSucc)).isLt
          have hval : (sw (σ.symm k.castSucc)).val ≠ t := fun hv => hne (Fin.ext hv)
          omega⟩
        left_inv := fun k => by
          apply Fin.ext
          have h1 : (⟨(σ (sw k.castSucc)).val, by
              have hne : σ (sw k.castSucc) ≠ Fin.last t := by
                intro heq
                have h2 : sw k.castSucc = σ.symm (Fin.last t) := (Equiv.eq_symm_apply σ).mpr heq
                rw [hσ, ← hsw_last] at h2
                exact Fin.castSucc_ne_last k (sw.injective h2)
              have := (σ (sw k.castSucc)).isLt
              have hval : (σ (sw k.castSucc)).val ≠ t := fun hv => hne (Fin.ext hv)
              omega⟩ : Fin t).castSucc = σ (sw k.castSucc) := Fin.ext rfl
          change (sw (σ.symm (⟨(σ (sw k.castSucc)).val, _⟩ : Fin t).castSucc)).val = k.val
          rw [h1, σ.symm_apply_apply, hsw_inv]
          rfl
        right_inv := fun k => by
          apply Fin.ext
          have h1 : (⟨(sw (σ.symm k.castSucc)).val, by
              have hne : sw (σ.symm k.castSucc) ≠ Fin.last t := by
                intro heq
                have h2 : σ.symm k.castSucc = colPred := by
                  have := congrArg sw heq
                  simpa [sw, Equiv.swap_apply_right] using this
                rw [← hσ] at h2
                exact Fin.castSucc_ne_last k (σ.symm.injective h2)
              have := (sw (σ.symm k.castSucc)).isLt
              have hval : (sw (σ.symm k.castSucc)).val ≠ t := fun hv => hne (Fin.ext hv)
              omega⟩ : Fin t).castSucc = sw (σ.symm k.castSucc) := Fin.ext rfl
          change (σ (sw (⟨(sw (σ.symm k.castSucc)).val, _⟩ : Fin t).castSucc)).val = k.val
          rw [h1, hsw_inv, σ.apply_symm_apply]
          rfl }
    rw [Matrix.det_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin (t + 1))) hσ =>
        restrictP σ (Finset.mem_filter.mp hσ).2)
      (fun _ _ => Finset.mem_univ _)
      (fun σ₁ hσ₁ σ₂ hσ₂ heq => by
        have h1 : ∀ k : Fin t, σ₁ (sw k.castSucc) = σ₂ (sw k.castSucc) := by
          intro k
          have hk := congrArg (fun τ : Equiv.Perm (Fin t) => (τ k).val) heq
          exact Fin.ext hk
        have h2 : σ₁ (sw (Fin.last t)) = σ₂ (sw (Fin.last t)) := by
          have hs1 : σ₁.symm (Fin.last t) = colPred := (Finset.mem_filter.mp hσ₁).2
          have hs2 : σ₂.symm (Fin.last t) = colPred := (Finset.mem_filter.mp hσ₂).2
          rw [hsw_last]
          calc σ₁ colPred = σ₁ (σ₁.symm (Fin.last t)) := by rw [hs1]
            _ = Fin.last t := Equiv.apply_symm_apply _ _
            _ = σ₂ (σ₂.symm (Fin.last t)) := (Equiv.apply_symm_apply _ _).symm
            _ = σ₂ colPred := by rw [hs2]
        refine Equiv.ext fun x => ?_
        have hsw_x : σ₁ (sw (sw x)) = σ₂ (sw (sw x)) := by
          by_cases hlast : sw x = Fin.last t
          · rw [hlast]; exact h2
          · let k : Fin t := ⟨(sw x).val, by
              have := (sw x).isLt
              have : (sw x).val ≠ t := fun hv => hlast (Fin.ext hv)
              omega⟩
            have hk : sw x = k.castSucc := Fin.ext rfl
            rw [hk]; exact h1 k
        rwa [hsw_inv] at hsw_x)
      (fun τ _ => by
        refine ⟨liftP τ * sw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hliftP_symm, hliftP_last]
          exact Equiv.swap_apply_right colPred (Fin.last t)
        · ext k
          change (liftP τ (sw (sw k.castSucc))).val = (τ k).val
          rw [hsw_inv, hliftP_cast]
          rfl)
      (fun σ hσ => by
        let τ : Equiv.Perm (Fin t) := restrictP σ (Finset.mem_filter.mp hσ).2
        have hσ_eq : σ = liftP τ * sw := by
          refine Equiv.ext fun i => ?_
          by_cases hi : i = colPred
          · subst hi
            change σ colPred = liftP τ (sw colPred)
            rw [Equiv.swap_apply_left, hliftP_last, ← (Finset.mem_filter.mp hσ).2,
                Equiv.apply_symm_apply]
          · have hne : sw i ≠ Fin.last t := by
              intro hlast
              exact hi (by rw [← hsw_last, ← hlast, hsw_inv])
            let k : Fin t := ⟨(sw i).val, by
              have := (sw i).isLt
              have : (sw i).val ≠ t := fun hv => hne (Fin.ext hv)
              omega⟩
            have hk : sw i = k.castSucc := Fin.ext rfl
            change σ i = liftP τ (sw i)
            rw [hk, hliftP_cast]
            apply Fin.ext
            change (σ i).val = (σ (sw k.castSucc)).val
            rw [← hk, hsw_inv]
        have hsign : (Equiv.Perm.sign σ : ℚ) = - (Equiv.Perm.sign τ : ℚ) := by
          rw [hσ_eq, map_mul, hliftP_sign, hsw_sign]
          simp
        change (Equiv.Perm.sign σ : ℚ) * ∏ k : Fin t, x k ^ (σ.symm k.castSucc).val =
          -(Equiv.Perm.sign τ • ∏ j : Fin t, (Matrix.of fun k j : Fin t =>
              if j.val < t - 1 then x k ^ j.val else x k ^ t) (τ j) j)
        rw [hsign, Units.smul_def, zsmul_eq_mul]
        have hprod_eq : ∏ k : Fin t, x k ^ (σ.symm k.castSucc).val =
            ∏ j : Fin t, (if j.val < t - 1 then x (τ j) ^ j.val else x (τ j) ^ t) := by
          refine Fintype.prod_equiv τ.symm _ _ fun k => ?_
          rw [Equiv.apply_symm_apply]
          have hcol : σ.symm k.castSucc = colEmbed (τ.symm k) := by
            rw [hσ_eq, Equiv.Perm.mul_def, Equiv.symm_trans_apply, hliftP_symm, hliftP_cast]
            change sw.symm (τ.symm k).castSucc = colEmbed (τ.symm k)
            have : sw.symm = sw := Equiv.symm_swap _ _
            rw [this, hsw_cast]
          rw [hcol]
          change x k ^ (if (τ.symm k).val < t - 1 then (τ.symm k).castSucc else Fin.last t).val = _
          split_ifs <;> rfl
        rw [hprod_eq]
        simp only [Matrix.of_apply]
        ring)
  have heq := hcoeff_lhs.symm.trans hcoeff_rhs
  linarith

/-- Product of `j - i` for `0 ≤ i < j < t` equals `∏_{j < t} j!`. -/
lemma prod_sub_Ioi_eq_prod_factorial (t : ℕ) :
    ∏ i : Fin t, ∏ j ∈ Finset.Ioi i, (((j.val : ℚ) - (i.val : ℚ))) =
      ∏ j : Fin t, (j.val.factorial : ℚ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hlast_empty : (Finset.Ioi (Fin.last t)).prod
        (fun j => ((j.val : ℚ) - ((Fin.last t).val : ℚ))) = 1 := by
      have : Finset.Ioi (Fin.last t) = ∅ := by
        ext j; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
        exact Fin.le_last j
      rw [this, Finset.prod_empty]
    rw [hlast_empty, mul_one]
    have hinner : ∀ i : Fin t,
        ∏ j ∈ Finset.Ioi i.castSucc, (((j.val : ℚ) - (i.castSucc.val : ℚ))) =
          ((t : ℚ) - (i.val : ℚ)) *
            ∏ j ∈ Finset.Ioi i, (((j.val : ℚ) - (i.val : ℚ))) := by
      intro i
      have hsplit : Finset.Ioi i.castSucc =
          insert (Fin.last t) ((Finset.Ioi i).map Fin.castSuccEmb) := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro hij
          by_cases hlast : j = Fin.last t
          · exact Or.inl hlast
          · right
            refine ⟨⟨j.val, by
              have := j.isLt; have : j.val ≠ t := fun h => hlast (Fin.ext h); omega⟩,
              hij, Fin.ext rfl⟩
        · rintro (rfl | ⟨k, hk, rfl⟩)
          · exact Fin.castSucc_lt_last i
          · exact hk
      have hnotmem : Fin.last t ∉ (Finset.Ioi i).map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Finset.mem_Ioi, Fin.castSuccEmb_apply, not_exists, not_and]
        intro k _; exact Fin.castSucc_ne_last k
      rw [hsplit, Finset.prod_insert hnotmem, Finset.prod_map]
      simp [Fin.val_last, Fin.val_castSucc]
    simp_rw [hinner]
    rw [Finset.prod_mul_distrib, ih, mul_comm (∏ i : Fin t, ((t : ℚ) - (i.val : ℚ)))]
    congr 1
    have hbij : ∏ i : Fin t, ((t : ℚ) - (i.val : ℚ)) =
        ∏ k ∈ Finset.range t, ((k + 1 : ℕ) : ℚ) := by
      refine Finset.prod_bij (fun (i : Fin t) _ => t - 1 - i.val)
        (fun i _ => Finset.mem_range.mpr (by omega))
        (fun a _ b _ h => Fin.ext (by have := a.isLt; have := b.isLt; omega))
        (fun k hk => ⟨⟨t - 1 - k, by have := Finset.mem_range.mp hk; omega⟩,
          Finset.mem_univ _, by have := Finset.mem_range.mp hk; dsimp; omega⟩)
        (fun i _ => by
          have hi : i.val < t := i.isLt
          have h1 : (t - 1 - i.val) + 1 = t - i.val := by omega
          rw [h1, Nat.cast_sub hi.le])
    rw [hbij, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial, Fin.val_last]

/-- **Step 4**: The final `t × t` matrix `W_t(k, j) = P_{idx(j)}(2k + 1)` with
`idx(j) = j` for `j < t - 1` and `idx(t - 1) = t` satisfies `|det(W_t)| = 2 ^ (t*(t-1)/2)`. -/
lemma abs_det_step4_matrix {t : ℕ} (ht : 1 ≤ t) :
    |(Matrix.of fun k j : Fin t =>
      Polynomial.eval ((2 * k.val + 1 : ℕ) : ℚ)
        (scaledBinomPolyQ 2 (if j.val < t - 1 then j.val else t))).det| =
      (2 : ℚ) ^ (t * (t - 1) / 2) := by
  let idx : Fin t → ℕ := fun j => if j.val < t - 1 then j.val else t
  let x : Fin t → ℚ := fun k => (k.val : ℚ) + (1 / 2 : ℚ)
  let W : Matrix (Fin t) (Fin t) ℚ :=
    Matrix.of fun k j => Polynomial.eval ((2 * k.val + 1 : ℕ) : ℚ) (scaledBinomPolyQ 2 (idx j))
  let F : Matrix (Fin t) (Fin t) ℚ :=
    Matrix.of fun k j => Polynomial.eval (x k) (fallingPolyQ (idx j))
  let diagFac : Fin t → ℚ := fun j => (2 : ℚ) ^ (idx j) / ((idx j).factorial : ℚ)
  have hW_eq : W = F * Matrix.diagonal diagFac := by
    ext k j
    simp only [W, F, Matrix.mul_diagonal, Matrix.of_apply, diagFac]
    unfold scaledBinomPolyQ fallingPolyQ
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_prod]
    have hprod :
        ∏ u ∈ Finset.range (idx j),
          Polynomial.eval ((2 * k.val + 1 : ℕ) : ℚ)
            (Polynomial.X - Polynomial.C ((2 * u : ℕ) : ℚ)) =
        (2 : ℚ) ^ (idx j) *
          ∏ u ∈ Finset.range (idx j),
            Polynomial.eval (x k) (Polynomial.X - Polynomial.C (u : ℚ)) := by
      have hterm : ∀ u ∈ Finset.range (idx j),
          Polynomial.eval ((2 * k.val + 1 : ℕ) : ℚ)
            (Polynomial.X - Polynomial.C ((2 * u : ℕ) : ℚ)) =
          (2 : ℚ) * Polynomial.eval (x k) (Polynomial.X - Polynomial.C (u : ℚ)) := by
        intro u _
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, x]
        push_cast; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hprod]
    ring
  let c : ℚ := - ((t * (t - 1) / 2 : ℕ) : ℚ)
  let V : Matrix (Fin t) (Fin t) ℚ :=
    Matrix.of fun k j =>
      if j.val < t - 1 then (x k) ^ j.val else (x k) ^ t + c * (x k) ^ (t - 1)
  have hdetF_eq_V : F.det = V.det := by
    let q_poly : Fin t → Polynomial ℚ := fun j =>
      if j.val < t - 1 then Polynomial.X ^ j.val
      else Polynomial.X ^ t + Polynomial.C c * Polynomial.X ^ (t - 1)
    have hq_eval : ∀ k j : Fin t, V k j = Polynomial.eval (x k) (q_poly j) := by
      intro k j
      simp only [V, Matrix.of_apply, q_poly]
      split_ifs <;> simp
    have hex : ∀ j : Fin t, ∃ a : Fin j.val → ℚ,
        fallingPolyQ (idx j) =
          q_poly j + ∑ i : Fin j.val, Polynomial.C (a i) * Polynomial.X ^ i.val := by
      intro j
      let diff := fallingPolyQ (idx j) - q_poly j
      have hdiff_deg : diff.degree < (j.val : WithBot ℕ) := by
        by_cases h0 : diff = 0
        · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe j.val
        · rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt]
          by_cases hj : j.val < t - 1
          · have hidx : idx j = j.val := by simp [idx, hj]
            have hq : q_poly j = Polynomial.X ^ j.val := by simp [q_poly, hj]
            have hle : diff.natDegree ≤ j.val := by
              refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
              · rw [hidx, fallingPolyQ_natDegree]
              · rw [hq, Polynomial.natDegree_X_pow]
            have hcj : diff.coeff j.val = 0 := by
              simp only [diff, hidx, hq, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte]
              have hlc := (fallingPolyQ_monic j.val).leadingCoeff
              rw [Polynomial.leadingCoeff, fallingPolyQ_natDegree] at hlc
              rw [hlc, sub_self]
            by_contra hge
            have heq : diff.natDegree = j.val := by omega
            exact h0 (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, heq, hcj]))
          · have hj_eq : j.val = t - 1 := by omega
            have hidx : idx j = t := by simp [idx, hj]
            have hq : q_poly j = Polynomial.X ^ t + Polynomial.C c * Polynomial.X ^ (t - 1) := by
              simp [q_poly, hj]
            have hle : diff.natDegree ≤ t := by
              refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
              · rw [hidx, fallingPolyQ_natDegree]
              · rw [hq]
                refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
                · rw [Polynomial.natDegree_X_pow]
                · exact (Polynomial.natDegree_C_mul_le c _).trans
                    (by rw [Polynomial.natDegree_X_pow]; omega)
            have hct : diff.coeff t = 0 := by
              simp only [diff, hidx, hq, Polynomial.coeff_sub, Polynomial.coeff_add,
                Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_C_mul]
              have hlc := (fallingPolyQ_monic t).leadingCoeff
              rw [Polynomial.leadingCoeff, fallingPolyQ_natDegree] at hlc
              have hne : t ≠ t - 1 := by omega
              simp [hlc, hne]
            have hcpred : diff.coeff (t - 1) = 0 := by
              simp only [diff, hidx, hq, Polynomial.coeff_sub, Polynomial.coeff_add,
                Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
              have hne : t - 1 ≠ t := by omega
              simp only [hne, ↓reduceIte, zero_add, mul_one, fallingPolyQ_coeff_pred ht, c, sub_self]
            by_contra hge
            have hcase : diff.natDegree = t ∨ diff.natDegree = t - 1 := by omega
            rcases hcase with h1 | h2
            · exact h0 (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, h1, hct]))
            · exact h0 (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, h2, hcpred]))
      obtain ⟨a, ha⟩ := poly_eq_sum_of_degree_lt (fun i => Polynomial.X ^ i)
        (fun i => Polynomial.natDegree_X_pow i)
        (fun i => by rw [Polynomial.leadingCoeff_X_pow]; exact one_ne_zero)
        j.val diff hdiff_deg
      refine ⟨a, ?_⟩
      exact eq_add_of_sub_eq' (by simpa [add_comm] using ha)
    choose a ha using hex
    let U : Matrix (Fin t) (Fin t) ℚ := fun i j =>
      if i = j then 1
      else if h : i.val < j.val then a j ⟨i.val, h⟩
      else 0
    have hUtri : U.BlockTriangular id := by
      intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      have hnot : ¬ i.val < j.val := not_lt.mpr (le_of_lt hij)
      simp only [U, hne, ↓reduceIte, hnot, ↓reduceDIte]
    have hUdet : U.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hUtri]
      simp [U]
    have hVU : V * U = F := by
      ext k j
      simp only [Matrix.mul_apply, F, Matrix.of_apply]
      have hpoly := congrArg (Polynomial.eval (x k)) (ha j)
      rw [Polynomial.eval_add, show Polynomial.eval (x k)
          (∑ i : Fin j.val, Polynomial.C (a j i) * Polynomial.X ^ i.val) =
          ∑ i : Fin j.val, a j i * (x k) ^ i.val from by
        change (Polynomial.evalRingHom (x k)) _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp] at hpoly
      rw [hpoly, ← hq_eval k j]
      have hsplit : ∑ i : Fin t, V k i * U i j =
          V k j * U j j +
            ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < j.val), V k i * U i j := by
        have hsub : insert j (Finset.univ.filter (fun i : Fin t => i.val < j.val)) ⊆ Finset.univ :=
          Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_insert (by simp)]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
          have hgt : j < i := lt_of_le_of_ne (not_lt.mp hi.2) (Ne.symm hi.1)
          rw [hUtri hgt, mul_zero]
      rw [hsplit]
      have hUjj : U j j = 1 := by simp [U]
      rw [hUjj, mul_one]
      congr 1
      refine Finset.sum_bij (fun (i : Fin t) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j.val))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val : Fin j.val → ℕ) h))
        (fun r _ => ⟨⟨r.val, lt_trans r.isLt j.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩)
        (fun i hi => ?_)
      have hlt : i.val < j.val := (Finset.mem_filter.mp hi).2
      have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
      have hilt : i.val < t - 1 := by omega
      simp only [V, U, Matrix.of_apply, hilt, hne, hlt, ↓reduceIte, ↓reduceDIte]
      ring
    calc F.det = (V * U).det := by rw [hVU]
      _ = V.det * U.det := Matrix.det_mul V U
      _ = V.det := by rw [hUdet, mul_one]
  let lastJ : Fin t := ⟨t - 1, by omega⟩
  let V₁ : Matrix (Fin t) (Fin t) ℚ :=
    Matrix.of fun k j => if j.val < t - 1 then (x k) ^ j.val else (x k) ^ t
  let V₂ : Matrix (Fin t) (Fin t) ℚ := Matrix.vandermonde x
  have hV_upd : V = V₁.updateCol lastJ (fun k => (x k) ^ t + c * (x k) ^ (t - 1)) := by
    ext k j
    by_cases hj : j = lastJ
    · subst hj
      simp only [V, Matrix.of_apply, Matrix.updateCol_self, lastJ, lt_self_iff_false, ↓reduceIte]
    · have hlt : j.val < t - 1 := by
        have hne : j.val ≠ t - 1 := fun h => hj (Fin.ext h)
        omega
      simp only [V, V₁, Matrix.of_apply, Matrix.updateCol_ne hj, hlt, ↓reduceIte]
  have hV₁_upd : V₁.updateCol lastJ (fun k => (x k) ^ t) = V₁ := by
    ext k j
    by_cases hj : j = lastJ
    · subst hj; simp [V₁, lastJ]
    · simp [Matrix.updateCol_ne hj]
  have hV₂_upd : V₁.updateCol lastJ (fun k => (x k) ^ (t - 1)) = V₂ := by
    ext k j
    by_cases hj : j = lastJ
    · subst hj; simp [V₂, Matrix.vandermonde, lastJ]
    · have hlt : j.val < t - 1 := by
        have hne : j.val ≠ t - 1 := fun h => hj (Fin.ext h)
        omega
      simp [V₁, V₂, Matrix.vandermonde, Matrix.updateCol_ne hj, hlt]
  have hdetV : V.det = ((t : ℚ) / 2) * ∏ j : Fin t, (j.val.factorial : ℚ) := by
    rw [hV_upd]
    have hadd : (fun k => (x k) ^ t + c * (x k) ^ (t - 1)) =
        (fun k => (x k) ^ t) + c • (fun k => (x k) ^ (t - 1)) := by funext k; simp [smul_eq_mul]
    rw [hadd, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, hV₁_upd, hV₂_upd,
        det_vandermonde_shifted ht x, Matrix.det_vandermonde x]
    have hsum_x : ∑ k : Fin t, x k + c = (t : ℚ) / 2 := by
      simp only [x, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, c]
      have hsum_id : ∑ k : Fin t, (k.val : ℚ) = ((t * (t - 1) / 2 : ℕ) : ℚ) := by
        rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun u => u) t, Finset.sum_range_id]
      rw [hsum_id]
      ring
    have hdiff_x : ∀ i : Fin t, ∀ j ∈ Finset.Ioi i, x j - x i = (j.val : ℚ) - (i.val : ℚ) := by
      intro i j _; simp only [x]; ring
    have hprod_x : ∏ i : Fin t, ∏ j ∈ Finset.Ioi i, (x j - x i) =
        ∏ j : Fin t, (j.val.factorial : ℚ) := by
      rw [← prod_sub_Ioi_eq_prod_factorial t]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => hdiff_x i j hj
    calc (∑ k : Fin t, x k) * ∏ i : Fin t, ∏ j ∈ Finset.Ioi i, (x j - x i) +
            c * ∏ i : Fin t, ∏ j ∈ Finset.Ioi i, (x j - x i)
        = (∑ k : Fin t, x k + c) * ∏ i : Fin t, ∏ j ∈ Finset.Ioi i, (x j - x i) := by ring
      _ = ((t : ℚ) / 2) * ∏ j : Fin t, (j.val.factorial : ℚ) := by rw [hsum_x, hprod_x]
  have hdetW : W.det = (2 : ℚ) ^ (t * (t - 1) / 2) := by
    rw [hW_eq, Matrix.det_mul, Matrix.det_diagonal, hdetF_eq_V, hdetV]
    have hsplit_diag : ∏ j : Fin t, diagFac j =
        diagFac lastJ * ∏ j ∈ Finset.univ.erase lastJ, diagFac j :=
      (Finset.mul_prod_erase Finset.univ diagFac (Finset.mem_univ lastJ)).symm
    have hsplit_fac : ∏ j : Fin t, (j.val.factorial : ℚ) =
        ((t - 1).factorial : ℚ) * ∏ j ∈ Finset.univ.erase lastJ, (j.val.factorial : ℚ) :=
      (Finset.mul_prod_erase Finset.univ (fun j : Fin t => (j.val.factorial : ℚ))
        (Finset.mem_univ lastJ)).symm
    have hrest :
        (∏ j ∈ Finset.univ.erase lastJ, (j.val.factorial : ℚ)) *
          (∏ j ∈ Finset.univ.erase lastJ, diagFac j) =
        ∏ j ∈ Finset.univ.erase lastJ, (2 : ℚ) ^ j.val := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ lastJ := (Finset.mem_erase.mp hj).1
      have hlt : j.val < t - 1 := by
        have : j.val ≠ t - 1 := fun h => hne (Fin.ext h)
        omega
      have hidx : idx j = j.val := by simp [idx, hlt]
      simp only [diagFac, hidx]
      have hf : (j.val.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    have hlast_idx : idx lastJ = t := by simp [idx, lastJ]
    have hlast_cancel : ((t : ℚ) / 2) * ((t - 1).factorial : ℚ) * diagFac lastJ =
        (2 : ℚ) ^ (t - 1) := by
      simp only [diagFac, hlast_idx]
      have htfac : (t.factorial : ℚ) = (t : ℚ) * ((t - 1).factorial : ℚ) := by
        have hnat : t.factorial = t * (t - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
        exact_mod_cast hnat
      have htne : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfne : ((t - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2t : (2 : ℚ) ^ t = (2 : ℚ) * (2 : ℚ) ^ (t - 1) := by
        have : t = (t - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [htfac, h2t]
      field_simp
    have hpow_tot : (2 : ℚ) ^ (t - 1) * ∏ j ∈ Finset.univ.erase lastJ, (2 : ℚ) ^ j.val =
        (2 : ℚ) ^ (t * (t - 1) / 2) := by
      have h1 : (2 : ℚ) ^ (t - 1) * ∏ j ∈ Finset.univ.erase lastJ, (2 : ℚ) ^ j.val =
          ∏ j : Fin t, (2 : ℚ) ^ j.val :=
        Finset.mul_prod_erase Finset.univ (fun j : Fin t => (2 : ℚ) ^ j.val)
          (Finset.mem_univ lastJ)
      rw [h1, Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun u => u) t,
          Finset.sum_range_id]
    calc ((t : ℚ) / 2) * (∏ j : Fin t, (j.val.factorial : ℚ)) * (∏ j : Fin t, diagFac j)
        = (((t : ℚ) / 2) * ((t - 1).factorial : ℚ) * diagFac lastJ) *
            ((∏ j ∈ Finset.univ.erase lastJ, (j.val.factorial : ℚ)) *
              (∏ j ∈ Finset.univ.erase lastJ, diagFac j)) := by
            rw [hsplit_fac, hsplit_diag]; ring
      _ = (2 : ℚ) ^ (t - 1) * ∏ j ∈ Finset.univ.erase lastJ, (2 : ℚ) ^ j.val := by
            rw [hlast_cancel, hrest]
      _ = (2 : ℚ) ^ (t * (t - 1) / 2) := hpow_tot
  change |W.det| = _
  rw [hdetW, abs_of_pos (pow_pos (by norm_num : (0 : ℚ) < 2) _)]

end DeterminantHelpers

section BlockReductionSteps

/-- Intermediate `3t × 3t` matrix `M_1(t)` after Step 1 (eliminating `R_3` and `C_C`):
rows are `(R_0, R_1, R_2)` and columns are `(C_A, C_B, C_D)`. Note `M_1(t)` is independent of `m`. -/
def simplexM1 (t : ℕ) : Matrix (Fin (3 * t)) (Fin (3 * t)) ℚ :=
  Matrix.of fun r c =>
    if r.val < t then
      if c.val < t + 1 then ((2 * r.val).choose c.val : ℚ) else 0
    else if r.val < 2 * t then
      if c.val < t + 1 then ((2 * (r.val - t) + 1).choose c.val : ℚ)
      else if c.val < 2 * t + 1 then ((2 * (r.val - t) + 1).choose (c.val - (t + 1)) : ℚ)
      else 0
    else
      if c.val < t + 1 then ((2 * (r.val - 2 * t)).choose c.val : ℚ)
      else if c.val < 2 * t + 1 then 2 * ((2 * (r.val - 2 * t)).choose (c.val - (t + 1)) : ℚ)
      else ((2 * (r.val - 2 * t)).choose (c.val - (2 * t + 1)) : ℚ)

/-- Intermediate `2t × 2t` matrix `M_2(t)` after Step 2 (eliminating `R_0` and `C_B`):
rows are `(R_1, R_2)` and columns are `(C_A, C_D)`. -/
def simplexM2 (t : ℕ) : Matrix (Fin (2 * t)) (Fin (2 * t)) ℚ :=
  Matrix.of fun i j =>
    if i.val < t then
      if j.val < t + 1 then ((2 * i.val + 1).choose j.val : ℚ) else 0
    else
      if j.val < t + 1 then 2 * ((2 * (i.val - t)).choose j.val : ℚ)
      else ((2 * (i.val - t)).choose (j.val - (t + 1)) : ℚ)

/-- **Step 1**: Eliminating `R_3` and `C_C` pulls out `2 ^ ((m - 1) * t + t * (t - 1) / 2)`. -/
lemma abs_det_simplexStep1 {m t : ℕ} (hm : 3 ≤ m) (ht : 1 ≤ t) :
    |((simplexMatrix m t).map (Int.castRingHom ℚ)).det| =
      |(simplexM1 t).det| * (2 : ℚ) ^ ((m - 1) * t + t * (t - 1) / 2) := by
  let MQ : Matrix (Fin (4 * t)) (Fin (4 * t)) ℚ := (simplexMatrix m t).map (Int.castRingHom ℚ)
  let q : ℕ := 2 ^ (m - 2)
  have h2q : (2 * q : ℕ) = 2 ^ (m - 1) := by
    have : m - 1 = (m - 2) + 1 := by omega
    rw [this, pow_succ']
  let eR1 : Fin (3 * t) ⊕ Fin t ≃ Fin (4 * t) :=
    { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun k => ⟨3 * t + k.val, by omega⟩)
      invFun := fun r => if h : r.val < 3 * t then Sum.inl ⟨r.val, h⟩
        else Sum.inr ⟨r.val - 3 * t, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl i => simp [i.isLt]
        | inr k =>
          have hnot : ¬ 3 * t + k.val < 3 * t := by omega
          simp only [Sum.elim_inr, hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun r => by
        by_cases h : r.val < 3 * t
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]
          exact Fin.ext (by dsimp; omega) }
  let eC1 : Fin (3 * t) ⊕ Fin t ≃ Fin (4 * t) :=
    { toFun := Sum.elim
        (fun j => if h : j.val < 2 * t + 1 then ⟨j.val, by omega⟩ else ⟨j.val + t, by omega⟩)
        (fun j => ⟨2 * t + 1 + j.val, by omega⟩)
      invFun := fun c =>
        if h1 : c.val < 2 * t + 1 then Sum.inl ⟨c.val, by omega⟩
        else if h2 : c.val < 3 * t + 1 then Sum.inr ⟨c.val - (2 * t + 1), by omega⟩
        else Sum.inl ⟨c.val - t, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl j =>
          by_cases h : j.val < 2 * t + 1
          · simp only [Sum.elim_inl, h, ↓reduceDIte]
          · have h1 : ¬ j.val + t < 2 * t + 1 := by omega
            have h2 : ¬ j.val + t < 3 * t + 1 := by omega
            simp only [Sum.elim_inl, h, h1, h2, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
        | inr j =>
          have h1 : ¬ 2 * t + 1 + j.val < 2 * t + 1 := by omega
          have h2 : 2 * t + 1 + j.val < 3 * t + 1 := by omega
          simp only [Sum.elim_inr, h1, h2, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun c => by
        by_cases h1 : c.val < 2 * t + 1
        · simp only [h1, ↓reduceDIte, Sum.elim_inl]
        · by_cases h2 : c.val < 3 * t + 1
          · simp only [h1, h2, ↓reduceDIte, Sum.elim_inr]
            exact Fin.ext (by dsimp; omega)
          · have h3 : ¬ c.val - t < 2 * t + 1 := by omega
            simp only [h1, h2, h3, ↓reduceDIte, Sum.elim_inl]
            exact Fin.ext (by dsimp; omega) }
  let M1full : Matrix (Fin (3 * t) ⊕ Fin t) (Fin (3 * t) ⊕ Fin t) ℚ := MQ.submatrix eR1 eC1
  have h11 : M1full.toBlocks₁₁ = simplexM1 t := by
    ext r c
    simp only [Matrix.toBlocks₁₁, M1full, MQ, simplexMatrix, Matrix.submatrix_apply,
      Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom, simplexM1]
    by_cases hr1 : r.val < t
    · have hR : simplexRowTriple m t (eR1 (Sum.inl r)) = (0, 0, 2 * r.val) := by
        simp [eR1, simplexRowTriple, hr1]
      rw [hR]
      simp only [hr1, ↓reduceIte]
      by_cases hc1 : c.val < t + 1
      · have hc2 : c.val < 2 * t + 1 := by omega
        simp only [eC1, Equiv.coe_fn_mk, Sum.elim_inl, hc2, ↓reduceDIte, simplexColEval, hc1,
          ↓reduceIte, Int.cast_natCast]
      · by_cases hc2 : c.val < 2 * t + 1
        · simp only [eC1, Equiv.coe_fn_mk, Sum.elim_inl, hc2, ↓reduceDIte, simplexColEval, hc1,
            ↓reduceIte, Nat.cast_zero, zero_mul, Int.cast_zero]
        · have h1 : ¬ c.val + t < t + 1 := by omega
          have h2 : ¬ c.val + t < 2 * t + 1 := by omega
          have h3 : ¬ c.val + t < 3 * t + 1 := by omega
          have hch0 : Nat.choose 0 2 = 0 := rfl
          simp only [eC1, Equiv.coe_fn_mk, Sum.elim_inl, hc2, ↓reduceDIte, simplexColEval, hc1,
            h1, h2, h3, ↓reduceIte, hch0, Nat.cast_zero, zero_mul, Int.cast_zero]
    · by_cases hr2 : r.val < 2 * t
      · have hR : simplexRowTriple m t (eR1 (Sum.inl r)) =
            (1, 2 * q - 2, 2 * (r.val - t) + 1) := by
          simp [eR1, simplexRowTriple, q, hr1, hr2]
        rw [hR]
        simp only [hr1, hr2, ↓reduceIte]
        by_cases hc1 : c.val < t + 1
        · have hc2 : c.val < 2 * t + 1 := by omega
          simp only [eC1, Equiv.coe_fn_mk, Sum.elim_inl, hc2, ↓reduceDIte, simplexColEval, hc1,
            ↓reduceIte, Int.cast_natCast]
        · by_cases hc2 : c.val < 2 * t + 1
          · simp only [eC1, Equiv.coe_fn_mk, Sum.elim_inl, hc2, ↓reduceDIte, simplexColEval, hc1,
              ↓reduceIte, Nat.cast_one, one_mul, Int.cast_natCast]
          · have h1 : ¬ c.val + t < t + 1 := by omega
            have h2 : ¬ c.val + t < 2 * t + 1 := by omega
            have h3 : ¬ c.val + t < 3 * t + 1 := by omega
            have hch1 : Nat.choose 1 2 = 0 := rfl
            simp only [eC1, Equiv.coe_fn_mk, Sum.elim_inl, hc2, ↓reduceDIte, simplexColEval, hc1,
              h1, h2, h3, ↓reduceIte, hch1, Nat.cast_zero, zero_mul, Int.cast_zero]
      · have hr3 : r.val < 3 * t := r.isLt
        have hR : simplexRowTriple m t (eR1 (Sum.inl r)) =
            (2, 2 * q - 2, 2 * (r.val - 2 * t)) := by
          simp [eR1, simplexRowTriple, q, hr1, hr2, hr3]
        rw [hR]
        simp only [hr1, hr2, ↓reduceIte]
        by_cases hc1 : c.val < t + 1
        · have hc2 : c.val < 2 * t + 1 := by omega
          simp only [eC1, Equiv.coe_fn_mk, Sum.elim_inl, hc2, ↓reduceDIte, simplexColEval, hc1,
            ↓reduceIte, Int.cast_natCast]
        · by_cases hc2 : c.val < 2 * t + 1
          · simp only [eC1, Equiv.coe_fn_mk, Sum.elim_inl, hc2, ↓reduceDIte, simplexColEval, hc1,
              ↓reduceIte, Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
          · have h1 : ¬ c.val + t < t + 1 := by omega
            have h2 : ¬ c.val + t < 2 * t + 1 := by omega
            have h3 : ¬ c.val + t < 3 * t + 1 := by omega
            have hsub : c.val + t - (3 * t + 1) = c.val - (2 * t + 1) := by omega
            have hch : Nat.choose 2 2 = 1 := rfl
            simp only [eC1, Equiv.coe_fn_mk, Sum.elim_inl, hc2, ↓reduceDIte, simplexColEval, hc1,
              h1, h2, h3, hsub, hch, ↓reduceIte, Nat.cast_one, one_mul, Int.cast_natCast]
  let S1 : Matrix (Fin t) (Fin (3 * t)) ℚ :=
    Matrix.of fun k i => if i.val = k.val then 1 else 0
  let E1 : Matrix (Fin (3 * t) ⊕ Fin t) (Fin (3 * t) ⊕ Fin t) ℚ :=
    Matrix.fromBlocks 1 0 (-S1) 1
  have hE1_det : E1.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hstep1_blocks : E1 * M1full =
      Matrix.fromBlocks (simplexM1 t) M1full.toBlocks₁₂ 0 (((2 : ℚ) ^ (m - 1)) • evenBinomMat t) := by
    have hM1full : M1full = Matrix.fromBlocks M1full.toBlocks₁₁ M1full.toBlocks₁₂
        M1full.toBlocks₂₁ M1full.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks M1full).symm
    rw [hM1full]
    simp only [E1, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero,
      Matrix.neg_mul, h11]
    congr 1
    · ext k j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, S1, Matrix.of_apply,
        Matrix.toBlocks₂₁, M1full, MQ, simplexMatrix, Matrix.submatrix_apply, Matrix.map_apply,
        Int.coe_castRingHom, Matrix.zero_apply, simplexM1]
      rw [Finset.sum_eq_single (⟨k.val, by omega⟩ : Fin (3 * t))]
      · have hk : k.val < t := k.isLt
        have hR3 : simplexRowTriple m t (eR1 (Sum.inr k)) = (0, 2 * q, 2 * k.val) := by
          have h1 : ¬ 3 * t + k.val < t := by omega
          have h2 : ¬ 3 * t + k.val < 2 * t := by omega
          have h3 : ¬ 3 * t + k.val < 3 * t := by omega
          simp [eR1, simplexRowTriple, q, h1, h2, h3]
        rw [hR3]
        simp only [↓reduceIte, one_mul, hk]
        by_cases hj1 : j.val < t + 1
        · have hj2 : j.val < 2 * t + 1 := by omega
          simp only [eC1, Equiv.coe_fn_mk, Sum.elim_inl, hj2, ↓reduceDIte, simplexColEval, hj1,
            ↓reduceIte, Int.cast_natCast, neg_add_cancel]
        · by_cases hj2 : j.val < 2 * t + 1
          · simp only [eC1, Equiv.coe_fn_mk, Sum.elim_inl, hj2, ↓reduceDIte, simplexColEval, hj1,
              ↓reduceIte, Nat.cast_zero, zero_mul, Int.cast_zero, neg_zero, add_zero]
          · have h1 : ¬ j.val + t < t + 1 := by omega
            have h2 : ¬ j.val + t < 2 * t + 1 := by omega
            have h3 : ¬ j.val + t < 3 * t + 1 := by omega
            have hch0 : Nat.choose 0 2 = 0 := rfl
            simp only [eC1, Equiv.coe_fn_mk, Sum.elim_inl, hj2, ↓reduceDIte, simplexColEval, hj1,
              h1, h2, h3, ↓reduceIte, hch0, Nat.cast_zero, zero_mul, Int.cast_zero, neg_zero,
              add_zero]
      · intro i _ hne
        have hv : i.val ≠ k.val := fun h => hne (Fin.ext h)
        simp [hv]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · ext k j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, S1, Matrix.of_apply,
        Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, M1full, MQ, simplexMatrix, Matrix.submatrix_apply,
        Matrix.map_apply, Int.coe_castRingHom, Matrix.smul_apply, smul_eq_mul, evenBinomMat]
      rw [Finset.sum_eq_single (⟨k.val, by omega⟩ : Fin (3 * t))]
      · have hR0 : simplexRowTriple m t (eR1 (Sum.inl ⟨k.val, by omega⟩)) = (0, 0, 2 * k.val) := by
          simp [eR1, simplexRowTriple, k.isLt]
        have hR3 : simplexRowTriple m t (eR1 (Sum.inr k)) = (0, 2 * q, 2 * k.val) := by
          have h1 : ¬ 3 * t + k.val < t := by omega
          have h2 : ¬ 3 * t + k.val < 2 * t := by omega
          have h3 : ¬ 3 * t + k.val < 3 * t := by omega
          simp [eR1, simplexRowTriple, q, h1, h2, h3]
        rw [hR0, hR3]
        have h1 : ¬ 2 * t + 1 + j.val < t + 1 := by omega
        have h2 : ¬ 2 * t + 1 + j.val < 2 * t + 1 := by omega
        have h3 : 2 * t + 1 + j.val < 3 * t + 1 := by omega
        have hsub : 2 * t + 1 + j.val - (2 * t + 1) = j.val := by omega
        simp only [↓reduceIte, one_mul, eC1, Equiv.coe_fn_mk, Sum.elim_inr, simplexColEval,
          h1, h2, h3, hsub, Nat.cast_zero, zero_mul, Int.cast_zero, neg_zero, zero_add,
          Int.cast_mul, Int.cast_natCast]
        have h2qQ : ((2 * q : ℕ) : ℚ) = (2 : ℚ) ^ (m - 1) := by exact_mod_cast h2q
        rw [h2qQ]
      · intro i _ hne
        have hv : i.val ≠ k.val := fun h => hne (Fin.ext h)
        simp [hv]
      · intro h; exact (h (Finset.mem_univ _)).elim
  change |MQ.det| = _
  rw [← abs_det_submatrix_equiv MQ eR1 eC1]
  change |M1full.det| = _
  have hmul_det : M1full.det = (E1 * M1full).det := by
    rw [Matrix.det_mul, hE1_det, one_mul]
  rw [hmul_det, hstep1_blocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul,
      Fintype.card_fin, det_evenBinomMat ht, abs_mul,
      abs_of_pos (mul_pos (pow_pos (pow_pos (by norm_num : (0 : ℚ) < 2) _) _)
        (pow_pos (by norm_num : (0 : ℚ) < 2) _)),
      ← pow_mul, ← pow_add]

/-- **Step 2**: Eliminating `R_0` and `C_B` pulls out `2 ^ (t * (t - 1) / 2)`. -/
lemma abs_det_simplexStep2 {t : ℕ} (ht : 1 ≤ t) :
    |(simplexM1 t).det| = (2 : ℚ) ^ (t * (t - 1) / 2) * |(simplexM2 t).det| := by
  let eR2 : Fin t ⊕ Fin (2 * t) ≃ Fin (3 * t) :=
    { toFun := Sum.elim (fun k => ⟨k.val, by omega⟩) (fun i => ⟨t + i.val, by omega⟩)
      invFun := fun r => if h : r.val < t then Sum.inl ⟨r.val, h⟩
        else Sum.inr ⟨r.val - t, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl k => simp [k.isLt]
        | inr i =>
          have hnot : ¬ t + i.val < t := by omega
          simp only [Sum.elim_inr, hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun r => by
        by_cases h : r.val < t
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]
          exact Fin.ext (by dsimp; omega) }
  let eC2 : Fin t ⊕ Fin (2 * t) ≃ Fin (3 * t) :=
    { toFun := Sum.elim
        (fun j => ⟨t + 1 + j.val, by omega⟩)
        (fun j => if h : j.val < t + 1 then ⟨j.val, by omega⟩ else ⟨j.val + t, by omega⟩)
      invFun := fun c =>
        if h1 : c.val < t + 1 then Sum.inr ⟨c.val, by omega⟩
        else if h2 : c.val < 2 * t + 1 then Sum.inl ⟨c.val - (t + 1), by omega⟩
        else Sum.inr ⟨c.val - t, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl j =>
          have h1 : ¬ t + 1 + j.val < t + 1 := by omega
          have h2 : t + 1 + j.val < 2 * t + 1 := by omega
          simp only [Sum.elim_inl, h1, h2, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        | inr j =>
          by_cases h : j.val < t + 1
          · simp only [Sum.elim_inr, h, ↓reduceDIte]
          · have h1 : ¬ j.val + t < t + 1 := by omega
            have h2 : ¬ j.val + t < 2 * t + 1 := by omega
            simp only [Sum.elim_inr, h, h1, h2, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun c => by
        by_cases h1 : c.val < t + 1
        · simp only [h1, ↓reduceDIte, Sum.elim_inr]
        · by_cases h2 : c.val < 2 * t + 1
          · simp only [h1, h2, ↓reduceDIte, Sum.elim_inl]
            exact Fin.ext (by dsimp; omega)
          · have h3 : ¬ c.val - t < t + 1 := by omega
            simp only [h1, h2, h3, ↓reduceDIte, Sum.elim_inr]
            exact Fin.ext (by dsimp; omega) }
  let M2full : Matrix (Fin t ⊕ Fin (2 * t)) (Fin t ⊕ Fin (2 * t)) ℚ :=
    (simplexM1 t).submatrix eR2 eC2
  let K2 : Matrix (Fin (2 * t)) (Fin t) ℚ := Matrix.of fun i j => if i.val = j.val then 1 else 0
  let S2 : Matrix (Fin (2 * t)) (Fin t) ℚ := Matrix.of fun i k => if i.val = t + k.val then 1 else 0
  let U2 : Matrix (Fin t ⊕ Fin (2 * t)) (Fin t ⊕ Fin (2 * t)) ℚ := Matrix.fromBlocks 1 0 (-K2) 1
  let L2 : Matrix (Fin t ⊕ Fin (2 * t)) (Fin t ⊕ Fin (2 * t)) ℚ := Matrix.fromBlocks 1 0 S2 1
  have hU2_det : U2.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hL2_det : L2.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have h11 : M2full.toBlocks₁₁ = 0 := by
    ext k j
    have hc : ¬ t + 1 + j.val < t + 1 := by omega
    simp only [Matrix.toBlocks₁₁, M2full, simplexM1, Matrix.submatrix_apply, Matrix.of_apply,
      eR2, eC2, Equiv.coe_fn_mk, Sum.elim_inl, k.isLt, hc, ↓reduceIte, Matrix.zero_apply]
  have h12 : M2full.toBlocks₁₂ =
      Matrix.of fun (k : Fin t) (j : Fin (2 * t)) =>
        if j.val < t + 1 then ((2 * k.val).choose j.val : ℚ) else 0 := by
    ext k j
    by_cases hj : j.val < t + 1
    · simp only [Matrix.toBlocks₁₂, M2full, simplexM1, Matrix.submatrix_apply, Matrix.of_apply,
        eR2, eC2, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, k.isLt, hj, ↓reduceIte, ↓reduceDIte]
    · have h1 : ¬ j.val + t < t + 1 := by omega
      simp only [Matrix.toBlocks₁₂, M2full, simplexM1, Matrix.submatrix_apply, Matrix.of_apply,
        eR2, eC2, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, k.isLt, hj, h1, ↓reduceIte,
        ↓reduceDIte]
  have h21 : M2full.toBlocks₂₁ =
      Matrix.of fun (i : Fin (2 * t)) (j : Fin t) =>
        if i.val < t then ((2 * i.val + 1).choose j.val : ℚ)
        else 2 * ((2 * (i.val - t)).choose j.val : ℚ) := by
    ext i j
    have hnot : ¬ t + i.val < t := by omega
    have hc1 : ¬ t + 1 + j.val < t + 1 := by omega
    have hc2 : t + 1 + j.val < 2 * t + 1 := by omega
    have hsubc : t + 1 + j.val - (t + 1) = j.val := by omega
    by_cases hi : i.val < t
    · have h2 : t + i.val < 2 * t := by omega
      have hsub : t + i.val - t = i.val := by omega
      simp only [Matrix.toBlocks₂₁, M2full, simplexM1, Matrix.submatrix_apply, Matrix.of_apply,
        eR2, eC2, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hnot, hi, h2, hsub, hc1, hc2,
        hsubc, ↓reduceIte]
    · have h2 : ¬ t + i.val < 2 * t := by omega
      have hsub : t + i.val - 2 * t = i.val - t := by omega
      simp only [Matrix.toBlocks₂₁, M2full, simplexM1, Matrix.submatrix_apply, Matrix.of_apply,
        eR2, eC2, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hnot, hi, h2, hsub, hc1, hc2,
        hsubc, ↓reduceIte]
  have h22 : M2full.toBlocks₂₂ =
      Matrix.of fun (i : Fin (2 * t)) (j : Fin (2 * t)) =>
        if i.val < t then
          if j.val < t + 1 then ((2 * i.val + 1).choose j.val : ℚ) else 0
        else
          if j.val < t + 1 then ((2 * (i.val - t)).choose j.val : ℚ)
          else ((2 * (i.val - t)).choose (j.val - (t + 1)) : ℚ) := by
    ext i j
    have hnot : ¬ t + i.val < t := by omega
    by_cases hi : i.val < t
    · have h2 : t + i.val < 2 * t := by omega
      have hsub : t + i.val - t = i.val := by omega
      by_cases hj : j.val < t + 1
      · simp only [Matrix.toBlocks₂₂, M2full, simplexM1, Matrix.submatrix_apply, Matrix.of_apply,
          eR2, eC2, Equiv.coe_fn_mk, Sum.elim_inr, hnot, hi, h2, hsub, hj, ↓reduceIte, ↓reduceDIte]
      · have hc1 : ¬ j.val + t < t + 1 := by omega
        have hc2 : ¬ j.val + t < 2 * t + 1 := by omega
        simp only [Matrix.toBlocks₂₂, M2full, simplexM1, Matrix.submatrix_apply, Matrix.of_apply,
          eR2, eC2, Equiv.coe_fn_mk, Sum.elim_inr, hnot, hi, h2, hj, hc1, hc2, ↓reduceIte,
          ↓reduceDIte]
    · have h2 : ¬ t + i.val < 2 * t := by omega
      have hsub : t + i.val - 2 * t = i.val - t := by omega
      by_cases hj : j.val < t + 1
      · simp only [Matrix.toBlocks₂₂, M2full, simplexM1, Matrix.submatrix_apply, Matrix.of_apply,
          eR2, eC2, Equiv.coe_fn_mk, Sum.elim_inr, hnot, hi, h2, hsub, hj, ↓reduceIte, ↓reduceDIte]
      · have hc1 : ¬ j.val + t < t + 1 := by omega
        have hc2 : ¬ j.val + t < 2 * t + 1 := by omega
        have hsubc : j.val + t - (2 * t + 1) = j.val - (t + 1) := by omega
        simp only [Matrix.toBlocks₂₂, M2full, simplexM1, Matrix.submatrix_apply, Matrix.of_apply,
          eR2, eC2, Equiv.coe_fn_mk, Sum.elim_inr, hnot, hi, h2, hsub, hj, hc1, hc2, hsubc,
          ↓reduceIte, ↓reduceDIte]
  have hblocks : L2 * (M2full * U2) =
      Matrix.fromBlocks (-evenBinomMat t) M2full.toBlocks₁₂ 0 (simplexM2 t) := by
    have hM2full : M2full = Matrix.fromBlocks M2full.toBlocks₁₁ M2full.toBlocks₁₂
        M2full.toBlocks₂₁ M2full.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks M2full).symm
    rw [hM2full]
    simp only [L2, U2, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg]
    congr 1
    · rw [h11, zero_add, h12]
      ext k j
      simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply, K2, evenBinomMat]
      rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin (2 * t))]
      · have hlt : j.val < t + 1 := by omega
        simp only [hlt, ↓reduceIte, mul_one]
      · intro x _ hne; have hv : x.val ≠ j.val := fun h => hne (Fin.ext h); simp [hv]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [h11, zero_add, h12, h21, h22]
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply,
        S2, K2, Matrix.zero_apply]
      have h12K : ∀ k : Fin t,
          ∑ x : Fin (2 * t),
            (if x.val < t + 1 then ((2 * k.val).choose x.val : ℚ) else 0) *
              (if x.val = j.val then (1 : ℚ) else 0) = ((2 * k.val).choose j.val : ℚ) := by
        intro k
        rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin (2 * t))]
        · have hlt : j.val < t + 1 := by omega
          simp only [hlt, ↓reduceIte, mul_one]
        · intro x _ hne; have hv : x.val ≠ j.val := fun h => hne (Fin.ext h); simp [hv]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h22K :
          ∑ x : Fin (2 * t),
            (if i.val < t then
              if x.val < t + 1 then ((2 * i.val + 1).choose x.val : ℚ) else 0
            else
              if x.val < t + 1 then ((2 * (i.val - t)).choose x.val : ℚ)
              else ((2 * (i.val - t)).choose (x.val - (t + 1)) : ℚ)) *
              (if x.val = j.val then (1 : ℚ) else 0) =
            if i.val < t then ((2 * i.val + 1).choose j.val : ℚ)
            else ((2 * (i.val - t)).choose j.val : ℚ) := by
        rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin (2 * t))]
        · have hlt : j.val < t + 1 := by omega
          simp only [hlt, ↓reduceIte, mul_one]
        · intro x _ hne; have hv : x.val ≠ j.val := fun h => hne (Fin.ext h); simp [hv]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [h12K]
      rw [h22K]
      by_cases hi : i.val < t
      · simp only [hi, ↓reduceIte]
        have hS0 : ∑ k : Fin t, (if i.val = t + k.val then (1 : ℚ) else 0) *
            (- ((2 * k.val).choose j.val : ℚ)) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            have hne : i.val ≠ t + k.val := by omega
            simp [hne]
        rw [hS0]; ring
      · simp only [hi, ↓reduceIte]
        have hS : ∑ k : Fin t, (if i.val = t + k.val then (1 : ℚ) else 0) *
            (- ((2 * k.val).choose j.val : ℚ)) = - ((2 * (i.val - t)).choose j.val : ℚ) := by
          rw [Finset.sum_eq_single (⟨i.val - t, by omega⟩ : Fin t)]
          · split_ifs with heq
            · exact one_mul _
            · exfalso; exact heq (by dsimp; omega)
          · intro k _ hne
            have hne' : i.val ≠ t + k.val := fun h => hne (Fin.ext (by dsimp; omega))
            simp [hne']
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hS]; ring
    · rw [h12, h22]
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, S2, simplexM2]
      by_cases hi : i.val < t
      · simp only [hi, ↓reduceIte]
        have hS0 : ∑ k : Fin t, (if i.val = t + k.val then (1 : ℚ) else 0) *
            (if j.val < t + 1 then ((2 * k.val).choose j.val : ℚ) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            have hne : i.val ≠ t + k.val := by omega
            simp [hne]
        rw [hS0, zero_add]
      · simp only [hi, ↓reduceIte]
        have hS : ∑ k : Fin t, (if i.val = t + k.val then (1 : ℚ) else 0) *
            (if j.val < t + 1 then ((2 * k.val).choose j.val : ℚ) else 0) =
            if j.val < t + 1 then ((2 * (i.val - t)).choose j.val : ℚ) else 0 := by
          rw [Finset.sum_eq_single (⟨i.val - t, by omega⟩ : Fin t)]
          · have htrue : i.val = t + (⟨i.val - t, by omega⟩ : Fin t).val := by dsimp; omega
            rw [ite_eq_left_iff.mpr (fun h => (h htrue).elim), one_mul]
          · intro k _ hne
            have hne' : i.val ≠ t + k.val := fun h => hne (Fin.ext (by dsimp; omega))
            simp [hne']
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hS]
        split_ifs <;> ring
  rw [← abs_det_submatrix_equiv (simplexM1 t) eR2 eC2]
  change |M2full.det| = _
  have hmul_det : M2full.det = (L2 * (M2full * U2)).det := by
    rw [Matrix.det_mul, Matrix.det_mul, hL2_det, hU2_det, one_mul, mul_one]
  rw [hmul_det, hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg,
      det_evenBinomMat ht, abs_mul, abs_mul]
  have hneg1 : |((-1 : ℚ) ^ Fintype.card (Fin t))| = 1 := by
    rcases neg_one_pow_eq_or ℚ (Fintype.card (Fin t)) with h | h <;> rw [h] <;> norm_num
  rw [hneg1, one_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℚ) < 2) _)]

/-- **Steps 3 & 4**: Basis change to `P_j(y) = scaledBinomPolyQ 2 j`, elimination of `R_2, C_D`,
and evaluation of the remaining `t × t` Vandermonde block yield
`|det(M_2(t))| = 2 ^ (t*(t-1)/2) * 2 ^ (t*(t-1)/2 + 1)`. -/
lemma abs_det_simplexStep34 {t : ℕ} (ht : 1 ≤ t) :
    |(simplexM2 t).det| = (2 : ℚ) ^ (t * (t - 1) / 2) * (2 : ℚ) ^ (t * (t - 1) / 2 + 1) := by
  obtain ⟨UA, _, _, hUAdet, hUAeq⟩ := exists_unitriangular_poly_basis binomPolyQ (scaledBinomPolyQ 2)
    binomPolyQ_natDegree (scaledBinomPolyQ_natDegree 2)
    (fun j => by rw [binomPolyQ_leadingCoeff, scaledBinomPolyQ_leadingCoeff])
    (fun j => by rw [binomPolyQ_leadingCoeff]; exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
    (t + 1)
  obtain ⟨UD, _, _, hUDet, hUDeq⟩ := exists_unitriangular_poly_basis binomPolyQ (scaledBinomPolyQ 2)
    binomPolyQ_natDegree (scaledBinomPolyQ_natDegree 2)
    (fun j => by rw [binomPolyQ_leadingCoeff, scaledBinomPolyQ_leadingCoeff])
    (fun j => by rw [binomPolyQ_leadingCoeff]; exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
    (t - 1)
  let eColAD : Fin (t + 1) ⊕ Fin (t - 1) ≃ Fin (2 * t) :=
    { toFun := Sum.elim (fun j => ⟨j.val, by omega⟩) (fun j => ⟨t + 1 + j.val, by omega⟩)
      invFun := fun j => if h : j.val < t + 1 then Sum.inl ⟨j.val, h⟩
        else Sum.inr ⟨j.val - (t + 1), by omega⟩
      left_inv := fun x => by
        cases x with
        | inl j => simp only [Sum.elim_inl, j.isLt, ↓reduceDIte]
        | inr j =>
          have hnot : ¬ t + 1 + j.val < t + 1 := by omega
          simp only [Sum.elim_inr, hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun j => by
        by_cases h : j.val < t + 1
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]
          exact Fin.ext (by dsimp; omega) }
  let U_basis : Matrix (Fin (2 * t)) (Fin (2 * t)) ℚ :=
    (Matrix.fromBlocks UA 0 0 UD).submatrix eColAD.symm eColAD.symm
  have hU_basis_det : U_basis.det = 1 := by
    change (Matrix.reindex eColAD eColAD (Matrix.fromBlocks UA 0 0 UD)).det = 1
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, hUAdet, hUDet, mul_one]
  let K3 : Matrix (Fin (t - 1)) (Fin (t + 1)) ℚ :=
    Matrix.of fun i j => if i.val = j.val then 2 else 0
  let U3 : Matrix (Fin (2 * t)) (Fin (2 * t)) ℚ :=
    (Matrix.fromBlocks 1 0 (-K3) 1).submatrix eColAD.symm eColAD.symm
  have hU3_det : U3.det = 1 := by
    change (Matrix.reindex eColAD eColAD (Matrix.fromBlocks 1 0 (-K3) 1)).det = 1
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  let eR3 : Fin t ⊕ Fin t ≃ Fin (2 * t) :=
    { toFun := Sum.elim (fun k => ⟨k.val, by omega⟩) (fun k => ⟨t + k.val, by omega⟩)
      invFun := fun i => if h : i.val < t then Sum.inl ⟨i.val, h⟩
        else Sum.inr ⟨i.val - t, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl k => simp [k.isLt]
        | inr k =>
          have hnot : ¬ t + k.val < t := by omega
          simp only [Sum.elim_inr, hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun i => by
        by_cases h : i.val < t
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]
          exact Fin.ext (by dsimp; omega) }
  let eC3 : Fin t ⊕ Fin t ≃ Fin (2 * t) :=
    { toFun := Sum.elim
        (fun j => if h : j.val < t - 1 then ⟨j.val, by omega⟩ else ⟨t, by omega⟩)
        (fun j => if h : j.val < t - 1 then ⟨t + 1 + j.val, by omega⟩ else ⟨t - 1, by omega⟩)
      invFun := fun c =>
        if h1 : c.val < t - 1 then Sum.inl ⟨c.val, by omega⟩
        else if h2 : c.val = t - 1 then Sum.inr ⟨t - 1, by omega⟩
        else if h3 : c.val = t then Sum.inl ⟨t - 1, by omega⟩
        else Sum.inr ⟨c.val - (t + 1), by omega⟩
      left_inv := fun x => by
        cases x with
        | inl j =>
          by_cases h : j.val < t - 1
          · simp [h]
          · have h1 : ¬ t < t - 1 := by omega
            have h2 : t ≠ t - 1 := by omega
            simp only [Sum.elim_inl, h, ↓reduceDIte, h1, h2]
            congr 1; exact Fin.ext (by dsimp; omega)
        | inr j =>
          by_cases h : j.val < t - 1
          · have h1 : ¬ t + 1 + j.val < t - 1 := by omega
            have h2 : t + 1 + j.val ≠ t - 1 := by omega
            have h3 : t + 1 + j.val ≠ t := by omega
            simp only [Sum.elim_inr, h, ↓reduceDIte, h1, h2, h3]
            congr 1; exact Fin.ext (by dsimp; omega)
          · have h1 : ¬ t - 1 < t - 1 := by omega
            simp only [Sum.elim_inr, h, ↓reduceDIte, h1]
            congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun c => by
        by_cases h1 : c.val < t - 1
        · simp [h1]
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : c.val = t - 1
          · have hnot : ¬ t - 1 < t - 1 := by omega
            simp only [h2, ↓reduceDIte, Sum.elim_inr, hnot]
            exact Fin.ext (by dsimp; omega)
          · simp only [h2, ↓reduceDIte]
            by_cases h3 : c.val = t
            · have hnot : ¬ t - 1 < t - 1 := by omega
              simp only [h3, ↓reduceDIte, Sum.elim_inl, hnot]
              exact Fin.ext (by dsimp; omega)
            · have hlt : c.val - (t + 1) < t - 1 := by omega
              simp only [h3, ↓reduceDIte, Sum.elim_inr, hlt]
              exact Fin.ext (by dsimp; omega) }
  have hM2_P : ∀ i j : Fin (2 * t),
      (simplexM2 t * U_basis) i j =
        if i.val < t then
          if j.val < t + 1 then
            Polynomial.eval ((2 * i.val + 1 : ℕ) : ℚ) (scaledBinomPolyQ 2 j.val)
          else 0
        else
          if j.val < t + 1 then
            2 * Polynomial.eval ((2 * (i.val - t) : ℕ) : ℚ) (scaledBinomPolyQ 2 j.val)
          else
            Polynomial.eval ((2 * (i.val - t) : ℕ) : ℚ) (scaledBinomPolyQ 2 (j.val - (t + 1))) := by
    intro i j
    rw [Matrix.mul_apply]
    rw [← Fintype.sum_equiv eColAD
      (fun x => simplexM2 t i (eColAD x) * U_basis (eColAD x) j)
      (fun x => simplexM2 t i x * U_basis x j) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    simp only [U_basis, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    by_cases hj : j.val < t + 1
    · have hej : eColAD.symm j = Sum.inl ⟨j.val, hj⟩ := by
        simp only [eColAD, Equiv.coe_fn_symm_mk, hj, ↓reduceDIte]
      rw [hej]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero, hj, ↓reduceIte]
      by_cases hi : i.val < t
      · simp only [hi, ↓reduceIte]
        have hterm : ∀ x : Fin (t + 1),
            simplexM2 t i (eColAD (Sum.inl x)) * UA x ⟨j.val, hj⟩ =
              Polynomial.eval ((2 * i.val + 1 : ℕ) : ℚ) (binomPolyQ x.val) * UA x ⟨j.val, hj⟩ := by
          intro x
          simp only [simplexM2, eColAD, Equiv.coe_fn_mk, Sum.elim_inl, Matrix.of_apply, hi, x.isLt,
            ↓reduceIte, eval_binomPolyQ_nat]
        simp_rw [hterm]
        exact hUAeq ((2 * i.val + 1 : ℕ) : ℚ) ⟨j.val, hj⟩
      · simp only [hi, ↓reduceIte]
        have hterm : ∀ x : Fin (t + 1),
            simplexM2 t i (eColAD (Sum.inl x)) * UA x ⟨j.val, hj⟩ =
              2 * (Polynomial.eval ((2 * (i.val - t) : ℕ) : ℚ) (binomPolyQ x.val) *
                UA x ⟨j.val, hj⟩) := by
          intro x
          simp only [simplexM2, eColAD, Equiv.coe_fn_mk, Sum.elim_inl, Matrix.of_apply, hi, x.isLt,
            ↓reduceIte, eval_binomPolyQ_nat]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        rw [hUAeq ((2 * (i.val - t) : ℕ) : ℚ) ⟨j.val, hj⟩]
    · have hej : eColAD.symm j = Sum.inr ⟨j.val - (t + 1), by omega⟩ := by
        simp only [eColAD, Equiv.coe_fn_symm_mk, hj, ↓reduceDIte]
      rw [hej]
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        mul_zero, Finset.sum_const_zero, zero_add, hj, ↓reduceIte]
      by_cases hi : i.val < t
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hnot : ¬ t + 1 + x.val < t + 1 := by omega
        simp only [simplexM2, eColAD, Equiv.coe_fn_mk, Sum.elim_inr, Matrix.of_apply, hi, hnot,
          ↓reduceIte, zero_mul]
      · simp only [hi, ↓reduceIte]
        have hterm : ∀ x : Fin (t - 1),
            simplexM2 t i (eColAD (Sum.inr x)) * UD x ⟨j.val - (t + 1), by omega⟩ =
              Polynomial.eval ((2 * (i.val - t) : ℕ) : ℚ) (binomPolyQ x.val) *
                UD x ⟨j.val - (t + 1), by omega⟩ := by
          intro x
          have hnot : ¬ t + 1 + x.val < t + 1 := by omega
          have hsub : t + 1 + x.val - (t + 1) = x.val := by omega
          simp only [simplexM2, eColAD, Equiv.coe_fn_mk, Sum.elim_inr, Matrix.of_apply, hi, hnot,
            hsub, ↓reduceIte, eval_binomPolyQ_nat]
        simp_rw [hterm]
        exact hUDeq ((2 * (i.val - t) : ℕ) : ℚ) ⟨j.val - (t + 1), by omega⟩
  let M3 : Matrix (Fin t ⊕ Fin t) (Fin t ⊕ Fin t) ℚ :=
    ((simplexM2 t * U_basis) * U3).submatrix eR3 eC3
  let W : Matrix (Fin t) (Fin t) ℚ :=
    Matrix.of fun k j =>
      Polynomial.eval ((2 * k.val + 1 : ℕ) : ℚ)
        (scaledBinomPolyQ 2 (if j.val < t - 1 then j.val else t))
  let L3 : Matrix (Fin t) (Fin t) ℚ :=
    Matrix.of fun k j =>
      (if j.val < t - 1 then (1 : ℚ) else 2) * ((2 : ℚ) ^ j.val * (k.val.choose j.val : ℚ))
  have hM3_entry : ∀ i c : Fin (2 * t),
      ((simplexM2 t * U_basis) * U3) i c =
        (simplexM2 t * U_basis) i c -
          if hc : c.val < t - 1 then
            2 * (simplexM2 t * U_basis) i ⟨t + 1 + c.val, by omega⟩
          else 0 := by
    intro i c
    rw [Matrix.mul_apply]
    rw [← Fintype.sum_equiv eColAD
      (fun x => (simplexM2 t * U_basis) i (eColAD x) * U3 (eColAD x) c)
      (fun x => (simplexM2 t * U_basis) i x * U3 x c) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    simp only [U3, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    by_cases hc : c.val < t + 1
    · have hec : eColAD.symm c = Sum.inl ⟨c.val, hc⟩ := by
        simp only [eColAD, Equiv.coe_fn_symm_mk, hc, ↓reduceDIte]
      rw [hec]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.one_apply,
        Matrix.neg_apply, K3, Matrix.of_apply]
      have h1 : ∑ x : Fin (t + 1), (simplexM2 t * U_basis) i (eColAD (Sum.inl x)) *
          (if x = ⟨c.val, hc⟩ then (1 : ℚ) else 0) = (simplexM2 t * U_basis) i c := by
        rw [Finset.sum_eq_single (⟨c.val, hc⟩ : Fin (t + 1))]
        · simp only [↓reduceIte, mul_one]; rfl
        · intro x _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1]
      by_cases hlt : c.val < t - 1
      · simp only [hlt, ↓reduceDIte]
        have h2 : ∑ x : Fin (t - 1), (simplexM2 t * U_basis) i (eColAD (Sum.inr x)) *
            (-(if x.val = c.val then (2 : ℚ) else 0)) =
            - (2 * (simplexM2 t * U_basis) i ⟨t + 1 + c.val, by omega⟩) := by
          rw [Finset.sum_eq_single (⟨c.val, hlt⟩ : Fin (t - 1))]
          · simp only [↓reduceIte]
            have he : eColAD (Sum.inr (⟨c.val, hlt⟩ : Fin (t - 1))) = ⟨t + 1 + c.val, by omega⟩ := rfl
            rw [he]; ring
          · intro x _ hne; have hv : x.val ≠ c.val := fun h => hne (Fin.ext h); simp [hv]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h2]; ring
      · simp only [hlt, ↓reduceDIte, sub_zero]
        have h2 : ∑ x : Fin (t - 1), (simplexM2 t * U_basis) i (eColAD (Sum.inr x)) *
            (-(if x.val = c.val then (2 : ℚ) else 0)) = 0 :=
          Finset.sum_eq_zero fun x _ => by
            have hne : x.val ≠ c.val := by omega
            simp [hne]
        rw [h2, add_zero]
    · have hec : eColAD.symm c = Sum.inr ⟨c.val - (t + 1), by omega⟩ := by
        simp only [eColAD, Equiv.coe_fn_symm_mk, hc, ↓reduceDIte]
      have hnot : ¬ c.val < t - 1 := by omega
      rw [hec]
      simp only [hnot, ↓reduceDIte, sub_zero, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Matrix.one_apply]
      rw [Finset.sum_eq_single (⟨c.val - (t + 1), by omega⟩ : Fin (t - 1))]
      · simp only [↓reduceIte, mul_one]
        have he : eColAD (Sum.inr (⟨c.val - (t + 1), by omega⟩ : Fin (t - 1))) = c :=
          Fin.ext (by change t + 1 + (c.val - (t + 1)) = c.val; omega)
        rw [he]
      · intro x _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hM3_11 : M3.toBlocks₁₁ = W := by
    ext k j
    simp only [Matrix.toBlocks₁₁, M3, Matrix.submatrix_apply, hM3_entry, W, Matrix.of_apply]
    have hi : (eR3 (Sum.inl k)).val = k.val := rfl
    by_cases hj : j.val < t - 1
    · have hc : (eC3 (Sum.inl j)).val = j.val := by simp [eC3, hj]
      simp only [hc, hj, ↓reduceDIte, ↓reduceIte, hM2_P, hi, k.isLt]
      have h1 : j.val < t + 1 := by omega
      have h2 : ¬ t + 1 + j.val < t + 1 := by omega
      simp only [h1, h2, ↓reduceIte, mul_zero, sub_zero]
    · have hc : (eC3 (Sum.inl j)).val = t := by simp [eC3, hj]
      have hnot : ¬ t < t - 1 := by omega
      have h1 : t < t + 1 := by omega
      simp only [hc, hj, hnot, ↓reduceDIte, ↓reduceIte, hM2_P, hi, k.isLt, h1, sub_zero]
  have hM3_21 : M3.toBlocks₂₁ = 0 := by
    ext k j
    simp only [Matrix.toBlocks₂₁, M3, Matrix.of_apply, Matrix.submatrix_apply, hM3_entry,
      Matrix.zero_apply]
    have hi : (eR3 (Sum.inr k)).val = t + k.val := rfl
    have hnot_i : ¬ t + k.val < t := by omega
    have hisub : t + k.val - t = k.val := by omega
    by_cases hj : j.val < t - 1
    · have hc : (eC3 (Sum.inl j)).val = j.val := by simp [eC3, hj]
      have h1 : j.val < t + 1 := by omega
      have h2 : ¬ t + 1 + j.val < t + 1 := by omega
      have hsub2 : t + 1 + j.val - (t + 1) = j.val := by omega
      simp only [hc, hj, ↓reduceDIte, hM2_P, hi, hnot_i, h1, h2, ↓reduceIte, hisub, hsub2]
      ring
    · have hc : (eC3 (Sum.inl j)).val = t := by simp [eC3, hj]
      have hnot : ¬ t < t - 1 := by omega
      have h1 : t < t + 1 := by omega
      simp only [hc, hnot, ↓reduceDIte, hM2_P, hi, hnot_i, h1, ↓reduceIte, hisub, sub_zero]
      rw [eval_scaledBinomPolyQ_mul, Nat.choose_eq_zero_of_lt k.isLt]
      simp
  have hM3_22 : M3.toBlocks₂₂ = L3 := by
    ext k j
    simp only [Matrix.toBlocks₂₂, M3, Matrix.of_apply, Matrix.submatrix_apply, hM3_entry, L3]
    have hi : (eR3 (Sum.inr k)).val = t + k.val := rfl
    have hnot_i : ¬ t + k.val < t := by omega
    have hisub : t + k.val - t = k.val := by omega
    by_cases hj : j.val < t - 1
    · have hc : (eC3 (Sum.inr j)).val = t + 1 + j.val := by simp [eC3, hj]
      have hnot1 : ¬ t + 1 + j.val < t - 1 := by omega
      have hnot2 : ¬ t + 1 + j.val < t + 1 := by omega
      have hcsub : t + 1 + j.val - (t + 1) = j.val := by omega
      simp only [hc, hj, hnot1, ↓reduceDIte, hM2_P, hi, hnot_i, hnot2, ↓reduceIte, hisub, hcsub,
        sub_zero, one_mul, eval_scaledBinomPolyQ_mul, Nat.cast_ofNat]
    · have hj_eq : j.val = t - 1 := by omega
      have hc : (eC3 (Sum.inr j)).val = t - 1 := by simp [eC3, hj]
      have hnot1 : ¬ t - 1 < t - 1 := by omega
      have h1 : t - 1 < t + 1 := by omega
      simp only [hc, hnot1, ↓reduceDIte, hM2_P, hi, hnot_i, h1, ↓reduceIte, hisub, sub_zero,
        hj_eq, eval_scaledBinomPolyQ_mul, Nat.cast_ofNat]
  have hL3_tri : L3.BlockTriangular OrderDual.toDual := by
    intro k j hkj
    change k < j at hkj
    simp only [L3, Matrix.of_apply, Nat.choose_eq_zero_of_lt hkj, Nat.cast_zero, mul_zero]
  have hL3_det : L3.det = (2 : ℚ) ^ (t * (t - 1) / 2 + 1) := by
    rw [Matrix.det_of_isLowerTriangular L3 hL3_tri]
    simp only [L3, Matrix.of_apply, Nat.choose_self, Nat.cast_one, mul_one,
      Finset.prod_mul_distrib]
    have hprod1 : ∏ j : Fin t, (if j.val < t - 1 then (1 : ℚ) else 2) = 2 := by
      let lastJ : Fin t := ⟨t - 1, by omega⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastJ)]
      have hlast : (if lastJ.val < t - 1 then (1 : ℚ) else 2) = 2 := by simp [lastJ]
      have hrest : ∏ j ∈ Finset.univ.erase lastJ, (if j.val < t - 1 then (1 : ℚ) else 2) = 1 :=
        Finset.prod_eq_one fun j hj => by
          have hne : j ≠ lastJ := (Finset.mem_erase.mp hj).1
          have hlt : j.val < t - 1 := by
            have : j.val ≠ t - 1 := fun h => hne (Fin.ext h)
            omega
          simp [hlt]
      rw [hlast, hrest, mul_one]
    have hprod2 : ∏ j : Fin t, (2 : ℚ) ^ j.val = (2 : ℚ) ^ (t * (t - 1) / 2) := by
      rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun u => u) t,
          Finset.sum_range_id]
    rw [hprod1, hprod2, pow_succ']
  have hmul_det : (simplexM2 t).det = ((simplexM2 t * U_basis) * U3).det := by
    rw [Matrix.det_mul, Matrix.det_mul, hU_basis_det, hU3_det, mul_one, mul_one]
  rw [hmul_det, ← abs_det_submatrix_equiv ((simplexM2 t * U_basis) * U3) eR3 eC3]
  change |M3.det| = _
  have hblocks : M3 = Matrix.fromBlocks W M3.toBlocks₁₂ 0 L3 := by
    rw [← hM3_11, ← hM3_21, ← hM3_22]
    exact (Matrix.fromBlocks_toBlocks M3).symm
  rw [hblocks, Matrix.det_fromBlocks_zero₂₁, hL3_det, abs_mul,
      abs_of_pos (pow_pos (by norm_num : (0 : ℚ) < 2) _), abs_det_step4_matrix ht]

end BlockReductionSteps

section MainDeterminant

/-- **Lemma 4.1 (`lem:det`)**: Exact `4t × 4t` simplex interpolation determinant:
`|det(M_{m, t})| = 2 ^ (2 * t^2 + (m - 3) * t + 1)` for all `m ≥ 3` and `t ≥ 1`. -/
theorem abs_det_simplexMatrix {m t : ℕ} (hm : 3 ≤ m) (ht : 1 ≤ t) :
    |(simplexMatrix m t).det| = (2 : ℤ) ^ (2 * t ^ 2 + (m - 3) * t + 1) := by
  have hcast : ((|(simplexMatrix m t).det| : ℤ) : ℚ) =
      (((2 : ℤ) ^ (2 * t ^ 2 + (m - 3) * t + 1) : ℤ) : ℚ) := by
    rw [Int.cast_abs]
    change |(Int.castRingHom ℚ) (simplexMatrix m t).det| = _
    rw [RingHom.map_det]
    change |((simplexMatrix m t).map (Int.castRingHom ℚ)).det| = _
    rw [abs_det_simplexStep1 hm ht, abs_det_simplexStep2 ht, abs_det_simplexStep34 ht]
    have hpow_combine :
        (2 : ℚ) ^ (t * (t - 1) / 2) *
          ((2 : ℚ) ^ (t * (t - 1) / 2) * (2 : ℚ) ^ (t * (t - 1) / 2 + 1)) *
          (2 : ℚ) ^ ((m - 1) * t + t * (t - 1) / 2) =
        (2 : ℚ) ^ (2 * t ^ 2 + (m - 3) * t + 1) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      have heven : 2 ∣ t * (t - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self t)
      have h4 : 4 * (t * (t - 1) / 2) = 2 * (t * (t - 1)) := by
        obtain ⟨u, hu⟩ := heven
        rw [hu]
        have : 2 * u / 2 = u := Nat.mul_div_right u (by omega)
        rw [this]; ring
      have hexp_eq : t * (t - 1) / 2 + (t * (t - 1) / 2 + (t * (t - 1) / 2 + 1)) +
            ((m - 1) * t + t * (t - 1) / 2) =
          4 * (t * (t - 1) / 2) + (m - 1) * t + 1 := by omega
      rw [hexp_eq, h4]
      have h1 : (m - 1) * t = (m - 3) * t + 2 * t := by
        have : m - 1 = (m - 3) + 2 := by omega
        rw [this, add_mul]
      have h2 : 2 * (t * (t - 1)) + 2 * t = 2 * t ^ 2 := by
        have hsub : (t - 1) + 1 = t := by omega
        have hmul : t * (t - 1) + t = t * t := by
          calc t * (t - 1) + t = t * ((t - 1) + 1) := by ring
            _ = t * t := by rw [hsub]
        calc 2 * (t * (t - 1)) + 2 * t = 2 * (t * (t - 1) + t) := by ring
          _ = 2 * (t * t) := by rw [hmul]
          _ = 2 * t ^ 2 := by ring
      omega
    rw [hpow_combine]
    norm_cast
  exact Int.cast_injective hcast

end MainDeterminant

end DavenportIncidence
