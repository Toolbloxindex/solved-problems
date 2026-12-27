module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Tactic
public import BehrendGogMagog.Basic

@[expose] public section

namespace BehrendGogMagog

open MvPolynomial

/-!
# Polynomial Core: Hyperoctahedral Group `W(B_k)`, Core Polynomials, Lemma 2.1, and Lemma 3.3

This module defines:
1. The hyperoctahedral group `WB k` acting on `MvPolynomial (Fin k) R` via permutations and
   reflections `x_i ↦ 1 - x_i`, together with the signed antisymmetrizer `antisym`.
2. The polynomials `polyU`, `polyHf`, `polyH0`, `polyPhi`, `polyDelta`, `polyDf`, `polyV`,
   and the univariate auxiliary polynomials `polyQ r`.
3. **Lemma 2.1 (`polyDf_zero_eq_delta`):** `D_0 = Δ`.
4. **Lemma 3.3 (`wb_antisym_eq_delta_mul_evalZ`):** Every `W(B_k)`-alternating polynomial in
   `ℤ[x_1, ..., x_k]` equals `Δ * Q(z_1, ..., z_k)` for a unique symmetric polynomial
   `Q ∈ ℤ[z_1, ..., z_k]`, with exact individual degree bounds (`polyDf_div_delta_exists`,
   `polyHf_div_delta_exists`, `polyPhi_div_delta_exists`).
-/

/-! ## Hyperoctahedral Group `W(B_k)` -/

/-- Elements of the hyperoctahedral group `W(B_k) = S_k ⋉ {0, 1}^k`. -/
abbrev WB (k : ℕ) := Equiv.Perm (Fin k) × (Fin k → Bool)

/-- Group multiplication on `WB k` matching left action composition
`wbAction (wbMul g₁ g₂) = wbAction g₁ ∘ wbAction g₂`. -/
def wbMul {k : ℕ} (g₁ g₂ : WB k) : WB k :=
  (g₁.1 * g₂.1, fun i => xor (g₁.2 (g₂.1 i)) (g₂.2 i))

/-- Identity element of `WB k`. -/
def wbOne (k : ℕ) : WB k := (1, fun _ => false)

/-- Inverse element of `WB k`. -/
def wbInv {k : ℕ} (g : WB k) : WB k :=
  (g.1⁻¹, fun i => g.2 (g.1⁻¹ i))

/-- Number of reflected coordinates in `ε : Fin k → Bool`. -/
def flipCount {k : ℕ} (ε : Fin k → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => ε i = true)).card

/-- Sign character of `W(B_k)`: `sgn(π) * (-1)^{∑ ε_i}`. -/
def wbSign {k : ℕ} (g : WB k) : ℤ :=
  (Equiv.Perm.sign g.1 : ℤ) * (-1 : ℤ) ^ (flipCount g.2)

lemma flipCount_xor_parity {k : ℕ} (a b : Fin k → Bool) :
    (-1 : ℤ) ^ flipCount (fun i => xor (a i) (b i)) =
      (-1 : ℤ) ^ flipCount a * (-1 : ℤ) ^ flipCount b := by
  have hprod : ∀ (f : Fin k → Bool),
      (-1 : ℤ) ^ flipCount f = ∏ i : Fin k, if f i then (-1 : ℤ) else 1 := by
    intro f
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  rw [hprod, hprod, hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases a i <;> cases b i <;> rfl

lemma flipCount_comp_perm {k : ℕ} (ε : Fin k → Bool) (π : Equiv.Perm (Fin k)) :
    flipCount (fun i => ε (π i)) = flipCount ε := by
  unfold flipCount
  refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
  · intro a _ b _ h; exact π.injective h
  · intro j hj
    refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa using hj

lemma wbSign_mul {k : ℕ} (g₁ g₂ : WB k) : wbSign (wbMul g₁ g₂) = wbSign g₁ * wbSign g₂ := by
  unfold wbSign wbMul
  simp only [map_mul, Units.val_mul]
  rw [flipCount_xor_parity, flipCount_comp_perm]
  ring

lemma wbSign_sq {k : ℕ} (g : WB k) : wbSign g * wbSign g = 1 := by
  unfold wbSign
  have h1 : (Equiv.Perm.sign g.1 : ℤ) * (Equiv.Perm.sign g.1 : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign g.1) with h | h <;> simp [h]
  have h2 : (-1 : ℤ) ^ flipCount g.2 * (-1 : ℤ) ^ flipCount g.2 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc ((Equiv.Perm.sign g.1 : ℤ) * (-1) ^ flipCount g.2) *
        ((Equiv.Perm.sign g.1 : ℤ) * (-1) ^ flipCount g.2)
      = ((Equiv.Perm.sign g.1 : ℤ) * (Equiv.Perm.sign g.1 : ℤ)) *
        ((-1) ^ flipCount g.2 * (-1) ^ flipCount g.2) := by ring
    _ = 1 * 1 := by rw [h1, h2]
    _ = 1 := one_mul 1

lemma wbMul_inv_left {k : ℕ} (g : WB k) : wbMul (wbInv g) g = wbOne k := by
  ext i <;> simp [wbMul, wbInv, wbOne]

lemma wbMul_inv_right {k : ℕ} (g : WB k) : wbMul g (wbInv g) = wbOne k := by
  ext i <;> simp [wbMul, wbInv, wbOne]

lemma wbMul_assoc {k : ℕ} (g₁ g₂ g₃ : WB k) :
    wbMul (wbMul g₁ g₂) g₃ = wbMul g₁ (wbMul g₂ g₃) := by
  ext i
  · simp [wbMul, mul_assoc]
  · simp only [wbMul, Equiv.Perm.mul_apply, Bool.xor_assoc]

/-- Left multiplication by `g` is a bijection on `WB k`. -/
def wbMulLeftEquiv {k : ℕ} (g : WB k) : WB k ≃ WB k where
  toFun h := wbMul g h
  invFun h := wbMul (wbInv g) h
  left_inv h := by dsimp only; rw [← wbMul_assoc, wbMul_inv_left]; ext i <;> simp [wbMul, wbOne]
  right_inv h := by dsimp only; rw [← wbMul_assoc, wbMul_inv_right]; ext i <;> simp [wbMul, wbOne]

/-- Reflection helper: `x^{(0)} = x`, `x^{(1)} = 1 - x`. -/
def flipExpr {R : Type*} [Ring R] (b : Bool) (x : R) : R :=
  if b then 1 - x else x

lemma flipExpr_flipExpr {R : Type*} [Ring R] (a b : Bool) (x : R) :
    flipExpr a (flipExpr b x) = flipExpr (xor a b) x := by
  cases a <;> cases b <;> simp [flipExpr]

/-- Algebra endomorphism on `MvPolynomial (Fin k) R` given by `g = (π, ε) ∈ W(B_k)`:
sends `X i ↦ X (π i)^{(ε i)}`. -/
noncomputable def wbAction {R : Type*} [CommRing R] {k : ℕ} (g : WB k) :
    MvPolynomial (Fin k) R →ₐ[R] MvPolynomial (Fin k) R :=
  MvPolynomial.aeval (fun i => flipExpr (g.2 i) (X (g.1 i)))

lemma wbAction_X {R : Type*} [CommRing R] {k : ℕ} (g : WB k) (i : Fin k) :
    wbAction (R := R) g (X i) = flipExpr (g.2 i) (X (g.1 i)) := by
  simp [wbAction]

lemma wbAction_one {R : Type*} [CommRing R] {k : ℕ} (p : MvPolynomial (Fin k) R) :
    wbAction (wbOne k) p = p := by
  have h : wbAction (R := R) (wbOne k) = AlgHom.id R (MvPolynomial (Fin k) R) := by
    apply MvPolynomial.algHom_ext
    intro i; simp [wbAction, wbOne, flipExpr]
  exact AlgHom.congr_fun h p

lemma wbAction_mul {R : Type*} [CommRing R] {k : ℕ} (g₁ g₂ : WB k)
    (p : MvPolynomial (Fin k) R) :
    wbAction (wbMul g₁ g₂) p = wbAction g₁ (wbAction g₂ p) := by
  have h : wbAction (R := R) (wbMul g₁ g₂) = (wbAction g₁).comp (wbAction g₂) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, wbAction_X, wbMul, Equiv.Perm.mul_apply]
    cases h2 : g₂.2 i
    · simp [flipExpr, wbAction_X]
    · simp only [flipExpr, ite_true, map_sub, map_one, wbAction_X]
      cases h1 : g₁.2 (g₂.1 i) <;> simp
  exact AlgHom.congr_fun h p

/-- Coordinate swap generator `(swap i j, false)` in `WB k`. -/
def wbSwap {k : ℕ} (i j : Fin k) : WB k := (Equiv.swap i j, fun _ => false)

/-- Single-coordinate reflection generator `(1, δ_i)` in `WB k`. -/
def wbFlip {k : ℕ} (i : Fin k) : WB k := (1, fun t => decide (t = i))

/-- Pure permutation `(π, false)` in `WB k`. -/
def wbPerm {k : ℕ} (π : Equiv.Perm (Fin k)) : WB k := (π, fun _ => false)

lemma wbAction_perm {R : Type*} [CommRing R] {k : ℕ} (π : Equiv.Perm (Fin k))
    (p : MvPolynomial (Fin k) R) :
    wbAction (wbPerm π) p = MvPolynomial.rename π p := by
  have h : wbAction (R := R) (wbPerm π) = MvPolynomial.rename π := by
    apply MvPolynomial.algHom_ext
    intro i; simp [wbAction, wbPerm, flipExpr]
  exact AlgHom.congr_fun h p

lemma wbSign_perm {k : ℕ} (π : Equiv.Perm (Fin k)) :
    wbSign (wbPerm π) = (Equiv.Perm.sign π : ℤ) := by
  unfold wbSign wbPerm flipCount; simp

lemma wbSign_swap {k : ℕ} {i j : Fin k} (hij : i ≠ j) : wbSign (wbSwap i j) = -1 := by
  unfold wbSign wbSwap flipCount
  simp [Equiv.Perm.sign_swap hij]

lemma wbSign_flip {k : ℕ} (i : Fin k) : wbSign (wbFlip i) = -1 := by
  unfold wbSign wbFlip flipCount
  have hfilt : Finset.univ.filter (fun t : Fin k => decide (t = i) = true) = {i} := by
    ext t; simp
  rw [hfilt, Finset.card_singleton]
  simp

/-- Signed-permutation antisymmetrizer `𝒜` on `MvPolynomial (Fin k) R`. -/
noncomputable def antisym {R : Type*} [CommRing R] {k : ℕ}
    (p : MvPolynomial (Fin k) R) : MvPolynomial (Fin k) R :=
  ∑ g : WB k, (wbSign g : R) • wbAction g p

/-- A polynomial `p` is `W(B_k)`-alternating if `wbAction g p = wbSign g • p` for all `g`. -/
def IsWBAlternating {R : Type*} [CommRing R] {k : ℕ} (p : MvPolynomial (Fin k) R) : Prop :=
  ∀ g : WB k, wbAction g p = (wbSign g : R) • p

/-- A polynomial `p` is `W(B_k)`-invariant if `wbAction g p = p` for all `g`. -/
def IsWBInvariant {R : Type*} [CommRing R] {k : ℕ} (p : MvPolynomial (Fin k) R) : Prop :=
  ∀ g : WB k, wbAction g p = p

lemma antisym_isWBAlternating {R : Type*} [CommRing R] {k : ℕ} (p : MvPolynomial (Fin k) R) :
    IsWBAlternating (antisym p) := by
  intro g
  unfold antisym
  rw [map_sum, Finset.smul_sum]
  calc ∑ h : WB k, wbAction g ((wbSign h : R) • wbAction h p)
      = ∑ h : WB k, (wbSign h : R) • wbAction (wbMul g h) p := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [map_smul, ← wbAction_mul]
    _ = ∑ h' : WB k, (wbSign (wbMul (wbInv g) h') : R) • wbAction h' p := by
          refine Fintype.sum_equiv (wbMulLeftEquiv g) _ _ fun h => ?_
          simp only [wbMulLeftEquiv, Equiv.coe_fn_mk]
          have hmul : wbMul (wbInv g) (wbMul g h) = h := by
            rw [← wbMul_assoc, wbMul_inv_left]
            ext i <;> simp [wbMul, wbOne]
          rw [hmul]
    _ = ∑ h' : WB k, (wbSign g : R) • ((wbSign h' : R) • wbAction h' p) := by
          refine Finset.sum_congr rfl fun h' _ => ?_
          have hinv : wbSign (wbInv g) = wbSign g := by
            have h1 : wbSign (wbInv g) * wbSign g = 1 := by
              rw [← wbSign_mul, wbMul_inv_left]
              simp [wbSign, wbOne, flipCount]
            have h2 := wbSign_sq g
            have h3 : (wbSign (wbInv g) - wbSign g) * wbSign g = 0 := by linarith
            rcases mul_eq_zero.mp h3 with hd | h0
            · linarith
            · rw [h0, mul_zero] at h2; omega
          rw [wbSign_mul, hinv, Int.cast_mul, smul_smul]

lemma antisym_add {R : Type*} [CommRing R] {k : ℕ} (p q : MvPolynomial (Fin k) R) :
    antisym (p + q) = antisym p + antisym q := by
  simp only [antisym, map_add, smul_add, Finset.sum_add_distrib]

lemma antisym_smul {R : Type*} [CommRing R] {k : ℕ} (c : R) (p : MvPolynomial (Fin k) R) :
    antisym (c • p) = c • antisym p := by
  simp only [antisym, map_smul, smul_comm c, Finset.smul_sum]

/-! ## Core Polynomials `zVar`, `polyU`, `polyHf`, `polyPhi`, `polyDelta`, `polyDf`, `polyV`, `polyQ` -/

/-- `z_i = x_i (1 - x_i)` in `MvPolynomial (Fin k) R`. -/
noncomputable def zVar {R : Type*} [CommRing R] {k : ℕ} (i : Fin k) : MvPolynomial (Fin k) R :=
  X i * (1 - X i)

lemma wbAction_zVar {R : Type*} [CommRing R] {k : ℕ} (g : WB k) (i : Fin k) :
    wbAction g (zVar (R := R) i) = zVar (g.1 i) := by
  unfold zVar
  simp only [map_mul, map_sub, map_one, wbAction_X]
  cases g.2 i
  · simp [flipExpr]
  · simp [flipExpr]; ring

/-- Evaluation of a polynomial in `z_1, ..., z_k` at `z_i = x_i(1 - x_i)`. -/
noncomputable def evalZ {R : Type*} [CommRing R] {k : ℕ} :
    MvPolynomial (Fin k) R →ₐ[R] MvPolynomial (Fin k) R :=
  MvPolynomial.aeval (zVar (R := R))

lemma wbAction_evalZ {R : Type*} [CommRing R] {k : ℕ} (g : WB k) (Q : MvPolynomial (Fin k) R) :
    wbAction g (evalZ Q) = evalZ (MvPolynomial.rename g.1 Q) := by
  have hcomp : (wbAction g).comp (evalZ (R := R) (k := k)) =
      (evalZ (R := R) (k := k)).comp (MvPolynomial.rename g.1) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [evalZ, wbAction_zVar]
  exact AlgHom.congr_fun hcomp Q

lemma wbAction_evalZ_of_isSymmetric {R : Type*} [CommRing R] {k : ℕ}
    {Q : MvPolynomial (Fin k) R} (hQ : Q.IsSymmetric) :
    IsWBInvariant (evalZ Q) := by
  intro g
  rw [wbAction_evalZ, hQ g.1]

/-- Polynomial `U` from eq. (2.1) of paper.tex. -/
noncomputable def polyU (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  (∏ i : Fin k, X i ^ k * (1 - X i) ^ (k - 1 - i.val)) *
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
    (1 - X i * (1 - X j)) * (1 - (1 - X i) * (1 - X j))

/-- Polynomial `H_f = 𝒜(U ∏ x_i^{f_i})` from eq. (2.1). -/
noncomputable def polyHf (k : ℕ) (f : Fin k → ℕ) : MvPolynomial (Fin k) ℤ :=
  antisym (polyU k * ∏ i : Fin k, X i ^ f i)

/-- Zero-cutoff `H_0 = 𝒜(U)`. -/
noncomputable def polyH0 (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  polyHf k (fun _ => 0)

/-- Zeilberger's `Φ_k = (-1)^k H_0`. -/
noncomputable def polyPhi (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  ((-1 : ℤ) ^ k) • polyH0 k

/-- Vandermonde-type `W(B_k)` discriminant `Δ = ∏ (1 - 2 x_i) ∏_{i < j} (z_i - z_j)` (eq. (2.2)). -/
noncomputable def polyDelta (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  (∏ i : Fin k, (1 - 2 * X i)) *
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (zVar i - zVar j)

/-- The `k × k` matrix defining `D_f` (eq. (2.2)). -/
noncomputable def matrixDf (k : ℕ) (f : Fin k → ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin k) ℤ) :=
  Matrix.of fun i j =>
    X j ^ (k - 1 - i.val) * (1 - X j) ^ (k + i.val + f i) -
    (1 - X j) ^ (k - 1 - i.val) * X j ^ (k + i.val + f i)

/-- The deformed determinant `D_f` (eq. (2.2)). -/
noncomputable def polyDf (k : ℕ) (f : Fin k → ℕ) : MvPolynomial (Fin k) ℤ :=
  (matrixDf k f).det

/-- Polynomial `V` from Section 3 of paper.tex (Zeilberger Sublemma 1.5). -/
noncomputable def polyV (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  (∏ i : Fin k, X i ^ (i.val + 2)) *
  ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
    (1 - (1 - X i) * X j) * (1 - X i * (1 - X j)) * (1 - (1 - X i) * (1 - X j))

lemma polyHf_isWBAlternating (k : ℕ) (f : Fin k → ℕ) : IsWBAlternating (polyHf k f) :=
  antisym_isWBAlternating _

lemma polyH0_isWBAlternating (k : ℕ) : IsWBAlternating (polyH0 k) :=
  polyHf_isWBAlternating k _

lemma polyPhi_isWBAlternating (k : ℕ) : IsWBAlternating (polyPhi k) := by
  intro g
  unfold polyPhi
  rw [map_smul, polyH0_isWBAlternating k g, smul_comm]

lemma polyDf_isWBAlternating (k : ℕ) (f : Fin k → ℕ) : IsWBAlternating (polyDf k f) := by
  intro g
  unfold polyDf
  rw [AlgHom.map_det]
  have hmat : (wbAction g).mapMatrix (matrixDf k f) =
      Matrix.of fun i j =>
        (if g.2 j then (-1 : MvPolynomial (Fin k) ℤ) else 1) * matrixDf k f i (g.1 j) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, matrixDf, Matrix.of_apply,
      map_sub, map_mul, map_pow, map_one, wbAction_X]
    cases g.2 j
    · simp [flipExpr]
    · simp [flipExpr]
  rw [hmat]
  have hcol : (Matrix.of fun i j =>
        (if g.2 j then (-1 : MvPolynomial (Fin k) ℤ) else 1) * matrixDf k f i (g.1 j)) =
      (matrixDf k f).submatrix id g.1 *
        Matrix.diagonal (fun j => if g.2 j then (-1 : MvPolynomial (Fin k) ℤ) else 1) := by
    ext i j
    simp [Matrix.mul_diagonal, mul_comm]
  rw [hcol, Matrix.det_mul, Matrix.det_diagonal]
  have hperm : ((matrixDf k f).submatrix id g.1).det =
      (Equiv.Perm.sign g.1 : MvPolynomial (Fin k) ℤ) * (matrixDf k f).det := by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]
  rw [hperm]
  have hflip : (∏ j : Fin k, if g.2 j then (-1 : MvPolynomial (Fin k) ℤ) else 1) =
      ((-1 : ℤ) ^ flipCount g.2 : MvPolynomial (Fin k) ℤ) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp [flipCount]
  rw [hflip]
  simp only [zsmul_eq_mul, Int.cast_id, wbSign, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

/-! ## Auxiliary Univariate Polynomials `Q_r(z)` and Lemma 2.1 (`D_0 = Δ`) -/

/-- Univariate polynomials `Q_r(z)` satisfying `(1 - 2x) Q_r(x(1-x)) = (1-x)^r - x^r`. -/
noncomputable def polyQ : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | r + 3 => polyQ (r + 2) - Polynomial.X * polyQ (r + 1)

lemma polyQ_recurrence (r : ℕ) (hr : 1 ≤ r) :
    polyQ (r + 2) = polyQ (r + 1) - Polynomial.X * polyQ r := by
  cases r with
  | zero => omega
  | succ m => rfl

lemma polyQ_eval_z {R : Type*} [CommRing R] (r : ℕ) (x : R) :
    (1 - 2 * x) * Polynomial.aeval (x * (1 - x)) (polyQ r) = (1 - x) ^ r - x ^ r := by
  induction r using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [polyQ]
    | 1 => simp [polyQ]; ring
    | 2 => simp [polyQ]; ring
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      simp only [polyQ, map_sub, map_mul, Polynomial.aeval_X]
      calc (1 - 2 * x) * (Polynomial.aeval (x * (1 - x)) (polyQ (m + 2)) -
              x * (1 - x) * Polynomial.aeval (x * (1 - x)) (polyQ (m + 1)))
          = (1 - 2 * x) * Polynomial.aeval (x * (1 - x)) (polyQ (m + 2)) -
            x * (1 - x) * ((1 - 2 * x) * Polynomial.aeval (x * (1 - x)) (polyQ (m + 1))) := by ring
        _ = ((1 - x) ^ (m + 2) - x ^ (m + 2)) - x * (1 - x) * ((1 - x) ^ (m + 1) - x ^ (m + 1)) := by
            rw [h1, h2]
        _ = (1 - x) ^ (m + 3) - x ^ (m + 3) := by ring

lemma polyQ_coeff_zero (r : ℕ) (hr : 1 ≤ r) : (polyQ r).coeff 0 = 1 := by
  induction r using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [polyQ]
    | 2 => simp [polyQ]
    | m + 3 =>
      simp [polyQ, ih (m + 2) (by omega) (by omega)]

lemma polyQ_natDegree_le (r : ℕ) (hr : 1 ≤ r) : (polyQ r).natDegree ≤ (r - 1) / 2 := by
  induction r using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [polyQ]
    | 2 => simp [polyQ]
    | m + 3 =>
      have h1 := ih (m + 2) (by omega) (by omega)
      have h2 := ih (m + 1) (by omega) (by omega)
      simp only [polyQ]
      have hsub := Polynomial.natDegree_sub_le (polyQ (m + 2)) (Polynomial.X * polyQ (m + 1))
      have hmul := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := polyQ (m + 1))
      have hX : (Polynomial.X : Polynomial ℤ).natDegree = 1 := Polynomial.natDegree_X
      omega

/-- Reversed-row Vandermonde determinant equals `∏_{i < j} (v i - v j)`. -/
lemma det_revVandermonde {R : Type*} [CommRing R] {k : ℕ} (v : Fin k → R) :
    (Matrix.of fun i j : Fin k => v j ^ (k - 1 - i.val)).det =
      ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (v i - v j) := by
  let V : Matrix (Fin k) (Fin k) R := Matrix.of fun i j => v j ^ (k - 1 - i.val)
  have hperm : (V.submatrix Fin.revPerm Fin.revPerm).det = V.det := by
    have hsplit : V.submatrix Fin.revPerm Fin.revPerm =
        (V.submatrix Fin.revPerm id).submatrix id Fin.revPerm := by ext i j; rfl
    rw [hsplit, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose, Matrix.det_permute, ← mul_assoc]
    have hsq : ((Equiv.Perm.sign (Fin.revPerm (n := k)) : ℤ) : R) *
        ((Equiv.Perm.sign (Fin.revPerm (n := k)) : ℤ) : R) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := k))) with h | h <;> simp [h]
    rw [hsq, one_mul]
  rw [← hperm]
  have hV : V.submatrix Fin.revPerm Fin.revPerm = Matrix.transpose (Matrix.vandermonde (v ∘ Fin.rev)) := by
    apply Matrix.ext; intro i j
    simp only [Matrix.submatrix_apply, Fin.revPerm_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply, Function.comp_apply, V, Matrix.of_apply, Fin.val_rev]
    congr 1
    have hi := i.isLt
    omega
  rw [hV, Matrix.det_transpose, Matrix.det_vandermonde]
  simp only [Function.comp_apply]
  have h1 : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (v (Fin.rev j) - v (Fin.rev i))) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2), (v (Fin.rev p.2) - v (Fin.rev p.1)) := by
    have hfilt : ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))).filter
        (fun p : Fin k × Fin k => p.1 < p.2) =
        Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2) := by ext p; simp
    rw [← hfilt, Finset.prod_filter, Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext j; simp
  have h2 : (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (v i - v j)) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2), (v p.1 - v p.2) := by
    have hfilt : ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))).filter
        (fun p : Fin k × Fin k => p.1 < p.2) =
        Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2) := by ext p; simp
    rw [← hfilt, Finset.prod_filter, Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
  rw [h1, h2]
  refine Finset.prod_bij (fun p _ => (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_rev] at hp ⊢
    omega
  · intro a _ b _ h
    exact Prod.ext (Fin.rev_injective (congrArg Prod.snd h)) (Fin.rev_injective (congrArg Prod.fst h))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hq
    refine ⟨(Fin.rev q.2, Fin.rev q.1), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_rev]
    omega
  · intro p _; rfl

/-- **Lemma 2.1 (`paper.tex`):** At zero cutoff, `D_0 = Δ` in `ℤ[x_1, ..., x_k]`. -/
theorem polyDf_zero_eq_delta (k : ℕ) : polyDf k (fun _ => 0) = polyDelta k := by
  unfold polyDf polyDelta
  let M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k) ℤ) :=
    Matrix.of fun i j => zVar j ^ (k - 1 - i.val) * Polynomial.aeval (zVar j) (polyQ (2 * i.val + 1))
  have hcol : matrixDf k (fun _ => 0) = M * Matrix.diagonal (fun j : Fin k => 1 - 2 * X j) := by
    apply Matrix.ext; intro i j
    simp only [matrixDf, M, Matrix.of_apply, Matrix.mul_diagonal]
    have hq := polyQ_eval_z (2 * i.val + 1) (X j : MvPolynomial (Fin k) ℤ)
    have hpow : k + i.val + 0 = (k - 1 - i.val) + (2 * i.val + 1) := by omega
    set x : MvPolynomial (Fin k) ℤ := X j
    have hz : zVar j = x * (1 - x) := rfl
    rw [hz, hpow, pow_add (1 - x), pow_add x]
    calc x ^ (k - 1 - i.val) * ((1 - x) ^ (k - 1 - i.val) * (1 - x) ^ (2 * i.val + 1)) -
          (1 - x) ^ (k - 1 - i.val) * (x ^ (k - 1 - i.val) * x ^ (2 * i.val + 1))
        = (x * (1 - x)) ^ (k - 1 - i.val) * ((1 - x) ^ (2 * i.val + 1) - x ^ (2 * i.val + 1)) := by
          rw [mul_pow]; ring
      _ = (x * (1 - x)) ^ (k - 1 - i.val) * ((1 - 2 * x) * Polynomial.aeval (x * (1 - x)) (polyQ (2 * i.val + 1))) := by
          congr 1; exact hq.symm
      _ = (x * (1 - x)) ^ (k - 1 - i.val) * Polynomial.aeval (x * (1 - x)) (polyQ (2 * i.val + 1)) * (1 - 2 * x) := by
          ring
  rw [hcol, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
  congr 1
  let U : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k) ℤ) :=
    Matrix.of fun i r => if r.val ≤ i.val then C ((polyQ (2 * i.val + 1)).coeff (i.val - r.val)) else 0
  let V : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k) ℤ) :=
    Matrix.of fun r j => zVar j ^ (k - 1 - r.val)
  have hUV : M = U * V := by
    apply Matrix.ext; intro i j
    simp only [M, U, V, Matrix.of_apply, Matrix.mul_apply]
    have hdeg : (polyQ (2 * i.val + 1)).natDegree ≤ i.val := by
      have := polyQ_natDegree_le (2 * i.val + 1) (by omega)
      omega
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
    symm
    calc ∑ r : Fin k, (if r.val ≤ i.val then C ((polyQ (2 * i.val + 1)).coeff (i.val - r.val)) else 0) *
            zVar j ^ (k - 1 - r.val)
        = ∑ r : Fin k, if r.val ≤ i.val then
            C ((polyQ (2 * i.val + 1)).coeff (i.val - r.val)) * zVar j ^ (k - 1 - r.val) else 0 := by
          refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
      _ = ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val ≤ i.val),
            C ((polyQ (2 * i.val + 1)).coeff (i.val - r.val)) * zVar j ^ (k - 1 - r.val) := by
          rw [Finset.sum_filter]
      _ = ∑ d ∈ Finset.range (i.val + 1),
            zVar j ^ (k - 1 - i.val) * (((polyQ (2 * i.val + 1)).coeff d) • zVar j ^ d) := by
          refine Finset.sum_bij (fun r _ => i.val - r.val) ?_ ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hr ⊢
            omega
          · intro r₁ hr₁ r₂ hr₂ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
            exact Fin.ext (by omega)
          · intro d hd
            simp only [Finset.mem_range] at hd
            refine ⟨⟨i.val - d, by omega⟩, ?_, by simp only; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            have hexp : k - 1 - r.val = (k - 1 - i.val) + (i.val - r.val) := by omega
            rw [hexp, pow_add, zsmul_eq_mul, ← eq_intCast C]
            ring
  rw [hUV, Matrix.det_mul]
  have hUdet : U.det = 1 := by
    have htri : U.BlockTriangular OrderDual.toDual := by
      intro i r hir
      have hlt : i.val < r.val := hir
      simp only [U, Matrix.of_apply, Nat.not_le.mpr hlt, ↓reduceIte]
    rw [Matrix.det_of_isLowerTriangular U htri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [U, Matrix.of_apply, le_refl, ↓reduceIte, Nat.sub_self,
      polyQ_coeff_zero (2 * i.val + 1) (by omega), map_one]
  rw [hUdet, one_mul]
  exact det_revVandermonde (fun j : Fin k => (zVar j : MvPolynomial (Fin k) ℤ))

lemma polyDelta_isWBAlternating (k : ℕ) : IsWBAlternating (polyDelta k) := by
  rw [← polyDf_zero_eq_delta]
  exact polyDf_isWBAlternating k _

/-! ## Lemma 3.3: `W(B_k)` Divisibility by `Δ` and Degree Bounds -/

section UnivariateEvenOdd

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

private lemma poly_x_mul_one_sub_x_natDegree :
    (Polynomial.X * (1 - Polynomial.X) : Polynomial R).natDegree = 2 := by
  have h : (Polynomial.X * (1 - Polynomial.X) : Polynomial R) =
      Polynomial.C (-1 : R) * Polynomial.X ^ 2 + Polynomial.X := by
    rw [map_neg, map_one]; ring
  rw [h]
  have hdeg1 : (Polynomial.C (-1 : R) * Polynomial.X ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow]
  have hdeg2 : (Polynomial.X : Polynomial R).natDegree < (Polynomial.C (-1 : R) * Polynomial.X ^ 2).natDegree := by
    rw [hdeg1, Polynomial.natDegree_X]; omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg2, hdeg1]

private lemma poly_x_mul_one_sub_x_ne_zero :
    (Polynomial.X * (1 - Polynomial.X) : Polynomial R) ≠ 0 := by
  intro h
  have hd := congrArg Polynomial.natDegree h
  rw [poly_x_mul_one_sub_x_natDegree, Polynomial.natDegree_zero] at hd
  omega

private lemma poly_one_sub_two_x_natDegree :
    (1 - 2 * Polynomial.X : Polynomial R).natDegree = 1 := by
  have h : (1 - 2 * Polynomial.X : Polynomial R) =
      Polynomial.C (-2 : R) * Polynomial.X + Polynomial.C 1 := by
    rw [map_neg, map_ofNat, map_one]; ring
  rw [h]
  have h2 : (-2 : R) ≠ 0 := by norm_num
  have hdeg1 : (Polynomial.C (-2 : R) * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul h2, Polynomial.natDegree_X]
  have hdeg2 : (Polynomial.C (1 : R)).natDegree < (Polynomial.C (-2 : R) * Polynomial.X).natDegree := by
    rw [hdeg1, Polynomial.natDegree_C]; omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg2, hdeg1]

private lemma poly_one_sub_two_x_ne_zero :
    (1 - 2 * Polynomial.X : Polynomial R) ≠ 0 := by
  intro h
  have hd := congrArg Polynomial.natDegree h
  rw [poly_one_sub_two_x_natDegree, Polynomial.natDegree_zero] at hd
  omega

/-- Composition with `X * (1 - X)` is injective on `Polynomial R`. -/
lemma comp_z_injective :
    Function.Injective (fun q : Polynomial R => q.comp (Polynomial.X * (1 - Polynomial.X))) := by
  intro q₁ q₂ h
  dsimp only at h
  have hsub : (q₁ - q₂).comp (Polynomial.X * (1 - Polynomial.X)) = 0 := by
    rw [Polynomial.sub_comp, h, sub_self]
  by_contra hne
  have hnz : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
  have hd := Polynomial.natDegree_comp (p := q₁ - q₂) (q := Polynomial.X * (1 - Polynomial.X))
  rw [hsub, Polynomial.natDegree_zero, poly_x_mul_one_sub_x_natDegree] at hd
  have hqdeg : (q₁ - q₂).natDegree = 0 := by omega
  have hconst := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
  rw [hconst, Polynomial.C_comp] at hsub
  have hc0 : (q₁ - q₂).coeff 0 = 0 := Polynomial.C_eq_zero.mp hsub
  rw [hconst, hc0, map_zero] at hnz
  exact hnz rfl

omit [IsDomain R] [CharZero R] in
/-- If `r(0) = 0` and `r(1) = 0`, then `X * (1 - X) ∣ r` in `R[X]`. -/
private lemma dvd_x_mul_one_sub_x_of_roots {r : Polynomial R}
    (h0 : r.eval 0 = 0) (h1 : r.eval 1 = 0) :
    (Polynomial.X * (1 - Polynomial.X)) ∣ r := by
  have hd0 : (Polynomial.X - Polynomial.C (0 : R)) ∣ r := Polynomial.dvd_iff_isRoot.mpr h0
  simp only [map_zero, sub_zero] at hd0
  rcases hd0 with ⟨s, rfl⟩
  have hs1 : s.eval 1 = 0 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_X, one_mul] at h1
    exact h1
  have hd1 : (Polynomial.X - Polynomial.C (1 : R)) ∣ s := Polynomial.dvd_iff_isRoot.mpr hs1
  rcases hd1 with ⟨t, rfl⟩
  refine ⟨-t, ?_⟩
  simp only [map_one]
  ring

/-- Odd univariate decomposition: `p(1 - X) = -p(X)` implies `p(X) = (1 - 2X) q(X(1-X))`. -/
lemma odd_z_decomp (p : Polynomial R) (hodd : p.comp (1 - Polynomial.X) = -p) :
    ∃ q : Polynomial R, p = (1 - 2 * Polynomial.X) * q.comp (Polynomial.X * (1 - Polynomial.X)) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases hp0 : p = 0
    · exact ⟨0, by simp [hp0]⟩
    let c : R := p.eval 0
    let r : Polynomial R := p - Polynomial.C c * (1 - 2 * Polynomial.X)
    have hr_odd : r.comp (1 - Polynomial.X) = -r := by
      simp only [r, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.one_comp, Polynomial.X_comp, Polynomial.ofNat_comp, hodd]
      ring
    have hr0 : r.eval 0 = 0 := by simp [r, c]
    have hp1 : p.eval 1 = -c := by
      have := congrArg (Polynomial.eval (0 : R)) hodd
      simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, sub_zero, Polynomial.eval_neg] at this
      exact this
    have hr1 : r.eval 1 = 0 := by simp [r, hp1]; ring
    rcases dvd_x_mul_one_sub_x_of_roots hr0 hr1 with ⟨t, ht⟩
    by_cases ht0 : t = 0
    · refine ⟨Polynomial.C c, ?_⟩
      have hr_zero : r = 0 := by rw [ht, ht0, mul_zero]
      have hp_eq : p = Polynomial.C c * (1 - 2 * Polynomial.X) := sub_eq_zero.mp hr_zero
      rw [hp_eq, Polynomial.C_comp]; ring
    · have ht_odd : t.comp (1 - Polynomial.X) = -t := by
        have hcomp_z : (Polynomial.X * (1 - Polynomial.X) : Polynomial R).comp (1 - Polynomial.X) =
            Polynomial.X * (1 - Polynomial.X) := by
          simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
          ring
        have h1 : (Polynomial.X * (1 - Polynomial.X)) * t.comp (1 - Polynomial.X) =
            (Polynomial.X * (1 - Polynomial.X)) * (-t) := by
          calc (Polynomial.X * (1 - Polynomial.X)) * t.comp (1 - Polynomial.X)
              = r.comp (1 - Polynomial.X) := by rw [ht, Polynomial.mul_comp, hcomp_z]
            _ = -r := hr_odd
            _ = (Polynomial.X * (1 - Polynomial.X)) * (-t) := by rw [ht]; ring
        exact mul_left_cancel₀ poly_x_mul_one_sub_x_ne_zero h1
      have hr_deg : r.natDegree = 2 + t.natDegree := by
        rw [ht, Polynomial.natDegree_mul poly_x_mul_one_sub_x_ne_zero ht0, poly_x_mul_one_sub_x_natDegree]
      have hterm_deg : (Polynomial.C c * (1 - 2 * Polynomial.X)).natDegree ≤ 1 := by
        by_cases hc : c = 0
        · simp [hc]
        · rw [Polynomial.natDegree_C_mul hc, poly_one_sub_two_x_natDegree]
      have hr_le : r.natDegree ≤ max p.natDegree 1 := by
        calc r.natDegree ≤ max p.natDegree (Polynomial.C c * (1 - 2 * Polynomial.X)).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ max p.natDegree 1 := max_le_max le_rfl hterm_deg
      have ht_lt : t.natDegree < d := by omega
      rcases ih t.natDegree ht_lt t ht_odd rfl with ⟨q₁, hq₁⟩
      refine ⟨Polynomial.C c + Polynomial.X * q₁, ?_⟩
      simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp]
      have hp_eq : p = Polynomial.C c * (1 - 2 * Polynomial.X) + r := by simp [r]
      rw [hp_eq, ht, hq₁]; ring

end UnivariateEvenOdd

/-! ### Multivariate Lifting of `odd_z_decomp` and Vandermonde Divisibility -/

/-- Partial `z`-substitution sending `X i ↦ zVar i` for `i.val < m` and `X i ↦ X i` otherwise. -/
noncomputable def evalZPartial {k : ℕ} (m : ℕ) :
    MvPolynomial (Fin k) ℤ →ₐ[ℤ] MvPolynomial (Fin k) ℤ :=
  MvPolynomial.aeval (fun i : Fin k => if i.val < m then zVar i else X i)

lemma evalZPartial_zero {k : ℕ} (p : MvPolynomial (Fin k) ℤ) : evalZPartial 0 p = p := by
  have h : evalZPartial (k := k) 0 = AlgHom.id ℤ (MvPolynomial (Fin k) ℤ) := by
    apply MvPolynomial.algHom_ext; intro i; simp [evalZPartial]
  exact AlgHom.congr_fun h p

lemma evalZPartial_full {k : ℕ} (p : MvPolynomial (Fin k) ℤ) : evalZPartial k p = evalZ p := by
  have h : evalZPartial (k := k) k = evalZ := by
    apply MvPolynomial.algHom_ext; intro i; simp [evalZPartial, evalZ]
  exact AlgHom.congr_fun h p

/-- Single-variable `z`-substitution `X j ↦ X j * (1 - X j)` leaving other variables fixed. -/
noncomputable def substZAt {k : ℕ} (j : Fin k) :
    MvPolynomial (Fin k) ℤ →ₐ[ℤ] MvPolynomial (Fin k) ℤ :=
  MvPolynomial.aeval (fun i : Fin k => if i = j then zVar j else X i)

/-- Equivalence isolating variable `j : Fin k` into `Polynomial (MvPolynomial {i : Fin k // i ≠ j} ℤ)`. -/
noncomputable def isolateVarEquiv {k : ℕ} (j : Fin k) :
    MvPolynomial (Fin k) ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial {i : Fin k // i ≠ j} ℤ) :=
  (MvPolynomial.renameEquiv ℤ
    (Equiv.optionSubtypeNe j).symm).trans (MvPolynomial.optionEquivLeft ℤ _)

lemma isolateVarEquiv_X_self {k : ℕ} (j : Fin k) :
    isolateVarEquiv j (X j) = Polynomial.X := by
  simp [isolateVarEquiv]

lemma isolateVarEquiv_X_ne {k : ℕ} {j i : Fin k} (hij : i ≠ j) :
    isolateVarEquiv j (X i) = Polynomial.C (X ⟨i, hij⟩) := by
  simp [isolateVarEquiv, hij]

lemma isolateVarEquiv_wbFlip {k : ℕ} (j : Fin k) (p : MvPolynomial (Fin k) ℤ) :
    isolateVarEquiv j (wbAction (wbFlip j) p) = (isolateVarEquiv j p).comp (1 - Polynomial.X) := by
  let φ₁ : MvPolynomial (Fin k) ℤ →ₐ[ℤ] Polynomial (MvPolynomial {i : Fin k // i ≠ j} ℤ) :=
    (isolateVarEquiv j).toAlgHom.comp (wbAction (wbFlip j))
  let φ₂ : MvPolynomial (Fin k) ℤ →ₐ[ℤ] Polynomial (MvPolynomial {i : Fin k // i ≠ j} ℤ) :=
    (Polynomial.aeval (1 - Polynomial.X : Polynomial (MvPolynomial {i : Fin k // i ≠ j} ℤ))).restrictScalars ℤ
      |>.comp (isolateVarEquiv j).toAlgHom
  have h12 : φ₁ = φ₂ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [φ₁, φ₂, AlgHom.comp_apply, AlgHom.coe_restrictScalars', wbAction_X, wbFlip]
    by_cases hij : i = j
    · subst hij
      simp [flipExpr, isolateVarEquiv_X_self]
    · simp [flipExpr, hij, isolateVarEquiv_X_ne hij]
  have hval := AlgHom.congr_fun h12 p
  simpa [φ₁, φ₂, Polynomial.aeval_def, Polynomial.comp] using hval

lemma isolateVarEquiv_substZAt {k : ℕ} (j : Fin k) (p : MvPolynomial (Fin k) ℤ) :
    isolateVarEquiv j (substZAt j p) =
      (isolateVarEquiv j p).comp (Polynomial.X * (1 - Polynomial.X)) := by
  let φ₁ : MvPolynomial (Fin k) ℤ →ₐ[ℤ] Polynomial (MvPolynomial {i : Fin k // i ≠ j} ℤ) :=
    (isolateVarEquiv j).toAlgHom.comp (substZAt j)
  let φ₂ : MvPolynomial (Fin k) ℤ →ₐ[ℤ] Polynomial (MvPolynomial {i : Fin k // i ≠ j} ℤ) :=
    (Polynomial.aeval (Polynomial.X * (1 - Polynomial.X) :
        Polynomial (MvPolynomial {i : Fin k // i ≠ j} ℤ))).restrictScalars ℤ
      |>.comp (isolateVarEquiv j).toAlgHom
  have h12 : φ₁ = φ₂ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [φ₁, φ₂, AlgHom.comp_apply, AlgHom.coe_restrictScalars', substZAt, aeval_X]
    by_cases hij : i = j
    · subst hij
      simp [zVar, isolateVarEquiv_X_self]
    · simp [hij, isolateVarEquiv_X_ne hij]
  have hval := AlgHom.congr_fun h12 p
  simpa [φ₁, φ₂, Polynomial.aeval_def, Polynomial.comp] using hval

lemma substZAt_injective {k : ℕ} (j : Fin k) :
    Function.Injective (substZAt (k := k) j) := by
  intro p q h
  have h1 := congrArg (isolateVarEquiv j) h
  rw [isolateVarEquiv_substZAt, isolateVarEquiv_substZAt] at h1
  exact (isolateVarEquiv j).injective (comp_z_injective h1)

lemma evalZPartial_succ {k : ℕ} {m : ℕ} (hm : m < k) (p : MvPolynomial (Fin k) ℤ) :
    evalZPartial (m + 1) p = evalZPartial m (substZAt ⟨m, hm⟩ p) := by
  have h : evalZPartial (k := k) (m + 1) = (evalZPartial m).comp (substZAt ⟨m, hm⟩) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, evalZPartial, substZAt, aeval_X]
    by_cases hi : i = ⟨m, hm⟩
    · subst hi; simp [zVar]
    · have hne : i.val ≠ m := fun hval => hi (Fin.ext hval)
      have hlt : (i.val < m + 1) ↔ (i.val < m) := by omega
      simp [hi, hlt]
  exact AlgHom.congr_fun h p

lemma evalZ_injective {k : ℕ} : Function.Injective (evalZ (R := ℤ) (k := k)) := by
  have hpart : ∀ m ≤ k, Function.Injective (evalZPartial (k := k) m) := by
    intro m
    induction m with
    | zero =>
      intro _ p q h; simpa [evalZPartial_zero] using h
    | succ m ih =>
      intro hm p q h
      rw [evalZPartial_succ (by omega), evalZPartial_succ (by omega)] at h
      exact substZAt_injective ⟨m, by omega⟩ (ih (by omega) h)
  intro p q h
  rw [← evalZPartial_full, ← evalZPartial_full] at h
  exact hpart k le_rfl h

/-- Every polynomial alternating under all single-variable reflections `x_i ↦ 1 - x_i`
factors as `(∏ (1 - 2 x_i)) * evalZ Q`. -/
lemma odd_all_vars_decomp {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (hodd : ∀ i : Fin k, wbAction (wbFlip i) P = -P) :
    ∃ Q : MvPolynomial (Fin k) ℤ, P = (∏ i : Fin k, (1 - 2 * X i)) * evalZ Q := by
  suffices hstep : ∀ m ≤ k, ∃ Q : MvPolynomial (Fin k) ℤ,
      P = (∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < m), (1 - 2 * X i)) * evalZPartial m Q ∧
      (∀ j : Fin k, m ≤ j.val → wbAction (wbFlip j) Q = -Q) by
    rcases hstep k le_rfl with ⟨Q, hQ, _⟩
    have hfilt : Finset.univ.filter (fun i : Fin k => i.val < k) = Finset.univ := by
      ext i; simp
    rw [hfilt, evalZPartial_full] at hQ
    exact ⟨Q, hQ⟩
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨P, ?_, fun j _ => hodd j⟩
    have hfilt : Finset.univ.filter (fun i : Fin k => i.val < 0) = ∅ := by ext i; simp
    rw [hfilt, Finset.prod_empty, one_mul, evalZPartial_zero]
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨Q, hQ, hQodd⟩
    let j₀ : Fin k := ⟨m, by omega⟩
    have hodd_j0 : (isolateVarEquiv j₀ Q).comp (1 - Polynomial.X) = -isolateVarEquiv j₀ Q := by
      rw [← isolateVarEquiv_wbFlip, hQodd j₀ le_rfl, map_neg]
    rcases odd_z_decomp (isolateVarEquiv j₀ Q) hodd_j0 with ⟨q, hq⟩
    let Q' : MvPolynomial (Fin k) ℤ := (isolateVarEquiv j₀).symm q
    have hQeq : Q = (1 - 2 * X j₀) * substZAt j₀ Q' := by
      apply (isolateVarEquiv j₀).injective
      rw [map_mul, map_sub, map_one, map_mul, map_ofNat, isolateVarEquiv_X_self,
        isolateVarEquiv_substZAt, AlgEquiv.apply_symm_apply]
      exact hq
    have hQ'_odd : ∀ j : Fin k, m + 1 ≤ j.val → wbAction (wbFlip j) Q' = -Q' := by
      intro j hj
      have hne : j ≠ j₀ := fun heq => by have := congrArg Fin.val heq; simp [j₀] at this; omega
      have h1 : wbAction (wbFlip j) (1 - 2 * X j₀ : MvPolynomial (Fin k) ℤ) = 1 - 2 * X j₀ := by
        simp [map_ofNat, wbAction_X, wbFlip, flipExpr, Ne.symm hne]
      have hcomm : wbAction (wbFlip j) (substZAt j₀ Q') = substZAt j₀ (wbAction (wbFlip j) Q') := by
        have hc : (wbAction (wbFlip j)).comp (substZAt j₀) =
            (substZAt j₀).comp (wbAction (wbFlip j)) := by
          apply MvPolynomial.algHom_ext
          intro i
          simp only [AlgHom.comp_apply, substZAt, aeval_X, wbAction_X, wbFlip]
          by_cases hi1 : i = j₀
          · subst hi1; simp [zVar, flipExpr, Ne.symm hne, wbAction_X]
          · by_cases hi2 : i = j
            · subst hi2; simp [wbAction_X, flipExpr, hi1]
            · simp [wbAction_X, flipExpr, hi1, hi2]
        exact AlgHom.congr_fun hc Q'
      have h2 : (1 - 2 * X j₀) * substZAt j₀ (wbAction (wbFlip j) Q') =
          (1 - 2 * X j₀) * substZAt j₀ (-Q') := by
        calc (1 - 2 * X j₀) * substZAt j₀ (wbAction (wbFlip j) Q')
            = wbAction (wbFlip j) ((1 - 2 * X j₀) * substZAt j₀ Q') := by
              rw [map_mul, h1, hcomm]
          _ = wbAction (wbFlip j) Q := by rw [← hQeq]
          _ = -Q := hQodd j (by omega)
          _ = (1 - 2 * X j₀) * substZAt j₀ (-Q') := by rw [hQeq, map_neg]; ring
      have hnz : (1 - 2 * X j₀ : MvPolynomial (Fin k) ℤ) ≠ 0 := by
        intro h0
        have := congrArg (isolateVarEquiv j₀) h0
        simp only [map_sub, map_one, map_mul, map_ofNat, isolateVarEquiv_X_self, map_zero] at this
        exact poly_one_sub_two_x_ne_zero this
      exact substZAt_injective j₀ (mul_left_cancel₀ hnz h2)
    refine ⟨Q', ?_, hQ'_odd⟩
    have hfilt : Finset.univ.filter (fun i : Fin k => i.val < m + 1) =
        insert j₀ (Finset.univ.filter (fun i : Fin k => i.val < m)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j₀]; omega
    have hnm : j₀ ∉ Finset.univ.filter (fun i : Fin k => i.val < m) := by simp [j₀]
    rw [hfilt, Finset.prod_insert hnm, evalZPartial_succ (by omega)]
    have hev : evalZPartial m (1 - 2 * X j₀) = 1 - 2 * X j₀ := by
      rw [map_sub, map_one, map_mul, map_ofNat]
      simp [evalZPartial, j₀]
    rw [hQ, hQeq, map_mul, hev]
    ring

/-- Vandermonde divisibility over `ℤ`: any `S_k`-alternating polynomial in `ℤ[z_1, ..., z_k]`
is divisible by `∏_{i < j} (z_i - z_j)`, and the quotient is symmetric. -/
lemma vandermonde_dvd_of_alternating {k : ℕ} (Q : MvPolynomial (Fin k) ℤ)
    (halt : ∀ π : Equiv.Perm (Fin k), MvPolynomial.rename π Q = (Equiv.Perm.sign π : ℤ) • Q) :
    ∃ S : MvPolynomial (Fin k) ℤ, S.IsSymmetric ∧
      Q = (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (X i - X j)) * S := by
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)
  have hprod_eq :
      (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (X i - X j : MvPolynomial (Fin k) ℤ)) =
      ∏ p ∈ pairs, (X p.1 - X p.2) := by
    have hfilt : ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))).filter
        (fun p : Fin k × Fin k => p.1 < p.2) = pairs := by ext p; simp [pairs]
    rw [← hfilt, Finset.prod_filter, Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
  -- Substitution `X a ↦ X b` (leaving all other variables fixed)
  let eqSub (a b : Fin k) : MvPolynomial (Fin k) ℤ →ₐ[ℤ] MvPolynomial (Fin k) ℤ :=
    MvPolynomial.aeval (fun t : Fin k => if t = a then X b else X t)
  -- `eqSub a b Q = 0` for `a ≠ b`
  have heqSub_Q : ∀ a b : Fin k, a ≠ b → eqSub a b Q = 0 := by
    intro a b hab
    have hcomp : (eqSub a b).comp (MvPolynomial.rename (Equiv.swap a b)) = eqSub a b := by
      apply MvPolynomial.algHom_ext
      intro t
      simp only [AlgHom.comp_apply, rename_X, eqSub, aeval_X]
      by_cases h1 : t = a
      · subst h1; simp [Equiv.swap_apply_left, Ne.symm hab]
      · by_cases h2 : t = b
        · subst h2; simp [Equiv.swap_apply_right]
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1]
    have hval := AlgHom.congr_fun hcomp Q
    simp only [AlgHom.comp_apply] at hval
    rw [halt (Equiv.swap a b), Equiv.Perm.sign_swap hab, Units.val_neg, Units.val_one,
      neg_one_smul, map_neg] at hval
    -- `- eqSub a b Q = eqSub a b Q` over `ℤ` (char 0) implies `eqSub a b Q = 0`
    have h2 : (2 : ℤ) • eqSub a b Q = 0 := by
      rw [two_zsmul]; exact add_eq_zero_iff_eq_neg.mpr hval.symm
    exact smul_eq_zero.mp h2 |>.resolve_left (by norm_num)
  -- `eqSub a b (X r - X s) ≠ 0` whenever `a < b`, `r < s`, and `(r, s) ≠ (a, b)`
  have heqSub_ne : ∀ {a b r s : Fin k}, a < b → r < s → (r, s) ≠ (a, b) →
      eqSub a b (X r - X s) ≠ 0 := by
    intro a b r s hab hrs hne h0
    simp only [eqSub, map_sub, aeval_X] at h0
    have heq : (if r = a then (X b : MvPolynomial (Fin k) ℤ) else X r) =
        (if s = a then X b else X s) := sub_eq_zero.mp h0
    have hXinj : Function.Injective (X : Fin k → MvPolynomial (Fin k) ℤ) := by
      intro u v huv
      have h1 := congrArg (MvPolynomial.eval (fun t => if t = u then (1 : ℤ) else 0)) huv
      simp only [eval_X, ↓reduceIte] at h1
      by_contra hne'
      simp [Ne.symm hne'] at h1
    by_cases hr : r = a
    · by_cases hs : s = a
      · subst hr hs; exact lt_irrefl _ hrs
      · simp only [hr, hs, ↓reduceIte] at heq
        have hbs := hXinj heq
        subst hr hbs; exact hne rfl
    · by_cases hs : s = a
      · simp only [hr, hs, ↓reduceIte] at heq
        have hrb := hXinj heq
        subst hs hrb; exact lt_asymm hab hrs
      · simp only [hr, hs, ↓reduceIte] at heq
        have hrs' := hXinj heq
        subst hrs'; exact lt_irrefl _ hrs
  have hdvd_of_eqSub : ∀ {a b : Fin k}, a ≠ b → ∀ R : MvPolynomial (Fin k) ℤ,
      eqSub a b R = 0 → (X a - X b) ∣ R := by
    intro a b hab R hR
    let q : Polynomial (MvPolynomial {i : Fin k // i ≠ a} ℤ) := isolateVarEquiv a R
    have hroot : q.eval (X ⟨b, hab.symm⟩) = 0 := by
      let ψ : MvPolynomial (Fin k) ℤ →ₐ[ℤ] MvPolynomial {i : Fin k // i ≠ a} ℤ :=
        MvPolynomial.aeval (fun t : Fin k => if h : t = a then X ⟨b, hab.symm⟩ else X ⟨t, h⟩)
      have hψ1 : ψ = ((Polynomial.aeval (X ⟨b, hab.symm⟩ : MvPolynomial {i : Fin k // i ≠ a} ℤ)).restrictScalars ℤ).comp
          (isolateVarEquiv a).toAlgHom := by
        apply MvPolynomial.algHom_ext
        intro t
        simp only [ψ, aeval_X, AlgHom.comp_apply, AlgHom.coe_restrictScalars']
        by_cases h : t = a
        · subst h; simp [isolateVarEquiv_X_self]
        · simp [h, isolateVarEquiv_X_ne h]
      have hψ2 : ψ = ψ.comp (eqSub a b) := by
        apply MvPolynomial.algHom_ext
        intro t
        simp only [ψ, eqSub, AlgHom.comp_apply, aeval_X]
        by_cases h : t = a
        · subst h; simp [hab.symm]
        · simp [h]
      have hv1 := AlgHom.congr_fun hψ1 R
      have hv2 := AlgHom.congr_fun hψ2 R
      simp only [AlgHom.comp_apply, hR, map_zero] at hv2
      rw [hv2] at hv1
      change Polynomial.eval₂ (RingHom.id _) (X ⟨b, hab.symm⟩) q = 0
      simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', Polynomial.aeval_def,
        Algebra.algebraMap_self] at hv1
      exact hv1.symm
    have hdvd : (Polynomial.X - Polynomial.C (X ⟨b, hab.symm⟩)) ∣ q :=
      Polynomial.dvd_iff_isRoot.mpr hroot
    rcases hdvd with ⟨u, hu⟩
    refine ⟨(isolateVarEquiv a).symm u, ?_⟩
    apply (isolateVarEquiv a).injective
    rw [map_mul, map_sub, isolateVarEquiv_X_self, isolateVarEquiv_X_ne hab.symm,
      AlgEquiv.apply_symm_apply]
    exact hu
  -- Induct on subsets `T ⊆ pairs` to prove `(∏ p ∈ T, (X p.1 - X p.2)) ∣ Q`
  have hdvd_sub : ∀ T : Finset (Fin k × Fin k), T ⊆ pairs → (∏ p ∈ T, (X p.1 - X p.2)) ∣ Q := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hps ih =>
      intro hsub
      have hp : p ∈ pairs := hsub (Finset.mem_insert_self p s)
      have hs_sub : s ⊆ pairs := Finset.Subset.trans (Finset.subset_insert p s) hsub
      rcases ih hs_sub with ⟨R, hR⟩
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have h0 : eqSub p.1 p.2 Q = 0 := heqSub_Q p.1 p.2 (ne_of_lt hp_lt)
      rw [hR, map_mul, map_prod] at h0
      have hprod_nz : (∏ q ∈ s, eqSub p.1 p.2 (X q.1 - X q.2)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro q hq
        have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp (hs_sub hq)).2
        have hqp : q ≠ p := fun h => hps (h ▸ hq)
        exact heqSub_ne hp_lt hq_lt hqp
      have hR0 : eqSub p.1 p.2 R = 0 := (mul_eq_zero.mp h0).resolve_left hprod_nz
      rcases hdvd_of_eqSub (ne_of_lt hp_lt) R hR0 with ⟨W, hW⟩
      refine ⟨W, ?_⟩
      rw [Finset.prod_insert hps, hR, hW]; ring
  rcases hdvd_sub pairs Finset.Subset.rfl with ⟨S, hS⟩
  rw [← hprod_eq] at hS
  -- Show `S.IsSymmetric`
  have hV_nz : (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
      (X i - X j : MvPolynomial (Fin k) ℤ)) ≠ 0 := by
    rw [hprod_eq, Finset.prod_ne_zero_iff]
    intro p hp h0
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have h1 := congrArg (MvPolynomial.eval (fun t : Fin k => (t.val : ℤ))) h0
    simp only [map_sub, eval_X, map_zero] at h1
    have : p.1.val = p.2.val := by omega
    exact ne_of_lt hp_lt (Fin.ext this)
  have hV_alt : ∀ π : Equiv.Perm (Fin k),
      MvPolynomial.rename π (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
        (X i - X j : MvPolynomial (Fin k) ℤ)) =
      (Equiv.Perm.sign π : ℤ) • (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
        (X i - X j : MvPolynomial (Fin k) ℤ)) := by
    intro π
    rw [← det_revVandermonde (fun j : Fin k => (X j : MvPolynomial (Fin k) ℤ)),
      AlgHom.map_det]
    have hmat : (MvPolynomial.rename π).mapMatrix
        (Matrix.of fun i j : Fin k => (X j : MvPolynomial (Fin k) ℤ) ^ (k - 1 - i.val)) =
        (Matrix.of fun i j : Fin k => (X j : MvPolynomial (Fin k) ℤ) ^ (k - 1 - i.val)).submatrix id π := by
      ext i j; simp
    rw [hmat, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose, zsmul_eq_mul]
  refine ⟨S, ?_, hS⟩
  intro π
  have h1 : (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
      (X i - X j : MvPolynomial (Fin k) ℤ)) * MvPolynomial.rename π S =
      (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
        (X i - X j : MvPolynomial (Fin k) ℤ)) * S := by
    have h2 : MvPolynomial.rename π Q = (Equiv.Perm.sign π : ℤ) • Q := halt π
    rw [hS, map_mul, hV_alt π] at h2
    -- Multiply by `sign π` (whose square is 1)
    have hsq : (Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign π : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    have h3 := congrArg (fun x => (Equiv.Perm.sign π : ℤ) • x) h2
    simp only [smul_mul_assoc, smul_smul, hsq, one_smul] at h3
    exact h3
  exact mul_left_cancel₀ hV_nz h1

/-- **Lemma 3.3 (Part 1, `paper.tex`):** Every `W(B_k)`-alternating polynomial `P ∈ ℤ[x_1, ..., x_k]`
equals `Δ * evalZ Q` for a unique symmetric polynomial `Q ∈ ℤ[z_1, ..., z_k]`. -/
theorem wb_antisym_eq_delta_mul_evalZ {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (halt : IsWBAlternating P) :
    ∃ Q : MvPolynomial (Fin k) ℤ, Q.IsSymmetric ∧ P = polyDelta k * evalZ Q := by
  have hodd : ∀ i : Fin k, wbAction (wbFlip i) P = -P := by
    intro i
    have h := halt (wbFlip i)
    rw [wbSign_flip i] at h
    simpa using h
  rcases odd_all_vars_decomp P hodd with ⟨R, hR⟩
  have hR_alt : ∀ π : Equiv.Perm (Fin k),
      MvPolynomial.rename π R = (Equiv.Perm.sign π : ℤ) • R := by
    intro π
    apply evalZ_injective
    have hlin_inv : wbAction (wbPerm π) (∏ i : Fin k, (1 - 2 * X i : MvPolynomial (Fin k) ℤ)) =
        ∏ i : Fin k, (1 - 2 * X i) := by
      rw [map_prod]
      refine Fintype.prod_equiv π _ _ fun i => ?_
      rw [map_sub, map_one, map_mul, map_ofNat, wbAction_X]
      simp [wbPerm, flipExpr]
    have hlin_nz : (∏ i : Fin k, (1 - 2 * X i : MvPolynomial (Fin k) ℤ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _ h0
      have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h0
      simp at this
    have hact := halt (wbPerm π)
    rw [wbSign_perm, hR, map_mul, hlin_inv, wbAction_evalZ] at hact
    have hact' : (∏ i : Fin k, (1 - 2 * X i)) * evalZ (MvPolynomial.rename π R) =
        (∏ i : Fin k, (1 - 2 * X i)) * evalZ ((Equiv.Perm.sign π : ℤ) • R) := by
      rw [map_smul, mul_smul_comm]
      simpa [wbPerm] using hact
    exact mul_left_cancel₀ hlin_nz hact'
  rcases vandermonde_dvd_of_alternating R hR_alt with ⟨Q, hQsym, hQ⟩
  refine ⟨Q, hQsym, ?_⟩
  rw [hR, hQ, map_mul, map_prod]
  unfold polyDelta
  rw [mul_assoc]
  congr 1
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [evalZ]

/-- `polyDelta k` is nonzero in `MvPolynomial (Fin k) ℤ`. -/
lemma polyDelta_ne_zero (k : ℕ) : polyDelta k ≠ 0 := by
  unfold polyDelta
  intro h0
  -- Evaluate at `x_i = i + 1` (Wait: `1 - 2(i+1) = -(2i+1) ≠ 0` and `z_i = (i+1)(-i) = -i(i+1)` strictly decreasing!)
  have hev := congrArg (MvPolynomial.eval (fun i : Fin k => (i.val + 1 : ℤ))) h0
  simp only [map_mul, map_prod, map_sub, map_one, map_ofNat, eval_X, map_zero, zVar] at hev
  rcases mul_eq_zero.mp hev with h1 | h2
  · rw [Finset.prod_eq_zero_iff] at h1
    rcases h1 with ⟨i, _, hi⟩
    omega
  · rw [Finset.prod_eq_zero_iff] at h2
    rcases h2 with ⟨i, _, hi⟩
    rw [Finset.prod_eq_zero_iff] at hi
    rcases hi with ⟨j, hj, hij⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
    -- `(i+1)(-i) - (j+1)(-j) = j(j+1) - i(i+1) > 0` for `i < j`
    nlinarith

/-! ### Individual Degree Bounds (`degreeOf`) -/

/-- `isolateVarEquiv j` preserves individual degree: `(isolateVarEquiv j p).natDegree = p.degreeOf j`. -/
lemma natDegree_isolateVarEquiv {k : ℕ} (j : Fin k) (p : MvPolynomial (Fin k) ℤ) :
    (isolateVarEquiv j p).natDegree = p.degreeOf j :=
  (MvPolynomial.degreeOf_eq_natDegree j p).symm

/-- In `MvPolynomial (Fin k) ℤ`, `degreeOf j (p * q) = degreeOf j p + degreeOf j q` for nonzero `p, q`. -/
lemma degreeOf_mul_eq {k : ℕ} (j : Fin k) {p q : MvPolynomial (Fin k) ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).degreeOf j = p.degreeOf j + q.degreeOf j := by
  rw [← natDegree_isolateVarEquiv, ← natDegree_isolateVarEquiv, ← natDegree_isolateVarEquiv, map_mul]
  exact Polynomial.natDegree_mul
    (fun h => hp ((isolateVarEquiv j).injective (by rw [h, map_zero])))
    (fun h => hq ((isolateVarEquiv j).injective (by rw [h, map_zero])))

lemma degreeOf_prod_eq {k : ℕ} {ι : Type*} (j : Fin k) (s : Finset ι)
    (f : ι → MvPolynomial (Fin k) ℤ) (hf : ∀ a ∈ s, f a ≠ 0) :
    (∏ a ∈ s, f a).degreeOf j = ∑ a ∈ s, (f a).degreeOf j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    have ha : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs : (∏ b ∈ s, f b) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [degreeOf_mul_eq j ha hs, ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

lemma degreeOf_sub_le {k : ℕ} (j : Fin k) (p q : MvPolynomial (Fin k) ℤ) :
    (p - q).degreeOf j ≤ max (p.degreeOf j) (q.degreeOf j) := by
  rw [← natDegree_isolateVarEquiv, ← natDegree_isolateVarEquiv, ← natDegree_isolateVarEquiv, map_sub]
  exact Polynomial.natDegree_sub_le _ _

lemma degreeOf_add_le {k : ℕ} (j : Fin k) (p q : MvPolynomial (Fin k) ℤ) :
    (p + q).degreeOf j ≤ max (p.degreeOf j) (q.degreeOf j) := by
  rw [← natDegree_isolateVarEquiv, ← natDegree_isolateVarEquiv, ← natDegree_isolateVarEquiv, map_add]
  exact Polynomial.natDegree_add_le _ _

lemma degreeOf_sum_le {k : ℕ} {ι : Type*} (j : Fin k) (s : Finset ι)
    (f : ι → MvPolynomial (Fin k) ℤ) (d : ℕ) (hf : ∀ a ∈ s, (f a).degreeOf j ≤ d) :
    (∑ a ∈ s, f a).degreeOf j ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    calc (f a + ∑ b ∈ s, f b).degreeOf j
        ≤ max ((f a).degreeOf j) ((∑ b ∈ s, f b).degreeOf j) := degreeOf_add_le j _ _
      _ ≤ d := max_le (hf a (Finset.mem_insert_self a s))
          (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma degreeOf_mul_le {k : ℕ} (j : Fin k) (p q : MvPolynomial (Fin k) ℤ) :
    (p * q).degreeOf j ≤ p.degreeOf j + q.degreeOf j := by
  rw [← natDegree_isolateVarEquiv, ← natDegree_isolateVarEquiv, ← natDegree_isolateVarEquiv, map_mul]
  exact Polynomial.natDegree_mul_le

lemma degreeOf_prod_le {k : ℕ} {ι : Type*} (j : Fin k) (s : Finset ι)
    (f : ι → MvPolynomial (Fin k) ℤ) :
    (∏ a ∈ s, f a).degreeOf j ≤ ∑ a ∈ s, (f a).degreeOf j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    calc (f a * ∏ b ∈ s, f b).degreeOf j
        ≤ (f a).degreeOf j + (∏ b ∈ s, f b).degreeOf j := degreeOf_mul_le j _ _
      _ ≤ (f a).degreeOf j + ∑ b ∈ s, (f b).degreeOf j := Nat.add_le_add_left ih _

lemma degreeOf_pow_le {k : ℕ} (j : Fin k) (p : MvPolynomial (Fin k) ℤ) (m : ℕ) :
    (p ^ m).degreeOf j ≤ m * p.degreeOf j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    calc (p ^ m * p).degreeOf j ≤ (p ^ m).degreeOf j + p.degreeOf j := degreeOf_mul_le j _ _
      _ ≤ m * p.degreeOf j + p.degreeOf j := Nat.add_le_add_right ih _
      _ = (m + 1) * p.degreeOf j := by ring

lemma degreeOf_one_sub_two_X {k : ℕ} (i j : Fin k) :
    ((1 - 2 * X i : MvPolynomial (Fin k) ℤ)).degreeOf j = if i = j then 1 else 0 := by
  rw [← natDegree_isolateVarEquiv]
  simp only [map_sub, map_one, map_mul, map_ofNat]
  by_cases hij : i = j
  · subst hij
    rw [isolateVarEquiv_X_self, poly_one_sub_two_x_natDegree]; simp
  · rw [isolateVarEquiv_X_ne hij]
    have hconst : (1 - 2 * Polynomial.C (X ⟨i, hij⟩) :
        Polynomial (MvPolynomial {t : Fin k // t ≠ j} ℤ)) =
        Polynomial.C (1 - 2 * X ⟨i, hij⟩) := by
      rw [map_sub, map_one, map_mul, map_ofNat]
    rw [hconst, Polynomial.natDegree_C]; simp [hij]

lemma degreeOf_zVar_sub_zVar {k : ℕ} {a b : Fin k} (hab : a ≠ b) (j : Fin k) :
    ((zVar a - zVar b : MvPolynomial (Fin k) ℤ)).degreeOf j =
      if j = a ∨ j = b then 2 else 0 := by
  rw [← natDegree_isolateVarEquiv]
  unfold zVar
  simp only [map_sub, map_mul, map_one]
  by_cases hja : j = a
  · subst hja
    rw [isolateVarEquiv_X_self, isolateVarEquiv_X_ne hab.symm]
    have h1 : (Polynomial.X * (1 - Polynomial.X) -
        Polynomial.C (X ⟨b, hab.symm⟩) * (1 - Polynomial.C (X ⟨b, hab.symm⟩)) :
        Polynomial (MvPolynomial {t : Fin k // t ≠ j} ℤ)) =
        Polynomial.X * (1 - Polynomial.X) +
          Polynomial.C (-(X ⟨b, hab.symm⟩ * (1 - X ⟨b, hab.symm⟩))) := by
      simp [sub_eq_add_neg]
    rw [h1]
    have hlt : (Polynomial.C (-(X ⟨b, hab.symm⟩ * (1 - X ⟨b, hab.symm⟩)) :
        MvPolynomial {t : Fin k // t ≠ j} ℤ)).natDegree <
        (Polynomial.X * (1 - Polynomial.X) :
        Polynomial (MvPolynomial {t : Fin k // t ≠ j} ℤ)).natDegree := by
      rw [Polynomial.natDegree_C, poly_x_mul_one_sub_x_natDegree]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, poly_x_mul_one_sub_x_natDegree]
    simp
  · by_cases hjb : j = b
    · subst hjb
      rw [isolateVarEquiv_X_self, isolateVarEquiv_X_ne hab]
      have h1 : (Polynomial.C (X ⟨a, hab⟩) * (1 - Polynomial.C (X ⟨a, hab⟩)) -
          Polynomial.X * (1 - Polynomial.X) :
          Polynomial (MvPolynomial {t : Fin k // t ≠ j} ℤ)) =
          -(Polynomial.X * (1 - Polynomial.X)) +
            Polynomial.C (X ⟨a, hab⟩ * (1 - X ⟨a, hab⟩)) := by
        simp [sub_eq_add_neg, add_comm]
      rw [h1]
      have hlt : (Polynomial.C (X ⟨a, hab⟩ * (1 - X ⟨a, hab⟩) :
          MvPolynomial {t : Fin k // t ≠ j} ℤ)).natDegree <
          (-(Polynomial.X * (1 - Polynomial.X)) :
          Polynomial (MvPolynomial {t : Fin k // t ≠ j} ℤ)).natDegree := by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_neg, poly_x_mul_one_sub_x_natDegree]; omega
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_neg,
        poly_x_mul_one_sub_x_natDegree]
      simp [hja]
    · rw [isolateVarEquiv_X_ne (Ne.symm hja), isolateVarEquiv_X_ne (Ne.symm hjb)]
      have hconst : (Polynomial.C (X ⟨a, Ne.symm hja⟩) * (1 - Polynomial.C (X ⟨a, Ne.symm hja⟩)) -
          Polynomial.C (X ⟨b, Ne.symm hjb⟩) * (1 - Polynomial.C (X ⟨b, Ne.symm hjb⟩)) :
          Polynomial (MvPolynomial {t : Fin k // t ≠ j} ℤ)) =
          Polynomial.C (X ⟨a, Ne.symm hja⟩ * (1 - X ⟨a, Ne.symm hja⟩) -
            X ⟨b, Ne.symm hjb⟩ * (1 - X ⟨b, Ne.symm hjb⟩)) := by simp
      rw [hconst, Polynomial.natDegree_C]
      simp [hja, hjb]

/-- Individual degree of `polyDelta k` in every variable `x_j` is `2k - 1`. -/
lemma degreeOf_polyDelta {k : ℕ} (j : Fin k) : (polyDelta k).degreeOf j = 2 * k - 1 := by
  unfold polyDelta
  have h1_nz : (∏ i : Fin k, (1 - 2 * X i : MvPolynomial (Fin k) ℤ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _ h0
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h0; simp at this
  have h2_nz : (∏ i : Fin k, ∏ r ∈ Finset.univ.filter (fun r : Fin k => i < r),
      (zVar i - zVar r : MvPolynomial (Fin k) ℤ)) ≠ 0 := by
    intro h0
    have hdelta := polyDelta_ne_zero k
    unfold polyDelta at hdelta
    exact hdelta (by rw [h0, mul_zero])
  rw [degreeOf_mul_eq j h1_nz h2_nz]
  have hdeg1 : (∏ i : Fin k, (1 - 2 * X i : MvPolynomial (Fin k) ℤ)).degreeOf j = 1 := by
    rw [degreeOf_prod_eq j Finset.univ _ (fun i _ h0 => by
      have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h0; simp at this)]
    simp_rw [degreeOf_one_sub_two_X]
    simp
  have hdeg2 : (∏ i : Fin k, ∏ r ∈ Finset.univ.filter (fun r : Fin k => i < r),
      (zVar i - zVar r : MvPolynomial (Fin k) ℤ)).degreeOf j = 2 * (k - 1) := by
    rw [degreeOf_prod_eq j Finset.univ _ (fun i _ h0 => by
      rw [Finset.prod_eq_zero_iff] at h0
      rcases h0 with ⟨r, hr, hzr⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hd := degreeOf_zVar_sub_zVar (ne_of_lt hr) i
      rw [hzr, degreeOf_zero] at hd
      simp at hd)]
    have hinner : ∀ i : Fin k,
        (∏ r ∈ Finset.univ.filter (fun r : Fin k => i < r),
          (zVar i - zVar r : MvPolynomial (Fin k) ℤ)).degreeOf j =
        ∑ r ∈ Finset.univ.filter (fun r : Fin k => i < r), if j = i ∨ j = r then 2 else 0 := by
      intro i
      rw [degreeOf_prod_eq j _ _ (fun r hr hzr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have hd := degreeOf_zVar_sub_zVar (ne_of_lt hr) i
        rw [hzr, degreeOf_zero] at hd; simp at hd)]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact degreeOf_zVar_sub_zVar (ne_of_lt hr) j
    simp_rw [hinner]
    -- Count pairs `(i, r)` with `i < r` and `(j = i ∨ j = r)`: exactly `k - 1` pairs (each `t ≠ j` pairs with `j`)
    have hsum_eq : (∑ i : Fin k, ∑ r ∈ Finset.univ.filter (fun r : Fin k => i < r),
          if j = i ∨ j = r then 2 else 0) =
        2 * (Finset.univ.filter (fun t : Fin k => t ≠ j)).card := by
      have hcard_lt : (Finset.univ.filter (fun r : Fin k => j < r)).card +
          (Finset.univ.filter (fun i : Fin k => i < j)).card =
          (Finset.univ.filter (fun t : Fin k => t ≠ j)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (h1 | h2); exact ne_of_gt h1; exact ne_of_lt h2
          · intro hne; rcases lt_or_gt_of_ne hne with h1 | h2; exact Or.inr h1; exact Or.inl h2
        · rw [Finset.disjoint_filter]; intro t _ h1 h2; exact lt_asymm h1 h2
      have hsplit : (∑ i : Fin k, ∑ r ∈ Finset.univ.filter (fun r : Fin k => i < r),
            if j = i ∨ j = r then 2 else 0) =
          (∑ r ∈ Finset.univ.filter (fun r : Fin k => j < r), 2) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => i < j), 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        congr 1
        · refine Finset.sum_congr rfl fun r _ => by simp
        · have hsub : Finset.univ.filter (fun i : Fin k => i < j) ⊆ Finset.univ.erase j := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_erase.mpr ⟨ne_of_lt hi, Finset.mem_univ i⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun i hi => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hne : j ≠ i := ne_of_gt hi
            have hmem : j ∈ Finset.univ.filter (fun r : Fin k => i < r) := by simp [hi]
            rw [← Finset.add_sum_erase _ _ hmem]
            simp only [or_true, ↓reduceIte]
            have hzero : ∑ r ∈ (Finset.univ.filter (fun r : Fin k => i < r)).erase j,
                (if j = i ∨ j = r then 2 else 0) = 0 := by
              refine Finset.sum_eq_zero fun r hr => ?_
              have hrne : r ≠ j := (Finset.mem_erase.mp hr).1
              simp [hne, Ne.symm hrne]
            rw [hzero, add_zero]
          · intro i hi hnot
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            refine Finset.sum_eq_zero fun r hr => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            have hne1 : j ≠ i := Ne.symm hi
            have hne2 : j ≠ r := fun h => hnot (h ▸ hr)
            simp [hne1, hne2]
      rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, ← add_mul,
        hcard_lt, mul_comm]
    rw [hsum_eq]
    have hcard_ne : (Finset.univ.filter (fun t : Fin k => t ≠ j)).card = k - 1 := by
      have h1 : Finset.univ.filter (fun t : Fin k => t ≠ j) = Finset.univ.erase j := by
        ext t; simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    rw [hcard_ne]
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 j)
  rw [hdeg1, hdeg2]; omega

/-- `degreeOf j (evalZ Q) = 2 * degreeOf j Q` in `ℤ[x_1, ..., x_k]`. -/
lemma degreeOf_evalZ {k : ℕ} (Q : MvPolynomial (Fin k) ℤ) (j : Fin k) :
    (evalZ Q).degreeOf j = 2 * Q.degreeOf j := by
  -- Use `evalZ = substZAt j ∘ evalZOther j` where `evalZOther j` doesn't touch variable `j`!
  let evalZOther : MvPolynomial (Fin k) ℤ →ₐ[ℤ] MvPolynomial (Fin k) ℤ :=
    MvPolynomial.aeval (fun i : Fin k => if i = j then X j else zVar i)
  have hcomp : evalZ (R := ℤ) (k := k) = (substZAt j).comp evalZOther := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, evalZ, evalZOther, substZAt, aeval_X]
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi, zVar]
  -- `evalZOther` preserves `degreeOf j` because it acts coefficient-wise on `isolateVarEquiv j`
  -- via the injective map `evalZ` on the remaining `k - 1` variables!
  have hother_deg : (evalZOther Q).degreeOf j = Q.degreeOf j := by
    -- Wait: we know `evalZOther` is injective on `MvPolynomial {i // i ≠ j} ℤ`!
    -- Even simpler: let `ψ : MvPolynomial {i // i ≠ j} ℤ →+* MvPolynomial {i // i ≠ j} ℤ` be `evalZ` on `{i // i ≠ j}`!
    let ψ : MvPolynomial {i : Fin k // i ≠ j} ℤ →ₐ[ℤ] MvPolynomial {i : Fin k // i ≠ j} ℤ :=
      MvPolynomial.aeval (fun i => X i * (1 - X i))
    have hψ_inj : Function.Injective ψ := by
      -- Transport `evalZ_injective` along `Fin (k - 1) ≃ {i : Fin k // i ≠ j}`
      let e : Fin (k - 1) ≃ {i : Fin k // i ≠ j} :=
        Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl])
      have htr : (MvPolynomial.renameEquiv ℤ e.symm).toAlgHom.comp ψ =
          (evalZ (R := ℤ) (k := k - 1)).comp (MvPolynomial.renameEquiv ℤ e.symm).toAlgHom := by
        apply MvPolynomial.algHom_ext
        intro i; simp [ψ, evalZ, zVar]
      intro a b hab
      have h1 := AlgHom.congr_fun htr a
      have h2 := AlgHom.congr_fun htr b
      simp only [AlgHom.comp_apply, hab] at h1 h2
      have h3 : evalZ (MvPolynomial.renameEquiv ℤ e.symm a) =
          evalZ (MvPolynomial.renameEquiv ℤ e.symm b) := h1.symm.trans h2
      exact (MvPolynomial.renameEquiv ℤ e.symm).injective (evalZ_injective h3)
    have hmap : isolateVarEquiv j (evalZOther Q) = (isolateVarEquiv j Q).map ψ.toRingHom := by
      let φ₁ : MvPolynomial (Fin k) ℤ →ₐ[ℤ] Polynomial (MvPolynomial {i : Fin k // i ≠ j} ℤ) :=
        (isolateVarEquiv j).toAlgHom.comp evalZOther
      let φ₂ : MvPolynomial (Fin k) ℤ →ₐ[ℤ] Polynomial (MvPolynomial {i : Fin k // i ≠ j} ℤ) :=
        (Polynomial.mapAlgHom ψ).comp (isolateVarEquiv j).toAlgHom
      have h12 : φ₁ = φ₂ := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [φ₁, φ₂, AlgHom.comp_apply, evalZOther, aeval_X, Polynomial.coe_mapAlgHom]
        by_cases hi : i = j
        · subst hi; simp [isolateVarEquiv_X_self]
        · simp [hi, zVar, isolateVarEquiv_X_ne hi, ψ]
      exact AlgHom.congr_fun h12 Q
    rw [← natDegree_isolateVarEquiv, ← natDegree_isolateVarEquiv, hmap]
    exact Polynomial.natDegree_map_eq_of_injective hψ_inj _
  rw [show evalZ Q = substZAt j (evalZOther Q) from AlgHom.congr_fun hcomp Q]
  rw [← natDegree_isolateVarEquiv, isolateVarEquiv_substZAt, Polynomial.natDegree_comp,
    poly_x_mul_one_sub_x_natDegree, natDegree_isolateVarEquiv, hother_deg, mul_comm]

/-- Individual degree bound on `polyDf k f`: `degreeOf j (polyDf k f) <= 2*k - 1 + D` when `∀ i, f i <= D`. -/
lemma degreeOf_polyDf_le {k D : ℕ} (f : Fin k → ℕ) (hf : ∀ i, f i ≤ D) (j : Fin k) :
    (polyDf k f).degreeOf j ≤ 2 * k - 1 + D := by
  unfold polyDf
  rw [Matrix.det_apply]
  refine degreeOf_sum_le j Finset.univ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  calc ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin k, matrixDf k f (σ i) i).degreeOf j
      ≤ ((Equiv.Perm.sign σ : MvPolynomial (Fin k) ℤ)).degreeOf j +
        (∏ i : Fin k, matrixDf k f (σ i) i).degreeOf j := degreeOf_mul_le j _ _
    _ ≤ 0 + ∑ i : Fin k, (matrixDf k f (σ i) i).degreeOf j := by
        refine Nat.add_le_add ?_ (degreeOf_prod_le j _ _)
        rw [← eq_intCast C, degreeOf_C]
    _ ≤ 2 * k - 1 + D := by
        rw [zero_add]
        have hent : ∀ i : Fin k, (matrixDf k f (σ i) i).degreeOf j ≤
            if i = j then 2 * k - 1 + D else 0 := by
          intro i
          unfold matrixDf
          simp only [Matrix.of_apply]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            have h1 : (X i ^ (k - 1 - (σ i).val) * (1 - X i) ^ (k + (σ i).val + f (σ i)) :
                MvPolynomial (Fin k) ℤ).degreeOf i ≤ 2 * k - 1 + D := by
              calc _ ≤ (X i ^ (k - 1 - (σ i).val) : MvPolynomial (Fin k) ℤ).degreeOf i +
                      ((1 - X i) ^ (k + (σ i).val + f (σ i)) : MvPolynomial (Fin k) ℤ).degreeOf i :=
                    degreeOf_mul_le i _ _
                _ ≤ (k - 1 - (σ i).val) * (X i : MvPolynomial (Fin k) ℤ).degreeOf i +
                    (k + (σ i).val + f (σ i)) * ((1 - X i : MvPolynomial (Fin k) ℤ)).degreeOf i :=
                    Nat.add_le_add (degreeOf_pow_le i _ _) (degreeOf_pow_le i _ _)
                _ ≤ (k - 1 - (σ i).val) * 1 + (k + (σ i).val + f (σ i)) * 1 := by
                    have hX : (X i : MvPolynomial (Fin k) ℤ).degreeOf i ≤ 1 := by simp
                    have h1X : ((1 - X i : MvPolynomial (Fin k) ℤ)).degreeOf i ≤ 1 := by
                      calc _ ≤ max ((1 : MvPolynomial (Fin k) ℤ).degreeOf i)
                              ((X i : MvPolynomial (Fin k) ℤ).degreeOf i) := degreeOf_sub_le i _ _
                        _ ≤ 1 := by simp
                    exact Nat.add_le_add (Nat.mul_le_mul_left _ hX) (Nat.mul_le_mul_left _ h1X)
                _ ≤ 2 * k - 1 + D := by have := hf (σ i); have := (σ i).isLt; omega
            have h2 : ((1 - X i) ^ (k - 1 - (σ i).val) * X i ^ (k + (σ i).val + f (σ i)) :
                MvPolynomial (Fin k) ℤ).degreeOf i ≤ 2 * k - 1 + D := by
              calc _ ≤ ((1 - X i) ^ (k - 1 - (σ i).val) : MvPolynomial (Fin k) ℤ).degreeOf i +
                      (X i ^ (k + (σ i).val + f (σ i)) : MvPolynomial (Fin k) ℤ).degreeOf i :=
                    degreeOf_mul_le i _ _
                _ ≤ (k - 1 - (σ i).val) * ((1 - X i : MvPolynomial (Fin k) ℤ)).degreeOf i +
                    (k + (σ i).val + f (σ i)) * (X i : MvPolynomial (Fin k) ℤ).degreeOf i :=
                    Nat.add_le_add (degreeOf_pow_le i _ _) (degreeOf_pow_le i _ _)
                _ ≤ (k - 1 - (σ i).val) * 1 + (k + (σ i).val + f (σ i)) * 1 := by
                    have hX : (X i : MvPolynomial (Fin k) ℤ).degreeOf i ≤ 1 := by simp
                    have h1X : ((1 - X i : MvPolynomial (Fin k) ℤ)).degreeOf i ≤ 1 := by
                      calc _ ≤ max ((1 : MvPolynomial (Fin k) ℤ).degreeOf i)
                              ((X i : MvPolynomial (Fin k) ℤ).degreeOf i) := degreeOf_sub_le i _ _
                        _ ≤ 1 := by simp
                    exact Nat.add_le_add (Nat.mul_le_mul_left _ h1X) (Nat.mul_le_mul_left _ hX)
                _ ≤ 2 * k - 1 + D := by have := hf (σ i); have := (σ i).isLt; omega
            exact le_trans (degreeOf_sub_le i _ _) (max_le h1 h2)
          · simp only [hij, ↓reduceIte]
            have hX : (X i : MvPolynomial (Fin k) ℤ).degreeOf j = 0 := by
              simp [degreeOf_X, Ne.symm hij]
            have h1X : ((1 - X i : MvPolynomial (Fin k) ℤ)).degreeOf j = 0 := by
              have hle := degreeOf_sub_le j (1 : MvPolynomial (Fin k) ℤ) (X i)
              simp [hX] at hle; exact hle
            have h1 : (X i ^ (k - 1 - (σ i).val) * (1 - X i) ^ (k + (σ i).val + f (σ i)) :
                MvPolynomial (Fin k) ℤ).degreeOf j = 0 := by
              have hle : _ ≤ (k - 1 - (σ i).val) * (X i : MvPolynomial (Fin k) ℤ).degreeOf j +
                  (k + (σ i).val + f (σ i)) * ((1 - X i : MvPolynomial (Fin k) ℤ)).degreeOf j :=
                le_trans (degreeOf_mul_le j _ _) (Nat.add_le_add (degreeOf_pow_le j _ _) (degreeOf_pow_le j _ _))
              simp [hX, h1X] at hle; exact hle
            have h2 : ((1 - X i) ^ (k - 1 - (σ i).val) * X i ^ (k + (σ i).val + f (σ i)) :
                MvPolynomial (Fin k) ℤ).degreeOf j = 0 := by
              have hle : _ ≤ (k - 1 - (σ i).val) * ((1 - X i : MvPolynomial (Fin k) ℤ)).degreeOf j +
                  (k + (σ i).val + f (σ i)) * (X i : MvPolynomial (Fin k) ℤ).degreeOf j :=
                le_trans (degreeOf_mul_le j _ _) (Nat.add_le_add (degreeOf_pow_le j _ _) (degreeOf_pow_le j _ _))
              simp [hX, h1X] at hle; exact hle
            have hle := degreeOf_sub_le j
              (X i ^ (k - 1 - (σ i).val) * (1 - X i) ^ (k + (σ i).val + f (σ i)))
              ((1 - X i) ^ (k - 1 - (σ i).val) * X i ^ (k + (σ i).val + f (σ i)))
            rw [h1, h2] at hle; simpa using hle
        calc ∑ i : Fin k, (matrixDf k f (σ i) i).degreeOf j
            ≤ ∑ i : Fin k, (if i = j then 2 * k - 1 + D else 0) :=
              Finset.sum_le_sum fun i _ => hent i
          _ = 2 * k - 1 + D := by simp

/-- **Lemma 3.3 (Complete Statement, `paper.tex`):**
For every `k >= 1` and `0 <= l <= k`, both `H_f / Δ` and `D_f / Δ` are symmetric polynomials
in `(z_1, ..., z_k)`, and `D_f / Δ` has individual `x_j`-degree at most `l + 1`. -/
theorem lemma_3_3_divisibility (k l : ℕ) :
    (∃ Q_H : MvPolynomial (Fin k) ℤ, Q_H.IsSymmetric ∧
      polyHf k (cutoffVec k l) = polyDelta k * evalZ Q_H) ∧
    (∃ Q_D : MvPolynomial (Fin k) ℤ, Q_D.IsSymmetric ∧
      polyDf k (cutoffVec k l) = polyDelta k * evalZ Q_D ∧
      ∀ j : Fin k, (evalZ Q_D).degreeOf j ≤ l + 1) := by
  refine ⟨wb_antisym_eq_delta_mul_evalZ _ (polyHf_isWBAlternating k _), ?_⟩
  rcases wb_antisym_eq_delta_mul_evalZ _ (polyDf_isWBAlternating k (cutoffVec k l)) with ⟨Q_D, hsym, hEq⟩
  refine ⟨Q_D, hsym, hEq, ?_⟩
  intro j
  by_cases hQ0 : evalZ Q_D = 0
  · simp [hQ0]
  · have hdeg := degreeOf_polyDf_le (cutoffVec k l) (cutoffVec_le (k := k) (l := l)) j
    rw [hEq, degreeOf_mul_eq j (polyDelta_ne_zero k) hQ0, degreeOf_polyDelta j] at hdeg
    omega

/-- Existence and uniqueness of the symmetric polynomial `Ω_k[Z] = (-1)^k H_0 / Δ` (`paper.tex` Section 4). -/
noncomputable def polyOmega (k : ℕ) : MvPolynomial (Fin k) ℤ :=
  Classical.choose (wb_antisym_eq_delta_mul_evalZ (polyPhi k) (polyPhi_isWBAlternating k))

lemma polyOmega_isSymmetric (k : ℕ) : (polyOmega k).IsSymmetric :=
  (Classical.choose_spec (wb_antisym_eq_delta_mul_evalZ (polyPhi k) (polyPhi_isWBAlternating k))).1

lemma polyPhi_eq_delta_mul_omega (k : ℕ) : polyPhi k = polyDelta k * evalZ (polyOmega k) :=
  (Classical.choose_spec (wb_antisym_eq_delta_mul_evalZ (polyPhi k) (polyPhi_isWBAlternating k))).2

lemma polyOmega_unique {k : ℕ} {Q : MvPolynomial (Fin k) ℤ}
    (h : polyPhi k = polyDelta k * evalZ Q) : Q = polyOmega k := by
  have h1 : polyDelta k * evalZ Q = polyDelta k * evalZ (polyOmega k) :=
    h.symm.trans (polyPhi_eq_delta_mul_omega k)
  exact evalZ_injective (mul_left_cancel₀ (polyDelta_ne_zero k) h1)

lemma polyOmega_zero : polyOmega 0 = 1 := by
  symm
  apply polyOmega_unique
  have hcard : Fintype.card (WB 0) = 1 := by
    simp [WB]
  have huniv : (Finset.univ : Finset (WB 0)) = {wbOne 0} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext i <;> exact Fin.elim0 i
  simp [polyPhi, polyH0, polyHf, polyU, polyDelta, antisym, huniv, wbSign, wbOne, flipCount,
    wbAction, evalZ]

end BehrendGogMagog

