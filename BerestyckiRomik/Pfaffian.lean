module

public import BerestyckiRomik.Defs
public import BerestyckiRomik.CatalanExpansion
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

open Finset Matrix Equiv

namespace BerestyckiRomik

/-!
# Pfaffian Certification and Corollary 2 (Romik's 2013 Dyadic Rationality Conjecture)

This module proves:
1. Recursive Laplace Pfaffian `pfaffian k A` over any commutative ring `R`, with
   ring-homomorphism functoriality `pfaffian_map` and diagonal congruence scaling
   `pfaffian_diag_mul_diag`.
2. **Pfaffian–Determinant Certification (`pfaffian_sq_eq_det`)**: for all `k : ℕ` and all
   skew-symmetric `2k × 2k` rational matrices `A` (`Aᵀ = -A`),
   `(pfaffian k A) ^ 2 = A.det`
   against Mathlib's `Matrix.det`, proved via the permutation-sum Pfaffian `pfaffianPerm`,
   swap/transvection congruence invariance, and symplectic block reduction.
3. Verbatim formalization of the `2k × 2k` skew-symmetric half-plane inverse-Kasteleyn
   matrix `M_k k` from Lemma 4.3, eq. (5.27), and eq. (5.28) of `arXiv:2611.26570v1`,
   with `M_k_skew : (M_k k)ᵀ = -M_k k` and nested-arch probability `P_H_Fk k := pfaffian k (M_k k)`.
4. **Corollary 2 (Romik 2013 Dyadic Rationality Conjecture)**: for all `k : ℕ`,
   `∃ m : ℤ, (2 : ℚ) ^ (4 * k ^ 2 + 2 * k) * P_H_Fk k = m`,
   together with `(P_H_Fk k) ^ 2 = (M_k k).det`.
5. **Exact Table 1 Controls**:
   `P_H_Fk 1 = 3 / 8` and `P_H_Fk 2 = 59 / 1024`.
-/

/-! ### Part 1: Recursive Laplace Pfaffian over any commutative ring -/

/-- Index embedding removing row/column `0` and row/column `j.succ` from `Fin (2 * k + 2)`. -/
def drop0AndSucc (k : ℕ) (j : Fin (2 * k + 1)) (i : Fin (2 * k)) : Fin (2 * k + 2) :=
  (j.succAbove i).succ

/-- Computable recursive Laplace expansion of the Pfaffian of a `2k × 2k` matrix over any
commutative ring `R`. -/
def pfaffian {R : Type*} [CommRing R] : ∀ k : ℕ, Matrix (Fin (2 * k)) (Fin (2 * k)) R → R
  | 0, _ => 1
  | k + 1, A =>
      ∑ j : Fin (2 * k + 1),
        (-1 : R) ^ (j : ℕ) * A 0 j.succ *
          pfaffian k (A.submatrix (drop0AndSucc k j) (drop0AndSucc k j))

/-- The Pfaffian commutes with any ring homomorphism. -/
theorem pfaffian_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    ∀ (k : ℕ) (A : Matrix (Fin (2 * k)) (Fin (2 * k)) R),
      f (pfaffian k A) = pfaffian k (A.map f)
  | 0, _ => map_one f
  | k + 1, A => by
      simp only [pfaffian, map_sum, map_mul, map_pow, map_neg, map_one, Matrix.map_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pfaffian_map f k (A.submatrix (drop0AndSucc k j) (drop0AndSucc k j))]
      rfl

/-- Diagonal congruence scaling law for the Pfaffian:
`Pf(diag(d) · A · diag(d)) = (∏ i, d i) · Pf(A)`. -/
theorem pfaffian_diag_mul_diag {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (d : Fin (2 * k) → R) (A : Matrix (Fin (2 * k)) (Fin (2 * k)) R),
      pfaffian k (Matrix.diagonal d * A * Matrix.diagonal d) =
        (∏ i : Fin (2 * k), d i) * pfaffian k A
  | 0, _, _ => by simp [pfaffian]
  | k + 1, d, A => by
      simp only [pfaffian, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub :
          (Matrix.diagonal d * A * Matrix.diagonal d).submatrix
              (drop0AndSucc k j) (drop0AndSucc k j) =
            Matrix.diagonal (d ∘ drop0AndSucc k j) *
              (A.submatrix (drop0AndSucc k j) (drop0AndSucc k j)) *
              Matrix.diagonal (d ∘ drop0AndSucc k j) := by
        ext a b
        simp [Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      have hentry :
          (Matrix.diagonal d * A * Matrix.diagonal d) 0 j.succ =
            d 0 * A 0 j.succ * d j.succ := by
        simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
      have hprod :
          ∏ i : Fin (2 * (k + 1)), d i =
            d 0 * d j.succ * ∏ i : Fin (2 * k), d (drop0AndSucc k j i) := by
        change (∏ i : Fin ((2 * k + 1) + 1), d i) = _
        rw [Fin.prod_univ_succ]
        have h2 := Fin.prod_univ_succAbove (fun x : Fin (2 * k + 1) => d x.succ) j
        rw [h2]
        simp only [drop0AndSucc, mul_assoc]
      rw [hsub, hentry, pfaffian_diag_mul_diag k (d ∘ drop0AndSucc k j), hprod]
      simp only [Function.comp_apply]
      ring

/-! ### Part 2: Certification `(pfaffian k A)^2 = A.det` for all skew-symmetric `A` over `ℚ` -/

def pair0 {k : ℕ} (r : Fin k) : Fin (2 * k) := ⟨2 * r.val, by omega⟩
def pair1 {k : ℕ} (r : Fin k) : Fin (2 * k) := ⟨2 * r.val + 1, by omega⟩

private lemma val_pair0 {k : ℕ} (r : Fin k) : (pair0 r).val = 2 * r.val := rfl
private lemma val_pair1 {k : ℕ} (r : Fin k) : (pair1 r).val = 2 * r.val + 1 := rfl

private lemma fin_val_one_even (k : ℕ) : ((1 : Fin (2 * (k + 1))) : ℕ) = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_zero_ne_one (k : ℕ) : (0 : Fin (2 * (k + 1))) ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_zero, fin_val_one_even] at hv
  omega

/-- Permutation-sum definition of the Pfaffian over `ℚ`:
`Pf_perm(A) = (2^k k!)⁻¹ ∑_{σ ∈ S_{2k}} sgn(σ) ∏_{r=0}^{k-1} A_{σ(2r), σ(2r+1)}`. -/
def pfaffianPerm (k : ℕ) (A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ) : ℚ :=
  ((2 : ℚ) ^ k * (k.factorial : ℚ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin (2 * k)),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) *
        ∏ r : Fin k, A (σ (pair0 r)) (σ (pair1 r))

private lemma skew_entry {n : Type*} {A : Matrix n n ℚ} (hA : Aᵀ = -A) (i j : n) :
    A i j = -A j i := by
  have h := congrFun (congrFun hA j) i
  simpa [Matrix.transpose_apply, Matrix.neg_apply] using h

private lemma skew_diag {n : Type*} {A : Matrix n n ℚ} (hA : Aᵀ = -A) (i : n) :
    A i i = 0 := by
  have h := skew_entry hA i i
  linarith

private lemma skew_submatrix {m n : Type*} {A : Matrix n n ℚ} (hA : Aᵀ = -A) (f : m → n) :
    (A.submatrix f f)ᵀ = -(A.submatrix f f) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.neg_apply]
  exact skew_entry hA (f j) (f i)

private lemma skew_cong {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℚ} (hA : Aᵀ = -A) (B : Matrix n n ℚ) :
    (B * A * Bᵀ)ᵀ = -(B * A * Bᵀ) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-! #### Equivalence between `pfaffianPerm` and `pfaffian` for skew-symmetric matrices -/

def pairSwap (k : ℕ) (p : Fin (k + 1)) : Equiv.Perm (Fin (2 * (k + 1))) :=
  if p = 0 then 1
  else Equiv.swap (0 : Fin (2 * (k + 1))) (pair0 p) *
       Equiv.swap (1 : Fin (2 * (k + 1))) (pair1 p)

private lemma sign_pairSwap (k : ℕ) (p : Fin (k + 1)) :
    Equiv.Perm.sign (pairSwap k p) = 1 := by
  unfold pairSwap
  split_ifs with hp
  · simp
  · have hpval : p.val ≠ 0 := fun h0 => hp (Fin.ext h0)
    have hp0 : (0 : Fin (2 * (k + 1))) ≠ pair0 p := by
      intro h; have hv := congrArg Fin.val h
      rw [Fin.val_zero, val_pair0] at hv; omega
    have hp1 : (1 : Fin (2 * (k + 1))) ≠ pair1 p := by
      intro h; have hv := congrArg Fin.val h
      rw [fin_val_one_even, val_pair1] at hv; omega
    rw [map_mul, Equiv.Perm.sign_swap hp0, Equiv.Perm.sign_swap hp1]
    decide

private lemma pairSwap_apply_pair0 (k : ℕ) (p r : Fin (k + 1)) :
    pairSwap k p (pair0 r) = pair0 (Equiv.swap (0 : Fin (k + 1)) p r) := by
  unfold pairSwap
  split_ifs with hp
  · subst hp; simp
  · have hpval : p.val ≠ 0 := fun h0 => hp (Fin.ext h0)
    have h1nep0r : (1 : Fin (2 * (k + 1))) ≠ pair0 r := by
      intro h; have hv := congrArg Fin.val h
      rw [fin_val_one_even, val_pair0] at hv; omega
    have hp1nep0r : pair1 p ≠ pair0 r := by
      intro h; have hv := congrArg Fin.val h
      rw [val_pair1, val_pair0] at hv; omega
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1nep0r.symm hp1nep0r.symm]
    by_cases hr0 : r = 0
    · subst hr0
      have h0eq : pair0 (0 : Fin (k + 1)) = 0 := by ext; simp [val_pair0]
      rw [h0eq, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases hrp : r = p
      · subst hrp
        have h0eq : pair0 (0 : Fin (k + 1)) = 0 := by ext; simp [val_pair0]
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right, h0eq]
      · have hrval : r.val ≠ 0 := fun h0 => hr0 (Fin.ext h0)
        have hrpval : r.val ≠ p.val := fun h0 => hrp (Fin.ext h0)
        have hne0 : pair0 r ≠ 0 := by
          intro h; have hv := congrArg Fin.val h
          rw [val_pair0, Fin.val_zero] at hv; omega
        have hnep : pair0 r ≠ pair0 p := by
          intro h; have hv := congrArg Fin.val h
          rw [val_pair0, val_pair0] at hv; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hnep, Equiv.swap_apply_of_ne_of_ne hr0 hrp]

private lemma pairSwap_apply_pair1 (k : ℕ) (p r : Fin (k + 1)) :
    pairSwap k p (pair1 r) = pair1 (Equiv.swap (0 : Fin (k + 1)) p r) := by
  unfold pairSwap
  split_ifs with hp
  · subst hp; simp
  · have hpval : p.val ≠ 0 := fun h0 => hp (Fin.ext h0)
    have h0nep1 : (0 : Fin (2 * (k + 1))) ≠ pair1 p := by
      intro h; have hv := congrArg Fin.val h
      rw [Fin.val_zero, val_pair1] at hv; omega
    have h0nep1r : (0 : Fin (2 * (k + 1))) ≠ pair1 r := by
      intro h; have hv := congrArg Fin.val h
      rw [Fin.val_zero, val_pair1] at hv; omega
    have hp0nep1r : pair0 p ≠ pair1 r := by
      intro h; have hv := congrArg Fin.val h
      rw [val_pair0, val_pair1] at hv; omega
    have h0ne1 : (0 : Fin (2 * (k + 1))) ≠ 1 := fin_zero_ne_one k
    have hp0ne1 : pair0 p ≠ 1 := by
      intro h; have hv := congrArg Fin.val h
      rw [val_pair0, fin_val_one_even] at hv; omega
    have hp0nep1 : pair0 p ≠ pair1 p := by
      intro h; have hv := congrArg Fin.val h
      rw [val_pair0, val_pair1] at hv; omega
    rw [Equiv.Perm.mul_apply]
    by_cases hr0 : r = 0
    · subst hr0
      have h1eq : pair1 (0 : Fin (k + 1)) = 1 := by ext; rw [val_pair1, Fin.val_zero, fin_val_one_even]
      rw [h1eq, Equiv.swap_apply_left, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne h0nep1.symm hp0nep1.symm]
    · by_cases hrp : r = p
      · subst hrp
        have h1eq : pair1 (0 : Fin (k + 1)) = 1 := by ext; rw [val_pair1, Fin.val_zero, fin_val_one_even]
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne h0ne1.symm hp0ne1.symm, h1eq]
      · have hrval : r.val ≠ 0 := fun h0 => hr0 (Fin.ext h0)
        have hrpval : r.val ≠ p.val := fun h0 => hrp (Fin.ext h0)
        have hne1 : pair1 r ≠ 1 := by
          intro h; have hv := congrArg Fin.val h
          rw [val_pair1, fin_val_one_even] at hv; omega
        have hnep : pair1 r ≠ pair1 p := by
          intro h; have hv := congrArg Fin.val h
          rw [val_pair1, val_pair1] at hv; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hnep,
          Equiv.swap_apply_of_ne_of_ne h0nep1r.symm hp0nep1r.symm,
          Equiv.swap_apply_of_ne_of_ne hr0 hrp]

def flipPerm (k : ℕ) (f : Bool) : Equiv.Perm (Fin (2 * (k + 1))) :=
  if f then Equiv.swap (0 : Fin (2 * (k + 1))) 1 else 1

private lemma sign_flipPerm (k : ℕ) (f : Bool) :
    ((Equiv.Perm.sign (flipPerm k f) : ℤ) : ℚ) = if f then -1 else 1 := by
  cases f <;> simp [flipPerm, Equiv.Perm.sign_swap (fin_zero_ne_one k)]

def insJ (k : ℕ) (j : Fin (2 * k + 1)) : Equiv.Perm (Fin (2 * (k + 1))) :=
  Equiv.Perm.decomposeFin.symm (0, j.cycleRange⁻¹)

def liftPerm (k : ℕ) (τ : Equiv.Perm (Fin (2 * k))) : Equiv.Perm (Fin (2 * (k + 1))) :=
  Equiv.Perm.decomposeFin.symm (0, Equiv.Perm.decomposeFin.symm (0, τ))

private lemma insJ_apply_zero (k : ℕ) (j : Fin (2 * k + 1)) :
    insJ k j 0 = 0 := by
  simp [insJ]

private lemma insJ_apply_one (k : ℕ) (j : Fin (2 * k + 1)) :
    insJ k j 1 = j.succ := by
  unfold insJ
  rw [← Fin.succ_zero_eq_one, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp only [Equiv.swap_self, Equiv.refl_apply]
  congr 1
  exact (Equiv.symm_apply_eq j.cycleRange).mpr (Fin.cycleRange_self j).symm

private lemma insJ_apply_succ_succ (k : ℕ) (j : Fin (2 * k + 1)) (i : Fin (2 * k)) :
    insJ k j i.succ.succ = drop0AndSucc k j i := by
  unfold insJ drop0AndSucc
  rw [Equiv.Perm.decomposeFin_symm_apply_succ]
  simp only [Equiv.swap_self, Equiv.refl_apply]
  congr 1
  exact (Equiv.symm_apply_eq j.cycleRange).mpr (Fin.cycleRange_succAbove j i).symm

private lemma sign_insJ (k : ℕ) (j : Fin (2 * k + 1)) :
    ((Equiv.Perm.sign (insJ k j) : ℤ) : ℚ) = (-1 : ℚ) ^ (j : ℕ) := by
  unfold insJ
  rw [Equiv.Perm.decomposeFin.symm_sign, ite_eq_left rfl, one_mul, map_inv, Fin.sign_cycleRange]
  simp

private lemma liftPerm_apply_zero (k : ℕ) (τ : Equiv.Perm (Fin (2 * k))) :
    liftPerm k τ 0 = 0 := by
  simp [liftPerm]

private lemma liftPerm_apply_one (k : ℕ) (τ : Equiv.Perm (Fin (2 * k))) :
    liftPerm k τ 1 = 1 := by
  unfold liftPerm
  rw [← Fin.succ_zero_eq_one, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp

private lemma liftPerm_apply_succ_succ (k : ℕ) (τ : Equiv.Perm (Fin (2 * k))) (i : Fin (2 * k)) :
    liftPerm k τ i.succ.succ = (τ i).succ.succ := by
  unfold liftPerm
  rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp

private lemma sign_liftPerm (k : ℕ) (τ : Equiv.Perm (Fin (2 * k))) :
    Equiv.Perm.sign (liftPerm k τ) = Equiv.Perm.sign τ := by
  unfold liftPerm
  rw [Equiv.Perm.decomposeFin.symm_sign, ite_eq_left rfl, one_mul,
    Equiv.Perm.decomposeFin.symm_sign, ite_eq_left rfl, one_mul]

/-- Explicit decomposition of `Perm (Fin (2k + 2))` into pair-index `p`, orientation `f`,
partner `j` of `0`, and residual permutation `τ ∈ Perm (Fin (2k))`. -/
def pfaffianDecomp (k : ℕ) :
    Fin (k + 1) × Bool × Fin (2 * k + 1) × Equiv.Perm (Fin (2 * k)) →
      Equiv.Perm (Fin (2 * (k + 1)))
  | (p, f, j, τ) => insJ k j * liftPerm k τ * flipPerm k f * pairSwap k p

private lemma pfaffianDecomp_bijective (k : ℕ) :
    Function.Bijective (pfaffianDecomp k) := by
  refine (Fintype.bijective_iff_injective_and_card (pfaffianDecomp k)).mpr ⟨?_, ?_⟩
  · rintro ⟨p₁, f₁, j₁, τ₁⟩ ⟨p₂, f₂, j₂, τ₂⟩ h
    dsimp only [pfaffianDecomp] at h
    -- Evaluate both sides at the preimage of `0`:
    have hzero : ∀ (p : Fin (k + 1)) (f : Bool) (j : Fin (2 * k + 1))
        (τ : Equiv.Perm (Fin (2 * k))),
        (insJ k j * liftPerm k τ * flipPerm k f * pairSwap k p)
          (if f then pair1 p else pair0 p) = 0 := by
      intro p f j τ
      have h0eq : pair0 (0 : Fin (k + 1)) = 0 := by ext; simp [pair0]
      have h1eq : pair1 (0 : Fin (k + 1)) = 1 := by ext; simp [pair1]
      cases f
      · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.Perm.mul_apply,
          pairSwap_apply_pair0, Equiv.swap_apply_right, h0eq, flipPerm,
          Equiv.Perm.one_apply, liftPerm_apply_zero, insJ_apply_zero]
      · simp only [↓reduceIte, Equiv.Perm.mul_apply,
          pairSwap_apply_pair1, Equiv.swap_apply_right, h1eq, flipPerm,
          Equiv.swap_apply_right, liftPerm_apply_zero, insJ_apply_zero]
    have hpre : (if f₁ then pair1 p₁ else pair0 p₁) = (if f₂ then pair1 p₂ else pair0 p₂) := by
      apply (insJ k j₁ * liftPerm k τ₁ * flipPerm k f₁ * pairSwap k p₁).injective
      rw [hzero p₁ f₁ j₁ τ₁, h, hzero p₂ f₂ j₂ τ₂]
    have hval := congrArg Fin.val hpre
    have hf : f₁ = f₂ := by
      cases f₁ <;> cases f₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, pair0, pair1] at hval <;>
        first | rfl | omega
    subst hf
    have hp : p₁ = p₂ := by
      ext
      cases f₁ <;> simp only [Bool.false_eq_true, ↓reduceIte, pair0, pair1] at hval <;> omega
    subst hp
    have h12 : insJ k j₁ * liftPerm k τ₁ = insJ k j₂ * liftPerm k τ₂ :=
      mul_right_cancel (mul_right_cancel h)
    have hj_succ : j₁.succ = j₂.succ := by
      have h1 := DFunLike.congr_fun h12 1
      simpa only [Equiv.Perm.mul_apply, liftPerm_apply_one, insJ_apply_one] using h1
    have hj : j₁ = j₂ := Fin.succ_injective _ hj_succ
    subst hj
    have hτ_eq : liftPerm k τ₁ = liftPerm k τ₂ := mul_left_cancel h12
    have hτ : τ₁ = τ₂ := by
      ext i
      have hi : liftPerm k τ₁ i.succ.succ = liftPerm k τ₂ i.succ.succ :=
        DFunLike.congr_fun hτ_eq i.succ.succ
      rw [liftPerm_apply_succ_succ, liftPerm_apply_succ_succ] at hi
      exact congrArg Fin.val (Fin.succ_injective _ (Fin.succ_injective _ hi))
    subst hτ; rfl
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_perm]
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ (2 * k + 1),
      Nat.factorial_succ (2 * k)]
    ring

/-- For every skew-symmetric matrix `A` over `ℚ`, the permutation-sum Pfaffian coincides
with the recursive Laplace Pfaffian `pfaffian`. -/
theorem pfaffianPerm_eq_pfaffian :
    ∀ (k : ℕ) (A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ), Aᵀ = -A →
      pfaffianPerm k A = pfaffian k A
  | 0, A, _ => by
      simp [pfaffianPerm, pfaffian]
  | k + 1, A, hA => by
      unfold pfaffianPerm
      let e := Equiv.ofBijective (pfaffianDecomp k) (pfaffianDecomp_bijective k)
      rw [← Equiv.sum_comp e]
      have hterm :
          ∀ x : Fin (k + 1) × Bool × Fin (2 * k + 1) × Equiv.Perm (Fin (2 * k)),
            ((Equiv.Perm.sign (e x) : ℤ) : ℚ) *
                ∏ r : Fin (k + 1), A (e x (pair0 r)) (e x (pair1 r)) =
              (-1 : ℚ) ^ (x.2.2.1 : ℕ) * A 0 x.2.2.1.succ *
                (((Equiv.Perm.sign x.2.2.2 : ℤ) : ℚ) *
                  ∏ r : Fin k,
                    (A.submatrix (drop0AndSucc k x.2.2.1) (drop0AndSucc k x.2.2.1))
                      (x.2.2.2 (pair0 r)) (x.2.2.2 (pair1 r))) := by
        rintro ⟨p, f, j, τ⟩
        change ((Equiv.Perm.sign (pfaffianDecomp k (p, f, j, τ)) : ℤ) : ℚ) *
            ∏ r : Fin (k + 1),
              A (pfaffianDecomp k (p, f, j, τ) (pair0 r))
                (pfaffianDecomp k (p, f, j, τ) (pair1 r)) = _
        dsimp only [pfaffianDecomp]
        -- Compute sign
        have hsign :
            ((Equiv.Perm.sign (insJ k j * liftPerm k τ * flipPerm k f * pairSwap k p) : ℤ) : ℚ) =
              (-1 : ℚ) ^ (j : ℕ) * ((Equiv.Perm.sign τ : ℤ) : ℚ) * (if f then -1 else 1) := by
          rw [map_mul, map_mul, map_mul, sign_pairSwap, mul_one, sign_liftPerm]
          push_cast
          rw [sign_insJ, sign_flipPerm]
        -- Peel off pairSwap using `r ↦ Equiv.swap 0 p r`
        let σ₁ := insJ k j * liftPerm k τ * flipPerm k f
        have hprod1 :
            ∏ r : Fin (k + 1), A ((σ₁ * pairSwap k p) (pair0 r)) ((σ₁ * pairSwap k p) (pair1 r)) =
              ∏ r : Fin (k + 1), A (σ₁ (pair0 r)) (σ₁ (pair1 r)) := by
          refine Fintype.prod_equiv (Equiv.swap (0 : Fin (k + 1)) p) _ _ fun r => ?_
          simp only [Equiv.Perm.mul_apply, pairSwap_apply_pair0, pairSwap_apply_pair1]
        -- Split `r = 0` from `r = r'.succ`
        have hprod2 :
            ∏ r : Fin (k + 1), A (σ₁ (pair0 r)) (σ₁ (pair1 r)) =
              (if f then -1 else 1) * A 0 j.succ *
                ∏ r : Fin k,
                  (A.submatrix (drop0AndSucc k j) (drop0AndSucc k j))
                    (τ (pair0 r)) (τ (pair1 r)) := by
          rw [Fin.prod_univ_succ]
          have h0 : A (σ₁ (pair0 0)) (σ₁ (pair1 0)) = (if f then -1 else 1) * A 0 j.succ := by
            have h0eq : pair0 (0 : Fin (k + 1)) = 0 := by ext; simp [pair0]
            have h1eq : pair1 (0 : Fin (k + 1)) = 1 := by ext; simp [pair1]
            rw [h0eq, h1eq]
            dsimp only [σ₁]
            cases f
            · simp [flipPerm, liftPerm_apply_zero, liftPerm_apply_one,
                insJ_apply_zero, insJ_apply_one]
            · simp only [↓reduceIte, Equiv.Perm.mul_apply, flipPerm,
                Equiv.swap_apply_left, Equiv.swap_apply_right,
                liftPerm_apply_zero, liftPerm_apply_one, insJ_apply_zero, insJ_apply_one]
              rw [skew_entry hA j.succ 0]
              ring
          have hrest :
              ∀ r : Fin k,
                A (σ₁ (pair0 r.succ)) (σ₁ (pair1 r.succ)) =
                  (A.submatrix (drop0AndSucc k j) (drop0AndSucc k j))
                    (τ (pair0 r)) (τ (pair1 r)) := by
            intro r
            have h0s : pair0 r.succ = (pair0 r).succ.succ := by
              ext; simp [pair0]; omega
            have h1s : pair1 r.succ = (pair1 r).succ.succ := by
              ext; simp [pair1]; omega
            rw [h0s, h1s]
            have hflip_fix : ∀ x : Fin (2 * k), flipPerm k f x.succ.succ = x.succ.succ := by
              intro x
              cases f
              · simp [flipPerm]
              · simp only [flipPerm, ↓reduceIte]
                apply Equiv.swap_apply_of_ne_of_ne
                · intro h; have hv := congrArg Fin.val h; simp at hv
                · intro h; have hv := congrArg Fin.val h; simp at hv
            dsimp only [σ₁]
            simp only [Equiv.Perm.mul_apply, hflip_fix, liftPerm_apply_succ_succ,
              insJ_apply_succ_succ, Matrix.submatrix_apply]
          rw [h0, Finset.prod_congr rfl fun r _ => hrest r]
        rw [hsign, hprod1, hprod2]
        have hf_sq : ((if f then (-1 : ℚ) else 1)) * (if f then -1 else 1) = 1 := by
          cases f <;> norm_num
        calc
          (-1 : ℚ) ^ (j : ℕ) * ((Equiv.Perm.sign τ : ℤ) : ℚ) * (if f then -1 else 1) *
              ((if f then -1 else 1) * A 0 j.succ *
                ∏ r : Fin k, (A.submatrix (drop0AndSucc k j) (drop0AndSucc k j))
                  (τ (pair0 r)) (τ (pair1 r)))
              = ((if f then (-1 : ℚ) else 1) * (if f then -1 else 1)) *
                ((-1 : ℚ) ^ (j : ℕ) * A 0 j.succ *
                  (((Equiv.Perm.sign τ : ℤ) : ℚ) *
                    ∏ r : Fin k, (A.submatrix (drop0AndSucc k j) (drop0AndSucc k j))
                      (τ (pair0 r)) (τ (pair1 r)))) := by ring
          _ = _ := by rw [hf_sq, one_mul]
      simp_rw [hterm]
      have hsum_eq :
          (∑ x : Fin (k + 1) × Bool × Fin (2 * k + 1) × Equiv.Perm (Fin (2 * k)),
            (-1 : ℚ) ^ (x.2.2.1 : ℕ) * A 0 x.2.2.1.succ *
              (((Equiv.Perm.sign x.2.2.2 : ℤ) : ℚ) *
                ∏ r : Fin k, (A.submatrix (drop0AndSucc k x.2.2.1) (drop0AndSucc k x.2.2.1))
                  (x.2.2.2 (pair0 r)) (x.2.2.2 (pair1 r)))) =
          ∑ _p : Fin (k + 1), ∑ _f : Bool, ∑ j : Fin (2 * k + 1), ∑ τ : Equiv.Perm (Fin (2 * k)),
            (-1 : ℚ) ^ (j : ℕ) * A 0 j.succ *
              (((Equiv.Perm.sign τ : ℤ) : ℚ) *
                ∏ r : Fin k, (A.submatrix (drop0AndSucc k j) (drop0AndSucc k j))
                  (τ (pair0 r)) (τ (pair1 r))) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Fintype.sum_prod_type]
      rw [hsum_eq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul, ← Finset.mul_sum]
      simp only [pfaffian]
      rw [← mul_assoc, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pfaffianPerm_eq_pfaffian k
        (A.submatrix (drop0AndSucc k j) (drop0AndSucc k j))
        (skew_submatrix hA (drop0AndSucc k j))]
      unfold pfaffianPerm
      have hfac : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpow : (2 : ℚ) ^ (k + 1) = 2 * (2 : ℚ) ^ k := by rw [pow_succ]; ring
      have hne1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hne2 : (2 : ℚ) ≠ 0 := by norm_num
      have hne3 : (2 : ℚ) ^ k * (k.factorial : ℚ) ≠ 0 := by positivity
      rw [hpow, hfac]
      push_cast
      field_simp [hne1, hne2, hne3]

/-! #### Swap and transvection congruence laws for `pfaffianPerm` -/

private lemma pfaffianPerm_submatrix_perm (k : ℕ)
    (A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ) (π : Equiv.Perm (Fin (2 * k))) :
    pfaffianPerm k (A.submatrix π π) =
      ((Equiv.Perm.sign π : ℤ) : ℚ) * pfaffianPerm k A := by
  unfold pfaffianPerm
  have hsum :
      ∑ σ : Equiv.Perm (Fin (2 * k)),
        ((Equiv.Perm.sign σ : ℤ) : ℚ) *
          ∏ r : Fin k, A (π (σ (pair0 r))) (π (σ (pair1 r))) =
      ((Equiv.Perm.sign π : ℤ) : ℚ) *
        ∑ σ : Equiv.Perm (Fin (2 * k)),
          ((Equiv.Perm.sign σ : ℤ) : ℚ) *
            ∏ r : Fin k, A (σ (pair0 r)) (σ (pair1 r)) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
    simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.mul_apply]
    have hsq : ((Equiv.Perm.sign π : ℤ) : ℚ) * ((Equiv.Perm.sign π : ℤ) : ℚ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    calc
      ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ r : Fin k, A (π (σ (pair0 r))) (π (σ (pair1 r)))
          = (((Equiv.Perm.sign π : ℤ) : ℚ) * ((Equiv.Perm.sign π : ℤ) : ℚ)) *
              ((Equiv.Perm.sign σ : ℤ) : ℚ) *
              ∏ r : Fin k, A (π (σ (pair0 r))) (π (σ (pair1 r))) := by rw [hsq, one_mul]
      _ = _ := by ring
  simp only [Matrix.submatrix_apply]
  rw [hsum]; ring

private lemma transvection_transpose {n : Type*} [DecidableEq n] (u v : n) (c : ℚ) :
    (Matrix.transvection u v c)ᵀ = Matrix.transvection v u c := by
  ext a b
  by_cases h1 : v = a <;> by_cases h2 : u = b <;>
    simp [Matrix.transvection, Matrix.one_apply, h1, h2, eq_comm]

private lemma pfaffianPerm_congr_transvection (k : ℕ)
    (A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ) (hA : Aᵀ = -A)
    (u v : Fin (2 * k)) (huv : u ≠ v) (c : ℚ) :
    pfaffianPerm k (Matrix.transvection u v c * A * (Matrix.transvection u v c)ᵀ) =
      pfaffianPerm k A := by
  let T := Matrix.transvection u v c
  let B := T * A * Tᵀ
  let g : Fin (2 * k) → Fin (2 * k) := fun x => if x = u then v else x
  have hB_entry : ∀ x y : Fin (2 * k),
      B x y = A x y + (if x = u then c * A v y else 0) + (if y = u then c * A x v else 0) := by
    intro x y
    have h1 : (T * A) x y = A x y + (if x = u then c * A v y else 0) := by
      by_cases hx : x = u
      · subst hx; simp [T]
      · simp [T, hx]
    have h2 : B x y = (T * A) x y + (if y = u then c * (T * A) x v else 0) := by
      change (T * A * Tᵀ) x y = _
      rw [transvection_transpose u v c]
      by_cases hy : y = u
      · rw [hy, ite_eq_left rfl, Matrix.mul_transvection_apply_same]
      · rw [ite_eq_right hy, add_zero, Matrix.mul_transvection_apply_of_ne _ _ _ _ hy]
    rw [h2, h1]
    by_cases hy : y = u
    · rw [hy]; simp only [↓reduceIte]
      by_cases hx : x = u
      · rw [hx]; simp only [↓reduceIte]
        have h1u : (T * A) u v = A u v + c * A v v := by simp [T]
        rw [h1u, skew_diag hA v]; ring
      · simp only [ite_eq_right hx]
        have h1x : (T * A) x v = A x v := Matrix.transvection_mul_apply_of_ne _ _ _ _ hx _ _
        rw [h1x]
    · simp only [ite_eq_right hy, add_zero]
  -- Pointwise split of `∏ r, B (σ (2r)) (σ (2r+1))`
  have hprod_split : ∀ σ : Equiv.Perm (Fin (2 * k)),
      ∏ r : Fin k, B (σ (pair0 r)) (σ (pair1 r)) =
        (∏ r : Fin k, A (σ (pair0 r)) (σ (pair1 r))) +
          c * (∏ r : Fin k, A (g (σ (pair0 r))) (g (σ (pair1 r)))) := by
    intro σ
    let p := σ⁻¹ u
    let r0 : Fin k := ⟨p.val / 2, by omega⟩
    have hne_u : ∀ r : Fin k, r ≠ r0 → σ (pair0 r) ≠ u ∧ σ (pair1 r) ≠ u := by
      intro r hr
      constructor
      · intro h
        have hp : pair0 r = p := by
          apply σ.injective; simp [p, h]
        have hv := congrArg Fin.val hp
        apply hr; ext; simp only [pair0, r0] at hv ⊢; omega
      · intro h
        have hp : pair1 r = p := by
          apply σ.injective; simp [p, h]
        have hv := congrArg Fin.val hp
        apply hr; ext; simp only [pair1, r0] at hv ⊢; omega
    have hother_B : ∀ r ∈ Finset.univ.erase r0,
        B (σ (pair0 r)) (σ (pair1 r)) = A (σ (pair0 r)) (σ (pair1 r)) := by
      intro r hr
      have hne := hne_u r (Finset.ne_of_mem_erase hr)
      rw [hB_entry, ite_eq_right hne.1, ite_eq_right hne.2]; ring
    have hother_g : ∀ r ∈ Finset.univ.erase r0,
        A (g (σ (pair0 r))) (g (σ (pair1 r))) = A (σ (pair0 r)) (σ (pair1 r)) := by
      intro r hr
      have hne := hne_u r (Finset.ne_of_mem_erase hr)
      simp only [g, ite_eq_right hne.1, ite_eq_right hne.2]
    have hr0_split :
        B (σ (pair0 r0)) (σ (pair1 r0)) =
          A (σ (pair0 r0)) (σ (pair1 r0)) +
            c * A (g (σ (pair0 r0))) (g (σ (pair1 r0))) := by
      have hp_or : pair0 r0 = p ∨ pair1 r0 = p := by
        by_cases hev : p.val % 2 = 0
        · left; ext; simp only [pair0, r0]; omega
        · right; ext; simp only [pair1, r0]; omega
      have hpair_ne : pair0 r0 ≠ pair1 r0 := by
        intro h; have hv := congrArg Fin.val h; simp only [pair0, pair1] at hv; omega
      rcases hp_or with h0 | h1
      · have hσ0 : σ (pair0 r0) = u := by rw [h0]; simp [p]
        have hσ1 : σ (pair1 r0) ≠ u := by
          intro h; apply hpair_ne; apply σ.injective; rw [hσ0, h]
        rw [hB_entry, ite_eq_left hσ0, ite_eq_right hσ1]
        simp only [g, hσ0, ↓reduceIte, ite_eq_right hσ1]; ring
      · have hσ1 : σ (pair1 r0) = u := by rw [h1]; simp [p]
        have hσ0 : σ (pair0 r0) ≠ u := by
          intro h; apply hpair_ne; apply σ.injective; rw [hσ1, h]
        rw [hB_entry, ite_eq_right hσ0, ite_eq_left hσ1]
        simp only [g, hσ1, ↓reduceIte, ite_eq_right hσ0]; ring
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0),
      Finset.prod_congr rfl hother_B, hr0_split, add_mul, mul_assoc]
    conv_rhs =>
      rw [← Finset.mul_prod_erase Finset.univ (fun r => A (σ (pair0 r)) (σ (pair1 r)))
          (Finset.mem_univ r0),
        ← Finset.mul_prod_erase Finset.univ (fun r => A (g (σ (pair0 r))) (g (σ (pair1 r))))
          (Finset.mem_univ r0),
        Finset.prod_congr rfl hother_g]
  -- Vanishing of the `c`-sum via the sign-reversing involution `σ ↦ swap u v * σ`
  have hg_swap : ∀ x : Fin (2 * k), g (Equiv.swap u v x) = g x := by
    intro x
    by_cases hxu : x = u
    · subst hxu; simp [g]
    · by_cases hxv : x = v
      · subst hxv; simp [g]
      · simp [g, Equiv.swap_apply_of_ne_of_ne hxu hxv, hxu]
  have hvanish :
      ∑ σ : Equiv.Perm (Fin (2 * k)),
        ((Equiv.Perm.sign σ : ℤ) : ℚ) *
          ∏ r : Fin k, A (g (σ (pair0 r))) (g (σ (pair1 r))) = 0 := by
    refine Finset.sum_involution (fun σ _ => Equiv.swap u v * σ) ?_ ?_ ?_ ?_
    · intro σ _
      have hprod_eq :
          ∏ r : Fin k, A (g ((Equiv.swap u v * σ) (pair0 r))) (g ((Equiv.swap u v * σ) (pair1 r))) =
            ∏ r : Fin k, A (g (σ (pair0 r))) (g (σ (pair1 r))) :=
        Finset.prod_congr rfl fun r _ => by
          simp only [Equiv.Perm.mul_apply, hg_swap]
      rw [hprod_eq, map_mul, Equiv.Perm.sign_swap huv]
      push_cast; ring
    · intro σ _ _ hEq
      have h1 : Equiv.swap u v = 1 := by simpa using congrArg (· * σ⁻¹) hEq
      have := DFunLike.congr_fun h1 u
      simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at this
      exact huv this.symm
    · intro _ _; exact Finset.mem_univ _
    · intro σ _
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  unfold pfaffianPerm
  change ((2 : ℚ) ^ k * (k.factorial : ℚ))⁻¹ *
      ∑ σ : Equiv.Perm (Fin (2 * k)),
        ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ r : Fin k, B (σ (pair0 r)) (σ (pair1 r)) = _
  simp_rw [hprod_split, mul_add, Finset.sum_add_distrib]
  have hc_pull :
      ∑ σ : Equiv.Perm (Fin (2 * k)),
        ((Equiv.Perm.sign σ : ℤ) : ℚ) *
          (c * ∏ r : Fin k, A (g (σ (pair0 r))) (g (σ (pair1 r)))) =
      c * ∑ σ : Equiv.Perm (Fin (2 * k)),
        ((Equiv.Perm.sign σ : ℤ) : ℚ) *
          ∏ r : Fin k, A (g (σ (pair0 r))) (g (σ (pair1 r))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hc_pull, hvanish, mul_zero, add_zero]

/-! #### Block-diagonal evaluation & symplectic elimination proving `Pf(A)^2 = det(A)` -/

private lemma det_block_skew_step (k : ℕ)
    (A : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℚ)
    (hA : Aᵀ = -A)
    (hrow0 : ∀ i : Fin (2 * k), A 0 i.succ.succ = 0) :
    A.det = (A 0 1) ^ 2 *
      (A.submatrix (fun i : Fin (2 * k) => i.succ.succ)
                   (fun i : Fin (2 * k) => i.succ.succ)).det := by
  have hcol0 : ∀ i : Fin (2 * k), A i.succ.succ 0 = 0 := fun i => by
    rw [skew_entry hA, hrow0 i, neg_zero]
  have hA00 : A 0 0 = 0 := skew_diag hA 0
  have hA10 : A 1 0 = -A 0 1 := skew_entry hA 1 0
  -- Expand along column 0: only row `1` survives
  rw [Matrix.det_succ_column_zero]
  refine (Finset.sum_eq_single (1 : Fin (2 * (k + 1))) ?_ ?_).trans ?_
  · intro i _ hi1
    revert hi1
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro _; rw [hA00, mul_zero, zero_mul]
    · refine Fin.cases ?_ (fun i'' => ?_) i'
      · intro h; exact absurd Fin.succ_zero_eq_one h
      · intro _; rw [hcol0 i'', mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · -- Remaining submatrix `M1 = A.submatrix (1).succAbove Fin.succ`
    -- Row 0 of `M1` is `(A 0 1, 0, ..., 0)`!
    let M1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℚ :=
      A.submatrix (1 : Fin (2 * (k + 1))).succAbove Fin.succ
    have hM1_row0 : ∀ j : Fin (2 * k), M1 0 j.succ = 0 := by
      intro j
      dsimp only [M1]
      rw [Matrix.submatrix_apply]
      have h10 : (1 : Fin (2 * (k + 1))).succAbove 0 = 0 := by
        rw [Fin.succAbove_of_castSucc_lt]
        · rfl
        · rw [Fin.lt_def, Fin.val_castSucc, Fin.val_zero, fin_val_one_even]; omega
      rw [h10]
      exact hrow0 j
    have hM1_00 : M1 0 0 = A 0 1 := by
      dsimp only [M1]
      rw [Matrix.submatrix_apply]
      have h10 : (1 : Fin (2 * (k + 1))).succAbove 0 = 0 := by
        rw [Fin.succAbove_of_castSucc_lt]
        · rfl
        · rw [Fin.lt_def, Fin.val_castSucc, Fin.val_zero, fin_val_one_even]; omega
      rw [h10, Fin.succ_zero_eq_one]
    have hM1_sub : M1.submatrix Fin.succ Fin.succ =
        A.submatrix (fun i : Fin (2 * k) => i.succ.succ)
                    (fun i : Fin (2 * k) => i.succ.succ) := by
      ext a b
      dsimp only [M1]
      simp only [Matrix.submatrix_apply]
      have h1s : (1 : Fin (2 * (k + 1))).succAbove a.succ = a.succ.succ := by
        rw [Fin.succAbove_of_le_castSucc]
        rw [Fin.le_iff_val_le_val, fin_val_one_even, Fin.val_castSucc, Fin.val_succ]
        omega
      rw [h1s]
    have hdet_M1 : M1.det = A 0 1 *
        (A.submatrix (fun i : Fin (2 * k) => i.succ.succ)
                     (fun i : Fin (2 * k) => i.succ.succ)).det := by
      rw [← Matrix.det_transpose M1, Matrix.det_succ_column_zero]
      refine (Finset.sum_eq_single (0 : Fin (2 * k + 1)) ?_ ?_).trans ?_
      · intro j _ hj0
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
        simp only [Matrix.transpose_apply, hM1_row0 j', mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.transpose_apply, hM1_00,
          Fin.succAbove_zero]
        have htr : (M1ᵀ).submatrix Fin.succ Fin.succ = (M1.submatrix Fin.succ Fin.succ)ᵀ := rfl
        rw [htr, Matrix.det_transpose, hM1_sub]
    change (-1 : ℚ) ^ ((1 : Fin (2 * (k + 1))) : ℕ) * A 1 0 * M1.det = _
    rw [hdet_M1, hA10, fin_val_one_even]
    ring

private lemma pfaffian_block_skew_step (k : ℕ)
    (A : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℚ)
    (hrow0 : ∀ i : Fin (2 * k), A 0 i.succ.succ = 0) :
    pfaffian (k + 1) A = A 0 1 *
      pfaffian k (A.submatrix (fun i : Fin (2 * k) => i.succ.succ)
                              (fun i : Fin (2 * k) => i.succ.succ)) := by
  simp only [pfaffian]
  rw [Finset.sum_eq_single (0 : Fin (2 * k + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succ_zero_eq_one]
    have hdrop0 : drop0AndSucc k 0 = fun i : Fin (2 * k) => i.succ.succ := by
      ext i; simp [drop0AndSucc]
    rw [hdrop0]
  · intro j _ hj0
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
    rw [hrow0 j', mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Symplectic elimination: given skew-symmetric `A` with `A 0 1 ≠ 0`, transvection congruence
preserves `det`, `pfaffianPerm`, and skew-symmetry while clearing rows/columns `0` and `1`
beyond indices `{0, 1}`. -/
private lemma exists_cleared_skew_step (k : ℕ)
    (A : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℚ)
    (hA : Aᵀ = -A) (h01 : A 0 1 ≠ 0) :
    ∀ m : ℕ, m ≤ 2 * k →
      ∃ B : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℚ,
        Bᵀ = -B ∧ B 0 1 = A 0 1 ∧ B.det = A.det ∧ pfaffianPerm (k + 1) B = pfaffianPerm (k + 1) A ∧
        (∀ i : Fin (2 * k), i.val < m → B 0 i.succ.succ = 0 ∧ B 1 i.succ.succ = 0)
  | 0, _ => ⟨A, hA, rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | m + 1, hm => by
      obtain ⟨B, hB, hB01, hBdet, hBpf, hBcl⟩ :=
        exists_cleared_skew_step k A hA h01 m (by omega)
      let u : Fin (2 * (k + 1)) := (⟨m, by omega⟩ : Fin (2 * k)).succ.succ
      have hu0 : u ≠ 0 := by intro h; have := congrArg Fin.val h; simp [u] at this
      have hu1 : u ≠ 1 := by
        intro h; have hv := congrArg Fin.val h
        rw [fin_val_one_even] at hv
        simp only [u, Fin.val_succ] at hv; omega
      have hB01_ne : B 0 1 ≠ 0 := hB01.symm ▸ h01
      -- Step 1: clear `(u, 1)` (and `(1, u)`) using row/col `0`
      let c1 : ℚ := -B u 1 / B 0 1
      let T1 := Matrix.transvection u 0 c1
      let B1 := T1 * B * T1ᵀ
      have hB1_skew : B1ᵀ = -B1 := skew_cong hB T1
      have hB1_det : B1.det = B.det := by
        simp only [B1, Matrix.det_mul, Matrix.det_transpose, T1,
          Matrix.det_transvection_of_ne _ _ hu0, one_mul, mul_one]
      have hB1_pf : pfaffianPerm (k + 1) B1 = pfaffianPerm (k + 1) B :=
        pfaffianPerm_congr_transvection (k + 1) B hB u 0 hu0 c1
      have hT1_tr : T1ᵀ = Matrix.transvection 0 u c1 := transvection_transpose u 0 c1
      have hB1_ne : ∀ x y : Fin (2 * (k + 1)), x ≠ u → y ≠ u → B1 x y = B x y := by
        intro x y hx hy
        change (T1 * B * T1ᵀ) x y = B x y
        rw [hT1_tr, Matrix.mul_transvection_apply_of_ne _ _ _ _ hy,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ hx]
      have hB1_01 : B1 0 1 = B 0 1 := hB1_ne 0 1 hu0.symm hu1.symm
      have hB1_u1 : B1 u 1 = 0 := by
        change (T1 * B * T1ᵀ) u 1 = 0
        rw [hT1_tr, Matrix.mul_transvection_apply_of_ne _ _ _ _ hu1.symm,
          Matrix.transvection_mul_apply_same]
        dsimp only [c1]
        field_simp [hB01_ne]; ring
      -- Step 2: clear `(u, 0)` (and `(0, u)`) using row/col `1`
      let c2 : ℚ := B1 u 0 / B1 0 1
      let T2 := Matrix.transvection u 1 c2
      let B2 := T2 * B1 * T2ᵀ
      have hB2_skew : B2ᵀ = -B2 := skew_cong hB1_skew T2
      have hB2_det : B2.det = B1.det := by
        simp only [B2, Matrix.det_mul, Matrix.det_transpose, T2,
          Matrix.det_transvection_of_ne _ _ hu1, one_mul, mul_one]
      have hB2_pf : pfaffianPerm (k + 1) B2 = pfaffianPerm (k + 1) B1 :=
        pfaffianPerm_congr_transvection (k + 1) B1 hB1_skew u 1 hu1 c2
      have hT2_tr : T2ᵀ = Matrix.transvection 1 u c2 := transvection_transpose u 1 c2
      have hB2_ne : ∀ x y : Fin (2 * (k + 1)), x ≠ u → y ≠ u → B2 x y = B1 x y := by
        intro x y hx hy
        change (T2 * B1 * T2ᵀ) x y = B1 x y
        rw [hT2_tr, Matrix.mul_transvection_apply_of_ne _ _ _ _ hy,
          Matrix.transvection_mul_apply_of_ne _ _ _ _ hx]
      have hB2_01 : B2 0 1 = A 0 1 := by rw [hB2_ne 0 1 hu0.symm hu1.symm, hB1_01, hB01]
      have hB2_u0 : B2 u 0 = 0 := by
        change (T2 * B1 * T2ᵀ) u 0 = 0
        rw [hT2_tr, Matrix.mul_transvection_apply_of_ne _ _ _ _ hu0.symm,
          Matrix.transvection_mul_apply_same, skew_entry hB1_skew 1 0]
        dsimp only [c2]
        have hne : B1 0 1 ≠ 0 := hB1_01.symm ▸ hB01_ne
        field_simp [hne]; ring
      have hB2_u1 : B2 u 1 = 0 := by
        change (T2 * B1 * T2ᵀ) u 1 = 0
        rw [hT2_tr, Matrix.mul_transvection_apply_of_ne _ _ _ _ hu1.symm,
          Matrix.transvection_mul_apply_same, hB1_u1, skew_diag hB1_skew 1, mul_zero, add_zero]
      refine ⟨B2, hB2_skew, hB2_01, by rw [hB2_det, hB1_det, hBdet],
        by rw [hB2_pf, hB1_pf, hBpf], ?_⟩
      intro i hi
      by_cases him : i.val = m
      · have hiu : i.succ.succ = u := by ext; simp [u, him]
        rw [hiu, skew_entry hB2_skew 0 u, hB2_u0, neg_zero,
          skew_entry hB2_skew 1 u, hB2_u1, neg_zero]
        exact ⟨rfl, rfl⟩
      · have hi_lt : i.val < m := by omega
        have hne : i.succ.succ ≠ u := by
          intro h; apply him; have := congrArg Fin.val h; simp [u] at this; omega
        rw [hB2_ne 0 i.succ.succ hu0.symm hne, hB1_ne 0 i.succ.succ hu0.symm hne,
          hB2_ne 1 i.succ.succ hu1.symm hne, hB1_ne 1 i.succ.succ hu1.symm hne]
        exact hBcl i hi_lt

/-- **Cayley's Pfaffian–Determinant Theorem**: for every `k : ℕ` and every skew-symmetric
`2k × 2k` rational matrix `A` (`Aᵀ = -A`), the square of `pfaffian k A` equals Mathlib's
`Matrix.det A`. -/
theorem pfaffian_sq_eq_det :
    ∀ (k : ℕ) (A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ), Aᵀ = -A →
      (pfaffian k A) ^ 2 = A.det
  | 0, A, _ => by
      simp [pfaffian]
  | k + 1, A, hA => by
      by_cases hrow0 : ∀ j : Fin (2 * k + 1), A 0 j.succ = 0
      · -- Entire row 0 of `A` is zero, so both `pfaffian` and `det` vanish
        have hpf0 : pfaffian (k + 1) A = 0 := by
          simp only [pfaffian]
          exact Finset.sum_eq_zero fun j _ => by rw [hrow0 j, mul_zero, zero_mul]
        have hdet0 : A.det = 0 := by
          rw [← Matrix.det_transpose A, Matrix.det_succ_column_zero]
          refine Finset.sum_eq_zero fun i _ => ?_
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [Matrix.transpose_apply, skew_diag hA 0]
          · simp [Matrix.transpose_apply, hrow0 j]
        rw [hpf0, hdet0]; norm_num
      · push Not at hrow0
        obtain ⟨j0, hj0⟩ := hrow0
        -- Swap index `1` with `j0.succ` so the `(0, 1)` entry is nonzero
        let π : Equiv.Perm (Fin (2 * (k + 1))) := Equiv.swap 1 j0.succ
        let A' := A.submatrix π π
        have hA'_skew : A'ᵀ = -A' := skew_submatrix hA π
        have hπ0 : π 0 = 0 := by
          apply Equiv.swap_apply_of_ne_of_ne
          · exact fin_zero_ne_one k
          · exact (Fin.succ_ne_zero j0).symm
        have hA'_01 : A' 0 1 ≠ 0 := by
          simp only [A', Matrix.submatrix_apply, hπ0, π, Equiv.swap_apply_left]
          exact hj0
        have hA'_det : A'.det = A.det := Matrix.det_submatrix_equiv_self π A
        have hA'_pf_sq : (pfaffian (k + 1) A') ^ 2 = (pfaffian (k + 1) A) ^ 2 := by
          rw [← pfaffianPerm_eq_pfaffian (k + 1) A' hA'_skew,
            ← pfaffianPerm_eq_pfaffian (k + 1) A hA,
            pfaffianPerm_submatrix_perm (k + 1) A π]
          have hsq : ((Equiv.Perm.sign π : ℤ) : ℚ) ^ 2 = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
          calc
            (((Equiv.Perm.sign π : ℤ) : ℚ) * pfaffianPerm (k + 1) A) ^ 2
                = ((Equiv.Perm.sign π : ℤ) : ℚ) ^ 2 * (pfaffianPerm (k + 1) A) ^ 2 := by ring
            _ = (pfaffianPerm (k + 1) A) ^ 2 := by rw [hsq, one_mul]
        -- Clear rows/cols `0` and `1` beyond `{0, 1}` via transvections
        obtain ⟨B, hB_skew, _, hB_det, hB_pf, hB_cl⟩ :=
          exists_cleared_skew_step k A' hA'_skew hA'_01 (2 * k) le_rfl
        have hB_row0 : ∀ i : Fin (2 * k), B 0 i.succ.succ = 0 := fun i => (hB_cl i i.isLt).1
        have hB_pf_eq : pfaffian (k + 1) B = pfaffian (k + 1) A' := by
          rw [← pfaffianPerm_eq_pfaffian (k + 1) B hB_skew,
            ← pfaffianPerm_eq_pfaffian (k + 1) A' hA'_skew, hB_pf]
        let Bsub : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ :=
          B.submatrix (fun i : Fin (2 * k) => i.succ.succ)
                      (fun i : Fin (2 * k) => i.succ.succ)
        have hBsub_skew : Bsubᵀ = -Bsub := skew_submatrix hB_skew _
        rw [← hA'_pf_sq, ← hB_pf_eq, ← hA'_det, ← hB_det,
          pfaffian_block_skew_step k B hB_row0,
          det_block_skew_step k B hB_skew hB_row0,
          mul_pow, pfaffian_sq_eq_det k Bsub hBsub_skew]

/-! ### Part 3: Verbatim Half-Plane Nested-Arch Matrix `M_k` (Lemma 4.3, eq. 5.27, eq. 5.28) -/

/-- Support of the Lemma 4.3 weights for row/column block `(r, ε)`:
- `ε = true` (`ε = 1`): `c ∈ [r + 2, 2r + 2]`
- `ε = false` (`ε = 0`): `c ∈ [1, 2r + 2]`. -/
def archSupport (r : ℕ) (eps : Bool) : Finset ℕ :=
  if eps then Finset.Icc (r + 2) (2 * r + 2) else Finset.Icc 1 (2 * r + 2)

/-- Integer boundary weights `x(r, ε, c)` from Lemma 4.3 of `arXiv:2611.26570v1`:
- `ε = true` (`ε = 1`): `choose (c - 1) (2r + 2 - c)`
- `ε = false` (`ε = 0`): `∑_{i=0}^{min(c, 2r + 2 - c)} choose c i`. -/
def archWeight (r : ℕ) (eps : Bool) (c : ℕ) : ℕ :=
  if eps then
    Nat.choose (c - 1) (2 * r + 2 - c)
  else
    ∑ i ∈ Finset.range (min c (2 * r + 2 - c) + 1), Nat.choose c i

/-- Auxiliary half-plane limit term from eq. (5.27) of `arXiv:2611.26570v1`:
`(-1)^c (3c - 1) C_{c-1} / 2^{2c - 1}`. -/
def edgeLimitTerm (c : ℕ) : ℚ :=
  (-1 : ℚ) ^ c * (3 * (c : ℚ) - 1) * (catalan (c - 1) : ℚ) / (2 : ℚ) ^ (2 * c - 1)

/-- Auxiliary boundary edge weight `edgeWeightInf r ε` from Lemma 4.3 + eq. (5.27). -/
def edgeWeightInf (r : ℕ) (eps : Bool) : ℚ :=
  ∑ c ∈ archSupport r eps, (archWeight r eps c : ℚ) * edgeLimitTerm c

/-- Double kernel sum `∑_{a, b} x(r, ε₁, a) x(s, ε₂, b) H_∞(a, b)`. -/
def kernelSum (r s : ℕ) (e1 e2 : Bool) : ℚ :=
  ∑ a ∈ archSupport r e1, ∑ b ∈ archSupport s e2,
    (archWeight r e1 a : ℚ) * (archWeight s e2 b : ℚ) * H_inf a b

/-- Verbatim matrix entry of `M_k` indexed by `(r, ε₁)` and `(s, ε₂)` (`true` = `ε = 1`,
`false` = `ε = 0`), matching Lemma 4.3 + eq. (5.27) + eq. (5.28) of `arXiv:2611.26570v1`. -/
def M_entry (r s : ℕ) : Bool → Bool → ℚ
  | true, true => kernelSum r s true true
  | true, false =>
      kernelSum r s true false + edgeWeightInf r true + (if r = s then (1 : ℚ) else 0)
  | false, true =>
      -(kernelSum s r true false + edgeWeightInf s true + (if s = r then (1 : ℚ) else 0))
  | false, false =>
      kernelSum r s false false + edgeWeightInf r false - edgeWeightInf s false -
        (if r < s then (1 : ℚ) else if s < r then -1 else 0)

/-- The `2k × 2k` skew-symmetric half-plane inverse-Kasteleyn matrix `M_k` for the event `F_k`
of `k` nested arches, ordered as `(0,1), (0,0), (1,1), (1,0), ..., (k-1,1), (k-1,0)`. -/
def M_k (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ :=
  Matrix.of fun i j =>
    M_entry (i.val / 2) (j.val / 2) (i.val % 2 == 0) (j.val % 2 == 0)

/-- Half-plane nested-arch probability `ℙ_ℍ(F_k) = Pf(M_k)` from Corollary 4.2 + Lemma 4.3
+ eqs. (5.27)–(5.28) of `arXiv:2611.26570v1`. -/
def P_H_Fk (k : ℕ) : ℚ :=
  pfaffian k (M_k k)

private lemma kernelSum_skew (r s : ℕ) (e1 e2 : Bool) :
    kernelSum s r e2 e1 = -kernelSum r s e1 e2 := by
  unfold kernelSum
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [H_inf_antisymm b a]; ring

/-- `M_k k` is skew-symmetric for every `k : ℕ`. -/
theorem M_k_skew (k : ℕ) : (M_k k)ᵀ = -(M_k k) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, M_k, Matrix.of_apply]
  generalize i.val / 2 = r
  generalize j.val / 2 = s
  cases (i.val % 2 == 0) <;> cases (j.val % 2 == 0) <;> dsimp only [M_entry]
  · -- (false, false)
    rw [kernelSum_skew]
    by_cases hlt : r < s
    · rw [ite_eq_left hlt, ite_eq_right (by omega : ¬s < r), ite_eq_left hlt]; ring
    · by_cases hgt : s < r
      · rw [ite_eq_left hgt, ite_eq_right hlt, ite_eq_left hgt]; ring
      · rw [ite_eq_right hgt, ite_eq_right hlt, ite_eq_right hgt, ite_eq_right hlt]; ring
  · -- (false, true)
    ring
  · -- (true, true) — note `(true, false)` is already closed by `dsimp only [M_entry]`
    exact kernelSum_skew r s true true

/-- Certification of `P_H_Fk k` against Mathlib's `Matrix.det`:
`(ℙ_ℍ(F_k))^2 = det(M_k)` for all `k : ℕ`. -/
theorem P_H_Fk_sq_eq_det (k : ℕ) : (P_H_Fk k) ^ 2 = (M_k k).det :=
  pfaffian_sq_eq_det k (M_k k) (M_k_skew k)

/-! ### Part 4: Corollary 2 (Romik 2013 Dyadic Rationality Conjecture) -/

private lemma archSupport_bounds (r : ℕ) (eps : Bool) (c : ℕ) (hc : c ∈ archSupport r eps) :
    1 ≤ c ∧ c ≤ 2 * r + 2 := by
  unfold archSupport at hc
  cases eps <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_Icc] at hc <;> omega

/-- Universal entrywise dyadic bound on `H_∞(a, b)` for all positive integers `a, b ≥ 1`
(combining Theorem 1 `conjecture_6_1`, antisymmetry `H_inf_antisymm`, and zero diagonal). -/
lemma H_inf_dyadic_bound (a b E : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hE : 2 * a + 2 * b - 2 ≤ E) :
    ∃ m : ℤ, (2 : ℚ) ^ E * H_inf a b = (m : ℚ) := by
  rcases lt_trichotomy b a with hlt | heq | hgt
  · obtain ⟨m, hm⟩ := conjecture_6_1 a b hb hlt
    refine ⟨(2 : ℤ) ^ (E - (2 * a + 2 * b - 2)) * m, ?_⟩
    have hexp : E = (E - (2 * a + 2 * b - 2)) + (2 * a + 2 * b - 2) := by omega
    conv_lhs => rw [hexp, pow_add, mul_assoc, hm]
    push_cast; ring
  · subst heq
    refine ⟨0, ?_⟩
    rw [H_inf_diag, mul_zero]; simp
  · obtain ⟨m, hm⟩ := conjecture_6_1 b a ha hgt
    refine ⟨-((2 : ℤ) ^ (E - (2 * b + 2 * a - 2)) * m), ?_⟩
    have hexp : E = (E - (2 * b + 2 * a - 2)) + (2 * b + 2 * a - 2) := by omega
    conv_lhs => rw [H_inf_antisymm a b, mul_neg, hexp, pow_add, mul_assoc, hm]
    push_cast; ring

private lemma edgeLimitTerm_dyadic_bound (c E : ℕ) (hE : 2 * c - 1 ≤ E) :
    ∃ m : ℤ, (2 : ℚ) ^ E * edgeLimitTerm c = (m : ℚ) := by
  refine ⟨(2 : ℤ) ^ (E - (2 * c - 1)) * ((-1 : ℤ) ^ c * (3 * (c : ℤ) - 1) * (catalan (c - 1) : ℤ)), ?_⟩
  unfold edgeLimitTerm
  have hexp : E = (E - (2 * c - 1)) + (2 * c - 1) := by omega
  have hne : (2 : ℚ) ^ (2 * c - 1) ≠ 0 := by positivity
  conv_lhs => rw [hexp, pow_add]
  push_cast
  field_simp [hne]

private lemma sum_exists_int {ι : Type*} (S : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ S, ∃ m : ℤ, f i = (m : ℚ)) :
    ∃ M : ℤ, ∑ i ∈ S, f i = (M : ℚ) := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨m, hm⟩ := hf a (Finset.mem_insert_self a s)
      obtain ⟨M, hM⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      refine ⟨m + M, ?_⟩
      rw [Finset.sum_insert ha, hm, hM]
      push_cast; ring

private lemma kernelSum_scaled_int (r s : ℕ) (e1 e2 : Bool) :
    ∃ m : ℤ, (2 : ℚ) ^ (4 * r + 4 * s + 6) * kernelSum r s e1 e2 = (m : ℚ) := by
  unfold kernelSum
  rw [Finset.mul_sum]
  refine sum_exists_int _ _ fun a ha => ?_
  rw [Finset.mul_sum]
  refine sum_exists_int _ _ fun b hb => ?_
  have hba := archSupport_bounds r e1 a ha
  have hbb := archSupport_bounds s e2 b hb
  obtain ⟨m, hm⟩ := H_inf_dyadic_bound a b (4 * r + 4 * s + 6) hba.1 hbb.1 (by omega)
  refine ⟨(archWeight r e1 a : ℤ) * (archWeight s e2 b : ℤ) * m, ?_⟩
  calc
    (2 : ℚ) ^ (4 * r + 4 * s + 6) *
        ((archWeight r e1 a : ℚ) * (archWeight s e2 b : ℚ) * H_inf a b)
        = (archWeight r e1 a : ℚ) * (archWeight s e2 b : ℚ) *
            ((2 : ℚ) ^ (4 * r + 4 * s + 6) * H_inf a b) := by ring
    _ = (archWeight r e1 a : ℚ) * (archWeight s e2 b : ℚ) * (m : ℚ) := by rw [hm]
    _ = _ := by push_cast; ring

private lemma edgeWeightInf_scaled_int (r E : ℕ) (eps : Bool) (hE : 4 * r + 3 ≤ E) :
    ∃ m : ℤ, (2 : ℚ) ^ E * edgeWeightInf r eps = (m : ℚ) := by
  unfold edgeWeightInf
  rw [Finset.mul_sum]
  refine sum_exists_int _ _ fun c hc => ?_
  have hbc := archSupport_bounds r eps c hc
  obtain ⟨m, hm⟩ := edgeLimitTerm_dyadic_bound c E (by omega)
  refine ⟨(archWeight r eps c : ℤ) * m, ?_⟩
  calc
    (2 : ℚ) ^ E * ((archWeight r eps c : ℚ) * edgeLimitTerm c)
        = (archWeight r eps c : ℚ) * ((2 : ℚ) ^ E * edgeLimitTerm c) := by ring
    _ = (archWeight r eps c : ℚ) * (m : ℚ) := by rw [hm]
    _ = _ := by push_cast; ring

private lemma M_entry_scaled_int (r s : ℕ) (e1 e2 : Bool) :
    ∃ m : ℤ, (2 : ℚ) ^ (4 * r + 3) * (2 : ℚ) ^ (4 * s + 3) * M_entry r s e1 e2 = (m : ℚ) := by
  have hpow : (2 : ℚ) ^ (4 * r + 3) * (2 : ℚ) ^ (4 * s + 3) = (2 : ℚ) ^ (4 * r + 4 * s + 6) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  cases e1 <;> cases e2 <;> dsimp only [M_entry]
  · -- (false, false)
    obtain ⟨m1, hm1⟩ := kernelSum_scaled_int r s false false
    obtain ⟨m2, hm2⟩ := edgeWeightInf_scaled_int r (4 * r + 4 * s + 6) false (by omega)
    obtain ⟨m3, hm3⟩ := edgeWeightInf_scaled_int s (4 * r + 4 * s + 6) false (by omega)
    let δ : ℤ := if r < s then 1 else if s < r then -1 else 0
    refine ⟨m1 + m2 - m3 - (2 : ℤ) ^ (4 * r + 4 * s + 6) * δ, ?_⟩
    have hδ : (if r < s then (1 : ℚ) else if s < r then -1 else 0) = (δ : ℚ) := by
      dsimp only [δ]; split_ifs <;> norm_num
    rw [hδ, mul_sub, mul_sub, mul_add, hm1, hm2, hm3]
    push_cast; ring
  · -- (false, true)
    obtain ⟨m1, hm1⟩ := kernelSum_scaled_int s r true false
    obtain ⟨m2, hm2⟩ := edgeWeightInf_scaled_int s (4 * r + 4 * s + 6) true (by omega)
    have hcomm : 4 * r + 4 * s + 6 = 4 * s + 4 * r + 6 := by omega
    let δ : ℤ := if s = r then 1 else 0
    refine ⟨-(m1 + m2 + (2 : ℤ) ^ (4 * r + 4 * s + 6) * δ), ?_⟩
    have hδ : (if s = r then (1 : ℚ) else 0) = (δ : ℚ) := by
      dsimp only [δ]; split_ifs <;> norm_num
    rw [hδ, mul_neg, mul_add, mul_add, hm2]
    rw [hcomm, hm1, ← hcomm]
    push_cast; ring
  · -- (true, false)
    obtain ⟨m1, hm1⟩ := kernelSum_scaled_int r s true false
    obtain ⟨m2, hm2⟩ := edgeWeightInf_scaled_int r (4 * r + 4 * s + 6) true (by omega)
    let δ : ℤ := if r = s then 1 else 0
    refine ⟨m1 + m2 + (2 : ℤ) ^ (4 * r + 4 * s + 6) * δ, ?_⟩
    have hδ : (if r = s then (1 : ℚ) else 0) = (δ : ℚ) := by
      dsimp only [δ]; split_ifs <;> norm_num
    rw [hδ, mul_add, mul_add, hm1, hm2]
    push_cast; ring
  · -- (true, true)
    exact kernelSum_scaled_int r s true true

/-- Dyadic row/column scaling weights `d(i) = 2^{4(i/2) + 3}` for `i : Fin (2k)`. -/
def dyadicWeight (k : ℕ) (i : Fin (2 * k)) : ℚ :=
  (2 : ℚ) ^ (4 * (i.val / 2) + 3)

private lemma prod_dyadicWeight :
    ∀ k : ℕ, ∏ i : Fin (2 * k), dyadicWeight k i = (2 : ℚ) ^ (4 * k ^ 2 + 2 * k)
  | 0 => by simp [dyadicWeight]
  | k + 1 => by
      have hsplit :
          ∏ i : Fin (2 * (k + 1)), dyadicWeight (k + 1) i =
            (∏ i : Fin (2 * k), dyadicWeight k i) *
              (2 : ℚ) ^ (4 * k + 3) * (2 : ℚ) ^ (4 * k + 3) := by
        change (∏ i : Fin ((2 * k + 1) + 1), dyadicWeight (k + 1) i) = _
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        have hlast1 : dyadicWeight (k + 1) (Fin.last (2 * k + 1)) = (2 : ℚ) ^ (4 * k + 3) := by
          unfold dyadicWeight
          simp only [Fin.val_last]
          congr 1; omega
        have hlast2 : dyadicWeight (k + 1) (Fin.last (2 * k)).castSucc = (2 : ℚ) ^ (4 * k + 3) := by
          unfold dyadicWeight
          simp only [Fin.val_castSucc, Fin.val_last]
          congr 1; omega
        have hprev :
            ∀ i : Fin (2 * k),
              dyadicWeight (k + 1) i.castSucc.castSucc = dyadicWeight k i := by
          intro i; rfl
        rw [hlast1, hlast2, Finset.prod_congr rfl fun i _ => hprev i]
      rw [hsplit, prod_dyadicWeight k, ← pow_add, ← pow_add]
      congr 1; ring

/-- **Corollary 2 (Romik's 2013 Dyadic Rationality Conjecture for nested arches `F_k`)**:
For every integer `k ≥ 0` (and in particular every `k ≥ 1`),
`2^{4k^2 + 2k} ℙ_ℍ(F_k) ∈ ℤ`. -/
theorem romik_dyadic_rationality (k : ℕ) :
    ∃ m : ℤ, (2 : ℚ) ^ (4 * k ^ 2 + 2 * k) * P_H_Fk k = (m : ℚ) := by
  -- Construct an integer matrix `Z` whose cast equals `diag(d) * M_k k * diag(d)`
  have hentry : ∀ i j : Fin (2 * k),
      ∃ m : ℤ, (Matrix.diagonal (dyadicWeight k) * M_k k * Matrix.diagonal (dyadicWeight k)) i j =
        (m : ℚ) := by
    intro i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, dyadicWeight, M_k, Matrix.of_apply]
    obtain ⟨m, hm⟩ := M_entry_scaled_int (i.val / 2) (j.val / 2) (i.val % 2 == 0) (j.val % 2 == 0)
    refine ⟨m, ?_⟩
    calc
      (2 : ℚ) ^ (4 * (i.val / 2) + 3) *
          M_entry (i.val / 2) (j.val / 2) (i.val % 2 == 0) (j.val % 2 == 0) *
          (2 : ℚ) ^ (4 * (j.val / 2) + 3)
          = (2 : ℚ) ^ (4 * (i.val / 2) + 3) * (2 : ℚ) ^ (4 * (j.val / 2) + 3) *
              M_entry (i.val / 2) (j.val / 2) (i.val % 2 == 0) (j.val % 2 == 0) := by ring
      _ = (m : ℚ) := hm
  let Z : Matrix (Fin (2 * k)) (Fin (2 * k)) ℤ :=
    Matrix.of fun i j => Classical.choose (hentry i j)
  have hZ : Matrix.diagonal (dyadicWeight k) * M_k k * Matrix.diagonal (dyadicWeight k) =
      Z.map (Int.castRingHom ℚ) := by
    ext i j
    simp only [Matrix.map_apply, Z, Matrix.of_apply, Int.coe_castRingHom]
    exact Classical.choose_spec (hentry i j)
  refine ⟨pfaffian k Z, ?_⟩
  unfold P_H_Fk
  rw [← prod_dyadicWeight k, ← pfaffian_diag_mul_diag k (dyadicWeight k) (M_k k), hZ,
    ← pfaffian_map (Int.castRingHom ℚ) k Z]
  simp

/-! ### Part 5: Exact Table 1 Controls (`ℙ_ℍ(F_1) = 3/8` and `ℙ_ℍ(F_2) = 59/1024`) -/

private lemma catalan_small :
    catalan 0 = 1 ∧ catalan 1 = 1 ∧ catalan 2 = 2 ∧ catalan 3 = 5 := by
  have hc0 : catalan 0 = 1 := catalan_zero
  have hc1 : catalan 1 = 1 := by
    have hr := catalan_succ_ratio 0
    rw [hc0] at hr
    have hq : (2 : ℚ) * (catalan 1 : ℚ) = 2 * 1 := by push_cast at hr ⊢; linarith
    exact_mod_cast mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) hq
  have hc2 : catalan 2 = 2 := by
    have hr := catalan_succ_ratio 1
    rw [hc1] at hr
    have hq : (3 : ℚ) * (catalan 2 : ℚ) = 3 * 2 := by push_cast at hr ⊢; linarith
    exact_mod_cast mul_left_cancel₀ (by norm_num : (3 : ℚ) ≠ 0) hq
  have hc3 : catalan 3 = 5 := by
    have hr := catalan_succ_ratio 2
    rw [hc2] at hr
    have hq : (4 : ℚ) * (catalan 3 : ℚ) = 4 * 5 := by push_cast at hr ⊢; linarith
    exact_mod_cast mul_left_cancel₀ (by norm_num : (4 : ℚ) ≠ 0) hq
  exact ⟨hc0, hc1, hc2, hc3⟩

private lemma H_inf_3_1 : H_inf 3 1 = 1 / 2 := by
  have h := K_col_one 3 (by omega)
  unfold K at h
  rw [show 3 - 1 = 2 by rfl, catalan_small.2.2.1] at h
  norm_num at h
  linarith

private lemma H_inf_4_1 : H_inf 4 1 = -55 / 128 := by
  have h := K_col_one 4 (by omega)
  unfold K at h
  rw [show 4 - 1 = 3 by rfl, catalan_small.2.2.2] at h
  norm_num at h
  linarith

private lemma H_inf_4_3 : H_inf 4 3 = -33 / 256 := by
  unfold H_inf
  rw [ite_eq_left (by omega : 3 < 4)]
  unfold H_inf_gt
  dsimp only
  rw [show 4 - 1 = 3 by rfl, catalan_small.2.2.2, show Finset.Icc 1 (3 - 1) = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  have hip0 : intProd ((4 : ℤ) - 2 * 3 + 2) (2 * 4 - 3 - 2) = 0 := by
    unfold intProd
    rw [show (2 * 4 - 3 - 2 - ((4 : ℤ) - 2 * 3 + 2) + 1 : ℤ).toNat = 4 from rfl]
    norm_num [Finset.prod_range_succ]
  have hip1 : intProd ((4 : ℤ) - 2 * 3 + 2) (4 - 2 * 1 - 1) = 0 := by
    unfold intProd
    rw [show ((4 : ℤ) - 2 * 1 - 1 - ((4 : ℤ) - 2 * 3 + 2) + 1 : ℤ).toNat = 2 from rfl]
    norm_num [Finset.prod_range_succ]
  have hip2 : intProd ((4 : ℤ) - 2 * 3 + 2) (4 - 2 * 2 - 1) = 1 := by
    unfold intProd
    rw [show ((4 : ℤ) - 2 * 2 - 1 - ((4 : ℤ) - 2 * 3 + 2) + 1 : ℤ).toNat = 0 from rfl]
    norm_num
  rw [hip0, hip1, hip2]
  norm_num [X1, Nat.factorial]

/-- **Table 1 Control (`k = 1`)**: `ℙ_ℍ(F_1) = 3 / 8` (matching Romik 2013 and `arXiv:2611.26570v1`). -/
theorem P_H_Fk_one : P_H_Fk 1 = 3 / 8 := by
  unfold P_H_Fk
  change (∑ j : Fin 1, (-1 : ℚ) ^ (j : ℕ) * M_k 1 0 j.succ * 1) = 3 / 8
  rw [Fin.sum_univ_one]
  change (-1 : ℚ) ^ 0 * M_entry 0 0 true false * 1 = 3 / 8
  norm_num [M_entry, kernelSum, edgeWeightInf, edgeLimitTerm, archSupport, archWeight,
    Finset.Icc_self, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    Finset.sum_range_succ, H_inf_2_1, H_inf_diag, catalan_small.2.1]

/-- **Table 1 Control (`k = 2`)**: `ℙ_ℍ(F_2) = 59 / 1024` (matching Romik 2013 and
`arXiv:2611.26570v1`). -/
theorem P_H_Fk_two : P_H_Fk 2 = 59 / 1024 := by
  unfold P_H_Fk
  have h12 : H_inf 1 2 = 5 / 8 := by rw [H_inf_antisymm 1 2, H_inf_2_1]; norm_num
  have h13 : H_inf 1 3 = -1 / 2 := by rw [H_inf_antisymm 1 3, H_inf_3_1]; norm_num
  have h14 : H_inf 1 4 = 55 / 128 := by rw [H_inf_antisymm 1 4, H_inf_4_1]; norm_num
  have h23 : H_inf 2 3 = 1 / 4 := by rw [H_inf_antisymm 2 3, H_inf_3_2]; norm_num
  have h24 : H_inf 2 4 = -253 / 1024 := by rw [H_inf_antisymm 2 4, H_inf_4_2]; norm_num
  have h34 : H_inf 3 4 = 33 / 256 := by rw [H_inf_antisymm 3 4, H_inf_4_3]; norm_num
  have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc34 : Finset.Icc 3 4 = {3, 4} := by decide
  have hIcc14 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have h00_tf : M_entry 0 0 true false = 3 / 8 := by
    norm_num [M_entry, kernelSum, edgeWeightInf, edgeLimitTerm, archSupport, archWeight,
      Finset.Icc_self, hIcc12, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      Finset.sum_range_succ, H_inf_2_1, H_inf_diag, catalan_small.2.1]
  have h11_tf : M_entry 1 1 true false = 77 / 256 := by
    simp only [M_entry, kernelSum, edgeWeightInf, edgeLimitTerm, archSupport, archWeight,
      ↓reduceIte, Bool.false_eq_true, show 1 + 2 = 3 by rfl, show 2 * 1 + 2 = 4 by rfl,
      hIcc34, hIcc14]
    simp only [Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_singleton]
    norm_num [Finset.sum_range_succ, H_inf_3_1, H_inf_3_2, H_inf_4_1, H_inf_4_2, H_inf_4_3,
      H_inf_diag, h34, catalan_small.2.2.1, catalan_small.2.2.2]
  have h01_tt : M_entry 0 1 true true = 259 / 1024 := by
    simp only [M_entry, kernelSum, archSupport, archWeight, ↓reduceIte,
      show 0 + 2 = 2 by rfl, Finset.Icc_self,
      show 1 + 2 = 3 by rfl, show 2 * 1 + 2 = 4 by rfl, hIcc34]
    simp only [Finset.sum_singleton, Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ))]
    norm_num [h23, h24]
  have h01_ff : M_entry 0 1 false false = 59 / 1024 := by
    simp only [M_entry, kernelSum, edgeWeightInf, edgeLimitTerm, archSupport, archWeight,
      Bool.false_eq_true, ↓reduceIte, show 2 * 0 + 2 = 2 by rfl, show 2 * 1 + 2 = 4 by rfl,
      hIcc12, hIcc14]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_singleton]
    norm_num [Finset.sum_range_succ, H_inf_2_1, H_inf_diag, h12, h13, h14, h23, h24,
      catalan_small.1, catalan_small.2.1, catalan_small.2.2.1, catalan_small.2.2.2]
  have h01_tf : M_entry 0 1 true false = 131 / 1024 := by
    simp only [M_entry, kernelSum, edgeWeightInf, edgeLimitTerm, archSupport, archWeight,
      ↓reduceIte, Bool.false_eq_true, show 0 + 2 = 2 by rfl,
      Finset.Icc_self, show 2 * 1 + 2 = 4 by rfl, hIcc14]
    simp only [Finset.sum_singleton,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ))]
    norm_num [Finset.sum_range_succ, H_inf_2_1, H_inf_diag, h23, h24, catalan_small.2.1]
  have h01_ft : M_entry 0 1 false true = -325 / 1024 := by
    simp only [M_entry, kernelSum, edgeWeightInf, edgeLimitTerm, archSupport, archWeight,
      ↓reduceIte, Bool.false_eq_true, show 1 + 2 = 3 by rfl, show 2 * 1 + 2 = 4 by rfl,
      show 2 * 0 + 2 = 2 by rfl, hIcc34, hIcc12]
    simp only [Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.sum_singleton]
    norm_num [Finset.sum_range_succ, H_inf_3_1, H_inf_3_2, H_inf_4_1, H_inf_4_2,
      catalan_small.2.2.1, catalan_small.2.2.2]
  -- Expand the `4 × 4` Pfaffian over `Fin 3` and `Fin 1`
  change
    (∑ j : Fin 3, (-1 : ℚ) ^ (j : ℕ) * M_k 2 0 j.succ *
      ∑ j₁ : Fin 1, (-1 : ℚ) ^ (j₁ : ℕ) *
        M_k 2 (drop0AndSucc 1 j 0) (drop0AndSucc 1 j j₁.succ) * 1) = 59 / 1024
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_one]
  change
    (-1 : ℚ) ^ 0 * M_entry 0 0 true false * ((-1 : ℚ) ^ 0 * M_entry 1 1 true false * 1) +
    (-1 : ℚ) ^ 1 * M_entry 0 1 true true * ((-1 : ℚ) ^ 0 * M_entry 0 1 false false * 1) +
    (-1 : ℚ) ^ 2 * M_entry 0 1 true false * ((-1 : ℚ) ^ 0 * M_entry 0 1 false true * 1) =
    59 / 1024
  rw [h00_tf, h11_tf, h01_tt, h01_ff, h01_tf, h01_ft]
  norm_num

end BerestyckiRomik
