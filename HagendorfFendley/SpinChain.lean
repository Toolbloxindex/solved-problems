module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic

/-!
# Periodic Spin-1/2 XYZ Chain, Discrete Symmetries, and Parity Sectors

This module defines the $2^N$-dimensional spin-1/2 chain `(Fin N → Bool) → R` over an arbitrary
commutative ring `R`, the periodic XYZ Hamiltonian $H_N(J_x, J_y, J_z)$, the cyclic translation
operator $T_N$, spatial reflection $P_N$, and spin-flip parity $S_N$.

It establishes all exact commutation relations, constructs explicit combinatorial orbit bases
over `ℤ` (and hence any `ℚ`-algebra `R`) for the joint zero-momentum spin-parity reflection
subspaces $V_{N,s}^+$ and $V_{N,s}^-$, proves the exact odd-length dimension gap
$\dim V_{N,s}^+ - \dim V_{N,s}^- = 2^{(N-1)/2}$, and links restricted operator matrices to
`LinearMap.restrict` and characteristic polynomials.
-/

@[expose] public section

namespace HagendorfFendley

open Matrix BigOperators

/-! ### 1. Spin Configurations, Binary Encoding, and Parity -/

/-- A spin configuration on a periodic chain of length `N`:
`false` denotes spin up (`|+⟩`, `σ^z = +1`) and `true` denotes spin down (`|-⟩`, `σ^z = -1`). -/
abbrev Config (N : ℕ) := Fin N → Bool

/-- The $2^N$-dimensional spin chain state space over a ring `R`. -/
abbrev SpinSpace (R : Type*) (N : ℕ) := Config N → R

/-- Sign associated with a Boolean spin or parity (`false ↦ +1`, `true ↦ -1`). -/
def paritySign (R : Type*) [Ring R] (b : Bool) : R :=
  if b then -1 else 1

@[simp] lemma paritySign_false (R : Type*) [Ring R] : paritySign R false = 1 := rfl
@[simp] lemma paritySign_true (R : Type*) [Ring R] : paritySign R true = -1 := rfl

lemma paritySign_sq (R : Type*) [Ring R] (b : Bool) :
    paritySign R b * paritySign R b = 1 := by
  cases b <;> simp [paritySign]

lemma paritySign_not (R : Type*) [Ring R] (b : Bool) :
    paritySign R (!b) = -paritySign R b := by
  cases b <;> simp [paritySign]

lemma paritySign_xor (R : Type*) [Ring R] (a b : Bool) :
    paritySign R (xor a b) = paritySign R a * paritySign R b := by
  cases a <;> cases b <;> simp [paritySign]

lemma map_paritySign {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (b : Bool) :
    f (paritySign R b) = paritySign S b := by
  cases b <;> simp [paritySign]

/-- Number of down spins (`true` entries) in a configuration. -/
def downCount {N : ℕ} (σ : Config N) : ℕ :=
  (Finset.univ.filter fun j => σ j = true).card

/-- Spin-parity Boolean of a configuration (`false` = even down spins / `S_N = +1`,
`true` = odd down spins / `S_N = -1`). -/
def spinParityBool {N : ℕ} (σ : Config N) : Bool :=
  decide (downCount σ % 2 = 1)

lemma prod_paritySign_eq_neg_one_pow {R : Type*} [CommRing R] {N : ℕ} (σ : Config N) :
    ∏ j : Fin N, paritySign R (σ j) = (-1 : R) ^ downCount σ := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := fun j => σ j = true) (f := fun j => paritySign R (σ j))
  rw [← hsplit]
  have h1 : ∏ j ∈ Finset.univ.filter (fun j => σ j = true), paritySign R (σ j) =
      (-1 : R) ^ downCount σ := by
    rw [downCount]
    calc ∏ j ∈ Finset.univ.filter (fun j => σ j = true), paritySign R (σ j)
        = ∏ _j ∈ Finset.univ.filter (fun j => σ j = true), (-1 : R) := by
          apply Finset.prod_congr rfl
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [hj]
      _ = (-1 : R) ^ (Finset.univ.filter (fun j => σ j = true)).card := Finset.prod_const _
  have h2 : ∏ j ∈ Finset.univ.filter (fun j => ¬ σ j = true), paritySign R (σ j) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hj
    simp [hj]
  rw [h1, h2, mul_one]

lemma prod_paritySign_eq_spinParity {R : Type*} [CommRing R] {N : ℕ} (σ : Config N) :
    ∏ j : Fin N, paritySign R (σ j) = paritySign R (spinParityBool σ) := by
  rw [prod_paritySign_eq_neg_one_pow, spinParityBool]
  rcases Nat.mod_two_eq_zero_or_one (downCount σ) with h | h
  · have hev : Even (downCount σ) := Nat.even_iff.mpr h
    rw [hev.neg_one_pow]
    simp [h]
  · have hodd : Odd (downCount σ) := Nat.odd_iff.mpr h
    rw [hodd.neg_one_pow]
    simp [h]

lemma downCount_update_not {N : ℕ} (σ : Config N) (j : Fin N) :
    (if σ j then downCount (Function.update σ j (!σ j)) + 1 = downCount σ
     else downCount (Function.update σ j (!σ j)) = downCount σ + 1) := by
  have hcard : ∀ (τ : Config N), τ j = false →
      downCount (Function.update τ j true) = downCount τ + 1 := by
    intro τ hτ
    have hset : Finset.univ.filter (fun k => Function.update τ j true k = true) =
        insert j (Finset.univ.filter (fun k => τ k = true)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    have hnotmem : j ∉ Finset.univ.filter (fun k => τ k = true) := by
      simp [hτ]
    rw [downCount, downCount, hset, Finset.card_insert_of_notMem hnotmem]
  cases h : σ j with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    exact hcard σ h
  | true =>
    simp only [↓reduceIte, Bool.not_true]
    have h1 := hcard (Function.update σ j false) (by simp)
    have h2 : Function.update (Function.update σ j false) j true = σ := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [h]
      · simp [Function.update_of_ne hkj]
    rw [h2] at h1
    exact h1.symm

lemma spinParityBool_update_not {N : ℕ} (σ : Config N) (j : Fin N) :
    spinParityBool (Function.update σ j (!σ j)) = !spinParityBool σ := by
  have h := downCount_update_not σ j
  unfold spinParityBool
  cases hσ : σ j <;> simp [hσ] at h
  · rcases Nat.mod_two_eq_zero_or_one (downCount σ) with hm | hm <;>
      simp [h, Nat.add_mod, hm]
  · rcases Nat.mod_two_eq_zero_or_one (downCount (Function.update σ j false)) with hm | hm <;>
      simp [← h, Nat.add_mod, hm]

/-- Computable binary integer encoding of a spin configuration, giving a canonical total order. -/
def configCode {N : ℕ} (σ : Config N) : ℕ :=
  ∑ j : Fin N, if σ j then 2 ^ j.val else 0

lemma configCode_succ {N : ℕ} (σ : Config (N + 1)) :
    configCode σ = (if σ 0 then 1 else 0) + 2 * configCode (fun j : Fin N => σ j.succ) := by
  unfold configCode
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

lemma configCode_injective {N : ℕ} : Function.Injective (@configCode N) := by
  induction N with
  | zero =>
    intro σ τ _
    ext j
    exact j.elim0
  | succ N ih =>
    intro σ τ h
    rw [configCode_succ, configCode_succ] at h
    have h0 : σ 0 = τ 0 := by
      cases hσ : σ 0 <;> cases hτ : τ 0 <;> simp [hσ, hτ] at h ⊢ <;> omega
    have hrest : configCode (fun j : Fin N => σ j.succ) =
        configCode (fun j : Fin N => τ j.succ) := by
      rw [h0] at h; omega
    have htail := ih hrest
    ext j
    refine Fin.cases h0 (fun k => congr_fun htail k) j

/-! ### 2. Configuration Permutations: Translation and Reflection -/

/-- Cyclic right shift of a configuration by `k` sites: `(shiftConfig k σ) j = σ (j - k)`. -/
def shiftConfig {N : ℕ} [NeZero N] (k : Fin N) (σ : Config N) : Config N :=
  fun j => σ (j - k)

/-- One-site cyclic right translation on configurations. -/
def translateConfig {N : ℕ} [NeZero N] (σ : Config N) : Config N :=
  shiftConfig 1 σ

/-- Spatial reflection reversing site order on configurations. -/
def reflectConfig {N : ℕ} (σ : Config N) : Config N :=
  fun j => σ j.rev

@[simp] lemma shiftConfig_zero {N : ℕ} [NeZero N] (σ : Config N) :
    shiftConfig 0 σ = σ := by
  ext j; simp [shiftConfig]

lemma shiftConfig_add {N : ℕ} [NeZero N] (k l : Fin N) (σ : Config N) :
    shiftConfig k (shiftConfig l σ) = shiftConfig (k + l) σ := by
  ext j; simp [shiftConfig, sub_sub]

lemma shiftConfig_neg_cancel {N : ℕ} [NeZero N] (k : Fin N) (σ : Config N) :
    shiftConfig (-k) (shiftConfig k σ) = σ := by
  rw [shiftConfig_add, neg_add_cancel, shiftConfig_zero]

lemma shiftConfig_cancel_neg {N : ℕ} [NeZero N] (k : Fin N) (σ : Config N) :
    shiftConfig k (shiftConfig (-k) σ) = σ := by
  rw [shiftConfig_add, add_neg_cancel, shiftConfig_zero]

lemma shiftConfig_nsmul_eq {N : ℕ} [NeZero N] (d : Fin N) (σ : Config N)
    (h : shiftConfig d σ = σ) (c : ℕ) :
    shiftConfig (c • d) σ = σ := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [succ_nsmul, ← shiftConfig_add, h, ih]

@[simp] lemma reflectConfig_involutive {N : ℕ} (σ : Config N) :
    reflectConfig (reflectConfig σ) = σ := by
  ext j; simp [reflectConfig]

lemma fin_rev_sub {N : ℕ} [NeZero N] (j k : Fin N) :
    (j - k).rev = j.rev + k := by
  ext
  have hN : 0 < N := NeZero.pos N
  have hj : j.val < N := j.isLt
  have hk : k.val < N := k.isLt
  simp only [Fin.val_rev, Fin.val_sub, Fin.val_add]
  by_cases h : k.val ≤ j.val
  · have h1 : (N - k.val + j.val) % N = j.val - k.val := by
      have heq : N - k.val + j.val = (j.val - k.val) + N := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (N - (j.val + 1) + k.val) % N = N - (j.val + 1) + k.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    omega
  · have h1 : (N - k.val + j.val) % N = N - k.val + j.val :=
      Nat.mod_eq_of_lt (by omega)
    have h2 : (N - (j.val + 1) + k.val) % N = k.val - j.val - 1 := by
      have heq : N - (j.val + 1) + k.val = (k.val - j.val - 1) + N := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    omega

lemma fin_rev_add {N : ℕ} [NeZero N] (j k : Fin N) :
    (j + k).rev = j.rev - k := by
  have h := fin_rev_sub (j + k) k
  rw [add_sub_cancel_right] at h
  have h' : j.rev - k = (j + k).rev := by
    rw [h, add_sub_cancel_right]
  exact h'.symm

lemma reflectConfig_shiftConfig {N : ℕ} [NeZero N] (k : Fin N) (σ : Config N) :
    reflectConfig (shiftConfig k σ) = shiftConfig (-k) (reflectConfig σ) := by
  ext j
  simp only [reflectConfig, shiftConfig, sub_neg_eq_add]
  rw [fin_rev_add]

lemma shiftConfig_reflectConfig {N : ℕ} [NeZero N] (k : Fin N) (σ : Config N) :
    shiftConfig k (reflectConfig σ) = reflectConfig (shiftConfig (-k) σ) := by
  rw [reflectConfig_shiftConfig, neg_neg]

lemma downCount_comp_equiv {N : ℕ} (e : Fin N ≃ Fin N) (σ : Config N) :
    downCount (fun j => σ (e j)) = downCount σ := by
  unfold downCount
  apply Finset.card_bij (fun j _ => e j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact e.injective h
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa using hj

lemma downCount_shiftConfig {N : ℕ} [NeZero N] (k : Fin N) (σ : Config N) :
    downCount (shiftConfig k σ) = downCount σ :=
  downCount_comp_equiv (Equiv.subRight k) σ

lemma downCount_reflectConfig {N : ℕ} (σ : Config N) :
    downCount (reflectConfig σ) = downCount σ :=
  downCount_comp_equiv Fin.revPerm σ

lemma spinParityBool_shiftConfig {N : ℕ} [NeZero N] (k : Fin N) (σ : Config N) :
    spinParityBool (shiftConfig k σ) = spinParityBool σ := by
  simp [spinParityBool, downCount_shiftConfig]

lemma spinParityBool_reflectConfig {N : ℕ} (σ : Config N) :
    spinParityBool (reflectConfig σ) = spinParityBool σ := by
  simp [spinParityBool, downCount_reflectConfig]

/-- Permutation equivalence on `Config N` for `k`-site shift. -/
def shiftPerm {N : ℕ} [NeZero N] (k : Fin N) : Equiv.Perm (Config N) where
  toFun := shiftConfig k
  invFun := shiftConfig (-k)
  left_inv := shiftConfig_neg_cancel k
  right_inv := shiftConfig_cancel_neg k

/-- Permutation equivalence on `Config N` for spatial reflection. -/
def reflectPerm (N : ℕ) : Equiv.Perm (Config N) where
  toFun := reflectConfig
  invFun := reflectConfig
  left_inv := reflectConfig_involutive
  right_inv := reflectConfig_involutive

/-! ### 3. Pauli Operators, XYZ Hamiltonian, and Symmetry Matrices -/

/-- Permutation matrix acting on basis vectors by `e_σ ↦ e_{π σ}`. -/
def permMatrix (R : Type*) [Ring R] {α : Type*} [DecidableEq α] (π : Equiv.Perm α) :
    Matrix α α R :=
  Matrix.of fun τ σ => if τ = π σ then 1 else 0

@[simp] lemma permMatrix_apply (R : Type*) [Ring R] {α : Type*} [DecidableEq α]
    (π : Equiv.Perm α) (τ σ : α) :
    permMatrix R π τ σ = if τ = π σ then 1 else 0 := rfl

lemma permMatrix_mul (R : Type*) [Ring R] {α : Type*} [Fintype α] [DecidableEq α]
    (π₁ π₂ : Equiv.Perm α) :
    permMatrix R π₁ * permMatrix R π₂ = permMatrix R (π₁ * π₂) := by
  ext τ σ
  simp only [Matrix.mul_apply, permMatrix_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (π₂ σ)]
  · simp only [↓reduceIte, mul_one]
    rfl
  · intro x _ hx
    simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMatrix_one (R : Type*) [Ring R] {α : Type*} [DecidableEq α] :
    permMatrix R (1 : Equiv.Perm α) = 1 := by
  ext τ σ
  simp only [permMatrix_apply, Equiv.Perm.coe_one, id_eq, Matrix.one_apply]
  rfl

lemma permMatrix_mulVec (R : Type*) [Ring R] {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (v : α → R) (τ : α) :
    (permMatrix R π *ᵥ v) τ = v (π.symm τ) := by
  simp only [Matrix.mulVec, dotProduct, permMatrix_apply]
  rw [Finset.sum_eq_single (π.symm τ)]
  · simp
  · intro x _ hx
    have hne : τ ≠ π x := fun h => hx (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMatrix_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    {α : Type*} [DecidableEq α] (π : Equiv.Perm α) :
    (permMatrix R π).map f = permMatrix S π := by
  ext τ σ
  simp only [Matrix.map_apply, permMatrix_apply]
  split_ifs <;> simp

lemma permMatrix_mul_right (R : Type*) [Ring R] {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α R) (π : Equiv.Perm α) (τ σ : α) :
    (M * permMatrix R π) τ σ = M τ (π σ) := by
  simp only [Matrix.mul_apply, permMatrix_apply]
  rw [Finset.sum_eq_single (π σ)]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMatrix_mul_left (R : Type*) [Ring R] {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (M : Matrix α α R) (τ σ : α) :
    (permMatrix R π * M) τ σ = M (π.symm τ) σ := by
  simp only [Matrix.mul_apply, permMatrix_apply]
  rw [Finset.sum_eq_single (π.symm τ)]
  · simp
  · intro x _ hx
    have hne : τ ≠ π x := fun h => hx (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- One-site cyclic translation operator $T_N$. -/
def translationMatrix (R : Type*) [Ring R] (N : ℕ) [NeZero N] :
    Matrix (Config N) (Config N) R :=
  permMatrix R (shiftPerm 1)

/-- Spatial reflection operator $P_N$. -/
def reflectionMatrix (R : Type*) [Ring R] (N : ℕ) :
    Matrix (Config N) (Config N) R :=
  permMatrix R (reflectPerm N)

/-- Spin-flip parity operator $S_N = \prod_{j=1}^N \sigma_j^z$. -/
def spinParityMatrix (R : Type*) [Ring R] (N : ℕ) :
    Matrix (Config N) (Config N) R :=
  Matrix.diagonal fun σ => paritySign R (spinParityBool σ)

/-- Single-site Pauli $\sigma_j^x$ flipping site `j`. -/
def sigmaX (R : Type*) [Ring R] {N : ℕ} (j : Fin N) :
    Matrix (Config N) (Config N) R :=
  Matrix.of fun τ σ => if τ = Function.update σ j (!σ j) then 1 else 0

/-- Single-site Pauli $\sigma_j^z$ acting diagonally by $+1$ on `false` and $-1$ on `true`. -/
def sigmaZ (R : Type*) [Ring R] {N : ℕ} (j : Fin N) :
    Matrix (Config N) (Config N) R :=
  Matrix.diagonal fun σ => paritySign R (σ j)

/-- Single-site real operator $i \sigma_j^y = \sigma_j^z \sigma_j^x$, allowing
$\sigma_j^y \sigma_k^y = -(i\sigma_j^y)(i\sigma_k^y)$ to be defined over any ring `R`. -/
def iSigmaY (R : Type*) [Ring R] {N : ℕ} (j : Fin N) :
    Matrix (Config N) (Config N) R :=
  sigmaZ R j * sigmaX R j

/-- Literal complex single-site Pauli $\sigma_j^y$ with $\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
def sigmaYComplex {N : ℕ} (j : Fin N) : Matrix (Config N) (Config N) ℂ :=
  Matrix.of fun τ σ =>
    if τ = Function.update σ j (!σ j) then
      if σ j then -Complex.I else Complex.I
    else 0

lemma sigmaX_apply (R : Type*) [Ring R] {N : ℕ} (j : Fin N) (τ σ : Config N) :
    sigmaX R j τ σ = if τ = Function.update σ j (!σ j) then 1 else 0 := rfl

lemma sigmaZ_apply (R : Type*) [Ring R] {N : ℕ} (j : Fin N) (τ σ : Config N) :
    sigmaZ R j τ σ = if τ = σ then paritySign R (σ j) else 0 := by
  simp only [sigmaZ, Matrix.diagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl

lemma iSigmaY_apply (R : Type*) [Ring R] {N : ℕ} (j : Fin N) (τ σ : Config N) :
    iSigmaY R j τ σ =
      if τ = Function.update σ j (!σ j) then -paritySign R (σ j) else 0 := by
  simp only [iSigmaY, sigmaZ, Matrix.diagonal_mul, sigmaX_apply]
  split_ifs with h
  · rw [h, Function.update_self, paritySign_not, mul_one]
  · rw [mul_zero]

lemma sigmaYComplex_eq_neg_I_smul {N : ℕ} (j : Fin N) :
    sigmaYComplex j = (-Complex.I) • iSigmaY ℂ j := by
  ext τ σ
  simp only [sigmaYComplex, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, iSigmaY_apply]
  by_cases h : τ = Function.update σ j (!σ j)
  · simp only [h, ↓reduceIte]
    cases σ j <;> simp [paritySign]
  · simp [h]

lemma sigmaYComplex_mul_eq_neg_iSigmaY_mul {N : ℕ} (j k : Fin N) :
    sigmaYComplex j * sigmaYComplex k = -(iSigmaY ℂ j * iSigmaY ℂ k) := by
  rw [sigmaYComplex_eq_neg_I_smul, sigmaYComplex_eq_neg_I_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    simp [Complex.I_mul_I]
  rw [h, neg_one_smul]

/-- Unscaled periodic XYZ Hamiltonian $\sum_{j=0}^{N-1} (J_x \sigma_j^x \sigma_{j+1}^x +
J_y \sigma_j^y \sigma_{j+1}^y + J_z \sigma_j^z \sigma_{j+1}^z)$ over any commutative ring `R`. -/
def xyzHamiltonianRaw {R : Type*} [CommRing R] (N : ℕ) [NeZero N] (Jx Jy Jz : R) :
    Matrix (Config N) (Config N) R :=
  ∑ j : Fin N,
    (Jx • (sigmaX R j * sigmaX R (j + 1)) -
     Jy • (iSigmaY R j * iSigmaY R (j + 1)) +
     Jz • (sigmaZ R j * sigmaZ R (j + 1)))

/-- Periodic spin-1/2 XYZ Hamiltonian in the exact normalization of Hagendorf and Fendley (2012),
Eq. (1): $H_N(J_x, J_y, J_z; E_0) = -\frac{1}{2} \sum_{j=1}^N (J_x \sigma_j^x \sigma_{j+1}^x +
J_y \sigma_j^y \sigma_{j+1}^y + J_z \sigma_j^z \sigma_{j+1}^z) + E_0 I$. -/
def xyzHamiltonian {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N]
    (Jx Jy Jz E0 : R) : Matrix (Config N) (Config N) R :=
  (algebraMap ℚ R (-(1 / 2 : ℚ))) • xyzHamiltonianRaw N Jx Jy Jz + E0 • 1

lemma xyzHamiltonian_complex_eq_pauli (N : ℕ) [NeZero N] (Jx Jy Jz E0 : ℂ) :
    xyzHamiltonian N Jx Jy Jz E0 =
      (-(1 / 2 : ℂ)) • (∑ j : Fin N,
        (Jx • (sigmaX ℂ j * sigmaX ℂ (j + 1)) +
         Jy • (sigmaYComplex j * sigmaYComplex (j + 1)) +
         Jz • (sigmaZ ℂ j * sigmaZ ℂ (j + 1)))) + E0 • 1 := by
  unfold xyzHamiltonian xyzHamiltonianRaw
  congr 1
  congr 1
  · norm_num
  · apply Finset.sum_congr rfl
    intro j _
    rw [sigmaYComplex_mul_eq_neg_iSigmaY_mul, smul_neg, sub_eq_add_neg]

lemma sigmaX_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {N : ℕ} (j : Fin N) :
    (sigmaX R j).map f = sigmaX S j := by
  ext τ σ; simp only [Matrix.map_apply, sigmaX_apply]; split_ifs <;> simp

lemma sigmaZ_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {N : ℕ} (j : Fin N) :
    (sigmaZ R j).map f = sigmaZ S j := by
  ext τ σ; simp only [Matrix.map_apply, sigmaZ_apply]; split_ifs <;> simp [map_paritySign]

lemma iSigmaY_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {N : ℕ} (j : Fin N) :
    (iSigmaY R j).map f = iSigmaY S j := by
  rw [iSigmaY, iSigmaY, ← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, sigmaZ_map, sigmaX_map]

lemma map_smul_ringHom {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    {m n : Type*} (c : R) (M : Matrix m n R) :
    (c • M).map f = f c • M.map f := by
  ext i j; simp [Matrix.map_apply, Matrix.smul_apply]

lemma xyzHamiltonianRaw_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (N : ℕ) [NeZero N] (Jx Jy Jz : R) :
    (xyzHamiltonianRaw N Jx Jy Jz).map f = xyzHamiltonianRaw N (f Jx) (f Jy) (f Jz) := by
  unfold xyzHamiltonianRaw
  rw [← RingHom.mapMatrix_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hmul : ∀ A B : Matrix (Config N) (Config N) R,
      (A * B).map f = A.map f * B.map f := fun A B => by
    rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
  simp only [map_add, map_sub, RingHom.mapMatrix_apply, map_smul_ringHom, hmul,
    sigmaX_map, iSigmaY_map, sigmaZ_map]

lemma xyzHamiltonian_map {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →ₐ[ℚ] S) (N : ℕ) [NeZero N] (Jx Jy Jz E0 : R) :
    (xyzHamiltonian N Jx Jy Jz E0).map f =
      xyzHamiltonian N (f Jx) (f Jy) (f Jz) (f E0) := by
  unfold xyzHamiltonian
  have hone : (1 : Matrix (Config N) (Config N) R).map f.toRingHom = 1 := by
    ext τ σ; simp [Matrix.one_apply]
  change (algebraMap ℚ R (-(1 / 2 : ℚ)) • xyzHamiltonianRaw N Jx Jy Jz + E0 • 1).map f.toRingHom = _
  rw [← RingHom.mapMatrix_apply, map_add, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    map_smul_ringHom, map_smul_ringHom, xyzHamiltonianRaw_map, hone]
  simp [AlgHom.commutes]

/-! ### 4. Exact Commutation Relations -/

lemma reflectionMatrix_sq (R : Type*) [Ring R] (N : ℕ) :
    reflectionMatrix R N * reflectionMatrix R N = 1 := by
  rw [reflectionMatrix, permMatrix_mul, ← permMatrix_one]
  congr 1
  ext σ j
  simp [reflectPerm, reflectConfig]

lemma spinParityMatrix_sq (R : Type*) [CommRing R] (N : ℕ) :
    spinParityMatrix R N * spinParityMatrix R N = 1 := by
  rw [spinParityMatrix, Matrix.diagonal_mul_diagonal]
  ext τ σ
  simp [Matrix.diagonal_apply, Matrix.one_apply, paritySign_sq]

lemma translationMatrix_pow_eq_shiftPerm (R : Type*) [Ring R] (N : ℕ) [NeZero N] (k : ℕ) :
    (translationMatrix R N) ^ k = permMatrix R (shiftPerm (Fin.ofNat N k)) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    rw [← permMatrix_one]
    congr 1
    ext σ j
    simp [shiftPerm]
  | succ k ih =>
    rw [pow_succ, ih, translationMatrix, permMatrix_mul]
    congr 1
    ext σ j
    simp only [Equiv.Perm.mul_apply, shiftPerm, Equiv.coe_fn_mk]
    rw [shiftConfig_add]
    congr 1
    ext
    simp [Fin.val_add, Nat.add_mod]

lemma translationMatrix_pow_N (R : Type*) [Ring R] (N : ℕ) [NeZero N] :
    (translationMatrix R N) ^ N = 1 := by
  rw [translationMatrix_pow_eq_shiftPerm, ← permMatrix_one]
  congr 1
  ext σ j
  have h0 : Fin.ofNat N N = (0 : Fin N) := by ext; simp
  rw [h0]
  simp [shiftPerm]

lemma reflection_translation_reflection (R : Type*) [Ring R] (N : ℕ) [NeZero N] :
    reflectionMatrix R N * translationMatrix R N * reflectionMatrix R N =
      permMatrix R (shiftPerm (-1)) := by
  rw [reflectionMatrix, translationMatrix, permMatrix_mul, permMatrix_mul]
  congr 1
  ext σ j
  simp only [Equiv.Perm.mul_apply, reflectPerm, shiftPerm, Equiv.coe_fn_mk]
  rw [reflectConfig_shiftConfig, reflectConfig_involutive]

lemma translation_inv_mul (R : Type*) [Ring R] (N : ℕ) [NeZero N] :
    permMatrix R (shiftPerm (-1)) * translationMatrix R N = 1 := by
  rw [translationMatrix, permMatrix_mul, ← permMatrix_one]
  congr 1
  ext σ j
  simp only [Equiv.Perm.mul_apply, shiftPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
  rw [shiftConfig_neg_cancel]

lemma translation_mul_inv (R : Type*) [Ring R] (N : ℕ) [NeZero N] :
    translationMatrix R N * permMatrix R (shiftPerm (-1)) = 1 := by
  rw [translationMatrix, permMatrix_mul, ← permMatrix_one]
  congr 1
  ext σ j
  simp only [Equiv.Perm.mul_apply, shiftPerm, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
  rw [shiftConfig_cancel_neg]

lemma permMatrix_comm_diagonal (R : Type*) [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (d : α → R) (hd : ∀ x, d (π x) = d x) :
    permMatrix R π * Matrix.diagonal d = Matrix.diagonal d * permMatrix R π := by
  ext τ σ
  rw [permMatrix_mul_left, Matrix.diagonal_mul, permMatrix_apply, Matrix.diagonal_apply]
  by_cases h : τ = π σ
  · subst h
    simp [hd σ]
  · have h' : π.symm τ ≠ σ := fun heq => h (by rw [← heq, Equiv.apply_symm_apply])
    simp [h, h']

lemma translation_comm_spinParity (R : Type*) [CommRing R] (N : ℕ) [NeZero N] :
    translationMatrix R N * spinParityMatrix R N = spinParityMatrix R N * translationMatrix R N :=
  permMatrix_comm_diagonal R (shiftPerm 1) _ (fun σ => by
    change paritySign R (spinParityBool (shiftConfig 1 σ)) = paritySign R (spinParityBool σ)
    rw [spinParityBool_shiftConfig])

lemma reflection_comm_spinParity (R : Type*) [CommRing R] (N : ℕ) :
    reflectionMatrix R N * spinParityMatrix R N = spinParityMatrix R N * reflectionMatrix R N :=
  permMatrix_comm_diagonal R (reflectPerm N) _ (fun σ => by
    change paritySign R (spinParityBool (reflectConfig σ)) = paritySign R (spinParityBool σ)
    rw [spinParityBool_reflectConfig])

lemma sigmaX_mul_comm {R : Type*} [Ring R] {N : ℕ} (j k : Fin N) :
    sigmaX R j * sigmaX R k = sigmaX R k * sigmaX R j := by
  by_cases hjk : j = k
  · subst hjk; rfl
  · ext τ σ
    simp only [Matrix.mul_apply, sigmaX_apply]
    rw [Finset.sum_eq_single (Function.update σ k (!σ k)),
        Finset.sum_eq_single (Function.update σ j (!σ j))]
    · simp only [↓reduceIte, mul_one]
      have hcomm : Function.update (Function.update σ k (!σ k)) j (!(Function.update σ k (!σ k) j)) =
          Function.update (Function.update σ j (!σ j)) k (!(Function.update σ j (!σ j) k)) := by
        rw [Function.update_of_ne hjk, Function.update_of_ne (Ne.symm hjk)]
        exact Function.update_comm (Ne.symm hjk) (!σ k) (!σ j) σ
      rw [hcomm]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma sigmaZ_mul_comm {R : Type*} [CommRing R] {N : ℕ} (j k : Fin N) :
    sigmaZ R j * sigmaZ R k = sigmaZ R k * sigmaZ R j := by
  simp only [sigmaZ, Matrix.diagonal_mul_diagonal]
  congr 1; ext σ; ring

lemma iSigmaY_mul_comm {R : Type*} [CommRing R] {N : ℕ} (j k : Fin N) :
    iSigmaY R j * iSigmaY R k = iSigmaY R k * iSigmaY R j := by
  by_cases hjk : j = k
  · subst hjk; rfl
  · ext τ σ
    simp only [Matrix.mul_apply, iSigmaY_apply]
    rw [Finset.sum_eq_single (Function.update σ k (!σ k)),
        Finset.sum_eq_single (Function.update σ j (!σ j))]
    · simp only [↓reduceIte]
      have hcomm : Function.update (Function.update σ k (!σ k)) j (!(Function.update σ k (!σ k) j)) =
          Function.update (Function.update σ j (!σ j)) k (!(Function.update σ j (!σ j) k)) := by
        rw [Function.update_of_ne hjk, Function.update_of_ne (Ne.symm hjk)]
        exact Function.update_comm (Ne.symm hjk) (!σ k) (!σ j) σ
      rw [hcomm]
      split_ifs
      · rw [Function.update_of_ne hjk, Function.update_of_ne (Ne.symm hjk)]; ring
      · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma sigmaX_comm_spinParity_anticomm {R : Type*} [CommRing R] {N : ℕ} (j : Fin N) :
    spinParityMatrix R N * sigmaX R j = -(sigmaX R j * spinParityMatrix R N) := by
  ext τ σ
  simp only [spinParityMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
    sigmaX_apply]
  split_ifs with h
  · rw [h, spinParityBool_update_not, paritySign_not]; ring
  · ring

lemma iSigmaY_comm_spinParity_anticomm {R : Type*} [CommRing R] {N : ℕ} (j : Fin N) :
    spinParityMatrix R N * iSigmaY R j = -(iSigmaY R j * spinParityMatrix R N) := by
  ext τ σ
  simp only [spinParityMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
    iSigmaY_apply]
  split_ifs with h
  · rw [h, spinParityBool_update_not, paritySign_not]; ring
  · ring

lemma sigmaZ_comm_spinParity {R : Type*} [CommRing R] {N : ℕ} (j : Fin N) :
    spinParityMatrix R N * sigmaZ R j = sigmaZ R j * spinParityMatrix R N := by
  simp only [spinParityMatrix, sigmaZ, Matrix.diagonal_mul_diagonal]
  congr 1; ext σ; ring

lemma xyzHamiltonianRaw_comm_spinParity {R : Type*} [CommRing R] (N : ℕ) [NeZero N]
    (Jx Jy Jz : R) :
    xyzHamiltonianRaw N Jx Jy Jz * spinParityMatrix R N =
      spinParityMatrix R N * xyzHamiltonianRaw N Jx Jy Jz := by
  unfold xyzHamiltonianRaw
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [add_mul, sub_mul, mul_add, mul_sub, Matrix.smul_mul, Matrix.mul_smul]
  have hX : (sigmaX R j * sigmaX R (j + 1)) * spinParityMatrix R N =
      spinParityMatrix R N * (sigmaX R j * sigmaX R (j + 1)) := by
    calc sigmaX R j * sigmaX R (j + 1) * spinParityMatrix R N
        = sigmaX R j * (sigmaX R (j + 1) * spinParityMatrix R N) := by rw [Matrix.mul_assoc]
      _ = sigmaX R j * (-(spinParityMatrix R N * sigmaX R (j + 1))) := by
          rw [sigmaX_comm_spinParity_anticomm, neg_neg]
      _ = -(sigmaX R j * spinParityMatrix R N) * sigmaX R (j + 1) := by
          simp [Matrix.mul_assoc]
      _ = (spinParityMatrix R N * sigmaX R j) * sigmaX R (j + 1) := by
          rw [sigmaX_comm_spinParity_anticomm]
      _ = spinParityMatrix R N * (sigmaX R j * sigmaX R (j + 1)) := by rw [Matrix.mul_assoc]
  have hY : (iSigmaY R j * iSigmaY R (j + 1)) * spinParityMatrix R N =
      spinParityMatrix R N * (iSigmaY R j * iSigmaY R (j + 1)) := by
    calc iSigmaY R j * iSigmaY R (j + 1) * spinParityMatrix R N
        = iSigmaY R j * (iSigmaY R (j + 1) * spinParityMatrix R N) := by rw [Matrix.mul_assoc]
      _ = iSigmaY R j * (-(spinParityMatrix R N * iSigmaY R (j + 1))) := by
          rw [iSigmaY_comm_spinParity_anticomm, neg_neg]
      _ = -(iSigmaY R j * spinParityMatrix R N) * iSigmaY R (j + 1) := by
          simp [Matrix.mul_assoc]
      _ = (spinParityMatrix R N * iSigmaY R j) * iSigmaY R (j + 1) := by
          rw [iSigmaY_comm_spinParity_anticomm]
      _ = spinParityMatrix R N * (iSigmaY R j * iSigmaY R (j + 1)) := by rw [Matrix.mul_assoc]
  have hZ : (sigmaZ R j * sigmaZ R (j + 1)) * spinParityMatrix R N =
      spinParityMatrix R N * (sigmaZ R j * sigmaZ R (j + 1)) := by
    calc sigmaZ R j * sigmaZ R (j + 1) * spinParityMatrix R N
        = sigmaZ R j * (spinParityMatrix R N * sigmaZ R (j + 1)) := by
          rw [Matrix.mul_assoc, ← sigmaZ_comm_spinParity]
      _ = (sigmaZ R j * spinParityMatrix R N) * sigmaZ R (j + 1) := by rw [Matrix.mul_assoc]
      _ = spinParityMatrix R N * (sigmaZ R j * sigmaZ R (j + 1)) := by
          rw [← sigmaZ_comm_spinParity, Matrix.mul_assoc]
  rw [hX, hY, hZ]

/-- General site-permutation conjugation of single-site Pauli operators. -/
def sitePerm {N : ℕ} (e : Fin N ≃ Fin N) : Equiv.Perm (Config N) where
  toFun σ := fun j => σ (e.symm j)
  invFun σ := fun j => σ (e j)
  left_inv σ := by ext j; simp
  right_inv σ := by ext j; simp

lemma update_sitePerm {N : ℕ} (e : Fin N ≃ Fin N) (σ : Config N) (j : Fin N) (b : Bool) :
    sitePerm e (Function.update σ j b) = Function.update (sitePerm e σ) (e j) b := by
  ext k
  simp only [sitePerm, Equiv.coe_fn_mk]
  by_cases hk : k = e j
  · subst hk; simp
  · have hne : e.symm k ≠ j := fun h => hk (by rw [← h, e.apply_symm_apply])
    simp [Function.update_of_ne hk, Function.update_of_ne hne]

lemma permMatrix_sitePerm_sigmaX {R : Type*} [Ring R] {N : ℕ} (e : Fin N ≃ Fin N) (j : Fin N) :
    permMatrix R (sitePerm e) * sigmaX R j = sigmaX R (e j) * permMatrix R (sitePerm e) := by
  ext τ σ
  rw [permMatrix_mul_left, permMatrix_mul_right, sigmaX_apply, sigmaX_apply]
  have hiff : (sitePerm e).symm τ = Function.update σ j (!σ j) ↔
      τ = Function.update (sitePerm e σ) (e j) (!(sitePerm e σ (e j))) := by
    have hs : sitePerm e σ (e j) = σ j := by simp [sitePerm]
    rw [hs, ← update_sitePerm]
    constructor
    · intro h; rw [← h, Equiv.apply_symm_apply]
    · intro h; rw [h, Equiv.symm_apply_apply]
  simp [hiff]

lemma permMatrix_sitePerm_sigmaZ {R : Type*} [Ring R] {N : ℕ} (e : Fin N ≃ Fin N) (j : Fin N) :
    permMatrix R (sitePerm e) * sigmaZ R j = sigmaZ R (e j) * permMatrix R (sitePerm e) := by
  ext τ σ
  rw [permMatrix_mul_left, permMatrix_mul_right, sigmaZ_apply, sigmaZ_apply]
  have hiff : (sitePerm e).symm τ = σ ↔ τ = sitePerm e σ := by
    constructor
    · intro h; rw [← h, Equiv.apply_symm_apply]
    · intro h; rw [h, Equiv.symm_apply_apply]
  have hs : sitePerm e σ (e j) = σ j := by simp [sitePerm]
  simp [hiff, hs]

lemma permMatrix_sitePerm_iSigmaY {R : Type*} [Ring R] {N : ℕ} (e : Fin N ≃ Fin N) (j : Fin N) :
    permMatrix R (sitePerm e) * iSigmaY R j = iSigmaY R (e j) * permMatrix R (sitePerm e) := by
  calc permMatrix R (sitePerm e) * (sigmaZ R j * sigmaX R j)
      = (permMatrix R (sitePerm e) * sigmaZ R j) * sigmaX R j := by rw [Matrix.mul_assoc]
    _ = sigmaZ R (e j) * (permMatrix R (sitePerm e) * sigmaX R j) := by
        rw [permMatrix_sitePerm_sigmaZ, Matrix.mul_assoc]
    _ = sigmaZ R (e j) * sigmaX R (e j) * permMatrix R (sitePerm e) := by
        rw [permMatrix_sitePerm_sigmaX, Matrix.mul_assoc]

lemma translationMatrix_eq_sitePerm (R : Type*) [Ring R] (N : ℕ) [NeZero N] :
    translationMatrix R N = permMatrix R (sitePerm (Equiv.addRight (1 : Fin N))) := by
  rw [translationMatrix]
  congr 1
  ext σ j
  simp [shiftPerm, shiftConfig, sitePerm, sub_eq_add_neg]

lemma reflectionMatrix_eq_sitePerm (R : Type*) [Ring R] (N : ℕ) :
    reflectionMatrix R N = permMatrix R (sitePerm Fin.revPerm) := by
  rw [reflectionMatrix]
  congr 1

lemma xyzHamiltonianRaw_comm_translation {R : Type*} [CommRing R] (N : ℕ) [NeZero N]
    (Jx Jy Jz : R) :
    translationMatrix R N * xyzHamiltonianRaw N Jx Jy Jz =
      xyzHamiltonianRaw N Jx Jy Jz * translationMatrix R N := by
  rw [translationMatrix_eq_sitePerm]
  set e : Fin N ≃ Fin N := Equiv.addRight (1 : Fin N)
  unfold xyzHamiltonianRaw
  rw [Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ j : Fin N,
      permMatrix R (sitePerm e) *
        (Jx • (sigmaX R j * sigmaX R (j + 1)) -
         Jy • (iSigmaY R j * iSigmaY R (j + 1)) +
         Jz • (sigmaZ R j * sigmaZ R (j + 1))) =
      (Jx • (sigmaX R (e j) * sigmaX R (e j + 1)) -
       Jy • (iSigmaY R (e j) * iSigmaY R (e j + 1)) +
       Jz • (sigmaZ R (e j) * sigmaZ R (e j + 1))) * permMatrix R (sitePerm e) := by
    intro j
    have he1 : e (j + 1) = e j + 1 := by simp [e]
    simp only [mul_add, mul_sub, add_mul, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hX : permMatrix R (sitePerm e) * (sigmaX R j * sigmaX R (j + 1)) =
        sigmaX R (e j) * sigmaX R (e j + 1) * permMatrix R (sitePerm e) := by
      rw [← Matrix.mul_assoc, permMatrix_sitePerm_sigmaX, Matrix.mul_assoc,
        permMatrix_sitePerm_sigmaX, he1, Matrix.mul_assoc]
    have hY : permMatrix R (sitePerm e) * (iSigmaY R j * iSigmaY R (j + 1)) =
        iSigmaY R (e j) * iSigmaY R (e j + 1) * permMatrix R (sitePerm e) := by
      rw [← Matrix.mul_assoc, permMatrix_sitePerm_iSigmaY, Matrix.mul_assoc,
        permMatrix_sitePerm_iSigmaY, he1, Matrix.mul_assoc]
    have hZ : permMatrix R (sitePerm e) * (sigmaZ R j * sigmaZ R (j + 1)) =
        sigmaZ R (e j) * sigmaZ R (e j + 1) * permMatrix R (sitePerm e) := by
      rw [← Matrix.mul_assoc, permMatrix_sitePerm_sigmaZ, Matrix.mul_assoc,
        permMatrix_sitePerm_sigmaZ, he1, Matrix.mul_assoc]
    rw [hX, hY, hZ]
  simp_rw [hterm]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma xyzHamiltonianRaw_comm_reflection {R : Type*} [CommRing R] (N : ℕ) [NeZero N]
    (Jx Jy Jz : R) :
    reflectionMatrix R N * xyzHamiltonianRaw N Jx Jy Jz =
      xyzHamiltonianRaw N Jx Jy Jz * reflectionMatrix R N := by
  rw [reflectionMatrix_eq_sitePerm]
  set e : Fin N ≃ Fin N := Fin.revPerm
  unfold xyzHamiltonianRaw
  rw [Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ j : Fin N,
      permMatrix R (sitePerm e) *
        (Jx • (sigmaX R j * sigmaX R (j + 1)) -
         Jy • (iSigmaY R j * iSigmaY R (j + 1)) +
         Jz • (sigmaZ R j * sigmaZ R (j + 1))) =
      (Jx • (sigmaX R (e j - 1) * sigmaX R ((e j - 1) + 1)) -
       Jy • (iSigmaY R (e j - 1) * iSigmaY R ((e j - 1) + 1)) +
       Jz • (sigmaZ R (e j - 1) * sigmaZ R ((e j - 1) + 1))) * permMatrix R (sitePerm e) := by
    intro j
    have he1 : e (j + 1) = e j - 1 := fin_rev_add j 1
    have hcancel : e j - 1 + 1 = e j := sub_add_cancel _ _
    simp only [mul_add, mul_sub, add_mul, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hX : permMatrix R (sitePerm e) * (sigmaX R j * sigmaX R (j + 1)) =
        sigmaX R (e j - 1) * sigmaX R ((e j - 1) + 1) * permMatrix R (sitePerm e) := by
      rw [← Matrix.mul_assoc, permMatrix_sitePerm_sigmaX, Matrix.mul_assoc,
        permMatrix_sitePerm_sigmaX, he1, hcancel, ← Matrix.mul_assoc,
        sigmaX_mul_comm (e j) (e j - 1)]
    have hY : permMatrix R (sitePerm e) * (iSigmaY R j * iSigmaY R (j + 1)) =
        iSigmaY R (e j - 1) * iSigmaY R ((e j - 1) + 1) * permMatrix R (sitePerm e) := by
      rw [← Matrix.mul_assoc, permMatrix_sitePerm_iSigmaY, Matrix.mul_assoc,
        permMatrix_sitePerm_iSigmaY, he1, hcancel, ← Matrix.mul_assoc,
        iSigmaY_mul_comm (e j) (e j - 1)]
    have hZ : permMatrix R (sitePerm e) * (sigmaZ R j * sigmaZ R (j + 1)) =
        sigmaZ R (e j - 1) * sigmaZ R ((e j - 1) + 1) * permMatrix R (sitePerm e) := by
      rw [← Matrix.mul_assoc, permMatrix_sitePerm_sigmaZ, Matrix.mul_assoc,
        permMatrix_sitePerm_sigmaZ, he1, hcancel, ← Matrix.mul_assoc,
        sigmaZ_mul_comm (e j) (e j - 1)]
    rw [hX, hY, hZ]
  simp_rw [hterm]
  exact Fintype.sum_equiv (e.trans (Equiv.subRight (1 : Fin N))) _ _ (fun _ => rfl)

lemma xyzHamiltonian_comm_translation {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N]
    (Jx Jy Jz E0 : R) :
    translationMatrix R N * xyzHamiltonian N Jx Jy Jz E0 =
      xyzHamiltonian N Jx Jy Jz E0 * translationMatrix R N := by
  unfold xyzHamiltonian
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  rw [xyzHamiltonianRaw_comm_translation]

lemma xyzHamiltonian_comm_reflection {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N]
    (Jx Jy Jz E0 : R) :
    reflectionMatrix R N * xyzHamiltonian N Jx Jy Jz E0 =
      xyzHamiltonian N Jx Jy Jz E0 * reflectionMatrix R N := by
  unfold xyzHamiltonian
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  rw [xyzHamiltonianRaw_comm_reflection]

lemma xyzHamiltonian_comm_spinParity {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N]
    (Jx Jy Jz E0 : R) :
    xyzHamiltonian N Jx Jy Jz E0 * spinParityMatrix R N =
      spinParityMatrix R N * xyzHamiltonian N Jx Jy Jz E0 := by
  unfold xyzHamiltonian
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  rw [xyzHamiltonianRaw_comm_spinParity]

/-! ### 5. Cyclic Orbits, Canonical Representatives, and Exact Odd-Length Dimension Gap -/

/-- Whether `σ` has minimal `configCode` in its cyclic translation orbit. -/
def isCanonRep {N : ℕ} [NeZero N] (σ : Config N) : Bool :=
  decide (∀ k : Fin N, configCode σ ≤ configCode (shiftConfig k σ))

/-- Auxiliary recursive minimum over a list by `configCode`. -/
def minByCodeAux {N : ℕ} (best : Config N) : List (Config N) → Config N
  | [] => best
  | x :: xs =>
    if configCode x < configCode best then minByCodeAux x xs else minByCodeAux best xs

lemma minByCodeAux_mem {N : ℕ} (best : Config N) (l : List (Config N)) :
    minByCodeAux best l = best ∨ minByCodeAux best l ∈ l := by
  induction l generalizing best with
  | nil => left; rfl
  | cons x xs ih =>
    simp only [minByCodeAux]
    split_ifs
    · rcases ih x with h | h
      · right; rw [h]; exact List.mem_cons_self
      · right; exact List.mem_cons_of_mem x h
    · rcases ih best with h | h
      · left; exact h
      · right; exact List.mem_cons_of_mem x h

lemma minByCodeAux_le {N : ℕ} (best : Config N) (l : List (Config N)) :
    configCode (minByCodeAux best l) ≤ configCode best ∧
    ∀ y ∈ l, configCode (minByCodeAux best l) ≤ configCode y := by
  induction l generalizing best with
  | nil => simp [minByCodeAux]
  | cons x xs ih =>
    simp only [minByCodeAux]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := ih x
      refine ⟨le_trans h1 (le_of_lt h), ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h1
      · exact h2 y hy'
    · obtain ⟨h1, h2⟩ := ih best
      refine ⟨h1, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact le_trans h1 (Nat.le_of_not_lt h)
      · exact h2 y hy'

/-- Computable canonical representative of the cyclic translation orbit of `σ`. -/
def canonRep {N : ℕ} [NeZero N] (σ : Config N) : Config N :=
  minByCodeAux σ ((List.finRange N).map fun k => shiftConfig k σ)

lemma canonRep_exists_shift {N : ℕ} [NeZero N] (σ : Config N) :
    ∃ k : Fin N, canonRep σ = shiftConfig k σ := by
  rcases minByCodeAux_mem σ ((List.finRange N).map fun k => shiftConfig k σ) with h | h
  · exact ⟨0, by unfold canonRep; rw [h, shiftConfig_zero]⟩
  · rw [List.mem_map] at h
    rcases h with ⟨k, _, hk⟩
    exact ⟨k, hk.symm⟩

lemma configCode_canonRep_le {N : ℕ} [NeZero N] (σ : Config N) (k : Fin N) :
    configCode (canonRep σ) ≤ configCode (shiftConfig k σ) := by
  have h := (minByCodeAux_le σ ((List.finRange N).map fun l => shiftConfig l σ)).2
  apply h
  exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩

lemma isCanonRep_canonRep {N : ℕ} [NeZero N] (σ : Config N) :
    isCanonRep (canonRep σ) = true := by
  rw [isCanonRep, decide_eq_true_eq]
  obtain ⟨k₀, hk₀⟩ := canonRep_exists_shift σ
  intro k
  rw [hk₀, shiftConfig_add, ← hk₀]
  exact configCode_canonRep_le σ (k + k₀)

lemma canonRep_eq_of_isCanonRep {N : ℕ} [NeZero N] {σ : Config N}
    (h : isCanonRep σ = true) : canonRep σ = σ := by
  rw [isCanonRep, decide_eq_true_eq] at h
  obtain ⟨k, hk⟩ := canonRep_exists_shift σ
  have h1 : configCode (canonRep σ) ≤ configCode σ := by
    simpa [shiftConfig_zero] using configCode_canonRep_le σ 0
  have h2 : configCode σ ≤ configCode (canonRep σ) := by
    rw [hk]; exact h k
  exact configCode_injective (le_antisymm h1 h2)

lemma canonRep_shiftConfig {N : ℕ} [NeZero N] (k : Fin N) (σ : Config N) :
    canonRep (shiftConfig k σ) = canonRep σ := by
  obtain ⟨l₁, hl₁⟩ := canonRep_exists_shift (shiftConfig k σ)
  obtain ⟨l₂, hl₂⟩ := canonRep_exists_shift σ
  have h1 : configCode (canonRep σ) ≤ configCode (canonRep (shiftConfig k σ)) := by
    rw [hl₁, shiftConfig_add]
    exact configCode_canonRep_le σ (l₁ + k)
  have h2 : configCode (canonRep (shiftConfig k σ)) ≤ configCode (canonRep σ) := by
    rw [hl₂]
    have heq : shiftConfig l₂ σ = shiftConfig (l₂ - k) (shiftConfig k σ) := by
      rw [shiftConfig_add, sub_add_cancel]
    rw [heq]
    exact configCode_canonRep_le (shiftConfig k σ) (l₂ - k)
  exact configCode_injective (le_antisymm h2 h1)

lemma canonRep_canonRep {N : ℕ} [NeZero N] (σ : Config N) :
    canonRep (canonRep σ) = canonRep σ :=
  canonRep_eq_of_isCanonRep (isCanonRep_canonRep σ)

lemma canonRep_reflect_shift {N : ℕ} [NeZero N] (k : Fin N) (σ : Config N) :
    canonRep (reflectConfig (shiftConfig k σ)) = canonRep (reflectConfig σ) := by
  rw [reflectConfig_shiftConfig, canonRep_shiftConfig]

lemma canonRep_reflect_canonRep {N : ℕ} [NeZero N] (σ : Config N) :
    canonRep (reflectConfig (canonRep σ)) = canonRep (reflectConfig σ) := by
  obtain ⟨k, hk⟩ := canonRep_exists_shift σ
  rw [hk, canonRep_reflect_shift]

lemma canonRep_reflect_involutive {N : ℕ} [NeZero N] (σ : Config N) :
    canonRep (reflectConfig (canonRep (reflectConfig σ))) = canonRep σ := by
  rw [canonRep_reflect_canonRep, reflectConfig_involutive]

lemma spinParityBool_canonRep {N : ℕ} [NeZero N] (σ : Config N) :
    spinParityBool (canonRep σ) = spinParityBool σ := by
  obtain ⟨k, hk⟩ := canonRep_exists_shift σ
  rw [hk, spinParityBool_shiftConfig]

/-- Index type for the explicit rational basis of $V_{N,s}^+$. -/
abbrev IdxPlus (N : ℕ) [NeZero N] (s : Bool) :=
  { σ : Config N // isCanonRep σ = true ∧ spinParityBool σ = s ∧
      configCode σ ≤ configCode (canonRep (reflectConfig σ)) }

/-- Index type for the explicit rational basis of $V_{N,s}^-$. -/
abbrev IdxMinus (N : ℕ) [NeZero N] (s : Bool) :=
  { σ : Config N // isCanonRep σ = true ∧ spinParityBool σ = s ∧
      configCode σ < configCode (canonRep (reflectConfig σ)) }

/-- Self-reflected cyclic orbits in spin-parity sector `s`. -/
abbrev IdxFixed (N : ℕ) [NeZero N] (s : Bool) :=
  { σ : Config N // isCanonRep σ = true ∧ spinParityBool σ = s ∧
      canonRep (reflectConfig σ) = σ }

/-- Palindromic configurations (`reflectConfig τ = τ`) in spin-parity sector `s`. -/
abbrev Palindrome (N : ℕ) (s : Bool) :=
  { τ : Config N // reflectConfig τ = τ ∧ spinParityBool τ = s }

lemma card_idxPlus_eq_add (N : ℕ) [NeZero N] (s : Bool) :
    Fintype.card (IdxPlus N s) = Fintype.card (IdxMinus N s) + Fintype.card (IdxFixed N s) := by
  classical
  have e : IdxPlus N s ≃ IdxMinus N s ⊕ IdxFixed N s :=
    { toFun := fun ⟨σ, hc, hs, hle⟩ =>
        if hlt : configCode σ < configCode (canonRep (reflectConfig σ)) then
          Sum.inl ⟨σ, hc, hs, hlt⟩
        else
          Sum.inr ⟨σ, hc, hs,
            (configCode_injective (le_antisymm hle (Nat.le_of_not_lt hlt))).symm⟩
      invFun := fun
        | Sum.inl ⟨σ, hc, hs, hlt⟩ => ⟨σ, hc, hs, le_of_lt hlt⟩
        | Sum.inr ⟨σ, hc, hs, heq⟩ => ⟨σ, hc, hs, by rw [heq]⟩
      left_inv := fun ⟨σ, hc, hs, hle⟩ => by
        by_cases hlt : configCode σ < configCode (canonRep (reflectConfig σ)) <;> simp [hlt]
      right_inv := fun x => by
        rcases x with ⟨σ, hc, hs, hlt⟩ | ⟨σ, hc, hs, heq⟩
        · simp [hlt]
        · simp [heq] }
  rw [Fintype.card_congr e, Fintype.card_sum]

/-- For odd `N = 2n + 1`, `(n + 1) • (r + r) = r` in `Fin N`. -/
lemma fin_odd_half_nsmul {n : ℕ} (r : Fin (2 * n + 1)) :
    (n + 1) • (r + r) = r := by
  have hval : ∀ (c : ℕ) (x : Fin (2 * n + 1)), (c • x).val = (c * x.val) % (2 * n + 1) := by
    intro c x
    induction c with
    | zero => simp
    | succ c ih =>
      rw [succ_nsmul, Fin.val_add, ih, Nat.mod_add_mod]
      congr 1; ring
  ext
  rw [hval, Fin.val_add]
  have hr := r.isLt
  have hcalc : (n + 1) * ((r.val + r.val) % (2 * n + 1)) % (2 * n + 1) =
      ((n + 1) * (2 * r.val)) % (2 * n + 1) := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    congr 1; ring
  rw [hcalc]
  have h2 : (n + 1) * (2 * r.val) = r.val + r.val * (2 * n + 1) := by ring
  rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- For odd `N = 2n + 1`, doubling in `Fin N` is injective (equivalently `2` is invertible mod `N`). -/
lemma fin_two_mul_injective {N : ℕ} [NeZero N] (hN : Odd N) :
    Function.Injective (fun k : Fin N => k + k) := by
  rcases hN with ⟨n, rfl⟩
  intro a b hab
  have h := congr_arg (fun x => (n + 1) • x) hab
  simpa only [fin_odd_half_nsmul] using h

/-- For odd `N`, every `k : Fin N` has a half `m` with `m + m = k`. -/
lemma fin_exists_half {N : ℕ} [NeZero N] (hN : Odd N) :
    ∀ k : Fin N, ∃ m : Fin N, m + m = k := by
  have hbij : Function.Bijective (fun m : Fin N => m + m) :=
    Finite.injective_iff_bijective.mp (fin_two_mul_injective hN)
  exact hbij.2

lemma palindrome_in_selfRefl_orbit_exists {N : ℕ} [NeZero N] (hN : Odd N)
    {σ : Config N} (hc : isCanonRep σ = true)
    (hfix : canonRep (reflectConfig σ) = σ) :
    ∃ τ : Config N, canonRep τ = σ ∧ reflectConfig τ = τ := by
  obtain ⟨k, hk⟩ := canonRep_exists_shift (reflectConfig σ)
  rw [hfix] at hk
  have hrefl : reflectConfig σ = shiftConfig (-k) σ := by
    have h1 := congr_arg (shiftConfig (-k)) hk
    rw [shiftConfig_neg_cancel] at h1
    exact h1.symm
  obtain ⟨m, hm⟩ := fin_exists_half hN (-k)
  refine ⟨shiftConfig m σ, (canonRep_shiftConfig m σ).trans (canonRep_eq_of_isCanonRep hc), ?_⟩
  rw [reflectConfig_shiftConfig, hrefl, shiftConfig_add, ← hm]
  congr 1
  abel

lemma palindrome_unique_in_orbit {N : ℕ} [NeZero N] (hN : Odd N)
    {τ₁ τ₂ : Config N}
    (h1 : reflectConfig τ₁ = τ₁) (h2 : reflectConfig τ₂ = τ₂)
    (hcan : canonRep τ₁ = canonRep τ₂) :
    τ₁ = τ₂ := by
  obtain ⟨k₁, hk₁⟩ := canonRep_exists_shift τ₁
  obtain ⟨k₂, hk₂⟩ := canonRep_exists_shift τ₂
  have hrel : τ₂ = shiftConfig (k₁ - k₂) τ₁ := by
    have hshift : shiftConfig k₁ τ₁ = shiftConfig k₂ τ₂ := hk₁.symm.trans (hcan.trans hk₂)
    have h3 := congr_arg (shiftConfig (-k₂)) hshift
    rw [shiftConfig_neg_cancel, shiftConfig_add, neg_add_eq_sub] at h3
    exact h3.symm
  set r : Fin N := k₁ - k₂
  have h2r : shiftConfig (r + r) τ₁ = τ₁ := by
    have ha : reflectConfig (shiftConfig r τ₁) = shiftConfig r τ₁ := by
      rw [← hrel, h2]
    rw [reflectConfig_shiftConfig, h1] at ha
    have hb := congr_arg (shiftConfig r) ha
    rw [shiftConfig_cancel_neg, shiftConfig_add] at hb
    exact hb.symm
  rcases hN with ⟨n, rfl⟩
  have hr : shiftConfig r τ₁ = τ₁ := by
    have hc := shiftConfig_nsmul_eq (r + r) τ₁ h2r (n + 1)
    rwa [fin_odd_half_nsmul r] at hc
  rw [hrel, hr]

/-- For odd `N`, palindromes of spin parity `s` biject with self-reflected cyclic orbits. -/
noncomputable def equivPalindromeIdxFixed (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool) :
    Palindrome N s ≃ IdxFixed N s where
  toFun := fun ⟨τ, hrefl, hs⟩ =>
    ⟨canonRep τ, isCanonRep_canonRep τ, by rw [spinParityBool_canonRep, hs], by
      rw [canonRep_reflect_canonRep, hrefl]⟩
  invFun := fun ⟨σ, hc, hs, hfix⟩ =>
    let hex := palindrome_in_selfRefl_orbit_exists hN hc hfix
    ⟨Classical.choose hex, (Classical.choose_spec hex).2, by
      rw [← spinParityBool_canonRep, (Classical.choose_spec hex).1, hs]⟩
  left_inv := fun ⟨τ, hrefl, hs⟩ => by
    apply Subtype.ext
    have hex := palindrome_in_selfRefl_orbit_exists hN (isCanonRep_canonRep τ)
      (by rw [canonRep_reflect_canonRep, hrefl])
    exact palindrome_unique_in_orbit hN (Classical.choose_spec hex).2 hrefl
      (Classical.choose_spec hex).1
  right_inv := fun ⟨σ, hc, hs, hfix⟩ => by
    apply Subtype.ext
    have hex := palindrome_in_selfRefl_orbit_exists hN hc hfix
    exact (Classical.choose_spec hex).1

/-- For a palindromic configuration of odd length `2n + 1`, the spin parity is completely
determined by the middle bit `τ ⟨n, _⟩`. -/
lemma palindrome_spinParity_eq_mid {n : ℕ} {τ : Config (2 * n + 1)}
    (hrefl : reflectConfig τ = τ) :
    spinParityBool τ = τ ⟨n, by omega⟩ := by
  set mid : Fin (2 * n + 1) := ⟨n, by omega⟩
  set A := Finset.univ.filter (fun k : Fin (2 * n + 1) => τ k = true ∧ k.val < n)
  set B := Finset.univ.filter (fun k : Fin (2 * n + 1) => τ k = true ∧ k.val = n)
  set C := Finset.univ.filter (fun k : Fin (2 * n + 1) => τ k = true ∧ n < k.val)
  have hAC : A.card = C.card := by
    apply Finset.card_bij (fun k _ => k.rev)
    · intro k hk
      simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hrev := congr_fun hrefl k
      simp only [reflectConfig] at hrev
      exact ⟨by rw [hrev]; exact hk.1, by simp only [Fin.val_rev]; omega⟩
    · intro k₁ _ k₂ _ h; exact Fin.rev_injective h
    · intro k hk
      refine ⟨k.rev, ?_, Fin.rev_rev k⟩
      simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hrev := congr_fun hrefl k
      simp only [reflectConfig] at hrev
      exact ⟨by rw [hrev]; exact hk.1, by simp only [Fin.val_rev]; omega⟩
  have hB : B.card = if τ mid then 1 else 0 := by
    cases hmid : τ mid with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero]
      ext k
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hτk hkn
      have hkm : k = mid := Fin.ext hkn
      rw [hkm, hmid] at hτk; exact Bool.false_ne_true hτk
    | true =>
      simp only [↓reduceIte]
      have hBeq : B = {mid} := by
        ext k
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro ⟨_, hkn⟩; exact Fin.ext hkn
        · intro hkm; rw [hkm]; exact ⟨hmid, rfl⟩
      rw [hBeq, Finset.card_singleton]
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hkA hkB
    omega
  have hdisjABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro k hkAB hkC
    simp only [Finset.mem_union, A, B, C, Finset.mem_filter, Finset.mem_univ, true_and] at hkAB hkC
    omega
  have hunion : Finset.univ.filter (fun k : Fin (2 * n + 1) => τ k = true) = (A ∪ B) ∪ C := by
    ext k
    simp only [Finset.mem_union, A, B, C, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hτ
      rcases lt_trichotomy k.val n with h1 | h2 | h3
      · left; left; exact ⟨hτ, h1⟩
      · left; right; exact ⟨hτ, h2⟩
      · right; exact ⟨hτ, h3⟩
    · rintro ((⟨hτ, _⟩ | ⟨hτ, _⟩) | ⟨hτ, _⟩) <;> exact hτ
  have hdown : downCount τ = 2 * A.card + (if τ mid then 1 else 0) := by
    rw [downCount, hunion, Finset.card_union_of_disjoint hdisjABC,
      Finset.card_union_of_disjoint hdisjAB, ← hAC, hB]
    omega
  unfold spinParityBool
  rw [hdown]
  cases τ mid <;> simp [Nat.add_mod]

/-- For odd length `2n + 1`, palindromes of spin parity `s` biject with `Fin n → Bool`. -/
def equivPalindromeHalf (n : ℕ) (s : Bool) :
    Palindrome (2 * n + 1) s ≃ (Fin n → Bool) where
  toFun := fun ⟨τ, _, _⟩ i => τ ⟨i.val, by omega⟩
  invFun := fun f =>
    let τ : Config (2 * n + 1) := fun j =>
      if hlt : j.val < n then f ⟨j.val, hlt⟩
      else if heq : j.val = n then s
      else f ⟨2 * n - j.val, by have := j.isLt; omega⟩
    have hrefl : reflectConfig τ = τ := by
      ext j
      simp only [reflectConfig, τ]
      have hj : j.val < 2 * n + 1 := j.isLt
      have hrevval : j.rev.val = 2 * n - j.val := by
        rw [Fin.val_rev]; omega
      by_cases h1 : j.val < n
      · have h2 : ¬ (j.rev.val < n) := by omega
        have h3 : ¬ (j.rev.val = n) := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
        congr 1; exact Fin.ext (by show 2 * n - j.rev.val = j.val; omega)
      · by_cases h2 : j.val = n
        · have h4 : j.rev.val = n := by omega
          have h3 : ¬ (j.rev.val < n) := by omega
          rw [dite_eq_right h3, dite_eq_left h4, dite_eq_right h1, dite_eq_left h2]
        · have h3 : j.rev.val < n := by omega
          simp only [h1, h2, h3, ↓reduceDIte]
          congr 1; exact Fin.ext (by show j.rev.val = 2 * n - j.val; omega)
    have hpar : spinParityBool τ = s := by
      rw [palindrome_spinParity_eq_mid hrefl]
      simp [τ]
    ⟨τ, hrefl, hpar⟩
  left_inv := fun ⟨τ, hrefl, hs⟩ => by
    apply Subtype.ext
    ext j
    simp only
    by_cases hlt : j.val < n
    · simp [hlt]
    · by_cases heq : j.val = n
      · rw [dite_eq_right hlt, dite_eq_left heq]
        rw [← hs, palindrome_spinParity_eq_mid hrefl]
        exact congr_arg τ (Fin.ext (show n = j.val from heq.symm))
      · simp only [hlt, heq, ↓reduceDIte]
        have hrev := congr_fun hrefl j
        simp only [reflectConfig] at hrev
        rw [← hrev]
        exact congr_arg τ (Fin.ext (by
          show 2 * n - j.val = j.rev.val
          rw [Fin.val_rev]; have := j.isLt; omega))
  right_inv := fun f => by
    ext i
    simp [i.isLt]

/-- Exact odd-length combinatorial dimension gap:
`card (IdxPlus N s) = card (IdxMinus N s) + 2 ^ ((N - 1) / 2)`. -/
theorem card_idxPlus_eq_card_idxMinus_add (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool) :
    Fintype.card (IdxPlus N s) = Fintype.card (IdxMinus N s) + 2 ^ ((N - 1) / 2) := by
  rw [card_idxPlus_eq_add N s, ← Fintype.card_congr (equivPalindromeIdxFixed N hN s)]
  rcases hN with ⟨n, rfl⟩
  rw [Fintype.card_congr (equivPalindromeHalf n s), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  have hdiv : (2 * n + 1 - 1) / 2 = n := by omega
  rw [hdiv]

/-! ### 6. Invariant Subspaces $V_{N,s}^\pm$, Explicit Rational Bases, and Restrictions -/

/-- The zero-momentum, spin-parity `s`, reflection-even subspace $V_{N,s}^+(R)$. -/
def VPlus (R : Type*) [CommRing R] (N : ℕ) [NeZero N] (s : Bool) :
    Submodule R (SpinSpace R N) where
  carrier := { v | translationMatrix R N *ᵥ v = v ∧
                   spinParityMatrix R N *ᵥ v = paritySign R s • v ∧
                   reflectionMatrix R N *ᵥ v = v }
  zero_mem' :=
    ⟨Matrix.mulVec_zero _, (Matrix.mulVec_zero _).trans (smul_zero _).symm, Matrix.mulVec_zero _⟩
  add_mem' := fun ⟨huT, huS, huP⟩ ⟨hvT, hvS, hvP⟩ =>
    ⟨(Matrix.mulVec_add _ _ _).trans (congrArg₂ (· + ·) huT hvT),
     (Matrix.mulVec_add _ _ _).trans ((congrArg₂ (· + ·) huS hvS).trans (smul_add _ _ _).symm),
     (Matrix.mulVec_add _ _ _).trans (congrArg₂ (· + ·) huP hvP)⟩
  smul_mem' := fun c _ ⟨hvT, hvS, hvP⟩ =>
    ⟨(Matrix.mulVec_smul _ _ _).trans (congrArg (c • ·) hvT),
     (Matrix.mulVec_smul _ _ _).trans ((congrArg (c • ·) hvS).trans (smul_comm _ _ _)),
     (Matrix.mulVec_smul _ _ _).trans (congrArg (c • ·) hvP)⟩

/-- The zero-momentum, spin-parity `s`, reflection-odd subspace $V_{N,s}^-(R)$. -/
def VMinus (R : Type*) [CommRing R] (N : ℕ) [NeZero N] (s : Bool) :
    Submodule R (SpinSpace R N) where
  carrier := { v | translationMatrix R N *ᵥ v = v ∧
                   spinParityMatrix R N *ᵥ v = paritySign R s • v ∧
                   reflectionMatrix R N *ᵥ v = -v }
  zero_mem' :=
    ⟨Matrix.mulVec_zero _, (Matrix.mulVec_zero _).trans (smul_zero _).symm,
     (Matrix.mulVec_zero _).trans neg_zero.symm⟩
  add_mem' := fun ⟨huT, huS, huP⟩ ⟨hvT, hvS, hvP⟩ =>
    ⟨(Matrix.mulVec_add _ _ _).trans (congrArg₂ (· + ·) huT hvT),
     (Matrix.mulVec_add _ _ _).trans ((congrArg₂ (· + ·) huS hvS).trans (smul_add _ _ _).symm),
     (Matrix.mulVec_add _ _ _).trans ((congrArg₂ (· + ·) huP hvP).trans (neg_add _ _).symm)⟩
  smul_mem' := fun c _ ⟨hvT, hvS, hvP⟩ =>
    ⟨(Matrix.mulVec_smul _ _ _).trans (congrArg (c • ·) hvT),
     (Matrix.mulVec_smul _ _ _).trans ((congrArg (c • ·) hvS).trans (smul_comm _ _ _)),
     (Matrix.mulVec_smul _ _ _).trans ((congrArg (c • ·) hvP).trans (smul_neg _ _))⟩

/-- Explicit integer basis matrix `B^+` whose columns span $V_{N,s}^+$. -/
def basisPlusMat (R : Type*) [Ring R] (N : ℕ) [NeZero N] (s : Bool) :
    Matrix (Config N) (IdxPlus N s) R :=
  Matrix.of fun τ i =>
    if canonRep τ = i.1 ∨ canonRep (reflectConfig τ) = i.1 then 1 else 0

/-- Explicit 0-1 retraction matrix `L^+` satisfying `L^+ * B^+ = 1`. -/
def projPlusMat (R : Type*) [Ring R] (N : ℕ) [NeZero N] (s : Bool) :
    Matrix (IdxPlus N s) (Config N) R :=
  Matrix.of fun i τ => if τ = i.1 then 1 else 0

/-- Explicit integer basis matrix `B^-` whose columns span $V_{N,s}^-$. -/
def basisMinusMat (R : Type*) [Ring R] (N : ℕ) [NeZero N] (s : Bool) :
    Matrix (Config N) (IdxMinus N s) R :=
  Matrix.of fun τ i =>
    if canonRep τ = i.1 then 1
    else if canonRep (reflectConfig τ) = i.1 then -1
    else 0

/-- Explicit 0-1 retraction matrix `L^-` satisfying `L^- * B^- = 1`. -/
def projMinusMat (R : Type*) [Ring R] (N : ℕ) [NeZero N] (s : Bool) :
    Matrix (IdxMinus N s) (Config N) R :=
  Matrix.of fun i τ => if τ = i.1 then 1 else 0

lemma basisPlusMat_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (N : ℕ) [NeZero N] (s : Bool) :
    (basisPlusMat R N s).map f = basisPlusMat S N s := by
  ext τ i; simp only [Matrix.map_apply, basisPlusMat, Matrix.of_apply]; split_ifs <;> simp

lemma projPlusMat_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (N : ℕ) [NeZero N] (s : Bool) :
    (projPlusMat R N s).map f = projPlusMat S N s := by
  ext i τ; simp only [Matrix.map_apply, projPlusMat, Matrix.of_apply]; split_ifs <;> simp

lemma basisMinusMat_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (N : ℕ) [NeZero N] (s : Bool) :
    (basisMinusMat R N s).map f = basisMinusMat S N s := by
  ext τ i; simp only [Matrix.map_apply, basisMinusMat, Matrix.of_apply]; split_ifs <;> simp

lemma projMinusMat_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (N : ℕ) [NeZero N] (s : Bool) :
    (projMinusMat R N s).map f = projMinusMat S N s := by
  ext i τ; simp only [Matrix.map_apply, projMinusMat, Matrix.of_apply]; split_ifs <;> simp

lemma projPlus_mul_basisPlus (R : Type*) [Ring R] (N : ℕ) [NeZero N] (s : Bool) :
    projPlusMat R N s * basisPlusMat R N s = 1 := by
  ext i j
  simp only [Matrix.mul_apply, projPlusMat, basisPlusMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i.1]
  · simp only [↓reduceIte, one_mul]
    have hi_can : canonRep i.1 = i.1 := canonRep_eq_of_isCanonRep i.2.1
    rw [hi_can]
    by_cases hij : i = j
    · subst hij; simp
    · have hne1 : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      have hne2 : canonRep (reflectConfig i.1) ≠ j.1 := by
        intro h
        have hle1 : configCode i.1 ≤ configCode j.1 := by rw [← h]; exact i.2.2.2
        have hle2 : configCode j.1 ≤ configCode i.1 := by
          have h2 := j.2.2.2
          rw [← h, canonRep_reflect_involutive, hi_can] at h2
          rwa [h] at h2
        exact hne1 (configCode_injective (le_antisymm hle1 hle2))
      simp [hij, hne1, hne2]
  · intro τ _ hτ; simp [hτ]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma projMinus_mul_basisMinus (R : Type*) [Ring R] (N : ℕ) [NeZero N] (s : Bool) :
    projMinusMat R N s * basisMinusMat R N s = 1 := by
  ext i j
  simp only [Matrix.mul_apply, projMinusMat, basisMinusMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i.1]
  · simp only [↓reduceIte, one_mul]
    have hi_can : canonRep i.1 = i.1 := canonRep_eq_of_isCanonRep i.2.1
    rw [hi_can]
    by_cases hij : i = j
    · subst hij; simp
    · have hne1 : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      have hne2 : canonRep (reflectConfig i.1) ≠ j.1 := by
        intro h
        have hlt1 : configCode i.1 < configCode j.1 := by rw [← h]; exact i.2.2.2
        have hlt2 : configCode j.1 < configCode i.1 := by
          have h2 := j.2.2.2
          rw [← h, canonRep_reflect_involutive, hi_can] at h2
          rwa [h] at h2
        omega
      simp [hij, hne1, hne2]
  · intro τ _ hτ; simp [hτ]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma translation_mul_basisPlus (R : Type*) [Ring R] (N : ℕ) [NeZero N] (s : Bool) :
    translationMatrix R N * basisPlusMat R N s = basisPlusMat R N s := by
  ext τ i
  simp only [translationMatrix, Matrix.mul_apply, permMatrix_apply, basisPlusMat, Matrix.of_apply]
  rw [Finset.sum_eq_single ((shiftPerm 1).symm τ)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    have h1 : canonRep ((shiftPerm 1).symm τ) = canonRep τ := canonRep_shiftConfig (-1) τ
    have h2 : canonRep (reflectConfig ((shiftPerm 1).symm τ)) = canonRep (reflectConfig τ) :=
      canonRep_reflect_shift (-1) τ
    rw [h1, h2]
  · intro x _ hx
    have hne : τ ≠ shiftPerm 1 x := fun h => hx (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma reflection_mul_basisPlus (R : Type*) [Ring R] (N : ℕ) [NeZero N] (s : Bool) :
    reflectionMatrix R N * basisPlusMat R N s = basisPlusMat R N s := by
  ext τ i
  simp only [reflectionMatrix, Matrix.mul_apply, permMatrix_apply, basisPlusMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (reflectConfig τ)]
  · simp only [reflectPerm, Equiv.coe_fn_mk, reflectConfig_involutive, ↓reduceIte, one_mul]
    by_cases h1 : canonRep τ = i.1 <;> by_cases h2 : canonRep (reflectConfig τ) = i.1 <;>
      simp [h1, h2]
  · intro x _ hx
    have hne : τ ≠ reflectPerm N x := fun h => hx (by rw [h]; exact (reflectConfig_involutive x).symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma spinParity_mul_basisPlus (R : Type*) [CommRing R] (N : ℕ) [NeZero N] (s : Bool) :
    spinParityMatrix R N * basisPlusMat R N s = paritySign R s • basisPlusMat R N s := by
  ext τ i
  simp only [spinParityMatrix, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    basisPlusMat, Matrix.of_apply]
  split_ifs with h
  · rcases h with h1 | h2
    · have hp : spinParityBool τ = s := by
        rw [← spinParityBool_canonRep, h1]; exact i.2.2.1
      rw [hp]
    · have hp : spinParityBool τ = s := by
        rw [← spinParityBool_reflectConfig, ← spinParityBool_canonRep, h2]; exact i.2.2.1
      rw [hp]
  · simp

lemma translation_mul_basisMinus (R : Type*) [Ring R] (N : ℕ) [NeZero N] (s : Bool) :
    translationMatrix R N * basisMinusMat R N s = basisMinusMat R N s := by
  ext τ i
  simp only [translationMatrix, Matrix.mul_apply, permMatrix_apply, basisMinusMat, Matrix.of_apply]
  rw [Finset.sum_eq_single ((shiftPerm 1).symm τ)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    have h1 : canonRep ((shiftPerm 1).symm τ) = canonRep τ := canonRep_shiftConfig (-1) τ
    have h2 : canonRep (reflectConfig ((shiftPerm 1).symm τ)) = canonRep (reflectConfig τ) :=
      canonRep_reflect_shift (-1) τ
    rw [h1, h2]
  · intro x _ hx
    have hne : τ ≠ shiftPerm 1 x := fun h => hx (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma reflection_mul_basisMinus (R : Type*) [Ring R] (N : ℕ) [NeZero N] (s : Bool) :
    reflectionMatrix R N * basisMinusMat R N s = -basisMinusMat R N s := by
  ext τ i
  simp only [reflectionMatrix, Matrix.mul_apply, permMatrix_apply, Matrix.neg_apply,
    basisMinusMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (reflectConfig τ)]
  · simp only [reflectPerm, Equiv.coe_fn_mk, reflectConfig_involutive, ↓reduceIte, one_mul]
    by_cases h1 : canonRep τ = i.1
    · have h2 : canonRep (reflectConfig τ) ≠ i.1 := by
        intro hc
        have hlt := i.2.2.2
        rw [← h1, canonRep_reflect_canonRep, hc, h1] at hlt
        exact lt_irrefl _ hlt
      simp [h1, h2]
    · by_cases h2 : canonRep (reflectConfig τ) = i.1
      · simp [h1, h2]
      · simp [h1, h2]
  · intro x _ hx
    have hne : τ ≠ reflectPerm N x := fun h => hx (by rw [h]; exact (reflectConfig_involutive x).symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma spinParity_mul_basisMinus (R : Type*) [CommRing R] (N : ℕ) [NeZero N] (s : Bool) :
    spinParityMatrix R N * basisMinusMat R N s = paritySign R s • basisMinusMat R N s := by
  ext τ i
  simp only [spinParityMatrix, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    basisMinusMat, Matrix.of_apply]
  split_ifs with h1 h2
  · have hp : spinParityBool τ = s := by
      rw [← spinParityBool_canonRep, h1]; exact i.2.2.1
    rw [hp]
  · have hp : spinParityBool τ = s := by
      rw [← spinParityBool_reflectConfig, ← spinParityBool_canonRep, h2]; exact i.2.2.1
    rw [hp]
  · simp

lemma translation_invariant_shiftConfig {R : Type*} [Ring R] {N : ℕ} [NeZero N]
    {v : SpinSpace R N} (hv : translationMatrix R N *ᵥ v = v) (k : Fin N) (τ : Config N) :
    v (shiftConfig k τ) = v τ := by
  have hstep : ∀ σ : Config N, v (shiftConfig (-1) σ) = v σ := by
    intro σ
    have h := congr_fun hv σ
    rw [translationMatrix, permMatrix_mulVec] at h
    exact h
  have hpos : ∀ σ : Config N, v (shiftConfig 1 σ) = v σ := by
    intro σ
    have h := hstep (shiftConfig 1 σ)
    rw [shiftConfig_neg_cancel] at h
    exact h.symm
  have hnat : ∀ (m : ℕ) (σ : Config N), v (shiftConfig (Fin.ofNat N m) σ) = v σ := by
    intro m
    induction m with
    | zero => intro σ; simp
    | succ m ih =>
      intro σ
      have hcast : Fin.ofNat N (m + 1) = Fin.ofNat N m + 1 := by
        ext; simp [Fin.val_add, Nat.add_mod]
      rw [hcast, ← shiftConfig_add, ih, hpos]
  have hk : Fin.ofNat N k.val = k := by ext; simp
  rw [← hk]
  exact hnat k.val τ

lemma translation_invariant_canonRep {R : Type*} [Ring R] {N : ℕ} [NeZero N]
    {v : SpinSpace R N} (hv : translationMatrix R N *ᵥ v = v) (τ : Config N) :
    v (canonRep τ) = v τ := by
  obtain ⟨k, hk⟩ := canonRep_exists_shift τ
  rw [hk]
  exact translation_invariant_shiftConfig hv k τ

lemma two_ne_zero_cancel {R : Type*} [CommRing R] [Algebra ℚ R] {x : R}
    (h : x = -x) : x = 0 := by
  have h2 : (algebraMap ℚ R 2) * x = 0 := by
    have hadd : x + x = 0 := by rw [← sub_eq_zero] at h ⊢; simpa [sub_neg_eq_add] using h
    simpa [map_ofNat, two_mul] using hadd
  have hinv : algebraMap ℚ R (1 / 2) * algebraMap ℚ R 2 = 1 := by
    rw [← map_mul]; norm_num
  calc x = 1 * x := (one_mul x).symm
    _ = (algebraMap ℚ R (1 / 2) * algebraMap ℚ R 2) * x := by rw [hinv]
    _ = algebraMap ℚ R (1 / 2) * (algebraMap ℚ R 2 * x) := by rw [mul_assoc]
    _ = 0 := by rw [h2, mul_zero]

lemma spinParity_eq_zero_of_ne {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ} {s : Bool}
    {v : SpinSpace R N} (hv : spinParityMatrix R N *ᵥ v = paritySign R s • v)
    {τ : Config N} (hτ : spinParityBool τ ≠ s) :
    v τ = 0 := by
  have h := congr_fun hv τ
  simp only [spinParityMatrix, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
  cases hp : spinParityBool τ <;> cases hs : s <;> simp [hp, hs] at hτ h
  · exact two_ne_zero_cancel h
  · exact two_ne_zero_cancel h.symm

lemma basisPlus_mulVec_projPlus {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ} [NeZero N]
    {s : Bool} {v : SpinSpace R N} (hv : v ∈ VPlus R N s) :
    basisPlusMat R N s *ᵥ (projPlusMat R N s *ᵥ v) = v := by
  rcases hv with ⟨hvT, hvS, hvP⟩
  ext τ
  have hvP' : ∀ σ, v (reflectConfig σ) = v σ := by
    intro σ
    have h := congr_fun hvP σ
    rw [reflectionMatrix, permMatrix_mulVec] at h
    exact h
  have hproj : ∀ i : IdxPlus N s, (projPlusMat R N s *ᵥ v) i = v i.1 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, projPlusMat, Matrix.of_apply]
    rw [Finset.sum_eq_single i.1]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  change ∑ i : IdxPlus N s, basisPlusMat R N s τ i * (projPlusMat R N s *ᵥ v) i = v τ
  simp only [basisPlusMat, Matrix.of_apply, hproj]
  by_cases hp : spinParityBool τ = s
  · set a := canonRep τ
    set b := canonRep (reflectConfig τ)
    have ha_can : isCanonRep a = true := isCanonRep_canonRep τ
    have hb_can : isCanonRep b = true := isCanonRep_canonRep (reflectConfig τ)
    have ha_par : spinParityBool a = s := by rw [spinParityBool_canonRep, hp]
    have hb_par : spinParityBool b = s := by
      rw [spinParityBool_canonRep, spinParityBool_reflectConfig, hp]
    have hab : canonRep (reflectConfig a) = b := canonRep_reflect_canonRep τ
    have hba : canonRep (reflectConfig b) = a := canonRep_reflect_involutive τ
    by_cases hle : configCode a ≤ configCode b
    · let i₀ : IdxPlus N s := ⟨a, ha_can, ha_par, by rw [hab]; exact hle⟩
      rw [Finset.sum_eq_single i₀]
      · simp only [i₀, true_or, ↓reduceIte, one_mul]
        exact translation_invariant_canonRep hvT τ
      · intro i _ hi
        have hne1 : a ≠ i.1 := fun h => hi (Subtype.ext h.symm)
        have hne2 : b ≠ i.1 := by
          intro h
          have hle2 : configCode b ≤ configCode a := by
            have := i.2.2.2; rw [← h, hba] at this; exact this
          exact hne1 (configCode_injective (le_antisymm hle hle2) |>.trans h)
        simp [hne1, hne2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hlt : configCode b ≤ configCode a := le_of_lt (Nat.lt_of_not_ge hle)
      let i₀ : IdxPlus N s := ⟨b, hb_can, hb_par, by rw [hba]; exact hlt⟩
      rw [Finset.sum_eq_single i₀]
      · simp only [i₀, or_true, ↓reduceIte, one_mul]
        rw [translation_invariant_canonRep hvT (reflectConfig τ), hvP']
      · intro i _ hi
        have hne2 : b ≠ i.1 := fun h => hi (Subtype.ext h.symm)
        have hne1 : a ≠ i.1 := by
          intro h
          have hle1 : configCode a ≤ configCode b := by
            have := i.2.2.2; rw [← h, hab] at this; exact this
          exact hle hle1
        simp [hne1, hne2]
      · intro h; exact absurd (Finset.mem_univ _) h
  · rw [spinParity_eq_zero_of_ne hvS hp]
    apply Finset.sum_eq_zero
    intro i _
    have hne1 : canonRep τ ≠ i.1 := by
      intro h; apply hp; rw [← spinParityBool_canonRep, h]; exact i.2.2.1
    have hne2 : canonRep (reflectConfig τ) ≠ i.1 := by
      intro h; apply hp
      rw [← spinParityBool_reflectConfig, ← spinParityBool_canonRep, h]; exact i.2.2.1
    simp [hne1, hne2]

lemma basisMinus_mulVec_projMinus {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ} [NeZero N]
    {s : Bool} {v : SpinSpace R N} (hv : v ∈ VMinus R N s) :
    basisMinusMat R N s *ᵥ (projMinusMat R N s *ᵥ v) = v := by
  rcases hv with ⟨hvT, hvS, hvP⟩
  ext τ
  have hvP' : ∀ σ, v (reflectConfig σ) = -v σ := by
    intro σ
    have h := congr_fun hvP σ
    rw [reflectionMatrix, permMatrix_mulVec] at h
    exact h
  have hproj : ∀ i : IdxMinus N s, (projMinusMat R N s *ᵥ v) i = v i.1 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, projMinusMat, Matrix.of_apply]
    rw [Finset.sum_eq_single i.1]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  change ∑ i : IdxMinus N s, basisMinusMat R N s τ i * (projMinusMat R N s *ᵥ v) i = v τ
  simp only [basisMinusMat, Matrix.of_apply, hproj]
  by_cases hp : spinParityBool τ = s
  · set a := canonRep τ
    set b := canonRep (reflectConfig τ)
    have ha_can : isCanonRep a = true := isCanonRep_canonRep τ
    have hb_can : isCanonRep b = true := isCanonRep_canonRep (reflectConfig τ)
    have ha_par : spinParityBool a = s := by rw [spinParityBool_canonRep, hp]
    have hb_par : spinParityBool b = s := by
      rw [spinParityBool_canonRep, spinParityBool_reflectConfig, hp]
    have hab : canonRep (reflectConfig a) = b := canonRep_reflect_canonRep τ
    have hba : canonRep (reflectConfig b) = a := canonRep_reflect_involutive τ
    rcases lt_trichotomy (configCode a) (configCode b) with hlt | heq | hgt
    · let i₀ : IdxMinus N s := ⟨a, ha_can, ha_par, by rw [hab]; exact hlt⟩
      rw [Finset.sum_eq_single i₀]
      · simp only [i₀, ↓reduceIte, one_mul]
        exact translation_invariant_canonRep hvT τ
      · intro i _ hi
        have hne1 : a ≠ i.1 := fun h => hi (Subtype.ext h.symm)
        have hne2 : b ≠ i.1 := by
          intro h
          have hlt2 := i.2.2.2; rw [← h, hba] at hlt2; omega
        simp [hne1, hne2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hab_eq : a = b := configCode_injective heq
      have hv0 : v τ = 0 := by
        apply two_ne_zero_cancel
        calc v τ = v a := (translation_invariant_canonRep hvT τ).symm
          _ = v b := by rw [hab_eq]
          _ = v (reflectConfig τ) := translation_invariant_canonRep hvT (reflectConfig τ)
          _ = -v τ := hvP' τ
      rw [hv0]
      apply Finset.sum_eq_zero
      intro i _
      have hne1 : a ≠ i.1 := by
        intro h; have hlt := i.2.2.2; rw [← h, hab, hab_eq] at hlt; exact lt_irrefl _ hlt
      have hne2 : b ≠ i.1 := by rw [← hab_eq]; exact hne1
      simp [hne1, hne2]
    · let i₀ : IdxMinus N s := ⟨b, hb_can, hb_par, by rw [hba]; exact hgt⟩
      have hne_ab : a ≠ b := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
      rw [Finset.sum_eq_single i₀]
      · simp only [i₀, hne_ab, ↓reduceIte, neg_mul, one_mul]
        rw [translation_invariant_canonRep hvT (reflectConfig τ), hvP', neg_neg]
      · intro i _ hi
        have hne2 : b ≠ i.1 := fun h => hi (Subtype.ext h.symm)
        have hne1 : a ≠ i.1 := by
          intro h
          have hlt1 := i.2.2.2; rw [← h, hab] at hlt1; omega
        simp [hne1, hne2]
      · intro h; exact absurd (Finset.mem_univ _) h
  · rw [spinParity_eq_zero_of_ne hvS hp]
    apply Finset.sum_eq_zero
    intro i _
    have hne1 : canonRep τ ≠ i.1 := by
      intro h; apply hp; rw [← spinParityBool_canonRep, h]; exact i.2.2.1
    have hne2 : canonRep (reflectConfig τ) ≠ i.1 := by
      intro h; apply hp
      rw [← spinParityBool_reflectConfig, ← spinParityBool_canonRep, h]; exact i.2.2.1
    simp [hne1, hne2]

lemma basisPlus_mulVec_mem (R : Type*) [CommRing R] (N : ℕ) [NeZero N] (s : Bool)
    (c : IdxPlus N s → R) :
    basisPlusMat R N s *ᵥ c ∈ VPlus R N s := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, translation_mul_basisPlus]
  · rw [Matrix.mulVec_mulVec, spinParity_mul_basisPlus, Matrix.smul_mulVec]
  · rw [Matrix.mulVec_mulVec, reflection_mul_basisPlus]

lemma basisMinus_mulVec_mem (R : Type*) [CommRing R] (N : ℕ) [NeZero N] (s : Bool)
    (c : IdxMinus N s → R) :
    basisMinusMat R N s *ᵥ c ∈ VMinus R N s := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, translation_mul_basisMinus]
  · rw [Matrix.mulVec_mulVec, spinParity_mul_basisMinus, Matrix.smul_mulVec]
  · rw [Matrix.mulVec_mulVec, reflection_mul_basisMinus, Matrix.neg_mulVec]

/-- Explicit `R`-linear equivalence `VPlus R N s ≃ₗ[R] (IdxPlus N s → R)` for any `ℚ`-algebra `R`. -/
def equivVPlus (R : Type*) [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N] (s : Bool) :
    VPlus R N s ≃ₗ[R] (IdxPlus N s → R) where
  toFun v := projPlusMat R N s *ᵥ v.1
  map_add' u v := by simp [Matrix.mulVec_add]
  map_smul' c v := by simp [Matrix.mulVec_smul]
  invFun c := ⟨basisPlusMat R N s *ᵥ c, basisPlus_mulVec_mem R N s c⟩
  left_inv v := Subtype.ext (basisPlus_mulVec_projPlus v.2)
  right_inv c := by simp [Matrix.mulVec_mulVec, projPlus_mul_basisPlus]

/-- Explicit `R`-linear equivalence `VMinus R N s ≃ₗ[R] (IdxMinus N s → R)` for any `ℚ`-algebra `R`. -/
def equivVMinus (R : Type*) [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N] (s : Bool) :
    VMinus R N s ≃ₗ[R] (IdxMinus N s → R) where
  toFun v := projMinusMat R N s *ᵥ v.1
  map_add' u v := by simp [Matrix.mulVec_add]
  map_smul' c v := by simp [Matrix.mulVec_smul]
  invFun c := ⟨basisMinusMat R N s *ᵥ c, basisMinus_mulVec_mem R N s c⟩
  left_inv v := Subtype.ext (basisMinus_mulVec_projMinus v.2)
  right_inv c := by simp [Matrix.mulVec_mulVec, projMinus_mul_basisMinus]

/-- Explicit `Module.Basis` of $V_{N,s}^+(R)$ over any `ℚ`-algebra `R`. -/
noncomputable def basisVPlus (R : Type*) [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N] (s : Bool) :
    Module.Basis (IdxPlus N s) R (VPlus R N s) :=
  (Pi.basisFun R (IdxPlus N s)).map (equivVPlus R N s).symm

/-- Explicit `Module.Basis` of $V_{N,s}^-(R)$ over any `ℚ`-algebra `R`. -/
noncomputable def basisVMinus (R : Type*) [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N] (s : Bool) :
    Module.Basis (IdxMinus N s) R (VMinus R N s) :=
  (Pi.basisFun R (IdxMinus N s)).map (equivVMinus R N s).symm

instance instModuleFreeVPlus (R : Type*) [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N] (s : Bool) :
    Module.Free R (VPlus R N s) :=
  Module.Free.of_basis (basisVPlus R N s)

instance instModuleFiniteVPlus (R : Type*) [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N]
    (s : Bool) : Module.Finite R (VPlus R N s) :=
  Module.Finite.of_basis (basisVPlus R N s)

instance instModuleFreeVMinus (R : Type*) [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N]
    (s : Bool) : Module.Free R (VMinus R N s) :=
  Module.Free.of_basis (basisVMinus R N s)

instance instModuleFiniteVMinus (R : Type*) [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N]
    (s : Bool) : Module.Finite R (VMinus R N s) :=
  Module.Finite.of_basis (basisVMinus R N s)

theorem finrank_VPlus (R : Type*) [CommRing R] [Algebra ℚ R] [StrongRankCondition R]
    (N : ℕ) [NeZero N] (s : Bool) :
    Module.finrank R (VPlus R N s) = Fintype.card (IdxPlus N s) := by
  rw [(equivVPlus R N s).finrank_eq, Module.finrank_pi]

theorem finrank_VMinus (R : Type*) [CommRing R] [Algebra ℚ R] [StrongRankCondition R]
    (N : ℕ) [NeZero N] (s : Bool) :
    Module.finrank R (VMinus R N s) = Fintype.card (IdxMinus N s) := by
  rw [(equivVMinus R N s).finrank_eq, Module.finrank_pi]

/-- Theorem 1 (i): Exact odd-length dimension gap
$\dim V_{N,s}^+ - \dim V_{N,s}^- = 2^{(N-1)/2}$ over any `ℚ`-algebra with strong rank condition
(e.g., `ℚ`, `MvPolynomial (Fin 3) ℚ`, `ℝ`, `ℂ`). -/
theorem finrank_VPlus_eq_finrank_VMinus_add
    (R : Type*) [CommRing R] [Algebra ℚ R] [StrongRankCondition R]
    (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool) :
    Module.finrank R (VPlus R N s) = Module.finrank R (VMinus R N s) + 2 ^ ((N - 1) / 2) := by
  rw [finrank_VPlus, finrank_VMinus]
  exact card_idxPlus_eq_card_idxMinus_add N hN s

/-! ### 7. Operator Invariance and Matrix Restrictions -/

lemma mapsTo_VPlus_of_comm {R : Type*} [CommRing R] {N : ℕ} [NeZero N] {s : Bool}
    (M : Matrix (Config N) (Config N) R)
    (hT : translationMatrix R N * M = M * translationMatrix R N)
    (hS : M * spinParityMatrix R N = spinParityMatrix R N * M)
    (hP : reflectionMatrix R N * M = M * reflectionMatrix R N) :
    ∀ v ∈ VPlus R N s, M *ᵥ v ∈ VPlus R N s := by
  rintro v ⟨hvT, hvS, hvP⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec, hvT]
  · rw [Matrix.mulVec_mulVec, ← hS, ← Matrix.mulVec_mulVec, hvS, Matrix.mulVec_smul]
  · rw [Matrix.mulVec_mulVec, hP, ← Matrix.mulVec_mulVec, hvP]

lemma mapsTo_VMinus_of_comm {R : Type*} [CommRing R] {N : ℕ} [NeZero N] {s : Bool}
    (M : Matrix (Config N) (Config N) R)
    (hT : translationMatrix R N * M = M * translationMatrix R N)
    (hS : M * spinParityMatrix R N = spinParityMatrix R N * M)
    (hP : reflectionMatrix R N * M = M * reflectionMatrix R N) :
    ∀ v ∈ VMinus R N s, M *ᵥ v ∈ VMinus R N s := by
  rintro v ⟨hvT, hvS, hvP⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec, hvT]
  · rw [Matrix.mulVec_mulVec, ← hS, ← Matrix.mulVec_mulVec, hvS, Matrix.mulVec_smul]
  · rw [Matrix.mulVec_mulVec, hP, ← Matrix.mulVec_mulVec, hvP, Matrix.mulVec_neg]

lemma mapsTo_VMinus_to_VPlus_of_anticomm {R : Type*} [CommRing R] {N : ℕ} [NeZero N] {s : Bool}
    (M : Matrix (Config N) (Config N) R)
    (hT : translationMatrix R N * M = M * translationMatrix R N)
    (hS : M * spinParityMatrix R N = spinParityMatrix R N * M)
    (hP : reflectionMatrix R N * M = -(M * reflectionMatrix R N)) :
    ∀ v ∈ VMinus R N s, M *ᵥ v ∈ VPlus R N s := by
  rintro v ⟨hvT, hvS, hvP⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec, hvT]
  · rw [Matrix.mulVec_mulVec, ← hS, ← Matrix.mulVec_mulVec, hvS, Matrix.mulVec_smul]
  · rw [Matrix.mulVec_mulVec, hP, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hvP,
      Matrix.mulVec_neg, neg_neg]

/-- Matrix representation of an operator restricted to $V_{N,s}^+$ in the orbit basis. -/
def restrictPlusMat {R : Type*} [CommRing R] {N : ℕ} [NeZero N] (s : Bool)
    (M : Matrix (Config N) (Config N) R) : Matrix (IdxPlus N s) (IdxPlus N s) R :=
  projPlusMat R N s * M * basisPlusMat R N s

/-- Matrix representation of an operator restricted to $V_{N,s}^-$ in the orbit basis. -/
def restrictMinusMat {R : Type*} [CommRing R] {N : ℕ} [NeZero N] (s : Bool)
    (M : Matrix (Config N) (Config N) R) : Matrix (IdxMinus N s) (IdxMinus N s) R :=
  projMinusMat R N s * M * basisMinusMat R N s

/-- Matrix representation of a parity-reversing operator $V_{N,s}^- \to V_{N,s}^+$. -/
def restrictMinusToPlusMat {R : Type*} [CommRing R] {N : ℕ} [NeZero N] (s : Bool)
    (M : Matrix (Config N) (Config N) R) : Matrix (IdxPlus N s) (IdxMinus N s) R :=
  projPlusMat R N s * M * basisMinusMat R N s

lemma matrix_map_mul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {l m n : Type*} [Fintype m] (A : Matrix l m R) (B : Matrix m n R) :
    (A * B).map f = A.map f * B.map f := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

lemma restrictPlusMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {N : ℕ} [NeZero N] (s : Bool) (M : Matrix (Config N) (Config N) R) :
    (restrictPlusMat s M).map f = restrictPlusMat s (M.map f) := by
  unfold restrictPlusMat
  rw [matrix_map_mul, matrix_map_mul, projPlusMat_map, basisPlusMat_map]

lemma restrictMinusMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {N : ℕ} [NeZero N] (s : Bool) (M : Matrix (Config N) (Config N) R) :
    (restrictMinusMat s M).map f = restrictMinusMat s (M.map f) := by
  unfold restrictMinusMat
  rw [matrix_map_mul, matrix_map_mul, projMinusMat_map, basisMinusMat_map]

lemma restrictMinusToPlusMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {N : ℕ} [NeZero N] (s : Bool) (M : Matrix (Config N) (Config N) R) :
    (restrictMinusToPlusMat s M).map f = restrictMinusToPlusMat s (M.map f) := by
  unfold restrictMinusToPlusMat
  rw [matrix_map_mul, matrix_map_mul, projPlusMat_map, basisMinusMat_map]

lemma basisPlus_mul_restrictPlus {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ} [NeZero N]
    {s : Bool} {M : Matrix (Config N) (Config N) R}
    (hinv : ∀ v ∈ VPlus R N s, M *ᵥ v ∈ VPlus R N s) :
    basisPlusMat R N s * restrictPlusMat s M = M * basisPlusMat R N s := by
  apply Matrix.ext_of_mulVec_single
  intro i
  calc (basisPlusMat R N s * restrictPlusMat s M) *ᵥ Pi.single i 1
      = basisPlusMat R N s *ᵥ (projPlusMat R N s *ᵥ (M *ᵥ (basisPlusMat R N s *ᵥ Pi.single i 1))) := by
        simp only [restrictPlusMat, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = M *ᵥ (basisPlusMat R N s *ᵥ Pi.single i 1) :=
        basisPlus_mulVec_projPlus (hinv _ (basisPlus_mulVec_mem R N s _))
    _ = (M * basisPlusMat R N s) *ᵥ Pi.single i 1 := by
        rw [Matrix.mulVec_mulVec]

lemma basisMinus_mul_restrictMinus {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ} [NeZero N]
    {s : Bool} {M : Matrix (Config N) (Config N) R}
    (hinv : ∀ v ∈ VMinus R N s, M *ᵥ v ∈ VMinus R N s) :
    basisMinusMat R N s * restrictMinusMat s M = M * basisMinusMat R N s := by
  apply Matrix.ext_of_mulVec_single
  intro i
  calc (basisMinusMat R N s * restrictMinusMat s M) *ᵥ Pi.single i 1
      = basisMinusMat R N s *ᵥ (projMinusMat R N s *ᵥ (M *ᵥ (basisMinusMat R N s *ᵥ Pi.single i 1))) := by
        simp only [restrictMinusMat, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = M *ᵥ (basisMinusMat R N s *ᵥ Pi.single i 1) :=
        basisMinus_mulVec_projMinus (hinv _ (basisMinus_mulVec_mem R N s _))
    _ = (M * basisMinusMat R N s) *ᵥ Pi.single i 1 := by
        rw [Matrix.mulVec_mulVec]

lemma basisPlus_mul_restrictMinusToPlus {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ} [NeZero N]
    {s : Bool} {M : Matrix (Config N) (Config N) R}
    (hinv : ∀ v ∈ VMinus R N s, M *ᵥ v ∈ VPlus R N s) :
    basisPlusMat R N s * restrictMinusToPlusMat s M = M * basisMinusMat R N s := by
  apply Matrix.ext_of_mulVec_single
  intro i
  calc (basisPlusMat R N s * restrictMinusToPlusMat s M) *ᵥ Pi.single i 1
      = basisPlusMat R N s *ᵥ (projPlusMat R N s *ᵥ (M *ᵥ (basisMinusMat R N s *ᵥ Pi.single i 1))) := by
        simp only [restrictMinusToPlusMat, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = M *ᵥ (basisMinusMat R N s *ᵥ Pi.single i 1) :=
        basisPlus_mulVec_projPlus (hinv _ (basisMinus_mulVec_mem R N s _))
    _ = (M * basisMinusMat R N s) *ᵥ Pi.single i 1 := by
        rw [Matrix.mulVec_mulVec]

/-- Restricted intertwining equation $H^+ X = X H^-$ in the orbit bases. -/
lemma restrict_intertwine {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ} [NeZero N] {s : Bool}
    {H A : Matrix (Config N) (Config N) R}
    (hH_plus : ∀ v ∈ VPlus R N s, H *ᵥ v ∈ VPlus R N s)
    (hH_minus : ∀ v ∈ VMinus R N s, H *ᵥ v ∈ VMinus R N s)
    (hA_map : ∀ v ∈ VMinus R N s, A *ᵥ v ∈ VPlus R N s)
    (hcomm : H * A = A * H) :
    restrictPlusMat s H * restrictMinusToPlusMat s A =
      restrictMinusToPlusMat s A * restrictMinusMat s H := by
  have h1 : basisPlusMat R N s * (restrictPlusMat s H * restrictMinusToPlusMat s A) =
      basisPlusMat R N s * (restrictMinusToPlusMat s A * restrictMinusMat s H) := by
    calc basisPlusMat R N s * (restrictPlusMat s H * restrictMinusToPlusMat s A)
        = (basisPlusMat R N s * restrictPlusMat s H) * restrictMinusToPlusMat s A := by
          rw [Matrix.mul_assoc]
      _ = H * (basisPlusMat R N s * restrictMinusToPlusMat s A) := by
          rw [basisPlus_mul_restrictPlus hH_plus, Matrix.mul_assoc]
      _ = (H * A) * basisMinusMat R N s := by
          rw [basisPlus_mul_restrictMinusToPlus hA_map, Matrix.mul_assoc]
      _ = A * (H * basisMinusMat R N s) := by
          rw [hcomm, Matrix.mul_assoc]
      _ = (A * basisMinusMat R N s) * restrictMinusMat s H := by
          rw [← basisMinus_mul_restrictMinus hH_minus, Matrix.mul_assoc]
      _ = basisPlusMat R N s * (restrictMinusToPlusMat s A * restrictMinusMat s H) := by
          rw [← basisPlus_mul_restrictMinusToPlus hA_map, Matrix.mul_assoc]
  have h2 := congr_arg (projPlusMat R N s * ·) h1
  simp only [← Matrix.mul_assoc, projPlus_mul_basisPlus, Matrix.one_mul] at h2
  exact h2

/-- The restricted `LinearMap` of $H_N(J_x, J_y, J_z; E_0)$ on $V_{N,s}^+(R)$. -/
def xyzRestrictPlus {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N] (s : Bool)
    (Jx Jy Jz E0 : R) : Module.End R (VPlus R N s) :=
  (xyzHamiltonian N Jx Jy Jz E0).mulVecLin.restrict
    (mapsTo_VPlus_of_comm _
      (xyzHamiltonian_comm_translation N Jx Jy Jz E0)
      (xyzHamiltonian_comm_spinParity N Jx Jy Jz E0)
      (xyzHamiltonian_comm_reflection N Jx Jy Jz E0))

/-- The restricted `LinearMap` of $H_N(J_x, J_y, J_z; E_0)$ on $V_{N,s}^-(R)$. -/
def xyzRestrictMinus {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N] (s : Bool)
    (Jx Jy Jz E0 : R) : Module.End R (VMinus R N s) :=
  (xyzHamiltonian N Jx Jy Jz E0).mulVecLin.restrict
    (mapsTo_VMinus_of_comm _
      (xyzHamiltonian_comm_translation N Jx Jy Jz E0)
      (xyzHamiltonian_comm_spinParity N Jx Jy Jz E0)
      (xyzHamiltonian_comm_reflection N Jx Jy Jz E0))

lemma xyzRestrictPlus_toMatrix {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N]
    (s : Bool) (Jx Jy Jz E0 : R) :
    LinearMap.toMatrix (basisVPlus R N s) (basisVPlus R N s)
        (xyzRestrictPlus N s Jx Jy Jz E0) =
      restrictPlusMat s (xyzHamiltonian N Jx Jy Jz E0) := by
  ext i j
  simp only [LinearMap.toMatrix_apply, basisVPlus, Module.Basis.map_repr, Module.Basis.map_apply,
    Pi.basisFun_repr, Pi.basisFun_apply, LinearEquiv.symm_symm, LinearEquiv.trans_apply]
  change (projPlusMat R N s *ᵥ (xyzHamiltonian N Jx Jy Jz E0 *ᵥ
      (basisPlusMat R N s *ᵥ Pi.single j 1))) i = _
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  change ((restrictPlusMat s (xyzHamiltonian N Jx Jy Jz E0)) *ᵥ Pi.single j 1) i = _
  simp [Matrix.mulVec_single]

lemma xyzRestrictMinus_toMatrix {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N]
    (s : Bool) (Jx Jy Jz E0 : R) :
    LinearMap.toMatrix (basisVMinus R N s) (basisVMinus R N s)
        (xyzRestrictMinus N s Jx Jy Jz E0) =
      restrictMinusMat s (xyzHamiltonian N Jx Jy Jz E0) := by
  ext i j
  simp only [LinearMap.toMatrix_apply, basisVMinus, Module.Basis.map_repr, Module.Basis.map_apply,
    Pi.basisFun_repr, Pi.basisFun_apply, LinearEquiv.symm_symm, LinearEquiv.trans_apply]
  change (projMinusMat R N s *ᵥ (xyzHamiltonian N Jx Jy Jz E0 *ᵥ
      (basisMinusMat R N s *ᵥ Pi.single j 1))) i = _
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  change ((restrictMinusMat s (xyzHamiltonian N Jx Jy Jz E0)) *ᵥ Pi.single j 1) i = _
  simp [Matrix.mulVec_single]

lemma charpoly_xyzRestrictPlus {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N]
    (s : Bool) (Jx Jy Jz E0 : R) :
    LinearMap.charpoly (xyzRestrictPlus N s Jx Jy Jz E0) =
      (restrictPlusMat s (xyzHamiltonian N Jx Jy Jz E0)).charpoly := by
  rw [← xyzRestrictPlus_toMatrix, LinearMap.charpoly_toMatrix]

lemma charpoly_xyzRestrictMinus {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N]
    (s : Bool) (Jx Jy Jz E0 : R) :
    LinearMap.charpoly (xyzRestrictMinus N s Jx Jy Jz E0) =
      (restrictMinusMat s (xyzHamiltonian N Jx Jy Jz E0)).charpoly := by
  rw [← xyzRestrictMinus_toMatrix, LinearMap.charpoly_toMatrix]

end HagendorfFendley
