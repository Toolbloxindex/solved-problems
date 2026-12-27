module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Reflection-Odd Spectra Lie in Reflection-Even Spectra in Odd Periodic XYZ Chains

Challenge interface for Theorem 1 (universal characteristic polynomial divisibility
`χ^- | χ^+` with monic quotient of degree `2^((N-1)/2)` over `ℚ[Jx, Jy, Jz]` and
`ℚ[Jx, Jy, Jz, E0]`), the complex coupling and algebraic multiplicity inclusion corollary,
the supersymmetric locus specialization (settling Conjecture 2 of Hagendorf and Fendley,
J. Stat. Phys. 146, 2012, 1122-1155), and the non-vacuous `N = 7` control from
[Zenodo DOI 10.5281/zenodo.24991490](https://doi.org/10.5281/zenodo.24991490).
-/

@[expose] public section

namespace HagendorfFendley

open Matrix BigOperators

/-- A spin configuration on a periodic chain of length `N`:
`false` denotes spin up (`|+⟩`, `σ^z = +1`) and `true` denotes spin down (`|-⟩`, `σ^z = -1`). -/
abbrev Config (N : ℕ) := Fin N → Bool

/-- The `2^N`-dimensional spin chain state space over a ring `R`. -/
abbrev SpinSpace (R : Type*) (N : ℕ) := Config N → R

/-- Sign associated with a Boolean spin or parity (`false ↦ +1`, `true ↦ -1`). -/
def paritySign (R : Type*) [Ring R] (b : Bool) : R :=
  if b then -1 else 1

/-- Number of down spins (`true` entries) in a configuration. -/
def downCount {N : ℕ} (σ : Config N) : ℕ :=
  (Finset.univ.filter fun j => σ j = true).card

/-- Spin-parity Boolean of a configuration (`false` = even down spins / `S_N = +1`,
`true` = odd down spins / `S_N = -1`). -/
def spinParityBool {N : ℕ} (σ : Config N) : Bool :=
  decide (downCount σ % 2 = 1)

/-- Cyclic right shift of a configuration by `k` sites: `(shiftConfig k σ) j = σ (j - k)`. -/
def shiftConfig {N : ℕ} [NeZero N] (k : Fin N) (σ : Config N) : Config N :=
  fun j => σ (j - k)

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

@[simp] lemma reflectConfig_involutive {N : ℕ} (σ : Config N) :
    reflectConfig (reflectConfig σ) = σ := by
  ext j; simp [reflectConfig]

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

/-- Permutation matrix acting on basis vectors by `e_σ ↦ e_{π σ}`. -/
def permMatrix (R : Type*) [Ring R] {α : Type*} [DecidableEq α] (π : Equiv.Perm α) :
    Matrix α α R :=
  Matrix.of fun τ σ => if τ = π σ then 1 else 0

/-- One-site cyclic translation operator `T_N`. -/
def translationMatrix (R : Type*) [Ring R] (N : ℕ) [NeZero N] :
    Matrix (Config N) (Config N) R :=
  permMatrix R (shiftPerm 1)

/-- Spatial reflection operator `P_N`. -/
def reflectionMatrix (R : Type*) [Ring R] (N : ℕ) :
    Matrix (Config N) (Config N) R :=
  permMatrix R (reflectPerm N)

/-- Spin-flip parity operator `S_N = ∏_{j=1}^N σ_j^z`. -/
def spinParityMatrix (R : Type*) [Ring R] (N : ℕ) :
    Matrix (Config N) (Config N) R :=
  Matrix.diagonal fun σ => paritySign R (spinParityBool σ)

/-- Single-site Pauli `σ_j^x` flipping site `j`. -/
def sigmaX (R : Type*) [Ring R] {N : ℕ} (j : Fin N) :
    Matrix (Config N) (Config N) R :=
  Matrix.of fun τ σ => if τ = Function.update σ j (!σ j) then 1 else 0

/-- Single-site Pauli `σ_j^z` acting diagonally by `+1` on `false` and `-1` on `true`. -/
def sigmaZ (R : Type*) [Ring R] {N : ℕ} (j : Fin N) :
    Matrix (Config N) (Config N) R :=
  Matrix.diagonal fun σ => paritySign R (σ j)

/-- Single-site real operator `i σ_j^y = σ_j^z σ_j^x`. -/
def iSigmaY (R : Type*) [Ring R] {N : ℕ} (j : Fin N) :
    Matrix (Config N) (Config N) R :=
  sigmaZ R j * sigmaX R j

/-- Unscaled periodic XYZ Hamiltonian over any commutative ring `R`. -/
def xyzHamiltonianRaw {R : Type*} [CommRing R] (N : ℕ) [NeZero N] (Jx Jy Jz : R) :
    Matrix (Config N) (Config N) R :=
  ∑ j : Fin N,
    (Jx • (sigmaX R j * sigmaX R (j + 1)) -
     Jy • (iSigmaY R j * iSigmaY R (j + 1)) +
     Jz • (sigmaZ R j * sigmaZ R (j + 1)))

/-- Periodic spin-1/2 XYZ Hamiltonian in the exact normalization of Hagendorf and Fendley (2012),
Eq. (1): `H_N(J_x, J_y, J_z; E_0) = -(1/2) ∑_j (J_x σ_j^x σ_{j+1}^x + J_y σ_j^y σ_{j+1}^y + J_z σ_j^z σ_{j+1}^z) + E_0 I`. -/
def xyzHamiltonian {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) [NeZero N]
    (Jx Jy Jz E0 : R) : Matrix (Config N) (Config N) R :=
  (algebraMap ℚ R (-(1 / 2 : ℚ))) • xyzHamiltonianRaw N Jx Jy Jz + E0 • 1

/-- The zero-momentum, spin-parity `s`, reflection-even subspace `V_{N,s}^+(R)`. -/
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

/-- The zero-momentum, spin-parity `s`, reflection-odd subspace `V_{N,s}^-(R)`. -/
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

end HagendorfFendley

open HagendorfFendley

set_option warn.sorry false

/-- Theorem 1 (universal polynomial form): over `ℚ[J_x, J_y, J_z]` for every odd `N ≥ 1` and
both spin-parity sectors `s`, the sectors `V_{N,s}^+` and `V_{N,s}^-` are free finite-rank
`H_N`-invariant submodules with dimension gap `2^((N - 1) / 2)`, and the reflection-odd
characteristic polynomial divides the reflection-even characteristic polynomial with monic
quotient of degree `2^((N - 1) / 2)`. -/
theorem hagendorf_fendley_theorem_1_charpoly_dvd (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool)
    (E0 : MvPolynomial (Fin 3) ℚ := 0) :
    let R3 := MvPolynomial (Fin 3) ℚ
    let Jx : R3 := MvPolynomial.X 0
    let Jy : R3 := MvPolynomial.X 1
    let Jz : R3 := MvPolynomial.X 2
    ∃ (_ : Module.Free R3 (VPlus R3 N s)) (_ : Module.Finite R3 (VPlus R3 N s))
      (_ : Module.Free R3 (VMinus R3 N s)) (_ : Module.Finite R3 (VMinus R3 N s))
      (hPlus : ∀ v ∈ VPlus R3 N s, (xyzHamiltonian N Jx Jy Jz E0).mulVecLin v ∈ VPlus R3 N s)
      (hMinus : ∀ v ∈ VMinus R3 N s, (xyzHamiltonian N Jx Jy Jz E0).mulVecLin v ∈ VMinus R3 N s),
      Module.finrank R3 (VPlus R3 N s) = Module.finrank R3 (VMinus R3 N s) + 2 ^ ((N - 1) / 2) ∧
      (LinearMap.charpoly ((xyzHamiltonian N Jx Jy Jz E0).mulVecLin.restrict hMinus)) ∣
        (LinearMap.charpoly ((xyzHamiltonian N Jx Jy Jz E0).mulVecLin.restrict hPlus)) ∧
      ∃ Q : Polynomial R3,
        Q.Monic ∧ Q.natDegree = 2 ^ ((N - 1) / 2) ∧
        LinearMap.charpoly ((xyzHamiltonian N Jx Jy Jz E0).mulVecLin.restrict hPlus) =
          LinearMap.charpoly ((xyzHamiltonian N Jx Jy Jz E0).mulVecLin.restrict hMinus) * Q := by
  sorry

/-- Universal 4-indeterminate polynomial divisibility over `ℚ[J_x, J_y, J_z, E_0]`. -/
theorem hagendorf_fendley_theorem_1_universal_E0 (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool) :
    let R4 := MvPolynomial (Fin 4) ℚ
    let H := xyzHamiltonian N (MvPolynomial.X 0 : R4) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3)
    ∃ (_ : Module.Free R4 (VPlus R4 N s)) (_ : Module.Finite R4 (VPlus R4 N s))
      (_ : Module.Free R4 (VMinus R4 N s)) (_ : Module.Finite R4 (VMinus R4 N s))
      (hPlus : ∀ v ∈ VPlus R4 N s, H.mulVecLin v ∈ VPlus R4 N s)
      (hMinus : ∀ v ∈ VMinus R4 N s, H.mulVecLin v ∈ VMinus R4 N s),
      (LinearMap.charpoly (H.mulVecLin.restrict hMinus)) ∣
        (LinearMap.charpoly (H.mulVecLin.restrict hPlus)) := by sorry

/-- Complex coupling corollary: for every odd `N ≥ 1`, both spin parities `s`, and arbitrary
complex couplings `(J_x, J_y, J_z, E_0) ∈ ℂ^4`, the dimension gap, characteristic polynomial
divisibility, and algebraic eigenvalue multiplicity inclusion hold. -/
theorem hagendorf_fendley_corollary_complex_all_couplings (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool)
    (Jx Jy Jz E0 : ℂ) :
    let H := xyzHamiltonian N Jx Jy Jz E0
    ∃ (hPlus : ∀ v ∈ VPlus ℂ N s, H.mulVecLin v ∈ VPlus ℂ N s)
      (hMinus : ∀ v ∈ VMinus ℂ N s, H.mulVecLin v ∈ VMinus ℂ N s),
      Module.finrank ℂ (VPlus ℂ N s) = Module.finrank ℂ (VMinus ℂ N s) + 2 ^ ((N - 1) / 2) ∧
      (LinearMap.charpoly (H.mulVecLin.restrict hMinus)) ∣
        (LinearMap.charpoly (H.mulVecLin.restrict hPlus)) ∧
      ∀ E : ℂ,
        Polynomial.rootMultiplicity E (LinearMap.charpoly (H.mulVecLin.restrict hMinus)) ≤
        Polynomial.rootMultiplicity E (LinearMap.charpoly (H.mulVecLin.restrict hPlus)) := by
  sorry

/-- Supersymmetric locus specialization (Hagendorf-Fendley Conjecture 2, J. Stat. Phys. 2012):
along `J_x = 1 + ζ`, `J_y = 1 - ζ`, `J_z = (ζ^2 - 1)/2`, `E_0 = N(3 + ζ^2)/4`, the couplings
satisfy `J_x J_y + J_x J_z + J_y J_z = 0` and reflection-odd eigenvalues lie in the
reflection-even spectrum with at least equal algebraic multiplicity. -/
theorem hagendorf_fendley_corollary_supersymmetric_locus (N : ℕ) [NeZero N] (hN : Odd N) (s : Bool)
    (ζ : ℂ) :
    let Jx : ℂ := 1 + ζ
    let Jy : ℂ := 1 - ζ
    let Jz : ℂ := (ζ ^ 2 - 1) / 2
    let E0 : ℂ := (N : ℂ) * (3 + ζ ^ 2) / 4
    let H := xyzHamiltonian N Jx Jy Jz E0
    ∃ (hPlus : ∀ v ∈ VPlus ℂ N s, H.mulVecLin v ∈ VPlus ℂ N s)
      (hMinus : ∀ v ∈ VMinus ℂ N s, H.mulVecLin v ∈ VMinus ℂ N s),
      Jx * Jy + Jx * Jz + Jy * Jz = 0 ∧
      (LinearMap.charpoly (H.mulVecLin.restrict hMinus)) ∣
        (LinearMap.charpoly (H.mulVecLin.restrict hPlus)) ∧
      ∀ E : ℂ,
        Polynomial.rootMultiplicity E (LinearMap.charpoly (H.mulVecLin.restrict hMinus)) ≤
        Polynomial.rootMultiplicity E (LinearMap.charpoly (H.mulVecLin.restrict hPlus)) := by
  sorry

/-- Concrete non-vacuous control at `N = 7`: `dim V_{7,s}^+ = 9`, `dim V_{7,s}^- = 1`, and
universal characteristic polynomial divisibility over `ℚ[J_x, J_y, J_z][λ]`. -/
theorem hagendorf_fendley_control_N7 (s : Bool) :
    let R3 := MvPolynomial (Fin 3) ℚ
    let H := xyzHamiltonian 7 (MvPolynomial.X 0 : R3) (MvPolynomial.X 1) (MvPolynomial.X 2) 0
    ∃ (_ : Module.Free R3 (VPlus R3 7 s)) (_ : Module.Finite R3 (VPlus R3 7 s))
      (_ : Module.Free R3 (VMinus R3 7 s)) (_ : Module.Finite R3 (VMinus R3 7 s))
      (hPlus : ∀ v ∈ VPlus R3 7 s, H.mulVecLin v ∈ VPlus R3 7 s)
      (hMinus : ∀ v ∈ VMinus R3 7 s, H.mulVecLin v ∈ VMinus R3 7 s),
      Module.finrank R3 (VPlus R3 7 s) = 9 ∧
      Module.finrank R3 (VMinus R3 7 s) = 1 ∧
      (LinearMap.charpoly (H.mulVecLin.restrict hMinus)) ∣
        (LinearMap.charpoly (H.mulVecLin.restrict hPlus)) := by sorry
