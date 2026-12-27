module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Instances.Matrix

/-!
# Finite-time disentanglement and local unitary dynamics on bipartite quantum systems

This challenge module specifies finite-dimensional bipartite quantum states, separability,
interior separability, CPTP channels, local unitary dynamics, white-noise separability mixing,
GKSL (Lindblad) dynamical semigroups, and the Weyl-Bell witness family, then states Theorem 1
(Conjecture 2 of Drumond, Duarte, Terra Cunha, and Nemes, Phys. Rev. A 93, 022313, 2016),
Theorem 1b (dimension-1 separability), Lemma 2 (white-noise boundary characterization),
Corollary 4 (GKSL characterization), and Proposition 5 with concrete `2 x 2` non-vacuity
witnesses from [the manuscript](https://doi.org/10.5281/zenodo.25025785).
-/

@[expose] public section

set_option warn.sorry false

open scoped BigOperators Matrix ComplexOrder Topology
open Matrix

namespace DrumondTerraCunha

/-- Bipartite computational basis index type `Fin dA × Fin dB`. -/
abbrev Bip (dA dB : ℕ) := Fin dA × Fin dB

/-- Linear operators on `ℂ^{dA} ⊗ ℂ^{dB}` represented as matrices over `Fin dA × Fin dB`. -/
abbrev Op (dA dB : ℕ) := Matrix (Bip dA dB) (Bip dA dB) ℂ

/-- Real vector space of Hermitian operators on `ℂ^{dA} ⊗ ℂ^{dB}`. -/
abbrev HermOp (dA dB : ℕ) := selfAdjoint (Op dA dB)

/-- Affine space of trace-one Hermitian operators on `ℂ^{dA} ⊗ ℂ^{dB}`. -/
abbrev TraceOneHerm (dA dB : ℕ) := { X : HermOp dA dB // X.1.trace = 1 }

/-- Product vector `x ⊗ y` on `Fin dA × Fin dB`. -/
def vecKron {dA dB : ℕ} (x : Fin dA → ℂ) (y : Fin dB → ℂ) : Bip dA dB → ℂ :=
  fun p => x p.1 * y p.2

/-- Tensor product (Kronecker product) of operators `A ⊗ B`. -/
def matKron {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) : Op dA dB :=
  Matrix.of fun i j => A i.1 j.1 * B i.2 j.2

/-- Rank-one outer product `|v⟩⟨v|`. -/
def projVec {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => v i * star (v j)

/-- Density operator: positive semidefinite with unit trace. -/
def IsDensityOp {dA dB : ℕ} (ρ : Op dA dB) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Separable cone: finite sums of unnormalized product projectors `|x_r ⊗ y_r⟩⟨x_r ⊗ y_r|`. -/
def IsSeparableCone {dA dB : ℕ} (M : Op dA dB) : Prop :=
  ∃ (k : ℕ) (x : Fin k → Fin dA → ℂ) (y : Fin k → Fin dB → ℂ),
    M = ∑ r : Fin k, projVec (vecKron (x r) (y r))

/-- Separable density operator (state). -/
def IsSeparable {dA dB : ℕ} (ρ : Op dA dB) : Prop :=
  IsDensityOp ρ ∧ IsSeparableCone ρ

/-- Entangled density operator (state): a density operator outside the separable cone. -/
def IsEntangled {dA dB : ℕ} (ρ : Op dA dB) : Prop :=
  IsDensityOp ρ ∧ ¬ IsSeparableCone ρ

/-- The set of separable states as a subset of `TraceOneHerm dA dB`. -/
def sepStatesSet (dA dB : ℕ) : Set (TraceOneHerm dA dB) :=
  { X | IsSeparableCone X.1.1 }

/-- Interior separability in the affine space `TraceOneHerm dA dB`. -/
def IsInteriorSeparable {dA dB : ℕ} (ρ : Op dA dB) : Prop :=
  ∃ (hH : ρ.IsHermitian) (hT : ρ.trace = 1),
    (⟨⟨ρ, hH⟩, hT⟩ : TraceOneHerm dA dB) ∈ interior (sepStatesSet dA dB)

/-- Canonical two-level maximally entangled vector `(|00⟩ + |11⟩) / √2`. -/
noncomputable def bell0 (dA dB : ℕ) (hA : 2 ≤ dA) (hB : 2 ≤ dB) : Bip dA dB → ℂ :=
  fun p =>
    if p = (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hA⟩,
            ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hB⟩) ∨
       p = (⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hA⟩,
            ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hB⟩) then
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    else 0

/-- The manifold `M_2` of rank-one projectors with Schmidt coefficients `(1/√2, 1/√2)`. -/
def IsM2 {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB) (ρ : Op dA dB) : Prop :=
  ∃ (U : Matrix.unitaryGroup (Fin dA) ℂ) (V : Matrix.unitaryGroup (Fin dB) ℂ),
    ρ = matKron U.1 V.1 * projVec (bell0 dA dB hA hB) * (matKron U.1 V.1)ᴴ

/-- White-noise mixture `(I_D + 2 ω) / (D + 2)`. -/
noncomputable def whiteNoiseMix {dA dB : ℕ} (ω : Op dA dB) : Op dA dB :=
  (((dA * dB + 2 : ℕ) : ℂ)⁻¹) • ((1 : Op dA dB) + ((2 : ℕ) : ℂ) • ω)

/-- Block-positive Hermitian operator (element of the dual separable cone `Sep^*`). -/
def IsBlockPositive {dA dB : ℕ} (W : Op dA dB) : Prop :=
  W.IsHermitian ∧ ∀ (x : Fin dA → ℂ) (y : Fin dB → ℂ),
    0 ≤ (star (vecKron x y) ⬝ᵥ (W *ᵥ vecKron x y)).re

/-- Matrix representation space for linear superoperators on `Op dA dB`. -/
abbrev SuperOp (dA dB : ℕ) :=
  Matrix (Bip dA dB × Bip dA dB) (Bip dA dB × Bip dA dB) ℂ

/-- Action of `id_k ⊗ Φ` on block matrices indexed by `Fin k × Bip dA dB`. -/
def idTensor {dA dB : ℕ} (Φ : Op dA dB →ₗ[ℂ] Op dA dB) (k : ℕ)
    (M : Matrix (Fin k × Bip dA dB) (Fin k × Bip dA dB) ℂ) :
    Matrix (Fin k × Bip dA dB) (Fin k × Bip dA dB) ℂ :=
  Matrix.of fun ⟨r₁, p₁⟩ ⟨r₂, p₂⟩ =>
    Φ (Matrix.of fun q₁ q₂ => M (r₁, q₁) (r₂, q₂)) p₁ p₂

/-- Complete positivity of a linear map `Φ : Op dA dB →ₗ[ℂ] Op dA dB`. -/
def IsCompletelyPositive {dA dB : ℕ} (Φ : Op dA dB →ₗ[ℂ] Op dA dB) : Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin k × Bip dA dB) (Fin k × Bip dA dB) ℂ),
    M.PosSemidef → (idTensor Φ k M).PosSemidef

/-- Trace preservation of a linear map `Φ : Op dA dB →ₗ[ℂ] Op dA dB`. -/
def IsTracePreserving {dA dB : ℕ} (Φ : Op dA dB →ₗ[ℂ] Op dA dB) : Prop :=
  ∀ X : Op dA dB, (Φ X).trace = X.trace

/-- Completely positive trace-preserving (CPTP) quantum channel. -/
def IsCPTP {dA dB : ℕ} (Φ : Op dA dB →ₗ[ℂ] Op dA dB) : Prop :=
  IsCompletelyPositive Φ ∧ IsTracePreserving Φ

/-- Matrix representation of a linear superoperator in the matrix-unit basis. -/
def superOpMatrix {dA dB : ℕ} (Φ : Op dA dB →ₗ[ℂ] Op dA dB) : SuperOp dA dB :=
  Matrix.of fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ => Φ (Matrix.single q₁ q₂ 1) p₁ p₂

/-- Linear superoperator reconstructed from its matrix representation. -/
def superOpOfMatrix {dA dB : ℕ} (M : SuperOp dA dB) : Op dA dB →ₗ[ℂ] Op dA dB where
  toFun X := Matrix.of fun p₁ p₂ => ∑ q : Bip dA dB × Bip dA dB, M (p₁, p₂) q * X q.1 q.2
  map_add' X Y := Matrix.ext fun p₁ p₂ =>
    Eq.trans
      (Finset.sum_congr rfl fun q _ => mul_add (M (p₁, p₂) q) (X q.1 q.2) (Y q.1 q.2))
      Finset.sum_add_distrib
  map_smul' c X := Matrix.ext fun p₁ p₂ =>
    Eq.trans
      (Finset.sum_congr rfl fun q _ => mul_left_comm (M (p₁, p₂) q) c (X q.1 q.2))
      (Finset.mul_sum Finset.univ (fun q => M (p₁, p₂) q * X q.1 q.2) c).symm

/-- Shift unitary `S^a` on `ℂ^n` acting by `S^a |j⟩ = |j + a⟩`. -/
def shiftPow (n : ℕ) [NeZero n] (a : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = j + a then 1 else 0

/-- Clock unitary `C^b` on `ℂ^n` acting by `C^b |j⟩ = exp(2πi b j / n) |j⟩`. -/
noncomputable def clockPow (n : ℕ) (b : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun j =>
    Complex.exp (((2 : ℕ) : ℂ) * Real.pi * Complex.I * ((b.val * j.val : ℕ) : ℂ) / (n : ℂ))

/-- Weyl shift-and-clock unitary `W_{a, b} = S^a C^b` on `ℂ^n`. -/
noncomputable def weylMat (n : ℕ) [NeZero n] (a b : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  shiftPow n a * clockPow n b

/-- Local unitary channel predicate (direct pointwise form). -/
def IsLocalUnitaryMap {dA dB : ℕ} (Φ : Op dA dB →ₗ[ℂ] Op dA dB) : Prop :=
  ∃ (UA : Matrix.unitaryGroup (Fin dA) ℂ) (UB : Matrix.unitaryGroup (Fin dB) ℂ),
    ∀ X : Op dA dB, Φ X = matKron UA.1 UB.1 * X * (matKron UA.1 UB.1)ᴴ

/-- Continuous family consisting entirely of local unitary channels. -/
def IsLocalUnitaryFamily {dA dB : ℕ}
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB)) : Prop :=
  ∀ t : Set.Ici (0 : ℝ), IsLocalUnitaryMap (Λ t)

/-- Every map in the family preserves entanglement of all (pure or mixed) entangled states. -/
def PreservesEntanglement {dA dB : ℕ}
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB)) : Prop :=
  ∀ (t : Set.Ici (0 : ℝ)) (ρ : Op dA dB), IsEntangled ρ → IsEntangled (Λ t ρ)

/-- Absence of (mixed-state) finite-time disentanglement. -/
def NoFiniteTimeDisentanglement {dA dB : ℕ}
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB)) : Prop :=
  ¬ ∃ (ρ : Op dA dB) (a b : ℝ),
      IsEntangled ρ ∧ 0 < a ∧ a < b ∧
      ∀ t : Set.Ici (0 : ℝ), a < t.1 → t.1 < b → IsSeparable (Λ t ρ)

/-- No entangled state is mapped into the interior of the separable states at any `t > 0`. -/
def NoEntangledIntoInterior {dA dB : ℕ}
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB)) : Prop :=
  ¬ ∃ (ρ : Op dA dB) (t : Set.Ici (0 : ℝ)),
      IsEntangled ρ ∧ 0 < t.1 ∧ IsInteriorSeparable (Λ t ρ)

/-- Time-homogeneous GKSL (Lindblad) generator on `Op dA dB` with Hamiltonian `H`
and jump operators `A : Fin m → Op dA dB`. -/
noncomputable def gkslGenerator {dA dB m : ℕ} (H : Op dA dB) (A : Fin m → Op dA dB) :
    Op dA dB →ₗ[ℂ] Op dA dB where
  toFun X :=
    (-Complex.I) • (H * X - X * H) +
    ∑ α : Fin m, (A α * X * (A α)ᴴ - ((((2 : ℕ) : ℂ))⁻¹) • ((A α)ᴴ * A α * X + X * ((A α)ᴴ * A α)))
  map_add' X Y :=
    Eq.trans
      (congrArg₂ (· + ·)
        (Eq.trans
          (congrArg ((-Complex.I) • ·)
            (Eq.trans
              (congrArg₂ (· - ·) (mul_add H X Y) (add_mul X Y H))
              (sub_add_sub_comm (H * X) (X * H) (H * Y) (Y * H)).symm))
          (smul_add (-Complex.I) (H * X - X * H) (H * Y - Y * H)))
        (Eq.trans
          (Finset.sum_congr rfl fun α _ =>
            Eq.trans
              (congrArg₂ (· - ·)
                (Eq.trans
                  (congrArg (· * (A α)ᴴ) (mul_add (A α) X Y))
                  (add_mul (A α * X) (A α * Y) (A α)ᴴ))
                (Eq.trans
                  (congrArg (((((2 : ℕ) : ℂ))⁻¹) • ·)
                    (Eq.trans
                      (congrArg₂ (· + ·)
                        (mul_add ((A α)ᴴ * A α) X Y)
                        (add_mul X Y ((A α)ᴴ * A α)))
                      (add_add_add_comm ((A α)ᴴ * A α * X) ((A α)ᴴ * A α * Y)
                        (X * ((A α)ᴴ * A α)) (Y * ((A α)ᴴ * A α)))))
                  (smul_add ((((2 : ℕ) : ℂ))⁻¹)
                    ((A α)ᴴ * A α * X + X * ((A α)ᴴ * A α))
                    ((A α)ᴴ * A α * Y + Y * ((A α)ᴴ * A α)))))
              (sub_add_sub_comm
                (A α * X * (A α)ᴴ)
                (((((2 : ℕ) : ℂ))⁻¹) • ((A α)ᴴ * A α * X + X * ((A α)ᴴ * A α)))
                (A α * Y * (A α)ᴴ)
                (((((2 : ℕ) : ℂ))⁻¹) • ((A α)ᴴ * A α * Y + Y * ((A α)ᴴ * A α)))).symm)
          Finset.sum_add_distrib))
      (add_add_add_comm
        ((-Complex.I) • (H * X - X * H))
        ((-Complex.I) • (H * Y - Y * H))
        (∑ α : Fin m, (A α * X * (A α)ᴴ - ((((2 : ℕ) : ℂ))⁻¹) • ((A α)ᴴ * A α * X + X * ((A α)ᴴ * A α))))
        (∑ α : Fin m, (A α * Y * (A α)ᴴ - ((((2 : ℕ) : ℂ))⁻¹) • ((A α)ᴴ * A α * Y + Y * ((A α)ᴴ * A α)))))
  map_smul' c X :=
    Eq.trans
      (congrArg₂ (· + ·)
        (Eq.trans
          (congrArg ((-Complex.I) • ·)
            (Eq.trans
              (congrArg₂ (· - ·) (mul_smul_comm c H X) (smul_mul_assoc c X H))
              (smul_sub c (H * X) (X * H)).symm))
          (smul_comm (-Complex.I) c (H * X - X * H)))
        (Eq.trans
          (Finset.sum_congr rfl fun α _ =>
            Eq.trans
              (congrArg₂ (· - ·)
                (Eq.trans
                  (congrArg (· * (A α)ᴴ) (mul_smul_comm c (A α) X))
                  (smul_mul_assoc c (A α * X) (A α)ᴴ))
                (Eq.trans
                  (congrArg (((((2 : ℕ) : ℂ))⁻¹) • ·)
                    (Eq.trans
                      (congrArg₂ (· + ·)
                        (mul_smul_comm c ((A α)ᴴ * A α) X)
                        (smul_mul_assoc c X ((A α)ᴴ * A α)))
                      (smul_add c ((A α)ᴴ * A α * X) (X * ((A α)ᴴ * A α))).symm))
                  (smul_comm ((((2 : ℕ) : ℂ))⁻¹) c ((A α)ᴴ * A α * X + X * ((A α)ᴴ * A α)))))
              (smul_sub c (A α * X * (A α)ᴴ)
                (((((2 : ℕ) : ℂ))⁻¹) • ((A α)ᴴ * A α * X + X * ((A α)ᴴ * A α)))).symm)
          (Finset.smul_sum).symm))
      (smul_add c
        ((-Complex.I) • (H * X - X * H))
        (∑ α : Fin m, (A α * X * (A α)ᴴ - ((((2 : ℕ) : ℂ))⁻¹) • ((A α)ᴴ * A α * X + X * ((A α)ᴴ * A α))))).symm

/-- The dynamical semigroup `t ↦ exp(t L)` generated by `gkslGenerator H A`. -/
noncomputable def gkslSemigroup {dA dB m : ℕ} (H : Op dA dB) (A : Fin m → Op dA dB) :
    Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB) :=
  fun t => superOpOfMatrix (NormedSpace.exp ((t.1 : ℂ) • superOpMatrix (gkslGenerator H A)))

/-- Maximally entangled unit vector `ψ₀ = (1 / √d) ∑_j |j, j⟩` on `ℂ^d ⊗ ℂ^d`. -/
noncomputable def maxEntVec (d : ℕ) : Bip d d → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0

/-- Rank-one projector `P_k` of the `k`-th Weyl-translated maximally entangled state. -/
noncomputable def weylBellProj {d : ℕ} (hd : 2 ≤ d) (k : Fin d × Fin d) : Op d d :=
  have : NeZero d := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  projVec (matKron (weylMat d k.1 k.2) 1 *ᵥ maxEntVec d)

/-- Proposition 5 block-positive witness `W_k = ((d - 1) / d) (1 - d P_k)`. -/
noncomputable def prop5Witness {d : ℕ} (hd : 2 ≤ d) (k : Fin d × Fin d) : Op d d :=
  ((((d : ℂ) - 1) / (d : ℂ))) • ((1 : Op d d) - (d : ℂ) • weylBellProj hd k)

/-- Proposition 5 boundary separable state `ρ_k = (1 + d P_k) / (d (d + 1))`. -/
noncomputable def prop5State {d : ℕ} (hd : 2 ≤ d) (k : Fin d × Fin d) : Op d d :=
  (((d * (d + 1) : ℕ) : ℂ)⁻¹) • ((1 : Op d d) + (d : ℂ) • weylBellProj hd k)

end DrumondTerraCunha

open DrumondTerraCunha

/-- Theorem 1 (Universality of finite-time disentanglement, Drumond et al. PRA 93, 022313, 2016,
Conjecture 2): for all `dA, dB ≥ 2` and every continuous CPTP family `Λ : [0, ∞) → CPTP(dA, dB)`
with `Λ 0 = id`, local unitarity, entanglement preservation, absence of finite-time
disentanglement, and avoidance of the interior of separable states are pairwise equivalent. -/
theorem drumond_universality_of_ftd {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    (Λ : Set.Ici (0 : ℝ) → (Op dA dB →ₗ[ℂ] Op dA dB))
    (hCont : ∀ X : Op dA dB, Continuous fun t => Λ t X)
    (hCPTP : ∀ t : Set.Ici (0 : ℝ), IsCPTP (Λ t))
    (hInit : Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id) :
    (IsLocalUnitaryFamily Λ ↔ PreservesEntanglement Λ) ∧
    (PreservesEntanglement Λ ↔ NoFiniteTimeDisentanglement Λ) ∧
    (NoFiniteTimeDisentanglement Λ ↔ NoEntangledIntoInterior Λ) := by
  sorry

/-- Dimension-1 contrast: when `dA = 1` or `dB = 1`, every bipartite density operator is
separable, so finite-time disentanglement is vacuous. -/
theorem drumond_dim_one_separable {dA dB : ℕ} (h : dA = 1 ∨ dB = 1)
    {ρ : Op dA dB} (hρ : IsDensityOp ρ) :
    IsSeparable ρ := by
  sorry

/-- Lemma 2 (White-noise separability boundary characterization): for `dA, dB ≥ 2` and every
density operator `ω`, `whiteNoiseMix ω = (I + 2ω)/(D + 2)` is separable, and lies on the
boundary of the separable states iff `ω ∈ M_2`. -/
theorem drumond_white_noise_boundary {dA dB : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    {ω : Op dA dB} (hω : IsDensityOp ω) :
    IsSeparable (whiteNoiseMix ω) ∧
      (¬ IsInteriorSeparable (whiteNoiseMix ω) ↔ IsM2 hA hB ω) := by
  sorry

/-- Corollary 4 (GKSL semigroup characterization): for `dA, dB ≥ 2`, a time-homogeneous GKSL
semigroup with Hermitian Hamiltonian `H` and jump operators `A` avoids finite-time
disentanglement iff every jump operator is scalar and `H = H_A ⊗ I + I ⊗ H_B`. -/
theorem drumond_gksl_characterization {dA dB m : ℕ} (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    {H : Op dA dB} (hH : H.IsHermitian) (A : Fin m → Op dA dB) :
    NoFiniteTimeDisentanglement (gkslSemigroup H A) ↔
      (∀ α : Fin m, ∃ c : ℂ, A α = c • (1 : Op dA dB)) ∧
      (∃ (HA : Matrix (Fin dA) (Fin dA) ℂ) (HB : Matrix (Fin dB) (Fin dB) ℂ),
        HA.IsHermitian ∧ HB.IsHermitian ∧ H = matKron HA 1 + matKron 1 HB) := by
  sorry

/-- Proposition 5 (Weyl-Bell GKSL witness trace identity) and concrete `2 × 2` non-vacuity
witnesses confirming both sides of Theorem 1 are inhabited. -/
theorem drumond_prop5_and_nonvacuity :
    (∀ {d m : ℕ} (hd : 2 ≤ d) (H : Op d d) (A : Fin m → Op d d),
      (∀ k : Fin d × Fin d, IsBlockPositive (prop5Witness hd k)) ∧
      (∀ k : Fin d × Fin d, IsSeparable (prop5State hd k)) ∧
      (∀ k : Fin d × Fin d, (prop5Witness hd k * prop5State hd k).trace = 0) ∧
      (∑ k : Fin d × Fin d, (prop5Witness hd k * gkslGenerator H A (prop5State hd k)).trace =
        (((2 * (((d : ℂ) ^ 2 - 1)))⁻¹)) *
          ∑ α : Fin m, ∑ k : Fin d × Fin d,
            (((prop5Witness hd k * A α - A α * prop5Witness hd k)ᴴ *
              (prop5Witness hd k * A α - A α * prop5Witness hd k)).trace))) ∧
    (∃ Λ : Set.Ici (0 : ℝ) → (Op 2 2 →ₗ[ℂ] Op 2 2),
      (∀ X, Continuous fun t => Λ t X) ∧
      (∀ t, IsCPTP (Λ t)) ∧
      Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id ∧
      NoFiniteTimeDisentanglement Λ) ∧
    (∃ Λ : Set.Ici (0 : ℝ) → (Op 2 2 →ₗ[ℂ] Op 2 2),
      (∀ X, Continuous fun t => Λ t X) ∧
      (∀ t, IsCPTP (Λ t)) ∧
      Λ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = LinearMap.id ∧
      ¬ NoFiniteTimeDisentanglement Λ) := by
  sorry
