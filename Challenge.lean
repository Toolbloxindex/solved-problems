module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Exact Rational Spectrum of Adjacent Maximal-Spin AKLT Projectors and Chen-Li-Zhu Conjecture 1

Challenge interface for Theorem 1 (full exact rational spectrum, multiplicities, rank, kernel
dimension, trace, and strict monotonicity of `P_{12} P_{23} P_{12}`), Conjecture 1 of Chen, Li,
and Zhu (Phys. Rev. A 107, 022616, 2023) with the full-octant `1/4`-threshold characterization,
the Halmos two-bond AKLT spectral gap of `P_{12} + P_{23}`, and the combinatorial trace identity
from [Zenodo DOI 10.5281/zenodo.25056978](https://doi.org/10.5281/zenodo.25056978).
-/

@[expose] public section

namespace AKLT

/-- Positive half-integer spins `S ∈ (1/2) ℤ_{>0}`, parameterized by `n = 2S > 0`. -/
def IsHalfIntPos (S : ℚ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ S = (n : ℚ) / 2

/-- Exact rational eigenvalue formula `λ_k(a, b, c)` of Eq. (4). -/
def lambda (k a b c : ℕ) : ℚ :=
  ((a.choose k * c.choose k : ℕ) : ℚ) / (((a + b).choose k * (b + c).choose k : ℕ) : ℚ)

/-- Spin-`(n/2)` Hilbert space `H_{n/2}` of dimension `n + 1` in the normalized Dicke basis. -/
abbrev SpinSpace (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))

/-- Two-spin tensor-product Hilbert space `H_{m/2} ⊗ H_{n/2}`. -/
abbrev TwoSpinSpace (m n : ℕ) := EuclideanSpace ℂ (Fin (m + 1) × Fin (n + 1))

/-- Three-spin tensor-product Hilbert space `H_{a/2} ⊗ H_{b/2} ⊗ H_{c/2}`. -/
abbrev ThreeSpinSpace (a b c : ℕ) :=
  EuclideanSpace ℂ (Fin (a + 1) × Fin (b + 1) × Fin (c + 1))

/-- Real eigenvalue set of a linear endomorphism `T` on a complex vector space. -/
def realEigenvalues {E : Type*} [AddCommGroup E] [Module ℂ E] (T : Module.End ℂ E) : Set ℝ :=
  {μ : ℝ | T.HasEigenvalue (μ : ℂ)}

/-- Single-site `S_z` in the normalized Dicke basis: `S_z e_r = (n/2 - r) e_r`. -/
noncomputable def spinSz (n : ℕ) : Module.End ℂ (SpinSpace n) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.constr ℂ fun r =>
    (((n : ℂ) / ((2 : ℕ) : ℂ) - (r : ℂ)) • EuclideanSpace.single r (1 : ℂ))

/-- Single-site raising operator `S_+` in the normalized Dicke basis. -/
noncomputable def spinSp (n : ℕ) : Module.End ℂ (SpinSpace n) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.constr ℂ fun r =>
    if _h : 0 < (r : ℕ) then
      ((Real.sqrt ((r : ℝ) * (n - r + 1 : ℝ)) : ℂ) •
        EuclideanSpace.single (⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 1) r.2⟩ : Fin (n + 1)) (1 : ℂ))
    else 0

/-- Single-site lowering operator `S_-` in the normalized Dicke basis. -/
noncomputable def spinSm (n : ℕ) : Module.End ℂ (SpinSpace n) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℂ).toBasis.constr ℂ fun r =>
    if h : (r : ℕ) < n then
      ((Real.sqrt (((r : ℝ) + 1) * (n - r : ℝ)) : ℂ) •
        EuclideanSpace.single (⟨r.1 + 1, Nat.succ_lt_succ h⟩ : Fin (n + 1)) (1 : ℂ))
    else 0

noncomputable def spinSx (n : ℕ) : Module.End ℂ (SpinSpace n) := (((2 : ℕ) : ℂ))⁻¹ • (spinSp n + spinSm n)

noncomputable def spinSy (n : ℕ) : Module.End ℂ (SpinSpace n) :=
  (((2 : ℕ) : ℂ) * Complex.I)⁻¹ • (spinSp n - spinSm n)

/-- Lift an operator on `SpinSpace m` to the left tensor factor of `TwoSpinSpace m n`. -/
noncomputable def liftLeft (m n : ℕ) (A : Module.End ℂ (SpinSpace m)) :
    Module.End ℂ (TwoSpinSpace m n) :=
  (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).toBasis.constr ℂ fun ij =>
    ∑ r : Fin (m + 1), (A (EuclideanSpace.single ij.1 (1 : ℂ))) r •
      EuclideanSpace.single (r, ij.2) (1 : ℂ)

/-- Lift an operator on `SpinSpace n` to the right tensor factor of `TwoSpinSpace m n`. -/
noncomputable def liftRight (m n : ℕ) (B : Module.End ℂ (SpinSpace n)) :
    Module.End ℂ (TwoSpinSpace m n) :=
  (EuclideanSpace.basisFun (Fin (m + 1) × Fin (n + 1)) ℂ).toBasis.constr ℂ fun ij =>
    ∑ s : Fin (n + 1), (B (EuclideanSpace.single ij.2 (1 : ℂ))) s •
      EuclideanSpace.single (ij.1, s) (1 : ℂ)

/-- Two-site total spin Casimir `(S_1 + S_2)^2` on `TwoSpinSpace a b`. -/
noncomputable def twoSpinCasimir (a b : ℕ) : Module.End ℂ (TwoSpinSpace a b) :=
  let sx := liftLeft a b (spinSx a) + liftRight a b (spinSx b)
  let sy := liftLeft a b (spinSy a) + liftRight a b (spinSy b)
  let sz := liftLeft a b (spinSz a) + liftRight a b (spinSz b)
  sx * sx + sy * sy + sz * sz

/-- Manuscript Eq. (1): Maximal-spin projector `P_{S_e}` defined via Casimir Lagrange
    interpolation over all lower total-spin sectors `l = S_e - 1, ..., S_e - min a b`. -/
noncomputable def maxSpinProj (a b : ℕ) : Module.End ℂ (TwoSpinSpace a b) :=
  let Se : ℂ := ((a + b : ℕ) : ℂ) / ((2 : ℕ) : ℂ)
  ((List.range' 1 (min a b)).map fun (k : ℕ) =>
    let l : ℂ := Se - (k : ℂ)
    ((Se * (Se + 1) - l * (l + 1))⁻¹ •
      (twoSpinCasimir a b - (l * (l + 1)) • (1 : Module.End ℂ (TwoSpinSpace a b))))).prod

/-- Lift a two-spin operator on sites `(1, 2)` to `ThreeSpinSpace a b c`. -/
noncomputable def lift12 (a b c : ℕ) (A : Module.End ℂ (TwoSpinSpace a b)) :
    Module.End ℂ (ThreeSpinSpace a b c) :=
  (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.constr ℂ
    fun rst =>
      ∑ pq : Fin (a + 1) × Fin (b + 1),
        (A (EuclideanSpace.single (rst.1, rst.2.1) (1 : ℂ))) pq •
          EuclideanSpace.single (pq.1, pq.2, rst.2.2) (1 : ℂ)

/-- Lift a two-spin operator on sites `(2, 3)` to `ThreeSpinSpace a b c`. -/
noncomputable def lift23 (a b c : ℕ) (B : Module.End ℂ (TwoSpinSpace b c)) :
    Module.End ℂ (ThreeSpinSpace a b c) :=
  (EuclideanSpace.basisFun (Fin (a + 1) × Fin (b + 1) × Fin (c + 1)) ℂ).toBasis.constr ℂ
    fun rst =>
      ∑ pq : Fin (b + 1) × Fin (c + 1),
        (B (EuclideanSpace.single (rst.2.1, rst.2.2) (1 : ℂ))) pq •
          EuclideanSpace.single (rst.1, pq.1, pq.2) (1 : ℂ)

/-- Manuscript Eq. (2): Adjacent maximal-spin projector `P_{12} = P_{S_1 + S_2} ⊗ I_3`. -/
noncomputable def P12 (a b c : ℕ) : Module.End ℂ (ThreeSpinSpace a b c) :=
  lift12 a b c (maxSpinProj a b)

/-- Manuscript Eq. (2): Adjacent maximal-spin projector `P_{23} = I_1 ⊗ P_{S_2 + S_3}`. -/
noncomputable def P23 (a b c : ℕ) : Module.End ℂ (ThreeSpinSpace a b c) :=
  lift23 a b c (maxSpinProj b c)

/-- Two-bond AKLT Hamiltonian `H_{123} = P_{12} + P_{23}`. -/
noncomputable def twoBondHamiltonian (a b c : ℕ) : Module.End ℂ (ThreeSpinSpace a b c) :=
  P12 a b c + P23 a b c

end AKLT

open AKLT

set_option warn.sorry false

/-- Theorem 1(i): Exact full rational spectrum, multiplicities, rank, kernel multiplicity,
and trace of `P_{12} P_{23} P_{12}`. -/
theorem aklt_theorem1_spectrum (a b c : ℕ) (_ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) :
    let T := P12 a b c * P23 a b c * P12 a b c
    let m := min a c
    (∀ k ≤ m,
      lambda k a b c =
        ∏ j ∈ Finset.range k,
          (((a - j : ℕ) * (c - j : ℕ) : ℚ) / (((a + b - j : ℕ) * (b + c - j : ℕ)) : ℚ)) ∧
      0 < lambda k a b c ∧ lambda k a b c ≤ 1 ∧
      Module.finrank ℂ (T.eigenspace ((lambda k a b c : ℝ) : ℂ)) = a + b + c - 2 * k + 1) ∧
    (∀ μ : ℂ, μ ≠ 0 → T.HasEigenvalue μ → ∃ k ≤ m, μ = ((lambda k a b c : ℝ) : ℂ)) ∧
    Module.finrank ℂ (LinearMap.range T) =
      min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) ∧
    Module.finrank ℂ (T.eigenspace 0) =
      (a + 1) * (b + 1) * (c + 1) - min ((a + b + 1) * (c + 1)) ((a + 1) * (b + c + 1)) ∧
    LinearMap.trace ℂ (ThreeSpinSpace a b c) (P12 a b c * P23 a b c) =
      ∑ k ∈ Finset.range (m + 1),
        ((a + b + c - 2 * k + 1 : ℂ) * ((lambda k a b c : ℝ) : ℂ)) ∧
    LinearMap.trace ℂ (ThreeSpinSpace a b c) (P12 a b c * P23 a b c) =
      (((a + b + 1) * (b + c + 1) : ℕ) : ℂ) / ((b + 1 : ℕ) : ℂ) := by sorry

/-- Theorem 1(ii): Strict monotonicity of `lambda_k` and exact closed form for `s^2(P_{12} P_{23})`. -/
theorem aklt_theorem1_strict_mono_and_s2 (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let T := P12 a b c * P23 a b c * P12 a b c
    let m := min a c
    lambda 0 a b c = 1 ∧
    (∀ k < m, lambda (k + 1) a b c < lambda k a b c) ∧
    0 < lambda m a b c ∧
    lambda 1 a b c = ((a * c : ℕ) : ℚ) / (((a + b) * (b + c) : ℕ) : ℚ) ∧
    IsGreatest (realEigenvalues T ∩ Set.Iio 1) (lambda 1 a b c : ℝ) := by sorry

/-- Theorem 1(iii) and Chen-Li-Zhu Conjecture 1 in half-integer spins `S₁, S₂, S₃`, including
the full-octant threshold characterization `(3 S₁ - S₂)(3 S₃ - S₂) ≤ 4 S₂^2`. -/
theorem aklt_chen_li_zhu_conjecture_1
    (S₁ S₂ S₃ : ℚ) (h1 : IsHalfIntPos S₁) (h2 : IsHalfIntPos S₂) (h3 : IsHalfIntPos S₃) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      S₁ = (a : ℚ) / 2 ∧ S₂ = (b : ℚ) / 2 ∧ S₃ = (c : ℚ) / 2 ∧
      let s2 : ℚ := S₁ * S₃ / ((S₁ + S₂) * (S₂ + S₃))
      IsGreatest
        (realEigenvalues (P12 a b c * P23 a b c * P12 a b c) ∩ Set.Iio 1)
        (s2 : ℝ) ∧
      (s2 ≤ 1 / 4 ↔ 3 * S₁ * S₃ ≤ S₂ * (S₁ + S₂ + S₃)) ∧
      (s2 ≤ 1 / 4 ↔ (3 * S₁ - S₂) * (3 * S₃ - S₂) ≤ 4 * S₂ ^ 2) ∧
      (s2 = 1 / 4 ↔ (3 * S₁ - S₂) * (3 * S₃ - S₂) = 4 * S₂ ^ 2) ∧
      (S₁ ≤ S₂ → S₃ ≤ S₂ → s2 ≤ 1 / 4 ∧ (s2 = 1 / 4 ↔ S₁ = S₂ ∧ S₂ = S₃)) := by sorry

/-- Halmos two-bond AKLT spectral gap and exact full spectrum of `H_{123} = P_{12} + P_{23}`. -/
theorem aklt_halmos_two_bond_gap (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let H := twoBondHamiltonian a b c
    let m := min a c
    let gap : ℝ := 1 - Real.sqrt (lambda 1 a b c : ℝ)
    Module.finrank ℂ (LinearMap.ker H) = a * c * (b - 1) ∧
    (H.HasEigenvalue 0 ↔ 2 ≤ b) ∧
    Module.finrank ℂ (H.eigenspace 2) = a + b + c + 1 ∧
    (∀ k ∈ Finset.Icc 1 m,
      Module.finrank ℂ (H.eigenspace ((1 + Real.sqrt (lambda k a b c : ℝ) : ℝ) : ℂ)) =
        a + b + c - 2 * k + 1 ∧
      Module.finrank ℂ (H.eigenspace ((1 - Real.sqrt (lambda k a b c : ℝ) : ℝ) : ℂ)) =
        a + b + c - 2 * k + 1) ∧
    IsLeast (realEigenvalues H ∩ Set.Ioi 0) gap ∧
    (2 ≤ b → IsLeast {μ : ℝ | μ ∈ realEigenvalues H ∧ 0 < μ} gap ∧ (0 : ℝ) ∈ realEigenvalues H) := by
  sorry

/-- Combinatorial trace identity equating the spectral and reduced-trace evaluations of
`Tr(P_{12} P_{23})`. -/
theorem aklt_combinatorial_trace_identity (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∑ k ∈ Finset.range (min a c + 1),
      (((a + b + c - 2 * k + 1 : ℕ) : ℚ) * lambda k a b c) =
    (((a + b + 1) * (b + c + 1) : ℕ) : ℚ) / ((b + 1 : ℕ) : ℚ) := by sorry
