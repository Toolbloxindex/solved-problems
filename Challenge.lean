module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic

/-!
# Unconditional LDU decomposition of the five-parameter ASEP bimoment matrix

This module states Theorem 1, LDU uniqueness, Corollary 1(a) explicit two-sided inverses,
the Remark 4.2 correction and discrepancy for Eq. (3.26), and the generic and three-parameter
specializations from [the manuscript](https://doi.org/10.5281/zenodo.25065813), unconditionally
resolving Conjecture 1 of Brak and Moore (`arXiv:1902.06373v1`).
-/

set_option warn.sorry false

@[expose] public section

namespace BrakMooreASEP

section FieldDefs

variable {K : Type*} [Field K]

/-- Standing non-degeneracy hypothesis: `q ≠ 0` and `1 - a * b * c * d * q^m ≠ 0`
for every integer `m ≥ -2`. -/
structure NonDeg (q a b c d : K) : Prop where
  q_ne_zero : q ≠ 0
  denom_ne_zero : ∀ m : ℤ, -2 ≤ m → 1 - a * b * c * d * q ^ m ≠ 0

/-- Parameter product `P = a * b * c * d`. -/
def P (a b c d : K) : K := a * b * c * d

/-- Rational sequence `d'_n` (Brak-Moore 2019, Eq. (1.17b) / (3.15)). -/
def d' (q a b c d : K) (n : ℕ) : K :=
  let p := P a b c d
  q ^ ((n : ℤ) - 1) / ((1 - p * q ^ (2 * (n : ℤ) - 2)) * (1 - p * q ^ (2 * (n : ℤ)))) *
    (b * d * (a + c) + (b + d) * q - p * (b + d) * q ^ ((n : ℤ) - 1)
      - (b * d * (a + c) + p * (b + d)) * q ^ (n : ℕ)
      - b * d * (a + c) * q ^ (n + 1)
      + a * b ^ 2 * c * d ^ 2 * (a + c) * q ^ (2 * (n : ℤ) - 1)
      + p * (b + d) * q ^ (2 * n))

/-- Rational sequence `e'_n` (Brak-Moore 2019, Eq. (1.17c) / (3.15)). -/
def e' (q a b c d : K) (n : ℕ) : K :=
  let p := P a b c d
  q ^ ((n : ℤ) - 1) / ((1 - p * q ^ (2 * (n : ℤ) - 2)) * (1 - p * q ^ (2 * (n : ℤ)))) *
    (a * c * (b + d) + (a + c) * q - p * (a + c) * q ^ ((n : ℤ) - 1)
      - (a * c * (b + d) + p * (a + c)) * q ^ (n : ℕ)
      - a * c * (b + d) * q ^ (n + 1)
      + a ^ 2 * b * c ^ 2 * d * (b + d) * q ^ (2 * (n : ℤ) - 1)
      + p * (a + c) * q ^ (2 * n))

/-- Integer-indexed rational sequence `gInt n` (Brak-Moore 2019, Eq. (3.15)). -/
def gInt (q a b c d : K) (n : ℤ) : K :=
  let p := P a b c d
  ((1 - p * q ^ (n - 1)) * (1 - q ^ (n + 1)) * (1 - a * b * q ^ n) *
    (1 - b * c * q ^ n) * (1 - a * d * q ^ n) * (1 - c * d * q ^ n)) /
  ((1 - p * q ^ (2 * n - 1)) * (1 - p * q ^ (2 * n)) ^ 2 * (1 - p * q ^ (2 * n + 1)))

/-- Natural-indexed rational sequence `g_n` (Brak-Moore 2019, Eq. (3.15)). -/
def g (q a b c d : K) (n : ℕ) : K := gInt q a b c d (n : ℤ)

/-- Infinite unit lower triangular factor `L` (Brak-Moore 2019, Eq. (3.14)). -/
def LMat (q a b c d : K) : ℕ → ℕ → K
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | i + 1, 0 =>
      d' q a b c d 0 * LMat q a b c d i 0
        - b * d * q ^ (0 : ℕ) * g q a b c d 0 * LMat q a b c d i 1
  | i + 1, j + 1 =>
      LMat q a b c d i j
        + d' q a b c d (j + 1) * LMat q a b c d i (j + 1)
        - b * d * q ^ (j + 1) * g q a b c d (j + 1) * LMat q a b c d i (j + 2)

/-- Infinite unit upper triangular factor `U` (Brak-Moore 2019, Eq. (3.16)). -/
def UMat (q a b c d : K) : ℕ → ℕ → K
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, j + 1 =>
      e' q a b c d 0 * UMat q a b c d 0 j
        - a * c * q ^ (0 : ℕ) * g q a b c d 0 * UMat q a b c d 1 j
  | i + 1, j + 1 =>
      UMat q a b c d i j
        + e' q a b c d (i + 1) * UMat q a b c d (i + 1) j
        - a * c * q ^ (i + 1) * g q a b c d (i + 1) * UMat q a b c d (i + 2) j

/-- Explicit unit lower triangular inverse `L⁻¹` (Brak-Moore 2019, Eq. (3.17)). -/
def LInv (q a b c d : K) : ℕ → ℕ → K
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | 1, 0 => -d' q a b c d 0 * LInv q a b c d 0 0
  | 1, j + 1 => LInv q a b c d 0 j - d' q a b c d 0 * LInv q a b c d 0 (j + 1)
  | i + 2, 0 =>
      -d' q a b c d (i + 1) * LInv q a b c d (i + 1) 0
        + b * d * q ^ i * g q a b c d i * LInv q a b c d i 0
  | i + 2, j + 1 =>
      LInv q a b c d (i + 1) j
        - d' q a b c d (i + 1) * LInv q a b c d (i + 1) (j + 1)
        + b * d * q ^ i * g q a b c d i * LInv q a b c d i (j + 1)

/-- Explicit unit upper triangular inverse `U⁻¹` (Brak-Moore 2019, Eq. (3.18)). -/
def UInv (q a b c d : K) : ℕ → ℕ → K
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, 1 => -e' q a b c d 0 * UInv q a b c d 0 0
  | i + 1, 1 => UInv q a b c d i 0 - e' q a b c d 0 * UInv q a b c d (i + 1) 0
  | 0, j + 2 =>
      -e' q a b c d (j + 1) * UInv q a b c d 0 (j + 1)
        + a * c * q ^ j * g q a b c d j * UInv q a b c d 0 j
  | i + 1, j + 2 =>
      UInv q a b c d i (j + 1)
        - e' q a b c d (j + 1) * UInv q a b c d (i + 1) (j + 1)
        + a * c * q ^ j * g q a b c d j * UInv q a b c d (i + 1) j

/-- Diagonal factor `D_n = ∏_{k=0}^{n-1} g_k` (Brak-Moore 2019, Eq. (3.24)). -/
def DSeq (q a b c d : K) (n : ℕ) : K :=
  ∏ k ∈ Finset.range n, g q a b c d k

/-- Standard `q`-shifted factorial `(z; p)_n = ∏_{k=0}^{n-1} (1 - z * p^k)`. -/
def qpoch (z p : K) (n : ℕ) : K :=
  ∏ k ∈ Finset.range n, (1 - z * p ^ k)

end FieldDefs

section FreeAlgebraDefs

/-- Generators `d` and `e` of the free associative ASEP algebra `K⟨d, e⟩`. -/
inductive Gen : Type
  | d
  | e
  deriving DecidableEq

/-- The free associative unital `K`-algebra `K⟨d, e⟩`. -/
abbrev Alg (K : Type*) [CommSemiring K] := FreeAlgebra K Gen

/-- Generator `d` in `K⟨d, e⟩`. -/
noncomputable def genD (K : Type*) [CommSemiring K] : Alg K := FreeAlgebra.ι K Gen.d

/-- Generator `e` in `K⟨d, e⟩`. -/
noncomputable def genE (K : Type*) [CommSemiring K] : Alg K := FreeAlgebra.ι K Gen.e

/-- The five-parameter ASEP linear functional relations (Brak-Moore 2019, Definition 1). -/
structure IsASEPFunctional {K : Type*} [Field K] (q a b c d : K)
    (L : Alg K →ₗ[K] K) : Prop where
  map_one : L 1 = 1
  bulk : ∀ u v : Alg K,
    L (u * (genD K * genE K - q • (genE K * genD K) - (1 - q) • (1 : Alg K)) * v) = 0
  right_bdry : ∀ u : Alg K,
    L (u * (genD K + (b * d) • genE K - (b + d) • (1 : Alg K))) = 0
  left_bdry : ∀ v : Alg K,
    L ((genE K + (a * c) • genD K - (a + c) • (1 : Alg K)) * v) = 0

end FreeAlgebraDefs

section OperatorsAndSubmatrices

variable {K : Type*} [Field K]

/-- Column `k` of the tridiagonal operator `sd` acting on `ℕ →₀ K`. -/
noncomputable def sdCol (q a b c d : K) : ℕ → (ℕ →₀ K)
  | 0 =>
      Finsupp.single 0 (d' q a b c d 0)
        + Finsupp.single 1 (-b * d * q ^ (0 : ℕ) * g q a b c d 0)
  | k + 1 =>
      Finsupp.single k 1
        + Finsupp.single (k + 1) (d' q a b c d (k + 1))
        + Finsupp.single (k + 2) (-b * d * q ^ (k + 1) * g q a b c d (k + 1))

/-- Column `k` of the tridiagonal operator `se` acting on `ℕ →₀ K`. -/
noncomputable def seCol (q a b c d : K) : ℕ → (ℕ →₀ K)
  | 0 =>
      Finsupp.single 0 (e' q a b c d 0)
        + Finsupp.single 1 (g q a b c d 0)
  | k + 1 =>
      Finsupp.single k (-a * c * q ^ k)
        + Finsupp.single (k + 1) (e' q a b c d (k + 1))
        + Finsupp.single (k + 2) (g q a b c d (k + 1))

/-- Square-root-free tridiagonal operator `sd ∈ End_K (ℕ →₀ K)`. -/
noncomputable def sd (q a b c d : K) : Module.End K (ℕ →₀ K) :=
  Finsupp.lsum K (fun k => LinearMap.toSpanSingleton K (ℕ →₀ K) (sdCol q a b c d k))

/-- Square-root-free tridiagonal operator `se ∈ End_K (ℕ →₀ K)`. -/
noncomputable def se (q a b c d : K) : Module.End K (ℕ →₀ K) :=
  Finsupp.lsum K (fun k => LinearMap.toSpanSingleton K (ℕ →₀ K) (seCol q a b c d k))

/-- Algebra homomorphism `K⟨d, e⟩ →ₐ[K] End_K(ℕ →₀ K)` sending `d ↦ sd`, `e ↦ se`. -/
noncomputable def evalOp (q a b c d : K) : Alg K →ₐ[K] Module.End K (ℕ →₀ K) :=
  FreeAlgebra.lift K (fun gen => match gen with
    | Gen.d => sd q a b c d
    | Gen.e => se q a b c d)

/-- Leading `(n + 1) × (n + 1)` principal submatrix `B^{(n)}` of the bimoment matrix. -/
noncomputable def BSub (L : Alg K →ₗ[K] K) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => L (genD K ^ i.val * genE K ^ j.val)

/-- Leading `(n + 1) × (n + 1)` principal submatrix `L^{(n)}` of the lower factor `L`. -/
def LSub (q a b c d : K) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => LMat q a b c d i.val j.val

/-- Leading `(n + 1) × (n + 1)` principal submatrix `D^{(n)}` of the diagonal factor `D`. -/
def DSub (q a b c d : K) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.diagonal fun k => DSeq q a b c d k.val

/-- Leading `(n + 1) × (n + 1)` principal submatrix `U^{(n)}` of the upper factor `U`. -/
def USub (q a b c d : K) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => UMat q a b c d i.val j.val

/-- Leading `(n + 1) × (n + 1)` principal submatrix `(L⁻¹)^{(n)}`. -/
def LInvSub (q a b c d : K) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => LInv q a b c d i.val j.val

/-- Leading `(n + 1) × (n + 1)` principal submatrix `(U⁻¹)^{(n)}`. -/
def UInvSub (q a b c d : K) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => UInv q a b c d i.val j.val

/-- The `(n, m)` entry of `L⁻¹ B`, computed as the finite sum
`∑_{k=0}^n (L⁻¹)_{n,k} B_{k,m}`. -/
noncomputable def LBEntry (q a b c d : K) (L : Alg K →ₗ[K] K) (n m : ℕ) : K :=
  ∑ k ∈ Finset.range (n + 1), LInv q a b c d n k * L (genD K ^ k * genE K ^ m)

/-- Right-hand side of printed Eq. (3.26) in Brak-Moore (2019), containing the spurious
factor `g_m` on the third term. -/
noncomputable def eq326PrintedRHS (q a b c d : K) (L : Alg K →ₗ[K] K) (r m : ℕ) : K :=
  (if m = 0 then 0 else (1 - q ^ m) * LBEntry q a b c d L (r + 1) (m - 1))
    + ((b + d) * q ^ m - d' q a b c d (r + 1)) * LBEntry q a b c d L (r + 1) m
    - b * d * q ^ m * g q a b c d m * LBEntry q a b c d L (r + 1) (m + 1)
    + b * d * q ^ r * g q a b c d r * LBEntry q a b c d L r m

/-- Generic rational function field `ℚ(q, a, b, c, d)`. -/
abbrev GenericField := FractionRing (MvPolynomial (Fin 5) ℚ)

/-- Coordinate parameters `(q, a, b, c, d)` in `ℚ(q, a, b, c, d)` indexed by `Fin 5`. -/
noncomputable def genParam (i : Fin 5) : GenericField :=
  algebraMap (MvPolynomial (Fin 5) ℚ) GenericField (MvPolynomial.X i)

end OperatorsAndSubmatrices

end BrakMooreASEP

open BrakMooreASEP

/-- Theorem 1 (Unconditional Resolution of Brak-Moore Conjecture 1): under `NonDeg q a b c d`
over an arbitrary field `K`, establishes unique existence and operator realization of the ASEP
linear functional `L`, entrywise and leading-submatrix LDU decomposition `B = L D U`, and the
Askey-Wilson `q`-Pochhammer determinant formula. -/
theorem brak_moore_conjecture_one
    {K : Type*} [Field K] {q a b c d : K} (hnd : NonDeg q a b c d) :
    (∃! L : Alg K →ₗ[K] K, IsASEPFunctional q a b c d L) ∧
    (∀ L : Alg K →ₗ[K] K, IsASEPFunctional q a b c d L →
      ∀ w : Alg K, L w = (evalOp q a b c d w (Finsupp.single 0 1)) 0) ∧
    (∀ L : Alg K →ₗ[K] K, IsASEPFunctional q a b c d L →
      (∀ i j : ℕ,
        L (genD K ^ i * genE K ^ j) =
          ∑ k ∈ Finset.range (min i j + 1),
            LMat q a b c d i k * DSeq q a b c d k * UMat q a b c d k j) ∧
      (∀ n : ℕ,
        BSub L n = LSub q a b c d n * DSub q a b c d n * USub q a b c d n)) ∧
    (∀ L : Alg K →ₗ[K] K, IsASEPFunctional q a b c d L →
      ∀ n : ℕ,
        (BSub L n).det = ∏ k ∈ Finset.range (n + 1), DSeq q a b c d k ∧
        (BSub L n).det =
          ∏ i ∈ Finset.Icc 1 n,
            (qpoch (P a b c d / q) q i * qpoch q q i * qpoch (a * b) q i *
              qpoch (b * c) q i * qpoch (a * d) q i * qpoch (c * d) q i) /
            (qpoch (P a b c d / q) (q ^ 2) i * qpoch (P a b c d) (q ^ 2) i *
              qpoch (P a b c d) (q ^ 2) i * qpoch (P a b c d * q) (q ^ 2) i)) := by
  sorry

/-- Uniqueness of the unit-triangular LDU decomposition whenever `g_k ≠ 0` for all `k`. -/
theorem brak_moore_ldu_unique {K : Type*} [Field K] {q a b c d : K} (hnd : NonDeg q a b c d)
    (hg : ∀ k : ℕ, g q a b c d k ≠ 0)
    {L : Alg K →ₗ[K] K} (hL : IsASEPFunctional q a b c d L)
    (L' U' : ℕ → ℕ → K) (D' : ℕ → K)
    (hL'_lt : ∀ i j, i < j → L' i j = 0) (hL'_diag : ∀ i, L' i i = 1)
    (hU'_lt : ∀ i j, j < i → U' i j = 0) (hU'_diag : ∀ j, U' j j = 1)
    (hfac : ∀ i j : ℕ, L (genD K ^ i * genE K ^ j) =
      ∑ k ∈ Finset.range (min i j + 1), L' i k * D' k * U' k j) :
    L' = LMat q a b c d ∧ D' = DSeq q a b c d ∧ U' = UMat q a b c d := by
  sorry

/-- Corollary 1(a): Unconditional invertibility and explicit two-sided inverses `LInvSub`,
`UInvSub` on every leading principal submatrix under `NonDeg`. -/
theorem brak_moore_explicit_inverses {K : Type*} [Field K] {q a b c d : K}
    (hnd : NonDeg q a b c d) (n : ℕ) :
    IsUnit (LSub q a b c d n) ∧ IsUnit (USub q a b c d n) ∧
    LSub q a b c d n * LInvSub q a b c d n = 1 ∧
    LInvSub q a b c d n * LSub q a b c d n = 1 ∧
    USub q a b c d n * UInvSub q a b c d n = 1 ∧
    UInvSub q a b c d n * USub q a b c d n = 1 := by
  sorry

/-- Remark 4.2: Exact corrected `(L⁻¹ B)_{r+2, m}` recursion and exact printed Eq. (3.26)
discrepancy `-b * d * q^m * (1 - g_m) * D_{m+1}`. -/
theorem brak_moore_eq326_correction_and_discrepancy {K : Type*} [Field K] {q a b c d : K}
    (hnd : NonDeg q a b c d) {L : Alg K →ₗ[K] K} (hL : IsASEPFunctional q a b c d L) :
    (∀ r m : ℕ,
      LBEntry q a b c d L (r + 2) m =
        (if m = 0 then 0 else (1 - q ^ m) * LBEntry q a b c d L (r + 1) (m - 1))
          + ((b + d) * q ^ m - d' q a b c d (r + 1)) * LBEntry q a b c d L (r + 1) m
          - b * d * q ^ m * LBEntry q a b c d L (r + 1) (m + 1)
          + b * d * q ^ r * g q a b c d r * LBEntry q a b c d L r m) ∧
    (∀ m : ℕ,
      LBEntry q a b c d L (m + 2) m - eq326PrintedRHS q a b c d L m m =
        -b * d * q ^ m * (1 - g q a b c d m) * DSeq q a b c d (m + 1)) := by
  sorry

/-- Generic five-parameter non-vacuity over `ℚ(q, a, b, c, d)` and three-parameter ASEP
determinant collapse (`c = d = 0`, Brak-Moore 2015) over any field `K`. -/
theorem brak_moore_generic_and_three_param {K : Type*} [Field K] :
    (∃! L : Alg GenericField →ₗ[GenericField] GenericField,
      IsASEPFunctional (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) L ∧
      ∀ n : ℕ,
        BSub L n =
          LSub (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) n *
          DSub (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) n *
          USub (genParam 0) (genParam 1) (genParam 2) (genParam 3) (genParam 4) n) ∧
    (∀ {q a b : K} (_hq : q ≠ 0) {L : Alg K →ₗ[K] K} (_hL : IsASEPFunctional q a b 0 0 L)
      (n : ℕ),
      (BSub L n).det = ∏ i ∈ Finset.Icc 1 n, qpoch q q i * qpoch (a * b) q i) := by
  sorry
