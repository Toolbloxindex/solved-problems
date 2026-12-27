module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-!
# Core Definitions for the Five-Parameter ASEP Bimoment LDU Formalization

This file defines the standing non-degeneracy hypothesis, the rational sequences
`d'`, `e'`, `g`, the infinite triangular factors `LMat`, `UMat`, `LInv`, `UInv`,
the diagonal sequence `DSeq`, the `q`-Pochhammer symbol `qpoch`, the free algebra
`Alg K = FreeAlgebra K Gen`, and the five-parameter ASEP linear functional
predicate `IsASEPFunctional`.

All conventions follow R. Brak and W. Moore, *Bi-orthogonal polynomials and the
five parameter asymmetric simple exclusion process*, arXiv:1902.06373v1 (2019),
verbatim.
-/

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

lemma P_swap (a b c d : K) : P b a d c = P a b c d := by
  unfold P
  ring

/-- Parameter-swap symmetry `(a, c) ↔ (b, d)` preserves `NonDeg`. -/
lemma NonDeg.symm {q a b c d : K} (h : NonDeg q a b c d) : NonDeg q b a d c where
  q_ne_zero := h.q_ne_zero
  denom_ne_zero m hm := by
    have hmul : b * a * d * c = a * b * c * d := by ring
    rw [hmul]
    exact h.denom_ne_zero m hm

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

lemma e'_eq_d'_swap (q a b c d : K) (n : ℕ) : e' q a b c d n = d' q b a d c n := by
  unfold e' d' P
  have hp : b * a * d * c = a * b * c * d := by ring
  rw [hp]
  ring

lemma d'_eq_e'_swap (q a b c d : K) (n : ℕ) : d' q a b c d n = e' q b a d c n := by
  rw [e'_eq_d'_swap]

lemma gInt_swap (q a b c d : K) (n : ℤ) : gInt q a b c d n = gInt q b a d c n := by
  unfold gInt P
  have hp : b * a * d * c = a * b * c * d := by ring
  rw [hp]
  ring

lemma g_swap (q a b c d : K) (n : ℕ) : g q a b c d n = g q b a d c n :=
  gInt_swap q a b c d (n : ℤ)

/-- Automatic boundary vanishing `g_{-1} = 0` from the factor `1 - q^(-1 + 1) = 0`. -/
lemma gInt_neg_one (q a b c d : K) : gInt q a b c d (-1) = 0 := by
  unfold gInt
  norm_num

/-- Infinite unit lower triangular factor `L` defined recursively by Brak-Moore (2019)
Eq. (3.14). -/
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

/-- Infinite unit upper triangular factor `U` defined recursively by Brak-Moore (2019)
Eq. (3.16). -/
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

lemma DSeq_zero (q a b c d : K) : DSeq q a b c d 0 = 1 := by
  simp [DSeq]

lemma DSeq_succ (q a b c d : K) (n : ℕ) :
    DSeq q a b c d (n + 1) = DSeq q a b c d n * g q a b c d n := by
  simp [DSeq, Finset.prod_range_succ]

lemma DSeq_swap (q a b c d : K) (n : ℕ) : DSeq q a b c d n = DSeq q b a d c n := by
  unfold DSeq
  refine Finset.prod_congr rfl fun k _ => g_swap q a b c d k

lemma qpoch_zero (z p : K) : qpoch z p 0 = 1 := by
  simp [qpoch]

lemma qpoch_succ (z p : K) (n : ℕ) :
    qpoch z p (n + 1) = qpoch z p n * (1 - z * p ^ n) := by
  simp [qpoch, Finset.prod_range_succ]

lemma LMat_eq_zero_of_lt (q a b c d : K) : ∀ {i j : ℕ}, i < j → LMat q a b c d i j = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | i + 1, 0, h => by omega
  | i + 1, j + 1, h => by
      have h1 : i < j := by omega
      have h2 : i < j + 1 := by omega
      have h3 : i < j + 2 := by omega
      simp [LMat, LMat_eq_zero_of_lt q a b c d h1, LMat_eq_zero_of_lt q a b c d h2,
        LMat_eq_zero_of_lt q a b c d h3]

lemma LMat_diag (q a b c d : K) : ∀ i : ℕ, LMat q a b c d i i = 1
  | 0 => rfl
  | i + 1 => by
      have h1 : LMat q a b c d i (i + 1) = 0 := LMat_eq_zero_of_lt q a b c d (by omega)
      have h2 : LMat q a b c d i (i + 2) = 0 := LMat_eq_zero_of_lt q a b c d (by omega)
      simp [LMat, LMat_diag q a b c d i, h1, h2]

lemma UMat_eq_LMat_swap (q a b c d : K) :
    ∀ j i : ℕ, UMat q a b c d i j = LMat q b a d c j i
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | j + 1, 0 => by
      simp [UMat, LMat, e'_eq_d'_swap, g_swap, UMat_eq_LMat_swap q a b c d j 0,
        UMat_eq_LMat_swap q a b c d j 1]
  | j + 1, i + 1 => by
      simp [UMat, LMat, e'_eq_d'_swap, g_swap, UMat_eq_LMat_swap q a b c d j i,
        UMat_eq_LMat_swap q a b c d j (i + 1), UMat_eq_LMat_swap q a b c d j (i + 2)]

lemma UMat_eq_zero_of_lt (q a b c d : K) {i j : ℕ} (h : j < i) :
    UMat q a b c d i j = 0 := by
  rw [UMat_eq_LMat_swap]
  exact LMat_eq_zero_of_lt q b a d c h

lemma UMat_diag (q a b c d : K) (j : ℕ) : UMat q a b c d j j = 1 := by
  rw [UMat_eq_LMat_swap]
  exact LMat_diag q b a d c j

lemma LInv_eq_zero_of_lt (q a b c d : K) : ∀ {i j : ℕ}, i < j → LInv q a b c d i j = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | 1, 0, h => by omega
  | 1, j + 1, h => by
      have h1 : 0 < j := by omega
      simp [LInv, LInv_eq_zero_of_lt q a b c d h1]
  | i + 2, 0, h => by omega
  | i + 2, j + 1, h => by
      have h1 : i + 1 < j := by omega
      have h2 : i + 1 < j + 1 := by omega
      have h3 : i < j + 1 := by omega
      simp [LInv, LInv_eq_zero_of_lt q a b c d h1, LInv_eq_zero_of_lt q a b c d h2,
        LInv_eq_zero_of_lt q a b c d h3]

lemma LInv_diag (q a b c d : K) : ∀ i : ℕ, LInv q a b c d i i = 1
  | 0 => rfl
  | 1 => by
      simp [LInv]
  | i + 2 => by
      have h1 : LInv q a b c d (i + 1) (i + 2) = 0 := LInv_eq_zero_of_lt q a b c d (by omega)
      have h2 : LInv q a b c d i (i + 2) = 0 := LInv_eq_zero_of_lt q a b c d (by omega)
      simp [LInv, LInv_diag q a b c d (i + 1), h1, h2]

lemma UInv_eq_LInv_swap (q a b c d : K) :
    ∀ j i : ℕ, UInv q a b c d i j = LInv q b a d c j i
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | 1, 0 => by
      simp [UInv, LInv, e'_eq_d'_swap]
  | 1, i + 1 => by
      simp [UInv, LInv, e'_eq_d'_swap, UInv_eq_LInv_swap q a b c d 0 i]
  | j + 2, 0 => by
      simp [UInv, LInv, e'_eq_d'_swap, g_swap, UInv_eq_LInv_swap q a b c d (j + 1) 0,
        UInv_eq_LInv_swap q a b c d j 0]
  | j + 2, i + 1 => by
      simp [UInv, LInv, e'_eq_d'_swap, g_swap, UInv_eq_LInv_swap q a b c d (j + 1) i,
        UInv_eq_LInv_swap q a b c d (j + 1) (i + 1), UInv_eq_LInv_swap q a b c d j (i + 1)]

lemma UInv_eq_zero_of_lt (q a b c d : K) {i j : ℕ} (h : j < i) :
    UInv q a b c d i j = 0 := by
  rw [UInv_eq_LInv_swap]
  exact LInv_eq_zero_of_lt q b a d c h

lemma UInv_diag (q a b c d : K) (j : ℕ) : UInv q a b c d j j = 1 := by
  rw [UInv_eq_LInv_swap]
  exact LInv_diag q b a d c j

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

/-- The five-parameter ASEP linear functional relations (Brak-Moore 2019, Definition 1,
Eqs. (2.2a)-(2.2c)). -/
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

end BrakMooreASEP
