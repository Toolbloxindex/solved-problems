module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Dyadic integrality of the half-plane percolation kernel and nested-arch Pfaffians

This challenge module specifies the exact half-plane inverse-Kasteleyn kernel `H_inf`
(eq. 5.28 of Akyazi-Zavadski, Berestycki and Chhita, `arXiv:2611.26570v1`), the recursive
Laplace Pfaffian `pfaffian`, and the `2k x 2k` skew-symmetric nested-arch matrix `M_k`
(Lemma 4.3 and eqs. 5.27-5.28), then states Theorem 1 (Conjecture 6.1 and sharpness at
`(20, 12)`), Corollary 2 (Romik's 2013 dyadic rationality conjecture for nested arches `F_k`),
and the Pfaffian-determinant certification with Table 1 controls from
[the manuscript](https://doi.org/10.5281/zenodo.24988005).
-/

@[expose] public section

set_option warn.sorry false

open Finset Matrix

namespace BerestyckiRomik

/-- Computable product of consecutive integers `∏_{k = lo}^{hi} k` over `ℚ` (empty product = 1). -/
def intProd (lo hi : ℤ) : ℚ :=
  ∏ i ∈ Finset.range (hi - lo + 1).toNat, ((lo + (i : ℤ) : ℤ) : ℚ)

/-- Polynomial `X_1(a, j)` from eq. (5.3) of `arXiv:2611.26570v1`. -/
def X1 (a j : ℚ) : ℚ :=
  -12 * a ^ 3 - 6 * a ^ 2 * (4 * j - 3) - 2 * a * (12 * j ^ 2 - 10 * j - 1) -
    2 * (3 * j + 2) * (2 * j - 1) * (j - 1)

/-- Verbatim half-plane inverse-Kasteleyn kernel `H_∞(a, b)` for `a > b ≥ 1`,
eq. (5.28) of `arXiv:2611.26570v1`. -/
def H_inf_gt (a b : ℕ) : ℚ :=
  let Q : ℚ :=
    (-1 : ℚ) ^ (a - 1) * ((3 * (a : ℚ) - 1) * (3 * (b : ℚ) - 1) * ((a : ℚ) - b)) /
      (2 * ((a + b).factorial : ℚ)) * ((4 : ℚ) ^ (a - 1))⁻¹
  let lead : ℚ := ((a : ℚ) + 1) * intProd ((a : ℤ) - 2 * b + 2) (2 * a - b - 2)
  let sumPart : ℚ :=
    ∑ j ∈ Finset.Icc 1 (b - 1),
      (-1 : ℚ) ^ (j + 1) * (catalan (a - 1) : ℚ) * (j : ℚ) *
        ((2 * a - b - 2).factorial : ℚ) * ((a + j - 2).factorial : ℚ) * ((2 * j).factorial : ℚ) /
        (4 * ((j + 1).factorial : ℚ) * ((2 * a - j - 2).factorial : ℚ) * (j.factorial : ℚ) *
          (2 * (j : ℚ) - 1)) *
        (X1 a j / 4) * ((4 : ℚ) ^ (j - 1))⁻¹ *
        intProd ((a : ℤ) - 2 * b + 2) ((a : ℤ) - 2 * j - 1)
  Q * (lead + sumPart)

/-- Antisymmetric half-plane kernel `H_∞(a, b)` for all `a, b : ℕ`. -/
def H_inf (a b : ℕ) : ℚ :=
  if b < a then H_inf_gt a b
  else if a < b then -H_inf_gt b a
  else 0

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

/-- Support of the Lemma 4.3 weights for row/column block `(r, ε)`. -/
def archSupport (r : ℕ) (eps : Bool) : Finset ℕ :=
  if eps then Finset.Icc (r + 2) (2 * r + 2) else Finset.Icc 1 (2 * r + 2)

/-- Integer boundary weights `x(r, ε, c)` from Lemma 4.3 of `arXiv:2611.26570v1`. -/
def archWeight (r : ℕ) (eps : Bool) (c : ℕ) : ℕ :=
  if eps then
    Nat.choose (c - 1) (2 * r + 2 - c)
  else
    ∑ i ∈ Finset.range (min c (2 * r + 2 - c) + 1), Nat.choose c i

/-- Auxiliary half-plane limit term from eq. (5.27) of `arXiv:2611.26570v1`. -/
def edgeLimitTerm (c : ℕ) : ℚ :=
  (-1 : ℚ) ^ c * (3 * (c : ℚ) - 1) * (catalan (c - 1) : ℚ) / (2 : ℚ) ^ (2 * c - 1)

/-- Auxiliary boundary edge weight `edgeWeightInf r ε` from Lemma 4.3 + eq. (5.27). -/
def edgeWeightInf (r : ℕ) (eps : Bool) : ℚ :=
  ∑ c ∈ archSupport r eps, (archWeight r eps c : ℚ) * edgeLimitTerm c

/-- Double kernel sum `∑_{a, b} x(r, ε₁, a) x(s, ε₂, b) H_∞(a, b)`. -/
def kernelSum (r s : ℕ) (e1 e2 : Bool) : ℚ :=
  ∑ a ∈ archSupport r e1, ∑ b ∈ archSupport s e2,
    (archWeight r e1 a : ℚ) * (archWeight s e2 b : ℚ) * H_inf a b

/-- Verbatim matrix entry of `M_k` indexed by `(r, ε₁)` and `(s, ε₂)`. -/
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
of `k` nested arches. -/
def M_k (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ :=
  Matrix.of fun i j =>
    M_entry (i.val / 2) (j.val / 2) (i.val % 2 == 0) (j.val % 2 == 0)

/-- Half-plane nested-arch probability `ℙ_ℍ(F_k) = Pf(M_k)`. -/
def P_H_Fk (k : ℕ) : ℚ :=
  pfaffian k (M_k k)

end BerestyckiRomik

open BerestyckiRomik

/-- Theorem 1 (Akyazi-Zavadski-Berestycki-Chhita Conjecture 6.1): for all integers
`1 ≤ c₂ < c₁`, the scaled half-plane inverse-Kasteleyn kernel `2^{2c₁ + 2c₂ - 2} H_∞(c₁, c₂)`
is an integer. -/
theorem berestycki_romik_conjecture_6_1 (c₁ c₂ : ℕ) (hc₂ : 1 ≤ c₂) (hlt : c₂ < c₁) :
    ∃ m : ℤ, (2 : ℚ) ^ (2 * c₁ + 2 * c₂ - 2) * H_inf c₁ c₂ = (m : ℚ) := by
  sorry

/-- Sharpness of Theorem 1 at `(20, 12)`: the exact scaled entry is the odd integer
`146600678376026875`, so `2^{61} H_∞(20, 12) ∉ ℤ` and no uniform exponent reduction `δ ≥ 1`
holds over all `1 ≤ c₂ < c₁`. -/
theorem berestycki_romik_conjecture_6_1_sharp :
    (2 : ℚ) ^ (2 * 20 + 2 * 12 - 2) * H_inf 20 12 = 146600678376026875 ∧
    (¬ ∃ m : ℤ, (2 : ℚ) ^ (2 * 20 + 2 * 12 - 3) * H_inf 20 12 = (m : ℚ)) ∧
    (¬ ∃ δ : ℕ, 1 ≤ δ ∧
      ∀ c₁ c₂ : ℕ, 1 ≤ c₂ → c₂ < c₁ →
        ∃ m : ℤ, (2 : ℚ) ^ (2 * c₁ + 2 * c₂ - 2 - δ) * H_inf c₁ c₂ = (m : ℚ)) := by
  sorry

/-- Corollary 2 (Romik's 2013 dyadic rationality conjecture for `k` nested arches `F_k`):
for every `k : ℕ`, `2^{4k^2 + 2k} ℙ_ℍ(F_k) ∈ ℤ`. -/
theorem berestycki_romik_nested_arch_dyadic (k : ℕ) :
    ∃ m : ℤ, (2 : ℚ) ^ (4 * k ^ 2 + 2 * k) * P_H_Fk k = (m : ℚ) := by
  sorry

/-- Certification of `P_H_Fk` against Mathlib's `Matrix.det` (skew-symmetry of `M_k` and
`(P_H_Fk k)^2 = det(M_k)` for all `k : ℕ`), together with the exact Table 1 controls
`ℙ_ℍ(F_1) = 3/8` and `ℙ_ℍ(F_2) = 59/1024`. -/
theorem berestycki_romik_pfaffian_cert_and_controls :
    (∀ k : ℕ, (M_k k)ᵀ = -(M_k k) ∧ (P_H_Fk k) ^ 2 = (M_k k).det) ∧
    P_H_Fk 1 = 3 / 8 ∧
    P_H_Fk 2 = 59 / 1024 := by
  sorry
