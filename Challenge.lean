module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Gog and Magog pentagon counts agree for every parameter triple in Gangl's Conjecture 6.6

This challenge module states the main theorems of
[the manuscript](https://doi.org/10.5281/zenodo.25048649):
1. Theorem 1.1 in Gangl's original `(n, l, r)` coordinates (Conjecture 6.6) and in width
   `(n, k, l)` coordinates: the number of `(n, k, l + 1)`-Gog pentagons equals the number of
   `(n, k, n + k - 2 - l)`-Magog pentagons across the entire admissible domain.
2. Theorem 1.2: the deformed determinant identity `Δ * H_f = D_f * H_0` in `ℤ[x_1, ..., x_k]`.
3. Zeilberger Sublemma 1.5 and the polynomial bridge `Φ_k * H_f = D_f * 𝒜(V)`.
4. Concrete non-vacuity control at `(n, k, l) = (3, 1, 1)` where both pentagon counts equal `3`.
-/

@[expose] public section

namespace BehrendGogMagog

open MvPolynomial

/-- Gangl's original admissible domain for Conjecture 6.6 (eq. (1.1) of paper.tex). -/
def OrigDomain (n : ℕ) (l r : ℤ) : Prop :=
  1 ≤ l ∧ l ≤ (n : ℤ) - 2 ∧ (n : ℤ) - 2 < r ∧ r ≤ 2 * (n : ℤ) - 3 ∧
  l + r < 2 * (n : ℤ) - 2 ∧ r - l > (n : ℤ) - 3

/-- Width-coordinate admissible domain (eq. (1.2) of paper.tex). -/
def WidthDomain (n k l : ℕ) : Prop :=
  1 ≤ l ∧ l ≤ k ∧ k + l + 1 ≤ n

/-- Cutoff vector `f = (f_1, ..., f_k)` in 0-based coordinates `i : Fin k` (eq. (2.1)). -/
def cutoffVec (k l : ℕ) (i : Fin k) : ℕ :=
  if i.val + 1 ≤ k - l then 0 else i.val + l + 2 - k

/-- Valid cells `(i, j)` of an `(n, k)`-Gog trapezoid in 0-based indices (`i + j < n`). -/
abbrev GogCell (n k : ℕ) := { p : Fin n × Fin k // p.1.val + p.2.val < n }

/-- Helper constructor for `GogCell n k` from natural numbers. -/
abbrev mkGogCell {n k : ℕ} (i j : ℕ) (hi : i < n) (hj : j < k) (hij : i + j < n) : GogCell n k :=
  ⟨(⟨i, hi⟩, ⟨j, hj⟩), hij⟩

/-- An `(n, k)`-Gog trapezoid (Gangl Def. 6.1, paper.tex Section 1).
Rows are strictly increasing, columns and lower-left-to-upper-right diagonals are weakly
increasing, entries lie in `1..n`, and the rightmost column obeys `g_{i,k} <= i + k - 1`. -/
@[ext]
structure GogTrapezoid (n k : ℕ) where
  entry : GogCell n k → ℕ
  pos : ∀ c, 1 ≤ entry c
  le_n : ∀ c, entry c ≤ n
  row_lt : ∀ (i j : ℕ) (hi : i < n) (hj1 : j + 1 < k) (h1 : i + j < n) (h2 : i + (j + 1) < n),
    entry (mkGogCell i j hi (Nat.lt_of_succ_lt hj1) h1) < entry (mkGogCell i (j + 1) hi hj1 h2)
  col_le : ∀ (i j : ℕ) (hi1 : i + 1 < n) (hj : j < k) (h1 : i + j < n) (h2 : (i + 1) + j < n),
    entry (mkGogCell i j (Nat.lt_of_succ_lt hi1) hj h1) ≤ entry (mkGogCell (i + 1) j hi1 hj h2)
  diag_le : ∀ (i j : ℕ) (hi1 : i + 1 < n) (hj1 : j + 1 < k) (h1 : (i + 1) + j < n) (h2 : i + (j + 1) < n),
    entry (mkGogCell (i + 1) j hi1 (Nat.lt_of_succ_lt hj1) h1) ≤ entry (mkGogCell i (j + 1) (Nat.lt_of_succ_lt hi1) hj1 h2)
  right_cap : ∀ (i : ℕ) (hi : i < n) (hk : 0 < k) (h : i + (k - 1) < n),
    entry (mkGogCell i (k - 1) hi (Nat.sub_lt hk Nat.one_pos) h) ≤ i + k

/-- An `(n, k, L)`-Gog pentagon (Gangl Def. 6.5): an `(n, k)`-Gog trapezoid satisfying
`g_{i, j} = j` for every retained cell with `i + j <= L + 1` (0-based: `i + j + 1 <= L`). -/
abbrev GogPentagon (n k L : ℕ) :=
  { g : GogTrapezoid n k // ∀ c : GogCell n k, c.1.1.val + c.1.2.val + 1 ≤ L → g.entry c = c.1.2.val + 1 }

/-- Retained cells of an `(n, k, d)`-Magog pentagon (Gangl Def. 2.6):
`i + c < n` and `n + i <= c + d`. -/
abbrev MagogPentagonCell (n k d : ℕ) :=
  { p : Fin k × Fin n // p.1.val + p.2.val < n ∧ n + p.1.val ≤ p.2.val + d }

/-- Helper constructor for `MagogPentagonCell n k d`. -/
abbrev mkMagogPentagonCell {n k d : ℕ} (i c : ℕ) (hi : i < k) (hc : c < n)
    (hic : i + c < n) (hd : n + i ≤ c + d) : MagogPentagonCell n k d :=
  ⟨(⟨i, hi⟩, ⟨c, hc⟩), hic, hd⟩

/-- An `(n, k, d)`-Magog pentagon (Gangl Def. 2.6, paper.tex Section 1). -/
@[ext]
structure MagogPentagon (n k d : ℕ) where
  entry : MagogPentagonCell n k d → ℕ
  pos : ∀ p, 1 ≤ entry p
  row_le : ∀ (i c : ℕ) (hi : i < k) (hc1 : c + 1 < n)
    (h1 : i + c < n) (hd1 : n + i ≤ c + d)
    (h2 : i + (c + 1) < n) (hd2 : n + i ≤ (c + 1) + d),
    entry (mkMagogPentagonCell i c hi (Nat.lt_of_succ_lt hc1) h1 hd1) ≤
    entry (mkMagogPentagonCell i (c + 1) hi hc1 h2 hd2)
  col_ge : ∀ (i c : ℕ) (hi1 : i + 1 < k) (hc : c < n)
    (h1 : i + c < n) (hd1 : n + i ≤ c + d)
    (h2 : (i + 1) + c < n) (hd2 : n + (i + 1) ≤ c + d),
    entry (mkMagogPentagonCell (i + 1) c hi1 hc h2 hd2) ≤
    entry (mkMagogPentagonCell i c (Nat.lt_of_succ_lt hi1) hc h1 hd1)
  top_le : ∀ (hk : 0 < k) (c : ℕ) (hc : c < n) (hd : n + 0 ≤ c + d),
    entry (mkMagogPentagonCell 0 c hk hc (Eq.mpr (congrArg (· < n) (Nat.zero_add c)) hc) hd) ≤ c + 1

/-- Elements of the hyperoctahedral group `W(B_k) = S_k ⋉ {0, 1}^k`. -/
abbrev WB (k : ℕ) := Equiv.Perm (Fin k) × (Fin k → Bool)

/-- Number of reflected coordinates in `ε : Fin k → Bool`. -/
def flipCount {k : ℕ} (ε : Fin k → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => ε i = true)).card

/-- Sign character of `W(B_k)`: `sgn(π) * (-1)^{∑ ε_i}`. -/
def wbSign {k : ℕ} (g : WB k) : ℤ :=
  (Equiv.Perm.sign g.1 : ℤ) * (-1 : ℤ) ^ (flipCount g.2)

/-- Reflection helper: `x^{(0)} = x`, `x^{(1)} = 1 - x`. -/
def flipExpr {R : Type*} [Ring R] (b : Bool) (x : R) : R :=
  if b then 1 - x else x

/-- Algebra endomorphism on `MvPolynomial (Fin k) R` given by `g = (π, ε) ∈ W(B_k)`:
sends `X i ↦ X (π i)^{(ε i)}`. -/
noncomputable def wbAction {R : Type*} [CommRing R] {k : ℕ} (g : WB k) :
    MvPolynomial (Fin k) R →ₐ[R] MvPolynomial (Fin k) R :=
  MvPolynomial.aeval (fun i => flipExpr (g.2 i) (X (g.1 i)))

/-- Signed-permutation antisymmetrizer `𝒜` on `MvPolynomial (Fin k) R`. -/
noncomputable def antisym {R : Type*} [CommRing R] {k : ℕ}
    (p : MvPolynomial (Fin k) R) : MvPolynomial (Fin k) R :=
  ∑ g : WB k, (wbSign g : R) • wbAction g p

/-- `z_i = x_i (1 - x_i)` in `MvPolynomial (Fin k) R`. -/
noncomputable def zVar {R : Type*} [CommRing R] {k : ℕ} (i : Fin k) : MvPolynomial (Fin k) R :=
  X i * (1 - X i)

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

end BehrendGogMagog

open BehrendGogMagog

set_option warn.sorry false

/-- Theorem 1.1 (Original-Coordinate Form, Gangl Conjecture 6.6): for every admissible triple
`(n, l, r)` in `OrigDomain`, with `k = r + 2 - n`, the sets of `(n, k, r - l)`-Magog pentagons
and `(n, k, l + 1)`-Gog pentagons are finite and have the same cardinality. -/
theorem behrend_fischer_gangl_orig_domain {n : ℕ} {l r : ℤ} (hdom : OrigDomain n l r) :
    Finite (MagogPentagon n (r + 2 - (n : ℤ)).toNat (r - l).toNat) ∧
    Finite (GogPentagon n (r + 2 - (n : ℤ)).toNat (l + 1).toNat) ∧
    Nat.card (MagogPentagon n (r + 2 - (n : ℤ)).toNat (r - l).toNat) =
      Nat.card (GogPentagon n (r + 2 - (n : ℤ)).toNat (l + 1).toNat) := by
  sorry

/-- Theorem 1.1 (Width-Coordinate Form, eq. (1.2)): for every `(n, k, l)` satisfying
`WidthDomain n k l` (`1 ≤ l ≤ k` and `k + l + 1 ≤ n`), the sets of `(n, k, l + 1)`-Gog pentagons
and `(n, k, n + k - 2 - l)`-Magog pentagons are finite and have the same cardinality. -/
theorem behrend_fischer_gangl_width_domain {n k l : ℕ} (hdom : WidthDomain n k l) :
    Finite (GogPentagon n k (l + 1)) ∧
    Finite (MagogPentagon n k (n + k - 2 - l)) ∧
    Nat.card (GogPentagon n k (l + 1)) =
      Nat.card (MagogPentagon n k (n + k - 2 - l)) := by
  sorry

/-- Theorem 1.2 (Deformed Determinant Identity, eq. (1.3)): for every `k ≥ 1` and `l ≤ k`,
`Δ * H_f = D_f * H_0` holds in `ℤ[x_1, ..., x_k]` for the cutoff vector `f = cutoffVec k l`. -/
theorem behrend_fischer_gangl_determinant_identity (k l : ℕ) (hk : 1 ≤ k) (hl : l ≤ k) :
    polyDelta k * polyHf k (cutoffVec k l) = polyDf k (cutoffVec k l) * polyH0 k := by
  sorry

/-- Zeilberger Sublemma 1.5 and the Section 3 polynomial bridge: for every `k ≥ 1` and `l ≤ k`,
`Δ * 𝒜(V) = (-1)^k • H_0^2` and `Φ_k * H_f = D_f * 𝒜(V)` in `ℤ[x_1, ..., x_k]`. -/
theorem behrend_fischer_gangl_zeilberger_bridge (k l : ℕ) (hk : 1 ≤ k) (hl : l ≤ k) :
    polyDelta k * antisym (polyV k) = ((-1 : ℤ) ^ k) • polyH0 k ^ 2 ∧
    polyPhi k * polyHf k (cutoffVec k l) = polyDf k (cutoffVec k l) * antisym (polyV k) := by
  sorry

/-- Concrete non-vacuity control at `(n, k, l) = (3, 1, 1)` (`(n, l, r) = (3, 1, 2)`):
both parameter domains are inhabited and both pentagon families have cardinality `3`. -/
theorem behrend_fischer_gangl_control_3_1_1 :
    WidthDomain 3 1 1 ∧
    OrigDomain 3 1 2 ∧
    Nat.card (GogPentagon 3 1 2) = 3 ∧
    Nat.card (MagogPentagon 3 1 1) = 3 := by
  sorry
