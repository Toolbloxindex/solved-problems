module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Integral roots of extended primitive narrow-sense binary BCH weight enumerators

This module states Theorems 1 and 2 of
[the manuscript](https://doi.org/10.5281/zenodo.25023464), resolving Conjecture 2 of
Heninger, Rains, and Sloane (*J. Combin. Theory Ser. A* 113(8), 2006).
-/

@[expose] public section

namespace HeningerRainsSloane

open PowerSeries
open scoped BigOperators

/-- The Heninger-Rains-Sloane class `P_N` of formal power series in `1 + X ℤ[[X]]`
that are exact `N`-th powers of a series in `1 + X ℤ[[X]]`. -/
def IsIntegralPowerSeriesRoot (N : ℕ) (f : PowerSeries ℤ) : Prop :=
  constantCoeff f = 1 ∧ ∃ g : PowerSeries ℤ, constantCoeff g = 1 ∧ g ^ N = f

/-- Hamming weight of a binary word as the number of nonzero coordinates. -/
noncomputable def hammingWeight {V : Type*} [Fintype V] (c : V → ZMod 2) : ℕ := by
  classical
  exact (Finset.univ.filter fun z => c z ≠ 0).card

/-- The integer formal power series whose `w`-th coefficient counts words of Hamming
weight `w` in `S`. -/
noncomputable def weightSeries {V : Type*} [Fintype V] (S : Set (V → ZMod 2)) :
    PowerSeries ℤ :=
  PowerSeries.mk fun i => Int.ofNat (Nat.card {c : V → ZMod 2 // c ∈ S ∧ hammingWeight c = i})

/-- The squarefree Boolean monomial `x ↦ ∏ i ∈ S, x i` on `Fin m → ZMod 2`. -/
def sqfreeMonomial (m : ℕ) (S : Finset (Fin m)) : (Fin m → ZMod 2) → ZMod 2 :=
  fun x => ∏ i ∈ S, x i

/-- The binary Reed-Muller code `RM r m` on `Fin m → ZMod 2`, defined as the `ZMod 2`-span
of all squarefree monomials of degree at most `r`. -/
def RM (r m : ℕ) : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) :=
  Submodule.span (ZMod 2) { c | ∃ S : Finset (Fin m), S.card ≤ r ∧ c = sqfreeMonomial m S }

/-- Coordinate-free Reed-Muller code on an arbitrary `ZMod 2`-vector space `V`,
defined as the span of products of at most `r` affine linear forms. -/
def reedMuller (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] (r : ℕ) :
    Submodule (ZMod 2) (V → ZMod 2) :=
  Submodule.span (ZMod 2) { c | ∃ d ≤ r,
    ∃ (l : Fin d → (V →ₗ[ZMod 2] ZMod 2)) (b : Fin d → ZMod 2),
      c = fun x => ∏ i, (l i x + b i) }

/-- Exact BCH moment of order `j` for a binary word `c : F → ZMod 2` (with `0^0 = 1`).
Order `j = 0` imposes the overall parity check. -/
def ebchMoment {F : Type*} [CommRing F] [Fintype F] (c : F → ZMod 2) (j : ℕ) : F :=
  ∑ z : F, if c z = 1 then z ^ j else 0

/-- Set of codewords of the parity-extended primitive narrow-sense binary BCH code
of length `|F|` and designed distance `2 * t` (requiring moments `0 ≤ j ≤ 2*t - 2` to vanish). -/
def EBCHSet (F : Type*) [CommRing F] [Fintype F] (t : ℕ) : Set (F → ZMod 2) :=
  {c | ∀ j ≤ 2 * t - 2, ebchMoment c j = 0}

/-- Word polynomial `∑ i, u_i X^i ∈ F[X]` of a length-`n` binary word `u`. -/
noncomputable def wordPoly {F : Type*} [CommRing F] {n : ℕ} (u : Fin n → ZMod 2) :
    Polynomial F :=
  ∑ i : Fin n, if u i = 1 then Polynomial.X ^ (i : ℕ) else 0

/-- Underlying codeword set of the cyclic primitive narrow-sense binary BCH code of length `n`
and designed distance `2 * t - 1`, defined by the consecutive defining zeros
`α, α^2, ..., α^{2t-2}`. -/
def cyclicBCHSet {F : Type*} [Field F] [CharP F 2] (α : Fˣ) (n t : ℕ) :
    Set (Fin n → ZMod 2) :=
  {u | ∀ j, 1 ≤ j → j ≤ 2 * t - 2 →
    Polynomial.eval ((α : F) ^ j) (wordPoly (F := F) u) = 0}

/-- Underlying codeword set of the overall parity-check extension of `cyclicBCHSet α n t`
on `Option (Fin n)`, where `none` indexes the overall parity bit and `some i` indexes
coordinate `i` of the cyclic code. -/
def extendedCyclicBCHSet {F : Type*} [Field F] [CharP F 2] (α : Fˣ) (n t : ℕ) :
    Set (Option (Fin n) → ZMod 2) :=
  {c | (fun i => c (some i)) ∈ cyclicBCHSet α n t ∧
    c none + ∑ i : Fin n, c (some i) = 0}

end HeningerRainsSloane

open HeningerRainsSloane

set_option warn.sorry false

/-- Theorem 1 (Heninger-Rains-Sloane Conjecture 2, moment model): for every `m ≥ 1`,
`1 ≤ t ≤ 2^(m-1)`, and finite field `F` of cardinality `2^m`, the Hamming weight enumerator
of the extended primitive narrow-sense binary BCH code satisfies
`W_C(X) ≡ (1 + X^{d'})^{2^m / d'} (mod 2^{m - k + 1})` and lies in `P_{2^m / d'}`. -/
theorem heninger_rains_sloane_conjecture_2
    {F : Type*} [Field F] [Fintype F]
    {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (htm : t ≤ 2 ^ (m - 1))
    (hcard : Fintype.card F = 2 ^ m) :
    let k := Nat.clog 2 (2 * t)
    let d' := 2 ^ k
    (1 ≤ k ∧ k ≤ m ∧ 2 ^ (k - 1) < 2 * t ∧ 2 * t ≤ d' ∧ 2 ^ m / d' = 2 ^ (m - k)) ∧
    (∀ w, (2 : ℤ) ^ (m - k + 1) ∣
      PowerSeries.coeff w
        (weightSeries (EBCHSet F t) - (1 + PowerSeries.X ^ d') ^ (2 ^ m / d'))) ∧
    ((2 : PowerSeries ℤ) ^ (m - k + 1) ∣
      weightSeries (EBCHSet F t) - (1 + PowerSeries.X ^ d') ^ (2 ^ m / d')) ∧
    IsIntegralPowerSeriesRoot (2 ^ m / d') (weightSeries (EBCHSet F t)) ∧
    (∃ g : PowerSeries ℤ, PowerSeries.constantCoeff g = 1 ∧
      g ^ (2 ^ m / d') = weightSeries (EBCHSet F t)) := by sorry

/-- Theorem 1 (cyclic parity-extension form): minimum distance `d ≥ 2 * t`, weight-enumerator
congruence modulo `2^(m - k + 1)`, and integral `(2^m / d')`-th root directly for
`extendedCyclicBCHSet α (2^m - 1) t`. -/
theorem heninger_rains_sloane_cyclic_parity_extension
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (htm : t ≤ 2 ^ (m - 1))
    (hcard : Fintype.card F = 2 ^ m) (α : Fˣ) (hα : orderOf α = 2 ^ m - 1) :
    let k := Nat.clog 2 (2 * t)
    let d' := 2 ^ k
    (∀ c ∈ extendedCyclicBCHSet α (2 ^ m - 1) t, c ≠ 0 → 2 * t ≤ hammingWeight c) ∧
    (∀ w, (2 : ℤ) ^ (m - k + 1) ∣
      PowerSeries.coeff w
        (weightSeries (extendedCyclicBCHSet α (2 ^ m - 1) t) -
          (1 + PowerSeries.X ^ d') ^ (2 ^ m / d'))) ∧
    ((2 : PowerSeries ℤ) ^ (m - k + 1) ∣
      weightSeries (extendedCyclicBCHSet α (2 ^ m - 1) t) -
        (1 + PowerSeries.X ^ d') ^ (2 ^ m / d')) ∧
    IsIntegralPowerSeriesRoot (2 ^ m / d')
      (weightSeries (extendedCyclicBCHSet α (2 ^ m - 1) t)) := by sorry

/-- Non-vacuous existence of a finite field `F` of size `2^m` with a primitive element `α`
satisfying Theorem 1 for every admissible `(m, t)`. -/
theorem heninger_rains_sloane_exists_field_and_primitive
    {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (htm : t ≤ 2 ^ (m - 1)) :
    let k := Nat.clog 2 (2 * t)
    let d' := 2 ^ k
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2) (α : Fˣ),
      Fintype.card F = 2 ^ m ∧
      orderOf α = 2 ^ m - 1 ∧
      (∀ c ∈ extendedCyclicBCHSet α (2 ^ m - 1) t, c ≠ 0 → 2 * t ≤ hammingWeight c) ∧
      ((2 : PowerSeries ℤ) ^ (m - k + 1) ∣
        weightSeries (extendedCyclicBCHSet α (2 ^ m - 1) t) -
          (1 + PowerSeries.X ^ d') ^ (2 ^ m / d')) ∧
      IsIntegralPowerSeriesRoot (2 ^ m / d')
        (weightSeries (extendedCyclicBCHSet α (2 ^ m - 1) t)) := by sorry

/-- Theorem 2 (concrete form): every translation-invariant set `A ⊆ ((Fin m → ZMod 2) → ZMod 2)`
containing `RM r m` satisfies `W_A(X) ≡ W_{RM(r,m)}(X) ≡ (1 + X^{2^{m-r}})^{2^r} (mod 2^{r+1})`
and `W_A(X) ∈ P_{2^r}`. -/
theorem heninger_rains_sloane_translation_invariant_sets
    (r m : ℕ) (hrm : r ≤ m)
    (A : Set ((Fin m → ZMod 2) → ZMod 2))
    (hA : ∀ a c, c ∈ A → (fun x => c (x + a)) ∈ A)
    (hr : ∀ c ∈ RM r m, c ∈ A) :
    (∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w
        (weightSeries A - weightSeries (RM r m : Set ((Fin m → ZMod 2) → ZMod 2)))) ∧
    (∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w (weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r))) ∧
    ((2 : PowerSeries ℤ) ^ (r + 1) ∣
      weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r)) ∧
    IsIntegralPowerSeriesRoot (2 ^ r) (weightSeries A) ∧
    (∃ g : PowerSeries ℤ, PowerSeries.constantCoeff g = 1 ∧ g ^ (2 ^ r) = weightSeries A) := by sorry

/-- Theorem 2 (coordinate-free vector space form): same weight-enumerator congruence and
integral `(2^r)`-th root on an arbitrary `m`-dimensional `ZMod 2`-vector space `V`. -/
theorem heninger_rains_sloane_translation_invariant_vectorSpace
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [Module.Finite (ZMod 2) V]
    (r m : ℕ) (hm : Module.finrank (ZMod 2) V = m) (hrm : r ≤ m)
    (A : Set (V → ZMod 2))
    (hA : ∀ a c, c ∈ A → (fun x => c (x + a)) ∈ A)
    (hr : ∀ c ∈ reedMuller V r, c ∈ A) :
    (∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w
        (weightSeries A - weightSeries (reedMuller V r : Set (V → ZMod 2)))) ∧
    (∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w (weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r))) ∧
    ((2 : PowerSeries ℤ) ^ (r + 1) ∣
      weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r)) ∧
    IsIntegralPowerSeriesRoot (2 ^ r) (weightSeries A) := by sorry
