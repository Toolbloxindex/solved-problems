module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic

/-!
# Stabilization strictly enlarges the Ingleton region of a fair bit

Theorem 1 of [the manuscript](https://doi.org/10.5281/zenodo.24988103) proves
Conjecture 3 of Laszlo Csirmaz and Elod P. Csirmaz for a fair bit and its
complement, establishing a uniform separating inequality on the closed
single-copy Ingleton region `W_{1/2}`, the midpoint lower bound
`z ≥ 1 / (128 * ln 2)`, and the explicit two-copy stabilized witness
`(1/2, 1/2, 0) ∈ W_{1/2}^*`. The fifth statement records the exact `z = 0`
boundary sufficiency curve and binary-`C` face inequality toward Conjecture 2.
-/

set_option warn.sorry false

@[expose] public section

open scoped BigOperators
open Real Finset

namespace CsirmazConj3

/-- Natural-log Shannon entropy of a discrete distribution `p : α → ℝ`. -/
noncomputable def Hnat {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a : α, Real.negMulLog (p a)

/-- Shannon entropy in bits (`log₂`). -/
noncomputable def Hbits {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  Hnat p / Real.log 2

/-- Coordinatewise complement on `n` bits (`B^n = 1 - A^n`). -/
def bitCompl {n : ℕ} (a : Fin n → Bool) : Fin n → Bool :=
  fun k => !(a k)

/-- An admissible finite joint probability distribution for `n` independent fair-bit
erasure copies `(A^n, B^n)` (`p = 1/2`, so `A^n` is uniform on `{0,1}^n` and `B^n = bitCompl A^n`)
jointly distributed with arbitrary finite auxiliary random variables `(C, D)`. -/
structure FairBitLaw (n : ℕ) (C D : Type) [Fintype C] [Fintype D] where
  P : (Fin n → Bool) → (Fin n → Bool) → C → D → ℝ
  nonneg : ∀ a b c d, 0 ≤ P a b c d
  ab_marginal : ∀ a b, ∑ c : C, ∑ d : D, P a b c d =
    if b = bitCompl a then ((2 : ℝ)⁻¹) ^ n else 0

namespace FairBitLaw

variable {n : ℕ} {C D : Type} [Fintype C] [Fintype D] (L : FairBitLaw n C D)

/-- Marginal probability distributions of `(A,B,C,D)`. -/
def pA (a : Fin n → Bool) : ℝ := ∑ b, ∑ c, ∑ d, L.P a b c d
def pC (c : C) : ℝ := ∑ a, ∑ b, ∑ d, L.P a b c d
def pD (d : D) : ℝ := ∑ a, ∑ b, ∑ c, L.P a b c d
def pCD (cd : C × D) : ℝ := ∑ a, ∑ b, L.P a b cd.1 cd.2
def pAC (ac : (Fin n → Bool) × C) : ℝ := ∑ b, ∑ d, L.P ac.1 b ac.2 d
def pBC (bc : (Fin n → Bool) × C) : ℝ := ∑ a, ∑ d, L.P a bc.1 bc.2 d
def pABC (abc : (Fin n → Bool) × (Fin n → Bool) × C) : ℝ := ∑ d, L.P abc.1 abc.2.1 abc.2.2 d
def pAD (ad : (Fin n → Bool) × D) : ℝ := ∑ b, ∑ c, L.P ad.1 b c ad.2
def pBD (bd : (Fin n → Bool) × D) : ℝ := ∑ a, ∑ c, L.P a bd.1 c bd.2
def pABD (abd : (Fin n → Bool) × (Fin n → Bool) × D) : ℝ := ∑ c, L.P abd.1 abd.2.1 c abd.2.2
def pACD (acd : (Fin n → Bool) × C × D) : ℝ := ∑ b, L.P acd.1 b acd.2.1 acd.2.2

/-- Exact Ingleton coordinates `(I(A^n; B^n | C), I(A^n; B^n | D), I(C; D))` in bits,
matching Definition 1 of Csirmaz & Csirmaz (`arXiv:2612.04559v2`) verbatim. -/
noncomputable def condMI_AB_given_C : ℝ :=
  Hbits L.pAC + Hbits L.pBC - Hbits L.pABC - Hbits L.pC

noncomputable def condMI_AB_given_D : ℝ :=
  Hbits L.pAD + Hbits L.pBD - Hbits L.pABD - Hbits L.pD

noncomputable def mutualInfo_CD : ℝ :=
  Hbits L.pC + Hbits L.pD - Hbits L.pCD

noncomputable def coords : ℝ × ℝ × ℝ :=
  (L.condMI_AB_given_C, L.condMI_AB_given_D, L.mutualInfo_CD)

end FairBitLaw

/-- Raw finite-alphabet Ingleton image for `n` independent fair-bit erasure copies (`p = 1/2`). -/
def W_half_n (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {v | ∃ (C D : Type) (_ : Fintype C) (_ : Fintype D) (L : FairBitLaw n C D), L.coords = v}

/-- Ordinary closed Ingleton region `W_{1/2}` (`n = 1`). -/
def W_half : Set (ℝ × ℝ × ℝ) :=
  closure (W_half_n 1)

/-- Stabilized closed Ingleton region `W_{1/2}^* = closure (⋃_{n ≥ 1} (1/n) W_{1/2}^{(n)})`. -/
noncomputable def W_half_stab : Set (ℝ × ℝ × ℝ) :=
  closure (⋃ (n : ℕ) (_ : 0 < n),
    (fun p : ℝ × ℝ × ℝ => ((n : ℝ)⁻¹ * p.1, (n : ℝ)⁻¹ * p.2.1, (n : ℝ)⁻¹ * p.2.2)) '' W_half_n n)

end CsirmazConj3

namespace CsirmazConj2Z0

/-- Natural-log boundary curve `f_nat(u) = u * h_nat(1 / (2 * u))` on `[1/2, 1]`. -/
noncomputable def f_nat (u : ℝ) : ℝ := u * Real.binEntropy ((2 * u)⁻¹)

/-- Bit-valued boundary curve `f_bits(u) = f_nat(u) / log 2` on `[1/2, 1]`. -/
noncomputable def f_bits (u : ℝ) : ℝ := f_nat u / Real.log 2

end CsirmazConj2Z0

open CsirmazConj3 CsirmazConj2Z0

/-- Theorem 1 (Core Analytical Inequality on `W_{1/2}`): Every `(x, y, z) ∈ W_half` satisfies
`(1 - x)^2 * (1 - y)^2 ≤ 4 * Real.log 2 * (x + y + 2 * z - 1)`. -/
theorem csirmaz_conj3_ineq :
    ∀ p ∈ W_half, (1 - p.1) ^ 2 * (1 - p.2.1) ^ 2 ≤
      4 * Real.log 2 * (p.1 + p.2.1 + 2 * p.2.2 - 1) := by
  sorry

/-- Theorem 1 (Midpoint Lower Bound): Any `(1/2, 1/2, z) ∈ W_{1/2}` satisfies
`1 / (128 * Real.log 2) ≤ z`. -/
theorem csirmaz_midpoint_lower_bound {z : ℝ} (hz : ((2 : ℝ)⁻¹, (2 : ℝ)⁻¹, z) ∈ W_half) :
    1 / (128 * Real.log 2) ≤ z := by
  sorry

/-- Theorem 1 (Two-Copy Stabilized Witness): The midpoint `(1/2, 1/2, 0)` belongs to the
stabilized Ingleton region `W_{1/2}^*`. -/
theorem midpoint_mem_W_half_stab :
    ((2 : ℝ)⁻¹, (2 : ℝ)⁻¹, (0 : ℝ)) ∈ W_half_stab := by
  sorry

/-- Theorem 1 (Csirmaz-Csirmaz Conjecture 3): Stabilization strictly enlarges the Ingleton
region of the fair bit (`p = 1/2`), i.e. `W_{1/2} ⊂ W_{1/2}^*`. -/
theorem csirmaz_conj3 :
    W_half ⊂ W_half_stab := by
  sorry

/-- Exact `z = 0` boundary sufficiency inside `W_{1/2}` and exact Binary-`C` face inequality
toward Conjecture 2. -/
theorem csirmaz_z0_boundary_and_binary_face :
    (∀ {α β : ℝ}, (2 : ℝ)⁻¹ ≤ α → α ≤ 1 → (2 : ℝ)⁻¹ ≤ β → β ≤ 1 → (2 : ℝ)⁻¹ ≤ α * β →
      (f_bits β, f_bits α, (0 : ℝ)) ∈ W_half) ∧
    (∀ {p U1 U2 α β : ℝ}, 0 ≤ p → p ≤ 1 → 0 ≤ U1 → U1 ≤ U2 → U2 ≤ 1 →
      p * U2 + (1 - p) * U1 = (2 : ℝ)⁻¹ →
      (2 : ℝ)⁻¹ ≤ α → α ≤ 1 → (2 : ℝ)⁻¹ ≤ β → β ≤ 1 →
      f_nat β = p * Real.binEntropy U2 + (1 - p) * Real.binEntropy U1 →
      f_nat α = (U2 - U1) * Real.binEntropy p →
      (2 : ℝ)⁻¹ ≤ α * β) := by
  sorry
