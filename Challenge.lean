module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# The exact stationary denominator of the disordered asymmetric Glauber chain

Statements of the main results from
[the manuscript](https://doi.org/10.5281/zenodo.25023319), settling Conjecture 1
(Eq. (26)) of Arvind Ayyer (J. Stat. Mech. 2011 P02034) for all chain lengths `L ≥ 1`.
-/

@[expose] public section

set_option warn.sorry false

namespace AyyerGlauber

noncomputable section

/-- Polynomial ring `ℤ[α_1, ..., α_L, β_1, ..., β_L]` indexed by `Fin (2 * L)`. -/
abbrev RatePoly (L : ℕ) := MvPolynomial (Fin (2 * L)) ℤ

/-- Fraction field `Frac(ℤ[α_1, ..., α_L, β_1, ..., β_L])`. -/
abbrev RateField (L : ℕ) := FractionRing (RatePoly L)

/-- Index of `α_i` in `Fin (2 * L)`. -/
def αIdx {L : ℕ} (i : Fin L) : Fin (2 * L) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left L Nat.two_pos)⟩

/-- Index of `β_i` in `Fin (2 * L)`. -/
def βIdx {L : ℕ} (i : Fin L) : Fin (2 * L) :=
  ⟨L + i.val, Nat.two_mul L ▸ Nat.add_lt_add_left i.isLt L⟩

/-- Variable `α_i` in `RatePoly L`. -/
def αPoly (L : ℕ) (i : Fin L) : RatePoly L := MvPolynomial.X (αIdx i)

/-- Variable `β_i` in `RatePoly L`. -/
def βPoly (L : ℕ) (i : Fin L) : RatePoly L := MvPolynomial.X (βIdx i)

/-- Sum rate `s_i = α_i + β_i` in `RatePoly L`. -/
def sPoly (L : ℕ) (i : Fin L) : RatePoly L := αPoly L i + βPoly L i

/-- Unordered pairs `(i, j)` with `i < j` in `Fin L`. -/
def pairFinset (L : ℕ) : Finset (Fin L × Fin L) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin L × Fin L => p.1 < p.2)

/-- Proposed normalization factor `Z_L = ∏_i (α_i + β_i) ∏_{i < j} (α_i + β_i + α_j + β_j)`. -/
def partitionPoly (L : ℕ) : RatePoly L :=
  (∏ i : Fin L, sPoly L i) * ∏ p ∈ pairFinset L, (sPoly L p.1 + sPoly L p.2)

/-- Spin configuration on a chain of length `L`. `false` represents `0` and `true` represents `1`. -/
abbrev Config (L : ℕ) := Fin L → Bool

/-- Left-neighbor spin `η_{i-1}` with fixed virtual boundary `η_0 = false`. -/
def leftSpin {L : ℕ} (η : Config L) (i : Fin L) : Bool :=
  if i.val = 0 then false else η ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩

/-- Flipping the spin at site `i`. -/
def flipSite {L : ℕ} (η : Config L) (i : Fin L) : Config L :=
  Function.update η i (! η i)

/-- Flip rate at site `i` from configuration `η` in `RatePoly L`:
`α_i` when `η_i ≠ η_{i-1}` (aligning), `β_i` when `η_i = η_{i-1}` (anti-aligning). -/
def flipRatePoly (L : ℕ) (η : Config L) (i : Fin L) : RatePoly L :=
  if η i ≠ leftSpin η i then αPoly L i else βPoly L i

/-- Flip rate at site `i` from configuration `η` in `RateField L`. -/
def flipRate (L : ℕ) (η : Config L) (i : Fin L) : RateField L :=
  algebraMap (RatePoly L) (RateField L) (flipRatePoly L η i)

/-- Column-stochastic continuous-time Markov generator matrix `M_L` for general flip rates:
entry `(η, τ)` is the transition rate `τ → η` for `η ≠ τ`, and `-∑_i rate(η, i)` on the diagonal. -/
def generatorMatrixR {R : Type*} [CommRing R] {L : ℕ}
    (rate : Config L → Fin L → R) : Matrix (Config L) (Config L) R :=
  fun η τ =>
    if η = τ then -(∑ i : Fin L, rate τ i)
    else ∑ i : Fin L, if flipSite τ i = η then rate τ i else 0

/-- Polynomial generator matrix `M_L` over `RatePoly L`. -/
def generatorMatrixPoly (L : ℕ) : Matrix (Config L) (Config L) (RatePoly L) :=
  generatorMatrixR (flipRatePoly L)

/-- Rational generator matrix `M_L` over `RateField L`. -/
def generatorMatrix (L : ℕ) : Matrix (Config L) (Config L) (RateField L) :=
  generatorMatrixR (flipRate L)

/-- Pack real rate vectors `(α, β)` into a `Fin (2 * L) → ℝ` assignment. -/
def combineRates {L : ℕ} (α β : Fin L → ℝ) : Fin (2 * L) → ℝ :=
  fun k => if h : k.val < L then α ⟨k.val, h⟩ else
    β ⟨k.val - L, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (Nat.two_mul L ▸ k.isLt)⟩

/-- Evaluate an integer rate polynomial `P ∈ ℤ[α, β]` at real rates `(α, β)`. -/
def evalReal (L : ℕ) (α β : Fin L → ℝ) : RatePoly L →+* ℝ :=
  (MvPolynomial.eval (combineRates α β)).comp (MvPolynomial.map (Int.castRingHom ℝ))

end

end AyyerGlauber

open AyyerGlauber

/-- Existence and uniqueness of the normalized rational stationary distribution `v_L`
over `Frac(ℤ[α_1, ..., α_L, β_1, ..., β_L])` for every chain length `L`. -/
theorem ayyer_stationary_dist_exists_unique (L : ℕ) :
    ∃! v : Config L → RateField L,
      (generatorMatrix L).mulVec v = 0 ∧ ∑ η : Config L, v η = 1 := by
  sorry

/-- Theorem 1 (Ayyer's Conjecture 1, J. Stat. Mech. 2011 P02034, Sec. 6, Eq. 26):
for every chain length `L ≥ 1`, the stationary distribution `v_L` admits a unique globally
primitive integer polynomial stationary weight vector `w_L ∈ ℤ[α, β]^{Config L}` whose sum
and exact least common polynomial denominator is `Z_L = partitionPoly L`. -/
theorem ayyer_conjecture_1_partition_function (L : ℕ) (hL : 1 ≤ L) :
    ∃ v : Config L → RateField L, ∃ w : Config L → RatePoly L,
      (generatorMatrix L).mulVec v = 0 ∧
      (∑ η : Config L, v η = 1) ∧
      (generatorMatrixPoly L).mulVec w = 0 ∧
      (∑ η : Config L, w η = partitionPoly L) ∧
      (∀ η : Config L,
        algebraMap (RatePoly L) (RateField L) (w η) =
          algebraMap (RatePoly L) (RateField L) (partitionPoly L) * v η) ∧
      (∀ d : RatePoly L, (∀ η : Config L, d ∣ w η) → IsUnit d) ∧
      (∀ D : RatePoly L,
        (∀ η : Config L, ∃ N : RatePoly L,
          algebraMap (RatePoly L) (RateField L) D * v η =
            algebraMap (RatePoly L) (RateField L) N) →
        partitionPoly L ∣ D) ∧
      (∀ w' : Config L → RatePoly L,
        (generatorMatrixPoly L).mulVec w' = 0 →
        (∀ d : RatePoly L, (∀ η : Config L, d ∣ w' η) → IsUnit d) →
        (0 < evalReal L (fun _ => 1) (fun _ => 1) (∑ η : Config L, w' η)) →
        w' = w ∧ ∑ η : Config L, w' η = partitionPoly L) := by
  sorry

/-- Closed-form real evaluation and strict positivity of `Z_L(α, β)` on strictly positive
disordered rates `α_i, β_i > 0`. -/
theorem ayyer_partition_poly_eval_pos (L : ℕ) (α β : Fin L → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    evalReal L α β (partitionPoly L) =
      (∏ i : Fin L, (α i + β i)) *
        ∏ p ∈ pairFinset L, (α p.1 + β p.1 + α p.2 + β p.2) ∧
    0 < evalReal L α β (partitionPoly L) := by
  sorry
