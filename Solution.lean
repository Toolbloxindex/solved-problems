module

public import Galuppi

/-!
# Tensor eigenvalue multiplicity is at least the scheme-theoretic span dimension

Proofs of the four main statements exported by `Challenge.lean`, backed by the
complete `Galuppi` library.
-/

@[expose] public section

open Galuppi

/-- Theorem 1: Saturated Hilbert function lower bound for Macaulay resultant multiplicity
across all `n ≥ 1` and `d ≥ 1`. -/
theorem galuppi_theorem1_resultant {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (R : MacaulayResultant n d)
    (hU : 2 ≤ n → 2 ≤ d → Nonempty (VeroneseUlrichBundle n d))
    (F : Fin n → FormRing n) (hF : ∀ i, (F i).IsHomogeneous d) :
    (2 ≤ d → hZ F 1 ≤ hZ F (d - 1) ∧ hZ F (d - 1) ≤ polyMult (formsToCoeffs d F) R.poly) ∧
    (d = 1 → polyMult (formsToCoeffs d F) R.poly = hZ F 1) ∧
    Module.finrank ℂ (schemeLinearSpan F) ≤ polyMult (formsToCoeffs d F) R.poly ∧
    (MvPolynomial.eval (formsToCoeffs d F) R.poly ≠ 0 →
      ∀ k : ℕ, polyMult (formsToCoeffs d F) R.poly = 0 ∧ hZ F k = 0) :=
  theorem1_resultant hn hd R hU F hF

/-- Corollary 2 (Conjecture 1.4 of Canino, Flavi, Galuppi and Luan):
For every complex tensor pencil `T - λ t` with nonsingular direction `Res(t) ≠ 0`,
the algebraic multiplicity of every eigenvalue `λ₀ ∈ ℂ` is at least the affine dimension
of the scheme-theoretic linear span of its eigenscheme, and for `d ≥ 2` at least `h_Z(d - 1)`. -/
theorem galuppi_corollary2_pencil {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (R : MacaulayResultant n d)
    (hU : 2 ≤ n → 2 ≤ d → Nonempty (VeroneseUlrichBundle n d))
    (T t : Tensor n d)
    (ht : MvPolynomial.eval (formsToCoeffs d (tensorToForms t)) R.poly ≠ 0)
    (lam0 : ℂ) :
    eigenschemeSpanDim T t lam0 ≤ (charPoly R T t).rootMultiplicity lam0 ∧
      (2 ≤ d →
        hZ (eigenschemeForms T t lam0) (d - 1) ≤ (charPoly R T t).rootMultiplicity lam0) :=
  corollary2_pencil hn hd R hU T t ht lam0

/-- Unconditional instantiations with zero external resultant or Ulrich-bundle hypotheses:
exact equality for `n = 1` and `d = 1`, explicit Sylvester resultant for `n = 2, d = 2`,
explicit `O_{ℙ^1}` Ulrich bundle for `n = 2` (all `d ≥ 2`), and explicit rank-2 Euler
quotient Ulrich bundle for `n = 3, d = 2`. -/
theorem galuppi_unconditional_cases :
    (∀ d : ℕ, 1 ≤ d → ∃ R : MacaulayResultant 1 d,
      ∀ k : ℕ, 1 ≤ k → ∀ (F : Fin 1 → FormRing 1), (∀ i, (F i).IsHomogeneous d) →
        polyMult (formsToCoeffs d F) R.poly = hZ F k) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ R : MacaulayResultant n 1,
      (∀ (F : Fin n → FormRing n), (∀ i, (F i).IsHomogeneous 1) →
        polyMult (formsToCoeffs 1 F) R.poly = hZ F 1) ∧
      (∀ (T t : Tensor n 1), MvPolynomial.eval (formsToCoeffs 1 (tensorToForms t)) R.poly ≠ 0 →
        ∀ lam0 : ℂ, eigenschemeSpanDim T t lam0 ≤ (charPoly R T t).rootMultiplicity lam0)) ∧
    (∃ R : MacaulayResultant 2 2,
      (∀ (F : Fin 2 → FormRing 2), (∀ i, (F i).IsHomogeneous 2) →
        hZ F 1 ≤ polyMult (formsToCoeffs 2 F) R.poly ∧
        Module.finrank ℂ (schemeLinearSpan F) ≤ polyMult (formsToCoeffs 2 F) R.poly) ∧
      (∀ (T t : Tensor 2 2), MvPolynomial.eval (formsToCoeffs 2 (tensorToForms t)) R.poly ≠ 0 →
        ∀ lam0 : ℂ, eigenschemeSpanDim T t lam0 ≤ (charPoly R T t).rootMultiplicity lam0)) ∧
    (∀ d : ℕ, 2 ≤ d → Nonempty (VeroneseUlrichBundle 2 d) ∧
      ∀ (R : MacaulayResultant 2 d) (F : Fin 2 → FormRing 2), (∀ i, (F i).IsHomogeneous d) →
        hZ F 1 ≤ hZ F (d - 1) ∧
        hZ F (d - 1) ≤ polyMult (formsToCoeffs d F) R.poly ∧
        Module.finrank ℂ (schemeLinearSpan F) ≤ polyMult (formsToCoeffs d F) R.poly) ∧
    ((∃ U : VeroneseUlrichBundle 3 2, U.rank = 2) ∧
      ∀ (R : MacaulayResultant 3 2),
        (∀ (F : Fin 3 → FormRing 3), (∀ i, (F i).IsHomogeneous 2) →
          hZ F 1 ≤ polyMult (formsToCoeffs 2 F) R.poly ∧
          Module.finrank ℂ (schemeLinearSpan F) ≤ polyMult (formsToCoeffs 2 F) R.poly) ∧
        (∀ (T t : Tensor 3 2), MvPolynomial.eval (formsToCoeffs 2 (tensorToForms t)) R.poly ≠ 0 →
          ∀ lam0 : ℂ, eigenschemeSpanDim T t lam0 ≤ (charPoly R T t).rootMultiplicity lam0)) :=
  ⟨fun d hd => ⟨macaulayResultant_n_one d, fun _ hk F hF => theorem1_n_one_uncond hd hk F hF⟩,
   fun n hn => ⟨macaulayResultant_d_one n hn,
     fun F hF => theorem1_d_one_uncond hn F hF,
     fun T t ht lam0 => corollary2_d_one_uncond hn T t ht lam0⟩,
   ⟨macaulayResultant_n_two_d_two,
     fun F hF => theorem1_n_two_d_two_uncond F hF,
     fun T t ht lam0 => corollary2_n_two_d_two_uncond T t ht lam0⟩,
   fun d hd => ⟨⟨veroneseUlrichBundle_n_two d hd⟩,
     fun R F hF => theorem1_n_two hd R F hF⟩,
   ⟨⟨veroneseUlrichBundle_n_three_d_two, rfl⟩,
     fun R => ⟨fun F hF => theorem1_n_three_d_two R F hF,
       fun T t ht lam0 => corollary2_n_three_d_two R T t ht lam0⟩⟩⟩

/-- Proposition 3: Unconditional embedded-line family in `ℙ^{q+1}` (`n = q + 2`, `q ≥ 1`)
separating the scheme-theoretic span dimension `h_Z(1) = q + 2` from the reduced affine
span dimension `2` and the Conjecture 1.5 component bound `4` for every `q ≥ 3` (`n ≥ 5`). -/
theorem galuppi_proposition3_embedded_line_separation (q : ℕ) (hq : 1 ≤ q) :
    (∀ R : MacaulayResultant (q + 2) 2,
      MvPolynomial.eval (formsToCoeffs 2 (exampleDir q)) R.poly ≠ 0) ∧
    (∀ v : Fin (q + 2) → ℂ,
      (∀ i, MvPolynomial.eval v (exampleForms q i) = 0) ↔ v ∈ reducedLineSubspace q) ∧
    Module.finrank ℂ (reducedLineSubspace q) = 2 ∧
    1 * 2 * 2 ^ (2 - 1) = 4 ∧
    lineChartPrime q < embeddedMaxIdeal q ∧
    embeddedMaxIdeal q ∈
      associatedPrimes (ChartRing (q + 2) {1})
        (ChartQuot (exampleForms q) (exampleForms_isHomogeneous q) 1) ∧
    hZ (exampleForms q) 1 = q + 2 ∧
    Module.finrank ℂ (schemeLinearSpan (exampleForms q)) = q + 2 ∧
    (3 ≤ q → 4 < hZ (exampleForms q) 1 ∧ 2 < hZ (exampleForms q) 1) :=
  proposition3_embedded_line_separation q hq

#print axioms galuppi_theorem1_resultant
#print axioms galuppi_corollary2_pencil
#print axioms galuppi_unconditional_cases
#print axioms galuppi_proposition3_embedded_line_separation
