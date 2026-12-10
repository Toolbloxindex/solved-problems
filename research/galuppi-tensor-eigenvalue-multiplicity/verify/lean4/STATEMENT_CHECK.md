# Statement Check: `galuppi-tensor-eigenvalue-multiplicity`

## 1. Original Conjecture Reference
- **Target**: Galuppi Conjecture on Tensor Eigenvalue Multiplicity, relating the algebraic multiplicity of a tensor eigenvalue in the characteristic polynomial (via the Macaulay resultant) to the linear span dimension of its eigenscheme, and more generally relating resultant multiplicity to the Hilbert function of the saturated ideal of `n` homogeneous degree-`d` forms over `ℂ`.
- **Entry point & modules**: `Galuppi.lean` imports:
  - `Galuppi/PolynomialMult.lean`, `Galuppi/SaturatedHilbert.lean` (resultant multiplicity & saturated ideal Hilbert function)
  - `Galuppi/AssociatedFrame.lean`, `Galuppi/BottWeights.lean`, `Galuppi/CechKoszul.lean`, `Galuppi/ConcreteBundles.lean`
  - `Galuppi/EmbeddedExample.lean`, `Galuppi/MainTheorem.lean`

## 2. Core Definitions to Audit (Verbatim Identifiers)
- **Forms & saturation**: `FormRing`, `formIdeal`, `satIdeal`, `satIdealDeg`, `mem_satIdeal_iff_forall_X_pow`, `hZ`, `linearFormEquiv`.
- **Resultant & multiplicity**: `formsToCoeffs`, `coeffsToForms_formsToCoeffs`, `polyMult`, `macaulayResultant_n_one`, `macaulayResultant_d_one` (with fields `.poly` and `.eval_eq_zero_iff`).
- **Tensors & eigenschemes**: `Tensor`, `tensorToForms`, `tensorToForms_isHomogeneous`, `eigenschemeForms`, `schemeLinearSpan`, `eigenschemeSpan`, `eigenschemeSpanDim`, `charPoly`.

## 3. Formalization Scope & Hypotheses
Verified directly from the provided audit excerpt:
- `theorem1_n_one_uncond`: unconditional `n = 1` theorem equating `polyMult` of `(macaulayResultant_n_one d).poly` with `hZ` (applied at `d = 2, k = 1`).
- `theorem1_off_resultant`: proves `polyMult ... = 0 ∧ hZ ... = 0` when the Macaulay resultant does not vanish at the coefficient tuple.
- **Required manual check in `Galuppi/MainTheorem.lean`**: The full general-`(n, d)` theorem statements were not included in the provided excerpt. Inspect `Galuppi/MainTheorem.lean` to verify:
  1. Exact quantifiers on `(n, d, k)` and homogeneity hypotheses (`IsHomogeneous`).
  2. Non-degeneracy hypothesis on the base tensor via `MvPolynomial.eval (formsToCoeffs ... (tensorToForms ...)) ... ≠ 0`.
  3. Whether Macaulay resultant existence for general `(n, d)` or cohomological vanishing is proved internally or taken as an explicit hypothesis.
  4. That `polyMult` matches order of vanishing at a point and `hZ` / `eigenschemeSpanDim` match standard projective dimension conventions over `ℂ`.

## 4. Non-Vacuity Checks (`GaluppiAudit`)
Three verbatim concrete theorems confirm the definitions and hypotheses are non-vacuously inhabited:
- `n = 1, d = 2` (zero form `fZero1 : Fin 1 → FormRing 1 := fun _ => 0` and unit form `fUnit1 : Fin 1 → FormRing 1 := fun _ => (MvPolynomial.X 0) ^ 2`):
  ```lean
  theorem nonvacuity_n1_d2_zero :
      polyMult (formsToCoeffs 2 fZero1) (macaulayResultant_n_one 2).poly = 1 ∧
        hZ fZero1 1 = 1
  theorem nonvacuity_n1_d2_nonzero :
      polyMult (formsToCoeffs 2 fUnit1) (macaulayResultant_n_one 2).poly = 0 ∧
        hZ fUnit1 1 = 0
  ```
- `n = 2, d = 1` matrix pencil (`matT : Tensor 2 1` with `tensorToForms matT 0 = MvPolynomial.X 0`, `tensorToForms matT 1 = 0`, and identity `matI : Tensor 2 1` with `tensorToForms matI i = MvPolynomial.X i`):
  ```lean
  theorem nonvacuity_n2_d1_matrix_pencil :
      MvPolynomial.eval (formsToCoeffs 1 (tensorToForms matI))
          (macaulayResultant_d_one 2 (by omega)).poly ≠ 0 ∧
        eigenschemeSpanDim matT matI 0 = 1 ∧
        1 ≤ (charPoly (macaulayResultant_d_one 2 (by omega)) matT matI).rootMultiplicity 0
  ```

## 5. Axioms Used
- `VERIFICATION.md` was empty and the provided audit excerpt truncated before its `#print axioms` commands.
- Check `#print axioms` locally on all headline theorems in `Galuppi/MainTheorem.lean` and `GaluppiAudit` to confirm only standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) appear, with zero `sorry` or custom `axiom` declarations.

## 6. 1-Command Local Verification
Run from the project root to build the full library and reject any `sorry` or custom `axiom`:
```sh
lake build Galuppi && ! grep -rnE '\b(sorry|axiom)\b' Galuppi.lean Galuppi/
```
