# Statement Fidelity Check: Ivanov & Viola Symmetric Mod Correlation

Slug: `ivanov-viola-symmetric-mod-correlation`

## 1. Original Conjecture Reference
- Problem: the Ivanov & Viola Conjecture on Symmetric Mod Correlation (Conjecture 2, asserting that symmetric degree-bounded Boolean functions maximize mod-5 correlation).
- Headline formal results in module `IvanovViola` (`IvanovViola/MainTheorem.lean`):
  - `theorem1_asymmetric_maximizers`: establishes asymmetric correlation maximizers.
  - `conjecture2_disproved`: formal disproof of Conjecture 2.

## 2. Formalization Scope, Definitions, and Hypotheses
- Library layout: `IvanovViola.lean` imports six submodules:
  - `IvanovViola/Basic.lean`, `IvanovViola/Residues.lean`, `IvanovViola/FifthRoots.lean`, `IvanovViola/Projection.lean`, `IvanovViola/Comparison.lean`, and `IvanovViola/MainTheorem.lean`.
- Boolean functions are modeled as maps from bit-vectors to `ZMod 2` (as in `(Fin 2 → Bool) → ZMod 2`).
- Core algebraic and symmetry definitions (`IvanovViola/Basic.lean`):
  - `polyDeg` and `anfCoeff`: ANF degree over `ZMod 2`, equivalent to multivariate polynomial degree via `polyDeg_le_iff_exists_mvPolynomial`.
  - `IsEvenTable`: even truth-table parity, characterized via degree by `polyDeg_le_pred_iff_isEvenTable`.
  - `IsSymmetric`, `weight`, `support`, and `isSymmetric_of_weight`: coordinate-permutation invariance (e.g., under `Equiv.swap`) and Hamming-weight characterization.
- Mod-5 counting and `Z[sqrt 5]` comparison infrastructure:
  - `residueCount`: counts Hamming-weight classes modulo 5 (`ZMod 5`).
  - `goldenG`: algebraic generator in `Z[sqrt 5]` used for exact squared-norm comparisons of candidate `F - 2 z^2`, endpoint repair `F + 2`, and even base patterns `G, H`.
- Specialist check (< 5 min): inspect `IvanovViola/Basic.lean` and `IvanovViola/MainTheorem.lean` directly to verify the exact quantifiers, degree hypotheses, and correlation normalization of `theorem1_asymmetric_maximizers` and `conjecture2_disproved`.

## 3. Axioms Used
- The audit script runs `#print axioms` on every headline theorem and every audit control.
- Confirmed axiom set: strictly `[propext, Classical.choice, Quot.sound]`.
- No custom axioms, no unproven placeholders, and no kernel-bypassing reductions are used.

## 4. Non-Vacuity Controls
Verified in `namespace IvanovViolaAudit` (`open IvanovViola`):
- `nonvacuity_n2_anf_and_symmetry`: certifies `polyDeg`, `IsEvenTable`, and `IsSymmetric` on three concrete `(Fin 2 → Bool) → ZMod 2` functions:
  - `fAnd` (AND): `polyDeg fAnd = 2`, `¬IsEvenTable fAnd`, `IsSymmetric fAnd`.
  - `fXor` (XOR): `polyDeg fXor = 1`, `IsEvenTable fXor`, `IsSymmetric fXor`.
  - `fProj` (projection `x 0`): `polyDeg fProj = 1`, `IsEvenTable fProj`, `¬IsSymmetric fProj`.
- `nonvacuity_n30_residue_counts`: verifies exact `n = 30` residue counts and mod-2 parities:
  - `residueCount 30 0 = 215492564`, `residueCount 30 1 = 214978335`, `residueCount 30 2 = 214146295`, `residueCount 30 3 = 214146295`, `residueCount 30 4 = 214978335`.
  - Their `ZMod 2` parities `(0, 1, 1, 1, 1)` (from `(residueCount 30 0 : ZMod 2) = 0` through `(residueCount 30 4 : ZMod 2) = 1`) and sum `2 ^ 30`.
- Additional `n = 30` controls in the audit script verify:
  - `goldenG ^ 30 = 930249 + 416020 * sqrt 5` and exact `Z[sqrt 5]` squared-norm coordinates matching `code/verify.py` to the last digit.
  - Concrete `n = 30` instantiation of `theorem1_asymmetric_maximizers`, repair comparisons, and `conjecture2_disproved`.

## 5. One-Command Local Verification
From the project root, compile and typecheck the entire `IvanovViola` library in one command:
```bash
lake build IvanovViola
```
- Exit status 0 with no warnings confirms the full Lean 4 proof graph across all seven library files.
- To audit axioms and non-vacuity controls locally, inspect the `#print axioms` output of the audit script via `lake env lean` and cross-check the theorem signatures in `IvanovViola/MainTheorem.lean`.
