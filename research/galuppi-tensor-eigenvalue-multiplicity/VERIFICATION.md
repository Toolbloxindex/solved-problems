# Verification Provenance: Tensor Eigenvalue Multiplicity via Linear Span and Hilbert Function Bounds

- **Archive DOI:** [10.5281/zenodo.24988184](https://doi.org/10.5281/zenodo.24988184)
- **Canonical Page:** [tomdco.com/research/galuppi-tensor-eigenvalue-multiplicity](https://www.tomdco.com/research/galuppi-tensor-eigenvalue-multiplicity)
- **Target Conjecture:** Canino, Flavi, Galuppi, and Luan (2026, `arXiv:2611.21317`) Conjecture 1.4 on scheme-theoretic linear-span and Hilbert-function lower bounds for tensor eigenvalue multiplicity.
- **Lean 4 Bundle:** [`verify/lean4/`](verify/lean4/)
- **Lean Toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib Revision:** `0df444a360eaa60ab8c11dca51a86af692955474` (Mathlib v4.33.1)
- **Total Lean 4 LOC:** 10,406 lines across 10 files (9,972 library LOC + audit harness)
- **Compiler Policy:** `-DwarningAsError=true` (`0` errors, `0` warnings)

## Trust Hygiene and Axiom Audit

- **Forbidden Primitives:** `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`, `0 implemented_by`, `0 partial`.
- **`#print axioms` Verification:** All 37 audited declarations in `verify/lean4/scripts/Audit.lean` depend strictly on the standard Lean 4 and Mathlib foundational axioms `[propext, Classical.choice, Quot.sound]`.

## File Inventory

| File | LOC |
| --- | ---: |
| `verify/lean4/Galuppi/AssociatedFrame.lean` | 504 |
| `verify/lean4/Galuppi/BottWeights.lean` | 434 |
| `verify/lean4/Galuppi/CechKoszul.lean` | 1,985 |
| `verify/lean4/Galuppi/ConcreteBundles.lean` | 2,588 |
| `verify/lean4/Galuppi/EmbeddedExample.lean` | 849 |
| `verify/lean4/Galuppi/MainTheorem.lean` | 338 |
| `verify/lean4/Galuppi/PolynomialMult.lean` | 1,670 |
| `verify/lean4/Galuppi/SaturatedHilbert.lean` | 1,596 |
| `verify/lean4/Galuppi.lean` | 8 |
| `verify/lean4/scripts/Audit.lean` | 434 |
| **Total (10 files)** | **10,406** |

## One-Click Reproduction

```bash
cd research/galuppi-tensor-eigenvalue-multiplicity/verify/lean4
lake exe cache get
lake build
```

To print the exact axioms of the headline theorems after building:

```bash
lake env lean --stdin <<'EOF'
import Galuppi
#print axioms Galuppi.veroneseUlrichBundle_n_three_d_two
#print axioms GaluppiAudit.nonvacuity_n1_d2_zero
#print axioms GaluppiAudit.nonvacuity_n1_d2_nonzero
#print axioms GaluppiAudit.nonvacuity_n2_d1_matrix_pencil
#print axioms GaluppiAudit.nonvacuity_n2_d2_uncond
#print axioms GaluppiAudit.nonvacuity_n3_d2_ulrich_bundle
#print axioms GaluppiAudit.nonvacuity_bott_weights
#print axioms GaluppiAudit.nonvacuity_prop3_n3_n4_n5
EOF
```

## Review and Refereeing Status

- **Machine Verification:** Complete zero-`sorry` Lean 4 formalization compiled under `-DwarningAsError=true` with standard axioms only, alongside exact reproducible verification scripts in this directory.
- **Cross-Family AI Review:** Independent mathematical audit completed across distinct AI model families (OpenAI GPT-6 and Google Gemini).
- **Human Refereeing:** Human specialist refereeing remains pending.
