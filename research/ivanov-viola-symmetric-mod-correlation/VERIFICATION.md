# Verification Provenance: Symmetric Boolean Functions and Low-Degree Mod-p Correlation Bounds

- **Archive DOI:** [10.5281/zenodo.24991505](https://doi.org/10.5281/zenodo.24991505)
- **Canonical Page:** [tomdco.com/research/ivanov-viola-symmetric-mod-correlation](https://www.tomdco.com/research/ivanov-viola-symmetric-mod-correlation)
- **Target Conjecture:** Ivanov and Viola (*CCC* 2023, `LIPIcs.CCC.2023.10`) Conjecture 2 on correlation bounds between symmetric Boolean functions and low-degree polynomials modulo primes.
- **Lean 4 Bundle:** [`verify/lean4/`](verify/lean4/)
- **Lean Toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib Revision:** `0df444a360eaa60ab8c11dca51a86af692955474` (Mathlib v4.33.1)
- **Total Lean 4 LOC:** 4,127 lines across 8 files (3,767 library LOC + audit harness)
- **Compiler Policy:** `-DwarningAsError=true` (`0` errors, `0` warnings)

## Trust Hygiene and Axiom Audit

- **Forbidden Primitives:** `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`, `0 implemented_by`, `0 partial`.
- **`#print axioms` Verification:** All 31 audited declarations in `verify/lean4/scripts/Audit.lean` depend strictly on the standard Lean 4 and Mathlib foundational axioms `[propext, Classical.choice, Quot.sound]`.

## File Inventory

| File | LOC |
| --- | ---: |
| `verify/lean4/IvanovViola/Basic.lean` | 747 |
| `verify/lean4/IvanovViola/Comparison.lean` | 568 |
| `verify/lean4/IvanovViola/FifthRoots.lean` | 431 |
| `verify/lean4/IvanovViola/MainTheorem.lean` | 518 |
| `verify/lean4/IvanovViola/Projection.lean` | 726 |
| `verify/lean4/IvanovViola/Residues.lean` | 771 |
| `verify/lean4/IvanovViola.lean` | 6 |
| `verify/lean4/scripts/Audit.lean` | 360 |
| **Total (8 files)** | **4,127** |

## One-Click Reproduction

```bash
cd research/ivanov-viola-symmetric-mod-correlation/verify/lean4
lake exe cache get
lake build
```

To print the exact axioms of the headline theorems after building:

```bash
lake env lean --stdin <<'EOF'
import IvanovViola
#print axioms IvanovViola.norm_Gsum_lt_repaired_Fsum
#print axioms IvanovViola.norm_Hsum_lt_Gsum
#print axioms IvanovViola.theorem1_asymmetric_maximizers
#print axioms IvanovViola.conjecture2_disproved
#print axioms IvanovViolaAudit.nonvacuity_n2_anf_and_symmetry
#print axioms IvanovViolaAudit.nonvacuity_n30_residue_counts
#print axioms IvanovViolaAudit.nonvacuity_n30_exact_scores_and_comparison
#print axioms IvanovViolaAudit.nonvacuity_n30_theorem1_instance
EOF
```

## Review and Refereeing Status

- **Machine Verification:** Complete zero-`sorry` Lean 4 formalization compiled under `-DwarningAsError=true` with standard axioms only, alongside exact reproducible verification scripts in this directory.
- **Cross-Family AI Review:** Independent mathematical audit completed across distinct AI model families (OpenAI GPT-6 and Google Gemini).
- **Human Refereeing:** Human specialist refereeing remains pending.
