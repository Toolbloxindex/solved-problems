# Verification Provenance: Core Points of Transitive Permutation Groups in Discrete Geometry

- **Archive DOI:** [10.5281/zenodo.24991684](https://doi.org/10.5281/zenodo.24991684)
- **Canonical Page:** [tomdco.com/research/herr-rehn-schurmann-core-points](https://www.tomdco.com/research/herr-rehn-schurmann-core-points)
- **Target Conjecture:** Herr, Rehn, and Schurmann (*Discrete Comput. Geom.* 53, 2015; `arXiv:1304.2229`) Conjecture 21 covering all four branches (finite/imprimitive, rational projector, irrational, and incidence criterion).
- **Lean 4 Bundle:** [`verify/lean4/`](verify/lean4/)
- **Lean Toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib Revision:** `0df444a360eaa60ab8c11dca51a86af692955474` (Mathlib v4.33.1)
- **Total Lean 4 LOC:** 6,236 lines across 9 files (5,136 library LOC + audit harness)
- **Compiler Policy:** `-DwarningAsError=true` (`0` errors, `0` warnings)

## Trust Hygiene and Axiom Audit

- **Forbidden Primitives:** `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`, `0 implemented_by`, `0 partial`.
- **`#print axioms` Verification:** All 33 audited declarations in `verify/lean4/scripts/Audit.lean` depend strictly on the standard Lean 4 and Mathlib foundational axioms `[propext, Classical.choice, Quot.sound]`.

## File Inventory

| File | LOC |
| --- | ---: |
| `verify/lean4/HerrRehn/Basic.lean` | 759 |
| `verify/lean4/HerrRehn/FiniteAndImprimitive.lean` | 1,215 |
| `verify/lean4/HerrRehn/IncidenceCriterion.lean` | 585 |
| `verify/lean4/HerrRehn/IrrationalBranch.lean` | 1,157 |
| `verify/lean4/HerrRehn/MainTheorem.lean` | 93 |
| `verify/lean4/HerrRehn/RationalProjector.lean` | 749 |
| `verify/lean4/HerrRehn/Theorem2.lean` | 571 |
| `verify/lean4/HerrRehn.lean` | 7 |
| `verify/lean4/scripts/Audit.lean` | 1,100 |
| **Total (9 files)** | **6,236** |

## One-Click Reproduction

```bash
cd research/herr-rehn-schurmann-core-points/verify/lean4
lake exe cache get
lake build
```

To print the exact axioms of the headline theorems after building:

```bash
lake env lean --stdin <<'EOF'
import HerrRehn
#print axioms HerrRehn.theorem1_conjecture21
#print axioms HerrRehn.theorem1_full
#print axioms HerrRehn.degree_one_all_core_one_class
#print axioms HerrRehn.Audit.nonvacuity_s3_finite_and_core_control
#print axioms HerrRehn.Audit.nonvacuity_c4_imprimitive
#print axioms HerrRehn.Audit.nonvacuity_c5_primitive_irrational
#print axioms HerrRehn.Audit.nonvacuity_johnson_s5_proposition4_and_theorem2
#print axioms HerrRehn.Audit.nonvacuity_johnson_s5_explicit_6PW_ray
EOF
```

## Review and Refereeing Status

- **Machine Verification:** Complete zero-`sorry` Lean 4 formalization compiled under `-DwarningAsError=true` with standard axioms only, alongside exact reproducible verification scripts in this directory.
- **Cross-Family AI Review:** Independent mathematical audit completed across distinct AI model families (OpenAI GPT-6 and Google Gemini).
- **Human Refereeing:** Human specialist refereeing remains pending.
