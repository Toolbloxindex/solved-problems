# Verification Provenance: Scenery Distinguishing and the (EG2) Property for Random Walks

- **Archive DOI:** [10.5281/zenodo.24990469](https://doi.org/10.5281/zenodo.24990469)
- **Canonical Page:** [tomdco.com/research/blachere-hollander-steif-scenery](https://www.tomdco.com/research/blachere-hollander-steif-scenery)
- **Target Conjecture:** Blachere, den Hollander, and Steif (*Ann. Probab.* 39(4), 2011; `arXiv:0809.3358`) Conjecture 1.4 and Property (EG2) on strict positivity of cylinder probabilities and cut-insertion unfolding.
- **Lean 4 Bundle:** [`verify/lean4/`](verify/lean4/)
- **Lean Toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib Revision:** `0df444a360eaa60ab8c11dca51a86af692955474` (Mathlib v4.33.1)
- **Total Lean 4 LOC:** 5,692 lines across 7 files (5,434 library LOC + audit harness)
- **Compiler Policy:** `-DwarningAsError=true` (`0` errors, `0` warnings)

## Trust Hygiene and Axiom Audit

- **Forbidden Primitives:** `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`, `0 implemented_by`, `0 partial`.
- **`#print axioms` Verification:** All 28 audited declarations in `verify/lean4/scripts/Audit.lean` depend strictly on the standard Lean 4 and Mathlib foundational axioms `[propext, Classical.choice, Quot.sound]`.

## File Inventory

| File | LOC |
| --- | ---: |
| `verify/lean4/BlachereScenery/CutInsertion.lean` | 1,136 |
| `verify/lean4/BlachereScenery/MainTheorem.lean` | 1,107 |
| `verify/lean4/BlachereScenery/MissingCuts.lean` | 619 |
| `verify/lean4/BlachereScenery/Model.lean` | 1,562 |
| `verify/lean4/BlachereScenery/Unfolding.lean` | 1,005 |
| `verify/lean4/BlachereScenery.lean` | 5 |
| `verify/lean4/scripts/Audit.lean` | 258 |
| **Total (7 files)** | **5,692** |

## One-Click Reproduction

```bash
cd research/blachere-hollander-steif-scenery/verify/lean4
lake exe cache get
lake build
```

To print the exact axioms of the headline theorems after building:

```bash
lake env lean --stdin <<'EOF'
import BlachereScenery
#print axioms BlachereScenery.theorem1_cylinder_continuity
#print axioms BlachereScenery.theorem1_no_bad_configurations
#print axioms BlachereScenery.g_n_tower_bound
#print axioms BlachereScenery.theorem1_continuous_version
#print axioms BlachereSceneryAudit.nonvacuity_figure1_unfolding
#print axioms BlachereSceneryAudit.nonvacuity_lemma3_concrete
#print axioms BlachereSceneryAudit.nonvacuity_p_eq_one_exact
#print axioms BlachereSceneryAudit.nonvacuity_p_nine_tenths
EOF
```

## Review and Refereeing Status

- **Machine Verification:** Complete zero-`sorry` Lean 4 formalization compiled under `-DwarningAsError=true` with standard axioms only, alongside exact reproducible verification scripts in this directory.
- **Cross-Family AI Review:** Independent mathematical audit completed across distinct AI model families (OpenAI GPT-6 and Google Gemini).
- **Human Refereeing:** Human specialist refereeing remains pending.
