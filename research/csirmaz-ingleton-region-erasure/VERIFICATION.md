# Verification Provenance: Stabilization Strictly Enlarges the Ingleton Region of a Fair Bit

- **Archive DOI:** [10.5281/zenodo.24988103](https://doi.org/10.5281/zenodo.24988103)
- **Canonical Page:** [tomdco.com/research/csirmaz-ingleton-region-erasure](https://www.tomdco.com/research/csirmaz-ingleton-region-erasure)
- **Target Conjectures:** Laszlo Csirmaz and Elod P. Csirmaz, *On the Structure and Geometry of the Ingleton Region for Pairs of Random Variables* (`arXiv:2612.04559v2`, Section 7): full resolution of Conjecture 3 plus `z = 0` boundary components toward Conjecture 2.
- **Lean 4 Bundle:** [`verify/lean4/`](verify/lean4/)
- **Lean Toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib Revision:** `0df444a360eaa60ab8c11dca51a86af692955474` (Mathlib v4.33.1)
- **Total Lean 4 LOC:** 2,482 lines across 2 standalone modules
- **Compiler Policy:** `-DwarningAsError=true` (`0` errors, `0` warnings)

## Trust Hygiene and Axiom Audit

- **Forbidden Primitives:** `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`, `0 implemented_by`, `0 partial` in code.
- **`#print axioms` Verification:** All 10 exported top-level theorems (4 in `CsirmazConj3.lean` and 6 in `CsirmazConj2Z0.lean`, printed directly at the end of each file during `lake build`) depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Module Inventory

| Module | File | LOC | Contents |
| --- | --- | ---: | --- |
| Conjecture 3 | `verify/lean4/CsirmazConj3.lean` | 1,390 | From-scratch Shannon entropy (`Hnat`, `Hbits`), finite Pinsker's inequality, verbatim Definition 1 `FairBitLaw`, topological closures `W_half` and `W_half_stab`, separating inequality `csirmaz_conj3_ineq`, midpoint bound `1 / (128 * ln 2)`, two-copy witness, and `csirmaz_conj3` |
| Conjecture 2 (`z = 0` Boundary) | `verify/lean4/CsirmazConj2Z0.lean` | 1,092 | Strict monotonicity of `f_nat`, exact `z = 0` achievability `z0_sufficiency` via a `3 × 2` `FairBitLaw`, symmetric frontier witness, binary-`C` face theorem `binary_face_ineq`, and power-series-free elementary proofs `lemma15_Q1_neg` and `lemma15_phi_deriv_num_pos` |
| **Total** | **2 files** | **2,482** | **0 sorry, 0 axiom, 0 native_decide, 0 warnings** |

## Headline Formalized Theorems

- `CsirmazConj3.csirmaz_conj3_ineq`: for every point `p ∈ W_half`, `(1 - p.1)^2 * (1 - p.2.1)^2 ≤ 4 * Real.log 2 * (p.1 + p.2.1 + 2 * p.2.2 - 1)`.
- `CsirmazConj3.csirmaz_midpoint_lower_bound`: every `(1/2, 1/2, z) ∈ W_half` satisfies `1 / (128 * Real.log 2) ≤ z`.
- `CsirmazConj3.midpoint_mem_W_half_stab`: explicit two-copy witness proving `(1/2, 1/2, 0) ∈ W_half_stab`.
- `CsirmazConj3.csirmaz_conj3`: strict subset `W_half ⊂ W_half_stab`, settling Conjecture 3 verbatim for arbitrary finite auxiliary alphabets `(C, D)`.
- `CsirmazConj2Z0.strictMonoOn_f_nat`, `CsirmazConj2Z0.z0_sufficiency`, `CsirmazConj2Z0.z0_symmetric_frontier_mem_W_half`, `CsirmazConj2Z0.binary_face_ineq`, `CsirmazConj2Z0.lemma15_Q1_neg`, `CsirmazConj2Z0.lemma15_phi_deriv_num_pos`: exact `z = 0` achievability curve and hyperbolic inequalities toward Conjecture 2.

### Scope Boundary

`CsirmazConj3.lean` formalizes the complete proof of Conjecture 3 verbatim from Definition 1 without external information-theory packages. `CsirmazConj2Z0.lean` formalizes the exact `z = 0` boundary sufficiency curve, binary-face inequality, and elementary hyperbolic lemmas; the full `z > 0` envelope of Conjecture 2 remains outside the Lean 4 formalization.

## One-Click Reproduction

```bash
cd research/csirmaz-ingleton-region-erasure/verify/lean4
lake exe cache get
lake build
```

Both modules end with `#print axioms` commands for all 10 top-level theorems, so `lake build` directly outputs the full axiom audit.

## Review and Refereeing Status

- **Machine Verification:** Complete zero-`sorry` Lean 4 formalization compiled under `-DwarningAsError=true` with standard axioms only, alongside numerical verification scripts in [`REPLAY.md`](REPLAY.md).
- **Cross-Family AI Review:** Independent mathematical review, separate checks, and Lean 4 formalization completed across OpenAI GPT-6 and Google Gemini.
- **Human Refereeing:** Human specialist refereeing remains pending.
