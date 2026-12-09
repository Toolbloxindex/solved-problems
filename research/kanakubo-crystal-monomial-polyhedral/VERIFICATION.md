# Verification Provenance: Monomial Crystal Polyhedral Realizations for All Symmetrizable Kac-Moody Algebras

- **Archive DOI:** [10.5281/zenodo.24988160](https://doi.org/10.5281/zenodo.24988160)
- **Canonical Page:** [tomdco.com/research/kanakubo-crystal-monomial-polyhedral](https://www.tomdco.com/research/kanakubo-crystal-monomial-polyhedral)
- **Target Conjecture:** Yuki Kanakubo (*Algebraic Combinatorics* 9(5), 2026, `doi:10.5802/alco.518`), Conjecture 4.1 for all symmetrizable generalized Cartan matrices and all adapted sequences.
- **Lean 4 Bundle:** [`verify/lean4/`](verify/lean4/)
- **Lean Toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib Revision:** `0df444a360eaa60ab8c11dca51a86af692955474` (Mathlib v4.33.1)
- **Total Lean 4 LOC:** 5,512 lines across 9 files (8 library modules and 1 audit script)
- **Compiler Policy:** `-DwarningAsError=true` (`0` errors, `0` warnings)

## Trust Hygiene and Axiom Audit

- **Forbidden Primitives:** `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`, `0 implemented_by`, `0 partial`.
- **`#print axioms` Verification:** All 27 audited declarations in `scripts/Audit.lean` (24 core theorems and 3 concrete Cartan-type witnesses) depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Module Inventory

| Module | File | LOC | Contents |
| --- | --- | ---: | --- |
| Root | `verify/lean4/Kanakubo.lean` | 27 | Re-exports all 7 library submodules |
| Cartan Matrices | `verify/lean4/Kanakubo/Cartan.lean` | 274 | `GCM`, `SymmGCM`, Langlands dual `GCM.transpose`, `IsSymmetrizableOver`, and `hasNatSymmetrizer_of_field` |
| Adapted Sequences | `verify/lean4/Kanakubo/Adapted.lean` | 837 | `IsValidSeq`, `indexEquiv`, `IsAdapted`, `betaDouble`, `betaSingle`, linear independence, `unitAction`, `nzOp`, `PosOrbit`, `SignedOrbit` |
| Monomial Crystal | `verify/lean4/Kanakubo/MonomialCrystal.lean` | 975 | `LaurentMonomial`, `trop`, `dualRootFactor`, Kashiwara operators, Kanakubo Lemma 3.2(1)-(3), and `lemma3_orbit_eq` |
| Mesh Quiver | `verify/lean4/Kanakubo/MeshQuiver.lean` | 814 | Repetition quiver, `QPath` acyclicity and finiteness, free path spaces, mesh ideal `meshSub`, `PathRep`, and exactness of the three-term complex |
| Symmetric Orbit | `verify/lean4/Kanakubo/SymmetricOrbit.lean` | 915 | Subrepresentation dimension inequalities, positive and negative unit-action moves, `symmetric_proposition4`, and `symmetric_orbit_summary` |
| Folding Descent | `verify/lean4/Kanakubo/Folding.lean` | 733 | Block stub-matching `unfoldGCM`, unfolded adapted sequence `unfoldSeq`, coefficient-sum folding `foldForm`, `foldForm_beta`, and `kanakubo_criterion_21` |
| Polyhedral Cone | `verify/lean4/Kanakubo/PolyhedralCone.lean` | 808 | Nakashima-Zelevinsky crystal `ℤ^∞_ι`, `ImKashiwara`, `imKashiwara_eq_sigmaPrime`, `kanakubo_conjecture_4_1`, and `kanakubo_conjecture_4_1_embedding` |
| Audit Script | `verify/lean4/scripts/Audit.lean` | 129 | `#print axioms` on 27 declarations and concrete witnesses in finite `B_2`, twisted affine `A_2^(2)`, and indefinite hyperbolic type |
| **Total** | **9 files** | **5,512** | **0 sorry, 0 axiom, 0 native_decide, 0 warnings** |

## Headline Formalized Theorems

- `Kanakubo.GCM.hasNatSymmetrizer_of_field`: every finite generalized Cartan matrix symmetrizable over an arbitrary linearly ordered field admits a positive integer symmetrizer.
- `Kanakubo.symmetric_proposition4` and `Kanakubo.symmetric_orbit_summary`: full symmetric-type closure via finite-dimensional quotients of repetition-quiver path representations.
- `Kanakubo.kanakubo_criterion_21`: descent of signed unit-action closure and `Ξ'`-positivity to every symmetrizable generalized Cartan matrix via block unfolding and coefficient-sum folding.
- `Kanakubo.kanakubo_conjecture_4_1` and `Kanakubo.kanakubo_conjecture_4_1_embedding`: full proof of Kanakubo Conjecture 4.1 (`Im(Ψ_ι) = Σ'_ι = Σ_ι` and `U^+(b) = U(b) = Trop(M_{s,k,ι})`) for every finite index set, every symmetrizable generalized Cartan matrix, and every adapted sequence.

### Scope Boundary

No hypotheses are narrowed: the formalization covers all finite, affine, twisted affine, and indefinite/hyperbolic symmetrizable generalized Cartan matrices over any linearly ordered field of symmetrizers, and all adapted sequences. Non-vacuity is witnessed in `scripts/Audit.lean` by explicit instantiations `witness_finite_B2`, `witness_twisted_affine_A2_2`, and `witness_indefinite_hyperbolic`.

## One-Click Reproduction

```bash
cd research/kanakubo-crystal-monomial-polyhedral/verify/lean4
lake exe cache get
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

## Review and Refereeing Status

- **Machine Verification:** Complete zero-`sorry` Lean 4 formalization compiled under `-DwarningAsError=true` with standard axioms only, alongside bounded exact verification scripts in [`v2/REPLAY.md`](v2/REPLAY.md).
- **Cross-Family AI Review:** Independent mathematical review, stress tests, and Lean 4 formalization completed across OpenAI GPT-6 and Google Gemini.
- **Human Refereeing:** Human specialist refereeing remains pending.
