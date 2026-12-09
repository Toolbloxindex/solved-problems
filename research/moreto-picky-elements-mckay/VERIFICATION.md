# Verification Provenance: Infinite Solvable Counterexamples to Moreto's Global Picky Conjectures

- **Archive DOI:** [10.5281/zenodo.24988132](https://doi.org/10.5281/zenodo.24988132)
- **Canonical Page:** [tomdco.com/research/moreto-picky-elements-mckay](https://www.tomdco.com/research/moreto-picky-elements-mckay)
- **Target Conjectures:** Alexander Moreto, *Alperin's Main Problem of Block Theory* (`arXiv:2605.11988v3`, 2026), Conjectures 2.4 and 2.5.
- **Lean 4 Bundle:** [`verify/lean4/`](verify/lean4/)
- **Lean Toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib Revision:** `0df444a360eaa60ab8c11dca51a86af692955474` (Mathlib v4.33.1)
- **Total Lean 4 LOC:** 6,313 lines across 8 files (7 library files and 1 audit script)
- **Compiler Policy:** `-DwarningAsError=true` (`0` errors, `0` warnings)

## Trust Hygiene and Axiom Audit

- **Forbidden Primitives:** `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`, `0 implemented_by`, `0 partial` in code.
- **`#print axioms` Verification:** All 43 audited declarations in `scripts/Audit.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Module Inventory

| Module | File | LOC | Contents |
| --- | --- | ---: | --- |
| Root | `verify/lean4/MoretoPicky.lean` | 6 | Re-exports all 6 library submodules |
| Linear Helpers | `verify/lean4/MoretoPicky/LinearHelpers.lean` | 194 | Finite-dimensional complex linear algebra, Kronecker/trace lemmas, and `isotypicComponent` decomposition |
| Core Definitions | `verify/lean4/MoretoPicky/Defs.lean` | 814 | Verbatim `Irr`, `IrrX`, `IsPicky`, `MoretoConjecture24`, `MoretoConjecture24_solvable`, `MoretoConjecture25`, `FDRep` equivalence, and character completeness engine |
| Group Family | `verify/lean4/MoretoPicky/Groups.lean` | 890 | `Q8`, `Heisenberg m`, `FactorT m`, `GroupG m`, `FactorB`, `GroupH`, solvability, orders, pairwise non-isomorphism, Sylow 2-subgroup `sylowP m`, pickiness, and `normalizerPEquiv m` |
| Wreath Characters | `verify/lean4/MoretoPicky/WreathChars.lean` | 1,176 | Complete orthonormal complex matrix representations for cyclic 3-wreath products `Wreath3 J` and exact base-support counting identity |
| Factor Characters | `verify/lean4/MoretoPicky/FactorChars.lean` | 2,060 | Complete orthonormal complex character tables of `Q8`, `FactorB`, and `FactorT m` for all `m : ℕ` via explicit Schrodinger-Weil matrices |
| Main Theorem | `verify/lean4/MoretoPicky/MainTheorem.lean` | 1,058 | Exact subset counts (`0, 932, 1040, 1100` in `G_m` vs `0, 932, 1040, 1148` in `N_{G_m}(P_m)` for all odd `m`), infinite family theorem, and disproofs of Conjectures 2.4 and 2.5 |
| Audit Script | `verify/lean4/scripts/Audit.lean` | 115 | `#print axioms` on 43 declarations and concrete non-vacuity checks at `m = 1` (`|G_1| = 30,233,088`) and `m = 3` |
| **Total** | **8 files** | **6,313** | **0 sorry, 0 axiom, 0 native_decide, 0 warnings** |

## Headline Formalized Theorems

- `MoretoPicky.theorem1_moreto_counterexample`: for every odd natural number `m`, `GroupG m` is finite and solvable of order `3 * (8 * 3 ^ (2 * m + 1)) ^ 3`, has a non-normal Sylow 2-subgroup `sylowP m` of order `512`, admits a 3-element picky subset `witnessSetG m`, and has exact counts `0, 932, 1040, 1100` in `G_m` versus `0, 932, 1040, 1148` in `N_{G_m}(P_m)` by subset size.
- `MoretoPicky.infinite_solvable_counterexamples`: infinitely many pairwise non-isomorphic solvable counterexamples `GroupG (2 * k + 1)`.
- `MoretoPicky.not_moretoConjecture24_solvable`, `MoretoPicky.not_moretoConjecture24`, and `MoretoPicky.not_moretoConjecture25`: direct verbatim disproofs of Moreto's Conjectures 2.4 (already for solvable groups) and 2.5.

### Scope Boundary

The formalization proves the entire infinite counterexample family for every odd `m ≥ 1` with zero external character-theory axioms. Every irreducible character is constructed constructively as a complex matrix representation, proved orthonormal, and certified complete by exact sum-of-squares exhaustion `∑ d^2 = |G|` via `Irr_eq_range_of_sum_sq_eq_card`, together with `mem_Irr_iff_exists_fdRep` linking `Irr G` directly to Mathlib's `CategoryTheory.Simple` objects in `FDRep.{0} ℂ G`.

## One-Click Reproduction

```bash
cd research/moreto-picky-elements-mckay/verify/lean4
lake exe cache get
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

## Review and Refereeing Status

- **Machine Verification:** Complete zero-`sorry` Lean 4 formalization compiled under `-DwarningAsError=true` with standard axioms only, alongside independent GAP and Python verification scripts in [`REPLAY.md`](REPLAY.md).
- **Cross-Family AI Review:** Independent mathematical review, GAP replay, and Lean 4 formalization completed across OpenAI GPT-6 and Google Gemini.
- **Human Refereeing:** Human specialist refereeing remains pending.
