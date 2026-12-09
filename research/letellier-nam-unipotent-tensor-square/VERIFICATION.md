# Verification Provenance: Unipotent Tensor Squares of Finite General Linear Groups

- **Archive DOI:** [10.5281/zenodo.24988303](https://doi.org/10.5281/zenodo.24988303)
- **Canonical Page:** [tomdco.com/research/letellier-nam-unipotent-tensor-square](https://www.tomdco.com/research/letellier-nam-unipotent-tensor-square)
- **Target Conjectures:** Letellier and Nam (*Algebraic Combinatorics* 8(4), 2025, `doi:10.5802/alco.434`), Conjectures 1.2 and 4.1 (both positivity and Steinberg vanishing clauses).
- **Lean 4 Bundle:** [`verify/lean4/`](verify/lean4/)
- **Lean Toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib Revision:** `0df444a360eaa60ab8c11dca51a86af692955474` (Mathlib v4.33.1)
- **Total Lean 4 LOC:** 8,182 lines across 8 files (6 core modules, root barrel, and audit script)
- **Compiler Policy:** `-DwarningAsError=true` (`0` errors, `0` warnings)

## Trust Hygiene and Axiom Audit

- **Forbidden Primitives:** `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`, `0 implemented_by`, `0 partial` in code.
- **`#print axioms` Verification:** All 32 audited declarations in `scripts/Audit.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` (with `titsD4_highest_root` and `titsA1_pos_root` using `[propext]`).

## Module Inventory

| Module | File | LOC | Contents |
| --- | --- | ---: | --- |
| Root | `verify/lean4/LetellierNam.lean` | 6 | Re-exports all 6 library modules |
| Partitions | `verify/lean4/LetellierNam/Partitions.lean` | 1,404 | `Part n`, `ceilHalf`, conjugation, dominance reversal, column parities, constructive Kostka positivity, integer unitriangular inversion (`invKostka`) |
| Highest Weight | `verify/lean4/LetellierNam/HighestWeight.lean` | 650 | `SymWedge2 d`, exterior multiplication map `phiExt`, `vEven`, `vBeta`, nonvanishing, Borel weight, and upper-unitriangular invariance |
| Specht Modules | `verify/lean4/LetellierNam/Specht.lean` | 1,454 | Tits form evaluations (`D_4`, `A_1`), groups `B`, `W`, `B ⋊ W`, complex `SpechtModule η` with unconditional irreducibility, and `M_mu_nontrivial` |
| Positivity | `verify/lean4/LetellierNam/Positivity.lean` | 1,127 | Self-duality via element-inverse conjugacy, `tensor_square_inv_nontrivial`, `M_tau_inv_nontrivial`, and unconditional `root_criterion_holds` |
| Steinberg Vanishing | `verify/lean4/LetellierNam/SteinbergVanishing.lean` | 2,153 | Finite-field `GLn F n`, partial flags, `dim_inter_firstSubspace`, Mackey/Harish-Chandra vanishing, explicit `K(J)`-orbit sign-reversing involution, unconditional `parabolic_tensor_steinberg_zero` and `unipotent_square_steinberg_zero` |
| Main Theorem | `verify/lean4/LetellierNam/MainTheorem.lean` | 1,180 | `UnipotentSystem F n`, `UnipotentSystem.trivial_eq`, `theorem1_positivity`, `theorem1_steinberg_vanishing`, `letellier_nam_conjectures_1_2_and_4_1`, and unconditional `unipotentSystem_two` witness |
| Audit Script | `verify/lean4/scripts/Audit.lean` | 208 | Concrete non-vacuity checks (`n = 2, 3, 4, 5` over `𝔽_2`, `𝔽_3`) and `#print axioms` on 32 theorems |
| **Total** | **8 files** | **8,182** | **0 sorry, 0 axiom, 0 native_decide, 0 warnings** |

## Headline Formalized Theorems

- `LetellierNam.root_criterion_holds`: unconditional representation-theoretic positivity criterion for every `μ, τ : Part n` with `μ.firstRow ≤ ceilHalf n`.
- `LetellierNam.parabolic_tensor_steinberg_zero` and `LetellierNam.unipotent_square_steinberg_zero`: unconditional Steinberg vanishing over every finite field `F` whenever `μ.firstRow > ceilHalf n` (proved directly from the Digne-Michel flag-complex definition of the Steinberg character via an explicit orbit involution).
- `LetellierNam.theorem1_positivity`, `LetellierNam.theorem1_steinberg_vanishing`, and `LetellierNam.letellier_nam_conjectures_1_2_and_4_1`: full equivalence `μ.firstRow ≤ ceilHalf n ↔ ∀ τ, 0 < (charInner (U μ * U μ) (U τ)).re` from `UnipotentSystem F n`.
- `LetellierNam.unipotentSystem_two`: unconditional inhabitant of `UnipotentSystem F 2` for every finite field `F`, confirming non-vacuity.

### Scope Boundary

All combinatorial, highest-weight, Specht-module, self-duality, flag-orbit, and Steinberg vanishing arguments are proved unconditionally with zero global axioms. The two cited external published theorems (Green-Macdonald's Young rule for parabolic permutation characters and Letellier-Nam 2025 Theorem 2.10 for the `(D_4)^r × (A_1)^s` root multiset) are packaged explicitly as fields of `structure UnipotentSystem F n`, never as global axioms.

## One-Click Reproduction

```bash
cd research/letellier-nam-unipotent-tensor-square/verify/lean4
lake exe cache get
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

## Review and Refereeing Status

- **Machine Verification:** Complete zero-`sorry` Lean 4 formalization compiled under `-DwarningAsError=true` with standard axioms only, alongside exact finite checks in [`REPLAY.md`](REPLAY.md).
- **Cross-Family AI Review:** Independent mathematical review and separate computations completed across OpenAI GPT-6 and Google Gemini.
- **Human Refereeing:** Human specialist refereeing remains pending.
