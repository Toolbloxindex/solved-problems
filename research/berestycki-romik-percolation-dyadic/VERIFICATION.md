# Verification Provenance: Dyadic Integrality of the Half-Plane Percolation Kernel

- **Archive DOI:** [10.5281/zenodo.24988005](https://doi.org/10.5281/zenodo.24988005)
- **Canonical Page:** [tomdco.com/research/berestycki-romik-percolation-dyadic](https://www.tomdco.com/research/berestycki-romik-percolation-dyadic)
- **Target Conjectures:** Akyazi-Zavadski, Berestycki, and Chhita (2026, `arXiv:2611.26570v1`) Conjecture 6.1; Romik (2013/2014) Conjecture 1.3 on dyadic rationality of half-plane nested-arch probabilities $F_k$.
- **Lean 4 Bundle:** [`verify/lean4/`](verify/lean4/)
- **Lean Toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib Revision:** `0df444a360eaa60ab8c11dca51a86af692955474` (Mathlib v4.33.1)
- **Total Lean 4 LOC:** 8,439 lines across 7 files
- **Compiler Policy:** `-DwarningAsError=true` (`0` errors, `0` warnings)

## Trust Hygiene and Axiom Audit

- **Forbidden Primitives:** `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`, `0 implemented_by`, `0 partial`.
- **`#print axioms` Verification:** All 30 audited declarations depend strictly on the standard Lean 4 and Mathlib foundational axioms `[propext, Classical.choice, Quot.sound]`.

## Module Inventory

| Module | File | LOC | Contents |
| --- | --- | ---: | --- |
| Root | `verify/lean4/BerestyckiRomik.lean` | 6 | Re-exports all 6 library modules |
| Core Definitions | `verify/lean4/BerestyckiRomik/Defs.lean` | 829 | Verbatim `X1`, `H_inf_gt`, `H_inf`, `K`, `D_poly`, `P_poly`, `R_func`, `F_basis`, `G_basis`, `odd_catalan_iff`, and exact kernel controls |
| Formal Residues | `verify/lean4/BerestyckiRomik/FormalResidues.lean` | 758 | Formal power-series calculus in `ℚ⟦X⟧`, exact-derivative vanishing, and Lagrange-Burmann change of variables |
| Lemma 3 | `verify/lean4/BerestyckiRomik/Lemma3.lean` | 2,245 | Exact tables `B_coeff`, `L_coeff`, polynomial identities, and all three Lemma 3 identities (`lemma3_pos_int`, `lemma3_half_int`, `lemma3_neg_int`) |
| Pole Evaluations | `verify/lean4/BerestyckiRomik/PoleEvaluations.lean` | 2,019 | Integer residue tables `d_res`, `e_res` and all four pole theorems (`P_poly_eval_zero`, `P_poly_eval_pos_int`, `P_poly_eval_neg_int`, `P_poly_eval_half_int`) |
| Theorem 1 and Sharpness | `verify/lean4/BerestyckiRomik/CatalanExpansion.lean` | 1,259 | Unit-triangular Catalan inversion, `K_integral_expansion`, `conjecture_6_1`, `K_20_12_odd`, `K_20_12_eq`, `conjecture_6_1_sharp`, `conjecture_6_1_exponent_optimal` |
| Pfaffian and Corollary 2 | `verify/lean4/BerestyckiRomik/Pfaffian.lean` | 1,323 | Computable Pfaffian `pfaffian`, Cayley's identity `pfaffian_sq_eq_det`, inverse-Kasteleyn matrix `M_k`, `romik_dyadic_rationality`, and Table 1 controls `3/8`, `59/1024` |
| **Total** | **7 files** | **8,439** | **0 sorry, 0 axiom, 0 native_decide, 0 warnings** |

## Headline Formalized Theorems

- `BerestyckiRomik.conjecture_6_1`: for all natural numbers `1 ≤ c₂ < c₁`, `∃ m : ℤ, (2 : ℚ) ^ (2 * c₁ + 2 * c₂ - 2) * H_inf c₁ c₂ = (m : ℚ)`.
- `BerestyckiRomik.K_20_12_eq`, `BerestyckiRomik.K_20_12_odd`, `BerestyckiRomik.conjecture_6_1_sharp`, `BerestyckiRomik.conjecture_6_1_exponent_optimal`: exact certified sharpness `2^62 * H_inf 20 12 = 146600678376026875` (odd), non-integrality at exponent `61`, and impossibility of any uniform exponent reduction.
- `BerestyckiRomik.pfaffian_sq_eq_det`: Cayley's Pfaffian-determinant theorem `(pfaffian k A)^2 = A.det` for all `2k × 2k` skew-symmetric rational matrices `A`.
- `BerestyckiRomik.romik_dyadic_rationality`: for all `k : ℕ`, `∃ m : ℤ, (2 : ℚ) ^ (4 * k ^ 2 + 2 * k) * P_H_Fk k = (m : ℚ)`, certified with Table 1 checks `P_H_Fk_one` (`3/8`) and `P_H_Fk_two` (`59/1024`).

### Scope Boundary

The formalization starts from the published closed-form limiting half-plane inverse-Kasteleyn formula of Akyazi-Zavadski, Berestycki, and Chhita (`arXiv:2611.26570v1`, Cor. 4.2, Lem. 4.3, eqs. 5.27 and 5.28), matching the exact scope of the preprint. The finite-`N` scaling limit identification `H_∞ = lim H_N` and `P_H(F_k) = Pf(M_k)` are cited from that source.

## One-Click Reproduction

```bash
cd research/berestycki-romik-percolation-dyadic/verify/lean4
lake exe cache get
lake build
```

To print the exact axioms of the headline theorems after building:

```bash
lake env lean --stdin <<'EOF'
import BerestyckiRomik
#print axioms BerestyckiRomik.conjecture_6_1
#print axioms BerestyckiRomik.K_20_12_eq
#print axioms BerestyckiRomik.conjecture_6_1_sharp
#print axioms BerestyckiRomik.conjecture_6_1_exponent_optimal
#print axioms BerestyckiRomik.pfaffian_sq_eq_det
#print axioms BerestyckiRomik.romik_dyadic_rationality
EOF
```

## Review and Refereeing Status

- **Machine Verification:** Complete zero-`sorry` Lean 4 formalization compiled under `-DwarningAsError=true` with standard axioms only, alongside exact integer/rational Python replay scripts in [`REPLAY.md`](REPLAY.md).
- **Cross-Family AI Review:** Independent mathematical audit and separate arithmetic cross-checks completed across multiple AI model families (OpenAI GPT-6 and Google Gemini).
- **Human Refereeing:** Human specialist refereeing remains pending.
