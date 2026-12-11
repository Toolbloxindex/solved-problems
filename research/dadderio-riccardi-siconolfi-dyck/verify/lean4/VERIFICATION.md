# Verification Report: `DAdderioDyck` (Lean 4.33.1)

## Summary

- **Target:** Conjectures 11.1, 11.3, and 11.4 (Section 11) of Michele D'Adderio, Roberto Riccardi, and Viola Siconolfi, *"Chromatic functions, interval orders and increasing forests"*, *Combinatorial Theory* **5** (2025), no. 1 (`doi:10.5070/C65165016`, `arXiv:2311.09685v1`), formalized from Tomás Correia (2026), *"Quasisymmetric Power-Sum Expansions and Composition Symmetry for Interval and Dyck Graphs"* (`doi:10.5281/zenodo.25075825`).
- **Outcome:** All three conjectures are proved completely from first principles with zero axiomatized external theorems:
  - Conjecture 11.4 (Theorem 1) and Conjecture 11.1 (Corollary 2) proved for every naturally labelled co-comparability graph (and hence every interval graph), via a first-principles proof of the Alexandersson-Sulzgruber expansion and the inversion-set-preserving sign-reversing involution on unimodal permutations.
  - Conjecture 11.3 proved on all Dyck graphs via **both** independent proofs: Proof 1 (Theorem 3, combining Conjecture 11.1 with a first-principles proof of Shareshian-Wachs Theorem 4.5 and recovering Athanasiadis's power-sum formula) and Proof 2 (Theorem 4, via the pairwise twin-orbit modular law, blockwise decomposition, flip identity, clique-union closed form, and a first-principles proof of Abreu-Nigro modular-law uniqueness, plus Remark 4.4 flip invariance).
  - Sharpness counterexamples (Section 5: `K_{1,3} ∈ IG_4 \ DG_4` refuting Conjecture 11.3 and `([3], {(0, 2)})` refuting Conjectures 11.1 and 11.4) proved constructively via kernel-checked proofs only.
- **Toolchain:** `leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- **Compiler Flags:** `-DwarningAsError=true`, `autoImplicit = false`, `relaxedAutoImplicit = false`.
- **Clean Rebuild Timing:** `real 122.77s` (`user 370.94s`, `sys 12.54s`), `Build completed successfully (3017 jobs)`, `0` warnings, `0` errors.
- **Total Lean 4 LOC:** `14,150` lines (`13,982` library lines across `DAdderioDyck.lean` + 8 submodules, plus `168` lines in `scripts/audit_axioms.lean`).

## File Inventory

| File | LOC | Contents |
|---|---|---|
| `DAdderioDyck.lean` | 8 | Library root importing all 8 submodules |
| `DAdderioDyck/Graphs.lean` | 548 | Naturally labelled co-comparability, interval, and Dyck graphs; graph flip; Hessenberg function bijection; clique unions; standardized induced subgraphs |
| `DAdderioDyck/PermStats.lean` | 843 | Compositions and partitions (`cset`, `rev`, `lambdaOf`, `zComp`), proper colorings, inversion/co-inversion statistics, Equation (2.1), unimodal and admissible segments, `NSet`, `NPoly`, `NPolyQ` |
| `DAdderioDyck/Involution.lean` | 1,473 | Single-block sign-reversing involution `phiSeg` (`phiSeg_spec`) and full-permutation co-inversion-preserving involution `PhiPerm` (`PhiPerm_spec`, `sum_unimodal_sign_eq_card_N`) |
| `DAdderioDyck/QSym.lean` | 3,886 | Degree-`n` quasisymmetric and symmetric functions (`M_basis`, `L_basis`, `Psi_basis`, `p_basis`, `m_basis`), first-principles Alexandersson-Sulzgruber theorem (`alexandersson_sulzgruber`), `p_λ = ∑ Ψ_α` (`p_eq_sum_Psi`), `Sym_n` spanning (`sym_eq_sum_p`), linear independence (`Psi_sum_ext_iff`), and `omegaQSym` involution |
| `DAdderioDyck/MainQSymTheorems.lean` | 2,146 | Lemma 3.1 (`omega_R_G_S_fundamental`), Theorem 1 (`conj_11_4_cocomp`, `conj_11_4_interval`), Corollary 2 (`conj_11_1_cocomp`, `conj_11_1_interval`), first-principles Shareshian-Wachs symmetry (`chiG_isSym_of_dyck`), Theorem 3 (`conj_11_3_from_sym`, `conj_11_3_dyck_proof1`), Athanasiadis power-sum formula (`athanasiadis_power_sum_formula`), and single-block flip identity (`single_block_flip_dyck`) |
| `DAdderioDyck/AbreuNigro.lean` | 1,363 | Type 1 and Type 2 Hessenberg modular triples, indecomposability, splitting, preimage clearing, and first-principles proof of Abreu-Nigro modular-law uniqueness (`abreu_nigro_uniqueness`) |
| `DAdderioDyck/ModularLaw.lean` | 2,278 | Proposition 4.1 pairwise twin-orbit modular law (`type1_modular_orbit`, `type1_modular_law`), Lemma 4.2 (`blockwise_decomp`, `flip_identity_dyck`), Theorem 4(b) (`hessenberg_type1_modular`, `hessenberg_type2_modular`), Proposition 4.3 (`clique_union_formula`), Theorem 4 (`conj_11_3_dyck_proof2`), and Remark 4.4 (`dyck_flip_invariance`) |
| `DAdderioDyck/Sharpness.lean` | 1,437 | Kernel-checked constructive sharpness counterexamples: Example 5.1 (`clawGraph`, `claw_NPoly_31`, `claw_NPoly_13`, `claw_sharpness`) and Example 5.2 (`nonCoCompGraph`, `nonCoComp_lhs_coeff`, `nonCoComp_rhs_coeff`, `nonCoComp_refutes_conj_11_1`, `nonCoComp_refutes_conj_11_4`) |
| `scripts/audit_axioms.lean` | 168 | Standalone axiom and verbatim signature audit (41 `#print axioms` checks + 10 verbatim `example` signature checks) |

## Reproducible Verification Commands

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 nice -n 10 lake build DAdderioDyck --offline
LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

## Hygiene Audit

- `sorry`: `0` occurrences
- `admit`: `0` occurrences
- Custom `axiom`: `0` occurrences
- `native_decide`: `0` occurrences
- `unsafe`: `0` occurrences
- `implemented_by`: `0` occurrences
- `@[extern`: `0` occurrences
- `partial def`: `0` occurrences
- `set_option`: `0` occurrences
- Unicode em dash (`U+2014`): `0` occurrences

## Verbatim Axiom Audit Output (`scripts/audit_axioms.lean`, exit 0, 0 warnings)

```text
'DAdderioDyck.conj_11_4_cocomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.conj_11_4_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.conj_11_4_over' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.conj_11_1_cocomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.conj_11_1_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.chiG_isSym_of_dyck' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.conj_11_3_from_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.conj_11_3_dyck_proof1' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.athanasiadis_power_sum_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.chiG_flip_eq_of_dyck' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.single_block_flip_dyck' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.type1_modular_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.type1_modular_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.blockwise_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.flip_identity_dyck' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.hessenberg_type1_modular' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.hessenberg_type2_modular' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.clique_union_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.abreu_nigro_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.conj_11_3_dyck_proof2' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.dyck_flip_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.claw_NPoly_31' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.claw_NPoly_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.claw_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.nonCoComp_lhs_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.nonCoComp_rhs_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.nonCoComp_refutes_conj_11_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.nonCoComp_refutes_conj_11_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.phiSeg_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.PhiPerm_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.sum_unimodal_sign_eq_card_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.omega_R_G_S_fundamental' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.Psi_sum_ext_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.single_part_AS' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.alexandersson_sulzgruber' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.p_eq_sum_Psi' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.sym_eq_sum_p' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.omegaQSym_L_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.omegaQSym_Psi_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.omegaQSym_p_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
'DAdderioDyck.omegaQSym_isSym' depends on axioms: [propext, Classical.choice, Quot.sound]
```
