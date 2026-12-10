# Statement Fidelity Check: `czabarka-dary-tree`

## 1. Original Conjecture & Open Question References
- **Conjecture 1 (disproved for all `d >= 3`):** Czabarka, Dossou-Olory, Szekely, and Wagner, *Discrete Mathematics* 343(2), 2020 (`arXiv:1802.03817v1`, Sec. 8): for fixed `d >= 2`, only binary `d`-ary trees satisfy `i_d(D) = i_{d+1}(D) = ...`.
- **Question 2 (answered affirmatively):** Dossou-Olory and Wagner, *Quaestiones Mathematicae* 42(6), 2019 (`arXiv:1802.06696v1`, Sec. 4): can `J(S)` be explicitly determined for a rooted topological tree `S` that is neither a star nor binary?

## 2. Formalization Scope (Complete End-to-End in Lean 4.33.1)
- Every mathematical object and theorem in Theorem 1 and Corollaries 1 and 2 is formalized from first principles with zero external assumptions:
  - `TopoTree`: finite rooted topological trees (every internal vertex has outdegree `m >= 2`); unordered rooted tree isomorphism `Iso`; arity predicates `IsDAry`, `IsStrictlyDAry`, `IsBinary`, `IsStar` matching CDSW (2020) and DW (2019) verbatim.
  - `restrictOpt`: literal leaf-induced subtree via LCA descent and outdegree-1 vertex suppression, proved `Iso`-invariant (`Iso.copyCount_eq`, `Iso.density_eq`).
  - `strictInducibility` (`i_d`), `dAryInducibility` (`I_d`), `topoInducibility` (`J`): defined directly as `Filter.limsup (TopoTree.density D) (treeFilter P)` over ALL trees in class `P` with `|T| -> infinity` (not redefined via witness families).
- Outside Lean scope: discussion-section comparisons with Muirhead bounds and 4-leaf small trees.

## 3. Verbatim Exported Headline Theorems
- `CzabarkaDaryTree.univ_copyCount_bound_nat` / `univ_copyCount_bound` / `univ_copyCount_bound_strict` (`UpperBound.lean`): `5808 * c(E_6^3, T) <= |T|^6 - |T|` for every `TopoTree` (strict for `|T| >= 2`).
- `CzabarkaDaryTree.completeTernary_copyCount_exact`, `completeTernary_density_asymp`, `completeTernary_density_tendsto` (`LowerBound.lean`): exact closed form, `15/121 + (711/968)*3^(-h) + O(3^(-2h))`, and limit `15/121` on `T_h^(3)`.
- `CzabarkaDaryTree.augTree_density_lower`, `augTree_density_tendsto` (`LowerBound.lean`): explicit strictly `d`-ary sequence achieving `>= 15/121 - 1440 / 3^h` and converging to `15/121` for every `d >= 3`.
- `CzabarkaDaryTree.inducibility_E63_exact`, `theorem_1_main` (`Inducibility.lean`): `i_d(E_6^3) = I_d(E_6^3) = J(E_6^3) = 15/121` for every `d >= 3`.
- `CzabarkaDaryTree.disproof_CDSW20_conj1` (`Inducibility.lean`): refutation of CDSW Conjecture 1 for every `d >= 3`.
- `CzabarkaDaryTree.affirmative_DW19_question2` (`Inducibility.lean`): `∃ S, ¬ S.IsStar ∧ ¬ S.IsBinary ∧ topoInducibility S = 15/121`.

## 4. Non-Vacuity & Definition Audit (< 5 min)
1. Inspect `TopoTree`, `Iso`, `restrictOpt`, `copyCount`, and `density` in `CzabarkaDaryTree/TopoTree.lean`, plus `copyCount_E63_node` in `CzabarkaDaryTree/Recursion.lean` (derived from `restrictOpt`, never axiomatized).
2. Inspect `treeFilter` and `inducibilityClass` in `CzabarkaDaryTree/Inducibility.lean` and `treeFilter_neBot_all` (non-triviality of all three filters for every `d >= 3`).
3. Verify concrete controls in `CzabarkaDaryTree/NonVacuity.lean`: `c(E_6^3, E_6^3) = 1`, `gamma(E_6^3, E_6^3) = 1`, `c(E_6^3, T_2^(3)) = 27`, `gamma(E_6^3, T_2^(3)) = 9/28`, `c(E_6^3, T_3^(3)) = 46737`, `c(E_6^3, C_6) = 0`, `augTree 4 _ 2` (strictly 4-ary, `13` leaves, `216` copies), and `i_2(E_6^3) = 0 != 15/121` (sharpness of `d >= 3`).

## 5. Axioms & Hygiene
- **Toolchain:** `leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, `-DwarningAsError=true`.
- **Axioms (`scripts/audit_axioms.lean`, 45 declarations):** strictly `[propext, Classical.choice, Quot.sound]` (or subset).
- **Hygiene:** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `set_option`, or `U+2014` in library sources.

## 6. One-Command Local Verification
```bash
LEAN_NUM_THREADS=2 nice -n 10 lake build CzabarkaDaryTree --offline && LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```
Expected: `0` warnings/errors, all 45 `#print axioms` strictly standard, all explicit `example` signature checks pass.
