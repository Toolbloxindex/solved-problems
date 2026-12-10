# Lean 4 Verification Report: Exact Topological Inducibility of `E_6^3` and Disproof of the Arity-Dependence Conjecture

## 1. Executive Summary

This Lean 4 formalization provides a complete, machine-checked, unconditional proof of **Theorem 1** (universal copy-count bound, exact complete-ternary closed form and asymptotics, and exact degree-restricted and unrestricted inducibilities) together with **Corollary 1** (disproof of Conjecture 1 of Czabarka, Dossou-Olory, Szekely, and Wagner, *Discrete Mathematics* 343(2), 2020, `arXiv:1802.03817v1`, Sec. 8, for every `d >= 3`) and **Corollary 2** (affirmative resolution of Question 2 of Dossou-Olory and Wagner, *Quaestiones Mathematicae* 42(6), 2019, `arXiv:1802.06696v1`, Sec. 4).

For the 6-leaf even ternary phylogenetic tree `E_6^3 = (C_2, C_2, C_2)` whose root has three cherry (`C_2`) children, the formalization establishes from first principles:

1. **Theorem 1(a) (Universal Copy-Count Bound):** Every finite rooted topological tree `T` with `n = |T| >= 1` leaves and arbitrary internal outdegrees satisfies `5808 * c(E_6^3, T) <= n^6 - n` (equivalently `c(E_6^3, T) <= (n^6 - n) / 5808`), with strict inequality for every `n >= 2`, finite density bound Eq. (4) for `n >= 6`, and asymptotic upper bound `J(E_6^3) <= 15/121`.
2. **Theorem 1(b) (Complete Ternary Exact Formula and Strictly `d`-ary Lower Bounds):** Complete ternary trees `T_h^(3)` (`n = 3^h` leaves) satisfy the exact closed form
   `c(E_6^3, T_h^(3)) = (n^6 - n)/5808 - (n^5 - n)/640 + (n^4 - n)/208 - (n^3 - n)/192`,
   the exact asymptotic expansion `gamma(E_6^3, T_h^(3)) = 15/121 + (711/968) * 3^(-h) + O(3^(-2h))`, and `gamma(E_6^3, T_h^(3)) -> 15/121`. Moreover, for every integer `d >= 3`, the explicit strictly `d`-ary tree sequence `augTree d hd h` satisfies `gamma(E_6^3, augTree d hd h) >= 15/121 - 1440 / 3^h` for all `h >= 2` and converges to `15/121`, proving `i_d(E_6^3) >= 15/121`.
3. **Theorem 1(c) & Corollaries 1 and 2:** For every `d >= 3`, `i_d(E_6^3) = I_d(E_6^3) = J(E_6^3) = 15/121`, refuting Conjecture 1 of Czabarka et al. (2020) across every nontrivial arity `d >= 3` and answering Question 2 of Dossou-Olory and Wagner (2019) affirmatively.
4. **Concrete Non-Vacuity & Sharpness Controls:** `c(E_6^3, E_6^3) = 1`, `gamma(E_6^3, E_6^3) = 1`, `c(E_6^3, T_2^(3)) = 27`, `gamma(E_6^3, T_2^(3)) = 9/28`, `c(E_6^3, T_3^(3)) = 46737`, `c(E_6^3, C_6) = 0`, `augTree 4 _ 2` is strictly 4-ary with `13` leaves and `216` copies of `E_6^3`, `i_2(E_6^3) = 0 != 15/121` (`d >= 3` is sharp), and all three class filters are `NeBot`.

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/audit_axioms.lean` |
| Total Library LOC (8 `.lean` files) | `3,358` LOC (`3,517` LOC including `scripts/audit_axioms.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `61.90s` (`1,683` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/audit_axioms.lean`) | `2.89s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `64.79s` |
| Kernel Axioms (`#print axioms`, 45 declarations) | Strictly `[propext, Classical.choice, Quot.sound]` (or subset) |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `set_option`) | `0` hits in all library sources |
| Em-Dash Scan (`U+2014`) | `0` hits across all `.lean` and `.md` files |

---

## 2. Reproducing the Verification

From the project root directory (with `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 nice -n 10 lake build CzabarkaDaryTree --offline
LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean
```

Note: `lakefile.toml` specifies `moreLeanArgs = ["-DwarningAsError=true"]` on the `CzabarkaDaryTree` library target. If reproducing against a freshly fetched Mathlib cache instead of a local package directory, remove the local `packagesDir` line in `lakefile.toml` and drop `--offline`.

---

## 3. Module Inventory & LOC

| File | LOC | Mathematical Role |
|---|---:|---|
| `CzabarkaDaryTree/TopoTree.lean` | 850 | Rooted topological trees `TopoTree` (internal outdegree `>= 2`), `Leaf`, `leafCount`, `IsDAry`, `IsStrictlyDAry`, `IsBinary`, `IsStar`, `C2`, `star`, `E63`, unordered rooted tree isomorphism `Iso`, leaf-induced subtree `restrictOpt` (LCA descent + outdegree-1 suppression) with faithfulness invariants (`restrictOpt_isSome_iff`, `restrictOpt_leafCount`, `restrictOpt_univ`), `copyCount`, `density`, and `Iso`-invariance (`Iso.copyCount_eq`, `Iso.density_eq`). |
| `CzabarkaDaryTree/Recursion.lean` | 354 | Child lifting `liftChild`, Lemma 1 (`copyCount_E63_node`: exact root-splitting recursion proved directly against `restrictOpt` and `Iso`), and vanishing on binary trees and stars (`copyCount_E63_of_isBinary`, `copyCount_E63_of_isStar`). |
| `CzabarkaDaryTree/Inequality.lean` | 786 | Polymorphic `Finset` sums `sum1`, `sum6`, `eSq` over `ℤ`, Lemma 2 (`merging_lemma`), exact integer SOS identity `six_orbit_sos_identity` (`36+90+60+90+360+90 = 726`), Lemma 3 (`six_orbit_amgm`, `six_orbit_amgm_eq_iff`), and Proposition 7 (`homog_degree6_bound`, `homog_degree6_strict_of_card_two`, `homog_degree6_eq_iff`). |
| `CzabarkaDaryTree/UpperBound.lean` | 330 | Theorem 1(a) in `ℤ`, `ℕ`, and `ℝ` (`univ_copyCount_bound_int`, `univ_copyCount_bound_nat`, `univ_copyCount_bound`, plus strictness for `|T| >= 2`), Eq. (4) finite density bound (`density_E63_le_finite`), explicit `O(1/|T|)` bound (`density_E63_le_explicit`), and asymptotic upper bound (`density_E63_le_asymptotic`). |
| `CzabarkaDaryTree/LowerBound.lean` | 631 | `completeBinary`, `completeTernary` (`T_h^(3)`), Theorem 1(b) Eq. (2) (`completeTernary_copyCount_exact`), Eq. (3) (`completeTernary_density_asymp`), `completeTernary_density_tendsto`, strictly `d`-ary augmentation `augTree d hd h`, inductive lower bound (`augTree_copyCount_lower`, `augTree_density_lower`), and `augTree_density_tendsto`. |
| `CzabarkaDaryTree/Inducibility.lean` | 289 | `treeFilter`, `inducibilityClass`, `strictInducibility` (`i_d`), `dAryInducibility` (`I_d`), `topoInducibility` (`J`), `NeBot` proofs, Theorem 1(c) (`inducibility_E63_exact`), unified `theorem_1_main`, Corollary 1 (`disproof_CDSW20_conj1`), Corollary 2 (`affirmative_DW19_question2`), and sharpness at `d = 2` (`strictInducibility_two_E63`, `dAryInducibility_two_E63`). |
| `CzabarkaDaryTree/NonVacuity.lean` | 111 | Concrete kernel-verified control evaluations (`copyCount_E63_self`, `density_E63_self`, `copyCount_E63_T2`, `density_E63_T2`, `copyCount_E63_T3`, `copyCount_E63_star6`, `strictInducibility_two_E63_ne`, `augTree_d4_h2_control`, `treeFilter_neBot_all`). |
| `CzabarkaDaryTree.lean` | 7 | Root library aggregator importing all 7 modules. |
| `scripts/audit_axioms.lean` | 159 | Independent `#print axioms` audit on 45 declarations plus explicit verbatim signature and non-vacuity control checks. |
| **Total** | **3,517** | (`3,358` library LOC + `159` audit script LOC) |

---

## 4. Literal Model Definitions (`TopoTree.lean` & `Inducibility.lean`)

```lean
inductive TopoTree : Type where
  | leaf : TopoTree
  | node (m : ℕ) (hm : 2 ≤ m) (ch : Fin m → TopoTree) : TopoTree

inductive TopoTree.Iso : TopoTree → TopoTree → Prop where
  | leaf : Iso .leaf .leaf
  | node {m₁ m₂ : ℕ} {h₁ : 2 ≤ m₁} {h₂ : 2 ≤ m₂}
      {ch₁ : Fin m₁ → TopoTree} {ch₂ : Fin m₂ → TopoTree}
      (e : Fin m₁ ≃ Fin m₂)
      (hch : ∀ i : Fin m₁, Iso (ch₁ i) (ch₂ (e i))) :
      Iso (.node m₁ h₁ ch₁) (.node m₂ h₂ ch₂)

def TopoTree.IsDAry (d : ℕ) : TopoTree → Prop
  | .leaf => True
  | .node m _ ch => m ≤ d ∧ ∀ i, (ch i).IsDAry d

def TopoTree.IsStrictlyDAry (d : ℕ) : TopoTree → Prop
  | .leaf => True
  | .node m _ ch => m = d ∧ ∀ i, (ch i).IsStrictlyDAry d

def TopoTree.IsBinary (T : TopoTree) : Prop := T.IsDAry 2

def TopoTree.IsStar : TopoTree → Prop
  | .leaf => True
  | .node _ _ ch => ∀ i, ch i = .leaf

def TopoTree.C2 : TopoTree := .node 2 (by omega) (fun _ => .leaf)
def TopoTree.E63 : TopoTree := .node 3 (by omega) (fun _ => .C2)

open scoped Classical in
noncomputable def TopoTree.copyCount (D T : TopoTree) : ℕ :=
  ((Finset.univ : Finset T.Leaf).powersetCard D.leafCount |>.filter
    (fun S => ∃ t, T.restrictOpt S = some t ∧ t.Iso D)).card

noncomputable def TopoTree.density (D T : TopoTree) : ℝ :=
  (copyCount D T : ℝ) / (Nat.choose T.leafCount D.leafCount : ℝ)

def treeFilter (P : TopoTree → Prop) : Filter TopoTree :=
  Filter.comap TopoTree.leafCount Filter.atTop ⊓ Filter.principal {T | P T}

noncomputable def inducibilityClass (P : TopoTree → Prop) (D : TopoTree) : ℝ :=
  Filter.limsup (TopoTree.density D) (treeFilter P)
```

---

## 5. Exact Headline Theorem Signatures

```lean
-- Theorem 1(a)
theorem univ_copyCount_bound_nat (T : TopoTree) :
    5808 * TopoTree.copyCount .E63 T ≤ T.leafCount ^ 6 - T.leafCount

theorem univ_copyCount_bound (T : TopoTree) :
    (TopoTree.copyCount .E63 T : ℝ) ≤ ((T.leafCount : ℝ) ^ 6 - (T.leafCount : ℝ)) / 5808

theorem univ_copyCount_bound_strict {T : TopoTree} (hT : 2 ≤ T.leafCount) :
    (TopoTree.copyCount .E63 T : ℝ) < ((T.leafCount : ℝ) ^ 6 - (T.leafCount : ℝ)) / 5808

-- Theorem 1(b)
theorem completeTernary_copyCount_exact (h : ℕ) :
    let n : ℝ := (3 : ℝ) ^ h
    (TopoTree.copyCount .E63 (completeTernary h) : ℝ) =
      (n ^ 6 - n) / 5808 - (n ^ 5 - n) / 640 + (n ^ 4 - n) / 208 - (n ^ 3 - n) / 192

theorem completeTernary_density_asymp :
    (fun h : ℕ => TopoTree.density .E63 (completeTernary h) -
      (15 / 121 + (711 / 968) * (3 : ℝ) ^ (-(h : ℤ))))
      =O[Filter.atTop] (fun h : ℕ => (3 : ℝ) ^ (-(2 * (h : ℤ))))

theorem completeTernary_density_tendsto :
    Filter.Tendsto (fun h : ℕ => TopoTree.density .E63 (completeTernary h))
      Filter.atTop (nhds (15 / 121))

theorem augTree_density_lower (d : ℕ) (hd : 3 ≤ d) {h : ℕ} (hh : 2 ≤ h) :
    15 / 121 - 1440 / (3 : ℝ) ^ h ≤ TopoTree.density .E63 (augTree d hd h)

-- Theorem 1(c)
theorem inducibility_E63_exact {d : ℕ} (hd : 3 ≤ d) :
    strictInducibility d .E63 = 15 / 121 ∧
    dAryInducibility d .E63 = 15 / 121 ∧
    topoInducibility .E63 = 15 / 121

-- Corollary 1 (Disproof of Conjecture 1 of Czabarka et al. 2020)
theorem disproof_CDSW20_conj1 {d : ℕ} (hd : 3 ≤ d) :
    ¬ (∀ D : TopoTree, D.IsDAry d →
        (∀ k, d ≤ k → strictInducibility k D = strictInducibility d D) →
        D.IsBinary)

-- Corollary 2 (Affirmative resolution of Question 2 of Dossou-Olory and Wagner 2019)
theorem affirmative_DW19_question2 :
    ∃ S : TopoTree, ¬ S.IsStar ∧ ¬ S.IsBinary ∧ topoInducibility S = 15 / 121
```

---

## 6. Exact Kernel Axiom Audit (`scripts/audit_axioms.lean`)

Running `LEAN_NUM_THREADS=2 nice -n 10 lake env lean -DwarningAsError=true scripts/audit_axioms.lean` exited with code `0`, `0` warnings, in `2.89s`, printing:

```text
'CzabarkaDaryTree.theorem_1_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.inducibility_E63_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.disproof_CDSW20_conj1' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.affirmative_DW19_question2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.TopoTree.card_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.TopoTree.restrictOpt_isSome_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.TopoTree.restrictOpt_leafCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.TopoTree.restrictOpt_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.TopoTree.Iso.copyCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.TopoTree.Iso.density_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.TopoTree.copyCount_E63_node' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.TopoTree.copyCount_E63_of_isBinary' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.TopoTree.copyCount_E63_of_isStar' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.merging_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.six_orbit_sos_identity' depends on axioms: [propext, Quot.sound]
'CzabarkaDaryTree.six_orbit_amgm' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.six_orbit_amgm_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.homog_degree6_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.homog_degree6_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.univ_copyCount_bound_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.univ_copyCount_bound_int_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.univ_copyCount_bound_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.univ_copyCount_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.univ_copyCount_bound_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.density_E63_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.density_E63_le_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.completeTernary_copyCount_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.completeTernary_density_asymp' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.completeTernary_density_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.augTree_isStrictlyDAry' depends on axioms: [propext, Quot.sound]
'CzabarkaDaryTree.augTree_copyCount_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.augTree_density_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.augTree_density_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.topoInducibility_E63_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.strictInducibility_E63_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.strictInducibility_two_E63' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.dAryInducibility_two_E63' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.copyCount_E63_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.density_E63_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.copyCount_E63_T2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.density_E63_T2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.copyCount_E63_T3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.copyCount_E63_star6' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.augTree_d4_h2_control' depends on axioms: [propext, Classical.choice, Quot.sound]
'CzabarkaDaryTree.treeFilter_neBot_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```
