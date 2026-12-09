# Lean 4 Verification Report: Integral Roots of Extended Primitive Binary BCH Weight Enumerators

## 1. Executive Summary

This Lean 4 formalization gives a complete, end-to-end, machine-checked proof of both headline theorems settling **Conjecture 2** of Nadia Heninger, Eric M. Rains, and Neil J. A. Sloane (*On the Integrality of $n$th Roots of Generating Functions*, *J. Combin. Theory Ser. A* **113**(8), 2006, Section 4, p. 1739; `arXiv:math/0509316v4`, p. 9):

- **Theorem 1 (`theorem_1_heninger_rains_sloane_conjecture_2` and `theorem_1_cyclic_parity_extension`):** For every integer $m \ge 1$, every $1 \le t \le 2^{m-1}$, and every finite field $F$ of cardinality $2^m$, let $C$ be the overall parity extension of the primitive narrow-sense binary BCH code of length $2^m - 1$ and designed distance $2t - 1$ (so $C$ has length $2^m$ and minimum distance $d \ge 2t$), and let $d' = 2^k$ be the smallest power of $2$ with $2t \le d'$. Then
  $$W_C(X) \equiv (1 + X^{d'})^{2^m / d'} \pmod{2^{m - k + 1}}$$
  and $W_C(X) \in \mathcal{P}_{2^m / d'}$, i.e., there exists $g \in 1 + X\mathbb{Z}[[X]]$ such that $g^{2^m / d'} = W_C(X)$.
- **Theorem 2 (`theorem_2_translation_invariant_sets` and `theorem_2_translation_invariant_sets_vectorSpace`):** For every $0 \le r \le m$ and every translation-invariant set $A \subseteq (\mathbb{F}_2^m \to \mathbb{F}_2)$ containing $\operatorname{RM}(r, m)$ (linear or nonlinear),
  $$W_A(X) \equiv W_{\operatorname{RM}(r,m)}(X) \equiv (1 + X^{2^{m-r}})^{2^r} \pmod{2^{r+1}}$$
  and $W_A(X) \in \mathcal{P}_{2^r}$.

| Verification Criterion | Result |
|---|---|
| Lean 4 Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib4 Revision | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Compiler Strictness | `-DwarningAsError=true` across library and `scripts/Audit.lean` |
| Total Library LOC (6 `.lean` files) | `2,853` LOC (`2,988` LOC including `scripts/Audit.lean`) |
| Clean Rebuild Time (`rm -rf .lake/build`, 2 threads) | `41.52s` (`2,261` Lake jobs, exit code `0`, `0` warnings) |
| Audit Script Time (`scripts/Audit.lean`) | `3.25s` (exit code `0`, `0` warnings) |
| Total Clean Verification Time | `44.77s` |
| Kernel Axioms (`#print axioms`, 36 declarations) | Strictly `[propext, Classical.choice, Quot.sound]` |
| Forbidden Token Scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `set_option`) | `0` hits |

Every step of the proof is built from first principles over Mathlib4 with no axiomatized coding-theory results, no external tables, and no unverified computational shortcuts.

---

## 2. Reproducing the Verification

From the project root directory (with `lake-manifest.json` pinned to Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and Lean `v4.33.1`):

```bash
rm -rf .lake/build
LEAN_NUM_THREADS=2 lake build HeningerRainsSloane --offline
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/Audit.lean
```

Note: `lakefile.toml` sets `moreLeanArgs = ["-DwarningAsError=true"]` on the `HeningerRainsSloane` library target. If reproducing against a freshly fetched Mathlib cache rather than a local package mirror, remove the `packagesDir` setting in `lakefile.toml` and omit `--offline`.

---

## 3. Module Inventory & LOC

| File | LOC | Mathematical Role |
|---|---:|---|
| `HeningerRainsSloane/PowerSeriesRoot.lean` | 275 | Defines `IsIntegralPowerSeriesRoot N f` ($\mathcal{P}_N$), proves root existence equivalence (`isIntegralPowerSeriesRoot_iff_exists_pow`) and uniqueness (`eq_of_pow_eq_of_constantCoeff_eq_one`), proves Heninger-Rains-Sloane Theorem 1 for powers of two via Catalan-series quadratic lifting (`power_of_two_root_near_one`, `power_of_two_root_of_congruence`, `power_of_two_root_of_coeff_congruence`) and its converse (`dvd_pow_two_pow_sub_of_two_dvd`, `pow_two_pow_congruence_iff`, `isIntegralPowerSeriesRoot_two_pow_iff`), and derives the exact coefficient formula for `(1 + X^d)^N` (`coeff_one_add_X_pow_pow`). |
| `HeningerRainsSloane/ReedMuller.lean` | 1,000 | Defines `hammingWeight`, `weightSeries`, squarefree Boolean monomials `sqfreeMonomial`, concrete `RM r m` on `Fin m -> ZMod 2`, and coordinate-free `reedMuller V r`. Proves linear independence and full span of all `2^m` squarefree monomials (`sqfreeMonomial_linearIndependent`, `sqfreeMonomial_span_eq_top`), equality `RM r m = reedMuller (Fin m -> ZMod 2) r` (`RM_eq_reedMuller`), affine and translation invariance (`RM_comp_affine`, `RM_translate`), degree-`< m` sum vanishing and orthogonality (`RM_orthogonal_compl`, `reedMuller_orthogonal`), weighted Burnside congruence (`card_modEq_common_fixed_count`), and the exact Reed-Muller weight-enumerator congruence `W_{RM(r,m)}(X) = (1 + X^{2^{m-r}})^{2^r} (mod 2^{r+1})` (`RM_weight_class_step`, `RM_weight_class_modEq`, `RM_weightSeries_congruence`, `RM_isIntegralPowerSeriesRoot`, and coordinate-free transfers). |
| `HeningerRainsSloane/OrbitTheorem.lean` | 345 | Proves orbit-stabilizer divisibility (`dvd_card_of_small_stabilizers`, `dvd_card_weight_class_diff`, `weight_classes_modEq`), defines the translation stabilizer subspace `periodSpace f`, proves quotient factorization and the stabilizer-dimension Reed-Muller criterion (`mem_reedMuller_of_finrank_periodSpace_ge`, `mem_RM_of_finrank_periodSpace_ge`), and proves **Theorem 2** in both coordinate-free (`translation_invariant_congruence_and_root`) and concrete (`translation_invariant_RM_congruence_and_root`) forms. |
| `HeningerRainsSloane/BCHCode.lean` | 946 | Proves binary expansion reconstruction and binary Hamming weight bound `w_2(j) <= k - 1` for `0 <= j <= 2^k - 2` (`sum_pow_two_bitSupport`, `card_bitSupport_le`). Defines exact BCH moments `ebchMoment`, `EBCHSet`, `EBCH`, cyclic primitive narrow-sense BCH codes `cyclicBCH` (with cyclicity `cyclicBCH_isCyclic`), and parity extensions `extendedCyclicBCH`. Proves existence of a primitive element `exists_primitive_element`, weight-preserving equivalence `weightSeries_extendedCyclicBCH_eq_EBCH`, Vandermonde minimum distance bound `d >= 2*t` (`EBCH_min_distance`, `extendedCyclicBCH_min_distance`), translation invariance (`EBCH_translate`), Frobenius linearity (`frobeniusPowLinear`), binary dual-code involution (`dualCode_dualCode`), dual inclusion `dualCode (EBCH F t) <= reedMuller F (k - 1)` (`dualCode_EBCH_le_reedMuller`), primal inclusion `reedMuller F (m - k) <= EBCH F t` (`reedMuller_le_EBCH`), and **Theorem 1** (`EBCH_congruence_and_root`, `extendedCyclicBCH_congruence_and_root`). |
| `HeningerRainsSloane/MainTheorem.lean` | 282 | Exports headline theorems `theorem_1_heninger_rains_sloane_conjecture_2`, `theorem_1_cyclic_parity_extension`, `theorem_1_exists_field_and_primitive`, `theorem_2_translation_invariant_sets`, and `theorem_2_translation_invariant_sets_vectorSpace`, together with concrete non-vacuity witnesses (`concrete_nonlinear_theorem_2_witness`, `concrete_theorem_1_m1_t1`, `concrete_theorem_1_m7_t5`). |
| `HeningerRainsSloane.lean` | 5 | Root library aggregator importing all 5 modules. |
| `scripts/Audit.lean` | 135 | Independent `#print axioms` audit on 36 declarations plus 5 statement-type and concrete non-vacuity `example` checks. |
| **Total** | **2,988** | (`2,853` library LOC + `135` audit script LOC) |

---

## 4. Formal Statements of the Main Theorems

### 4.1 Theorem 1 (Heninger-Rains-Sloane Conjecture 2)

```lean
theorem theorem_1_heninger_rains_sloane_conjecture_2
    {F : Type*} [Field F] [Fintype F]
    {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (htm : t ≤ 2 ^ (m - 1))
    (hcard : Fintype.card F = 2 ^ m) :
    let k := Nat.clog 2 (2 * t)
    let d' := 2 ^ k
    (1 ≤ k ∧ k ≤ m ∧ 2 ^ (k - 1) < 2 * t ∧ 2 * t ≤ d' ∧ 2 ^ m / d' = 2 ^ (m - k)) ∧
    (∀ w, (2 : ℤ) ^ (m - k + 1) ∣
      PowerSeries.coeff w
        (weightSeries (EBCHSet F t) - (1 + PowerSeries.X ^ d') ^ (2 ^ m / d'))) ∧
    ((2 : PowerSeries ℤ) ^ (m - k + 1) ∣
      weightSeries (EBCHSet F t) - (1 + PowerSeries.X ^ d') ^ (2 ^ m / d')) ∧
    IsIntegralPowerSeriesRoot (2 ^ m / d') (weightSeries (EBCHSet F t)) ∧
    (∃ g : PowerSeries ℤ, PowerSeries.constantCoeff g = 1 ∧
      g ^ (2 ^ m / d') = weightSeries (EBCHSet F t))
```

In addition, `theorem_1_cyclic_parity_extension` states the identical congruence and integral-root conclusion directly for the overall parity extension `extendedCyclicBCH α (2 ^ m - 1) t` of the cyclic narrow-sense binary BCH code with defining zeros `α, α^2, ..., α^{2t-2}`, alongside the Vandermonde minimum distance bound `d >= 2 * t`. Finally, `theorem_1_exists_field_and_primitive` constructs `F = GaloisField 2 m` and a primitive element `α : Fˣ` of order `2^m - 1` for every `m >= 1` and `1 <= t <= 2^(m-1)`, certifying non-vacuity across the entire parameter domain.

### 4.2 Theorem 2 (Translation-Invariant Sets Containing `RM(r, m)`)

```lean
theorem theorem_2_translation_invariant_sets
    (r m : ℕ) (hrm : r ≤ m)
    (A : Set ((Fin m → ZMod 2) → ZMod 2))
    (hA : ∀ a c, c ∈ A → (fun x => c (x + a)) ∈ A)
    (hr : ∀ c ∈ RM r m, c ∈ A) :
    (∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w
        (weightSeries A - weightSeries (RM r m : Set ((Fin m → ZMod 2) → ZMod 2)))) ∧
    (∀ w, (2 : ℤ) ^ (r + 1) ∣
      PowerSeries.coeff w (weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r))) ∧
    ((2 : PowerSeries ℤ) ^ (r + 1) ∣
      weightSeries A - (1 + PowerSeries.X ^ (2 ^ (m - r))) ^ (2 ^ r)) ∧
    IsIntegralPowerSeriesRoot (2 ^ r) (weightSeries A) ∧
    (∃ g : PowerSeries ℤ, PowerSeries.constantCoeff g = 1 ∧ g ^ (2 ^ r) = weightSeries A)
```

---

## 5. Concrete Non-Vacuity Witnesses

`HeningerRainsSloane/MainTheorem.lean` and `scripts/Audit.lean` verify three concrete non-vacuity witnesses inside the Lean kernel:

1. **Provably nonlinear witness for Theorem 2 (`concrete_nonlinear_theorem_2_witness`):** On `Fin 3 -> ZMod 2`, the set `witnessNonlinearSet = RM(1, 3) ∪ orbit(x_0 x_1)` strictly contains `RM(1, 3)`, is translation-invariant, and is provably nonlinear (`x_0 x_1 ∈ A`, `1 ∈ A`, yet `x_0 x_1 + 1 ∉ A` by linear independence of squarefree monomials and Hamming weight separation `6 ≠ 2`). Theorem 2 yields `W_A(X) ≡ (1 + X^4)^2 (mod 4)` and `W_A(X) ∈ P_2`.
2. **Boundary endpoint witness (`concrete_theorem_1_m1_t1`):** At `m = 1, t = 1` over `F = ZMod 2`, verifies `Nat.clog 2 2 = 1`, `W_C(X) ≡ 1 + X^2 (mod 2)`, and `W_C(X) ∈ P_1`.
3. **Length-128 witness beyond the published `m <= 6` check (`concrete_theorem_1_m7_t5`):** At `m = 7, t = 5` (`d' = 16`, root order `8`, modulus `16`), instantiates `GaloisField 2 7` with primitive element `α` of order `127`, verifies `d >= 10`, `W_C(X) ≡ (1 + X^16)^8 (mod 16)`, and `W_C(X) ∈ P_8`.

---

## 6. Kernel Axiom Audit (`scripts/Audit.lean`)

Running `LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true scripts/Audit.lean` exited with code `0` (`0` warnings) in `3.25s`. Every one of the 36 audited declarations depends strictly on Lean 4's standard axioms `[propext, Classical.choice, Quot.sound]`:

```text
'HeningerRainsSloane.theorem_1_heninger_rains_sloane_conjecture_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.theorem_1_cyclic_parity_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.theorem_1_exists_field_and_primitive' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.theorem_2_translation_invariant_sets' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.theorem_2_translation_invariant_sets_vectorSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.concrete_nonlinear_theorem_2_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.concrete_theorem_1_m1_t1' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.concrete_theorem_1_m7_t5' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.isIntegralPowerSeriesRoot_iff_exists_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.eq_of_pow_eq_of_constantCoeff_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.power_of_two_root_near_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.power_of_two_root_of_congruence' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.pow_two_pow_congruence_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.isIntegralPowerSeriesRoot_two_pow_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.sqfreeMonomial_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.sqfreeMonomial_span_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.RM_eq_reedMuller' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.RM_comp_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.RM_orthogonal_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.RM_weight_class_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.RM_weightSeries_congruence' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.RM_isIntegralPowerSeriesRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.mem_reedMuller_of_finrank_periodSpace_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.mem_RM_of_finrank_periodSpace_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.reedMuller_weight_classes_modEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.translation_invariant_congruence_and_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.translation_invariant_RM_congruence_and_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.card_bitSupport_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.EBCH_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.cyclicBCH_isCyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.weightSeries_extendedCyclicBCH_eq_EBCH' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.EBCH_min_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.dualCode_EBCH_le_reedMuller' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.reedMuller_le_EBCH' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.EBCH_congruence_and_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeningerRainsSloane.extendedCyclicBCH_congruence_and_root' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean library provenance: [mathlib4](https://github.com/leanprover-community/mathlib4), Apache-2.0.
