# Statement Fidelity Check: Crampe-Frappat-Vinet Conjecture 4.1 (osp(1|2) Centralizer)

## 1. Original Conjecture
Nicolas Crampe, Luc Frappat, and Luc Vinet, *Centralizers of the superalgebra osp(1|2): the Brauer algebra as a quotient of the Bannai-Ito algebra*, J. Phys. A: Math. Theor. **52** (2019), no. 42, 424001 (`arXiv:1906.03936v1`), **Conjecture 4.1**.
For every positive doubled spin `n >= 1`, Conjecture 4.1 posits that the diagonal `osp(1|2)` centralizer `C_n = End_{osp(1|2)}(V_n^{otimes 3})` is isomorphic to a 13-relation spectral quotient `D_n` of the universal Bannai-Ito algebra. We refute Conjecture 4.1 for all `n = m(4m + 3)` (`m >= 1`, starting at `n = 7`) via an explicit unital 1D character `chi_m` with `finrank D_n >= (n + 1)^4 - n^4 + 1`, and prove that `D_n / <F_n> ~= C_n` for all `n >= 1` for one explicit central Casimir relation `F_n`.

## 2. Formal Lean 4 Statement
Key definitions (`CrampeFrappatVinet/Spectra.lean` L1799-L1804; `BlockPath.lean` L62, L81-L83, L455, L471) and headline theorems (`MainTheorem.lean` L73-L79, L243-L255):

```lean
-- CrampeFrappatVinet/Spectra.lean:L1799-L1804 & BlockPath.lean:L62, L81-L83, L471
def C_n (n : ℕ) : Subalgebra ℂ (Matrix (TensorIdx3 n) (TensorIdx3 n) ℂ) where
  carrier := { T | T * (rep123 n).P = (rep123 n).P * T ∧ T * (rep123 n).N = (rep123 n).N * T ∧
                   T * (rep123 n).R = (rep123 n).R * T ∧ T * (rep123 n).H2 = (rep123 n).H2 * T }
abbrev D_n (n : ℕ) := FreeAlgebra ℂ (Fin 4) ⧸ (idealD n).asIdeal
noncomputable def F_n (n : ℕ) : D_n n :=
  K_dn n - t_dn n + (1 / 4 : ℂ) • (1 : D_n n) -
    ((1 / (qVal n : ℂ)) • t_dn n - (qVal n : ℂ) • (1 : D_n n)) ^ 2
abbrev Q_n (n : ℕ) := D_n n ⧸ (TwoSidedIdeal.span ({F_n n} : Set (D_n n))).asIdeal

-- CrampeFrappatVinet/MainTheorem.lean:L73-L79 (Theorem 1: repaired presentation for all n >= 1)
theorem crampe_frappat_vinet_theorem_1 (n : ℕ) (_hn : 1 ≤ n) :
    Function.Surjective (φ_n n) ∧
    (∀ u : D_n n, F_n n * u = u * F_n n) ∧
    TwoSidedIdeal.ker (φ_n n) = TwoSidedIdeal.span ({F_n n} : Set (D_n n)) ∧
    RingHom.ker (φ_n n).toRingHom = (TwoSidedIdeal.span ({F_n n} : Set (D_n n))).asIdeal ∧
    Nonempty (Q_n n ≃ₐ[ℂ] C_n n) ∧
    Module.finrank ℂ (C_n n) = (n + 1) ^ 4 - n ^ 4

-- CrampeFrappatVinet/MainTheorem.lean:L243-L255 (Theorem 2: infinite counterexample family)
theorem crampe_frappat_vinet_theorem_2 (m : ℕ) (hm : 1 ≤ m) :
    let n := m * (4 * m + 3)
    χ_m m hm (X_dn n) = -(2 * (m : ℂ)) ∧ χ_m m hm (Y_dn n) = -(2 * (m : ℂ)) ∧
    χ_m m hm (Z_dn n) = -(2 * (m : ℂ)) ∧ χ_m m hm (omega_dn n) = 2 * (n : ℂ) ∧
    χ_m m hm (F_n n) = 4 * ((m : ℂ) ^ 2 - (n : ℂ) ^ 2) ∧ χ_m m hm (F_n n) ≠ 0 ∧
    Function.Surjective (AlgHom.prod (φ_n n) (χ_m m hm)) ∧ ¬ Function.Injective (φ_n n) ∧
    ¬ Function.Bijective (φ_n n) ∧ Module.Finite ℂ (D_n n) ∧
    (n + 1) ^ 4 - n ^ 4 + 1 ≤ Module.finrank ℂ (D_n n)
```

## 3. Kernel Audit Summary
- **Lean toolchain:** `leanprover/lean4:v4.33.1` (Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), `-DwarningAsError=true`.
- **Size & hygiene:** `9,592` library LOC (`+ 48` audit LOC = `9,640` total), `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`.
- **`#print axioms`:** All `10/10` audited declarations (including concrete `n = 7` witness `crampe_frappat_vinet_n7_counterexample`) depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Reproduce:** `lake build CrampeFrappatVinet && lake env lean -DwarningAsError=true scripts/Audit.lean`

## 4. 3-Minute Review Question
Do the 13 defining relations in `idealD n` and the diagonal `osp(1|2)` centralizer `C_n` faithfully match Conjecture 4.1 of Crampe-Frappat-Vinet (2019), confirming both the `n = m(4m + 3)` counterexample family (`n = 7`: `dim >= 1696 > 1695`) and the exact principal kernel `<F_n>`?

- **Zenodo Preprint (v2.1):** https://doi.org/10.5281/zenodo.25021486
- **Full Verification Report:** https://github.com/Toolbloxindex/solved-problems/blob/main/research/crampe-frappat-vinet-bannai-ito-osp12-centralizer/VERIFICATION.md
