# Statement Fidelity Check: Crampe-Vinet-Zaimi Conjectures 4.1 & 4.2 and Racah Conjecture 2.1

## 1. Original Conjecture
Nicolas Crampe, Luc Vinet, and Meri Zaimi, *Temperley-Lieb, Birman-Murakami-Wenzl and Askey-Wilson algebras and other centralizers of U_q(sl_2)*, Ann. Henri Poincare **22** (2021), 3499-3528 (`arXiv:2008.04905v1`), **Conjectures 4.1 & 4.2**; and N. Crampe, L. Poulain d'Andecy, and L. Vinet, Trans. Amer. Math. Soc. **373** (2020), 4907-4932 (`arXiv:1905.06346v1`), **Conjecture 2.1**.
Conjectures 4.1 and 4.2 propose that explicit Askey-Wilson quotient algebras present the full threefold `U_q(sl_2)` centralizer (`AWFull`) and its total-spin-`k` block (`AWBlock`) for all non-roots of unity `q`, while Conjecture 2.1 proposes the classical `su(2)` Racah quotient (`RacahBlock`). We prove both quantum presentations generically (over `C(q)` and co-finitely in `q`), refute literal Conjecture 4.2 for all spins `m + 1/2` (`m >= 3`) at real `q > 1` and Conjecture 2.1 for an infinite Pell family starting at `s = 6`, and prove that adjoining the Casimir relation (4.17) repairs `AWBlock` for every non-root of unity.

## 2. Formal Lean 4 Statement
Key definitions (`CrampeVinetZaimi/AskeyWilsonDef.lean` L601, L626, L691) and headline theorems (`CrampeVinetZaimi/MainTheorems.lean` L26-L29, L63-L72, L179-L181):

```lean
-- CrampeVinetZaimi/AskeyWilsonDef.lean:L601, L626, L691 (literal FreeAlgebra quotients)
abbrev AWBlock (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :=
  FreeAlgebra K (Fin 4) ⧸ (TwoSidedIdeal.span (relSetAWBlock K q tj₁ tj₂ tj₃ tk)).asIdeal
abbrev AWBlockRepaired (q : Kˣ) (tj₁ tj₂ tj₃ tk : ℕ) :=
  FreeAlgebra K (Fin 4) ⧸ (TwoSidedIdeal.span (relSetAWBlockRepaired K q tj₁ tj₂ tj₃ tk)).asIdeal
abbrev AWFull (q : Kˣ) (tj₁ tj₂ tj₃ : ℕ) :=
  FreeAlgebra K (Fin 5) ⧸ (TwoSidedIdeal.span (relSetAWFull K q tj₁ tj₂ tj₃)).asIdeal

-- CrampeVinetZaimi/MainTheorems.lean:L26-L29 (Theorem 1: generic C(q) isomorphism)
theorem theorem_1_generic_ratFunc (tj₁ tj₂ tj₃ : ℕ) :
    Function.Bijective (φ_aw_full notRootOfUnity_qRF tj₁ tj₂ tj₃) ∧
    (∀ tk (hk : tk ∈ totalSpins tj₁ tj₂ tj₃),
      Function.Bijective (φ_aw_block notRootOfUnity_qRF tj₁ tj₂ tj₃ tk hk))

-- CrampeVinetZaimi/MainTheorems.lean:L63-L72 (Theorem 2: Conjecture 4.2 counterexamples)
theorem theorem_2_quantum_conjecture_4_2_disproof (m : ℕ) (hm : 3 ≤ m) :
    ∃ (q : ℝ) (hq : 1 < q),
      let qU := realUnits hq
      let hnu := notRootOfUnity_realUnits hq
      let tj := 2 * m + 1
      let hk := equal_halfint_mem_totalSpins m
      blockDim tj tj tj tj = 2 * m + 2 ∧
      (∃ χ : AWBlock ℂ qU tj tj tj tj →ₐ[ℂ] ℂ, χ (awbA ℂ qU tj tj tj tj) = chi qU (2 * m + 2)) ∧
      ¬ Function.Injective (φ_aw_block hnu tj tj tj tj hk) ∧
      (2 * m + 2) ^ 2 < Module.finrank ℂ (AWBlock ℂ qU tj tj tj tj)

-- CrampeVinetZaimi/MainTheorems.lean:L179-L181 (Theorem 4: Casimir repair at all non-roots of unity)
theorem theorem_4_exact_casimir_repair {K : Type*} [Field K] {q : Kˣ} (hq : NotRootOfUnity q)
    (tj₁ tj₂ tj₃ tk : ℕ) (hk : tk ∈ totalSpins tj₁ tj₂ tj₃) :
    Function.Bijective (φ_aw_repaired hq tj₁ tj₂ tj₃ tk hk)
```

## 3. Kernel Audit Summary
- **Lean toolchain:** `leanprover/lean4:v4.33.1` (Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), `-DwarningAsError=true`.
- **Size & hygiene:** `19,077` library LOC (`+ 117` audit LOC = `19,194` total), `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`.
- **`#print axioms`:** All `21/21` audited declarations (including Theorem 3 `theorem_3_classical_racah_conjecture_2_1_disproof` at `MainTheorems.lean:L146`) depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Reproduce:** `lake build CrampeVinetZaimi && lake env lean -DwarningAsError=true scripts/Audit.lean`

## 4. 3-Minute Review Question
Do the `FreeAlgebra` relation sets `relSetAWFull`, `relSetAWBlock`, `relSetAWBlockRepaired`, and `RacahBlock` match Definitions 4.1, 4.2, eq. (4.17) of Crampe-Vinet-Zaimi (2021) and Conjecture 2.1 of Crampe-Poulain d'Andecy-Vinet (2020) without any missing or altered defining relation?

- **Zenodo Preprint (v2.0):** https://doi.org/10.5281/zenodo.25021813
- **Full Verification Report:** https://github.com/Toolbloxindex/solved-problems/blob/main/research/crampe-vinet-zaimi-askey-wilson-centralizer/VERIFICATION.md
