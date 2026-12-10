# Statement Fidelity Check: Conradi-Obatake-Shiu-Tang Conjecture 6.2 (ERK Network)

## 1. Original Conjecture
Carsten Conradi, Nida Obatake, Anne Shiu, and Xiaoxian Tang, *Dynamics of ERK regulation in the processive limit*, J. Math. Biol. **82** (2021), article 32 (`arXiv:1910.14452v2`), **Conjecture 6.2** (building on Obatake, Shiu, Tang, and Torres, J. Math. Biol. **79**, 2019, eq. (10)).
For the minimally bistable 12-species, 13-reaction ERK phosphorylation mass-action subnetwork (`k_2 = l_2 = l_on = m_1 = n_2 = 0`), every stoichiometric compatibility class defined by conservation totals `(S, E, F)` admits at most 3 distinct positive steady states (attained with 3), and the full 18-reaction ERK network admits at most 5.

## 2. Formal Lean 4 Statement
Key definitions (`ConradiErk/RatioReduction.lean` L76-L81, L191-L200) and headline theorems (`ConradiErk/MainTheorem.lean` L567-L569, L586-L588, L755-L759):

```lean
-- ConradiErk/RatioReduction.lean:L76-L81, L191-L200
structure ErkRates.IsMinimal (R : ErkRates) : Prop extends R.IsCorePos where
  hk2_zero : R.k2 = 0; hl2_zero : R.l2 = 0; hlon_zero : R.lon = 0
  hm1_zero : R.m1 = 0; hn2_zero : R.n2 = 0

def IsErkPosSteadyState (R : ErkRates) (S E F : ℝ) (x : Fin 12 → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ (∀ i, erkVectorField R x i = 0) ∧
  substrateTotal x = S ∧ kinaseTotal x = E ∧ phosphataseTotal x = F

def erkPosSteadyStates (R : ErkRates) (S E F : ℝ) : Set (Fin 12 → ℝ) :=
  {x | IsErkPosSteadyState R S E F x}

-- ConradiErk/MainTheorem.lean:L567-L569 (Theorem 1: Conjecture 6.2 upper bound)
theorem conradi_erk_conj_6_2_upper_bound {R : ErkRates} (h : R.IsMinimal) (S E F : ℝ) :
    let X := erkPosSteadyStates R S E F
    X.Finite ∧ X.ncard ≤ 3

-- ConradiErk/MainTheorem.lean:L755-L759 (Theorem 1: exact 3-steady-state witness)
theorem conradi_erk_conj_6_2_attained :
    let X := erkPosSteadyStates minimalWitnessRates 46 13 13
    (∃ x₁ x₂ x₃ : Fin 12 → ℝ, x₁ ∈ X ∧ x₂ ∈ X ∧ x₃ ∈ X ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
    X.Finite ∧ X.ncard = 3

-- ConradiErk/MainTheorem.lean:L586-L588 (Theorem 2: full 18-rate ERK bound)
theorem full_erk_at_most_five {R : ErkRates} (h : R.IsFull) (S E F : ℝ) :
    let X := erkPosSteadyStates R S E F
    X.Finite ∧ X.ncard ≤ 5
```

## 3. Kernel Audit Summary
- **Lean toolchain:** `leanprover/lean4:v4.33.1` (Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), `-DwarningAsError=true`.
- **Size & hygiene:** `4,587` library LOC (`+ 184` audit LOC = `4,771` total), `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`.
- **`#print axioms`:** All `36/36` audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Reproduce:** `lake build ConradiErk && lake env lean -DwarningAsError=true scripts/Audit.lean`

## 4. 3-Minute Review Question
Do the 12-species mass-action ODEs in `erkVectorField`, the three conservation laws `(substrateTotal, kinaseTotal, phosphataseTotal)`, and the zero-rate specialization `ErkRates.IsMinimal` faithfully match eq. (4) and Conjecture 6.2 of Conradi-Obatake-Shiu-Tang (2021) with no missing reaction or nondegeneracy caveat?

- **Zenodo Preprint (v2.1):** https://doi.org/10.5281/zenodo.25021460
- **Full Verification Report:** https://github.com/Toolbloxindex/solved-problems/blob/main/research/conradi-obatake-shiu-tang-erk-three-steady-states/VERIFICATION.md
