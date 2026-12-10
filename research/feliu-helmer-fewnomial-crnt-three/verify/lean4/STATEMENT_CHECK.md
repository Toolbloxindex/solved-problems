# Statement Fidelity Check: Feliu-Helmer Conjecture 4.1 (Fewnomial CRNT)

## 1. Original Conjecture
Elisenda Feliu and Martin Helmer, *Multistationarity and bistability for fewnomial chemical reaction networks*, Bull. Math. Biol. **81** (2019), no. 4, 1089-1121 (`arXiv:1807.02991v2`), **Conjecture 4.1**.
For any fully open mass-action chemical reaction network on `n` species consisting of inflows and outflows `0 <-> X_i` (positive rates `p_i, q_i`) and a single reversible non-flow reaction `sum a_i X_i <-> sum b_i X_i` (positive rates `k_+, k_-`, arbitrary nonnegative integer stoichiometries `a_i, b_i`), the network admits at most 3 distinct positive steady states for every choice of positive rate constants, and this bound is attained.

## 2. Formal Lean 4 Statement
Key definitions (`FeliuHelmer/CrntCore.lean` L41-L65) and headline theorems (`FeliuHelmer/MainTheorem.lean` L239-L245, L307-L312):

```lean
-- FeliuHelmer/CrntCore.lean:L41-L65
def monomial {n : ℕ} (x : Fin n → ℝ) (a : Fin n → ℕ) : ℝ :=
  ∏ i, (x i) ^ (a i)

def IsPosSteadyState {n : ℕ} (a b : Fin n → ℕ) (k_pos k_neg : ℝ)
    (p q : Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧
  ∀ i, ((b i : ℝ) - (a i : ℝ)) * (k_pos * monomial x a - k_neg * monomial x b) +
    p i - q i * x i = 0

def posSteadyStates {n : ℕ} (a b : Fin n → ℕ) (k_pos k_neg : ℝ)
    (p q : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | IsPosSteadyState a b k_pos k_neg p q x}

-- FeliuHelmer/MainTheorem.lean:L239-L245
theorem feliu_helmer_conjecture_4_1_upper_bound
    {n : ℕ} (a b : Fin n → ℕ) (k_pos k_neg : ℝ)
    (hk_pos : 0 < k_pos) (hk_neg : 0 < k_neg)
    (p q : Fin n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    let S := posSteadyStates a b k_pos k_neg p q
    S.Finite ∧ S.ncard ≤ 3

-- FeliuHelmer/MainTheorem.lean:L307-L312
theorem feliu_helmer_bound_attained (a b : Fin 1 → ℕ) (p q : Fin 1 → ℝ)
    (ha : a 0 = 2) (hb : b 0 = 3) (hp : p 0 = 6) (hq : q 0 = 11) :
    let S := posSteadyStates a b 6 1 p q
    (∃ x₁ x₂ x₃ : Fin 1 → ℝ, x₁ ∈ S ∧ x₂ ∈ S ∧ x₃ ∈ S ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
    S.Finite ∧ S.ncard = 3
```

## 3. Kernel Audit Summary
- **Lean toolchain:** `leanprover/lean4:v4.33.1` (Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), `-DwarningAsError=true`.
- **Size & hygiene:** `1,510` library LOC (`+ 132` audit LOC = `1,642` total), `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`.
- **`#print axioms`:** All `22/22` audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Reproduce:** `lake build FeliuHelmer && lake env lean -DwarningAsError=true scripts/Audit.lean`

## 4. 3-Minute Review Question
Does `IsPosSteadyState` together with `feliu_helmer_conjecture_4_1_upper_bound` and `feliu_helmer_bound_attained` faithfully capture Feliu-Helmer Conjecture 4.1 across all nonnegative integer stoichiometries (including degenerate steady states and arbitrary mixed-sign `b_i - a_i`), without any unintended restriction or loophole?

- **Zenodo Preprint (v2.1):** https://doi.org/10.5281/zenodo.25021451
- **Full Verification Report:** https://github.com/Toolbloxindex/solved-problems/blob/main/research/feliu-helmer-fewnomial-crnt-three/VERIFICATION.md
