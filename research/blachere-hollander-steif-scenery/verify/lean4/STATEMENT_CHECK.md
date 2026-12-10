# Statement Fidelity Check: Blachere-den Hollander-Steif Conjecture 1.4 & (EG2)

## 1. Original Conjecture
Sebastien Blachere, Frank den Hollander, and Jeffrey E. Steif, *A crossover for the bad configurations of random walk in random scenery*, Ann. Probab. **39** (2011), no. 5, 2018-2041 (`arXiv:0809.3358`), **Conjecture 1.4 and Condition (EG2)**.
Consider a lazy nearest-neighbor random walk on `Z` with holding probability `eps in [0, 1)`, rightward step probability `(1 - eps) p`, and leftward step probability `(1 - eps)(1 - p)` observing an independent fair binary scenery. Whenever `4/5 < p <= 1` and `0 <= eps < 1`, Conjecture 1.4 / (EG2) asserts that there are no bad configurations (every future color record is good) and the conditional probability `P(Y_0 = 1 | Y_{1:infty} = eta)` admits a continuous version on `{0, 1}^N`.

## 2. Formal Lean 4 Statement
Key definitions (`BlachereScenery/Model.lean` L75-L78, L878-L879; `MainTheorem.lean` L927-L930) and headline theorems (`MainTheorem.lean` L902-L906, L935-L937, L1009-L1018):

```lean
-- BlachereScenery/Model.lean:L75-L78, L878-L879
def stepProb (p eps : ℝ) : Step → ℝ
  | .right => (1 - eps) * p
  | .left => (1 - eps) * (1 - p)
  | .hold => eps

def g_n (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) : ℝ :=
  cylinderProb0 p eps w true / cylinderProb p eps w

-- BlachereScenery/MainTheorem.lean:L927-L930
def IsBadConfiguration (p eps : ℝ) (η : ℕ → Bool) : Prop :=
  ∃ δ > 0, ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, m ≤ n ∧ ∃ ζ : ℕ → Bool,
    (∀ i : ℕ, i < m → ζ i = η i) ∧
    δ ≤ |g_n p eps (prefixWord η n) - g_n p eps (prefixWord ζ n)|

-- BlachereScenery/MainTheorem.lean:L902-L906, L935-L937, L1009-L1018
theorem theorem1_cylinder_continuity :
    ∀ (p eps : ℝ), (4 / 5 : ℝ) < p → p ≤ 1 → 0 ≤ eps → eps < 1 →
      ∃ c > 0, ∀ (n m : ℕ) (w w' : Fin n → Bool), 1 ≤ m → m ≤ n →
        (∀ i : Fin n, i.val < m → w i = w' i) →
        |g_n p eps w - g_n p eps w'| ≤ Real.exp (-c * (m : ℝ))

theorem theorem1_no_bad_configurations {p eps : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1) :
    ∀ η : ℕ → Bool, ¬ IsBadConfiguration p eps η

theorem theorem1_continuous_version {p eps : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1) :
    ∃ (c : ℝ) (g_inf : (ℕ → Bool) → ℝ), 0 < c ∧ Continuous g_inf ∧
      (∀ (m : ℕ), 1 ≤ m → ∀ η : ℕ → Bool,
        |g_n p eps (prefixWord η m) - g_inf η| ≤ Real.exp (-c * (m : ℝ))) ∧
      (∀ (m : ℕ), 1 ≤ m → ∀ η ζ : ℕ → Bool, (∀ i : ℕ, i < m → η i = ζ i) →
        |g_inf η - g_inf ζ| ≤ Real.exp (-c * (m : ℝ)))
```

## 3. Kernel Audit Summary
- **Lean toolchain:** `leanprover/lean4:v4.33.1` (Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), `-DwarningAsError=true`.
- **Size & hygiene:** `5,434` library LOC (`+ 258` audit LOC = `5,692` total), `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`.
- **`#print axioms`:** All `28/28` audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Reproduce:** `lake build BlachereScenery && lake env lean -DwarningAsError=true scripts/Audit.lean`

## 4. 3-Minute Review Question
Do `stepProb`, `g_n`, `IsBadConfiguration`, and `theorem1_cylinder_continuity` / `theorem1_continuous_version` faithfully match the finite-horizon conditional probability, bad-configuration definition (Definition 1.1), and Conjecture 1.4 / (EG2) of Blachere-den Hollander-Steif (2011) for all `4/5 < p <= 1` and `0 <= eps < 1`?

- **Zenodo Preprint (v2.1):** https://doi.org/10.5281/zenodo.25020557
- **Full Verification Report:** https://github.com/Toolbloxindex/solved-problems/blob/main/research/blachere-hollander-steif-scenery/VERIFICATION.md
