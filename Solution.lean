module

public import BlachereScenery

/-!
# No Bad Configurations Above Four-Fifths Bias in One-Dimensional Random Walk in Random Scenery

Complete proofs of the five exported results from
[Zenodo DOI 10.5281/zenodo.24990469](https://doi.org/10.5281/zenodo.24990469),
delegating to the `BlachereScenery` library.
-/

@[expose] public section

open BlachereScenery

/-- **Theorem 1 (Exponential Cylinder Continuity):**
For every `4/5 < p ≤ 1` and `0 ≤ ε < 1`, there exists `c > 0` depending only on `p` and `ε`
such that for all `1 ≤ m ≤ n` and any two words `w, w' : Fin n → Bool` agreeing on their
first `m` symbols, `|g_n(w) - g_n(w')| ≤ exp(-c * m)`. -/
theorem theorem1_cylinder_continuity :
    ∀ (p eps : ℝ), (4 / 5 : ℝ) < p → p ≤ 1 → 0 ≤ eps → eps < 1 →
      ∃ c > 0, ∀ (n m : ℕ) (w w' : Fin n → Bool), 1 ≤ m → m ≤ n →
        (∀ i : Fin n, i.val < m → w i = w' i) →
        |g_n p eps w - g_n p eps w'| ≤ Real.exp (-c * (m : ℝ)) :=
  BlachereScenery.theorem1_cylinder_continuity

/-- **Conjecture 1.4 and `(EG2)` of Blachère, den Hollander, and Steif (2011):**
For every `4/5 < p ≤ 1` and `0 ≤ ε < 1`, there are no bad configurations: every infinite
color record `η : ℕ → Bool` satisfies `¬ IsBadConfiguration p eps η`. -/
theorem theorem1_no_bad_configurations {p eps : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1) :
    ∀ η : ℕ → Bool, ¬ IsBadConfiguration p eps η :=
  BlachereScenery.theorem1_no_bad_configurations hp hp1 he0 he1

/-- **Globally Continuous Version on `{0, 1}^ℕ`:**
For every `4/5 < p ≤ 1` and `0 ≤ ε < 1`, the finite-horizon conditional probabilities
`η ↦ g_n(η_{1:n})` converge uniformly at exponential rate `exp(-c * m)` to a globally
continuous limit function `g_inf : (ℕ → Bool) → ℝ` with exponential modulus of continuity. -/
theorem theorem1_continuous_version {p eps : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1) :
    ∃ (c : ℝ) (g_inf : (ℕ → Bool) → ℝ),
      0 < c ∧
      Continuous g_inf ∧
      (∀ (m : ℕ), 1 ≤ m → ∀ η : ℕ → Bool,
        |g_n p eps (prefixWord η m) - g_inf η| ≤ Real.exp (-c * (m : ℝ))) ∧
      (∀ (m : ℕ), 1 ≤ m → ∀ η ζ : ℕ → Bool,
        (∀ i : ℕ, i < m → η i = ζ i) →
        |g_inf η - g_inf ζ| ≤ Real.exp (-c * (m : ℝ))) :=
  BlachereScenery.theorem1_continuous_version hp hp1 he0 he1

/-- **Exact `p = 1` Conditional Probability Formula:**
When `p = 1` and `0 ≤ ε < 1`, `g_n(1, ε, w) = ε * w_1 + (1 - ε) / 2` for every `n ≥ 1`
and every word `w : Fin n → Bool`. -/
theorem g_n_one_eq {eps : ℝ} (he0 : 0 ≤ eps) (he1 : eps < 1)
    {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    g_n 1 eps w = eps * (if w ⟨0, hn⟩ then (1 : ℝ) else 0) + (1 - eps) / 2 :=
  BlachereScenery.g_n_one_eq he0 he1 hn w

/-- **Strict Positivity of Cylinder Probabilities:**
For every `0 < p ≤ 1`, `0 ≤ ε < 1`, and finite word `w : Fin n → Bool`, the cylinder event
probability `P(Y_{1:n} = w)` is strictly positive. -/
theorem cylinder_prob_pos {p eps : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1) {n : ℕ} (w : Fin n → Bool) :
    0 < cylinderProb p eps w :=
  BlachereScenery.cylinderProb_pos hp0 hp1 he0 he1 w

#print axioms _root_.theorem1_cylinder_continuity
#print axioms _root_.theorem1_no_bad_configurations
#print axioms _root_.theorem1_continuous_version
#print axioms _root_.g_n_one_eq
#print axioms _root_.cylinder_prob_pos
