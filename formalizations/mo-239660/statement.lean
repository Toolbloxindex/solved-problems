import Mathlib

/-!
# Failure of the zero-one law in a binomial random graph

Source: https://mathoverflow.net/questions/239660 (nikita.Popov, 2016-05-24; CC BY-SA).
Credit: @Toolbloxindex

The question asks, “if we take $p(n) = \sqrt{n^{-1} ln n}$, will zero-one law still not be satisfied? or will satisfy?” The proposition states that the zero-one law fails for this choice of edge probability.

Conventions: The natural-number index `n` represents graph size `n + 2` so that the specified real edge probability is in `(0, 1)` at every index. The logarithm is natural. The projection into `unitInterval` leaves the value unchanged, since at size `N ≥ 2` one has `0 < log N < N`. The vertices are `Fin (n + 2)`, and `SimpleGraph.binomialRandom` is the measure on labeled undirected simple graphs with independent edges. A first-order property is a sentence of Mathlib's graph language, with equality and adjacency interpreted on the sampled graph. Probabilities are real, and the zero-one law requires a limit of zero or one for each sentence along `Filter.atTop`.

Not stated here: The background claims for other edge probabilities and the answer's discussion of rational exponents and subgraph counts.
-/

namespace OMA.S_mo_239660

/-- The probability of an edge at graph size `n + 2`. -/
noncomputable def edgeProbability (n : ℕ) : ↑unitInterval :=
  let size : ℝ := ((n + 2 : ℕ) : ℝ)
  Set.projIcc 0 1 zero_le_one (Real.sqrt (size⁻¹ * Real.log size))

/-- The probability that the binomial random graph at size `n + 2` realizes `Q`. -/
noncomputable def sentenceProbability (Q : FirstOrder.Language.graph.Sentence) (n : ℕ) : ℝ :=
  (SimpleGraph.binomialRandom (Fin (n + 2)) (edgeProbability n)).real
    {G | @FirstOrder.Language.Sentence.Realize _ _ G.structure Q}

theorem main :
    ¬ (∀ Q : FirstOrder.Language.graph.Sentence,
      ∃ l : ℝ, (l = 0 ∨ l = 1) ∧ Filter.Tendsto (sentenceProbability Q) Filter.atTop (nhds l)) := by
  sorry

end OMA.S_mo_239660
