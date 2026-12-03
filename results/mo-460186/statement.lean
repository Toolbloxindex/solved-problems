import Mathlib

/-!
# The first-order zero-one law for stochastic block models

Source: https://mathoverflow.net/questions/460186 (SagarM, 2023-12-11; CC BY-SA).
Credit: @Toolbloxindex

The question asks *does the same hold for Stochastic Block Model?* For every fixed
positive number of communities, prior probability vector, symmetric connectivity matrix
with entries in the closed unit interval, and first-order graph sentence, the probability
that the sampled graph satisfies the sentence converges to zero or one as the number of
vertices tends to infinity.

Conventions: Counts are natural numbers and the positive vertex counts are indexed by
`n + 1`. The finite types `Fin (n + 1)` and `Fin k` index labeled vertices and communities,
respectively. The real prior entries are nonnegative and sum to one. The real matrix
can have entries zero or one, including on the diagonal, and zero prior entries are
allowed. A graph is a Mathlib `SimpleGraph`; each unordered pair of distinct vertices
is represented once, with the smaller vertex first. The finite sum uses the product of
the prior entries for each assignment of community labels and the product of the
conditional Bernoulli factors for the edges given that assignment. Satisfaction uses
Mathlib's first-order graph language and `Sentence.Realize`, interpreting its binary
relation as adjacency on the vertex type. The language has equality and no function
symbols. The limit uses `Filter.Tendsto` into the reals.

Not stated here: The background Erdős–Rényi law, the progress observations about extension
axioms, or the requests for a separate treatment of an isolated community and for other proofs.
-/

namespace OMA.S_mo_460186

open FirstOrder Filter
open scoped BigOperators Topology

/-- An unordered pair of distinct vertices, represented in increasing order. -/
abbrev Edge (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

/-- The simple graph whose edges are the pairs selected by the Boolean edge assignment. -/
def graphOfEdges {n : ℕ} (edges : Edge n → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j =>
    if h : i < j then edges ⟨(i, j), h⟩ = true else False

/-- The first-order structure on a simple graph's vertices, with adjacency as its relation. -/
abbrev graphStructure {n : ℕ} (G : SimpleGraph (Fin n)) :
    Language.graph.Structure (Fin n) where
  funMap f _ := nomatch f
  RelMap r vertices :=
    match r with
    | .adj => G.Adj (vertices 0) (vertices 1)

/-- The finite sum for a graph event under independent labels and, given the labels,
independent Bernoulli edges. The coefficient ring also permits exact rational evaluation. -/
def sbmEventProbability {R : Type*} [CommRing R] {k n : ℕ}
    (p : Fin k → R) (W : Matrix (Fin k) (Fin k) R)
    (event : (Edge n → Bool) → Bool) : R :=
  ∑ labels : Fin n → Fin k,
    (∏ i : Fin n, p (labels i)) *
      ∑ edges : Edge n → Bool,
        if event edges then
          ∏ ij : Edge n,
            let q := W (labels ij.val.1) (labels ij.val.2)
            if edges ij then q else 1 - q
        else 0

/-- The probability of the graph event that the specified first-order sentence holds. -/
noncomputable def sbmSentenceProbability {k : ℕ} (n : ℕ)
    (p : Fin k → ℝ) (W : Matrix (Fin k) (Fin k) ℝ) (φ : Language.graph.Sentence) : ℝ :=
  sbmEventProbability (n := n) p W fun edges =>
    letI := graphStructure (graphOfEdges edges)
    @decide (φ.Realize (Fin n)) (Classical.propDecidable _)

theorem main :
    ∀ k : ℕ, (0 < k) →
    ∀ p : Fin k → ℝ, ((∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1) →
    ∀ W : Matrix (Fin k) (Fin k) ℝ, (W.IsSymm ∧ ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) →
    ∀ φ : Language.graph.Sentence,
      ∃ l : ℝ, (l = 0 ∨ l = 1) ∧
        Tendsto (fun n : ℕ => sbmSentenceProbability (n + 1) p W φ) atTop (𝓝 l) := by
  sorry

end OMA.S_mo_460186
