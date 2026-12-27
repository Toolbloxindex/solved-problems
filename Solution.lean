module

public import DairykoEntropy

/-!
# Extremal von Neumann and Renyi Entropies of Graphs: Solution

Proves the five main theorems matching `Challenge.lean`, backed by the complete
`DairykoEntropy` formalization of [the manuscript](https://doi.org/10.5281/zenodo.25074860).
-/

@[expose] public section

open DairykoEntropy

/-- Conjecture 1.3 on trees (`n >= 3`): the star minimizes and the path maximizes
Renyi entropy for all real `alpha in (0, 2]` (including von Neumann entropy `alpha = 1`),
every integer order `k >= 2`, and min-entropy `alpha = inf`, with equality iff isomorphic. -/
theorem main_conjecture1_3_trees {n : ℕ} (hn : 3 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    (∀ α : ℝ, 0 < α → α ≤ 2 →
      (graphRenyiEntropy α (starGraph n) ≤ graphRenyiEntropy α T ∧
        (graphRenyiEntropy α (starGraph n) < graphRenyiEntropy α T ↔ ¬Nonempty (T ≃g starGraph n))) ∧
      (graphRenyiEntropy α T ≤ graphRenyiEntropy α (pathGraph n) ∧
        (graphRenyiEntropy α T < graphRenyiEntropy α (pathGraph n) ↔ ¬Nonempty (T ≃g pathGraph n)))) ∧
    (∀ k : ℕ, 2 ≤ k →
      (graphRenyiEntropy (k : ℝ) (starGraph n) ≤ graphRenyiEntropy (k : ℝ) T ∧
        (graphRenyiEntropy (k : ℝ) (starGraph n) < graphRenyiEntropy (k : ℝ) T ↔ ¬Nonempty (T ≃g starGraph n))) ∧
      (graphRenyiEntropy (k : ℝ) T ≤ graphRenyiEntropy (k : ℝ) (pathGraph n) ∧
        (graphRenyiEntropy (k : ℝ) T < graphRenyiEntropy (k : ℝ) (pathGraph n) ↔ ¬Nonempty (T ≃g pathGraph n)))) ∧
    ((graphMinEntropy (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) (starGraph n) ≤
        graphMinEntropy (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) T ∧
        (graphMinEntropy (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) (starGraph n) <
          graphMinEntropy (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) T ↔ ¬Nonempty (T ≃g starGraph n))) ∧
      (graphMinEntropy (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) T ≤
        graphMinEntropy (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) (pathGraph n) ∧
        (graphMinEntropy (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) T <
          graphMinEntropy (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) (pathGraph n) ↔ ¬Nonempty (T ≃g pathGraph n)))) :=
  DairykoEntropy.main_conjecture1_3_trees hn T hT

/-- Conjecture 3.3 on `[2, inf]` for all connected graphs (`n >= 3`): the star uniquely
minimizes `graphRenyiEntropy alpha` for all `alpha >= 2` and `graphMinEntropy` at `alpha = inf`. -/
theorem main_conjecture3_3_ge_two_and_inf {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected) :
    (∀ α : ℝ, 2 ≤ α →
      graphRenyiEntropy α (starGraph n) ≤ graphRenyiEntropy α G ∧
      (graphRenyiEntropy α G = graphRenyiEntropy α (starGraph n) ↔ Nonempty (G ≃g starGraph n))) ∧
    (graphMinEntropy (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) (starGraph n) ≤
        graphMinEntropy (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) G ∧
      (graphMinEntropy (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) G =
        graphMinEntropy (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) (starGraph n) ↔ Nonempty (G ≃g starGraph n))) :=
  DairykoEntropy.main_conjecture3_3_ge_two_and_inf hn G hconn

/-- Kirchhoff variational criterion (Theorem 4) and sparse-graph corollaries for all `alpha > 0`:
any connected graph with `tau(G) >= (m / (n - 1))^(n - 1)` satisfies `H_alpha(star) <= H_alpha(G)`
with equality iff isomorphic to the star, unconditionally covering all unicyclic (`n >= 3`)
and bicyclic (`n >= 4`) connected graphs. -/
theorem main_conjecture3_3_kirchhoff_and_sparse :
    (∀ {n : ℕ} (_ : 3 ≤ n) {α : ℝ}, 0 < α →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      ((G.edgeFinset.card : ℝ) / ((n : ℝ) - 1)) ^ (n - 1) ≤ (spanningTreeCount G : ℝ) →
        graphRenyiEntropy α (starGraph n) ≤ graphRenyiEntropy α G ∧
        (graphRenyiEntropy α G = graphRenyiEntropy α (starGraph n) ↔ Nonempty (G ≃g starGraph n))) ∧
    (∀ {n : ℕ} (_ : 3 ≤ n) {α : ℝ}, 0 < α →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → G.edgeFinset.card = n →
      graphRenyiEntropy α (starGraph n) < graphRenyiEntropy α G) ∧
    (∀ {n : ℕ} (_ : 4 ≤ n) {α : ℝ}, 0 < α →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → G.edgeFinset.card = n + 1 →
      graphRenyiEntropy α (starGraph n) < graphRenyiEntropy α G) :=
  DairykoEntropy.main_conjecture3_3_kirchhoff_and_sparse

/-- Sharp phase-transition disproof on `(0, 1)`: for every `alpha in (0, 1)`, some connected
pineapple graph `Pin(k, r)` has strictly smaller Renyi entropy than `starGraph (k + r)`, with
concrete `n = 13` counterexamples `Pin(6, 7)`, `Pin(5, 8)`, and `Pin(7, 6)` near `0+`. -/
theorem main_conjecture3_3_disproof_open_unit_interval :
    (∀ α : ℝ, 0 < α → α < 1 →
      ∃ k r : ℕ, 2 ≤ k ∧ 1 ≤ r ∧
        graphRenyiEntropy α (pineappleGraph k r) < graphRenyiEntropy α (starGraph (k + r))) ∧
    ((∃ α₀ > 0, ∀ α : ℝ, 0 < α → α < α₀ →
        graphRenyiEntropy α (pineappleGraph 6 7) < graphRenyiEntropy α (starGraph 13)) ∧
      (∃ α₀ > 0, ∀ α : ℝ, 0 < α → α < α₀ →
        graphRenyiEntropy α (pineappleGraph 5 8) < graphRenyiEntropy α (starGraph 13)) ∧
      (∃ α₀ > 0, ∀ α : ℝ, 0 < α → α < α₀ →
        graphRenyiEntropy α (pineappleGraph 7 6) < graphRenyiEntropy α (starGraph 13))) :=
  DairykoEntropy.main_conjecture3_3_disproof_open_unit_interval

/-- Exact rank-one Stieltjes edge-addition formulas across `(0, 1)`, `= 1` (Holevo deficit),
and `(1, 2)` (Theorem 5), together with Dairyko et al. Proposition 4.1 (`S(K_{2, 3} + e) < S(K_{2, 3})`). -/
theorem main_rank_one_stieltjes_and_prop4_1 :
    (∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      {u v : Fin n} (_ : u ≠ v) (_ : ¬G.Adj u v) [DecidableRel (addEdgeGraph G u v).Adj]
      {α : ℝ}, 0 < α → α < 1 →
      ∑ i : Fin n, (lapEig (addEdgeGraph G u v) i) ^ α - ∑ i : Fin n, (lapEig G i) ^ α =
        (α * Real.sin (Real.pi * α) / Real.pi) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * Real.log (1 + regEffRes G u v t)) ∧
    (∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (_ : 0 < G.edgeFinset.card) {u v : Fin n} (_ : u ≠ v) (_ : ¬G.Adj u v)
      [DecidableRel (addEdgeGraph G u v).Adj],
      let m : ℝ := (G.edgeFinset.card : ℝ)
      let I_e : ℝ := ∫ t in Set.Ioi (0 : ℝ), Real.log ((1 + 2 / t) / (1 + regEffRes G u v t))
      0 ≤ I_e ∧
      graphVNEntropy (addEdgeGraph G u v) =
        (m / (m + 1)) * graphVNEntropy G + binaryEntropy (1 / (m + 1)) - I_e / ((2 * m + 2) * Real.log 2)) ∧
    (∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      {u v : Fin n} (_ : u ≠ v) (_ : ¬G.Adj u v) [DecidableRel (addEdgeGraph G u v).Adj]
      {α : ℝ}, 1 < α → α < 2 →
      ∑ i : Fin n, (lapEig (addEdgeGraph G u v) i) ^ α - ∑ i : Fin n, (lapEig G i) ^ α =
        (2 : ℝ) ^ α + (α * Real.sin (Real.pi * (α - 1)) / Real.pi) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * Real.log ((1 + 2 / t) / (1 + regEffRes G u v t))) ∧
    graphVNEntropy (addEdgeGraph k23Graph 0 1) < graphVNEntropy k23Graph :=
  DairykoEntropy.main_rank_one_stieltjes_and_prop4_1

#print axioms _root_.main_conjecture1_3_trees
#print axioms _root_.main_conjecture3_3_ge_two_and_inf
#print axioms _root_.main_conjecture3_3_kirchhoff_and_sparse
#print axioms _root_.main_conjecture3_3_disproof_open_unit_interval
#print axioms _root_.main_rank_one_stieltjes_and_prop4_1
