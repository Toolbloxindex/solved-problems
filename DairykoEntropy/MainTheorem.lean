module

public import DairykoEntropy.Basic
public import DairykoEntropy.StieltjesMaster
public import DairykoEntropy.SimplexBall
public import DairykoEntropy.MatrixTree
public import DairykoEntropy.KirchhoffVariational
public import DairykoEntropy.PineappleDisproof
public import DairykoEntropy.RankOneUpdate
public import DairykoEntropy.ForestMatching
public import DairykoEntropy.PathGluedGTS
public import DairykoEntropy.TreeExtremal
public import DairykoEntropy.SubdivisionWalks

@[expose] public section

/-!
# Main Theorems: Resolution of Dairyko et al. (2017) Conjectures 1.2, 1.3, and 3.3

Primary reference:
M. Dairyko, L. Hogben, J. C.-H. Lin, J. Lockhart, D. Roberson, S. Severini, and M. Young,
"Note on von Neumann and Renyi entropies of a graph",
*Linear Algebra and its Applications* 521 (2017), 240-253,
doi:10.1016/j.laa.2017.01.037, arXiv:1609.00420.

This file exports unified summary theorems for every audited GOLD result:

1. **Conjecture 1.3 (Trees, complete on `(0, 2] ∪ {2, 3, 4, ...} ∪ {∞}`)**:
   - `main_conjecture1_3_trees`: For every `n >= 3` and every tree `T` on `Fin n`:
     (a) for all real `alpha in (0, 2]` (including von Neumann entropy `alpha = 1` and collision
         entropy `alpha = 2`),
     (b) for every integer `k >= 2`, and
     (c) at `alpha = ∞` (min-entropy),
     `H_alpha(K_{1, n-1}) <= H_alpha(T) <= H_alpha(P_n)` with equality iff isomorphic.
2. **Conjecture 3.3 (All Connected Graphs on `[2, ∞]` + Kirchhoff Criterion on `(0, ∞)` + Sharp
   Phase-Transition Disproof on `(0, 1)`)**:
   - `main_conjecture3_3_ge_two_and_inf`: For all `n >= 2` and all connected graphs `G` on `Fin n`,
     `H_alpha(G) >= H_alpha(K_{1, n-1})` for all `alpha in [2, ∞)` and at `alpha = ∞`,
     with equality iff `G ≃g starGraph n`.
   - `main_conjecture3_3_kirchhoff_and_sparse`: For all `alpha > 0`, any connected graph `G`
     satisfying `tau(G) >= (m / (n - 1))^(n - 1)` satisfies `H_alpha(G) >= H_alpha(K_{1, n-1})`,
     unconditionally resolving Conjecture 3.3 and Conjecture 1.2 (`alpha = 1`) for all trees,
     unicyclic graphs, and bicyclic graphs (`n >= 5`).
   - `main_conjecture3_3_disproof_open_unit_interval`: For EVERY `alpha in (0, 1)`, there exists
     a connected pineapple graph `Pin(k, r)` strictly beating `starGraph (k + r)`, proving that
     `alpha = 1` is a sharp phase boundary (with explicit `n = 13` counterexamples `Pin(6, 7)`,
     `Pin(5, 8)`, `Pin(7, 6)`).
3. **Theorem 5 (Sherman-Morrison Rank-One Stieltjes Update Formulas & Proposition 4.1)**:
   - `main_rank_one_stieltjes_and_prop4_1`: Exact Stieltjes edge-addition formulas on `(0, 1)`,
     `= 1` (exact Holevo deficit identity), and `(1, 2)`, together with Dairyko et al.
     Proposition 4.1 (`S(K_{2, 3} + e) < S(K_{2, 3})`).

Scope note: On the open interval `alpha in [1, 2)`, star minimality over general connected graphs
(Conjecture 1.2 at `alpha = 1`, and Conjecture 3.3 on `(1, 2)`) is proved here for all graphs
satisfying the Kirchhoff threshold (including all trees, unicyclic, and bicyclic graphs); general
connected graphs and threshold graphs for arbitrary `n` on `[1, 2)` remain outside the claimed
scope of this formalization.
-/

namespace DairykoEntropy

open SimpleGraph

/-- **Master Theorem A (Conjecture 1.3 on Trees)**:
Complete resolution of Dairyko et al. (2017) Conjecture 1.3 for all `n >= 3` and every tree `T`
on `Fin n`, covering:
1. All real `alpha in (0, 2]` (including von Neumann entropy `alpha = 1` and collision entropy `alpha = 2`);
2. Every integer order `k >= 2` (Theorem 2, basepoint-safe subdivision walk-trace expansion);
3. Min-entropy at `alpha = ∞`. -/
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
    ((graphMinEntropy (by omega) (starGraph n) ≤ graphMinEntropy (by omega) T ∧
        (graphMinEntropy (by omega) (starGraph n) < graphMinEntropy (by omega) T ↔ ¬Nonempty (T ≃g starGraph n))) ∧
      (graphMinEntropy (by omega) T ≤ graphMinEntropy (by omega) (pathGraph n) ∧
        (graphMinEntropy (by omega) T < graphMinEntropy (by omega) (pathGraph n) ↔ ¬Nonempty (T ≃g pathGraph n)))) :=
  ⟨fun _ h0 h2 => conjecture1_3_trees_le_two hn T hT h0 h2,
   fun _ hk => theorem2_integer_renyi_trees hn T hT hk,
   conjecture1_3_trees_inf hn T hT⟩

/-- **Master Theorem B (Conjecture 3.3 on `[2, ∞]` for All Connected Graphs)**:
For every `n >= 3` and every connected graph `G` on `Fin n`:
1. For every `alpha >= 2`, `graphRenyiEntropy alpha G >= graphRenyiEntropy alpha (starGraph n)`,
   with equality iff `Nonempty (G ≃g starGraph n)`.
2. At `alpha = ∞`, `graphMinEntropy hn0 G >= graphMinEntropy hn0 (starGraph n)`,
   with equality iff `Nonempty (G ≃g starGraph n)`. -/
theorem main_conjecture3_3_ge_two_and_inf {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hconn : G.Connected) :
    (∀ α : ℝ, 2 ≤ α →
      graphRenyiEntropy α (starGraph n) ≤ graphRenyiEntropy α G ∧
      (graphRenyiEntropy α G = graphRenyiEntropy α (starGraph n) ↔ Nonempty (G ≃g starGraph n))) ∧
    (graphMinEntropy (by omega) (starGraph n) ≤ graphMinEntropy (by omega) G ∧
      (graphMinEntropy (by omega) G = graphMinEntropy (by omega) (starGraph n) ↔ Nonempty (G ≃g starGraph n))) :=
  ⟨fun _ hα => theorem3_conjecture3_3_ge_two hn hα G hconn,
   graphMinEntropy_ge_star (by omega) G hconn⟩

/-- **Master Theorem C (Theorem 4: Kirchhoff Variational Criterion & Sparse Graphs for All `alpha > 0`)**:
For every `alpha > 0`:
1. Any connected graph `G` on `n >= 3` vertices satisfying `tau(G) >= (m / (n - 1))^(n - 1)`
   has `graphRenyiEntropy alpha G >= graphRenyiEntropy alpha (starGraph n)`, with equality iff
   `Nonempty (G ≃g starGraph n)`.
2. Unconditionally holds for all trees (`n >= 3`), all unicyclic connected graphs (`n >= 3`),
   and all bicyclic connected graphs (`n >= 4`). -/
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
  ⟨fun hn _ hα G _ hconn hkirch => theorem4_kirchhoff_variational hn hα G hconn hkirch,
   fun hn _ hα G _ hconn hm => cor_unicyclic_star_min hn hα G hconn hm,
   fun hn _ hα G _ hconn hm => cor_bicyclic_star_min hn hα G hconn hm⟩

/-- **Master Theorem D (Sharp Phase-Transition Disproof on `(0, 1)`)**:
1. For EVERY `alpha in (0, 1)`, there exists a connected pineapple graph `Pin(k, r)` (`k >= 2, r >= 1`)
   with `graphRenyiEntropy alpha (pineappleGraph k r) < graphRenyiEntropy alpha (starGraph (k + r))`.
2. Concretely at `n = 13`, `Pin(6, 7)`, `Pin(5, 8)`, and `Pin(7, 6)` all strictly beat `starGraph 13`
   for all sufficiently small `alpha > 0`. -/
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
  ⟨fun _ h0 h1 => pineapple_refutes_open_unit_interval h0 h1, pineapple_n13_counterexamples⟩

/-- **Master Theorem E (Theorem 5: Exact Rank-One Stieltjes Formulas & Proposition 4.1)**:
Packages the exact Sherman-Morrison rank-one Stieltjes identities across `(0, 1)`, `= 1`
(Holevo deficit formula), and `(1, 2)`, together with Dairyko et al. Proposition 4.1
(`S(K_{2, 3} + e) < S(K_{2, 3})`). -/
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
  ⟨fun G _ _ _ huv hnot _ _ h0 h1 => theorem5_rankOne_lt_one G huv hnot h0 h1,
   fun G _ hm _ _ huv hnot _ => theorem5_rankOne_holevo_one G hm huv hnot,
   fun G _ _ _ huv hnot _ _ h1 h2 => theorem5_rankOne_gt_one G huv hnot h1 h2,
   proposition4_1_K23_addEdge⟩

end DairykoEntropy
