module

public import Mathlib

/-!
# Extremal von Neumann and Renyi Entropies of Graphs: Challenge Statements

Self-contained public definitions and five main theorems resolving Conjectures 1.2, 1.3,
and 3.3 and Proposition 4.1 of Dairyko, Hogben, Lin, Lockhart, Roberson, Severini, and
Young (*Linear Algebra Appl.* 521, 2017, 240-253), formalizing the results of
[the manuscript](https://doi.org/10.5281/zenodo.25074860).
-/

@[expose] public section

set_option warn.sorry false

namespace DairykoEntropy

open scoped BigOperators Matrix
open Matrix SimpleGraph Finset

/-- Base-2 logarithm. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- Binary entropy `h_b(q) = -q log_2 q - (1 - q) log_2 (1 - q)`. -/
noncomputable def binaryEntropy (q : ℝ) : ℝ :=
  -(q * log2 q + (1 - q) * log2 (1 - q))

/-- Von Neumann (Shannon) entropy `S(p) = - sum_i p_i log_2 p_i` (with `0 log_2 0 = 0`). -/
noncomputable def vonNeumannEntropy {k : ℕ} (p : Fin k → ℝ) : ℝ :=
  -∑ i : Fin k, p i * log2 (p i)

/-- Renyi alpha-entropy `H_alpha(p)` for `alpha > 0`, with `H_1(p) = S(p)`. -/
noncomputable def renyiEntropy {k : ℕ} (α : ℝ) (p : Fin k → ℝ) : ℝ :=
  if α = 1 then
    vonNeumannEntropy p
  else
    (1 / (1 - α)) * log2 (∑ i : Fin k, if p i = 0 then 0 else (p i) ^ α)

/-- Min-entropy `H_inf(p) = - log_2 (max_i p_i)`. -/
noncomputable def minEntropy {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) : ℝ :=
  -log2 (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ p)

/-- Antitone eigenvalues `mu_0 >= mu_1 >= ... >= mu_{n-1}` of the combinatorial Laplacian `L(G)`. -/
noncomputable def lapEig {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Fin n → ℝ :=
  fun i => (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ (i.cast (Fintype.card_fin n).symm)

/-- Density-matrix eigenvalues `p_i = mu_i / (2m)` of `rho(G) = L(G) / (2m)`. -/
noncomputable def rhoEig {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Fin n → ℝ :=
  fun i => lapEig G i / (2 * (G.edgeFinset.card : ℝ))

/-- Von Neumann entropy `S(G)` of a graph `G`. -/
noncomputable def graphVNEntropy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  vonNeumannEntropy (rhoEig G)

/-- Renyi alpha-entropy `H_alpha(G)` of a graph `G` (with `H_1(G) = S(G)`). -/
noncomputable def graphRenyiEntropy {n : ℕ} (α : ℝ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℝ :=
  renyiEntropy α (rhoEig G)

/-- Min-entropy `H_inf(G) = -log_2(mu_1(G) / (2m))`. -/
noncomputable def graphMinEntropy {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℝ :=
  minEntropy hn (rhoEig G)

/-- The star graph `K_{1, n-1}` on `Fin n` with center `0`. -/
def starGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2 h.1) (fun h => h.2 h.1)⟩

instance instDecidableRelStarGraph (n : ℕ) : DecidableRel (starGraph n).Adj :=
  fun u v => inferInstanceAs (Decidable ((u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)))

/-- The path graph `P_n` on `Fin n` with edges `i ~ i + 1`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => h.elim (Nat.succ_ne_self _) (Nat.succ_ne_self _)⟩

instance instDecidableRelPathGraph (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1))

/-- The pineapple graph `Pin(k, r) = K_1 vee (K_{k-1} cup E_r)` on `k + r` vertices:
a `k`-clique on `{0, ..., k - 1}` with `r` pendant leaves `{k, ..., k + r - 1}` attached to `0`. -/
def pineappleGraph (k r : ℕ) : SimpleGraph (Fin (k + r)) where
  Adj u v := u ≠ v ∧ ((u.1 < k ∧ v.1 < k) ∨ u.1 = 0 ∨ v.1 = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm,
    h.2.elim (fun h12 => Or.inl ⟨h12.2, h12.1⟩) (fun h0 => Or.inr h0.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelPineappleGraph (k r : ℕ) : DecidableRel (pineappleGraph k r).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u.1 < k ∧ v.1 < k) ∨ u.1 = 0 ∨ v.1 = 0)))

open Classical in
/-- Number of spanning trees `tau(G)` of a simple graph `G` on `Fin n`. -/
noncomputable def spanningTreeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Fintype.card {T : SimpleGraph (Fin n) // T ≤ G ∧ T.IsTree}

/-- Graph obtained by adding a single edge `{u, v}` to `G`. -/
def addEdgeGraph {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : SimpleGraph (Fin n) :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

/-- Incidence vector `b_e = e_u - e_v` for an edge `{u, v}`. -/
def edgeVec {n : ℕ} (u v : Fin n) : Fin n → ℝ :=
  Pi.single u 1 - Pi.single v 1

/-- Real Laplacian Hermiticity helper (atomic proof term for Comparator stability). -/
theorem regEffRes_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).IsHermitian :=
  G.isHermitian_lapMatrix (R := ℝ)

/-- `t`-regularized effective resistance `R_e(t) = b_e^T (t I + L(G))⁻¹ b_e` in the
orthonormal eigenbasis of `L(G)`. -/
noncomputable def regEffRes {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (t : ℝ) : ℝ :=
  let hL := regEffRes_isHermitian G
  ∑ i : Fin n, (dotProduct (⇑(hL.eigenvectorBasis i)) (edgeVec u v)) ^ 2 / (t + hL.eigenvalues i)

/-- Complete bipartite graph `K_{2, 3}` on `Fin 5` (hubs `{0, 1}`, leaves `{2, 3, 4}`). -/
def k23Graph : SimpleGraph (Fin 5) where
  Adj u v := (u.1 < 2 ∧ 2 ≤ v.1) ∨ (v.1 < 2 ∧ 2 ≤ u.1)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => h.elim (fun h => Nat.not_lt_of_ge h.2 h.1) (fun h => Nat.not_lt_of_ge h.2 h.1)⟩

instance instDecidableRelK23Graph : DecidableRel k23Graph.Adj :=
  fun u v => inferInstanceAs (Decidable ((u.1 < 2 ∧ 2 ≤ v.1) ∨ (v.1 < 2 ∧ 2 ≤ u.1)))

instance instDecidableRelAddEdgeK23Graph : DecidableRel (addEdgeGraph k23Graph 0 1).Adj :=
  fun u v => inferInstanceAs (Decidable (k23Graph.Adj u v ∨
    (s(u, v) ∈ ({s((0 : Fin 5), (1 : Fin 5))} : Set (Sym2 (Fin 5))) ∧ u ≠ v)))

end DairykoEntropy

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
          graphMinEntropy (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) (pathGraph n) ↔ ¬Nonempty (T ≃g pathGraph n)))) := by
  sorry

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
        graphMinEntropy (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) (starGraph n) ↔ Nonempty (G ≃g starGraph n))) := by
  sorry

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
      graphRenyiEntropy α (starGraph n) < graphRenyiEntropy α G) := by
  sorry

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
        graphRenyiEntropy α (pineappleGraph 7 6) < graphRenyiEntropy α (starGraph 13))) := by
  sorry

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
    graphVNEntropy (addEdgeGraph k23Graph 0 1) < graphVNEntropy k23Graph := by
  sorry
