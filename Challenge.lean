module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Chromatic and Antiferromagnetic Potts Zeros Below 3.67(Δ - 1) and Below 5.94 for Subcubic Graphs

Statements for Theorems 1 and 2 and Corollary 1 of
[the manuscript](https://doi.org/10.5281/zenodo.25403100).
-/

@[expose] public section

namespace ChromaticZeros

open Finset BigOperators
open scoped Classical

section Definitions

variable {V : Type*}

/-- Real antiferromagnetic Potts edge weights `p_e = -w_e ∈ [0, 1]` on a simple graph `G`. -/
structure IsAFWeight (G : SimpleGraph V) (p : V → V → ℝ) : Prop where
  symm : ∀ u v, p u v = p v u
  zero_of_not_adj : ∀ u v, ¬ G.Adj u v → p u v = 0
  nonneg : ∀ u v, 0 ≤ p u v
  le_one : ∀ u v, p u v ≤ 1

/-- Symmetrized edge weight on unordered pairs `Sym2 V`. -/
noncomputable def edgeWeight (p : V → V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => (p u v + p v u) / 2, fun u v => by ring⟩ e

/-- Triangle-freeness of a simple graph `G`. -/
def IsTriangleFree (G : SimpleGraph V) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w

variable [Fintype V] [DecidableEq V]

/-- Maximum degree at most `Δ`. -/
noncomputable def HasMaxDegLe (G : SimpleGraph V) (Δ : ℕ) : Prop :=
  ∀ v : V, (G.neighborFinset v).card ≤ Δ

/-- Finset of edges of `G`. -/
noncomputable def allEdges (G : SimpleGraph V) : Finset (Sym2 V) :=
  G.edgeFinset

/-- Multivariate real antiferromagnetic Potts partition function `Z_G(q)` (eq:potts). -/
noncomputable def pottsZ (G : SimpleGraph V) (p : V → V → ℝ) (q : ℂ) : ℂ :=
  ∑ A ∈ (allEdges G).powerset,
    q ^ (Nat.card (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent) *
      ∏ e ∈ A, (-(edgeWeight p e : ℝ) : ℂ)

/-- Maximum edge weight `p_* = max_{e ∈ E} p_e` (0 if `E = ∅`). -/
noncomputable def maxEdgeWeight (G : SimpleGraph V) (p : V → V → ℝ) : ℝ :=
  (allEdges G).fold max 0 (edgeWeight p)

/-- Remaining weighted degree at `v` excluding neighbor `w`. -/
def remDegAt (p : V → V → ℝ) (v w : V) : ℝ :=
  ∑ u ∈ Finset.univ.erase w, p v u

/-- Weighted remaining-degree parameter `D` (Section 1). -/
noncomputable def weightedRemDeg (G : SimpleGraph V) (p : V → V → ℝ) : ℝ :=
  max (maxEdgeWeight G p)
    (((Finset.univ ×ˢ Finset.univ).filter (fun vw : V × V => G.Adj vw.1 vw.2)).fold
      max 0 (fun vw => remDegAt p vw.1 vw.2))

end Definitions

end ChromaticZeros

open ChromaticZeros

set_option warn.sorry false

/-- Theorem 1(i) (Weighted general bound): for any finite simple graph `G` with
antiferromagnetic Potts weights `p_e ∈ [0, 1]` and any `q ∈ ℂ \ {0}` with
`|q| ≥ (367/100) * D`, we have `Z_G(q) ≠ 0`. -/
theorem chromatic_zeros_weighted_general {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    {q : ℂ} (hq : q ≠ 0) (hr : (367 / 100 : ℝ) * weightedRemDeg G p ≤ ‖q‖) :
    pottsZ G p q ≠ 0 := by sorry

/-- Theorem 1(ii) (Weighted triangle-free bound): for any finite triangle-free simple graph `G`
with antiferromagnetic Potts weights `p_e ∈ [0, 1]` and any `q ∈ ℂ \ {0}` with
`|q| ≥ (365/100) * max(D, 6 * p_*)`, we have `Z_G(q) ≠ 0`. -/
theorem chromatic_zeros_weighted_triangle_free {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    (htri : IsTriangleFree G) {q : ℂ} (hq : q ≠ 0)
    (hr : (365 / 100 : ℝ) * max (weightedRemDeg G p) (6 * maxEdgeWeight G p) ≤ ‖q‖) :
    pottsZ G p q ≠ 0 := by sorry

/-- Theorem 2 (Small-degree exterior bounds): for every finite simple graph `G` of maximum
degree at most `Δ ∈ {3, 4, 5, 6}` and all antiferromagnetic Potts weights `p_e ∈ [0, 1]`,
`Z_G(q) ≠ 0` throughout `|q| ≥ ρ_Δ` with `ρ_3 = 297/50`, `ρ_4 = 963/100`, `ρ_5 = 333/25`,
and `ρ_6 = 1699/100`. -/
theorem chromatic_zeros_small_degree_bounds {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p) {q : ℂ} :
    (HasMaxDegLe G 3 → (297 / 50 : ℝ) ≤ ‖q‖ → pottsZ G p q ≠ 0) ∧
    (HasMaxDegLe G 4 → (963 / 100 : ℝ) ≤ ‖q‖ → pottsZ G p q ≠ 0) ∧
    (HasMaxDegLe G 5 → (333 / 25 : ℝ) ≤ ‖q‖ → pottsZ G p q ≠ 0) ∧
    (HasMaxDegLe G 6 → (1699 / 100 : ℝ) ≤ ‖q‖ → pottsZ G p q ≠ 0) := by sorry

/-- Corollary 1 (Unconditional general degree bound): for every `Δ ≥ 3`, every finite simple
graph `G` of maximum degree `≤ Δ`, and all antiferromagnetic Potts weights `p_e ∈ [0, 1]`,
every complex zero `q` of `Z_G(q)` satisfies `|q| < (367/100) * (Δ - 1)`. -/
theorem chromatic_zeros_degree_general {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : HasMaxDegLe G Δ)
    {q : ℂ} (hzero : pottsZ G p q = 0) :
    ‖q‖ < (367 / 100 : ℝ) * ((Δ : ℝ) - 1) := by sorry

/-- Corollary 1 (Unconditional triangle-free degree bound): for every `Δ ≥ 3`, every finite
triangle-free simple graph `G` of maximum degree `≤ Δ`, and all antiferromagnetic Potts
weights `p_e ∈ [0, 1]`, every complex zero `q` of `Z_G(q)` satisfies
`|q| < (365/100) * (Δ - 1)`. -/
theorem chromatic_zeros_degree_triangle_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    (htri : IsTriangleFree G) {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : HasMaxDegLe G Δ)
    {q : ℂ} (hzero : pottsZ G p q = 0) :
    ‖q‖ < (365 / 100 : ℝ) * ((Δ : ℝ) - 1) := by sorry

/-- Corollary 1 (Subcubic threshold `|q| ≥ 6`): for every finite subcubic simple graph `G`
(`Δ ≤ 3`) and all antiferromagnetic Potts weights `p_e ∈ [0, 1]`, `Z_G(q) ≠ 0` whenever
`|q| ≥ 6`. -/
theorem chromatic_zeros_subcubic_six {V : Type*} [Fintype V]
    {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    (hdeg : HasMaxDegLe G 3) {q : ℂ} (hr : (6 : ℝ) ≤ ‖q‖) :
    pottsZ G p q ≠ 0 := by sorry
