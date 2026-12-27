module

public import WoodallStrictQuarter

/-!
# A Strict Quarter Bound for Packing Dijoins and Tree-Peeling Strengthenings

Top-level proofs for Theorems 1 to 4 of
[the manuscript](https://doi.org/10.5281/zenodo.25404975), delegating directly
to the complete `WoodallStrictQuarter` library.
-/

@[expose] public section

open WoodallStrictQuarter WoodallStrictQuarter.Digraph

/-- Theorem 1 (Universal strict quarter bound): every finite unweighted digraph `D`
having a dicut with `τ(D) ≥ 4` packs at least `⌊τ(D)/4⌋ + 1` pairwise arc-disjoint dijoins. -/
theorem woodall_strict_quarter_bound
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) (hD : D.HasDicut) (htau : 4 ≤ D.tau) :
    D.tau / 4 + 1 ≤ D.nu :=
  thm_strict_quarter D hD htau

/-- Theorem 2(a) (Spanning-tree packing +1): if `H₀` meets every dicut in at least `k` arcs
(`k ≥ 2`) and contains `k - 1` pairwise arc-disjoint spanning trees, then `H₀` contains `k`
pairwise arc-disjoint dijoins. -/
theorem woodall_tree_peeling
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) (k : ℕ) (hk : 2 ≤ k) (H₀ : Finset E)
    (hdicut : ∀ I : Finset V, D.IsDicutShore I → k ≤ (D.cut I ∩ H₀).card)
    (htrees : ∃ T : Fin (k - 1) → Finset E,
      (∀ i, T i ⊆ H₀ ∧ D.IsSpanningTree (T i)) ∧
      Pairwise (fun i j => Disjoint (T i) (T j))) :
    ∃ J : Fin k → Finset E,
      (∀ i, J i ⊆ H₀ ∧ D.IsDijoin (J i)) ∧
      Pairwise (fun i j => Disjoint (J i) (J j)) :=
  thm_tree_peeling D k hk H₀ hdicut htrees

/-- Theorem 2(c) (Mixed independent-set extension below `2n - 2` edges): the general
mixed independent-set criterion for packing 3 dijoins, together with the infinite
3-edge-connected `τ = ν = 3` witness family on `3s + 1` vertices and `5s + 1` arcs. -/
theorem woodall_mixed_independent_set.{u, v} :
    (∀ {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (D : Digraph V E),
      (∀ U : Finset V, D.IsDicutShore U → 3 ≤ D.cutDeg U) →
      ∀ I : Finset V,
        (∀ e : E, ¬ (D.tail e ∈ I ∧ D.head e ∈ I)) →
        (∀ v ∈ I, 1 ≤ D.outDeg {v} ∧ 1 ≤ D.inDeg {v}) →
        ∀ T₁ : Finset E, D.IsSpanningTree T₁ →
          (∀ e : E, D.tail e ∈ I ∨ D.head e ∈ I → e ∈ T₁) →
          (∀ u ∈ Iᶜ, ∀ v ∈ Iᶜ, D.WeakReach (Finset.univ \ T₁) u v) →
          D.PacksDijoins 3) ∧
    (∀ s : ℕ, 2 ≤ s →
      ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V)
        (_ : Fintype E) (_ : DecidableEq E) (D : Digraph V E),
        Fintype.card V = 3 * s + 1 ∧
        Fintype.card E = 5 * s + 1 ∧
        Fintype.card E < 2 * Fintype.card V - 2 ∧
        D.IsEdgeConnected 3 ∧
        D.HasDicut ∧
        D.tau = 3 ∧
        D.nu = 3 ∧
        (¬ ∃ T₁ T₂ : Finset E,
          D.IsSpanningTree T₁ ∧ D.IsSpanningTree T₂ ∧ Disjoint T₁ T₂)) :=
  ⟨fun D hτ I hIndep hMixed T₁ hT₁ hInc hConnS =>
      thm_mixed_is_w2plus D hτ I hIndep hMixed T₁ hT₁ hInc hConnS,
    fun s hs =>
      ⟨DsVert s, DsArc s, inferInstance, inferInstance, inferInstance, inferInstance,
        Ds s, thm_Ds_family hs⟩⟩

/-- Theorem 3 (Strength and `d`-edge-connected linear bounds): Tutte-Nash-Williams strength
bound `⌈(1/2 - 1/(2σ(D))) τ(D)⌉ ≤ ν(D)` when `σ(D) > 1`, and `d`-edge-connected bound
`⌊(1/2 - 1/d) τ(D)⌋ + 1 ≤ ν(D)` for every `d ≥ 4`. -/
theorem woodall_strength_and_connectivity_bounds
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) (hD : D.HasDicut) :
    (D.IsWeaklyConnectedGraph → 1 < strength D →
      Nat.ceil ((1 / 2 - 1 / (2 * strength D)) * (D.tau : ℝ)) ≤ D.nu) ∧
    (∀ d : ℕ, 4 ≤ d → D.IsEdgeConnected d →
      Nat.floor ((1 / 2 - 1 / (d : ℝ)) * (D.tau : ℝ)) + 1 ≤ D.nu) :=
  ⟨fun hconn hσ => thm_strength_bound D hconn hD hσ,
    fun _ hd hdec => thm_d_edge_connected_bound D hd hdec hD⟩

/-- Theorem 4(a)-(b) (Vertex-parity realization and circular-flow barrier): exact
vertex-parity lattice characterization of red-blue splits, and equality
`α(D) = 1 - 2 / φ_c(D)` for every 2-edge-connected multigraph. -/
theorem woodall_vertex_parity_and_circular_flow
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (D : Digraph V E) :
    (∀ jR jB : Finset V → ℕ,
      (∃ R : Finset E, ∀ I : Finset V, D.IsIdealShore I →
        jR I ≤ (D.outArcs I ∩ R).card ∧
        jB Iᶜ ≤ (D.inArcs Iᶜ ∩ (Finset.univ \ R)).card) ↔
      (∃ b : V → ℤ, InParityLattice D b ∧
        (∀ Z : Finset V, |∑ v ∈ Z, b v| ≤ (D.cutDeg Z : ℤ)) ∧
        ∀ I : Finset V, D.IsIdealShore I →
          2 * (jR I : ℤ) - (D.cutDeg I : ℤ) ≤ ∑ v ∈ I, b v ∧
          ∑ v ∈ I, b v ≤ (D.cutDeg I : ℤ) - 2 * (jB Iᶜ : ℤ))) ∧
    (D.IsEdgeConnected 2 →
      minParityDiscrepancy D = 1 - 2 / circularFlowNumber D) :=
  ⟨fun jR jB => thm_vertex_parity_realization D jR jB,
    fun h2ec => thm_circular_flow_barrier D h2ec⟩

/-- Theorem 4(c) (Explicit `τ = 7` quantitative barrier): existence of a 234-vertex,
459-arc 3-edge-connected digraph with no nontrivial 3-edge cut, no two disjoint spanning
trees, `τ = ν = 7`, and universal single-root fractional reserve ratio `47 / 24 < 2`. -/
theorem woodall_tau7_barrier_D234 :
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V)
      (_ : Fintype E) (_ : DecidableEq E) (D : Digraph V E),
      Fintype.card V = 234 ∧
      Fintype.card E = 459 ∧
      D.IsEdgeConnected 3 ∧
      (∀ Z : Finset V, IsNontrivialShore Z → 4 ≤ D.cutDeg Z) ∧
      (¬ ∃ T₁ T₂ : Finset E,
        D.IsSpanningTree T₁ ∧ D.IsSpanningTree T₂ ∧ Disjoint T₁ T₂) ∧
      D.HasDicut ∧
      D.tau = 7 ∧
      D.nu = 7 ∧
      ∀ o : V, ∃ mR mB : Finset V → ℝ,
        (∀ U, 0 ≤ mR U) ∧ (∀ U, 0 < mR U → D.IsIdealShore U ∧ o ∉ U) ∧
        (∀ U, 0 ≤ mB U) ∧ (∀ U, 0 < mB U → D.IsFilterShore U ∧ o ∉ U) ∧
        (∑ U : Finset V, mR U + ∑ U : Finset V, mB U = 144) ∧
        totalWeight D mR mB = 554 ∧
        treeReserve D mR mB = 282 ∧
        treeReserve D mR mB / (∑ U : Finset V, mR U + ∑ U : Finset V, mB U) = 47 / 24 :=
  ⟨V234, E234, inferInstance, inferInstance, inferInstance, inferInstance,
    D234, thm_tau7_barrier_D234⟩

#print axioms woodall_strict_quarter_bound
#print axioms woodall_tree_peeling
#print axioms woodall_mixed_independent_set
#print axioms woodall_strength_and_connectivity_bounds
#print axioms woodall_vertex_parity_and_circular_flow
#print axioms woodall_tau7_barrier_D234
