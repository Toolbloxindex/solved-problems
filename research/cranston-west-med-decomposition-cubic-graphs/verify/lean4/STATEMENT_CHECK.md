# Statement Check: Disproof of Cranston and West (SIAM J. Discrete Math. 23(2), 2009) Conjecture 9

Target: Conjecture 9 of Daniel W. Cranston and Douglas B. West (*SIAM J. Discrete Math.* 23(2), 872-881, 2009; `arXiv:0806.1348v1`, Definition 4 & Conjecture 9): every 2-connected graph with maximum degree 3 admits a MED decomposition.

## Verbatim Lean 4 Declarations (`CranstonWestMED`, standard axioms only)

```lean
def IsCubic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop := G.IsRegularOfDegree 3
def Is3Connected (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧ ∀ S : Finset V, S.card ≤ 2 → (G.induce (Sᶜ : Set V)).Connected
def HasProper3EdgeColoring (G : SimpleGraph V) : Prop :=
  ∃ c : G.EdgeLabeling (Fin 3),
    ∀ ⦃u v w : V⦄ (huv : G.Adj u v) (huw : G.Adj u w), v ≠ w → c.get u v huv ≠ c.get u w huw
def InTriangle (G : SimpleGraph V) (v : V) : Prop := ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b
def IsTriangleCovering (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → InTriangle G u ∨ InTriangle G v
def IsMatchingGraph (G₁ : SimpleGraph V) [DecidableRel G₁.Adj] : Prop := ∀ v : V, G₁.degree v ≤ 1
def IsEvenCycleUnion (G₂ : SimpleGraph V) : Prop :=
  G₂.IsCycles ∧ ∀ c : G₂.ConnectedComponent, c.supp.ncard ≠ 1 → Even c.supp.ncard
def IsIndepDoubleStars (G G₃ : SimpleGraph V) [DecidableRel G₃.Adj] : Prop :=
  (∀ v : V, G₃.degree v = 0 ∨ G₃.degree v = 1 ∨ G₃.degree v = 3) ∧
  (∀ c : G₃.ConnectedComponent, 1 < c.supp.ncard →
    c.toSimpleGraph.IsTree ∧ c.supp.ncard = 6 ∧
    ∃ u v : V, u ∈ c.supp ∧ v ∈ c.supp ∧ G₃.Adj u v ∧
      G₃.degree u = 3 ∧ G₃.degree v = 3 ∧ ∀ w ∈ c.supp, w ≠ u → w ≠ v → G₃.degree w = 1) ∧
  G.IsIndepSet {v : V | G₃.degree v = 1}
def IsMEDDecomp (G G₁ G₂ G₃ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₃.Adj] : Prop :=
  G₁ ⊔ G₂ ⊔ G₃ = G ∧ Disjoint G₁ G₂ ∧ Disjoint G₁ G₃ ∧ Disjoint G₂ G₃ ∧
  IsMatchingGraph G₁ ∧ IsEvenCycleUnion G₂ ∧ IsIndepDoubleStars G G₃
def HasMED (G : SimpleGraph V) : Prop :=
  ∃ (G₁ G₂ G₃ : SimpleGraph V), haveI := Classical.decRel G₁.Adj; haveI := Classical.decRel G₃.Adj;
    IsMEDDecomp G G₁ G₂ G₃

theorem theorem1_triangle_covering_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G) (htc : IsTriangleCovering G) :
    HasMED G ↔ HasProper3EdgeColoring G
theorem g22_counterexample :
    IsCubic G22 ∧ Is3Connected G22 ∧ IsTriangleCovering G22 ∧ ¬ HasMED G22
theorem theorem4_pet_partial_truncations (S : Finset (Fin 10)) :
    HasMED (partialTrunc petGraph S) ↔ ¬ petGraph.IsVertexCover (S : Set (Fin 10))
theorem theorem2_all_even_counterexamples (n : ℕ) (hn : 22 ≤ n) (heven : Even n) :
    ∃ G : SimpleGraph (Fin n), haveI := Classical.decRel G.Adj;
      IsCubic G ∧ Is3Connected G ∧ IsTriangleCovering G ∧ ¬ HasMED G
theorem theorem5_isaacs_min_and_full (k : ℕ) (hk : 5 ≤ k) (hodd : Odd k) :
    (∃ G : SimpleGraph (Fin (8 * k + 2)),
      haveI := Classical.decRel G.Adj; IsCubic G ∧ Is3Connected G ∧ ¬ HasMED G) ∧
    (∃ G : SimpleGraph (Fin (12 * k)),
      haveI := Classical.decRel G.Adj; IsCubic G ∧ Is3Connected G ∧ ¬ HasMED G)
```

## Fidelity Map to Published Conjecture & Paper

- **Literal Definition 4 (`Basic.lean`):** `HasMED` encodes verbatim Cranston-West Definition 4: edge-disjoint partition `G = G₁ ⊔ G₂ ⊔ G₃` into a matching `G₁`, vertex-disjoint even cycles `G₂`, and vertex-disjoint 6-vertex tree double-stars `G₃` whose combined leaf set `{v | G₃.degree v = 1}` is independent in the ambient graph `G`.
- **Obstruction & Dichotomy (`TriangleExclusion.lean`):** `lemma1_triangle_exclusion` proves no vertex in a triangle can be a double-star center; `theorem1_triangle_covering_dichotomy` proves every triangle-covering simple cubic graph has a MED iff it is 3-edge-colorable.
- **Disproof & Infinite Families (`Truncation.lean`, `PetersenAndMinimal.lean`, `IsaacsSnarks.lean`):** `prop1_cubic_kappa_eq_lambda`, `lemma2_partialTrunc_props`, `lemma3_off_center_lifting`, `g22_counterexample` (explicit 22-vertex counterexample `G22`), `theorem4_pet_partial_truncations` & `theorem4_pet_counts` (76 covers fail MED / 948 non-covers have MED), `theorem2_all_even_counterexamples` (all even `n ≥ 22`), and `lemma6_isaacs_props` / `theorem5_truncated_isaacs` / `theorem5_isaacs_min_and_full` (Isaacs flower snarks `J_k` for all odd `k ≥ 5`).
- **Non-vacuity controls (`NonVacuity.lean`):** `control_pet_has_med` (Petersen Fig. 1 MED witness), `control_trunc_K4` (12-vertex `Tr(K_4)` triangle-covering positive MED control), `control_example10_no_med` (16-vertex Cranston-West Example 10 `G_ex10`, cubic, not 3-connected, `¬ HasMED`), and `disproof_cranston_west_conjecture9`.
