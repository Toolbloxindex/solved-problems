module

public import DairykoEntropy.StieltjesMaster

@[expose] public section

/-!
# Forest Matching Polynomials and the Subdivision Laplacian Identity

Proves from first principles (without axiomatizing any literature theorem):

1. `forest_exists_deg_le_one`: Every finite nonempty acyclic graph (forest) has a vertex of
   degree at most `1` (an isolated vertex or a leaf).
2. `charpoly_adjMatrix_forest`: For every finite acyclic graph `F`, the characteristic polynomial
   of its adjacency matrix equals its matching polynomial:
   `(F.adjMatrix ℝ).charpoly = matchingPoly F`.
3. `subdivGraph`: The subdivision graph `S(T)` on `V ⊕ {e // e ∈ T.edgeFinset}`, proved acyclic
   whenever `T` is acyclic (`subdivGraph_isAcyclic`).
4. `forest_bipartite_coloring` & `signlessLap_charpoly_eq_lap_charpoly`: Every finite forest is
   bipartite, so its signless Laplacian `Q(F) = D + A` is diagonally similar to its Laplacian
   `L(F) = D - A` and shares the same characteristic polynomial.
5. `lapCoeff_tree_eq_matchingCount_subdiv`: Via Schur complement on the block adjacency matrix
   `A(S(T)) = [[0, B], [Bᵀ, 0]]`, for every tree `T` on `Fin n` (`n >= 1`) and every `k < n`:
   `lapCoeff T k = (matchingCount (subdivGraph T) k : ℝ)`.
-/

namespace DairykoEntropy

open scoped BigOperators Matrix
open Matrix SimpleGraph Finset Polynomial

/-! ## Section 1: Matchings, Matching Counts, and Matching Polynomials -/

/-- Predicate that a finite set of edges `M` is a matching in `G` (every edge belongs to `G`
and distinct edges share no endpoint). -/
def IsMatching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂)

instance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) :
    Decidable (IsMatching G M) := by
  unfold IsMatching; infer_instance

/-- The finite set of all `k`-matchings in `G`. -/
def kMatchings {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Finset (Finset (Sym2 V)) :=
  (G.edgeFinset.powersetCard k).filter (IsMatching G)

/-- The number `m(G, k)` of `k`-matchings in `G`. -/
def matchingCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (kMatchings G k).card

/-- Signed matching polynomial `mu(G, X) = sum_{k=0}^{|V|} (-1)^k m(G, k) X^{|V| - 2k}`. -/
noncomputable def matchingPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Polynomial ℝ :=
  ∑ k ∈ Finset.range (Fintype.card V + 1),
    Polynomial.C ((-1 : ℝ) ^ k * (matchingCount G k : ℝ)) * Polynomial.X ^ (Fintype.card V - 2 * k)

lemma mem_kMatchings_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (M : Finset (Sym2 V)) :
    M ∈ kMatchings G k ↔ IsMatching G M ∧ M.card = k := by
  simp only [kMatchings, Finset.mem_filter, Finset.mem_powersetCard, IsMatching]
  tauto

/-- Every edge in `G.edgeFinset` contains exactly 2 distinct vertices. -/
lemma card_toFinset_of_mem_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    e.toFinset.card = 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have hab : a ≠ b := G.ne_of_adj he
    rw [Sym2.toFinset_mk_eq, Finset.card_pair hab]

/-- A `k`-matching covers `2k` distinct vertices, so `2 * k <= |V|`. -/
lemma two_mul_le_card_of_isMatching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    2 * M.card ≤ Fintype.card V := by
  have hdisj : Set.PairwiseDisjoint (M : Set (Sym2 V)) (fun e => e.toFinset) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hM.2 e₁ he₁ e₂ he₂ hne v ⟨Sym2.mem_toFinset.mp hv₁, Sym2.mem_toFinset.mp hv₂⟩
  have hcard : (M.biUnion (fun e => e.toFinset)).card = 2 * M.card := by
    rw [Finset.card_biUnion hdisj]
    have h2 : ∀ e ∈ M, e.toFinset.card = 2 := fun e he => card_toFinset_of_mem_edgeFinset G (hM.1 he)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hcard]
  exact Finset.card_le_univ _

lemma matchingCount_eq_zero_of_gt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : Fintype.card V < 2 * k) :
    matchingCount G k = 0 := by
  unfold matchingCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro M hM
  rw [mem_kMatchings_iff] at hM
  have := two_mul_le_card_of_isMatching G hM.1
  omega

/-- Isomorphic graphs have the same matching counts and matching polynomial. -/
lemma matchingCount_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (k : ℕ) :
    matchingCount G k = matchingCount H k := by
  unfold matchingCount
  refine Finset.card_bij (fun M _ => M.image (Sym2.map e)) ?_ ?_ ?_
  · intro M hM
    rw [mem_kMatchings_iff] at hM ⊢
    rcases hM with ⟨⟨hsub, hdisj⟩, hcard⟩
    have hinj : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      induction a using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (hsub ha)
        rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact e.map_adj_iff.mpr huv
    · intro x₁ hx₁ x₂ hx₂ hne w ⟨hw₁, hw₂⟩
      rcases Finset.mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨a₂, ha₂, rfl⟩
      have ha_ne : a₁ ≠ a₂ := fun h => hne (by rw [h])
      rw [Sym2.mem_map] at hw₁ hw₂
      rcases hw₁ with ⟨v₁, hv₁, hvw₁⟩
      rcases hw₂ with ⟨v₂, hv₂, hvw₂⟩
      have hv_eq : v₁ = v₂ := e.injective (hvw₁.trans hvw₂.symm)
      subst hv_eq
      exact hdisj a₁ ha₁ a₂ ha₂ ha_ne v₁ ⟨hv₁, hv₂⟩
    · rw [Finset.card_image_of_injective _ hinj, hcard]
  · intro M₁ _ M₂ _ heq
    exact Finset.image_injective (Sym2.map.injective e.injective) heq
  · intro N hN
    rw [mem_kMatchings_iff] at hN
    rcases hN with ⟨⟨hsub, hdisj⟩, hcard⟩
    refine ⟨N.image (Sym2.map e.symm), ?_, ?_⟩
    · rw [mem_kMatchings_iff]
      have hinj : Function.Injective (Sym2.map e.symm) := Sym2.map.injective e.symm.injective
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        induction a using Sym2.ind with
        | _ u v =>
          have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp (hsub ha)
          rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact e.symm.map_adj_iff.mpr huv
      · intro x₁ hx₁ x₂ hx₂ hne w ⟨hw₁, hw₂⟩
        rcases Finset.mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨a₂, ha₂, rfl⟩
        have ha_ne : a₁ ≠ a₂ := fun h => hne (by rw [h])
        rw [Sym2.mem_map] at hw₁ hw₂
        rcases hw₁ with ⟨v₁, hv₁, hvw₁⟩
        rcases hw₂ with ⟨v₂, hv₂, hvw₂⟩
        have hv_eq : v₁ = v₂ := e.symm.injective (hvw₁.trans hvw₂.symm)
        subst hv_eq
        exact hdisj a₁ ha₁ a₂ ha₂ ha_ne v₁ ⟨hv₁, hv₂⟩
      · rw [Finset.card_image_of_injective _ hinj, hcard]
    · ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        have : Sym2.map e (Sym2.map e.symm z) = z := by
          induction z using Sym2.ind with | _ a b => simp
        rwa [this]
      · intro hx
        refine ⟨Sym2.map e.symm x, ⟨x, hx, rfl⟩, ?_⟩
        induction x using Sym2.ind with | _ a b => simp

lemma matchingPoly_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    matchingPoly G = matchingPoly H := by
  unfold matchingPoly
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  rw [hcard]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [matchingCount_iso e k]

/-! ## Section 2: Induced Deletion Recurrences for `matchingPoly` and `charpoly (A(G))` -/

/-- Vertex-deleted induced subgraph `G - S` on `{w : V // w ∉ S}`. -/
def delVerts {V : Type*} (G : SimpleGraph V) (P : V → Prop) : SimpleGraph {w : V // P w} :=
  G.induce {w : V | P w}

instance {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Prop) :
    DecidableRel (delVerts G P).Adj := by
  intro a b; unfold delVerts SimpleGraph.induce; infer_instance

/-- Matching count recurrence when `v` is isolated (`G.degree v = 0`). -/
lemma matchingCount_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hiso : ∀ w, ¬G.Adj v w) (k : ℕ) :
    matchingCount G k = matchingCount (delVerts G (fun w => w ≠ v)) k := by
  unfold matchingCount
  let emb : {w : V // w ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine (Finset.card_bij (fun M _ => M.image (Sym2.map Subtype.val)) ?_ ?_ ?_).symm
  · intro M hM
    rw [mem_kMatchings_iff] at hM ⊢
    rcases hM with ⟨⟨hsub, hdisj⟩, hcard⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      induction a using Sym2.ind with
      | _ a₁ a₂ =>
        have hadj : (delVerts G (fun w => w ≠ v)).Adj a₁ a₂ := SimpleGraph.mem_edgeFinset.mp (hsub ha)
        rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact hadj
    · intro x₁ hx₁ x₂ hx₂ hne w ⟨hw₁, hw₂⟩
      rcases Finset.mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨a₂, ha₂, rfl⟩
      rw [Sym2.mem_map] at hw₁ hw₂
      rcases hw₁ with ⟨w₁, hw₁, rfl⟩
      rcases hw₂ with ⟨w₂, hw₂, hw_eq⟩
      have : w₁ = w₂ := Subtype.ext hw_eq.symm
      subst this
      exact hdisj a₁ ha₁ a₂ ha₂ (fun h => hne (by rw [h])) w₁ ⟨hw₁, hw₂⟩
    · rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective), hcard]
  · intro M₁ _ M₂ _ heq
    exact Finset.image_injective (Sym2.map.injective Subtype.val_injective) heq
  · intro N hN
    rw [mem_kMatchings_iff] at hN
    rcases hN with ⟨⟨hsub, hdisj⟩, hcard⟩
    have hno_v : ∀ e ∈ N, v ∉ e := by
      intro e he hv
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (hsub he)
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact hiso b hadj
        · exact hiso a hadj.symm
    let M : Finset (Sym2 {w : V // w ≠ v}) :=
      (delVerts G (fun w => w ≠ v)).edgeFinset.filter (fun e => Sym2.map Subtype.val e ∈ N)
    have himg : M.image (Sym2.map Subtype.val) = N := by
      ext x
      simp only [M, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨_, haN⟩, rfl⟩; exact haN
      · intro hxN
        induction x using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (hsub hxN)
          have ha : a ≠ v := fun h => hno_v s(a, b) hxN (by simp [h])
          have hb : b ≠ v := fun h => hno_v s(a, b) hxN (by simp [h])
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨?_, ?_⟩, by simp⟩
          · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hadj
          · simpa using hxN
    refine ⟨M, ?_, himg⟩
    rw [mem_kMatchings_iff]
    refine ⟨⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
    · intro e₁ he₁ e₂ he₂ hne w ⟨hw₁, hw₂⟩
      have h1 := (Finset.mem_filter.mp he₁).2
      have h2 := (Finset.mem_filter.mp he₂).2
      have hne' : Sym2.map Subtype.val e₁ ≠ Sym2.map Subtype.val e₂ :=
        fun h => hne (Sym2.map.injective Subtype.val_injective h)
      exact hdisj _ h1 _ h2 hne' w.1 ⟨Sym2.mem_map.mpr ⟨w, hw₁, rfl⟩, Sym2.mem_map.mpr ⟨w, hw₂, rfl⟩⟩
    · have hc := congrArg Finset.card himg
      rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at hc
      exact hc.trans hcard

/-- Matching count recurrence when `v` is a leaf with unique neighbor `u`. -/
lemma matchingCount_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u : V}
    (huv : G.Adj v u) (huniq : ∀ w, G.Adj v w → w = u) (k : ℕ) :
    matchingCount G k =
      matchingCount (delVerts G (fun w => w ≠ v)) k +
      (if 1 ≤ k then matchingCount (delVerts G (fun w => w ≠ v ∧ w ≠ u)) (k - 1) else 0) := by
  -- Split kMatchings G k by whether s(v, u) ∈ M!
  have hsplit : (kMatchings G k).card =
      ((kMatchings G k).filter (fun M => s(v, u) ∉ M)).card +
      ((kMatchings G k).filter (fun M => s(v, u) ∈ M)).card := by
    rw [add_comm, Finset.card_filter_add_card_filter_not]
  unfold matchingCount
  rw [hsplit]
  congr 1
  · -- Matchings NOT containing s(v, u) <-> matchings of G - v
    refine (Finset.card_bij (fun M _ => M.image (Sym2.map Subtype.val)) ?_ ?_ ?_).symm
    · intro M hM
      rw [Finset.mem_filter, mem_kMatchings_iff]
      rw [mem_kMatchings_iff] at hM
      rcases hM with ⟨⟨hsub, hdisj⟩, hcard⟩
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        induction a using Sym2.ind with
        | _ a₁ a₂ =>
          rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact SimpleGraph.mem_edgeFinset.mp (hsub ha)
      · intro x₁ hx₁ x₂ hx₂ hne w ⟨hw₁, hw₂⟩
        rcases Finset.mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨a₂, ha₂, rfl⟩
        rw [Sym2.mem_map] at hw₁ hw₂
        rcases hw₁ with ⟨w₁, hw₁, rfl⟩
        rcases hw₂ with ⟨w₂, hw₂, hw_eq⟩
        have : w₁ = w₂ := Subtype.ext hw_eq.symm
        subst this
        exact hdisj a₁ ha₁ a₂ ha₂ (fun h => hne (by rw [h])) w₁ ⟨hw₁, hw₂⟩
      · rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective), hcard]
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨a, _, ha_eq⟩
        have hv : v ∈ Sym2.map Subtype.val a := by rw [ha_eq]; simp
        rcases Sym2.mem_map.mp hv with ⟨w, _, hw⟩
        exact w.2 hw
    · intro M₁ _ M₂ _ heq
      exact Finset.image_injective (Sym2.map.injective Subtype.val_injective) heq
    · intro N hN
      rw [Finset.mem_filter, mem_kMatchings_iff] at hN
      rcases hN with ⟨⟨⟨hsub, hdisj⟩, hcard⟩, hnot_vu⟩
      have hno_v : ∀ e ∈ N, v ∉ e := by
        intro e he hv
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (hsub he)
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · have hb : b = u := huniq b hadj; subst hb; exact hnot_vu he
          · have ha : a = u := huniq a hadj.symm; subst ha; exact hnot_vu (by simpa [Sym2.eq_swap] using he)
      let M : Finset (Sym2 {w : V // w ≠ v}) :=
        (delVerts G (fun w => w ≠ v)).edgeFinset.filter (fun e => Sym2.map Subtype.val e ∈ N)
      have himg : M.image (Sym2.map Subtype.val) = N := by
        ext x
        simp only [M, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨a, ⟨_, haN⟩, rfl⟩; exact haN
        · intro hxN
          induction x using Sym2.ind with
          | _ a b =>
            have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (hsub hxN)
            have ha : a ≠ v := fun h => hno_v s(a, b) hxN (by simp [h])
            have hb : b ≠ v := fun h => hno_v s(a, b) hxN (by simp [h])
            refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨?_, ?_⟩, by simp⟩
            · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hadj
            · simpa using hxN
      refine ⟨M, ?_, himg⟩
      rw [mem_kMatchings_iff]
      refine ⟨⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
      · intro e₁ he₁ e₂ he₂ hne w ⟨hw₁, hw₂⟩
        exact hdisj _ (Finset.mem_filter.mp he₁).2 _ (Finset.mem_filter.mp he₂).2
          (fun h => hne (Sym2.map.injective Subtype.val_injective h)) w.1
          ⟨Sym2.mem_map.mpr ⟨w, hw₁, rfl⟩, Sym2.mem_map.mpr ⟨w, hw₂, rfl⟩⟩
      · have hc := congrArg Finset.card himg
        rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at hc
        exact hc.trans hcard
  · -- Matchings CONTAINING s(v, u) <-> (k-1)-matchings of G - {v, u}
    by_cases hk : 1 ≤ k
    · rw [ite_eq_left hk]
      refine (Finset.card_bij (fun M _ => insert s(v, u) (M.image (Sym2.map Subtype.val))) ?_ ?_ ?_).symm
      · intro M hM
        rw [Finset.mem_filter, mem_kMatchings_iff]
        rw [mem_kMatchings_iff] at hM
        rcases hM with ⟨⟨hsub, hdisj⟩, hcard⟩
        have hnot_mem : s(v, u) ∉ M.image (Sym2.map Subtype.val) := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
          have hv : v ∈ Sym2.map Subtype.val a := by rw [ha]; simp
          rcases Sym2.mem_map.mp hv with ⟨w, _, hw⟩
          exact w.2.1 hw
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Finset.mem_insert_self _ _⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact huv
          · rcases Finset.mem_image.mp hx' with ⟨a, ha, rfl⟩
            induction a using Sym2.ind with
            | _ a₁ a₂ =>
              rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
              exact SimpleGraph.mem_edgeFinset.mp (hsub ha)
        · intro x₁ hx₁ x₂ hx₂ hne w ⟨hw₁, hw₂⟩
          rcases Finset.mem_insert.mp hx₁ with rfl | hx₁' <;>
          rcases Finset.mem_insert.mp hx₂ with rfl | hx₂'
          · exact hne rfl
          · rcases Finset.mem_image.mp hx₂' with ⟨a₂, _, rfl⟩
            rcases Sym2.mem_map.mp hw₂ with ⟨w₂, _, rfl⟩
            rcases Sym2.mem_iff.mp hw₁ with hw | hw
            · exact w₂.2.1 hw
            · exact w₂.2.2 hw
          · rcases Finset.mem_image.mp hx₁' with ⟨a₁, _, rfl⟩
            rcases Sym2.mem_map.mp hw₁ with ⟨w₁, _, rfl⟩
            rcases Sym2.mem_iff.mp hw₂ with hw | hw
            · exact w₁.2.1 hw
            · exact w₁.2.2 hw
          · rcases Finset.mem_image.mp hx₁' with ⟨a₁, ha₁, rfl⟩
            rcases Finset.mem_image.mp hx₂' with ⟨a₂, ha₂, rfl⟩
            rcases Sym2.mem_map.mp hw₁ with ⟨w₁, hw₁', rfl⟩
            rcases Sym2.mem_map.mp hw₂ with ⟨w₂, hw₂', hw_eq⟩
            have : w₁ = w₂ := Subtype.ext hw_eq.symm
            subst this
            exact hdisj a₁ ha₁ a₂ ha₂ (fun h => hne (by rw [h])) w₁ ⟨hw₁', hw₂'⟩
        · rw [Finset.card_insert_of_notMem hnot_mem,
            Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective), hcard]
          omega
      · intro M₁ _ M₂ _ heq
        have hnot₁ : s(v, u) ∉ M₁.image (Sym2.map Subtype.val) := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
          have hv : v ∈ Sym2.map Subtype.val a := by rw [ha]; simp
          rcases Sym2.mem_map.mp hv with ⟨w, _, hw⟩; exact w.2.1 hw
        have hnot₂ : s(v, u) ∉ M₂.image (Sym2.map Subtype.val) := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
          have hv : v ∈ Sym2.map Subtype.val a := by rw [ha]; simp
          rcases Sym2.mem_map.mp hv with ⟨w, _, hw⟩; exact w.2.1 hw
        have heq' : M₁.image (Sym2.map Subtype.val) = M₂.image (Sym2.map Subtype.val) := by
          have := congrArg (fun S => S.erase s(v, u)) heq
          simpa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] using this
        exact Finset.image_injective (Sym2.map.injective Subtype.val_injective) heq'
      · intro N hN
        rw [Finset.mem_filter, mem_kMatchings_iff] at hN
        rcases hN with ⟨⟨⟨hsub, hdisj⟩, hcard⟩, hvu_mem⟩
        let N' := N.erase s(v, u)
        have hno_vu : ∀ e ∈ N', v ∉ e ∧ u ∉ e := by
          intro e he
          have he_ne : e ≠ s(v, u) := (Finset.mem_erase.mp he).1
          have heN : e ∈ N := (Finset.mem_erase.mp he).2
          exact ⟨fun hv => hdisj e heN s(v, u) hvu_mem he_ne v ⟨hv, by simp⟩,
                 fun hu => hdisj e heN s(v, u) hvu_mem he_ne u ⟨hu, by simp⟩⟩
        let M : Finset (Sym2 {w : V // w ≠ v ∧ w ≠ u}) :=
          (delVerts G (fun w => w ≠ v ∧ w ≠ u)).edgeFinset.filter (fun e => Sym2.map Subtype.val e ∈ N')
        have himg : M.image (Sym2.map Subtype.val) = N' := by
          ext x
          simp only [M, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨a, ⟨_, haN⟩, rfl⟩; exact haN
          · intro hxN'
            induction x using Sym2.ind with
            | _ a b =>
              have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (hsub (Finset.mem_erase.mp hxN').2)
              have ha : a ≠ v ∧ a ≠ u :=
                ⟨fun h => (hno_vu s(a, b) hxN').1 (by simp [h]),
                 fun h => (hno_vu s(a, b) hxN').2 (by simp [h])⟩
              have hb : b ≠ v ∧ b ≠ u :=
                ⟨fun h => (hno_vu s(a, b) hxN').1 (by simp [h]),
                 fun h => (hno_vu s(a, b) hxN').2 (by simp [h])⟩
              refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨?_, ?_⟩, by simp⟩
              · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hadj
              · simpa using hxN'
        refine ⟨M, ?_, by rw [himg, Finset.insert_erase hvu_mem]⟩
        rw [mem_kMatchings_iff]
        refine ⟨⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
        · intro e₁ he₁ e₂ he₂ hne w ⟨hw₁, hw₂⟩
          have h1 := (Finset.mem_erase.mp (Finset.mem_filter.mp he₁).2).2
          have h2 := (Finset.mem_erase.mp (Finset.mem_filter.mp he₂).2).2
          exact hdisj _ h1 _ h2 (fun h => hne (Sym2.map.injective Subtype.val_injective h)) w.1
            ⟨Sym2.mem_map.mpr ⟨w, hw₁, rfl⟩, Sym2.mem_map.mpr ⟨w, hw₂, rfl⟩⟩
        · have hc := congrArg Finset.card himg
          rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at hc
          rw [hc, Finset.card_erase_of_mem hvu_mem, hcard]
    · rw [ite_eq_right hk]
      have hk0 : k = 0 := by omega
      subst hk0
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro M hM
      rw [Finset.mem_filter, mem_kMatchings_iff] at hM
      have := Finset.card_eq_zero.mp hM.1.2
      subst this
      exact Finset.notMem_empty _ hM.2

/-- Helper: `Fintype.card {w : V // w ≠ v} = Fintype.card V - 1`. -/
lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V // w ≠ v} = Fintype.card V - 1 := by
  have h1 : Fintype.card {w : V // w = v} = 1 := Fintype.card_unique
  rw [Fintype.card_subtype_compl, h1]

/-- Matching polynomial recurrence for an isolated vertex `v`. -/
lemma matchingPoly_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hiso : ∀ w, ¬G.Adj v w) :
    matchingPoly G = Polynomial.X * matchingPoly (delVerts G (fun w => w ≠ v)) := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hcard : Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V := by
    rw [card_subtype_ne v]; omega
  unfold matchingPoly
  rw [Finset.mul_sum]
  set m := Fintype.card {w : V // w ≠ v}
  have hm : Fintype.card V = m + 1 := hcard.symm
  rw [hm, Finset.sum_range_succ]
  have hlast : matchingCount G (m + 1) = 0 := matchingCount_eq_zero_of_gt G (by omega)
  rw [hlast, Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [matchingCount_isolated G v hiso k]
  by_cases h2k : 2 * k ≤ m
  · have hexp : m + 1 - 2 * k = (m - 2 * k) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  · have h0 : matchingCount (delVerts G (fun w => w ≠ v)) k = 0 :=
      matchingCount_eq_zero_of_gt _ (by omega)
    rw [h0]; simp

/-- Matching polynomial recurrence for a leaf `v` with unique neighbor `u`. -/
lemma matchingPoly_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u : V}
    (huv : G.Adj v u) (huniq : ∀ w, G.Adj v w → w = u) :
    matchingPoly G =
      Polynomial.X * matchingPoly (delVerts G (fun w => w ≠ v)) -
      matchingPoly (delVerts G (fun w => w ≠ v ∧ w ≠ u)) := by
  have hne : u ≠ v := (G.ne_of_adj huv).symm
  have hcard1 : Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V := by
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    rw [card_subtype_ne v]; omega
  have hcard2 : Fintype.card {w : V // w ≠ v ∧ w ≠ u} + 2 = Fintype.card V := by
    have h1 : Fintype.card {w : V // w ≠ v ∧ w ≠ u} =
        Fintype.card {w : V // w ∉ ({v, u} : Finset V)} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun w => ?_)
      simp [Finset.mem_insert, Finset.mem_singleton]
    have h2 : Fintype.card {w : V // w ∉ ({v, u} : Finset V)} = Fintype.card V - ({v, u} : Finset V).card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hpair : ({v, u} : Finset V).card = 2 := Finset.card_pair hne.symm
    have hle2 : 2 ≤ Fintype.card V := by
      rw [← hpair]; exact Finset.card_le_univ _
    omega
  set m₂ := Fintype.card {w : V // w ≠ v ∧ w ≠ u}
  have hm₁ : Fintype.card {w : V // w ≠ v} = m₂ + 1 := by omega
  have hm₀ : Fintype.card V = m₂ + 2 := by omega
  unfold matchingPoly
  rw [hm₀, hm₁, Finset.mul_sum]
  -- Expand LHS sum using matchingCount_leaf
  have hlhs : ∑ k ∈ Finset.range (m₂ + 2 + 1),
      Polynomial.C ((-1 : ℝ) ^ k * (matchingCount G k : ℝ)) * Polynomial.X ^ (m₂ + 2 - 2 * k) =
      (∑ k ∈ Finset.range (m₂ + 2 + 1),
        Polynomial.C ((-1 : ℝ) ^ k * (matchingCount (delVerts G (fun w => w ≠ v)) k : ℝ)) *
          Polynomial.X ^ (m₂ + 2 - 2 * k)) +
      (∑ k ∈ Finset.range (m₂ + 2 + 1),
        Polynomial.C ((-1 : ℝ) ^ k *
          ((if 1 ≤ k then matchingCount (delVerts G (fun w => w ≠ v ∧ w ≠ u)) (k - 1) else 0 : ℕ) : ℝ)) *
          Polynomial.X ^ (m₂ + 2 - 2 * k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [matchingCount_leaf G huv huniq k, Nat.cast_add, mul_add, map_add, add_mul]
  rw [hlhs]
  -- First sum equals X * matchingPoly (G - v)
  have hpart1 : ∑ k ∈ Finset.range (m₂ + 2 + 1),
      Polynomial.C ((-1 : ℝ) ^ k * (matchingCount (delVerts G (fun w => w ≠ v)) k : ℝ)) *
        Polynomial.X ^ (m₂ + 2 - 2 * k) =
      ∑ k ∈ Finset.range (m₂ + 1 + 1),
        Polynomial.X * (Polynomial.C ((-1 : ℝ) ^ k * (matchingCount (delVerts G (fun w => w ≠ v)) k : ℝ)) *
          Polynomial.X ^ (m₂ + 1 - 2 * k)) := by
    rw [Finset.sum_range_succ]
    have h0 : matchingCount (delVerts G (fun w => w ≠ v)) (m₂ + 2) = 0 :=
      matchingCount_eq_zero_of_gt _ (by omega)
    rw [h0, Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h2k : 2 * k ≤ m₂ + 1
    · have hexp : m₂ + 2 - 2 * k = (m₂ + 1 - 2 * k) + 1 := by omega
      rw [hexp, pow_succ]; ring
    · have h0' : matchingCount (delVerts G (fun w => w ≠ v)) k = 0 :=
        matchingCount_eq_zero_of_gt _ (by omega)
      rw [h0']; simp
  -- Second sum equals - matchingPoly (G - {v, u})
  have hpart2 : ∑ k ∈ Finset.range (m₂ + 2 + 1),
      Polynomial.C ((-1 : ℝ) ^ k *
        ((if 1 ≤ k then matchingCount (delVerts G (fun w => w ≠ v ∧ w ≠ u)) (k - 1) else 0 : ℕ) : ℝ)) *
        Polynomial.X ^ (m₂ + 2 - 2 * k) =
      -(∑ j ∈ Finset.range (m₂ + 1),
        Polynomial.C ((-1 : ℝ) ^ j * (matchingCount (delVerts G (fun w => w ≠ v ∧ w ≠ u)) j : ℝ)) *
          Polynomial.X ^ (m₂ - 2 * j)) := by
    rw [Finset.sum_range_succ']
    have hzero0 : Polynomial.C ((-1 : ℝ) ^ 0 *
        ((if 1 ≤ 0 then matchingCount (delVerts G (fun w => w ≠ v ∧ w ≠ u)) (0 - 1) else 0 : ℕ) : ℝ)) *
        Polynomial.X ^ (m₂ + 2 - 2 * 0) = 0 := by simp
    rw [hzero0, add_zero, Finset.sum_range_succ]
    have hlast : matchingCount (delVerts G (fun w => w ≠ v ∧ w ≠ u)) (m₂ + 1) = 0 :=
      matchingCount_eq_zero_of_gt _ (by omega)
    have hlast0 : Polynomial.C ((-1 : ℝ) ^ (m₂ + 1 + 1) *
        ((if 1 ≤ m₂ + 1 + 1 then matchingCount (delVerts G (fun w => w ≠ v ∧ w ≠ u)) (m₂ + 1 + 1 - 1) else 0 : ℕ) : ℝ)) *
        Polynomial.X ^ (m₂ + 2 - 2 * (m₂ + 1 + 1)) = 0 := by
      simp [hlast]
    rw [hlast0, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [show 1 ≤ j + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
    have hexp : m₂ + 2 - 2 * (j + 1) = m₂ - 2 * j := by omega
    rw [hexp, pow_succ, show (-1 : ℝ) ^ j * (-1) * (matchingCount (delVerts G (fun w => w ≠ v ∧ w ≠ u)) j : ℝ) =
      -((-1 : ℝ) ^ j * (matchingCount (delVerts G (fun w => w ≠ v ∧ w ≠ u)) j : ℝ)) by ring,
      map_neg, neg_mul]
  rw [hpart1, hpart2, sub_eq_add_neg]

/-- Helper: characteristic polynomial of `adjMatrix` is invariant under graph isomorphism. -/
lemma charpoly_adjMatrix_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
  have hre : (G.adjMatrix ℝ).reindex e.toEquiv e.toEquiv = H.adjMatrix ℝ := by
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
    exact if_congr e.symm.map_adj_iff rfl rfl
  rw [← hre, Matrix.charpoly_reindex]

/-- Characteristic polynomial recurrence for an isolated vertex `v`. -/
lemma charpoly_adjMatrix_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hiso : ∀ w, ¬G.Adj v w) :
    (G.adjMatrix ℝ).charpoly =
      Polynomial.X * ((delVerts G (fun w => w ≠ v)).adjMatrix ℝ).charpoly := by
  set m := Fintype.card {w : V // w ≠ v}
  let eSub : {w : V // w ≠ v} ≃ Fin m := Fintype.equivFin _
  let e : V ≃ Fin (m + 1) :=
    (Equiv.optionSubtypeNe v).symm.trans ((Equiv.optionCongr eSub).trans (finSuccEquiv m).symm)
  have he0 : e v = 0 := by simp [e]
  have he_succ : ∀ w : {w : V // w ≠ v}, e w.1 = (eSub w).succ := by
    intro w; simp [e, Equiv.optionSubtypeNe]
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (G.adjMatrix ℝ).reindex e e
  have hchar_eq : (G.adjMatrix ℝ).charpoly = A.charpoly := (Matrix.charpoly_reindex e _).symm
  have hsub_eq : A.submatrix Fin.succ Fin.succ =
      ((delVerts G (fun w => w ≠ v)).adjMatrix ℝ).reindex eSub eSub := by
    ext i j
    simp only [A, Matrix.submatrix_apply, Matrix.reindex_apply, SimpleGraph.adjMatrix_apply]
    have hi : e.symm i.succ = (eSub.symm i).1 := by
      apply e.injective; rw [Equiv.apply_symm_apply, he_succ, Equiv.apply_symm_apply]
    have hj : e.symm j.succ = (eSub.symm j).1 := by
      apply e.injective; rw [Equiv.apply_symm_apply, he_succ, Equiv.apply_symm_apply]
    rw [hi, hj]; rfl
  have hrow0 : ∀ j : Fin (m + 1), A 0 j = 0 := by
    intro j
    simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
    have h0 : e.symm 0 = v := by apply e.injective; rw [Equiv.apply_symm_apply, he0]
    rw [h0, ite_eq_right (hiso _)]
  rw [hchar_eq, ← Matrix.charpoly_reindex eSub, ← hsub_eq]
  set M : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℝ) :=
    Matrix.scalar (Fin (m + 1)) Polynomial.X - A.map Polynomial.C
  change M.det = Polynomial.X * (A.submatrix Fin.succ Fin.succ).charpoly
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hrest : ∑ i : Fin m, (-1 : Polynomial ℝ) ^ (i.succ : ℕ) * M 0 i.succ *
      (M.submatrix Fin.succ i.succ.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : M 0 i.succ = 0 := by
      have hne0 : (0 : Fin (m + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      simp [M, Matrix.scalar_apply, hne0, hrow0]
    rw [h0, mul_zero, zero_mul]
  rw [hrest, add_zero]
  have h00 : M 0 0 = Polynomial.X := by
    simp [M, Matrix.scalar_apply, hrow0]
  have hsubm : M.submatrix Fin.succ (Fin.succAbove 0) =
      Matrix.scalar (Fin m) Polynomial.X - (A.submatrix Fin.succ Fin.succ).map Polynomial.C := by
    ext i j
    simp [M, Matrix.submatrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.succAbove_zero,
      Fin.succ_inj]
  rw [h00, hsubm]
  unfold Matrix.charpoly Matrix.charmatrix
  simp

/-- Characteristic polynomial recurrence for a leaf `v` with unique neighbor `u`. -/
lemma charpoly_adjMatrix_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u : V}
    (huv : G.Adj v u) (huniq : ∀ w, G.Adj v w → w = u) :
    (G.adjMatrix ℝ).charpoly =
      Polynomial.X * ((delVerts G (fun w => w ≠ v)).adjMatrix ℝ).charpoly -
      ((delVerts G (fun w => w ≠ v ∧ w ≠ u)).adjMatrix ℝ).charpoly := by
  have huv_ne : u ≠ v := (G.ne_of_adj huv).symm
  set m₂ := Fintype.card {w : V // w ≠ v ∧ w ≠ u}
  let e2 : {w : V // w ≠ v ∧ w ≠ u} ≃ Fin m₂ := Fintype.equivFin _
  let uSub : {w : V // w ≠ v} := ⟨u, huv_ne⟩
  let e1_sub : {w : {w : V // w ≠ v} // w ≠ uSub} ≃ {w : V // w ≠ v ∧ w ≠ u} :=
    { toFun := fun x => ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e1 : {w : V // w ≠ v} ≃ Fin (m₂ + 1) :=
    (Equiv.optionSubtypeNe uSub).symm.trans ((Equiv.optionCongr (e1_sub.trans e2)).trans (finSuccEquiv m₂).symm)
  let e0 : V ≃ Fin (m₂ + 1 + 1) :=
    (Equiv.optionSubtypeNe v).symm.trans ((Equiv.optionCongr e1).trans (finSuccEquiv (m₂ + 1)).symm)
  have he0_v : e0 v = 0 := by simp [e0]
  have he1_u : e1 uSub = 0 := by simp [e1]
  have he0_sub : ∀ w : {w : V // w ≠ v}, e0 w.1 = (e1 w).succ := by
    intro w; simp [e0, Equiv.optionSubtypeNe]
  have he0_u : e0 u = (0 : Fin (m₂ + 1)).succ := by
    simpa [he1_u] using he0_sub uSub
  have he1_sub2 : ∀ w : {w : V // w ≠ v ∧ w ≠ u}, e1 ⟨w.1, w.2.1⟩ = (e2 w).succ := by
    intro w
    have hne : (⟨w.1, w.2.1⟩ : {w : V // w ≠ v}) ≠ uSub := fun h => w.2.2 (congrArg Subtype.val h)
    have hopt : (Equiv.optionSubtypeNe uSub).symm ⟨w.1, w.2.1⟩ = some ⟨⟨w.1, w.2.1⟩, hne⟩ := by
      apply (Equiv.optionSubtypeNe uSub).injective
      rw [Equiv.apply_symm_apply]; rfl
    change (finSuccEquiv m₂).symm (Option.map (e1_sub.trans e2) ((Equiv.optionSubtypeNe uSub).symm ⟨w.1, w.2.1⟩)) = _
    rw [hopt]; rfl
  let A : Matrix (Fin (m₂ + 2)) (Fin (m₂ + 2)) ℝ := (G.adjMatrix ℝ).reindex e0 e0
  have hA_symm : ∀ i j, A i j = A j i := fun i j => by
    simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
      SimpleGraph.adj_comm]
  have hA_row0 : ∀ j : Fin (m₂ + 2), A 0 j = if j = (0 : Fin (m₂ + 1)).succ then 1 else 0 := by
    intro j
    simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
    have h0 : e0.symm 0 = v := by apply e0.injective; rw [Equiv.apply_symm_apply, he0_v]
    rw [h0]
    by_cases hj : j = (0 : Fin (m₂ + 1)).succ
    · subst hj
      have hu' : e0.symm (0 : Fin (m₂ + 1)).succ = u := by
        apply e0.injective; rw [Equiv.apply_symm_apply, he0_u]
      rw [hu', ite_eq_left huv, ite_eq_left rfl]
    · rw [ite_eq_right hj, ite_eq_right]
      intro hadj
      have hwu : e0.symm j = u := huniq _ hadj
      exact hj (by rw [← Equiv.apply_symm_apply e0 j, hwu, he0_u])
  have hsub1 : A.submatrix Fin.succ Fin.succ =
      ((delVerts G (fun w => w ≠ v)).adjMatrix ℝ).reindex e1 e1 := by
    ext i j
    simp only [A, Matrix.submatrix_apply, Matrix.reindex_apply, SimpleGraph.adjMatrix_apply]
    have hi : e0.symm i.succ = (e1.symm i).1 := by
      apply e0.injective; rw [Equiv.apply_symm_apply, he0_sub, Equiv.apply_symm_apply]
    have hj : e0.symm j.succ = (e1.symm j).1 := by
      apply e0.injective; rw [Equiv.apply_symm_apply, he0_sub, Equiv.apply_symm_apply]
    rw [hi, hj]; rfl
  have hsub2 : (A.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ =
      ((delVerts G (fun w => w ≠ v ∧ w ≠ u)).adjMatrix ℝ).reindex e2 e2 := by
    rw [hsub1]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.reindex_apply, SimpleGraph.adjMatrix_apply]
    have hi : (e1.symm i.succ).1 = (e2.symm i).1 := by
      have : e1.symm i.succ = ⟨(e2.symm i).1, (e2.symm i).2.1⟩ := by
        apply e1.injective; rw [Equiv.apply_symm_apply, he1_sub2, Equiv.apply_symm_apply]
      rw [this]
    have hj : (e1.symm j.succ).1 = (e2.symm j).1 := by
      have : e1.symm j.succ = ⟨(e2.symm j).1, (e2.symm j).2.1⟩ := by
        apply e1.injective; rw [Equiv.apply_symm_apply, he1_sub2, Equiv.apply_symm_apply]
      rw [this]
    change (if G.Adj (e1.symm i.succ).1 (e1.symm j.succ).1 then (1 : ℝ) else 0) =
      if G.Adj (e2.symm i).1 (e2.symm j).1 then 1 else 0
    rw [hi, hj]
  rw [← Matrix.charpoly_reindex e0, ← Matrix.charpoly_reindex e1, ← Matrix.charpoly_reindex e2,
    ← hsub1, ← hsub2]
  change A.charpoly = Polynomial.X * (A.submatrix Fin.succ Fin.succ).charpoly -
    ((A.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).charpoly
  set M : Matrix (Fin (m₂ + 2)) (Fin (m₂ + 2)) (Polynomial ℝ) :=
    Matrix.scalar (Fin (m₂ + 2)) Polynomial.X - A.map Polynomial.C
  change M.det = Polynomial.X * (A.submatrix Fin.succ Fin.succ).charpoly -
    ((A.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).charpoly
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∑ i : Fin m₂, (-1 : Polynomial ℝ) ^ (i.succ.succ : ℕ) * M 0 i.succ.succ *
      (M.submatrix Fin.succ i.succ.succ.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : M 0 i.succ.succ = 0 := by
      have hne1 : i.succ.succ ≠ (0 : Fin (m₂ + 1)).succ := fun h =>
        Fin.succ_ne_zero i (Fin.succ_injective _ h)
      have hne0 : (0 : Fin (m₂ + 2)) ≠ i.succ.succ := (Fin.succ_ne_zero _).symm
      simp only [M, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
        hne0, ↓reduceIte, zero_sub]
      rw [hA_row0, ite_eq_right hne1]; simp
    rw [h0, mul_zero, zero_mul]
  rw [hrest, add_zero]
  have hM00 : M 0 0 = Polynomial.X := by
    simp [M, Matrix.scalar_apply, hA_row0]
  have hsubM0 : M.submatrix Fin.succ (Fin.succAbove 0) =
      Matrix.scalar (Fin (m₂ + 1)) Polynomial.X - (A.submatrix Fin.succ Fin.succ).map Polynomial.C := by
    ext i j
    simp [M, Matrix.submatrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.succAbove_zero,
      Fin.succ_inj]
  have hM01 : M 0 (0 : Fin (m₂ + 1)).succ = -1 := by
    simp [M, Matrix.scalar_apply, hA_row0]
  set N : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) (Polynomial ℝ) :=
    M.submatrix Fin.succ ((0 : Fin (m₂ + 1)).succ.succAbove)
  have hN_det : N.det = -((A.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).charpoly := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hN_rest : ∑ i : Fin m₂, (-1 : Polynomial ℝ) ^ (i.succ : ℕ) * N i.succ 0 *
        (N.submatrix i.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : N i.succ 0 = 0 := by
        have hcol0 : ((0 : Fin (m₂ + 1)).succ.succAbove 0) = 0 := by simp [Fin.succAbove]
        have hne1 : i.succ.succ ≠ (0 : Fin (m₂ + 1)).succ := fun h =>
          Fin.succ_ne_zero i (Fin.succ_injective _ h)
        simp only [N, Matrix.submatrix_apply, hcol0, M, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, Matrix.map_apply, Fin.succ_ne_zero, ↓reduceIte, zero_sub]
        rw [hA_symm, hA_row0, ite_eq_right hne1]; simp
      rw [h0, mul_zero, zero_mul]
    rw [hN_rest, add_zero]
    have hN00 : N 0 0 = -1 := by
      have hcol0 : ((0 : Fin (m₂ + 1)).succ.succAbove 0) = 0 := by simp [Fin.succAbove]
      simp only [N, Matrix.submatrix_apply, hcol0, M, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, Matrix.map_apply, Fin.succ_ne_zero, ↓reduceIte, zero_sub]
      rw [hA_symm, hA_row0, ite_eq_left rfl]; simp
    have hNsub : N.submatrix (Fin.succAbove 0) Fin.succ =
        Matrix.scalar (Fin m₂) Polynomial.X -
          ((A.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).map Polynomial.C := by
      ext i j
      simp [N, M, Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.scalar_apply,
        Matrix.diagonal_apply, Fin.succ_inj]
    rw [hN00, hNsub]
    unfold Matrix.charpoly Matrix.charmatrix
    simp
  rw [hM00, hsubM0, hM01]
  change 1 * Polynomial.X * (A.submatrix Fin.succ Fin.succ).charpoly +
    (-1 : Polynomial ℝ) ^ (1 : ℕ) * (-1) * N.det = _
  rw [hN_det]
  ring

/-! ## Section 3: Every Finite Nonempty Forest Has a Vertex of Degree `<= 1` -/

/-- Every acyclic simple graph on a finite nonempty vertex set has a vertex of degree `<= 1`
(either isolated or a leaf with a unique neighbor). -/
lemma forest_exists_deg_le_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hacyc : F.IsAcyclic) :
    ∃ v : V, (∀ w, ¬F.Adj v w) ∨ (∃ u : V, F.Adj v u ∧ ∀ w, F.Adj v w → w = u) := by
  classical
  have hlen_bdd : ∀ (u v : V) (p : F.Walk u v), p.IsPath → p.length ≤ Fintype.card V := by
    intro u v p hp
    have h1 : p.support.length = p.length + 1 := p.length_support
    have h2 : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
    omega
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun k => ∃ u v : V, ∃ p : F.Walk u v, p.IsPath ∧ p.length = k)
  have hS_ne : S.Nonempty := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),
      v₀, v₀, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩⟩
  set kmax := S.max' hS_ne
  have hkmax_mem : kmax ∈ S := Finset.max'_mem S hS_ne
  rcases (Finset.mem_filter.mp hkmax_mem).2 with ⟨u₀, v₀, p, hp, hplen⟩
  refine ⟨v₀, ?_⟩
  by_cases hdeg0 : ∀ w, ¬F.Adj v₀ w
  · exact Or.inl hdeg0
  · push Not at hdeg0
    rcases hdeg0 with ⟨w₁, hw₁⟩
    refine Or.inr ⟨w₁, hw₁, fun w₂ hw₂ => ?_⟩
    -- Helper: any neighbor w of v₀ must belong to p.support (otherwise extending p contradicts maximality)!
    have hmem_supp : ∀ w, F.Adj v₀ w → w ∈ p.support := by
      intro w hw
      by_contra hnot
      let p' : F.Walk w u₀ := SimpleGraph.Walk.cons hw.symm p.reverse
      have hp' : p'.IsPath := by
        rw [SimpleGraph.Walk.cons_isPath_iff]
        refine ⟨hp.reverse, ?_⟩
        simpa [SimpleGraph.Walk.support_reverse] using hnot
      have hlen' : p'.length = kmax + 1 := by simp [p', hplen]
      have hle' : kmax + 1 ≤ Fintype.card V := hlen' ▸ hlen_bdd w u₀ p' hp'
      have hmem' : kmax + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), w, u₀, p', hp', hlen'⟩
      have := Finset.le_max' S (kmax + 1) hmem'
      omega
    -- Moreover, if p = nil then p.support = [v₀], contradicting hw₁ (since F is loopless)!
    -- So p.reverse must be of the form Walk.cons hprev q!
    -- Any neighbor w ∈ p.support other than the penultimate vertex creates a cycle in F!
    cases hrev : p.reverse with
    | nil =>
      have hw1_mem := hmem_supp w₁ hw₁
      have hsupp : p.support = [u₀] := by
        have h := congrArg SimpleGraph.Walk.support hrev
        rw [SimpleGraph.Walk.support_reverse] at h
        have := congrArg List.reverse h
        simpa using this
      rw [hsupp, List.mem_singleton] at hw1_mem
      exact absurd (hw1_mem ▸ hw₁) (F.loopless.irrefl _)
    | @cons _ b _ hprev q =>
      have heq_b : ∀ w, F.Adj v₀ w → w = b := by
        intro w hw
        by_contra hwb
        have hw_mem : w ∈ p.reverse.support := by
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hmem_supp w hw
        rw [hrev, SimpleGraph.Walk.support_cons, List.mem_cons] at hw_mem
        rcases hw_mem with rfl | hw_q
        · exact F.loopless.irrefl _ hw
        · have hq_path : q.IsPath := by
            have := hp.reverse; rw [hrev, SimpleGraph.Walk.cons_isPath_iff] at this; exact this.1
          have hv0_not_q : v₀ ∉ q.support := by
            have := hp.reverse; rw [hrev, SimpleGraph.Walk.cons_isPath_iff] at this; exact this.2
          let r := q.takeUntil w hw_q
          have hr_path : r.IsPath := hq_path.takeUntil hw_q
          have hv0_not_r : v₀ ∉ r.support := fun hm =>
            hv0_not_q (SimpleGraph.Walk.support_takeUntil_subset_support q hw_q hm)
          have hpath_vr : (SimpleGraph.Walk.cons hprev r).IsPath :=
            SimpleGraph.Walk.IsPath.cons hr_path hv0_not_r
          have hnot_edge : s(w, v₀) ∉ (SimpleGraph.Walk.cons hprev r).edges := by
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
            push Not
            refine ⟨?_, fun hm => ?_⟩
            · intro heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact (F.ne_of_adj hw).symm h1
              · exact hwb h1
            · exact hv0_not_r (SimpleGraph.Walk.fst_mem_support_of_mem_edges r
                (by rwa [Sym2.eq_swap] at hm))
          have hcyc_rev : (SimpleGraph.Walk.cons hw (SimpleGraph.Walk.cons hprev r).reverse).IsCycle := by
            rw [SimpleGraph.Walk.cons_isCycle_iff]
            refine ⟨hpath_vr.reverse, ?_⟩
            rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
            exact hnot_edge
          exact hacyc _ hcyc_rev
      exact (heq_b w₂ hw₂).trans (heq_b w₁ hw₁).symm

/-- Any injective graph homomorphism into an acyclic graph implies the domain is acyclic. -/
lemma isAcyclic_of_inj_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (hH : H.IsAcyclic) : G.IsAcyclic := by
  intro u c hc
  exact hH (c.map f) (hc.map hf)

/-- Induced subgraph of an acyclic graph is acyclic. -/
lemma isAcyclic_delVerts {V : Type*} {G : SimpleGraph V} (P : V → Prop) (hG : G.IsAcyclic) :
    (delVerts G P).IsAcyclic :=
  isAcyclic_of_inj_hom (SimpleGraph.Embedding.induce (G := G) {w | P w}).toHom
    (SimpleGraph.Embedding.induce (G := G) {w | P w}).injective hG

/-- **Fundamental Forest Theorem**: For every acyclic graph `F` on a finite type `V`,
`(F.adjMatrix ℝ).charpoly = matchingPoly F`. -/
theorem charpoly_adjMatrix_forest :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj],
      Fintype.card V = n → F.IsAcyclic → (F.adjMatrix ℝ).charpoly = matchingPoly F := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ F _ hcard hacyc
    by_cases hn0 : n = 0
    · subst hn0
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
      have hch : (F.adjMatrix ℝ).charpoly = 1 := by
        unfold Matrix.charpoly Matrix.charmatrix
        exact Matrix.det_isEmpty
      have hmp : matchingPoly F = 1 := by
        unfold matchingPoly
        rw [hcard]
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
        have h0 : matchingCount F 0 = 1 := by
          unfold matchingCount kMatchings
          have h1 : (F.edgeFinset.powersetCard 0).filter (IsMatching F) = {∅} := by
            ext M; simp [IsMatching]
          rw [h1, Finset.card_singleton]
        rw [h0]; simp
      exact hch.trans hmp.symm
    · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      rcases forest_exists_deg_le_one F hacyc with ⟨v, hiso | ⟨u, huv, huniq⟩⟩
      · rw [charpoly_adjMatrix_isolated F v hiso, matchingPoly_isolated F v hiso]
        congr 1
        have hcard1 : Fintype.card {w : V // w ≠ v} < n := by
          rw [card_subtype_ne v, hcard]; omega
        exact ih _ hcard1 (delVerts F (fun w => w ≠ v)) rfl (isAcyclic_delVerts _ hacyc)
      · rw [charpoly_adjMatrix_leaf F huv huniq, matchingPoly_leaf F huv huniq]
        have hcard1 : Fintype.card {w : V // w ≠ v} < n := by
          rw [card_subtype_ne v, hcard]; omega
        have hcard2 : Fintype.card {w : V // w ≠ v ∧ w ≠ u} < n := by
          have hne : u ≠ v := (F.ne_of_adj huv).symm
          have h1 : Fintype.card {w : V // w ≠ v ∧ w ≠ u} =
              Fintype.card {w : V // w ∉ ({v, u} : Finset V)} :=
            Fintype.card_congr (Equiv.subtypeEquivRight fun w => by simp)
          rw [h1, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair hne.symm, hcard]
          omega
        rw [ih _ hcard1 (delVerts F (fun w => w ≠ v)) rfl (isAcyclic_delVerts _ hacyc),
            ih _ hcard2 (delVerts F (fun w => w ≠ v ∧ w ≠ u)) rfl (isAcyclic_delVerts _ hacyc)]

/-! ## Section 4: Subdivision Tree `S(T)`, Bipartite Sign Similarity, and `lapCoeff = matchingCount` -/

/-- The subdivision graph `S(G)` on `V ⊕ {e // e ∈ G.edgeFinset}`, where each edge `e = {u, v}`
is subdivided by a degree-2 vertex `Sum.inr e` adjacent to `Sum.inl u` and `Sum.inl v`. -/
def subdivGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph (V ⊕ {e : Sym2 V // e ∈ G.edgeFinset}) where
  Adj
    | Sum.inl v, Sum.inr e => v ∈ e.1
    | Sum.inr e, Sum.inl v => v ∈ e.1
    | _, _ => False
  symm := ⟨fun a b h => by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a h => by cases a <;> exact h⟩

instance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (subdivGraph G).Adj := by
  intro a b; cases a <;> cases b <;> unfold subdivGraph <;> infer_instance

/-- Every finite acyclic graph `F` admits a proper 2-coloring `col : V -> Bool`. -/
lemma forest_bipartite_coloring :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj],
      Fintype.card V = n → F.IsAcyclic → ∃ col : V → Bool, ∀ u v, F.Adj u v → col u ≠ col v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ F _ hcard hacyc
    by_cases hn0 : n = 0
    · subst hn0
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
      exact ⟨fun v => isEmptyElim v, fun u => isEmptyElim u⟩
    · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      rcases forest_exists_deg_le_one F hacyc with ⟨v, hiso | ⟨u, huv, huniq⟩⟩
      · have hcard1 : Fintype.card {w : V // w ≠ v} < n := by
          rw [card_subtype_ne v, hcard]; omega
        obtain ⟨col₁, hcol₁⟩ := ih _ hcard1 (delVerts F (fun w => w ≠ v)) rfl (isAcyclic_delVerts _ hacyc)
        refine ⟨fun w => if hw : w = v then false else col₁ ⟨w, hw⟩, fun a b hab => ?_⟩
        have ha : a ≠ v := fun h => hiso b (h ▸ hab)
        have hb : b ≠ v := fun h => hiso a (h ▸ hab.symm)
        simp only [dite_eq_right ha, dite_eq_right hb]
        exact hcol₁ ⟨a, ha⟩ ⟨b, hb⟩ hab
      · have hcard1 : Fintype.card {w : V // w ≠ v} < n := by
          rw [card_subtype_ne v, hcard]; omega
        obtain ⟨col₁, hcol₁⟩ := ih _ hcard1 (delVerts F (fun w => w ≠ v)) rfl (isAcyclic_delVerts _ hacyc)
        have huv_ne : u ≠ v := (F.ne_of_adj huv).symm
        refine ⟨fun w => if hw : w = v then !(col₁ ⟨u, huv_ne⟩) else col₁ ⟨w, hw⟩, fun a b hab => ?_⟩
        by_cases ha : a = v
        · subst ha
          have hb : b = u := huniq b hab
          subst hb
          simp [dite_eq_right huv_ne]
        · by_cases hb : b = v
          · subst hb
            have ha' : a = u := huniq a hab.symm
            subst ha'
            simp [dite_eq_right huv_ne]
          · simp only [dite_eq_right ha, dite_eq_right hb]
            exact hcol₁ ⟨a, ha⟩ ⟨b, hb⟩ hab

/-- For any finite forest `F`, its signless Laplacian `Q(F) = D + A` has the exact same
characteristic polynomial as its Laplacian `L(F) = D - A`. -/
lemma signlessLap_charpoly_eq_lap_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hacyc : F.IsAcyclic) :
    (F.degMatrix ℝ + F.adjMatrix ℝ).charpoly = (F.lapMatrix ℝ).charpoly := by
  obtain ⟨col, hcol⟩ := forest_bipartite_coloring (Fintype.card V) F rfl hacyc
  let s : V → ℝ := fun v => if col v then 1 else -1
  let S : Matrix V V ℝ := Matrix.diagonal s
  have hSS : S * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply, s]
    split_ifs <;> norm_num
  have hsim : S * (F.degMatrix ℝ + F.adjMatrix ℝ) * S = F.lapMatrix ℝ := by
    ext i j
    simp only [S, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, SimpleGraph.lapMatrix,
      Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.diagonal_apply,
      Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, SimpleGraph.irrefl, add_zero, sub_zero, s]
      split_ifs <;> ring
    · simp only [hij, ↓reduceIte, zero_add, zero_sub]
      by_cases hadj : F.Adj i j
      · have hne := hcol i j hadj
        simp only [hadj, ↓reduceIte, s]
        cases hi : col i <;> cases hj : col j <;> simp_all
      · simp [hadj]
  rw [← hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hSS, Matrix.one_mul]

/-- Helper: deleting a vertex of degree `<= 1` preserves acyclicity in reverse. -/
lemma isAcyclic_of_del_deg_le_one {U : Type*} [DecidableEq U] (H : SimpleGraph U) (x : U)
    (hdeg1 : ∀ y₁ y₂, H.Adj x y₁ → H.Adj x y₂ → y₁ = y₂)
    (hsub : (H.induce {w : U | w ≠ x}).IsAcyclic) : H.IsAcyclic := by
  intro u c hc
  by_cases hx : x ∈ c.support
  · let c' := c.rotate x hx
    have hc' : c'.IsCycle := hc.rotate hx
    cases hwalk : c' with
    | nil => exact hc'.ne_nil hwalk
    | @cons _ y₁ _ h1 q =>
      have hq_ne_nil : ¬q.Nil := by
        intro hnil; cases hnil; exact H.loopless.irrefl x h1
      have hrev_cons : ∃ y₂, ∃ h2 : H.Adj x y₂, ∃ r : H.Walk y₂ y₁, q.reverse = SimpleGraph.Walk.cons h2 r := by
        cases hqr : q.reverse with
        | nil => exact absurd (by simpa using congrArg SimpleGraph.Walk.Nil hqr) hq_ne_nil
        | @cons _ y₂ _ h2 r => exact ⟨y₂, h2, r, rfl⟩
      rcases hrev_cons with ⟨y₂, h2, r, hqr⟩
      have hy_eq : y₁ = y₂ := hdeg1 y₁ y₂ h1 h2
      have hnodup : c'.edges.Nodup := hc'.edges_nodup
      rw [hwalk, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
      have hmem_q : s(x, y₁) ∈ q.edges := by
        rw [← List.mem_reverse, ← SimpleGraph.Walk.edges_reverse, hqr,
          SimpleGraph.Walk.edges_cons, List.mem_cons]
        exact Or.inl (by rw [hy_eq])
      exact hnodup.1 hmem_q
  · have hlift : ∀ {a b : U} (p : H.Walk a b), x ∉ p.support →
        ∀ (ha : a ≠ x) (hb : b ≠ x),
          ∃ p' : (H.induce {w : U | w ≠ x}).Walk ⟨a, ha⟩ ⟨b, hb⟩,
            p'.map (SimpleGraph.Embedding.induce _).toHom = p := by
      intro a b p
      induction p with
      | nil => intro _ ha hb; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | @cons a₁ b₁ c₁ h₁ q ihq =>
        intro hnot ha hc'
        have hb : b₁ ≠ x := fun h => hnot (by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inr (h ▸ SimpleGraph.Walk.start_mem_support q))
        have hnot_q : x ∉ q.support := fun hm => hnot (List.mem_cons_of_mem _ hm)
        obtain ⟨q', hq'⟩ := ihq hnot_q hb hc'
        have h₁' : (H.induce {w : U | w ≠ x}).Adj ⟨a₁, ha⟩ ⟨b₁, hb⟩ := h₁
        exact ⟨SimpleGraph.Walk.cons h₁' q', by simp [hq']⟩
    have hu : u ≠ x := fun h => hx (h ▸ SimpleGraph.Walk.start_mem_support c)
    obtain ⟨c', hc'⟩ := hlift c hx hu hu
    have hcyc' : c'.IsCycle := by
      rw [← hc'] at hc
      exact SimpleGraph.Walk.IsCycle.of_map hc
    exact hsub c' hcyc'

private lemma subdivGraph_isAcyclic_aux :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
      Fintype.card W = n → G.IsAcyclic → (subdivGraph G).IsAcyclic := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ G _ hcard hG
    let edgeFwd : ∀ (v : W),
        {e : Sym2 {w : W // w ≠ v} // e ∈ (delVerts G (fun w => w ≠ v)).edgeFinset} →
        {e : {e : Sym2 W // e ∈ G.edgeFinset} // v ∉ e.1} := fun v e =>
      ⟨⟨Sym2.map Subtype.val e.1, by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ a b =>
            rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            exact SimpleGraph.mem_edgeFinset.mp he⟩,
       by
          intro hv
          rcases Sym2.mem_map.mp hv with ⟨w, _, hw⟩
          exact w.2 hw⟩
    have hedge_bij : ∀ (v : W), Function.Bijective (edgeFwd v) := fun v => by
      refine ⟨?_, ?_⟩
      · intro a b hab
        have h1 : Sym2.map Subtype.val a.1 = Sym2.map Subtype.val b.1 :=
          congrArg (fun x => x.1.1) hab
        exact Subtype.ext (Sym2.map.injective Subtype.val_injective h1)
      · rintro ⟨⟨e, he⟩, hno⟩
        induction e using Sym2.ind with
        | _ a b =>
          have ha : a ≠ v := fun h => hno (by simp [h])
          have hb : b ≠ v := fun h => hno (by simp [h])
          refine ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_⟩, ?_⟩
          · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            exact SimpleGraph.mem_edgeFinset.mp he
          · apply Subtype.ext; apply Subtype.ext; simp [edgeFwd]
    let hedge_equiv : ∀ (v : W),
        {e : Sym2 {w : W // w ≠ v} // e ∈ (delVerts G (fun w => w ≠ v)).edgeFinset} ≃
        {e : {e : Sym2 W // e ∈ G.edgeFinset} // v ∉ e.1} := fun v =>
      Equiv.ofBijective (edgeFwd v) (hedge_bij v)
    have hmap_symm : ∀ (v : W) (x : {e : {e : Sym2 W // e ∈ G.edgeFinset} // v ∉ e.1}),
        Sym2.map Subtype.val ((hedge_equiv v).symm x).1 = x.1.1 := fun v x => by
      have h := (hedge_equiv v).apply_symm_apply x
      exact congrArg (fun z => z.1.1) h
    by_cases hn0 : n = 0
    · subst hn0
      have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
      intro u c _
      cases u with
      | inl v => exact isEmptyElim v
      | inr e =>
        rcases e with ⟨e, _⟩
        induction e using Sym2.ind with | _ a _ => exact isEmptyElim a
    · have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      rcases forest_exists_deg_le_one G hG with ⟨v, hiso | ⟨u, huv, huniq⟩⟩
      · have hcard1 : Fintype.card {w : W // w ≠ v} < n := by
          rw [card_subtype_ne v, hcard]; omega
        have hih := ih _ hcard1 (delVerts G (fun w => w ≠ v)) rfl (isAcyclic_delVerts _ hG)
        have hno_v : ∀ e : {e : Sym2 W // e ∈ G.edgeFinset}, v ∉ e.1 := by
          rintro ⟨e, he⟩ hv
          induction e using Sym2.ind with
          | _ a b =>
            have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact hiso b hadj
            · exact hiso a hadj.symm
        apply isAcyclic_of_del_deg_le_one (subdivGraph G) (Sum.inl v)
        · intro y₁ _ h1
          cases y₁ with
          | inl _ => exact False.elim h1
          | inr e => exact False.elim (hno_v e h1)
        · let eqE := (hedge_equiv v).symm
          let toFun : {w : W ⊕ {e : Sym2 W // e ∈ G.edgeFinset} // w ≠ Sum.inl v} →
              {w : W // w ≠ v} ⊕ {e : Sym2 {w : W // w ≠ v} // e ∈ (delVerts G (fun w => w ≠ v)).edgeFinset} :=
            fun x => match x with
              | ⟨Sum.inl w, hw⟩ => Sum.inl ⟨w, fun h => hw (by rw [h])⟩
              | ⟨Sum.inr e, _⟩ => Sum.inr (eqE ⟨e, hno_v e⟩)
          let hhom : ((subdivGraph G).induce {w | w ≠ Sum.inl v}) →g subdivGraph (delVerts G (fun w => w ≠ v)) :=
            { toFun := toFun
              map_rel' := by
                rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
                cases a <;> cases b
                · exact False.elim hab
                · rename_i w e
                  have hmem : w ∈ e.1 := hab
                  have heq : Sym2.map Subtype.val (eqE ⟨e, hno_v e⟩).1 = e.1 := hmap_symm v ⟨e, hno_v e⟩
                  change (⟨w, fun h => ha (by rw [h])⟩ : {w : W // w ≠ v}) ∈ (eqE ⟨e, hno_v e⟩).1
                  rw [← heq] at hmem
                  rcases Sym2.mem_map.mp hmem with ⟨z, hz, hzw⟩
                  have : z = ⟨w, fun h => ha (by rw [h])⟩ := Subtype.ext hzw
                  rwa [← this]
                · rename_i e w
                  have hmem : w ∈ e.1 := hab
                  have heq : Sym2.map Subtype.val (eqE ⟨e, hno_v e⟩).1 = e.1 := hmap_symm v ⟨e, hno_v e⟩
                  change (⟨w, fun h => hb (by rw [h])⟩ : {w : W // w ≠ v}) ∈ (eqE ⟨e, hno_v e⟩).1
                  rw [← heq] at hmem
                  rcases Sym2.mem_map.mp hmem with ⟨z, hz, hzw⟩
                  have : z = ⟨w, fun h => hb (by rw [h])⟩ := Subtype.ext hzw
                  rwa [← this]
                · exact False.elim hab }
          have hinj : Function.Injective hhom := by
            rintro ⟨a, ha⟩ ⟨b, hb⟩ h
            cases a <;> cases b
            · simp [hhom, toFun] at h; exact Subtype.ext (congrArg Sum.inl h)
            · simp [hhom, toFun] at h
            · simp [hhom, toFun] at h
            · simp [hhom, toFun] at h; exact Subtype.ext (congrArg Sum.inr h)
          exact isAcyclic_of_inj_hom hhom hinj hih
      · have hcard1 : Fintype.card {w : W // w ≠ v} < n := by
          rw [card_subtype_ne v, hcard]; omega
        have hih := ih _ hcard1 (delVerts G (fun w => w ≠ v)) rfl (isAcyclic_delVerts _ hG)
        let evu : {e : Sym2 W // e ∈ G.edgeFinset} :=
          ⟨s(v, u), SimpleGraph.mem_edgeFinset.mpr huv⟩
        have huniq_e : ∀ e : {e : Sym2 W // e ∈ G.edgeFinset}, v ∈ e.1 → e = evu := by
          rintro ⟨e, he⟩ hv
          apply Subtype.ext
          dsimp only [evu]
          induction e using Sym2.ind with
          | _ a b =>
            have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · rw [huniq b hadj]
            · rw [huniq a hadj.symm, Sym2.eq_swap]
        apply isAcyclic_of_del_deg_le_one (subdivGraph G) (Sum.inl v)
        · intro y₁ y₂ h1 h2
          cases y₁ with
          | inl _ => exact False.elim h1
          | inr e₁ =>
            cases y₂ with
            | inl _ => exact False.elim h2
            | inr e₂ => exact congrArg Sum.inr ((huniq_e e₁ h1).trans (huniq_e e₂ h2).symm)
        · let x_evu : {w : W ⊕ {e : Sym2 W // e ∈ G.edgeFinset} // w ≠ Sum.inl v} :=
            ⟨Sum.inr evu, by simp⟩
          apply isAcyclic_of_del_deg_le_one ((subdivGraph G).induce {w | w ≠ Sum.inl v}) x_evu
          · rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ h1 h2
            apply Subtype.ext
            dsimp only
            cases y₁ with
            | inr _ => exact False.elim h1
            | inl w₁ =>
              cases y₂ with
              | inr _ => exact False.elim h2
              | inl w₂ =>
                have hw₁ : w₁ = u := by
                  rcases Sym2.mem_iff.mp h1 with rfl | rfl
                  · exact absurd rfl hy₁
                  · rfl
                have hw₂ : w₂ = u := by
                  rcases Sym2.mem_iff.mp h2 with rfl | rfl
                  · exact absurd rfl hy₂
                  · rfl
                rw [hw₁, hw₂]
          · let eqE := (hedge_equiv v).symm
            let toFun : {y : {w : W ⊕ {e : Sym2 W // e ∈ G.edgeFinset} // w ≠ Sum.inl v} // y ≠ x_evu} →
                {w : W // w ≠ v} ⊕ {e : Sym2 {w : W // w ≠ v} // e ∈ (delVerts G (fun w => w ≠ v)).edgeFinset} :=
              fun z => match z with
                | ⟨⟨Sum.inl w, hw⟩, _⟩ => Sum.inl ⟨w, fun h => hw (by rw [h])⟩
                | ⟨⟨Sum.inr e, _⟩, hne⟩ =>
                  Sum.inr (eqE ⟨e, fun hv => hne (Subtype.ext (congrArg Sum.inr (huniq_e e hv)))⟩)
            let hhom : (((subdivGraph G).induce {w | w ≠ Sum.inl v}).induce {y | y ≠ x_evu}) →g
                subdivGraph (delVerts G (fun w => w ≠ v)) :=
              { toFun := toFun
                map_rel' := by
                  rintro ⟨⟨a, ha⟩, ha'⟩ ⟨⟨b, hb⟩, hb'⟩ hab
                  cases a <;> cases b
                  · exact False.elim hab
                  · rename_i w e
                    have hno : v ∉ e.1 := fun hv => hb' (Subtype.ext (congrArg Sum.inr (huniq_e e hv)))
                    have hmem : w ∈ e.1 := hab
                    have heq : Sym2.map Subtype.val (eqE ⟨e, hno⟩).1 = e.1 := hmap_symm v ⟨e, hno⟩
                    change (⟨w, fun h => ha (by rw [h])⟩ : {w : W // w ≠ v}) ∈ (eqE ⟨e, hno⟩).1
                    rw [← heq] at hmem
                    rcases Sym2.mem_map.mp hmem with ⟨z, hz, hzw⟩
                    have : z = ⟨w, fun h => ha (by rw [h])⟩ := Subtype.ext hzw
                    rwa [← this]
                  · rename_i e w
                    have hno : v ∉ e.1 := fun hv => ha' (Subtype.ext (congrArg Sum.inr (huniq_e e hv)))
                    have hmem : w ∈ e.1 := hab
                    have heq : Sym2.map Subtype.val (eqE ⟨e, hno⟩).1 = e.1 := hmap_symm v ⟨e, hno⟩
                    change (⟨w, fun h => hb (by rw [h])⟩ : {w : W // w ≠ v}) ∈ (eqE ⟨e, hno⟩).1
                    rw [← heq] at hmem
                    rcases Sym2.mem_map.mp hmem with ⟨z, hz, hzw⟩
                    have : z = ⟨w, fun h => hb (by rw [h])⟩ := Subtype.ext hzw
                    rwa [← this]
                  · exact False.elim hab }
            have hinj : Function.Injective hhom := by
              rintro ⟨⟨a, ha⟩, ha'⟩ ⟨⟨b, hb⟩, hb'⟩ h
              cases a <;> cases b
              · rename_i w₁ w₂
                have h1 : (⟨w₁, fun h => ha (by rw [h])⟩ : {w : W // w ≠ v}) =
                    ⟨w₂, fun h => hb (by rw [h])⟩ := Sum.inl.inj h
                exact Subtype.ext (Subtype.ext (congrArg Sum.inl (congrArg Subtype.val h1)))
              · exact nomatch h
              · exact nomatch h
              · rename_i e₁ e₂
                have h1 := eqE.injective (Sum.inr.inj h)
                exact Subtype.ext (Subtype.ext (congrArg Sum.inr (congrArg Subtype.val h1)))
            exact isAcyclic_of_inj_hom hhom hinj hih

/-- The subdivision graph `subdivGraph F` of any acyclic graph `F` is acyclic. -/
lemma subdivGraph_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hacyc : F.IsAcyclic) :
    (subdivGraph F).IsAcyclic :=
  subdivGraph_isAcyclic_aux (Fintype.card V) F rfl hacyc

/-- Unsigned vertex-edge incidence matrix `B_{v, e} = 1_{v ∈ e}`. -/
def unsignedIncidence {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V {e : Sym2 V // e ∈ G.edgeFinset} ℝ :=
  Matrix.of fun v e => if v ∈ e.1 then 1 else 0

lemma sym2_eq_mk_of_mem_mem {α : Type*} {e : Sym2 α} {u v : α}
    (huv : u ≠ v) (hu : u ∈ e) (hv : v ∈ e) : e = s(u, v) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff, Sym2.eq_iff] at hu hv ⊢
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> tauto

lemma subdivGraph_adjMatrix_eq_fromBlocks {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (subdivGraph G).adjMatrix ℝ =
      Matrix.fromBlocks 0 (unsignedIncidence G) (unsignedIncidence G)ᵀ 0 := by
  ext a b
  rw [SimpleGraph.adjMatrix_apply]
  cases a <;> cases b <;>
    simp [subdivGraph, unsignedIncidence, Matrix.fromBlocks]

lemma unsignedIncidence_mul_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    unsignedIncidence G * (unsignedIncidence G)ᵀ = G.degMatrix ℝ + G.adjMatrix ℝ := by
  ext u v
  simp only [Matrix.mul_apply, unsignedIncidence, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.add_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, SimpleGraph.irrefl, add_zero]
    have hsum : ∑ e : {e : Sym2 V // e ∈ G.edgeFinset},
        (if u ∈ e.1 then (1 : ℝ) else 0) * (if u ∈ e.1 then 1 else 0) =
        ((Finset.univ.filter (fun e : {e : Sym2 V // e ∈ G.edgeFinset} => u ∈ e.1)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> norm_num
    rw [hsum, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    refine Finset.card_bij (fun e he => Sym2.Mem.other (Finset.mem_filter.mp he).2) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_neighborFinset]
      have hmem := (Finset.mem_filter.mp he).2
      have heG : e.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp e.2
      have hmk : s(u, Sym2.Mem.other hmem) = e.1 := Sym2.other_spec hmem
      rw [← hmk] at heG
      exact heG
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := Sym2.other_spec (Finset.mem_filter.mp he₁).2
      have h2 := Sym2.other_spec (Finset.mem_filter.mp he₂).2
      apply Subtype.ext
      rw [← h1, ← h2, heq]
    · intro w hw
      have hadj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw
      let e : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨s(u, w), SimpleGraph.mem_edgeFinset.mpr hadj⟩
      have hmem : e ∈ Finset.univ.filter (fun e : {e : Sym2 V // e ∈ G.edgeFinset} => u ∈ e.1) := by
        simp [e]
      refine ⟨e, hmem, ?_⟩
      have hspec : s(u, Sym2.Mem.other (Finset.mem_filter.mp hmem).2) = s(u, w) :=
        Sym2.other_spec (Finset.mem_filter.mp hmem).2
      rcases Sym2.eq_iff.mp hspec with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 (G.ne_of_adj hadj)
  · simp only [huv, ↓reduceIte, zero_add]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      let e₀ : {e : Sym2 V // e ∈ G.edgeFinset} := ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
      have hrest : ∑ e ∈ Finset.univ.erase e₀,
          (if u ∈ e.1 then (1 : ℝ) else 0) * (if v ∈ e.1 then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
        by_cases hu : u ∈ e.1
        · by_cases hv : v ∈ e.1
          · exfalso; apply hne; apply Subtype.ext
            exact sym2_eq_mk_of_mem_mem huv hu hv
          · simp [hv]
        · simp [hu]
      rw [hrest, add_zero]; simp [e₀]
    · simp only [hadj, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases hu : u ∈ e.1
      · by_cases hv : v ∈ e.1
        · exfalso
          have heq : e.1 = s(u, v) := sym2_eq_mk_of_mem_mem huv hu hv
          have heG := SimpleGraph.mem_edgeFinset.mp e.2
          rw [heq] at heG
          exact hadj heG
        · simp [hv]
      · simp [hu]

/-- Schur-complement identity linking `charpoly (A(S(T)))` to `charpoly (L(T))` for any tree `T`:
for every real `x`, `x * charpoly(A(S(T))).eval x = charpoly(L(T)).eval (x ^ 2)`. -/
lemma charpoly_subdiv_eval_eq_charpoly_lap {n : ℕ} (hn : 1 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) (x : ℝ) :
    x * ((subdivGraph T).adjMatrix ℝ).charpoly.eval x = (T.lapMatrix ℝ).charpoly.eval (x ^ 2) := by
  have hm : T.edgeFinset.card = n - 1 := by
    have := hT.card_edgeFinset; simp [Fintype.card_fin] at this; omega
  have hQ_eq : (T.degMatrix ℝ + T.adjMatrix ℝ).charpoly = (T.lapMatrix ℝ).charpoly :=
    signlessLap_charpoly_eq_lap_charpoly T hT.isAcyclic
  have hscalar_fin : ∀ r : ℝ, Matrix.scalar (Fin n) r = r • (1 : Matrix (Fin n) (Fin n) ℝ) := fun r => by
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have hscalar_sum : ∀ r : ℝ,
      Matrix.scalar (Fin n ⊕ {e : Sym2 (Fin n) // e ∈ T.edgeFinset}) r =
        r • (1 : Matrix (Fin n ⊕ {e : Sym2 (Fin n) // e ∈ T.edgeFinset}) _ ℝ) := fun r => by
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have hfor_ne : ∀ s : ℝ, s ≠ 0 →
      s * ((subdivGraph T).adjMatrix ℝ).charpoly.eval s = (T.lapMatrix ℝ).charpoly.eval (s ^ 2) := by
    intro s hs
    rw [← hQ_eq, ← unsignedIncidence_mul_transpose T]
    set B := unsignedIncidence T
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly, hscalar_sum, hscalar_fin,
      subdivGraph_adjMatrix_eq_fromBlocks T]
    let E := {e : Sym2 (Fin n) // e ∈ T.edgeFinset}
    have hblk : s • (1 : Matrix (Fin n ⊕ E) (Fin n ⊕ E) ℝ) -
        Matrix.fromBlocks 0 B Bᵀ 0 =
        Matrix.fromBlocks (s • (1 : Matrix (Fin n) (Fin n) ℝ)) (-B) (-Bᵀ)
          (s • (1 : Matrix E E ℝ)) := by
      ext a b; cases a <;> cases b <;> simp [Matrix.fromBlocks, Matrix.one_apply]
    rw [hblk]
    let _hinv : Invertible (s • (1 : Matrix E E ℝ)) :=
      { invOf := s⁻¹ • (1 : Matrix E E ℝ)
        invOf_mul_self := by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hs, one_smul]
        mul_invOf_self := by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hs, one_smul] }
    rw [Matrix.det_fromBlocks₂₂]
    have hinv_eq : ⅟(s • (1 : Matrix E E ℝ)) = s⁻¹ • (1 : Matrix E E ℝ) := rfl
    rw [hinv_eq]
    have hdetD : (s • (1 : Matrix E E ℝ)).det = s ^ (n - 1) := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_coe, hm]
    have hschur : s • (1 : Matrix (Fin n) (Fin n) ℝ) - (-B) * (s⁻¹ • (1 : Matrix E E ℝ)) * (-Bᵀ) =
        s⁻¹ • (s ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - B * Bᵀ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        smul_sub, smul_smul]
      congr 1; congr 1
      field_simp [hs]
    rw [hdetD, hschur, Matrix.det_smul, Fintype.card_fin]
    have hpow : s * (s ^ (n - 1) * (s⁻¹) ^ n) = 1 := by
      have h1 : s * s ^ (n - 1) = s ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      calc s * (s ^ (n - 1) * (s⁻¹) ^ n)
          = (s * s ^ (n - 1)) * (s⁻¹) ^ n := by ring
        _ = s ^ n * (s⁻¹) ^ n := by rw [h1]
        _ = (s * s⁻¹) ^ n := (mul_pow _ _ _).symm
        _ = 1 := by rw [mul_inv_cancel₀ hs, one_pow]
    calc s * (s ^ (n - 1) * ((s⁻¹) ^ n * (s ^ 2 • 1 - B * Bᵀ).det))
        = (s * (s ^ (n - 1) * (s⁻¹) ^ n)) * (s ^ 2 • 1 - B * Bᵀ).det := by ring
      _ = (s ^ 2 • 1 - B * Bᵀ).det := by rw [hpow, one_mul]
  by_cases hx : x = 0
  · subst hx
    have h0 : (T.lapMatrix ℝ).charpoly.eval 0 = 0 := by
      rw [Matrix.eval_charpoly, hscalar_fin, zero_smul, zero_sub, Matrix.det_neg]
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      rw [T.det_lapMatrix_eq_zero ℝ, mul_zero]
    simp [h0]
  · exact hfor_ne x hx

/-- Helper: `(p.comp (X ^ 2)).coeff (2 * m) = p.coeff m`. -/
lemma coeff_comp_X_sq_two_mul (p : Polynomial ℝ) (m : ℕ) :
    (p.comp (Polynomial.X ^ 2)).coeff (2 * m) = p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq]
  | monomial k a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial,
      Finsupp.single_apply]
    by_cases h : k = m
    · subst h; simp
    · rw [ite_eq_right (by omega), ite_eq_right h]

/-- **Fundamental Subdivision Laplacian Identity**:
For every tree `T` on `Fin n` (`n >= 1`) and every `k < n`, the `k`-th unsigned Laplacian
coefficient `lapCoeff T k` equals the `k`-matching count `matchingCount (subdivGraph T) k`
of its subdivision tree `S(T)`. -/
theorem lapCoeff_tree_eq_matchingCount_subdiv {n : ℕ} (hn : 1 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ} (hk : k < n) :
    lapCoeff T k = (matchingCount (subdivGraph T) k : ℝ) := by
  have hm : T.edgeFinset.card = n - 1 := by
    have := hT.card_edgeFinset; simp [Fintype.card_fin] at this; omega
  have hcardS : Fintype.card (Fin n ⊕ {e : Sym2 (Fin n) // e ∈ T.edgeFinset}) = 2 * n - 1 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hm]; omega
  have hpoly : Polynomial.X * matchingPoly (subdivGraph T) =
      (T.lapMatrix ℝ).charpoly.comp (Polynomial.X ^ 2) := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_pow,
      Polynomial.eval_X, ← charpoly_adjMatrix_forest _ (subdivGraph T) rfl (subdivGraph_isAcyclic T hT.isAcyclic)]
    exact charpoly_subdiv_eval_eq_charpoly_lap hn T hT x
  have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff (2 * n - 2 * k)) hpoly
  have hlhs : (Polynomial.X * matchingPoly (subdivGraph T)).coeff (2 * n - 2 * k) =
      (-1 : ℝ) ^ k * (matchingCount (subdivGraph T) k : ℝ) := by
    have hpos : 2 * n - 2 * k = (2 * n - 2 * k - 1) + 1 := by omega
    rw [hpos, Polynomial.coeff_X_mul]
    unfold matchingPoly
    rw [hcardS, Polynomial.finsetSum_coeff]
    have hk_mem : k ∈ Finset.range (2 * n - 1 + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hk_mem]
    have hmain : (Polynomial.C ((-1 : ℝ) ^ k * (matchingCount (subdivGraph T) k : ℝ)) *
        Polynomial.X ^ (2 * n - 1 - 2 * k)).coeff (2 * n - 2 * k - 1) =
        (-1 : ℝ) ^ k * (matchingCount (subdivGraph T) k : ℝ) := by
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left (by omega)]
    have hrest : ∑ j ∈ (Finset.range (2 * n - 1 + 1)).erase k,
        (Polynomial.C ((-1 : ℝ) ^ j * (matchingCount (subdivGraph T) j : ℝ)) *
          Polynomial.X ^ (2 * n - 1 - 2 * j)).coeff (2 * n - 2 * k - 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_ne : j ≠ k := (Finset.mem_erase.mp hj).1
      rw [Polynomial.coeff_C_mul_X_pow]
      by_cases h2j : 2 * j ≤ 2 * n - 1
      · rw [ite_eq_right (by omega)]
      · have h0 : matchingCount (subdivGraph T) j = 0 :=
          matchingCount_eq_zero_of_gt (subdivGraph T) (by omega)
        rw [h0]; simp
    rw [hmain, hrest, add_zero]
  have hrhs : ((T.lapMatrix ℝ).charpoly.comp (Polynomial.X ^ 2)).coeff (2 * n - 2 * k) =
      (T.lapMatrix ℝ).charpoly.coeff (n - k) := by
    rw [show 2 * n - 2 * k = 2 * (n - k) by omega, coeff_comp_X_sq_two_mul]
  rw [hlhs, hrhs] at hcoeff
  unfold lapCoeff
  rw [← hcoeff, ← mul_assoc, ← mul_pow]
  norm_num

end DairykoEntropy

