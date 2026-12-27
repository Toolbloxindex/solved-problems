module

public import CranstonWestMED.Basic

/-!
# Triangle Exclusion Lemma and Exact Triangle-Covering Dichotomy

Formalizes Lemma 1 (no vertex in a triangle can be a double-star center) and Theorem 1
(a triangle-covering simple cubic graph admits a MED decomposition if and only if it is
3-edge-colorable).
-/

@[expose] public section

namespace CranstonWestMED

open SimpleGraph

/-! ### Helper Lemmas on Cycles and Supports -/

lemma cycle_supp_ncard_eq_length {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    p.toSubgraph.verts.ncard = p.length := by
  have hverts : p.toSubgraph.verts = {x | x ∈ p.support.tail} := by
    ext x
    rw [Walk.mem_verts_toSubgraph]
    change x ∈ p.support ↔ x ∈ p.support.tail
    cases hsup : p.support with
    | nil => exact False.elim (Walk.support_ne_nil p hsup)
    | cons a l =>
      have ha : a = u := by
        have := p.head_support
        simp [hsup] at this
        exact this
      have hu_mem : u ∈ l := by
        have := p.end_mem_tail_support hp.not_nil
        simpa [hsup] using this
      subst ha
      simp only [List.mem_cons, List.tail_cons]
      exact ⟨fun h => h.elim (fun r => r ▸ hu_mem) id, Or.inr⟩
  rw [hverts]
  have hfin : ({x | x ∈ p.support.tail} : Set V) = (p.support.tail.toFinset : Set V) := by
    ext x; simp
  rw [hfin, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup]
  have hlen := p.length_support
  have hne : p.support ≠ [] := Walk.support_ne_nil p
  cases hsup : p.support with
  | nil => exact False.elim (hne hsup)
  | cons a l =>
    simp [hsup] at hlen ⊢
    omega

lemma cycle_getElem_support_eq_iff {V : Type*} {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hp : p.IsCycle)
    {i j : ℕ} (hi : i < p.length) (hj : j < p.length) :
    p.support[i]'(by rw [Walk.length_support]; omega) =
      p.support[j]'(by rw [Walk.length_support]; omega) ↔ i = j := by
  constructor
  · intro heq
    have hnodup := p.tail_support_perm_dropLast_support.nodup_iff.mp hp.support_nodup
    have h1 : p.support.dropLast[i]'(by rw [List.length_dropLast, Walk.length_support]; omega) =
        p.support[i]'(by rw [Walk.length_support]; omega) :=
      List.getElem_dropLast (by rw [List.length_dropLast, Walk.length_support]; omega)
    have h2 : p.support.dropLast[j]'(by rw [List.length_dropLast, Walk.length_support]; omega) =
        p.support[j]'(by rw [Walk.length_support]; omega) :=
      List.getElem_dropLast (by rw [List.length_dropLast, Walk.length_support]; omega)
    rw [← h1, ← h2] at heq
    exact (hnodup.getElem_inj_iff).mp heq
  · rintro rfl; rfl

lemma cycle_edge_getElem {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) {i : ℕ} (hi : i < p.length) :
    p.edges[i]'(by rw [Walk.length_edges]; exact hi) =
      s(p.support[i]'(by rw [Walk.length_support]; omega),
        p.support[i + 1]'(by rw [Walk.length_support]; omega)) := by
  rw [Walk.getElem_edges_eq_edge_getElem_darts]
  have hd : i < p.darts.length := by rw [Walk.length_darts]; exact hi
  change s(p.darts[i].fst, p.darts[i].snd) = _
  rw [Walk.fst_darts_getElem hd, Walk.snd_darts_getElem hd]
  have h1 : p.support.dropLast[i]'(by rw [List.length_dropLast, Walk.length_support]; omega) =
      p.support[i]'(by rw [Walk.length_support]; omega) :=
    List.getElem_dropLast _
  have h2 : p.support.tail[i]'(by rw [List.length_tail, Walk.length_support]; omega) =
      p.support[i + 1]'(by rw [Walk.length_support]; omega) :=
    List.getElem_tail _
  rw [h1, h2]

lemma cycle_adj_support_succ {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) {i : ℕ} (hi : i < p.length) :
    G.Adj (p.support[i]'(by rw [Walk.length_support]; omega))
          (p.support[i + 1]'(by rw [Walk.length_support]; omega)) := by
  have hd : i < p.darts.length := by rw [Walk.length_darts]; exact hi
  have hadj := (p.darts[i]'hd).adj
  rw [Walk.fst_darts_getElem hd, Walk.snd_darts_getElem hd] at hadj
  have h1 : p.support.dropLast[i]'(by rw [List.length_dropLast, Walk.length_support]; omega) =
      p.support[i]'(by rw [Walk.length_support]; omega) :=
    List.getElem_dropLast _
  have h2 : p.support.tail[i]'(by rw [List.length_tail, Walk.length_support]; omega) =
      p.support[i + 1]'(by rw [Walk.length_support]; omega) :=
    List.getElem_tail _
  rwa [h1, h2] at hadj

lemma cycle_even_two_color_proper {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hp : p.IsCycle) (heven : Even p.length)
    {x y z : V} (hyz : y ≠ z)
    (he1 : s(x, y) ∈ p.edges) (he2 : s(x, z) ∈ p.edges) :
    p.edges.idxOf s(x, y) % 2 ≠ p.edges.idxOf s(x, z) % 2 := by
  set i := p.edges.idxOf s(x, y)
  set j := p.edges.idxOf s(x, z)
  have hi_lt : i < p.length := by
    rw [← Walk.length_edges p]; exact List.idxOf_lt_length_of_mem he1
  have hj_lt : j < p.length := by
    rw [← Walk.length_edges p]; exact List.idxOf_lt_length_of_mem he2
  have hi_eq : p.edges[i]'(by rw [Walk.length_edges]; exact hi_lt) = s(x, y) :=
    List.getElem_idxOf (by rw [Walk.length_edges]; exact hi_lt)
  have hj_eq : p.edges[j]'(by rw [Walk.length_edges]; exact hj_lt) = s(x, z) :=
    List.getElem_idxOf (by rw [Walk.length_edges]; exact hj_lt)
  have hij : i ≠ j := by
    intro h
    have heq : s(x, y) = s(x, z) := by rw [← hi_eq, ← hj_eq]; simp [h]
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · exact hyz rfl
    · exact hyz rfl
  have hx_mem : ∀ {k : ℕ} (hk : k < p.length) {w : V},
      p.edges[k]'(by rw [Walk.length_edges]; exact hk) = s(x, w) →
      x = p.support[k]'(by rw [Walk.length_support]; omega) ∨
      x = p.support[k + 1]'(by rw [Walk.length_support]; omega) := by
    intro k hk w hek
    rw [cycle_edge_getElem p hk] at hek
    have hmem : x ∈ s(p.support[k]'(by rw [Walk.length_support]; omega),
                      p.support[k + 1]'(by rw [Walk.length_support]; omega)) := by
      rw [hek]; exact Sym2.mem_mk_left x w
    exact Sym2.mem_iff.mp hmem
  have hxi := hx_mem hi_lt hi_eq
  have hxj := hx_mem hj_lt hj_eq
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  -- Normalize `p.support[k + 1]` modulo `p.length` (since `p.support[p.length] = p.support[0] = u`)
  have hsup_end : p.support[p.length]'(by rw [Walk.length_support]; omega) =
      p.support[0]'(by rw [Walk.length_support]; omega) := by
    rw [Walk.support_getElem_length, Walk.support_getElem_zero]
  have hidx : ∀ {k : ℕ} (hk : k < p.length),
      (x = p.support[k]'(by rw [Walk.length_support]; omega) ∨
       x = p.support[k + 1]'(by rw [Walk.length_support]; omega)) →
      ∃ (m : ℕ) (hm : m < p.length), x = p.support[m]'(by rw [Walk.length_support]; omega) ∧
        (m = k ∨ (k + 1 < p.length ∧ m = k + 1) ∨ (k + 1 = p.length ∧ m = 0)) := by
    intro k hk h
    rcases h with h0 | h1
    · exact ⟨k, hk, h0, Or.inl rfl⟩
    · by_cases hk1 : k + 1 < p.length
      · exact ⟨k + 1, hk1, h1, Or.inr (Or.inl ⟨hk1, rfl⟩)⟩
      · have hkeq : k + 1 = p.length := by omega
        refine ⟨0, by omega, ?_, Or.inr (Or.inr ⟨hkeq, rfl⟩)⟩
        rw [h1, ← hsup_end]
        congr 1
  obtain ⟨mi, hmi_lt, hmi_eq, hmi_rel⟩ := hidx hi_lt hxi
  obtain ⟨mj, hmj_lt, hmj_eq, hmj_rel⟩ := hidx hj_lt hxj
  have hm_eq : mi = mj :=
    (cycle_getElem_support_eq_iff hp hmi_lt hmj_lt).mp (hmi_eq.symm.trans hmj_eq)
  subst hm_eq
  obtain ⟨t, ht⟩ := heven
  rcases hmi_rel with rfl | ⟨_, rfl⟩ | ⟨h1, rfl⟩ <;>
  rcases hmj_rel with h2 | ⟨_, h2⟩ | ⟨h2, h3⟩ <;> omega

lemma isEvenCycleUnion_two_coloring {V : Type*} [Fintype V] [DecidableEq V]
    {G₂ : SimpleGraph V} (hE : IsEvenCycleUnion G₂) :
    ∃ f : G₂.EdgeLabeling (Fin 2),
      ∀ ⦃u v w : V⦄ (huv : G₂.Adj u v) (huw : G₂.Adj u w),
        v ≠ w → f.get u v huv ≠ f.get u w huw := by
  classical
  -- For each component `c` with a nontrivial vertex, pick a spanning even cycle.
  have hcyc : ∀ (c : G₂.ConnectedComponent), (∃ v ∈ c.supp, (G₂.neighborSet v).Nonempty) →
      ∃ (u : V) (p : G₂.Walk u u), p.IsCycle ∧ p.toSubgraph.verts = c.supp ∧ Even p.length := by
    intro c ⟨v, hv, hne⟩
    obtain ⟨p, hp, hverts⟩ := hE.1.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv hne
    have hlen : c.supp.ncard = p.length := by
      rw [← hverts, cycle_supp_ncard_eq_length hp]
    have h3 : 3 ≤ p.length := hp.three_le_length
    have heven : Even p.length := by
      rw [← hlen]
      exact hE.2 c (by omega)
    exact ⟨v, p, hp, hverts, heven⟩
  -- Define coloring using `Classical.choose` on the connected component of the edge's endpoint.
  have hcomp_eq : ∀ {x y : V}, G₂.Adj x y →
      G₂.connectedComponentMk x = G₂.connectedComponentMk y :=
    fun h => ConnectedComponent.connectedComponentMk_eq_of_adj h
  -- Define coloring per connected component so symmetry is immediate.
  let colOfComp : G₂.ConnectedComponent → Sym2 V → Fin 2 := fun c e =>
    if hex : ∃ v ∈ c.supp, (G₂.neighborSet v).Nonempty then
      let p := (hcyc c hex).choose_spec.choose
      ⟨p.edges.idxOf e % 2, Nat.mod_lt _ (by omega)⟩
    else 0
  let hcol_aux : ∀ (x y : V), G₂.Adj x y → Fin 2 := fun x y _ =>
    colOfComp (G₂.connectedComponentMk x) s(x, y)
  have hcol_symm : ∀ (x y : V) (hxy : G₂.Adj x y),
      hcol_aux y x hxy.symm = hcol_aux x y hxy := by
    intro x y hxy
    have hce : G₂.connectedComponentMk y = G₂.connectedComponentMk x :=
      (hcomp_eq hxy).symm
    dsimp only [hcol_aux]
    rw [hce, Sym2.eq_swap]
  refine ⟨EdgeLabeling.mk hcol_aux hcol_symm, ?_⟩
  intro u v w huv huw hvw
  rw [EdgeLabeling.get_mk, EdgeLabeling.get_mk]
  dsimp only [hcol_aux, colOfComp]
  set c := G₂.connectedComponentMk u
  have hex : ∃ x ∈ c.supp, (G₂.neighborSet x).Nonempty :=
    ⟨u, ConnectedComponent.connectedComponentMk_mem, ⟨v, huv⟩⟩
  rw [dite_eq_left hex, dite_eq_left hex]
  set u₀ := (hcyc c hex).choose
  set p := (hcyc c hex).choose_spec.choose
  obtain ⟨hp, hverts, heven⟩ := (hcyc c hex).choose_spec.choose_spec
  have hu_verts : u ∈ p.toSubgraph.verts := by
    rw [hverts]; exact ConnectedComponent.connectedComponentMk_mem
  have huv_sub : p.toSubgraph.Adj u v := (hp.adj_toSubgraph_iff_of_isCycles hE.1 hu_verts v).mpr huv
  have huw_sub : p.toSubgraph.Adj u w := (hp.adj_toSubgraph_iff_of_isCycles hE.1 hu_verts w).mpr huw
  have he1 : s(u, v) ∈ p.edges := Walk.adj_toSubgraph_iff_mem_edges.mp huv_sub
  have he2 : s(u, w) ∈ p.edges := Walk.adj_toSubgraph_iff_mem_edges.mp huw_sub
  intro hfin
  have hmod : p.edges.idxOf s(u, v) % 2 = p.edges.idxOf s(u, w) % 2 := congrArg Fin.val hfin
  exact cycle_even_two_color_proper hp heven hvw he1 he2 hmod

/-! ### Lemma 1: Triangle Exclusion Lemma -/

/-- Lemma 1 (Triangle Exclusion): In any MED decomposition of a simple cubic graph `G`,
no vertex lying in a triangle of `G` can be a degree-3 center of `G₃`. -/
theorem lemma1_triangle_exclusion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G)
    {G₁ G₂ G₃ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₃.Adj]
    (hpart : G₁ ⊔ G₂ ⊔ G₃ = G ∧ Disjoint G₁ G₂ ∧ Disjoint G₁ G₃ ∧ Disjoint G₂ G₃)
    (hG₃ : IsIndepDoubleStars G G₃) {v : V} (htri : InTriangle G v) :
    G₃.degree v ≠ 3 := by
  intro hdv
  obtain ⟨a, b, hva, hvb, hab⟩ := htri
  have hle : G₃ ≤ G := le_sup_right.trans hpart.1.le
  -- Any degree-3 vertex in `G₃` takes all three of its incident edges in `G`.
  have hall : ∀ {x : V}, G₃.degree x = 3 → ∀ {y : V}, G.Adj x y → G₃.Adj x y := by
    intro x hdx y hxy
    have hsub : G₃.neighborFinset x ⊆ G.neighborFinset x := by
      intro z hz
      rw [mem_neighborFinset] at hz ⊢
      exact hle hz
    have hcard : (G.neighborFinset x).card ≤ (G₃.neighborFinset x).card := by
      rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hcub x, hdx]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    have hy : y ∈ G₃.neighborFinset x := heq ▸ (mem_neighborFinset G x y).mpr hxy
    exact (mem_neighborFinset G₃ x y).mp hy
  have hva3 : G₃.Adj v a := hall hdv hva
  have hvb3 : G₃.Adj v b := hall hdv hvb
  let c := G₃.connectedComponentMk v
  have hv_mem : v ∈ c.supp := ConnectedComponent.connectedComponentMk_mem
  have ha_mem : a ∈ c.supp := by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact hva3.symm.reachable
  have hb_mem : b ∈ c.supp := by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact hvb3.symm.reachable
  have hgt1 : 1 < c.supp.ncard := by
    have hpair : ({v, a} : Set V) ⊆ c.supp := by
      intro x hx
      rcases hx with rfl | rfl
      · exact hv_mem
      · exact ha_mem
    have h2 : ({v, a} : Set V).ncard = 2 := Set.ncard_pair hva.ne
    have hle_nc : ({v, a} : Set V).ncard ≤ c.supp.ncard := Set.ncard_le_ncard hpair
    omega
  obtain ⟨htree, _, u₁, u₂, hu₁, hu₂, hu12, hdu₁, hdu₂, hleaves⟩ := hG₃.2.1 c hgt1
  -- Since `G₃.degree v = 3`, `v` must be one of the two centers `u₁, u₂`.
  have hcenter : ∃ w ∈ c.supp, G₃.Adj v w ∧ G₃.degree w = 3 ∧
      ∀ z ∈ c.supp, z ≠ v → z ≠ w → G₃.degree z = 1 := by
    by_cases hv1 : v = u₁
    · subst hv1
      exact ⟨u₂, hu₂, hu12, hdu₂, hleaves⟩
    · have hv2 : v = u₂ := by
        by_contra hv2
        have := hleaves v hv_mem hv1 hv2
        omega
      subst hv2
      exact ⟨u₁, hu₁, hu12.symm, hdu₁, fun z hz hzv hzu => hleaves z hz hzu hzv⟩
  obtain ⟨w, _, _, hdw, hleaf⟩ := hcenter
  -- Case 1: The other center `w` is one of `a, b`, forcing a 3-cycle in the tree `c.toSimpleGraph`.
  have htriangle_in_tree : ∀ {x y : V} (hx : x ∈ c.supp) (hy : y ∈ c.supp),
      G₃.Adj v x → G₃.Adj v y → G₃.Adj x y → False := by
    intro x y hx hy hvx hvy hxy
    let v' : c := ⟨v, hv_mem⟩
    let x' : c := ⟨x, hx⟩
    let y' : c := ⟨y, hy⟩
    have hvx' : c.toSimpleGraph.Adj v' x' := hvx
    have hxy' : c.toSimpleGraph.Adj x' y' := hxy
    have hyv' : c.toSimpleGraph.Adj y' v' := hvy.symm
    let p : c.toSimpleGraph.Walk v' v' :=
      Walk.cons hvx' (Walk.cons hxy' (Walk.cons hyv' Walk.nil))
    have hp : p.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨⟨?_⟩, by simp [p], ?_⟩
      · simp only [p, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvx'.ne h1
          · exact hyv'.ne' h1
        · intro h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hyv'.ne h1.symm
          · exact hxy'.ne h2
        · intro h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxy'.ne h1
          · exact hvx'.ne' h1
      · simp only [p, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
          List.nodup_nil, and_true]
        exact ⟨⟨hxy'.ne, hvx'.ne'⟩, hyv'.ne⟩
    exact htree.isAcyclic p hp
  by_cases hwa : w = a
  · subst hwa
    exact htriangle_in_tree ha_mem hb_mem hva3 hvb3 (hall hdw hab)
  · by_cases hwb : w = b
    · subst hwb
      exact htriangle_in_tree hb_mem ha_mem hvb3 hva3 (hall hdw hab.symm)
    · -- Case 2: Both `a` and `b` are leaves of `G₃`, contradicting leaf independence.
      have hda : G₃.degree a = 1 := hleaf a ha_mem hva.ne' (Ne.symm hwa)
      have hdb : G₃.degree b = 1 := hleaf b hb_mem hvb.ne' (Ne.symm hwb)
      exact hG₃.2.2 hda hdb hab.ne hab

/-! ### Theorem 1: Exact Triangle-Covering Dichotomy -/

/-- Backward direction of Theorem 1 (holds for every 3-edge-colorable cubic graph,
without any triangle-covering assumption). -/
theorem hasMED_of_hasProper3EdgeColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : IsCubic G) (hcol : HasProper3EdgeColoring G) : HasMED G := by
  classical
  obtain ⟨c, hc⟩ := hcol
  let G₁ := c.labelGraph 0
  let M₁ := c.labelGraph 1
  let M₂ := c.labelGraph 2
  let G₂ := M₁ ⊔ M₂
  let G₃ : SimpleGraph V := ⊥
  have h01 : Disjoint G₁ M₁ := EdgeLabeling.pairwise_disjoint_labelGraph (by decide : (0 : Fin 3) ≠ 1)
  have h02 : Disjoint G₁ M₂ := EdgeLabeling.pairwise_disjoint_labelGraph (by decide : (0 : Fin 3) ≠ 2)
  have h12 : Disjoint M₁ M₂ := EdgeLabeling.pairwise_disjoint_labelGraph (by decide : (1 : Fin 3) ≠ 2)
  have hG12 : Disjoint G₁ G₂ := disjoint_sup_right.mpr ⟨h01, h02⟩
  have hsup : G₁ ⊔ G₂ ⊔ G₃ = G := by
    ext u v
    simp only [G₃, sup_bot_eq, sup_adj, G₂, G₁, M₁, M₂, EdgeLabeling.labelGraph_adj]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro huv
      generalize h : c ⟨s(u, v), huv⟩ = col
      fin_cases col
      · exact Or.inl ⟨huv, h⟩
      · exact Or.inr (Or.inl ⟨huv, h⟩)
      · exact Or.inr (Or.inr ⟨huv, h⟩)
  -- Each color class has degree ≤ 1 at every vertex.
  have hdeg_le_one : ∀ (k : Fin 3) (v : V), (c.labelGraph k).degree v ≤ 1 := by
    intro k v
    rw [← card_neighborFinset_eq_degree, Finset.card_le_one]
    intro x hx y hy
    rw [mem_neighborFinset, EdgeLabeling.labelGraph_adj] at hx hy
    obtain ⟨hvx, hcx⟩ := hx
    obtain ⟨hvy, hcy⟩ := hy
    by_contra hxy
    exact hc hvx hvy hxy (hcx.trans hcy.symm)
  -- Since `G` is 3-regular and the three color classes partition `G`, each has degree 1 everywhere.
  have hdeg_eq_one : ∀ (k : Fin 3) (v : V), (c.labelGraph k).degree v = 1 := by
    intro k v
    have hsum : G₁.degree v + M₁.degree v + M₂.degree v = 3 := by
      have hpart : G₁ ⊔ M₁ ⊔ M₂ = G := by
        rw [sup_assoc]; simpa [G₃, G₂] using hsup
      rw [degree_triple_sum hpart h01 h02 h12 v, hcub v]
    have h0 : G₁.degree v ≤ 1 := by rw [degree_congr_fintype G₁ v]; exact hdeg_le_one 0 v
    have h1 : M₁.degree v ≤ 1 := by rw [degree_congr_fintype M₁ v]; exact hdeg_le_one 1 v
    have h2 : M₂.degree v ≤ 1 := by rw [degree_congr_fintype M₂ v]; exact hdeg_le_one 2 v
    fin_cases k
    · dsimp; rw [degree_congr_fintype (c.labelGraph 0) v]; change G₁.degree v = 1; omega
    · dsimp; rw [degree_congr_fintype (c.labelGraph 1) v]; change M₁.degree v = 1; omega
    · dsimp; rw [degree_congr_fintype (c.labelGraph 2) v]; change M₂.degree v = 1; omega
  -- Hence `G₂` is 2-regular, so `G₂.IsCycles`.
  have hdeg2 : ∀ v : V, G₂.degree v = 2 := by
    intro v
    rw [degree_sup_of_disjoint h12 v, hdeg_eq_one 1 v, hdeg_eq_one 2 v]
  have hcycles : G₂.IsCycles :=
    (isCycles_iff_degree_zero_or_two G₂).mpr (fun v => Or.inr (hdeg2 v))
  -- Every component of `G₂` has even order because colors 1 and 2 alternate along its spanning cycle.
  have heven_comp : ∀ comp : G₂.ConnectedComponent, comp.supp.ncard ≠ 1 → Even comp.supp.ncard := by
    intro comp _
    refine ConnectedComponent.ind (fun v₀ => ?_) comp
    have hne : (G₂.neighborSet v₀).Nonempty := by
      have hpos : 0 < (G₂.neighborFinset v₀).card := by
        rw [card_neighborFinset_eq_degree, hdeg2 v₀]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨w, (mem_neighborFinset G₂ v₀ w).mp hw⟩
    obtain ⟨p, hp, hverts⟩ :=
      hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
        ConnectedComponent.connectedComponentMk_mem hne
    have hnc : (G₂.connectedComponentMk v₀).supp.ncard = p.length := by
      rw [← hverts, cycle_supp_ncard_eq_length hp]
    rw [hnc]
    -- Along `p`, each edge `i < p.length` has color `1` or `2` in `c`, and consecutive edges differ.
    have hadj_G : ∀ {i : ℕ} (hi : i < p.length),
        G.Adj (p.support[i]'(by rw [Walk.length_support]; omega))
              (p.support[i + 1]'(by rw [Walk.length_support]; omega)) := by
      intro i hi
      have h2 := cycle_adj_support_succ p hi
      have hle2 : G₂ ≤ G := (le_sup_right.trans le_sup_left).trans hsup.le
      exact hle2 h2
    let col : ∀ (i : ℕ), i < p.length → Fin 3 := fun i hi =>
      c.get (p.support[i]'(by rw [Walk.length_support]; omega))
            (p.support[i + 1]'(by rw [Walk.length_support]; omega)) (hadj_G hi)
    have hcol_12 : ∀ (i : ℕ) (hi : i < p.length), col i hi = 1 ∨ col i hi = 2 := by
      intro i hi
      have h2 := cycle_adj_support_succ p hi
      simp only [G₂, sup_adj, M₁, M₂, EdgeLabeling.labelGraph_adj] at h2
      rcases h2 with ⟨_, h1⟩ | ⟨_, h2⟩
      · left; exact h1
      · right; exact h2
    have hcol_step : ∀ (i : ℕ) (hi : i + 1 < p.length),
        col i (by omega) ≠ col (i + 1) hi := by
      intro i hi
      have hne_v : p.support[i]'(by rw [Walk.length_support]; omega) ≠
          p.support[i + 2]'(by rw [Walk.length_support]; omega) := by
        intro heq
        have he_eq : p.edges[i]'(by rw [Walk.length_edges]; omega) =
            p.edges[i + 1]'(by rw [Walk.length_edges]; omega) := by
          rw [cycle_edge_getElem p (by omega), cycle_edge_getElem p hi, heq, Sym2.eq_swap]
        have hidx_eq : i = i + 1 := hp.edges_nodup.getElem_inj_iff.mp he_eq
        omega
      have h1 := hadj_G (i := i) (by omega)
      have h2 := hadj_G (i := i + 1) hi
      have hprop := hc h1.symm h2 hne_v
      rw [EdgeLabeling.get_comm] at hprop
      exact hprop
    have h3 : 3 ≤ p.length := hp.three_le_length
    have halt : ∀ (i : ℕ) (hi : i < p.length), col i hi = col 0 (by omega) ↔ Even i := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep := hcol_step k hk
        have hc0 := hcol_12 0 (by omega)
        have hck := hcol_12 k (by omega)
        have hck1 := hcol_12 (k + 1) hk
        rw [Nat.even_add_one]
        constructor
        · intro heq heven
          have hkeq := hprev.mpr heven
          exact hstep (hkeq.trans heq.symm)
        · intro hneven
          have hkne : col k (by omega) ≠ col 0 (by omega) := fun h => hneven (hprev.mp h)
          rcases hc0 with h0 | h0 <;> rcases hck with hk' | hk' <;> rcases hck1 with hk1' | hk1' <;>
            simp_all
    -- Wrap-around at `v₀`: edge `0` and edge `p.length - 1` share `v₀` and are distinct.
    have hwrap : col (p.length - 1) (by omega) ≠ col 0 (by omega) := by
      have hne_end : p.support[p.length - 1]'(by rw [Walk.length_support]; omega) ≠
          p.support[1]'(by rw [Walk.length_support]; omega) := by
        intro heq
        have hlt1 : p.length - 1 < p.length := by omega
        have hlt2 : 1 < p.length := by omega
        have := (cycle_getElem_support_eq_iff hp hlt1 hlt2).mp heq
        omega
      have hlast_eq : p.support[p.length - 1 + 1]'(by rw [Walk.length_support]; omega) = v₀ := by
        have hidx : p.length - 1 + 1 = p.length := by omega
        simp only [hidx, Walk.support_getElem_length]
      have hzero_eq : p.support[0]'(by rw [Walk.length_support]; omega) = v₀ :=
        Walk.support_getElem_zero p
      have h1 : G.Adj v₀ (p.support[p.length - 1]'(by rw [Walk.length_support]; omega)) := by
        have h := (hadj_G (i := p.length - 1) (by omega)).symm
        rwa [hlast_eq] at h
      have h2 : G.Adj v₀ (p.support[1]'(by rw [Walk.length_support]; omega)) := by
        have h := hadj_G (i := 0) (by omega)
        rwa [hzero_eq] at h
      have hprop := hc h1 h2 hne_end
      intro heq
      apply hprop
      have he1 : c.get v₀ (p.support[p.length - 1]'(by rw [Walk.length_support]; omega)) h1 =
          col (p.length - 1) (by omega) := by
        dsimp only [col]
        rw [EdgeLabeling.get_comm]
        simp only [EdgeLabeling.get, hlast_eq]
      have he2 : c.get v₀ (p.support[1]'(by rw [Walk.length_support]; omega)) h2 =
          col 0 (by omega) := by
        dsimp only [col]
        simp only [EdgeLabeling.get, hzero_eq]
      rw [he1, he2, heq]
    have hnot_even : ¬ Even (p.length - 1) := fun h => hwrap ((halt (p.length - 1) (by omega)).mpr h)
    have hlen_eq : p.length = (p.length - 1) + 1 := by omega
    rw [hlen_eq, Nat.even_add_one]
    exact hnot_even
  refine hasMED_of_isMEDDecomp (G₁ := G₁) (G₂ := G₂) (G₃ := G₃) ?_
  refine ⟨hsup, hG12, disjoint_bot_right, disjoint_bot_right, fun v => ?_,
    ⟨hcycles, heven_comp⟩, ?_⟩
  · rw [degree_congr_fintype G₁ v]; exact hdeg_le_one 0 v
  · have hbot := isIndepDoubleStars_bot G
    -- Transfer decidability instance on `⊥`
    refine ⟨fun v => ?_, fun comp hc => ?_, ?_⟩
    · rw [degree_congr_fintype G₃ v]; exact hbot.1 v
    · exact False.elim (by
        have h1 : comp.supp.ncard = 1 :=
          ConnectedComponent.ind
            (fun v => by rw [bot_connectedComponent_supp v, Set.ncard_singleton]) comp
        omega)
    · intro u hu
      change G₃.degree u = 1 at hu
      have h0 : G₃.degree u = 0 := by
        rw [SimpleGraph.degree_eq_zero]; intro w hw; exact hw
      omega

/-- Theorem 1 (Exact Triangle-Covering Dichotomy): A triangle-covering simple cubic graph
admits a MED decomposition if and only if it is 3-edge-colorable. -/
theorem theorem1_triangle_covering_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : IsCubic G) (htc : IsTriangleCovering G) :
    HasMED G ↔ HasProper3EdgeColoring G := by
  constructor
  · classical
    rintro ⟨G₁, G₂, G₃, hsup, h12, h13, h23, hM, hE, hD⟩
    -- First show `G₃ = ⊥`: any edge of `G₃` belongs to a double-star with adjacent degree-3 centers,
    -- contradicting `htc` and Lemma 1.
    have hG3_bot : G₃ = ⊥ := by
      rw [eq_bot_iff_forall_not_adj]
      intro x y hxy
      let c := G₃.connectedComponentMk x
      have hx : x ∈ c.supp := ConnectedComponent.connectedComponentMk_mem
      have hy : y ∈ c.supp := by
        rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
        exact hxy.symm.reachable
      have hgt1 : 1 < c.supp.ncard := by
        have hpair : ({x, y} : Set V) ⊆ c.supp := by
          intro z hz; rcases hz with rfl | rfl; exact hx; exact hy
        have h2 : ({x, y} : Set V).ncard = 2 := Set.ncard_pair hxy.ne
        have hle := Set.ncard_le_ncard hpair
        omega
      obtain ⟨_, _, u, v, _, _, huv, hdu, hdv, _⟩ := hD.2.1 c hgt1
      have huv_G : G.Adj u v := (le_sup_right.trans hsup.le) huv
      rcases htc huv_G with htu | htv
      · exact lemma1_triangle_exclusion G hcub ⟨hsup, h12, h13, h23⟩ hD htu hdu
      · exact lemma1_triangle_exclusion G hcub ⟨hsup, h12, h13, h23⟩ hD htv hdv
    have hsup12 : G₁ ⊔ G₂ = G := by simpa [hG3_bot] using hsup
    obtain ⟨f, hf⟩ := isEvenCycleUnion_two_coloring hE
    -- Color `G₁` with `0 : Fin 3` and `G₂` with `{1, 2}` via `f`.
    let hcol_aux : ∀ (u v : V), G.Adj u v → Fin 3 := fun u v _ =>
      if h2 : G₂.Adj u v then
        if f.get u v h2 = 0 then 1 else 2
      else 0
    have hcol_symm : ∀ (u v : V) (huv : G.Adj u v),
        hcol_aux v u huv.symm = hcol_aux u v huv := by
      intro u v huv
      dsimp only [hcol_aux]
      by_cases h2 : G₂.Adj u v
      · have h2' : G₂.Adj v u := h2.symm
        rw [dite_eq_left h2', dite_eq_left h2, EdgeLabeling.get_comm]
      · have h2' : ¬ G₂.Adj v u := fun h => h2 h.symm
        rw [dite_eq_right h2', dite_eq_right h2]
    refine ⟨EdgeLabeling.mk hcol_aux hcol_symm, ?_⟩
    intro u v w huv huw hvw
    rw [EdgeLabeling.get_mk, EdgeLabeling.get_mk]
    dsimp only [hcol_aux]
    by_cases hv2 : G₂.Adj u v <;> by_cases hw2 : G₂.Adj u w
    · rw [dite_eq_left hv2, dite_eq_left hw2]
      have hne := hf hv2 hw2 hvw
      generalize h1 : f.get u v hv2 = c1 at hne ⊢
      generalize h2 : f.get u w hw2 = c2 at hne ⊢
      fin_cases c1 <;> fin_cases c2 <;> simp_all
    · rw [dite_eq_left hv2, dite_eq_right hw2]
      split_ifs <;> decide
    · rw [dite_eq_right hv2, dite_eq_left hw2]
      split_ifs <;> decide
    · -- Both edges lie in `G₁`, contradicting `IsMatchingGraph G₁`.
      exfalso
      have hv1 : G₁.Adj u v := by
        rw [← hsup12] at huv
        exact huv.resolve_right hv2
      have hw1 : G₁.Adj u w := by
        rw [← hsup12] at huw
        exact huw.resolve_right hw2
      have hcard : 2 ≤ (G₁.neighborFinset u).card := by
        have hpair : ({v, w} : Finset V) ⊆ G₁.neighborFinset u := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [mem_neighborFinset]
          rcases hz with rfl | rfl
          · exact hv1
          · exact hw1
        have h2 := Finset.card_le_card hpair
        rw [Finset.card_pair hvw] at h2
        exact h2
      rw [card_neighborFinset_eq_degree] at hcard
      have hle1 := hM u
      omega
  · exact hasMED_of_hasProper3EdgeColoring G hcub

end CranstonWestMED
