module

public import CranstonWestMED.Basic
public import CranstonWestMED.TriangleExclusion
public import CranstonWestMED.Truncation
public import CranstonWestMED.PetersenAndMinimal
public import CranstonWestMED.IsaacsSnarks

/-!
# Concrete Non-Vacuity Controls and Top-Level Disproof of Cranston-West Conjecture 9

Certifies four concrete non-vacuity controls plus the headline disproof of Cranston-West
Conjecture 9 (*SIAM J. Discrete Math.* 23(2), 2009, 872-881):
1. **Petersen Fig. 1 MED witness (`control_pet_has_med`):** `petGraph` is 3-connected,
   cubic, non-3-edge-colorable, and admits a MED decomposition (`HasMED petGraph`).
2. **Truncated tetrahedron `Tr(K_4)` (`control_trunc_K4`):** a 12-vertex 3-connected cubic
   triangle-covering graph that IS 3-edge-colorable and therefore DOES admit a MED
   decomposition, confirming that the dichotomy of Theorem 1 is nontrivial in both directions.
3. **Cranston-West Example 10 (`G_ex10`, `control_example10_no_med`):** the published
   16-vertex bridgy cubic graph obtained by joining a central vertex to three subdivided
   `K_4 - e` gadgets is cubic, NOT 3-connected, and admits NO MED decomposition.
4. **Top-level disproof (`disproof_cranston_west_conjecture9`):** combines `G22`,
   Theorem 2 (every even order `n ≥ 22`), and Theorem 5 (truncated Isaacs flower snarks of
   orders `8k + 2` and `12k` for all odd `k ≥ 5`).
-/

@[expose] public section

namespace CranstonWestMED

open SimpleGraph

/-! ### Control 1: Petersen Graph Figure 1 MED Witness -/

/-- Positive non-vacuity control: the Petersen graph is 3-connected, simple, cubic,
non-3-edge-colorable, and admits a MED decomposition (Cranston-West Figure 1). -/
theorem control_pet_has_med :
    IsCubic petGraph ∧ Is3Connected petGraph ∧
    ¬ HasProper3EdgeColoring petGraph ∧ HasMED petGraph :=
  ⟨pet_props.1, pet_props.2.1, pet_props.2.2.2, hasMED_of_isMEDDecomp pet_fig1_med.1⟩

/-! ### Control 2: Truncated Tetrahedron `Tr(K_4)` (12 Vertices, Triangle-Covering With MED) -/

/-- Complete graph `K_4` on `Fin 4`. -/
def K4 : SimpleGraph (Fin 4) := ⊤

instance : DecidableRel K4.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v))

lemma K4_isCubic : IsCubic K4 := by
  intro v; fin_cases v <;> decide

lemma K4_is3Connected : Is3Connected K4 := by
  refine ⟨by decide, fun S hS => ?_⟩
  have hex : ∃ u : Fin 4, u ∉ S := by
    by_contra hall
    push Not at hall
    have hle := Finset.card_le_card (fun u _ => hall u : (Finset.univ : Finset (Fin 4)) ⊆ S)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨u, hu⟩ := hex
  have : Nonempty ((Sᶜ : Set (Fin 4))) := ⟨⟨u, by simpa using hu⟩⟩
  refine ⟨fun a b => ?_⟩
  by_cases hab : a = b
  · exact hab ▸ Reachable.refl a
  · exact (show (K4.induce _).Adj a b from Subtype.coe_ne_coe.mpr hab).reachable

private def k4ColFn (u v : Fin 4) : Fin 3 :=
  if (u == 0 && v == 1) || (u == 1 && v == 0) || (u == 2 && v == 3) || (u == 3 && v == 2) then 0
  else if (u == 0 && v == 2) || (u == 2 && v == 0) || (u == 1 && v == 3) || (u == 3 && v == 1) then 1
  else 2

lemma K4_hasProper3EdgeColoring : HasProper3EdgeColoring K4 := by
  refine ⟨EdgeLabeling.mk (fun u v _ => k4ColFn u v)
    (fun u v _ => by revert u v; decide), ?_⟩
  intro u v w huv huw hvw
  rw [EdgeLabeling.get_mk, EdgeLabeling.get_mk]
  change u ≠ v at huv
  change u ≠ w at huw
  revert u v w huv huw hvw; decide

/-- Full truncation `Tr(K_4)` (the 12-vertex truncated tetrahedron). -/
noncomputable def truncK4 : SimpleGraph (TruncVert (Finset.univ : Finset (Fin 4))) :=
  partialTrunc K4 Finset.univ

/-- Positive triangle-covering control: `Tr(K_4)` has 12 vertices, is cubic, 3-connected,
triangle-covering, 3-edge-colorable, and admits a MED decomposition. -/
theorem control_trunc_K4 :
    Fintype.card (TruncVert (Finset.univ : Finset (Fin 4))) = 12 ∧
    (haveI := Classical.decRel truncK4.Adj; IsCubic truncK4) ∧
    Is3Connected truncK4 ∧ IsTriangleCovering truncK4 ∧
    HasProper3EdgeColoring truncK4 ∧ HasMED truncK4 := by
  classical
  obtain ⟨hcard, hcub, h3, h3ec, htc, _⟩ := lemma2_partialTrunc_props K4 K4_isCubic Finset.univ
  have hcard12 : Fintype.card (TruncVert (Finset.univ : Finset (Fin 4))) = 12 := by
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  have hvc : K4.IsVertexCover ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) := by
    intro _ _ _; exact Or.inl (Finset.mem_univ _)
  have htc' : IsTriangleCovering truncK4 := htc hvc
  have hcol' : HasProper3EdgeColoring truncK4 := h3ec.mpr K4_hasProper3EdgeColoring
  have hmed' : HasMED truncK4 := (theorem1_triangle_covering_dichotomy truncK4 hcub htc').mpr hcol'
  exact ⟨hcard12, hcub, h3 K4_is3Connected, htc', hcol', hmed'⟩

/-! ### Control 3: Cranston-West Example 10 (`G*` on 16 Vertices) -/

/-- Neighbor lists for Cranston-West Example 10 (`G*` on `Fin 16`):
central vertex `0` joined to three subdivided `K_4 - e` gadgets `{1..5}`, `{6..10}`, `{11..15}`. -/
def ex10Nbrs : Fin 16 → List (Fin 16)
  | ⟨0, _⟩  => [1, 6, 11]
  | ⟨1, _⟩  => [0, 2, 3]
  | ⟨2, _⟩  => [1, 4, 5]
  | ⟨3, _⟩  => [1, 4, 5]
  | ⟨4, _⟩  => [2, 3, 5]
  | ⟨5, _⟩  => [2, 3, 4]
  | ⟨6, _⟩  => [0, 7, 8]
  | ⟨7, _⟩  => [6, 9, 10]
  | ⟨8, _⟩  => [6, 9, 10]
  | ⟨9, _⟩  => [7, 8, 10]
  | ⟨10, _⟩ => [7, 8, 9]
  | ⟨11, _⟩ => [0, 12, 13]
  | ⟨12, _⟩ => [11, 14, 15]
  | ⟨13, _⟩ => [11, 14, 15]
  | ⟨14, _⟩ => [12, 13, 15]
  | _       => [12, 13, 14]

def ex10Adj (u v : Fin 16) : Bool := (ex10Nbrs u).contains v

/-- Cranston-West Example 10: the 16-vertex bridgy cubic graph `G*` with no MED decomposition. -/
def G_ex10 : SimpleGraph (Fin 16) where
  Adj u v := ex10Adj u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

instance : DecidableRel G_ex10.Adj := fun u v => inferInstanceAs (Decidable (ex10Adj u v = true))

lemma G_ex10_isCubic : IsCubic G_ex10 := by
  intro v; fin_cases v <;> decide

lemma G_ex10_not_is3Connected : ¬ Is3Connected G_ex10 := by
  intro h3
  have hS : ({0} : Finset (Fin 16)).card ≤ 2 := by decide
  have hconn := h3.2 ({0} : Finset (Fin 16)) hS
  have h1 : (1 : Fin 16) ∈ (({0} : Finset (Fin 16))ᶜ : Set (Fin 16)) := by decide
  have h6 : (6 : Fin 16) ∈ (({0} : Finset (Fin 16))ᶜ : Set (Fin 16)) := by decide
  obtain ⟨p⟩ := hconn.preconnected ⟨1, h1⟩ ⟨6, h6⟩
  let U : Set (({0} : Finset (Fin 16))ᶜ : Set (Fin 16)) :=
    {x | x.1 ∈ ({1, 2, 3, 4, 5} : Finset (Fin 16))}
  have h1U : (⟨1, h1⟩ : (({0} : Finset (Fin 16))ᶜ : Set (Fin 16))) ∈ U := by
    change (1 : Fin 16) ∈ ({1, 2, 3, 4, 5} : Finset (Fin 16)); decide
  have h6U : (⟨6, h6⟩ : (({0} : Finset (Fin 16))ᶜ : Set (Fin 16))) ∉ U := by
    change (6 : Fin 16) ∉ ({1, 2, 3, 4, 5} : Finset (Fin 16)); decide
  obtain ⟨d, _, hd1, hd2⟩ := p.exists_boundary_dart U h1U h6U
  have hadj : ex10Adj d.fst.1 d.snd.1 = true := d.adj
  have hne0 : d.snd.1 ≠ 0 := by
    have hmem := d.snd.2; simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_singleton] at hmem
    exact hmem
  have hcut : ∀ x y : Fin 16, x ∈ ({1, 2, 3, 4, 5} : Finset (Fin 16)) →
      y ∉ ({1, 2, 3, 4, 5} : Finset (Fin 16)) → ex10Adj x y = true → y = 0 := by
    decide
  exact hne0 (hcut d.fst.1 d.snd.1 hd1 hd2 hadj)

/-- In a cycle-union graph `G₂`, a unique edge crossing a vertex cut `[B, Bᶜ]` cannot exist. -/
private lemma isCycles_not_bridge {V : Type*} [Fintype V] [DecidableEq V]
    {G₂ : SimpleGraph V} (hcyc : G₂.IsCycles) {B : Finset V} {u v : V}
    (hu : u ∈ B) (hv : v ∉ B)
    (hunique : ∀ x ∈ B, ∀ y ∉ B, G₂.Adj x y → x = u ∧ y = v) :
    ¬ G₂.Adj u v := by
  classical
  intro huv
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (ConnectedComponent.connectedComponentMk_mem (G := G₂) (v := u)) ⟨v, huv⟩
  have hu_verts : u ∈ p.toSubgraph.verts := by
    rw [hverts]; exact ConnectedComponent.connectedComponentMk_mem
  have huv_sub : p.toSubgraph.Adj u v := (hp.adj_toSubgraph_iff_of_isCycles hcyc hu_verts v).mpr huv
  have hv_supp : v ∈ p.support := by
    have hv_verts : v ∈ p.toSubgraph.verts := p.toSubgraph.edge_vert huv_sub.symm
    simpa [Walk.toSubgraph] using hv_verts
  let p₁ : G₂.Walk u v := p.takeUntil v hv_supp
  let p₂ : G₂.Walk v u := p.dropUntil v hv_supp
  have hspec : p₁.append p₂ = p := p.take_spec hv_supp
  have hnodup : (p₁.edges ++ p₂.edges).Nodup := by
    rw [← Walk.edges_append, hspec]
    exact hp.edges_nodup
  have hdisj := (List.nodup_append.mp hnodup).2.2
  -- `p₁` crosses from `u ∈ B` to `v ∉ B`, so `s(u, v) ∈ p₁.edges`.
  obtain ⟨d₁, hd₁_mem, hd₁_in, hd₁_out⟩ :=
    p₁.exists_boundary_dart (B : Set V) hu hv
  obtain ⟨h1u, h1v⟩ := hunique d₁.fst hd₁_in d₁.snd hd₁_out d₁.adj
  have he1 : s(u, v) ∈ p₁.edges := by
    have hmem : d₁.edge ∈ p₁.edges := by
      rw [Walk.edges_eq_map_darts]
      exact List.mem_map_of_mem hd₁_mem
    have hed : d₁.edge = s(u, v) := by change s(d₁.fst, d₁.snd) = s(u, v); rw [h1u, h1v]
    rwa [hed] at hmem
  -- `p₂` crosses from `v ∈ Bᶜ` to `u ∉ Bᶜ`, so `s(u, v) ∈ p₂.edges`.
  obtain ⟨d₂, hd₂_mem, hd₂_out, hd₂_in⟩ :=
    p₂.exists_boundary_dart ((B : Set V)ᶜ) hv (by simpa using hu)
  have hd₂_in' : d₂.snd ∈ B := by simpa using hd₂_in
  have hd₂_out' : d₂.fst ∉ B := hd₂_out
  obtain ⟨h2u, h2v⟩ := hunique d₂.snd hd₂_in' d₂.fst hd₂_out' d₂.adj.symm
  have he2 : s(u, v) ∈ p₂.edges := by
    have hmem : d₂.edge ∈ p₂.edges := by
      rw [Walk.edges_eq_map_darts]
      exact List.mem_map_of_mem hd₂_mem
    have hed : d₂.edge = s(u, v) := by
      change s(d₂.fst, d₂.snd) = s(u, v)
      rw [h2v, h2u, Sym2.eq_swap]
    rwa [hed] at hmem
  exact hdisj s(u, v) he1 s(u, v) he2 rfl

/-- Any subset `B` closed under adjacency in an even-cycle union `G₂` on which every vertex has
degree 2 must have even cardinality. -/
private lemma even_card_of_closed_in_evenCycleUnion {V : Type*} [Fintype V] [DecidableEq V]
    {G₂ : SimpleGraph V} [DecidableRel G₂.Adj] (hE : IsEvenCycleUnion G₂)
    (B : Finset V) (hdeg : ∀ x ∈ B, G₂.degree x = 2)
    (hclosed : ∀ x ∈ B, ∀ y, G₂.Adj x y → y ∈ B) :
    Even B.card := by
  classical
  have hreach_closed : ∀ x ∈ B, ∀ y, G₂.Reachable x y → y ∈ B := by
    intro x hx y ⟨p⟩
    induction p with
    | nil => exact hx
    | cons hadj _ ih => exact ih (hclosed _ hx _ hadj)
  let comps : Finset G₂.ConnectedComponent := B.image G₂.connectedComponentMk
  have hpart : B.card = ∑ c ∈ comps, (B.filter (fun x => G₂.connectedComponentMk x = c)).card := by
    rw [← Finset.card_biUnion]
    · apply congrArg Finset.card
      ext x
      simp only [Finset.mem_biUnion, comps, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hx => ⟨G₂.connectedComponentMk x, ⟨x, hx, rfl⟩, hx, rfl⟩,
        fun ⟨_, _, hx, _⟩ => hx⟩
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro x ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hab (ha.2.symm.trans hb.2)
  rw [hpart]
  have heven_term : ∀ c ∈ comps, Even (B.filter (fun x => G₂.connectedComponentMk x = c)).card := by
    intro c hc
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hc
    have hfib_eq : ((B.filter (fun x => G₂.connectedComponentMk x = G₂.connectedComponentMk x₀)) : Set V) =
        (G₂.connectedComponentMk x₀).supp := by
      ext y
      simp only [Finset.mem_coe, Finset.mem_filter, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact ⟨fun h => h.2, fun hr => ⟨hreach_closed x₀ hx₀ y hr.symm, hr⟩⟩
    have hcard_eq : (B.filter (fun x => G₂.connectedComponentMk x = G₂.connectedComponentMk x₀)).card =
        (G₂.connectedComponentMk x₀).supp.ncard := by
      rw [← hfib_eq, Set.ncard_coe_finset]
    rw [hcard_eq]
    refine hE.2 (G₂.connectedComponentMk x₀) ?_
    -- `x₀` has degree 2, hence at least one neighbor `y₀ ≠ x₀` in the same component.
    have hne : (G₂.neighborFinset x₀).Nonempty := by
      rw [← Finset.card_pos, card_neighborFinset_eq_degree, hdeg x₀ hx₀]; omega
    obtain ⟨y₀, hy₀⟩ := hne
    rw [mem_neighborFinset] at hy₀
    intro h1
    have hsub : ({x₀, y₀} : Finset V) ⊆
        B.filter (fun x => G₂.connectedComponentMk x = G₂.connectedComponentMk x₀) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_filter, ConnectedComponent.eq]
      rcases hz with hzx | hzy
      · rw [hzx]; exact ⟨hx₀, Reachable.refl x₀⟩
      · rw [hzy]; exact ⟨hclosed x₀ hx₀ y₀ hy₀, hy₀.symm.reachable⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hy₀.ne, hcard_eq, h1] at hle
    omega
  -- A finite sum of even natural numbers is even.
  suffices ∀ s : Finset G₂.ConnectedComponent, (∀ c ∈ s, Even (B.filter (fun x => G₂.connectedComponentMk x = c)).card) →
      Even (∑ c ∈ s, (B.filter (fun x => G₂.connectedComponentMk x = c)).card) from
    this comps heven_term
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert c t hc ih =>
    intro h
    rw [Finset.sum_insert hc]
    exact (h c (Finset.mem_insert_self c t)).add (ih (fun d hd => h d (Finset.mem_insert_of_mem hd)))

lemma G_ex10_not_hasMED : ¬ HasMED G_ex10 := by
  classical
  rintro ⟨G₁, G₂, G₃, hmed⟩
  have hpart : G₁ ⊔ G₂ ⊔ G₃ = G_ex10 ∧ Disjoint G₁ G₂ ∧ Disjoint G₁ G₃ ∧ Disjoint G₂ G₃ :=
    ⟨hmed.1, hmed.2.1, hmed.2.2.1, hmed.2.2.2.1⟩
  have hE : IsEvenCycleUnion G₂ := hmed.2.2.2.2.2.1
  have hD : IsIndepDoubleStars G_ex10 G₃ := hmed.2.2.2.2.2.2
  have hG₂_le : G₂ ≤ G_ex10 := (le_sup_right.trans le_sup_left).trans hmed.1.le
  have hG₃_le : G₃ ≤ G_ex10 := le_sup_right.trans hmed.1.le
  have htri : ∀ v : Fin 16, v ∉ ({0, 1, 6, 11} : Finset (Fin 16)) → InTriangle G_ex10 v := by
    intro v hv
    fin_cases v
    · exact False.elim (hv (by decide))
    · exact False.elim (hv (by decide))
    · exact ⟨4, 5, by decide, by decide, by decide⟩
    · exact ⟨4, 5, by decide, by decide, by decide⟩
    · exact ⟨2, 5, by decide, by decide, by decide⟩
    · exact ⟨2, 4, by decide, by decide, by decide⟩
    · exact False.elim (hv (by decide))
    · exact ⟨9, 10, by decide, by decide, by decide⟩
    · exact ⟨9, 10, by decide, by decide, by decide⟩
    · exact ⟨7, 10, by decide, by decide, by decide⟩
    · exact ⟨7, 9, by decide, by decide, by decide⟩
    · exact False.elim (hv (by decide))
    · exact ⟨14, 15, by decide, by decide, by decide⟩
    · exact ⟨14, 15, by decide, by decide, by decide⟩
    · exact ⟨12, 15, by decide, by decide, by decide⟩
    · exact ⟨12, 14, by decide, by decide, by decide⟩
  -- For any 5-vertex gadget `B` joined to `0` by a single bridge `u-0`, `u` MUST be a center of `G₃`.
  have hgadget_center : ∀ (B : Finset (Fin 16)) (u : Fin 16),
      B.card = 5 → u ∈ B → (0 : Fin 16) ∉ B →
      (∀ x ∈ B, x ≠ u → x ∉ ({0, 1, 6, 11} : Finset (Fin 16))) →
      (∀ x ∈ B, ∀ y ∉ B, G_ex10.Adj x y → x = u ∧ y = 0) →
      G₃.degree u = 3 := by
    intro B u hBcard huB h0B htriB hbridge
    by_contra hu_not3
    have hnot3_B : ∀ x ∈ B, G₃.degree x ≠ 3 := by
      intro x hxB
      by_cases hxu : x = u
      · exact hxu ▸ hu_not3
      · exact lemma1_triangle_exclusion G_ex10 G_ex10_isCubic hpart hD (htri x (htriB x hxB hxu))
    have hdeg2_B : ∀ x ∈ B, G₂.degree x = 2 := by
      intro x hxB
      rcases med_degree_cases G_ex10_isCubic hmed x with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
      · exact h2
      · exact h2
      · exact False.elim (hnot3_B x hxB h3)
    have hno_bridge_G2 : ¬ G₂.Adj u 0 :=
      isCycles_not_bridge hE.1 huB h0B (fun x hx y hy hxy => hbridge x hx y hy (hG₂_le hxy))
    have hclosed_G2 : ∀ x ∈ B, ∀ y, G₂.Adj x y → y ∈ B := by
      intro x hxB y hxy
      by_contra hyB
      obtain ⟨rfl, rfl⟩ := hbridge x hxB y hyB (hG₂_le hxy)
      exact hno_bridge_G2 hxy
    have heven5 : Even B.card := even_card_of_closed_in_evenCycleUnion hE B hdeg2_B hclosed_G2
    rw [hBcard] at heven5
    exact absurd heven5 (by decide)
  have hdeg1 : G₃.degree 1 = 3 :=
    hgadget_center {1, 2, 3, 4, 5} 1 (by decide) (by decide) (by decide)
      (by decide) (fun x hx y hy hxy => by revert x hx y hy hxy; decide)
  have hdeg6 : G₃.degree 6 = 3 :=
    hgadget_center {6, 7, 8, 9, 10} 6 (by decide) (by decide) (by decide)
      (by decide) (fun x hx y hy hxy => by revert x hx y hy hxy; decide)
  have hdeg11 : G₃.degree 11 = 3 :=
    hgadget_center {11, 12, 13, 14, 15} 11 (by decide) (by decide) (by decide)
      (by decide) (fun x hx y hy hxy => by revert x hx y hy hxy; decide)
  -- Each degree-3 vertex `u ∈ {1, 6, 11}` takes ALL 3 of its `G_ex10` edges in `G₃`, including `u-0`.
  have hall_G3 : ∀ {x y : Fin 16}, G₃.degree x = 3 → G_ex10.Adj x y → G₃.Adj x y := by
    intro x y hdx hxy
    have hsub : G₃.neighborFinset x ⊆ G_ex10.neighborFinset x := fun z hz =>
      (mem_neighborFinset _ _ _).mpr (hG₃_le ((mem_neighborFinset _ _ _).mp hz))
    have hcard : (G_ex10.neighborFinset x).card ≤ (G₃.neighborFinset x).card := by
      rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, G_ex10_isCubic x, hdx]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    exact (mem_neighborFinset _ _ _).mp (heq ▸ (mem_neighborFinset _ _ _).mpr hxy)
  have h10 : G₃.Adj 1 0 := hall_G3 hdeg1 (by decide)
  have h60 : G₃.Adj 6 0 := hall_G3 hdeg6 (by decide)
  have h110 : G₃.Adj 11 0 := hall_G3 hdeg11 (by decide)
  -- Component `c = G₃.connectedComponentMk 0` contains 3 distinct degree-3 vertices `{1, 6, 11}`,
  -- contradicting `IsIndepDoubleStars` (at most 2 centers per component).
  let c := G₃.connectedComponentMk 0
  have h1c : (1 : Fin 16) ∈ c.supp := ConnectedComponent.eq.mpr h10.reachable
  have h6c : (6 : Fin 16) ∈ c.supp := ConnectedComponent.eq.mpr h60.reachable
  have h11c : (11 : Fin 16) ∈ c.supp := ConnectedComponent.eq.mpr h110.reachable
  have hncard_gt1 : 1 < c.supp.ncard := by
    have hsub : ({1, 6} : Finset (Fin 16)) ⊆ c.supp.toFinset := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Set.mem_toFinset]
      rcases hz with rfl | rfl; exact h1c; exact h6c
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (by decide), ← Set.ncard_eq_toFinset_card' c.supp] at hle
    omega
  obtain ⟨_, _, a, b, _, _, _, _, _, hleaves⟩ := hD.2.1 c hncard_gt1
  have h1ab : (1 : Fin 16) = a ∨ (1 : Fin 16) = b := by
    by_contra h
    push Not at h
    have := hleaves 1 h1c h.1 h.2
    omega
  have h6ab : (6 : Fin 16) = a ∨ (6 : Fin 16) = b := by
    by_contra h
    push Not at h
    have := hleaves 6 h6c h.1 h.2
    omega
  have h11ab : (11 : Fin 16) = a ∨ (11 : Fin 16) = b := by
    by_contra h
    push Not at h
    have := hleaves 11 h11c h.1 h.2
    omega
  rcases h1ab with rfl | rfl <;> rcases h6ab with h6 | h6 <;> rcases h11ab with h11 | h11
  · exact absurd h6 (by decide)
  · exact absurd h6 (by decide)
  · exact absurd h11 (by decide)
  · exact absurd (h6.trans h11.symm) (by decide)
  · exact absurd (h6.trans h11.symm) (by decide)
  · exact absurd h11 (by decide)
  · exact absurd h6 (by decide)
  · exact absurd h6 (by decide)

/-- Published negative control: Cranston-West Example 10 (`G_ex10`) is cubic, NOT 3-connected,
and admits no MED decomposition. -/
theorem control_example10_no_med :
    IsCubic G_ex10 ∧ ¬ Is3Connected G_ex10 ∧ ¬ HasMED G_ex10 :=
  ⟨G_ex10_isCubic, G_ex10_not_is3Connected, G_ex10_not_hasMED⟩

/-! ### Top-Level Disproof of Cranston-West Conjecture 9 -/

/-- Headline Disproof of Cranston and West (2009) Conjecture 9:
1. The explicit 22-vertex graph `G22` is 3-connected, simple, cubic, triangle-covering, and
   admits no MED decomposition.
2. For every even integer `n ≥ 22`, there exists a 3-connected simple cubic graph on `Fin n`
   admitting no MED decomposition.
3. For every odd integer `k ≥ 5`, truncated Isaacs flower snarks yield 3-connected simple cubic
   counterexamples on `Fin (8 * k + 2)` and `Fin (12 * k)`. -/
theorem disproof_cranston_west_conjecture9 :
    (IsCubic G22 ∧ Is3Connected G22 ∧ IsTriangleCovering G22 ∧ ¬ HasMED G22) ∧
    (∀ n : ℕ, 22 ≤ n → Even n →
      ∃ G : SimpleGraph (Fin n),
        haveI := Classical.decRel G.Adj
        IsCubic G ∧ Is3Connected G ∧ IsTriangleCovering G ∧ ¬ HasMED G) ∧
    (∀ k : ℕ, 5 ≤ k → Odd k →
      (∃ G : SimpleGraph (Fin (8 * k + 2)),
        haveI := Classical.decRel G.Adj; IsCubic G ∧ Is3Connected G ∧ ¬ HasMED G) ∧
      (∃ G : SimpleGraph (Fin (12 * k)),
        haveI := Classical.decRel G.Adj; IsCubic G ∧ Is3Connected G ∧ ¬ HasMED G)) :=
  ⟨g22_counterexample, theorem2_all_even_counterexamples, theorem5_isaacs_min_and_full⟩

end CranstonWestMED
