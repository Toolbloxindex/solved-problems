module

public import CranstonWestMED.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Partial Truncation, Connectivity, and Off-Center MED Lifting

Formalizes:
- Proposition 1 (`prop1_cubic_kappa_eq_lambda`): vertex 3-connectivity equals edge 3-connectivity
  for simple cubic graphs of order `≥ 4`.
- Single-vertex truncation `singleTrunc` and partial truncation `partialTrunc H S` on sigma type
  `TruncVert S := (v : V) × (if v ∈ S then Fin 3 else Unit)`.
- Lemma 2 (`lemma2_partialTrunc_props`): preservation of vertex count (`+2|S|`), simplicity/cubicity,
  3-connectivity, 3-edge-colorability, and triangle-covering characterization.
- Lemma 3 (`lemma3_off_center_lifting`, `lemma3_partialTrunc_lifting`): truncating non-center
  vertices preserves MED decompositions without changing the double-star center set.
- Lemma 4(b) (`lemma4b_disjoint_triangles`): in any 3-connected cubic graph of order `≥ 5`,
  distinct triangles are vertex-disjoint.
-/

@[expose] public section

namespace CranstonWestMED

open SimpleGraph

/-! ### Small `Fin 3` Combinatorial Helpers -/

private lemma fin3_unique_of_ne {a b d e : Fin 3}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e) : a = e := by
  revert a b d e; decide

private lemma fin3_exists_third (a b : Fin 3) (h : a ≠ b) : ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by
  revert a b h; decide

/-! ### Edge Cuts and Proposition 1 (`κ = λ` for Cubic Graphs) -/

/-- The set of edges of `G` with one endpoint in `U` and one endpoint outside `U`. -/
def edgeCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ u ∈ U, ∃ v ∉ U, e = s(u, v))

lemma mem_edgeCut_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {e : Sym2 V} :
    e ∈ edgeCut G U ↔ e ∈ G.edgeFinset ∧ ∃ u ∈ U, ∃ v ∉ U, e = s(u, v) := by
  simp [edgeCut]

lemma mk_mem_edgeCut {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {u v : V}
    (huv : G.Adj u v) (hu : u ∈ U) (hv : v ∉ U) :
    s(u, v) ∈ edgeCut G U := by
  rw [mem_edgeCut_iff]
  exact ⟨mem_edgeFinset.mpr huv, u, hu, v, hv, rfl⟩

lemma edgeCut_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    edgeCut G Uᶜ = edgeCut G U := by
  ext e
  simp only [mem_edgeCut_iff, Finset.mem_compl, not_not]
  constructor
  · rintro ⟨he, u, hu, v, hv, rfl⟩
    exact ⟨he, v, hv, u, hu, Sym2.eq_swap⟩
  · rintro ⟨he, u, hu, v, hv, rfl⟩
    exact ⟨he, v, hv, u, hu, Sym2.eq_swap⟩

/-- Edge 3-connectivity is equivalent to every nontrivial edge cut having size at least 3. -/
theorem isEdgeConnected_three_iff_edgeCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsEdgeConnected 3 ↔
    ∀ U : Finset V, U.Nonempty → (Uᶜ : Finset V).Nonempty → 3 ≤ (edgeCut G U).card := by
  constructor
  · intro hconn U ⟨u, hu⟩ ⟨v, hv⟩
    rw [Finset.mem_compl] at hv
    by_contra hlt
    push Not at hlt
    let s : Set (Sym2 V) := (edgeCut G U : Set (Sym2 V))
    have hs : s.encard < (3 : ℕ) := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hlt
    obtain ⟨p⟩ := hconn u v hs
    obtain ⟨d, _, hdu, hdv⟩ := p.exists_boundary_dart (U : Set V) hu hv
    have hd_adj : (G.deleteEdges s).Adj d.fst d.snd := d.adj
    rw [deleteEdges_adj] at hd_adj
    exact hd_adj.2 (mk_mem_edgeCut hd_adj.1 hdu hdv)
  · intro hcut u v s hs
    by_contra hnr
    classical
    let U : Finset V := Finset.univ.filter (fun w => (G.deleteEdges s).Reachable u w)
    have huU : u ∈ U := by simp [U]
    have hvU : v ∈ Uᶜ := by simp [U, hnr]
    have h3 : 3 ≤ (edgeCut G U).card := hcut U ⟨u, huU⟩ ⟨v, hvU⟩
    have hsub : (edgeCut G U : Set (Sym2 V)) ⊆ s := by
      intro e he
      rw [Finset.mem_coe, mem_edgeCut_iff] at he
      obtain ⟨heG, x, hxU, y, hyU, rfl⟩ := he
      have hxy : G.Adj x y := mem_edgeFinset.mp heG
      by_contra hns
      have hreach_x : (G.deleteEdges s).Reachable u x := (Finset.mem_filter.mp hxU).2
      have hadj_del : (G.deleteEdges s).Adj x y := deleteEdges_adj.mpr ⟨hxy, hns⟩
      have hreach_y : (G.deleteEdges s).Reachable u y := hreach_x.trans hadj_del.reachable
      exact hyU (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hreach_y⟩)
    have hcard_le : ((edgeCut G U).card : ℕ∞) ≤ s.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact Set.encard_le_encard hsub
    have h3_le : (3 : ℕ∞) ≤ s.encard := le_trans (by exact_mod_cast h3) hcard_le
    exact not_lt_of_ge h3_le hs

/-- In a simple cubic graph, any nonempty vertex set of size at most 2 has edge cut of size ≥ 3. -/
lemma cubic_edgeCut_ge_three_of_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcub : IsCubic G)
    {U : Finset V} (hne : U.Nonempty) (hle : U.card ≤ 2) :
    3 ≤ (edgeCut G U).card := by
  have hcard12 : U.card = 1 ∨ U.card = 2 := by
    have hpos := Finset.card_pos.mpr hne
    omega
  rcases hcard12 with h1 | h2
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    have hsub : (G.neighborFinset x).image (fun y => s(x, y)) ⊆ edgeCut G {x} := by
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨y, hy, rfl⟩ := he
      have hxy : G.Adj x y := (mem_neighborFinset G x y).mp hy
      exact mk_mem_edgeCut hxy (Finset.mem_singleton_self x) (by simp [hxy.ne'])
    have hinj : Set.InjOn (fun y => s(x, y)) (G.neighborFinset x : Set V) := by
      intro y₁ _ y₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    have hcard_img : ((G.neighborFinset x).image (fun y => s(x, y))).card = 3 := by
      rw [Finset.card_image_of_injOn hinj, card_neighborFinset_eq_degree, hcub x]
    have := Finset.card_le_card hsub
    omega
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    let Ea := (G.neighborFinset a \ {a, b}).image (fun y => s(a, y))
    let Eb := (G.neighborFinset b \ {a, b}).image (fun y => s(b, y))
    have ha_card : 2 ≤ (G.neighborFinset a \ {a, b}).card := by
      have hsub : G.neighborFinset a ∩ {a, b} ⊆ {b} := by
        intro z hz
        simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton] at hz ⊢
        rcases hz.2 with rfl | rfl
        · exact False.elim (hz.1.ne rfl)
        · rfl
      have h1 : (G.neighborFinset a ∩ {a, b}).card ≤ 1 := by
        simpa using Finset.card_le_card hsub
      have hsum := Finset.card_sdiff_add_card_inter (G.neighborFinset a) {a, b}
      rw [card_neighborFinset_eq_degree, hcub a] at hsum
      omega
    have hb_card : 2 ≤ (G.neighborFinset b \ {a, b}).card := by
      have hsub : G.neighborFinset b ∩ {a, b} ⊆ {a} := by
        intro z hz
        simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton] at hz ⊢
        rcases hz.2 with rfl | rfl
        · rfl
        · exact False.elim (hz.1.ne rfl)
      have h1 : (G.neighborFinset b ∩ {a, b}).card ≤ 1 := by
        simpa using Finset.card_le_card hsub
      have hsum := Finset.card_sdiff_add_card_inter (G.neighborFinset b) {a, b}
      rw [card_neighborFinset_eq_degree, hcub b] at hsum
      omega
    have hinj_a : Set.InjOn (fun y => s(a, y)) ((G.neighborFinset a \ {a, b} : Finset V) : Set V) := by
      intro y₁ _ y₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    have hinj_b : Set.InjOn (fun y => s(b, y)) ((G.neighborFinset b \ {a, b} : Finset V) : Set V) := by
      intro y₁ _ y₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    have hdisj : Disjoint Ea Eb := by
      rw [Finset.disjoint_left]
      intro e hea heb
      rw [Finset.mem_image] at hea heb
      obtain ⟨y₁, hy₁, rfl⟩ := hea
      obtain ⟨y₂, hy₂, heq⟩ := heb
      rw [Finset.mem_sdiff] at hy₁ hy₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab h1.symm
      · exact hy₁.2 (by simp [← h1])
    have hsub : Ea ∪ Eb ⊆ edgeCut G {a, b} := by
      intro e he
      rw [Finset.mem_union] at he
      rcases he with ha' | hb'
      · rw [Finset.mem_image] at ha'
        obtain ⟨y, hy, rfl⟩ := ha'
        rw [Finset.mem_sdiff, mem_neighborFinset] at hy
        exact mk_mem_edgeCut hy.1 (by simp) hy.2
      · rw [Finset.mem_image] at hb'
        obtain ⟨y, hy, rfl⟩ := hb'
        rw [Finset.mem_sdiff, mem_neighborFinset] at hy
        exact mk_mem_edgeCut hy.1 (by simp) hy.2
    have hle_cut := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hinj_a, Finset.card_image_of_injOn hinj_b] at hle_cut
    omega

/-- Proposition 1: For every simple cubic graph of order `≥ 4`, vertex 3-connectivity is
equivalent to edge 3-connectivity (`κ(G) = λ(G)` at threshold 3). -/
theorem prop1_cubic_kappa_eq_lambda {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G) (hcard : 4 ≤ Fintype.card V) :
    Is3Connected G ↔ G.IsEdgeConnected 3 := by
  rw [isEdgeConnected_three_iff_edgeCut]
  constructor
  · intro h3 U hUne hUcne
    by_contra hlt
    push Not at hlt
    have hU3 : 3 ≤ U.card := by
      by_contra hU2
      push Not at hU2
      have := cubic_edgeCut_ge_three_of_card_le_two hcub hUne (by omega)
      omega
    have hex_end : ∀ e ∈ edgeCut G U, ∃ u ∈ U, ∃ v ∉ U, e = s(u, v) :=
      fun e he => (mem_edgeCut_iff.mp he).2
    let pickU : Sym2 V → V := fun e =>
      if h : e ∈ edgeCut G U then (hex_end e h).choose else hUne.choose
    let S : Finset V := (edgeCut G U).image pickU
    have hS_sub : S ⊆ U := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨e, he, rfl⟩ := hx
      dsimp only [pickU]
      rw [dite_eq_left he]
      exact (hex_end e he).choose_spec.1
    have hS_card : S.card ≤ 2 := by
      have hle : S.card ≤ (edgeCut G U).card := Finset.card_image_le
      omega
    have hUs_ne : (U \ S).Nonempty := by
      rw [← Finset.card_pos]
      have hsum := Finset.card_sdiff_add_card_eq_card hS_sub
      omega
    obtain ⟨u₀, hu₀⟩ := hUs_ne
    rw [Finset.mem_sdiff] at hu₀
    obtain ⟨v₀, hv₀⟩ := hUcne
    rw [Finset.mem_compl] at hv₀
    have hv₀S : v₀ ∉ S := fun h => hv₀ (hS_sub h)
    have hconn := h3.2 S hS_card
    obtain ⟨p⟩ := hconn.preconnected ⟨u₀, hu₀.2⟩ ⟨v₀, hv₀S⟩
    let U' : Set (Sᶜ : Set V) := {x | x.1 ∈ U}
    obtain ⟨d, _, hdu, hdv⟩ := p.exists_boundary_dart U' hu₀.1 hv₀
    have hd_adj : G.Adj d.fst.1 d.snd.1 := d.adj
    have he_mem : s(d.fst.1, d.snd.1) ∈ edgeCut G U := mk_mem_edgeCut hd_adj hdu hdv
    have hp_in_S : pickU s(d.fst.1, d.snd.1) ∈ S :=
      Finset.mem_image.mpr ⟨s(d.fst.1, d.snd.1), he_mem, rfl⟩
    have hp_eq : pickU s(d.fst.1, d.snd.1) = d.fst.1 := by
      dsimp only [pickU]
      rw [dite_eq_left he_mem]
      obtain ⟨hu', v', _, heq⟩ := (hex_end _ he_mem).choose_spec
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1.symm
      · exfalso
        have : d.snd.1 ∈ U := h2 ▸ hu'
        exact hdv this
    rw [hp_eq] at hp_in_S
    exact d.fst.2 hp_in_S
  · intro hcut
    refine ⟨hcard, fun S hS => ?_⟩
    have hSc_ne : (Sᶜ : Set V).Nonempty := by
      have hcard_c : 0 < Sᶜ.card := by
        rw [Finset.card_compl]
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard_c
      exact ⟨v, by simpa using hv⟩
    have : Nonempty (Sᶜ : Set V) := hSc_ne.to_subtype
    refine ⟨fun a b => ?_⟩
    by_contra hnr
    classical
    let A : Finset V := Finset.univ.filter (fun x =>
      ∃ hx : x ∈ (Sᶜ : Set V), (G.induce (Sᶜ : Set V)).Reachable a ⟨x, hx⟩)
    let B : Finset V := Sᶜ \ A
    have haA : a.1 ∈ A := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, a.2, Reachable.refl a⟩
    have hbB : b.1 ∈ B := by
      rw [Finset.mem_sdiff, Finset.mem_compl]
      refine ⟨b.2, fun h => ?_⟩
      rw [Finset.mem_filter] at h
      exact hnr h.2.2
    have hAS : Disjoint A S := by
      rw [Finset.disjoint_left]
      intro x hxA hxS
      exact (Finset.mem_filter.mp hxA).2.1 hxS
    have hBS : Disjoint B S := by
      rw [Finset.disjoint_left]
      intro x hxB hxS
      exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hxB).1) hxS
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_right]
      intro x hxB
      exact (Finset.mem_sdiff.mp hxB).2
    have hpart : ∀ x : V, x ∈ A ∨ x ∈ B ∨ x ∈ S := by
      intro x
      by_cases hxS : x ∈ S
      · exact Or.inr (Or.inr hxS)
      · by_cases hxA : x ∈ A
        · exact Or.inl hxA
        · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hxS, hxA⟩))
    have hnoAB : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
      intro x hxA y hyB hadj
      obtain ⟨hxSc, hrx⟩ := (Finset.mem_filter.mp hxA).2
      have hySc : y ∈ (Sᶜ : Set V) := Finset.mem_compl.mp (Finset.mem_sdiff.mp hyB).1
      have hstep : (G.induce (Sᶜ : Set V)).Adj ⟨x, hxSc⟩ ⟨y, hySc⟩ := hadj
      have hry : (G.induce (Sᶜ : Set V)).Reachable a ⟨y, hySc⟩ := hrx.trans hstep.reachable
      exact (Finset.mem_sdiff.mp hyB).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hySc, hry⟩)
    have hcut_bound : ∀ X : Finset V, X ⊆ S →
        (edgeCut G (A ∪ X)).card ≤
          (∑ x ∈ X, (G.neighborFinset x ∩ (A ∪ X)ᶜ).card) +
          (∑ x ∈ S \ X, (G.neighborFinset x ∩ (A ∪ X)).card) := by
      intro X hXS
      let E₁ := X.biUnion (fun x => (G.neighborFinset x ∩ (A ∪ X)ᶜ).image (fun y => s(x, y)))
      let E₂ := (S \ X).biUnion (fun x => (G.neighborFinset x ∩ (A ∪ X)).image (fun y => s(x, y)))
      have hsub : edgeCut G (A ∪ X) ⊆ E₁ ∪ E₂ := by
        intro e he
        rw [mem_edgeCut_iff] at he
        obtain ⟨heG, u, hu, v, hv, rfl⟩ := he
        have huv : G.Adj u v := mem_edgeFinset.mp heG
        rw [Finset.mem_union] at hu ⊢
        rcases hu with huA | huX
        · have hvS : v ∈ S \ X := by
            rw [Finset.mem_sdiff]
            refine ⟨?_, fun hvX => hv (Finset.mem_union_right _ hvX)⟩
            rcases hpart v with hvA | hvB | hvS
            · exact False.elim (hv (Finset.mem_union_left _ hvA))
            · exact False.elim (hnoAB u huA v hvB huv)
            · exact hvS
          right
          rw [Finset.mem_biUnion]
          refine ⟨v, hvS, Finset.mem_image.mpr ⟨u, ?_, Sym2.eq_swap⟩⟩
          exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G v u).mpr huv.symm,
            Finset.mem_union_left _ huA⟩
        · left
          rw [Finset.mem_biUnion]
          refine ⟨u, huX, Finset.mem_image.mpr ⟨v, ?_, rfl⟩⟩
          exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G u v).mpr huv,
            Finset.mem_compl.mpr hv⟩
      calc (edgeCut G (A ∪ X)).card
          ≤ (E₁ ∪ E₂).card := Finset.card_le_card hsub
        _ ≤ E₁.card + E₂.card := Finset.card_union_le E₁ E₂
        _ ≤ (∑ x ∈ X, ((G.neighborFinset x ∩ (A ∪ X)ᶜ).image (fun y => s(x, y))).card) +
            (∑ x ∈ S \ X, ((G.neighborFinset x ∩ (A ∪ X)).image (fun y => s(x, y))).card) :=
          Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
        _ ≤ (∑ x ∈ X, (G.neighborFinset x ∩ (A ∪ X)ᶜ).card) +
            (∑ x ∈ S \ X, (G.neighborFinset x ∩ (A ∪ X)).card) :=
          Nat.add_le_add (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
            (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
    have hge3 : ∀ X : Finset V, X ⊆ S → 3 ≤ (edgeCut G (A ∪ X)).card := by
      intro X hXS
      refine hcut (A ∪ X) ⟨a.1, Finset.mem_union_left _ haA⟩ ⟨b.1, ?_⟩
      rw [Finset.mem_compl, Finset.mem_union]
      rintro (hbA | hbX)
      · exact (Finset.disjoint_left.mp hAB_disj hbA) hbB
      · exact (Finset.disjoint_left.mp hBS hbB) (hXS hbX)
    have hS012 : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hS012 with h0 | h1 | h2
    · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
      have h3 := hge3 ∅ (by simp)
      have hbnd := hcut_bound ∅ (by simp)
      simp only [Finset.union_empty] at h3 hbnd
      simp only [hSe, Finset.sdiff_empty, Finset.sum_empty, add_zero] at hbnd
      omega
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      have hsum_deg : (G.neighborFinset x ∩ A).card + (G.neighborFinset x ∩ B).card = 3 := by
        have hunion : G.neighborFinset x ∩ A ∪ G.neighborFinset x ∩ B = G.neighborFinset x := by
          ext y
          simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hxy
            rcases hpart y with hyA | hyB | hyS
            · exact Or.inl ⟨hxy, hyA⟩
            · exact Or.inr ⟨hxy, hyB⟩
            · rw [Finset.mem_singleton] at hyS
              exact False.elim (hxy.ne hyS.symm)
        have hdisj : Disjoint (G.neighborFinset x ∩ A) (G.neighborFinset x ∩ B) :=
          hAB_disj.mono Finset.inter_subset_right Finset.inter_subset_right
        rw [← Finset.card_union_of_disjoint hdisj, hunion, card_neighborFinset_eq_degree, hcub x]
      have h3_0 := hge3 ∅ (by simp)
      have hbnd_0 := hcut_bound ∅ (by simp)
      have h3_1 := hge3 {x} (by simp)
      have hbnd_1 := hcut_bound {x} (by simp)
      have hcompl : (A ∪ {x})ᶜ = B := by
        ext y
        simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro h
          rcases hpart y with hyA | hyB | hyS
          · exact False.elim (h (Or.inl hyA))
          · exact hyB
          · rw [Finset.mem_singleton] at hyS
            exact False.elim (h (Or.inr hyS))
        · intro hyB h
          rcases h with hyA | hyx
          · exact (Finset.disjoint_left.mp hAB_disj hyA) hyB
          · exact (Finset.disjoint_left.mp hBS hyB) (hyx ▸ Finset.mem_singleton_self x)
      simp only [Finset.union_empty] at h3_0 hbnd_0
      simp only [Finset.sum_empty, Finset.sdiff_empty, Finset.sum_singleton, zero_add] at hbnd_0
      simp only [hcompl, Finset.sdiff_self, Finset.sum_empty, Finset.sum_singleton,
        add_zero] at hbnd_1
      omega
    · obtain ⟨x₁, x₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
      have hcompl_all : (A ∪ {x₁, x₂})ᶜ = B := by
        ext y
        simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h
          rcases hpart y with hyA | hyB | hyS
          · exact False.elim (h (Or.inl hyA))
          · exact hyB
          · rw [Finset.mem_insert, Finset.mem_singleton] at hyS
            exact False.elim (h (Or.inr hyS))
        · intro hyB h
          rcases h with hyA | hyx | hyx
          · exact (Finset.disjoint_left.mp hAB_disj hyA) hyB
          · exact (Finset.disjoint_left.mp hBS hyB) (hyx ▸ by simp)
          · exact (Finset.disjoint_left.mp hBS hyB) (hyx ▸ by simp)
      by_cases hadj12 : G.Adj x₁ x₂
      · have hdeg_split : ∀ x y : V, x ∈ ({x₁, x₂} : Finset V) → y ∈ ({x₁, x₂} : Finset V) →
            x ≠ y → G.Adj x y →
            (G.neighborFinset x ∩ A).card + (G.neighborFinset x ∩ B).card = 2 := by
          intro x y hxS hyS hxy hadjxy
          have hsub : G.neighborFinset x ∩ A ∪ G.neighborFinset x ∩ B =
              G.neighborFinset x \ {y} := by
            ext z
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
              mem_neighborFinset, Finset.mem_singleton]
            constructor
            · rintro (⟨hxz, hzA⟩ | ⟨hxz, hzB⟩)
              · refine ⟨hxz, fun hzy => (Finset.disjoint_left.mp hAS hzA) (hzy ▸ hyS)⟩
              · refine ⟨hxz, fun hzy => (Finset.disjoint_left.mp hBS hzB) (hzy ▸ hyS)⟩
            · rintro ⟨hxz, hzy⟩
              rcases hpart z with hzA | hzB | hzS
              · exact Or.inl ⟨hxz, hzA⟩
              · exact Or.inr ⟨hxz, hzB⟩
              · have hzx : z = x := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hxS hyS hzS
                  rcases hxS with rfl | rfl <;> rcases hyS with rfl | rfl <;>
                    rcases hzS with rfl | rfl <;> first | rfl | exact False.elim (hxy rfl) |
                    exact False.elim (hzy rfl)
                exact False.elim (hxz.ne hzx.symm)
          have hdisj : Disjoint (G.neighborFinset x ∩ A) (G.neighborFinset x ∩ B) :=
            hAB_disj.mono Finset.inter_subset_right Finset.inter_subset_right
          rw [← Finset.card_union_of_disjoint hdisj, hsub,
            Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
              ((mem_neighborFinset G x y).mpr hadjxy)),
            card_neighborFinset_eq_degree, hcub x, Finset.card_singleton]
        have hs1 := hdeg_split x₁ x₂ (by simp) (by simp) hne hadj12
        have hs2 := hdeg_split x₂ x₁ (by simp) (by simp) hne.symm hadj12.symm
        have h3_0 := hge3 ∅ (by simp)
        have hbnd_0 := hcut_bound ∅ (by simp)
        have h3_all := hge3 {x₁, x₂} (by simp)
        have hbnd_all := hcut_bound {x₁, x₂} (by simp)
        simp only [Finset.union_empty] at h3_0 hbnd_0
        simp only [Finset.sum_empty, Finset.sdiff_empty, Finset.sum_pair hne, zero_add] at hbnd_0
        simp only [hcompl_all, Finset.sdiff_self, Finset.sum_empty,
          Finset.sum_pair hne, add_zero] at hbnd_all
        omega
      · have hdeg_split : ∀ x : V, x ∈ ({x₁, x₂} : Finset V) →
            (G.neighborFinset x ∩ A).card + (G.neighborFinset x ∩ B).card = 3 := by
          intro x hxS
          have hunion : G.neighborFinset x ∩ A ∪ G.neighborFinset x ∩ B = G.neighborFinset x := by
            ext z
            simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hxz
              rcases hpart z with hzA | hzB | hzS
              · exact Or.inl ⟨hxz, hzA⟩
              · exact Or.inr ⟨hxz, hzB⟩
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hxS hzS
                rcases hxS with rfl | rfl <;> rcases hzS with rfl | rfl
                · exact False.elim (hxz.ne rfl)
                · exact False.elim (hadj12 hxz)
                · exact False.elim (hadj12 hxz.symm)
                · exact False.elim (hxz.ne rfl)
          have hdisj : Disjoint (G.neighborFinset x ∩ A) (G.neighborFinset x ∩ B) :=
            hAB_disj.mono Finset.inter_subset_right Finset.inter_subset_right
          rw [← Finset.card_union_of_disjoint hdisj, hunion, card_neighborFinset_eq_degree, hcub x]
        have hnbr_disj_S : ∀ x ∈ ({x₁, x₂} : Finset V), Disjoint (G.neighborFinset x) {x₁, x₂} := by
          intro x hxS
          rw [Finset.disjoint_left]
          intro z hzx hzS
          rw [mem_neighborFinset] at hzx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxS hzS
          rcases hxS with rfl | rfl <;> rcases hzS with rfl | rfl
          · exact hzx.ne rfl
          · exact hadj12 hzx
          · exact hadj12 hzx.symm
          · exact hzx.ne rfl
        let X : Finset V := ({x₁, x₂} : Finset V).filter
          (fun x => (G.neighborFinset x ∩ B).card ≤ 1)
        have hXS : X ⊆ {x₁, x₂} := Finset.filter_subset _ _
        have h3_X := hge3 X hXS
        have hbnd_X := hcut_bound X hXS
        have hterm1 : ∀ x ∈ X, (G.neighborFinset x ∩ (A ∪ X)ᶜ).card ≤ 1 := by
          intro x hx
          have hxS : x ∈ ({x₁, x₂} : Finset V) := hXS hx
          have hle1 : (G.neighborFinset x ∩ B).card ≤ 1 := (Finset.mem_filter.mp hx).2
          have hsub : G.neighborFinset x ∩ (A ∪ X)ᶜ ⊆ G.neighborFinset x ∩ B := by
            intro z hz
            rw [Finset.mem_inter, Finset.mem_compl, Finset.mem_union] at hz
            rw [Finset.mem_inter]
            refine ⟨hz.1, ?_⟩
            rcases hpart z with hzA | hzB | hzS
            · exact False.elim (hz.2 (Or.inl hzA))
            · exact hzB
            · exact False.elim ((Finset.disjoint_left.mp (hnbr_disj_S x hxS) hz.1) hzS)
          exact le_trans (Finset.card_le_card hsub) hle1
        have hterm2 : ∀ x ∈ ({x₁, x₂} : Finset V) \ X, (G.neighborFinset x ∩ (A ∪ X)).card ≤ 1 := by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          have hxS : x ∈ ({x₁, x₂} : Finset V) := hx.1
          have hgt1 : ¬ (G.neighborFinset x ∩ B).card ≤ 1 :=
            fun h => hx.2 (Finset.mem_filter.mpr ⟨hxS, h⟩)
          have hle1 : (G.neighborFinset x ∩ A).card ≤ 1 := by
            have := hdeg_split x hxS
            omega
          have hsub : G.neighborFinset x ∩ (A ∪ X) ⊆ G.neighborFinset x ∩ A := by
            intro z hz
            rw [Finset.mem_inter, Finset.mem_union] at hz
            rw [Finset.mem_inter]
            refine ⟨hz.1, ?_⟩
            rcases hz.2 with hzA | hzX
            · exact hzA
            · exact False.elim ((Finset.disjoint_left.mp (hnbr_disj_S x hxS) hz.1) (hXS hzX))
          exact le_trans (Finset.card_le_card hsub) hle1
        have hsum1 : ∑ x ∈ X, (G.neighborFinset x ∩ (A ∪ X)ᶜ).card ≤ X.card := by
          simpa using Finset.sum_le_sum hterm1
        have hsum2 : ∑ x ∈ ({x₁, x₂} : Finset V) \ X, (G.neighborFinset x ∩ (A ∪ X)).card ≤
            (({x₁, x₂} : Finset V) \ X).card := by
          simpa using Finset.sum_le_sum hterm2
        have hcard_sum : X.card + (({x₁, x₂} : Finset V) \ X).card = 2 := by
          rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card hXS, Finset.card_pair hne]
        omega

/-! ### Single-Vertex and Partial Truncation -/

/-- Canonical enumeration of the 3 neighbors of `v` in a cubic graph `H`. -/
noncomputable def cubicNbrEquiv {V : Type*} (H : SimpleGraph V) (v : V) : Fin 3 → V :=
  @dite _ (Nonempty (Fin 3 ≃ H.neighborSet v)) (Classical.propDecidable _)
    (fun h => fun i => (Classical.choice h i).1)
    (fun _ => fun _ => v)

lemma cubicNbrEquiv_bijective {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hcub : IsCubic H) (v : V) :
    Function.Injective (cubicNbrEquiv H v) ∧
    (∀ i : Fin 3, H.Adj v (cubicNbrEquiv H v i)) ∧
    (∀ u : V, H.Adj v u → ∃! i : Fin 3, cubicNbrEquiv H v i = u) := by
  have hcard : Fintype.card (H.neighborSet v) = 3 := by
    rw [SimpleGraph.card_neighborSet_eq_degree, hcub v]
  have hne : Nonempty (Fin 3 ≃ H.neighborSet v) :=
    ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  have hdef : cubicNbrEquiv H v = fun i => (Classical.choice hne i).1 := by
    funext i
    dsimp only [cubicNbrEquiv]
    rw [dite_eq_left hne]
  rw [hdef]
  let e := Classical.choice hne
  refine ⟨fun i j hij => e.injective (Subtype.ext hij), fun i => (e i).2, fun u hu => ?_⟩
  refine ⟨e.symm ⟨u, hu⟩, ?_, fun j hj => ?_⟩
  · exact congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)
  · exact e.injective (Subtype.ext (hj.trans (congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)).symm))

lemma cubicNbrEquiv_bijective_of_exists {V : Type*} {G : SimpleGraph V} {v : V}
    (hex : ∃ nbr : Fin 3 → V, Function.Injective nbr ∧ (∀ i, G.Adj v (nbr i)) ∧
      ∀ u, G.Adj v u → ∃ i, nbr i = u) :
    Function.Injective (cubicNbrEquiv G v) ∧
    (∀ i : Fin 3, G.Adj v (cubicNbrEquiv G v i)) ∧
    (∀ u : V, G.Adj v u → ∃ i : Fin 3, cubicNbrEquiv G v i = u) := by
  classical
  obtain ⟨nbr, hinj, hadj, hsurj⟩ := hex
  let toF : Fin 3 → G.neighborSet v := fun i => ⟨nbr i, hadj i⟩
  let invF : G.neighborSet v → Fin 3 := fun u => (hsurj u.1 u.2).choose
  let eqv : Fin 3 ≃ G.neighborSet v :=
    { toFun := toF
      invFun := invF
      left_inv := fun i => hinj (hsurj (nbr i) (hadj i)).choose_spec
      right_inv := fun u => Subtype.ext (hsurj u.1 u.2).choose_spec }
  have hne : Nonempty (Fin 3 ≃ G.neighborSet v) := ⟨eqv⟩
  have hdef : cubicNbrEquiv G v = fun i => (Classical.choice hne i).1 := by
    funext i
    dsimp only [cubicNbrEquiv]
    rw [dite_eq_left hne]
  rw [hdef]
  let e := Classical.choice hne
  refine ⟨fun i j hij => e.injective (Subtype.ext hij), fun i => (e i).2, fun u hu => ?_⟩
  exact ⟨e.symm ⟨u, hu⟩, congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)⟩

/-- Vertex type for single-vertex truncation of `H` at `w`. -/
abbrev SingleTruncVert (V : Type*) (w : V) := {v : V // v ≠ w} ⊕ Fin 3

/-- Single-vertex truncation of `H` at `w` with explicit neighbor assignment `nbr : Fin 3 → V`. -/
def singleTruncWith {V : Type*} (H : SimpleGraph V) (w : V) (nbr : Fin 3 → V) :
    SimpleGraph (SingleTruncVert V w) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => H.Adj u.1 v.1
    | Sum.inl u, Sum.inr i => nbr i = u.1
    | Sum.inr i, Sum.inl u => nbr i = u.1
    | Sum.inr i, Sum.inr j => i ≠ j
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp only at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl u => exact h.ne rfl
    | inr i => exact h rfl⟩

/-- Canonical single-vertex truncation of `H` at `w`. -/
noncomputable def singleTrunc {V : Type*} (H : SimpleGraph V) (w : V) :
    SimpleGraph (SingleTruncVert V w) :=
  singleTruncWith H w (cubicNbrEquiv H w)

/-- Any two bijective neighbor assignments at `w` yield isomorphic single-vertex truncations
via an isomorphism fixing every vertex `Sum.inl u`. -/
noncomputable def singleTruncWith_iso_of_bijective {V : Type*} {H : SimpleGraph V} {w : V}
    {nbr₁ nbr₂ : Fin 3 → V}
    (h₁ : Function.Injective nbr₁ ∧ (∀ i, H.Adj w (nbr₁ i)) ∧ ∀ u, H.Adj w u → ∃ i, nbr₁ i = u)
    (h₂ : Function.Injective nbr₂ ∧ (∀ i, H.Adj w (nbr₂ i)) ∧ ∀ u, H.Adj w u → ∃ i, nbr₂ i = u) :
    singleTruncWith H w nbr₁ ≃g singleTruncWith H w nbr₂ := by
  classical
  let toF : Fin 3 → Fin 3 := fun i => (h₂.2.2 (nbr₁ i) (h₁.2.1 i)).choose
  let invF : Fin 3 → Fin 3 := fun j => (h₁.2.2 (nbr₂ j) (h₂.2.1 j)).choose
  have hto : ∀ i, nbr₂ (toF i) = nbr₁ i := fun i => (h₂.2.2 (nbr₁ i) (h₁.2.1 i)).choose_spec
  have hinv : ∀ j, nbr₁ (invF j) = nbr₂ j := fun j => (h₁.2.2 (nbr₂ j) (h₂.2.1 j)).choose_spec
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := toF
      invFun := invF
      left_inv := fun i => h₁.1 ((hinv (toF i)).trans (hto i))
      right_inv := fun j => h₂.1 ((hto (invF j)).trans (hinv j)) }
  refine
    { toEquiv := Equiv.sumCongr (Equiv.refl _) σ
      map_rel_iff' := ?_ }
  intro x y
  cases x with
  | inl u =>
    cases y with
    | inl v => rfl
    | inr j =>
      change nbr₂ (toF j) = u.1 ↔ nbr₁ j = u.1
      rw [hto j]
  | inr i =>
    cases y with
    | inl v =>
      change nbr₂ (toF i) = v.1 ↔ nbr₁ i = v.1
      rw [hto i]
    | inr j =>
      change σ i ≠ σ j ↔ i ≠ j
      exact σ.injective.ne_iff

lemma singleTruncWith_isCubic {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hcub : IsCubic H) (w : V)
    (nbr : Fin 3 → V)
    (hnbr : Function.Injective nbr ∧ (∀ i, H.Adj w (nbr i)) ∧ ∀ u, H.Adj w u → ∃ i, nbr i = u) :
    haveI := Classical.decRel (singleTruncWith H w nbr).Adj
    IsCubic (singleTruncWith H w nbr) := by
  classical
  let G := singleTruncWith H w nbr
  intro x
  cases x with
  | inl u =>
    have heq : G.degree (Sum.inl u) = H.degree u.1 := by
      rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
      refine Fintype.card_congr ?_
      refine
        { toFun := fun y =>
            match y with
            | ⟨Sum.inl v, hv⟩ => ⟨v.1, hv⟩
            | ⟨Sum.inr i, hi⟩ => ⟨w, by
                have hwi : H.Adj w (nbr i) := hnbr.2.1 i
                have heqi : nbr i = u.1 := hi
                rw [heqi] at hwi
                exact hwi.symm⟩
          invFun := fun z =>
            if hzw : z.1 = w then
              have hz : H.Adj w u.1 := by
                rcases z with ⟨zv, hzv⟩; dsimp at hzw; subst hzw; exact hzv.symm
              ⟨Sum.inr (hnbr.2.2 u.1 hz).choose, (hnbr.2.2 u.1 hz).choose_spec⟩
            else
              ⟨Sum.inl ⟨z.1, hzw⟩, z.2⟩
          left_inv := ?_
          right_inv := ?_ }
      · rintro ⟨y, hy⟩
        cases y with
        | inl v =>
          dsimp
          rw [dite_eq_right v.2]
        | inr i =>
          dsimp
          rw [dite_eq_left rfl]
          have hwi : H.Adj w u.1 := (hy : nbr i = u.1) ▸ hnbr.2.1 i
          have hy_eq : nbr i = u.1 := hy
          exact Subtype.ext (congrArg Sum.inr (hnbr.1 ((hnbr.2.2 u.1 hwi).choose_spec.trans hy_eq.symm)))
      · rintro ⟨z, hz⟩
        dsimp
        by_cases hzw : z = w
        · rw [dite_eq_left hzw]
          exact Subtype.ext hzw.symm
        · rw [dite_eq_right hzw]
    rw [heq, hcub u.1]
  | inr i =>
    have hwi : nbr i ≠ w := (hnbr.2.1 i).ne'
    let u₀ : {v : V // v ≠ w} := ⟨nbr i, hwi⟩
    have hfin : G.neighborFinset (Sum.inr i) =
        insert (Sum.inl u₀) ((Finset.univ.erase i).image Sum.inr) := by
      ext y
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, and_true]
      cases y with
      | inl v =>
        simp only [G, singleTruncWith, Sum.inl.injEq, reduceCtorEq, and_false, exists_false,
          or_false]
        exact ⟨fun h => Subtype.ext h.symm, fun h => (congrArg Subtype.val h).symm⟩
      | inr j =>
        simp only [G, singleTruncWith, reduceCtorEq, Sum.inr.injEq, exists_eq_right, false_or]
        exact ne_comm
    rw [← card_neighborFinset_eq_degree, hfin, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

lemma singleTruncWith_is3Connected {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hcub : IsCubic H) (h3 : Is3Connected H) (w : V)
    (nbr : Fin 3 → V)
    (hnbr : Function.Injective nbr ∧ (∀ i, H.Adj w (nbr i)) ∧ ∀ u, H.Adj w u → ∃ i, nbr i = u) :
    Is3Connected (singleTruncWith H w nbr) := by
  classical
  let G := singleTruncWith H w nbr
  have hGcub : IsCubic G := singleTruncWith_isCubic hcub w nbr hnbr
  have hGcard : 4 ≤ Fintype.card (SingleTruncVert V w) := by
    have hc : Fintype.card (SingleTruncVert V w) = Fintype.card V - 1 + 3 := by
      rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have := h3.1
    omega
  rw [prop1_cubic_kappa_eq_lambda G hGcub hGcard, isEdgeConnected_three_iff_edgeCut]
  have hHcut : ∀ U : Finset V, U.Nonempty → (Uᶜ : Finset V).Nonempty → 3 ≤ (edgeCut H U).card :=
    (isEdgeConnected_three_iff_edgeCut H).mp ((prop1_cubic_kappa_eq_lambda H hcub h3.1).mp h3)
  intro U hUne hUcne
  let T : Finset (SingleTruncVert V w) := Finset.univ.image Sum.inr
  let U_T := U ∩ T
  let proj : SingleTruncVert V w → V := fun x => match x with | Sum.inl u => u.1 | Sum.inr _ => w
  have hcard_T : T.card = 3 := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
  have hcase_all : ∀ W : Finset (SingleTruncVert V w),
      W.Nonempty → (Wᶜ : Finset (SingleTruncVert V w)).Nonempty → T ⊆ W →
      3 ≤ (edgeCut G W).card := by
    intro W _ hWcne hTW
    let W' : Finset V := W.image proj
    have hw_mem : w ∈ W' := Finset.mem_image.mpr ⟨Sum.inr 0, hTW (by simp [T]), rfl⟩
    have hW'ne : W'.Nonempty := ⟨w, hw_mem⟩
    have hW'cne : (W'ᶜ : Finset V).Nonempty := by
      obtain ⟨y, hy⟩ := hWcne
      rw [Finset.mem_compl] at hy
      cases y with
      | inr i => exact False.elim (hy (hTW (by simp [T])))
      | inl u =>
        refine ⟨u.1, Finset.mem_compl.mpr ?_⟩
        intro huW'
        rw [Finset.mem_image] at huW'
        obtain ⟨z, hzW, hzp⟩ := huW'
        cases z with
        | inr j => exact u.2 hzp.symm
        | inl v =>
          have hv : v = u := Subtype.ext hzp
          exact hy (hv ▸ hzW)
    have h3H := hHcut W' hW'ne hW'cne
    have hsurj : edgeCut H W' ⊆ (edgeCut G W).image (Sym2.map proj) := by
      intro e he
      rw [mem_edgeCut_iff] at he
      obtain ⟨heH, a, haW', b, hbW', rfl⟩ := he
      have hab : H.Adj a b := mem_edgeFinset.mp heH
      have hbw : b ≠ w := fun h => hbW' (h ▸ hw_mem)
      have hb_notW : Sum.inl ⟨b, hbw⟩ ∉ W := fun h =>
        hbW' (Finset.mem_image.mpr ⟨Sum.inl ⟨b, hbw⟩, h, rfl⟩)
      by_cases haw : a = w
      · subst haw
        obtain ⟨i, hi⟩ := hnbr.2.2 b hab
        have hmemG : s(Sum.inr i, Sum.inl ⟨b, hbw⟩) ∈ edgeCut G W :=
          mk_mem_edgeCut hi (hTW (by simp [T])) hb_notW
        exact Finset.mem_image.mpr ⟨s(Sum.inr i, Sum.inl ⟨b, hbw⟩), hmemG, by simp [proj]⟩
      · have haW : Sum.inl ⟨a, haw⟩ ∈ W := by
          rw [Finset.mem_image] at haW'
          obtain ⟨z, hzW, hzp⟩ := haW'
          cases z with
          | inr j => exact False.elim (haw hzp.symm)
          | inl v =>
            have hv : v = ⟨a, haw⟩ := Subtype.ext hzp
            exact hv ▸ hzW
        have hmemG : s(Sum.inl ⟨a, haw⟩, Sum.inl ⟨b, hbw⟩) ∈ edgeCut G W :=
          mk_mem_edgeCut hab haW hb_notW
        exact Finset.mem_image.mpr ⟨s(Sum.inl ⟨a, haw⟩, Sum.inl ⟨b, hbw⟩), hmemG, by simp [proj]⟩
    exact le_trans h3H (le_trans (Finset.card_le_card hsurj) Finset.card_image_le)
  have hcase_one : ∀ W : Finset (SingleTruncVert V w),
      (W ∩ T).card = 1 → 3 ≤ (edgeCut G W).card := by
    intro W h1
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp h1
    have hx₀_mem : x₀ ∈ W ∩ T := hx₀.symm ▸ Finset.mem_singleton_self x₀
    have hx₀W : x₀ ∈ W := (Finset.mem_inter.mp hx₀_mem).1
    have hx₀T : x₀ ∈ T := (Finset.mem_inter.mp hx₀_mem).2
    rw [Finset.mem_image] at hx₀T
    obtain ⟨i, _, rfl⟩ := hx₀T
    have hother_notW : ∀ j : Fin 3, j ≠ i → Sum.inr j ∉ W := by
      intro j hji hjW
      have hj_mem : Sum.inr j ∈ W ∩ T := Finset.mem_inter.mpr ⟨hjW, by simp [T]⟩
      rw [hx₀, Finset.mem_singleton] at hj_mem
      exact hji (Sum.inr.inj hj_mem)
    have hu_ne : nbr i ≠ w := (hnbr.2.1 i).ne'
    let u_i : {v : V // v ≠ w} := ⟨nbr i, hu_ne⟩
    let Etri : Finset (Sym2 (SingleTruncVert V w)) :=
      (Finset.univ.erase i).image (fun j => s(Sum.inr i, Sum.inr j))
    have hEtri_sub : Etri ⊆ edgeCut G W := by
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨j, hj, rfl⟩ := he
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      exact mk_mem_edgeCut hji.symm hx₀W (hother_notW j hji)
    have hEtri_card : Etri.card = 2 := by
      rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      intro j₁ _ j₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact Sum.inr.inj h
      · exact Sum.inr.inj (h2.trans h1)
    by_cases huiW : Sum.inl u_i ∈ W
    · let W' : Finset V := (W.erase (Sum.inr i)).image proj
      have hui_W' : nbr i ∈ W' := Finset.mem_image.mpr
        ⟨Sum.inl u_i, Finset.mem_erase.mpr ⟨by simp, huiW⟩, rfl⟩
      have hw_notW' : w ∉ W' := by
        intro hw'
        rw [Finset.mem_image] at hw'
        obtain ⟨z, hz, hzp⟩ := hw'
        rw [Finset.mem_erase] at hz
        cases z with
        | inl v => exact v.2 hzp
        | inr j => exact hother_notW j (fun h => hz.1 (by rw [h])) hz.2
      have h3H := hHcut W' ⟨nbr i, hui_W'⟩ ⟨w, Finset.mem_compl.mpr hw_notW'⟩
      have hsub_ext : (edgeCut H W').erase s(nbr i, w) ⊆
          (edgeCut G W \ Etri).image (Sym2.map proj) := by
        intro e he
        rw [Finset.mem_erase, mem_edgeCut_iff] at he
        obtain ⟨hne_e, heH, a, haW', b, hbW', rfl⟩ := he
        have hab : H.Adj a b := mem_edgeFinset.mp heH
        have haw : a ≠ w := fun h => hw_notW' (h ▸ haW')
        have haW : Sum.inl ⟨a, haw⟩ ∈ W := by
          rw [Finset.mem_image] at haW'
          obtain ⟨z, hz, hzp⟩ := haW'
          rw [Finset.mem_erase] at hz
          cases z with
          | inr j => exact False.elim (haw hzp.symm)
          | inl v =>
            have hv : v = ⟨a, haw⟩ := Subtype.ext hzp
            exact hv ▸ hz.2
        by_cases hbw : b = w
        · subst hbw
          obtain ⟨j, hj⟩ := hnbr.2.2 a hab.symm
          have hji : j ≠ i := by
            intro h
            subst h
            exact hne_e (by rw [hj])
          have hmem_cut : s(Sum.inl ⟨a, haw⟩, Sum.inr j) ∈ edgeCut G W :=
            mk_mem_edgeCut hj haW (hother_notW j hji)
          have hnot_tri : s(Sum.inl ⟨a, haw⟩, Sum.inr j) ∉ Etri := by
            intro h
            rw [Finset.mem_image] at h
            obtain ⟨k, _, heq⟩ := h
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · cases h1
            · cases h2
          exact Finset.mem_image.mpr
            ⟨s(Sum.inl ⟨a, haw⟩, Sum.inr j), Finset.mem_sdiff.mpr ⟨hmem_cut, hnot_tri⟩,
              by simp [proj]⟩
        · have hb_notW : Sum.inl ⟨b, hbw⟩ ∉ W := fun h =>
            hbW' (Finset.mem_image.mpr ⟨Sum.inl ⟨b, hbw⟩, Finset.mem_erase.mpr ⟨by simp, h⟩, rfl⟩)
          have hmem_cut : s(Sum.inl ⟨a, haw⟩, Sum.inl ⟨b, hbw⟩) ∈ edgeCut G W :=
            mk_mem_edgeCut hab haW hb_notW
          have hnot_tri : s(Sum.inl ⟨a, haw⟩, Sum.inl ⟨b, hbw⟩) ∉ Etri := by
            intro h
            rw [Finset.mem_image] at h
            obtain ⟨k, _, heq⟩ := h
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · cases h1
            · cases h1
          exact Finset.mem_image.mpr
            ⟨s(Sum.inl ⟨a, haw⟩, Sum.inl ⟨b, hbw⟩), Finset.mem_sdiff.mpr ⟨hmem_cut, hnot_tri⟩,
              by simp [proj]⟩
      have hcard_ext : 2 ≤ (edgeCut G W \ Etri).card := by
        have h1' : (edgeCut H W').card - 1 ≤ ((edgeCut H W').erase s(nbr i, w)).card := by
          by_cases hm : s(nbr i, w) ∈ edgeCut H W'
          · rw [Finset.card_erase_of_mem hm]
          · rw [Finset.erase_eq_of_notMem hm]; omega
        have h2' := Finset.card_le_card hsub_ext
        have h3' := Finset.card_image_le (s := edgeCut G W \ Etri) (f := Sym2.map proj)
        omega
      have htot := Finset.card_sdiff_add_card_eq_card hEtri_sub
      omega
    · have h3rd : s(Sum.inr i, Sum.inl u_i) ∈ edgeCut G W :=
        mk_mem_edgeCut rfl hx₀W huiW
      have hnot_tri : s(Sum.inr i, Sum.inl u_i) ∉ Etri := by
        intro h
        rw [Finset.mem_image] at h
        obtain ⟨k, _, heq⟩ := h
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2'⟩ | ⟨h1', _⟩
        · simp at h2'
        · simp at h1'
      have hsub : insert s(Sum.inr i, Sum.inl u_i) Etri ⊆ edgeCut G W :=
        Finset.insert_subset h3rd hEtri_sub
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot_tri, hEtri_card] at this
      exact this
  have hle3 : U_T.card ≤ 3 := by
    rw [← hcard_T]; exact Finset.card_le_card Finset.inter_subset_right
  have h0123 : U_T.card = 0 ∨ U_T.card = 1 ∨ U_T.card = 2 ∨ U_T.card = 3 := by omega
  rcases h0123 with h0 | h1 | h2 | h3'
  · rw [← edgeCut_compl G U]
    refine hcase_all Uᶜ hUcne (by simpa using hUne) ?_
    intro x hxT
    rw [Finset.mem_compl]
    intro hxU
    have : x ∈ U_T := Finset.mem_inter.mpr ⟨hxU, hxT⟩
    rw [Finset.card_eq_zero.mp h0] at this
    exact Finset.notMem_empty x this
  · exact hcase_one U h1
  · rw [← edgeCut_compl G U]
    refine hcase_one Uᶜ ?_
    have hdisj : Disjoint (U ∩ T) (Uᶜ ∩ T) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_compl.mp (Finset.mem_inter.mp hx2).1) (Finset.mem_inter.mp hx1).1
    have hunion : (U ∩ T) ∪ (Uᶜ ∩ T) = T := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      tauto
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcard_T] at hsum
    dsimp only [U_T] at h2
    omega
  · have hTU : T ⊆ U := by
      have heq : U ∩ T = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [hcard_T]; exact h3'.symm.le)
      intro x hxT
      exact (Finset.mem_inter.mp (heq.symm ▸ hxT)).1
    exact hcase_all U hUne hUcne hTU

lemma singleTruncWith_hasProper3EdgeColoring_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (_ : IsCubic H) (w : V)
    (nbr : Fin 3 → V)
    (hnbr : Function.Injective nbr ∧ (∀ i, H.Adj w (nbr i)) ∧ ∀ u, H.Adj w u → ∃ i, nbr i = u) :
    HasProper3EdgeColoring (singleTruncWith H w nbr) ↔ HasProper3EdgeColoring H := by
  classical
  let G := singleTruncWith H w nbr
  constructor
  · rintro ⟨c, hc⟩
    have htri_opp : ∀ (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
        (hu : G.Adj (Sum.inr i) (Sum.inl ⟨nbr i, (hnbr.2.1 i).ne'⟩)),
        c.get (Sum.inr i) (Sum.inl ⟨nbr i, (hnbr.2.1 i).ne'⟩) hu =
        c.get (Sum.inr j) (Sum.inr k) hjk := by
      intro i j k hij hik hjk hu
      have h1 := hc hu (show G.Adj (Sum.inr i) (Sum.inr j) from hij) (by simp)
      have h2 := hc hu (show G.Adj (Sum.inr i) (Sum.inr k) from hik) (by simp)
      have hbd := hc (show G.Adj (Sum.inr i) (Sum.inr j) from hij)
                     (show G.Adj (Sum.inr i) (Sum.inr k) from hik)
                     (fun h => hjk (Sum.inr.inj h))
      have h3 := hc (show G.Adj (Sum.inr j) (Sum.inr i) from hij.symm)
                    (show G.Adj (Sum.inr j) (Sum.inr k) from hjk)
                    (fun h => hik (Sum.inr.inj h))
      have h4 := hc (show G.Adj (Sum.inr k) (Sum.inr i) from hik.symm)
                    (show G.Adj (Sum.inr k) (Sum.inr j) from hjk.symm)
                    (fun h => hij (Sum.inr.inj h))
      rw [EdgeLabeling.get_comm (Sum.inr i) (Sum.inr j)] at h3
      rw [EdgeLabeling.get_comm (Sum.inr i) (Sum.inr k),
        EdgeLabeling.get_comm (Sum.inr j) (Sum.inr k)] at h4
      exact fin3_unique_of_ne h1 h2 hbd h3 h4
    let f : ∀ (x y : V), H.Adj x y → Fin 3 := fun x y hxy =>
      if hx : x = w then
        let i := (hnbr.2.2 y (hx ▸ hxy)).choose
        c.get (Sum.inr i) (Sum.inl ⟨y, (hx ▸ hxy).ne'⟩) (hnbr.2.2 y (hx ▸ hxy)).choose_spec
      else if hy : y = w then
        let i := (hnbr.2.2 x (hy ▸ hxy.symm)).choose
        c.get (Sum.inr i) (Sum.inl ⟨x, (hy ▸ hxy.symm).ne'⟩)
          (hnbr.2.2 x (hy ▸ hxy.symm)).choose_spec
      else
        c.get (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩) hxy
    have hsymm : ∀ (x y : V) (hxy : H.Adj x y), f y x hxy.symm = f x y hxy := by
      intro x y hxy
      dsimp only [f]
      by_cases hx : x = w
      · have hy : y ≠ w := fun h => hxy.ne (hx.trans h.symm)
        rw [dite_eq_left hx, dite_eq_right hy, dite_eq_left hx]
      · by_cases hy : y = w
        · rw [dite_eq_left hy, dite_eq_right hx, dite_eq_left hy]
        · rw [dite_eq_right hy, dite_eq_right hx, dite_eq_right hx, dite_eq_right hy]
          exact EdgeLabeling.get_comm (C := c) (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩) _
    refine ⟨EdgeLabeling.mk f hsymm, ?_⟩
    intro u v₁ v₂ huv₁ huv₂ hne
    rw [EdgeLabeling.get_mk, EdgeLabeling.get_mk]
    dsimp only [f]
    by_cases hu : u = w
    · subst hu
      rw [dite_eq_left rfl, dite_eq_left rfl]
      set i₁ := (hnbr.2.2 v₁ huv₁).choose
      set i₂ := (hnbr.2.2 v₂ huv₂).choose
      have hi₁ : nbr i₁ = v₁ := (hnbr.2.2 v₁ huv₁).choose_spec
      have hi₂ : nbr i₂ = v₂ := (hnbr.2.2 v₂ huv₂).choose_spec
      have hi12 : i₁ ≠ i₂ := fun h => hne (by rw [← hi₁, ← hi₂, h])
      obtain ⟨k, h1k, h2k⟩ := fin3_exists_third i₁ i₂ hi12
      have hcol1 : c.get (Sum.inr i₁) (Sum.inl ⟨v₁, huv₁.ne'⟩) hi₁ =
          c.get (Sum.inr i₂) (Sum.inr k) h2k := by
        have h := htri_opp i₁ i₂ k hi12 h1k h2k rfl
        have hsub : (⟨nbr i₁, (hnbr.2.1 i₁).ne'⟩ : {v : V // v ≠ u}) = ⟨v₁, huv₁.ne'⟩ :=
          Subtype.ext hi₁
        simpa [hsub] using h
      have hcol2 : c.get (Sum.inr i₂) (Sum.inl ⟨v₂, huv₂.ne'⟩) hi₂ =
          c.get (Sum.inr i₁) (Sum.inr k) h1k := by
        have h := htri_opp i₂ i₁ k hi12.symm h2k h1k rfl
        have hsub : (⟨nbr i₂, (hnbr.2.1 i₂).ne'⟩ : {v : V // v ≠ u}) = ⟨v₂, huv₂.ne'⟩ :=
          Subtype.ext hi₂
        simpa [hsub] using h
      have hcm1 : c.get (Sum.inr i₂) (Sum.inr k) h2k = c.get (Sum.inr k) (Sum.inr i₂) h2k.symm :=
        EdgeLabeling.get_comm (C := c) (Sum.inr k) (Sum.inr i₂) h2k
      have hcm2 : c.get (Sum.inr i₁) (Sum.inr k) h1k = c.get (Sum.inr k) (Sum.inr i₁) h1k.symm :=
        EdgeLabeling.get_comm (C := c) (Sum.inr k) (Sum.inr i₁) h1k
      rw [hcol1, hcol2, hcm1, hcm2]
      exact hc (show G.Adj (Sum.inr k) (Sum.inr i₂) from h2k.symm)
               (show G.Adj (Sum.inr k) (Sum.inr i₁) from h1k.symm)
               (fun h => hi12 (Sum.inr.inj h).symm)
    · rw [dite_eq_right hu, dite_eq_right hu]
      by_cases hv₁ : v₁ = w
      · have hv₂ : v₂ ≠ w := fun h => hne (hv₁.trans h.symm)
        rw [dite_eq_left hv₁, dite_eq_right hv₂]
        have hcm := EdgeLabeling.get_comm (C := c) (Sum.inl ⟨u, hu⟩)
          (Sum.inr (hnbr.2.2 u (hv₁ ▸ huv₁.symm)).choose)
          (hnbr.2.2 u (hv₁ ▸ huv₁.symm)).choose_spec
        rw [hcm]
        exact hc (show G.Adj (Sum.inl ⟨u, hu⟩) (Sum.inr _) from (hnbr.2.2 u (hv₁ ▸ huv₁.symm)).choose_spec)
                 (show G.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v₂, hv₂⟩) from huv₂)
                 (by simp)
      · by_cases hv₂ : v₂ = w
        · rw [dite_eq_right hv₁, dite_eq_left hv₂]
          have hcm := EdgeLabeling.get_comm (C := c) (Sum.inl ⟨u, hu⟩)
            (Sum.inr (hnbr.2.2 u (hv₂ ▸ huv₂.symm)).choose)
            (hnbr.2.2 u (hv₂ ▸ huv₂.symm)).choose_spec
          rw [hcm]
          exact hc (show G.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v₁, hv₁⟩) from huv₁)
                   (show G.Adj (Sum.inl ⟨u, hu⟩) (Sum.inr _) from (hnbr.2.2 u (hv₂ ▸ huv₂.symm)).choose_spec)
                   (by simp)
        · rw [dite_eq_right hv₁, dite_eq_right hv₂]
          exact hc (show G.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v₁, hv₁⟩) from huv₁)
                   (show G.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v₂, hv₂⟩) from huv₂)
                   (fun h => hne (congrArg Subtype.val (Sum.inl.inj h)))
  · rintro ⟨c, hc⟩
    let opp : Fin 3 → Fin 3 → Fin 3 := fun i j =>
      if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2
    have hopp_comm : ∀ i j : Fin 3, opp i j = opp j i := by decide
    have hopp_ne : ∀ i j : Fin 3, i ≠ j → opp i j ≠ i ∧ opp i j ≠ j := by decide
    have hopp_inj : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → opp i j ≠ opp i k := by decide
    let f : ∀ (x y : SingleTruncVert V w), G.Adj x y → Fin 3 := fun x y hxy =>
      match x, y with
      | Sum.inl u, Sum.inl v => c.get u.1 v.1 hxy
      | Sum.inl u, Sum.inr i => c.get w u.1 (hxy ▸ hnbr.2.1 i)
      | Sum.inr i, Sum.inl u => c.get w u.1 (hxy ▸ hnbr.2.1 i)
      | Sum.inr i, Sum.inr j => c.get w (nbr (opp i j)) (hnbr.2.1 (opp i j))
    have hsymm : ∀ (x y : SingleTruncVert V w) (hxy : G.Adj x y),
        f y x hxy.symm = f x y hxy := by
      intro x y hxy
      cases x with
      | inl u =>
        cases y with
        | inl v => exact EdgeLabeling.get_comm u.1 v.1 _
        | inr i => rfl
      | inr i =>
        cases y with
        | inl u => rfl
        | inr j =>
          dsimp only [f]
          simp only [hopp_comm]
    refine ⟨EdgeLabeling.mk f hsymm, ?_⟩
    intro u v₁ v₂ huv₁ huv₂ hne
    rw [EdgeLabeling.get_mk, EdgeLabeling.get_mk]
    cases u with
    | inl u' =>
      cases v₁ with
      | inl v₁' =>
        cases v₂ with
        | inl v₂' =>
          exact hc huv₁ huv₂ (fun h => hne (congrArg Sum.inl (Subtype.ext h)))
        | inr i₂ =>
          dsimp only [f]
          rw [EdgeLabeling.get_comm u'.1 w]
          exact hc huv₁ (huv₂ ▸ hnbr.2.1 i₂).symm v₁'.2
      | inr i₁ =>
        cases v₂ with
        | inl v₂' =>
          dsimp only [f]
          rw [EdgeLabeling.get_comm u'.1 w]
          exact hc (huv₁ ▸ hnbr.2.1 i₁).symm huv₂ v₂'.2.symm
        | inr i₂ =>
          exfalso
          have h1 : nbr i₁ = u'.1 := huv₁
          have h2 : nbr i₂ = u'.1 := huv₂
          exact hne (congrArg Sum.inr (hnbr.1 (h1.trans h2.symm)))
    | inr i =>
      cases v₁ with
      | inl v₁' =>
        cases v₂ with
        | inl v₂' =>
          exfalso
          have h1 : nbr i = v₁'.1 := huv₁
          have h2 : nbr i = v₂'.1 := huv₂
          exact hne (congrArg Sum.inl (Subtype.ext (h1.symm.trans h2)))
        | inr j₂ =>
          dsimp only [f]
          have h1 : nbr i = v₁'.1 := huv₁
          have hne_opp : opp i j₂ ≠ i := (hopp_ne i j₂ huv₂).1
          have hne_nbr : v₁'.1 ≠ nbr (opp i j₂) := fun h =>
            hne_opp (hnbr.1 (h.symm.trans h1.symm))
          exact hc (huv₁ ▸ hnbr.2.1 i) (hnbr.2.1 (opp i j₂)) hne_nbr
      | inr j₁ =>
        cases v₂ with
        | inl v₂' =>
          dsimp only [f]
          have h2 : nbr i = v₂'.1 := huv₂
          have hne_opp : opp i j₁ ≠ i := (hopp_ne i j₁ huv₁).1
          have hne_nbr : nbr (opp i j₁) ≠ v₂'.1 := fun h =>
            hne_opp (hnbr.1 (h.trans h2.symm))
          exact hc (hnbr.2.1 (opp i j₁)) (huv₂ ▸ hnbr.2.1 i) hne_nbr
        | inr j₂ =>
          dsimp only [f]
          have hj12 : j₁ ≠ j₂ := fun h => hne (congrArg Sum.inr h)
          have hopp_d := hopp_inj i j₁ j₂ huv₁ huv₂ hj12
          exact hc (hnbr.2.1 (opp i j₁)) (hnbr.2.1 (opp i j₂)) (hnbr.1.ne hopp_d)

/-- Vertex type for partial truncation `Tr_S(H)`: each `v ∈ S` expands to `Fin 3`,
each `v ∉ S` remains `Unit`. -/
abbrev TruncVert {V : Type*} [DecidableEq V] (S : Finset V) :=
  (v : V) × (if v ∈ S then Fin 3 else Unit)

instance instFintypeTruncFiber {V : Type*} [DecidableEq V] (S : Finset V) (v : V) :
    Fintype (if v ∈ S then Fin 3 else Unit) :=
  dite (v ∈ S) (fun h => (ite_eq_left h) ▸ (inferInstance : Fintype (Fin 3)))
    (fun h => (ite_eq_right h) ▸ (inferInstance : Fintype Unit))

instance instDecidableEqTruncFiber {V : Type*} [DecidableEq V] (S : Finset V) (v : V) :
    DecidableEq (if v ∈ S then Fin 3 else Unit) :=
  dite (v ∈ S) (fun h => (ite_eq_left h) ▸ (inferInstance : DecidableEq (Fin 3)))
    (fun h => (ite_eq_right h) ▸ (inferInstance : DecidableEq Unit))

lemma card_truncVert {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card (TruncVert S) = Fintype.card V + 2 * S.card := by
  rw [Fintype.card_sigma]
  have hterm : ∀ v : V, Fintype.card (if v ∈ S then Fin 3 else Unit) =
      1 + (if v ∈ S then 2 else 0) := by
    intro v
    by_cases hv : v ∈ S <;> simp [hv]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Whether a vertex `x : TruncVert S` matches a cross-fiber target vertex `target : V`. -/
noncomputable def slotMatches {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (S : Finset V) (x : TruncVert S) (target : V) : Prop :=
  if h : x.1 ∈ S then
    cubicNbrEquiv H x.1 (cast (ite_eq_left h) x.2) = target
  else
    True

/-- Partial truncation `Tr_S(H)` of a simple graph `H` at vertex subset `S`. -/
noncomputable def partialTrunc {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (S : Finset V) : SimpleGraph (TruncVert S) where
  Adj x y :=
    (x.1 = y.1 ∧ x ≠ y) ∨
    (x.1 ≠ y.1 ∧ H.Adj x.1 y.1 ∧ slotMatches H S x y.1 ∧ slotMatches H S y x.1)
  symm := ⟨fun _ _ h => Or.elim h
    (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩)
    (fun ⟨h1, h2, h3, h4⟩ => Or.inr ⟨h1.symm, h2.symm, h4, h3⟩)⟩
  loopless := ⟨fun _ h => Or.elim h
    (fun ⟨_, h2⟩ => h2 rfl)
    (fun ⟨h1, _⟩ => h1 rfl)⟩

/-- Helper constructing the `Fin 3` slot inside `TruncVert S` when `v ∈ S`. -/
def mkTruncIn {V : Type*} [DecidableEq V] {S : Finset V} (v : V) (hv : v ∈ S) (i : Fin 3) :
    TruncVert S :=
  ⟨v, cast (ite_eq_left hv).symm i⟩

/-- Helper constructing the `Unit` slot inside `TruncVert S` when `v ∉ S`. -/
def mkTruncOut {V : Type*} [DecidableEq V] {S : Finset V} (v : V) (hv : v ∉ S) :
    TruncVert S :=
  ⟨v, cast (ite_eq_right hv).symm ()⟩

lemma slotMatches_mkTruncIn {V : Type*} [DecidableEq V] {H : SimpleGraph V} {S : Finset V}
    {v : V} (hv : v ∈ S) (i : Fin 3) (target : V) :
    slotMatches H S (mkTruncIn v hv i) target ↔ cubicNbrEquiv H v i = target := by
  dsimp only [slotMatches, mkTruncIn]
  rw [dite_eq_left hv, cast_cast, cast_eq]

lemma slotMatches_mkTruncOut {V : Type*} [DecidableEq V] {H : SimpleGraph V} {S : Finset V}
    {v : V} (hv : v ∉ S) (target : V) :
    slotMatches H S (mkTruncOut v hv) target := by
  simp [slotMatches, mkTruncOut, hv]

lemma truncVert_eq_mkTruncOut {V : Type*} [DecidableEq V] {S : Finset V}
    (x : TruncVert S) (hx : x.1 ∉ S) : x = mkTruncOut x.1 hx := by
  rcases x with ⟨v, a⟩
  dsimp at hx ⊢
  refine Sigma.ext rfl ?_
  have htype : (if v ∈ S then Fin 3 else Unit) = Unit := ite_eq_right hx
  have hsub : ∀ (T : Type) (h : T = Unit) (a b : T), a = b := by rintro _ rfl ⟨⟩ ⟨⟩; rfl
  exact heq_of_eq (hsub _ htype a _)

lemma truncVert_eq_mkTruncIn {V : Type*} [DecidableEq V] {S : Finset V}
    (x : TruncVert S) (hx : x.1 ∈ S) :
    x = mkTruncIn x.1 hx (cast (ite_eq_left hx) x.2) := by
  rcases x with ⟨v, a⟩
  refine Sigma.ext rfl ?_
  dsimp only [mkTruncIn]
  rw [cast_cast, cast_eq]

/-- `partialTrunc H ∅` is canonically isomorphic to `H`. -/
noncomputable def partialTruncEmptyIso {V : Type*} [DecidableEq V] (H : SimpleGraph V) :
    partialTrunc H ∅ ≃g H where
  toFun x := x.1
  invFun v := mkTruncOut v (Finset.notMem_empty v)
  left_inv := fun x => (truncVert_eq_mkTruncOut x (Finset.notMem_empty x.1)).symm
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    change H.Adj x.1 y.1 ↔ (partialTrunc H ∅).Adj x y
    constructor
    · intro h
      refine Or.inr ⟨h.ne, h, ?_, ?_⟩ <;> simp [slotMatches]
    · rintro (⟨h1, h2⟩ | ⟨_, h2, _, _⟩)
      · exfalso
        apply h2
        rw [truncVert_eq_mkTruncOut x (Finset.notMem_empty x.1),
          truncVert_eq_mkTruncOut y (Finset.notMem_empty y.1)]
        rcases x with ⟨vx, _⟩; rcases y with ⟨vy, _⟩; dsimp at h1; subst h1; rfl
      · exact h2

lemma truncType_insert_ne {V : Type*} [DecidableEq V] {S : Finset V} {v w : V} (h : v ≠ w) :
    (if v ∈ S then Fin 3 else Unit) = (if v ∈ insert w S then Fin 3 else Unit) := by
  simp [Finset.mem_insert, h]

/-- Inserting `w ∉ S` into `partialTrunc H S` is isomorphic to a single-vertex truncation of
`partialTrunc H S` at the untouched vertex `mkTruncOut w hw`. -/
noncomputable def partialTruncInsertIso {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcub : IsCubic H)
    (S : Finset V) (w : V) (hw : w ∉ S) :
    singleTrunc (partialTrunc H S) (mkTruncOut w hw) ≃g partialTrunc H (insert w S) :=
  let w₀ : TruncVert S := mkTruncOut w hw
  have hwb := cubicNbrEquiv_bijective hcub w
  let liftNbr : ∀ (u : V), H.Adj w u → TruncVert S := fun u hu =>
    if huS : u ∈ S then
      mkTruncIn u huS ((cubicNbrEquiv_bijective hcub u).2.2 w hu.symm).choose
    else
      mkTruncOut u huS
  have hlift_fst : ∀ u hu, (liftNbr u hu).1 = u := by
    intro u hu; dsimp only [liftNbr]; split_ifs <;> rfl
  have hlift_match : ∀ u hu, slotMatches H S (liftNbr u hu) w := by
    intro u hu
    dsimp only [liftNbr]
    by_cases huS : u ∈ S
    · rw [dite_eq_left huS, slotMatches_mkTruncIn]
      exact ((cubicNbrEquiv_bijective hcub u).2.2 w hu.symm).choose_spec.1
    · rw [dite_eq_right huS]
      exact slotMatches_mkTruncOut huS w
  have hlift_congr : ∀ {u₁ u₂ : V} (h : u₁ = u₂) (h₁ : H.Adj w u₁) (h₂ : H.Adj w u₂),
      liftNbr u₁ h₁ = liftNbr u₂ h₂ := by
    intro u₁ u₂ h h₁ h₂; subst h; rfl
  have hlift_uniq : ∀ (y : TruncVert S), (partialTrunc H S).Adj w₀ y →
      ∃ hu : H.Adj w y.1, y = liftNbr y.1 hu := by
    intro y hy
    rcases hy with ⟨h1, h2⟩ | ⟨_, h2, _, h4⟩
    · exfalso
      apply h2
      rcases y with ⟨vy, ay⟩
      dsimp [w₀, mkTruncOut] at h1 ⊢
      cases h1
      exact (truncVert_eq_mkTruncOut ⟨w, ay⟩ hw).symm
    · refine ⟨h2, ?_⟩
      dsimp only [liftNbr]
      by_cases hyS : y.1 ∈ S
      · rw [dite_eq_left hyS]
        have hspec := ((cubicNbrEquiv_bijective hcub y.1).2.2 w h2.symm).choose_spec
        have hcast : cubicNbrEquiv H y.1 (cast (ite_eq_left hyS) y.2) = w := by
          dsimp only [w₀, mkTruncOut] at h4
          simpa [slotMatches, hyS] using h4
        have hi : cast (ite_eq_left hyS) y.2 =
            ((cubicNbrEquiv_bijective hcub y.1).2.2 w h2.symm).choose :=
          hspec.2 _ hcast
        rw [← hi]
        exact truncVert_eq_mkTruncIn y hyS
      · rw [dite_eq_right hyS]
        exact truncVert_eq_mkTruncOut y hyS
  let nbrS : Fin 3 → TruncVert S := fun i => liftNbr (cubicNbrEquiv H w i) (hwb.2.1 i)
  have hnbrS : Function.Injective nbrS ∧ (∀ i, (partialTrunc H S).Adj w₀ (nbrS i)) ∧
      ∀ y, (partialTrunc H S).Adj w₀ y → ∃ i, nbrS i = y := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      have hfst := congrArg (fun x : TruncVert S => x.1) hij
      dsimp only [nbrS] at hfst
      rw [hlift_fst _ (hwb.2.1 i), hlift_fst _ (hwb.2.1 j)] at hfst
      exact hwb.1 hfst
    · intro i
      refine Or.inr ⟨?_, ?_, ?_, ?_⟩
      · change w ≠ (nbrS i).1; dsimp only [nbrS]; rw [hlift_fst _ (hwb.2.1 i)]; exact (hwb.2.1 i).ne
      · change H.Adj w (nbrS i).1; dsimp only [nbrS]; rw [hlift_fst _ (hwb.2.1 i)]; exact hwb.2.1 i
      · exact slotMatches_mkTruncOut hw _
      · change slotMatches H S (nbrS i) w; exact hlift_match _ (hwb.2.1 i)
    · intro y hy
      obtain ⟨hu, hy_eq⟩ := hlift_uniq y hy
      obtain ⟨i, hi, _⟩ := hwb.2.2 y.1 hu
      refine ⟨i, ?_⟩
      dsimp only [nbrS]
      rw [hy_eq]
      exact hlift_congr hi (hwb.2.1 i) hu
  have hcanon := cubicNbrEquiv_bijective_of_exists ⟨nbrS, hnbrS⟩
  let iso1 : singleTrunc (partialTrunc H S) w₀ ≃g singleTruncWith (partialTrunc H S) w₀ nbrS :=
    singleTruncWith_iso_of_bijective hcanon hnbrS
  have hne_fst : ∀ x : TruncVert S, x ≠ w₀ → x.1 ≠ w := by
    intro x hxw heq
    apply hxw
    rcases x with ⟨vx, ax⟩
    dsimp at heq
    cases heq
    exact truncVert_eq_mkTruncOut ⟨w, ax⟩ hw
  let toIns : SingleTruncVert (TruncVert S) w₀ → TruncVert (insert w S) := fun z =>
    match z with
    | Sum.inl ⟨x, hxw⟩ => ⟨x.1, cast (truncType_insert_ne (hne_fst x hxw)) x.2⟩
    | Sum.inr i => mkTruncIn w (Finset.mem_insert_self w S) i
  let ofIns : TruncVert (insert w S) → SingleTruncVert (TruncVert S) w₀ := fun y =>
    if hyw : y.1 = w then
      Sum.inr (cast (by rw [ite_eq_left (by rw [hyw]; exact Finset.mem_insert_self w S)]) y.2)
    else
      Sum.inl ⟨⟨y.1, cast (truncType_insert_ne hyw).symm y.2⟩,
        fun h => hyw (congrArg Sigma.fst h)⟩
  have hslot_ne : ∀ (x : TruncVert S) (hxw : x ≠ w₀) (target : V),
      slotMatches H (insert w S) ⟨x.1, cast (truncType_insert_ne (hne_fst x hxw)) x.2⟩ target ↔
      slotMatches H S x target := by
    intro x hxw target
    have hne := hne_fst x hxw
    have hmem : x.1 ∈ insert w S ↔ x.1 ∈ S := by simp [Finset.mem_insert, hne]
    simp only [slotMatches]
    by_cases hxS : x.1 ∈ S
    · have hxI : x.1 ∈ insert w S := hmem.mpr hxS
      rw [dite_eq_left hxI, dite_eq_left hxS, cast_cast]
    · have hxI : x.1 ∉ insert w S := fun h => hxS (hmem.mp h)
      rw [dite_eq_right hxI, dite_eq_right hxS]
  let iso2 : singleTruncWith (partialTrunc H S) w₀ nbrS ≃g partialTrunc H (insert w S) :=
    { toFun := toIns
      invFun := ofIns
      left_inv := by
        intro z
        cases z with
        | inl u =>
          rcases u with ⟨⟨vx, ax⟩, hxw⟩
          have hne := hne_fst ⟨vx, ax⟩ hxw
          dsimp only [toIns, ofIns]
          rw [dite_eq_right hne]
          congr 1
          apply Subtype.ext
          refine Sigma.ext rfl ?_
          simp
        | inr i =>
          dsimp only [toIns, ofIns, mkTruncIn]
          rw [dite_eq_left rfl]
          simp
      right_inv := by
        rintro ⟨vy, ay⟩
        dsimp only [toIns, ofIns]
        by_cases hyw : vy = w
        · subst hyw
          rw [dite_eq_left rfl]
          dsimp only [mkTruncIn]
          refine Sigma.ext rfl ?_
          simp
        · rw [dite_eq_right hyw]
          refine Sigma.ext rfl ?_
          simp
      map_rel_iff' := by
        intro z₁ z₂
        cases z₁ with
        | inl u₁ =>
          rcases u₁ with ⟨x₁, hx₁⟩
          cases z₂ with
          | inl u₂ =>
            rcases u₂ with ⟨x₂, hx₂⟩
            change ((x₁.1 = x₂.1 ∧
                (⟨x₁.1, cast (truncType_insert_ne (hne_fst x₁ hx₁)) x₁.2⟩ :
                  TruncVert (insert w S)) ≠
                ⟨x₂.1, cast (truncType_insert_ne (hne_fst x₂ hx₂)) x₂.2⟩) ∨
              (x₁.1 ≠ x₂.1 ∧ H.Adj x₁.1 x₂.1 ∧
                slotMatches H (insert w S)
                  ⟨x₁.1, cast (truncType_insert_ne (hne_fst x₁ hx₁)) x₁.2⟩ x₂.1 ∧
                slotMatches H (insert w S)
                  ⟨x₂.1, cast (truncType_insert_ne (hne_fst x₂ hx₂)) x₂.2⟩ x₁.1)) ↔
              ((x₁.1 = x₂.1 ∧ x₁ ≠ x₂) ∨
                (x₁.1 ≠ x₂.1 ∧ H.Adj x₁.1 x₂.1 ∧ slotMatches H S x₁ x₂.1 ∧ slotMatches H S x₂ x₁.1))
            have hne_eq :
                (⟨x₁.1, cast (truncType_insert_ne (hne_fst x₁ hx₁)) x₁.2⟩ :
                  TruncVert (insert w S)) ≠
                ⟨x₂.1, cast (truncType_insert_ne (hne_fst x₂ hx₂)) x₂.2⟩ ↔ x₁ ≠ x₂ := by
              constructor
              · intro h heq; apply h; subst heq; rfl
              · intro h heq; apply h
                have hfst : x₁.1 = x₂.1 := congrArg (fun x : TruncVert (insert w S) => x.1) heq
                rcases x₁ with ⟨v₁, a₁⟩
                rcases x₂ with ⟨v₂, a₂⟩
                dsimp at hfst heq
                subst hfst
                refine Sigma.ext rfl ?_
                have hsnd := eq_of_heq (Sigma.mk.inj heq).2
                have hcast := congrArg (cast (truncType_insert_ne (hne_fst ⟨v₁, a₁⟩ hx₁)).symm) hsnd
                simpa using hcast
            rw [hne_eq, hslot_ne x₁ hx₁ x₂.1, hslot_ne x₂ hx₂ x₁.1]
          | inr j =>
            have hfst_ne : x₁.1 ≠ w := hne_fst x₁ hx₁
            have hslot_j := slotMatches_mkTruncIn (H := H) (S := insert w S)
              (Finset.mem_insert_self w S) j x₁.1
            have hslot_x := hslot_ne x₁ hx₁ w
            change ((x₁.1 = w ∧ _) ∨ (x₁.1 ≠ w ∧ H.Adj x₁.1 w ∧
              slotMatches H (insert w S) ⟨x₁.1, cast (truncType_insert_ne hfst_ne) x₁.2⟩ w ∧
              slotMatches H (insert w S) (mkTruncIn w (Finset.mem_insert_self w S) j) x₁.1)) ↔
              nbrS j = x₁
            rw [hslot_x, hslot_j]
            constructor
            · rintro (⟨h1, _⟩ | ⟨_, hadj, hsm, hcub_eq⟩)
              · exact False.elim (hfst_ne h1)
              · have hadj_S : (partialTrunc H S).Adj w₀ x₁ :=
                  Or.inr ⟨hfst_ne.symm, hadj.symm, slotMatches_mkTruncOut hw x₁.1, hsm⟩
                obtain ⟨hu, hx_eq⟩ := hlift_uniq x₁ hadj_S
                dsimp only [nbrS]
                rw [hx_eq]
                exact hlift_congr hcub_eq (hwb.2.1 j) hu
            · intro h
              subst h
              refine Or.inr ⟨hfst_ne, ?_, hlift_match _ (hwb.2.1 j), ?_⟩
              · dsimp only [nbrS]; rw [hlift_fst _ (hwb.2.1 j)]; exact (hwb.2.1 j).symm
              · dsimp only [nbrS]; rw [hlift_fst _ (hwb.2.1 j)]
        | inr i =>
          cases z₂ with
          | inl u₂ =>
            rcases u₂ with ⟨x₂, hx₂⟩
            have hfst_ne : w ≠ x₂.1 := (hne_fst x₂ hx₂).symm
            have hslot_i := slotMatches_mkTruncIn (H := H) (S := insert w S)
              (Finset.mem_insert_self w S) i x₂.1
            have hslot_x := hslot_ne x₂ hx₂ w
            change ((w = x₂.1 ∧ _) ∨ (w ≠ x₂.1 ∧ H.Adj w x₂.1 ∧
              slotMatches H (insert w S) (mkTruncIn w (Finset.mem_insert_self w S) i) x₂.1 ∧
              slotMatches H (insert w S) ⟨x₂.1, cast (truncType_insert_ne (hne_fst x₂ hx₂)) x₂.2⟩ w)) ↔
              nbrS i = x₂
            rw [hslot_x, hslot_i]
            constructor
            · rintro (⟨h1, _⟩ | ⟨_, hadj, hcub_eq, hsm⟩)
              · exact False.elim (hfst_ne h1)
              · have hadj_S : (partialTrunc H S).Adj w₀ x₂ :=
                  Or.inr ⟨hfst_ne, hadj, slotMatches_mkTruncOut hw x₂.1, hsm⟩
                obtain ⟨hu, hx_eq⟩ := hlift_uniq x₂ hadj_S
                dsimp only [nbrS]
                rw [hx_eq]
                exact hlift_congr hcub_eq (hwb.2.1 i) hu
            · intro h
              subst h
              refine Or.inr ⟨hfst_ne, ?_, ?_, hlift_match _ (hwb.2.1 i)⟩
              · dsimp only [nbrS]; rw [hlift_fst _ (hwb.2.1 i)]; exact hwb.2.1 i
              · dsimp only [nbrS]; rw [hlift_fst _ (hwb.2.1 i)]
          | inr j =>
            change ((w = w ∧ mkTruncIn w (Finset.mem_insert_self w S) i ≠
                mkTruncIn w (Finset.mem_insert_self w S) j) ∨ (w ≠ w ∧ _)) ↔ i ≠ j
            constructor
            · rintro (⟨_, h⟩ | ⟨h, _⟩)
              · intro hij; apply h; subst hij; rfl
              · exact False.elim (h rfl)
            · intro hij
              refine Or.inl ⟨rfl, fun h => hij ?_⟩
              have hsnd := eq_of_heq (Sigma.mk.inj h).2
              simpa [mkTruncIn] using congrArg (cast (ite_eq_left (Finset.mem_insert_self w S))) hsnd
    }
  iso1.trans iso2

lemma partialTruncInsertIso_inl_fst {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcub : IsCubic H)
    (S : Finset V) (w : V) (hw : w ∉ S)
    (x : {u : TruncVert S // u ≠ mkTruncOut w hw}) :
    (partialTruncInsertIso H hcub S w hw (Sum.inl x)).1 = x.1.1 := by
  rfl

lemma partialTruncInsertIso_inr_fst {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcub : IsCubic H)
    (S : Finset V) (w : V) (hw : w ∉ S) (i : Fin 3) :
    (partialTruncInsertIso H hcub S w hw (Sum.inr i)).1 = w := by
  rfl

/-! ### Lemma 2: Structural Properties of Partial Truncation -/

lemma partialTrunc_isCubic {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcub : IsCubic H) (S : Finset V) :
    haveI := Classical.decRel (partialTrunc H S).Adj
    IsCubic (partialTrunc H S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h := (isCubic_iso_iff (partialTruncEmptyIso H)).mpr hcub
    exact (isCubic_iff_dec _ _ _).mp h
  | insert w S hw ih =>
    have hiso := partialTruncInsertIso H hcub S w hw
    have hwb := cubicNbrEquiv_bijective ih (mkTruncOut w hw)
    have hsing : IsCubic (singleTrunc (partialTrunc H S) (mkTruncOut w hw)) :=
      singleTruncWith_isCubic ih (mkTruncOut w hw) _ ⟨hwb.1, hwb.2.1, fun u hu => (hwb.2.2 u hu).exists⟩
    exact (isCubic_iso_iff hiso).mp hsing

/-- Lemma 2: Partial truncation `Tr_S(H)` of a simple cubic graph `H` preserves simplicity,
cubicity, 3-connectivity, and 3-edge-colorability, increases order by `2|S|`, and yields a
triangle-covering graph whenever `S` is a vertex cover (with exact converse when `H` is
triangle-free). -/
theorem lemma2_partialTrunc_props {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcub : IsCubic H) (S : Finset V) :
    let G := partialTrunc H S
    Fintype.card (TruncVert S) = Fintype.card V + 2 * S.card ∧
    (haveI := Classical.decRel G.Adj; IsCubic G) ∧
    (Is3Connected H → Is3Connected G) ∧
    (HasProper3EdgeColoring G ↔ HasProper3EdgeColoring H) ∧
    (H.IsVertexCover (S : Set V) → IsTriangleCovering G) ∧
    (H.CliqueFree 3 → IsTriangleCovering G → H.IsVertexCover (S : Set V)) := by
  classical
  refine ⟨card_truncVert S, partialTrunc_isCubic H hcub S, ?_, ?_, ?_, ?_⟩
  · intro h3
    induction S using Finset.induction_on with
    | empty => exact (is3Connected_iso_iff (partialTruncEmptyIso H)).mpr h3
    | insert w S hw ih =>
      have hScub : IsCubic (partialTrunc H S) := partialTrunc_isCubic H hcub S
      have hwb := cubicNbrEquiv_bijective hScub (mkTruncOut w hw)
      have hsing := singleTruncWith_is3Connected hScub ih (mkTruncOut w hw) _
        ⟨hwb.1, hwb.2.1, fun u hu => (hwb.2.2 u hu).exists⟩
      exact (is3Connected_iso_iff (partialTruncInsertIso H hcub S w hw)).mp hsing
  · induction S using Finset.induction_on with
    | empty => exact hasProper3EdgeColoring_iso_iff (partialTruncEmptyIso H)
    | insert w S hw ih =>
      have hScub : IsCubic (partialTrunc H S) := partialTrunc_isCubic H hcub S
      have hwb := cubicNbrEquiv_bijective hScub (mkTruncOut w hw)
      have hsing := singleTruncWith_hasProper3EdgeColoring_iff hScub (mkTruncOut w hw) _
        ⟨hwb.1, hwb.2.1, fun u hu => (hwb.2.2 u hu).exists⟩
      exact (hasProper3EdgeColoring_iso_iff (partialTruncInsertIso H hcub S w hw)).symm.trans
        (hsing.trans ih)
  · intro hvc
    have hex_pair : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
    have htri_in : ∀ x : TruncVert S, x.1 ∈ S → InTriangle (partialTrunc H S) x := by
      intro x hxS
      let i : Fin 3 := cast (ite_eq_left hxS) x.2
      obtain ⟨j, k, hij, hik, hjk⟩ := hex_pair i
      have hxi : x = mkTruncIn x.1 hxS i := truncVert_eq_mkTruncIn x hxS
      have hne_mk : ∀ {a b : Fin 3}, a ≠ b → mkTruncIn x.1 hxS a ≠ mkTruncIn x.1 hxS b := by
        intro a b hab h
        apply hab
        have hsnd := eq_of_heq (Sigma.mk.inj h).2
        simpa [mkTruncIn] using congrArg (cast (ite_eq_left hxS)) hsnd
      refine ⟨mkTruncIn x.1 hxS j, mkTruncIn x.1 hxS k, ?_, ?_, ?_⟩
      · exact Or.inl ⟨rfl, fun h => hne_mk hij (hxi.symm.trans h)⟩
      · exact Or.inl ⟨rfl, fun h => hne_mk hik (hxi.symm.trans h)⟩
      · exact Or.inl ⟨rfl, hne_mk hjk⟩
    intro x y hxy
    rcases hxy with ⟨h1, h2⟩ | ⟨_, h2, _, _⟩
    · have hxS : x.1 ∈ S := by
        by_contra hxnot
        have hx := truncVert_eq_mkTruncOut x hxnot
        have hy := truncVert_eq_mkTruncOut y (h1 ▸ hxnot)
        apply h2
        rw [hx, hy]
        rcases x with ⟨vx, _⟩; rcases y with ⟨vy, _⟩; dsimp at h1; subst h1; rfl
      exact Or.inl (htri_in x hxS)
    · rcases hvc h2 with hxS | hyS
      · exact Or.inl (htri_in x hxS)
      · exact Or.inr (htri_in y hyS)
  · intro hcf htc u v huv
    by_contra hnot
    push Not at hnot
    obtain ⟨hu, hv⟩ := hnot
    let u₀ : TruncVert S := mkTruncOut u hu
    let v₀ : TruncVert S := mkTruncOut v hv
    have hadj : (partialTrunc H S).Adj u₀ v₀ :=
      Or.inr ⟨huv.ne, huv, slotMatches_mkTruncOut hu v, slotMatches_mkTruncOut hv u⟩
    have hno_tri : ∀ (z : V) (hz : z ∉ S), ¬ InTriangle (partialTrunc H S) (mkTruncOut z hz) := by
      intro z hz ⟨a, b, hza, hzb, hab⟩
      have ha_ne : a.1 ≠ z := by
        intro heq
        rcases hza with ⟨_, hne⟩ | ⟨h1, _⟩
        · apply hne
          rw [truncVert_eq_mkTruncOut a (heq ▸ hz)]
          rcases a with ⟨va, _⟩; dsimp at heq; subst heq; rfl
        · exact h1 heq.symm
      have hb_ne : b.1 ≠ z := by
        intro heq
        rcases hzb with ⟨_, hne⟩ | ⟨h1, _⟩
        · apply hne
          rw [truncVert_eq_mkTruncOut b (heq ▸ hz)]
          rcases b with ⟨vb, _⟩; dsimp at heq; subst heq; rfl
        · exact h1 heq.symm
      have hza_H : H.Adj z a.1 ∧ slotMatches H S a z := by
        rcases hza with ⟨h1, _⟩ | ⟨_, h2, _, h4⟩
        · exact False.elim (ha_ne h1.symm)
        · exact ⟨h2, h4⟩
      have hzb_H : H.Adj z b.1 ∧ slotMatches H S b z := by
        rcases hzb with ⟨h1, _⟩ | ⟨_, h2, _, h4⟩
        · exact False.elim (hb_ne h1.symm)
        · exact ⟨h2, h4⟩
      have hab_fst : a.1 ≠ b.1 := by
        intro heq
        rcases hab with ⟨_, hne⟩ | ⟨h1, _⟩
        · by_cases haS : a.1 ∈ S
          · have hbS : b.1 ∈ S := heq ▸ haS
            have ha_m : cubicNbrEquiv H a.1 (cast (ite_eq_left haS) a.2) = z := by
              simpa [slotMatches, haS] using hza_H.2
            have hb_m : cubicNbrEquiv H b.1 (cast (ite_eq_left hbS) b.2) = z := by
              simpa [slotMatches, hbS] using hzb_H.2
            rcases a with ⟨va, aa⟩
            rcases b with ⟨vb, ab⟩
            dsimp at heq haS hbS ha_m hb_m
            subst heq
            have hidx := (cubicNbrEquiv_bijective hcub va).1 (ha_m.trans hb_m.symm)
            apply hne
            refine Sigma.ext rfl ?_
            have htype : (if va ∈ S then Fin 3 else Unit) = Fin 3 := ite_eq_left haS
            have hcast : aa = ab := by
              have h1 := congrArg (cast htype.symm) hidx
              simpa using h1
            exact heq_of_eq hcast
          · apply hne
            rw [truncVert_eq_mkTruncOut a haS, truncVert_eq_mkTruncOut b (heq ▸ haS)]
            rcases a with ⟨va, _⟩; rcases b with ⟨vb, _⟩; dsimp at heq; subst heq; rfl
        · exact h1 heq
      have hab_H : H.Adj a.1 b.1 := by
        rcases hab with ⟨h1, _⟩ | ⟨_, h2, _, _⟩
        · exact False.elim (hab_fst h1)
        · exact h2
      have hcl : H.IsNClique 3 {z, a.1, b.1} := by
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact False.elim (hxy rfl)
          · exact hza_H.1
          · exact hzb_H.1
          · exact hza_H.1.symm
          · exact False.elim (hxy rfl)
          · exact hab_H
          · exact hzb_H.1.symm
          · exact hab_H.symm
          · exact False.elim (hxy rfl)
        · rw [Finset.card_insert_of_notMem (by simp [ha_ne.symm, hb_ne.symm]),
            Finset.card_pair hab_fst]
      exact hcf {z, a.1, b.1} hcl
    rcases htc hadj with htu | htv
    · exact hno_tri u hu htu
    · exact hno_tri v hv htv

/-! ### Lemma 3: Off-Center Truncation Lifting Lemma -/

/-- Lemma 3 (Off-Center MED Lifting): If `(G₁, G₂, G₃)` is a MED decomposition of a cubic graph `H`
and `w` is not a double-star center (`G₃.degree w ≠ 3`), then `singleTrunc H w` admits a MED
decomposition whose double-star center set on `{v // v ≠ w}` is unchanged. -/
theorem lemma3_off_center_lifting {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcub : IsCubic H)
    (G₁ G₂ G₃ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₃.Adj]
    (hmed : IsMEDDecomp H G₁ G₂ G₃) (w : V) (hw : G₃.degree w ≠ 3) :
    ∃ G₁' G₂' G₃',
      haveI := Classical.decRel G₁'.Adj
      haveI := Classical.decRel G₃'.Adj
      IsMEDDecomp (singleTrunc H w) G₁' G₂' G₃' ∧
      ∀ v : V, (hvw : v ≠ w) → G₃'.degree (Sum.inl ⟨v, hvw⟩) = 3 ↔ G₃.degree v = 3 := by
  classical
  rcases hmed with ⟨hsup, h12, h13, h23, hM, hE, hD⟩
  have hcases := med_degree_cases hcub ⟨hsup, h12, h13, h23, hM, hE, hD⟩ w
  have hdeg2w : G₂.degree w = 2 := by
    rcases hcases with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> omega
  have hdeg13w : (G₁.degree w = 1 ∧ G₃.degree w = 0) ∨ (G₁.degree w = 0 ∧ G₃.degree w = 1) := by
    rcases hcases with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ | ⟨_, _, h3⟩
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨h1, h3⟩
    · exact False.elim (hw h3)
  have h2card : (G₂.neighborFinset w).card = 2 := by rw [card_neighborFinset_eq_degree, hdeg2w]
  obtain ⟨z₁, z₂, hz12, hG2_fin⟩ := Finset.card_eq_two.mp h2card
  have hz1_G2 : G₂.Adj w z₁ := (mem_neighborFinset G₂ w z₁).mp (hG2_fin ▸ by simp)
  have hz2_G2 : G₂.Adj w z₂ := (mem_neighborFinset G₂ w z₂).mp (hG2_fin ▸ by simp)
  have h13card : ((G₁ ⊔ G₃).neighborFinset w).card = 1 := by
    rw [card_neighborFinset_eq_degree, degree_sup_of_disjoint h13 w]
    rcases hdeg13w with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> omega
  obtain ⟨z₀, hG13_fin⟩ := Finset.card_eq_one.mp h13card
  have hz0_13 : G₁.Adj w z₀ ∨ G₃.Adj w z₀ :=
    (mem_neighborFinset (G₁ ⊔ G₃) w z₀).mp (hG13_fin ▸ by simp)
  have hG1_le : G₁ ≤ H := (le_sup_left.trans le_sup_left).trans hsup.le
  have hG2_le : G₂ ≤ H := (le_sup_right.trans le_sup_left).trans hsup.le
  have hG3_le : G₃ ≤ H := le_sup_right.trans hsup.le
  have hz0_H : H.Adj w z₀ := hz0_13.elim (fun h => hG1_le h) (fun h => hG3_le h)
  have hz1_H : H.Adj w z₁ := hG2_le hz1_G2
  have hz2_H : H.Adj w z₂ := hG2_le hz2_G2
  have hz01 : z₀ ≠ z₁ := by
    intro h; subst h
    rcases hz0_13 with h1 | h3
    · exact SimpleGraph.disjoint_left.mp h12 w z₀ h1 hz1_G2
    · exact SimpleGraph.disjoint_left.mp h23 w z₀ hz1_G2 h3
  have hz02 : z₀ ≠ z₂ := by
    intro h; subst h
    rcases hz0_13 with h1 | h3
    · exact SimpleGraph.disjoint_left.mp h12 w z₀ h1 hz2_G2
    · exact SimpleGraph.disjoint_left.mp h23 w z₀ hz2_G2 h3
  let nbr : Fin 3 → V := fun i => match i with | 0 => z₀ | 1 => z₁ | 2 => z₂
  have hnbr : Function.Injective nbr ∧ (∀ i, H.Adj w (nbr i)) ∧ ∀ u, H.Adj w u → ∃ i, nbr i = u := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [nbr] at hij
      · rfl
      · exact False.elim (hz01 hij)
      · exact False.elim (hz02 hij)
      · exact False.elim (hz01 hij.symm)
      · rfl
      · exact False.elim (hz12 hij)
      · exact False.elim (hz02 hij.symm)
      · exact False.elim (hz12 hij.symm)
      · rfl
    · intro i; fin_cases i <;> dsimp [nbr]
      · exact hz0_H
      · exact hz1_H
      · exact hz2_H
    · intro u hu
      rw [← hsup] at hu
      rcases hu with (h1 | h2) | h3
      · have hu13 : u ∈ (G₁ ⊔ G₃).neighborFinset w :=
          (mem_neighborFinset (G₁ ⊔ G₃) w u).mpr (Or.inl h1)
        rw [hG13_fin, Finset.mem_singleton] at hu13
        exact ⟨0, hu13.symm⟩
      · have hu2 : u ∈ G₂.neighborFinset w := (mem_neighborFinset G₂ w u).mpr h2
        rw [hG2_fin, Finset.mem_insert, Finset.mem_singleton] at hu2
        rcases hu2 with rfl | rfl
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · have hu13 : u ∈ (G₁ ⊔ G₃).neighborFinset w :=
          (mem_neighborFinset (G₁ ⊔ G₃) w u).mpr (Or.inr h3)
        rw [hG13_fin, Finset.mem_singleton] at hu13
        exact ⟨0, hu13.symm⟩
  let H' := singleTruncWith H w nbr
  let H₁ : SimpleGraph (SingleTruncVert V w) :=
    { Adj := fun x y => match x, y with
        | Sum.inl u, Sum.inl v => G₁.Adj u.1 v.1
        | Sum.inl u, Sum.inr i => i = 0 ∧ G₁.Adj w u.1
        | Sum.inr i, Sum.inl u => i = 0 ∧ G₁.Adj w u.1
        | Sum.inr i, Sum.inr j => (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
      symm := ⟨fun x y h => by
        cases x <;> cases y <;> simp only at h ⊢
        · exact h.symm
        · exact h
        · exact h
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩⟩
      loopless := ⟨fun x h => by
        cases x with
        | inl u => exact h.ne rfl
        | inr i => fin_cases i <;> simp at h⟩ }
  let H₂ : SimpleGraph (SingleTruncVert V w) :=
    { Adj := fun x y => match x, y with
        | Sum.inl u, Sum.inl v => G₂.Adj u.1 v.1
        | Sum.inl u, Sum.inr i => (i = 1 ∧ u.1 = z₁) ∨ (i = 2 ∧ u.1 = z₂)
        | Sum.inr i, Sum.inl u => (i = 1 ∧ u.1 = z₁) ∨ (i = 2 ∧ u.1 = z₂)
        | Sum.inr i, Sum.inr j => (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 0)
      symm := ⟨fun x y h => by
        cases x <;> cases y <;> simp only at h ⊢
        · exact h.symm
        · exact h
        · exact h
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩⟩
      loopless := ⟨fun x h => by
        cases x with
        | inl u => exact h.ne rfl
        | inr i => fin_cases i <;> simp at h⟩ }
  let H₃ : SimpleGraph (SingleTruncVert V w) :=
    { Adj := fun x y => match x, y with
        | Sum.inl u, Sum.inl v => G₃.Adj u.1 v.1
        | Sum.inl u, Sum.inr i => i = 0 ∧ G₃.Adj w u.1
        | Sum.inr i, Sum.inl u => i = 0 ∧ G₃.Adj w u.1
        | Sum.inr _, Sum.inr _ => False
      symm := ⟨fun x y h => by
        cases x <;> cases y
        · exact h.symm
        · exact h
        · exact h
        · exact h⟩
      loopless := ⟨fun x h => by
        cases x with
        | inl u => exact h.ne rfl
        | inr _ => exact h⟩ }
  have hz0_only1 : ∀ u : V, G₁.Adj w u → u = z₀ := by
    intro u hu
    have : u ∈ (G₁ ⊔ G₃).neighborFinset w := (mem_neighborFinset (G₁ ⊔ G₃) w u).mpr (Or.inl hu)
    rwa [hG13_fin, Finset.mem_singleton] at this
  have hz0_only3 : ∀ u : V, G₃.Adj w u → u = z₀ := by
    intro u hu
    have : u ∈ (G₁ ⊔ G₃).neighborFinset w := (mem_neighborFinset (G₁ ⊔ G₃) w u).mpr (Or.inr hu)
    rwa [hG13_fin, Finset.mem_singleton] at this
  have hz12_only : ∀ u : V, G₂.Adj w u ↔ u = z₁ ∨ u = z₂ := by
    intro u
    rw [← mem_neighborFinset, hG2_fin, Finset.mem_insert, Finset.mem_singleton]
  have hsup' : H₁ ⊔ H₂ ⊔ H₃ = H' := by
    ext x y
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        change (G₁.Adj u.1 v.1 ∨ G₂.Adj u.1 v.1) ∨ G₃.Adj u.1 v.1 ↔ H.Adj u.1 v.1
        rw [← hsup]; rfl
      | inr i =>
        change ((i = 0 ∧ G₁.Adj w u.1) ∨ ((i = 1 ∧ u.1 = z₁) ∨ (i = 2 ∧ u.1 = z₂))) ∨
          (i = 0 ∧ G₃.Adj w u.1) ↔ nbr i = u.1
        fin_cases i <;> dsimp [nbr]
        · simp only [true_and, Fin.reduceEq, false_and, or_false]
          constructor
          · rintro (h1 | h3)
            · exact (hz0_only1 u.1 h1).symm
            · exact (hz0_only3 u.1 h3).symm
          · intro h; rw [← h]; exact hz0_13
        · simp [eq_comm]
        · simp [eq_comm]
    | inr i =>
      cases y with
      | inl v =>
        change ((i = 0 ∧ G₁.Adj w v.1) ∨ ((i = 1 ∧ v.1 = z₁) ∨ (i = 2 ∧ v.1 = z₂))) ∨
          (i = 0 ∧ G₃.Adj w v.1) ↔ nbr i = v.1
        fin_cases i <;> dsimp [nbr]
        · simp only [true_and, Fin.reduceEq, false_and, or_false]
          constructor
          · rintro (h1 | h3)
            · exact (hz0_only1 v.1 h1).symm
            · exact (hz0_only3 v.1 h3).symm
          · intro h; rw [← h]; exact hz0_13
        · simp [eq_comm]
        · simp [eq_comm]
      | inr j =>
        change (((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) ∨
          ((i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 0))) ∨ False ↔ i ≠ j
        fin_cases i <;> fin_cases j <;> decide
  have h12' : Disjoint H₁ H₂ := by
    rw [SimpleGraph.disjoint_left]
    intro x y h1 h2
    cases x <;> cases y
    · exact SimpleGraph.disjoint_left.mp h12 _ _ h1 h2
    · rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    · rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    · rename_i i j; fin_cases i <;> fin_cases j <;> simp [H₁, H₂] at h1 h2
  have h13' : Disjoint H₁ H₃ := by
    rw [SimpleGraph.disjoint_left]
    intro x y h1 h3
    cases x <;> cases y
    · exact SimpleGraph.disjoint_left.mp h13 _ _ h1 h3
    · exact SimpleGraph.disjoint_left.mp h13 _ _ h1.2 h3.2
    · exact SimpleGraph.disjoint_left.mp h13 _ _ h1.2 h3.2
    · exact h3
  have h23' : Disjoint H₂ H₃ := by
    rw [SimpleGraph.disjoint_left]
    intro x y h2 h3
    cases x <;> cases y
    · exact SimpleGraph.disjoint_left.mp h23 _ _ h2 h3
    · rcases h3 with ⟨rfl, _⟩; rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    · rcases h3 with ⟨rfl, _⟩; rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    · exact h3
  have hM' : IsMatchingGraph H₁ := by
    intro x
    cases x with
    | inl u =>
      have hdeg : H₁.degree (Sum.inl u) = G₁.degree u.1 := by
        rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
        refine Fintype.card_congr ?_
        refine
          { toFun := fun y =>
              match y with
              | ⟨Sum.inl v, hv⟩ => ⟨v.1, hv⟩
              | ⟨Sum.inr _, hi⟩ => ⟨w, hi.2.symm⟩
            invFun := fun z =>
              if hzw : z.1 = w then
                ⟨Sum.inr 0, ⟨rfl, by rcases z with ⟨zv, hzv⟩; dsimp at hzw; subst hzw; exact hzv.symm⟩⟩
              else ⟨Sum.inl ⟨z.1, hzw⟩, z.2⟩
            left_inv := ?_
            right_inv := ?_ }
        · rintro ⟨y, hy⟩
          cases y with
          | inl v => dsimp; rw [dite_eq_right v.2]
          | inr i =>
            dsimp; rw [dite_eq_left rfl]
            exact Subtype.ext (congrArg Sum.inr hy.1.symm)
        · rintro ⟨z, hz⟩
          dsimp
          by_cases hzw : z = w
          · rw [dite_eq_left hzw]; exact Subtype.ext hzw.symm
          · rw [dite_eq_right hzw]
      rw [hdeg]; exact hM u.1
    | inr i =>
      fin_cases i <;> dsimp
      · have hdeg : H₁.degree (Sum.inr 0) = G₁.degree w := by
          rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
          refine Fintype.card_congr ?_
          exact
            { toFun := fun y =>
                match y with
                | ⟨Sum.inl v, hv⟩ => ⟨v.1, hv.2⟩
                | ⟨Sum.inr j, hj⟩ => False.elim (by fin_cases j <;> simp [H₁] at hj)
              invFun := fun z => ⟨Sum.inl ⟨z.1, z.2.ne'⟩, ⟨rfl, z.2⟩⟩
              left_inv := by
                rintro ⟨y, hy⟩
                cases y with
                | inl v => rfl
                | inr j => exact False.elim (by fin_cases j <;> simp [H₁] at hy)
              right_inv := fun _ => rfl }
        rw [hdeg]; exact hM w
      · have hfin : H₁.neighborFinset (Sum.inr 1) = {Sum.inr 2} := by
          ext y; rw [mem_neighborFinset, Finset.mem_singleton]
          cases y with
          | inl v => simp [H₁]
          | inr j => fin_cases j <;> simp [H₁]
        rw [← card_neighborFinset_eq_degree, hfin, Finset.card_singleton]
      · have hfin : H₁.neighborFinset (Sum.inr 2) = {Sum.inr 1} := by
          ext y; rw [mem_neighborFinset, Finset.mem_singleton]
          cases y with
          | inl v => simp [H₁]
          | inr j => fin_cases j <;> simp [H₁]
        rw [← card_neighborFinset_eq_degree, hfin, Finset.card_singleton]
  have hE' : IsEvenCycleUnion H₂ := by
    have hdeg2' : ∀ x, H₂.degree x = 0 ∨ H₂.degree x = 2 := by
      intro x
      cases x with
      | inl u =>
        have hdeg : H₂.degree (Sum.inl u) = G₂.degree u.1 := by
          rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
          refine Fintype.card_congr ?_
          refine
            { toFun := fun y =>
                match y with
                | ⟨Sum.inl v, hv⟩ => ⟨v.1, hv⟩
                | ⟨Sum.inr _, hi⟩ => ⟨w, by
                    rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩
                    · exact hz1_G2.symm
                    · exact hz2_G2.symm⟩
              invFun := fun z =>
                if hzw : z.1 = w then
                  if hu1 : u.1 = z₁ then ⟨Sum.inr 1, Or.inl ⟨rfl, hu1⟩⟩
                  else ⟨Sum.inr 2, Or.inr ⟨rfl,
                    ((hz12_only u.1).mp (by rcases z with ⟨zv, hzv⟩; dsimp at hzw; subst hzw; exact hzv.symm)).resolve_left hu1⟩⟩
                else ⟨Sum.inl ⟨z.1, hzw⟩, z.2⟩
              left_inv := ?_
              right_inv := ?_ }
          · rintro ⟨y, hy⟩
            cases y with
            | inl v => dsimp; rw [dite_eq_right v.2]
            | inr i =>
              dsimp; rw [dite_eq_left rfl]
              rcases hy with ⟨rfl, h1⟩ | ⟨rfl, h2⟩
              · rw [dite_eq_left h1]
              · rw [dite_eq_right (by rw [h2]; exact hz12.symm)]
          · rintro ⟨z, hz⟩
            dsimp
            by_cases hzw : z = w
            · rw [dite_eq_left hzw]
              split_ifs <;> exact Subtype.ext hzw.symm
            · rw [dite_eq_right hzw]
        rw [hdeg]
        exact (isCycles_iff_degree_zero_or_two G₂).mp hE.1 u.1
      | inr i =>
        right
        fin_cases i <;> dsimp
        · have hfin : H₂.neighborFinset (Sum.inr 0) = {Sum.inr 1, Sum.inr 2} := by
            ext y; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
            cases y with
            | inl v => simp [H₂]
            | inr j => fin_cases j <;> simp [H₂]
          rw [← card_neighborFinset_eq_degree, hfin,
            Finset.card_pair (by simp : (Sum.inr (1 : Fin 3) : SingleTruncVert V w) ≠ Sum.inr 2)]
        · have hfin : H₂.neighborFinset (Sum.inr 1) = {Sum.inl ⟨z₁, hz1_H.ne'⟩, Sum.inr 0} := by
            ext y; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
            cases y with
            | inl v =>
              simp [H₂, Subtype.ext_iff]
            | inr j => fin_cases j <;> simp [H₂]
          rw [← card_neighborFinset_eq_degree, hfin, Finset.card_pair (by simp)]
        · have hfin : H₂.neighborFinset (Sum.inr 2) = {Sum.inl ⟨z₂, hz2_H.ne'⟩, Sum.inr 0} := by
            ext y; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
            cases y with
            | inl v =>
              simp [H₂, Subtype.ext_iff]
            | inr j => fin_cases j <;> simp [H₂]
          rw [← card_neighborFinset_eq_degree, hfin, Finset.card_pair (by simp)]
    refine ⟨(isCycles_iff_degree_zero_or_two H₂).mpr hdeg2', ?_⟩
    let proj : SingleTruncVert V w → V := fun x => match x with | Sum.inl u => u.1 | Sum.inr _ => w
    have hreach_proj : ∀ {x y}, H₂.Reachable x y → G₂.Reachable (proj x) (proj y) := by
      intro x y ⟨p⟩
      induction p with
      | nil => exact Reachable.refl _
      | @cons a b _ hab _ ih =>
        have hstep : G₂.Reachable (proj a) (proj b) := by
          cases a <;> cases b
          · exact (show G₂.Adj _ _ from hab).reachable
          · rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact hz1_G2.symm.reachable
            · exact hz2_G2.symm.reachable
          · rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact hz1_G2.reachable
            · exact hz2_G2.reachable
          · exact Reachable.refl w
        exact hstep.trans ih
    let liftV : V → SingleTruncVert V w := fun v =>
      if hvw : v = w then Sum.inr 0 else Sum.inl ⟨v, hvw⟩
    have hreach_lift : ∀ {a b}, G₂.Reachable a b → H₂.Reachable (liftV a) (liftV b) := by
      intro a b ⟨p⟩
      induction p with
      | nil => exact Reachable.refl _
      | @cons u v _ huv _ ih =>
        have hstep : H₂.Reachable (liftV u) (liftV v) := by
          dsimp only [liftV]
          by_cases hu : u = w
          · cases hu
            have hv : v ≠ w := huv.ne'
            rw [dite_eq_left rfl, dite_eq_right hv]
            rcases (hz12_only v).mp huv with hv1 | hv2
            · have hv_eq : (⟨v, hv⟩ : {x : V // x ≠ w}) = ⟨z₁, hz1_H.ne'⟩ := Subtype.ext hv1
              rw [hv_eq]
              exact (show H₂.Adj (Sum.inr 0) (Sum.inr 1) from Or.inl ⟨rfl, Or.inl rfl⟩).reachable.trans
                (show H₂.Adj (Sum.inr 1) (Sum.inl ⟨z₁, hz1_H.ne'⟩) from Or.inl ⟨rfl, rfl⟩).reachable
            · have hv_eq : (⟨v, hv⟩ : {x : V // x ≠ w}) = ⟨z₂, hz2_H.ne'⟩ := Subtype.ext hv2
              rw [hv_eq]
              exact (show H₂.Adj (Sum.inr 0) (Sum.inr 2) from Or.inl ⟨rfl, Or.inr rfl⟩).reachable.trans
                (show H₂.Adj (Sum.inr 2) (Sum.inl ⟨z₂, hz2_H.ne'⟩) from Or.inr ⟨rfl, rfl⟩).reachable
          · by_cases hv : v = w
            · cases hv
              rw [dite_eq_right hu, dite_eq_left rfl]
              rcases (hz12_only u).mp huv.symm with hu1 | hu2
              · have hu_eq : (⟨u, hu⟩ : {x : V // x ≠ w}) = ⟨z₁, hz1_H.ne'⟩ := Subtype.ext hu1
                rw [hu_eq]
                exact (show H₂.Adj (Sum.inl ⟨z₁, hz1_H.ne'⟩) (Sum.inr 1) from Or.inl ⟨rfl, rfl⟩).reachable.trans
                  (show H₂.Adj (Sum.inr 1) (Sum.inr 0) from Or.inr ⟨Or.inl rfl, rfl⟩).reachable
              · have hu_eq : (⟨u, hu⟩ : {x : V // x ≠ w}) = ⟨z₂, hz2_H.ne'⟩ := Subtype.ext hu2
                rw [hu_eq]
                exact (show H₂.Adj (Sum.inl ⟨z₂, hz2_H.ne'⟩) (Sum.inr 2) from Or.inr ⟨rfl, rfl⟩).reachable.trans
                  (show H₂.Adj (Sum.inr 2) (Sum.inr 0) from Or.inr ⟨Or.inr rfl, rfl⟩).reachable
            · rw [dite_eq_right hu, dite_eq_right hv]
              exact (show H₂.Adj (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨v, hv⟩) from huv).reachable
        exact hstep.trans ih
    have hinr_reach : ∀ i : Fin 3, H₂.Reachable (Sum.inr i) (Sum.inr 0) := by
      intro i
      fin_cases i <;> dsimp
      · exact Reachable.refl _
      · exact (show H₂.Adj (Sum.inr 1) (Sum.inr 0) from Or.inr ⟨Or.inl rfl, rfl⟩).reachable
      · exact (show H₂.Adj (Sum.inr 2) (Sum.inr 0) from Or.inr ⟨Or.inr rfl, rfl⟩).reachable
    intro comp
    refine ConnectedComponent.ind (fun x₀ hx₀ => ?_) comp
    have hcomp_w : ∀ x : SingleTruncVert V w,
        H₂.Reachable x (Sum.inr 0) ↔ G₂.Reachable (proj x) w := by
      intro x
      constructor
      · intro h; exact hreach_proj h
      · intro h
        cases x with
        | inl u =>
          have h' := hreach_lift h
          dsimp only [liftV] at h'
          rwa [dite_eq_right u.2, dite_eq_left rfl] at h'
        | inr i => exact hinr_reach i
    by_cases hxw : G₂.Reachable (proj x₀) w
    · have heq_comp : H₂.connectedComponentMk x₀ = H₂.connectedComponentMk (Sum.inr 0) :=
        ConnectedComponent.eq.mpr ((hcomp_w x₀).mpr hxw)
      rw [heq_comp]
      let cw := G₂.connectedComponentMk w
      have hcw_ne1 : cw.supp.ncard ≠ 1 := by
        have hsub : ({w, z₁} : Set V) ⊆ cw.supp := by
          intro v hv; rcases hv with rfl | rfl
          · exact ConnectedComponent.connectedComponentMk_mem
          · rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; exact hz1_G2.symm.reachable
        have h2 : ({w, z₁} : Set V).ncard = 2 := Set.ncard_pair hz1_H.ne
        have := Set.ncard_le_ncard hsub
        omega
      have heven_w : Even cw.supp.ncard := hE.2 cw hcw_ne1
      let S_inl : Set (SingleTruncVert V w) :=
        Sum.inl '' {u : {v : V // v ≠ w} | u.1 ∈ cw.supp}
      let S_inr : Set (SingleTruncVert V w) := Set.range Sum.inr
      have hsupp_eq : (H₂.connectedComponentMk (Sum.inr 0)).supp = S_inl ∪ S_inr := by
        ext y
        simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_union,
          S_inl, S_inr, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
        rw [hcomp_w y]
        cases y with
        | inl u =>
          simp only [proj, Sum.inl.injEq, exists_eq_right, reduceCtorEq, exists_false, or_false,
            cw, ConnectedComponent.eq]
        | inr i =>
          simp only [proj, reduceCtorEq, and_false, exists_false, Sum.inr.injEq,
            exists_eq, false_or, iff_true]
          exact Reachable.refl w
      have hdisj : Disjoint S_inl S_inr := by
        rw [Set.disjoint_left]
        rintro _ ⟨_, _, rfl⟩ ⟨_, h⟩
        simp at h
      have hcard_inr : S_inr.ncard = 3 := by
        rw [show S_inr = Sum.inr '' (Set.univ : Set (Fin 3)) by simp [S_inr],
          Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ, Nat.card_eq_fintype_card,
          Fintype.card_fin]
      have hcard_inl : S_inl.ncard + 1 = cw.supp.ncard := by
        have himg : Subtype.val '' {u : {v : V // v ≠ w} | u.1 ∈ cw.supp} = cw.supp \ {w} := by
          ext v
          simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
            exists_eq_right, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
        have hw_cw : w ∈ cw.supp := ConnectedComponent.connectedComponentMk_mem
        rw [Set.ncard_image_of_injective _ Sum.inl_injective,
          ← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
          Set.ncard_sdiff_singleton_add_one hw_cw (Set.toFinite _)]
      rw [hsupp_eq, Set.ncard_union_eq hdisj, hcard_inr]
      have hplus2 : S_inl.ncard + 3 = cw.supp.ncard + 2 := by omega
      rw [hplus2]
      exact heven_w.add ⟨1, rfl⟩
    · have hx₀_inl : ∃ u₀ : {v : V // v ≠ w}, x₀ = Sum.inl u₀ := by
        cases x₀ with
        | inl u₀ => exact ⟨u₀, rfl⟩
        | inr _ => exact False.elim (hxw (Reachable.refl w))
      obtain ⟨u₀, rfl⟩ := hx₀_inl
      let cu := G₂.connectedComponentMk u₀.1
      have hsupp_eq : (H₂.connectedComponentMk (Sum.inl u₀)).supp =
          (fun v : {v : V // v ≠ w} => Sum.inl v) '' {u : {v : V // v ≠ w} | u.1 ∈ cu.supp} := by
        ext y
        simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_image,
          Set.mem_ofPred_eq, cu]
        constructor
        · intro hy
          have hyG := hreach_proj hy
          cases y with
          | inl v => exact ⟨v, hyG, rfl⟩
          | inr _ => exact False.elim (hxw hyG.symm)
        · rintro ⟨v, hv, rfl⟩
          have h' := hreach_lift hv
          dsimp only [liftV] at h'
          rwa [dite_eq_right v.2, dite_eq_right u₀.2] at h'
      have himg : Subtype.val '' {u : {v : V // v ≠ w} | u.1 ∈ cu.supp} = cu.supp := by
        ext v
        simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
          exists_eq_right]
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro hv
          refine ⟨?_, hv⟩
          intro hvw
          rw [hvw] at hv
          have hreach_w : G₂.Reachable w u₀.1 :=
            ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff cu w).mp hv)
          exact hxw hreach_w.symm
      have hnc : (H₂.connectedComponentMk (Sum.inl u₀)).supp.ncard = cu.supp.ncard := by
        rw [hsupp_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
          ← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
      rw [hnc] at hx₀ ⊢
      exact hE.2 cu hx₀
  have hdeg3_inl : ∀ u : {v : V // v ≠ w}, H₃.degree (Sum.inl u) = G₃.degree u.1 := by
    intro u
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun y =>
          match y with
          | ⟨Sum.inl v, hv⟩ => ⟨v.1, hv⟩
          | ⟨Sum.inr _, hi⟩ => ⟨w, hi.2.symm⟩
        invFun := fun z =>
          if hzw : z.1 = w then
            ⟨Sum.inr 0, ⟨rfl, by rcases z with ⟨zv, hzv⟩; dsimp at hzw; subst hzw; exact hzv.symm⟩⟩
          else ⟨Sum.inl ⟨z.1, hzw⟩, z.2⟩
        left_inv := ?_
        right_inv := ?_ }
    · rintro ⟨y, hy⟩
      cases y with
      | inl v => dsimp; rw [dite_eq_right v.2]
      | inr i => dsimp; rw [dite_eq_left rfl]; exact Subtype.ext (congrArg Sum.inr hy.1.symm)
    · rintro ⟨z, hz⟩
      dsimp
      by_cases hzw : z = w
      · rw [dite_eq_left hzw]; exact Subtype.ext hzw.symm
      · rw [dite_eq_right hzw]
  have hdeg3_inr0 : H₃.degree (Sum.inr 0) = G₃.degree w := by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun y =>
          match y with
          | ⟨Sum.inl v, hv⟩ => ⟨v.1, hv.2⟩
          | ⟨Sum.inr _, hj⟩ => False.elim hj
        invFun := fun z => ⟨Sum.inl ⟨z.1, z.2.ne'⟩, ⟨rfl, z.2⟩⟩
        left_inv := by
          rintro ⟨y, hy⟩
          cases y with
          | inl v => rfl
          | inr _ => exact False.elim hy
        right_inv := fun _ => rfl }
  have hisol1 : ∀ y, ¬ H₃.Adj (Sum.inr 1) y := fun y hy => by cases y <;> simp [H₃] at hy
  have hisol2 : ∀ y, ¬ H₃.Adj (Sum.inr 2) y := fun y hy => by cases y <;> simp [H₃] at hy
  have hdeg3_inr1 : H₃.degree (Sum.inr 1) = 0 := by rw [SimpleGraph.degree_eq_zero]; exact hisol1
  have hdeg3_inr2 : H₃.degree (Sum.inr 2) = 0 := by rw [SimpleGraph.degree_eq_zero]; exact hisol2
  have hreach_inr1 : ∀ y, H₃.Reachable (Sum.inr 1) y → y = Sum.inr 1 := by
    intro y ⟨p⟩; cases p with | nil => rfl | cons h _ => exact False.elim (hisol1 _ h)
  have hreach_inr2 : ∀ y, H₃.Reachable (Sum.inr 2) y → y = Sum.inr 2 := by
    intro y ⟨p⟩; cases p with | nil => rfl | cons h _ => exact False.elim (hisol2 _ h)
  let embed : V → SingleTruncVert V w := fun v =>
    if hvw : v = w then Sum.inr 0 else Sum.inl ⟨v, hvw⟩
  have hembed_inj : Function.Injective embed := by
    intro a b hab
    dsimp only [embed] at hab
    by_cases ha : a = w <;> by_cases hb : b = w
    · exact ha.trans hb.symm
    · rw [dite_eq_left ha, dite_eq_right hb] at hab; cases hab
    · rw [dite_eq_right ha, dite_eq_left hb] at hab; cases hab
    · rw [dite_eq_right ha, dite_eq_right hb] at hab; exact congrArg Subtype.val (Sum.inl.inj hab)
  have hembed_adj : ∀ a b : V, H₃.Adj (embed a) (embed b) ↔ G₃.Adj a b := by
    intro a b
    dsimp only [embed]
    by_cases ha : a = w <;> by_cases hb : b = w
    · rw [dite_eq_left ha, dite_eq_left hb, ha, hb]
      exact ⟨fun h => False.elim h, fun h => False.elim (h.ne rfl)⟩
    · rw [dite_eq_left ha, dite_eq_right hb, ha]
      change (0 = 0 ∧ G₃.Adj w b) ↔ G₃.Adj w b; simp
    · rw [dite_eq_right ha, dite_eq_left hb, hb]
      change (0 = 0 ∧ G₃.Adj w a) ↔ G₃.Adj a w; simp [adj_comm]
    · rw [dite_eq_right ha, dite_eq_right hb]
  have hD' : IsIndepDoubleStars H' H₃ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      cases x with
      | inl u => rw [hdeg3_inl]; exact hD.1 u.1
      | inr i =>
        fin_cases i <;> dsimp
        · rw [hdeg3_inr0]; exact hD.1 w
        · left; exact hdeg3_inr1
        · left; exact hdeg3_inr2
    · intro comp
      refine ConnectedComponent.ind (fun x₀ hx₀ => ?_) comp
      have hx₀_mem : ∃ v₀ : V, x₀ = embed v₀ := by
        cases x₀ with
        | inl u => exact ⟨u.1, by simp [embed, u.2]⟩
        | inr i =>
          fin_cases i
          · exact ⟨w, by simp [embed]⟩
          · exfalso
            change 1 < (H₃.connectedComponentMk (Sum.inr 1)).supp.ncard at hx₀
            have hsupp : (H₃.connectedComponentMk (Sum.inr 1)).supp = {Sum.inr 1} := by
              ext y; simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
                Set.mem_singleton_iff]
              exact ⟨fun h => hreach_inr1 y h.symm, fun h => h ▸ Reachable.refl _⟩
            rw [hsupp, Set.ncard_singleton] at hx₀; omega
          · exfalso
            change 1 < (H₃.connectedComponentMk (Sum.inr 2)).supp.ncard at hx₀
            have hsupp : (H₃.connectedComponentMk (Sum.inr 2)).supp = {Sum.inr 2} := by
              ext y; simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
                Set.mem_singleton_iff]
              exact ⟨fun h => hreach_inr2 y h.symm, fun h => h ▸ Reachable.refl _⟩
            rw [hsupp, Set.ncard_singleton] at hx₀; omega
      obtain ⟨v₀, rfl⟩ := hx₀_mem
      let c₀ := G₃.connectedComponentMk v₀
      have hreach_embed : ∀ a b : V, H₃.Reachable (embed a) (embed b) ↔ G₃.Reachable a b := by
        intro a b
        constructor
        · rintro ⟨p⟩
          have hlift_p : ∀ {x y : SingleTruncVert V w} (q : H₃.Walk x y),
              ∀ a' b', x = embed a' → y = embed b' → G₃.Reachable a' b' := by
            intro x y q
            induction q with
            | nil =>
              intro a' b' ha hb
              rw [hembed_inj (ha.symm.trans hb)]
            | @cons x₁ x₂ _ hx12 _ ih =>
              intro a' b' hx1 hx3
              have hx2_im : ∃ m : V, x₂ = embed m := by
                cases x₂ with
                | inl u => exact ⟨u.1, by simp [embed, u.2]⟩
                | inr j =>
                  fin_cases j <;> dsimp at hx12 ⊢
                  · exact ⟨w, by simp [embed]⟩
                  · exact False.elim (hisol1 _ hx12.symm)
                  · exact False.elim (hisol2 _ hx12.symm)
              obtain ⟨m, rfl⟩ := hx2_im
              cases hx1
              exact ((hembed_adj a' m).mp hx12).reachable.trans (ih m b' rfl hx3)
          exact hlift_p p a b rfl rfl
        · rintro ⟨p⟩
          induction p with
          | nil => exact Reachable.refl _
          | @cons a₁ a₂ _ h12 _ ih => exact ((hembed_adj a₁ a₂).mpr h12).reachable.trans ih
      have hsupp : (H₃.connectedComponentMk (embed v₀)).supp = embed '' c₀.supp := by
        ext y
        simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_image, c₀]
        constructor
        · intro hr
          have hy_im : ∃ m : V, y = embed m := by
            cases y with
            | inl u => exact ⟨u.1, by simp [embed, u.2]⟩
            | inr j =>
              fin_cases j <;> dsimp at hr ⊢
              · exact ⟨w, by simp [embed]⟩
              · exfalso
                have heq := hreach_inr1 (embed v₀) hr
                dsimp only [embed] at heq
                split_ifs at heq; simp at heq
              · exfalso
                have heq := hreach_inr2 (embed v₀) hr
                dsimp only [embed] at heq
                split_ifs at heq; simp at heq
          obtain ⟨m, rfl⟩ := hy_im
          exact ⟨m, (hreach_embed m v₀).mp hr, rfl⟩
        · rintro ⟨m, hm, rfl⟩
          exact (hreach_embed m v₀).mpr hm
      have hnc : (H₃.connectedComponentMk (embed v₀)).supp.ncard = c₀.supp.ncard := by
        rw [hsupp, Set.ncard_image_of_injective _ hembed_inj]
      rw [hnc] at hx₀
      obtain ⟨htree, h6, u, v, hu, hv, huv, hdu, hdv, hleaves⟩ := hD.2.1 c₀ hx₀
      have hcompIso : c₀.toSimpleGraph ≃g (H₃.connectedComponentMk (embed v₀)).toSimpleGraph :=
        { toFun := fun x => ⟨embed x.1, by
            change embed x.1 ∈ (H₃.connectedComponentMk (embed v₀)).supp
            rw [hsupp]; exact ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y =>
            have hy : y.1 ∈ embed '' c₀.supp := hsupp ▸ y.2
            ⟨hy.choose, hy.choose_spec.1⟩
          left_inv := fun x => Subtype.ext (hembed_inj (by
            have hy : embed x.1 ∈ embed '' c₀.supp := ⟨x.1, x.2, rfl⟩
            exact hy.choose_spec.2))
          right_inv := fun y => Subtype.ext (by
            have hy : y.1 ∈ embed '' c₀.supp := hsupp ▸ y.2
            exact hy.choose_spec.2)
          map_rel_iff' := fun {x y} => hembed_adj x.1 y.1 }
      have hdeg_congr_v : ∀ x y : SingleTruncVert V w, x = y → H₃.degree x = H₃.degree y := by
        intro x y h; subst h; rfl
      have hdeg_embed : ∀ z : V, H₃.degree (embed z) = G₃.degree z := by
        intro z
        by_cases hzw : z = w
        · have hz : embed z = Sum.inr 0 := dite_eq_left hzw
          rw [hdeg_congr_v _ _ hz, hzw, hdeg3_inr0]
        · have hz : embed z = Sum.inl ⟨z, hzw⟩ := dite_eq_right hzw
          rw [hdeg_congr_v _ _ hz, hdeg3_inl]
      refine ⟨(Iso.isTree_iff hcompIso).mp htree, by rw [hnc]; exact h6,
        embed u, embed v, by rw [hsupp]; exact ⟨u, hu, rfl⟩, by rw [hsupp]; exact ⟨v, hv, rfl⟩,
        (hembed_adj u v).mpr huv, by rw [hdeg_embed]; exact hdu,
        by rw [hdeg_embed]; exact hdv, ?_⟩
      intro y hy hyu hyv
      rw [hsupp] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      rw [hdeg_embed]
      exact hleaves z hz (fun h => hyu (congrArg embed h)) (fun h => hyv (congrArg embed h))
    · intro x hx y hy hxy hadj
      change H₃.degree x = 1 at hx
      change H₃.degree y = 1 at hy
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          rw [hdeg3_inl] at hx hy
          exact hD.2.2 hx hy (fun h => hxy (congrArg Sum.inl (Subtype.ext h))) hadj
        | inr j =>
          fin_cases j <;> dsimp at hx hy hadj hxy ⊢
          · rw [hdeg3_inl] at hx
            rw [hdeg3_inr0] at hy
            have hu_eq : u.1 = z₀ := Eq.symm (show z₀ = u.1 from hadj)
            have hwu : H.Adj w u.1 := hu_eq ▸ hz0_H
            exact hD.2.2 hx hy u.2 hwu.symm
          · rw [hdeg3_inr1] at hy; omega
          · rw [hdeg3_inr2] at hy; omega
      | inr i =>
        fin_cases i <;> dsimp at hx hy hadj hxy ⊢
        · cases y with
          | inl v =>
            rw [hdeg3_inr0] at hx
            rw [hdeg3_inl] at hy
            have hv_eq : v.1 = z₀ := Eq.symm (show z₀ = v.1 from hadj)
            have hwv : H.Adj w v.1 := hv_eq ▸ hz0_H
            exact hD.2.2 hx hy v.2.symm hwv
          | inr j =>
            fin_cases j <;> dsimp at hx hy hadj hxy ⊢
            · exact hxy rfl
            · rw [hdeg3_inr1] at hy; omega
            · rw [hdeg3_inr2] at hy; omega
        · rw [hdeg3_inr1] at hx; omega
        · rw [hdeg3_inr2] at hx; omega
  have hwb := cubicNbrEquiv_bijective hcub w
  let iso : H' ≃g singleTrunc H w :=
    singleTruncWith_iso_of_bijective hnbr ⟨hwb.1, hwb.2.1, fun u hu => (hwb.2.2 u hu).exists⟩
  have hiso_inl : ∀ u : {v : V // v ≠ w}, iso (Sum.inl u) = Sum.inl u := fun _ => rfl
  obtain ⟨htrans_med, htrans_deg⟩ := isMEDDecomp_transport iso ⟨hsup', h12', h13', h23', hM', hE', hD'⟩
  refine ⟨transportGraph iso.toEquiv H₁, transportGraph iso.toEquiv H₂,
    transportGraph iso.toEquiv H₃, htrans_med, fun v hvw => ?_⟩
  have hsymm : iso.symm (Sum.inl ⟨v, hvw⟩) = Sum.inl ⟨v, hvw⟩ := by
    apply iso.injective
    rw [iso.apply_symm_apply, hiso_inl]
  rw [htrans_deg, hsymm, hdeg3_inl]

/-- Iterated off-center lifting: if `S` contains no double-star center of `(G₁, G₂, G₃)`, then
`partialTrunc H S` admits a MED decomposition. -/
theorem lemma3_partialTrunc_lifting {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcub : IsCubic H)
    (G₁ G₂ G₃ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₃.Adj]
    (hmed : IsMEDDecomp H G₁ G₂ G₃) (S : Finset V) (hS : ∀ v ∈ S, G₃.degree v ≠ 3) :
    HasMED (partialTrunc H S) := by
  classical
  suffices ∀ T : Finset V, (∀ v ∈ T, G₃.degree v ≠ 3) →
      ∃ G₁' G₂' G₃',
        haveI := Classical.decRel G₁'.Adj
        haveI := Classical.decRel G₃'.Adj
        IsMEDDecomp (partialTrunc H T) G₁' G₂' G₃' ∧
        ∀ x : TruncVert T, x.1 ∉ T → (G₃'.degree x = 3 ↔ G₃.degree x.1 = 3) by
    obtain ⟨G₁', G₂', G₃', hmed', _⟩ := this S hS
    exact ⟨G₁', G₂', G₃', hmed'⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    let iso := (partialTruncEmptyIso H).symm
    obtain ⟨htrans_med, htrans_deg⟩ := isMEDDecomp_transport iso hmed
    refine ⟨transportGraph iso.toEquiv G₁, transportGraph iso.toEquiv G₂,
      transportGraph iso.toEquiv G₃, htrans_med, fun x _ => ?_⟩
    rw [htrans_deg x]
    rfl
  | insert w T hw ih =>
    intro hTins
    obtain ⟨A₁, A₂, A₃, hAmed, hAdeg⟩ := ih (fun v hv => hTins v (Finset.mem_insert_of_mem hv))
    have hw_not_ctr : A₃.degree (mkTruncOut w hw) ≠ 3 := by
      intro hdeg
      exact hTins w (Finset.mem_insert_self w T) ((hAdeg (mkTruncOut w hw) hw).mp hdeg)
    have hTcub : IsCubic (partialTrunc H T) := partialTrunc_isCubic H hcub T
    obtain ⟨B₁, B₂, B₃, hBmed, hBdeg⟩ :=
      lemma3_off_center_lifting (partialTrunc H T) hTcub A₁ A₂ A₃ hAmed (mkTruncOut w hw) hw_not_ctr
    let iso := partialTruncInsertIso H hcub T w hw
    obtain ⟨htrans_med, htrans_deg⟩ := isMEDDecomp_transport iso hBmed
    refine ⟨transportGraph iso.toEquiv B₁, transportGraph iso.toEquiv B₂,
      transportGraph iso.toEquiv B₃, htrans_med, fun x hx => ?_⟩
    rw [htrans_deg x]
    cases hsym : iso.symm x with
    | inr i =>
      exfalso
      have hxw : x = iso (Sum.inr i) := by rw [← hsym, iso.apply_symm_apply]
      have hfst : x.1 = w := by rw [hxw]; exact partialTruncInsertIso_inr_fst H hcub T w hw i
      exact hx (by rw [hfst]; exact Finset.mem_insert_self w T)
    | inl u =>
      have hxu : x = iso (Sum.inl u) := by rw [← hsym, iso.apply_symm_apply]
      have hfst : x.1 = u.1.1 := by rw [hxu]; exact partialTruncInsertIso_inl_fst H hcub T w hw u
      have hu_notT : u.1.1 ∉ T := fun h => hx (hfst ▸ Finset.mem_insert_of_mem h)
      rw [hBdeg u.1 u.2, hAdeg u.1 hu_notT, ← hfst]

/-! ### Lemma 4(b): Disjoint Triangles in 3-Connected Cubic Graphs -/

/-- Lemma 4(b): In any 3-connected simple cubic graph of order at least 5, any two triangles
sharing a vertex must be identical (equivalently, distinct triangles are pairwise vertex-disjoint). -/
theorem lemma4b_disjoint_triangles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : IsCubic G) (h3 : Is3Connected G) (hcard5 : 5 ≤ Fintype.card V)
    {v a b c d : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hab : G.Adj a b)
    (hvc : G.Adj v c) (hvd : G.Adj v d) (hcd : G.Adj c d) :
    ({v, a, b} : Finset V) = {v, c, d} := by
  have hsub1 : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset]; rcases hx with rfl | rfl; exact hva; exact hvb
  have hsub2 : ({c, d} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset]; rcases hx with rfl | rfl; exact hvc; exact hvd
  by_contra hne_set
  have hne_pair : ({a, b} : Finset V) ≠ {c, d} := fun h => hne_set (by rw [h])
  have hdiamond_contra : ∀ (x y z : V),
      G.Adj v x → G.Adj v y → G.Adj v z → G.Adj x y → G.Adj x z → y ≠ z → False := by
    intro x y z hvx hvy hvz hxy hxz hyz
    have hnbr_v : G.neighborFinset v = {x, y, z} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rw [mem_neighborFinset]; rcases hu with rfl | rfl | rfl; exact hvx; exact hvy; exact hvz
      · rw [card_neighborFinset_eq_degree, hcub v,
          Finset.card_insert_of_notMem (by simp [hxy.ne, hxz.ne]), Finset.card_pair hyz]
    have hnbr_x : G.neighborFinset x = {v, y, z} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rw [mem_neighborFinset]; rcases hu with rfl | rfl | rfl; exact hvx.symm; exact hxy; exact hxz
      · rw [card_neighborFinset_eq_degree, hcub x,
          Finset.card_insert_of_notMem (by simp [hvy.ne, hvz.ne]), Finset.card_pair hyz]
    let D : Finset V := {v, x, y, z}
    have hD_card : D.card ≤ 4 := by
      calc D.card ≤ ({x, y, z} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({y, z} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ({z} : Finset V).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = 4 := by simp
    have hex_out : ∃ w : V, w ∉ D := by
      by_contra hall
      push Not at hall
      have huniv : (Finset.univ : Finset V) ⊆ D := fun w _ => hall w
      have := Finset.card_le_card huniv
      rw [Finset.card_univ] at this
      omega
    obtain ⟨w, hwD⟩ := hex_out
    let S : Finset V := {y, z}
    have hScard : S.card ≤ 2 := by
      calc S.card ≤ ({z} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    have hvS : v ∈ (Sᶜ : Set V) := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hvy.ne rfl
      · exact hvz.ne rfl
    have hwS : w ∈ (Sᶜ : Set V) := fun h => hwD (by
      simp only [D, S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with rfl | rfl <;> tauto)
    have hconn := h3.2 S hScard
    obtain ⟨p⟩ := hconn.preconnected ⟨v, hvS⟩ ⟨w, hwS⟩
    let U : Set (Sᶜ : Set V) := {u | u.1 = v ∨ u.1 = x}
    have hw_notU : (⟨w, hwS⟩ : (Sᶜ : Set V)) ∉ U := by
      rintro (rfl | rfl) <;> exact hwD (by simp [D])
    obtain ⟨dt, _, hdu, hdv⟩ := p.exists_boundary_dart U (Or.inl rfl) hw_notU
    have hadj_dt : G.Adj dt.fst.1 dt.snd.1 := dt.adj
    rcases hdu with hfv | hfx
    · have hm : dt.snd.1 ∈ G.neighborFinset v := (mem_neighborFinset G v _).mpr (hfv ▸ hadj_dt)
      rw [hnbr_v, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hx' | hy' | hz'
      · exact hdv (Or.inr hx')
      · exact dt.snd.2 (by simp [S, hy'])
      · exact dt.snd.2 (by simp [S, hz'])
    · have hm : dt.snd.1 ∈ G.neighborFinset x := (mem_neighborFinset G x _).mpr (hfx ▸ hadj_dt)
      rw [hnbr_x, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hv' | hy' | hz'
      · exact hdv (Or.inl hv')
      · exact dt.snd.2 (by simp [S, hy'])
      · exact dt.snd.2 (by simp [S, hz'])
  have hinter : (({a, b} : Finset V) ∩ {c, d}).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint ({a, b} : Finset V) {c, d} := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hunion : ({a, b} : Finset V) ∪ {c, d} ⊆ G.neighborFinset v := Finset.union_subset hsub1 hsub2
    have hle := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab.ne, Finset.card_pair hcd.ne,
      card_neighborFinset_eq_degree, hcub v] at hle
    omega
  obtain ⟨x, hx⟩ := hinter
  rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with ⟨hxa | hxb, hxc | hxd⟩
  · subst hxa; subst hxc
    have hbd : b ≠ d := fun h => hne_pair (by rw [h])
    exact hdiamond_contra x b d hva hvb hvd hab hcd hbd
  · subst hxa; subst hxd
    have hbc : b ≠ c := fun h => hne_pair (by rw [h, Finset.pair_comm])
    exact hdiamond_contra x b c hva hvb hvc hab hcd.symm hbc
  · subst hxb; subst hxc
    have had : a ≠ d := fun h => hne_pair (by rw [h, Finset.pair_comm])
    exact hdiamond_contra x a d hvb hva hvd hab.symm hcd had
  · subst hxb; subst hxd
    have hac : a ≠ c := fun h => hne_pair (by rw [h])
    exact hdiamond_contra x a c hvb hva hvc hab.symm hcd.symm hac

end CranstonWestMED
