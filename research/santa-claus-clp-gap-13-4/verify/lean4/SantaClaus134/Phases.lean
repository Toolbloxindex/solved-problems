module

public import SantaClaus134.Defs
public import SantaClaus134.Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace SantaClaus134

open Classical

section FatCliqueReduction

/-- If `C` is a nonempty set of vertices in `G` with no edges to `V \ C` and `η(G) < ⊤`,
then deleting `C` drops `η` by at least `1`: `1 + η(G[V \ C]) ≤ η(G)`. -/
theorem disconnected_component_eta_le.{u} {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V) (hCne : C.Nonempty)
    (hdisc : ∀ u ∈ C, ∀ w, w ∉ C → ¬ G.Adj u w)
    (hfin : graphEta G < ⊤) :
    1 + graphEta (G.induce { w : V | w ∉ C }) ≤ graphEta G := by
  -- Induct on the number of ordered adjacent pairs inside `C`.
  have hmain : ∀ (k : ℕ) (V' : Type u) [Fintype V'] [DecidableEq V']
      (G' : SimpleGraph V') (C' : Finset V'),
      ((C' ×ˢ C').filter (fun p => G'.Adj p.1 p.2)).card = k →
      C'.Nonempty →
      (∀ u ∈ C', ∀ w, w ∉ C' → ¬ G'.Adj u w) →
      graphEta G' < ⊤ →
      1 + graphEta (G'.induce { w : V' | w ∉ C' }) ≤ graphEta G' := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro V' _ _ G' C' hcard hC'ne hdisc' hfin'
      by_cases hedge : ∃ u ∈ C', ∃ v ∈ C', G'.Adj u v
      · rcases hedge with ⟨u, huC, v, hvC, huv⟩
        have hmesh := meshulam_edge_ineq G' huv
        rcases le_total (graphEta (deleteEdgeGraph G' u v))
            (1 + graphEta (explodeEdgeGraph G' u v)) with hmin | hmin
        · rw [min_eq_left hmin] at hmesh
          have hfin_del : graphEta (deleteEdgeGraph G' u v) < ⊤ := lt_of_le_of_lt hmesh hfin'
          have hcard_lt : ((C' ×ˢ C').filter (fun p => (deleteEdgeGraph G' u v).Adj p.1 p.2)).card < k := by
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro p hp
              rw [Finset.mem_filter] at hp ⊢
              exact ⟨hp.1, hp.2.1⟩
            · intro hEq
              have huv_in : (u, v) ∈ (C' ×ˢ C').filter (fun p => G'.Adj p.1 p.2) :=
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huC, hvC⟩, huv⟩
              have huv_del := hEq ▸ huv_in
              exact (Finset.mem_filter.mp huv_del).2.2 (Or.inl ⟨rfl, rfl⟩)
          have hdisc_del : ∀ a ∈ C', ∀ b, b ∉ C' → ¬ (deleteEdgeGraph G' u v).Adj a b :=
            fun a ha b hb had => hdisc' a ha b hb had.1
          have hih := ih _ hcard_lt V' (deleteEdgeGraph G' u v) C' rfl hC'ne hdisc_del hfin_del
          have hiso : (deleteEdgeGraph G' u v).induce { w : V' | w ∉ C' } ≃g
              G'.induce { w : V' | w ∉ C' } :=
            { toEquiv := Equiv.refl _
              map_rel_iff' := by
                intro a b
                change G'.Adj a.1 b.1 ↔ (G'.Adj a.1 b.1 ∧ ¬ ((a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)))
                have hau : a.1 ≠ u := fun h => a.2 (h ▸ huC)
                have hav : a.1 ≠ v := fun h => a.2 (h ▸ hvC)
                simp [hau, hav] }
          rw [graphEta_congr hiso] at hih
          exact le_trans hih hmesh
        · rw [min_eq_right hmin] at hmesh
          -- Every `w ∉ C'` survives in `explodeEdgeVerts G' u v`!
          have hout_mem : ∀ w : V', w ∉ C' → w ∈ explodeEdgeVerts G' u v := by
            intro w hw
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
            · exact fun h => hw (h ▸ huC)
            · exact fun h => hw (h ▸ hvC)
            · exact hdisc' u huC w hw
            · exact hdisc' v hvC w hw
          let C_rem : Finset { w : V' // w ∈ explodeEdgeVerts G' u v } :=
            Finset.univ.filter (fun x => x.1 ∈ C')
          by_cases hrem : C_rem.Nonempty
          · have hfin_exp : graphEta (explodeEdgeGraph G' u v) < ⊤ := by
              by_contra htop
              rw [not_lt, top_le_iff] at htop
              rw [htop] at hmesh
              simp at hmesh
              exact (ne_of_lt hfin') hmesh
            have hcard_lt : ((C_rem ×ˢ C_rem).filter
                (fun p => (explodeEdgeGraph G' u v).Adj p.1 p.2)).card < k := by
              rw [← hcard]
              let f : { w : V' // w ∈ explodeEdgeVerts G' u v } × { w : V' // w ∈ explodeEdgeVerts G' u v } →
                  V' × V' := fun p => (p.1.1, p.2.1)
              have hsub : ((C_rem ×ˢ C_rem).filter
                  (fun p => (explodeEdgeGraph G' u v).Adj p.1 p.2)).image f ⊂
                  (C' ×ˢ C').filter (fun p => G'.Adj p.1 p.2) := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨?_, ?_⟩
                · intro q hq
                  rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
                  rw [Finset.mem_filter, Finset.mem_product] at hp
                  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, hp.2⟩
                  exact ⟨(Finset.mem_filter.mp hp.1.1).2, (Finset.mem_filter.mp hp.1.2).2⟩
                · intro hEq
                  have huv_in : (u, v) ∈ (C' ×ˢ C').filter (fun p => G'.Adj p.1 p.2) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huC, hvC⟩, huv⟩
                  rcases Finset.mem_image.mp (hEq ▸ huv_in) with ⟨p, _, hp⟩
                  have hpu : p.1.1 = u := congrArg Prod.fst hp
                  exact (Finset.mem_filter.mp p.1.2).2.1 hpu
              have hinj : Function.Injective f := fun p1 p2 h => by
                ext
                · exact congrArg Prod.fst h
                · exact congrArg Prod.snd h
              have hcard_img := Finset.card_image_of_injective
                ((C_rem ×ˢ C_rem).filter (fun p => (explodeEdgeGraph G' u v).Adj p.1 p.2)) hinj
              rw [← hcard_img]
              exact Finset.card_lt_card hsub
            have hdisc_rem : ∀ a ∈ C_rem, ∀ b, b ∉ C_rem → ¬ (explodeEdgeGraph G' u v).Adj a b := by
              intro a ha b hb hadj
              have ha' : a.1 ∈ C' := (Finset.mem_filter.mp ha).2
              have hb' : b.1 ∉ C' := fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              exact hdisc' a.1 ha' b.1 hb' hadj
            have hih := ih _ hcard_lt { w : V' // w ∈ explodeEdgeVerts G' u v }
              (explodeEdgeGraph G' u v) C_rem rfl hrem hdisc_rem hfin_exp
            -- `(explodeEdgeGraph G' u v).induce { x | x ∉ C_rem } ≃g G'.induce { w | w ∉ C' }`!
            have hiso : (explodeEdgeGraph G' u v).induce { x | x ∉ C_rem } ≃g
                G'.induce { w : V' | w ∉ C' } :=
              { toEquiv :=
                { toFun := fun x => ⟨x.1.1, fun h => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
                  invFun := fun w => ⟨⟨w.1, hout_mem w.1 w.2⟩, fun h => w.2 (Finset.mem_filter.mp h).2⟩
                  left_inv := fun x => by ext; rfl
                  right_inv := fun w => by ext; rfl }
                map_rel_iff' := Iff.rfl }
            rw [graphEta_congr hiso] at hih
            have hstep : 1 + graphEta (G'.induce { w : V' | w ∉ C' }) ≤
                1 + graphEta (explodeEdgeGraph G' u v) :=
              le_trans hih (le_add_self)
            exact le_trans hstep hmesh
          · -- `C_rem = ∅`: `explodeEdgeGraph G' u v ≃g G'.induce { w | w ∉ C' }` directly!
            rw [Finset.not_nonempty_iff_eq_empty] at hrem
            have hiso : explodeEdgeGraph G' u v ≃g G'.induce { w : V' | w ∉ C' } :=
              { toEquiv :=
                { toFun := fun x => ⟨x.1, fun h => by
                    have : x ∈ C_rem := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                    rw [hrem] at this
                    exact Finset.notMem_empty _ this⟩
                  invFun := fun w => ⟨w.1, hout_mem w.1 w.2⟩
                  left_inv := fun x => by ext; rfl
                  right_inv := fun w => by ext; rfl }
                map_rel_iff' := Iff.rfl }
            rw [graphEta_congr hiso] at hmesh
            exact hmesh
      · -- No edges inside `C'`: any `u ∈ C'` is isolated in `G'`, contradicting `graphEta G' < ⊤`!
        exfalso
        rcases hC'ne with ⟨u, huC⟩
        have hiso : ∀ w : V', ¬ G'.Adj u w := by
          intro w hadj
          by_cases hwC : w ∈ C'
          · exact hedge ⟨u, huC, w, hwC, hadj⟩
          · exact hdisc' u huC w hwC hadj
        exact (ne_of_lt hfin') (graphEta_eq_top_of_isolated hiso)
  exact hmain _ V G C rfl hCne hdisc hfin

variable {P R : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]

/-- Thin bundle vertices for players in `Q`. -/
abbrev ThinVert (R_p : P → Finset R) (v : R → ℝ) (Q : Finset P) :=
  { u : P × Finset R // u.1 ∈ Q ∧ IsThinBundle R_p v u.1 u.2 }

/-- Conflict graph restricted to thin bundles of players in `Q`. -/
def thinConflictGraph (R_p : P → Finset R) (v : R → ℝ) (Q : Finset P) :
    SimpleGraph (ThinVert R_p v Q) where
  Adj u w := u.1.1 ≠ w.1.1 ∧ ¬ Disjoint u.1.2 w.1.2
  symm := ⟨fun _ _ ⟨hne, hnd⟩ => ⟨hne.symm, fun hd => hnd hd.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- The set `F_Q` of fat items desired by at least one player in `Q`. -/
def fatItemsIn (R_p : P → Finset R) (v : R → ℝ) (Q : Finset P) : Finset R :=
  Finset.univ.filter (fun i => IsFat v i ∧ ∃ p ∈ Q, i ∈ R_p p)

omit [Fintype P] [DecidableEq P] in
lemma mem_fatItemsIn {R_p : P → Finset R} {v : R → ℝ} {Q : Finset P} {i : R} :
    i ∈ fatItemsIn R_p v Q ↔ IsFat v i ∧ ∃ p ∈ Q, i ∈ R_p p := by
  simp [fatItemsIn]

/-- Fat-clique reduction: removing all fat-item singleton cliques from `G[Q]` reduces `η` by at
least `|F_Q|`, leaving the thin conflict graph intact. -/
theorem fat_clique_reduction (R_p : P → Finset R) (v : R → ℝ) (Q : Finset P)
    (hfin : graphEta ((conflictGraph R_p v).induce { u : BundleVert R_p v | u.1.1 ∈ Q }) < ⊤) :
    ((fatItemsIn R_p v Q).card : ℕ∞) + graphEta (thinConflictGraph R_p v Q) ≤
      graphEta ((conflictGraph R_p v).induce { u : BundleVert R_p v | u.1.1 ∈ Q }) := by
  let subVerts (F : Finset R) : Set (BundleVert R_p v) :=
    { u | u.1.1 ∈ Q ∧ ((∀ i ∈ u.1.2, IsThin v i) ∨ ∃ i ∈ F, u.1.2 = {i}) }
  have hind : ∀ (F : Finset R), F ⊆ fatItemsIn R_p v Q →
      graphEta ((conflictGraph R_p v).induce (subVerts F)) < ⊤ →
      (F.card : ℕ∞) + graphEta (thinConflictGraph R_p v Q) ≤
        graphEta ((conflictGraph R_p v).induce (subVerts F)) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _ _
      simp only [Finset.card_empty, Nat.cast_zero, zero_add]
      have hiso : (conflictGraph R_p v).induce (subVerts ∅) ≃g thinConflictGraph R_p v Q :=
        { toEquiv :=
          { toFun := fun x => ⟨x.1.1, x.2.1, x.1.2, by
              rcases x.2.2 with hthin | ⟨i, hi, _⟩
              · exact hthin
              · exact (Finset.notMem_empty _ hi).elim⟩
            invFun := fun u => ⟨⟨u.1, u.2.2.1⟩, u.2.1, Or.inl u.2.2.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
          map_rel_iff' := Iff.rfl }
      rw [graphEta_congr hiso]
    | @insert i F' hiF' ih =>
      intro hsub hfinF
      have hi_fat : i ∈ fatItemsIn R_p v Q := hsub (Finset.mem_insert_self i F')
      rcases mem_fatItemsIn.mp hi_fat with ⟨hfat_i, p0, hp0Q, hiRp0⟩
      let Ci : Finset (subVerts (insert i F')) :=
        Finset.univ.filter (fun x => x.1.1.2 = {i})
      have hCi_ne : Ci.Nonempty := by
        let x0 : subVerts (insert i F') :=
          ⟨⟨(p0, {i}), fat_singleton_isBundle hiRp0 hfat_i⟩, hp0Q,
            Or.inr ⟨i, Finset.mem_insert_self i F', rfl⟩⟩
        exact ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hCi_disc : ∀ x ∈ Ci, ∀ y, y ∉ Ci →
          ¬ ((conflictGraph R_p v).induce (subVerts (insert i F'))).Adj x y := by
        intro x hx y hy hadj
        have hx_eq : x.1.1.2 = {i} := (Finset.mem_filter.mp hx).2
        have hy_ne : y.1.1.2 ≠ {i} := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hnd : ¬ Disjoint ({i} : Finset R) y.1.1.2 := hx_eq ▸ hadj.2
        have hi_in_y : i ∈ y.1.1.2 := by
          by_contra hnot
          exact hnd (Finset.disjoint_singleton_left.mpr hnot)
        exact hy_ne (bundle_eq_singleton_of_fat y.1.2 hi_in_y hfat_i)
      have hdrop := disconnected_component_eta_le
        ((conflictGraph R_p v).induce (subVerts (insert i F'))) Ci hCi_ne hCi_disc hfinF
      have hiso : (((conflictGraph R_p v).induce (subVerts (insert i F'))).induce { y | y ∉ Ci }) ≃g
          (conflictGraph R_p v).induce (subVerts F') :=
        { toEquiv :=
          { toFun := fun y => ⟨y.1.1, y.1.2.1, by
              have hyne : y.1.1.1.2 ≠ {i} := fun h =>
                y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              rcases y.1.2.2 with hthin | ⟨j, hj, hjeq⟩
              · exact Or.inl hthin
              · rcases Finset.mem_insert.mp hj with rfl | hjF'
                · exact (hyne hjeq).elim
                · exact Or.inr ⟨j, hjF', hjeq⟩⟩
            invFun := fun y =>
              ⟨⟨y.1, y.2.1, by
                rcases y.2.2 with hthin | ⟨j, hjF', hjeq⟩
                · exact Or.inl hthin
                · exact Or.inr ⟨j, Finset.mem_insert_of_mem hjF', hjeq⟩⟩,
               fun hyCi => by
                 have hyi : y.1.1.2 = {i} := (Finset.mem_filter.mp hyCi).2
                 rcases y.2.2 with hthin | ⟨j, hjF', hjeq⟩
                 · have := hthin i (hyi ▸ Finset.mem_singleton_self i)
                   unfold IsThin at this; unfold IsFat at hfat_i; linarith
                 · have : j = i := Finset.singleton_injective (hjeq.symm.trans hyi)
                   exact hiF' (this ▸ hjF')⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
          map_rel_iff' := Iff.rfl }
      have hdrop' : 1 + graphEta ((conflictGraph R_p v).induce (subVerts F')) ≤
          graphEta ((conflictGraph R_p v).induce (subVerts (insert i F'))) := by
        refine le_trans (add_le_add_right ?_ 1) hdrop
        exact le_of_eq (graphEta_congr hiso.symm)
      have hfinF' : graphEta ((conflictGraph R_p v).induce (subVerts F')) < ⊤ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop] at hdrop'
        simp at hdrop'
        exact (ne_of_lt hfinF) hdrop'
      have hih := ih (Finset.Subset.trans (Finset.subset_insert i F') hsub) hfinF'
      rw [Finset.card_insert_of_notMem hiF']
      push_cast
      calc
        ((F'.card : ℕ∞) + 1) + graphEta (thinConflictGraph R_p v Q)
            = 1 + ((F'.card : ℕ∞) + graphEta (thinConflictGraph R_p v Q)) := by ring
        _ ≤ 1 + graphEta ((conflictGraph R_p v).induce (subVerts F')) := add_le_add_right hih 1
        _ ≤ graphEta ((conflictGraph R_p v).induce (subVerts (insert i F'))) := hdrop'
  have hall : ∀ u : BundleVert R_p v, u.1.1 ∈ Q → u ∈ subVerts (fatItemsIn R_p v Q) := by
    intro u huQ
    refine ⟨huQ, ?_⟩
    by_cases hthin : ∀ i ∈ u.1.2, IsThin v i
    · exact Or.inl hthin
    · push Not at hthin
      rcases hthin with ⟨i, hi_e, hnot_thin⟩
      have hfat_i : IsFat v i := not_lt.mp hnot_thin
      have hiF : i ∈ fatItemsIn R_p v Q :=
        mem_fatItemsIn.mpr ⟨hfat_i, u.1.1, huQ, u.2.1 hi_e⟩
      exact Or.inr ⟨i, hiF, bundle_eq_singleton_of_fat u.2 hi_e hfat_i⟩
  have hiso_all : (conflictGraph R_p v).induce (subVerts (fatItemsIn R_p v Q)) ≃g
      (conflictGraph R_p v).induce { u : BundleVert R_p v | u.1.1 ∈ Q } :=
    { toEquiv :=
      { toFun := fun u => ⟨u.1, u.2.1⟩
        invFun := fun u => ⟨u.1, hall u.1 u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  have hfin_all : graphEta ((conflictGraph R_p v).induce (subVerts (fatItemsIn R_p v Q))) < ⊤ := by
    rw [graphEta_congr hiso_all]; exact hfin
  have hres := hind (fatItemsIn R_p v Q) Finset.Subset.rfl hfin_all
  rw [graphEta_congr hiso_all] at hres
  exact hres

end FatCliqueReduction

section ThinGraphOperations

variable {P R : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
variable {R_p : P → Finset R} {v : R → ℝ} {Q : Finset P}

/-- A state of the thin conflict graph during allowed deletions and explosions. -/
structure ThinState (R_p : P → Finset R) (v : R → ℝ) (Q : Finset P) where
  verts : Finset (ThinVert R_p v Q)
  adj : ThinVert R_p v Q → ThinVert R_p v Q → Prop
  symm : ∀ {u w}, adj u w → adj w u
  loopless : ∀ u, ¬ adj u u
  sub_verts : ∀ {u w}, adj u w → u ∈ verts ∧ w ∈ verts
  sub_orig : ∀ {u w}, adj u w → (thinConflictGraph R_p v Q).Adj u w

/-- The simple graph represented by a `ThinState`. -/
def stateGraph (st : ThinState R_p v Q) : SimpleGraph { u : ThinVert R_p v Q // u ∈ st.verts } where
  Adj x y := st.adj x.1 y.1
  symm := ⟨fun _ _ h => st.symm h⟩
  loopless := ⟨fun x h => st.loopless x.1 h⟩

/-- Homological connectivity of a `ThinState`. -/
def stateEta (st : ThinState R_p v Q) : ℕ∞ :=
  graphEta (stateGraph st)

/-- Number of directed adjacent pairs in a `ThinState` (used as termination measure). -/
def stateEdgeCount (st : ThinState R_p v Q) : ℕ :=
  (Finset.univ.filter (fun p : ThinVert R_p v Q × ThinVert R_p v Q => st.adj p.1 p.2)).card

/-- Initial state: the entire thin conflict graph `thinConflictGraph R_p v Q`. -/
def initialThinState (R_p : P → Finset R) (v : R → ℝ) (Q : Finset P) : ThinState R_p v Q where
  verts := Finset.univ
  adj := (thinConflictGraph R_p v Q).Adj
  symm := fun h => (thinConflictGraph R_p v Q).adj_symm h
  loopless := fun _ h => (thinConflictGraph R_p v Q).loopless.irrefl _ h
  sub_verts := fun _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  sub_orig := fun h => h

lemma stateEta_initial :
    stateEta (initialThinState R_p v Q) = graphEta (thinConflictGraph R_p v Q) := by
  have hiso : stateGraph (initialThinState R_p v Q) ≃g thinConflictGraph R_p v Q :=
    { toEquiv :=
      { toFun := Subtype.val
        invFun := fun u => ⟨u, Finset.mem_univ _⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  exact graphEta_congr hiso

/-- Delete a single edge `{u, w}` from `st`. -/
def ThinState.deleteEdge (st : ThinState R_p v Q) (u w : ThinVert R_p v Q) : ThinState R_p v Q where
  verts := st.verts
  adj x y := st.adj x y ∧ ¬ ((x = u ∧ y = w) ∨ (x = w ∧ y = u))
  symm := fun ⟨h1, h2⟩ => ⟨st.symm h1, fun h => h2 (h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩))⟩
  loopless := fun x ⟨h1, _⟩ => st.loopless x h1
  sub_verts := fun ⟨h1, _⟩ => st.sub_verts h1
  sub_orig := fun ⟨h1, _⟩ => st.sub_orig h1

/-- Explode edge `{u, w}` in `st`: remove `u`, `w`, and all their neighbors in `st`. -/
def ThinState.explodeEdge (st : ThinState R_p v Q) (u w : ThinVert R_p v Q) : ThinState R_p v Q :=
  let V' := st.verts.filter (fun x => x ≠ u ∧ x ≠ w ∧ ¬ st.adj u x ∧ ¬ st.adj w x)
  { verts := V'
    adj := fun x y => x ∈ V' ∧ y ∈ V' ∧ st.adj x y
    symm := fun ⟨hx, hy, h⟩ => ⟨hy, hx, st.symm h⟩
    loopless := fun x ⟨_, _, h⟩ => st.loopless x h
    sub_verts := fun ⟨hx, hy, _⟩ => ⟨hx, hy⟩
    sub_orig := fun ⟨_, _, h⟩ => st.sub_orig h }

omit [Fintype P] [Fintype R] in
lemma mem_explodeEdge_verts {st : ThinState R_p v Q} {u w x : ThinVert R_p v Q} :
    x ∈ (st.explodeEdge u w).verts ↔
      x ∈ st.verts ∧ x ≠ u ∧ x ≠ w ∧ ¬ st.adj u x ∧ ¬ st.adj w x := by
  simp [ThinState.explodeEdge]

lemma stateEdgeCount_deleteEdge_lt {st : ThinState R_p v Q} {u w : ThinVert R_p v Q}
    (hadj : st.adj u w) :
    stateEdgeCount (st.deleteEdge u w) < stateEdgeCount st := by
  unfold stateEdgeCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2.1⟩
  · intro hEq
    have hin : (u, w) ∈ Finset.univ.filter (fun p : ThinVert R_p v Q × ThinVert R_p v Q => st.adj p.1 p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
    have hdel := hEq ▸ hin
    exact (Finset.mem_filter.mp hdel).2.2 (Or.inl ⟨rfl, rfl⟩)

lemma stateEdgeCount_explodeEdge_lt {st : ThinState R_p v Q} {u w : ThinVert R_p v Q}
    (hadj : st.adj u w) :
    stateEdgeCount (st.explodeEdge u w) < stateEdgeCount st := by
  unfold stateEdgeCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2.2.2⟩
  · intro hEq
    have hin : (u, w) ∈ Finset.univ.filter (fun p : ThinVert R_p v Q × ThinVert R_p v Q => st.adj p.1 p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
    have hexp := hEq ▸ hin
    have hu_in : u ∈ (st.explodeEdge u w).verts := (Finset.mem_filter.mp hexp).2.1
    exact (mem_explodeEdge_verts.mp hu_in).2.1 rfl

omit [Fintype P] [Fintype R] in
/-- Meshulam's edge inequality lifted directly to `ThinState`. -/
lemma stateEta_meshulam (st : ThinState R_p v Q) {u w : ThinVert R_p v Q} (hadj : st.adj u w) :
    min (stateEta (st.deleteEdge u w)) (1 + stateEta (st.explodeEdge u w)) ≤ stateEta st := by
  have hu : u ∈ st.verts := (st.sub_verts hadj).1
  have hw : w ∈ st.verts := (st.sub_verts hadj).2
  let u' : { x : ThinVert R_p v Q // x ∈ st.verts } := ⟨u, hu⟩
  let w' : { x : ThinVert R_p v Q // x ∈ st.verts } := ⟨w, hw⟩
  have hmesh := meshulam_edge_ineq (stateGraph st) (u := u') (v := w') hadj
  have hiso_del : stateGraph (st.deleteEdge u w) ≃g deleteEdgeGraph (stateGraph st) u' w' :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro a b
        change (st.adj a.1 b.1 ∧ ¬ ((a = u' ∧ b = w') ∨ (a = w' ∧ b = u'))) ↔
          (st.adj a.1 b.1 ∧ ¬ ((a.1 = u ∧ b.1 = w) ∨ (a.1 = w ∧ b.1 = u)))
        have ha1 : a = u' ↔ a.1 = u := Subtype.ext_iff
        have hb1 : b = w' ↔ b.1 = w := Subtype.ext_iff
        have ha2 : a = w' ↔ a.1 = w := Subtype.ext_iff
        have hb2 : b = u' ↔ b.1 = u := Subtype.ext_iff
        rw [ha1, hb1, ha2, hb2] }
  have hiso_exp : stateGraph (st.explodeEdge u w) ≃g explodeEdgeGraph (stateGraph st) u' w' :=
    { toEquiv :=
      { toFun := fun x =>
          let hx := mem_explodeEdge_verts.mp x.2
          ⟨⟨x.1, hx.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => hx.2.1 (congrArg Subtype.val h),
            fun h => hx.2.2.1 (congrArg Subtype.val h),
            hx.2.2.2.1, hx.2.2.2.2⟩⟩
        invFun := fun x =>
          let hx := (Finset.mem_filter.mp x.2).2
          ⟨x.1.1, mem_explodeEdge_verts.mpr ⟨x.1.2,
            fun h => hx.1 (Subtype.ext h),
            fun h => hx.2.1 (Subtype.ext h),
            hx.2.2.1, hx.2.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      map_rel_iff' := by
        intro a b
        change st.adj a.1 b.1 ↔
          (a.1 ∈ (st.explodeEdge u w).verts ∧ b.1 ∈ (st.explodeEdge u w).verts ∧ st.adj a.1 b.1)
        simp [a.2, b.2] }
  unfold stateEta
  rw [graphEta_congr hiso_del, graphEta_congr hiso_exp]
  exact hmesh

/-- Allowed sequence of edge deletions and `m` explosions from `st1` to `st2`. -/
inductive AllowedSeq : ThinState R_p v Q → ThinState R_p v Q → ℕ → Prop
  | refl (st : ThinState R_p v Q) : AllowedSeq st st 0
  | del {st1 st2 : ThinState R_p v Q} {u w : ThinVert R_p v Q} {m : ℕ}
      (hadj : st1.adj u w)
      (heta : stateEta (st1.deleteEdge u w) ≤ stateEta st1)
      (hrest : AllowedSeq (st1.deleteEdge u w) st2 m) :
      AllowedSeq st1 st2 m
  | exp {st1 st2 : ThinState R_p v Q} {u w : ThinVert R_p v Q} {m : ℕ}
      (hadj : st1.adj u w)
      (heta : 1 + stateEta (st1.explodeEdge u w) ≤ stateEta st1)
      (hrest : AllowedSeq (st1.explodeEdge u w) st2 m) :
      AllowedSeq st1 st2 (m + 1)

omit [Fintype P] [Fintype R] in
lemma AllowedSeq.trans {st1 st2 st3 : ThinState R_p v Q} {m1 m2 : ℕ}
    (h1 : AllowedSeq st1 st2 m1) (h2 : AllowedSeq st2 st3 m2) :
    AllowedSeq st1 st3 (m1 + m2) := by
  induction h1 with
  | refl _ => simpa using h2
  | del hadj heta _ ih => exact AllowedSeq.del hadj heta (ih h2)
  | exp hadj heta _ ih =>
    have := AllowedSeq.exp hadj heta (ih h2)
    rwa [Nat.add_right_comm] at this

omit [Fintype P] [Fintype R] in
lemma AllowedSeq.eta_le {st1 st2 : ThinState R_p v Q} {m : ℕ}
    (h : AllowedSeq st1 st2 m) :
    (m : ℕ∞) + stateEta st2 ≤ stateEta st1 := by
  induction h with
  | refl _ => simp
  | del _ heta _ ih => exact le_trans ih heta
  | exp _ heta _ ih =>
    push_cast
    calc
      ((_ : ℕ∞) + 1) + stateEta _ = 1 + ((_ : ℕ∞) + stateEta _) := by ring
      _ ≤ 1 + stateEta _ := add_le_add_right ih 1
      _ ≤ stateEta _ := heta

omit [Fintype P] [Fintype R] in
lemma AllowedSeq.verts_subset {st1 st2 : ThinState R_p v Q} {m : ℕ}
    (h : AllowedSeq st1 st2 m) : st2.verts ⊆ st1.verts := by
  induction h with
  | refl _ => exact Finset.Subset.rfl
  | del _ _ _ ih => exact ih
  | exp _ _ _ ih =>
    refine Finset.Subset.trans ih ?_
    intro x hx; exact (mem_explodeEdge_verts.mp hx).1

omit [Fintype P] [Fintype R] in
lemma AllowedSeq.adj_le {st1 st2 : ThinState R_p v Q} {m : ℕ}
    (h : AllowedSeq st1 st2 m) {x y : ThinVert R_p v Q} (hxy : st2.adj x y) :
    st1.adj x y := by
  induction h with
  | refl _ => exact hxy
  | del _ _ _ ih => exact (ih hxy).1
  | exp _ _ _ ih => exact (ih hxy).2.2

lemma AllowedSeq.edgeCount_le {st1 st2 : ThinState R_p v Q} {m : ℕ}
    (h : AllowedSeq st1 st2 m) : stateEdgeCount st2 ≤ stateEdgeCount st1 := by
  induction h with
  | refl _ => exact le_rfl
  | del hadj _ _ ih => exact le_trans ih (le_of_lt (stateEdgeCount_deleteEdge_lt hadj))
  | exp hadj _ _ ih => exact le_trans ih (le_of_lt (stateEdgeCount_explodeEdge_lt hadj))

lemma AllowedSeq.edgeCount_lt_of_pos {st1 st2 : ThinState R_p v Q} {m : ℕ}
    (h : AllowedSeq st1 st2 m) (hm : 1 ≤ m) : stateEdgeCount st2 < stateEdgeCount st1 := by
  induction h with
  | refl _ => omega
  | del hadj _ _ ih => exact lt_trans (ih hm) (stateEdgeCount_deleteEdge_lt hadj)
  | exp hadj _ hrest _ => exact lt_of_le_of_lt hrest.edgeCount_le (stateEdgeCount_explodeEdge_lt hadj)

omit [Fintype P] [Fintype R] in
lemma AllowedSeq.verts_eq_of_zero {st1 st2 : ThinState R_p v Q}
    (h : AllowedSeq st1 st2 0) : st2.verts = st1.verts := by
  generalize hm : (0 : ℕ) = m at h
  induction h with
  | refl _ => rfl
  | del _ _ _ ih => exact ih hm
  | exp _ _ _ _ => omega

/-- A `ThinState` is reduced if every remaining edge is explodable. -/
def IsReduced (st : ThinState R_p v Q) : Prop :=
  ∀ u w, st.adj u w → 1 + stateEta (st.explodeEdge u w) ≤ stateEta st

/-- Every `ThinState` can be reduced via allowed edge deletions (0 explosions), keeping all
vertices intact. -/
lemma exists_reduced (st : ThinState R_p v Q) :
    ∃ st' : ThinState R_p v Q, AllowedSeq st st' 0 ∧ st'.verts = st.verts ∧ IsReduced st' := by
  induction hn : stateEdgeCount st using Nat.strong_induction_on generalizing st with
  | ind n ih =>
    by_cases hdel : ∃ u w, st.adj u w ∧ stateEta (st.deleteEdge u w) ≤ stateEta st
    · rcases hdel with ⟨u, w, hadj, heta⟩
      have hlt : stateEdgeCount (st.deleteEdge u w) < n := hn ▸ stateEdgeCount_deleteEdge_lt hadj
      rcases ih _ hlt (st.deleteEdge u w) rfl with ⟨st', hseq, hverts, hred⟩
      exact ⟨st', AllowedSeq.del hadj heta hseq, hverts, hred⟩
    · push Not at hdel
      refine ⟨st, AllowedSeq.refl st, rfl, ?_⟩
      intro u w hadj
      have hgt : stateEta st < stateEta (st.deleteEdge u w) := hdel u w hadj
      have hmesh := stateEta_meshulam st hadj
      rcases le_total (stateEta (st.deleteEdge u w)) (1 + stateEta (st.explodeEdge u w)) with hle | hle
      · rw [min_eq_left hle] at hmesh
        exact (not_lt_of_ge hmesh hgt).elim
      · rwa [min_eq_right hle] at hmesh

/-- If `stateEta st < ⊤`, then no vertex in `st` is isolated. -/
lemma exists_neighbor_of_eta_lt_top {st : ThinState R_p v Q} (hfin : stateEta st < ⊤)
    {u : ThinVert R_p v Q} (hu : u ∈ st.verts) :
    ∃ w : ThinVert R_p v Q, st.adj u w := by
  by_contra hnone
  push Not at hnone
  have hiso : ∀ y : { x : ThinVert R_p v Q // x ∈ st.verts }, ¬ (stateGraph st).Adj ⟨u, hu⟩ y :=
    fun y => hnone y.1
  have htop : stateEta st = ⊤ := graphEta_eq_top_of_isolated hiso
  exact (ne_of_lt hfin) htop

/-- Cover invariant: `W` meets every removed thin bundle. -/
def CoversRemoved (st : ThinState R_p v Q) (W : Finset R) : Prop :=
  ∀ u : ThinVert R_p v Q, u ∉ st.verts → ¬ Disjoint u.1.2 W

omit [Fintype P] [Fintype R] in
lemma survives_of_disjoint {st : ThinState R_p v Q} {W : Finset R}
    (hcov : CoversRemoved st W) {u : ThinVert R_p v Q} (hdisj : Disjoint u.1.2 W) :
    u ∈ st.verts := by
  by_contra hnot
  exact hcov u hnot hdisj

omit [Fintype P] [Fintype R] in
/-- Exploding `(u, w)` only removes bundles meeting `u.bundle ∪ w.bundle`. -/
lemma explode_removed_cover {st : ThinState R_p v Q} {u w : ThinVert R_p v Q}
    {x : ThinVert R_p v Q} (hx : x ∈ st.verts) (hx_rem : x ∉ (st.explodeEdge u w).verts) :
    ¬ Disjoint x.1.2 (u.1.2 ∪ w.1.2) := by
  rw [mem_explodeEdge_verts] at hx_rem
  push Not at hx_rem
  have hor := hx_rem hx
  by_cases hxu : x = u
  · subst hxu
    rcases bundle_nonempty x.2.2.1 with ⟨i, hi⟩
    intro hd
    exact Finset.disjoint_left.mp hd hi (Finset.mem_union_left _ hi)
  · by_cases hxw : x = w
    · subst hxw
      rcases bundle_nonempty x.2.2.1 with ⟨i, hi⟩
      intro hd
      exact Finset.disjoint_left.mp hd hi (Finset.mem_union_right _ hi)
    · by_cases hau : st.adj u x
      · have hnd := (st.sub_orig hau).2
        intro hd
        exact hnd (Finset.disjoint_of_subset_right Finset.subset_union_left hd).symm
      · have haw : st.adj w x := hor hxu hxw hau
        have hnd := (st.sub_orig haw).2
        intro hd
        exact hnd (Finset.disjoint_of_subset_right Finset.subset_union_right hd).symm

omit [Fintype P] [Fintype R] in
/-- Omitting an item `i ∈ u.bundle` that belongs to no current neighbor of `u` still covers
exploding `(u, w)`. -/
lemma explode_removed_cover_omit {st : ThinState R_p v Q} {u w : ThinVert R_p v Q}
    {i : R} (hiu : i ∈ u.1.2) (hno : ∀ y, st.adj u y → i ∉ y.1.2)
    {x : ThinVert R_p v Q} (hx : x ∈ st.verts) (hx_rem : x ∉ (st.explodeEdge u w).verts) :
    ¬ Disjoint x.1.2 (u.1.2.erase i ∪ w.1.2) := by
  rw [mem_explodeEdge_verts] at hx_rem
  push Not at hx_rem
  have hor := hx_rem hx
  by_cases hxu : x = u
  · subst hxu
    have hcard : 2 ≤ x.1.2.card := thinBundle_card_ge_two x.2.2
    have hne : (x.1.2.erase i).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hiu]; omega)
    rcases hne with ⟨j, hj⟩
    intro hd
    exact Finset.disjoint_left.mp hd (Finset.mem_of_mem_erase hj) (Finset.mem_union_left _ hj)
  · by_cases hxw : x = w
    · subst hxw
      rcases bundle_nonempty x.2.2.1 with ⟨j, hj⟩
      intro hd
      exact Finset.disjoint_left.mp hd hj (Finset.mem_union_right _ hj)
    · by_cases hau : st.adj u x
      · have hnd := (st.sub_orig hau).2
        have hix : i ∉ x.1.2 := hno x hau
        intro hd
        apply hnd
        rw [Finset.disjoint_left]
        intro j hju hjx
        have hji : j ≠ i := fun h => hix (h ▸ hjx)
        exact Finset.disjoint_left.mp hd hjx (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hji, hju⟩))
      · have haw : st.adj w x := hor hxu hxw hau
        have hnd := (st.sub_orig haw).2
        intro hd
        exact hnd (Finset.disjoint_of_subset_right Finset.subset_union_right hd).symm

/-- Stopping condition for a pricing phase with item pricing function `price`. -/
def PhaseStopped (price : ℝ → ℝ) (st : ThinState R_p v Q) (W : Finset R) : Prop :=
  IsReduced st ∧
  ∀ (st' : ThinState R_p v Q) (m : ℕ) (U : Finset R),
    1 ≤ m →
    AllowedSeq st st' m →
    (∀ i ∈ U, IsThin v i) →
    (∀ x ∈ st.verts, x ∉ st'.verts → ¬ Disjoint x.1.2 (W ∪ U)) →
    M_const * (m : ℝ) < ∑ i ∈ U \ W, price (v i)

omit [Fintype P] [Fintype R] in
lemma phaseStopped_contra_sdiff {price : ℝ → ℝ} {st st' : ThinState R_p v Q} {W U : Finset R}
    {m : ℕ} (hstop : PhaseStopped price st W) (hm : 1 ≤ m) (hseq : AllowedSeq st st' m)
    (hthin : ∀ i ∈ U, IsThin v i)
    (hcov : ∀ x ∈ st.verts, x ∉ st'.verts → ¬ Disjoint x.1.2 (W ∪ U))
    (hcost : ∑ i ∈ U \ W, price (v i) ≤ M_const * (m : ℝ)) : False :=
  not_lt_of_ge hcost (hstop.2 st' m U hm hseq hthin hcov)

omit [Fintype P] [Fintype R] in
lemma phaseStopped_contra {price : ℝ → ℝ} (hprice_nn : ∀ x, 0 ≤ x → 0 ≤ price x)
    (hv : ∀ i, 0 ≤ v i) {st st' : ThinState R_p v Q} {W C : Finset R} {m : ℕ}
    (hstop : PhaseStopped price st W) (hm : 1 ≤ m) (hseq : AllowedSeq st st' m)
    (hthin : ∀ i ∈ C, IsThin v i)
    (hcov : ∀ x ∈ st.verts, x ∉ st'.verts → ¬ Disjoint x.1.2 C)
    (hcost : ∑ i ∈ C, price (v i) ≤ M_const * (m : ℝ)) : False := by
  refine phaseStopped_contra_sdiff hstop hm hseq hthin ?_ ?_
  · intro x hx hrem hd
    exact hcov x hx hrem (Finset.disjoint_of_subset_right Finset.subset_union_right hd)
  · refine le_trans ?_ hcost
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun i _ _ => hprice_nn (v i) (hv i))

/-- Execute a single pricing phase to termination by strong induction on `stateEdgeCount`. -/
theorem run_phase (price : ℝ → ℝ) (_hprice_nn : ∀ x, 0 ≤ x → 0 ≤ price x)
    (_hv : ∀ i, 0 ≤ v i) (st0 : ThinState R_p v Q) (W0 : Finset R)
    (hcov0 : CoversRemoved st0 W0) (hthin0 : ∀ i ∈ W0, IsThin v i) :
    ∃ (st1 : ThinState R_p v Q) (W1 : Finset R) (m : ℕ),
      AllowedSeq st0 st1 m ∧
      W0 ⊆ W1 ∧
      (∀ i ∈ W1, IsThin v i) ∧
      CoversRemoved st1 W1 ∧
      (∑ i ∈ W1 \ W0, price (v i) ≤ M_const * (m : ℝ)) ∧
      PhaseStopped price st1 W1 := by
  induction hn : stateEdgeCount st0 using Nat.strong_induction_on generalizing st0 W0 with
  | ind n ih =>
    -- First reduce `st0` to `st_r` (0 explosions, preserves `verts`).
    rcases exists_reduced st0 with ⟨st_r, hred_seq, hred_verts, hred⟩
    have hcov_r : CoversRemoved st_r W0 := fun u hu => hcov0 u (hred_verts ▸ hu)
    by_cases hstep : ∃ (st' : ThinState R_p v Q) (m : ℕ) (U : Finset R),
        1 ≤ m ∧ AllowedSeq st_r st' m ∧ (∀ i ∈ U, IsThin v i) ∧
        (∀ x ∈ st_r.verts, x ∉ st'.verts → ¬ Disjoint x.1.2 (W0 ∪ U)) ∧
        ∑ i ∈ U \ W0, price (v i) ≤ M_const * (m : ℝ)
    · rcases hstep with ⟨st', m1, U, hm1, hseq1, hU_thin, hU_cov, hU_cost⟩
      have hlt : stateEdgeCount st' < n := by
        rw [← hn]
        exact lt_of_lt_of_le (hseq1.edgeCount_lt_of_pos hm1) hred_seq.edgeCount_le
      let W' := W0 ∪ (U \ W0)
      have hW'_eq : W' = W0 ∪ U := Finset.union_sdiff_self_eq_union
      have hcov' : CoversRemoved st' W' := by
        intro u hu
        rw [hW'_eq]
        by_cases hur : u ∈ st_r.verts
        · exact hU_cov u hur hu
        · intro hd
          exact hcov_r u hur (Finset.disjoint_of_subset_right Finset.subset_union_left hd)
      have hthin' : ∀ i ∈ W', IsThin v i := by
        intro i hi
        rw [hW'_eq, Finset.mem_union] at hi
        rcases hi with h0 | hU
        · exact hthin0 i h0
        · exact hU_thin i hU
      rcases ih _ hlt st' W' hcov' hthin' rfl with
        ⟨st1, W1, m2, hseq2, hW'_sub, hW1_thin, hcov1, hcost2, hstop1⟩
      have hW0_sub_W' : W0 ⊆ W' := Finset.subset_union_left
      refine ⟨st1, W1, m1 + m2, ?_, Finset.Subset.trans hW0_sub_W' hW'_sub, hW1_thin, hcov1, ?_, hstop1⟩
      · have htot := (hred_seq.trans hseq1).trans hseq2
        simpa using htot
      · have hsplit : W1 \ W0 = (W1 \ W') ∪ (U \ W0) := by
          ext i
          simp only [W', Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hi1, hi0⟩
            by_cases hiU : i ∈ U
            · exact Or.inr ⟨hiU, hi0⟩
            · exact Or.inl ⟨hi1, by tauto⟩
          · rintro (⟨hi1, hni⟩ | ⟨hiU, hi0⟩)
            · exact ⟨hi1, fun h0 => hni (Or.inl h0)⟩
            · exact ⟨hW'_sub (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hiU, hi0⟩)), hi0⟩
        have hdisj_s : Disjoint (W1 \ W') (U \ W0) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          exact (Finset.mem_sdiff.mp hi1).2 (Finset.mem_union_right _ hi2)
        rw [hsplit, Finset.sum_union hdisj_s]
        push_cast
        linarith
    · push Not at hstep
      refine ⟨st_r, W0, 0, hred_seq, Finset.Subset.rfl, hthin0, hcov_r, ?_, ⟨hred, hstep⟩⟩
      simp

end ThinGraphOperations

section StoppingLemmas

variable {P R : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
variable {R_p : P → Finset R} {v : R → ℝ} {Q : Finset P}

omit [Fintype R] [DecidableEq R] in
/-- Helper: sum of a bounded price function over a Finset. -/
private lemma sum_price_le_slope (v : R → ℝ) (f : ℝ → ℝ) (L : ℝ) (hf : ∀ x, f x ≤ L * x)
    (S : Finset R) :
    ∑ i ∈ S, f (v i) ≤ L * setVal v S := by
  unfold setVal
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hf (v i))

/-- Lemma 4.1 (First stopping lemma): at the end of Phase A, no player `p ∈ Q` has two uncovered
thin items `a, b` (`a ≠ b`, `v b ≤ v a`, `37/20 < v a + v b`) together with other uncovered thin
items `O` of total value in `[1 - v b, 2/5]`. -/
theorem first_stopping_lemma (hv : ∀ i, 0 ≤ v i)
    {stA : ThinState R_p v Q} {WA : Finset R}
    (hfin : stateEta stA < ⊤) (hcov : CoversRemoved stA WA)
    (hstop : PhaseStopped P_A stA WA)
    {p : P} (hpQ : p ∈ Q) {a b : R} (hab_ne : a ≠ b)
    (haR : a ∈ R_p p) (hbR : b ∈ R_p p)
    (ha_thin : IsThin v a) (hb_thin : IsThin v b)
    (ha_unc : a ∉ WA) (hb_unc : b ∉ WA)
    (hba : v b ≤ v a) (hsum_gt : 37 / 20 < v a + v b)
    {O : Finset R} (hOR : O ⊆ R_p p) (hO_thin : ∀ i ∈ O, IsThin v i)
    (hO_unc : Disjoint O WA) (haO : a ∉ O) (hbO : b ∉ O)
    (hO_ge : 1 - v b ≤ setVal v O) (hO_le : setVal v O ≤ 2 / 5) : False := by
  have hva_lt1 : v a < 1 := ha_thin
  have hvb_lt1 : v b < 1 := hb_thin
  have hva_gt : 37 / 40 < v a := by linarith
  have hvb_gt : 17 / 20 < v b := by linarith
  set δ : ℝ := 1 - v b with hδ_def
  have hδ_pos : 0 < δ := by linarith
  have hδ_lt : δ < 3 / 20 := by linarith
  -- Choose `S ⊆ O` for threshold `δ`.
  rcases exists_good_subset_ge hδ_pos hO_ge with ⟨S, hSO, hSge, hSmin, hSgood⟩
  have hS_le : setVal v S ≤ 2 / 5 := le_trans (setVal_mono hv hSO) hO_le
  have hSb_not : b ∉ S := fun h => hbO (hSO h)
  have hSa_not : a ∉ S := fun h => haO (hSO h)
  -- `P_A(S) ≤ max (1/2) (4 * δ)` and `P_A(S) ≤ 3/5`.
  have hPA_S_max : ∑ i ∈ S, P_A (v i) ≤ max (1 / 2 : ℝ) (4 * δ) := by
    rcases hSgood with hcard1 | ⟨_, hSlt2⟩
    · rcases Finset.card_eq_one.mp hcard1 with ⟨x, rfl⟩
      rw [Finset.sum_singleton]
      have hvx : v x ≤ 2 / 5 := by simpa [setVal] using hS_le
      exact le_trans (P_A_le_U_of_le hvx) (le_max_left _ _)
    · have h1 := sum_price_le_slope v P_A LA_const P_A_le_LA S
      unfold LA_const at h1
      exact le_trans (by linarith) (le_max_right _ _)
  have hPA_S_le : ∑ i ∈ S, P_A (v i) ≤ 3 / 5 :=
    le_trans hPA_S_max (max_le (by norm_num) (by linarith))
  -- Choose `S_a ⊆ S` for threshold `1 - v a ≤ δ`.
  have h1a_pos : 0 < 1 - v a := by linarith
  have h1a_le_S : 1 - v a ≤ setVal v S := by linarith
  rcases exists_good_subset_ge h1a_pos h1a_le_S with ⟨Sa, hSaS, hSage, hSamin, hSagood⟩
  have hPA_Sa : ∑ i ∈ Sa, P_A (v i) ≤ 1 / 2 := by
    rcases hSagood with hcard1 | ⟨_, hSalt2⟩
    · rcases Finset.card_eq_one.mp hcard1 with ⟨x, rfl⟩
      rw [Finset.sum_singleton]
      have hvx : v x ≤ 2 / 5 := by
        have h1 : setVal v {x} ≤ setVal v S := setVal_mono hv hSaS
        simpa [setVal] using le_trans h1 hS_le
      exact P_A_le_U_of_le hvx
    · have h1 := sum_price_le_slope v P_A LA_const P_A_le_LA Sa
      unfold LA_const at h1
      linarith
  -- Construct the three surviving thin bundles `e_a, e_b, ab` of player `p`.
  have hmk_bundle : ∀ {x : R} {T : Finset R},
      x ∈ R_p p → IsThin v x → x ∉ T → T ⊆ O →
      1 - v x ≤ setVal v T → (∀ U ⊂ T, setVal v U < 1 - v x) →
      IsThinBundle R_p v p (insert x T) := by
    intro x T hxR hxthin hxT hTO hTge hTmin
    refine ⟨(isBundle_iff_erase_lt hv).mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · exact Finset.insert_subset hxR (Finset.Subset.trans hTO hOR)
    · rw [setVal_insert v hxT]; linarith
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyT
      · rw [Finset.erase_insert hxT]
        have := le_trans (setVal_mono hv hTO) hO_le
        linarith
      · have hyne : y ≠ x := fun h => hxT (h ▸ hyT)
        rw [Finset.erase_insert_of_ne hyne.symm, setVal_insert v (fun h => hxT (Finset.mem_of_mem_erase h))]
        have hlt := hTmin (T.erase y) (Finset.erase_ssubset hyT)
        linarith
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyT
      · exact hxthin
      · exact hO_thin y (hTO hyT)
  let eb : ThinVert R_p v Q :=
    ⟨(p, insert b S), hpQ, hmk_bundle hbR hb_thin hSb_not hSO hSge hSmin⟩
  let ea : ThinVert R_p v Q :=
    ⟨(p, insert a Sa), hpQ,
      hmk_bundle haR ha_thin (fun h => hSa_not (hSaS h)) (Finset.Subset.trans hSaS hSO) hSage hSamin⟩
  have hab_thin : IsThinBundle R_p v p {a, b} := by
    refine ⟨(isBundle_iff_erase_lt hv).mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    · rw [setVal_insert v (Finset.notMem_singleton.mpr hab_ne), setVal_singleton]; linarith
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy | hy
      · rw [hy, Finset.erase_insert (Finset.notMem_singleton.mpr hab_ne), setVal_singleton]; exact hvb_lt1
      · have h1 : ({a, b} : Finset R).erase b = {a} := by
          ext z
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hzb, hza | hzb'⟩
            · exact hza
            · exact (hzb hzb').elim
          · rintro rfl
            exact ⟨hab_ne, Or.inl rfl⟩
        rw [hy, h1, setVal_singleton]; exact hva_lt1
    · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
  let ab : ThinVert R_p v Q := ⟨(p, {a, b}), hpQ, hab_thin⟩
  have hea_in : ea ∈ stA.verts := survives_of_disjoint hcov (by
    rw [Finset.disjoint_insert_left]
    exact ⟨ha_unc, Finset.disjoint_of_subset_left (Finset.Subset.trans hSaS hSO) hO_unc⟩)
  have heb_in : eb ∈ stA.verts := survives_of_disjoint hcov (by
    rw [Finset.disjoint_insert_left]
    exact ⟨hb_unc, Finset.disjoint_of_subset_left hSO hO_unc⟩)
  have hab_in : ab ∈ stA.verts := survives_of_disjoint hcov (by
    rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨ha_unc, hb_unc⟩)
  -- Two copies of `{a, b}` cannot be adjacent in `stA`.
  have hno_adj_ab : ∀ h : ThinVert R_p v Q, h.1.2 = {a, b} → ¬ stA.adj h ab := by
    intro h hh hadj
    have hexp_seq : AllowedSeq stA (stA.explodeEdge h ab) 1 :=
      AllowedSeq.exp hadj (hstop.1 h ab hadj) (AllowedSeq.refl _)
    refine phaseStopped_contra (fun _ hx => P_A_nonneg hx) hv hstop le_rfl hexp_seq (C := {a, b}) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    · intro x hx hrem
      have := explode_removed_cover hx hrem
      rwa [hh, show ab.1.2 = {a, b} from rfl, Finset.union_self] at this
    · rw [Finset.sum_pair hab_ne]
      have h1 := P_A_le_A_const (v a)
      have h2 := P_A_le_A_const (v b)
      unfold A_const at h1 h2
      unfold M_const
      push_cast; linarith
  -- Remainder price bound: for any thin bundle `h` containing `a` (resp. `b`), `P_A(h \ {a}) ≤ A` (resp. `h \ {b}`).
  have hrem_price : ∀ {x : R} (hx_gt : 17 / 20 < v x) (h : ThinVert R_p v Q),
      x ∈ h.1.2 → ∑ i ∈ h.1.2.erase x, P_A (v i) ≤ A_const := by
    intro x hx_gt h hx
    have hc2 : 2 ≤ h.1.2.card := thinBundle_card_ge_two h.2.2
    by_cases hc3 : 3 ≤ h.1.2.card
    · have hlt := thinBundle_erase_val_lt_two_mul h.2.2 hx hc3
      have h1 := sum_price_le_slope v P_A LA_const P_A_le_LA (h.1.2.erase x)
      unfold LA_const at h1
      unfold A_const
      linarith
    · have hc2eq : h.1.2.card = 2 := by omega
      have hcard1 : (h.1.2.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx]; omega
      rcases Finset.card_eq_one.mp hcard1 with ⟨y, hy⟩
      rw [hy, Finset.sum_singleton]
      exact P_A_le_A_const (v y)
  -- Helper: proper remainder `h \ e` of an adjacent bundle has `P_A(h \ e) ≤ LA_const = 2`.
  have hdiff_price : ∀ {u h : ThinVert R_p v Q}, ¬ Disjoint u.1.2 h.1.2 →
      ∑ i ∈ h.1.2 \ u.1.2, P_A (v i) ≤ LA_const := by
    intro u h hnd
    have hss : h.1.2 \ u.1.2 ⊂ h.1.2 := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro hEq
      apply hnd
      rw [Finset.disjoint_right]
      intro y hyh hyu
      exact (Finset.mem_sdiff.mp (hEq.symm ▸ hyh)).2 hyu
    have hlt1 : setVal v (h.1.2 \ u.1.2) < 1 := h.2.2.1.2.2 _ hss
    have h1 := sum_price_le_slope v P_A LA_const P_A_le_LA (h.1.2 \ u.1.2)
    unfold LA_const at h1 ⊢
    linarith
  -- Helper: `∑ i ∈ X ∪ Y, P_A (v i) ≤ ∑ X + ∑ Y`.
  have hPA_union : ∀ X Y : Finset R,
      ∑ i ∈ X ∪ Y, P_A (v i) ≤ (∑ i ∈ X, P_A (v i)) + ∑ i ∈ Y, P_A (v i) := by
    intro X Y
    have h1 := Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := fun i => P_A (v i))
    have h2 : 0 ≤ ∑ i ∈ X ∩ Y, P_A (v i) := Finset.sum_nonneg (fun i _ => P_A_nonneg (hv i))
    linarith
  -- Case split starting from `e_a`!
  by_cases hcase1 : ∀ h : ThinVert R_p v Q, stA.adj ea h → a ∉ h.1.2
  · -- Case 1: No neighbor of `e_a` contains `a`. Explode `e_a` with any neighbor `h`, omitting `a`.
    rcases exists_neighbor_of_eta_lt_top hfin hea_in with ⟨h, hadj⟩
    have hexp : AllowedSeq stA (stA.explodeEdge ea h) 1 :=
      AllowedSeq.exp hadj (hstop.1 ea h hadj) (AllowedSeq.refl _)
    have hcov_eq : ea.1.2.erase a ∪ h.1.2 = Sa ∪ (h.1.2 \ ea.1.2) := by
      have hea_er : ea.1.2.erase a = Sa := Finset.erase_insert (fun x => hSa_not (hSaS x))
      rw [hea_er]
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (h1 | h2)
        · exact Or.inl h1
        · by_cases hxSa : x ∈ Sa
          · exact Or.inl hxSa
          · refine Or.inr ⟨h2, ?_⟩
            intro hxea
            rcases Finset.mem_insert.mp hxea with rfl | hxSa'
            · exact hcase1 h hadj h2
            · exact hxSa hxSa'
      · rintro (h1 | ⟨h2, _⟩)
        · exact Or.inl h1
        · exact Or.inr h2
    refine phaseStopped_contra (fun _ hx => P_A_nonneg hx) hv hstop le_rfl hexp
      (C := Sa ∪ (h.1.2 \ ea.1.2)) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact hO_thin i (hSO (hSaS h1))
      · exact h.2.2.2 i (Finset.mem_sdiff.mp h2).1
    · intro x hx hrem
      rw [← hcov_eq]
      exact explode_removed_cover_omit (Finset.mem_insert_self a Sa) hcase1 hx hrem
    · have h1 := hPA_union Sa (h.1.2 \ ea.1.2)
      have h2 := hdiff_price (stA.sub_orig hadj).2
      unfold LA_const at h2
      unfold M_const
      push_cast; linarith
  · push Not at hcase1
    rcases hcase1 with ⟨h, hadj, ha_h⟩
    by_cases hcase2 : ¬ Disjoint h.1.2 S
    · -- Case 2: Neighbor `h` of `e_a` contains `a` and meets `S`.
      have hexp : AllowedSeq stA (stA.explodeEdge ea h) 1 :=
        AllowedSeq.exp hadj (hstop.1 ea h hadj) (AllowedSeq.refl _)
      have hsub_cov : ea.1.2 ∪ h.1.2 ⊆ insert a S ∪ h.1.2.erase a := by
        intro x hx
        rw [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        rcases Finset.mem_union.mp hx with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | hxSa
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (hSaS hxSa))
        · by_cases hxa : x = a
          · exact Or.inl (Or.inl hxa)
          · exact Or.inr ⟨hxa, h2⟩
      by_cases hc3 : 3 ≤ h.1.2.card
      · have hlt := thinBundle_erase_val_lt_two_mul h.2.2 ha_h hc3
        have hrem_a : ∑ i ∈ h.1.2.erase a, P_A (v i) < 3 / 10 := by
          have h1 := sum_price_le_slope v P_A LA_const P_A_le_LA (h.1.2.erase a)
          unfold LA_const at h1; linarith
        refine phaseStopped_contra (fun _ hx => P_A_nonneg hx) hv hstop le_rfl hexp
          (C := insert a S ∪ h.1.2.erase a) ?_ ?_ ?_
        · intro i hi
          rcases Finset.mem_union.mp hi with h1 | h2
          · rcases Finset.mem_insert.mp h1 with rfl | hiS
            · exact ha_thin
            · exact hO_thin i (hSO hiS)
          · exact h.2.2.2 i (Finset.mem_of_mem_erase h2)
        · intro x hx hrem hd
          exact explode_removed_cover hx hrem (Finset.disjoint_of_subset_right hsub_cov hd)
        · have h1 := hPA_union (insert a S) (h.1.2.erase a)
          rw [Finset.sum_insert hSa_not] at h1
          have h2 := P_A_le_A_const (v a)
          unfold A_const at h2
          unfold M_const
          push_cast; linarith
      · -- `|h| = 2`, and `h` meets `S` and contains `a` (`a ∉ S`), so `h ⊆ insert a S`!
        have hc2 : h.1.2.card = 2 := by have := thinBundle_card_ge_two h.2.2; omega
        rw [Finset.not_disjoint_iff] at hcase2
        rcases hcase2 with ⟨s0, hs0_h, hs0_S⟩
        have hs0_ne_a : s0 ≠ a := fun hEq => hSa_not (hEq ▸ hs0_S)
        have hh_eq : h.1.2 = {a, s0} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> assumption
          · rw [Finset.card_pair hs0_ne_a.symm, hc2]
        have hsub2 : ea.1.2 ∪ h.1.2 ⊆ insert a S := by
          intro x hx
          rcases Finset.mem_union.mp hx with h1 | h2
          · rcases Finset.mem_insert.mp h1 with rfl | hxSa
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hSaS hxSa)
          · rw [hh_eq] at h2
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hs0_S
        refine phaseStopped_contra (fun _ hx => P_A_nonneg hx) hv hstop le_rfl hexp
          (C := insert a S) ?_ ?_ ?_
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · exact ha_thin
          · exact hO_thin i (hSO hiS)
        · intro x hx hrem hd
          exact explode_removed_cover hx hrem (Finset.disjoint_of_subset_right hsub2 hd)
        · rw [Finset.sum_insert hSa_not]
          have h2 := P_A_le_A_const (v a)
          unfold A_const at h2
          unfold M_const
          push_cast; linarith
    · push Not at hcase2
      by_cases hcase3 : b ∈ h.1.2
      · -- Case 3: `h` contains `a` and `b`, so `h = {a, b}`. Explode `(e_a, h)`, `ab` survives, reduce and explode `ab`!
        have hh_eq : h.1.2 = {a, b} := by
          by_contra hne
          have hss : {a, b} ⊂ h.1.2 := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, Ne.symm hne⟩
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> assumption
          have hlt := h.2.2.1.2.2 _ hss
          rw [setVal_insert v (Finset.notMem_singleton.mpr hab_ne), setVal_singleton] at hlt
          linarith
        let st1 := stA.explodeEdge ea h
        have hseq1 : AllowedSeq stA st1 1 :=
          AllowedSeq.exp hadj (hstop.1 ea h hadj) (AllowedSeq.refl _)
        have hab_in1 : ab ∈ st1.verts := by
          rw [mem_explodeEdge_verts]
          refine ⟨hab_in, ?_, ?_, ?_, ?_⟩
          · intro hEq
            have hb_ea : b ∈ ea.1.2 := by
              have : b ∈ ab.1.2 := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
              rw [hEq] at this; exact this
            rcases Finset.mem_insert.mp hb_ea with hba' | hbSa
            · exact hab_ne hba'.symm
            · exact hSb_not (hSaS hbSa)
          · intro hEq
            have hp_ne := (stA.sub_orig hadj).1
            exact hp_ne (by rw [← hEq])
          · intro hadj'; exact (stA.sub_orig hadj').1 rfl
          · exact hno_adj_ab h hh_eq
        rcases exists_reduced st1 with ⟨st2, hseq_red, hverts2, hred2⟩
        have hfin2 : stateEta st2 < ⊤ := by
          have hle := (hseq1.trans hseq_red).eta_le
          by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop] at hle
          simp at hle; exact (ne_of_lt hfin) hle
        rcases exists_neighbor_of_eta_lt_top hfin2 (hverts2 ▸ hab_in1) with ⟨h', hadj'⟩
        let st3 := st2.explodeEdge ab h'
        have hseq3 : AllowedSeq stA st3 2 := by
          have h2 := hseq1.trans (hseq_red.trans (AllowedSeq.exp hadj' (hred2 ab h' hadj') (AllowedSeq.refl _)))
          simpa using h2
        -- Cover: `{a, b} ∪ Sa ∪ (h' \ {a, b})`.
        let C3 : Finset R := {a, b} ∪ Sa ∪ (h'.1.2 \ ab.1.2)
        refine phaseStopped_contra (fun _ hx => P_A_nonneg hx) hv hstop (by omega) hseq3 (C := C3) ?_ ?_ ?_
        · intro i hi
          rcases Finset.mem_union.mp hi with h1 | h2
          · rcases Finset.mem_union.mp h1 with h11 | h12
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h11
              rcases h11 with rfl | rfl <;> assumption
            · exact hO_thin i (hSO (hSaS h12))
          · exact h'.2.2.2 i (Finset.mem_sdiff.mp h2).1
        · intro x hx hrem
          by_cases hx1 : x ∈ st1.verts
          · have hx2 : x ∈ st2.verts := hverts2 ▸ hx1
            have hrem2 := explode_removed_cover hx2 hrem
            intro hd
            apply hrem2
            refine Finset.disjoint_of_subset_right ?_ hd
            intro y hy
            rcases Finset.mem_union.mp hy with hyab | hyh'
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hyab)
            · by_cases hyab' : y ∈ ab.1.2
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hyab')
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyh', hyab'⟩)
          · have hrem1 := explode_removed_cover hx hx1
            intro hd
            apply hrem1
            refine Finset.disjoint_of_subset_right ?_ hd
            intro y hy
            rcases Finset.mem_union.mp hy with hyea | hyh
            · rcases Finset.mem_insert.mp hyea with rfl | hySa
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hySa)
            · rw [hh_eq] at hyh
              exact Finset.mem_union_left _ (Finset.mem_union_left _ hyh)
        · have h1 := hPA_union ({a, b} ∪ Sa) (h'.1.2 \ ab.1.2)
          have h2 := hPA_union {a, b} Sa
          have h3 : ∑ i ∈ ({a, b} : Finset R), P_A (v i) ≤ 2 * A_const := by
            rw [Finset.sum_pair hab_ne]
            linarith [P_A_le_A_const (v a), P_A_le_A_const (v b)]
          have h4 := hdiff_price (st2.sub_orig hadj').2
          unfold A_const at h3
          unfold LA_const at h4
          unfold M_const
          push_cast; linarith
      · -- Case 4: `h` contains `a` and avoids `{b} ∪ S`! Explode `(e_a, h)`; `e_b` survives!
        let st1 := stA.explodeEdge ea h
        have hseq1 : AllowedSeq stA st1 1 :=
          AllowedSeq.exp hadj (hstop.1 ea h hadj) (AllowedSeq.refl _)
        have heb_in1 : eb ∈ st1.verts := by
          rw [mem_explodeEdge_verts]
          refine ⟨heb_in, ?_, ?_, ?_, ?_⟩
          · intro hEq
            have hb_ea : b ∈ ea.1.2 := hEq ▸ Finset.mem_insert_self b S
            rcases Finset.mem_insert.mp hb_ea with hba' | hbSa
            · exact hab_ne hba'.symm
            · exact hSb_not (hSaS hbSa)
          · intro hEq
            exact hcase3 (hEq ▸ Finset.mem_insert_self b S)
          · intro hadj'; exact (stA.sub_orig hadj').1 rfl
          · intro hadj'
            apply (stA.sub_orig hadj').2
            rw [Finset.disjoint_insert_right]
            exact ⟨hcase3, hcase2⟩
        rcases exists_reduced st1 with ⟨st2, hseq_red, hverts2, hred2⟩
        have hfin2 : stateEta st2 < ⊤ := by
          have hle := (hseq1.trans hseq_red).eta_le
          by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop] at hle
          simp at hle; exact (ne_of_lt hfin) hle
        by_cases hsub4a : ∀ h' : ThinVert R_p v Q, st2.adj eb h' → b ∉ h'.1.2
        · -- Subcase 4a: No neighbor of `e_b` in `st2` contains `b`. Explode `e_b` omitting `b`.
          rcases exists_neighbor_of_eta_lt_top hfin2 (hverts2 ▸ heb_in1) with ⟨h', hadj'⟩
          let st3 := st2.explodeEdge eb h'
          have hseq3 : AllowedSeq stA st3 2 := by
            have h2 := hseq1.trans (hseq_red.trans (AllowedSeq.exp hadj' (hred2 eb h' hadj') (AllowedSeq.refl _)))
            simpa using h2
          let C4a : Finset R := ({a} ∪ h.1.2.erase a) ∪ (S ∪ (h'.1.2 \ eb.1.2))
          refine phaseStopped_contra (fun _ hx => P_A_nonneg hx) hv hstop (by omega) hseq3 (C := C4a) ?_ ?_ ?_
          · intro i hi
            rcases Finset.mem_union.mp hi with h1 | h2
            · rcases Finset.mem_union.mp h1 with h11 | h12
              · rw [Finset.mem_singleton.mp h11]; exact ha_thin
              · exact h.2.2.2 i (Finset.mem_of_mem_erase h12)
            · rcases Finset.mem_union.mp h2 with h21 | h22
              · exact hO_thin i (hSO h21)
              · exact h'.2.2.2 i (Finset.mem_sdiff.mp h22).1
          · intro x hx hrem
            by_cases hx1 : x ∈ st1.verts
            · have hx2 : x ∈ st2.verts := hverts2 ▸ hx1
              have hrem2 := explode_removed_cover_omit (Finset.mem_insert_self b S) hsub4a hx2 hrem
              intro hd
              apply hrem2
              refine Finset.disjoint_of_subset_right ?_ hd
              intro y hy
              have heb_er : eb.1.2.erase b = S := Finset.erase_insert hSb_not
              rw [heb_er] at hy
              rcases Finset.mem_union.mp hy with hyS | hyh'
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ hyS)
              · by_cases hyeb : y ∈ eb.1.2
                · rcases Finset.mem_insert.mp hyeb with rfl | hyS'
                  · exact (hsub4a h' hadj' hyh').elim
                  · exact Finset.mem_union_right _ (Finset.mem_union_left _ hyS')
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyh', hyeb⟩))
            · have hrem1 := explode_removed_cover hx hx1
              intro hd
              apply hrem1
              refine Finset.disjoint_of_subset_right ?_ hd
              intro y hy
              rcases Finset.mem_union.mp hy with hyea | hyh
              · rcases Finset.mem_insert.mp hyea with rfl | hySa
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hSaS hySa))
              · by_cases hya : y = a
                · subst hya; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hya, hyh⟩))
          · have h1 := hPA_union ({a} ∪ h.1.2.erase a) (S ∪ (h'.1.2 \ eb.1.2))
            have h2 := hPA_union {a} (h.1.2.erase a)
            have h3 := hPA_union S (h'.1.2 \ eb.1.2)
            rw [Finset.sum_singleton] at h2
            have ha_p := P_A_le_A_const (v a)
            have hh_p := hrem_price (by linarith : 17 / 20 < v a) h ha_h
            have hd_p := hdiff_price (st2.sub_orig hadj').2
            unfold A_const at ha_p hh_p
            unfold LA_const at hd_p
            unfold M_const
            push_cast; linarith
        · -- Subcase 4b: Some neighbor `h'` of `e_b` in `st2` contains `b`.
          push Not at hsub4a
          rcases hsub4a with ⟨h', hadj', hb_h'⟩
          let st3 := st2.explodeEdge eb h'
          have hseq3 : AllowedSeq stA st3 2 := by
            have h2 := hseq1.trans (hseq_red.trans (AllowedSeq.exp hadj' (hred2 eb h' hadj') (AllowedSeq.refl _)))
            simpa using h2
          let C4b : Finset R := (({a} ∪ h.1.2.erase a) ∪ ({b} ∪ h'.1.2.erase b)) ∪ S
          refine phaseStopped_contra (fun _ hx => P_A_nonneg hx) hv hstop (by omega) hseq3 (C := C4b) ?_ ?_ ?_
          · intro i hi
            rcases Finset.mem_union.mp hi with h1 | hiS
            · rcases Finset.mem_union.mp h1 with h11 | h12
              · rcases Finset.mem_union.mp h11 with h111 | h112
                · rw [Finset.mem_singleton.mp h111]; exact ha_thin
                · exact h.2.2.2 i (Finset.mem_of_mem_erase h112)
              · rcases Finset.mem_union.mp h12 with h121 | h122
                · rw [Finset.mem_singleton.mp h121]; exact hb_thin
                · exact h'.2.2.2 i (Finset.mem_of_mem_erase h122)
            · exact hO_thin i (hSO hiS)
          · intro x hx hrem
            by_cases hx1 : x ∈ st1.verts
            · have hx2 : x ∈ st2.verts := hverts2 ▸ hx1
              have hrem2 := explode_removed_cover hx2 hrem
              intro hd
              apply hrem2
              refine Finset.disjoint_of_subset_right ?_ hd
              intro y hy
              rcases Finset.mem_union.mp hy with hyeb | hyh'
              · rcases Finset.mem_insert.mp hyeb with rfl | hyS
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
                · exact Finset.mem_union_right _ hyS
              · by_cases hyb : y = b
                · subst hyb
                  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hyb, hyh'⟩)))
            · have hrem1 := explode_removed_cover hx hx1
              intro hd
              apply hrem1
              refine Finset.disjoint_of_subset_right ?_ hd
              intro y hy
              rcases Finset.mem_union.mp hy with hyea | hyh
              · rcases Finset.mem_insert.mp hyea with rfl | hySa
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
                · exact Finset.mem_union_right _ (hSaS hySa)
              · by_cases hya : y = a
                · subst hya
                  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hya, hyh⟩)))
          · have h1 := hPA_union (({a} ∪ h.1.2.erase a) ∪ ({b} ∪ h'.1.2.erase b)) S
            have h2 := hPA_union ({a} ∪ h.1.2.erase a) ({b} ∪ h'.1.2.erase b)
            have h3 := hPA_union {a} (h.1.2.erase a)
            have h4 := hPA_union {b} (h'.1.2.erase b)
            rw [Finset.sum_singleton] at h3 h4
            have ha_p := P_A_le_A_const (v a)
            have hh_p := hrem_price (by linarith : 17 / 20 < v a) h ha_h
            have hh'_p := hrem_price hvb_gt h' hb_h'
            have hb_p := P_A_le_A_cap (v b)
            have htot_le : ∑ i ∈ C4b, P_A (v i) ≤ 3 * A_const + A_cap (v b) + ∑ i ∈ S, P_A (v i) := by
              linarith
            by_cases hδ18 : δ ≤ 1 / 8
            · have hS_half : ∑ i ∈ S, P_A (v i) ≤ 1 / 2 :=
                le_trans hPA_S_max (max_le le_rfl (by linarith))
              have hAb := A_cap_le_A_const (v b)
              unfold A_const at htot_le hAb
              unfold M_const
              push_cast; linarith
            · push Not at hδ18
              have hvb_eq : v b = 1 - δ := by linarith
              have hAb_eq : A_cap (v b) = 19 / 16 - q_const * δ := by
                rw [hvb_eq]; exact A_cap_discount_eq hδ18 hδ_lt
              have hS_4δ : ∑ i ∈ S, P_A (v i) ≤ 4 * δ :=
                le_trans hPA_S_max (max_le (by linarith) le_rfl)
              unfold A_const at htot_le
              unfold q_const at hAb_eq
              unfold M_const
              push_cast; linarith

/-- Lemma 4.2 (Second stopping lemma): at the end of Phase B, no player `p ∈ Q` has an uncovered
thin item `b > 19/20` together with other uncovered thin items `O` of total value in `[1 - b, 3/10]`. -/
theorem second_stopping_lemma (hv : ∀ i, 0 ≤ v i)
    {stB : ThinState R_p v Q} {WAB : Finset R}
    (hfin : stateEta stB < ⊤) (hcov : CoversRemoved stB WAB)
    (hstop : PhaseStopped P_B stB WAB)
    {p : P} (hpQ : p ∈ Q) {b : R}
    (hbR : b ∈ R_p p) (hb_thin : IsThin v b) (hb_unc : b ∉ WAB)
    (hb_gt : 19 / 20 < v b)
    {O : Finset R} (hOR : O ⊆ R_p p) (hO_thin : ∀ i ∈ O, IsThin v i)
    (hO_unc : Disjoint O WAB) (hbO : b ∉ O)
    (hO_ge : 1 - v b ≤ setVal v O) (hO_le : setVal v O ≤ 3 / 10) : False := by
  have hvb_lt1 : v b < 1 := hb_thin
  have hδ_pos : 0 < 1 - v b := by linarith
  rcases exists_good_subset_ge hδ_pos hO_ge with ⟨S, hSO, hSge, hSmin, hSgood⟩
  have hS_le : setVal v S ≤ 3 / 10 := le_trans (setVal_mono hv hSO) hO_le
  have hSb_not : b ∉ S := fun h => hbO (hSO h)
  have hPB_S : ∑ i ∈ S, P_B (v i) ≤ D_const := by
    rcases hSgood with hcard1 | ⟨_, hSlt2⟩
    · rcases Finset.card_eq_one.mp hcard1 with ⟨x, rfl⟩
      rw [Finset.sum_singleton]
      have hvx : v x ≤ 3 / 10 := by simpa [setVal] using hS_le
      exact P_B_le_D_of_le hvx
    · have h1 := sum_price_le_slope v P_B LB_const P_B_le_LB S
      unfold LB_const at h1
      unfold D_const
      linarith
  have he_thin : IsThinBundle R_p v p (insert b S) := by
    refine ⟨(isBundle_iff_erase_lt hv).mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · exact Finset.insert_subset hbR (Finset.Subset.trans hSO hOR)
    · rw [setVal_insert v hSb_not]; linarith
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · rw [Finset.erase_insert hSb_not]; linarith
      · have hyne : y ≠ b := fun h => hSb_not (h ▸ hyS)
        rw [Finset.erase_insert_of_ne hyne.symm,
          setVal_insert v (fun h => hSb_not (Finset.mem_of_mem_erase h))]
        have hlt := hSmin (S.erase y) (Finset.erase_ssubset hyS)
        linarith
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact hb_thin
      · exact hO_thin y (hSO hyS)
  let eb : ThinVert R_p v Q := ⟨(p, insert b S), hpQ, he_thin⟩
  have heb_in : eb ∈ stB.verts := survives_of_disjoint hcov (by
    rw [Finset.disjoint_insert_left]
    exact ⟨hb_unc, Finset.disjoint_of_subset_left hSO hO_unc⟩)
  have hPB_union : ∀ X Y : Finset R,
      ∑ i ∈ X ∪ Y, P_B (v i) ≤ (∑ i ∈ X, P_B (v i)) + ∑ i ∈ Y, P_B (v i) := by
    intro X Y
    have h1 := Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := fun i => P_B (v i))
    have h2 : 0 ≤ ∑ i ∈ X ∩ Y, P_B (v i) := Finset.sum_nonneg (fun i _ => P_B_nonneg (hv i))
    linarith
  by_cases hnbr : ∃ h : ThinVert R_p v Q, stB.adj eb h ∧ b ∈ h.1.2
  · rcases hnbr with ⟨h, hadj, hb_h⟩
    have hexp : AllowedSeq stB (stB.explodeEdge eb h) 1 :=
      AllowedSeq.exp hadj (hstop.1 eb h hadj) (AllowedSeq.refl _)
    have hrem_B : ∑ i ∈ h.1.2.erase b, P_B (v i) ≤ B_const := by
      by_cases hc3 : 3 ≤ h.1.2.card
      · have hlt := thinBundle_erase_val_lt_two_mul h.2.2 hb_h hc3
        have h1 := sum_price_le_slope v P_B LB_const P_B_le_LB (h.1.2.erase b)
        unfold LB_const at h1
        unfold B_const
        linarith
      · have hc2 : h.1.2.card = 2 := by have := thinBundle_card_ge_two h.2.2; omega
        have hc1 : (h.1.2.erase b).card = 1 := by rw [Finset.card_erase_of_mem hb_h]; omega
        rcases Finset.card_eq_one.mp hc1 with ⟨y, hy⟩
        rw [hy, Finset.sum_singleton]
        exact P_B_le_B_const (v y)
    let C1 : Finset R := insert b S ∪ h.1.2.erase b
    refine phaseStopped_contra (fun _ hx => P_B_nonneg hx) hv hstop le_rfl hexp (C := C1) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_union.mp hi with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | hiS
        · exact hb_thin
        · exact hO_thin i (hSO hiS)
      · exact h.2.2.2 i (Finset.mem_of_mem_erase h2)
    · intro x hx hrem hd
      apply explode_removed_cover hx hrem
      refine Finset.disjoint_of_subset_right ?_ hd
      intro y hy
      rcases Finset.mem_union.mp hy with h1 | h2
      · exact Finset.mem_union_left _ h1
      · by_cases hyb : y = b
        · subst hyb; exact Finset.mem_union_left _ (Finset.mem_insert_self _ S)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hyb, h2⟩)
    · have h1 := hPB_union (insert b S) (h.1.2.erase b)
      rw [Finset.sum_insert hSb_not] at h1
      have h2 := P_B_le_B_const (v b)
      unfold B_const at h2 hrem_B
      unfold D_const at hPB_S
      unfold M_const
      push_cast; linarith
  · push Not at hnbr
    rcases exists_neighbor_of_eta_lt_top hfin heb_in with ⟨h, hadj⟩
    have hexp : AllowedSeq stB (stB.explodeEdge eb h) 1 :=
      AllowedSeq.exp hadj (hstop.1 eb h hadj) (AllowedSeq.refl _)
    have hdiff_B : ∑ i ∈ h.1.2 \ eb.1.2, P_B (v i) ≤ LB_const := by
      have hss : h.1.2 \ eb.1.2 ⊂ h.1.2 := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro hEq
        apply (stB.sub_orig hadj).2
        rw [Finset.disjoint_right]
        intro y hyh hyeb
        exact (Finset.mem_sdiff.mp (hEq.symm ▸ hyh)).2 hyeb
      have hlt1 : setVal v (h.1.2 \ eb.1.2) < 1 := h.2.2.1.2.2 _ hss
      have h1 := sum_price_le_slope v P_B LB_const P_B_le_LB (h.1.2 \ eb.1.2)
      unfold LB_const at h1 ⊢
      linarith
    refine phaseStopped_contra (fun _ hx => P_B_nonneg hx) hv hstop le_rfl hexp
      (C := S ∪ (h.1.2 \ eb.1.2)) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact hO_thin i (hSO h1)
      · exact h.2.2.2 i (Finset.mem_sdiff.mp h2).1
    · intro x hx hrem hd
      apply explode_removed_cover_omit (Finset.mem_insert_self b S) hnbr hx hrem
      refine Finset.disjoint_of_subset_right ?_ hd
      intro y hy
      rw [show eb.1.2.erase b = S from Finset.erase_insert hSb_not] at hy
      rcases Finset.mem_union.mp hy with hyS | hyh
      · exact Finset.mem_union_left _ hyS
      · by_cases hyeb : y ∈ eb.1.2
        · rcases Finset.mem_insert.mp hyeb with rfl | hyS'
          · exact (hnbr h hadj hyh).elim
          · exact Finset.mem_union_left _ hyS'
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyh, hyeb⟩)
    · have h1 := hPB_union S (h.1.2 \ eb.1.2)
      unfold D_const at hPB_S
      unfold LB_const at hdiff_B
      unfold M_const
      push_cast; linarith

end StoppingLemmas

section PhaseCProperties

variable {P R : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
variable {R_p : P → Finset R} {v : R → ℝ} {Q : Finset P}

omit [Fintype P] [Fintype R] in
/-- Helper: in Phase C, any cover `C` of an `m`-explosion sequence (`m ≥ 1`) must have
`setVal v C > 2 * m`. -/
lemma phaseC_cover_val_gt (hv : ∀ i, 0 ≤ v i)
    {stC st' : ThinState R_p v Q} {W C : Finset R} {m : ℕ}
    (hstop : PhaseStopped P_C stC W) (hm : 1 ≤ m) (hseq : AllowedSeq stC st' m)
    (hthin : ∀ i ∈ C, IsThin v i)
    (hcov : ∀ x ∈ stC.verts, x ∉ st'.verts → ¬ Disjoint x.1.2 C) :
    2 * (m : ℝ) < setVal v C := by
  by_contra hle
  push Not at hle
  refine phaseStopped_contra (fun _ hx => P_C_nonneg hx) hv hstop hm hseq hthin hcov ?_
  have h1 := sum_price_le_slope v P_C q_const P_C_le_q C
  unfold q_const at h1
  unfold M_const
  linarith

omit [Fintype P] [Fintype R] in
/-- Helper: in Phase C, any cover `C` of a `2`-explosion sequence must have cardinality at least `6`. -/
lemma phaseC_two_explosions_card_ge_six (hv : ∀ i, 0 ≤ v i)
    {stC st' : ThinState R_p v Q} {W C : Finset R}
    (hstop : PhaseStopped P_C stC W) (hseq : AllowedSeq stC st' 2)
    (hthin : ∀ i ∈ C, IsThin v i)
    (hcov : ∀ x ∈ stC.verts, x ∉ st'.verts → ¬ Disjoint x.1.2 C) :
    6 ≤ C.card := by
  by_contra hlt
  have hle5 : C.card ≤ 5 := by omega
  refine phaseStopped_contra (fun _ hx => P_C_nonneg hx) hv hstop (by omega) hseq hthin hcov ?_
  have h1 : ∑ i ∈ C, P_C (v i) ≤ (C.card : ℝ) * C_const := by
    calc
      ∑ i ∈ C, P_C (v i) ≤ ∑ _i ∈ C, C_const := Finset.sum_le_sum (fun i _ => P_C_le_C_const (v i))
      _ = (C.card : ℝ) * C_const := by simp
  have hc5 : (C.card : ℝ) ≤ 5 := by exact_mod_cast hle5
  unfold C_const at h1
  unfold M_const
  push_cast; linarith

/-- At the end of Phase C, surviving bundles are precisely those disjoint from `W`. -/
lemma surviving_iff_disjoint_W (hv : ∀ i, 0 ≤ v i)
    {stC : ThinState R_p v Q} {W : Finset R}
    (hfin : stateEta stC < ⊤) (hcov : CoversRemoved stC W)
    (hstop : PhaseStopped P_C stC W) (u : ThinVert R_p v Q) :
    u ∈ stC.verts ↔ Disjoint u.1.2 W := by
  refine ⟨?_, survives_of_disjoint hcov⟩
  intro hu
  by_contra hnd
  rw [Finset.not_disjoint_iff] at hnd
  rcases hnd with ⟨i, hiu, hiW⟩
  rcases exists_neighbor_of_eta_lt_top hfin hu with ⟨h, hadj⟩
  have hexp : AllowedSeq stC (stC.explodeEdge u h) 1 :=
    AllowedSeq.exp hadj (hstop.1 u h hadj) (AllowedSeq.refl _)
  let U := (u.1.2 ∪ h.1.2).erase i
  refine phaseStopped_contra_sdiff hstop le_rfl hexp (U := U) ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hj) with hj1 | hj2
    · exact u.2.2.2 j hj1
    · exact h.2.2.2 j hj2
  · intro x hx hrem hd
    apply explode_removed_cover hx hrem
    refine Finset.disjoint_of_subset_right ?_ hd
    intro j hj
    by_cases hji : j = i
    · subst hji; exact Finset.mem_union_left _ hiW
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hji, hj⟩)
  · have hlt2 : setVal v U < 2 :=
      bundle_union_erase_lt_two hv u.2.2.1 h.2.2.1 (stC.sub_orig hadj).2 (Finset.mem_union_left _ hiu)
    have h1 : ∑ j ∈ U \ W, P_C (v j) ≤ ∑ j ∈ U, P_C (v j) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun j _ _ => P_C_nonneg (hv j))
    have h2 := sum_price_le_slope v P_C q_const P_C_le_q U
    unfold q_const at h2
    unfold M_const
    push_cast; linarith

omit [Fintype P] [Fintype R] in
/-- Property (P1), part 1: adjacent bundles in `G_*` meet in exactly one item. -/
lemma phaseC_P1_adj (hv : ∀ i, 0 ≤ v i)
    {stC : ThinState R_p v Q} {W : Finset R}
    (hstop : PhaseStopped P_C stC W)
    {e h : ThinVert R_p v Q} (hadj : stC.adj e h) :
    (e.1.2 ∩ h.1.2).card = 1 := by
  have hne : (e.1.2 ∩ h.1.2).Nonempty := Finset.not_disjoint_iff.mp (stC.sub_orig hadj).2 |>
    fun ⟨x, hx1, hx2⟩ => ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
  have hge1 : 1 ≤ (e.1.2 ∩ h.1.2).card := Finset.one_le_card.mpr hne
  by_contra hne1
  have hge2 : 2 ≤ (e.1.2 ∩ h.1.2).card := by omega
  rcases Finset.one_lt_card.mp (by omega : 1 < (e.1.2 ∩ h.1.2).card) with ⟨x, hx, y, hy, hxy⟩
  have hx1 : x ∈ e.1.2 := (Finset.mem_inter.mp hx).1
  have hx2 : x ∈ h.1.2 := (Finset.mem_inter.mp hx).2
  have hy1 : y ∈ e.1.2 := (Finset.mem_inter.mp hy).1
  have hy2 : y ∈ h.1.2 := (Finset.mem_inter.mp hy).2
  have hunion : e.1.2 ∪ h.1.2 ⊆ e.1.2.erase x ∪ h.1.2.erase y := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · by_cases hzx : z = x
      · subst hzx; exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxy, hx2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzx, hz1⟩)
    · by_cases hzy : z = y
      · subst hzy; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxy.symm, hy1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzy, hz2⟩)
  have hlt2 : setVal v (e.1.2 ∪ h.1.2) < 2 := by
    have h1 := setVal_mono hv hunion
    have h2 := setVal_union_le hv (e.1.2.erase x) (h.1.2.erase y)
    have h3 : setVal v (e.1.2.erase x) < 1 := e.2.2.1.2.2 _ (Finset.erase_ssubset hx1)
    have h4 : setVal v (h.1.2.erase y) < 1 := h.2.2.1.2.2 _ (Finset.erase_ssubset hy2)
    linarith
  have hexp : AllowedSeq stC (stC.explodeEdge e h) 1 :=
    AllowedSeq.exp hadj (hstop.1 e h hadj) (AllowedSeq.refl _)
  have hgt2 := phaseC_cover_val_gt hv hstop le_rfl hexp (C := e.1.2 ∪ h.1.2)
    (fun i hi => by rcases Finset.mem_union.mp hi with h1 | h2; exact e.2.2.2 i h1; exact h.2.2.2 i h2)
    (fun x hx hrem => explode_removed_cover hx hrem)
  push_cast at hgt2
  linarith

/-- Property (P1), part 2: if `h` is adjacent to a bundle `e` of player `p`, then `|h ∩ f| ≤ 1`
for every surviving bundle `f` of player `p`. -/
lemma phaseC_P1_same_player (hv : ∀ i, 0 ≤ v i)
    {stC : ThinState R_p v Q} {W : Finset R}
    (hfin : stateEta stC < ⊤) (hstop : PhaseStopped P_C stC W)
    {e h f : ThinVert R_p v Q} (hadj : stC.adj e h)
    (hf_in : f ∈ stC.verts) (hf_player : f.1.1 = e.1.1) :
    (h.1.2 ∩ f.1.2).card ≤ 1 := by
  by_contra hgt1
  have hge2 : 2 ≤ (h.1.2 ∩ f.1.2).card := by omega
  rcases Finset.one_lt_card.mp (by omega : 1 < (h.1.2 ∩ f.1.2).card) with ⟨x, hx, y, hy, hxy⟩
  have hfe : f ≠ e := by
    intro hEq; subst hEq
    have h1 := phaseC_P1_adj hv hstop hadj
    rw [Finset.inter_comm] at h1
    omega
  have hfh : f ≠ h := fun hEq => (stC.sub_orig hadj).1 (hf_player.symm.trans (congrArg (fun u => u.1.1) hEq))
  have hne_ef : ¬ stC.adj e f := fun h1 => (stC.sub_orig h1).1 hf_player.symm
  have hne_hf : ¬ stC.adj h f := fun h1 => by
    have := phaseC_P1_adj hv hstop h1
    omega
  let st1 := stC.explodeEdge e h
  have hseq1 : AllowedSeq stC st1 1 := AllowedSeq.exp hadj (hstop.1 e h hadj) (AllowedSeq.refl _)
  have hf1 : f ∈ st1.verts := mem_explodeEdge_verts.mpr ⟨hf_in, hfe, hfh, hne_ef, hne_hf⟩
  rcases exists_reduced st1 with ⟨st2, hred_seq, hverts2, hred2⟩
  have hfin2 : stateEta st2 < ⊤ := by
    have hle := (hseq1.trans hred_seq).eta_le
    by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop] at hle
    simp at hle; exact (ne_of_lt hfin) hle
  rcases exists_neighbor_of_eta_lt_top hfin2 (hverts2 ▸ hf1) with ⟨d, hadj_d⟩
  let st3 := st2.explodeEdge f d
  have hseq3 : AllowedSeq stC st3 2 := by
    have := hseq1.trans (hred_seq.trans (AllowedSeq.exp hadj_d (hred2 f d hadj_d) (AllowedSeq.refl _)))
    simpa using this
  let C : Finset R := (h.1.2 ∪ f.1.2) ∪ (e.1.2 \ h.1.2) ∪ (d.1.2 \ f.1.2)
  have hgt4 := phaseC_cover_val_gt hv hstop (by omega) hseq3 (C := C)
    (fun i hi => by
      rcases Finset.mem_union.mp hi with h1 | h2
      · rcases Finset.mem_union.mp h1 with h11 | h12
        · rcases Finset.mem_union.mp h11 with ha | hb
          · exact h.2.2.2 i ha
          · exact f.2.2.2 i hb
        · exact e.2.2.2 i (Finset.mem_sdiff.mp h12).1
      · exact d.2.2.2 i (Finset.mem_sdiff.mp h2).1)
    (fun u hu hrem => by
      by_cases hu1 : u ∈ st1.verts
      · have hu2 : u ∈ st2.verts := hverts2 ▸ hu1
        intro hd
        apply explode_removed_cover hu2 hrem
        refine Finset.disjoint_of_subset_right ?_ hd
        intro z hz
        rcases Finset.mem_union.mp hz with hzf | hzd
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hzf))
        · by_cases hzf' : z ∈ f.1.2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hzf'))
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzd, hzf'⟩)
      · intro hd
        apply explode_removed_cover hu hu1
        refine Finset.disjoint_of_subset_right ?_ hd
        intro z hz
        rcases Finset.mem_union.mp hz with hze | hzh
        · by_cases hzh' : z ∈ h.1.2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hzh'))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hze, hzh'⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hzh)))
  -- Bound `setVal v C < 2 + 1 + 1 = 4`!
  have hhf_lt2 : setVal v (h.1.2 ∪ f.1.2) < 2 := by
    have hunion : h.1.2 ∪ f.1.2 ⊆ h.1.2.erase x ∪ f.1.2.erase y := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · by_cases hzx : z = x
        · subst hzx; exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxy, (Finset.mem_inter.mp hx).2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzx, hz1⟩)
      · by_cases hzy : z = y
        · subst hzy; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxy.symm, (Finset.mem_inter.mp hy).1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzy, hz2⟩)
    have h1 := setVal_mono hv hunion
    have h2 := setVal_union_le hv (h.1.2.erase x) (f.1.2.erase y)
    have h3 : setVal v (h.1.2.erase x) < 1 := h.2.2.1.2.2 _ (Finset.erase_ssubset (Finset.mem_inter.mp hx).1)
    have h4 : setVal v (f.1.2.erase y) < 1 := f.2.2.1.2.2 _ (Finset.erase_ssubset (Finset.mem_inter.mp hy).2)
    linarith
  have heh_lt1 : setVal v (e.1.2 \ h.1.2) < 1 := by
    apply e.2.2.1.2.2
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.sdiff_subset, ?_⟩
    intro hEq
    apply (stC.sub_orig hadj).2
    rw [Finset.disjoint_left]
    intro z hze hzh
    exact (Finset.mem_sdiff.mp (hEq.symm ▸ hze)).2 hzh
  have hdf_lt1 : setVal v (d.1.2 \ f.1.2) < 1 := by
    apply d.2.2.1.2.2
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.sdiff_subset, ?_⟩
    intro hEq
    apply (st2.sub_orig hadj_d).2
    rw [Finset.disjoint_right]
    intro z hzd hzf
    exact (Finset.mem_sdiff.mp (hEq.symm ▸ hzd)).2 hzf
  have hC_lt4 : setVal v C < 4 := by
    have h1 := setVal_union_le hv ((h.1.2 ∪ f.1.2) ∪ (e.1.2 \ h.1.2)) (d.1.2 \ f.1.2)
    have h2 := setVal_union_le hv (h.1.2 ∪ f.1.2) (e.1.2 \ h.1.2)
    linarith
  push_cast at hgt4
  linarith

/-- Property (P2): for every surviving bundle `e` and every item `x ∈ e`, there exists a neighbor
`h` of `e` in `G_*` with `e ∩ h = {x}`. -/
lemma phaseC_P2 (hv : ∀ i, 0 ≤ v i)
    {stC : ThinState R_p v Q} {W : Finset R}
    (hfin : stateEta stC < ⊤) (hstop : PhaseStopped P_C stC W)
    {e : ThinVert R_p v Q} (he : e ∈ stC.verts) {x : R} (hx : x ∈ e.1.2) :
    ∃ h : ThinVert R_p v Q, stC.adj e h ∧ e.1.2 ∩ h.1.2 = {x} := by
  by_cases hex : ∃ h : ThinVert R_p v Q, stC.adj e h ∧ x ∈ h.1.2
  · rcases hex with ⟨h, hadj, hxh⟩
    refine ⟨h, hadj, ?_⟩
    have hc1 := phaseC_P1_adj hv hstop hadj
    rcases Finset.card_eq_one.mp hc1 with ⟨y, hy⟩
    have hx_in : x ∈ e.1.2 ∩ h.1.2 := Finset.mem_inter.mpr ⟨hx, hxh⟩
    rw [hy, Finset.mem_singleton] at hx_in
    subst hx_in
    exact hy
  · push Not at hex
    exfalso
    rcases exists_neighbor_of_eta_lt_top hfin he with ⟨h, hadj⟩
    have hexp : AllowedSeq stC (stC.explodeEdge e h) 1 :=
      AllowedSeq.exp hadj (hstop.1 e h hadj) (AllowedSeq.refl _)
    have hlt2 : setVal v (e.1.2.erase x ∪ h.1.2) < 2 := by
      have hEq : e.1.2.erase x ∪ h.1.2 = (e.1.2 ∪ h.1.2).erase x := by
        ext z
        simp only [Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (⟨h1, h2⟩ | h3)
          · exact ⟨h1, Or.inl h2⟩
          · exact ⟨fun hzx => hex h hadj (hzx ▸ h3), Or.inr h3⟩
        · rintro ⟨h1, h2 | h3⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr h3
      rw [hEq]
      exact bundle_union_erase_lt_two hv e.2.2.1 h.2.2.1 (stC.sub_orig hadj).2 (Finset.mem_union_left _ hx)
    have hgt2 := phaseC_cover_val_gt hv hstop le_rfl hexp (C := e.1.2.erase x ∪ h.1.2)
      (fun i hi => by
        rcases Finset.mem_union.mp hi with h1 | h2
        · exact e.2.2.2 i (Finset.mem_of_mem_erase h1)
        · exact h.2.2.2 i h2)
      (fun u hu hrem => explode_removed_cover_omit hx hex hu hrem)
    push_cast at hgt2
    linarith

/-- Property (P3): if `e ≠ f` are surviving bundles of the same player with `v(e ∪ f) ≤ 2`,
then every neighbor `h` of `e` in `G_*` meets `f`. -/
lemma phaseC_P3 (hv : ∀ i, 0 ≤ v i)
    {stC : ThinState R_p v Q} {W : Finset R}
    (hfin : stateEta stC < ⊤) (hstop : PhaseStopped P_C stC W)
    {e f h : ThinVert R_p v Q} (hef : e ≠ f) (hpl : f.1.1 = e.1.1)
    (hf_in : f ∈ stC.verts) (hle2 : setVal v (e.1.2 ∪ f.1.2) ≤ 2)
    (hadj : stC.adj e h) : ¬ Disjoint h.1.2 f.1.2 := by
  intro hdisj
  have hfh : f ≠ h := fun hEq => (stC.sub_orig hadj).1 (hpl.symm.trans (congrArg (fun u => u.1.1) hEq))
  have hne_ef : ¬ stC.adj e f := fun h1 => (stC.sub_orig h1).1 hpl.symm
  have hne_hf : ¬ stC.adj h f := fun h1 => (stC.sub_orig h1).2 hdisj
  let st1 := stC.explodeEdge e h
  have hseq1 : AllowedSeq stC st1 1 := AllowedSeq.exp hadj (hstop.1 e h hadj) (AllowedSeq.refl _)
  have hf1 : f ∈ st1.verts := mem_explodeEdge_verts.mpr ⟨hf_in, hef.symm, hfh, hne_ef, hne_hf⟩
  rcases exists_reduced st1 with ⟨st2, hred_seq, hverts2, hred2⟩
  have hfin2 : stateEta st2 < ⊤ := by
    have hle := (hseq1.trans hred_seq).eta_le
    by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop] at hle
    simp at hle; exact (ne_of_lt hfin) hle
  rcases exists_neighbor_of_eta_lt_top hfin2 (hverts2 ▸ hf1) with ⟨d, hadj_d⟩
  let st3 := st2.explodeEdge f d
  have hseq3 : AllowedSeq stC st3 2 := by
    have := hseq1.trans (hred_seq.trans (AllowedSeq.exp hadj_d (hred2 f d hadj_d) (AllowedSeq.refl _)))
    simpa using this
  let C : Finset R := (e.1.2 ∪ f.1.2) ∪ (h.1.2 \ e.1.2) ∪ (d.1.2 \ f.1.2)
  have hgt4 := phaseC_cover_val_gt hv hstop (by omega) hseq3 (C := C)
    (fun i hi => by
      rcases Finset.mem_union.mp hi with h1 | h2
      · rcases Finset.mem_union.mp h1 with h11 | h12
        · rcases Finset.mem_union.mp h11 with ha | hb
          · exact e.2.2.2 i ha
          · exact f.2.2.2 i hb
        · exact h.2.2.2 i (Finset.mem_sdiff.mp h12).1
      · exact d.2.2.2 i (Finset.mem_sdiff.mp h2).1)
    (fun u hu hrem => by
      by_cases hu1 : u ∈ st1.verts
      · have hu2 : u ∈ st2.verts := hverts2 ▸ hu1
        intro hd
        apply explode_removed_cover hu2 hrem
        refine Finset.disjoint_of_subset_right ?_ hd
        intro z hz
        rcases Finset.mem_union.mp hz with hzf | hzd
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hzf))
        · by_cases hzf' : z ∈ f.1.2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hzf'))
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzd, hzf'⟩)
      · intro hd
        apply explode_removed_cover hu hu1
        refine Finset.disjoint_of_subset_right ?_ hd
        intro z hz
        rcases Finset.mem_union.mp hz with hze | hzh
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hze))
        · by_cases hze' : z ∈ e.1.2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hze'))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzh, hze'⟩)))
  have hhe_lt1 : setVal v (h.1.2 \ e.1.2) < 1 := by
    apply h.2.2.1.2.2
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.sdiff_subset, ?_⟩
    intro hEq
    apply (stC.sub_orig hadj).2
    rw [Finset.disjoint_right]
    intro z hzh hze
    exact (Finset.mem_sdiff.mp (hEq.symm ▸ hzh)).2 hze
  have hdf_lt1 : setVal v (d.1.2 \ f.1.2) < 1 := by
    apply d.2.2.1.2.2
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.sdiff_subset, ?_⟩
    intro hEq
    apply (st2.sub_orig hadj_d).2
    rw [Finset.disjoint_right]
    intro z hzd hzf
    exact (Finset.mem_sdiff.mp (hEq.symm ▸ hzd)).2 hzf
  have hC_lt4 : setVal v C < 4 := by
    have h1 := setVal_union_le hv ((e.1.2 ∪ f.1.2) ∪ (h.1.2 \ e.1.2)) (d.1.2 \ f.1.2)
    have h2 := setVal_union_le hv (e.1.2 ∪ f.1.2) (h.1.2 \ e.1.2)
    linarith
  push_cast at hgt4
  linarith

end PhaseCProperties

end SantaClaus134

end
end
