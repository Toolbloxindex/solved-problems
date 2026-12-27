module

public import AlFranSimpsonTuffley.Exchanges
public import AlFranSimpsonTuffley.Water

@[expose] public section

/-!
# Reaching the water-filling split and AST19 Theorem 8.2

This module completes the inductive step for irreducible signatures (Al Fran, Simpson &
Tuffley 2019, Theorem 8.2 / Al Fran 2017, Theorem 11.1) for all `m >= 3` (`n = m + 1 >= 4`):
1. **Half 2 (`exchange_any_pair_of_irreducible` & `reach_water_split_of_irreducible`):**
   Using the upright `b`-pebble walk via `forest_slide_upper` and `exchange_of_split_b_neighbor`,
   any upright tree with irreducible lower face `L ≠ D` slides to an upright tree with
   irreducible lower face `L'` strictly closer to `D` in `L^1` distance (staying irreducible
   at every step).
2. **Unified 4-Slide Vacancy Descent (`vacancy_descent_step`):**
   For any upright tree with `g V = none`, `b = f_L V`, `W = V.erase b`, `g W = some c`,
   and `b' = f_L W`, four elementary edge slides (uniformly for both `b' = c` and `b' ≠ c`)
   move the vacancy down from `V` to `W` while keeping the tree upright.
3. **Subcube Lifting (`lift_subcube_slideReachable`) & Automatic Cut Lemma
   (`exchange_of_reducible_split`):**
   Reconfiguring an upright subcube tree `T|_{Q_S}` inside `Q_S` lifts edge-for-edge to
   `Q_{m+1}` preserving all outside edges; any boundary `B`-edge touching an `A`-edge of `U`
   immediately trades a `B`-edge for an `A`-edge in `L`.
-/

namespace AlFranSimpsonTuffley

open Finset

/-! ### Common graph-cut helper -/

/-- A `Bool` coloring constant on every edge of `G` witnesses non-reachability between
vertices of different colors. -/
theorem not_reachable_of_bool_cut {V : Type*} {G : SimpleGraph V}
    (color : V → Bool) (hconst : ∀ u v, G.Adj u v → color u = color v)
    {x y : V} (hne : color x ≠ color y) :
    ¬ G.Reachable x y := by
  rintro ⟨p⟩
  suffices h : color x = color y from hne h
  clear hne
  induction p with
  | nil => rfl
  | cons huv _ ih => exact (hconst _ _ huv).trans ih

/-! ### Section 1: Half 2 (`exchange_any_pair_of_irreducible` & `reach_water_split_of_irreducible`) -/

section Half2

/-- Delete all `b`-edges from a graph `U` on `Vertex m`. -/
def deleteDirEdges {m : ℕ} (U : SimpleGraph (Vertex m)) (b : Fin m) :
    SimpleGraph (Vertex m) :=
  U.deleteEdges { e | ∃ u : Vertex m, e = s(u, flip u b) }

theorem deleteDirEdges_adj {m : ℕ} {U : SimpleGraph (Vertex m)} {b : Fin m}
    {u v : Vertex m} :
    (deleteDirEdges U b).Adj u v ↔ U.Adj u v ∧ v ≠ flip u b := by
  simp only [deleteDirEdges, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq, not_exists]
  constructor
  · rintro ⟨huv, hne⟩
    refine ⟨huv, fun hEq => hne u ?_⟩
    rw [hEq]
  · rintro ⟨huv, hne⟩
    refine ⟨huv, fun w hEq => ?_⟩
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩
    · exact hne rfl
    · exact hne (by rw [← h2, flip_flip])

theorem deleteDirEdges_mem_b_iff {m : ℕ} {U : SimpleGraph (Vertex m)}
    (hsub : U ≤ hypercube m) {b : Fin m} {u v : Vertex m}
    (hreach : (deleteDirEdges U b).Reachable u v) :
    (b ∈ u ↔ b ∈ v) := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | @cons x y z hxy _ ih =>
    have hxy' := deleteDirEdges_adj.mp hxy
    obtain ⟨d, hd⟩ := hsub hxy'.1
    have hdb : d ≠ b := fun hEq => hxy'.2 (by rw [← hd, hEq])
    have hmem : b ∈ x ↔ b ∈ y := by
      rw [← hd, mem_flip_of_ne x hdb.symm]
    exact hmem.trans ih

/-- The set of `H_1`-endpoints (`b ∈ w`) of `b`-edges of `U` lying in the `(deleteDirEdges U b)`-
component of `v`. -/
noncomputable def compBEdgeSet {m : ℕ} (U : SimpleGraph (Vertex m)) (b : Fin m) (v : Vertex m) :
    Finset (Vertex m) := by
  classical
  exact Finset.univ.filter fun w : Vertex m =>
    b ∈ w ∧ (deleteDirEdges U b).Reachable v w ∧ U.Adj w (flip w b)

theorem mem_compBEdgeSet {m : ℕ} {U : SimpleGraph (Vertex m)} {b : Fin m} {v w : Vertex m} :
    w ∈ compBEdgeSet U b v ↔ b ∈ w ∧ (deleteDirEdges U b).Reachable v w ∧ U.Adj w (flip w b) := by
  classical
  simp [compBEdgeSet]

/-- Invariant for the `b`-pebble walk: every `H_1`-component of `deleteDirEdges U b` has
at most one `b`-edge in `U`. -/
def DegLeOne {m : ℕ} (U : SimpleGraph (Vertex m)) (b : Fin m) : Prop :=
  ∀ v : Vertex m, b ∈ v → (compBEdgeSet U b v).card ≤ 1

/-- If an `H_1`-component of `deleteDirEdges U b` has ZERO `b`-edges in `U`, then NO vertex
in that `H_1`-component can reach ANY vertex outside `H_1` in `U`. -/
theorem not_reachable_H0_of_compBEdgeSet_empty {m : ℕ} {U : SimpleGraph (Vertex m)}
    (hsub : U ≤ hypercube m) {b : Fin m} {v y : Vertex m}
    (hbv : b ∈ v) (hby : b ∉ y) (hempty : compBEdgeSet U b v = ∅) :
    ¬ U.Reachable v y := by
  classical
  let color : Vertex m → Bool := fun z => decide ((deleteDirEdges U b).Reachable v z)
  apply not_reachable_of_bool_cut color
  · intro u w huw
    have hiff : (deleteDirEdges U b).Reachable v u ↔ (deleteDirEdges U b).Reachable v w := by
      by_cases hdir : w = flip u b
      · subst hdir
        constructor
        · intro hru
          exfalso
          have hbu : b ∈ u := (deleteDirEdges_mem_b_iff hsub hru).mp hbv
          have hmem : u ∈ compBEdgeSet U b v := mem_compBEdgeSet.mpr ⟨hbu, hru, huw⟩
          rw [hempty] at hmem; exact Finset.notMem_empty u hmem
        · intro hrw
          exfalso
          have hbw : b ∈ flip u b := (deleteDirEdges_mem_b_iff hsub hrw).mp hbv
          have hmem : flip u b ∈ compBEdgeSet U b v :=
            mem_compBEdgeSet.mpr ⟨hbw, hrw, by rw [flip_flip]; exact huw.symm⟩
          rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
      · have hF0 : (deleteDirEdges U b).Adj u w := deleteDirEdges_adj.mpr ⟨huw, hdir⟩
        exact ⟨fun h => h.trans hF0.reachable, fun h => h.trans hF0.symm.reachable⟩
    simp [color, hiff]
  · have ht : color v = true := by simp [color]
    have hf : color y = false := by
      simp only [color, decide_eq_false_iff_not]
      intro hreach
      exact hby ((deleteDirEdges_mem_b_iff hsub hreach).mp hbv)
    rw [ht, hf]; decide

/-- Upright `H_1`-root of `w` (`b ∈ w`) inside `deleteDirEdges (upperFaceGraph (uprightTree (combineUpright f_L g))) b`:
follows non-`b` upright edges of `g` down inside `H_1` until reaching `g r ∈ {none, some b}`. -/
private def f0Root {m : ℕ} (g : UpperAssign m) (b : Fin m) (w : Vertex m) (hbw : b ∈ w) :
    Vertex m :=
  match hg : g.1 ⟨w, ⟨b, hbw⟩⟩ with
  | none => w
  | some d =>
    if hdb : d = b then w
    else
      have _ : (w.erase d).card < w.card := Finset.card_erase_lt_of_mem (g.2 ⟨w, ⟨b, hbw⟩⟩ d hg)
      f0Root g b (w.erase d) (Finset.mem_erase.mpr ⟨Ne.symm hdb, hbw⟩)
termination_by w.card

private theorem f0Root_of_none {m : ℕ} (g : UpperAssign m) (b : Fin m) {w : Vertex m}
    (hbw : b ∈ w) (hg : g.1 ⟨w, ⟨b, hbw⟩⟩ = none) :
    f0Root g b w hbw = w := by
  unfold f0Root; split <;> simp_all

private theorem f0Root_of_some_b {m : ℕ} (g : UpperAssign m) (b : Fin m) {w : Vertex m}
    (hbw : b ∈ w) (hg : g.1 ⟨w, ⟨b, hbw⟩⟩ = some b) :
    f0Root g b w hbw = w := by
  unfold f0Root; split <;> simp_all

private theorem f0Root_of_some_ne {m : ℕ} (g : UpperAssign m) (b : Fin m) {w : Vertex m}
    (hbw : b ∈ w) {d : Fin m} (hdb : d ≠ b) (hg : g.1 ⟨w, ⟨b, hbw⟩⟩ = some d) :
    f0Root g b w hbw = f0Root g b (w.erase d) (Finset.mem_erase.mpr ⟨Ne.symm hdb, hbw⟩) := by
  conv_lhs => unfold f0Root
  split <;> simp_all

private theorem upright_b_edge_iff {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m)
    {b : Fin m} {w : Vertex m} (hbw : b ∈ w) :
    (upperFaceGraph (uprightTree (combineUpright f_L g))).Adj w (flip w b) ↔
      g.1 ⟨w, ⟨b, hbw⟩⟩ = some b := by
  rw [flip_eq_erase hbw, combineUpright_upperFaceGraph_adj]
  constructor
  · rintro (⟨_, c, hgc, hEq⟩ | ⟨_, c, _, hEq⟩)
    · have hcw : c ∈ w := g.2 ⟨w, ⟨b, hbw⟩⟩ c hgc
      have hc_not : c ∉ w.erase b := hEq ▸ Finset.notMem_erase c w
      have hcb : c = b := by
        by_contra hne
        exact hc_not (Finset.mem_erase.mpr ⟨hne, hcw⟩)
      exact hgc.trans (congrArg some hcb)
    · exfalso
      have hcard := congrArg Finset.card hEq
      have hlt : (w.erase b).card < w.card := Finset.card_erase_lt_of_mem hbw
      have hle : ((w.erase b).erase c).card ≤ (w.erase b).card := Finset.card_erase_le
      omega
  · intro hg
    left
    exact ⟨⟨b, hbw⟩, b, hg, rfl⟩

private theorem upright_f0Root_eq_of_reachable {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m)
    {b : Fin m} {u v : Vertex m} (hbu : b ∈ u) (hbv : b ∈ v)
    (hreach : (deleteDirEdges (upperFaceGraph (uprightTree (combineUpright f_L g))) b).Reachable u v) :
    f0Root g b u hbu = f0Root g b v hbv := by
  have hsub := upperFaceGraph_le_hypercube (uprightTree (combineUpright f_L g))
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | @cons x y z hxy p' ih =>
    have hby : b ∈ y := (deleteDirEdges_mem_b_iff hsub hxy.reachable).mp hbu
    have hstep : f0Root g b x hbu = f0Root g b y hby := by
      obtain ⟨hadj, hne⟩ := deleteDirEdges_adj.mp hxy
      rw [combineUpright_upperFaceGraph_adj] at hadj
      rcases hadj with ⟨hxne, d, hgd, rfl⟩ | ⟨hyne, d, hgd, hEq⟩
      · have hdb : d ≠ b := by
          intro hEq; subst hEq; exact hne (flip_eq_erase hbu).symm
        exact f0Root_of_some_ne g b hbu hdb hgd
      · subst hEq
        have hdb : d ≠ b := by
          intro hEq; subst hEq
          have h1 : flip (y.erase d) d = y := by
            rw [flip_eq_insert (Finset.notMem_erase d y), Finset.insert_erase hby]
          exact hne h1.symm
        exact (f0Root_of_some_ne g b hby hdb hgd).symm
    exact hstep.trans (ih hby hbv)

/-- Every upright upper forest satisfies `DegLeOne` for every coordinate `b`. -/
theorem upright_degLeOne {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m) (b : Fin m) :
    DegLeOne (upperFaceGraph (uprightTree (combineUpright f_L g))) b := by
  intro v hbv
  refine Finset.card_le_one.mpr ?_
  intro w₁ hw₁ w₂ hw₂
  obtain ⟨hbw₁, hr₁, hadj₁⟩ := mem_compBEdgeSet.mp hw₁
  obtain ⟨hbw₂, hr₂, hadj₂⟩ := mem_compBEdgeSet.mp hw₂
  have hg₁ := (upright_b_edge_iff f_L g hbw₁).mp hadj₁
  have hg₂ := (upright_b_edge_iff f_L g hbw₂).mp hadj₂
  have h1 := upright_f0Root_eq_of_reachable f_L g hbv hbw₁ hr₁
  have h2 := upright_f0Root_eq_of_reachable f_L g hbv hbw₂ hr₂
  rw [f0Root_of_some_b g b hbw₁ hg₁] at h1
  rw [f0Root_of_some_b g b hbw₂ hg₂] at h2
  exact h1.symm.trans h2

/-- Any vacancy `v ∈ H_1` (`g v = none`) in an upright upper forest has empty `compBEdgeSet`. -/
theorem upright_compBEdgeSet_empty_of_none {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m)
    {b : Fin m} {v : Vertex m} (hbv : b ∈ v) (hgnone : g.1 ⟨v, ⟨b, hbv⟩⟩ = none) :
    compBEdgeSet (upperFaceGraph (uprightTree (combineUpright f_L g))) b v = ∅ := by
  ext w
  simp only [Finset.notMem_empty, iff_false]
  intro hw
  obtain ⟨hbw, hrv, hadj⟩ := mem_compBEdgeSet.mp hw
  have hgw := (upright_b_edge_iff f_L g hbw).mp hadj
  have hEq := upright_f0Root_eq_of_reachable f_L g hbv hbw hrv
  rw [f0Root_of_none g b hbv hgnone, f0Root_of_some_b g b hbw hgw] at hEq
  subst hEq
  rw [hgnone] at hgw; cases hgw

/-- Step 1 of Half 2: given an upright tree `T = uprightTree (combineUpright f_L g)` with
irreducible lower face `L` (`EdgeSlideGraphConnected L`) and `|vertVerts T| > R b`, reach a
lower-connected tree `T₁` (same lower signature `L`, still containing an `a`-edge in `U₁`)
satisfying `DegLeOne (upperFaceGraph T₁) b` and having a vertex `z₀ ∈ H_0` with
`compBEdgeSet (upperFaceGraph T₁) b (insert b z₀) = ∅`. -/
private theorem get_upper_vacancy_in_H1 {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m)
    (hirr : IsIrreducible (signature (uprightTree f_L)))
    (hLconn : EdgeSlideGraphConnected (signature (uprightTree f_L)))
    {a b : Fin m} (hab : a ≠ b)
    (hRa : 0 < (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => g.1 v = some a).card)
    (hvac_gt : (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => g.1 v = some b).card <
      signature (uprightTree (combineUpright f_L g)) (Fin.last m)) :
    ∃ (T₁ : SpanningTree (m + 1)) (hconn₁ : (faceGraph T₁.1 (Fin.last m)).Connected),
      SlideReachable (uprightTree (combineUpright f_L g)) T₁ ∧
      signature (lowerFaceTree T₁ hconn₁) = signature (uprightTree f_L) ∧
      DegLeOne (upperFaceGraph T₁) b ∧
      (∃ x : Vertex m, (upperFaceGraph T₁).Adj x (flip x a)) ∧
      (∃ z : Vertex m, b ∉ z ∧ compBEdgeSet (upperFaceGraph T₁) b (insert b z) = ∅) := by
  classical
  let T := uprightTree (combineUpright f_L g)
  have hconn : (faceGraph T.1 (Fin.last m)).Connected := combineUpright_lower_connected f_L g
  have hlo : lowerFaceTree T hconn = uprightTree f_L := combineUpright_lowerFaceTree f_L g
  by_cases hex : ∃ v : { v : Vertex m // v.Nonempty }, b ∈ v.1 ∧ g.1 v = none
  · obtain ⟨⟨v, hvne⟩, hbv, hgv⟩ := hex
    obtain ⟨⟨xa, hxane⟩, hxa⟩ := Finset.card_pos.mp hRa
    have hgxa : g.1 ⟨xa, hxane⟩ = some a := (Finset.mem_filter.mp hxa).2
    have ha_in_xa : a ∈ xa := g.2 ⟨xa, hxane⟩ a hgxa
    have hadj_a : (upperFaceGraph T).Adj xa (flip xa a) := by
      rw [flip_eq_erase ha_in_xa, combineUpright_upperFaceGraph_adj]
      exact Or.inl ⟨hxane, a, hgxa, rfl⟩
    refine ⟨T, hconn, .refl, by rw [hlo], upright_degLeOne f_L g b, ⟨xa, hadj_a⟩,
      v.erase b, Finset.notMem_erase b v, ?_⟩
    rw [Finset.insert_erase hbv]
    exact upright_compBEdgeSet_empty_of_none f_L g hbv hgv
  · push Not at hex
    -- Every v ∈ vertVerts T has b ∉ v!
    have hV_not_b : ∀ v ∈ vertVerts T, b ∉ v := by
      intro v hv hbv
      rw [combineUpright_vertVerts] at hv
      rcases hv with rfl | ⟨hne, hgn⟩
      · exact Finset.notMem_empty b hbv
      · exact hex ⟨v, hne⟩ hbv hgn
    have hV_card : (vertVerts T).card = signature T (Fin.last m) := by
      dsimp only [T]
      rw [combineUpright_signature_last]
      have hEq : vertVerts (uprightTree (combineUpright f_L g)) = insert ∅
          ((Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => g.1 v = none).image Subtype.val) := by
        ext v
        rw [combineUpright_vertVerts]
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨hne, hg⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨v, hne⟩, hg, rfl⟩
        · rintro (rfl | ⟨⟨u, hune⟩, hg, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨hune, hg⟩
      rw [hEq, Finset.card_insert_of_notMem (by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro u _ h0; exact u.2.ne_empty h0),
        Finset.card_image_of_injective _ Subtype.val_injective]
      omega
    -- By pigeonhole, some X ∈ vertVerts T (with b ∉ X) has g (insert b X) ≠ some b!
    have hex_X : ∃ X ∈ vertVerts T, g.1 ⟨insert b X, ⟨b, Finset.mem_insert_self b X⟩⟩ ≠ some b := by
      by_contra hall
      push Not at hall
      let f_inj : Vertex m → { v : Vertex m // v.Nonempty } := fun X =>
        ⟨insert b X, ⟨b, Finset.mem_insert_self b X⟩⟩
      have hsub_img : (vertVerts T).image f_inj ⊆
          Finset.univ.filter (fun v : { v : Vertex m // v.Nonempty } => g.1 v = some b) := by
        intro w hw
        obtain ⟨X, hXV, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall X hXV⟩
      have hinj : Set.InjOn f_inj (vertVerts T) := by
        intro X hXV Y hYV hEq
        have hEq' : insert b X = insert b Y := congrArg Subtype.val hEq
        ext d
        by_cases hdb : d = b
        · subst hdb; simp [hV_not_b X hXV, hV_not_b Y hYV]
        · have := congrArg (fun s => d ∈ s) hEq'
          simpa [Finset.mem_insert, hdb] using this
      have hcard_le := Finset.card_le_card hsub_img
      rw [Finset.card_image_of_injOn hinj, hV_card] at hcard_le
      dsimp only [T] at hcard_le
      omega
    obtain ⟨X, hXV, hgX_ne_b⟩ := hex_X
    have hbX : b ∉ X := hV_not_b X hXV
    let Y : Vertex m := insert b X
    have hYne : Y.Nonempty := ⟨b, Finset.mem_insert_self b X⟩
    have hbY : b ∈ Y := Finset.mem_insert_self b X
    cases hgY : g.1 ⟨Y, hYne⟩ with
    | none => exact (hex ⟨Y, hYne⟩ hbY hgY).elim
    | some c =>
      have hcb : c ≠ b := fun hEq => hgX_ne_b (by rw [hgY, hEq])
      have hcY : c ∈ Y := g.2 ⟨Y, hYne⟩ c hgY
      have hcX : c ∈ X := by
        rcases Finset.mem_insert.mp hcY with rfl | h
        · exact (hcb rfl).elim
        · exact h
      have hXne : X.Nonempty := ⟨c, hcX⟩
      have hgX_none : g.1 ⟨X, hXne⟩ = none := by
        rw [combineUpright_vertVerts] at hXV
        rcases hXV with h0 | ⟨_, hgn⟩
        · exact (hXne.ne_empty h0).elim
        · exact hgn
      -- Slide (Y, flip Y c) down in direction b to (X, flip X c) via forest_slide_upper!
      have hflipY_b : flip Y b = X := by
        rw [flip_eq_erase hbY]; exact Finset.erase_insert hbX
      have hflipYc_b : flip (flip Y c) b = flip X c := by
        rw [flip_comm, hflipY_b]
      have heY : (upperFaceGraph T).Adj Y (flip Y c) := by
        rw [flip_eq_erase hcY, combineUpright_upperFaceGraph_adj]
        exact Or.inl ⟨hYne, c, hgY, rfl⟩
      have hsep : ¬ ((upperFaceGraph T).deleteEdges {s(Y, flip Y c)}).Reachable
          (flip Y b) (flip (flip Y c) b) := by
        rw [hflipY_b, hflipYc_b]
        intro hreach
        have hreachU : (upperFaceGraph T).Reachable X (flip X c) :=
          hreach.mono (SimpleGraph.deleteEdges_le _)
        have hsubX := subset_of_upperFaceGraph_reachable_root f_L g hXV hreachU
        have hnotc : c ∉ flip X c := by rw [flip_eq_erase hcX]; exact Finset.notMem_erase c X
        exact hnotc (hsubX hcX)
      obtain ⟨T₁, hconn₁, hreach₁, hlo₁, hup₁⟩ :=
        forest_slide_upper T hconn (hlo.symm ▸ hirr) (hlo.symm ▸ hLconn) hcb heY hsep
      rw [hflipY_b, hflipYc_b] at hup₁
      -- Construct g' agreeing with g except g' X = some c, g' Y = none!
      let g' : UpperAssign m :=
        ⟨fun v => if v.1 = X then some c else if v.1 = Y then none else g.1 v,
        by
          intro v d hd
          dsimp only at hd
          by_cases hvX : v.1 = X
          · rw [ite_eq_left hvX] at hd
            have := Option.some.inj hd; subst this; rwa [hvX]
          · rw [ite_eq_right hvX] at hd
            by_cases hvY : v.1 = Y
            · rw [ite_eq_left hvY] at hd; cases hd
            · rw [ite_eq_right hvY] at hd; exact g.2 v d hd⟩
      have hXY : X ≠ Y := fun hEq => hbX (hEq ▸ hbY)
      have hup_eq_g' : upperFaceGraph T₁ = upperFaceGraph (uprightTree (combineUpright f_L g')) := by
        rw [hup₁]
        ext u v
        simp only [T, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
          SimpleGraph.fromEdgeSet_adj, combineUpright_upperFaceGraph_adj]
        have hY_er : flip Y c = Y.erase c := flip_eq_erase hcY
        have hX_er : flip X c = X.erase c := flip_eq_erase hcX
        rw [hY_er, hX_er]
        have hg'_at : ∀ (w : Vertex m) (hw : w.Nonempty) (d : Fin m),
            g'.1 ⟨w, hw⟩ = some d ↔
              (w = X ∧ d = c) ∨ (w ≠ X ∧ w ≠ Y ∧ g.1 ⟨w, hw⟩ = some d) := by
          intro w hw d
          dsimp only [g']
          by_cases hwX : w = X
          · simp [hwX, eq_comm]
          · by_cases hwY : w = Y
            · rw [ite_eq_right hwX, ite_eq_left hwY]; simp [hwY, hXY.symm]
            · simp [hwX, hwY]
        have hne_X_er : X ≠ X.erase c := fun h => by
          have := congrArg Finset.card h; have := Finset.card_erase_lt_of_mem hcX; omega
        have hdir_match : ∀ (w z : Vertex m) (hw : w.Nonempty) (d : Fin m),
            g.1 ⟨w, hw⟩ = some d → z = w.erase d → (s(w, z) = s(Y, Y.erase c) ↔ w = Y) := by
          intro w z hw d hgd hwu
          constructor
          · intro hEq
            rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact h1
            · exfalso
              have hc1 : (Y.erase c).card < Y.card := Finset.card_erase_lt_of_mem hcY
              have hc2 : (w.erase d).card < w.card := Finset.card_erase_lt_of_mem (g.2 ⟨w, hw⟩ d hgd)
              rw [← hwu, h2, h1] at hc2; omega
          · intro rfl
            have hdc : d = c := Option.some.inj (hgd.symm.trans hgY)
            rw [hwu, hdc]
        constructor
        · rintro (⟨(⟨hu, d, hgd, hEq⟩ | ⟨hv, d, hgd, hEq⟩), hneY⟩ | ⟨hEqX, _⟩)
          · have huX : u ≠ X := fun h => by subst h; rw [hgX_none] at hgd; cases hgd
            have huY : u ≠ Y := fun h => hneY ((hdir_match u v hu d hgd hEq).mpr h)
            exact Or.inl ⟨hu, d, (hg'_at u hu d).mpr (Or.inr ⟨huX, huY, hgd⟩), hEq⟩
          · have hvX : v ≠ X := fun h => by subst h; rw [hgX_none] at hgd; cases hgd
            have hvY : v ≠ Y := fun h => hneY (by rw [Sym2.eq_swap]; exact (hdir_match v u hv d hgd hEq).mpr h)
            exact Or.inr ⟨hv, d, (hg'_at v hv d).mpr (Or.inr ⟨hvX, hvY, hgd⟩), hEq⟩
          · rcases Sym2.eq_iff.mp hEqX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨hXne, c, (hg'_at u hXne c).mpr (Or.inl ⟨rfl, rfl⟩), rfl⟩
            · exact Or.inr ⟨hXne, c, (hg'_at v hXne c).mpr (Or.inl ⟨rfl, rfl⟩), rfl⟩
        · rintro (⟨hu, d, hgd, hEq⟩ | ⟨hv, d, hgd, hEq⟩)
          · rcases (hg'_at u hu d).mp hgd with ⟨rfl, rfl⟩ | ⟨huX, huY, hgd'⟩
            · right; rw [hEq]; exact ⟨rfl, hne_X_er⟩
            · left
              refine ⟨Or.inl ⟨hu, d, hgd', hEq⟩, fun hm => huY ((hdir_match u v hu d hgd' hEq).mp hm)⟩
          · rcases (hg'_at v hv d).mp hgd with ⟨rfl, rfl⟩ | ⟨hvX, hvY, hgd'⟩
            · right; rw [hEq]; exact ⟨Sym2.eq_swap, hne_X_er.symm⟩
            · left
              refine ⟨Or.inr ⟨hv, d, hgd', hEq⟩, fun hm => hvY ((hdir_match v u hv d hgd' hEq).mp (by rw [Sym2.eq_swap]; exact hm))⟩
      -- Confirm an a-edge exists in U₁ (from g' having same a-quota as g!):
      have hex_a : ∃ x : Vertex m, (upperFaceGraph T₁).Adj x (flip x a) := by
        obtain ⟨⟨xa, hxane⟩, hxa⟩ := Finset.card_pos.mp hRa
        have hgxa : g.1 ⟨xa, hxane⟩ = some a := (Finset.mem_filter.mp hxa).2
        by_cases hxaY : xa = Y
        · subst hxaY
          have hca : c = a := Option.some.inj (hgY.symm.trans hgxa)
          subst hca
          refine ⟨X, ?_⟩
          rw [hup_eq_g', flip_eq_erase hcX, combineUpright_upperFaceGraph_adj]
          exact Or.inl ⟨hXne, c, by simp [g'], rfl⟩
        · have hxaX : xa ≠ X := fun h => by subst h; rw [hgX_none] at hgxa; cases hgxa
          have ha_in : a ∈ xa := g.2 ⟨xa, hxane⟩ a hgxa
          refine ⟨xa, ?_⟩
          rw [hup_eq_g', flip_eq_erase ha_in, combineUpright_upperFaceGraph_adj]
          exact Or.inl ⟨hxane, a, by simp [g', hxaX, hxaY, hgxa], rfl⟩
      refine ⟨T₁, hconn₁, hreach₁, by rwa [hlo] at hlo₁, ?_, hex_a, X, hbX, ?_⟩
      · rw [hup_eq_g']; exact upright_degLeOne f_L g' b
      · rw [hup_eq_g']
        change compBEdgeSet (upperFaceGraph (uprightTree (combineUpright f_L g'))) b Y = ∅
        exact upright_compBEdgeSet_empty_of_none f_L g' hbY (by dsimp only [g']; rw [ite_eq_right hXY.symm, ite_eq_left rfl])

/-- Single step of sliding a `b`-edge `(w, flip w b)` in direction `d ≠ b` inside `upperFaceGraph T`
preserves `deleteDirEdges U b` identically, moves the single `b`-edge from `w` to `flip w d`,
and preserves `DegLeOne` when `compBEdgeSet U b (flip w d)` is empty (or equals `{w}`)! -/
private theorem slide_b_edge_step {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected)
    (hirr : IsIrreducible (signature (lowerFaceTree T hconn)))
    (hLconn : EdgeSlideGraphConnected (signature (lowerFaceTree T hconn)))
    {b d : Fin m} (hbd : b ≠ d) {w : Vertex m} (hbw : b ∈ w)
    (hdeg : DegLeOne (upperFaceGraph T) b)
    (he : (upperFaceGraph T).Adj w (flip w b))
    (htgt_empty : compBEdgeSet (upperFaceGraph T) b (flip w d) = ∅ ∨
      compBEdgeSet (upperFaceGraph T) b (flip w d) = {w}) :
    ∃ (T' : SpanningTree (m + 1)) (hconn' : (faceGraph T'.1 (Fin.last m)).Connected),
      SlideReachable T T' ∧
      signature (lowerFaceTree T' hconn') = signature (lowerFaceTree T hconn) ∧
      deleteDirEdges (upperFaceGraph T') b = deleteDirEdges (upperFaceGraph T) b ∧
      DegLeOne (upperFaceGraph T') b ∧
      (∀ u : Vertex m, b ∈ u →
        ((upperFaceGraph T').Adj u (flip u b) ↔
          (u = flip w d) ∨ (u ≠ w ∧ (upperFaceGraph T).Adj u (flip u b)))) := by
  classical
  let U := upperFaceGraph T
  let U' := U.deleteEdges {s(w, flip w b)}
  have hsubU : U ≤ hypercube m := upperFaceGraph_le_hypercube T
  have hsubU' : U' ≤ hypercube m := (SimpleGraph.deleteEdges_le _).trans hsubU
  have hb_wd : b ∈ flip w d := by rw [mem_flip_of_ne w hbd]; exact hbw
  have hb_wb : b ∉ flip w b := by rw [mem_flip]; simp [hbw]
  have hb_wdb : b ∉ flip (flip w b) d := by rw [mem_flip_of_ne _ hbd]; exact hb_wb
  -- Key acyclicity check: in U', compBEdgeSet U' b (flip w d) = ∅!
  have hF0_eq' : deleteDirEdges U' b = deleteDirEdges U b := by
    ext u v
    simp only [deleteDirEdges_adj, U', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨huv, _⟩, hne⟩; exact ⟨huv, hne⟩
    · rintro ⟨huv, hne⟩
      refine ⟨⟨huv, fun hEq => ?_⟩, hne⟩
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩
      · exact hne rfl
      · exact hne (by rw [← h2, flip_flip])
  have hempty' : compBEdgeSet U' b (flip w d) = ∅ := by
    ext u
    simp only [Finset.notMem_empty, iff_false]
    intro hu
    obtain ⟨hbu, hru, hadju⟩ := mem_compBEdgeSet.mp hu
    rw [hF0_eq'] at hru
    have huU : u ∈ compBEdgeSet U b (flip w d) := mem_compBEdgeSet.mpr ⟨hbu, hru, hadju.1⟩
    rcases htgt_empty with h0 | h1
    · rw [h0] at huU; exact Finset.notMem_empty u huU
    · rw [h1, Finset.mem_singleton] at huU
      subst huU
      exact hadju.2 ⟨rfl, (flip_ne u b).symm⟩
  have hsep : ¬ U'.Reachable (flip w d) (flip (flip w b) d) :=
    not_reachable_H0_of_compBEdgeSet_empty hsubU' hb_wd hb_wdb hempty'
  obtain ⟨T', hconn', hreach', hlo', hup'⟩ :=
    forest_slide_upper T hconn hirr hLconn hbd he hsep
  have hF0_eq : deleteDirEdges (upperFaceGraph T') b = deleteDirEdges U b := by
    rw [hup']
    ext u v
    simp only [deleteDirEdges_adj, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff, SimpleGraph.fromEdgeSet_adj]
    constructor
    · rintro ⟨(⟨huv, _⟩ | ⟨hEq, _⟩), hne⟩
      · exact ⟨huv, hne⟩
      · exfalso
        rw [flip_comm w b d] at hEq
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩
        · exact hne rfl
        · exact hne (by rw [← h2, flip_flip])
    · rintro ⟨huv, hne⟩
      refine ⟨Or.inl ⟨huv, fun hEq => ?_⟩, hne⟩
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩
      · exact hne rfl
      · exact hne (by rw [← h2, flip_flip])
  have hb_iff : ∀ u : Vertex m, b ∈ u →
      ((upperFaceGraph T').Adj u (flip u b) ↔
        u = flip w d ∨ (u ≠ w ∧ U.Adj u (flip u b))) := by
    intro u hbu
    rw [hup']
    simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      SimpleGraph.fromEdgeSet_adj, flip_comm w b d]
    have hsym_eq : ∀ z : Vertex m, b ∈ z → (s(u, flip u b) = s(z, flip z b) ↔ u = z) := by
      intro z hbz
      constructor
      · intro hEq
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨h1, _⟩
        · rfl
        · exfalso; rw [h1, mem_flip] at hbu; exact hbu.mp hbz rfl
      · intro rfl; rfl
    rw [hsym_eq w hbw, hsym_eq (flip w d) hb_wd]
    have hne_self : u ≠ flip u b := (flip_ne u b).symm
    tauto
  have hdeg' : DegLeOne (upperFaceGraph T') b := by
    intro v hbv
    refine Finset.card_le_one.mpr ?_
    intro u₁ hu₁ u₂ hu₂
    obtain ⟨hbu₁, hr₁, hadj₁⟩ := mem_compBEdgeSet.mp hu₁
    obtain ⟨hbu₂, hr₂, hadj₂⟩ := mem_compBEdgeSet.mp hu₂
    rw [hF0_eq] at hr₁ hr₂
    have h1 := (hb_iff u₁ hbu₁).mp hadj₁
    have h2 := (hb_iff u₂ hbu₂).mp hadj₂
    have hno_other : ∀ u : Vertex m, b ∈ u → (deleteDirEdges U b).Reachable (flip w d) u →
        u ≠ w → ¬ U.Adj u (flip u b) := by
      intro u hbu hru huw hadju
      have hu_in : u ∈ compBEdgeSet U b (flip w d) := mem_compBEdgeSet.mpr ⟨hbu, hru, hadju⟩
      rcases htgt_empty with h0 | h1'
      · rw [h0] at hu_in; exact Finset.notMem_empty u hu_in
      · rw [h1', Finset.mem_singleton] at hu_in; exact huw hu_in
    rcases h1 with rfl | ⟨h1w, h1U⟩ <;> rcases h2 with rfl | ⟨h2w, h2U⟩
    · rfl
    · exfalso; exact hno_other u₂ hbu₂ (hr₁.symm.trans hr₂) h2w h2U
    · exfalso; exact hno_other u₁ hbu₁ (hr₂.symm.trans hr₁) h1w h1U
    · exact Finset.card_le_one.mp (hdeg v hbv)
        u₁ (mem_compBEdgeSet.mpr ⟨hbu₁, hr₁, h1U⟩)
        u₂ (mem_compBEdgeSet.mpr ⟨hbu₂, hr₂, h2U⟩)
  exact ⟨T', hconn', hreach', hlo', hF0_eq, hdeg', hb_iff⟩

/-- Walk the unique `b`-edge `(w, flip w b)` along a walk inside its `(deleteDirEdges U b)`-component
to any target vertex `y` in the same component. -/
private theorem walk_b_pebble_in_component {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected)
    (hirr : IsIrreducible (signature (lowerFaceTree T hconn)))
    (hLconn : EdgeSlideGraphConnected (signature (lowerFaceTree T hconn)))
    {b : Fin m} {w y : Vertex m} (hbw : b ∈ w)
    (hdeg : DegLeOne (upperFaceGraph T) b)
    (he : (upperFaceGraph T).Adj w (flip w b))
    (hreach : (deleteDirEdges (upperFaceGraph T) b).Reachable w y) :
    ∃ (T' : SpanningTree (m + 1)) (hconn' : (faceGraph T'.1 (Fin.last m)).Connected),
      SlideReachable T T' ∧
      signature (lowerFaceTree T' hconn') = signature (lowerFaceTree T hconn) ∧
      deleteDirEdges (upperFaceGraph T') b = deleteDirEdges (upperFaceGraph T) b ∧
      DegLeOne (upperFaceGraph T') b ∧
      (upperFaceGraph T').Adj y (flip y b) ∧
      (∀ v : Vertex m, b ∈ v → ¬ (deleteDirEdges (upperFaceGraph T) b).Reachable w v →
        compBEdgeSet (upperFaceGraph T') b v = compBEdgeSet (upperFaceGraph T) b v) := by
  let F0 := deleteDirEdges (upperFaceGraph T) b
  suffices ∀ {w' : Vertex m} (p : F0.Walk w' y) (Tcur : SpanningTree (m + 1))
      (hconn_c : (faceGraph Tcur.1 (Fin.last m)).Connected),
      signature (lowerFaceTree Tcur hconn_c) = signature (lowerFaceTree T hconn) →
      deleteDirEdges (upperFaceGraph Tcur) b = F0 →
      b ∈ w' →
      DegLeOne (upperFaceGraph Tcur) b →
      (upperFaceGraph Tcur).Adj w' (flip w' b) →
      ∃ (T' : SpanningTree (m + 1)) (hconn' : (faceGraph T'.1 (Fin.last m)).Connected),
        SlideReachable Tcur T' ∧
        signature (lowerFaceTree T' hconn') = signature (lowerFaceTree T hconn) ∧
        deleteDirEdges (upperFaceGraph T') b = F0 ∧
        DegLeOne (upperFaceGraph T') b ∧
        (upperFaceGraph T').Adj y (flip y b) ∧
        (∀ v : Vertex m, b ∈ v → ¬ F0.Reachable w' v →
          compBEdgeSet (upperFaceGraph T') b v = compBEdgeSet (upperFaceGraph Tcur) b v) by
    obtain ⟨p⟩ := hreach
    exact this p T hconn rfl rfl hbw hdeg he
  clear hreach hbw hdeg he
  intro w' p
  induction p with
  | nil =>
    intro Tcur hconn_c hlo_c hF0_c _ hdeg_c he_c
    exact ⟨Tcur, hconn_c, .refl, hlo_c, hF0_c, hdeg_c, he_c, fun _ _ _ => rfl⟩
  | @cons u v z huv p' ih =>
    intro Tcur hconn_c hlo_c hF0_c hbu hdeg_c he_c
    have hsubU := upperFaceGraph_le_hypercube Tcur
    have huv_c : (deleteDirEdges (upperFaceGraph Tcur) b).Adj u v := by rw [hF0_c]; exact huv
    obtain ⟨hadj, hne_b⟩ := deleteDirEdges_adj.mp huv_c
    obtain ⟨d, hd⟩ := hsubU hadj
    have hbd : b ≠ d := fun hEq => hne_b (by rw [← hd, hEq])
    have hbv : b ∈ v := by rw [← hd, mem_flip_of_ne u hbd]; exact hbu
    have hcomp_v : compBEdgeSet (upperFaceGraph Tcur) b (flip u d) = {u} := by
      rw [hd]
      ext x
      simp only [mem_compBEdgeSet, Finset.mem_singleton]
      constructor
      · intro hx
        have hu_mem : u ∈ compBEdgeSet (upperFaceGraph Tcur) b v :=
          mem_compBEdgeSet.mpr ⟨hbu, huv_c.symm.reachable, he_c⟩
        exact Finset.card_le_one.mp (hdeg_c v hbv)
          x (mem_compBEdgeSet.mpr hx) u hu_mem
      · rintro rfl
        exact ⟨hbu, huv_c.symm.reachable, he_c⟩
    obtain ⟨T₁, hconn₁, hstep₁, hlo₁, hF0₁, hdeg₁, hb_iff₁⟩ :=
      slide_b_edge_step Tcur hconn_c (hlo_c.symm ▸ hirr) (hlo_c.symm ▸ hLconn) hbd hbu hdeg_c he_c (Or.inr hcomp_v)
    have he₁ : (upperFaceGraph T₁).Adj v (flip v b) := by
      rw [hb_iff₁ v hbv]; left; exact hd.symm
    obtain ⟨T₂, hconn₂, hreach₂, hlo₂, hF0₂, hdeg₂, he₂, hpres₂⟩ :=
      ih T₁ hconn₁ (hlo₁.trans hlo_c) (hF0₁.trans hF0_c) hbv hdeg₁ he₁
    refine ⟨T₂, hconn₂, hstep₁.trans hreach₂, hlo₂, hF0₂, hdeg₂, he₂, ?_⟩
    intro q hbq hnotreach
    have hnotreach₁ : ¬ F0.Reachable v q := fun hr => hnotreach (huv.reachable.trans hr)
    rw [hpres₂ q hbq hnotreach₁]
    ext x
    simp only [mem_compBEdgeSet, hF0₁, hF0_c]
    constructor
    · rintro ⟨hbx, hrq, hadjx⟩
      have hne_v : x ≠ v := fun h => hnotreach (huv.reachable.trans (h ▸ hrq.symm))
      rw [hb_iff₁ x hbx, hd] at hadjx
      rcases hadjx with rfl | ⟨_, hU⟩
      · exact (hne_v rfl).elim
      · exact ⟨hbx, hrq, hU⟩
    · rintro ⟨hbx, hrq, hadjx⟩
      have hne_u : x ≠ u := fun h => hnotreach (h ▸ hrq.symm)
      refine ⟨hbx, hrq, (hb_iff₁ x hbx).mpr (Or.inr ⟨hne_u, hadjx⟩)⟩

/-- Half 2 (`exchange_any_pair_of_irreducible`): for ANY upright tree `T = uprightTree (combineUpright f_L g)`
with irreducible lower signature `L` (`EdgeSlideGraphConnected L`), ANY `a ≠ b` with `R a ≥ 1`
and `|vertVerts T| > R b`, slides `T` to an upright tree `T'` whose lower signature replaces one
`b`-edge by one `a`-edge! -/
theorem exchange_any_pair_of_irreducible {m : ℕ}
    (f_L : UprightSection m) (g : UpperAssign m)
    (hirr : IsIrreducible (signature (uprightTree f_L)))
    (hLconn : EdgeSlideGraphConnected (signature (uprightTree f_L)))
    {a b : Fin m} (hab : a ≠ b)
    (hRa : 0 < (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => g.1 v = some a).card)
    (hvac_gt : (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } => g.1 v = some b).card <
      signature (uprightTree (combineUpright f_L g)) (Fin.last m)) :
    ∃ f' : UprightSection (m + 1),
      SlideReachable (uprightTree (combineUpright f_L g)) (uprightTree f') ∧
      signature (uprightTree (lowerPart f')) a = signature (uprightTree f_L) a + 1 ∧
      signature (uprightTree (lowerPart f')) b + 1 = signature (uprightTree f_L) b ∧
      (∀ j : Fin m, j ≠ a → j ≠ b →
        signature (uprightTree (lowerPart f')) j = signature (uprightTree f_L) j) := by
  classical
  obtain ⟨T₁, hconn₁, hreach₁, hlo₁, hdeg₁, ⟨x, hxa⟩, ⟨z₀, hbz₀, hempty₀⟩⟩ :=
    get_upper_vacancy_in_H1 f_L g hirr hLconn hab hRa hvac_gt
  let u : Vertex m := x.erase b
  have hbu : b ∉ u := Finset.notMem_erase b x
  -- Core pebble descent on r = (symmDiff u z).card:
  have hdescent : ∀ (r : ℕ) (T : SpanningTree (m + 1))
      (hconn : (faceGraph T.1 (Fin.last m)).Connected),
      signature (lowerFaceTree T hconn) = signature (uprightTree f_L) →
      DegLeOne (upperFaceGraph T) b →
      (upperFaceGraph T).Adj x (flip x a) →
      (∃ z : Vertex m, b ∉ z ∧ compBEdgeSet (upperFaceGraph T) b (insert b z) = ∅ ∧
        (symmDiff u z).card ≤ r) →
      ∃ (T' : SpanningTree (m + 1)) (hconn' : (faceGraph T'.1 (Fin.last m)).Connected),
        SlideReachable T T' ∧
        signature (lowerFaceTree T' hconn') a = signature (uprightTree f_L) a + 1 ∧
        signature (lowerFaceTree T' hconn') b + 1 = signature (uprightTree f_L) b ∧
        (∀ j : Fin m, j ≠ a → j ≠ b →
          signature (lowerFaceTree T' hconn') j = signature (uprightTree f_L) j) := by
    intro r
    induction r with
    | zero =>
      intro T hconn hlo hdeg hx_adj ⟨z, hbz, hempty, hle⟩
      have hzu : u = z := symmDiff_eq_bot.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle))
      subst hzu
      have hsplit : ¬ (upperFaceGraph T).Reachable x (flip x b) := by
        have hsubU := upperFaceGraph_le_hypercube T
        by_cases hbx : b ∈ x
        · have hx_eq : insert b u = x := Finset.insert_erase hbx
          have hxb : flip x b = u := flip_eq_erase hbx
          rw [hx_eq] at hempty
          rw [hxb]
          exact not_reachable_H0_of_compBEdgeSet_empty hsubU hbx hbu hempty
        · have hx_eq : u = x := Finset.erase_eq_of_notMem hbx
          have hxb : flip x b = insert b u := by rw [flip_eq_insert hbx, hx_eq]
          rw [hxb]
          intro hr
          exact not_reachable_H0_of_compBEdgeSet_empty hsubU
            (Finset.mem_insert_self b u) hbx hempty hr.symm
      obtain ⟨T', hconn', hreach', hsa, hsb, hsother⟩ :=
        exchange_of_split_b_neighbor T hconn (hlo.symm ▸ hirr) (hlo.symm ▸ hLconn) x hab hx_adj hsplit
      rw [hlo] at hsa hsb hsother
      exact ⟨T', hconn', hreach', hsa, hsb, hsother⟩
    | succ r ih =>
      intro T hconn hlo hdeg hx_adj ⟨z, hbz, hempty, hle⟩
      by_cases hzero : (symmDiff u z).card ≤ r
      · exact ih T hconn hlo hdeg hx_adj ⟨z, hbz, hempty, hzero⟩
      · have hpos : (symmDiff u z).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨d, hd_sym⟩ := hpos
        have hbd : b ≠ d := by
          intro hEq; subst hEq
          rw [Finset.mem_symmDiff] at hd_sym
          rcases hd_sym with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hbu h1
          · exact hbz h2
        let y : Vertex m := flip z d
        have hby : b ∉ y := by rw [mem_flip_of_ne z hbd]; exact hbz
        have hdist_y : (symmDiff u y).card ≤ r := by
          have hEq : symmDiff u y = (symmDiff u z).erase d := by
            ext c
            simp only [y, flip, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
            by_cases hcd : c = d
            · subst hcd; simp only [ne_eq, not_true_eq_false, false_and, iff_false]
              rw [Finset.mem_symmDiff] at hd_sym
              tauto
            · simp [hcd]
          rw [hEq, Finset.card_erase_of_mem hd_sym]
          omega
        by_cases hy_empty : compBEdgeSet (upperFaceGraph T) b (insert b y) = ∅
        · exact ih T hconn hlo hdeg hx_adj ⟨y, hby, hy_empty, hdist_y⟩
        · obtain ⟨w, hw⟩ := Finset.ne_empty_iff_nonempty.mp hy_empty
          obtain ⟨hbw, hreach_yw, he_w⟩ := mem_compBEdgeSet.mp hw
          -- Walk pebble w to insert b y inside its F0-component!
          obtain ⟨T₂, hconn₂, hreach₂, hlo₂, hF0₂, hdeg₂, he_y, hpres₂⟩ :=
            walk_b_pebble_in_component T hconn (hlo.symm ▸ hirr) (hlo.symm ▸ hLconn)
              hbw hdeg he_w hreach_yw.symm
          have hby_ins : b ∈ insert b y := Finset.mem_insert_self b y
          have hbz_ins : b ∈ insert b z := Finset.mem_insert_self b z
          have hflip_yd : flip (insert b y) d = insert b z := by
            ext c
            by_cases hcb : c = b
            · subst hcb; simp [mem_flip_of_ne _ hbd]
            · by_cases hcd : c = d
              · subst hcd; simp [y, mem_flip, hbd.symm]
              · simp [y, mem_flip_of_ne _ hcd, hcb]
          have hnotreach_wz : ¬ (deleteDirEdges (upperFaceGraph T) b).Reachable w (insert b z) := by
            intro hr
            have hw_in : w ∈ compBEdgeSet (upperFaceGraph T) b (insert b z) :=
              mem_compBEdgeSet.mpr ⟨hbw, hr.symm, he_w⟩
            rw [hempty] at hw_in; exact Finset.notMem_empty w hw_in
          have hempty_z2 : compBEdgeSet (upperFaceGraph T₂) b (flip (insert b y) d) = ∅ := by
            rw [hflip_yd, hpres₂ (insert b z) hbz_ins hnotreach_wz, hempty]
          -- Step pebble from insert b y to insert b z!
          obtain ⟨T₃, hconn₃, hreach₃, hlo₃, hF0₃, hdeg₃, hb_iff₃⟩ :=
            slide_b_edge_step T₂ hconn₂ ((hlo₂.trans hlo).symm ▸ hirr) ((hlo₂.trans hlo).symm ▸ hLconn)
              hbd hby_ins hdeg₂ he_y (Or.inl hempty_z2)
          -- Verify (x, flip x a) is still in upperFaceGraph T₃ (since a ≠ b, F0 is unchanged!)
          have hx_adj₃ : (upperFaceGraph T₃).Adj x (flip x a) := by
            have hxF0 : (deleteDirEdges (upperFaceGraph T) b).Adj x (flip x a) :=
              deleteDirEdges_adj.mpr ⟨hx_adj, fun hEq => hab (flip_eq_iff_dir_eq hEq)⟩
            rw [← hF0₂, ← hF0₃] at hxF0
            exact (deleteDirEdges_adj.mp hxF0).1
          -- Verify compBEdgeSet (upperFaceGraph T₃) b (insert b y) = ∅!
          have hempty_y3 : compBEdgeSet (upperFaceGraph T₃) b (insert b y) = ∅ := by
            ext q
            simp only [Finset.notMem_empty, iff_false]
            intro hq
            obtain ⟨hbq, hrq, hadjq⟩ := mem_compBEdgeSet.mp hq
            rw [hF0₃] at hrq
            rw [hb_iff₃ q hbq] at hadjq
            rcases hadjq with rfl | ⟨hq_ne, hU₂⟩
            · have h2 : (deleteDirEdges (upperFaceGraph T₂) b).Reachable (insert b y) (insert b z) := by
                rwa [← hflip_yd]
              have h3 : (deleteDirEdges (upperFaceGraph T) b).Reachable w (insert b z) := by
                rw [hF0₂] at h2; exact hreach_yw.symm.trans h2
              exact hnotreach_wz h3
            · have hq_in : q ∈ compBEdgeSet (upperFaceGraph T₂) b (insert b y) :=
                mem_compBEdgeSet.mpr ⟨hbq, hrq, hU₂⟩
              have hy_in : insert b y ∈ compBEdgeSet (upperFaceGraph T₂) b (insert b y) :=
                mem_compBEdgeSet.mpr ⟨hby_ins, SimpleGraph.Reachable.refl _, he_y⟩
              exact hq_ne (Finset.card_le_one.mp (hdeg₂ (insert b y) hby_ins) q hq_in _ hy_in)
          obtain ⟨T', hconn', hreach', hsa, hsb, hsother⟩ :=
            ih T₃ hconn₃ (hlo₃.trans (hlo₂.trans hlo)) hdeg₃ hx_adj₃ ⟨y, hby, hempty_y3, hdist_y⟩
          exact ⟨T', hconn', hreach₂.trans (hreach₃.trans hreach'), hsa, hsb, hsother⟩
  obtain ⟨T', hconn', hreach₂, hsa, hsb, hsother⟩ :=
    hdescent (symmDiff u z₀).card T₁ hconn₁ hlo₁ hdeg₁ hxa ⟨z₀, hbz₀, hempty₀, le_rfl⟩
  -- Slide T' to an upright tree preserving its lower-face signature!
  obtain ⟨f', hup_reach, hdir_eq⟩ := exists_upright_preserving_face T' (Fin.last m) hconn'
  have hlo_eq : signature (uprightTree (lowerPart f')) = signature (lowerFaceTree T' hconn') := by
    funext i
    have h1 := lowerFaceTree_signature (uprightTree f') (combineUpright_lower_connected (lowerPart f') (upperPart f')
      |> fun hc => by rwa [combineUpright_eta f'] at hc) i
    have h2 := lowerFaceTree_signature T' hconn' i
    have h3 : lowerFaceTree (uprightTree f')
        (by rw [← combineUpright_eta f']; exact combineUpright_lower_connected _ _) =
        uprightTree (lowerPart f') := by
      have hc := combineUpright_lowerFaceTree (lowerPart f') (upperPart f')
      convert hc using 2
      exact congrArg uprightTree (combineUpright_eta f').symm
    rw [h3] at h1
    rw [h1, hdir_eq i.castSucc, ← h2]
  rw [← hlo_eq] at hsa hsb hsother
  exact ⟨f', hreach₁.trans (hreach₂.trans hup_reach), hsa, hsb, hsother⟩

/-- Crucial arithmetic lemma for Half 2: given `m >= 3`, water-filling split `D` of ordered
irreducible `I`, and any irreducible `L <= I ∘ castSucc` with `L ≠ D`, picking `b` maximizing
`L b` among `{j | L j > D j}` and any `a` with `L a < D a` produces `L' = L - e_b + e_a`
which is STILL IRREDUCIBLE and strictly reduces the `L^1` distance to `D`! -/
theorem irreducible_after_max_excess_swap {m : ℕ} (hm : 3 ≤ m)
    {I : Fin (m + 1) → ℕ} {D L : Fin m → ℕ}
    (hD_mono : Monotone D) (hD_irr : IsIrreducible D)
    (hD_basin : ∀ i : Fin m, D i < I i.castSucc → D ⟨m - 1, by omega⟩ - 1 ≤ D i)
    (hL_irr : IsIrreducible L)
    (hL_le : ∀ i : Fin m, L i ≤ I i.castSucc)
    (hLD : L ≠ D) :
    ∃ a b : Fin m, a ≠ b ∧ L a < D a ∧ D b < L b ∧
      IsIrreducible (Function.update (Function.update L a (L a + 1)) b (L b - 1)) := by
  classical
  have hD_sum : ∑ i : Fin m, D i = 2 ^ m - 1 := (isIrreducible_iff D).mp hD_irr |>.1
  have hL_sum : ∑ i : Fin m, L i = 2 ^ m - 1 := (isIrreducible_iff L).mp hL_irr |>.1
  -- Both {j | L j > D j} and {i | L i < D i} are nonempty!
  let hiSet := Finset.univ.filter (fun j : Fin m => D j < L j)
  let loSet := Finset.univ.filter (fun i : Fin m => L i < D i)
  have hhi_ne : hiSet.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hle : ∀ i : Fin m, L i ≤ D i := fun i => by
      by_contra hlt; push Not at hlt
      have : i ∈ hiSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [hempty] at this; exact Finset.notMem_empty i this
    apply hLD; funext i
    have hlt_false : ¬ L i < D i := fun hlt => by
      have hsum_lt : ∑ j : Fin m, L j < ∑ j : Fin m, D j :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
      omega
    have := hle i; omega
  have hlo_ne : loSet.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hge : ∀ i : Fin m, D i ≤ L i := fun i => by
      by_contra hlt; push Not at hlt
      have : i ∈ loSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [hempty] at this; exact Finset.notMem_empty i this
    apply hLD; funext i
    have hlt_false : ¬ D i < L i := fun hlt => by
      have hsum_lt : ∑ j : Fin m, D j < ∑ j : Fin m, L j :=
        Finset.sum_lt_sum (fun j _ => hge j) ⟨i, Finset.mem_univ i, hlt⟩
      omega
    have := hge i; omega
  obtain ⟨b, hb_mem, hb_max⟩ := Finset.exists_max_image hiSet L hhi_ne
  obtain ⟨a, ha_mem⟩ := hlo_ne
  have hDb_lt : D b < L b := (Finset.mem_filter.mp hb_mem).2
  have hLa_lt : L a < D a := (Finset.mem_filter.mp ha_mem).2
  have hab : a ≠ b := fun hEq => by subst hEq; omega
  set L' := Function.update (Function.update L a (L a + 1)) b (L b - 1)
  refine ⟨a, b, hab, hLa_lt, hDb_lt, ?_⟩
  change IsIrreducible L'
  rw [isIrreducible_iff]
  have hL'_a : L' a = L a + 1 := by simp [L', hab]
  have hL'_b : L' b = L b - 1 := by simp [L']
  have hL'_other : ∀ i : Fin m, i ≠ a → i ≠ b → L' i = L i := fun i hia hib => by
    simp [L', hia, hib]
  have hLb_ge2 : 2 ≤ L b := by
    have h1 := (isIrreducible_iff L).mp hL_irr |>.2 {b} (Finset.singleton_nonempty b) (fun hEq => by
      have := congrArg Finset.card hEq; simp at this; omega)
    simpa using h1
  have hsum_L' : ∑ i : Fin m, L' i = 2 ^ m - 1 := by
    have h1 : ∑ i : Fin m, L' i = L' a + L' b + ∑ i ∈ (Finset.univ.erase b).erase a, L' i := by
      rw [← Finset.add_sum_erase Finset.univ L' (Finset.mem_univ b)]
      rw [← Finset.add_sum_erase (Finset.univ.erase b) L' (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)]
      ring
    have h2 : ∑ i : Fin m, L i = L a + L b + ∑ i ∈ (Finset.univ.erase b).erase a, L i := by
      rw [← Finset.add_sum_erase Finset.univ L (Finset.mem_univ b)]
      rw [← Finset.add_sum_erase (Finset.univ.erase b) L (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)]
      ring
    have hrest : ∑ i ∈ (Finset.univ.erase b).erase a, L' i =
        ∑ i ∈ (Finset.univ.erase b).erase a, L i :=
      Finset.sum_congr rfl fun i hi => by
        have hia : i ≠ a := (Finset.mem_erase.mp hi).1
        have hib : i ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        exact hL'_other i hia hib
    rw [h1, hL'_a, hL'_b, hrest]
    omega
  refine ⟨hsum_L', fun S hSne hSneU => ?_⟩
  by_contra hbad
  push Not at hbad
  have hSL_ge : 2 ^ S.card ≤ ∑ i ∈ S, L i := (isIrreducible_iff L).mp hL_irr |>.2 S hSne hSneU
  -- Comparing ∑_{i ∈ S} L' i vs ∑_{i ∈ S} L i forces b ∈ S, a ∉ S, and ∑_{i ∈ S} L i = 2 ^ S.card!
  have hbS : b ∈ S := by
    by_contra hnb
    have hle : ∑ i ∈ S, L i ≤ ∑ i ∈ S, L' i := Finset.sum_le_sum fun i hi => by
      have hib : i ≠ b := fun h => hnb (h ▸ hi)
      by_cases hia : i = a
      · subst hia; rw [hL'_a]; omega
      · rw [hL'_other i hia hib]
    omega
  have haS : a ∉ S := by
    intro ha_in
    have hsum_eq : ∑ i ∈ S, L' i = ∑ i ∈ S, L i := by
      have h1 : ∑ i ∈ S, L' i = L' a + L' b + ∑ i ∈ (S.erase b).erase a, L' i := by
        rw [← Finset.add_sum_erase S L' hbS]
        rw [← Finset.add_sum_erase (S.erase b) L' (Finset.mem_erase.mpr ⟨hab, ha_in⟩)]
        ring
      have h2 : ∑ i ∈ S, L i = L a + L b + ∑ i ∈ (S.erase b).erase a, L i := by
        rw [← Finset.add_sum_erase S L hbS]
        rw [← Finset.add_sum_erase (S.erase b) L (Finset.mem_erase.mpr ⟨hab, ha_in⟩)]
        ring
      have hrest : ∑ i ∈ (S.erase b).erase a, L' i = ∑ i ∈ (S.erase b).erase a, L i :=
        Finset.sum_congr rfl fun i hi => by
          have hia : i ≠ a := (Finset.mem_erase.mp hi).1
          have hib : i ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          exact hL'_other i hia hib
      rw [h1, h2, hL'_a, hL'_b, hrest]; omega
    omega
  have hsum_SL : ∑ i ∈ S, L i = 2 ^ S.card := by
    have hdiff : ∑ i ∈ S, L' i + 1 = ∑ i ∈ S, L i := by
      rw [← Finset.add_sum_erase S L' hbS, ← Finset.add_sum_erase S L hbS, hL'_b]
      have hrest : ∑ i ∈ S.erase b, L' i = ∑ i ∈ S.erase b, L i :=
        Finset.sum_congr rfl fun i hi => by
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          have hia : i ≠ a := fun h => haS (h ▸ (Finset.mem_erase.mp hi).2)
          exact hL'_other i hia hib
      rw [hrest]; omega
    omega
  -- Basin property gives t := D (m - 1) ≤ L b, and EVERY j : Fin m satisfies L j ≤ L b!
  let lastD : Fin m := ⟨m - 1, by omega⟩
  have ht_le_Lb : D lastD ≤ L b := by
    have hDb_lt_I : D b < I b.castSucc := lt_of_lt_of_le hDb_lt (hL_le b)
    have hbas : D lastD - 1 ≤ D b := hD_basin b hDb_lt_I
    omega
  have hD_le_t : ∀ j : Fin m, D j ≤ D lastD := fun j =>
    hD_mono (Fin.mk_le_mk.mpr (by have := j.2; omega))
  have hL_le_Lb : ∀ j : Fin m, L j ≤ L b := by
    intro j
    by_cases hgt : D j < L j
    · exact hb_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)
    · exact le_trans (by omega : L j ≤ D j) ((hD_le_t j).trans ht_le_Lb)
  have hS_lt_m : S.card < m := by
    have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSneU)
    simpa using hlt
  -- Case split on S.card = 1 vs S.card ≥ 2!
  by_cases hS1 : S.card = 1
  · have hSeq : S = {b} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hbS, fun x hx => Finset.card_le_one.mp (by omega) x hx b hbS⟩
    subst hSeq
    simp at hsum_SL
    -- Then D lastD ≤ L b = 2, forcing 2^m - 1 = ∑ D ≤ 2 * m, impossible for m ≥ 3!
    have hsumD_le : ∑ i : Fin m, D i ≤ 2 * m := by
      calc ∑ i : Fin m, D i ≤ ∑ _i : Fin m, 2 := Finset.sum_le_sum fun i _ => by
            have := hD_le_t i; omega
        _ = m * 2 := by simp
        _ = 2 * m := by ring
    have h2m := two_mul_bound hm
    omega
  · set s := S.card
    have hS2 : 2 ≤ s := by have := Finset.card_pos.mpr hSne; omega
    have hSb_ne : (S.erase b).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hbS]; omega)
    have hSb_neU : S.erase b ≠ Finset.univ := fun hEq =>
      Finset.notMem_erase b S (hEq ▸ Finset.mem_univ b)
    have hSb_ge : 2 ^ (s - 1) ≤ ∑ i ∈ S.erase b, L i := by
      have h := (isIrreducible_iff L).mp hL_irr |>.2 (S.erase b) hSb_ne hSb_neU
      rwa [Finset.card_erase_of_mem hbS] at h
    have hpowS : 2 ^ s = 2 * 2 ^ (s - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ s), Nat.pow_succ, mul_comm]
    have hsplitS : L b + ∑ i ∈ S.erase b, L i = ∑ i ∈ S, L i := Finset.add_sum_erase S L hbS
    have hLb_le : L b ≤ 2 ^ (s - 1) := by omega
    -- Now ∑ L = ∑_{i ∈ S} L i + ∑_{j ∈ Sᶜ} L j ≤ 2^s + q * 2^(s - 1) < 2^m - 1!
    set q := m - s
    have hq1 : 1 ≤ q := by omega
    have hcompl_card : Sᶜ.card = q := by rw [Finset.card_compl, Fintype.card_fin]
    have hcompl_le : ∑ j ∈ Sᶜ, L j ≤ q * 2 ^ (s - 1) := by
      calc ∑ j ∈ Sᶜ, L j ≤ ∑ _j ∈ Sᶜ, 2 ^ (s - 1) :=
            Finset.sum_le_sum fun j _ => (hL_le_Lb j).trans hLb_le
        _ = Sᶜ.card * 2 ^ (s - 1) := by simp
        _ = q * 2 ^ (s - 1) := by rw [hcompl_card]
    have hsum_split : ∑ i : Fin m, L i = ∑ i ∈ S, L i + ∑ j ∈ Sᶜ, L j :=
      (Finset.sum_add_sum_compl S L).symm
    have hpow_m : 2 ^ m = 2 ^ (s - 1) * 2 ^ (q + 1) := by
      rw [← pow_add]; congr 1; omega
    have h2s1_ge2 : 2 ≤ 2 ^ (s - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hstrict : 2 ^ s + q * 2 ^ (s - 1) < 2 ^ m - 1 := by
      by_cases hq_eq : q = 1
      · rw [hq_eq] at hpow_m ⊢
        norm_num at hpow_m
        omega
      · have hq2 : 2 ≤ q := by omega
        have hexp := exponent_bound q
        have hqpow : q + 3 ≤ 2 ^ (q + 1) := by
          rw [Nat.pow_succ]
          have h2q : 4 ≤ 2 ^ q := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq2
          omega
        have hmul := Nat.mul_le_mul_left (2 ^ (s - 1)) hqpow
        have hEq1 : 2 ^ (s - 1) * (q + 3) = 2 ^ s + q * 2 ^ (s - 1) + 2 ^ (s - 1) := by
          rw [hpowS]; ring
        rw [hEq1, ← hpow_m] at hmul
        omega
    omega

/-- Complete Half 2 descent: ANY upright tree `T = uprightTree f` of signature `I` (ordered
irreducible, `m ≥ 3`) whose lower face `L` is IRREDUCIBLE slides to an upright tree of
signature `I` whose lower face equals the water-filling split `D`! -/
theorem reach_water_split_of_irreducible {m : ℕ} (hm : 3 ≤ m)
    {I : Fin (m + 1) → ℕ} (hI_mono : Monotone I)
    {D : Fin m → ℕ} (hD_mono : Monotone D) (hD_irr : IsIrreducible D)
    (hD_le : ∀ i : Fin m, D i ≤ I i.castSucc)
    (hD_basin : ∀ i : Fin m, D i < I i.castSucc → D ⟨m - 1, by omega⟩ - 1 ≤ D i)
    (hIH : ∀ S : Fin m → ℕ, IsIrreducible S → EdgeSlideGraphConnected S)
    (f : UprightSection (m + 1))
    (hsig : signature (uprightTree f) = I)
    (hL_irr : IsIrreducible (signature (uprightTree (lowerPart f)))) :
    ∃ f' : UprightSection (m + 1),
      SlideReachable (uprightTree f) (uprightTree f') ∧
      signature (uprightTree (lowerPart f')) = D := by
  classical
  let l1Dist : (Fin m → ℕ) → ℕ := fun L => ∑ i : Fin m, ((L i - D i) + (D i - L i))
  suffices ∀ d : ℕ, ∀ f : UprightSection (m + 1),
      signature (uprightTree f) = I →
      IsIrreducible (signature (uprightTree (lowerPart f))) →
      l1Dist (signature (uprightTree (lowerPart f))) ≤ d →
      ∃ f' : UprightSection (m + 1),
        SlideReachable (uprightTree f) (uprightTree f') ∧
        signature (uprightTree (lowerPart f')) = D by
    exact this (l1Dist (signature (uprightTree (lowerPart f)))) f hsig hL_irr le_rfl
  intro d
  induction d with
  | zero =>
    intro f _ _ hle
    refine ⟨f, .refl, ?_⟩
    funext i
    have hzero : l1Dist (signature (uprightTree (lowerPart f))) = 0 := Nat.eq_zero_of_le_zero hle
    have hi := Finset.sum_eq_zero_iff.mp hzero i (Finset.mem_univ i)
    omega
  | succ d ih =>
    intro f hsig hL_irr hle
    set L := signature (uprightTree (lowerPart f))
    by_cases hLD : L = D
    · exact ⟨f, .refl, hLD⟩
    · have hL_le : ∀ i : Fin m, L i ≤ I i.castSucc := by
        intro i
        have h1 := congrFun hsig i.castSucc
        rw [← combineUpright_eta f, combineUpright_signature_castSucc] at h1
        change L i + _ = I i.castSucc at h1; omega
      obtain ⟨a, b, hab, hLa_lt, hDb_lt, hL'_irr⟩ :=
        irreducible_after_max_excess_swap hm hD_mono hD_irr hD_basin hL_irr hL_le hLD
      have hRa : 0 < (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } =>
          (upperPart f).1 v = some a).card := by
        have h1 := congrFun hsig a.castSucc
        rw [← combineUpright_eta f, combineUpright_signature_castSucc] at h1
        have hDa := hD_le a
        change L a + _ = I a.castSucc at h1
        omega
      have hvac_gt : (Finset.univ.filter fun v : { v : Vertex m // v.Nonempty } =>
          (upperPart f).1 v = some b).card <
          signature (uprightTree (combineUpright (lowerPart f) (upperPart f))) (Fin.last m) := by
        rw [combineUpright_eta f, hsig]
        have h1 := congrFun hsig b.castSucc
        rw [← combineUpright_eta f, combineUpright_signature_castSucc] at h1
        have hLb_ge2 : 2 ≤ L b := by
          have h2 := (isIrreducible_iff L).mp hL_irr |>.2 {b} (Finset.singleton_nonempty b)
            (fun hEq => by have := congrArg Finset.card hEq; simp at this; omega)
          simpa using h2
        have hIb_le : I b.castSucc ≤ I (Fin.last m) := hI_mono (Fin.le_last b.castSucc)
        change L b + _ = I b.castSucc at h1
        omega
      obtain ⟨f₁, hreach₁, hsa, hsb, hsother⟩ :=
        exchange_any_pair_of_irreducible (lowerPart f) (upperPart f)
          hL_irr (hIH L hL_irr) hab hRa hvac_gt
      rw [combineUpright_eta f] at hreach₁
      have hsig₁ : signature (uprightTree f₁) = I := hreach₁.signature_eq.symm.trans hsig
      have hsb_L : signature (uprightTree (lowerPart f₁)) b + 1 = L b := hsb
      have hL₁_eq : signature (uprightTree (lowerPart f₁)) =
          Function.update (Function.update L a (L a + 1)) b (L b - 1) := by
        funext i
        by_cases hib : i = b
        · subst i; simp only [Function.update_self]; omega
        · rw [Function.update_of_ne hib]
          by_cases hia : i = a
          · subst i; simp only [Function.update_self]; exact hsa
          · rw [Function.update_of_ne hia]; exact hsother i hia hib
      have hL₁_irr : IsIrreducible (signature (uprightTree (lowerPart f₁))) := hL₁_eq ▸ hL'_irr
      have hdist₁ : l1Dist (signature (uprightTree (lowerPart f₁))) ≤ d := by
        have hdiff : l1Dist (signature (uprightTree (lowerPart f₁))) + 2 = l1Dist L := by
          dsimp only [l1Dist]
          have hsplit : ∀ (X : Fin m → ℕ), ∑ i : Fin m, ((X i - D i) + (D i - X i)) =
              ((X a - D a) + (D a - X a)) + ((X b - D b) + (D b - X b)) +
              ∑ i ∈ (Finset.univ.erase b).erase a, ((X i - D i) + (D i - X i)) := by
            intro X
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
            rw [← Finset.add_sum_erase (Finset.univ.erase b) _
              (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)]
            ring
          rw [hsplit (signature (uprightTree (lowerPart f₁))), hsplit L]
          have hrest : ∑ i ∈ (Finset.univ.erase b).erase a,
                ((signature (uprightTree (lowerPart f₁)) i - D i) +
                 (D i - signature (uprightTree (lowerPart f₁)) i)) =
              ∑ i ∈ (Finset.univ.erase b).erase a, ((L i - D i) + (D i - L i)) :=
            Finset.sum_congr rfl fun i hi => by
              have hia : i ≠ a := (Finset.mem_erase.mp hi).1
              have hib : i ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              rw [hsother i hia hib]
          have hsa' : signature (uprightTree (lowerPart f₁)) a = L a + 1 := hsa
          have hsb' : signature (uprightTree (lowerPart f₁)) b = L b - 1 := by omega
          rw [hrest, hsa', hsb']
          omega
        omega
      obtain ⟨f', hreach₂, hD'⟩ := ih f₁ hsig₁ hL₁_irr hdist₁
      exact ⟨f', hreach₁.trans hreach₂, hD'⟩

end Half2

/-! ### Section 2: Unified 4-Slide Vacancy Descent (`vacancy_descent_step`) -/

section VacancyDescent

/-- Helper: 5-component partition of `uprightTree f` after deleting the unique parent edges
of 4 distinct nonempty vertices `v1, v2, v3, v4`. -/
private def fiveComp {n : ℕ} (f : UprightSection n)
    (v1 v2 v3 v4 : Vertex n) (u : Vertex n) : Fin 5 :=
  if u = v1 then 1
  else if u = v2 then 2
  else if u = v3 then 3
  else if u = v4 then 4
  else if hu : u.Nonempty then
    have _ : (u.erase (f.1 ⟨u, hu⟩)).card < u.card :=
      Finset.card_erase_lt_of_mem (f.2 ⟨u, hu⟩)
    fiveComp f v1 v2 v3 v4 (u.erase (f.1 ⟨u, hu⟩))
  else 0
termination_by u.card

private theorem fiveComp_subset {n : ℕ} (f : UprightSection n)
    {v1 v2 v3 v4 base : Vertex n}
    (h1 : base ⊆ v1) (h2 : base ⊆ v2) (h3 : base ⊆ v3) (h4 : base ⊆ v4)
    (u : Vertex n) (hne : fiveComp f v1 v2 v3 v4 u ≠ 0) :
    base ⊆ u := by
  induction hn : u.card using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    rw [fiveComp] at hne
    by_cases hu1 : u = v1
    · subst hu1; exact h1
    by_cases hu2 : u = v2
    · subst hu2; exact h2
    by_cases hu3 : u = v3
    · subst hu3; exact h3
    by_cases hu4 : u = v4
    · subst hu4; exact h4
    simp only [hu1, hu2, hu3, hu4, ↓reduceIte] at hne
    by_cases hune : u.Nonempty
    · rw [dite_eq_left hune] at hne
      have hlt : (u.erase (f.1 ⟨u, hune⟩)).card < k := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem (f.2 ⟨u, hune⟩)
      exact (ih _ hlt _ hne rfl).trans (Finset.erase_subset _ _)
    · rw [dite_eq_right hune] at hne
      exact (hne rfl).elim

private theorem fiveComp_eq_of_parent_ne {n : ℕ} (f : UprightSection n)
    {v1 v2 v3 v4 u : Vertex n} (hu : u.Nonempty)
    (h1 : u ≠ v1) (h2 : u ≠ v2) (h3 : u ≠ v3) (h4 : u ≠ v4) :
    fiveComp f v1 v2 v3 v4 u = fiveComp f v1 v2 v3 v4 (u.erase (f.1 ⟨u, hu⟩)) := by
  rw [fiveComp]
  simp [h1, h2, h3, h4, hu]

/-- Unified 4-Slide Vacancy Descent Move: given an upright tree `T = uprightTree (combineUpright f_L g)`,
a vacancy `V` (`g V = none`), `b := f_L V`, `W := V.erase b` (nonempty), `g W = some c`, and
`b' := f_L W`, four elementary edge slides transform `T` into `uprightTree (combineUpright f_L' g')`
where ONLY:
- `f_L' W = c` (all other lower labels unchanged),
- `g' W = none` (vacancy moved down from `V` to `W`), and
- `g' V = some b'` (all other upper labels unchanged).
Works identically for both `b' = c` and `b' ≠ c`! -/
theorem vacancy_descent_step {m : ℕ} (f_L : UprightSection m) (g : UpperAssign m)
    {V : Vertex m} (hVne : V.Nonempty) (hgV : g.1 ⟨V, hVne⟩ = none)
    {W : Vertex m} (hWne : W.Nonempty) (hW_eq : W = V.erase (f_L.1 ⟨V, hVne⟩))
    {c : Fin m} (hgW : g.1 ⟨W, hWne⟩ = some c) :
    let b' := f_L.1 ⟨W, hWne⟩
    let f_L' : UprightSection m :=
      ⟨fun v => if v.1 = W then c else f_L.1 v, by
        intro v
        by_cases hv : v.1 = W
        · simp only [hv, ↓reduceIte]; exact g.2 ⟨W, hWne⟩ c hgW
        · simp only [hv, ↓reduceIte]; exact f_L.2 v⟩
    let g' : UpperAssign m :=
      ⟨fun v => if v.1 = W then none else if v.1 = V then some b' else g.1 v, by
        intro v d hd
        dsimp only at hd
        by_cases hvW : v.1 = W
        · simp [hvW] at hd
        · rw [ite_eq_right hvW] at hd
          by_cases hvV : v.1 = V
          · rw [ite_eq_left hvV] at hd
            have := Option.some.inj hd; subst this
            rw [hvV]
            have hmemW : b' ∈ W := f_L.2 ⟨W, hWne⟩
            rw [hW_eq] at hmemW
            exact Finset.erase_subset _ V hmemW
          · rw [ite_eq_right hvV] at hd; exact g.2 v d hd⟩
    SlideReachable (uprightTree (combineUpright f_L g)) (uprightTree (combineUpright f_L' g')) := by
  classical
  intro b' f_L' g'
  let b : Fin m := f_L.1 ⟨V, hVne⟩
  have hbV : b ∈ V := f_L.2 ⟨V, hVne⟩
  have hbW : b ∉ W := hW_eq ▸ Finset.notMem_erase b V
  have hV_ins : insert b W = V := hW_eq ▸ Finset.insert_erase hbV
  have hV_flip : flip W b = V := by rw [flip_eq_insert hbW, hV_ins]
  have hW_flip : flip V b = W := by rw [← hV_flip, flip_flip]
  have hb'W : b' ∈ W := f_L.2 ⟨W, hWne⟩
  have hb'V : b' ∈ V := hV_ins ▸ Finset.mem_insert_of_mem hb'W
  have hcW : c ∈ W := g.2 ⟨W, hWne⟩ c hgW
  have hb'ne_b : b' ≠ b := fun h => hbW (h ▸ hb'W)
  have hc_ne_b : c ≠ b := fun h => hbW (h ▸ hcW)
  have hWV : W ≠ V := fun h => hbW (h ▸ hbV)
  -- The 4 distinct nonempty vertices of Q_{m+1}:
  let f := combineUpright f_L g
  let T0 := uprightTree f
  let v1 := castLower W
  let v2 := castLower V
  let v3 := castUpper W
  let v4 := castUpper V
  have hv1ne : v1.Nonempty := by
    obtain ⟨x, hx⟩ := hWne; exact ⟨x.castSucc, by simp [v1, castLower, castSuccEmb, hx]⟩
  have hv2ne : v2.Nonempty := ⟨b.castSucc, by simp [v2, castLower, castSuccEmb, hbV]⟩
  have hv3ne : v3.Nonempty := ⟨Fin.last m, last_mem_castUpper W⟩
  have hv4ne : v4.Nonempty := ⟨Fin.last m, last_mem_castUpper V⟩
  have hne12 : v1 ≠ v2 := fun h => hWV (castLower_injective m h)
  have hne13 : v1 ≠ v3 := fun h => last_notMem_castLower W (by dsimp only [v1, v3] at h; rw [h]; exact last_mem_castUpper W)
  have hne14 : v1 ≠ v4 := fun h => last_notMem_castLower W (by dsimp only [v1, v4] at h; rw [h]; exact last_mem_castUpper V)
  have hne23 : v2 ≠ v3 := fun h => last_notMem_castLower V (by dsimp only [v2, v3] at h; rw [h]; exact last_mem_castUpper W)
  have hne24 : v2 ≠ v4 := fun h => last_notMem_castLower V (by dsimp only [v2, v4] at h; rw [h]; exact last_mem_castUpper V)
  have hne34 : v3 ≠ v4 := fun h => hWV (castUpper_injective m h)
  -- Compute f at v1, v2, v3, v4!
  have hf1 : f.1 ⟨v1, hv1ne⟩ = b'.castSucc := by
    dsimp only [f, combineUpright, v1]
    rw [dite_eq_right (last_notMem_castLower W)]
    congr 1; exact congrArg f_L.1 (Subtype.ext (projLower_castLower W))
  have hf2 : f.1 ⟨v2, hv2ne⟩ = b.castSucc := by
    dsimp only [f, combineUpright, v2]
    rw [dite_eq_right (last_notMem_castLower V)]
    congr 1; exact congrArg f_L.1 (Subtype.ext (projLower_castLower V))
  have hf3 : f.1 ⟨v3, hv3ne⟩ = c.castSucc := by
    dsimp only [f, combineUpright, v3]
    rw [dite_eq_left (last_mem_castUpper W)]
    have hproj : projLower (castUpper W) = W := projLower_castUpper W
    have hne' : (projLower (castUpper W)).Nonempty := hproj.symm ▸ hWne
    rw [dite_eq_left hne']
    have hg_eq : g.1 ⟨projLower (castUpper W), hne'⟩ = some c := by
      convert hgW using 2; exact Subtype.ext hproj
    rw [hg_eq]
  have hf4 : f.1 ⟨v4, hv4ne⟩ = Fin.last m := by
    dsimp only [f, combineUpright, v4]
    rw [dite_eq_left (last_mem_castUpper V)]
    have hproj : projLower (castUpper V) = V := projLower_castUpper V
    have hne' : (projLower (castUpper V)).Nonempty := hproj.symm ▸ hVne
    rw [dite_eq_left hne']
    have hg_eq : g.1 ⟨projLower (castUpper V), hne'⟩ = none := by
      convert hgV using 2; exact Subtype.ext hproj
    rw [hg_eq]
  -- Compute parent endpoints:
  have hp1 : v1.erase b'.castSucc = castLower (W.erase b') := by
    rw [← flip_eq_erase (show b'.castSucc ∈ v1 by simp [v1, castLower, castSuccEmb, hb'W]),
      ← castLower_flip, flip_eq_erase hb'W]
  have hp2 : v2.erase b.castSucc = v1 := by
    rw [← flip_eq_erase (show b.castSucc ∈ v2 by simp [v2, castLower, castSuccEmb, hbV]),
      ← castLower_flip, hW_flip]
  have hp3 : v3.erase c.castSucc = castUpper (W.erase c) := by
    rw [← flip_eq_erase (show c.castSucc ∈ v3 by simp [v3, castUpper, castLower, castSuccEmb, hcW]),
      ← castUpper_flip, flip_eq_erase hcW]
  have hp4 : v4.erase (Fin.last m) = v2 := by
    rw [← flip_eq_erase (last_mem_castUpper V)]; exact flip_castUpper_last V
  -- The 4 initial edges e1, e2, e3, e4 and their slid versions!
  let e1 : Sym2 (Vertex (m + 1)) := s(v1, flip v1 b'.castSucc)
  let e2 : Sym2 (Vertex (m + 1)) := s(v2, flip v2 b.castSucc)
  let e3 : Sym2 (Vertex (m + 1)) := s(v3, flip v3 c.castSucc)
  let e4 : Sym2 (Vertex (m + 1)) := s(v4, flip v4 (Fin.last m))
  let e1' : Sym2 (Vertex (m + 1)) := s(v2, flip v2 b'.castSucc)
  let e1'' : Sym2 (Vertex (m + 1)) := s(v4, flip v4 b'.castSucc)
  let e4' : Sym2 (Vertex (m + 1)) := s(v3, flip v3 (Fin.last m))
  let e3' : Sym2 (Vertex (m + 1)) := s(v1, flip v1 c.castSucc)
  have he1_eq : flip v1 b'.castSucc = castLower (W.erase b') := by
    rw [← castLower_flip, flip_eq_erase hb'W]
  have he2_eq : flip v2 b.castSucc = v1 := by rw [← castLower_flip, hW_flip]
  have he3_eq : flip v3 c.castSucc = castUpper (W.erase c) := by
    rw [← castUpper_flip, flip_eq_erase hcW]
  have he4_eq : flip v4 (Fin.last m) = v2 := flip_castUpper_last V
  have he1'_eq : flip v2 b'.castSucc = castLower (V.erase b') := by
    rw [← castLower_flip, flip_eq_erase hb'V]
  have he1''_eq : flip v4 b'.castSucc = castUpper (V.erase b') := by
    rw [← castUpper_flip, flip_eq_erase hb'V]
  have he4'_eq : flip v3 (Fin.last m) = v1 := flip_castUpper_last W
  have he3'_eq : flip v1 c.castSucc = castLower (W.erase c) := by
    rw [← castLower_flip, flip_eq_erase hcW]
  -- Initial adjacencies in T0:
  have hadj1 : T0.1.Adj v1 (flip v1 b'.castSucc) := by
    rw [he1_eq, ← hp1, ← hf1]; exact uprightGraph_adj_erase f hv1ne
  have hadj2 : T0.1.Adj v2 (flip v2 b.castSucc) := by
    rw [he2_eq, ← hp2, ← hf2]; exact uprightGraph_adj_erase f hv2ne
  have hadj3 : T0.1.Adj v3 (flip v3 c.castSucc) := by
    rw [he3_eq, ← hp3, ← hf3]; exact uprightGraph_adj_erase f hv3ne
  have hadj4 : T0.1.Adj v4 (flip v4 (Fin.last m)) := by
    rw [he4_eq, ← hp4, ← hf4]; exact uprightGraph_adj_erase f hv4ne
  -- 5-component coloring comp := fiveComp f v1 v2 v3 v4!
  let comp := fiveComp f v1 v2 v3 v4
  have hc1 : comp v1 = 1 := by simp [comp, fiveComp]
  have hc2 : comp v2 = 2 := by simp [comp, fiveComp, hne12.symm]
  have hc3 : comp v3 = 3 := by simp [comp, fiveComp, hne13.symm, hne23.symm]
  have hc4 : comp v4 = 4 := by simp [comp, fiveComp, hne14.symm, hne24.symm, hne34.symm]
  have hsub_base : ∀ u : Vertex (m + 1), comp u ≠ 0 → v1 ⊆ u := by
    intro u hne
    refine fiveComp_subset f (Finset.Subset.refl v1) ?_ ?_ ?_ u hne
    · intro x hx
      simp only [v1, castLower, Finset.mem_map, castSuccEmb, Function.Embedding.coeFn_mk] at hx
      obtain ⟨i, hiW, rfl⟩ := hx
      exact Finset.mem_map.mpr ⟨i, hV_ins ▸ Finset.mem_insert_of_mem hiW, rfl⟩
    · exact Finset.subset_insert _ _
    · intro x hx
      simp only [v1, castLower, Finset.mem_map, castSuccEmb, Function.Embedding.coeFn_mk] at hx
      obtain ⟨i, hiW, rfl⟩ := hx
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hV_ins ▸ Finset.mem_insert_of_mem hiW, rfl⟩)
  have hzero_of_not_b' : ∀ u : Vertex (m + 1), b'.castSucc ∉ u → comp u = 0 := by
    intro u hnb'
    by_contra hne
    exact hnb' (hsub_base u hne (by simp [v1, castLower, castSuccEmb, hb'W]))
  have hzero_of_not_c : ∀ u : Vertex (m + 1), c.castSucc ∉ u → comp u = 0 := by
    intro u hnc
    by_contra hne
    exact hnc (hsub_base u hne (by simp [v1, castLower, castSuccEmb, hcW]))
  have hcp1 : comp (flip v1 b'.castSucc) = 0 := hzero_of_not_b' _ (by rw [he1_eq]; simp [castLower, castSuccEmb])
  have hcp1' : comp (flip v2 b'.castSucc) = 0 := hzero_of_not_b' _ (by rw [he1'_eq]; simp [castLower, castSuccEmb])
  have hcp1'' : comp (flip v4 b'.castSucc) = 0 := hzero_of_not_b' _ (by
    rw [he1''_eq]; simp [castUpper, castLower, castSuccEmb, Fin.castSucc_ne_last])
  have hcp3 : comp (flip v3 c.castSucc) = 0 := hzero_of_not_c _ (by
    rw [he3_eq]; simp [castUpper, castLower, castSuccEmb, Fin.castSucc_ne_last])
  have hcp3' : comp (flip v1 c.castSucc) = 0 := hzero_of_not_c _ (by rw [he3'_eq]; simp [castLower, castSuccEmb])
  -- Every edge of T0 not in {e1, e2, e3, e4} has equal comp on both endpoints!
  have hforest_const : ∀ u w : Vertex (m + 1), T0.1.Adj u w →
      s(u, w) ≠ e1 → s(u, w) ≠ e2 → s(u, w) ≠ e3 → s(u, w) ≠ e4 → comp u = comp w := by
    intro u w huw hne1 hne2 hne3 hne4
    have hstep : ∀ x y : Vertex (m + 1), (hx : x.Nonempty) → y = x.erase (f.1 ⟨x, hx⟩) →
        s(x, y) ≠ e1 → s(x, y) ≠ e2 → s(x, y) ≠ e3 → s(x, y) ≠ e4 → comp x = comp y := by
      intro x y hx hy hn1 hn2 hn3 hn4
      have hx1 : x ≠ v1 := by
        intro rfl; apply hn1; dsimp only [e1]; rw [hy, hf1, hp1, he1_eq]
      have hx2 : x ≠ v2 := by
        intro rfl; apply hn2; dsimp only [e2]; rw [hy, hf2, hp2, he2_eq]
      have hx3 : x ≠ v3 := by
        intro rfl; apply hn3; dsimp only [e3]; rw [hy, hf3, hp3, he3_eq]
      have hx4 : x ≠ v4 := by
        intro rfl; apply hn4; dsimp only [e4]; rw [hy, hf4, hp4, he4_eq]
      rw [hy]
      exact fiveComp_eq_of_parent_ne f hx hx1 hx2 hx3 hx4
    rcases huw with ⟨hu, hy⟩ | ⟨hw, hx⟩
    · exact hstep u w hu hy hne1 hne2 hne3 hne4
    · exact (hstep w u hw hx (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
        (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])).symm
  -- Helper: check color constancy on a single edge s(x, y)
  have hcol_sym2 : ∀ (col : Fin 5 → Bool) (x y u w : Vertex (m + 1)),
      col (comp x) = col (comp y) → s(u, w) = s(x, y) → col (comp u) = col (comp w) := by
    intro col x y u w hxy hEq
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact hxy.symm
  -- Distinctness of edges for set algebra:
  have hdir_ne : ∀ {x y : Vertex (m + 1)} {d1 d2 : Fin (m + 1)}, d1 ≠ d2 →
      s(x, flip x d1) ≠ s(y, flip y d2) := fun h => sym2_flip_ne_of_dir_ne _ _ h
  have hlast_ne_b' : b'.castSucc ≠ Fin.last m := Fin.castSucc_ne_last b'
  have hlast_ne_c : c.castSucc ≠ Fin.last m := Fin.castSucc_ne_last c
  have hlast_ne_b : b.castSucc ≠ Fin.last m := Fin.castSucc_ne_last b
  have hb'c_ne : b'.castSucc ≠ b.castSucc := fun h => hb'ne_b (Fin.castSucc_injective m h)
  -- Helper for updating a 4-edge set on F:
  have hset_T0 : ∀ e ∈ T0.1.edgeSet, (e ∈ T0.1.edgeSet \ {e1, e2, e3, e4}) ∨
      e = e1 ∨ e = e2 ∨ e = e3 ∨ e = e4 := by
    intro e he
    by_cases h1 : e = e1; · exact Or.inr (Or.inl h1)
    by_cases h2 : e = e2; · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : e = e3; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    by_cases h4 : e = e4; · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    exact Or.inl ⟨he, by simp [h1, h2, h3, h4]⟩
  -- SLIDE 1: e1 -> e1' (dir b' along b)!
  have hcut1 : ¬ (T0.1.deleteEdges {e1}).Reachable (flip v1 b.castSucc)
      (flip (flip v1 b'.castSucc) b.castSucc) := by
    have hfp1 : flip v1 b.castSucc = v2 := by rw [← castLower_flip, hV_flip]
    have hfp2 : flip (flip v1 b'.castSucc) b.castSucc = flip v2 b'.castSucc := by
      rw [flip_comm, hfp1]
    rw [hfp1, hfp2]
    let col : Fin 5 → Bool := fun k => decide (k = 0 ∨ k = 3)
    apply not_reachable_of_bool_cut (fun u => col (comp u))
    · intro u w ⟨huw, hne1⟩
      rcases hset_T0 s(u, w) huw with ⟨_, hnot4⟩ | hEq | hEq | hEq | hEq
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot4
        rw [hforest_const u w huw hnot4.1 hnot4.2.1 hnot4.2.2.1 hnot4.2.2.2]
      · exact (hne1 ⟨hEq, huw.ne⟩).elim
      · exact hcol_sym2 col v2 (flip v2 b.castSucc) u w (by rw [hc2, he2_eq, hc1]; rfl) hEq
      · exact hcol_sym2 col v3 (flip v3 c.castSucc) u w (by rw [hc3, hcp3]; rfl) hEq
      · exact hcol_sym2 col v4 (flip v4 (Fin.last m)) u w (by rw [hc4, he4_eq, hc2]; rfl) hEq
    · rw [hc2, hcp1']; decide
  obtain ⟨T1, hslide1, hset1⟩ := edgeSlide_of_cut T0 hb'c_ne hadj1 hcut1
  have hflip1 : s(flip v1 b.castSucc, flip (flip v1 b'.castSucc) b.castSucc) = e1' := by
    have hfp1 : flip v1 b.castSucc = v2 := by rw [← castLower_flip, hV_flip]
    rw [flip_comm v1 b'.castSucc b.castSucc, hfp1]
  rw [hflip1] at hset1
  -- SLIDE 2: e1' -> e1'' (dir b' along last)!
  have hadj1' : T1.1.Adj v2 (flip v2 b'.castSucc) := by
    change e1' ∈ T1.1.edgeSet; rw [hset1]; exact Set.mem_insert _ _
  have hcut2 : ¬ (T1.1.deleteEdges {e1'}).Reachable (flip v2 (Fin.last m))
      (flip (flip v2 b'.castSucc) (Fin.last m)) := by
    have hfp1 : flip v2 (Fin.last m) = v4 := flip_castLower_last V
    have hfp2 : flip (flip v2 b'.castSucc) (Fin.last m) = flip v4 b'.castSucc := by
      rw [flip_comm, hfp1]
    rw [hfp1, hfp2]
    let col : Fin 5 → Bool := fun k => decide (k = 0 ∨ k = 3)
    apply not_reachable_of_bool_cut (fun u => col (comp u))
    · intro u w ⟨huw, hne1'⟩
      have huw1 : s(u, w) ∈ T1.1.edgeSet := huw
      rw [hset1] at huw1
      rcases huw1 with hEq | ⟨huw0, hne1⟩
      · exact (hne1' ⟨hEq, huw.ne⟩).elim
      · rcases hset_T0 s(u, w) huw0 with ⟨_, hnot4⟩ | hEq | hEq | hEq | hEq
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot4
          rw [hforest_const u w huw0 hnot4.1 hnot4.2.1 hnot4.2.2.1 hnot4.2.2.2]
        · exact (hne1 hEq).elim
        · exact hcol_sym2 col v2 (flip v2 b.castSucc) u w (by rw [hc2, he2_eq, hc1]; rfl) hEq
        · exact hcol_sym2 col v3 (flip v3 c.castSucc) u w (by rw [hc3, hcp3]; rfl) hEq
        · exact hcol_sym2 col v4 (flip v4 (Fin.last m)) u w (by rw [hc4, he4_eq, hc2]; rfl) hEq
    · rw [hc4, hcp1'']; decide
  obtain ⟨T2, hslide2, hset2⟩ := edgeSlide_of_cut T1 hlast_ne_b' hadj1' hcut2
  have hflip2 : s(flip v2 (Fin.last m), flip (flip v2 b'.castSucc) (Fin.last m)) = e1'' := by
    have hfp1 : flip v2 (Fin.last m) = v4 := flip_castLower_last V
    rw [flip_comm v2 b'.castSucc (Fin.last m), hfp1]
  rw [hflip2] at hset2
  -- SLIDE 3: e4 -> e4' (dir last along b)!
  have he4_ne_e1 : e4 ≠ e1 := hdir_ne hlast_ne_b'.symm
  have he4_ne_e1' : e4 ≠ e1' := hdir_ne hlast_ne_b'.symm
  have hadj4_2 : T2.1.Adj v4 (flip v4 (Fin.last m)) := by
    change e4 ∈ T2.1.edgeSet
    rw [hset2]; right; refine ⟨?_, he4_ne_e1'⟩
    rw [hset1]; right; exact ⟨hadj4, he4_ne_e1⟩
  have hcut3 : ¬ (T2.1.deleteEdges {e4}).Reachable (flip v4 b.castSucc)
      (flip (flip v4 (Fin.last m)) b.castSucc) := by
    have hfp1 : flip v4 b.castSucc = v3 := by rw [← castUpper_flip, hW_flip]
    have hfp2 : flip (flip v4 (Fin.last m)) b.castSucc = v1 := by
      rw [he4_eq, ← castLower_flip, hW_flip]
    rw [hfp1, hfp2]
    let col : Fin 5 → Bool := fun k => decide (k = 1 ∨ k = 2)
    apply not_reachable_of_bool_cut (fun u => col (comp u))
    · intro u w ⟨huw, hne4⟩
      have huw2 : s(u, w) ∈ T2.1.edgeSet := huw
      rw [hset2] at huw2
      rcases huw2 with hEq | ⟨huw1, hne1'⟩
      · exact hcol_sym2 col v4 (flip v4 b'.castSucc) u w (by rw [hc4, hcp1'']; rfl) hEq
      · rw [hset1] at huw1
        rcases huw1 with hEq | ⟨huw0, hne1⟩
        · exact (hne1' hEq).elim
        · rcases hset_T0 s(u, w) huw0 with ⟨_, hnot4⟩ | hEq | hEq | hEq | hEq
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot4
            rw [hforest_const u w huw0 hnot4.1 hnot4.2.1 hnot4.2.2.1 hnot4.2.2.2]
          · exact (hne1 hEq).elim
          · exact hcol_sym2 col v2 (flip v2 b.castSucc) u w (by rw [hc2, he2_eq, hc1]; rfl) hEq
          · exact hcol_sym2 col v3 (flip v3 c.castSucc) u w (by rw [hc3, hcp3]; rfl) hEq
          · exact (hne4 ⟨hEq, huw.ne⟩).elim
    · rw [hc3, hc1]; decide
  obtain ⟨T3, hslide3, hset3⟩ := edgeSlide_of_cut T2 hlast_ne_b.symm hadj4_2 hcut3
  have hflip3 : s(flip v4 b.castSucc, flip (flip v4 (Fin.last m)) b.castSucc) = e4' := by
    have hfp1 : flip v4 b.castSucc = v3 := by rw [← castUpper_flip, hW_flip]
    rw [flip_comm v4 (Fin.last m) b.castSucc, hfp1]
  rw [hflip3] at hset3
  -- SLIDE 4: e3 -> e3' (dir c along last)!
  have he3_ne_e1 : e3 ≠ e1 := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne13 h1.symm
    · exact last_notMem_castLower (W.erase b') (by rw [← he1_eq, ← h1]; exact last_mem_castUpper W)
  have he3_ne_e1' : e3 ≠ e1' := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne23 h1.symm
    · exact last_notMem_castLower (V.erase b') (by rw [← he1'_eq, ← h1]; exact last_mem_castUpper W)
  have he3_ne_e4 : e3 ≠ e4 := hdir_ne hlast_ne_c
  have hadj3_3 : T3.1.Adj v3 (flip v3 c.castSucc) := by
    change e3 ∈ T3.1.edgeSet
    rw [hset3]; right; refine ⟨?_, he3_ne_e4⟩
    rw [hset2]; right; refine ⟨?_, he3_ne_e1'⟩
    rw [hset1]; right; exact ⟨hadj3, he3_ne_e1⟩
  have hcut4 : ¬ (T3.1.deleteEdges {e3}).Reachable (flip v3 (Fin.last m))
      (flip (flip v3 c.castSucc) (Fin.last m)) := by
    have hfp1 : flip v3 (Fin.last m) = v1 := flip_castUpper_last W
    have hfp2 : flip (flip v3 c.castSucc) (Fin.last m) = flip v1 c.castSucc := by
      rw [flip_comm, hfp1]
    rw [hfp1, hfp2]
    let col : Fin 5 → Bool := fun k => decide (k = 0 ∨ k = 4)
    apply not_reachable_of_bool_cut (fun u => col (comp u))
    · intro u w ⟨huw, hne3⟩
      have huw3 : s(u, w) ∈ T3.1.edgeSet := huw
      rw [hset3] at huw3
      rcases huw3 with hEq | ⟨huw2, hne4⟩
      · exact hcol_sym2 col v3 (flip v3 (Fin.last m)) u w (by rw [hc3, he4'_eq, hc1]; rfl) hEq
      · rw [hset2] at huw2
        rcases huw2 with hEq | ⟨huw1, hne1'⟩
        · exact hcol_sym2 col v4 (flip v4 b'.castSucc) u w (by rw [hc4, hcp1'']; rfl) hEq
        · rw [hset1] at huw1
          rcases huw1 with hEq | ⟨huw0, hne1⟩
          · exact (hne1' hEq).elim
          · rcases hset_T0 s(u, w) huw0 with ⟨_, hnot4⟩ | hEq | hEq | hEq | hEq
            · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot4
              rw [hforest_const u w huw0 hnot4.1 hnot4.2.1 hnot4.2.2.1 hnot4.2.2.2]
            · exact (hne1 hEq).elim
            · exact hcol_sym2 col v2 (flip v2 b.castSucc) u w (by rw [hc2, he2_eq, hc1]; rfl) hEq
            · exact (hne3 ⟨hEq, huw.ne⟩).elim
            · exact (hne4 hEq).elim
    · rw [hc1, hcp3']; decide
  obtain ⟨T4, hslide4, hset4⟩ := edgeSlide_of_cut T3 hlast_ne_c hadj3_3 hcut4
  have hflip4 : s(flip v3 (Fin.last m), flip (flip v3 c.castSucc) (Fin.last m)) = e3' := by
    have hfp1 : flip v3 (Fin.last m) = v1 := flip_castUpper_last W
    rw [flip_comm v3 c.castSucc (Fin.last m), hfp1]
  rw [hflip4] at hset4
  -- Identify T4 = uprightTree (combineUpright f_L' g') by comparing edgeSets!
  let f' := combineUpright f_L' g'
  have hT4_eq : T4 = uprightTree f' := by
    apply SpanningTree.ext_edgeSet
    have hcard_eq : T4.1.edgeSet.toFinset.card = (uprightTree f').1.edgeSet.toFinset.card := by
      have h1 := T4.card_edgeSet
      have h2 := (uprightTree f').card_edgeSet
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card] at h1 h2
      omega
    suffices hsub : (uprightTree f').1.edgeSet ⊆ T4.1.edgeSet by
      have hfin := Finset.eq_of_subset_of_card_le
        (Set.toFinset_subset_toFinset.mpr hsub) (le_of_eq hcard_eq)
      exact (Set.toFinset_inj.mp hfin).symm
    -- Show every upright edge s(u, u.erase (f' u)) of uprightTree f' lies in T4.1.edgeSet!
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
    have hadj : (uprightTree f').1.Adj u w := he
    have hmem_of_parent : ∀ (x y : Vertex (m + 1)) (hx : x.Nonempty),
        y = x.erase (f'.1 ⟨x, hx⟩) → s(x, y) ∈ T4.1.edgeSet := by
      intro x y hx hy
      have hf'_at : ∀ (hx : x.Nonempty),
          (x = v1 → f'.1 ⟨x, hx⟩ = c.castSucc) ∧
          (x = v2 → f'.1 ⟨x, hx⟩ = b.castSucc) ∧
          (x = v3 → f'.1 ⟨x, hx⟩ = Fin.last m) ∧
          (x = v4 → f'.1 ⟨x, hx⟩ = b'.castSucc) ∧
          (x ≠ v1 → x ≠ v2 → x ≠ v3 → x ≠ v4 → f'.1 ⟨x, hx⟩ = f.1 ⟨x, hx⟩) := by
        intro hx
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rintro rfl; dsimp only [f', combineUpright, v1]
          rw [dite_eq_right (last_notMem_castLower W)]
          congr 1; simp [f_L', projLower_castLower]
        · rintro rfl; dsimp only [f', combineUpright, v2]
          rw [dite_eq_right (last_notMem_castLower V)]
          congr 1; simp [f_L', projLower_castLower, hWV.symm, b]
        · rintro rfl; dsimp only [f', combineUpright, v3]
          rw [dite_eq_left (last_mem_castUpper W)]
          have hne' : (projLower (castUpper W)).Nonempty := by rw [projLower_castUpper]; exact hWne
          rw [dite_eq_left hne']; simp [g', projLower_castUpper]
        · rintro rfl; dsimp only [f', combineUpright, v4]
          rw [dite_eq_left (last_mem_castUpper V)]
          have hne' : (projLower (castUpper V)).Nonempty := by rw [projLower_castUpper]; exact hVne
          rw [dite_eq_left hne']; simp [g', projLower_castUpper, hWV.symm]
        · intro hx1 hx2 hx3 hx4
          dsimp only [f', f, combineUpright]
          by_cases hlast : Fin.last m ∈ x
          · rw [dite_eq_left hlast, dite_eq_left hlast]
            by_cases hne' : (projLower x).Nonempty
            · rw [dite_eq_left hne', dite_eq_left hne']
              have hpW : projLower x ≠ W := fun h => hx3 (by rw [← castUpper_projLower hlast, h])
              have hpV : projLower x ≠ V := fun h => hx4 (by rw [← castUpper_projLower hlast, h])
              simp [g', hpW, hpV]
            · rw [dite_eq_right hne', dite_eq_right hne']
          · rw [dite_eq_right hlast, dite_eq_right hlast]
            have hpW : projLower x ≠ W := fun h => hx1 (by rw [← castLower_projLower hlast, h])
            simp [f_L', hpW]
      obtain ⟨h1, h2, h3, h4, hother⟩ := hf'_at hx
      by_cases hx1 : x = v1
      · subst hx1
        have hEq_y : y = flip v1 c.castSucc := by
          rw [hy, h1 rfl, ← flip_eq_erase (by simp [v1, castLower, castSuccEmb, hcW])]
        rw [hEq_y, hset4]; exact Set.mem_insert _ _
      by_cases hx2 : x = v2
      · subst hx2
        have hEq_y : y = flip v2 b.castSucc := by
          rw [hy, h2 rfl, hp2, he2_eq]
        rw [hEq_y]
        have hne_e3 : e2 ≠ e3 := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact hne23 h'
          · exact last_notMem_castLower V (by dsimp only [v2, v3] at h'; rw [h', mem_flip_of_ne _ hlast_ne_c.symm]; exact last_mem_castUpper W)
        have hne_e4 : e2 ≠ e4 := hdir_ne hlast_ne_b
        have hne_e1' : e2 ≠ e1' := hdir_ne hb'c_ne.symm
        have hne_e1 : e2 ≠ e1 := hdir_ne hb'c_ne.symm
        rw [hset4]; right; refine ⟨?_, hne_e3⟩
        rw [hset3]; right; refine ⟨?_, hne_e4⟩
        rw [hset2]; right; refine ⟨?_, hne_e1'⟩
        rw [hset1]; right; exact ⟨hadj2, hne_e1⟩
      by_cases hx3 : x = v3
      · subst hx3
        have hEq_y : y = flip v3 (Fin.last m) := by
          rw [hy, h3 rfl, ← flip_eq_erase (last_mem_castUpper W)]
        rw [hEq_y]
        have hne_e3 : e4' ≠ e3 := hdir_ne hlast_ne_c.symm
        rw [hset4]; right; refine ⟨?_, hne_e3⟩
        rw [hset3]; exact Set.mem_insert _ _
      by_cases hx4 : x = v4
      · subst hx4
        have hEq_y : y = flip v4 b'.castSucc := by
          rw [hy, h4 rfl, ← flip_eq_erase (by simp [v4, castUpper, castLower, castSuccEmb, hb'V])]
        rw [hEq_y]
        have hne_e3 : e1'' ≠ e3 := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
          · exact hne34 h'.symm
          · rw [he1''_eq] at h'
            have hVW : V.erase b' = W := castUpper_injective m h'
            have : b ∈ V.erase b' := Finset.mem_erase.mpr ⟨hb'ne_b.symm, hbV⟩
            rw [hVW] at this; exact hbW this
        have hne_e4 : e1'' ≠ e4 := hdir_ne hlast_ne_b'
        rw [hset4]; right; refine ⟨?_, hne_e3⟩
        rw [hset3]; right; refine ⟨?_, hne_e4⟩
        rw [hset2]; exact Set.mem_insert _ _
      · -- x ∉ {v1, v2, v3, v4}: s(x, y) is an untouched edge of T0!
        have hxy0 : s(x, y) ∈ T0.1.edgeSet := by
          rw [hy, hother hx1 hx2 hx3 hx4]; exact uprightGraph_adj_erase f hx
        have hnot_eq : ∀ (z : Vertex (m + 1)) (d : Fin (m + 1)),
            d ∈ z → x ≠ z → s(x, x.erase (f.1 ⟨x, hx⟩)) ≠ s(z, z.erase d) := by
          intro z d hdz hxz hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h1', _⟩ | ⟨h1', h2'⟩
          · exact hxz h1'
          · have hc1' : (x.erase (f.1 ⟨x, hx⟩)).card < x.card :=
              Finset.card_erase_lt_of_mem (f.2 ⟨x, hx⟩)
            have hc2' : (z.erase d).card < z.card := Finset.card_erase_lt_of_mem hdz
            have he1 := congrArg Finset.card h1'
            have he2 := congrArg Finset.card h2'
            omega
        have hfx : f'.1 ⟨x, hx⟩ = f.1 ⟨x, hx⟩ := hother hx1 hx2 hx3 hx4
        have hne_e1 : s(x, y) ≠ e1 := by
          dsimp only [e1]; rw [hy, hfx, he1_eq, ← hp1]
          exact hnot_eq v1 b'.castSucc (by simp [v1, castLower, castSuccEmb, hb'W]) hx1
        have hne_e1' : s(x, y) ≠ e1' := by
          dsimp only [e1']; rw [hy, hfx, flip_eq_erase (by simp [v2, castLower, castSuccEmb, hb'V])]
          exact hnot_eq v2 b'.castSucc (by simp [v2, castLower, castSuccEmb, hb'V]) hx2
        have hne_e3 : s(x, y) ≠ e3 := by
          dsimp only [e3]; rw [hy, hfx, he3_eq, ← hp3]
          exact hnot_eq v3 c.castSucc (by simp [v3, castUpper, castLower, castSuccEmb, hcW]) hx3
        have hne_e4 : s(x, y) ≠ e4 := by
          dsimp only [e4]; rw [hy, hfx, he4_eq, ← hp4]
          exact hnot_eq v4 (Fin.last m) (last_mem_castUpper V) hx4
        rw [hset4]; right; refine ⟨?_, hne_e3⟩
        rw [hset3]; right; refine ⟨?_, hne_e4⟩
        rw [hset2]; right; refine ⟨?_, hne_e1'⟩
        rw [hset1]; right; exact ⟨hxy0, hne_e1⟩
    rcases hadj with ⟨hu, hy⟩ | ⟨hw, hx⟩
    · exact hmem_of_parent u w hu hy
    · rw [Sym2.eq_swap]; exact hmem_of_parent w u hw hx
  rw [← hT4_eq]
  exact (((Relation.ReflTransGen.single hslide1).tail hslide2).tail hslide3).tail hslide4

end VacancyDescent

/-! ### Section 3: Subcube Lifting (`lift_subcube_slideReachable`) & Automatic Cut (`exchange_of_reducible_split`) -/

section SubcubeAndCut

/-- Embed `Vertex k` into `Vertex n` along a coordinate injection `e : Fin k ↪ Fin n`. -/
def embedSubcube {k n : ℕ} (e : Fin k ↪ Fin n) (u : Vertex k) : Vertex n :=
  u.map e

theorem embedSubcube_injective {k n : ℕ} (e : Fin k ↪ Fin n) :
    Function.Injective (embedSubcube e) := fun _ _ h => Finset.map_injective e h

theorem embedSubcube_subset {k n : ℕ} (e : Fin k ↪ Fin n) (u : Vertex k) :
    embedSubcube e u ⊆ Finset.univ.map e :=
  Finset.map_subset_map.mpr (Finset.subset_univ u)

theorem embedSubcube_flip {k n : ℕ} (e : Fin k ↪ Fin n) (u : Vertex k) (d : Fin k) :
    embedSubcube e (flip u d) = flip (embedSubcube e u) (e d) := by
  ext x
  simp only [embedSubcube, flip, Finset.mem_map, Finset.mem_symmDiff, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases hi with ⟨hiu, hid⟩ | ⟨hid, hiu⟩
    · exact Or.inl ⟨⟨i, hiu, rfl⟩, fun h => hid (e.injective h)⟩
    · exact Or.inr ⟨congrArg e hid, fun ⟨j, hju, hje⟩ => hiu (e.injective hje ▸ hju)⟩
  · rintro (⟨⟨i, hiu, rfl⟩, hne⟩ | ⟨rfl, hnot⟩)
    · exact ⟨i, Or.inl ⟨hiu, fun h => hne (congrArg e h)⟩, rfl⟩
    · exact ⟨d, Or.inr ⟨rfl, fun hdu => hnot ⟨d, hdu, rfl⟩⟩, rfl⟩

/-- Project `Vertex n` to `Vertex k` along `e : Fin k ↪ Fin n`. -/
def projSubcube {k n : ℕ} (e : Fin k ↪ Fin n) (v : Vertex n) : Vertex k :=
  Finset.univ.filter fun i : Fin k => e i ∈ v

theorem projSubcube_embedSubcube {k n : ℕ} (e : Fin k ↪ Fin n) (u : Vertex k) :
    projSubcube e (embedSubcube e u) = u := by
  ext i; simp [projSubcube, embedSubcube]

theorem embedSubcube_projSubcube {k n : ℕ} (e : Fin k ↪ Fin n) {v : Vertex n}
    (hv : v ⊆ Finset.univ.map e) :
    embedSubcube e (projSubcube e v) = v := by
  ext x
  simp only [embedSubcube, projSubcube, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (hv hx)
    exact ⟨i, hx, rfl⟩

/-- Restrict an upright section `f : UprightSection n` to the subcube `Q_S` (`S = univ.map e`). -/
noncomputable def subcubeSection {k n : ℕ} (f : UprightSection n) (e : Fin k ↪ Fin n) : UprightSection k :=
  ⟨fun u =>
    have hne : (embedSubcube e u.1).Nonempty := by
      obtain ⟨i, hi⟩ := u.2; exact ⟨e i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
    have hmem := f.2 ⟨embedSubcube e u.1, hne⟩
    have hex : ∃ i : Fin k, i ∈ u.1 ∧ e i = f.1 ⟨embedSubcube e u.1, hne⟩ :=
      Finset.mem_map.mp hmem
    Classical.choose hex,
  by
    intro u
    have hne : (embedSubcube e u.1).Nonempty := by
      obtain ⟨i, hi⟩ := u.2; exact ⟨e i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
    have hex : ∃ i : Fin k, i ∈ u.1 ∧ e i = f.1 ⟨embedSubcube e u.1, hne⟩ :=
      Finset.mem_map.mp (f.2 ⟨embedSubcube e u.1, hne⟩)
    exact (Classical.choose_spec hex).1⟩

theorem subcubeSection_spec {k n : ℕ} (f : UprightSection n) (e : Fin k ↪ Fin n)
    (u : { v : Vertex k // v.Nonempty }) :
    e ((subcubeSection f e).1 u) = f.1 ⟨embedSubcube e u.1, by
      obtain ⟨i, hi⟩ := u.2; exact ⟨e i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩⟩ := by
  dsimp only [subcubeSection]
  have hne : (embedSubcube e u.1).Nonempty := by
    obtain ⟨i, hi⟩ := u.2; exact ⟨e i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
  have hex : ∃ i : Fin k, i ∈ u.1 ∧ e i = f.1 ⟨embedSubcube e u.1, hne⟩ :=
    Finset.mem_map.mp (f.2 ⟨embedSubcube e u.1, hne⟩)
  exact (Classical.choose_spec hex).2

/-- Replace the induced subtree of `uprightTree f` on the subcube `Q_S` (`S = univ.map e`) by
ANY spanning tree `T_S : SpanningTree k`, keeping all outside edges of `uprightTree f` fixed! -/
noncomputable def replaceSubcubeTree {k n : ℕ} (f : UprightSection n) (e : Fin k ↪ Fin n)
    (T_S : SpanningTree k) : SpanningTree n := by
  classical
  let S : Finset (Fin n) := Finset.univ.map e
  let G : SimpleGraph (Vertex n) :=
    { Adj := fun u v =>
        if u ⊆ S ∧ v ⊆ S then T_S.1.Adj (projSubcube e u) (projSubcube e v)
        else (uprightTree f).1.Adj u v
      symm := ⟨fun u v h => by
        by_cases hsub : u ⊆ S ∧ v ⊆ S
        · rw [ite_eq_left ⟨hsub.2, hsub.1⟩]; rw [ite_eq_left hsub] at h; exact h.symm
        · have hsub' : ¬ (v ⊆ S ∧ u ⊆ S) := fun h' => hsub ⟨h'.2, h'.1⟩
          rw [ite_eq_right hsub']; rw [ite_eq_right hsub] at h; exact h.symm⟩
      loopless := ⟨fun u h => by
        by_cases hsub : u ⊆ S
        · rw [ite_eq_left ⟨hsub, hsub⟩] at h; exact T_S.1.loopless.irrefl _ h
        · rw [ite_eq_right (fun h' => hsub h'.1)] at h; exact (uprightTree f).1.loopless.irrefl _ h⟩ }
  have hle : G ≤ hypercube n := by
    intro u v huv
    dsimp only [G] at huv
    by_cases hsub : u ⊆ S ∧ v ⊆ S
    · rw [ite_eq_left hsub] at huv
      obtain ⟨d, hd⟩ := T_S.2.1 huv
      refine ⟨e d, ?_⟩
      rw [← embedSubcube_projSubcube e hsub.1, ← embedSubcube_projSubcube e hsub.2,
        ← embedSubcube_flip, hd]
    · rw [ite_eq_right hsub] at huv; exact (uprightTree f).2.1 huv
  -- Every vertex reaches S in G by following upright parent edges f down!
  have hreach_S : ∀ u : Vertex n, ∃ w : Vertex n, w ⊆ S ∧ G.Reachable u w := by
    intro u
    induction hn : u.card using Nat.strong_induction_on generalizing u with
    | ind c ih =>
      by_cases huS : u ⊆ S
      · exact ⟨u, huS, SimpleGraph.Reachable.refl _⟩
      · have hune : u.Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]; rintro rfl; exact huS (Finset.empty_subset S)
        let u' := u.erase (f.1 ⟨u, hune⟩)
        have hlt : u'.card < c := by rw [← hn]; exact Finset.card_erase_lt_of_mem (f.2 ⟨u, hune⟩)
        have hadj : G.Adj u u' := by
          dsimp only [G]
          rw [ite_eq_right (fun h => huS h.1)]
          exact uprightGraph_adj_erase f hune
        obtain ⟨w, hwS, hr⟩ := ih u'.card hlt u' rfl
        exact ⟨w, hwS, hadj.reachable.trans hr⟩
  have hconn : G.Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨∅, fun u => ?_⟩
    obtain ⟨w, hwS, hr⟩ := hreach_S u
    obtain ⟨p⟩ := T_S.2.2.connected ∅ (projSubcube e w)
    have h0w : G.Reachable ∅ w := by
      rw [← embedSubcube_projSubcube e hwS]
      have hp : G.Walk (embedSubcube e ∅) (embedSubcube e (projSubcube e w)) :=
        p.map ⟨embedSubcube e, fun {a b} hab => by
          dsimp only [G]
          rw [ite_eq_left ⟨embedSubcube_subset e a, embedSubcube_subset e b⟩,
            projSubcube_embedSubcube, projSubcube_embedSubcube]
          exact hab⟩
      have h0 : embedSubcube e ∅ = (∅ : Vertex n) := by simp [embedSubcube]
      rw [h0] at hp
      exact ⟨hp⟩
    exact h0w.trans hr.symm
  -- Count edges: |E(G)| = |E(T_S)| + |{u : Vertex n | ¬ u ⊆ S}| = (2^k - 1) + (2^n - 2^k) = 2^n - 1!
  have hcard : Nat.card G.edgeSet + 1 = Nat.card (Vertex n) := by
    let E_in : Finset (Sym2 (Vertex n)) :=
      T_S.1.edgeFinset.image (Sym2.map (embedSubcube e))
    let E_out : Finset (Sym2 (Vertex n)) :=
      (Finset.univ.filter fun u : Vertex n => ¬ u ⊆ S).attach.image fun ⟨u, hu⟩ =>
        have hne : u.Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]; rintro rfl
          exact (Finset.mem_filter.mp hu).2 (Finset.empty_subset S)
        s(u, u.erase (f.1 ⟨u, hne⟩))
    have hE_eq : G.edgeFinset = E_in ∪ E_out := by
      ext edge
      rcases edge with ⟨u, v⟩
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union]
      constructor
      · intro huv
        dsimp only [G] at huv
        by_cases hsub : u ⊆ S ∧ v ⊆ S
        · rw [ite_eq_left hsub] at huv
          left
          refine Finset.mem_image.mpr ⟨s(projSubcube e u, projSubcube e v),
            SimpleGraph.mem_edgeFinset.mpr huv, ?_⟩
          simp [embedSubcube_projSubcube e hsub.1, embedSubcube_projSubcube e hsub.2]
        · rw [ite_eq_right hsub] at huv
          right
          rcases huv with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · have hnotS : ¬ u ⊆ S := by
              intro huS; apply hsub; exact ⟨huS, hv ▸ (Finset.erase_subset _ _).trans huS⟩
            refine Finset.mem_image.mpr
              ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnotS⟩⟩, Finset.mem_attach _ _, ?_⟩
            dsimp only; rw [hv]
          · have hnotS : ¬ v ⊆ S := by
              intro hvS; apply hsub; exact ⟨hu ▸ (Finset.erase_subset _ _).trans hvS, hvS⟩
            refine Finset.mem_image.mpr
              ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnotS⟩⟩, Finset.mem_attach _ _, ?_⟩
            dsimp only; rw [hu, Sym2.eq_swap]
      · rintro (hin | hout)
        · obtain ⟨e0, he0, hEq⟩ := Finset.mem_image.mp hin
          rcases e0 with ⟨a, b⟩
          have hab : T_S.1.Adj a b := SimpleGraph.mem_edgeFinset.mp he0
          simp only [Sym2.map_mk] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · dsimp only [G]
            rw [ite_eq_left ⟨embedSubcube_subset e a, embedSubcube_subset e b⟩,
              projSubcube_embedSubcube, projSubcube_embedSubcube]
            exact hab
          · dsimp only [G]
            rw [ite_eq_left ⟨embedSubcube_subset e b, embedSubcube_subset e a⟩,
              projSubcube_embedSubcube, projSubcube_embedSubcube]
            exact hab.symm
        · obtain ⟨⟨x, hx⟩, _, hEq⟩ := Finset.mem_image.mp hout
          dsimp only at hEq
          have hxnotS : ¬ x ⊆ S := (Finset.mem_filter.mp hx).2
          have hxne : x.Nonempty := by
            rw [← Finset.ne_empty_iff_nonempty]; rintro rfl; exact hxnotS (Finset.empty_subset S)
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · dsimp only [G]; rw [ite_eq_right (fun h => hxnotS h.1)]; exact uprightGraph_adj_erase f hxne
          · dsimp only [G]; rw [ite_eq_right (fun h => hxnotS h.2)]; exact (uprightGraph_adj_erase f hxne).symm
    have hdisj : Disjoint E_in E_out := by
      rw [Finset.disjoint_left]
      intro edge hin hout
      obtain ⟨e0, _, rfl⟩ := Finset.mem_image.mp hin
      rcases e0 with ⟨a, b⟩
      obtain ⟨⟨x, hx⟩, _, hEq⟩ := Finset.mem_image.mp hout
      dsimp only at hEq
      have hxnotS : ¬ x ⊆ S := (Finset.mem_filter.mp hx).2
      simp only [Sym2.map_mk] at hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxnotS (h1 ▸ embedSubcube_subset e a)
      · exact hxnotS (h1 ▸ embedSubcube_subset e b)
    have hEin_card : E_in.card = 2 ^ k - 1 := by
      rw [Finset.card_image_of_injective _ (Sym2.map.injective (embedSubcube_injective e))]
      have h := T_S.card_edgeSet
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card] at h
      simpa [SimpleGraph.edgeFinset] using h
    have hEout_card : E_out.card = 2 ^ n - 2 ^ k := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach]
        have hcomp : (Finset.univ.filter fun u : Vertex n => u ⊆ S).card = 2 ^ k := by
          have hEq : (Finset.univ.filter fun u : Vertex n => u ⊆ S) = S.powerset := by
            ext u; simp [Finset.mem_powerset]
          rw [hEq, Finset.card_powerset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have hsum : (Finset.univ.filter fun u : Vertex n => u ⊆ S).card +
            (Finset.univ.filter fun u : Vertex n => ¬ u ⊆ S).card =
            (Finset.univ : Finset (Vertex n)).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
          congr 1; ext u; by_cases h : u ⊆ S <;> simp [h]
        have huniv : (Finset.univ : Finset (Vertex n)).card = 2 ^ n := by
          rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
        omega
      · intro ⟨x, hx⟩ ⟨y, hy⟩ hEq
        dsimp only at hEq
        have hxne : x.Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]; rintro rfl
          exact (Finset.mem_filter.mp hx).2 (Finset.empty_subset S)
        have hyne : y.Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]; rintro rfl
          exact (Finset.mem_filter.mp hy).2 (Finset.empty_subset S)
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Subtype.ext h1
        · exfalso
          have hc1 := Finset.card_erase_lt_of_mem (f.2 ⟨x, hxne⟩)
          have hc2 := Finset.card_erase_lt_of_mem (f.2 ⟨y, hyne⟩)
          dsimp only at hc1 hc2
          have he1 := congrArg Finset.card h1
          have he2 := congrArg Finset.card h2
          omega
    have hpow_le : 2 ^ k ≤ 2 ^ n := by
      have hk_le : k ≤ n := by
        have := Fintype.card_le_of_injective e e.injective
        simpa using this
      exact Nat.pow_le_pow_right (by norm_num) hk_le
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hcard_G : Nat.card G.edgeSet = G.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
    rw [hcard_G, hE_eq, Finset.card_union_of_disjoint hdisj, hEin_card, hEout_card, card_vertex]
    omega
  have htree : G.IsTree := (SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hconn, hcard⟩
  exact ⟨G, hle, htree⟩

theorem replaceSubcubeTree_adj_inside {k n : ℕ} (f : UprightSection n) (e : Fin k ↪ Fin n)
    (T_S : SpanningTree k) (u v : Vertex k) :
    (replaceSubcubeTree f e T_S).1.Adj (embedSubcube e u) (embedSubcube e v) ↔ T_S.1.Adj u v := by
  unfold replaceSubcubeTree
  dsimp only
  rw [ite_eq_left ⟨embedSubcube_subset e u, embedSubcube_subset e v⟩,
    projSubcube_embedSubcube, projSubcube_embedSubcube]

theorem replaceSubcubeTree_adj_outside {k n : ℕ} (f : UprightSection n) (e : Fin k ↪ Fin n)
    (T_S : SpanningTree k) {u v : Vertex n} (hout : ¬ (u ⊆ Finset.univ.map e ∧ v ⊆ Finset.univ.map e)) :
    (replaceSubcubeTree f e T_S).1.Adj u v ↔ (uprightTree f).1.Adj u v := by
  unfold replaceSubcubeTree
  dsimp only
  rw [ite_eq_right hout]

theorem replaceSubcubeTree_self {k n : ℕ} (f : UprightSection n) (e : Fin k ↪ Fin n) :
    replaceSubcubeTree f e (uprightTree (subcubeSection f e)) = uprightTree f := by
  classical
  apply SpanningTree.ext
  ext u v
  by_cases hsub : u ⊆ Finset.univ.map e ∧ v ⊆ Finset.univ.map e
  · rw [← embedSubcube_projSubcube e hsub.1, ← embedSubcube_projSubcube e hsub.2,
      replaceSubcubeTree_adj_inside]
    have hstep : ∀ (a b : Vertex k),
        (∃ ha : a.Nonempty, b = a.erase ((subcubeSection f e).1 ⟨a, ha⟩)) ↔
        (∃ ha' : (embedSubcube e a).Nonempty,
          embedSubcube e b = (embedSubcube e a).erase (f.1 ⟨embedSubcube e a, ha'⟩)) := by
      intro a b
      constructor
      · rintro ⟨ha, rfl⟩
        have ha' : (embedSubcube e a).Nonempty := by
          obtain ⟨i, hi⟩ := ha; exact ⟨e i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
        refine ⟨ha', ?_⟩
        rw [← subcubeSection_spec f e ⟨a, ha⟩]
        ext x
        simp only [embedSubcube, Finset.mem_map, Finset.mem_erase]
        constructor
        · rintro ⟨i, ⟨hne, hia⟩, rfl⟩; exact ⟨fun h => hne (e.injective h), ⟨i, hia, rfl⟩⟩
        · rintro ⟨hne, ⟨i, hia, rfl⟩⟩; exact ⟨i, ⟨fun h => hne (congrArg e h), hia⟩, rfl⟩
      · rintro ⟨ha', hEq⟩
        have ha : a.Nonempty := by
          obtain ⟨x, hx⟩ := ha'; obtain ⟨i, hi, _⟩ := Finset.mem_map.mp hx; exact ⟨i, hi⟩
        refine ⟨ha, ?_⟩
        apply embedSubcube_injective e
        rw [hEq, ← subcubeSection_spec f e ⟨a, ha⟩]
        ext x
        simp only [embedSubcube, Finset.mem_map, Finset.mem_erase]
        constructor
        · rintro ⟨hne, ⟨i, hia, rfl⟩⟩; exact ⟨i, ⟨fun h => hne (congrArg e h), hia⟩, rfl⟩
        · rintro ⟨i, ⟨hne, hia⟩, rfl⟩; exact ⟨fun h => hne (e.injective h), ⟨i, hia, rfl⟩⟩
    exact or_congr (hstep _ _) (hstep _ _)
  · exact replaceSubcubeTree_adj_outside f e _ hsub

/-- Subcube Lifting Theorem: ANY `SlideReachable` path `T_S1 ⇝ T_S2` inside `Q_k` lifts to a
`SlideReachable` path `replaceSubcubeTree f e T_S1 ⇝ replaceSubcubeTree f e T_S2` in `Q_n`
keeping all outside edges of `uprightTree f` fixed! -/
theorem lift_subcube_slideReachable {k n : ℕ} (f : UprightSection n) (e : Fin k ↪ Fin n)
    {T₁ T₂ : SpanningTree k} (hreach : SlideReachable T₁ T₂) :
    SlideReachable (replaceSubcubeTree f e T₁) (replaceSubcubeTree f e T₂) := by
  induction hreach with
  | refl => exact .refl
  | @tail mid dst _ hstep ih =>
    refine ih.tail ?_
    obtain ⟨u, d, s, hds, hmem, hset⟩ := hstep
    refine ⟨embedSubcube e u, e d, e s, fun h => hds (e.injective h), ?_, ?_⟩
    · change (replaceSubcubeTree f e mid).1.Adj (embedSubcube e u) (flip (embedSubcube e u) (e d))
      rw [← embedSubcube_flip, replaceSubcubeTree_adj_inside]; exact hmem
    · ext edge
      rcases edge with ⟨x, y⟩
      simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases hsub : x ⊆ Finset.univ.map e ∧ y ⊆ Finset.univ.map e
      · rw [← embedSubcube_projSubcube e hsub.1, ← embedSubcube_projSubcube e hsub.2,
          replaceSubcubeTree_adj_inside, replaceSubcubeTree_adj_inside,
          ← embedSubcube_flip, ← embedSubcube_flip, ← embedSubcube_flip]
        have hEq_sym2 : ∀ p q : Vertex k,
            s(embedSubcube e (projSubcube e x), embedSubcube e (projSubcube e y)) =
              s(embedSubcube e p, embedSubcube e q) ↔
            s(projSubcube e x, projSubcube e y) = s(p, q) := by
          intro p q
          simp only [Sym2.eq_iff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl ⟨embedSubcube_injective e h1, embedSubcube_injective e h2⟩
            · exact Or.inr ⟨embedSubcube_injective e h1, embedSubcube_injective e h2⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [left; right] <;> exact ⟨rfl, rfl⟩
        rw [hEq_sym2, hEq_sym2]
        exact Set.ext_iff.mp hset s(projSubcube e x, projSubcube e y)
      · rw [replaceSubcubeTree_adj_outside f e dst hsub,
          replaceSubcubeTree_adj_outside f e mid hsub]
        have hne_in : ∀ p q : Vertex k, s(x, y) ≠ s(embedSubcube e p, embedSubcube e q) := by
          intro p q hEq
          apply hsub
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨embedSubcube_subset e p, embedSubcube_subset e q⟩
          · exact ⟨embedSubcube_subset e q, embedSubcube_subset e p⟩
        rw [← embedSubcube_flip, ← embedSubcube_flip, ← embedSubcube_flip]
        simp [hne_in]

/-- Shift ALL `A`-edges of a spanning tree `L : SpanningTree m` (where `A` is reducible and
every `A`-edge of `L` currently lies inside `Q_A`) uniformly by `y ⊆ Aᶜ`, keeping ALL `Aᶜ`-fiber
edges identical and placing all `A`-edges inside `Q_A ⊕ y`! -/
private theorem shift_all_A_edges_lower {m : ℕ} (L : SpanningTree m)
    {A : Finset (Fin m)} (hA : ∑ d ∈ A, signature L d = 2 ^ A.card - 1)
    (hA_in_QA : ∀ u : Vertex m, ∀ a ∈ A, L.1.Adj u (flip u a) → u ⊆ A)
    (y : Vertex m) (hy : ∀ b ∈ y, b ∉ A) :
    ∃ L' : SpanningTree m,
      SlideReachable L L' ∧
      (∀ u v : Vertex m, u ∩ A = v ∩ A → (L'.1.Adj u v ↔ L.1.Adj u v)) ∧
      (∀ u : Vertex m, ∀ a ∈ A, L.1.Adj u (flip u a) →
        L'.1.Adj (symmDiff u y) (flip (symmDiff u y) a)) := by
  classical
  -- Collect the list of all A-edges of L!
  let E_A : Finset (Sym2 (Vertex m)) :=
    L.1.edgeFinset.filter fun e => ∃ u : Vertex m, ∃ a ∈ A, e = s(u, flip u a)
  -- Helper: inductively shift a subset S ⊆ E_A by y, keeping all other edges fixed!
  have hloop : ∀ S : Finset (Sym2 (Vertex m)), S ⊆ E_A →
      ∃ L' : SpanningTree m,
        SlideReachable L L' ∧
        L'.1.edgeSet = (L.1.edgeSet \ (S : Set (Sym2 (Vertex m)))) ∪
          (S.image (Sym2.map (fun v => symmDiff v y)) : Set (Sym2 (Vertex m))) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨L, .refl, ?_⟩; simp
    | @insert edge S' hnotmem ih =>
      intro hsub
      have hS'sub : S' ⊆ E_A := (Finset.subset_insert edge S').trans hsub
      obtain ⟨L₁, hreach₁, hset₁⟩ := ih hS'sub
      have hA₁ : ∑ d ∈ A, signature L₁ d = 2 ^ A.card - 1 := by
        rw [← hreach₁.signature_eq]; exact hA
      have hedge_in : edge ∈ E_A := hsub (Finset.mem_insert_self edge S')
      obtain ⟨u, a, haA, rfl⟩ := (Finset.mem_filter.mp hedge_in).2
      have hadj_L : L.1.Adj u (flip u a) := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hedge_in).1
      have hadj₁ : L₁.1.Adj u (flip u a) := by
        change s(u, flip u a) ∈ L₁.1.edgeSet
        rw [hset₁]; left; exact ⟨hadj_L, hnotmem⟩
      obtain ⟨L₂, hreach₂, hset₂⟩ := slide_A_edge_shift_lower L₁ hA₁ haA hadj₁ y hy
      refine ⟨L₂, hreach₁.trans hreach₂, ?_⟩
      -- Note: symmDiff (flip u a) y = flip (symmDiff u y) a!
      have hsym_flip : Sym2.map (fun v => symmDiff v y) s(u, flip u a) =
          s(symmDiff u y, flip (symmDiff u y) a) := by
        simp only [Sym2.map_mk]
        congr 1
        ext c; simp only [flip, Finset.mem_symmDiff, Finset.mem_singleton]; tauto
      -- No shifted edge from S' can equal s(u, flip u a) (if y ≠ ∅, shifted endpoints aren't ⊆ A; if y = ∅, s ∉ S')!
      have hnot_in_img : s(u, flip u a) ∉ S'.image (Sym2.map (fun v => symmDiff v y)) := by
        intro hmem
        obtain ⟨e', he'S', hEq⟩ := Finset.mem_image.mp hmem
        by_cases hy0 : y = ∅
        · subst hy0
          have hid : Sym2.map (fun v => symmDiff v (∅ : Vertex m)) e' = e' := by
            rcases e' with ⟨p, q⟩; simp [Sym2.map_mk]
          rw [hid] at hEq; exact hnotmem (hEq ▸ he'S')
        · obtain ⟨b, hby⟩ := Finset.ne_empty_iff_nonempty.mp hy0
          have hbA : b ∉ A := hy b hby
          obtain ⟨v, a', ha'A, rfl⟩ := (Finset.mem_filter.mp (hS'sub he'S')).2
          have hvA : v ⊆ A := hA_in_QA v a' ha'A
            (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp (hS'sub he'S')).1)
          have huA : u ⊆ A := hA_in_QA u a haA hadj_L
          have hb_in_vy : b ∈ symmDiff v y := Finset.mem_symmDiff.mpr (Or.inr ⟨hby, fun h => hbA (hvA h)⟩)
          have hb_not_u : b ∉ u := fun h => hbA (huA h)
          have hb_not_ua : b ∉ flip u a := by
            rw [mem_flip_of_ne u (fun h => hbA (by rw [h]; exact haA))]; exact hb_not_u
          simp only [Sym2.map_mk] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hb_not_u (h1 ▸ hb_in_vy)
          · exact hb_not_ua (h1 ▸ hb_in_vy)
      rw [hset₂, hset₁]
      ext e
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (rfl | ⟨(⟨heL, heS'⟩ | ⟨e', he'S', rfl⟩), hne_u⟩)
        · right; exact ⟨s(u, flip u a), Or.inl rfl, hsym_flip⟩
        · left; refine ⟨heL, fun h => ?_⟩
          rcases h with rfl | hS'
          · exact hne_u rfl
          · exact heS' hS'
        · right; exact ⟨e', Or.inr he'S', rfl⟩
      · rintro (⟨heL, henot⟩ | ⟨e', rfl | he'S', rfl⟩)
        · right; refine ⟨Or.inl ⟨heL, fun h => henot (Or.inr h)⟩, fun h => henot (Or.inl h)⟩
        · left; exact hsym_flip
        · right
          refine ⟨Or.inr ⟨e', he'S', rfl⟩, fun hEq => hnot_in_img ?_⟩
          exact Finset.mem_image.mpr ⟨e', he'S', hEq⟩
  obtain ⟨L', hreach, hset⟩ := hloop E_A (Finset.Subset.refl E_A)
  refine ⟨L', hreach, ?_, ?_⟩
  · intro u v hsame
    have hnotEA : s(u, v) ∉ E_A := by
      intro hmem
      obtain ⟨w, a, haA, hEq⟩ := (Finset.mem_filter.mp hmem).2
      have hdiff : w ∩ A ≠ (flip w a) ∩ A := by
        intro hEqA
        have h1 := congrArg (fun s => a ∈ s) hEqA
        by_cases hwa : a ∈ w <;> simp [Finset.mem_inter, haA, mem_flip, hwa] at h1
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdiff hsame
      · exact hdiff hsame.symm
    have hnotImg : s(u, v) ∉ E_A.image (Sym2.map (fun z => symmDiff z y)) := by
      intro hmem
      obtain ⟨e', he', hEq⟩ := Finset.mem_image.mp hmem
      obtain ⟨w, a, haA, rfl⟩ := (Finset.mem_filter.mp he').2
      simp only [Sym2.map_mk] at hEq
      have hdiff : symmDiff w y ∩ A ≠ symmDiff (flip w a) y ∩ A := by
        intro hEqA
        have h1 := congrArg (fun s => a ∈ s) hEqA
        have hay : a ∉ y := fun h => hy a h haA
        by_cases hwa : a ∈ w <;> simp [Finset.mem_inter, haA, Finset.mem_symmDiff, mem_flip, hwa, hay] at h1
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdiff hsame
      · exact hdiff hsame.symm
    change s(u, v) ∈ L'.1.edgeSet ↔ s(u, v) ∈ L.1.edgeSet
    rw [hset]
    simp only [Set.mem_union, Set.mem_sdiff, Finset.mem_coe, hnotEA, hnotImg,
      not_false_eq_true, and_true, or_false]
  · intro u a haA hadj
    change s(symmDiff u y, flip (symmDiff u y) a) ∈ L'.1.edgeSet
    rw [hset]; right
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s(u, flip u a),
      Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, u, a, haA, rfl⟩, ?_⟩)
    simp only [Sym2.map_mk]
    congr 1
    ext c; simp only [flip, Finset.mem_symmDiff, Finset.mem_singleton]; tauto

/-- Standalone lemma: if a spanning tree `L` of `Q_m` has a reducible subset `A` whose
`A`-edges all live inside `Q_A`, then the induced subgraph of `L` on `Q_A` is a tree (hence
connected), so any two vertices of `Q_A` are joined by a walk of `A`-edges staying in `Q_A`. -/
private theorem reducible_QA_connected {m : ℕ} (L : SpanningTree m)
    {A : Finset (Fin m)} (hA : ∑ d ∈ A, signature L d = 2 ^ A.card - 1)
    (hA_in_QA : ∀ u : Vertex m, ∀ c ∈ A, L.1.Adj u (flip u c) → u ⊆ A)
    {p q : Vertex m} (hp : p ⊆ A) (hq : q ⊆ A) :
    ∃ pw : L.1.Walk p q, ∀ u v, s(u, v) ∈ pw.edges → u ⊆ A ∧ v ⊆ A := by
  classical
  let S_A : Set (Vertex m) := { v : Vertex m | v ⊆ A }
  let H := L.1.induce S_A
  have hH_acyc : H.IsAcyclic := fun v c hc =>
    L.2.2.isAcyclic (c.map (SimpleGraph.Embedding.induce (G := L.1) S_A).toHom)
      (hc.map (SimpleGraph.Embedding.induce (G := L.1) S_A).injective)
  have hH_edges : Nat.card H.edgeSet = 2 ^ A.card - 1 := by
    let E_A : Finset (Sym2 (Vertex m)) :=
      L.1.edgeFinset.filter fun e => ∃ u : Vertex m, ∃ c ∈ A, e = s(u, flip u c)
    have hEA_card : E_A.card = 2 ^ A.card - 1 := by
      rw [← hA]
      have hdisj : E_A = A.biUnion fun c =>
          L.1.edgeFinset.filter fun e => ∃ u : Vertex m, e = s(u, flip u c) := by
        ext e; simp [E_A, Finset.mem_biUnion]; tauto
      rw [hdisj, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun c _ => ?_
        have h1 := dirCount_eq_card_edgeSet_dir L.1 c
        change (L.1.edgeFinset.filter fun e => ∃ u : Vertex m, e = s(u, flip u c)).card =
          dirCount L.1 c
        rw [h1, Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1; ext e; simp [SimpleGraph.mem_edgeFinset]
      · intro c1 _ c2 _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro e h1 h2
        obtain ⟨u1, rfl⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨u2, hEq⟩ := (Finset.mem_filter.mp h2).2
        exact sym2_flip_ne_of_dir_ne u1 u2 hne hEq
    rw [← hEA_card, Nat.card_eq_fintype_card, ← Set.toFinset_card]
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rcases e with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      have huv : s(⟨u, hu⟩, ⟨v, hv⟩) ∈ H.edgeSet := Set.mem_toFinset.mp he
      have huvL : L.1.Adj u v := huv
      obtain ⟨c, hc⟩ := L.2.1 huvL
      have hcA : c ∈ A := by
        by_cases hcu : c ∈ u
        · exact hu hcu
        · exact hv (by rw [← hc, mem_flip_self]; exact hcu)
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huvL, u, c, hcA, by simp [hc]⟩
    · intro e1 _ e2 _ hEq
      exact Sym2.map.injective Subtype.val_injective hEq
    · intro e he
      have hadj : e ∈ L.1.edgeSet := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
      obtain ⟨u, c, hcA, rfl⟩ := (Finset.mem_filter.mp he).2
      have huA : u ⊆ A := hA_in_QA u c hcA hadj
      have huaA : flip u c ⊆ A := hA_in_QA (flip u c) c hcA (by rw [flip_flip]; exact hadj.symm)
      refine ⟨s(⟨u, huA⟩, ⟨flip u c, huaA⟩), ?_, by simp⟩
      exact Set.mem_toFinset.mpr hadj
  have hH_cardV : Nat.card S_A = 2 ^ A.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hEq : (Finset.univ.filter fun v : Vertex m => v ∈ S_A) = A.powerset := by
      ext v; simp [S_A, Finset.mem_powerset]
    rw [hEq, Finset.card_powerset]
  have hne_SA : Nonempty S_A := ⟨⟨∅, Finset.empty_subset A⟩⟩
  have hpow : 1 ≤ 2 ^ A.card := Nat.one_le_two_pow
  have hH_tree : H.IsTree :=
    isTree_of_isAcyclic_and_card (V := S_A) hH_acyc (by omega)
  obtain ⟨pw⟩ := hH_tree.connected ⟨p, hp⟩ ⟨q, hq⟩
  refine ⟨pw.map (SimpleGraph.Embedding.induce (G := L.1) S_A).toHom, ?_⟩
  intro u v huv
  have huv' : s(u, v) ∈ (pw.map (SimpleGraph.Embedding.induce (G := L.1) S_A).toHom).edges := huv
  rw [SimpleGraph.Walk.edges_map] at huv'
  obtain ⟨e', _, hEq⟩ := List.mem_map.mp huv'
  rcases e' with ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
  simp only [Sym2.map_mk] at hEq
  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hr, hs⟩
  · exact ⟨hs, hr⟩

/-- **Automatic Cut Lemma (`exchange_of_reducible_split`):**
Given a lower-connected tree `T` whose lower face `L` has a reducible subset `A` with all
`A`-edges of `L` living inside `Q_A`, an `A`-edge `(x, flip x a)` in `upperFaceGraph T`
(`a ∈ A`), a `B`-edge `(x, flip x b)` in `L` (`b ∉ A`), and `¬ U.Reachable x (flip x b)`,
slides `T` to a lower-connected tree `T'` whose lower signature replaces one `b`-edge by
one `a`-edge! -/
theorem exchange_of_reducible_split {m : ℕ} (T : SpanningTree (m + 1))
    (hconn : (faceGraph T.1 (Fin.last m)).Connected)
    {A : Finset (Fin m)} (hA : ∑ d ∈ A, signature (lowerFaceTree T hconn) d = 2 ^ A.card - 1)
    (hA_in_QA : ∀ u : Vertex m, ∀ c ∈ A, (lowerFaceTree T hconn).1.Adj u (flip u c) → u ⊆ A)
    {x : Vertex m} {a b : Fin m} (ha : a ∈ A) (hb : b ∉ A)
    (hf0 : (lowerFaceTree T hconn).1.Adj x (flip x b))
    (he1 : (upperFaceGraph T).Adj x (flip x a))
    (hsplit : ¬ (upperFaceGraph T).Reachable x (flip x b)) :
    ∃ (T' : SpanningTree (m + 1)) (hconn' : (faceGraph T'.1 (Fin.last m)).Connected),
      SlideReachable T T' ∧
      signature (lowerFaceTree T' hconn') a = signature (lowerFaceTree T hconn) a + 1 ∧
      signature (lowerFaceTree T' hconn') b + 1 = signature (lowerFaceTree T hconn) b ∧
      (∀ j : Fin m, j ≠ a → j ≠ b →
        signature (lowerFaceTree T' hconn') j = signature (lowerFaceTree T hconn) j) := by
  classical
  let L := lowerFaceTree T hconn
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  -- Shift all A-edges of L up by y := (flip x b) \ A so ALL A-edges live in Q_A ⊕ y (containing flip x b)!
  let y : Vertex m := (flip x b) \ A
  have hy : ∀ c ∈ y, c ∉ A := fun c hc => (Finset.mem_sdiff.mp hc).2
  obtain ⟨L₁, hLreach, hfib_eq, hA_shifted⟩ := shift_all_A_edges_lower L hA hA_in_QA y hy
  let T₁ := replaceLowerTree T hconn L₁
  have hconn₁ : (faceGraph T₁.1 (Fin.last m)).Connected := replaceLowerTree_lower_connected T hconn L₁
  have hslide₁ : SlideReachable T T₁ := slideReachable_replaceLowerTree T hconn hLreach
  have hlo₁ : lowerFaceTree T₁ hconn₁ = L₁ := replaceLowerTree_lowerFaceTree T hconn L₁
  have hup₁ : upperFaceGraph T₁ = upperFaceGraph T := replaceLowerTree_upperFaceGraph T hconn L₁
  have hL₁_sig : signature L₁ = signature L := hLreach.signature_eq.symm
  have hsame_xb : x ∩ A = (flip x b) ∩ A := by
    ext c; by_cases hcb : c = b
    · subst hcb; simp [hb]
    · simp [mem_flip_of_ne x hcb]
  have hf0₁ : L₁.1.Adj x (flip x b) := (hfib_eq x (flip x b) hsame_xb).mpr hf0
  -- Show both flip x a and flip (flip x a) b reach flip x b in L₁ \ {s(x, flip x b)}!
  -- First, L₁'s fiber F_{(flip x a) ∩ A} is connected avoiding s(x, flip x b)!
  have hdiff_fiber : (flip x a) ∩ A ≠ x ∩ A := by
    intro hEq
    have h1 := congrArg (fun s => a ∈ s) hEq
    by_cases hxa : a ∈ x <;> simp [Finset.mem_inter, ha, mem_flip, hxa] at h1
  have hfib_reach : ∀ p q : Vertex m, p ∩ A = (flip x a) ∩ A → q ∩ A = (flip x a) ∩ A →
      (L₁.1.deleteEdges {s(x, flip x b)}).Reachable p q := by
    intro p q hp hq
    have htree := reducible_fiber_isTree L₁ (hL₁_sig.symm ▸ hA) ((flip x a) ∩ A) Finset.inter_subset_right
    obtain ⟨pw⟩ := htree.connected ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨pw.map ⟨Subtype.val, fun {u v} huv => ?_⟩⟩
    refine ⟨huv, fun hm => ?_⟩
    rcases Sym2.eq_iff.mp hm.1 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hdiff_fiber (u.2.symm.trans (congrArg (fun s => s ∩ A) h1))
    · exact hdiff_fiber (v.2.symm.trans (congrArg (fun s => s ∩ A) h2))
  -- Second, flip x b = symmDiff (x ∩ A) y reaches symmDiff ((flip x a) ∩ A) y along shifted A-edges in Q_A ⊕ y!
  have hxby_eq : symmDiff (x ∩ A) y = flip x b := by
    ext c
    simp only [y, Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hcA : c ∈ A
    · have hcb : c ≠ b := fun h => hb (h ▸ hcA)
      simp [hcA, mem_flip_of_ne x hcb]
    · simp [hcA]
  -- Extract a walk in L from x ∩ A to (flip x a) ∩ A, and project its A-edges (which all lie in Q_A)!
  have hQA_reach : (L₁.1.deleteEdges {s(x, flip x b)}).Reachable
      (symmDiff (x ∩ A) y) (symmDiff ((flip x a) ∩ A) y) := by
    obtain ⟨pw, hpw_sub⟩ :=
      reducible_QA_connected L hA hA_in_QA Finset.inter_subset_right Finset.inter_subset_right
    -- Map each edge of pw (which is an A-edge inside Q_A!) to its shifted A-edge in L₁ \ {s(x, flip x b)}!
    have hmap_walk : ∀ {p q : Vertex m} (w : L.1.Walk p q),
        (∀ u v, s(u, v) ∈ w.edges → u ⊆ A ∧ v ⊆ A) →
        (L₁.1.deleteEdges {s(x, flip x b)}).Reachable (symmDiff p y) (symmDiff q y) := by
      intro p q w hw
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v z huv w' ih =>
        have hsub_uv := hw u v (List.mem_cons_self)
        obtain ⟨c, hc⟩ := L.2.1 huv
        have hcA : c ∈ A := by
          by_cases hcu : c ∈ u
          · exact hsub_uv.1 hcu
          · exact hsub_uv.2 (by rw [← hc, mem_flip_self]; exact hcu)
        have hflip_shift : flip (symmDiff u y) c = symmDiff v y := by
          rw [← hc]; ext d
          by_cases hdc : d = c
          · subst hdc
            have hcy : d ∉ y := fun h => hy d h hcA
            simp [Finset.mem_symmDiff, hcy]
          · simp [mem_flip_of_ne _ hdc, Finset.mem_symmDiff]
        have hadj_shift : L₁.1.Adj (symmDiff u y) (symmDiff v y) := by
          have h1 := hA_shifted u c hcA (hc ▸ huv)
          rwa [hflip_shift] at h1
        have hne_xb : s(symmDiff u y, symmDiff v y) ≠ s(x, flip x b) := by
          intro hEq
          rw [← hflip_shift] at hEq
          exact sym2_flip_ne_of_dir_ne (symmDiff u y) x (fun h : c = b => hb (h ▸ hcA)) hEq
        have hstep : (L₁.1.deleteEdges {s(x, flip x b)}).Adj (symmDiff u y) (symmDiff v y) :=
          ⟨hadj_shift, fun hm => hne_xb hm.1⟩
        exact hstep.reachable.trans (ih fun u' v' h' => hw u' v' (List.mem_cons_of_mem _ h'))
    exact hmap_walk pw hpw_sub
  rw [hxby_eq] at hQA_reach
  have hmid_fib : symmDiff ((flip x a) ∩ A) y ∩ A = (flip x a) ∩ A := by
    ext c
    simp only [Finset.mem_inter, Finset.mem_symmDiff]
    by_cases hcA : c ∈ A
    · have hcy : c ∉ y := fun h => hy c h hcA
      simp [hcA, hcy]
    · simp [hcA]
  have hxab_fib : (flip (flip x a) b) ∩ A = (flip x a) ∩ A := by
    ext c; by_cases hcb : c = b
    · subst hcb; simp [hb]
    · simp [mem_flip_of_ne _ hcb]
  have hcut1 : (L₁.1.deleteEdges {s(x, flip x b)}).Reachable (flip x a) (flip x b) :=
    (hfib_reach (flip x a) (symmDiff ((flip x a) ∩ A) y) rfl hmid_fib).trans hQA_reach.symm
  have hcut2 : (L₁.1.deleteEdges {s(x, flip x b)}).Reachable (flip (flip x a) b) (flip x b) :=
    (hfib_reach (flip (flip x a) b) (symmDiff ((flip x a) ∩ A) y) hxab_fib hmid_fib).trans hQA_reach.symm
  obtain ⟨T', hconn', hslide₂, hsa, hsb, hsother⟩ :=
    exchange_of_cut_and_split T₁ hconn₁ x hab
      (hlo₁.symm ▸ hf0₁) (hup₁.symm ▸ he1) (hup₁.symm ▸ hsplit)
      (hlo₁.symm ▸ hcut1) (hlo₁.symm ▸ hcut2)
  rw [hlo₁, hL₁_sig] at hsa hsb hsother
  exact ⟨T', hconn', hslide₁.trans hslide₂, hsa, hsb, hsother⟩

end SubcubeAndCut

end AlFranSimpsonTuffley
