-- sprint: S141
-- model: gpt-6.2-sol
-- Based on the prior factory formalization and enumeration for mo-420028.
import OMAStatements.S_mo_420028

open Set
open OMA.S_mo_420028

namespace OMA.Mo420028

abbrev Grid := Fin 3 → ℤ

def realGrid (c : Grid) : Space :=
  WithLp.toLp 2 (fun i => (c i : ℝ))

noncomputable def shift (c : Grid) : Placement :=
  IsometryEquiv.addRight (realGrid c)

def cell (c : Grid) : Set Space :=
  {x | ∀ k, x k ∈ Icc (c k : ℝ) (c k + 1)}

theorem shift_cell (t c : Grid) : shift t '' cell c = cell (t + c) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ k
    change y k + (t k : ℝ) ∈ Icc ((t k + c k : ℤ) : ℝ) (((t k + c k : ℤ) : ℝ) + 1)
    push_cast
    have hk := hy k
    constructor <;> linarith [hk.1, hk.2]
  · intro hx
    refine ⟨x - realGrid t, ?_, sub_add_cancel _ _⟩
    intro k
    change x k - (t k : ℝ) ∈ Icc (c k : ℝ) ((c k : ℝ) + 1)
    have hk := hx k
    change x k ∈ Icc ((t k + c k : ℤ) : ℝ) (((t k + c k : ℤ) : ℝ) + 1) at hk
    push_cast at hk
    constructor <;> linarith [hk.1, hk.2]

theorem cellClosed (c : Grid) : IsClosed (cell c) := by
  have heq : cell c = ⋂ k, (fun x : Space => x k) ⁻¹' Icc (c k : ℝ) (c k + 1) := by
    ext x
    simp only [cell, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
  rw [heq]
  exact isClosed_iInter (fun k => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ k))

theorem cellInterior (c : Grid) :
    interior (cell c) = {x | ∀ k, x k ∈ Ioo (c k : ℝ) (c k + 1)} := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  have hc : cell c = e ⁻¹' (univ.pi fun k => Icc (c k : ℝ) (c k + 1)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, cell, Set.mem_ofPred_eq]
    rfl
  rw [hc, ← e.preimage_interior, interior_pi_set Set.finite_univ]
  ext x
  simp [Set.mem_pi, interior_Icc, e]

theorem cellInteriorsDisjoint {c d : Grid} (hne : c ≠ d) :
    Disjoint (interior (cell c)) (interior (cell d)) := by
  rw [Set.disjoint_left, cellInterior, cellInterior]
  intro x hx hy
  apply hne
  funext k
  have h₁ : ⌊x k⌋ = c k := Int.floor_eq_iff.mpr ⟨(hx k).1.le, (hx k).2⟩
  have h₂ : ⌊x k⌋ = d k := Int.floor_eq_iff.mpr ⟨(hy k).1.le, (hy k).2⟩
  exact h₁.symm.trans h₂

theorem emptyInteriorUnion {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsClosed s) (hs' : interior s = ∅) (ht' : interior t = ∅) :
    interior (s ∪ t) = ∅ := by
  let u := interior (s ∪ t)
  have ho : IsOpen (u \ s) := isOpen_interior.sdiff hs
  have ht : u \ s ⊆ t := by
    intro x hx
    exact (interior_subset hx.1).resolve_left hx.2
  have h0 := ho.subset_interior_iff.mpr ht
  rw [ht'] at h0
  have h1 : u ⊆ s := by
    intro x hx
    by_contra hn
    exact h0 (show x ∈ u \ s from ⟨hx, hn⟩)
  have h2 := isOpen_interior.subset_interior_iff.mpr h1
  rwa [hs', subset_empty_iff] at h2

theorem emptyInteriorFinset {X I : Type*} [TopologicalSpace X] (s : Finset I)
    (f : I → Set X) (hc : ∀ i ∈ s, IsClosed (f i))
    (hi : ∀ i ∈ s, interior (f i) = ∅) :
    interior (⋃ i ∈ s, f i) = ∅ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact emptyInteriorUnion (hc a (Finset.mem_insert_self _ _))
      (hi a (Finset.mem_insert_self _ _))
      (ih (fun i h => hc i (Finset.mem_insert_of_mem h))
        (fun i h => hi i (Finset.mem_insert_of_mem h)))

def solid (cs : Finset Grid) : Set Space :=
  ⋃ c ∈ cs, cell c

theorem solidClosed (cs : Finset Grid) : IsClosed (solid cs) := by
  exact cs.finite_toSet.isClosed_biUnion fun _ _ => cellClosed _

theorem disjointSolids {cs ds : Finset Grid} (h : Disjoint cs ds) :
    Disjoint (interior (solid cs)) (interior (solid ds)) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
  have hdist : solid cs ∩ solid ds = ⋃ c ∈ cs, ⋃ d ∈ ds, (cell c ∩ cell d) := by
    ext x
    simp only [solid, Set.mem_inter_iff, Set.mem_iUnion]
    aesop
  rw [hdist]
  refine emptyInteriorFinset _ _ (fun c _ => ?_) (fun c hc => ?_)
  · exact ds.finite_toSet.isClosed_biUnion fun d _ => (cellClosed c).inter (cellClosed d)
  · refine emptyInteriorFinset _ _ (fun d _ => (cellClosed c).inter (cellClosed d))
      (fun d hd => ?_)
    rw [interior_inter, ← Set.disjoint_iff_inter_eq_empty]
    apply cellInteriorsDisjoint
    rintro rfl
    exact (Finset.disjoint_left.mp h hc hd)

theorem shift_solid (t : Grid) (cs : Finset Grid) :
    shift t '' solid cs = solid (cs.image (t + ·)) := by
  classical
  ext x
  simp only [solid, Set.image_iUnion, Set.mem_iUnion, shift_cell, Finset.mem_image]
  aesop

theorem tiles_of_grid_partition (cs : Finset Grid) (translations : Set Grid)
    (cover : ∀ k, ∃ t ∈ translations, ∃ c ∈ cs, t + c = k)
    (apart : ∀ t ∈ translations, ∀ u ∈ translations, t ≠ u →
      ∀ c ∈ cs, ∀ d ∈ cs, t + c ≠ u + d) :
    TilesSpace (solid cs) := by
  classical
  refine ⟨(fun t => shift t '' solid cs) '' translations, ?_, ?_, ?_⟩
  · rintro a ⟨t, _, rfl⟩
    exact ⟨shift t, rfl⟩
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨t, ht, c, hc, heq⟩ := cover (fun k => ⌊x k⌋)
    refine Set.mem_iUnion.mpr ⟨shift t '' solid cs, Set.mem_iUnion.mpr ⟨⟨t, ht, rfl⟩, ?_⟩⟩
    rw [shift_solid]
    refine Set.mem_iUnion.mpr ⟨t + c, Set.mem_iUnion.mpr ⟨Finset.mem_image_of_mem _ hc, ?_⟩⟩
    rw [heq]
    intro k
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  · rintro a ⟨t, ht, rfl⟩ b ⟨u, hu, rfl⟩ hab
    change Disjoint (interior (shift t '' solid cs)) (interior (shift u '' solid cs))
    rw [shift_solid, shift_solid]
    apply disjointSolids
    rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hk'
    exact apart t ht u hu (fun h => hab (congrArg (fun v => shift v '' solid cs) h))
      c hc d hd heq.symm

theorem tiles_of_residues {A : Type*} [AddGroup A] (cs : Finset Grid)
    (period : Grid →+ A)
    (complete : ∀ a, ∃! c, c ∈ cs ∧ period c = a) :
    TilesSpace (solid cs) := by
  refine tiles_of_grid_partition cs (period ⁻¹' {0}) ?_ ?_
  · intro k
    obtain ⟨c, ⟨hc, residue⟩, _⟩ := complete (period k)
    refine ⟨k - c, ?_, c, hc, sub_add_cancel _ _⟩
    change period (k - c) = 0
    rw [map_sub, residue, sub_self]
  · intro t ht u hu htu c hc d hd heq
    change period t = 0 at ht
    change period u = 0 at hu
    have hr := congrArg period heq
    rw [map_add, map_add, ht, hu, zero_add, zero_add] at hr
    obtain ⟨e, _, he⟩ := complete (period d)
    have hcd : c = d := (he c ⟨hc, hr⟩).trans (he d ⟨hd, rfl⟩).symm
    subst d
    exact htu (add_right_cancel heq)

def flipCoord (s : Bool) (x : ℝ) : ℝ :=
  if s then 1 - x else x

@[simp] theorem flipCoord_flipCoord (s : Bool) (x : ℝ) :
    flipCoord s (flipCoord s x) = x := by
  cases s <;> simp [flipCoord]

theorem flipCoord_mem (s : Bool) (x : ℝ) :
    flipCoord s x ∈ Icc (0 : ℝ) 1 ↔ x ∈ Icc (0 : ℝ) 1 := by
  cases s
  · rfl
  · change (0 ≤ 1 - x ∧ 1 - x ≤ 1) ↔ (0 ≤ x ∧ x ≤ 1)
    constructor <;> rintro ⟨hl, hh⟩ <;> constructor <;> linarith

noncomputable def orient (e : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Placement where
  toEquiv := {
    toFun := fun x => WithLp.toLp 2 (fun k => flipCoord (s k) (x (e k)))
    invFun := fun x => WithLp.toLp 2 (fun k => flipCoord (s (e.symm k)) (x (e.symm k)))
    left_inv := by
      intro x
      ext k
      change flipCoord (s (e.symm k)) (flipCoord (s (e.symm k)) (x (e (e.symm k)))) = x k
      simp
    right_inv := by
      intro x
      ext k
      change flipCoord (s k) (flipCoord (s (e.symm (e k))) (x (e.symm (e k)))) = x k
      simp }
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y => ?_
    change dist (WithLp.toLp 2 (fun k => flipCoord (s k) (x (e k))) : Space)
      (WithLp.toLp 2 (fun k => flipCoord (s k) (y (e k))) : Space) = dist x y
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    calc
      _ = ∑ k, dist (x (e k)) (y (e k)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro k _
        change dist (flipCoord (s k) (x (e k))) (flipCoord (s k) (y (e k))) ^ 2 =
          dist (x (e k)) (y (e k)) ^ 2
        cases hk : s k
        · rfl
        · rw [Real.dist_eq, Real.dist_eq]
          change |(1 - x (e k)) - (1 - y (e k))| ^ 2 = |x (e k) - y (e k)| ^ 2
          rw [show (1 - x (e k)) - (1 - y (e k)) = -(x (e k) - y (e k)) by ring, abs_neg]
      _ = _ := Equiv.sum_comp e (fun k => dist (x k) (y k) ^ 2)

noncomputable def frame (c : Grid) (e : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Placement :=
  (orient e s).trans (shift c)

theorem frame_apply (c : Grid) (e : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (x : Space) (k : Fin 3) : frame c e s x k = flipCoord (s k) (x (e k)) + (c k : ℝ) :=
  rfl

theorem frame_mem (c : Grid) (e : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (x : Space) : frame c e s x ∈ cell c ↔ x ∈ unitCube := by
  constructor
  · intro hx i
    have hi := hx (e.symm i)
    rw [frame_apply, e.apply_symm_apply] at hi
    apply (flipCoord_mem _ _).mp
    constructor <;> linarith [hi.1, hi.2]
  · intro hx i
    have hi := (flipCoord_mem (s i) _).mpr (hx (e i))
    change frame c e s x i ∈ Icc (c i : ℝ) ((c i : ℝ) + 1)
    rw [frame_apply]
    constructor <;> linarith [hi.1, hi.2]

theorem frame_cube (c : Grid) (e : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    frame c e s '' unitCube = cell c := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (frame_mem _ _ _ _).mpr hy
  · intro hx
    let y := (frame c e s).symm x
    have hy : frame c e s y = x := (frame c e s).apply_symm_apply x
    exact ⟨y, (frame_mem _ _ _ _).mp (hy.symm ▸ hx), hy⟩

def gridFace (c : Grid) (k : Fin 3) (side : Bool) : Set Space :=
  {x ∈ cell c | x k = (c k : ℝ) + sideCoordinate side}

theorem frame_face (c : Grid) (e : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (k : Fin 3) (side : Bool) :
    frame c e s '' unitSquare (e k) (if s k then !side else side) = gridFace c k side := by
  ext x
  obtain ⟨y, rfl⟩ := (frame c e s).surjective x
  have hy : frame c e s y ∈ frame c e s '' unitSquare (e k)
      (if s k then !side else side) ↔ y ∈ unitSquare (e k) (if s k then !side else side) := by
    constructor
    · rintro ⟨z, hz, heq⟩
      have h := (frame c e s).injective heq
      rwa [h] at hz
    · intro hy
      exact ⟨y, hy, rfl⟩
  rw [hy]
  change (y ∈ unitCube ∧ y (e k) = sideCoordinate (if s k then !side else side)) ↔
    (frame c e s y ∈ cell c ∧ frame c e s y k = (c k : ℝ) + sideCoordinate side)
  rw [frame_mem, frame_apply]
  refine and_congr_right (fun _ => ?_)
  cases s k <;> cases side <;> simp [flipCoord, sideCoordinate] <;> constructor <;> intro h <;> linarith

def step (k : Fin 3) : Grid :=
  fun i => if i = k then 1 else 0

theorem intersect_next (c : Grid) (k : Fin 3) :
    cell c ∩ cell (c + step k) = gridFace c k true ∧
    cell c ∩ cell (c + step k) = gridFace (c + step k) k false := by
  have hstep : step k k = 1 := by simp [step]
  have hc : ∀ x : Space, x ∈ cell c → (x ∈ cell (c + step k) ↔ x k = (c k : ℝ) + 1) := by
    intro x hx
    constructor
    · intro hy
      have hyk := (hy k).1
      change (((c k + step k k : ℤ) : ℝ)) ≤ x k at hyk
      simp [step] at hyk
      exact le_antisymm (hx k).2 hyk
    · intro h i
      by_cases hi : i = k
      · subst i
        change x k ∈ Icc ((c k + step k k : ℤ) : ℝ) (((c k + step k k : ℤ) : ℝ) + 1)
        simp only [hstep, Int.cast_add, Int.cast_one, h, Set.mem_Icc]
        constructor <;> linarith
      · change x i ∈ Icc ((c i + step k i : ℤ) : ℝ) (((c i + step k i : ℤ) : ℝ) + 1)
        simpa [step, hi] using hx i
  have hd : ∀ x : Space, x ∈ cell (c + step k) → (x ∈ cell c ↔ x k = (c k : ℝ) + 1) := by
    intro x hy
    refine ⟨fun hx => (hc x hx).mp hy, ?_⟩
    intro h i
    by_cases hi : i = k
    · subst i
      rw [h]
      constructor <;> linarith
    · have hyi := hy i
      change x i ∈ Icc ((c i + step k i : ℤ) : ℝ) (((c i + step k i : ℤ) : ℝ) + 1) at hyi
      simpa [step, hi] using hyi
  constructor
  · ext x
    change (x ∈ cell c ∧ x ∈ cell (c + step k)) ↔ (x ∈ cell c ∧ x k = (c k : ℝ) + 1)
    exact and_congr_right (hc x)
  · ext x
    change (x ∈ cell c ∧ x ∈ cell (c + step k)) ↔
      (x ∈ cell (c + step k) ∧ x k = ((c k + step k k : ℤ) : ℝ) + 0)
    simp only [hstep, Int.cast_add, Int.cast_one, add_zero]
    rw [and_comm (a := x ∈ cell c)]
    exact and_congr_right (hd x)

theorem share_next (c : Grid) (k : Fin 3) (e f : Equiv.Perm (Fin 3)) (s t : Fin 3 → Bool) :
    ShareSquare (frame c e s) (frame (c + step k) f t) := by
  refine ⟨e k, f k, (if s k then !true else true), (if t k then !false else false), ?_, ?_⟩
  · rw [frame_cube, frame_cube, frame_face]
    exact (intersect_next c k).1
  · rw [frame_cube, frame_cube, frame_face]
    exact (intersect_next c k).2

theorem share_symm {p q : Placement} (h : ShareSquare p q) : ShareSquare q p := by
  obtain ⟨i, j, s, t, hp, hq⟩ := h
  exact ⟨j, i, t, s, (inter_comm _ _).trans hq, (inter_comm _ _).trans hp⟩

def netAdjacent (corner : Fin 261 → Facet → Grid) (i j : Fin 261) : Prop :=
  i ≠ j ∧ ∃ a b k, corner j b = corner i a + step k ∨ corner i a = corner j b + step k

theorem tiles_of_bijective_residues {I A : Type*} [Fintype I] [AddGroup A]
    (period : Grid →+ A) (corner : I → Grid)
    (residues : Function.Bijective (fun i => period (corner i))) :
    TilesSpace (⋃ i, cell (corner i)) := by
  classical
  let cs : Finset Grid := (Finset.univ : Finset I).image corner
  have hcs : (⋃ i, cell (corner i)) = solid cs := by
    ext x
    simp only [Set.mem_iUnion, solid, cs, Finset.mem_image, Finset.mem_univ, true_and]
    aesop
  rw [hcs]
  refine tiles_of_residues cs period fun a => ?_
  obtain ⟨i, hi⟩ := residues.2 a
  have hmem : corner i ∈ cs := Finset.mem_image_of_mem corner (Finset.mem_univ i)
  refine ⟨corner i, ⟨hmem, hi⟩, ?_⟩
  rintro d ⟨hd, hd'⟩
  obtain ⟨j, _, h⟩ := Finset.mem_image.mp hd
  subst d
  have h' : j = i := residues.1 (hd'.trans hi.symm)
  rw [h']

theorem result_of_grid_frames {A : Type*} [AddGroup A] (period : Grid →+ A)
    (corner : Fin 261 → Facet → Grid)
    (axis : Fin 261 → Facet → Equiv.Perm (Fin 3)) (sign : Fin 261 → Facet → Fin 3 → Bool)
    (residues : Function.Bijective (fun ia : Fin 261 × Facet => period (corner ia.1 ia.2)))
    (hinges : ∀ i a b, Relation.ReflTransGen
      (hinge (fun a => frame (corner i a) (axis i a) (sign i a))) a b)
    (classes : ∀ q, IsUnfolding q → ∃! i : Fin 261, ∃ move : Placement,
      unfoldingSolid (fun a => frame (corner i a) (axis i a) (sign i a)) = move '' unfoldingSolid q)
    (connected : ∀ i j, Relation.ReflTransGen (netAdjacent corner) i j) :
    ∃ p : Fin 261 → Facet → Placement,
      (∀ i, IsUnfolding (p i)) ∧
      (∀ q : Facet → Placement, IsUnfolding q →
        ∃! i : Fin 261, ∃ move : Placement, unfoldingSolid (p i) = move '' unfoldingSolid q) ∧
      (∀ (i j : Fin 261) (a b : Facet), i ≠ j →
        Disjoint (interior (p i a '' unitCube)) (interior (p j b '' unitCube))) ∧
      (∀ i j, Relation.ReflTransGen (gluingAdjacent p) i j) ∧
      TilesSpace (⋃ i, unfoldingSolid (p i)) := by
  classical
  let p := fun i a => frame (corner i a) (axis i a) (sign i a)
  have hc (i : Fin 261) (a : Facet) : p i a '' unitCube = cell (corner i a) :=
    frame_cube _ _ _
  have hn {i j : Fin 261} {a b : Facet} (hn : (i, a) ≠ (j, b)) :
      Disjoint (interior (p i a '' unitCube)) (interior (p j b '' unitCube)) := by
    rw [hc, hc]
    exact cellInteriorsDisjoint (fun h => hn (residues.1 (congrArg period h)))
  refine ⟨p, fun i => ⟨?_, hinges i⟩, classes, ?_, ?_, ?_⟩
  · intro a b hab
    exact hn (fun h => hab (congrArg Prod.snd h))
  · intro i j a b hij
    exact hn (fun h => hij (congrArg Prod.fst h))
  · have adj (i j) (h : netAdjacent corner i j) : gluingAdjacent p i j := by
      obtain ⟨hij, a, b, k, hk | hk⟩ := h
      · refine ⟨hij, a, b, ?_⟩
        change ShareSquare (frame (corner i a) (axis i a) (sign i a))
          (frame (corner j b) (axis j b) (sign j b))
        rw [hk]
        exact share_next _ _ _ _ _ _
      · refine ⟨hij, a, b, share_symm ?_⟩
        change ShareSquare (frame (corner j b) (axis j b) (sign j b))
          (frame (corner i a) (axis i a) (sign i a))
        rw [hk]
        exact share_next _ _ _ _ _ _
    intro i j
    induction connected i j with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (adj _ _ h)
  · have hcs : (⋃ i, unfoldingSolid (p i)) =
        ⋃ ia : Fin 261 × Facet, cell (corner ia.1 ia.2) := by
      ext x
      simp only [unfoldingSolid, Set.mem_iUnion, hc, Prod.exists]
    rw [hcs]
    exact tiles_of_bijective_residues period (fun ia : Fin 261 × Facet => corner ia.1 ia.2) residues

inductive WalkLength {I : Type*} (r : I → I → Prop) (root : I) : Nat → I → Prop
  | zero : WalkLength r root 0 root
  | tail {n i j} : WalkLength r root n i → r i j → WalkLength r root (n + 1) j

theorem lift_reachable {I T : Type*} {r : I → I → Prop} {edge : I → I → T → T → Prop}
    (root : I) (initial : T) (reachable : ∀ i, Relation.ReflTransGen r root i)
    (liftEdge : ∀ {i j}, r i j → ∀ t, ∃ u, edge i j t u) :
    ∃ assign : I → T, ∀ i,
      Relation.ReflTransGen (fun j k => edge j k (assign j) (assign k)) root i := by
  classical
  have walks (i : I) : ∃ n, WalkLength r root n i := by
    induction reachable i with
    | refl => exact ⟨0, .zero⟩
    | tail _ h ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, hn.tail h⟩
  let depth (i : I) : Nat := Nat.find (walks i)
  have closer (i : I) (hi : i ≠ root) : ∃ j, depth j < depth i ∧ r j i := by
    have path : WalkLength r root (depth i) i := Nat.find_spec (walks i)
    cases heq : depth i with
    | zero =>
      rw [heq] at path
      cases path
      exact (hi rfl).elim
    | succ n =>
      rw [heq] at path
      cases path with
      | @tail _ j _ hwalk hrel =>
        exact ⟨j, Nat.lt_succ_of_le (Nat.find_min' (walks j) hwalk), hrel⟩
  let parent (i : I) (hi : i ≠ root) : I := Classical.choose (closer i hi)
  have parentSpec (i : I) (hi : i ≠ root) : depth (parent i hi) < depth i ∧ r (parent i hi) i :=
    Classical.choose_spec (closer i hi)
  let child (i : I) (hi : i ≠ root) (t : T) : T :=
    Classical.choose (liftEdge (parentSpec i hi).2 t)
  let build (i : I) (prev : ∀ j, (measure depth).rel j i → T) : T :=
    if hi : i = root then initial else
      child i hi (prev (parent i hi) (parentSpec i hi).1)
  let wf := (measure depth).wf
  let assign (i : I) : T := wf.fix (C := fun _ => T) build i
  have assigned (i : I) (hi : i ≠ root) :
      assign i = child i hi (assign (parent i hi)) := by
    change wf.fix (C := fun _ => T) build i = _
    rw [WellFounded.fix_eq]
    simp only [build, dif_neg hi]
    rfl
  refine ⟨assign, ?_⟩
  have h (n : Nat) : ∀ i, depth i = n →
      Relation.ReflTransGen (fun j k => edge j k (assign j) (assign k)) root i := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hn
      by_cases hi : i = root
      · subst i
        exact .refl
      · have hp := parentSpec i hi
        have hprev := ih (depth (parent i hi)) (hn ▸ hp.1) (parent i hi) rfl
        apply hprev.tail
        rw [assigned i hi]
        exact Classical.choose_spec (liftEdge hp.2 (assign (parent i hi)))
  intro i
  exact h (depth i) i rfl

def quotientAdjacent {A : Type*} [AddGroup A] (period : Grid →+ A)
    (corner : Fin 261 → Facet → Grid) (i j : Fin 261) : Prop :=
  i ≠ j ∧ ∃ a b k,
    period (corner j b) = period (corner i a + step k) ∨
    period (corner i a) = period (corner j b + step k)

def offsetAdjacent {A : Type*} [AddGroup A] (period : Grid →+ A)
    (corner : Fin 261 → Facet → Grid) (i j : Fin 261)
    (t u : {c : Grid // period c = 0}) : Prop :=
  i ≠ j ∧ ∃ a b k, (u : Grid) + corner j b = ((t : Grid) + corner i a) + step k ∨
    (t : Grid) + corner i a = ((u : Grid) + corner j b) + step k

theorem lift_edge {A : Type*} [AddGroup A] (period : Grid →+ A)
    (corner : Fin 261 → Facet → Grid) {i j : Fin 261}
    (h : quotientAdjacent period corner i j) (t : {c : Grid // period c = 0}) :
    ∃ u, offsetAdjacent period corner i j t u := by
  obtain ⟨hij, a, b, k, hk | hk⟩ := h
  · have hu : period ((t : Grid) + (corner i a + step k - corner j b)) = 0 := by
      rw [map_add, t.property, map_sub, hk, sub_self, zero_add]
    refine ⟨⟨_, hu⟩, hij, a, b, k, Or.inl ?_⟩
    dsimp
    abel
  · have hu : period ((t : Grid) + (corner i a - (corner j b + step k))) = 0 := by
      rw [map_add, t.property, map_sub, hk, sub_self, zero_add]
    refine ⟨⟨_, hu⟩, hij, a, b, k, Or.inr ?_⟩
    dsimp
    abel

theorem net_adjacent_symm {corner : Fin 261 → Facet → Grid} {i j : Fin 261}
    (h : netAdjacent corner i j) : netAdjacent corner j i := by
  obtain ⟨hij, a, b, k, hk⟩ := h
  exact ⟨hij.symm, b, a, k, hk.symm⟩

theorem frame_translate (t c : Grid) (e : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    frame (t + c) e s = (frame c e s).trans (shift t) := by
  ext x k
  rw [IsometryEquiv.trans_apply]
  change flipCoord (s k) (x (e k)) + ((t k + c k : ℤ) : ℝ) =
    flipCoord (s k) (x (e k)) + (c k : ℝ) + (t k : ℝ)
  push_cast
  ring

theorem solid_translate (corner : Facet → Grid) (axis : Facet → Equiv.Perm (Fin 3))
    (sign : Facet → Fin 3 → Bool) (t : Grid) :
    unfoldingSolid (fun a => frame (t + corner a) (axis a) (sign a)) =
      shift t '' unfoldingSolid (fun a => frame (corner a) (axis a) (sign a)) := by
  simp only [unfoldingSolid, frame_translate, Set.image_iUnion, Set.image_image]
  rfl

theorem result_of_quotient_frames {A : Type*} [AddGroup A] (period : Grid →+ A)
    (corner : Fin 261 → Facet → Grid)
    (axis : Fin 261 → Facet → Equiv.Perm (Fin 3)) (sign : Fin 261 → Facet → Fin 3 → Bool)
    (residues : Function.Bijective (fun ia : Fin 261 × Facet => period (corner ia.1 ia.2)))
    (hinges : ∀ i a b, Relation.ReflTransGen
      (hinge (fun a => frame (corner i a) (axis i a) (sign i a))) a b)
    (classes : ∀ q, IsUnfolding q → ∃! i : Fin 261, ∃ move : Placement,
      unfoldingSolid (fun a => frame (corner i a) (axis i a) (sign i a)) = move '' unfoldingSolid q)
    (connected : ∀ i, Relation.ReflTransGen (quotientAdjacent period corner) 0 i) :
    ∃ p : Fin 261 → Facet → Placement,
      (∀ i, IsUnfolding (p i)) ∧
      (∀ q : Facet → Placement, IsUnfolding q →
        ∃! i : Fin 261, ∃ move : Placement, unfoldingSolid (p i) = move '' unfoldingSolid q) ∧
      (∀ (i j : Fin 261) (a b : Facet), i ≠ j →
        Disjoint (interior (p i a '' unitCube)) (interior (p j b '' unitCube))) ∧
      (∀ i j, Relation.ReflTransGen (gluingAdjacent p) i j) ∧
      TilesSpace (⋃ i, unfoldingSolid (p i)) := by
  obtain ⟨offset, paths⟩ := lift_reachable (edge := offsetAdjacent period corner)
    0 ⟨0, map_zero period⟩ connected (lift_edge period corner)
  let c (i : Fin 261) (a : Facet) : Grid := (offset i : Grid) + corner i a
  apply result_of_grid_frames period c axis sign
  · convert residues using 1
    ext ia
    simp only [c, map_add, (offset ia.1).property, zero_add]
  · intro i a b
    induction hinges i a b with
    | refl => exact .refl
    | tail _ h ih =>
      apply ih.tail
      refine ⟨h.1, ?_⟩
      intro x hx
      simp only [c, frame_translate, IsometryEquiv.trans_apply, h.2 x hx]
  · intro q hq
    have equiv (i : Fin 261) :
        (∃ move : Placement, unfoldingSolid (fun a => frame (corner i a) (axis i a) (sign i a)) =
          move '' unfoldingSolid q) ↔
        (∃ move : Placement, unfoldingSolid (fun a => frame (c i a) (axis i a) (sign i a)) =
          move '' unfoldingSolid q) := by
      rw [show (fun a => frame (c i a) (axis i a) (sign i a)) =
        (fun a => frame ((offset i : Grid) + corner i a) (axis i a) (sign i a)) from rfl,
        solid_translate]
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨m.trans (shift (offset i)), ?_⟩
        rw [hm, Set.image_image]
        rfl
      · rintro ⟨m, hm⟩
        refine ⟨m.trans (shift (offset i)).symm, ?_⟩
        have heq := congrArg (fun s : Set Space => (shift (offset i)).symm '' s) hm
        change _ = (fun x => (shift (offset i)).symm (m x)) '' unfoldingSolid q
        simpa [Set.image_image, Function.comp_def] using heq
    obtain ⟨i, hi, huniq⟩ := classes q hq
    exact ⟨i, (equiv i).mp hi, fun j hj => huniq j ((equiv j).mpr hj)⟩
  · have hto (i : Fin 261) : Relation.ReflTransGen (netAdjacent c) 0 i := paths i
    have hfrom (i : Fin 261) : Relation.ReflTransGen (netAdjacent c) i 0 := by
      induction hto i with
      | refl => exact .refl
      | tail _ h ih => exact (Relation.ReflTransGen.single (net_adjacent_symm h)).trans ih
    intro i j
    exact (hfrom i).trans (hto j)

def gridAdjacent (c d : Grid) : Prop :=
  ∃ k : Fin 3, d = c + step k ∨ c = d + step k

theorem grid_path_along (x : Grid) (k : Fin 3) (z : ℤ) :
    Relation.ReflTransGen gridAdjacent x (x + z • step k) := by
  have pos (n : ℕ) : Relation.ReflTransGen gridAdjacent x (x + (n : ℤ) • step k) := by
    induction n with
    | zero => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen gridAdjacent x x)
    | succ n ih =>
      refine ih.tail ⟨k, Or.inl ?_⟩
      rw [Nat.cast_succ, add_zsmul, one_zsmul, add_assoc]
  have neg (n : ℕ) : Relation.ReflTransGen gridAdjacent x (x + (-(n : ℤ)) • step k) := by
    induction n with
    | zero => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen gridAdjacent x x)
    | succ n ih =>
      refine ih.tail ⟨k, Or.inr ?_⟩
      rw [Nat.cast_succ, neg_add, add_zsmul, neg_one_zsmul]
      abel
  cases z with
  | ofNat n => exact pos n
  | negSucc n => simpa [Int.negSucc_eq] using neg (n + 1)

theorem grid_path (x y : Grid) : Relation.ReflTransGen gridAdjacent x y := by
  let c₁ := x + (y 0 - x 0) • step 0
  let c₂ := c₁ + (y 1 - x 1) • step 1
  let c₃ := c₂ + (y 2 - x 2) • step 2
  have h : c₃ = y := by
    funext j
    fin_cases j <;> simp [c₃, c₂, c₁, step, Pi.add_apply]
  rw [← h]
  exact ((grid_path_along x 0 _).trans (grid_path_along c₁ 1 _)).trans (grid_path_along c₂ 2 _)

theorem quotient_connected {A : Type*} [AddGroup A] (period : Grid →+ A)
    (corner : Fin 261 → Facet → Grid)
    (residues : Function.Bijective (fun ia : Fin 261 × Facet => period (corner ia.1 ia.2))) :
    ∀ i, Relation.ReflTransGen (quotientAdjacent period corner) 0 i := by
  let rep (x : Grid) : Fin 261 × Facet := Classical.choose (residues.2 (period x))
  have spec (x : Grid) : period (corner (rep x).1 (rep x).2) = period x :=
    Classical.choose_spec (residues.2 (period x))
  have fixed (i : Fin 261) (a : Facet) : rep (corner i a) = (i, a) :=
    residues.1 (spec (corner i a))
  have walk (x y : Grid) :
      Relation.ReflTransGen (quotientAdjacent period corner) (rep x).1 (rep y).1 := by
    induction grid_path x y with
    | refl => exact .refl
    | @tail u v _ hstep ih =>
      by_cases hn : (rep u).1 = (rep v).1
      · rwa [← hn]
      · obtain ⟨k, hk | hk⟩ := hstep
        · apply ih.tail
          refine ⟨hn, (rep u).2, (rep v).2, k, Or.inl ?_⟩
          rw [map_add, spec, spec, ← map_add, hk]
        · apply ih.tail
          refine ⟨hn, (rep u).2, (rep v).2, k, Or.inr ?_⟩
          rw [map_add, spec, spec, ← map_add, hk]
  intro i
  simpa only [fixed] using walk (corner 0 (0, false)) (corner i (0, false))

def cylinder : Grid →+ (ZMod 4 × ZMod 3 × ZMod 174) where
  toFun c := ((c 0 : ZMod 4), (c 1 : ZMod 3), (c 2 : ZMod 174))
  map_zero' := by simp
  map_add' c d := by simp [Pi.add_apply, Prod.mk_add_mk]

theorem distance_sq (x y : Space) :
    dist x y ^ 2 = ∑ i, (x i - y i) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt]
  · simp [Real.dist_eq]
  · positivity

noncomputable abbrev unitVector (j : Fin 3) : Space := PiLp.single 2 j 1

theorem distance_sq_neighbor (x v : Space) (j : Fin 3) :
    dist x (v + unitVector j) ^ 2 = dist x v ^ 2 - 2 * (x j - v j) + 1 := by
  rw [distance_sq, distance_sq]
  have hm : j ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ j
  have he : ∑ i ∈ Finset.univ.erase j, (x i - (v + unitVector j) i) ^ 2 =
      ∑ i ∈ Finset.univ.erase j, (x i - v i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne := Finset.ne_of_mem_erase hi
    simp [PiLp.add_apply, hne]
  rw [← Finset.sum_erase_add _ (fun i => (x i - (v + unitVector j) i) ^ 2) hm,
      ← Finset.sum_erase_add _ (fun i => (x i - v i) ^ 2) hm, he]
  simp [PiLp.add_apply]
  ring

theorem fixed_vertex_coordinate (g : Placement) (x v : Space) (j : Fin 3)
    (hv : g v = v) (hj : g (v + unitVector j) = v + unitVector j) :
    g x j = x j := by
  have h₀ : dist (g x) v ^ 2 = dist x v ^ 2 := by
    rw [← hv, g.dist_eq, hv]
  have h₁ : dist (g x) (v + unitVector j) ^ 2 = dist x (v + unitVector j) ^ 2 := by
    have h := g.dist_eq x (v + unitVector j)
    rw [hj] at h
    rw [h]
  rw [distance_sq_neighbor, distance_sq_neighbor, h₀] at h₁
  linarith

theorem fixed_vertex_basis (g : Placement) (v : Space) (hv : g v = v)
    (h : ∀ j, g (v + unitVector j) = v + unitVector j) :
    g = IsometryEquiv.refl Space := by
  apply IsometryEquiv.ext
  intro x
  exact PiLp.ext (fun j => fixed_vertex_coordinate g x v j hv (h j))

noncomputable def faceMirror (k : Fin 3) (side : Bool) : Placement :=
  frame (fun i => if i = k then (if side then 1 else -1) else 0)
    (Equiv.refl _) (fun i => decide (i = k))

theorem faceMirror_apply (k : Fin 3) (s : Bool) (x : Space) (i : Fin 3) :
    faceMirror k s x i = if i = k then 2 * sideCoordinate s - x i else x i := by
  rw [faceMirror, frame_apply]
  by_cases h : i = k
  · cases s <;> simp [h, flipCoord, sideCoordinate] <;> ring
  · simp [h, flipCoord]

theorem faceMirror_fixed {k : Fin 3} {s : Bool} {x : Space}
    (h : x k = sideCoordinate s) : faceMirror k s x = x := by
  apply PiLp.ext
  intro i
  rw [faceMirror_apply]
  by_cases hi : i = k
  · subst i
    rw [if_pos rfl, h]
    ring
  · exact if_neg hi

theorem side_mem (s : Bool) : sideCoordinate s ∈ Icc (0 : ℝ) 1 := by
  cases s <;> simp [sideCoordinate]

theorem face_base (k : Fin 3) (s : Bool) :
    PiLp.single 2 k (sideCoordinate s) ∈ unitSquare k s := by
  refine ⟨?_, ?_⟩
  · intro j
    rw [PiLp.single_apply]
    split
    · exact side_mem s
    · simp
  · simp

theorem face_neighbor (k j : Fin 3) (s : Bool) (hne : j ≠ k) :
    PiLp.single 2 k (sideCoordinate s) + unitVector j ∈ unitSquare k s := by
  refine ⟨?_, ?_⟩
  · intro i
    rw [PiLp.add_apply, PiLp.single_apply, PiLp.single_apply]
    by_cases h₁ : i = k
    · subst i
      simpa [hne.symm] using side_mem s
    · by_cases h₂ : i = j <;> simp [h₁, h₂, hne]
  · simp [PiLp.add_apply, hne.symm]

theorem isometry_fixed_square (g : Placement) (k : Fin 3) (s : Bool)
    (fixes : ∀ x ∈ unitSquare k s, g x = x) :
    g = IsometryEquiv.refl Space ∨ g = faceMirror k s := by
  let v : Space := PiLp.single 2 k (sideCoordinate s)
  let u := v + unitVector k
  have hv : g v = v := fixes v (face_base k s)
  have tangent (x : Space) (j : Fin 3) (hj : j ≠ k) : g x j = x j :=
    fixed_vertex_coordinate g x v j hv (fixes _ (face_neighbor k j s hj))
  have h₀ : v k = sideCoordinate s := by simp [v]
  have h₁ : u k = v k + 1 := by simp [u, PiLp.add_apply]
  have h₂ (j : Fin 3) (hj : j ≠ k) : u j = v j := by
    simp [u, PiLp.add_apply, hj]
  have hd : dist (g u) v ^ 2 = dist u v ^ 2 := by
    have h := g.dist_eq u v
    rw [hv] at h
    rw [h]
  rw [distance_sq, distance_sq,
    Finset.sum_eq_single k (fun j _ hj => by rw [tangent u j hj, h₂ j hj, sub_self]; norm_num)
      (by simp),
    Finset.sum_eq_single k (fun j _ hj => by rw [h₂ j hj, sub_self]; norm_num) (by simp)] at hd
  have hcases : g u k = v k + 1 ∨ g u k = v k - 1 := by
    have hm : (g u k - v k - 1) * (g u k - v k + 1) = 0 := by
      rw [h₁] at hd
      nlinarith
    rcases mul_eq_zero.mp hm with hm | hm
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hcases with hk | hk
  · left
    apply fixed_vertex_basis g v hv
    intro j
    by_cases hj : j = k
    · subst j
      apply PiLp.ext
      intro i
      by_cases hi : i = k
      · subst i
        exact hk.trans h₁.symm
      · exact tangent u i hi
    · exact fixes _ (face_neighbor k j s hj)
  · right
    have hu : g u = faceMirror k s u := by
      apply PiLp.ext
      intro i
      rw [faceMirror_apply]
      by_cases hi : i = k
      · subst i
        rw [if_pos rfl, hk, h₁, h₀]
        ring
      · rw [if_neg hi]
        exact tangent u i hi
    have evidence : g.trans (faceMirror k s).symm = IsometryEquiv.refl Space := by
      apply fixed_vertex_basis _ v
      · rw [IsometryEquiv.trans_apply, hv]
        apply (faceMirror k s).injective
        rw [IsometryEquiv.apply_symm_apply, faceMirror_fixed h₀]
      · intro j
        rw [IsometryEquiv.trans_apply]
        by_cases hj : j = k
        · subst j
          change (faceMirror k s).symm (g u) = u
          rw [hu, IsometryEquiv.symm_apply_apply]
        · have hf := face_neighbor k j s hj
          rw [fixes _ hf]
          apply (faceMirror k s).injective
          rw [IsometryEquiv.apply_symm_apply, faceMirror_fixed hf.2]
    apply IsometryEquiv.ext
    intro x
    apply (faceMirror k s).symm.injective
    have he := congrArg (fun p : Placement => p x) evidence
    rw [IsometryEquiv.symm_apply_apply]
    exact he

def swapOnComplements (a b : Fin 4) :
    {j : Fin 4 // j ≠ a} ≃ {j : Fin 4 // j ≠ b} where
  toFun j := ⟨Equiv.swap a b j, by
    intro h
    exact j.property ((Equiv.swap a b).injective (h.trans (Equiv.swap_apply_left a b).symm))⟩
  invFun j := ⟨(Equiv.swap a b).symm j, by
    intro h
    apply j.property
    have hc := congrArg (Equiv.swap a b) h
    simpa only [Equiv.apply_symm_apply, Equiv.swap_apply_left] using hc⟩
  left_inv j := Subtype.ext ((Equiv.swap a b).symm_apply_apply j)
  right_inv j := Subtype.ext ((Equiv.swap a b).apply_symm_apply j)

def ridgeIndex (a b : Fin 4) (_h : b ≠ a) : Fin 3 :=
  if a.succAbove 0 = b then 0 else if a.succAbove 1 = b then 1 else 2

theorem ridgeIndex_spec (a b : Fin 4) (h : b ≠ a) :
    a.succAbove (ridgeIndex a b h) = b := by
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq h
  unfold ridgeIndex
  split
  · assumption
  · split
    · assumption
    · fin_cases j <;> simp_all

def deletionEquiv (a : Fin 4) : Fin 3 ≃ {b : Fin 4 // b ≠ a} where
  toFun j := ⟨a.succAbove j, Fin.succAbove_ne a j⟩
  invFun b := ridgeIndex a b b.property
  left_inv _ := Fin.succAbove_right_injective (ridgeIndex_spec a _ _)
  right_inv _ := Subtype.ext (ridgeIndex_spec a _ _)

def ridgePerm (a b : Fin 4) : Equiv.Perm (Fin 3) :=
  ((deletionEquiv a).trans (swapOnComplements a b)).trans (deletionEquiv b).symm

theorem ridgePerm_spec (a b : Fin 4) (j : Fin 3) :
    b.succAbove (ridgePerm a b j) = Equiv.swap a b (a.succAbove j) :=
  congrArg Subtype.val ((deletionEquiv b).apply_symm_apply
    (swapOnComplements a b (deletionEquiv a j)))

def ridgeSigns (a b : Facet) (j : Fin 3) : Bool :=
  if a.1.succAbove j = b.1 then a.2 != b.2 else false

noncomputable def ridgeOrient (a b : Facet) : Placement :=
  frame 0 (ridgePerm a.1 b.1) (ridgeSigns a b)

theorem ridge_coordinates {a b : Facet} {x : Fin 4 → ℝ} (hx : x ∈ commonRidge a b) :
    ridgeOrient a b (facetCoordinates b x) = facetCoordinates a x := by
  apply PiLp.ext
  intro j
  rw [ridgeOrient, frame_apply]
  change flipCoord (ridgeSigns a b j) (x (b.1.succAbove (ridgePerm a.1 b.1 j))) + ((0 : ℤ) : ℝ) =
    x (a.1.succAbove j)
  rw [Int.cast_zero, add_zero, ridgePerm_spec]
  by_cases hj : a.1.succAbove j = b.1
  · rw [hj, Equiv.swap_apply_right, hx.2.1, hx.2.2]
    cases ha : a.2 <;> cases hb : b.2 <;> simp [ridgeSigns, hj, ha, hb, flipCoord, sideCoordinate]
  · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne _ _) hj]
    simp [ridgeSigns, hj, flipCoord]

theorem ridge_square_surjective {a b : Facet} (h : a.1 ≠ b.1) (y : Space)
    (hy : y ∈ unitSquare (ridgeIndex b.1 a.1 h) a.2) :
    ∃ x ∈ commonRidge a b, facetCoordinates b x = y := by
  let x : Fin 4 → ℝ := b.1.insertNth (α := fun _ => ℝ) (sideCoordinate b.2) y.ofLp
  have hx (j : Fin 3) : x (b.1.succAbove j) = y j := Fin.insertNth_apply_succAbove _ _ _ _
  have hb : x b.1 = sideCoordinate b.2 := Fin.insertNth_apply_same _ _ _
  refine ⟨x, ⟨?_, ?_, hb⟩, PiLp.ext hx⟩
  · intro i
    by_cases hi : i = b.1
    · rw [hi, hb]
      exact side_mem _
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [hx]
      exact hy.1 j
  · have hside := hx (ridgeIndex b.1 a.1 h)
    rw [ridgeIndex_spec] at hside
    exact hside.trans hy.2

noncomputable def foldRelative (a b : Facet) (h : a.1 ≠ b.1) : Placement :=
  (faceMirror (ridgeIndex b.1 a.1 h) a.2).trans (ridgeOrient a b)

theorem cell_zero : cell 0 = unitCube := by
  ext x
  simp [cell, unitCube]

theorem unitCube_interior_nonempty : (interior unitCube).Nonempty := by
  rw [← cell_zero, cellInterior]
  refine ⟨WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)), ?_⟩
  intro k
  change (1 / 2 : ℝ) ∈ Ioo ((0 : ℤ) : ℝ) (((0 : ℤ) : ℝ) + 1)
  norm_num

theorem fold_hinge (p : Facet → Placement) {a b : Facet} (h : hinge p a b)
    (apart : Disjoint (interior (p a '' unitCube)) (interior (p b '' unitCube))) :
    p b = (foldRelative a b h.1).trans (p a) := by
  let m := (ridgeOrient a b).trans (p a)
  let g := (p b).trans m.symm
  have fixes (y : Space) (hy : y ∈ unitSquare (ridgeIndex b.1 a.1 h.1) a.2) : g y = y := by
    obtain ⟨x, hx, rfl⟩ := ridge_square_surjective h.1 y hy
    have hm : m (facetCoordinates b x) = p b (facetCoordinates b x) := by
      change p a (ridgeOrient a b (facetCoordinates b x)) = _
      rw [ridge_coordinates hx]
      exact h.2 x hx
    change m.symm (p b (facetCoordinates b x)) = facetCoordinates b x
    rw [← hm, IsometryEquiv.symm_apply_apply]
  have comp : p b = g.trans m := by
    apply IsometryEquiv.ext
    intro y
    change p b y = m (m.symm (p b y))
    rw [IsometryEquiv.apply_symm_apply]
  rcases isometry_fixed_square g _ _ fixes with hg | hg
  · have hpb : p b = m := by
      rw [comp, hg]
      rfl
    have hr : ridgeOrient a b '' unitCube = unitCube := by
      rw [ridgeOrient, frame_cube, cell_zero]
    have heq : p b '' unitCube = p a '' unitCube := by
      calc
        _ = p a '' (ridgeOrient a b '' unitCube) := by
          rw [hpb, Set.image_image]
          rfl
        _ = _ := by rw [hr]
    obtain ⟨u, hu⟩ := unitCube_interior_nonempty
    have hu' : p a u ∈ interior (p a '' unitCube) := by
      have hi : p a '' interior unitCube = interior (p a '' unitCube) :=
        (p a).toHomeomorph.image_interior _
      rw [← hi]
      exact ⟨u, hu, rfl⟩
    exact (Set.disjoint_left.mp apart hu' (heq.symm ▸ hu')).elim
  · exact comp.trans (congrArg (fun f : Placement => f.trans m) hg)

theorem unfolding_of_same_hinges (p q : Facet → Placement) (hp : IsUnfolding p)
    (hq : IsUnfolding q)
    (sub : ∀ a b, hinge p a b → hinge q a b) :
    ∃ move : Placement, unfoldingSolid q = move '' unfoldingSolid p := by
  let root : Facet := (0, false)
  let move := (p root).symm.trans (q root)
  have he (b : Facet) : q b = (p b).trans move := by
    induction hp.2 root b with
    | refl =>
      apply IsometryEquiv.ext
      intro x
      change q root x = q root ((p root).symm (p root x))
      rw [IsometryEquiv.symm_apply_apply]
    | @tail a b _ hab ih =>
      have hn : a ≠ b := fun h => hab.1 (congrArg Prod.fst h)
      let f := foldRelative a b hab.1
      calc
        q b = f.trans (q a) := fold_hinge q (sub a b hab) (hq.1 a b hn)
        _ = f.trans ((p a).trans move) := congrArg (fun e => f.trans e) ih
        _ = (f.trans (p a)).trans move := rfl
        _ = (p b).trans move :=
          congrArg (fun e => e.trans move) (fold_hinge p hab (hp.1 a b hn)).symm
  refine ⟨move, ?_⟩
  simp only [unfoldingSolid, he, Set.image_iUnion, Set.image_image]
  rfl

theorem hinge_from_fold (p : Facet → Placement) {a b : Facet} (h : a.1 ≠ b.1)
    (fold : p b = (foldRelative a b h).trans (p a)) : hinge p a b := by
  refine ⟨h, fun x hx => ?_⟩
  have hside : facetCoordinates b x (ridgeIndex b.1 a.1 h) = sideCoordinate a.2 := by
    change x (b.1.succAbove (ridgeIndex b.1 a.1 h)) = _
    rw [ridgeIndex_spec]
    exact hx.2.1
  rw [fold]
  change p a (facetCoordinates a x) =
    p a (ridgeOrient a b (faceMirror (ridgeIndex b.1 a.1 h) a.2 (facetCoordinates b x)))
  rw [faceMirror_fixed hside, ridge_coordinates hx]

structure GridPlacement where
  corner : Grid
  axis : Equiv.Perm (Fin 3)
  sign : Fin 3 → Bool

noncomputable def GridPlacement.realize (g : GridPlacement) : Placement :=
  frame g.corner g.axis g.sign

def GridPlacement.identity : GridPlacement :=
  ⟨0, Equiv.refl _, fun _ => false⟩

theorem GridPlacement.realize_identity :
    GridPlacement.identity.realize = IsometryEquiv.refl Space := by
  apply IsometryEquiv.ext
  intro x
  apply PiLp.ext
  intro k
  change flipCoord false (x k) + ((0 : ℤ) : ℝ) = x k
  simp [flipCoord]

def GridPlacement.followedBy (g h : GridPlacement) : GridPlacement where
  corner k := h.corner k + if h.sign k then -g.corner (h.axis k) else g.corner (h.axis k)
  axis := h.axis.trans g.axis
  sign k := xor (h.sign k) (g.sign (h.axis k))

theorem GridPlacement.realize_followedBy (g h : GridPlacement) :
    (g.followedBy h).realize = g.realize.trans h.realize := by
  apply IsometryEquiv.ext
  intro x
  apply PiLp.ext
  intro k
  simp only [GridPlacement.realize, IsometryEquiv.trans_apply, frame_apply,
    GridPlacement.followedBy, Equiv.trans_apply]
  cases h.sign k <;> cases g.sign (h.axis k) <;>
    simp [flipCoord] <;> ring

theorem cell_injective : Function.Injective cell := by
  intro c d h
  have lower (c d : Grid) (hs : cell c ⊆ cell d) (k : Fin 3) : d k ≤ c k := by
    have hc : realGrid c ∈ cell c := by
      intro i
      change (c i : ℝ) ∈ Icc (c i : ℝ) (c i + 1)
      constructor <;> linarith
    have hk := (hs hc k).1
    change (d k : ℝ) ≤ (c k : ℝ) at hk
    exact_mod_cast hk
  funext k
  exact le_antisymm (lower d c (le_of_eq h.symm) k) (lower c d (le_of_eq h) k)

theorem GridPlacement.realize_injective : Function.Injective GridPlacement.realize := by
  rintro ⟨c, e, s⟩ ⟨d, f, t⟩ h
  change frame c e s = frame d f t at h
  have hc : c = d := by
    apply cell_injective
    rw [← frame_cube c e s, ← frame_cube d f t, h]
  subst d
  have vals (x : Space) (k : Fin 3) :
      flipCoord (s k) (x (e k)) + (c k : ℝ) =
        flipCoord (t k) (x (f k)) + (c k : ℝ) :=
    congrArg (fun m : Placement => m x k) h
  have hsign : s = t := by
    funext k
    have hk := vals 0 k
    cases hs : s k <;> cases ht : t k <;>
      simp [hs, ht, flipCoord] at hk ⊢
  subst t
  have heq : e = f := by
    apply Equiv.ext
    intro k
    by_contra hn
    have hk := vals (unitVector (e k)) k
    cases hs : s k <;> simp [hs, flipCoord, Ne.symm hn] at hk
  subst f
  rfl

def foldGrid (a b : Facet) (h : a.1 ≠ b.1) : GridPlacement :=
  (GridPlacement.mk
    (fun i => if i = ridgeIndex b.1 a.1 h then (if a.2 then 1 else -1) else 0)
    (Equiv.refl _) (fun i => decide (i = ridgeIndex b.1 a.1 h))).followedBy
      ⟨0, ridgePerm a.1 b.1, ridgeSigns a b⟩

theorem foldGrid_realize (a b : Facet) (h : a.1 ≠ b.1) :
    (foldGrid a b h).realize = foldRelative a b h := by
  rw [foldGrid, GridPlacement.realize_followedBy]
  rfl

def gridHinge (g : Facet → GridPlacement) (a b : Facet) : Prop :=
  if h : a.1 ≠ b.1 then g b = (foldGrid a b h).followedBy (g a) else False

theorem gridHinge_iff (g : Facet → GridPlacement) (a b : Facet) :
    gridHinge g a b ↔ ∃ h : a.1 ≠ b.1, g b = (foldGrid a b h).followedBy (g a) := by
  unfold gridHinge
  split
  · rename_i h
    exact ⟨fun he => ⟨h, he⟩, fun ⟨_, he⟩ => he⟩
  · rename_i hn
    exact ⟨False.elim, fun ⟨h, _⟩ => hn h⟩

def IsGridUnfolding (g : Facet → GridPlacement) : Prop :=
  Function.Injective (fun a => (g a).corner) ∧ ∀ a b, Relation.ReflTransGen (gridHinge g) a b

theorem cell_interior_nonempty (c : Grid) : (interior (cell c)).Nonempty := by
  rw [cellInterior]
  refine ⟨WithLp.toLp 2 (fun k => (c k : ℝ) + 1 / 2), ?_⟩
  intro k
  change (c k : ℝ) + 1 / 2 ∈ Ioo (c k : ℝ) ((c k : ℝ) + 1)
  constructor <;> linarith

theorem grid_unfolding_iff (g : Facet → GridPlacement) :
    IsGridUnfolding g ↔ IsUnfolding (fun a => (g a).realize) := by
  let p := fun a => (g a).realize
  change IsGridUnfolding g ↔ IsUnfolding p
  have hp (a : Facet) : p a '' unitCube = cell (g a).corner := frame_cube _ _ _
  have impliesHinge {a b : Facet} (h : gridHinge g a b) : hinge p a b := by
    obtain ⟨hne, heq⟩ := (gridHinge_iff g a b).mp h
    apply hinge_from_fold p hne
    change (g b).realize = _
    rw [heq, GridPlacement.realize_followedBy, foldGrid_realize]
  constructor
  · rintro ⟨inj, connected⟩
    constructor
    · intro a b hab
      rw [hp, hp]
      exact cellInteriorsDisjoint (fun h => hab (inj h))
    · intro a b
      induction connected a b with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail (impliesHinge h)
  · rintro ⟨apart, connected⟩
    constructor
    · intro a b hab
      by_contra hne
      have hd := apart a b hne
      change Disjoint (interior (p a '' unitCube)) (interior (p b '' unitCube)) at hd
      change (g a).corner = (g b).corner at hab
      rw [hp, hp, hab] at hd
      obtain ⟨x, hx⟩ := cell_interior_nonempty (g b).corner
      exact Set.disjoint_left.mp hd hx hx
    · intro a b
      induction connected a b with
      | refl => exact .refl
      | @tail a' b' _ h ih =>
        apply ih.tail
        have hne : a' ≠ b' := fun heq => h.1 (congrArg Prod.fst heq)
        refine (gridHinge_iff g a' b').mpr ⟨h.1, GridPlacement.realize_injective ?_⟩
        rw [GridPlacement.realize_followedBy, foldGrid_realize]
        exact fold_hinge p h (apart a' b' hne)

theorem unfoldingSolid_postcomp (p : Facet → Placement) (m : Placement) :
    unfoldingSolid (fun a => (p a).trans m) = m '' unfoldingSolid p := by
  simp only [unfoldingSolid, Set.image_iUnion, Set.image_image]
  rfl

theorem unfolding_postcomp (p : Facet → Placement) (m : Placement) (hp : IsUnfolding p) :
    IsUnfolding (fun a => (p a).trans m) := by
  constructor
  · have image (a : Facet) : (p a).trans m '' unitCube = m '' (p a '' unitCube) := by
      rw [Set.image_image]
      rfl
    intro a b hab
    have int_image (s : Set Space) : m '' interior s = interior (m '' s) :=
      m.toHomeomorph.image_interior s
    rw [image, image, ← int_image, ← int_image]
    rw [Set.disjoint_left]
    rintro x ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
    have he := m.injective heq
    subst z
    exact Set.disjoint_left.mp (hp.1 a b hab) hy hz
  · intro a b
    induction hp.2 a b with
    | refl => exact .refl
    | tail _ h ih =>
      apply ih.tail
      exact ⟨h.1, fun x hx => congrArg m (h.2 x hx)⟩

def rootFacet : Facet := (0, false)

abbrev NormalizedUnfolding :=
  {g : Facet → GridPlacement // IsGridUnfolding g ∧ g rootFacet = GridPlacement.identity}

theorem normalize_unfolding (p : Facet → Placement) (hp : IsUnfolding p) :
    ∃ (g : NormalizedUnfolding) (m : Placement),
      ∀ a, (g.val a).realize = (p a).trans m := by
  let m := (p rootFacet).symm
  have draw (a : Facet) : ∃ f : GridPlacement, f.realize = (p a).trans m := by
    induction hp.2 rootFacet a with
    | refl =>
      refine ⟨GridPlacement.identity, ?_⟩
      rw [GridPlacement.realize_identity]
      apply IsometryEquiv.ext
      intro x
      exact ((p rootFacet).symm_apply_apply x).symm
    | @tail b a _ hab ih =>
      obtain ⟨f, hf⟩ := ih
      have hn : b ≠ a := fun h => hab.1 (congrArg Prod.fst h)
      refine ⟨(foldGrid b a hab.1).followedBy f, ?_⟩
      calc
        _ = (foldRelative b a hab.1).trans ((p b).trans m) := by
          rw [GridPlacement.realize_followedBy, foldGrid_realize, hf]
        _ = ((foldRelative b a hab.1).trans (p b)).trans m := rfl
        _ = (p a).trans m :=
          congrArg (fun f : Placement => f.trans m) (fold_hinge p hab (hp.1 b a hn)).symm
  let g (a : Facet) := Classical.choose (draw a)
  have hg (a : Facet) : (g a).realize = (p a).trans m := Classical.choose_spec (draw a)
  refine ⟨⟨g, ?_, ?_⟩, m, hg⟩
  · apply (grid_unfolding_iff g).mpr
    simp only [hg]
    exact unfolding_postcomp p m hp
  · apply GridPlacement.realize_injective
    rw [hg, GridPlacement.realize_identity]
    apply IsometryEquiv.ext
    intro x
    exact (p rootFacet).symm_apply_apply x

theorem normalized_finite : Finite NormalizedUnfolding := by
  classical
  let edges (g : NormalizedUnfolding) : Finset (Facet × Facet) :=
    Finset.univ.filter (fun ab => gridHinge g.val ab.1 ab.2)
  apply Finite.of_injective edges
  intro g h heq
  apply Subtype.ext
  funext b
  induction g.property.1.2 rootFacet b with
  | refl => exact g.property.2.trans h.property.2.symm
  | @tail a b _ hab ih =>
    have hmem : (a, b) ∈ edges g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
    rw [heq] at hmem
    have h' : gridHinge h.val a b := (Finset.mem_filter.mp hmem).2
    obtain ⟨hne, hg⟩ := (gridHinge_iff _ _ _).mp hab
    obtain ⟨_, hh⟩ := (gridHinge_iff _ _ _).mp h'
    exact hg.trans ((congrArg ((foldGrid a b hne).followedBy) ih).trans hh.symm)

theorem foldGrid_unit_bound (a b : Facet) (h : a.1 ≠ b.1) (k : Fin 3) :
    -1 ≤ (foldGrid a b h).corner k ∧ (foldGrid a b h).corner k ≤ 1 := by
  unfold foldGrid GridPlacement.followedBy
  change -1 ≤ 0 + (if ridgeSigns a b k then -_ else _) ∧ 0 + (if ridgeSigns a b k then -_ else _) ≤ 1
  cases ridgeSigns a b k <;> cases a.2 <;>
    by_cases haxis : ridgePerm a.1 b.1 k = ridgeIndex b.1 a.1 h <;> simp [haxis]

theorem gridHinge_step_bound (g : Facet → GridPlacement) (a b : Facet) (k : Fin 3)
    (h : gridHinge g a b) :
    (g a).corner k - 1 ≤ (g b).corner k ∧ (g b).corner k ≤ (g a).corner k + 1 := by
  obtain ⟨hne, heq⟩ := (gridHinge_iff g a b).mp h
  rw [heq]
  simp only [GridPlacement.followedBy]
  have hb := foldGrid_unit_bound a b hne ((g a).axis k)
  split <;> omega

theorem normalized_label_bound (g : NormalizedUnfolding) (label : Facet → ℤ)
    (root_zero : label rootFacet = 0)
    (step_bound : ∀ a b, gridHinge g.val a b → label b ≤ label a + 1)
    (a : Facet) : label a ≤ 7 := by
  classical
  have ivt (m : ℤ) (hm : 0 ≤ m) (hm' : m ≤ label a) :
      m ∈ (Finset.univ : Finset Facet).image label := by
    by_contra hn
    have hne (x : Facet) : label x ≠ m := fun e =>
      hn (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, e⟩)
    have hlt : label a < m := by
      induction g.property.1.2 rootFacet a with
      | refl =>
        have hh := hne rootFacet
        omega
      | @tail x y _ hedge ih =>
        have h₁ := step_bound x y hedge
        have h₂ := hne y
        omega
    omega
  have hsub : Finset.Icc 0 (label a) ⊆ (Finset.univ : Finset Facet).image label := by
    intro m hm
    exact ivt m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
  have hc : (Finset.Icc 0 (label a)).card ≤ 8 :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by decide +kernel))
  rw [Int.card_Icc] at hc
  omega

theorem normalized_corner_bound (g : NormalizedUnfolding) (a : Facet) (k : Fin 3) :
    -7 ≤ (g.val a).corner k ∧ (g.val a).corner k ≤ 7 := by
  have hzero : (g.val rootFacet).corner k = 0 := by
    rw [g.property.2]
    rfl
  have upper := normalized_label_bound g (fun b => (g.val b).corner k) hzero
    (fun b c h => (gridHinge_step_bound g.val b c k h).2) a
  have lower := normalized_label_bound g (fun b => -(g.val b).corner k) (by simp [hzero])
    (fun b c h => by
      have hh := (gridHinge_step_bound g.val b c k h).1
      omega) a
  constructor <;> omega

structure BoundedGridPlacement where
  corner : Fin 3 → Fin 15
  axis : Equiv.Perm (Fin 3)
  sign : Fin 3 → Bool

def BoundedGridPlacement.decode (g : BoundedGridPlacement) : GridPlacement :=
  ⟨fun k => ((g.corner k).val : ℤ) - 7, g.axis, g.sign⟩

def NormalizedUnfolding.encode (g : NormalizedUnfolding) (a : Facet) : BoundedGridPlacement where
  corner k := ⟨((g.val a).corner k + 7).toNat, by
    have := normalized_corner_bound g a k
    omega⟩
  axis := (g.val a).axis
  sign := (g.val a).sign

theorem NormalizedUnfolding.decode_encode (g : NormalizedUnfolding) (a : Facet) :
    (NormalizedUnfolding.encode g a).decode = g.val a := by
  have hc : (fun k : Fin 3 => (((g.val a).corner k + 7).toNat : ℤ) - 7) = (g.val a).corner := by
    funext k
    have := normalized_corner_bound g a k
    omega
  change GridPlacement.mk _ (g.val a).axis (g.val a).sign = g.val a
  change GridPlacement.mk (fun k => (((g.val a).corner k + 7).toNat : ℤ) - 7)
    (g.val a).axis (g.val a).sign = g.val a
  rw [hc]

theorem congruence_under_image {s u v : Set Space} (m : Placement) (h : v = m '' u) :
    (∃ move : Placement, s = move '' v) ↔ ∃ move : Placement, s = move '' u := by
  subst v
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨m.trans n, ?_⟩
    rw [hn, Set.image_image]
    rfl
  · rintro ⟨n, hn⟩
    refine ⟨m.symm.trans n, ?_⟩
    rw [Set.image_image]
    change s = (fun x => n (m.symm (m x))) '' u
    simpa only [IsometryEquiv.symm_apply_apply] using hn

instance gridPlacementDecEq : DecidableEq GridPlacement := fun a b =>
  decidable_of_iff (a.corner = b.corner ∧ a.axis = b.axis ∧ a.sign = b.sign)
    (by cases a; cases b; simp)


theorem reachable_crossing {V : Type*} {r : V → V → Prop} {a b : V} {s : Set V}
    (walk : Relation.ReflTransGen r a b) (ha : a ∈ s) (hb : b ∉ s) :
    ∃ x ∈ s, ∃ y ∉ s, r x y := by
  induction walk with
  | refl => exact (hb ha).elim
  | @tail x y _ hxy ih =>
    by_cases hx : x ∈ s
    · exact ⟨x, hx, y, hb, hxy⟩
    · exact ih hx

abbrev PartialGrid := Facet → Option GridPlacement

def allFacets : List Facet :=
  (List.ofFn fun i : Fin 4 => [(i, false), (i, true)]).flatten

theorem mem_allFacets (a : Facet) : a ∈ allFacets := by
  obtain ⟨i, side⟩ := a
  fin_cases i <;> cases side <;> simp [allFacets]

def partialOf (g : Facet → GridPlacement) (s : Finset Facet) : PartialGrid :=
  fun a => if a ∈ s then some (g a) else none

def extendGrid (p : PartialGrid) (a b : Facet) : List PartialGrid :=
  match p a, p b with
  | some pa, none =>
    if h : a.1 ≠ b.1 then
      let pb := (foldGrid a b h).followedBy pa
      if allFacets.any (fun c => (p c).any (fun pc => pc.corner == pb.corner)) then []
      else [Function.update p b (some pb)]
    else []
  | _, _ => []

def startGrid : PartialGrid :=
  fun a => if a = rootFacet then some GridPlacement.identity else none

def gridSearch (n : ℕ) : List PartialGrid :=
  match n with
  | 0 => [startGrid]
  | n + 1 => (gridSearch n).flatMap (fun p =>
      allFacets.flatMap (fun a => allFacets.flatMap (extendGrid p a)))

theorem partialOf_extend (g : NormalizedUnfolding) (s : Finset Facet)
    {a b : Facet} (ha : a ∈ s) (hb : b ∉ s) (edge : gridHinge g.val a b) :
    partialOf g.val (insert b s) ∈ extendGrid (partialOf g.val s) a b := by
  obtain ⟨hne, fold⟩ := (gridHinge_iff _ _ _).mp edge
  have hn : allFacets.any (fun c =>
      (partialOf g.val s c).any (fun pc => pc.corner == (g.val b).corner)) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨c, _, hc⟩ := List.any_eq_true.mp ht
    by_cases hs : c ∈ s
    · simp [partialOf, hs] at hc
      exact hb (g.property.1.1 hc ▸ hs)
    · simp [partialOf, hs] at hc
  have hup : partialOf g.val (insert b s) =
      Function.update (partialOf g.val s) b (some (g.val b)) := by
    funext c
    by_cases hc : c = b
    · subst c
      simp [partialOf]
    · simp [partialOf, hc, Function.update_of_ne]
  have hpa : partialOf g.val s a = some (g.val a) := by simp [partialOf, ha]
  have hpb : partialOf g.val s b = none := by simp [partialOf, hb]
  simp [extendGrid, hpa, hpb, hne, ← fold, hn, hup]

theorem gridSearch_complete (g : NormalizedUnfolding) :
    (fun a => some (g.val a)) ∈ gridSearch 7 := by
  have hcard : Fintype.card Facet = 8 := by decide +kernel
  have stages (n : ℕ) (hn : n < 8) : ∃ s : Finset Facet, s.card = n + 1 ∧
      rootFacet ∈ s ∧ partialOf g.val s ∈ gridSearch n := by
    induction n with
    | zero =>
      refine ⟨{rootFacet}, by simp, by simp, ?_⟩
      have hstart : partialOf g.val {rootFacet} = startGrid := by
        funext a
        by_cases he : a = rootFacet
        · subst a
          simp [partialOf, startGrid, g.property.2]
        · simp [partialOf, startGrid, he]
      simp [gridSearch, hstart]
    | succ n ih =>
      obtain ⟨s, hs, hroot, hmem⟩ := ih (by omega)
      have hmiss : ∃ b : Facet, b ∉ s := by
        by_contra! h
        have hsu : s = Finset.univ := Finset.eq_univ_of_forall h
        have hc := congrArg Finset.card hsu
        rw [Finset.card_univ, hcard, hs] at hc
        omega
      obtain ⟨b, hb⟩ := hmiss
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        reachable_crossing (s := (s : Set Facet)) (g.property.1.2 rootFacet b) hroot hb
      refine ⟨insert y s, by simp [Finset.card_insert_of_notMem hy, hs], Finset.mem_insert_of_mem hroot, ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨_, hmem, List.mem_flatMap.mpr ⟨x, mem_allFacets x, ?_⟩⟩
      exact List.mem_flatMap.mpr ⟨y, mem_allFacets y, partialOf_extend g s hx hy hxy⟩
  obtain ⟨s, hs, _, hm⟩ := stages 7 (by decide +kernel)
  have heq : s = Finset.univ := Finset.eq_univ_of_card s (hs.trans hcard.symm)
  have hfull : partialOf g.val s = fun a => some (g.val a) := by
    funext a
    simp [partialOf, heq]
  rwa [hfull] at hm

theorem frontier_integer_coordinate (cs : Finset Grid) {x : Space}
    (hx : x ∈ frontier (solid cs)) : ∃ (k : Fin 3) (z : ℤ), x k = (z : ℝ) := by
  rw [(solidClosed cs).frontier_eq] at hx
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx.1
  by_contra! h
  apply hx.2
  apply interior_mono (Set.subset_iUnion₂ (s := fun d _ => cell d) c hc)
  rw [cellInterior]
  intro k
  have hk := hxc k
  have hlo := h k (c k)
  have hhi := h k (c k + 1)
  push_cast at hhi
  exact ⟨lt_of_le_of_ne hk.1 hlo.symm, lt_of_le_of_ne hk.2 hhi⟩

theorem attained_coordinate_max {cs : Finset Grid} (hne : cs.Nonempty) (k : Fin 3) :
    ∃ c ∈ cs, ∀ d ∈ cs, d k ≤ c k := by
  classical
  let values := cs.image (fun d => d k)
  have hv : values.Nonempty := hne.image _
  obtain ⟨c, hc, hval⟩ := Finset.mem_image.mp (Finset.max'_mem values hv)
  exact ⟨c, hc, fun d hd => hval ▸ Finset.le_max' values (d k) (Finset.mem_image_of_mem _ hd)⟩

theorem top_face_frontier {cs : Finset Grid} {c : Grid} {k : Fin 3}
    (hc : c ∈ cs) (hmax : ∀ d ∈ cs, d k ≤ c k) {x : Space}
    (hx : x ∈ cell c) (hupper : x k = (c k : ℝ) + 1) :
    x ∈ frontier (solid cs) := by
  rw [(solidClosed cs).frontier_eq]
  refine ⟨Set.mem_iUnion₂.mpr ⟨c, hc, hx⟩, ?_⟩
  intro hi
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let y := x + (ε / 2) • unitVector k
  have hy : y ∈ Metric.ball x ε := by
    have hu : ‖unitVector k‖ = 1 := by
      change ‖(PiLp.single 2 k (1 : ℝ) : Space)‖ = 1
      simp
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖x + (ε / 2) • unitVector k - x‖ < ε
    rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  obtain ⟨d, hd, hyd⟩ := Set.mem_iUnion₂.mp (hsub hy)
  have hle : (d k : ℝ) ≤ c k := by exact_mod_cast hmax d hd
  have hyk : y k ≤ (d k : ℝ) + 1 := (hyd k).2
  change x k + (ε / 2) * (if k = k then 1 else 0) ≤ _ at hyk
  rw [if_pos rfl, mul_one, hupper] at hyk
  linarith

theorem affine_line_integer_countable (a b : ℝ) (hb : b ≠ 0) :
    {t : ℝ | ∃ z : ℤ, a + t * b = (z : ℝ)}.Countable := by
  have hinj : Function.Injective (fun t : ℝ => a + t * b) := by
    intro x y heq
    exact mul_right_cancel₀ hb (add_left_cancel heq)
  apply ((Set.countable_range (fun z : ℤ => (z : ℝ))).preimage hinj).mono
  rintro t ⟨z, hz⟩
  exact ⟨z, hz.symm⟩

theorem small_real_outside_countable (s : Set ℝ) (hs : s.Countable)
    {ε : ℝ} (hε : 0 < ε) : ∃ t : ℝ, |t| < ε ∧ t ∉ s := by
  let f (x : ℝ) := Real.arctan x * (ε / Real.pi)
  have hp := Real.pi_pos
  have hdiv : 0 < ε / Real.pi := div_pos hε hp
  have hf : Function.Injective f := by
    intro x y hxy
    have h := mul_right_cancel₀ hdiv.ne' hxy
    simpa only [Real.tan_arctan] using congrArg Real.tan h
  have hbound (x : ℝ) : |f x| < ε := by
    have h₁ := Real.arctan_lt_pi_div_two x
    have h₂ := Real.neg_pi_div_two_lt_arctan x
    have hh : |Real.arctan x| < Real.pi := (abs_lt.mpr ⟨by linarith, by linarith⟩)
    rw [show f x = Real.arctan x * (ε / Real.pi) from rfl, abs_mul, abs_of_pos hdiv]
    calc
      _ < Real.pi * (ε / Real.pi) := mul_lt_mul_of_pos_right hh hdiv
      _ = ε := by field_simp
  by_contra! h
  exact Set.not_countable_univ ((hs.preimage hf).mono (fun x _ => h (f x) (hbound x)))

theorem linear_part_formula (m : Placement) (x v : Space) :
    m (x + v) = m x + m.toRealAffineIsometryEquiv.linearIsometryEquiv v := by
  change m.toRealAffineIsometryEquiv (x + v) =
    m.toRealAffineIsometryEquiv x + m.toRealAffineIsometryEquiv.linearIsometryEquiv v
  simpa only [vadd_eq_add, add_comm] using
    m.toRealAffineIsometryEquiv.map_vadd x v

theorem affine_frontier_direction {src dst : Finset Grid} {m : Placement}
    (hm : solid dst = m '' solid src) {c : Grid} {k : Fin 3}
    (hc : c ∈ src) (hmax : ∀ d ∈ src, d k ≤ c k)
    (u v : Space) (hu : u k = 0) (hv : v k = 0) :
    ∃ (j : Fin 3) (z : ℤ),
      m (WithLp.toLp 2 (fun i => (c i : ℝ) + if i = k then 1 else 1 / 2)) j = z ∧
      m.toRealAffineIsometryEquiv.linearIsometryEquiv u j = 0 ∧
      m.toRealAffineIsometryEquiv.linearIsometryEquiv v j = 0 := by
  let L := m.toRealAffineIsometryEquiv.linearIsometryEquiv
  let x : Space := WithLp.toLp 2 (fun i => (c i : ℝ) + if i = k then 1 else 1 / 2)
  change ∃ (j : Fin 3) (z : ℤ), m x j = z ∧ L u j = 0 ∧ L v j = 0
  by_contra! hbad
  let S (j : Fin 3) : Set ℝ := if L v j = 0 then ∅ else
    {s | L u j + s * L v j = (0 : ℝ)}
  have hsc (j : Fin 3) : (S j).Countable := by
    classical
    by_cases hj : L v j = 0
    · simp [S, hj]
    · apply (affine_line_integer_countable _ _ hj).mono
      intro s hs
      exact ⟨0, by simpa [S, hj] using hs⟩
  obtain ⟨s, _, hs⟩ := small_real_outside_countable (⋃ j, S j)
      (Set.countable_iUnion hsc) zero_lt_one
  let w := u + s • v
  have hw : w k = 0 := by
    change u k + s * v k = 0
    rw [hu, hv, mul_zero, add_zero]
  have hwcoord (j : Fin 3) : L w j = L u j + s * L v j := by
    rw [show w = u + s • v from rfl, map_add, map_smul]
    rfl
  have hwz (j : Fin 3) (hj : L w j = 0) : L u j = 0 ∧ L v j = 0 := by
    have hz : L v j = 0 := by
      by_contra hn
      apply hs
      exact Set.mem_iUnion.mpr ⟨j, by simpa [S, hn, hwcoord] using hj⟩
    exact ⟨by simpa [hwcoord, hz] using hj, hz⟩
  let T (j : Fin 3) : Set ℝ := {t | ∃ z : ℤ, m x j + t * L w j = (z : ℝ)}
  have htc (j : Fin 3) : (T j).Countable := by
    by_cases hj : L w j = 0
    · have hnot (z : ℤ) := hbad j z
      have hT : T j = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro t ⟨z, hz⟩
        have hxy := hwz j hj
        have hreal : m x j = (z : ℝ) := by simpa [hj] using hz
        exact (hnot z hreal hxy.1) hxy.2
      rw [hT]
      exact Set.countable_empty
    · exact affine_line_integer_countable _ _ hj
  let bound : ℝ := 1 + ∑ j : Fin 3, |w j|
  have hbound (j : Fin 3) : |w j| < bound := by
    have hh := Finset.single_le_sum (f := fun i : Fin 3 => |w i|)
      (fun i _ => abs_nonneg (w i)) (Finset.mem_univ j)
    dsimp [bound]
    linarith
  have hbp : 0 < bound := (abs_nonneg (w 0)).trans_lt (hbound 0)
  obtain ⟨t, ht, htbad⟩ := small_real_outside_countable (⋃ j, T j)
      (Set.countable_iUnion htc) (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hbp)
  let y := x + t • w
  have hy : y ∈ cell c := by
    intro i
    change (c i : ℝ) ≤ (c i : ℝ) + (if i = k then 1 else 1 / 2) + t * w i ∧
      (c i : ℝ) + (if i = k then 1 else 1 / 2) + t * w i ≤ (c i : ℝ) + 1
    by_cases hik : i = k
    · subst i
      simp [hw]
    · have hprod : |t * w i| < 1 / 2 := by
        rw [abs_mul]
        have h := mul_lt_mul_of_pos_right ht hbp
        have hle := mul_le_mul_of_nonneg_left (hbound i).le (abs_nonneg t)
        rw [div_mul_cancel₀ _ hbp.ne'] at h
        exact hle.trans_lt h
      rw [if_neg hik]
      obtain ⟨hlo, hhi⟩ := abs_lt.mp hprod
      constructor <;> linarith
  have hyk : y k = (c k : ℝ) + 1 := by
    change (c k : ℝ) + (if k = k then 1 else 1 / 2) + t * w k = _
    simp [hw]
  have hf := top_face_frontier hc hmax hy hyk
  have hmf : m y ∈ frontier (solid dst) := by
    rw [hm]
    change m.toHomeomorph y ∈ frontier (m.toHomeomorph '' solid src)
    rw [← m.toHomeomorph.image_frontier]
    exact ⟨y, hf, rfl⟩
  obtain ⟨j, z, hz⟩ := frontier_integer_coordinate dst hmf
  apply htbad
  apply Set.mem_iUnion.mpr
  use j, z
  have heq : m y j = m x j + t * L w j := by
    rw [show y = x + t • w from rfl, linear_part_formula, map_smul]
    rfl
  exact heq.symm.trans hz

theorem unitVector_coord (i j : Fin 3) : unitVector i j = if j = i then 1 else 0 :=
  PiLp.single_apply 2 ℝ i 1 j

theorem unitVector_norm (i : Fin 3) : ‖unitVector i‖ = 1 := by
  change ‖(PiLp.single 2 i (1 : ℝ) : Space)‖ = 1
  simp

theorem axis_coordinate_decomposition (k : Fin 3) (x : Space) :
    x = x k • unitVector k + x (k.succAbove 0) • unitVector (k.succAbove 0) +
      x (k.succAbove 1) • unitVector (k.succAbove 1) := by
  apply PiLp.ext
  intro i
  change x i = x k * unitVector k i + x (k.succAbove 0) * unitVector (k.succAbove 0) i +
    x (k.succAbove 1) * unitVector (k.succAbove 1) i
  have hn (a : Fin 2) : k.succAbove a ≠ k := Fin.succAbove_ne k a
  have hd : k.succAbove (0 : Fin 2) ≠ k.succAbove 1 :=
    (Fin.succAbove_right_injective (p := k)).ne (by decide +kernel)
  by_cases h : i = k
  · subst i
    simp [Ne.symm (hn 0), Ne.symm (hn 1)]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
    fin_cases j <;> simp [hn, hd, Ne.symm hd]

theorem grid_motion_axis {src dst : Finset Grid} {m : Placement}
    (hne : src.Nonempty) (hm : solid dst = m '' solid src) (i : Fin 3) :
    ∃ (j : Fin 3) (a : ℝ), a ≠ 0 ∧
      (∀ x : Space, m.toRealAffineIsometryEquiv.linearIsometryEquiv x j = a * x i) ∧
      ∃ (x : Space) (v z : ℤ), x i = v ∧ m x j = z := by
  let L := m.toRealAffineIsometryEquiv.linearIsometryEquiv
  obtain ⟨c, hc, hmax⟩ := attained_coordinate_max hne i
  let u := unitVector (i.succAbove 0)
  let v := unitVector (i.succAbove 1)
  have hu : u i = 0 := by simp [u, Ne.symm (Fin.succAbove_ne i 0)]
  have hv : v i = 0 := by simp [v, Ne.symm (Fin.succAbove_ne i 1)]
  obtain ⟨j, z, hz, hLu, hLv⟩ := affine_frontier_direction hm hc hmax u v hu hv
  let a := L (unitVector i) j
  have hform (x : Space) : L x j = a * x i := by
    conv_lhs => rw [axis_coordinate_decomposition i x]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    change x i * a + x (i.succAbove 0) * L u j + x (i.succAbove 1) * L v j = _
    rw [hLu, hLv]
    ring
  have hneA : a ≠ 0 := by
    intro he
    obtain ⟨y, hy⟩ := L.surjective (unitVector j)
    have h := hform y
    rw [hy, unitVector_coord, if_pos rfl, he, zero_mul] at h
    norm_num at h
  refine ⟨j, a, hneA, hform, _, c i + 1, z, ?_, hz⟩
  change (c i : ℝ) + (if i = i then 1 else 1 / 2) = _
  push_cast
  simp

theorem grid_motion {src dst : Finset Grid} {m : Placement}
    (hne : src.Nonempty) (hm : solid dst = m '' solid src) :
    ∃ g : GridPlacement, m = g.realize := by
  classical
  let L := m.toRealAffineIsometryEquiv.linearIsometryEquiv
  choose j a hneA hform hint using grid_motion_axis hne hm
  have hj : Function.Injective j := by
    intro i k he
    by_contra hn
    have hi := hform i (unitVector i)
    have hk := hform k (unitVector i)
    rw [he] at hi
    simp [Ne.symm hn] at hi hk
    exact hneA i (hi.symm.trans hk)
  have hsurj := Finite.injective_iff_surjective.mp hj
  let p : Equiv.Perm (Fin 3) := Equiv.ofBijective j ⟨hj, hsurj⟩
  have image_unit (i : Fin 3) : L (unitVector i) = a i • unitVector (j i) := by
    apply PiLp.ext
    intro k
    obtain ⟨l, rfl⟩ := hsurj k
    change L (unitVector i) (j l) = a i * unitVector (j i) (j l)
    rw [hform, unitVector_coord, unitVector_coord]
    by_cases h : l = i
    · subst l
      simp
    · have hne : j l ≠ j i := fun e => h (hj e)
      simp [h, hne]
  have habs (i : Fin 3) : |a i| = 1 := by
    have h := L.norm_map (unitVector i)
    rw [image_unit, norm_smul, Real.norm_eq_abs, unitVector_norm, unitVector_norm, mul_one] at h
    exact h
  have hsign (i : Fin 3) : a i = -1 ∨ a i = 1 := by
    by_cases h : 0 ≤ a i
    · right
      simpa [abs_of_nonneg h] using habs i
    · left
      have hh := habs i
      rw [abs_of_neg (lt_of_not_ge h)] at hh
      linarith
  have mform (i : Fin 3) (x : Space) : m x (j i) = m 0 (j i) + a i * x i := by
    have h := congrArg (fun y : Space => y (j i)) (linear_part_formula m 0 x)
    change m (0 + x) (j i) = m 0 (j i) + L x (j i) at h
    rw [show L x (j i) = a i * x i from hform i x] at h
    simpa only [zero_add] using h
  have hzero (i : Fin 3) : ∃ t : ℤ, m 0 (j i) = (t : ℝ) := by
    obtain ⟨x, v, z, hx, hz⟩ := hint i
    have h := mform i x
    rw [hx, hz] at h
    rcases hsign i with hn | hp
    · refine ⟨z + v, ?_⟩
      rw [hn] at h
      push_cast
      linarith
    · refine ⟨z - v, ?_⟩
      rw [hp] at h
      push_cast
      linarith
  choose t ht using hzero
  let s (k : Fin 3) := decide (a (p.symm k) < 0)
  let c (k : Fin 3) := t (p.symm k) - if s k then 1 else 0
  refine ⟨⟨c, p.symm, s⟩, ?_⟩
  apply IsometryEquiv.ext
  intro x
  apply PiLp.ext
  intro k
  obtain ⟨i, rfl⟩ := hsurj k
  have hi : p.symm (j i) = i := p.symm_apply_apply i
  change m x (j i) = frame c p.symm s x (j i)
  rw [frame_apply, mform, ht, hi]
  have hs : s (j i) = decide (a i < 0) := by simp [s, hi]
  rcases hsign i with hn | hp
  · have hs' : s (j i) = true := by simp [hs, hn]
    simp [c, hi, hs', flipCoord, hn]
    ring
  · have hs' : s (j i) = false := by simp [hs, hp]
    simp [c, hi, hs', flipCoord, hp]
    ring

def netTable : Array (Array (Array ℕ × Array ℕ)) := #[
  #[
    (#[91728, 67153, 79441, 54864, 54058, 52520, 54824, 53290], #[2, 17, 11, 30, 52, 39, 61]),
    (#[91728, 67153, 79441, 54864, 54058, 55592, 54824, 53290], #[2, 17, 11, 30, 52, 39, 53]),
    (#[91728, 67153, 79441, 54864, 54058, 55592, 54824, 54924], #[2, 17, 11, 30, 31, 52, 53]),
    (#[91728, 66403, 79441, 104016, 78675, 54098, 54050, 54150], #[2, 3, 20, 33, 13, 46, 47]),
    (#[91728, 66403, 79441, 77907, 78675, 54098, 91708, 91800], #[2, 6, 7, 20, 33, 13, 35]),
    (#[91728, 66403, 79441, 65633, 78675, 54098, 91708, 91800], #[2, 6, 7, 20, 33, 11, 13]),
    (#[91728, 65618, 79441, 77907, 78675, 64864, 64816, 64916], #[2, 20, 35, 25, 13, 46, 47]),
    (#[91728, 66403, 79441, 77907, 78675, 77137, 91708, 91800], #[2, 6, 7, 20, 33, 35, 29]),
    (#[91728, 66403, 79441, 65633, 78675, 53344, 53296, 53396], #[2, 20, 33, 11, 29, 46, 47])
  ],
  #[
    (#[91728, 65618, 79441, 77907, 78675, 77137, 91708, 91800], #[2, 6, 7, 20, 35, 25, 29]),
    (#[91728, 65618, 79441, 77907, 78675, 64864, 91708, 91800], #[2, 6, 7, 20, 35, 25, 13]),
    (#[91728, 53344, 78691, 54114, 90978, 66403, 53320, 53420], #[4, 34, 21, 43, 25, 14, 15]),
    (#[91728, 66403, 79441, 79349, 78675, 54098, 79405, 79305], #[2, 20, 22, 33, 13, 51, 31]),
    (#[91728, 66403, 79441, 104012, 78675, 54098, 91708, 116285], #[2, 6, 20, 33, 13, 51, 31]),
    (#[91728, 66367, 79441, 104016, 78639, 54062, 79405, 77871], #[2, 3, 22, 52, 33, 13, 39]),
    (#[91728, 66367, 79441, 104016, 78639, 54062, 79405, 65605], #[2, 3, 22, 52, 33, 13, 15]),
    (#[91728, 65618, 79441, 77907, 78675, 64826, 65594, 64056], #[2, 20, 35, 25, 14, 53, 47]),
    (#[91728, 66367, 79441, 79541, 78639, 54062, 79405, 79497], #[2, 22, 23, 52, 33, 13, 59])
  ],
  #[
    (#[91728, 66367, 79441, 104016, 78639, 53316, 79405, 65605], #[2, 3, 22, 52, 33, 15, 61]),
    (#[91728, 65581, 78663, 54086, 90978, 92512, 90934, 66359], #[4, 5, 38, 50, 23, 57, 59]),
    (#[91728, 65581, 78663, 53292, 90978, 92512, 90934, 66359], #[4, 5, 38, 50, 23, 57, 11]),
    (#[91728, 53306, 78691, 54114, 90978, 66403, 54082, 52544], #[4, 34, 21, 43, 30, 49, 15]),
    (#[91728, 66403, 79441, 77871, 78675, 54098, 78631, 77093], #[2, 20, 33, 13, 38, 51, 31]),
    (#[91728, 66367, 79441, 79349, 78639, 54062, 79405, 91800], #[2, 7, 22, 51, 52, 33, 13]),
    (#[91728, 66403, 79441, 77907, 78675, 78583, 78631, 78531], #[2, 20, 33, 35, 38, 53, 47]),
    (#[91728, 66403, 79441, 77907, 78675, 54091, 66379, 41802], #[2, 20, 33, 14, 35, 53, 47]),
    (#[91728, 66403, 79441, 77907, 78675, 77099, 77867, 76329], #[2, 20, 33, 35, 30, 53, 47])
  ],
  #[
    (#[91728, 66403, 79441, 65633, 78675, 78583, 78631, 78531], #[2, 20, 33, 11, 38, 53, 47]),
    (#[91728, 66403, 79441, 65633, 78675, 54091, 66379, 41802], #[2, 20, 33, 11, 14, 53, 47]),
    (#[91728, 66403, 79441, 77871, 78675, 78583, 78631, 77093], #[2, 20, 33, 38, 51, 31, 53]),
    (#[91728, 66403, 79441, 65633, 78675, 54098, 79405, 91800], #[2, 7, 20, 22, 33, 11, 13]),
    (#[91728, 65618, 79441, 77907, 78675, 64864, 64816, 65694], #[2, 20, 35, 25, 13, 15, 46]),
    (#[91728, 66403, 79441, 77871, 78675, 78583, 78631, 78531], #[2, 20, 33, 38, 51, 53, 47]),
    (#[91728, 66403, 79441, 65633, 78675, 53344, 53296, 65701], #[2, 20, 33, 11, 29, 31, 46]),
    (#[91728, 65618, 79441, 77907, 78675, 77137, 79405, 91800], #[2, 7, 20, 22, 35, 25, 29]),
    (#[91728, 65618, 79441, 77907, 78675, 64864, 79405, 91800], #[2, 7, 20, 22, 35, 25, 13])
  ],
  #[
    (#[91728, 53344, 78691, 54114, 90978, 66403, 53320, 54182], #[4, 34, 21, 43, 25, 14, 31]),
    (#[91728, 66367, 79441, 78591, 78639, 78539, 79405, 91800], #[2, 7, 22, 52, 33, 35, 29]),
    (#[91728, 65582, 79441, 77871, 78675, 80209, 78631, 64820], #[2, 20, 21, 38, 51, 25, 15]),
    (#[91728, 53308, 78691, 104016, 90978, 66375, 78663, 54086], #[3, 4, 34, 22, 53, 47, 57]),
    (#[91728, 66367, 79441, 78591, 78639, 54062, 79405, 91800], #[2, 7, 22, 52, 33, 13, 35]),
    (#[91728, 65582, 79441, 77871, 78675, 92512, 78631, 64820], #[2, 5, 20, 38, 51, 25, 15]),
    (#[91728, 66367, 79441, 66315, 78639, 54026, 79405, 79497], #[2, 22, 23, 52, 33, 11, 29]),
    (#[91728, 66367, 79441, 66315, 78639, 54026, 79405, 91800], #[2, 7, 22, 52, 33, 11, 29]),
    (#[91728, 65581, 78663, 104016, 90978, 104786, 90934, 66359], #[3, 4, 29, 38, 50, 23, 57])
  ],
  #[
    (#[91728, 65618, 79441, 77907, 78675, 78583, 78631, 78531], #[2, 20, 35, 25, 38, 53, 47]),
    (#[91728, 65618, 79441, 77907, 78675, 77099, 77867, 76329], #[2, 20, 35, 25, 30, 53, 47]),
    (#[91728, 66367, 79441, 79349, 78639, 54062, 79405, 79305], #[2, 22, 51, 31, 52, 33, 13]),
    (#[91728, 65581, 78663, 103238, 90978, 92512, 90934, 66359], #[4, 5, 38, 50, 23, 51, 57]),
    (#[91728, 66367, 79441, 79349, 78639, 54062, 79405, 77871], #[2, 22, 51, 52, 33, 13, 39]),
    (#[91728, 66367, 79441, 79349, 78639, 54062, 79405, 65605], #[2, 22, 51, 52, 33, 13, 15]),
    (#[91728, 65618, 79441, 77907, 78675, 64826, 65594, 65694], #[2, 20, 35, 25, 14, 15, 53]),
    (#[91728, 66367, 79441, 79349, 78639, 77101, 79405, 77871], #[2, 22, 51, 52, 33, 39, 61]),
    (#[91728, 66367, 79441, 79349, 78639, 53316, 79405, 65605], #[2, 22, 51, 52, 33, 15, 61])
  ],
  #[
    (#[91728, 65581, 78663, 54086, 90978, 90886, 90934, 66359], #[4, 38, 50, 23, 53, 57, 59]),
    (#[91728, 65581, 78663, 53292, 90978, 90886, 90934, 66359], #[4, 38, 50, 23, 53, 57, 11]),
    (#[91728, 53306, 78691, 54114, 90978, 66403, 54082, 54182], #[4, 34, 21, 43, 30, 31, 49]),
    (#[91728, 65581, 78663, 103266, 90978, 92512, 90934, 66359], #[4, 5, 35, 38, 50, 23, 57]),
    (#[91728, 65581, 78663, 104016, 90978, 92512, 90934, 66359], #[3, 4, 5, 38, 50, 23, 57]),
    (#[91728, 65581, 78663, 104801, 90978, 92512, 90934, 66359], #[4, 5, 38, 43, 50, 23, 57]),
    (#[91728, 65581, 78663, 103266, 90978, 115555, 90934, 66359], #[4, 35, 29, 38, 50, 23, 57]),
    (#[91728, 53308, 78691, 103266, 90978, 66375, 78663, 54086], #[4, 34, 22, 35, 53, 47, 57]),
    (#[91728, 41000, 78691, 54083, 90978, 66403, 66355, 41778], #[4, 34, 21, 46, 51, 31, 57])
  ],
  #[
    (#[91728, 66367, 79441, 78591, 78639, 54062, 79405, 77871], #[2, 22, 52, 33, 13, 35, 39]),
    (#[91728, 66367, 79441, 78591, 78639, 54062, 79405, 65605], #[2, 22, 52, 33, 13, 15, 35]),
    (#[91728, 65618, 79441, 77907, 78675, 64826, 65594, 77967], #[2, 20, 35, 25, 14, 31, 53]),
    (#[91728, 66367, 79441, 78591, 78639, 54062, 79405, 77813], #[2, 22, 52, 33, 13, 35, 31]),
    (#[91728, 66367, 79441, 66315, 78639, 54062, 79405, 77871], #[2, 22, 52, 33, 11, 13, 39]),
    (#[91728, 66367, 79441, 66315, 78639, 54062, 79405, 65605], #[2, 22, 52, 33, 11, 13, 15]),
    (#[91728, 65618, 79441, 77907, 78675, 64826, 65594, 78723], #[2, 20, 35, 25, 14, 39, 53]),
    (#[91728, 66367, 79441, 66315, 78639, 54062, 79405, 65561], #[2, 22, 52, 33, 11, 13, 31]),
    (#[91728, 65581, 78663, 104016, 90978, 90886, 90934, 66359], #[3, 4, 38, 50, 23, 53, 57])
  ],
  #[
    (#[91728, 65581, 78663, 104016, 90978, 78615, 90934, 66359], #[3, 4, 38, 50, 21, 23, 57]),
    (#[91728, 65581, 78663, 104016, 90978, 66307, 90934, 66359], #[3, 4, 38, 50, 23, 57, 61]),
    (#[91728, 65581, 78663, 53256, 90978, 65545, 90934, 66359], #[4, 38, 50, 23, 57, 13, 43]),
    (#[91728, 65618, 79441, 77907, 78675, 78583, 78631, 65694], #[2, 20, 35, 25, 15, 38, 53]),
    (#[91728, 65582, 79441, 77871, 78675, 65546, 78631, 78723], #[2, 20, 38, 39, 51, 25, 13]),
    (#[91728, 65524, 78691, 78599, 90978, 66310, 78663, 65496], #[4, 34, 22, 51, 29, 41, 15]),
    (#[91728, 66367, 79441, 78591, 78639, 78539, 79405, 77871], #[2, 22, 52, 33, 35, 29, 39]),
    (#[91728, 66367, 79441, 78591, 78639, 78539, 79405, 65605], #[2, 22, 52, 33, 15, 35, 29]),
    (#[91728, 66367, 79441, 78591, 78639, 78539, 79405, 77813], #[2, 22, 52, 33, 35, 29, 31])
  ],
  #[
    (#[91728, 65618, 79441, 77907, 78675, 64864, 64816, 77967], #[2, 20, 35, 25, 13, 31, 46]),
    (#[91728, 66367, 79441, 78591, 78639, 77101, 79405, 77871], #[2, 22, 52, 33, 35, 39, 61]),
    (#[91728, 66367, 79441, 78591, 78639, 53316, 79405, 65605], #[2, 22, 52, 33, 15, 35, 61]),
    (#[91728, 66367, 79441, 78591, 78639, 77761, 79405, 77813], #[2, 22, 52, 33, 35, 31, 61]),
    (#[91728, 66367, 79441, 66315, 78639, 54026, 79405, 77871], #[2, 22, 52, 33, 11, 29, 39]),
    (#[91728, 66367, 79441, 66315, 78639, 54026, 79405, 65605], #[2, 22, 52, 33, 11, 15, 29]),
    (#[91728, 66367, 79441, 66315, 78639, 54026, 79405, 65561], #[2, 22, 52, 33, 11, 29, 31]),
    (#[91728, 65582, 79441, 77871, 78675, 65546, 78631, 64776], #[2, 20, 38, 51, 25, 13, 47]),
    (#[91728, 66367, 79441, 66315, 78639, 77101, 79405, 77871], #[2, 22, 52, 33, 11, 39, 61])
  ],
  #[
    (#[91728, 66367, 79441, 66315, 78639, 53316, 79405, 65605], #[2, 22, 52, 33, 11, 15, 61]),
    (#[91728, 66367, 79441, 66315, 78639, 53272, 79405, 65561], #[2, 22, 52, 33, 11, 31, 61]),
    (#[91728, 65618, 79441, 77907, 78675, 77137, 78631, 91800], #[2, 7, 20, 35, 25, 29, 38]),
    (#[91728, 65618, 79441, 77907, 78675, 64864, 78631, 91800], #[2, 7, 20, 35, 25, 13, 38]),
    (#[91728, 53344, 78691, 54114, 90978, 66403, 53320, 66455], #[4, 34, 21, 43, 25, 14, 47]),
    (#[91728, 65582, 79441, 77871, 78675, 65546, 78631, 79497], #[2, 20, 23, 38, 51, 25, 13]),
    (#[91728, 65548, 78663, 65496, 90978, 78615, 90934, 66326], #[4, 38, 50, 21, 47, 57, 11]),
    (#[91728, 65582, 79441, 77871, 78675, 65546, 78631, 91800], #[2, 7, 20, 38, 51, 25, 13]),
    (#[91728, 65582, 79441, 77871, 78675, 78583, 78631, 77093], #[2, 20, 38, 51, 25, 31, 53])
  ],
  #[
    (#[91728, 65582, 79441, 77871, 78675, 77819, 78631, 77093], #[2, 20, 38, 51, 25, 29, 31]),
    (#[91728, 65582, 79441, 77871, 78675, 65546, 78631, 77093], #[2, 20, 38, 51, 25, 13, 31]),
    (#[91728, 65582, 79441, 77871, 78675, 77041, 78631, 77093], #[2, 20, 38, 51, 25, 31, 61]),
    (#[91728, 65582, 79441, 77871, 78675, 78583, 78631, 64820], #[2, 20, 38, 51, 25, 15, 53]),
    (#[91728, 65582, 79441, 77871, 78675, 77819, 78631, 64820], #[2, 20, 38, 51, 25, 15, 29]),
    (#[91728, 65582, 79441, 77871, 78675, 65546, 78631, 64820], #[2, 20, 38, 51, 25, 13, 15]),
    (#[91728, 65582, 79441, 77871, 78675, 64768, 78631, 64820], #[2, 20, 38, 51, 25, 15, 61]),
    (#[91728, 65582, 79441, 77871, 78675, 78583, 78631, 78531], #[2, 20, 38, 51, 25, 53, 47]),
    (#[91728, 65582, 79441, 77871, 78675, 77819, 78631, 77049], #[2, 20, 38, 51, 25, 29, 47])
  ],
  #[
    (#[91728, 53308, 78691, 78599, 90978, 66375, 78663, 54086], #[4, 34, 22, 51, 53, 47, 57]),
    (#[91728, 53308, 78691, 66323, 90978, 66375, 78663, 54086], #[4, 34, 22, 53, 43, 47, 57]),
    (#[91728, 53308, 78691, 54018, 90978, 66375, 78663, 54086], #[4, 34, 22, 53, 47, 57, 59]),
    (#[91728, 53308, 78691, 53256, 90978, 66375, 78663, 54086], #[4, 34, 22, 53, 47, 57, 11]),
    (#[91728, 65581, 78663, 78563, 90978, 78615, 90934, 66359], #[4, 38, 50, 21, 23, 43, 57]),
    (#[91728, 65548, 78663, 78563, 90978, 78615, 90934, 66326], #[4, 38, 50, 21, 43, 47, 57]),
    (#[91728, 53248, 78663, 54018, 90978, 66307, 90934, 66359], #[4, 38, 50, 23, 61, 43, 25]),
    (#[91728, 65581, 78663, 54086, 90978, 78615, 90934, 66359], #[4, 38, 50, 21, 23, 57, 59]),
    (#[91728, 65581, 78663, 53292, 90978, 78615, 90934, 66359], #[4, 38, 50, 21, 23, 57, 11])
  ],
  #[
    (#[91728, 53306, 78691, 54114, 90978, 66403, 54082, 66455], #[4, 34, 21, 43, 30, 47, 49]),
    (#[91728, 65548, 78663, 66258, 90978, 78615, 90934, 66326], #[4, 38, 50, 21, 47, 57, 59]),
    (#[91728, 53240, 78691, 66323, 90978, 66375, 78663, 54018], #[4, 34, 22, 53, 43, 31, 57]),
    (#[91728, 65581, 78663, 54086, 90978, 66307, 90934, 66359], #[4, 38, 50, 23, 57, 59, 61]),
    (#[91728, 65581, 78663, 53292, 90978, 66307, 90934, 66359], #[4, 38, 50, 23, 57, 11, 61]),
    (#[91728, 65581, 78663, 54018, 90978, 66307, 90934, 66359], #[4, 38, 50, 23, 57, 61, 43]),
    (#[91728, 65581, 78663, 54086, 90978, 65545, 90934, 66359], #[4, 38, 50, 23, 57, 13, 59]),
    (#[91728, 65581, 78663, 53292, 90978, 65545, 90934, 66359], #[4, 38, 50, 23, 57, 11, 13]),
    (#[91728, 53344, 78691, 54114, 90978, 66403, 53320, 78755], #[4, 34, 21, 23, 43, 25, 14])
  ],
  #[
    (#[91728, 65524, 78691, 78599, 90978, 66310, 78663, 78563], #[4, 34, 22, 51, 29, 31, 41]),
    (#[91728, 65524, 78691, 78599, 90978, 66310, 78663, 66258], #[4, 34, 22, 51, 29, 41, 47]),
    (#[91728, 53306, 78691, 54114, 90978, 66403, 54082, 78755], #[4, 34, 21, 23, 43, 30, 49]),
    (#[91728, 53306, 78691, 54114, 90978, 66403, 54082, 91026], #[4, 34, 21, 39, 43, 30, 49]),
    (#[91728, 53306, 78691, 54114, 90978, 66403, 54082, 91800], #[4, 7, 34, 21, 43, 30, 49]),
    (#[91728, 53248, 78655, 54078, 90942, 66367, 91708, 53324], #[6, 52, 34, 21, 43, 31, 57]),
    (#[91728, 66403, 79441, 79349, 78675, 54098, 79405, 79497], #[2, 20, 22, 23, 33, 13, 51]),
    (#[91728, 66367, 79441, 79349, 78639, 54062, 79405, 79497], #[2, 22, 23, 51, 52, 33, 13]),
    (#[91728, 67153, 79441, 54864, 54096, 55634, 54824, 54924], #[2, 17, 11, 28, 29, 30, 31])
  ],
  #[
    (#[91728, 66403, 79441, 104016, 78675, 54098, 66379, 66479], #[2, 3, 20, 33, 13, 14, 15]),
    (#[91728, 66403, 79441, 77871, 78675, 80209, 78631, 77093], #[2, 20, 21, 33, 38, 51, 31]),
    (#[91728, 66403, 79441, 77907, 78675, 54098, 79405, 79497], #[2, 20, 22, 23, 33, 13, 35]),
    (#[91728, 66403, 79441, 65633, 78675, 54098, 79405, 79497], #[2, 20, 22, 23, 33, 11, 13]),
    (#[91728, 65618, 79441, 77907, 78675, 64864, 65594, 65694], #[2, 20, 35, 25, 13, 14, 15]),
    (#[91728, 66403, 79441, 77907, 78675, 77137, 79405, 79497], #[2, 20, 22, 23, 33, 35, 29]),
    (#[91728, 66403, 79441, 65633, 78675, 53344, 65601, 65701], #[2, 20, 33, 11, 29, 30, 31]),
    (#[91728, 65618, 79441, 77907, 78675, 77137, 79405, 79497], #[2, 20, 22, 23, 35, 25, 29]),
    (#[91728, 65618, 79441, 77907, 78675, 64864, 79405, 79497], #[2, 20, 22, 23, 35, 25, 13])
  ],
  #[
    (#[91728, 53344, 78691, 54114, 90978, 66403, 54082, 54182], #[4, 34, 21, 43, 25, 30, 31]),
    (#[91728, 66367, 79441, 78591, 78639, 78539, 79405, 79497], #[2, 22, 23, 52, 33, 35, 29]),
    (#[91728, 65582, 79441, 77871, 78675, 80209, 78631, 77093], #[2, 20, 21, 38, 51, 25, 31]),
    (#[91728, 66367, 79441, 78591, 78639, 54062, 79405, 79497], #[2, 22, 23, 52, 33, 13, 35]),
    (#[91728, 66367, 79441, 66315, 78639, 54062, 79405, 79497], #[2, 22, 23, 52, 33, 11, 13]),
    (#[91728, 66403, 79441, 77907, 78675, 54098, 78631, 79497], #[2, 20, 23, 33, 13, 35, 38]),
    (#[91728, 66403, 79441, 65633, 78675, 54098, 78631, 79497], #[2, 20, 23, 33, 11, 13, 38]),
    (#[91728, 65618, 79441, 77907, 78675, 64864, 65594, 77967], #[2, 20, 35, 25, 13, 14, 31]),
    (#[91728, 66403, 79441, 65633, 78675, 78583, 78631, 66479], #[2, 20, 33, 11, 15, 38, 53])
  ],
  #[
    (#[91728, 66367, 79441, 78591, 78639, 80173, 79405, 79497], #[2, 22, 23, 52, 33, 35, 53]),
    (#[91728, 66367, 79441, 78591, 78639, 80209, 79405, 77871], #[2, 21, 22, 52, 33, 35, 39]),
    (#[91728, 65618, 79441, 77907, 78675, 64864, 65594, 78723], #[2, 20, 35, 25, 13, 14, 39]),
    (#[91728, 66367, 79441, 66315, 78639, 80173, 79405, 65605], #[2, 22, 52, 33, 11, 15, 53]),
    (#[91728, 65581, 78663, 103266, 90978, 90886, 90934, 66359], #[4, 35, 38, 50, 23, 53, 57]),
    (#[91728, 65581, 78663, 103266, 90978, 78615, 90934, 66359], #[4, 35, 38, 50, 21, 23, 57]),
    (#[91728, 65581, 78663, 103266, 90978, 66307, 90934, 66359], #[4, 35, 38, 50, 23, 57, 61]),
    (#[91728, 65618, 79441, 77907, 78675, 78583, 78631, 77967], #[2, 20, 35, 25, 31, 38, 53]),
    (#[91728, 65582, 79441, 77871, 78675, 77819, 78631, 78723], #[2, 20, 38, 39, 51, 25, 29])
  ],
  #[
    (#[91728, 66403, 79441, 77907, 78675, 77137, 78631, 79497], #[2, 20, 23, 33, 35, 29, 38]),
    (#[91728, 66403, 79441, 65633, 78675, 53344, 65601, 66479], #[2, 20, 33, 11, 15, 29, 30]),
    (#[91728, 66367, 79441, 78591, 78639, 80173, 79405, 91800], #[2, 7, 22, 52, 33, 35, 53]),
    (#[91728, 66367, 79441, 78591, 78639, 80209, 79405, 65605], #[2, 21, 22, 52, 33, 15, 35]),
    (#[91728, 66367, 79441, 66315, 78639, 80209, 79405, 65605], #[2, 21, 22, 52, 33, 11, 15]),
    (#[91728, 66367, 79441, 78591, 78639, 80173, 79405, 80943], #[2, 22, 52, 33, 35, 53, 47]),
    (#[91728, 66367, 79441, 78591, 78639, 80209, 79405, 77813], #[2, 21, 22, 52, 33, 35, 31]),
    (#[91728, 65618, 79441, 77907, 78675, 77137, 78631, 79497], #[2, 20, 23, 35, 25, 29, 38]),
    (#[91728, 65618, 79441, 77907, 78675, 64864, 78631, 79497], #[2, 20, 23, 35, 25, 13, 38])
  ],
  #[
    (#[91728, 53344, 78691, 54114, 90978, 66403, 54082, 66455], #[4, 34, 21, 43, 25, 30, 47]),
    (#[91728, 65582, 79441, 77871, 78675, 77819, 78631, 79497], #[2, 20, 23, 38, 51, 25, 29]),
    (#[91728, 65618, 79441, 77907, 78675, 77137, 77867, 79497], #[2, 20, 23, 35, 25, 29, 30]),
    (#[91728, 65618, 79441, 77907, 78675, 64864, 77867, 79497], #[2, 20, 23, 35, 25, 13, 30]),
    (#[91728, 65581, 78663, 103238, 90978, 66307, 90934, 66359], #[4, 38, 50, 23, 51, 57, 61]),
    (#[91728, 53344, 78691, 54114, 90978, 66403, 54082, 78755], #[4, 34, 21, 23, 43, 25, 30]),
    (#[91728, 53344, 78691, 54114, 90978, 66403, 54082, 91026], #[4, 34, 21, 39, 43, 25, 30]),
    (#[91728, 66403, 79441, 79349, 78675, 54098, 79405, 78723], #[2, 20, 22, 33, 13, 39, 51]),
    (#[91728, 66403, 79441, 104016, 78675, 54098, 78631, 78723], #[2, 3, 20, 33, 13, 38, 39])
  ],
  #[
    (#[91728, 66403, 79441, 79349, 78675, 78775, 79405, 78723], #[2, 20, 22, 33, 39, 51, 61]),
    (#[91728, 67153, 79441, 54864, 66363, 67897, 67129, 65595], #[2, 17, 11, 14, 52, 39, 53]),
    (#[91728, 66403, 79441, 77907, 78675, 77137, 66379, 66479], #[2, 20, 33, 14, 15, 35, 29]),
    (#[91728, 67153, 79441, 54864, 66363, 67897, 67129, 67229], #[2, 17, 11, 14, 15, 52, 53]),
    (#[91728, 66403, 79441, 77907, 78675, 80209, 66379, 66479], #[2, 20, 21, 33, 14, 15, 35]),
    (#[91728, 65618, 79441, 77907, 78675, 77137, 65594, 65694], #[2, 20, 35, 25, 14, 15, 29]),
    (#[91728, 67153, 79441, 54864, 54096, 55634, 67129, 67229], #[2, 17, 11, 14, 15, 28, 29]),
    (#[91728, 66403, 79441, 65633, 78675, 54098, 65601, 65701], #[2, 20, 33, 11, 13, 30, 31]),
    (#[91728, 66403, 79441, 77907, 78675, 80209, 77867, 77967], #[2, 20, 21, 33, 35, 30, 31])
  ],
  #[
    (#[91728, 66403, 79441, 65633, 78675, 54098, 54050, 54150], #[2, 20, 33, 11, 13, 46, 47]),
    (#[91728, 65618, 79441, 77907, 78675, 77137, 77089, 77189], #[2, 20, 35, 25, 29, 46, 47]),
    (#[91728, 66403, 79441, 77907, 78675, 54098, 77867, 77967], #[2, 20, 33, 13, 35, 30, 31]),
    (#[91728, 66403, 79441, 77907, 78675, 54098, 54050, 54150], #[2, 20, 33, 13, 35, 46, 47]),
    (#[91728, 67153, 79441, 54864, 54096, 55634, 79405, 79497], #[2, 17, 11, 22, 23, 28, 29]),
    (#[91728, 66403, 79441, 77907, 78675, 77137, 77089, 77189], #[2, 20, 33, 35, 29, 46, 47]),
    (#[91728, 67153, 79441, 54864, 54096, 55634, 91708, 91800], #[2, 6, 7, 17, 11, 28, 29]),
    (#[91728, 66367, 79441, 79349, 78639, 80173, 79405, 79305], #[2, 22, 51, 31, 52, 33, 53]),
    (#[91728, 66367, 79441, 79349, 78639, 80119, 79405, 79305], #[2, 22, 51, 29, 31, 52, 33])
  ],
  #[
    (#[91728, 65618, 79441, 77907, 78675, 77137, 65594, 77189], #[2, 20, 35, 25, 14, 29, 47]),
    (#[91728, 66403, 79441, 77871, 78675, 78775, 78631, 78723], #[2, 20, 33, 38, 39, 51, 61]),
    (#[91728, 66403, 79441, 77907, 78675, 78583, 78631, 78723], #[2, 20, 33, 35, 38, 39, 53]),
    (#[91728, 66403, 79441, 77871, 78675, 78583, 78631, 78723], #[2, 20, 33, 38, 39, 51, 53]),
    (#[91728, 65618, 79441, 77907, 78675, 77137, 65594, 77967], #[2, 20, 35, 25, 14, 29, 31]),
    (#[91728, 66403, 79441, 65633, 78675, 78583, 78631, 78723], #[2, 20, 33, 11, 38, 39, 53]),
    (#[91728, 66367, 79441, 79349, 78639, 80119, 79405, 79497], #[2, 22, 23, 51, 29, 52, 33]),
    (#[91728, 66367, 79441, 79349, 78639, 80173, 79405, 77871], #[2, 22, 51, 52, 33, 39, 53]),
    (#[91728, 66367, 79441, 78591, 78639, 80173, 79405, 77871], #[2, 22, 52, 33, 35, 39, 53])
  ],
  #[
    (#[91728, 65618, 79441, 77907, 78675, 77137, 65594, 78723], #[2, 20, 35, 25, 14, 29, 39]),
    (#[91728, 66367, 79441, 66315, 78639, 80173, 79405, 77871], #[2, 22, 52, 33, 11, 39, 53]),
    (#[91728, 65581, 78663, 103238, 90978, 103186, 90934, 66359], #[4, 38, 50, 23, 51, 29, 57]),
    (#[91728, 65581, 78663, 103238, 90978, 90886, 90934, 66359], #[4, 38, 50, 23, 51, 53, 57]),
    (#[91728, 65581, 78663, 103238, 90978, 78615, 90934, 66359], #[4, 38, 50, 21, 23, 51, 57]),
    (#[91728, 65618, 79441, 77907, 78675, 78583, 78631, 78723], #[2, 20, 35, 25, 38, 39, 53]),
    (#[91728, 65582, 79441, 77871, 78675, 78583, 78631, 78723], #[2, 20, 38, 39, 51, 25, 53]),
    (#[91728, 66367, 79441, 79349, 78639, 80119, 79405, 80067], #[2, 22, 51, 29, 47, 52, 33]),
    (#[91728, 66403, 79441, 77871, 78675, 54098, 78631, 78723], #[2, 20, 33, 13, 38, 39, 51])
  ],
  #[
    (#[91728, 66403, 79441, 77907, 78675, 54098, 78631, 78723], #[2, 20, 33, 13, 35, 38, 39]),
    (#[91728, 66403, 79441, 65633, 78675, 54098, 78631, 78723], #[2, 20, 33, 11, 13, 38, 39]),
    (#[91728, 65618, 79441, 77907, 78675, 64864, 77867, 77967], #[2, 20, 35, 25, 13, 30, 31]),
    (#[91728, 66403, 79441, 77907, 78675, 77137, 78631, 78723], #[2, 20, 33, 35, 29, 38, 39]),
    (#[91728, 66403, 79441, 65633, 78675, 54098, 65601, 66479], #[2, 20, 33, 11, 13, 15, 30]),
    (#[91728, 66403, 79441, 65633, 78675, 53344, 66379, 66479], #[2, 20, 33, 11, 14, 15, 29]),
    (#[91728, 66367, 79441, 79349, 78639, 80119, 79405, 91800], #[2, 7, 22, 51, 29, 52, 33]),
    (#[91728, 66367, 79441, 79349, 78639, 80173, 79405, 65605], #[2, 22, 51, 52, 33, 15, 53]),
    (#[91728, 66367, 79441, 78591, 78639, 80173, 79405, 65605], #[2, 22, 52, 33, 15, 35, 53])
  ],
  #[
    (#[91728, 66367, 79441, 78591, 78639, 80173, 79405, 77813], #[2, 22, 52, 33, 35, 31, 53]),
    (#[91728, 65618, 79441, 77907, 78675, 77137, 78631, 78723], #[2, 20, 35, 25, 29, 38, 39]),
    (#[91728, 65618, 79441, 77907, 78675, 64864, 78631, 78723], #[2, 20, 35, 25, 13, 38, 39]),
    (#[91728, 53344, 78691, 54114, 90978, 66403, 66355, 66455], #[4, 34, 21, 43, 25, 46, 47]),
    (#[91728, 66403, 79441, 77871, 78675, 54098, 78631, 66479], #[2, 20, 33, 13, 15, 38, 51]),
    (#[91728, 66403, 79441, 77871, 78675, 80209, 78631, 78723], #[2, 20, 21, 33, 38, 39, 51]),
    (#[91728, 66403, 79441, 65633, 78675, 54098, 66379, 78723], #[2, 20, 33, 11, 13, 14, 39]),
    (#[91728, 65618, 79441, 77907, 78675, 64864, 77867, 78723], #[2, 20, 35, 25, 13, 30, 39]),
    (#[91728, 66403, 79441, 65633, 78675, 54091, 66379, 65701], #[2, 20, 33, 11, 14, 31, 53])
  ],
  #[
    (#[91728, 66403, 79441, 65633, 78675, 54091, 66379, 66479], #[2, 20, 33, 11, 14, 15, 53]),
    (#[91728, 66403, 79441, 65633, 78675, 54091, 66379, 78723], #[2, 20, 33, 11, 14, 39, 53]),
    (#[91728, 66403, 79441, 65633, 78675, 53344, 66379, 78723], #[2, 20, 33, 11, 14, 29, 39]),
    (#[91728, 65618, 79441, 77907, 78675, 77099, 77867, 65694], #[2, 20, 35, 25, 15, 30, 53]),
    (#[91728, 65618, 79441, 77907, 78675, 77099, 77867, 77967], #[2, 20, 35, 25, 30, 31, 53]),
    (#[91728, 65618, 79441, 77907, 78675, 77099, 77867, 78723], #[2, 20, 35, 25, 30, 39, 53]),
    (#[91728, 66403, 79441, 77907, 78675, 54098, 77867, 78723], #[2, 20, 33, 13, 35, 30, 39]),
    (#[91728, 66403, 79441, 77907, 78675, 77137, 77867, 78723], #[2, 20, 33, 35, 29, 30, 39]),
    (#[91728, 66403, 79441, 65633, 78675, 54098, 54050, 66479], #[2, 20, 33, 11, 13, 15, 46])
  ],
  #[
    (#[91728, 65618, 79441, 77907, 78675, 77137, 77089, 77967], #[2, 20, 35, 25, 29, 31, 46]),
    (#[91728, 65618, 79441, 77907, 78675, 77137, 77867, 78723], #[2, 20, 35, 25, 29, 30, 39]),
    (#[91728, 53344, 78691, 54114, 90978, 66403, 66355, 78755], #[4, 34, 21, 23, 43, 25, 46]),
    (#[91728, 65618, 79441, 77907, 78675, 77137, 77089, 78723], #[2, 20, 35, 25, 29, 39, 46]),
    (#[91728, 66367, 79441, 79349, 78639, 80119, 79405, 77871], #[2, 22, 51, 29, 52, 33, 39]),
    (#[91728, 65581, 78663, 103175, 90978, 90886, 90934, 66359], #[4, 38, 50, 23, 53, 43, 57]),
    (#[91728, 66367, 79441, 79349, 78639, 80119, 79405, 65605], #[2, 22, 51, 29, 52, 33, 15]),
    (#[91728, 66403, 79441, 77907, 78675, 54091, 66379, 66479], #[2, 20, 33, 14, 15, 35, 53]),
    (#[91728, 66403, 79441, 77907, 78675, 54098, 66379, 66479], #[2, 20, 33, 13, 14, 15, 35])
  ],
  #[
    (#[91728, 66403, 79441, 65633, 78675, 54098, 66379, 66479], #[2, 20, 33, 11, 13, 14, 15]),
    (#[91728, 66403, 79441, 77907, 78675, 54098, 54050, 66479], #[2, 20, 33, 13, 15, 35, 46]),
    (#[91728, 66403, 79441, 77907, 78675, 77137, 77867, 77967], #[2, 20, 33, 35, 29, 30, 31]),
    (#[91728, 66403, 79441, 77907, 78675, 77137, 77089, 77967], #[2, 20, 33, 35, 29, 31, 46]),
    (#[91728, 65618, 79441, 77907, 78675, 77137, 77867, 77967], #[2, 20, 35, 25, 29, 30, 31]),
    (#[91728, 67153, 79441, 54864, 66401, 67939, 67129, 67229], #[2, 17, 11, 12, 13, 14, 15]),
    (#[91728, 66403, 79441, 77907, 78675, 80209, 78631, 78723], #[2, 20, 21, 33, 35, 38, 39]),
    (#[91728, 66403, 79441, 77907, 78675, 80209, 78631, 79497], #[2, 20, 21, 23, 33, 35, 38]),
    (#[91728, 67153, 79441, 54864, 66401, 67939, 79405, 79497], #[2, 17, 11, 12, 13, 22, 23])
  ]
]

instance gridHingeDecidable (g : Facet → GridPlacement) (a b : Facet) :
    Decidable (gridHinge g a b) := by
  unfold gridHinge
  split <;> infer_instance

def permOfCode : ℕ → Equiv.Perm (Fin 3)
  | 0 => Equiv.refl _
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  | 4 => (Equiv.swap 0 2).trans (Equiv.swap 0 1)
  | _ => Equiv.swap 0 2

def decodeNetFrame (v : ℕ) : GridPlacement where
  corner k := (((v / (48 * 16 ^ (2 - k.val))) % 16 : ℕ) : ℤ) - 7
  axis := permOfCode (v / 8 % 6)
  sign k := decide (v / 2 ^ k.val % 2 = 1)

def facetNumber (a : Facet) : ℕ := 2 * a.1.val + a.2.toNat

def facetOfNumber (n : ℕ) : Facet := (Fin.ofNat 4 (n / 2), n % 2 == 1)

def tableRow (i : Fin 261) : Array ℕ × Array ℕ :=
  (netTable[i.val / 9]!)[i.val % 9]!

def tableNet (i : Fin 261) (a : Facet) : GridPlacement :=
  decodeNetFrame ((tableRow i).1[facetNumber a]!)

def tableTree (i : Fin 261) : List (Facet × Facet) :=
  (tableRow i).2.toList.map (fun v => (facetOfNumber (v / 8), facetOfNumber (v % 8)))

def checkTree (g : Facet → GridPlacement) : List Facet → List (Facet × Facet) → Bool
  | visited, [] => allFacets.all visited.contains
  | visited, (a,b) :: es =>
    visited.contains a && decide (gridHinge g a b) && decide (gridHinge g b a) &&
      checkTree g (b :: visited) es

theorem reach_of_checkTree (g : Facet → GridPlacement) (es : List (Facet × Facet))
    (visited : List Facet)
    (hr : ∀ a ∈ visited, Relation.ReflTransGen (gridHinge g) rootFacet a ∧
      Relation.ReflTransGen (gridHinge g) a rootFacet)
    (h : checkTree g visited es = true) :
    ∀ a, Relation.ReflTransGen (gridHinge g) rootFacet a ∧
      Relation.ReflTransGen (gridHinge g) a rootFacet := by
  induction es generalizing visited with
  | nil =>
    intro a
    exact hr a (by simpa using List.all_eq_true.mp h a (mem_allFacets a))
  | cons e es ih =>
    obtain ⟨a, b⟩ := e
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha, hab⟩, hba⟩, hcheck⟩ := h
    apply ih (b :: visited) _ hcheck
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨hra, har⟩ := hr a (by simpa using ha)
      exact ⟨hra.tail hab, har.head hba⟩
    · exact hr x hx

def checkNet (i : Fin 261) : Bool :=
  decide (∀ a b : Facet, (tableNet i a).corner = (tableNet i b).corner → a = b) &&
    checkTree (tableNet i) [rootFacet] (tableTree i)

theorem tableNet_valid_of_check {i : Fin 261} (h : checkNet i = true) :
    IsGridUnfolding (tableNet i) := by
  simp only [checkNet, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, ht⟩ := h
  refine ⟨hd, ?_⟩
  have hr := reach_of_checkTree (tableNet i) (tableTree i) [rootFacet]
    (by
      intro a ha
      have ha' : a = rootFacet := by simpa using ha
      subst a
      exact ⟨.refl, .refl⟩) ht
  exact fun a b => (hr a).2.trans (hr b).1

def netCorners (g : Facet → GridPlacement) : Finset Grid :=
  Finset.univ.image (fun a => (g a).corner)

theorem solid_netCorners (g : Facet → GridPlacement) :
    solid (netCorners g) = unfoldingSolid (fun a => (g a).realize) := by
  ext x
  simp only [solid, netCorners, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and,
    unfoldingSolid, GridPlacement.realize, frame_cube]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, hx⟩
    exact ⟨a, hx⟩
  · rintro ⟨a, ha⟩
    exact ⟨(g a).corner, ⟨a, rfl⟩, ha⟩

theorem solid_injective : Function.Injective solid := by
  intro cs ds he
  suffices findCell : ∀ (cs ds : Finset Grid), solid cs ⊆ solid ds → cs ⊆ ds by
    exact Finset.Subset.antisymm (findCell cs ds (le_of_eq he)) (findCell ds cs (le_of_eq he.symm))
  intro cs ds hs c hc
  let x : Space := WithLp.toLp 2 (fun k => (c k : ℝ) + 1 / 2)
  have hc' : x ∈ cell c := by
    intro k
    change (c k : ℝ) ≤ (c k : ℝ) + 1 / 2 ∧ (c k : ℝ) + 1 / 2 ≤ (c k : ℝ) + 1
    constructor <;> linarith
  obtain ⟨d, hd, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_iUnion₂.mpr ⟨c, hc, hc'⟩))
  have hcd : c = d := by
    funext k
    have hh := hx k
    change (d k : ℝ) ≤ (c k : ℝ) + 1 / 2 ∧ (c k : ℝ) + 1 / 2 ≤ (d k : ℝ) + 1 at hh
    have hl : (d k : ℝ) < (c k : ℝ) + 1 := by linarith [hh.1]
    have hr : (c k : ℝ) < (d k : ℝ) + 1 := by linarith [hh.2]
    have hl' : d k < c k + 1 := by exact_mod_cast hl
    have hr' : c k < d k + 1 := by exact_mod_cast hr
    omega
  exact hcd.symm ▸ hd

def mapCorner (m : GridPlacement) (c : Grid) : Grid :=
  fun k => m.corner k + if m.sign k then -c (m.axis k) else c (m.axis k)

theorem mapCorner_injective (m : GridPlacement) : Function.Injective (mapCorner m) := by
  intro c d h
  funext k
  have he := congrFun h (m.axis.symm k)
  simp only [mapCorner, Equiv.apply_symm_apply, add_right_inj] at he
  cases hs : m.sign (m.axis.symm k) <;> simpa [hs] using he

theorem corners_followedBy (g : Facet → GridPlacement) (m : GridPlacement) :
    netCorners (fun a => (g a).followedBy m) = (netCorners g).image (mapCorner m) := by
  rw [netCorners, netCorners, Finset.image_image]
  rfl

theorem transformed_net_corners {g q : Facet → GridPlacement} {m : Placement}
    (hm : unfoldingSolid (fun a => (g a).realize) =
      m '' unfoldingSolid (fun a => (q a).realize)) :
    ∃ gm : GridPlacement, netCorners g = (netCorners q).image (mapCorner gm) := by
  have hn : (netCorners q).Nonempty :=
    Finset.Nonempty.image Finset.univ_nonempty _
  have hh : solid (netCorners g) = m '' solid (netCorners q) := by
    simpa only [solid_netCorners] using hm
  obtain ⟨gm, rfl⟩ := grid_motion hn hh
  refine ⟨gm, solid_injective ?_⟩
  rw [← corners_followedBy, solid_netCorners, solid_netCorners]
  simpa only [GridPlacement.realize_followedBy, unfoldingSolid_postcomp] using hm

def gridDistance (c d : Grid) : ℕ :=
  (∑ k, (c k - d k) ^ 2).toNat

theorem gridDistance_map (m : GridPlacement) (c d : Grid) :
    gridDistance (mapCorner m c) (mapCorner m d) = gridDistance c d := by
  unfold gridDistance
  congr 1
  calc
    _ = ∑ k, (c (m.axis k) - d (m.axis k)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      cases h : m.sign k <;> simp only [mapCorner, h, Bool.false_eq_true, if_false, if_true] <;> ring
    _ = _ := Equiv.sum_comp m.axis (fun k => (c k - d k) ^ 2)

def cellSignature (cs : Finset Grid) (c : Grid) : ℕ :=
  ∑ d ∈ cs, 9 ^ gridDistance c d

def shapeSignature (cs : Finset Grid) : List ℕ :=
  (cs.val.map (cellSignature cs)).sort (· ≤ ·)

theorem shapeSignature_map (m : GridPlacement) (cs : Finset Grid) :
    shapeSignature (cs.image (mapCorner m)) = shapeSignature cs := by
  let f : Grid ↪ Grid := ⟨mapCorner m, mapCorner_injective m⟩
  have him : cs.map f = cs.image (mapCorner m) := Finset.map_eq_image f cs
  have hsig (c : Grid) : cellSignature (cs.map f) (f c) = cellSignature cs c := by
    rw [cellSignature, Finset.sum_map, cellSignature]
    apply Finset.sum_congr rfl
    intro d _
    rw [show gridDistance (f c) (f d) = gridDistance c d from gridDistance_map m c d]
  rw [← him]
  change ((cs.val.map f).map (cellSignature (cs.map f))).sort (· ≤ ·) =
    (cs.val.map (cellSignature cs)).sort (· ≤ ·)
  rw [Multiset.map_map]
  simp only [Function.comp_apply, hsig]

theorem signature_of_congruent_nets {g q : Facet → GridPlacement} {m : Placement}
    (hm : unfoldingSolid (fun a => (g a).realize) =
      m '' unfoldingSolid (fun a => (q a).realize)) :
    shapeSignature (netCorners g) = shapeSignature (netCorners q) := by
  obtain ⟨gm, h⟩ := transformed_net_corners hm
  rw [h, shapeSignature_map]

def recoverGrid (p : PartialGrid) (a : Facet) : GridPlacement :=
  (p a).getD GridPlacement.identity

def anchoredMatch (g q : Facet → GridPlacement) : Prop :=
  ∃ (a : Facet) (e : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool),
    netCorners g = (netCorners q).image (mapCorner
      ⟨(g a).corner - mapCorner ⟨0, e, s⟩ (q rootFacet).corner, e, s⟩)

theorem anchoredMatch_congruent {g q : Facet → GridPlacement} (h : anchoredMatch g q) :
    ∃ move : Placement, unfoldingSolid (fun a => (g a).realize) =
      move '' unfoldingSolid (fun a => (q a).realize) := by
  obtain ⟨a, e, s, h⟩ := h
  let m : GridPlacement := ⟨(g a).corner - mapCorner ⟨0, e, s⟩ (q rootFacet).corner, e, s⟩
  have hc : netCorners g = netCorners (fun b => (q b).followedBy m) := by
    rw [corners_followedBy]
    exact h
  have hs := congrArg solid hc
  refine ⟨m.realize, ?_⟩
  simpa only [solid_netCorners, GridPlacement.realize_followedBy, unfoldingSolid_postcomp] using hs

theorem congruence_under_target_image (t : Placement) (s u : Set Space) :
    (∃ m : Placement, t '' s = m '' u) ↔ ∃ m : Placement, s = m '' u := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m.trans t.symm, ?_⟩
    rw [show (m.trans t.symm) '' u = t.symm '' (m '' u) by rw [Set.image_image]; rfl,
      ← hm, Set.image_image]
    simp
  · rintro ⟨m, rfl⟩
    exact ⟨m.trans t, by rw [Set.image_image]; rfl⟩

def posedNet (pose : Fin 261 → GridPlacement) (i : Fin 261) (a : Facet) : GridPlacement :=
  (tableNet i a).followedBy (pose i)

def representativeCertificate (search : List PartialGrid) : Prop :=
  (∀ i, IsGridUnfolding (tableNet i)) ∧
  Function.Injective (fun i : Fin 261 => shapeSignature (netCorners (tableNet i))) ∧
  (∀ p ∈ search, ∃ i : Fin 261, anchoredMatch (tableNet i) (recoverGrid p))

def packingCertificate : Prop :=
  ∃ (m n l : ℕ) (period : Grid →+ (ZMod m × ZMod n × ZMod l))
    (pose : Fin 261 → GridPlacement),
    Function.Bijective (fun ia : Fin 261 × Facet => period (posedNet pose ia.1 ia.2).corner)

set_option maxRecDepth 4096 in
theorem assembly_of_certificates
    (search : List PartialGrid)
    (complete : ∀ r : NormalizedUnfolding, (fun a => some (r.val a)) ∈ search)
    (representatives : representativeCertificate search) (pack : packingCertificate) :
    type_of% @OMA.S_mo_420028.main := by
  obtain ⟨valid, distinct, cover⟩ := representatives
  obtain ⟨m, n, l, period, pose, residues⟩ := pack
  let g := posedNet pose
  let corner (i : Fin 261) (a : Facet) := (g i a).corner
  let axis (i : Fin 261) (a : Facet) := (g i a).axis
  let sign (i : Fin 261) (a : Facet) := (g i a).sign
  refine result_of_quotient_frames period corner axis sign residues ?_ ?_
    (quotient_connected period corner residues)
  · intro i
    have h := (grid_unfolding_iff _).mp (valid i)
    have h' := unfolding_postcomp _ (pose i).realize h
    change ∀ a b, Relation.ReflTransGen (hinge (fun a => (g i a).realize)) a b
    simpa only [g, posedNet, GridPlacement.realize_followedBy] using h'.2
  · intro q hq
    obtain ⟨r, motion, hr⟩ := normalize_unfolding q hq
    have hsolid : unfoldingSolid (fun a => (r.val a).realize) = motion '' unfoldingSolid q := by
      simp only [hr, unfoldingSolid_postcomp]
    have hc := cover (fun a => some (r.val a)) (complete r)
    obtain ⟨i, hi⟩ := hc
    have hcong : ∃ t : Placement, unfoldingSolid (fun a => (tableNet i a).realize) =
        t '' unfoldingSolid (fun a => (r.val a).realize) := anchoredMatch_congruent hi
    have hiff (j : Fin 261) :
        (∃ t : Placement, unfoldingSolid (fun a => (g j a).realize) = t '' unfoldingSolid q) ↔
        (∃ t : Placement, unfoldingSolid (fun a => (tableNet j a).realize) =
          t '' unfoldingSolid (fun a => (r.val a).realize)) := by
      simp only [g, posedNet, GridPlacement.realize_followedBy, unfoldingSolid_postcomp]
      rw [congruence_under_target_image, congruence_under_image motion hsolid]
    change ∃! j : Fin 261, ∃ t : Placement,
      unfoldingSolid (fun a => (g j a).realize) = t '' unfoldingSolid q
    refine ⟨i, (hiff i).mpr hcong, ?_⟩
    intro j hj
    obtain ⟨t, ht⟩ := (hiff j).mp hj
    obtain ⟨u, hu⟩ := hcong
    exact distinct ((signature_of_congruent_nets ht).trans (signature_of_congruent_nets hu).symm)

theorem congruent_anchoredMatch {g q : Facet → GridPlacement}
    (h : ∃ move : Placement, unfoldingSolid (fun a => (g a).realize) =
      move '' unfoldingSolid (fun a => (q a).realize)) : anchoredMatch g q := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨gm, he⟩ := transformed_net_corners hm
  have hr : (q rootFacet).corner ∈ netCorners q :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hc : mapCorner gm (q rootFacet).corner ∈ netCorners g := by
    rw [he]
    exact Finset.mem_image_of_mem _ hr
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hc
  refine ⟨a, gm.axis, gm.sign, ?_⟩
  have hcorner : (g a).corner - mapCorner ⟨0, gm.axis, gm.sign⟩ (q rootFacet).corner =
      gm.corner := by
    rw [ha]
    funext k
    simp [mapCorner]
  rw [hcorner]
  exact he

def netBlock (b : Fin 29) (i : Fin 9) : Fin 261 :=
  ⟨b.val * 9 + i.val, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block0 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 0 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block1 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 1 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block2 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 2 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block3 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 3 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block4 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 4 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block5 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 5 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block6 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 6 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block7 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 7 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block8 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 8 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block9 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 9 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block10 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 10 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block11 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 11 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block12 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 12 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block13 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 13 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block14 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 14 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block15 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 15 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block16 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 16 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block17 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 17 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block18 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 18 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block19 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 19 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block20 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 20 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block21 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 21 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block22 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 22 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block23 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 23 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block24 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 24 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block25 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 25 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block26 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 26 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block27 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 27 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkNet_block28 :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock 28 i)).all id = true := by decide +kernel
theorem checkNet_block (b : Fin 29) :
    (List.ofFn fun i : Fin 9 => checkNet (netBlock b i)).all id = true := by
  fin_cases b
  · exact checkNet_block0
  · exact checkNet_block1
  · exact checkNet_block2
  · exact checkNet_block3
  · exact checkNet_block4
  · exact checkNet_block5
  · exact checkNet_block6
  · exact checkNet_block7
  · exact checkNet_block8
  · exact checkNet_block9
  · exact checkNet_block10
  · exact checkNet_block11
  · exact checkNet_block12
  · exact checkNet_block13
  · exact checkNet_block14
  · exact checkNet_block15
  · exact checkNet_block16
  · exact checkNet_block17
  · exact checkNet_block18
  · exact checkNet_block19
  · exact checkNet_block20
  · exact checkNet_block21
  · exact checkNet_block22
  · exact checkNet_block23
  · exact checkNet_block24
  · exact checkNet_block25
  · exact checkNet_block26
  · exact checkNet_block27
  · exact checkNet_block28

theorem tableNet_valid (i : Fin 261) : IsGridUnfolding (tableNet i) := by
  let b : Fin 29 := ⟨i.val / 9, by omega⟩
  let j : Fin 9 := ⟨i.val % 9, Nat.mod_lt _ (by decide +kernel)⟩
  have he : netBlock b j = i := by
    apply Fin.ext
    dsimp [netBlock, b, j]
    omega
  apply tableNet_valid_of_check
  rw [← he]
  exact List.all_eq_true.mp (checkNet_block b) _ (List.mem_ofFn.mpr ⟨j, rfl⟩)

def coveringPoses : Array (ℤ × ℕ × ℕ) :=
#[
  (104, 5, 4), (133, 5, 3), (136, 3, 7), (163, 5, 3), (170, 3, 7), (195, 3, 3),
  (200, 5, 7), (230, 4, 1), (232, 4, 7), (250, 1, 7), (265, 5, 7), (135, 2, 4),
  (280, 2, 6), (304, 1, 2), (323, 1, 0), (330, 1, 7), (358, 3, 0), (371, 1, 0),
  (389, 1, 0), (405, 2, 0), (416, 2, 1), (226, 2, 1), (424, 0, 7), (440, 5, 6),
  (456, 0, 7), (483, 4, 1), (499, 5, 1), (515, 3, 2), (520, 3, 5), (539, 2, 5),
  (559, 2, 4), (32, 4, 3), (568, 2, 6), (584, 4, 7), (605, 0, 5), (625, 4, 3),
  (633, 1, 6), (659, 5, 0), (667, 1, 5), (691, 0, 0), (700, 2, 4), (713, 3, 7),
  (103, 3, 3), (729, 5, 5), (747, 2, 7), (763, 0, 5), (777, 0, 6), (799, 1, 2),
  (821, 2, 0), (827, 1, 7), (851, 1, 2), (856, 0, 3), (875, 1, 5), (888, 1, 7),
  (904, 3, 7), (932, 3, 2), (171, 5, 4), (236, 2, 6), (938, 2, 7), (955, 2, 7),
  (973, 3, 3), (985, 2, 7), (1013, 3, 3), (138, 1, 6), (540, 0, 7), (1016, 0, 3),
  (708, 2, 3), (1034, 2, 5), (1062, 2, 0), (934, 5, 1), (1075, 2, 1), (750, 3, 6),
  (1091, 0, 0), (1093, 2, 1), (310, 3, 1), (1108, 4, 0), (1126, 4, 0), (666, 3, 6),
  (1128, 4, 6), (1145, 3, 5), (1173, 0, 1), (1178, 1, 6), (1207, 1, 0), (1208, 3, 5),
  (1237, 1, 1), (1240, 5, 5), (1151, 0, 6), (1270, 0, 0), (1285, 0, 1), (662, 1, 1),
  (1288, 1, 7), (1306, 4, 5), (1327, 0, 4), (1261, 1, 6), (1338, 3, 6), (1363, 1, 1),
  (533, 3, 1), (1373, 2, 5), (966, 1, 1), (1397, 0, 0), (61, 0, 6), (267, 1, 5),
  (249, 3, 7), (1412, 2, 0), (1302, 1, 1), (92, 4, 0), (1429, 0, 1), (1436, 5, 3),
  (1063, 5, 1), (1125, 5, 2), (1448, 3, 5), (343, 0, 0), (1398, 2, 1), (1467, 3, 6),
  (1485, 0, 5), (380, 5, 5), (1511, 5, 1), (855, 5, 1), (1525, 3, 1), (1541, 2, 1),
  (1557, 2, 0), (949, 5, 2), (782, 3, 5), (84, 4, 6), (1575, 5, 1), (1589, 3, 1),
  (716, 0, 5), (693, 0, 2), (998, 3, 3), (196, 5, 2), (1604, 5, 2), (107, 3, 5),
  (295, 3, 1), (1609, 1, 7), (1638, 5, 3), (1642, 2, 6), (487, 2, 0), (1657, 1, 7),
  (1498, 1, 7), (1674, 0, 6), (1688, 4, 7), (1718, 4, 1), (1228, 1, 6), (1481, 1, 7),
  (792, 3, 7), (1030, 3, 2), (1721, 5, 5), (1739, 0, 7), (0, 4, 6), (55, 2, 4),
  (1766, 4, 0), (1782, 5, 0), (1572, 3, 2), (1790, 3, 3), (1772, 0, 7), (1733, 0, 5),
  (47, 3, 2), (1803, 3, 7), (1821, 3, 6), (1700, 3, 2), (1522, 0, 4), (1832, 1, 7),
  (1817, 4, 7), (615, 0, 4), (1347, 0, 0), (1274, 4, 7), (1189, 4, 0), (318, 1, 7),
  (1849, 0, 7), (1871, 2, 0), (1330, 0, 6), (1880, 0, 3), (1901, 5, 3), (1005, 4, 5),
  (518, 1, 0), (465, 3, 4), (1923, 2, 1), (1910, 1, 3), (887, 5, 1), (1580, 3, 6),
  (775, 5, 1), (1242, 5, 7), (1655, 3, 3), (1935, 4, 5), (1613, 4, 7), (730, 1, 7),
  (426, 3, 7), (1944, 0, 7), (1172, 1, 2), (1659, 4, 7), (1368, 4, 7), (1961, 1, 6),
  (823, 5, 1), (1450, 3, 7), (839, 4, 1), (630, 5, 3), (1978, 2, 4), (1894, 4, 4),
  (1927, 4, 1), (455, 3, 0), (1446, 3, 3), (1134, 4, 6), (1992, 0, 3), (1952, 3, 4),
  (892, 2, 6), (1879, 5, 1), (1194, 1, 7), (1414, 1, 1), (1982, 5, 6), (1742, 3, 3),
  (913, 3, 4), (155, 2, 7), (1798, 3, 3), (210, 1, 1), (1934, 5, 5), (2018, 4, 1),
  (2007, 3, 3), (864, 0, 7), (1967, 4, 5), (2025, 1, 6), (647, 0, 4), (72, 1, 7),
  (2048, 5, 2), (567, 0, 2), (2057, 4, 7), (1418, 1, 7), (1110, 1, 3), (1314, 0, 6),
  (1802, 3, 6), (2073, 5, 4), (2022, 2, 0), (2058, 3, 7), (582, 2, 0), (1067, 3, 5),
  (1213, 1, 7), (69, 5, 0), (1046, 1, 1), (2087, 0, 0), (392, 1, 7), (1752, 1, 7),
  (1708, 1, 7), (2038, 0, 0), (1352, 3, 7), (23, 2, 4), (1852, 1, 6), (349, 5, 5),
  (1543, 5, 0), (1681, 2, 5), (1554, 3, 4), (1600, 1, 2), (412, 4, 7), (2046, 1, 7),
  (503, 2, 4), (1479, 5, 0), (1847, 1, 2), (375, 4, 0), (970, 1, 7), (4, 5, 7),
  (594, 1, 2), (1629, 5, 7), (41, 5, 3)
]

def coverOwnerBlock0 : Array ℕ := #[1184, 1190, 1186, 1191, 2056, 1188, 1187, 1185, 2058, 1189, 2061, 2063, 2057, 2062, 2060, 1951, 2059, 1945, 1949, 1947, 1948, 1946, 1950, 1944, 253, 254, 251, 255, 249, 2083, 252, 2085]
def coverOwnerBlock1 : Array ℕ := #[248, 2081, 250, 2084, 2087, 2082, 2086, 1255, 1249, 2080, 1251, 1250, 1252, 1254, 1253, 1248, 1197, 1199, 1193, 1195, 1196, 1194, 1885, 1192, 1198, 1883, 1886, 1881, 802, 800, 804, 1884]
def coverOwnerBlock2 : Array ℕ := #[1887, 1882, 806, 801, 803, 1880, 807, 805, 1768, 1770, 845, 847, 1775, 1772, 1769, 841, 1774, 843, 1771, 1773, 984, 846, 844, 990, 988, 986, 842, 991, 840, 987, 989, 985]
def coverOwnerBlock3 : Array ℕ := #[341, 343, 337, 338, 339, 342, 340, 336, 0, 1054, 1052, 1048, 2, 5, 1050, 7, 1, 4, 1053, 6, 3, 1049, 1051, 1055, 13, 11, 14, 95, 12, 9, 15, 89]
def coverOwnerBlock4 : Array ℕ := #[91, 10, 93, 94, 90, 8, 92, 88, 16, 506, 504, 510, 18, 509, 505, 508, 17, 507, 23, 511, 19, 21, 22, 20, 31, 29, 30, 1688, 1692, 25, 1691, 26]
def coverOwnerBlock5 : Array ℕ := #[1694, 28, 1690, 24, 1695, 1689, 1693, 27, 39, 452, 32, 448, 38, 450, 34, 36, 35, 453, 449, 33, 454, 451, 455, 37, 45, 1038, 1035, 1033, 41, 43, 1037, 42]
def coverOwnerBlock6 : Array ℕ := #[44, 47, 1034, 40, 1032, 46, 1036, 1039, 48, 1707, 1705, 1709, 50, 1710, 52, 1708, 51, 1711, 1704, 1706, 49, 55, 53, 54, 61, 174, 169, 175, 59, 171, 57, 173]
def coverOwnerBlock7 : Array ℕ := #[60, 170, 168, 172, 58, 63, 56, 62, 64, 459, 66, 460, 456, 461, 68, 462, 65, 458, 457, 463, 67, 71, 69, 70, 79, 816, 72, 74, 78, 818, 820, 76]
def coverOwnerBlock8 : Array ℕ := #[822, 819, 821, 75, 73, 817, 823, 77, 87, 80, 86, 808, 810, 82, 814, 84, 812, 83, 811, 809, 813, 81, 815, 85, 96, 100, 98, 97, 1061, 101, 102, 1059]
def coverOwnerBlock9 : Array ℕ := #[1057, 1062, 99, 1058, 1060, 1063, 103, 1056, 595, 109, 105, 108, 597, 599, 593, 106, 104, 594, 110, 107, 111, 598, 592, 596, 119, 1343, 117, 113, 116, 1341, 1336, 1338]
def coverOwnerBlock10 : Array ℕ := #[118, 1342, 114, 112, 115, 1340, 1337, 1339, 891, 123, 120, 122, 889, 126, 895, 893, 894, 124, 121, 125, 890, 892, 127, 888, 135, 133, 134, 1964, 129, 1960, 1967, 1962]
def coverOwnerBlock11 : Array ℕ := #[131, 132, 130, 1965, 1966, 1961, 128, 1963, 2046, 2045, 141, 137, 140, 2043, 2047, 2041, 142, 2044, 138, 136, 143, 2042, 139, 2040, 149, 151, 924, 926, 920, 145, 148, 922]
def coverOwnerBlock12 : Array ℕ := #[925, 921, 150, 927, 146, 144, 147, 923, 1904, 1906, 155, 153, 159, 1908, 154, 1911, 158, 1907, 1905, 1910, 156, 152, 157, 1909, 163, 167, 161, 162, 2000, 166, 2002, 165]
def coverOwnerBlock13 : Array ℕ := #[160, 164, 2004, 2007, 2001, 2006, 2003, 2005, 176, 178, 1488, 180, 177, 181, 1490, 182, 1495, 179, 1489, 183, 1494, 1493, 1491, 1492, 184, 191, 187, 190, 186, 188, 1593, 1595]
def coverOwnerBlock14 : Array ℕ := #[1598, 185, 1596, 1594, 1599, 189, 1597, 1592, 192, 194, 1403, 196, 193, 195, 1406, 198, 1404, 1400, 1402, 197, 1405, 1401, 1407, 199, 207, 203, 205, 201, 206, 204, 1095, 1091]
def coverOwnerBlock15 : Array ℕ := #[1094, 202, 1089, 200, 1092, 1090, 1093, 1088, 215, 209, 213, 211, 214, 212, 2023, 210, 2021, 2019, 2017, 208, 2020, 2018, 2022, 2016, 1397, 219, 217, 1398, 1393, 1395, 220, 218]
def coverOwnerBlock16 : Array ℕ := #[222, 1396, 221, 216, 223, 1394, 1392, 1399, 224, 771, 775, 769, 226, 228, 773, 230, 770, 225, 227, 229, 774, 768, 772, 231, 233, 234, 236, 232, 512, 514, 238, 235]
def coverOwnerBlock17 : Array ℕ := #[239, 518, 237, 516, 513, 517, 519, 515, 245, 243, 241, 247, 244, 242, 1787, 240, 1789, 246, 1790, 1785, 1788, 1791, 1786, 1784, 256, 260, 258, 257, 259, 262, 1862, 1861]
def coverOwnerBlock18 : Array ℕ := #[1857, 261, 1859, 1860, 1858, 263, 1856, 1863, 264, 2067, 266, 2071, 2065, 2068, 268, 2070, 265, 2066, 2064, 271, 267, 2069, 269, 270, 277, 279, 275, 273, 276, 272, 274, 1311]
def coverOwnerBlock19 : Array ℕ := #[1309, 1307, 278, 1305, 1308, 1310, 1306, 1304, 1565, 285, 1563, 283, 1564, 281, 1561, 284, 287, 280, 1562, 282, 286, 1567, 1560, 1566, 295, 288, 291, 293, 290, 292, 289, 1767]
def coverOwnerBlock20 : Array ℕ := #[294, 1763, 1765, 1761, 1764, 1766, 1762, 1760, 297, 717, 301, 299, 300, 719, 302, 298, 715, 716, 713, 296, 303, 718, 712, 714, 309, 620, 616, 304, 306, 618, 310, 622]
def coverOwnerBlock21 : Array ℕ := #[308, 619, 307, 305, 617, 621, 623, 311, 313, 1023, 319, 317, 318, 1021, 1019, 1017, 314, 316, 1022, 312, 315, 1016, 1018, 1020, 327, 325, 322, 321, 320, 324, 326, 531]
def coverOwnerBlock22 : Array ℕ := #[535, 323, 534, 532, 528, 529, 530, 533, 333, 328, 1012, 1010, 1008, 330, 332, 1014, 334, 331, 1009, 1011, 1013, 329, 335, 1015, 351, 344, 1480, 1482, 348, 346, 350, 1484]
def coverOwnerBlock23 : Array ℕ := #[345, 347, 1487, 1483, 1481, 349, 1486, 1485, 357, 355, 571, 352, 356, 572, 568, 574, 358, 573, 354, 570, 359, 353, 569, 575, 363, 361, 364, 360, 362, 1441, 366, 1445]
def coverOwnerBlock24 : Array ℕ := #[1447, 1444, 365, 1442, 1446, 1443, 367, 1440, 370, 368, 372, 369, 371, 982, 976, 980, 374, 978, 373, 981, 375, 983, 977, 979, 1152, 1156, 381, 377, 380, 1154, 378, 376]
def coverOwnerBlock25 : Array ℕ := #[382, 1157, 379, 1159, 383, 1155, 1153, 1158, 1543, 1541, 1542, 385, 391, 1537, 386, 1539, 390, 1540, 387, 1538, 388, 384, 389, 1536, 1559, 1557, 1558, 392, 394, 1555, 398, 1553]
def coverOwnerBlock26 : Array ℕ := #[395, 1556, 396, 393, 397, 1554, 399, 1552, 937, 939, 942, 407, 943, 941, 405, 401, 404, 938, 402, 400, 406, 940, 403, 936, 408, 410, 414, 412, 413, 411, 409, 1743]
def coverOwnerBlock27 : Array ℕ := #[1736, 1738, 415, 1740, 1737, 1741, 1739, 1742, 419, 1429, 422, 416, 418, 1425, 420, 417, 1431, 1428, 423, 1426, 1430, 1427, 421, 1424, 424, 426, 1639, 430, 1632, 427, 1634, 428]
def coverOwnerBlock28 : Array ℕ := #[425, 1636, 1638, 1633, 431, 429, 1635, 1637, 432, 436, 1683, 438, 1685, 437, 1686, 434, 1684, 1680, 1682, 439, 433, 1681, 1687, 435, 443, 557, 553, 558, 441, 447, 555, 559]
def coverOwnerBlock29 : Array ℕ := #[556, 442, 554, 444, 440, 446, 552, 445, 467, 469, 464, 468, 971, 973, 975, 470, 969, 466, 970, 471, 465, 968, 974, 972, 475, 791, 477, 472, 476, 787, 785, 789]
def coverOwnerBlock30 : Array ℕ := #[478, 790, 474, 788, 479, 473, 784, 786, 487, 481, 2048, 2050, 482, 480, 484, 2052, 486, 2055, 483, 2051, 2049, 2054, 485, 2053, 491, 488, 492, 1027, 490, 1030, 1025, 1029]
def coverOwnerBlock31 : Array ℕ := #[494, 1031, 493, 1026, 495, 489, 1024, 1028, 503, 497, 1391, 1386, 499, 1384, 501, 1388, 502, 1385, 498, 1387, 1390, 496, 500, 1389, 520, 522, 526, 524, 525, 523, 521, 1161]
def coverOwnerBlock32 : Array ℕ := #[1167, 527, 1162, 1164, 1166, 1163, 1160, 1165, 538, 541, 536, 537, 542, 540, 543, 539, 1891, 1893, 1894, 1892, 1889, 1895, 1888, 1890, 865, 547, 871, 549, 551, 545, 869, 548]
def coverOwnerBlock33 : Array ℕ := #[550, 866, 870, 867, 546, 868, 544, 864, 563, 567, 565, 1864, 561, 566, 564, 1866, 1868, 562, 1870, 560, 1865, 1867, 1869, 1871, 581, 577, 589, 583, 578, 582, 591, 585]
def coverOwnerBlock34 : Array ℕ := #[586, 580, 590, 576, 579, 584, 588, 587, 601, 607, 603, 1813, 605, 606, 604, 1811, 1809, 1815, 602, 1812, 600, 1814, 1808, 1810, 613, 609, 879, 611, 873, 875, 877, 614]
def coverOwnerBlock35 : Array ℕ := #[612, 615, 878, 874, 610, 872, 608, 876, 624, 630, 626, 629, 627, 628, 1608, 625, 1610, 631, 1613, 1614, 1612, 1615, 1609, 1611, 637, 632, 635, 638, 636, 634, 690, 688]
def coverOwnerBlock36 : Array ℕ := #[633, 639, 694, 689, 692, 695, 693, 691, 645, 1511, 647, 1507, 643, 1510, 1505, 1508, 644, 641, 646, 1506, 1504, 640, 642, 1509, 1335, 650, 648, 1331, 1329, 652, 1332, 655]
def coverOwnerBlock37 : Array ℕ := #[649, 651, 1334, 1330, 653, 1328, 654, 1333, 661, 1653, 1648, 1650, 663, 1654, 659, 657, 660, 1652, 1649, 1651, 662, 1655, 658, 656, 664, 667, 670, 668, 666, 1872, 1874, 665]
def coverOwnerBlock38 : Array ℕ := #[671, 1879, 1876, 1873, 669, 1878, 1877, 1875, 677, 1143, 679, 1138, 1136, 1142, 675, 1140, 676, 673, 1137, 1139, 678, 672, 674, 1141, 680, 687, 1448, 684, 682, 686, 1450, 681]
def coverOwnerBlock39 : Array ℕ := #[683, 1453, 1449, 1454, 685, 1452, 1451, 1455, 703, 701, 699, 751, 746, 744, 697, 700, 748, 702, 750, 745, 747, 698, 696, 749, 1325, 711, 1320, 709, 1322, 1326, 707, 705]
def coverOwnerBlock40 : Array ℕ := #[710, 1324, 1323, 1321, 708, 704, 706, 1327, 720, 722, 839, 726, 837, 835, 833, 724, 721, 838, 723, 836, 727, 725, 832, 834, 730, 734, 728, 729, 731, 732, 733, 1823]
def coverOwnerBlock41 : Array ℕ := #[735, 1818, 1816, 1820, 1817, 1819, 1821, 1822, 741, 737, 739, 743, 740, 1367, 738, 736, 742, 1362, 1360, 1364, 1361, 1363, 1365, 1366, 1315, 756, 752, 1313, 1316, 754, 1318, 759]
def coverOwnerBlock42 : Array ℕ := #[1317, 757, 1314, 1312, 753, 755, 758, 1319, 1936, 765, 763, 761, 1938, 1940, 766, 1943, 764, 1937, 1939, 760, 762, 1941, 767, 1942, 1520, 783, 1522, 778, 780, 776, 1524, 777]
def coverOwnerBlock43 : Array ℕ := #[782, 779, 1523, 781, 1521, 1527, 1525, 1526, 797, 899, 799, 793, 795, 901, 798, 903, 897, 898, 796, 902, 794, 792, 896, 900, 829, 831, 825, 1661, 827, 830, 1662, 1659]
def coverOwnerBlock44 : Array ℕ := #[1657, 828, 826, 1660, 824, 1663, 1656, 1658, 855, 1805, 1800, 1802, 853, 1806, 851, 849, 854, 1804, 1801, 1803, 852, 848, 850, 1807, 858, 857, 860, 862, 856, 859, 861, 1601]
def coverOwnerBlock45 : Array ℕ := #[863, 1607, 1602, 1604, 1603, 1606, 1600, 1605, 880, 884, 1544, 886, 1551, 882, 1546, 885, 1550, 883, 1545, 887, 881, 1549, 1547, 1548, 2030, 2029, 908, 904, 910, 2025, 2031, 2027]
def coverOwnerBlock46 : Array ℕ := #[906, 2028, 909, 2026, 907, 905, 911, 2024, 1151, 1144, 1146, 916, 1150, 912, 1148, 918, 914, 919, 1147, 1145, 913, 917, 915, 1149, 931, 1111, 1104, 1106, 929, 1110, 935, 1108]
def coverOwnerBlock47 : Array ℕ := #[1105, 1109, 930, 933, 1107, 932, 934, 928, 947, 1287, 951, 945, 1281, 1283, 949, 1284, 946, 1282, 1280, 1286, 950, 944, 948, 1285, 959, 953, 955, 1969, 1974, 1973, 957, 1971]
def coverOwnerBlock48 : Array ℕ := #[958, 1972, 1975, 1970, 954, 952, 956, 1968, 965, 1987, 963, 961, 967, 1989, 962, 1990, 966, 1988, 1984, 1986, 964, 960, 1985, 1991, 995, 1223, 1219, 1217, 993, 997, 999, 1220]
def coverOwnerBlock49 : Array ℕ := #[1218, 1222, 994, 1221, 1216, 996, 998, 992, 1435, 1006, 1003, 1001, 1432, 1439, 1005, 1436, 1434, 1438, 1002, 1433, 1007, 1000, 1004, 1437, 1999, 1046, 1043, 1041, 1993, 1996, 1045, 1994]
def coverOwnerBlock50 : Array ℕ := #[1992, 1998, 1042, 1995, 1040, 1047, 1044, 1997, 1071, 1064, 1066, 1477, 1070, 1472, 1067, 1474, 1068, 1065, 1069, 1476, 1479, 1473, 1478, 1475, 1077, 1079, 1075, 1078, 1076, 2072, 1073, 2077]
def coverOwnerBlock51 : Array ℕ := #[2079, 2074, 1074, 2076, 2078, 2075, 1072, 2073, 1083, 1087, 1080, 1084, 1082, 1081, 1463, 1085, 1457, 1086, 1462, 1458, 1460, 1459, 1461, 1456, 1103, 1096, 1098, 1512, 1102, 1514, 1100, 1097]
def coverOwnerBlock52 : Array ℕ := #[1101, 1516, 1099, 1513, 1519, 1517, 1518, 1515, 1119, 1114, 1112, 1116, 1113, 1115, 1117, 1978, 1118, 1976, 1977, 1982, 1980, 1983, 1981, 1979, 1120, 1127, 1122, 1126, 1273, 1279, 1124, 1277]
def coverOwnerBlock53 : Array ℕ := #[1121, 1274, 1123, 1276, 1272, 1278, 1125, 1275, 1133, 1135, 1131, 1134, 1920, 1922, 1129, 1927, 1132, 1924, 1921, 1925, 1130, 1923, 1128, 1926, 1175, 1168, 1171, 1172, 1174, 1170, 1169, 1173]
def coverOwnerBlock54 : Array ℕ := #[1247, 1245, 1243, 1241, 1244, 1240, 1242, 1246, 1183, 1679, 1673, 1176, 1178, 1674, 1672, 1676, 1182, 1678, 1180, 1177, 1181, 1675, 1179, 1677, 1912, 1914, 1203, 1919, 1205, 1916, 1201, 1206]
def coverOwnerBlock55 : Array ℕ := #[1204, 1915, 1913, 1918, 1202, 1207, 1200, 1917, 1213, 1214, 1209, 1237, 1232, 1234, 1211, 1215, 1212, 1238, 1210, 1236, 1233, 1239, 1208, 1235, 1231, 1225, 1226, 1229, 1230, 1228, 1224, 1227]
def coverOwnerBlock56 : Array ℕ := #[1697, 1703, 1698, 1700, 1699, 1702, 1696, 1701, 1259, 1828, 1824, 1256, 1260, 1826, 1262, 1831, 1261, 1829, 1258, 1830, 1825, 1827, 1263, 1257, 1267, 1296, 1303, 1298, 1268, 1264, 1270, 1300]
def coverOwnerBlock57 : Array ℕ := #[1302, 1297, 1266, 1299, 1269, 1265, 1271, 1301, 1288, 1290, 2037, 1295, 2039, 1292, 2035, 1294, 2038, 2033, 2036, 1291, 1289, 1293, 2034, 2032, 1349, 1344, 1346, 1954, 1952, 1959, 1350, 1956]
def coverOwnerBlock58 : Array ℕ := #[1348, 1345, 1953, 1955, 1347, 1958, 1351, 1957, 1358, 1353, 1357, 1355, 1356, 1354, 1641, 1352, 1647, 1359, 1644, 1642, 1646, 1643, 1645, 1640, 1368, 1374, 1372, 1370, 1373, 1371, 1581, 1369]
def coverOwnerBlock59 : Array ℕ := #[1375, 1583, 1579, 1582, 1578, 1577, 1576, 1580, 1383, 1378, 1377, 1380, 1382, 1376, 1379, 1381, 1423, 1417, 1420, 1418, 1421, 1419, 1416, 1422, 1591, 1589, 1414, 1585, 1590, 1587, 1411, 1409]
def coverOwnerBlock60 : Array ℕ := #[1413, 1588, 1410, 1408, 1412, 1586, 1415, 1584, 1469, 1467, 1471, 1465, 1470, 1466, 1712, 1464, 1468, 1716, 1714, 1718, 1715, 1713, 1717, 1719, 1496, 1498, 1503, 1500, 1497, 1501, 1499, 1629]
def coverOwnerBlock61 : Array ℕ := #[1624, 1630, 1502, 1628, 1626, 1631, 1627, 1625, 1530, 1528, 1533, 1529, 1532, 1746, 1535, 1744, 1531, 1748, 1534, 1745, 1751, 1747, 1750, 1749, 1570, 1569, 1568, 1572, 1574, 1573, 1664, 1669]
def coverOwnerBlock62 : Array ℕ := #[1571, 1670, 1666, 1668, 1575, 1671, 1667, 1665, 1616, 1618, 1622, 1620, 1733, 1619, 1617, 1621, 1729, 1623, 1735, 1730, 1732, 1731, 1734, 1728, 1725, 1723, 1721, 1727, 1724, 1726, 1843, 1846]
def coverOwnerBlock63 : Array ℕ := #[1722, 1841, 1720, 1844, 1842, 1845, 1840, 1847, 1754, 1752, 1759, 1753, 1756, 1934, 1758, 1933, 1755, 1931, 1929, 1932, 1757, 1930, 1928, 1935, 1781, 1777, 1779, 1782, 1778, 1780, 2008, 2010]
def coverOwnerBlock64 : Array ℕ := #[1776, 1783, 2015, 2012, 2009, 2013, 2014, 2011, 1797, 1792, 1848, 1794, 1798, 1855, 1850, 1852, 1796, 1795, 1793, 1849, 1851, 1854, 1799, 1853, 1835, 1832, 1838, 1836, 1901, 1834, 1902, 1833]
def coverOwnerBlock65 : Array ℕ := #[1839, 1897, 1899, 1837, 1900, 1903, 1898, 1896]
def coveringOwners : Array (Array ℕ) :=
#[
  coverOwnerBlock0, coverOwnerBlock1, coverOwnerBlock2, coverOwnerBlock3, coverOwnerBlock4, coverOwnerBlock5, coverOwnerBlock6, coverOwnerBlock7, coverOwnerBlock8, coverOwnerBlock9,
  coverOwnerBlock10, coverOwnerBlock11, coverOwnerBlock12, coverOwnerBlock13, coverOwnerBlock14, coverOwnerBlock15, coverOwnerBlock16, coverOwnerBlock17, coverOwnerBlock18, coverOwnerBlock19,
  coverOwnerBlock20, coverOwnerBlock21, coverOwnerBlock22, coverOwnerBlock23, coverOwnerBlock24, coverOwnerBlock25, coverOwnerBlock26, coverOwnerBlock27, coverOwnerBlock28, coverOwnerBlock29,
  coverOwnerBlock30, coverOwnerBlock31, coverOwnerBlock32, coverOwnerBlock33, coverOwnerBlock34, coverOwnerBlock35, coverOwnerBlock36, coverOwnerBlock37, coverOwnerBlock38, coverOwnerBlock39,
  coverOwnerBlock40, coverOwnerBlock41, coverOwnerBlock42, coverOwnerBlock43, coverOwnerBlock44, coverOwnerBlock45, coverOwnerBlock46, coverOwnerBlock47, coverOwnerBlock48, coverOwnerBlock49,
  coverOwnerBlock50, coverOwnerBlock51, coverOwnerBlock52, coverOwnerBlock53, coverOwnerBlock54, coverOwnerBlock55, coverOwnerBlock56, coverOwnerBlock57, coverOwnerBlock58, coverOwnerBlock59,
  coverOwnerBlock60, coverOwnerBlock61, coverOwnerBlock62, coverOwnerBlock63, coverOwnerBlock64, coverOwnerBlock65
]

def coveringOwner (r : ℕ) : ℕ := (coveringOwners[r / 32]!)[r % 32]!

def coveringPose (i : Fin 261) : GridPlacement where
  corner k := if k = 0 then coveringPoses[i.val]!.1 else 0
  axis := permOfCode coveringPoses[i.val]!.2.1
  sign k := coveringPoses[i.val]!.2.2 / 2 ^ k.val % 2 == 1

def coveringPeriod : Grid →+ (ZMod 2088 × ZMod 1 × ZMod 1) where
  toFun c := ((c 0 + 2 * c 1 + 4 * c 2 : ℤ), 0, 0)
  map_zero' := by simp
  map_add' c d := by
    change (((c 0 + d 0 + 2 * (c 1 + d 1) + 4 * (c 2 + d 2) : ℤ) :
      ZMod 2088), 0, 0) = (_, _, _)
    simp only [Int.cast_add, Int.cast_mul, Prod.mk_add_mk, zero_add]
    congr 1
    ring

def coverIndex (c : Grid) : ℕ :=
  ((c 0 + 2 * c 1 + 4 * c 2) % 2088).toNat

theorem coverIndex_eq_val (c : Grid) : coverIndex c = (coveringPeriod c).1.val := by
  change _ = ((c 0 + 2 * c 1 + 4 * c 2 : ℤ) : ZMod 2088).val
  exact (congrArg Int.toNat (ZMod.val_intCast (n := 2088)
    (c 0 + 2 * c 1 + 4 * c 2))).symm

def checkCover (i : Fin 261) : Bool :=
  allFacets.all fun a =>
    coveringOwner (coverIndex (posedNet coveringPose i a).corner) == i.val * 8 + facetNumber a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock0 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 0 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock1 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 1 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock2 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 2 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock3 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 3 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock4 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 4 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock5 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 5 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock6 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 6 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock7 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 7 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock8 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 8 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock9 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 9 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock10 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 10 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock11 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 11 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock12 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 12 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock13 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 13 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock14 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 14 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock15 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 15 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock16 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 16 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock17 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 17 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock18 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 18 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock19 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 19 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock20 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 20 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock21 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 21 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock22 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 22 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock23 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 23 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock24 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 24 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock25 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 25 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock26 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 26 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock27 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 27 i)).all id = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkCoverBlock28 :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock 28 i)).all id = true := by decide +kernel

theorem checkCoverBlock (b : Fin 29) :
    (List.ofFn fun i : Fin 9 => checkCover (netBlock b i)).all id = true := by
  fin_cases b
  · exact checkCoverBlock0
  · exact checkCoverBlock1
  · exact checkCoverBlock2
  · exact checkCoverBlock3
  · exact checkCoverBlock4
  · exact checkCoverBlock5
  · exact checkCoverBlock6
  · exact checkCoverBlock7
  · exact checkCoverBlock8
  · exact checkCoverBlock9
  · exact checkCoverBlock10
  · exact checkCoverBlock11
  · exact checkCoverBlock12
  · exact checkCoverBlock13
  · exact checkCoverBlock14
  · exact checkCoverBlock15
  · exact checkCoverBlock16
  · exact checkCoverBlock17
  · exact checkCoverBlock18
  · exact checkCoverBlock19
  · exact checkCoverBlock20
  · exact checkCoverBlock21
  · exact checkCoverBlock22
  · exact checkCoverBlock23
  · exact checkCoverBlock24
  · exact checkCoverBlock25
  · exact checkCoverBlock26
  · exact checkCoverBlock27
  · exact checkCoverBlock28

theorem coveringOwner_correct (i : Fin 261) (a : Facet) :
    coveringOwner (coverIndex (posedNet coveringPose i a).corner) =
      i.val * 8 + facetNumber a := by
  let b : Fin 29 := ⟨i.val / 9, by omega⟩
  let j : Fin 9 := ⟨i.val % 9, Nat.mod_lt _ (by decide +kernel)⟩
  have he : netBlock b j = i := by
    apply Fin.ext
    dsimp [netBlock, b, j]
    omega
  have hh : checkCover i = true := by
    rw [← he]
    exact List.all_eq_true.mp (checkCoverBlock b) _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  have := List.all_eq_true.mp hh a (mem_allFacets a)
  exact beq_iff_eq.mp this

theorem facetNumber_injective : Function.Injective facetNumber := by
  decide

set_option maxRecDepth 8192 in
theorem posed_covering_injective :
    Function.Injective (fun ia : Fin 261 × Facet =>
      coveringPeriod (posedNet coveringPose ia.1 ia.2).corner) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ hb
  have hc := congrArg (fun c : ZMod 2088 × ZMod 1 × ZMod 1 => coveringOwner c.1.val) hb
  change coveringOwner (coveringPeriod (posedNet coveringPose i a).corner).1.val =
    coveringOwner (coveringPeriod (posedNet coveringPose j b).corner).1.val at hc
  rw [← coverIndex_eq_val, ← coverIndex_eq_val, coveringOwner_correct, coveringOwner_correct] at hc
  have hbound (f : Facet) : facetNumber f < 8 := by
    exact (by decide +kernel : ∀ a : Facet, facetNumber a < 8) f
  have h₁ := hbound a
  have h₂ := hbound b
  change i.val * 8 + facetNumber a = j.val * 8 + facetNumber b at hc
  have he : i.val = j.val := by omega
  have hab : facetNumber a = facetNumber b := by omega
  exact Prod.ext (Fin.ext he) (facetNumber_injective hab)

set_option maxRecDepth 8192 in
theorem covering_certificate : packingCertificate := by
  refine ⟨2088, 1, 1, coveringPeriod, coveringPose, ?_⟩
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨posed_covering_injective, by
    norm_num [ZMod.card]⟩

theorem frame_assoc (a b c : GridPlacement) :
    (a.followedBy b).followedBy c = a.followedBy (b.followedBy c) := by
  have hc : ((a.followedBy b).followedBy c).corner =
      (a.followedBy (b.followedBy c)).corner := by
    funext k
    simp only [GridPlacement.followedBy, Equiv.trans_apply]
    rcases Bool.eq_false_or_eq_true (c.sign k) with h | h <;>
      rcases Bool.eq_false_or_eq_true (b.sign (c.axis k)) with h' | h' <;>
      simp [h,h'] <;> ring
  have hs : ((a.followedBy b).followedBy c).sign =
      (a.followedBy (b.followedBy c)).sign := by
    funext k
    simp only [GridPlacement.followedBy, Equiv.trans_apply]
    exact (Bool.xor_assoc _ _ _).symm
  exact GridPlacement.mk.injEq _ _ _ _ _ _ |>.mpr ⟨hc, rfl, hs⟩

structure Relabel where
  move : Equiv.Perm Facet
  pre : Facet → GridPlacement
  post : GridPlacement
  zero : ∀ a, (pre a).corner = 0
  axes : ∀ (a b : Facet), (move a).1 ≠ (move b).1 ↔ a.1 ≠ b.1
  edge : ∀ (a b : Facet) (h : a.1 ≠ b.1) (h' : (move a).1 ≠ (move b).1),
    (foldGrid (move a) (move b) h').followedBy (pre a) =
      (pre b).followedBy (foldGrid a b h)

def Relabel.onFrame (l : Relabel) (a : Facet) (p : GridPlacement) : GridPlacement :=
  ((l.pre a).followedBy p).followedBy l.post

def Relabel.onGrid (l : Relabel) (p : PartialGrid) : PartialGrid :=
  fun a => (p (l.move.symm a)).map (l.onFrame (l.move.symm a))

theorem Relabel.frame_corner (l : Relabel) (a : Facet) (p : GridPlacement) :
    (l.onFrame a p).corner = mapCorner l.post p.corner := by
  funext k
  simp [Relabel.onFrame, GridPlacement.followedBy, mapCorner, l.zero a]

theorem Relabel.onGrid_at (l : Relabel) (p : PartialGrid) (a : Facet) :
    l.onGrid p (l.move a) = (p a).map (l.onFrame a) := by
  simp [Relabel.onGrid]

theorem Relabel.update (l : Relabel) (p : PartialGrid) (b : Facet) (f : GridPlacement) :
    l.onGrid (Function.update p b (some f)) =
      Function.update (l.onGrid p) (l.move b) (some (l.onFrame b f)) := by
  funext v
  obtain ⟨a,rfl⟩ := l.move.surjective v
  rw [l.onGrid_at]
  by_cases h : a = b
  · subst a
    simp
  · simp [Function.update_of_ne h, Function.update_of_ne (l.move.injective.ne h), l.onGrid_at]

theorem Relabel.fold_frame (l : Relabel) (a b : Facet)
    (h : a.1 ≠ b.1) (h' : (l.move a).1 ≠ (l.move b).1) (f : GridPlacement) :
    (foldGrid (l.move a) (l.move b) h').followedBy (l.onFrame a f) =
      l.onFrame b ((foldGrid a b h).followedBy f) := by
  simp only [Relabel.onFrame, ← frame_assoc]
  rw [l.edge a b h h']

theorem extendGrid_spec (p q : PartialGrid) (a b : Facet) :
    q ∈ extendGrid p a b ↔
      ∃ (f : GridPlacement) (hne : a.1 ≠ b.1),
        p a = some f ∧ p b = none ∧
        (∀ c g, p c = some g → g.corner ≠ ((foldGrid a b hne).followedBy f).corner) ∧
        q = Function.update p b (some ((foldGrid a b hne).followedBy f)) := by
  have covers (m : GridPlacement) :
      allFacets.any (fun c => (p c).any (fun pc => pc.corner == m.corner)) = false ↔
        ∀ c g, p c = some g → g.corner ≠ m.corner := by
    rw [Bool.eq_false_iff]
    constructor
    · intro H c g he hc
      apply H
      exact List.any_eq_true.mpr ⟨c, mem_allFacets c, by simp [he, hc]⟩
    · intro H ht
      obtain ⟨c, _, hc⟩ := List.any_eq_true.mp ht
      cases he : p c with
      | none => simp [he] at hc
      | some g =>
        have hg := H c g he
        exact hg (by simpa [he] using hc)
  constructor
  · intro hm
    cases ha : p a with
    | none => simp [extendGrid,ha] at hm
    | some f =>
      cases hb : p b with
      | some g => simp [extendGrid,ha,hb] at hm
      | none =>
        by_cases hne : a.1 ≠ b.1
        · simp only [extendGrid,ha,hb,dif_pos hne] at hm
          let m := (foldGrid a b hne).followedBy f
          change q ∈ (if allFacets.any (fun c => (p c).any (fun g => g.corner == m.corner))
            then [] else [Function.update p b (some m)]) at hm
          split at hm
          · simp at hm
          · rename_i h
            exact ⟨f,hne,rfl,rfl,(covers m).mp (Bool.eq_false_iff.mpr h),List.mem_singleton.mp hm⟩
        · simp [extendGrid,ha,hb,hne] at hm
  · rintro ⟨f,hne,ha,hb,hc,rfl⟩
    simp only [extendGrid,ha,hb,dif_pos hne]
    have hm := (covers ((foldGrid a b hne).followedBy f)).mpr hc
    simp [hm]

def GridStep (p q : PartialGrid) : Prop :=
  ∃ a b, q ∈ extendGrid p a b

theorem Relabel.lift_step (l : Relabel) {p q : PartialGrid} (h : GridStep (l.onGrid p) q) :
    ∃ r, GridStep p r ∧ l.onGrid r = q := by
  obtain ⟨a',b',hh⟩ := h
  obtain ⟨a,rfl⟩ := l.move.surjective a'
  obtain ⟨b,rfl⟩ := l.move.surjective b'
  obtain ⟨f,hn',ha,hb,hcorner,rfl⟩ := (extendGrid_spec _ _ _ _).mp hh
  rw [l.onGrid_at] at ha hb
  obtain ⟨g,hg,hf⟩ : ∃ g, p a = some g ∧ l.onFrame a g = f := by
    cases hm : p a with
    | none => simp [hm] at ha
    | some g => exact ⟨g,rfl,by simpa [hm] using ha⟩
  subst f
  have hbn : p b = none := by simpa using hb
  have hn := (l.axes a b).mp hn'
  let t := (foldGrid a b hn).followedBy g
  let r := Function.update p b (some t)
  refine ⟨r,⟨a,b,(extendGrid_spec _ _ _ _).mpr ⟨g,hn,hg,hbn,?_ ,rfl⟩⟩,?_⟩
  · intro c v hc ht
    have hc' : (l.onGrid p) (l.move c) = some (l.onFrame c v) := by
      rw [l.onGrid_at, hc]
      rfl
    apply hcorner (l.move c) _ hc'
    rw [l.fold_frame a b hn hn', l.frame_corner, l.frame_corner]
    exact congrArg (mapCorner l.post) ht
  · rw [l.update, l.fold_frame a b hn hn']

inductive GridOrbit : PartialGrid → PartialGrid → Prop
  | refl (p : PartialGrid) : GridOrbit p p
  | step {p q : PartialGrid} (h : GridOrbit p q) (l : Relabel) :
      GridOrbit p (l.onGrid q)

theorem GridOrbit.trans {p q r : PartialGrid} (h : GridOrbit p q) (h' : GridOrbit q r) :
    GridOrbit p r := by
  induction h' with
  | refl => exact h
  | step _ l ih => exact ih.step l

theorem GridOrbit.lift_step {p q : PartialGrid} (h : GridOrbit p q)
    {r : PartialGrid} (hs : GridStep q r) :
    ∃ q', GridStep p q' ∧ GridOrbit q' r := by
  induction h generalizing r with
  | refl => exact ⟨r,hs,.refl _⟩
  | step h l ih =>
    obtain ⟨r',hs',rfl⟩ := l.lift_step hs
    obtain ⟨q',hq',ho⟩ := ih hs'
    exact ⟨q',hq',ho.step l⟩

def partialCorners (p : PartialGrid) : Finset Grid :=
  (allFacets.filterMap (fun a => (p a).map GridPlacement.corner)).toFinset

theorem mem_partialCorners (p : PartialGrid) (c : Grid) :
    c ∈ partialCorners p ↔ ∃ (a : Facet) (g : GridPlacement), p a = some g ∧ g.corner = c := by
  simp only [partialCorners,List.mem_toFinset,List.mem_filterMap,mem_allFacets,true_and]
  constructor
  · rintro ⟨a,ha⟩
    cases hp : p a with
    | none => simp [hp] at ha
    | some g => exact ⟨a,g,hp,by simpa [hp] using ha⟩
  · rintro ⟨a,g,ha,rfl⟩
    exact ⟨a,by simp [ha]⟩

theorem Relabel.onGrid_corners (l : Relabel) (p : PartialGrid) :
    partialCorners (l.onGrid p) = (partialCorners p).image (mapCorner l.post) := by
  ext c
  simp only [mem_partialCorners,Finset.mem_image]
  constructor
  · rintro ⟨v,f,hv,rfl⟩
    obtain ⟨a,rfl⟩ := l.move.surjective v
    rw [l.onGrid_at] at hv
    cases hp : p a with
    | none => simp [hp] at hv
    | some g =>
      have he : l.onFrame a g = f := by simpa [hp] using hv
      exact ⟨g.corner, ⟨a,g,hp,rfl⟩, (l.frame_corner a g).symm.trans (congrArg GridPlacement.corner he)⟩
  · rintro ⟨_,⟨a,g,ha,rfl⟩,rfl⟩
    exact ⟨l.move a,l.onFrame a g,by rw [l.onGrid_at,ha]; rfl,l.frame_corner a g⟩

theorem realize_cell_image (g : GridPlacement) (v : Grid) :
    g.realize '' cell v = cell (mapCorner g v) := by
  let t : GridPlacement := ⟨v, Equiv.refl _, fun _ => false⟩
  have ht : t.realize '' unitCube = cell v := frame_cube _ _ _
  rw [← ht, Set.image_image]
  change (t.realize.trans g.realize) '' unitCube = cell (mapCorner g v)
  rw [← GridPlacement.realize_followedBy]
  exact frame_cube _ _ _

theorem solid_image (g : GridPlacement) (cs : Finset Grid) :
    solid (cs.image (mapCorner g)) = g.realize '' solid cs := by
  ext x
  simp only [solid, Set.mem_iUnion, Finset.mem_image, Set.mem_image]
  constructor
  · rintro ⟨_,⟨c,hc,rfl⟩,hx⟩
    rw [← realize_cell_image] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,⟨c,hc,hy⟩,rfl⟩
  · rintro ⟨y,⟨c,hc,hy⟩,rfl⟩
    refine ⟨mapCorner g c,⟨c,hc,rfl⟩,?_⟩
    rw [← realize_cell_image]
    exact ⟨y,hy,rfl⟩

theorem GridOrbit.congruent_solid {p q : PartialGrid} (h : GridOrbit p q) :
    ∃ u : Placement, solid (partialCorners q) = u '' solid (partialCorners p) := by
  induction h with
  | refl =>
    refine ⟨IsometryEquiv.refl _,?_⟩
    change _ = id '' _
    simp
  | @step q h l ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u.trans l.post.realize, ?_⟩
    rw [l.onGrid_corners,solid_image,hu,Set.image_image]
    rfl
set_option maxRecDepth 8192 in
def relabelParams0 : Array (Array ℕ × Array ℕ × Array ℕ × ℕ) := #[
  (#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 1, 2, 3, 4, 5, 6, 7], #[91729, 91729, 91729, 91729, 91729, 91729, 91729, 91729], 91729),
  (#[0, 1, 2, 3, 4, 5, 7, 6], #[0, 1, 2, 3, 4, 5, 7, 6], #[91733, 91733, 91733, 91733, 91733, 91733, 91729, 91729], 91729),
  (#[0, 1, 2, 3, 5, 4, 6, 7], #[0, 1, 2, 3, 5, 4, 6, 7], #[91731, 91731, 91731, 91731, 91729, 91729, 91733, 91733], 91729),
  (#[0, 1, 2, 3, 5, 4, 7, 6], #[0, 1, 2, 3, 5, 4, 7, 6], #[91735, 91735, 91735, 91735, 91733, 91733, 91733, 91733], 91729),
  (#[0, 1, 3, 2, 4, 5, 6, 7], #[0, 1, 3, 2, 4, 5, 6, 7], #[91730, 91730, 91729, 91729, 91731, 91731, 91731, 91731], 91729),
  (#[0, 1, 3, 2, 4, 5, 7, 6], #[0, 1, 3, 2, 4, 5, 7, 6], #[91734, 91734, 91733, 91733, 91735, 91735, 91731, 91731], 91729),
  (#[0, 1, 3, 2, 5, 4, 6, 7], #[0, 1, 3, 2, 5, 4, 6, 7], #[91732, 91732, 91731, 91731, 91731, 91731, 91735, 91735], 91729),
  (#[0, 1, 3, 2, 5, 4, 7, 6], #[0, 1, 3, 2, 5, 4, 7, 6], #[91736, 91736, 91735, 91735, 91735, 91735, 91735, 91735], 91729),
  (#[0, 1, 2, 3, 6, 7, 4, 5], #[0, 1, 2, 3, 6, 7, 4, 5], #[91737, 91737, 91737, 91737, 91729, 91729, 91729, 91729], 91729),
  (#[0, 1, 2, 3, 7, 6, 4, 5], #[0, 1, 2, 3, 6, 7, 5, 4], #[91739, 91739, 91739, 91739, 91729, 91729, 91733, 91733], 91729),
  (#[0, 1, 3, 2, 6, 7, 4, 5], #[0, 1, 3, 2, 6, 7, 4, 5], #[91738, 91738, 91737, 91737, 91731, 91731, 91731, 91731], 91729),
  (#[0, 1, 3, 2, 7, 6, 4, 5], #[0, 1, 3, 2, 6, 7, 5, 4], #[91740, 91740, 91739, 91739, 91731, 91731, 91735, 91735], 91729),
  (#[0, 1, 3, 2, 7, 6, 5, 4], #[0, 1, 3, 2, 7, 6, 5, 4], #[91744, 91744, 91743, 91743, 91735, 91735, 91735, 91735], 91729),
  (#[0, 1, 4, 5, 2, 3, 6, 7], #[0, 1, 4, 5, 2, 3, 6, 7], #[91745, 91745, 91729, 91729, 91729, 91729, 91737, 91737], 91729),
  (#[0, 1, 4, 5, 2, 3, 7, 6], #[0, 1, 4, 5, 2, 3, 7, 6], #[91749, 91749, 91733, 91733, 91733, 91733, 91737, 91737], 91729),
  (#[0, 1, 5, 4, 2, 3, 6, 7], #[0, 1, 4, 5, 3, 2, 6, 7], #[91746, 91746, 91729, 91729, 91731, 91731, 91739, 91739], 91729)
]

set_option maxRecDepth 8192 in
def relabelParams1 : Array (Array ℕ × Array ℕ × Array ℕ × ℕ) := #[
  (#[0, 1, 5, 4, 2, 3, 7, 6], #[0, 1, 4, 5, 3, 2, 7, 6], #[91750, 91750, 91733, 91733, 91735, 91735, 91739, 91739], 91729),
  (#[1, 0, 4, 5, 2, 3, 6, 7], #[1, 0, 4, 5, 2, 3, 6, 7], #[91745, 91745, 91730, 91730, 91730, 91730, 91738, 91738], 91729),
  (#[1, 0, 4, 5, 2, 3, 7, 6], #[1, 0, 4, 5, 2, 3, 7, 6], #[91749, 91749, 91734, 91734, 91734, 91734, 91738, 91738], 91729),
  (#[0, 1, 4, 5, 6, 7, 2, 3], #[0, 1, 6, 7, 2, 3, 4, 5], #[91753, 91753, 91737, 91737, 91737, 91737, 91729, 91729], 91729),
  (#[1, 0, 4, 5, 6, 7, 2, 3], #[1, 0, 6, 7, 2, 3, 4, 5], #[91753, 91753, 91738, 91738, 91738, 91738, 91730, 91730], 91729),
  (#[1, 0, 4, 5, 7, 6, 2, 3], #[1, 0, 6, 7, 2, 3, 5, 4], #[91755, 91755, 91740, 91740, 91738, 91738, 91734, 91734], 91729),
  (#[0, 1, 6, 7, 2, 3, 4, 5], #[0, 1, 4, 5, 6, 7, 2, 3], #[91761, 91761, 91729, 91729, 91737, 91737, 91737, 91737], 91729),
  (#[0, 1, 7, 6, 2, 3, 4, 5], #[0, 1, 4, 5, 6, 7, 3, 2], #[91762, 91762, 91729, 91729, 91739, 91739, 91739, 91739], 91729),
  (#[1, 0, 6, 7, 2, 3, 4, 5], #[1, 0, 4, 5, 6, 7, 2, 3], #[91761, 91761, 91730, 91730, 91738, 91738, 91738, 91738], 91729),
  (#[1, 0, 6, 7, 2, 3, 5, 4], #[1, 0, 4, 5, 7, 6, 2, 3], #[91765, 91765, 91734, 91734, 91742, 91742, 91738, 91738], 91729),
  (#[1, 0, 6, 7, 3, 2, 4, 5], #[1, 0, 5, 4, 6, 7, 2, 3], #[91763, 91763, 91732, 91732, 91738, 91738, 91742, 91742], 91729),
  (#[0, 1, 6, 7, 4, 5, 2, 3], #[0, 1, 6, 7, 4, 5, 2, 3], #[91769, 91769, 91737, 91737, 91737, 91737, 91737, 91737], 91729),
  (#[1, 0, 6, 7, 4, 5, 2, 3], #[1, 0, 6, 7, 4, 5, 2, 3], #[91769, 91769, 91738, 91738, 91738, 91738, 91738, 91738], 91729),
  (#[1, 0, 6, 7, 5, 4, 2, 3], #[1, 0, 6, 7, 5, 4, 2, 3], #[91771, 91771, 91740, 91740, 91738, 91738, 91742, 91742], 91729),
  (#[1, 0, 7, 6, 4, 5, 2, 3], #[1, 0, 6, 7, 4, 5, 3, 2], #[91770, 91770, 91738, 91738, 91740, 91740, 91740, 91740], 91729),
  (#[2, 3, 0, 1, 4, 5, 6, 7], #[2, 3, 0, 1, 4, 5, 6, 7], #[91729, 91729, 91729, 91729, 91745, 91745, 91745, 91745], 91729)
]

set_option maxRecDepth 8192 in
def relabelParams2 : Array (Array ℕ × Array ℕ × Array ℕ × ℕ) := #[
  (#[2, 3, 0, 1, 5, 4, 6, 7], #[2, 3, 0, 1, 5, 4, 6, 7], #[91731, 91731, 91731, 91731, 91745, 91745, 91749, 91749], 91729),
  (#[2, 3, 0, 1, 5, 4, 7, 6], #[2, 3, 0, 1, 5, 4, 7, 6], #[91735, 91735, 91735, 91735, 91749, 91749, 91749, 91749], 91729),
  (#[3, 2, 0, 1, 4, 5, 6, 7], #[2, 3, 1, 0, 4, 5, 6, 7], #[91729, 91729, 91730, 91730, 91746, 91746, 91746, 91746], 91729),
  (#[3, 2, 0, 1, 5, 4, 6, 7], #[2, 3, 1, 0, 5, 4, 6, 7], #[91731, 91731, 91732, 91732, 91746, 91746, 91750, 91750], 91729),
  (#[3, 2, 0, 1, 5, 4, 7, 6], #[2, 3, 1, 0, 5, 4, 7, 6], #[91735, 91735, 91736, 91736, 91750, 91750, 91750, 91750], 91729),
  (#[2, 3, 0, 1, 6, 7, 4, 5], #[2, 3, 0, 1, 6, 7, 4, 5], #[91737, 91737, 91737, 91737, 91745, 91745, 91745, 91745], 91729),
  (#[2, 3, 0, 1, 6, 7, 5, 4], #[2, 3, 0, 1, 7, 6, 4, 5], #[91741, 91741, 91741, 91741, 91749, 91749, 91745, 91745], 91729),
  (#[2, 3, 0, 1, 7, 6, 4, 5], #[2, 3, 0, 1, 6, 7, 5, 4], #[91739, 91739, 91739, 91739, 91745, 91745, 91749, 91749], 91729),
  (#[2, 3, 0, 1, 7, 6, 5, 4], #[2, 3, 0, 1, 7, 6, 5, 4], #[91743, 91743, 91743, 91743, 91749, 91749, 91749, 91749], 91729),
  (#[3, 2, 0, 1, 6, 7, 4, 5], #[2, 3, 1, 0, 6, 7, 4, 5], #[91737, 91737, 91738, 91738, 91746, 91746, 91746, 91746], 91729),
  (#[3, 2, 0, 1, 6, 7, 5, 4], #[2, 3, 1, 0, 7, 6, 4, 5], #[91741, 91741, 91742, 91742, 91750, 91750, 91746, 91746], 91729),
  (#[3, 2, 0, 1, 7, 6, 4, 5], #[2, 3, 1, 0, 6, 7, 5, 4], #[91739, 91739, 91740, 91740, 91746, 91746, 91750, 91750], 91729),
  (#[3, 2, 0, 1, 7, 6, 5, 4], #[2, 3, 1, 0, 7, 6, 5, 4], #[91743, 91743, 91744, 91744, 91750, 91750, 91750, 91750], 91729),
  (#[2, 3, 4, 5, 0, 1, 6, 7], #[4, 5, 0, 1, 2, 3, 6, 7], #[91745, 91745, 91745, 91745, 91729, 91729, 91753, 91753], 91729),
  (#[2, 3, 4, 5, 0, 1, 7, 6], #[4, 5, 0, 1, 2, 3, 7, 6], #[91749, 91749, 91749, 91749, 91733, 91733, 91753, 91753], 91729),
  (#[2, 3, 5, 4, 0, 1, 6, 7], #[4, 5, 0, 1, 3, 2, 6, 7], #[91746, 91746, 91745, 91745, 91731, 91731, 91755, 91755], 91729)
]

set_option maxRecDepth 8192 in
def relabelParams3 : Array (Array ℕ × Array ℕ × Array ℕ × ℕ) := #[
  (#[3, 2, 4, 5, 1, 0, 6, 7], #[5, 4, 1, 0, 2, 3, 6, 7], #[91747, 91747, 91748, 91748, 91730, 91730, 91758, 91758], 91729),
  (#[3, 2, 4, 5, 1, 0, 7, 6], #[5, 4, 1, 0, 2, 3, 7, 6], #[91751, 91751, 91752, 91752, 91734, 91734, 91758, 91758], 91729),
  (#[2, 3, 4, 5, 6, 7, 0, 1], #[6, 7, 0, 1, 2, 3, 4, 5], #[91753, 91753, 91753, 91753, 91753, 91753, 91729, 91729], 91729),
  (#[2, 3, 6, 7, 0, 1, 4, 5], #[4, 5, 0, 1, 6, 7, 2, 3], #[91761, 91761, 91745, 91745, 91737, 91737, 91753, 91753], 91729),
  (#[2, 3, 6, 7, 0, 1, 5, 4], #[4, 5, 0, 1, 7, 6, 2, 3], #[91765, 91765, 91749, 91749, 91741, 91741, 91753, 91753], 91729),
  (#[2, 3, 7, 6, 0, 1, 4, 5], #[4, 5, 0, 1, 6, 7, 3, 2], #[91762, 91762, 91745, 91745, 91739, 91739, 91755, 91755], 91729),
  (#[2, 3, 7, 6, 0, 1, 5, 4], #[4, 5, 0, 1, 7, 6, 3, 2], #[91766, 91766, 91749, 91749, 91743, 91743, 91755, 91755], 91729),
  (#[3, 2, 6, 7, 0, 1, 4, 5], #[4, 5, 1, 0, 6, 7, 2, 3], #[91761, 91761, 91746, 91746, 91738, 91738, 91754, 91754], 91729),
  (#[3, 2, 6, 7, 0, 1, 5, 4], #[4, 5, 1, 0, 7, 6, 2, 3], #[91765, 91765, 91750, 91750, 91742, 91742, 91754, 91754], 91729),
  (#[3, 2, 6, 7, 1, 0, 4, 5], #[5, 4, 1, 0, 6, 7, 2, 3], #[91763, 91763, 91748, 91748, 91738, 91738, 91758, 91758], 91729),
  (#[2, 3, 6, 7, 4, 5, 0, 1], #[6, 7, 0, 1, 4, 5, 2, 3], #[91769, 91769, 91753, 91753, 91753, 91753, 91737, 91737], 91729),
  (#[3, 2, 6, 7, 4, 5, 0, 1], #[6, 7, 1, 0, 4, 5, 2, 3], #[91769, 91769, 91754, 91754, 91754, 91754, 91738, 91738], 91729),
  (#[3, 2, 6, 7, 4, 5, 1, 0], #[7, 6, 1, 0, 4, 5, 2, 3], #[91773, 91773, 91758, 91758, 91758, 91758, 91738, 91738], 91729),
  (#[4, 5, 0, 1, 2, 3, 6, 7], #[2, 3, 4, 5, 0, 1, 6, 7], #[91729, 91729, 91745, 91745, 91745, 91745, 91761, 91761], 91729),
  (#[4, 5, 0, 1, 3, 2, 6, 7], #[2, 3, 5, 4, 0, 1, 6, 7], #[91731, 91731, 91747, 91747, 91745, 91745, 91765, 91765], 91729),
  (#[4, 5, 0, 1, 3, 2, 7, 6], #[2, 3, 5, 4, 0, 1, 7, 6], #[91735, 91735, 91751, 91751, 91749, 91749, 91765, 91765], 91729)
]

set_option maxRecDepth 8192 in
def relabelParams4 : Array (Array ℕ × Array ℕ × Array ℕ × ℕ) := #[
  (#[5, 4, 1, 0, 2, 3, 7, 6], #[3, 2, 4, 5, 1, 0, 7, 6], #[91734, 91734, 91750, 91750, 91752, 91752, 91764, 91764], 91729),
  (#[4, 5, 0, 1, 6, 7, 2, 3], #[2, 3, 6, 7, 0, 1, 4, 5], #[91737, 91737, 91753, 91753, 91761, 91761, 91745, 91745], 91729),
  (#[4, 5, 0, 1, 7, 6, 2, 3], #[2, 3, 6, 7, 0, 1, 5, 4], #[91739, 91739, 91755, 91755, 91761, 91761, 91749, 91749], 91729),
  (#[4, 5, 1, 0, 6, 7, 2, 3], #[3, 2, 6, 7, 0, 1, 4, 5], #[91738, 91738, 91753, 91753, 91763, 91763, 91747, 91747], 91729),
  (#[4, 5, 1, 0, 7, 6, 2, 3], #[3, 2, 6, 7, 0, 1, 5, 4], #[91740, 91740, 91755, 91755, 91763, 91763, 91751, 91751], 91729),
  (#[4, 5, 3, 2, 0, 1, 6, 7], #[4, 5, 3, 2, 0, 1, 6, 7], #[91746, 91746, 91745, 91745, 91747, 91747, 91771, 91771], 91729),
  (#[4, 5, 3, 2, 0, 1, 7, 6], #[4, 5, 3, 2, 0, 1, 7, 6], #[91750, 91750, 91749, 91749, 91751, 91751, 91771, 91771], 91729),
  (#[5, 4, 2, 3, 0, 1, 6, 7], #[4, 5, 2, 3, 1, 0, 6, 7], #[91745, 91745, 91746, 91746, 91746, 91746, 91770, 91770], 91729),
  (#[5, 4, 2, 3, 0, 1, 7, 6], #[4, 5, 2, 3, 1, 0, 7, 6], #[91749, 91749, 91750, 91750, 91750, 91750, 91770, 91770], 91729),
  (#[5, 4, 2, 3, 1, 0, 6, 7], #[5, 4, 2, 3, 1, 0, 6, 7], #[91747, 91747, 91748, 91748, 91746, 91746, 91774, 91774], 91729),
  (#[5, 4, 2, 3, 1, 0, 7, 6], #[5, 4, 2, 3, 1, 0, 7, 6], #[91751, 91751, 91752, 91752, 91750, 91750, 91774, 91774], 91729),
  (#[5, 4, 2, 3, 7, 6, 0, 1], #[6, 7, 2, 3, 1, 0, 5, 4], #[91755, 91755, 91756, 91756, 91770, 91770, 91750, 91750], 91729),
  (#[4, 5, 6, 7, 0, 1, 2, 3], #[4, 5, 6, 7, 0, 1, 2, 3], #[91761, 91761, 91761, 91761, 91753, 91753, 91753, 91753], 91729),
  (#[4, 5, 6, 7, 0, 1, 3, 2], #[4, 5, 7, 6, 0, 1, 2, 3], #[91765, 91765, 91765, 91765, 91757, 91757, 91753, 91753], 91729),
  (#[4, 5, 6, 7, 1, 0, 2, 3], #[5, 4, 6, 7, 0, 1, 2, 3], #[91763, 91763, 91763, 91763, 91753, 91753, 91757, 91757], 91729),
  (#[4, 5, 7, 6, 0, 1, 2, 3], #[4, 5, 6, 7, 0, 1, 3, 2], #[91762, 91762, 91761, 91761, 91755, 91755, 91755, 91755], 91729)
]

set_option maxRecDepth 8192 in
def relabelParams5 : Array (Array ℕ × Array ℕ × Array ℕ × ℕ) := #[
  (#[5, 4, 6, 7, 1, 0, 2, 3], #[5, 4, 6, 7, 1, 0, 2, 3], #[91763, 91763, 91764, 91764, 91754, 91754, 91758, 91758], 91729),
  (#[4, 5, 6, 7, 2, 3, 0, 1], #[6, 7, 4, 5, 0, 1, 2, 3], #[91769, 91769, 91769, 91769, 91753, 91753, 91753, 91753], 91729),
  (#[4, 5, 6, 7, 2, 3, 1, 0], #[7, 6, 4, 5, 0, 1, 2, 3], #[91773, 91773, 91773, 91773, 91757, 91757, 91753, 91753], 91729),
  (#[5, 4, 6, 7, 2, 3, 0, 1], #[6, 7, 4, 5, 1, 0, 2, 3], #[91769, 91769, 91770, 91770, 91754, 91754, 91754, 91754], 91729),
  (#[5, 4, 6, 7, 2, 3, 1, 0], #[7, 6, 4, 5, 1, 0, 2, 3], #[91773, 91773, 91774, 91774, 91758, 91758, 91754, 91754], 91729),
  (#[5, 4, 6, 7, 3, 2, 0, 1], #[6, 7, 5, 4, 1, 0, 2, 3], #[91771, 91771, 91772, 91772, 91754, 91754, 91758, 91758], 91729),
  (#[5, 4, 6, 7, 3, 2, 1, 0], #[7, 6, 5, 4, 1, 0, 2, 3], #[91775, 91775, 91776, 91776, 91758, 91758, 91758, 91758], 91729),
  (#[5, 4, 7, 6, 2, 3, 1, 0], #[7, 6, 4, 5, 1, 0, 3, 2], #[91774, 91774, 91774, 91774, 91760, 91760, 91756, 91756], 91729),
  (#[6, 7, 0, 1, 2, 3, 4, 5], #[2, 3, 4, 5, 6, 7, 0, 1], #[91729, 91729, 91761, 91761, 91761, 91761, 91761, 91761], 91729),
  (#[6, 7, 0, 1, 3, 2, 4, 5], #[2, 3, 5, 4, 6, 7, 0, 1], #[91731, 91731, 91763, 91763, 91761, 91761, 91765, 91765], 91729),
  (#[6, 7, 0, 1, 4, 5, 2, 3], #[2, 3, 6, 7, 4, 5, 0, 1], #[91737, 91737, 91769, 91769, 91761, 91761, 91761, 91761], 91729),
  (#[6, 7, 2, 3, 0, 1, 4, 5], #[4, 5, 2, 3, 6, 7, 0, 1], #[91745, 91745, 91761, 91761, 91761, 91761, 91769, 91769], 91729),
  (#[6, 7, 2, 3, 1, 0, 5, 4], #[5, 4, 2, 3, 7, 6, 0, 1], #[91751, 91751, 91767, 91767, 91765, 91765, 91773, 91773], 91729),
  (#[7, 6, 2, 3, 0, 1, 5, 4], #[4, 5, 2, 3, 7, 6, 1, 0], #[91749, 91749, 91766, 91766, 91766, 91766, 91770, 91770], 91729),
  (#[6, 7, 2, 3, 5, 4, 0, 1], #[6, 7, 2, 3, 5, 4, 0, 1], #[91755, 91755, 91771, 91771, 91769, 91769, 91765, 91765], 91729),
  (#[6, 7, 4, 5, 1, 0, 2, 3], #[5, 4, 6, 7, 2, 3, 0, 1], #[91763, 91763, 91763, 91763, 91769, 91769, 91773, 91773], 91729)
]

set_option maxRecDepth 8192 in
def relabelParams6 : Array (Array ℕ × Array ℕ × Array ℕ × ℕ) := #[
  (#[6, 7, 4, 5, 1, 0, 3, 2], #[5, 4, 7, 6, 2, 3, 0, 1], #[91767, 91767, 91767, 91767, 91773, 91773, 91773, 91773], 91729),
  (#[6, 7, 5, 4, 1, 0, 2, 3], #[5, 4, 6, 7, 3, 2, 0, 1], #[91764, 91764, 91763, 91763, 91771, 91771, 91775, 91775], 91729),
  (#[7, 6, 4, 5, 0, 1, 2, 3], #[4, 5, 6, 7, 2, 3, 1, 0], #[91761, 91761, 91762, 91762, 91770, 91770, 91770, 91770], 91729),
  (#[7, 6, 4, 5, 1, 0, 2, 3], #[5, 4, 6, 7, 2, 3, 1, 0], #[91763, 91763, 91764, 91764, 91770, 91770, 91774, 91774], 91729),
  (#[6, 7, 4, 5, 2, 3, 1, 0], #[7, 6, 4, 5, 2, 3, 0, 1], #[91773, 91773, 91773, 91773, 91773, 91773, 91769, 91769], 91729),
  (#[6, 7, 5, 4, 2, 3, 0, 1], #[6, 7, 4, 5, 3, 2, 0, 1], #[91770, 91770, 91769, 91769, 91771, 91771, 91771, 91771], 91729),
  (#[7, 6, 4, 5, 2, 3, 1, 0], #[7, 6, 4, 5, 2, 3, 1, 0], #[91773, 91773, 91774, 91774, 91774, 91774, 91770, 91770], 91729)
]

def relabelParams : Array (Array (Array ℕ × Array ℕ × Array ℕ × ℕ)) := #[relabelParams0, relabelParams1, relabelParams2, relabelParams3, relabelParams4, relabelParams5, relabelParams6]


abbrev RawRelabel := Array ℕ × Array ℕ × Array ℕ × ℕ

def rAction (h : Fin 103) : RawRelabel :=
  (relabelParams[h.val / 16]!)[h.val % 16]!

def forwardFacet (h : Fin 103) (a : Facet) : Facet :=
  facetOfNumber ((rAction h).1[facetNumber a]!)

def backwardFacet (h : Fin 103) (a : Facet) : Facet :=
  facetOfNumber ((rAction h).2.1[facetNumber a]!)

def beforeFacet (h : Fin 103) (a : Facet) : GridPlacement :=
  decodeNetFrame ((rAction h).2.2.1[facetNumber a]! - 1)

def afterGrid (h : Fin 103) : GridPlacement := decodeNetFrame ((rAction h).2.2.2 - 1)

def checkRelabel (h : Fin 103) : Prop :=
  ∀ a : Facet,
    backwardFacet h (forwardFacet h a) = a ∧
    forwardFacet h (backwardFacet h a) = a ∧
    (beforeFacet h a).corner = 0 ∧
    ∀ b : Facet,
      if ha : a.1 ≠ b.1 then
        if hb : (forwardFacet h a).1 ≠ (forwardFacet h b).1 then
          (foldGrid (forwardFacet h a) (forwardFacet h b) hb).followedBy (beforeFacet h a) =
            (beforeFacet h b).followedBy (foldGrid a b ha)
        else False
      else (forwardFacet h a).1 = (forwardFacet h b).1

instance (h : Fin 103) : Decidable (checkRelabel h) := by
  unfold checkRelabel
  infer_instance

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem checkRelabel_all (h : Fin 103) : checkRelabel h := by
  fin_cases h <;> decide +kernel

def relabelFromTable (h : Fin 103) : Relabel where
  move :=
    { toFun := forwardFacet h
      invFun := backwardFacet h
      left_inv := fun a => (checkRelabel_all h a).1
      right_inv := fun a => (checkRelabel_all h a).2.1 }
  pre := beforeFacet h
  post := afterGrid h
  zero := fun a => (checkRelabel_all h a).2.2.1
  axes := by
    intro a b
    change (forwardFacet h a).1 ≠ (forwardFacet h b).1 ↔ a.1 ≠ b.1
    have hc := (checkRelabel_all h a).2.2.2 b
    constructor
    · intro hmove
      by_contra hneg
      rw [dif_neg (not_not.mpr hneg)] at hc
      exact hmove hc
    · intro hab
      by_contra hneg
      rw [dif_pos hab,dif_neg (not_not.mpr hneg)] at hc
      exact hc
  edge := by
    intro a b ha hb
    have hc := (checkRelabel_all h a).2.2.2 b
    have hb' : (forwardFacet h a).1 ≠ (forwardFacet h b).1 := hb
    rw [dif_pos ha,dif_pos hb'] at hc
    exact hc

def relabelRawGrid (h : Fin 103) (post : GridPlacement) (p : PartialGrid) : PartialGrid :=
  fun a =>
    let b := backwardFacet h a
    (p b).map (fun f => ((beforeFacet h b).followedBy f).followedBy post)

theorem rawGrid_eq (h : Fin 103) (post : GridPlacement) (p : PartialGrid) :
    relabelRawGrid h post p = ({ relabelFromTable h with post := post } : Relabel).onGrid p := rfl
set_option maxRecDepth 8192 in
def frameCodes : Array ℕ := #[0, 41803, 54043, 54055, 54092, 54099, 54151, 54191, 54829, 55585, 55599, 55623, 66258, 66310, 66332, 66358, 66376, 66380, 66402, 66404, 66450, 66467, 66480, 66502, 66503, 66527, 67130, 67150, 67154, 67230, 67241, 67849, 67892, 67898, 67901, 67906, 67912, 67913, 67937, 67940, 67992, 68005, 68013, 68668, 68679, 68687, 68707, 68751, 68767, 68775, 78584, 78632, 78676, 78724, 78776, 79406, 79442, 79498, 80162, 80174, 80210, 80262, 80268, 80944, 81040, 88633, 89345, 89353, 89393, 89397, 89403, 89441, 89493, 89501, 90057, 90073, 90101, 90123, 90159, 90171, 90195, 90249, 90271, 90293, 90317, 90835, 90887, 90935, 90979, 91027, 91079, 91609, 91637, 91709, 91729, 91801, 92409, 92477, 92513, 92565, 93247, 102448, 102459, 102469, 102473, 102497, 102538, 102557, 102562, 102573, 103235, 103239, 103267, 103332, 103335, 103977, 104013, 104017, 104077, 104739, 104745, 104787, 104839, 104847, 105515, 114726, 116297, 116398, 117050, 117092, 117160, 117168, 128554]

set_option maxRecDepth 8192 in
def nodeLevel00 : Array (ℕ) := #[
  94
]

def nodeLevel0 : Array (Array (ℕ)) := #[nodeLevel00]

set_option maxRecDepth 8192 in
def edgeLevel00 : Array (Array ℕ) := #[
  #[549755905617, 824634861138, 1099515127393, 1374393558627, 1649273300585, 1924151469677]
]

def edgeLevel0 : Array (Array (Array ℕ)) := #[edgeLevel00]

set_option maxRecDepth 8192 in
def nodeLevel10 : Array (ℕ) := #[
  14680158
]

def nodeLevel1 : Array (Array (ℕ)) := #[nodeLevel10]

set_option maxRecDepth 8192 in
def edgeLevel10 : Array (Array ℕ) := #[
  #[824633812561, 1099645937233, 1374524368467, 1649403848281, 1924282017373, 4672932623954, 5497700562514, 5772578731604, 6047457949274, 6322336380510]
]

def edgeLevel1 : Array (Array (Array ℕ)) := #[edgeLevel10]

set_option maxRecDepth 8192 in
def nodeLevel20 : Array (ℕ) := #[
  15718154334,
  6047328632926
]

def nodeLevel2 : Array (Array (ℕ)) := #[nodeLevel20]

set_option maxRecDepth 8192 in
def edgeLevel20 : Array (Array ℕ) := #[
  #[1099511719505, 1374390150739, 1649269630553, 1924147799645, 4673058727505, 5497826666065, 5772705097299, 6047584577113, 6322462746205, 6872083031634, 7696850970194, 7971729401428, 8246608356954, 8521486526046],
  #[824633812561, 1374393034337, 1649670186577, 1924548355669, 4673201059410, 5772973008465, 6047985133137, 6322863302229, 9071255446371, 9621267113569, 10446035052129, 10720913221221]
]

def edgeLevel2 : Array (Array (Array ℕ)) := #[edgeLevel20]

set_option maxRecDepth 8192 in
def nodeLevel30 : Array (ℕ) := #[
  6063032107102,
  15718168670,
  3589130944606,
  1675345108710457438,
  2117109653962846,
  990797965350142046
]

def nodeLevel3 : Array (Array (ℕ)) := #[nodeLevel30]

set_option maxRecDepth 8192 in
def edgeLevel30 : Array (Array ℕ) := #[
  #[1374389626449, 1649401751121, 1924279920213, 4673192945233, 5772838790737, 6047850915409, 6322729084501, 6872217249362, 7971863094866, 8246875219538, 8521753388630, 9071642109521, 10446165861969, 10721044031061],
  #[1099780154961, 1374658586195, 1649538066009, 1924416235101, 3299474499153, 3574352930387, 3849232410201, 4124110579293, 5497834780242, 5772712949332, 6047592167002, 6322470598238, 7697529124434, 7972407293524, 8247286511194, 8522164942430],
  #[1374792803923, 1649806501465, 1924684670557, 4673201059410, 5773119010402, 6048387786321, 6323265955413, 6872896214609, 7972667352657, 8247679477329, 8522557646421, 9072447415889, 10446971168337, 10721849337429],
  #[824768030289, 1374527252065, 1924285425257, 4674006365778, 5774180968017, 6323938879065, 9072060752739, 9622475073121, 10721988273777, 13470114342461, 14020523943529, 14570281068153],
  #[825036465745, 1651012363857, 1925890532949, 4673335539284, 6049067251284, 6323945420376, 9072463405923, 9622605882961, 10447373821521, 10722251990613, 11271881700948, 11821245086050, 12646405453396, 12921283622488],
  #[825170683473, 1375198340705, 1925892630109, 4673471067738, 5774189344340, 6323010614890, 9072597623651, 9622743508577, 10722385946193, 13471044154986, 14020407801406, 14570686330458]
]

def edgeLevel3 : Array (Array (Array ℕ)) := #[edgeLevel30]

set_option maxRecDepth 8192 in
def nodeLevel40 : Array (ℕ) := #[
  3454131496812638,
  1675345124413931614,
  6063032121438,
  2117125357437022,
  990797981053616222,
  6063032148062,
  1567258733357039710,
  1252668749918,
  990795507152453726,
  4260898153693278,
  2071659417721372766,
  3589130954334,
  918737913114525790,
  1677456171035787358,
  2117124686348382,
  1569369779978895454
]

set_option maxRecDepth 8192 in
def nodeLevel41 : Array (ℕ) := #[
  821870909245425188958
]

def nodeLevel4 : Array (Array (ℕ)) := #[nodeLevel40, nodeLevel41]

set_option maxRecDepth 8192 in
def edgeLevel40 : Array (Array ℕ) := #[
  #[1649267533393, 1924145702485, 4673058727505, 6047582479953, 6322460649045, 6872083031634, 8246606784082, 8521484953174, 9071108646497, 10445632398945, 10720510568037, 11270132426339, 12644656178787, 12919534347879],
  #[1374389626449, 1924147537497, 4673327162961, 5772973008465, 6322730919513, 6872351467090, 7971997312594, 8521754699354, 9071642109521, 10721043768913, 13469690717785, 14569336563289],
  #[1374523844177, 1649670186577, 1924548355669, 3574352406097, 3849364530769, 4124242699861, 5773644097105, 6048656221777, 6323534390869, 7972935788113, 8247947912785, 8522826081877, 10447105386065, 10721983555157],
  #[1649804404305, 1924682573397, 4674132469329, 6049193092689, 6324071261781, 6873425208914, 8248350565969, 8523228735061, 9073118504529, 10447642256977, 10722520426069, 11272410195537, 12646933947985, 12921812117077],
  #[1374658061905, 1924684670557, 4674266687057, 5774315185745, 6324876306001, 6873559426642, 7973473707602, 8524033779281, 9073923810897, 10723325470289, 13472238757457, 14571884602961],
  #[1374527252065, 1649938622033, 1924816791125, 3576902542929, 3851914667601, 4126792836693, 5774583621201, 6050266834513, 6325145003605, 7973607925330, 8249291138642, 8524169307734, 10448061948787, 10722940117879],
  #[1374661469793, 1924951008853, 4674669340241, 5774717838929, 6325279221333, 6873693644370, 7973742143058, 8524303525462, 9073672414067, 10723996558929, 13472909846097, 14572555691601],
  #[1375329674835, 1650343372377, 1925221541469, 3576906974818, 3852451538513, 4127329707605, 5773920908884, 6048934344282, 6323812775518, 7975754360401, 8250766485073, 8525644654165, 10449923958353, 10724802127445],
  #[1376269198931, 1926026847837, 4673335277138, 5773119010402, 6322876397162, 6876117440081, 7976157013585, 8525914924633, 9075802859089, 10725204518481, 13473851467353, 14573497312857],
  #[1652088202841, 1926966371933, 4673872148050, 6052011664977, 6326889834069, 6872896476755, 8251036493396, 8525914662488, 9076071294545, 10450595046993, 10725473216085, 11275096122964, 12649619875412, 12924498044504],
  #[1376403416659, 1926161589854, 4674006365778, 5776071800418, 6326891931229, 6873032267353, 7976158586452, 8524853515881, 9076339730001, 10725741389393, 13474388862554, 14574034708058],
  #[1376806069843, 1652490856025, 1927369025117, 3579050026577, 3854062151249, 4128940320341, 5774595405410, 6052145882705, 6327024051797, 7976559666769, 8251706009169, 8526584178261, 10451266135633, 10726144304725],
  #[1376940287571, 1927503242845, 4674677454418, 5775400711778, 6327158269525, 6876520093265, 7976693884497, 8526718395989, 9076876600913, 10724286215036, 13475057329745, 14574703175249],
  #[825170683473, 1924956513897, 4674811934292, 6328500184657, 9075818849123, 9627169285713, 10726815131217, 11276705162833, 11825674271074, 12926106822225, 13474006656573, 14025355781737],
  #[1655709984337, 1930588153429, 4675348805204, 6054033307220, 6328911476312, 6878927087185, 8253450839633, 8528329008725, 9073403192164, 10452087694180, 10726965863272, 11276977006177, 12651500758625, 12926378927717],
  #[826915513937, 1930722371157, 4675483022932, 6329045694040, 9074209284979, 9627453973348, 10724150698875, 11277120124516, 11825540053346, 12926509475409, 13476399507025, 14026289538641]
]

set_option maxRecDepth 8192 in
def edgeLevel41 : Array (Array ℕ) := #[
  #[827720820305, 1377480304229, 4676289640026, 5779289618004, 9074343764855, 9627588453224, 13476547081834, 14024836986430, 14576179570257, 15675577688959, 16225450681957, 16773617902507]
]

def edgeLevel4 : Array (Array (Array ℕ)) := #[edgeLevel40, edgeLevel41]

set_option maxRecDepth 8192 in
def nodeLevel50 : Array (ℕ) := #[
  1678793192878637150,
  3454131496826974,
  994246049518321758,
  1675345124413945950,
  1677456186739261534,
  1675345124413972574,
  822555456404488978526,
  1378253543585886,
  468380424278653022,
  2117125357451358,
  990797981053630558,
  4263372054870110,
  2071661891622549598,
  1567258733357054046,
  992909043378946142,
  2073772953947865182
]

set_option maxRecDepth 8192 in
def nodeLevel51 : Array (ℕ) := #[
  2117125357477982,
  1569369795682369630,
  2117125357456478,
  1046952238907392094,
  526723004081775837278,
  1089348698329917161566,
  990797981053657182,
  821870909261128663134,
  990797981053630046,
  992873859006857310,
  2504153450455134,
  1423143545281224798,
  822447370013432086622,
  1567258733357079646,
  1570284589356679262,
  468375613915281502
]

set_option maxRecDepth 8192 in
def nodeLevel52 : Array (ℕ) := #[
  4258561691498590,
  2071657081259178078,
  270217230310979678,
  995052816175202398,
  990795507152463454,
  489829513460455571550,
  4260898153703006,
  922995222137274462,
  2071659417721382494,
  490910377371024490590,
  179510991398494,
  306248363792148062,
  918737913114535518,
  918737913114533982,
  920497131718967390,
  527409662271758008414
]

set_option maxRecDepth 8192 in
def nodeLevel53 : Array (ℕ) := #[
  1677456186068172894,
  822557567451110834270,
  1677456171035806814,
  564303150419177111646,
  2117124686402142,
  1983700960729366622,
  564195064028120219742,
  1569369779978935390,
  1569369794877063262,
  821872985123378430046
]

def nodeLevel5 : Array (Array (ℕ)) := #[nodeLevel50, nodeLevel51, nodeLevel52, nodeLevel53]

set_option maxRecDepth 8192 in
def edgeLevel50 : Array (Array ℕ) := #[
  #[1924145440337, 4673058727505, 6322460386897, 6872083031634, 8521484691026, 9071108646497, 10720510305889, 11270132426339, 12919534085731, 13469420185169],
  #[1649401751121, 1924279920213, 3848827659857, 4123705828949, 6047985133137, 6322863302229, 8247142606417, 8522020775509, 10446300079697, 10721178248789, 12645323859539, 12920202028631],
  #[1924414137941, 4673595598417, 6323265693265, 6872754120274, 8522423166545, 9071913952865, 10721580639825, 11270937732707, 12920604419667, 13470493926993],
  #[1374523844177, 1924281755225, 3575023494737, 4124781405785, 5774180968017, 6323938879065, 7973338441297, 8523096352345, 10722251728465, 14570544522841],
  #[1924415972953, 4674669340241, 6324339435089, 6873827862098, 8523496908369, 9073386939985, 10722788599377, 11272678630993, 12922080290385, 13471970322001],
  #[1374527252065, 1924550190681, 3576499889745, 4126389921361, 5774852056657, 6325146838617, 7973876360786, 8524170618458, 10723593905745, 14572018820689],
  #[1374661469793, 4674937775697, 5774986274385, 6873962079826, 7974010578514, 9074326464081, 13472509290073, 14572153038417, 15671798883921, 16771444729425],
  #[1650878146129, 1925756315221, 3852317320785, 4127195489877, 6051474794065, 6326352963157, 8250632267345, 8525510436437, 10449789740625, 10724667909717, 12648947213905, 12923825382997],
  #[1374926497361, 1925758412381, 3577439413841, 4127866316369, 5777267975761, 6327158007377, 7976559666769, 8526449698385, 10725607171665, 14574032086609],
  #[1651012363857, 1925890532949, 3853122627153, 4128000796245, 6049067251284, 6323945420376, 8251177514580, 8526055683672, 10450997700177, 10725875869269, 12650029332052, 12924907501144],
  #[1375060715089, 1925892630109, 3577573631569, 4128135013973, 5774189344340, 6322872727130, 7976435398236, 8525385643610, 10726009824849, 14574310209114],
  #[1651146581585, 1926024750677, 3853391062609, 4128269231701, 6052290049628, 6327168480864, 8252242880081, 8527121049173, 10451400353361, 10726278522453, 12650557826641, 12925435995733],
  #[1375194932817, 1926026847837, 3577707849297, 4128403449429, 5777276352084, 6326362912350, 7977364973137, 8527523440209, 10726680913489, 14575105828433],
  #[1375329150545, 1926158968405, 3577842067025, 4128537667157, 5778073282129, 6327963575893, 7977499190865, 8527657920085, 10726949348945, 14575374263889],
  #[1926293186133, 4674677716564, 6325561013868, 6877854393938, 8528194528849, 9078084560465, 10727486219857, 11277376251473, 12926777910865, 13476667942481],
  #[1926427403861, 4677764724308, 6329171535445, 6876924843611, 8528999835217, 9078889866833, 10728291526225, 11278181557841, 12927583217233, 13477473248849]
]

set_option maxRecDepth 8192 in
def edgeLevel51 : Array (Array ℕ) := #[
  #[1651683452497, 1926561621589, 3856880723537, 4131758892629, 6054427584081, 6329305753173, 8254256146001, 8529134315093, 10454084707921, 10728962877013, 12653242181201, 12928120350293],
  #[1926695839317, 4678561654353, 6329439970901, 6877988611666, 8529268532821, 9079695173201, 10729231050321, 11279121081937, 12928522741329, 13478412772945],
  #[1651951887953, 1926830057045, 3857820247633, 4132698416725, 6054696019537, 6329574188629, 8254524581457, 8529402750549, 10454487361105, 10729365530197, 12654047487569, 12928925656661],
  #[1926964274773, 4678570030676, 6329708406357, 6878122829394, 8529536968277, 9079829390929, 10729499747925, 11279657952849, 12929059612241, 13478949643857],
  #[1375463368273, 4673605285466, 5775805199980, 6878257047122, 7979245069906, 9081037350481, 13477755041386, 14578729707089, 15676778821230, 16777753224789],
  #[1375597586001, 4677094946394, 5779415459409, 6876119799389, 7978440025686, 9081305785937, 13479486514769, 14579132360273, 15678511081046, 16778156926550],
  #[1375332558433, 1927100589661, 3584150300241, 4134040331857, 5779549677137, 6332258281041, 7979379287634, 8531549972049, 10730456310647, 14579535013457],
  #[1375731803729, 4678695872081, 5779683894865, 6878391264850, 7979513505362, 9081188868983, 13480157603409, 14579803448913, 15679449294417, 16779095139921],
  #[1375866021457, 1926832154205, 3585089824337, 4134979855953, 5780086548049, 6330929460842, 7979916158546, 8531684189777, 10731378533969, 14580474537553],
  #[1926966371933, 4678705559130, 6332392498769, 6878525482578, 8531818407505, 9081976874577, 10731512751697, 11282073871953, 12931475531345, 13480962909777],
  #[1652354541137, 1927232710229, 3852993650803, 4127871819895, 6058051462737, 6332929631829, 8257075766866, 8531953935958, 10451686351729, 10726564520821, 12656731842129, 12931610011221],
  #[1374929905249, 1927366927957, 3578115743859, 4135650944593, 5781026072145, 6333063849557, 7980050376274, 8532088153686, 10728040915829, 14581145626193],
  #[1375466776161, 4679635396177, 5781428725329, 6878659700306, 7980453029458, 9072061801331, 13478030041979, 14575259968379, 15677054083967, 16774284010367],
  #[1375869429345, 1927903798869, 3586163566161, 4136053597777, 5781831378513, 6333600720469, 7980855682642, 8532625024598, 10729250972539, 14578351956813],
  #[1928038016597, 4679769613905, 6333734938197, 6878793918034, 8532759242326, 9081054389107, 10726969271163, 11283013396049, 12932415055441, 13478840329037],
  #[1378416682579, 1928174331485, 3576504321634, 4126261970538, 5778350093908, 6328107742814, 7984746948177, 8534504859225, 10733660235345, 14581953029721]
]

set_option maxRecDepth 8192 in
def edgeLevel52 : Array (Array ℕ) := #[
  #[1654504121945, 1929382291037, 3861578344017, 4136456513109, 6052558485084, 6327436916320, 8259633231444, 8534511400536, 10458916546129, 10733794715221, 12657948178004, 12932826347096],
  #[1378685118035, 1929248073309, 3585765344866, 4136458610269, 5777544787540, 6326497130078, 7984755324500, 8533577668201, 10733928670801, 14582229055066],
  #[1378953553491, 1929650726493, 3584154732130, 4136590730837, 5778618529364, 6328778831454, 7985015383633, 8534905677397, 10733412221820, 14582353585745],
  #[1931127121501, 4674543236690, 6325426533994, 6875983484499, 8535173850705, 9085063882321, 10734465541713, 11284355573329, 12933757232721, 13483647264337],
  #[1381772125779, 1931798210141, 3588176832081, 4138066863697, 5774863840866, 6325694969450, 7985552254545, 8535847036505, 10735270848081, 14583695763025],
  #[1381906343507, 4674945889874, 5775402022514, 6885378463313, 7985686472273, 9086003406417, 13484186232409, 14583829980753, 15683475826257, 16783121671761],
  #[1659738613337, 1934616782429, 3863994263121, 4138872432213, 6061406905937, 6336285075029, 8260700169812, 8535578338904, 10461198247505, 10736076416597, 12660355720785, 12935233889877],
  #[1934751000157, 4677361808978, 6336419292757, 6876520355411, 8535712556632, 9086808712785, 10733278802812, 11285967758932, 12935367845457, 13485257877073],
  #[1382577432147, 1932604040798, 3589787444817, 4139677476433, 5781037856354, 6336824043101, 7985822262868, 8533846103657, 10736881460817, 14585306375761],
  #[1382711649875, 4678301333074, 5783319819878, 6877461452377, 7985956480596, 9087614019153, 13485797369434, 14585440593489, 15685086438993, 16784732284497],
  #[1661080790617, 1935958959709, 3860107166556, 4134985335648, 6062077994577, 6336956163669, 8262711862865, 8537590031957, 10460128936788, 10735007105880, 12660762805076, 12935640974168],
  #[1383919609427, 1935824741981, 3585229259612, 4136060912492, 5781306291810, 6337090381397, 7987162867281, 8537724249685, 10737552549457, 14585977464401],
  #[1384053827155, 1936093177437, 3588181263188, 4140483044949, 5779561461346, 6337224599125, 7987297085009, 8537858467413, 10724152259451, 14584124617551],
  #[1384322262611, 1936227395165, 3590995404369, 4140885435985, 5783453775458, 6337627252309, 7987699738193, 8538261120597, 10731802669947, 14580767863615],
  #[1936361612893, 4679777728082, 6337761470037, 6885781116497, 8538395338325, 9086566478671, 10727104787324, 11287200346959, 12933107888928, 13481256235839],
  #[826781296209, 4675080631896, 9086019396451, 9638577792593, 11287853872728, 11834801338726, 13484072986173, 14036626400857, 15685902218848, 16232853354140]
]

set_option maxRecDepth 8192 in
def edgeLevel53 : Array (Array ℕ) := #[
  #[1927775086185, 4680314861140, 6340042909265, 6889932940881, 8539334600273, 9078369248100, 10738092828257, 11287982859873, 12937384519265, 13484341421629],
  #[827183949393, 4680449078868, 9078638732151, 9638581200481, 11288247887441, 11837083040102, 13484207728205, 14037161174609, 15686562834001, 16236452865617],
  #[827318167121, 1927909303913, 3042447550033, 4142093395537, 6340051547736, 9638715418209, 10738492073553, 11829432891745, 12938320635473, 14037301159529],
  #[827452384849, 4680180643412, 9085885178723, 9638849635937, 11289053193809, 11831715117430, 13484475639357, 14037435377257, 15687233922641, 16237123954257],
  #[1667252708945, 1942130878037, 3867752359505, 4142630528597, 6066112902740, 6340991071832, 8265140376401, 8540018545493, 10463363818324, 10738241987416, 12663863468884, 12938741637976],
  #[1942265095765, 4682462344788, 6341125289560, 6890750841681, 8533981369195, 9080114078564, 10738508587880, 11289468155492, 12938857506385, 13488747538001],
  #[833894835793, 4682194171480, 9082665001843, 9639667786596, 11288938363237, 11831446681974, 13488881755729, 14038771787345, 15688047867480, 16237669463640],
  #[834029053521, 1942667748949, 3043541214075, 4140624339015, 6341527942744, 9639269065596, 10729653625723, 11837216995682, 12939125941841, 14038125863758],
  #[1942801966677, 4682864997972, 6341393725016, 6892080424529, 8538813207343, 9082128130931, 10731667153788, 11289736590948, 12939260159569, 13488370049870],
  #[835908101713, 4684208485978, 9083067917175, 9639936484200, 11290261153361, 11839909213768, 13488234772031, 14030877570640, 15688194155391, 16238073165402]
]

def edgeLevel5 : Array (Array (Array ℕ)) := #[edgeLevel50, edgeLevel51, edgeLevel52, edgeLevel53]

set_option maxRecDepth 8192 in
def nodeLevel60 : Array (ℕ) := #[
  877899136694082338910,
  1678793192878651486,
  527410999293600858206,
  1678793192878684254,
  471828492743358558,
  994246049518336094,
  2075109960087255134,
  1570706801821759582,
  526726452150240542814,
  1089352146398381867102,
  821874357329593368670,
  994246049518335582,
  1676717314925410398,
  1677456186739275870,
  1679602433436694622,
  822555456404488992862
]

set_option maxRecDepth 8192 in
def nodeLevel61 : Array (ℕ) := #[
  527409662287461482590,
  1090035356535602806878,
  1677456186739302494,
  822557567466814308446,
  1677456186739280990,
  564303150434880585822,
  1677456186739308638,
  1677843214832279646,
  757991852146505588830,
  822555456404489019486,
  1678758008506589278,
  822558869288581595230,
  822555456404489019998,
  822558622997976973406,
  469752614790117470,
  992170171565095006
]

set_option maxRecDepth 8192 in
def nodeLevel62 : Array (ℕ) := #[
  2073034082134014046,
  1568630923868518494,
  577839005847009374,
  267946169493067151454,
  470491486603982942,
  526200586525000874078,
  472637733301401694,
  1088826280773142198366,
  821348491704353699934,
  469541508557584478,
  1569369795682383966,
  821870909261128677470,
  2075919200645298270,
  1571516042379802718,
  2147976794683226206,
  1090429562240486094942
]

set_option maxRecDepth 8192 in
def nodeLevel63 : Array (ℕ) := #[
  822951773171697596510,
  2075884016273209438,
  822447370013432100958,
  1570284589356693598,
  1089350809392242491486,
  992909043378987102,
  821873020323453993054,
  992909043378965598,
  563618603291520270430,
  992909043378959966,
  1090431673302811410526,
  2073772953947906142,
  822953884234022912094,
  2073772953947884638,
  564699467202089189470,
  2073772953947929694
]

set_option maxRecDepth 8192 in
def nodeLevel64 : Array (ℕ) := #[
  1425254607606554718,
  1569369795682410590,
  1046952238907433054,
  822449481075757416542,
  1569369795682389086,
  564195064043823693918,
  1569369795682409566,
  668649870208289886,
  1046952238907411550,
  563672646487048716382,
  1046952238907410014,
  526723004081775878238,
  526725079959729078366,
  1089348698329917202526,
  1089348698329917175390,
  1089350774207870402654
]

set_option maxRecDepth 8192 in
def nodeLevel65 : Array (ℕ) := #[
  993296071471964254,
  757307305003145273438,
  992873859006898270,
  821870909261128676958,
  821872985139081904222,
  821870909261128704606,
  821874075854616658014,
  992064618448827998,
  74777774275891836510,
  992873859006871134,
  992873859006874718,
  582065312180857733214,
  1227483252095230046,
  757739650567372841054,
  1425606451327443038,
  1569967930007919710
]

set_option maxRecDepth 8192 in
def nodeLevel66 : Array (ℕ) := #[
  637979929276336610398,
  1570284589356718174,
  785556907722012622942,
  472632922938030174,
  184935816351010797662,
  274474539333728350,
  186539097818354694238,
  270674627148134494,
  1089352953165038747742,
  995052816175212126,
  489833770769478320222,
  995052816175268446,
  1126246441312457850974,
  995052816175216222,
  990971429012907614,
  203904980317957531230
]

set_option maxRecDepth 8192 in
def nodeLevel67 : Array (ℕ) := #[
  489829513460455581278,
  992871385105704542,
  489831589338408812638,
  489829513460455582302,
  489831413416548368478,
  310505672814896734,
  922995222137284190,
  2147974320782059102,
  1126174383718419923038,
  922995222137282654,
  2071835339581826654,
  204985844228526450270,
  490910377371024500318,
  2075881542372042334,
  490914599495675150430,
  490910377371024501342
]

set_option maxRecDepth 8192 in
def nodeLevel68 : Array (ℕ) := #[
  490912277327117287518,
  489144966317095265886,
  306389101280503390,
  919230494323777630,
  28588854023678861406,
  527409662286790393950,
  1677456186068226654,
  1053141868387512615006,
  822557567451110853726,
  822557567466680090718,
  822557567451110875742,
  822557567466277437534,
  1677456177209822302,
  389059081718936390750,
  564303150419177131102,
  564303150419177132638
]

set_option maxRecDepth 8192 in
def nodeLevel69 : Array (ℕ) := #[
  564303150427767046238,
  1875614569672528478,
  564609395208870690910,
  1983700960729418846,
  564195064028120259678,
  564195064043018387550,
  1569369794877115998,
  821872985123378447454
]

def nodeLevel6 : Array (Array (ℕ)) := #[nodeLevel60, nodeLevel61, nodeLevel62, nodeLevel63, nodeLevel64, nodeLevel65, nodeLevel66, nodeLevel67, nodeLevel68, nodeLevel69]

set_option maxRecDepth 8192 in
def edgeLevel60 : Array (Array ℕ) := #[
  #[4672924509777, 6871948813906, 9070974428769, 11269998208611, 13469023299177, 15668046816877],
  #[1924145440337, 4123302913617, 6322460386897, 8521617860177, 10720775333457, 12919799113299],
  #[4673192945233, 6872351467090, 9071511299681, 11270535079523, 13469688620625, 15668846093905],
  #[1924151207529, 4124108219985, 6322863040081, 8521887344210, 10720912959073, 12919936738915],
  #[1924279920213, 4124242437713, 6323399910993, 8522557384273, 10721714857553, 12920738637395],
  #[1924414137941, 4124376917589, 6323802564177, 8522960037457, 10722117510737, 12921141290579],
  #[1924548355669, 4124511135317, 6323937044053, 8523228472913, 10722385946193, 12921409726035],
  #[1924682573397, 4124645353045, 6324071261781, 8523362952789, 10722520163921, 12921677637201],
  #[4674535122513, 6873962079826, 9073256130145, 11272279909987, 13471567668817, 15670591186517],
  #[4674669340241, 6873693906518, 9073390347873, 11272414127715, 13471701886545, 15670726452822],
  #[4674803557969, 6874096297554, 9072853739109, 11272145954407, 13471836104273, 15670863029861],
  #[1924951008853, 4126121485905, 6324742088273, 8523899561553, 10723057034833, 12922080814675],
  #[1924281755225, 4126255703633, 6325413176913, 8524570650193, 10723728123473, 12922885596753],
  #[1924415972953, 4126392018521, 6325950047825, 8525107521105, 10724264994385, 12923422467665],
  #[1924550190681, 4126526236249, 6326086362713, 8525510174289, 10724667647569, 12923825120849],
  #[1374926497361, 3576902542929, 5776462669393, 7975888578129, 14573226780241, 16772384253521]
]

set_option maxRecDepth 8192 in
def edgeLevel61 : Array (Array ℕ) := #[
  #[4676682606161, 6876243781202, 9075937076817, 11275094550097, 13473985685081, 15673143158361],
  #[4676816823889, 6875842700890, 9076205512273, 11275362985553, 13474254644826, 15673412118106],
  #[1924818626137, 4128671622737, 6327158007377, 8526449698385, 10725875607121, 12925033080401],
  #[4676951041617, 6876377998930, 9076608165457, 11275899856465, 13475057329745, 15674214803025],
  #[1924952843865, 4129476929105, 6327292225105, 8526583916113, 10726144042577, 12925704169041],
  #[4677085259345, 6876512216658, 9076742383185, 11276436727377, 13475594200657, 15674751673937],
  #[1924688078441, 4130013800017, 6327160104537, 8526452319834, 10726278260305, 12925838386769],
  #[1925087061593, 4130148017745, 6329039152729, 8528062932570, 10727352002129, 12926509475409],
  #[1374527252065, 3580392203857, 5777939064401, 7976963368530, 14575911134801, 16775068608081],
  #[1374661469793, 3580526421585, 5778073282129, 7977097586258, 14576179570257, 16775337043537],
  #[1924822296169, 4130550670929, 6328233846361, 8527257626202, 10727888873041, 12927180564049],
  #[4677622130257, 6876646434386, 9078621431377, 11278047340113, 13476670039641, 15676095948377],
  #[1375198340705, 3581600163409, 5778610153041, 7977634457170, 14576584320601, 16775873914449],
  #[4677756347985, 6876780652114, 9078755649105, 11278449993297, 13476938475097, 15676362286673],
  #[1927232710229, 4130154546796, 6330781886033, 8529939359313, 10729096832593, 12928254305873],
  #[1927366927957, 4131758892629, 6323946468954, 8530342012497, 10729499485777, 12928656959057]
]

set_option maxRecDepth 8192 in
def edgeLevel62 : Array (Array ℕ) := #[
  #[1927501145685, 4131893110357, 6331319019093, 8530744665681, 10729902138961, 12929059612241],
  #[1927635363413, 4132027328085, 6331453236821, 8530879145557, 10730170574417, 12929328047697],
  #[1927769581141, 4132161545813, 6331587454549, 8531013363285, 10730305054293, 12929462265425],
  #[1375463368273, 3580398732908, 5782770902609, 7981928375889, 14579132360273, 16778155877973],
  #[1927369025117, 4133503460945, 6326092904024, 8531952625233, 10731110098513, 12930267571793],
  #[1375597586001, 3582002816593, 5776337090136, 7982599464529, 14579803448913, 16778960922193],
  #[1927503242845, 4133637678673, 6333332022865, 8532757931601, 10731915404881, 12931072878161],
  #[1375731803729, 3582137034321, 5783173555793, 7983002117713, 14580474537553, 16779632010833],
  #[1375866021457, 3582271252049, 5783307773521, 7983136335441, 14580742973009, 16779900446289],
  #[1927771678301, 4133771896401, 6333466240593, 8533160584785, 10732452275793, 12931743966801],
  #[1928172234325, 4134040594005, 6326361339480, 8532229699160, 10732854928977, 12932012402257],
  #[1376268674641, 3582673905233, 5776605263444, 7982877849180, 14581414061649, 16780571534929],
  #[1928440669781, 4134711682645, 6330792359520, 8528343438955, 10733391799889, 12932549273169],
  #[1928574887509, 4134845900373, 6333610931808, 8534368806485, 10733660235345, 12932817708625],
  #[1928709105237, 4134980118101, 6333476714080, 8534503024213, 10733794715221, 12932951926353],
  #[1376402892369, 3582942340689, 5782779278932, 7978587625067, 14582353585745, 16781377103445]
]

set_option maxRecDepth 8192 in
def edgeLevel63 : Array (Array ℕ) := #[
  #[1376537110097, 3583076558417, 5783450367572, 7984612730449, 14582487803473, 16781645276753],
  #[1928711202397, 4135248553557, 6331597403742, 8535039632977, 10734197106257, 12933488797265],
  #[1376671327825, 3583344993873, 5785052603985, 7984881165905, 14582890456657, 16781913974357],
  #[1928977540693, 4135516989013, 6335211333205, 8535308330581, 10734599759441, 12933757232721],
  #[4676155684444, 6880549246559, 9085600753233, 11284758226513, 13483915699793, 15683073173073],
  #[1929111758421, 4138335299153, 6329990198892, 8535844939345, 10735539283537, 12934696756817],
  #[4677093635668, 6885102151250, 9086271841873, 11285563532881, 13484721006161, 15683878479441],
  #[1929245976149, 4139140605521, 6329855981164, 8535979157073, 10735807718993, 12935367845457],
  #[4676959417940, 6885236368978, 9086406059601, 11286100403793, 13485257877073, 15684415350353],
  #[1929248073309, 4139677476433, 6327842715244, 8536113374801, 10735941936721, 12935502063185],
  #[4683267651156, 6873166747227, 9087614019153, 11286771492433, 13485928965713, 15684952483413],
  #[1929380193877, 4140214347345, 6336821945941, 8537858205265, 10737418331729, 12936575805009],
  #[4683938739796, 6883367294555, 9088150890065, 11287442581073, 13486600054353, 15685757527633],
  #[1929514411605, 4141019653713, 6336956163669, 8537992422993, 10737686767185, 12937246893649],
  #[4683804522068, 6883233076827, 9088285107793, 11287979451985, 13487136925265, 15686294398545],
  #[1929517033054, 4141556524625, 6337224599125, 8538126640721, 10737820984913, 12937381111377]
]

set_option maxRecDepth 8192 in
def edgeLevel64 : Array (Array ℕ) := #[
  #[1929648629333, 4141690742353, 6337358816853, 8538261120597, 10737167721333, 12937917982289],
  #[1929782847061, 4140097692529, 6337493034581, 8538395338325, 10722805638003, 12938052200017],
  #[1929917064789, 4141825222229, 6337627252309, 8538529556053, 10739029206613, 12938186417745],
  #[4685540976209, 6885370586706, 9073538196339, 11289053193809, 13488210667089, 15687234184789],
  #[1930051282517, 4142496048721, 6337761470037, 8538663773781, 10739297379921, 12938723288657],
  #[4685675193937, 6885504804434, 9089761502801, 11289455846993, 13488613320273, 15687770793553],
  #[1930319717973, 4143032919633, 6338029905493, 8538932209237, 10739431597649, 12938857506385],
  #[1930453935701, 4143167137361, 6338164123221, 8539066426965, 10739566077525, 12939394377297],
  #[1930588153429, 4143301617237, 6338298340949, 8539200644693, 10739700295253, 12927605225849],
  #[4685549352532, 6885639022162, 9089895720529, 11278337784185, 13489284408913, 15688307926613],
  #[1930856588885, 4143569790545, 6338566776405, 8539469080149, 10739968730709, 12939528595025],
  #[1376674735713, 3593948194385, 5780234385004, 7988103439954, 14589198689873, 16788222207573],
  #[4674813245018, 6885773239890, 9091640550993, 11290798024273, 13484331972204, 15685234800240],
  #[1376808953441, 3594350847569, 5787065869905, 7986090436182, 14589601343057, 16788625909334],
  #[1377073981009, 3594619283025, 5787334305361, 7986493089366, 14589869778513, 16789027251793],
  #[4682195220058, 6881354290781, 9092043204177, 11291603330641, 13490358150737, 15689516934742]
]

set_option maxRecDepth 8192 in
def edgeLevel65 : Array (Array ℕ) := #[
  #[1930992903773, 4133777399927, 6342727263825, 8542153172561, 10734080713589, 12941004990033],
  #[1375869691493, 3584021586039, 5787602740817, 7988506093138, 14590406649425, 16789564122705],
  #[1930724468317, 4145046185553, 6342861481553, 8542287390289, 10741059511159, 12941407643217],
  #[1377208198737, 3595693024849, 5788139611729, 7989042964050, 14590943520337, 16790100993617],
  #[4685809411665, 6885907457618, 9091792069495, 11292677072465, 13491431892561, 15690857801297],
  #[1377211868773, 3596364113489, 5788273829457, 7989177181778, 14591346173521, 16787845243817],
  #[4685943629393, 6886041675346, 9091657851767, 11293079725649, 13491566110289, 15688333616041],
  #[1930456032861, 4146388362833, 6340995790442, 8542421608017, 10742518605393, 12942615602769],
  #[1377342416465, 3596632548945, 5788944918097, 7989848270418, 14592017262161, 16791174735441],
  #[1930590250589, 4146656798289, 6337506391660, 8542555825745, 10742652823121, 12943018255953],
  #[1930858686045, 4147059451473, 6342995699281, 8542824261201, 10742921258577, 12943286691409],
  #[4685953316442, 6886175893074, 9093116946001, 11294019249745, 13492774069841, 15692199978577],
  #[1931393459797, 4133643182199, 6343935485525, 8542959789654, 10729785746293, 12943555126865],
  #[1375466776161, 3574491865203, 5790958184017, 7989982488146, 14587058544763, 16786082324607],
  #[1931661895253, 4141698080891, 6344203920981, 8543228225110, 10737033503605, 12943689344593],
  #[1932332983893, 4143174737987, 6345143445077, 8544167749206, 10739317302139, 12943823562321]
]

set_option maxRecDepth 8192 in
def edgeLevel66 : Array (Array ℕ) := #[
  #[1377345824353, 3593418924099, 5792300361297, 7991324665426, 14587478762317, 16792248477265],
  #[1932601419349, 4147998975569, 6345277662805, 8544301966934, 10730190496635, 12929483236125],
  #[4687420024401, 6886444328530, 9091523371891, 11280215794461, 13482733167433, 15693005284945],
  #[1932871951965, 4130422720106, 6333745149536, 8546313922129, 10745471395409, 12944628868689],
  #[1383382738515, 3580263204466, 5785732068948, 7996692325969, 14594030528081, 16793188001361],
  #[1936093177437, 4148401890901, 6334282020448, 8546590996056, 10745223381884, 12945031521873],
  #[1384188044883, 3595160847974, 5784255673940, 7996834920020, 14594433181265, 16793590654545],
  #[1936630048349, 4148804544085, 6336429241950, 8547253708373, 10734754399100, 12945434175057],
  #[4676019631698, 6875044222551, 9097277695569, 11296302786136, 13495326303833, 15694350607968],
  #[1939045967453, 4149609588305, 6329587283562, 8547521881681, 10746813572689, 12945971045969],
  #[4676422284882, 6880949540435, 9097546131025, 11296837822033, 13495995295313, 15695152768593],
  #[1939180185181, 4150414894673, 6329721501290, 8547523716696, 10747082008145, 12946642134609],
  #[4676556502610, 6880815322707, 9097680348753, 11297374692945, 13496532166225, 15695689639505],
  #[1938911749725, 4150951765585, 6327708235370, 8547523978841, 10747216225873, 12946776352337],
  #[1940656580189, 4146662277984, 6330124154474, 8549000373849, 10748155749969, 12947313223249],
  #[1390362060371, 3596906464096, 5778219284066, 7997900285521, 14596714882641, 16795872355921]
]

set_option maxRecDepth 8192 in
def edgeLevel67 : Array (Array ℕ) := #[
  #[1390496278099, 3601330169425, 5777413977698, 7998034503249, 14596983318097, 16796140791377],
  #[1940388144733, 4151354418769, 6328246941306, 8548195067481, 10748692620881, 12947984311889],
  #[4677630244434, 6897458058833, 9099425179217, 11298851087953, 13497473787481, 15696899696217],
  #[1390764713555, 3602403911249, 5779025901170, 7998571374161, 14597388068441, 16791334892443],
  #[4677764462162, 6897592276561, 9099559396945, 11299119523409, 13497742222937, 15691823264667],
  #[1945354200669, 4147872072556, 6348633106005, 8548463240792, 10749497927249, 12948655400529],
  #[1945488418397, 4152428422741, 6348767323733, 8548597458520, 10728715662203, 12948789618257],
  #[1945622636125, 4152562640469, 6348901541461, 8548060587608, 10749766624853, 12944114293113],
  #[4682998953554, 6882023544407, 9100498921041, 11299524011608, 13498679649873, 15697704740440],
  #[1945756853853, 4152965031505, 6349304194645, 8548865893976, 10743345394555, 12948923835985],
  #[1942536152670, 4146796495712, 6349977380445, 8545657263721, 10748294660952, 12949192271441],
  #[1392241108563, 3597040681824, 5791104185954, 7998707164756, 14598593930833, 16797751404113],
  #[1392375326291, 3601469080408, 5787614787174, 7998841382484, 14598862366289, 16796704388011],
  #[1942267717214, 4153233466961, 6349708944989, 8543241606763, 10750571669073, 12949729142353],
  #[4685146437202, 6884172338777, 9101304227409, 11300595918417, 13499353359962, 15698645050970],
  #[1392643761747, 3604148741713, 5794325673574, 7999109817940, 14599133423194, 16791737545627]
]

set_option maxRecDepth 8192 in
def edgeLevel68 : Array (Array ℕ) := #[
  #[4685280654930, 6884440774233, 9100122993579, 11300864353873, 13499487577690, 15692225917851],
  #[1394522809939, 3589926880092, 5787883222630, 8000718857809, 14599533454929, 16796300948379],
  #[1947501684317, 4143040234348, 6350512154197, 8551414457941, 10751242757713, 12950400230993],
  #[1948038555229, 4143577367340, 6351183242837, 8551951328853, 10742808523643, 12950534448721],
  #[1394791245395, 3593821553452, 5794593846882, 8001255728721, 14590699975487, 16797356065584],
  #[4678033421912, 6903354713681, 9087093400420, 11301535442513, 13497494758973, 15699716171345],
  #[1932204271209, 4154978297425, 6353598899793, 8553159026257, 10751783036513, 12951339755089],
  #[4688904795732, 6903891584593, 9086556529508, 11302075721313, 13497897412157, 15700253042257],
  #[830539392593, 3056003540561, 9652137191009, 11839902136677, 14051254036049, 16250411509329],
  #[4689173231188, 6904434222697, 9087228666743, 11302474966609, 13485281207870, 15700526458481],
  #[830807828049, 3056406193745, 9652405626465, 11850773248358, 14051259016817, 16250679944785],
  #[4689307448916, 6904965326417, 9086691795831, 11302609184337, 13497226847821, 15700924130897],
  #[1932338488937, 4156320474705, 6353607538264, 8554501203537, 10752584934993, 12951222303061],
  #[830942045777, 3056808846929, 9652539844193, 11839231048037, 14051528238697, 16251216815697],
  #[831076263505, 3055617653077, 9652674061921, 11826211928421, 14051662456425, 16250702739837],
  #[831344698961, 3057211500113, 9652942497377, 11842184100214, 14051796674153, 16251485251153]
]

set_option maxRecDepth 8192 in
def edgeLevel69 : Array (Array ℕ) := #[
  #[4688770578004, 6905770632785, 9099306951523, 11302900414845, 13498031629885, 15701729437265],
  #[1955955304021, 4147737366651, 6355486586456, 8553574536021, 10752334848856, 12953218803281],
  #[4692260501080, 6905246356305, 9090314625892, 11303299660133, 13503108834897, 15702135760485],
  #[1956357957205, 4154448252999, 6355620804184, 8544182178665, 10752869884776, 12953353021009],
  #[844229600849, 3057882588753, 9653496144764, 11843123624310, 14052621378382, 16252156339793],
  #[4692663154264, 6906441721425, 9093268202355, 11303433877861, 13502865564494, 15702668961361],
  #[1957163263573, 4157931087441, 6355755021912, 8545120916261, 10743075660668, 12953755674193],
  #[847316608593, 3058553677393, 9654297781096, 11853327055169, 14041480771152, 16252710511479]
]

def edgeLevel6 : Array (Array (Array ℕ)) := #[edgeLevel60, edgeLevel61, edgeLevel62, edgeLevel63, edgeLevel64, edgeLevel65, edgeLevel66, edgeLevel67, edgeLevel68, edgeLevel69]

set_option maxRecDepth 8192 in
def nodeLevel70 : Array (ℕ) := #[
  877899136694082353246,
  269156582261667149918,
  527410999293600872542,
  1090036693541742196830,
  822558904472953698398,
  527410999293600905310,
  527410999293600873566,
  841005648546663282782,
  267949617561531856990,
  526204034593465579614,
  1088829728841606903902,
  821351939772818405470,
  526726452150240557150,
  1089352146398381881438,
  821874357329593383006,
  1090433010308950800478
]

set_option maxRecDepth 8192 in
def nodeLevel71 : Array (ℕ) := #[
  822955221240162302046,
  822450818081896806494,
  914684538450444564574,
  526726452150240556638,
  1089352146398381880926,
  821874357329593382494,
  74781222344356542046,
  269154506383713908830,
  527408923415647631454,
  1090034617663788955742,
  822556828595000457310,
  370611598789116442718,
  527409662287461496926,
  1090035356535602821214,
  822557567466814322782,
  564303150434880600158
]

set_option maxRecDepth 8192 in
def nodeLevel72 : Array (ℕ) := #[
  1090037502782300239966,
  822559713713511741534,
  1126930990929719343198,
  822558869288581609566,
  822558622997976987742,
  527409662287461523550,
  527409662287461502046,
  1090035356535602847838,
  1090035356535602826334,
  757993963208830918750,
  822557567466814349406,
  564303150434880626782,
  822557567466814327902,
  822557567466814355550,
  822557567466814349918,
  389059081734639864926
]

set_option maxRecDepth 8192 in
def nodeLevel73 : Array (ℕ) := #[
  564303150434880605278,
  564303150434880632926,
  564303150434880606814,
  841004311540523907166,
  757994350236923895902,
  822557954494907326558,
  665760629868376137822,
  757995265030598205534,
  757994420605668073566,
  822558869288581636190,
  822558622997977014366,
  924015961693984170078,
  822558869288581644382,
  822558411891744481886,
  822558622997977014878,
  822558622997977015902
]

set_option maxRecDepth 8192 in
def nodeLevel74 : Array (ℕ) := #[
  526201958715512338526,
  1088827652963653662814,
  821349863894865164382,
  369404634088981149790,
  1089350070520428640350,
  821872281451640141918,
  369927051645756127326,
  1090430934430997559390,
  822953145362209060958,
  371007915556325046366,
  822448742203943565406,
  370503512398059550814,
  369512720480038041694,
  267948280555392481374,
  267950426802089900126,
  267947330577346082910
]

set_option maxRecDepth 8192 in
def nodeLevel75 : Array (ℕ) := #[
  1088828391835467528286,
  821350602766679029854,
  563096185734745307230,
  526204843834023622750,
  526201747609279805534,
  526202767956070381662,
  1088830538082164947038,
  821352749013376448606,
  1125724026229584050270,
  1088827441857421129822,
  1088830608450909124702,
  821349652788632631390,
  821351658297841694814,
  397074539093312944222,
  822449481075757430878,
  564195064043823708254
]

set_option maxRecDepth 8192 in
def nodeLevel76 : Array (ℕ) := #[
  821872985139081918558,
  821874075854616672350,
  822956030480720345182,
  1127327307696927946846,
  822451627322454849630,
  1126822904538662451294,
  1127399365290965874782,
  1090433784365136754782,
  822955995296348256350,
  822954939765185591390,
  1145774016586265409630,
  822450395869431740510,
  785556907722012637278,
  1089350809392242532446,
  1089350809392242510942,
  1089350809392242505310
]

set_option maxRecDepth 8192 in
def nodeLevel77 : Array (ℕ) := #[
  1089350809392242556510,
  757309416065470603358,
  821873020323454034014,
  563618603291520311390,
  821873020323454012510,
  821873020323454006878,
  821873020323454034526,
  388374534591279549534,
  563618603291520289886,
  563618603291520284254,
  563618603291520291422,
  74779885338217166430,
  1090431673302811451486,
  1090431673302811429982,
  1090431673302811475038,
  758390279976039522398
]

set_option maxRecDepth 8192 in
def nodeLevel78 : Array (ℕ) := #[
  822953884234022953054,
  564699467202089230430,
  822953884234022931550,
  822953884234022976606,
  822953884234022953566,
  389455398501848468574,
  564699467202089208926,
  564699467202089253982,
  564699467202089210462,
  1219558881818778336350,
  757741761629698170974,
  564050948855747879006,
  564195064043823734878,
  563672646487048757342,
  822449481075757435998,
  822449481075757456478
]

set_option maxRecDepth 8192 in
def nodeLevel79 : Array (ℕ) := #[
  388950995343582973022,
  564195064043823713374,
  564195064043823733854,
  564195064043823714910,
  637982040338661940318,
  388050275418108873822,
  563294344118349614174,
  563672646487048734302,
  84057300570600392286,
  526725502172194185310,
  526725079959729119326,
  526725079959729095774,
  1089351196420335509598,
  1089350774207870443614,
  1089349964967312373342,
  1089350774207870416478
]

set_option maxRecDepth 8192 in
def nodeLevel710 : Array (ℕ) := #[
  1089353026007684101726,
  1089350774207870420062,
  665076082725015822430,
  757309380881098514526,
  757309873462307758174,
  582065312180857774174,
  821872175898523874910,
  821872985139081918046,
  821874075854616671838,
  821872985139081921630,
  821872985139081945694,
  821873864748384166494,
  821874075854616700510,
  74779040913287034462,
  102449157023851361886,
  74779850153845077598
]

set_option maxRecDepth 8192 in
def nodeLevel711 : Array (ℕ) := #[
  74778126119612724830,
  582065312180857747038,
  406821243480617010270,
  582065312180857750622,
  582065312180857756254,
  665310269905639088222,
  600944788846887870558,
  619535894399277898846,
  637982251444894473310,
  693323187353464903774,
  785556907722012660830,
  1088830533271801575518,
  184940073660033546334,
  1125724021419220678750,
  184936977435289729118,
  184936625591568840798
]

set_option maxRecDepth 8192 in
def nodeLevel712 : Array (ℕ) := #[
  1125525863035616376926,
  186543319943005354078,
  186539907058912737374,
  110951139069405444190,
  1089352953165038757470,
  203909237626980279902,
  489833770769478329950,
  1126246441312457860702,
  489833770769478386270,
  489833770769478334046,
  489833770769478330974,
  1209256789644150899294,
  1126246441312457917022,
  1126246441312457864798,
  1126246441312457917534,
  74782029111013422686
]

set_option maxRecDepth 8192 in
def nodeLevel713 : Array (ℕ) := #[
  489829689382316025438,
  56331203650141562462,
  203907056195910772318,
  203905226608562153054,
  489831589338408822366,
  489831413416548378206,
  582065309706956580446,
  489831589338408830046,
  489830393069757803102,
  489831413416548380766,
  489149223626118014558,
  1125561894169097545310,
  1126174383718419932766,
  1126174383718419931230,
  28593111332701610078,
  57412067560710481502
]

set_option maxRecDepth 8192 in
def nodeLevel714 : Array (ℕ) := #[
  204990066353177110110,
  204986090519131072094,
  490914599495675160158,
  1145774014112364242526,
  490914599495675215966,
  490911256980326722142,
  490912277327117299806,
  489145107054583621214,
  9529761138135279198,
  19365974568033329246,
  527409662286790447710,
  527409662286790413406,
  527409662286790409310,
  1007025008203238789726,
  1053141868387512668766,
  564303150434209550942
]

set_option maxRecDepth 8192 in
def nodeLevel715 : Array (ℕ) := #[
  1053141868387512669790,
  822557567457284869214,
  822557567466680110174,
  822557567466277456990,
  822557567465337954910,
  822557567466277479006,
  822557567466277492830,
  389059081725110406238,
  453622685983093836894,
  389059081725378841694,
  564303150425753801310,
  564303150427767067230,
  564303150427767070302,
  564501308817813852766,
  564609395208870743134,
  564195064041676250206
]

set_option maxRecDepth 8192 in
def nodeLevel716 : Array (ℕ) := #[
  564195064036710194270,
  564195064043018440286,
  564195064043018408542,
  1154490874401724091998,
  821872985127539197022
]

def nodeLevel7 : Array (Array (ℕ)) := #[nodeLevel70, nodeLevel71, nodeLevel72, nodeLevel73, nodeLevel74, nodeLevel75, nodeLevel76, nodeLevel77, nodeLevel78, nodeLevel79, nodeLevel710, nodeLevel711, nodeLevel712, nodeLevel713, nodeLevel714, nodeLevel715, nodeLevel716]

def nodeData : ℕ → Array (Array ℕ)
  | 0 => nodeLevel0
  | 1 => nodeLevel1
  | 2 => nodeLevel2
  | 3 => nodeLevel3
  | 4 => nodeLevel4
  | 5 => nodeLevel5
  | 6 => nodeLevel6
  | 7 => nodeLevel7
  | _ => #[]

def edgeData : ℕ → Array (Array (Array ℕ))
  | 0 => edgeLevel0
  | 1 => edgeLevel1
  | 2 => edgeLevel2
  | 3 => edgeLevel3
  | 4 => edgeLevel4
  | 5 => edgeLevel5
  | 6 => edgeLevel6
  | _ => #[]

set_option maxRecDepth 8192 in
def leafMatches0 : Array (ℕ) := #[
  98737,
  98482,
  99298,
  84320,
  77034,
  83170,
  96825,
  51633,
  74216,
  97715,
  87803,
  80940,
  99889,
  87008,
  79044,
  71481
]

set_option maxRecDepth 8192 in
def leafMatches1 : Array (ℕ) := #[
  75593,
  70329,
  81640,
  96443,
  87392,
  85956,
  51899,
  66594,
  93858,
  93478,
  77734,
  46425,
  99666,
  92772,
  77418,
  79330
]

set_option maxRecDepth 8192 in
def leafMatches2 : Array (ℕ) := #[
  62416,
  76654,
  31712,
  78170,
  50825,
  57426,
  88753,
  92374,
  92981,
  91578,
  88554,
  30178,
  84533,
  82794,
  89929,
  38194
]

set_option maxRecDepth 8192 in
def leafMatches3 : Array (ℕ) := #[
  59362,
  24418,
  26161,
  9426,
  54665,
  53897,
  55465,
  83898,
  55049,
  83546,
  52745,
  68954,
  84953,
  54330,
  53129,
  53449
]

set_option maxRecDepth 8192 in
def leafMatches4 : Array (ℕ) := #[
  65062,
  67692,
  67500,
  13218,
  94630,
  79654,
  35490,
  73122,
  76198,
  49262,
  71202,
  48556,
  3618,
  72305,
  74704,
  21077
]

set_option maxRecDepth 8192 in
def leafMatches5 : Array (ℕ) := #[
  94188,
  81324,
  75839,
  98128,
  44501,
  78459,
  65919,
  80556,
  45183,
  48108,
  36351,
  47573,
  18732,
  7637,
  70866,
  82124
]

set_option maxRecDepth 8192 in
def leafMatches6 : Array (ℕ) := #[
  80086,
  51405,
  64454,
  12616,
  70096,
  41032,
  2896,
  20180,
  34388,
  18377,
  6653,
  69561,
  709,
  61664,
  92004,
  89316
]

set_option maxRecDepth 8192 in
def leafMatches7 : Array (ℕ) := #[
  65507,
  60606,
  59076,
  11468,
  86724,
  86340,
  63300,
  30908,
  57649,
  87999,
  24625,
  52337,
  73554,
  72625,
  97214,
  95546
]

set_option maxRecDepth 8192 in
def leafMatches8 : Array (ℕ) := #[
  95177,
  43113,
  82505,
  85577,
  95945,
  42105,
  60777,
  44649,
  27753,
  10194,
  73938,
  41788,
  37964,
  1746,
  71857,
  96210
]

set_option maxRecDepth 8192 in
def leafMatches9 : Array (ℕ) := #[
  43660,
  62059,
  39500,
  29419,
  9810,
  1969,
  11573,
  19253,
  5813,
  937,
  19030,
  25787,
  17504,
  29024,
  38950,
  59748
]

set_option maxRecDepth 8192 in
def leafMatches10 : Array (ℕ) := #[
  35936,
  26724,
  21673,
  27582,
  21438,
  5590,
  38566,
  60228,
  9165,
  26939,
  32854,
  20685,
  19657,
  56230,
  14705,
  55801
]

set_option maxRecDepth 8192 in
def leafMatches11 : Array (ℕ) := #[
  23618,
  56569,
  16249,
  56891,
  22289,
  75041,
  1419,
  3339,
  2587,
  3864,
  4315,
  68064,
  13924,
  49791,
  10638,
  4797
]

set_option maxRecDepth 8192 in
def leafMatches12 : Array (ℕ) := #[
  50400,
  50163,
  8170,
  104,
  67024,
  31316,
  58196,
  46952,
  13651,
  91216,
  25172,
  42488,
  61160,
  46568,
  28136,
  17872
]

set_option maxRecDepth 8192 in
def leafMatches13 : Array (ℕ) := #[
  69498,
  23194,
  30526,
  14398,
  58686,
  68407,
  8499,
  25403,
  15411,
  21921,
  12112,
  43880,
  49080,
  29880,
  6352,
  23914
]

set_option maxRecDepth 8192 in
def leafMatches14 : Array (ℕ) := #[
  42877,
  15229,
  47716,
  7780,
  28525,
  17005,
  22765,
  11007,
  5043,
  6920,
  62661,
  90822,
  90438,
  41274,
  64746,
  32482
]

set_option maxRecDepth 8192 in
def leafMatches15 : Array (ℕ) := #[
  34625,
  12838,
  89521,
  32066,
  39698,
  63554,
  33097,
  66226,
  45657,
  36613,
  33580,
  63793,
  39985,
  46012,
  36969,
  40470
]

set_option maxRecDepth 8192 in
def leafMatches16 : Array (ℕ) := #[
  16076,
  34124,
  37580,
  16617,
  35268
]

def leafMatches : Array (Array (ℕ)) := #[leafMatches0, leafMatches1, leafMatches2, leafMatches3, leafMatches4, leafMatches5, leafMatches6, leafMatches7, leafMatches8, leafMatches9, leafMatches10, leafMatches11, leafMatches12, leafMatches13, leafMatches14, leafMatches15, leafMatches16]


def byBlock {A : Type} [Inhabited A] (T : Array (Array A)) (i : ℕ) : A :=
  (T[i / 16]!)[i % 16]!

-- Each digit is an index into the shared table of individual frames.
def decodeGridRow (p : ℕ) : PartialGrid :=
  fun a =>
    let idx := p / 512 ^ facetNumber a % 512
    let code := frameCodes[idx]!
    if code = 0 then none else some (decodeNetFrame (code - 1))

def compactRow (n i : ℕ) : PartialGrid := decodeGridRow (byBlock (nodeData n) i)

def compactSize (n : ℕ) : ℕ := ([1, 1, 2, 6, 17, 58, 152, 261] : List ℕ)[n]!

def sameGrid (p q : PartialGrid) : Bool :=
  allFacets.all fun a => decide (p a = q a)

theorem sameGrid_eq {p q : PartialGrid} (h : sameGrid p q = true) : p = q := by
  funext a
  exact of_decide_eq_true (List.all_eq_true.mp h a (mem_allFacets a))

def transitionHint (n i : ℕ) (a b : Facet) : ℕ × ℕ × ℕ × ℕ :=
  let es := byBlock (edgeData n) i
  let w := (es.find? (fun row => row / (2048 * 512 * 262144) == 8 * facetNumber a + facetNumber b)).getD 0
  (w / (2048 * 512 * 262144), w / (512 * 262144) % 2048,
    w / 262144 % 512, w % 262144)

def checkedTransition (n i : ℕ) (a b : Facet) (q : PartialGrid) : Bool :=
  let step := transitionHint n i a b
  let j := step.2.1
  let h := Fin.ofNat 103 step.2.2.1
  let post := decodeNetFrame (step.2.2.2 - 1)
  decide (j < compactSize (n + 1)) &&
    sameGrid (relabelRawGrid h post (compactRow (n + 1) j)) q

def checkNode (n i : ℕ) : Bool :=
  allFacets.all fun a =>
    allFacets.all fun b =>
      (extendGrid (compactRow n i) a b).all (checkedTransition n i a b)

theorem checkNode_step {n i : ℕ} (h : checkNode n i = true) {q : PartialGrid}
    (hs : GridStep (compactRow n i) q) :
    ∃ j, j < compactSize (n + 1) ∧ GridOrbit (compactRow (n + 1) j) q := by
  obtain ⟨a,b,hab⟩ := hs
  have ha := List.all_eq_true.mp h a (mem_allFacets a)
  have hb := List.all_eq_true.mp ha b (mem_allFacets b)
  have hc := List.all_eq_true.mp hb q hab
  obtain ⟨hd,he⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨(transitionHint n i a b).2.1, of_decide_eq_true hd, ?_⟩
  rw [← sameGrid_eq he,rawGrid_eq]
  exact (GridOrbit.refl _).step _

def compactLeafIndex (i : ℕ) : Fin 261 :=
  Fin.ofNat 261 (byBlock leafMatches i / 384)

def compactLeafMotion (i : ℕ) : GridPlacement :=
  let row := byBlock leafMatches i
  let e := permOfCode (row / 8 % 6)
  let s : Fin 3 → Bool := fun k => (row % 8) / (2 ^ k.val) % 2 == 1
  let g : GridPlacement := ⟨0,e,s⟩
  let p := recoverGrid (compactRow 7 i)
  let t := (tableNet (compactLeafIndex i) (facetOfNumber (row / 48 % 8))).corner
  ⟨t - mapCorner g (p rootFacet).corner,e,s⟩

def checkLeaf (i : ℕ) : Bool :=
  decide (netCorners (tableNet (compactLeafIndex i)) =
    (partialCorners (compactRow 7 i)).image (mapCorner (compactLeafMotion i)))

theorem checkLeaf_cover {i : ℕ} (h : checkLeaf i = true) :
    unfoldingSolid (fun a => (tableNet (compactLeafIndex i) a).realize) =
      (compactLeafMotion i).realize '' solid (partialCorners (compactRow 7 i)) := by
  rw [← solid_netCorners, show netCorners (tableNet (compactLeafIndex i)) =
    (partialCorners (compactRow 7 i)).image (mapCorner (compactLeafMotion i)) from
    of_decide_eq_true h, solid_image]

def checkBlockRows (f : ℕ → Bool) (bound b : ℕ) : Bool :=
  (List.range' (b * 16) 16).all fun i => if i < bound then f i else true

theorem checkBlockRows_sound {f : ℕ → Bool} {bound i : ℕ}
    (hi : i < bound) (h : checkBlockRows f bound (i / 16) = true) : f i = true := by
  have hm : i ∈ List.range' (i / 16 * 16) 16 := by
    apply List.mem_range'_1.mpr
    omega
  have hh := List.all_eq_true.mp h i hm
  simpa [hi] using hh
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel0Block0 :
    checkBlockRows (checkNode 0) 1 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel0 (i : ℕ) (hi : i < 1) : (checkNode 0) i = true := by
  let b : Fin 1 := ⟨i / 16, by omega⟩
  apply checkBlockRows_sound hi
  change checkBlockRows (checkNode 0) 1 b.val = true
  clear_value b
  fin_cases b
  · exact checkLevel0Block0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel1Block0 :
    checkBlockRows (checkNode 1) 1 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel1 (i : ℕ) (hi : i < 1) : (checkNode 1) i = true := by
  let b : Fin 1 := ⟨i / 16, by omega⟩
  apply checkBlockRows_sound hi
  change checkBlockRows (checkNode 1) 1 b.val = true
  clear_value b
  fin_cases b
  · exact checkLevel1Block0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel2Block0 :
    checkBlockRows (checkNode 2) 2 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel2 (i : ℕ) (hi : i < 2) : (checkNode 2) i = true := by
  let b : Fin 1 := ⟨i / 16, by omega⟩
  apply checkBlockRows_sound hi
  change checkBlockRows (checkNode 2) 2 b.val = true
  clear_value b
  fin_cases b
  · exact checkLevel2Block0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel3Block0 :
    checkBlockRows (checkNode 3) 6 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel3 (i : ℕ) (hi : i < 6) : (checkNode 3) i = true := by
  let b : Fin 1 := ⟨i / 16, by omega⟩
  apply checkBlockRows_sound hi
  change checkBlockRows (checkNode 3) 6 b.val = true
  clear_value b
  fin_cases b
  · exact checkLevel3Block0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel4Block0 :
    checkBlockRows (checkNode 4) 17 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel4Block1 :
    checkBlockRows (checkNode 4) 17 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel4 (i : ℕ) (hi : i < 17) : (checkNode 4) i = true := by
  let b : Fin 2 := ⟨i / 16, by omega⟩
  apply checkBlockRows_sound hi
  change checkBlockRows (checkNode 4) 17 b.val = true
  clear_value b
  fin_cases b
  · exact checkLevel4Block0
  · exact checkLevel4Block1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel5Block0 :
    checkBlockRows (checkNode 5) 58 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel5Block1 :
    checkBlockRows (checkNode 5) 58 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel5Block2 :
    checkBlockRows (checkNode 5) 58 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel5Block3 :
    checkBlockRows (checkNode 5) 58 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel5 (i : ℕ) (hi : i < 58) : (checkNode 5) i = true := by
  let b : Fin 4 := ⟨i / 16, by omega⟩
  apply checkBlockRows_sound hi
  change checkBlockRows (checkNode 5) 58 b.val = true
  clear_value b
  fin_cases b
  · exact checkLevel5Block0
  · exact checkLevel5Block1
  · exact checkLevel5Block2
  · exact checkLevel5Block3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel6Block0 :
    checkBlockRows (checkNode 6) 152 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel6Block1 :
    checkBlockRows (checkNode 6) 152 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel6Block2 :
    checkBlockRows (checkNode 6) 152 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel6Block3 :
    checkBlockRows (checkNode 6) 152 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel6Block4 :
    checkBlockRows (checkNode 6) 152 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel6Block5 :
    checkBlockRows (checkNode 6) 152 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel6Block6 :
    checkBlockRows (checkNode 6) 152 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel6Block7 :
    checkBlockRows (checkNode 6) 152 7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel6Block8 :
    checkBlockRows (checkNode 6) 152 8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel6Block9 :
    checkBlockRows (checkNode 6) 152 9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLevel6 (i : ℕ) (hi : i < 152) : (checkNode 6) i = true := by
  let b : Fin 10 := ⟨i / 16, by omega⟩
  apply checkBlockRows_sound hi
  change checkBlockRows (checkNode 6) 152 b.val = true
  clear_value b
  fin_cases b
  · exact checkLevel6Block0
  · exact checkLevel6Block1
  · exact checkLevel6Block2
  · exact checkLevel6Block3
  · exact checkLevel6Block4
  · exact checkLevel6Block5
  · exact checkLevel6Block6
  · exact checkLevel6Block7
  · exact checkLevel6Block8
  · exact checkLevel6Block9

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLastBlock0 :
    checkBlockRows (checkLeaf) 261 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLastBlock1 :
    checkBlockRows (checkLeaf) 261 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLastBlock2 :
    checkBlockRows (checkLeaf) 261 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLastBlock3 :
    checkBlockRows (checkLeaf) 261 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLastBlock4 :
    checkBlockRows (checkLeaf) 261 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLastBlock5 :
    checkBlockRows (checkLeaf) 261 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLastBlock6 :
    checkBlockRows (checkLeaf) 261 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLastBlock7 :
    checkBlockRows (checkLeaf) 261 7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLastBlock8 :
    checkBlockRows (checkLeaf) 261 8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLastBlock9 :
    checkBlockRows (checkLeaf) 261 9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLastBlock10 :
    checkBlockRows (checkLeaf) 261 10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLastBlock11 :
    checkBlockRows (checkLeaf) 261 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLastBlock12 :
    checkBlockRows (checkLeaf) 261 12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLastBlock13 :
    checkBlockRows (checkLeaf) 261 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLastBlock14 :
    checkBlockRows (checkLeaf) 261 14 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLastBlock15 :
    checkBlockRows (checkLeaf) 261 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLastBlock16 :
    checkBlockRows (checkLeaf) 261 16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkLast (i : ℕ) (hi : i < 261) : (checkLeaf) i = true := by
  let b : Fin 17 := ⟨i / 16, by omega⟩
  apply checkBlockRows_sound hi
  change checkBlockRows (checkLeaf) 261 b.val = true
  clear_value b
  fin_cases b
  · exact checkLastBlock0
  · exact checkLastBlock1
  · exact checkLastBlock2
  · exact checkLastBlock3
  · exact checkLastBlock4
  · exact checkLastBlock5
  · exact checkLastBlock6
  · exact checkLastBlock7
  · exact checkLastBlock8
  · exact checkLastBlock9
  · exact checkLastBlock10
  · exact checkLastBlock11
  · exact checkLastBlock12
  · exact checkLastBlock13
  · exact checkLastBlock14
  · exact checkLastBlock15
  · exact checkLastBlock16


theorem checkLevels (n i : ℕ) (hn : n < 7) (hi : i < compactSize n) : checkNode n i = true := by
  interval_cases n
  · exact checkLevel0 i hi
  · exact checkLevel1 i hi
  · exact checkLevel2 i hi
  · exact checkLevel3 i hi
  · exact checkLevel4 i hi
  · exact checkLevel5 i hi
  · exact checkLevel6 i hi

set_option maxRecDepth 8192 in
theorem gridSearchCovered (n : ℕ) (hn : n ≤ 7) :
    ∀ p ∈ gridSearch n, ∃ i < compactSize n, GridOrbit (compactRow n i) p := by
  induction n with
  | zero =>
    intro p hp
    have he : p = startGrid := by simpa [gridSearch] using hp
    have hc : compactRow 0 0 = startGrid := by
      exact sameGrid_eq (by decide +kernel)
    exact ⟨0, by decide +kernel, he ▸ hc ▸ GridOrbit.refl _⟩
  | succ n ih =>
    intro p hp
    simp only [gridSearch,List.mem_flatMap] at hp
    obtain ⟨p0,hp0,a,_,b,_,hstep⟩ := hp
    have hn' : n < 7 := by omega
    obtain ⟨i,hi,ho⟩ := ih (by omega) p0 hp0
    obtain ⟨q,hq,hr⟩ := ho.lift_step ⟨a,b,hstep⟩
    obtain ⟨j,hj,h'⟩ := checkNode_step (checkLevels n i hn' hi) hq
    exact ⟨j,hj,h'.trans hr⟩

theorem partialCorners_of_total (g : Facet → GridPlacement) :
    partialCorners (fun a => some (g a)) = netCorners g := by
  ext c
  simp [mem_partialCorners,netCorners]

theorem covers_actual_unfoldings (r : NormalizedUnfolding) :
    ∃ (i : Fin 261) (t : Placement),
      unfoldingSolid (fun a => (tableNet i a).realize) =
        t '' unfoldingSolid (fun a => (r.val a).realize) := by
  obtain ⟨i,hi,ho⟩ := gridSearchCovered 7 (by decide +kernel) _ (gridSearch_complete r)
  obtain ⟨u,hu⟩ := ho.congruent_solid
  rw [partialCorners_of_total,solid_netCorners] at hu
  refine ⟨compactLeafIndex i,u.symm.trans (compactLeafMotion i).realize,?_⟩
  have hh := checkLeaf_cover (checkLast i hi)
  rw [hh]
  have hb : solid (partialCorners (compactRow 7 i)) =
      u.symm '' unfoldingSolid (fun a => (r.val a).realize) := by
    rw [hu,Set.image_image]
    change _ = (u.trans u.symm) '' _
    have he : (⇑(u.trans u.symm) : Space → Space) = id := funext u.symm_apply_apply
    rw [he,Set.image_id]
  rw [hb,Set.image_image]
  rfl
set_option maxRecDepth 8192 in
def rankRows0 : Array (ℕ) := #[
  19,
  4,
  121,
  24,
  182,
  164,
  36,
  254,
  7,
  217,
  153,
  141,
  113,
  150,
  255,
  234
]

set_option maxRecDepth 8192 in
def rankRows1 : Array (ℕ) := #[
  103,
  143,
  214,
  248,
  215,
  26,
  108,
  166,
  69,
  230,
  126,
  223,
  210,
  172,
  171,
  91
]

set_option maxRecDepth 8192 in
def rankRows2 : Array (ℕ) := #[
  3,
  258,
  56,
  74,
  211,
  12,
  65,
  106,
  206,
  184,
  196,
  72,
  6,
  107,
  10,
  114
]

set_option maxRecDepth 8192 in
def rankRows3 : Array (ℕ) := #[
  131,
  250,
  167,
  111,
  124,
  120,
  177,
  142,
  243,
  77,
  27,
  154,
  90,
  25,
  159,
  181
]

set_option maxRecDepth 8192 in
def rankRows4 : Array (ℕ) := #[
  102,
  0,
  178,
  253,
  122,
  162,
  155,
  116,
  71,
  81,
  185,
  190,
  35,
  86,
  236,
  244
]

set_option maxRecDepth 8192 in
def rankRows5 : Array (ℕ) := #[
  85,
  59,
  48,
  189,
  147,
  226,
  242,
  144,
  110,
  209,
  213,
  34,
  194,
  146,
  29,
  222
]

set_option maxRecDepth 8192 in
def rankRows6 : Array (ℕ) := #[
  148,
  165,
  193,
  216,
  63,
  43,
  140,
  16,
  202,
  149,
  13,
  2,
  133,
  145,
  192,
  231
]

set_option maxRecDepth 8192 in
def rankRows7 : Array (ℕ) := #[
  54,
  32,
  15,
  138,
  203,
  80,
  168,
  53,
  115,
  169,
  66,
  11,
  73,
  98,
  83,
  136
]

set_option maxRecDepth 8192 in
def rankRows8 : Array (ℕ) := #[
  88,
  239,
  156,
  204,
  135,
  191,
  129,
  180,
  92,
  186,
  259,
  225,
  123,
  157,
  18,
  220
]

set_option maxRecDepth 8192 in
def rankRows9 : Array (ℕ) := #[
  205,
  75,
  100,
  247,
  30,
  195,
  17,
  117,
  45,
  9,
  152,
  39,
  41,
  139,
  198,
  23
]

set_option maxRecDepth 8192 in
def rankRows10 : Array (ℕ) := #[
  78,
  58,
  183,
  179,
  60,
  240,
  119,
  170,
  218,
  105,
  228,
  79,
  137,
  246,
  252,
  93
]

set_option maxRecDepth 8192 in
def rankRows11 : Array (ℕ) := #[
  188,
  251,
  55,
  99,
  22,
  109,
  158,
  174,
  233,
  238,
  118,
  207,
  47,
  257,
  68,
  57
]

set_option maxRecDepth 8192 in
def rankRows12 : Array (ℕ) := #[
  241,
  104,
  28,
  173,
  95,
  208,
  112,
  89,
  21,
  42,
  84,
  163,
  70,
  197,
  38,
  160
]

set_option maxRecDepth 8192 in
def rankRows13 : Array (ℕ) := #[
  245,
  175,
  62,
  227,
  201,
  187,
  96,
  132,
  127,
  249,
  219,
  237,
  161,
  199,
  61,
  8
]

set_option maxRecDepth 8192 in
def rankRows14 : Array (ℕ) := #[
  200,
  51,
  128,
  49,
  52,
  125,
  94,
  37,
  33,
  82,
  20,
  14,
  50,
  67,
  87,
  235
]

set_option maxRecDepth 8192 in
def rankRows15 : Array (ℕ) := #[
  176,
  101,
  134,
  46,
  31,
  5,
  229,
  256,
  224,
  232,
  260,
  44,
  97,
  1,
  151,
  212
]

set_option maxRecDepth 8192 in
def rankRows16 : Array (ℕ) := #[
  130,
  76,
  64,
  221,
  40
]

def rankRows : Array (Array (ℕ)) := #[rankRows0, rankRows1, rankRows2, rankRows3, rankRows4, rankRows5, rankRows6, rankRows7, rankRows8, rankRows9, rankRows10, rankRows11, rankRows12, rankRows13, rankRows14, rankRows15, rankRows16]

set_option maxRecDepth 8192 in
def orderedKeys0 : Array (ℕ) := #[
  6140338,
  10395424,
  11020108,
  14212518,
  19794936,
  25899268,
  32595309,
  43575174,
  44671402,
  45708274,
  49140069,
  54685662,
  55262197,
  64258745,
  69675644,
  80404458
]

set_option maxRecDepth 8192 in
def orderedKeys1 : Array (ℕ) := #[
  80428006,
  84978716,
  86199994,
  100044933,
  104693778,
  108133953,
  111263005,
  122122153,
  128744152,
  132779478,
  135225691,
  144349311,
  145591654,
  148397711,
  150140600,
  153441843
]

set_option maxRecDepth 8192 in
def orderedKeys2 : Array (ℕ) := #[
  154955893,
  155184280,
  163789156,
  165236311,
  165980966,
  167501918,
  174170481,
  177522134,
  181391038,
  181705742,
  193850628,
  200118050,
  202327738,
  205512085,
  210597496,
  214043661
]

set_option maxRecDepth 8192 in
def orderedKeys3 : Array (ℕ) := #[
  216190979,
  219438017,
  229257684,
  229875892,
  239611907,
  241219682,
  246722285,
  249714444,
  252214686,
  253226697,
  255808767,
  260382195,
  264221997,
  266851810,
  276902146,
  277387099
]

set_option maxRecDepth 8192 in
def orderedKeys4 : Array (ℕ) := #[
  280902408,
  288206965,
  288781752,
  289455693,
  289795371,
  293694387,
  299440867,
  301997393,
  302135525,
  305959564,
  306665736,
  308330093,
  308806657,
  310379794,
  313745501,
  315423056
]

set_option maxRecDepth 8192 in
def orderedKeys5 : Array (ℕ) := #[
  317213568,
  317934954,
  320927453,
  329973345,
  333934043,
  334644945,
  344336565,
  345120936,
  345600671,
  346120086,
  347005862,
  348693522,
  350180274,
  350820801,
  360381843,
  360871539
]

set_option maxRecDepth 8192 in
def orderedKeys6 : Array (ℕ) := #[
  361682164,
  363646271,
  366428159,
  369315712,
  373086004,
  375208878,
  377847836,
  392782719,
  399147525,
  415772544,
  417923476,
  418916749,
  423798377,
  428824369,
  433343545,
  436341029
]

set_option maxRecDepth 8192 in
def orderedKeys7 : Array (ℕ) := #[
  441522920,
  442445846,
  449482467,
  450763414,
  453056627,
  453326840,
  456365075,
  468912730,
  471390389,
  471859263,
  474204307,
  476360444,
  477905732,
  479385738,
  481944786,
  487135388
]

set_option maxRecDepth 8192 in
def orderedKeys8 : Array (ℕ) := #[
  489873407,
  491367930,
  494919361,
  495470126,
  497177847,
  498135399,
  498827373,
  498898346,
  500135216,
  502052754,
  503078981,
  506716748,
  508788267,
  511546277,
  516871265,
  517686730
]

set_option maxRecDepth 8192 in
def orderedKeys9 : Array (ℕ) := #[
  522186939,
  525073684,
  526280521,
  526813470,
  531435037,
  540799086,
  541840974,
  543247027,
  552845930,
  556831947,
  561842495,
  562955200,
  563291600,
  567331405,
  569716072,
  571002243
]

set_option maxRecDepth 8192 in
def orderedKeys10 : Array (ℕ) := #[
  574707720,
  575148726,
  578235336,
  584494707,
  589983346,
  604115600,
  607981655,
  613653189,
  614242614,
  614687646,
  616624788,
  619564611,
  621343249,
  624063146,
  629710399,
  631166265
]

set_option maxRecDepth 8192 in
def orderedKeys11 : Array (ℕ) := #[
  634298373,
  644124550,
  662174501,
  663144727,
  668251899,
  681022936,
  682745010,
  683214069,
  685991102,
  686571517,
  691004815,
  692340793,
  692444693,
  697786468,
  700472031,
  701493068
]

set_option maxRecDepth 8192 in
def orderedKeys12 : Array (ℕ) := #[
  702988558,
  706446547,
  714646971,
  727945530,
  728820278,
  728839995,
  729186516,
  733760688,
  733834210,
  736366686,
  747462304,
  750808724,
  751897779,
  754753945,
  760589912,
  761453820
]

set_option maxRecDepth 8192 in
def orderedKeys13 : Array (ℕ) := #[
  779202960,
  779785053,
  781634038,
  786287660,
  787901376,
  788056478,
  791091484,
  794413633,
  796592539,
  800170996,
  805419254,
  809146186,
  811947999,
  816705972,
  816812662,
  818103016
]

set_option maxRecDepth 8192 in
def orderedKeys14 : Array (ℕ) := #[
  819213446,
  825859843,
  833212004,
  842901823,
  847089480,
  850122698,
  854676666,
  856054296,
  857001872,
  869354559,
  869384649,
  869622871,
  874486490,
  885079811,
  901301074,
  903317432
]

set_option maxRecDepth 8192 in
def orderedKeys15 : Array (ℕ) := #[
  905001669,
  905186376,
  909537424,
  910459139,
  923951063,
  928105008,
  931501951,
  935730790,
  939561474,
  940057012,
  948190384,
  951792352,
  959507150,
  961217428,
  968209579,
  970687488
]

set_option maxRecDepth 8192 in
def orderedKeys16 : Array (ℕ) := #[
  970736542,
  971215538,
  984823805,
  992456138,
  995022816
]

def orderedKeys : Array (Array (ℕ)) := #[orderedKeys0, orderedKeys1, orderedKeys2, orderedKeys3, orderedKeys4, orderedKeys5, orderedKeys6, orderedKeys7, orderedKeys8, orderedKeys9, orderedKeys10, orderedKeys11, orderedKeys12, orderedKeys13, orderedKeys14, orderedKeys15, orderedKeys16]

set_option maxRecDepth 8192 in
def orderedOwners0 : Array (ℕ) := #[
  65,
  253,
  107,
  32,
  1,
  245,
  44,
  8,
  223,
  153,
  46,
  123,
  37,
  106,
  235,
  114
]

set_option maxRecDepth 8192 in
def orderedOwners1 : Array (ℕ) := #[
  103,
  150,
  142,
  0,
  234,
  200,
  180,
  159,
  3,
  61,
  21,
  58,
  194,
  94,
  148,
  244
]

set_option maxRecDepth 8192 in
def orderedOwners2 : Array (ℕ) := #[
  113,
  232,
  91,
  76,
  6,
  231,
  206,
  155,
  260,
  156,
  201,
  101,
  251,
  152,
  243,
  188
]

set_option maxRecDepth 8192 in
def orderedOwners3 : Array (ℕ) := #[
  82,
  227,
  236,
  225,
  228,
  119,
  112,
  178,
  34,
  191,
  161,
  81,
  164,
  222,
  210,
  100
]

set_option maxRecDepth 8192 in
def orderedOwners4 : Array (ℕ) := #[
  258,
  38,
  122,
  237,
  190,
  24,
  204,
  72,
  43,
  124,
  35,
  145,
  257,
  57,
  160,
  171
]

set_option maxRecDepth 8192 in
def orderedOwners5 : Array (ℕ) := #[
  117,
  73,
  233,
  126,
  202,
  80,
  77,
  238,
  128,
  199,
  60,
  31,
  136,
  175,
  230,
  196
]

set_option maxRecDepth 8192 in
def orderedOwners6 : Array (ℕ) := #[
  214,
  252,
  125,
  179,
  146,
  241,
  64,
  16,
  193,
  169,
  39,
  45,
  22,
  181,
  88,
  51
]

set_option maxRecDepth 8192 in
def orderedOwners7 : Array (ℕ) := #[
  198,
  12,
  47,
  120,
  71,
  151,
  186,
  166,
  53,
  2,
  68,
  140,
  52,
  229,
  26,
  216
]

set_option maxRecDepth 8192 in
def orderedOwners8 : Array (ℕ) := #[
  226,
  134,
  256,
  48,
  215,
  108,
  242,
  132,
  127,
  172,
  115,
  157,
  102,
  11,
  55,
  17
]

set_option maxRecDepth 8192 in
def orderedOwners9 : Array (ℕ) := #[
  87,
  109,
  93,
  84,
  96,
  105,
  13,
  254,
  154,
  10,
  59,
  70,
  130,
  141,
  182,
  62
]

set_option maxRecDepth 8192 in
def orderedOwners10 : Array (ℕ) := #[
  207,
  220,
  69,
  203,
  5,
  97,
  23,
  50,
  118,
  121,
  167,
  30,
  29,
  195,
  183,
  209
]

set_option maxRecDepth 8192 in
def orderedOwners11 : Array (ℕ) := #[
  240,
  54,
  66,
  163,
  135,
  63,
  4,
  162,
  41,
  74,
  137,
  213,
  176,
  83,
  75,
  133
]

set_option maxRecDepth 8192 in
def orderedOwners12 : Array (ℕ) := #[
  110,
  98,
  92,
  149,
  42,
  205,
  158,
  221,
  224,
  212,
  104,
  116,
  131,
  144,
  40,
  187
]

set_option maxRecDepth 8192 in
def orderedOwners13 : Array (ℕ) := #[
  197,
  89,
  28,
  36,
  255,
  90,
  18,
  20,
  99,
  9,
  168,
  218,
  143,
  259,
  95,
  27
]

set_option maxRecDepth 8192 in
def orderedOwners14 : Array (ℕ) := #[
  248,
  139,
  85,
  211,
  170,
  246,
  25,
  111,
  249,
  184,
  15,
  239,
  78,
  219,
  185,
  129
]

set_option maxRecDepth 8192 in
def orderedOwners15 : Array (ℕ) := #[
  165,
  192,
  86,
  56,
  79,
  208,
  173,
  147,
  19,
  217,
  49,
  177,
  174,
  67,
  7,
  14
]

set_option maxRecDepth 8192 in
def orderedOwners16 : Array (ℕ) := #[
  247,
  189,
  33,
  138,
  250
]

def orderedOwners : Array (Array (ℕ)) := #[orderedOwners0, orderedOwners1, orderedOwners2, orderedOwners3, orderedOwners4, orderedOwners5, orderedOwners6, orderedOwners7, orderedOwners8, orderedOwners9, orderedOwners10, orderedOwners11, orderedOwners12, orderedOwners13, orderedOwners14, orderedOwners15, orderedOwners16]

def gridDistanceList (c d : Grid) : ℕ :=
  (((c 0 - d 0) ^ 2 + (c 1 - d 1) ^ 2 + (c 2 - d 2) ^ 2 : ℤ)).toNat

theorem gridDistanceList_eq (c d : Grid) :
    gridDistanceList c d = gridDistance c d := by
  simp only [gridDistanceList, gridDistance, Fin.sum_univ_three] <;> ring

def signatureOnList (cs : List Grid) : List ℕ :=
  (cs.map (fun c => (cs.map (fun d => 9 ^ gridDistanceList c d)).sum)).mergeSort
    (fun x y => decide (x ≤ y))

def computeSignature (g : Facet → GridPlacement) : List ℕ :=
  signatureOnList (allFacets.map (fun a => (g a).corner))

theorem shapeSignature_eq_compute (g : Facet → GridPlacement) (hg : IsGridUnfolding g) :
    shapeSignature (netCorners g) = computeSignature g := by
  let cs := allFacets.map (fun a => (g a).corner)
  have hnd : cs.Nodup := List.Nodup.map hg.1 (by decide +kernel)
  have hc : netCorners g = ⟨(cs : Multiset Grid), hnd⟩ := by
    ext x
    change x ∈ netCorners g ↔ x ∈ (cs : Multiset Grid)
    simp only [netCorners, Finset.mem_image, Finset.mem_univ, true_and,
      Multiset.mem_coe, cs, List.mem_map]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, mem_allFacets a, ha⟩, fun ⟨a, _, ha⟩ => ⟨a, ha⟩⟩
  rw [hc]
  simp only [computeSignature, signatureOnList, gridDistanceList_eq] <;> rfl

def shapeKey (l : List ℕ) : ℕ :=
  (l.map (fun x => (x % 1000000007) ^ 2)).sum % 1000000007

def computeKey (g : Facet → GridPlacement) : ℕ :=
  let cs := allFacets.map (fun a => (g a).corner)
  shapeKey (cs.map (fun c => (cs.map (fun d => 9 ^ gridDistanceList c d)).sum))

theorem shapeKey_compute (g : Facet → GridPlacement) :
    shapeKey (computeSignature g) = computeKey g := by
  let cs := allFacets.map (fun a => (g a).corner)
  let ls := cs.map (fun c => (cs.map (fun d => 9 ^ gridDistanceList c d)).sum)
  change shapeKey (ls.mergeSort (fun x y => decide (x ≤ y))) = shapeKey ls
  unfold shapeKey
  rw [((List.mergeSort_perm ls _).map _).sum_eq]

def signatureRank (i : Fin 261) : Fin 261 :=
  Fin.ofNat 261 (byBlock rankRows i.val)

def signatureValue (i : Fin 261) : ℕ := byBlock orderedKeys i.val

def checkOrderedKey (n : ℕ) : Bool :=
  decide (byBlock orderedKeys n < byBlock orderedKeys (n + 1))

def checkSignatureRow (n : ℕ) : Bool :=
  let i := Fin.ofNat 261 n
  let j := signatureRank i
  decide (byBlock orderedOwners j.val = n) &&
    decide (signatureValue j = computeKey (tableNet i))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKeyBlock0 :
    checkBlockRows (checkOrderedKey) 260 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKeyBlock1 :
    checkBlockRows (checkOrderedKey) 260 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKeyBlock2 :
    checkBlockRows (checkOrderedKey) 260 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKeyBlock3 :
    checkBlockRows (checkOrderedKey) 260 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKeyBlock4 :
    checkBlockRows (checkOrderedKey) 260 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKeyBlock5 :
    checkBlockRows (checkOrderedKey) 260 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKeyBlock6 :
    checkBlockRows (checkOrderedKey) 260 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKeyBlock7 :
    checkBlockRows (checkOrderedKey) 260 7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKeyBlock8 :
    checkBlockRows (checkOrderedKey) 260 8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKeyBlock9 :
    checkBlockRows (checkOrderedKey) 260 9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKeyBlock10 :
    checkBlockRows (checkOrderedKey) 260 10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKeyBlock11 :
    checkBlockRows (checkOrderedKey) 260 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKeyBlock12 :
    checkBlockRows (checkOrderedKey) 260 12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKeyBlock13 :
    checkBlockRows (checkOrderedKey) 260 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKeyBlock14 :
    checkBlockRows (checkOrderedKey) 260 14 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKeyBlock15 :
    checkBlockRows (checkOrderedKey) 260 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKeyBlock16 :
    checkBlockRows (checkOrderedKey) 260 16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedOrderedKey (i : ℕ) (hi : i < 260) : (checkOrderedKey) i = true := by
  let b : Fin 17 := ⟨i / 16, by omega⟩
  apply checkBlockRows_sound hi
  change checkBlockRows (checkOrderedKey) 260 b.val = true
  clear_value b
  fin_cases b
  · exact checkedOrderedKeyBlock0
  · exact checkedOrderedKeyBlock1
  · exact checkedOrderedKeyBlock2
  · exact checkedOrderedKeyBlock3
  · exact checkedOrderedKeyBlock4
  · exact checkedOrderedKeyBlock5
  · exact checkedOrderedKeyBlock6
  · exact checkedOrderedKeyBlock7
  · exact checkedOrderedKeyBlock8
  · exact checkedOrderedKeyBlock9
  · exact checkedOrderedKeyBlock10
  · exact checkedOrderedKeyBlock11
  · exact checkedOrderedKeyBlock12
  · exact checkedOrderedKeyBlock13
  · exact checkedOrderedKeyBlock14
  · exact checkedOrderedKeyBlock15
  · exact checkedOrderedKeyBlock16

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRowBlock0 :
    checkBlockRows (checkSignatureRow) 261 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRowBlock1 :
    checkBlockRows (checkSignatureRow) 261 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRowBlock2 :
    checkBlockRows (checkSignatureRow) 261 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRowBlock3 :
    checkBlockRows (checkSignatureRow) 261 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRowBlock4 :
    checkBlockRows (checkSignatureRow) 261 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRowBlock5 :
    checkBlockRows (checkSignatureRow) 261 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRowBlock6 :
    checkBlockRows (checkSignatureRow) 261 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRowBlock7 :
    checkBlockRows (checkSignatureRow) 261 7 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRowBlock8 :
    checkBlockRows (checkSignatureRow) 261 8 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRowBlock9 :
    checkBlockRows (checkSignatureRow) 261 9 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRowBlock10 :
    checkBlockRows (checkSignatureRow) 261 10 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRowBlock11 :
    checkBlockRows (checkSignatureRow) 261 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRowBlock12 :
    checkBlockRows (checkSignatureRow) 261 12 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRowBlock13 :
    checkBlockRows (checkSignatureRow) 261 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRowBlock14 :
    checkBlockRows (checkSignatureRow) 261 14 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRowBlock15 :
    checkBlockRows (checkSignatureRow) 261 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRowBlock16 :
    checkBlockRows (checkSignatureRow) 261 16 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem checkedSignatureRow (i : ℕ) (hi : i < 261) : (checkSignatureRow) i = true := by
  let b : Fin 17 := ⟨i / 16, by omega⟩
  apply checkBlockRows_sound hi
  change checkBlockRows (checkSignatureRow) 261 b.val = true
  clear_value b
  fin_cases b
  · exact checkedSignatureRowBlock0
  · exact checkedSignatureRowBlock1
  · exact checkedSignatureRowBlock2
  · exact checkedSignatureRowBlock3
  · exact checkedSignatureRowBlock4
  · exact checkedSignatureRowBlock5
  · exact checkedSignatureRowBlock6
  · exact checkedSignatureRowBlock7
  · exact checkedSignatureRowBlock8
  · exact checkedSignatureRowBlock9
  · exact checkedSignatureRowBlock10
  · exact checkedSignatureRowBlock11
  · exact checkedSignatureRowBlock12
  · exact checkedSignatureRowBlock13
  · exact checkedSignatureRowBlock14
  · exact checkedSignatureRowBlock15
  · exact checkedSignatureRowBlock16


theorem signatureValue_injective : Function.Injective signatureValue := by
  have hm : StrictMono signatureValue := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact of_decide_eq_true (checkedOrderedKey i.val i.isLt)
  exact hm.injective

theorem all_signatures_distinct :
    Function.Injective (fun i : Fin 261 => shapeSignature (netCorners (tableNet i))) := by
  intro i j h
  change shapeSignature (netCorners (tableNet i)) = shapeSignature (netCorners (tableNet j)) at h
  have hc (i : Fin 261) : byBlock orderedOwners (signatureRank i).val = i.val ∧
      signatureValue (signatureRank i) = computeKey (tableNet i) := by
    have hfi : Fin.ofNat 261 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hh := checkedSignatureRow i.val i.isLt
    unfold checkSignatureRow at hh
    dsimp only at hh
    rw [hfi] at hh
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hh).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp hh).2⟩
  have hown (i : Fin 261) := (hc i).1
  have hv (i : Fin 261) := (hc i).2
  have hs : signatureRank i = signatureRank j := signatureValue_injective (by
    rw [hv,hv,← shapeKey_compute (tableNet i),← shapeKey_compute (tableNet j),
      ← shapeSignature_eq_compute _ (tableNet_valid i),
      ← shapeSignature_eq_compute _ (tableNet_valid j), h])
  apply Fin.ext
  rw [← hown i, hs, hown j]

theorem final_from_cover : type_of% @OMA.S_mo_420028.main := by
  obtain ⟨m,n,l,period,pose,residues⟩ := covering_certificate
  let g := posedNet pose
  let corner (i : Fin 261) (a : Facet) := (g i a).corner
  let axis (i : Fin 261) (a : Facet) := (g i a).axis
  let sign (i : Fin 261) (a : Facet) := (g i a).sign
  refine result_of_quotient_frames period corner axis sign residues ?_ ?_
    (quotient_connected period corner residues)
  · intro i
    have h := (grid_unfolding_iff _).mp (tableNet_valid i)
    have h' := unfolding_postcomp _ (pose i).realize h
    change ∀ a b, Relation.ReflTransGen (hinge (fun a => (g i a).realize)) a b
    simpa only [g, posedNet, GridPlacement.realize_followedBy] using h'.2
  · intro q hq
    obtain ⟨r,motion,hr⟩ := normalize_unfolding q hq
    have hsolid : unfoldingSolid (fun a => (r.val a).realize) = motion '' unfoldingSolid q := by
      simp only [hr, unfoldingSolid_postcomp]
    obtain ⟨i, t, ht⟩ := covers_actual_unfoldings r
    have hiff (j : Fin 261) :
        (∃ t : Placement, unfoldingSolid (fun a => (g j a).realize) = t '' unfoldingSolid q) ↔
        (∃ t : Placement, unfoldingSolid (fun a => (tableNet j a).realize) =
          t '' unfoldingSolid (fun a => (r.val a).realize)) := by
      simp only [g, posedNet, GridPlacement.realize_followedBy, unfoldingSolid_postcomp]
      rw [congruence_under_target_image, congruence_under_image motion hsolid]
    change ∃! j : Fin 261, ∃ t : Placement,
      unfoldingSolid (fun a => (g j a).realize) = t '' unfoldingSolid q
    refine ⟨i, (hiff i).mpr ⟨t,ht⟩, ?_⟩
    intro j hj
    obtain ⟨v,hv⟩ := (hiff j).mp hj
    exact all_signatures_distinct ((signature_of_congruent_nets hv).trans (signature_of_congruent_nets ht).symm)

end OMA.Mo420028

theorem OMA.solution : type_of% @OMA.S_mo_420028.main := OMA.Mo420028.final_from_cover
