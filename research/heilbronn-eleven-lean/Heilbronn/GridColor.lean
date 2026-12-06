import Heilbronn.Grid

namespace Heilbronn

structure CellAnalysis where
  cuts : List SlabCut
  terminal : Option LocalWitness
  projection : Option PlacementBox

def cellStart (f : Family) (b : PlacementBox) (c : Cell) : PlacementBox :=
  Function.update b (freeSlot f) (clippedCell f b c)

/-- The arithmetic checks compare explicit projection endpoints with those
obtained from the cuts. Subsequent pair checks use the explicit endpoints. -/
def sameProjection (b out : PlacementBox) : Bool :=
  (List.finRange 11).all fun i => decide (b i = out i)

theorem sameProjection_sound {b out : PlacementBox} (h : sameProjection b out = true) : b = out := by
  funext i
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

/-- `none` is an unchecked analysis. `some none` is a checked exclusion. -/
def CellAnalysis.run (a : CellAnalysis) (f : Family) (b : PlacementBox) (c : Cell) :
    Option (Option PlacementBox) := do
  let bounds ← applySlabs a.cuts (cellStart f b c)
  match a.terminal, a.projection with
  | none, some out => if sameProjection bounds out then pure (some out) else none
  | some terminal, none => if terminal.check bounds then pure none else none
  | _, _ => none

theorem cellAnalysis_sound {f : Family} {b : PlacementBox} {c : Cell} {a : CellAnalysis}
    {p : Fin 11 → Point ℝ} {out : Option PlacementBox} (h : a.run f b c = some out)
    (hp : InPlacementBox (cellStart f b c) p) (hs : Strict p) :
    ∃ B, out = some B ∧ InPlacementBox B p := by
  unfold CellAnalysis.run at h
  cases hcuts : applySlabs a.cuts (cellStart f b c) with
  | none => simp [hcuts] at h
  | some B =>
    have hb := applySlabs_sound hcuts hp hs
    cases ht : a.terminal <;> cases hpr : a.projection
    · simp [hcuts, ht, hpr] at h
    · rename_i proj
      by_cases hw : sameProjection B proj = true
      · have hb' := sameProjection_sound hw ▸ hb
        exact ⟨proj, by simpa [hcuts, ht, hpr, hw] using h.symm, hb'⟩
      · simp [hcuts, ht, hpr, hw] at h
    · rename_i terminal
      by_cases hw : terminal.check B = true
      · exact False.elim (LocalWitness.sound hw hb hs)
      · simp [hcuts, ht, hpr, hw] at h
    · simp [hcuts, ht, hpr] at h

def pairBlocked (f : Family) (a c : PlacementBox) : Bool :=
  (supports f).any fun i =>
    let common := (a i).intersect (c i)
    !common.checkNonempty || cornerExcludes common (a (freeSlot f)) (c (freeSlot f))

structure ColoredCell where
  cell : Cell
  label : ℕ
  bounds : PlacementBox

abbrev CellRow := Cell × (Nat × CellAnalysis)

def validCellRows (f : Family) (b : PlacementBox) (rows : List CellRow) : Bool :=
  rows.all fun (cell, _, a) => (a.run f b cell).isSome

@[simp] theorem validCellRows_append (f : Family) (b : PlacementBox) (l r : List CellRow) :
    validCellRows f b (l ++ r) = (validCellRows f b l && validCellRows f b r) := by
  simp [validCellRows]

def projectedCells (rows : List CellRow) : List ColoredCell :=
  rows.filterMap fun (cell, label, a) => a.projection.map (ColoredCell.mk cell label)

def checkColorRow (f : Family) (n : ℕ) (a : ColoredCell) (tail : List ColoredCell) : Bool :=
  decide (a.label < n) && (tail.all fun c =>
    if a.cell = c.cell ∨ a.label ≠ c.label then true else pairBlocked f a.bounds c.bounds)

def checkClasses (f : Family) (n : ℕ) : List ColoredCell → Bool
  | [] => true
  | a :: tail => checkColorRow f n a tail && checkClasses f n tail

private theorem checkClasses_label {f : Family} {n : ℕ} {rows : List ColoredCell}
    {a : ColoredCell} (h : checkClasses f n rows = true) (ha : a ∈ rows) : a.label < n := by
  induction rows with
  | nil => simp at ha
  | cons c tail ih =>
    simp only [checkClasses, checkColorRow, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact of_decide_eq_true h.1.1
    · exact ih h.2 ha

private theorem checkClasses_pair {f : Family} {n : ℕ} {rows : List ColoredCell}
    {a c : ColoredCell} (h : checkClasses f n rows = true) (ha : a ∈ rows) (hc : c ∈ rows)
    (hn : a.cell ≠ c.cell) (hl : a.label = c.label) :
    pairBlocked f a.bounds c.bounds = true ∨ pairBlocked f c.bounds a.bounds = true := by
  induction rows with
  | nil => simp at ha
  | cons head tail ih =>
    simp only [checkClasses, checkColorRow, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with hhead | haTail
    · rcases List.mem_cons.mp hc with hcHead | hcTail
      · exact False.elim (hn (congrArg ColoredCell.cell (hhead.trans hcHead.symm)))
      · rw [← hhead] at h
        exact Or.inl (by simpa [hn, hl] using List.all_eq_true.mp h.1.2 c hcTail)
    · rcases List.mem_cons.mp hc with hcHead | hcTail
      · rw [← hcHead] at h
        exact Or.inr (by simpa [Ne.symm hn, hl] using List.all_eq_true.mp h.1.2 a haTail)
      · exact ih h.2 haTail hcTail

/-- The proposals for surviving cells use only projected support coordinates
and the free point in its own cell. Both sides of a pair share the supports. -/
theorem pairBlocked_sound {f : Family} {p : Fin 11 → Point ℝ} {a c : PlacementBox}
    {x y : Fin 11} (hx : f.count ≤ x.val) (hy : f.count ≤ y.val) (hxy : x ≠ y)
    (supportsA : ∀ i, i.val < f.count → (a i).Contains (p i))
    (supportsC : ∀ i, i.val < f.count → (c i).Contains (p i))
    (hxa : (a (freeSlot f)).Contains (p x)) (hyc : (c (freeSlot f)).Contains (p y))
    (blocked : pairBlocked f a c = true) : ¬Strict p := by
  obtain ⟨i, hi, hcut⟩ := List.any_eq_true.mp blocked
  have low : i.val < f.count := of_decide_eq_true (List.mem_filter.mp hi).2
  have common := Rectangle.contains_intersect (supportsA i low) (supportsC i low)
  have hnonempty := Rectangle.checkNonempty_of_contains common
  have hsmall : cornerExcludes ((a i).intersect (c i)) (a (freeSlot f)) (c (freeSlot f)) = true := by
    simpa only [hnonempty, Bool.not_true, Bool.false_or] using hcut
  exact incompatible_triple common hxa hyc (by intro e; subst x; omega) hxy
    (by intro e; subst y; omega) hsmall

private theorem run_projection {f : Family} {b : PlacementBox} {c : Cell} {a : CellAnalysis}
    {out : Option PlacementBox} (h : a.run f b c = some out) : a.projection = out := by
  unfold CellAnalysis.run at h
  cases hcuts : applySlabs a.cuts (cellStart f b c) with
  | none => simp [hcuts] at h
  | some B =>
    cases ht : a.terminal <;> cases hpr : a.projection
    · simp [hcuts, ht, hpr] at h
    · rename_i proj
      by_cases hw : sameProjection B proj = true <;> simp_all
    · rename_i terminal
      by_cases hw : terminal.check B = true <;> simp_all
    · simp [hcuts, ht, hpr] at h

private theorem cellRows_sound {f : Family} {b : PlacementBox} {p : Fin 11 → Point ℝ}
    {c : Cell} {rows : List CellRow} (h : validCellRows f b rows = true)
    (mc : c ∈ rows.map Prod.fst) (hp : InPlacementBox (cellStart f b c) p) (hs : Strict p) :
    ∃ r ∈ projectedCells rows, r.cell = c ∧ InPlacementBox r.bounds p := by
  obtain ⟨⟨cell, label, analysis⟩, hrow, rfl⟩ := List.mem_map.mp mc
  have hw := List.all_eq_true.mp h (cell, label, analysis) hrow
  cases he : analysis.run f b cell with
  | none => simp [he] at hw
  | some out =>
    obtain ⟨B, rfl, hb⟩ := cellAnalysis_sound he hp hs
    have hr := run_projection he
    exact ⟨⟨cell, label, B⟩, List.mem_filterMap.mpr ⟨(cell, label, analysis), hrow, by simp [hr]⟩,
      rfl, hb⟩

private theorem strictPerm {p : Fin 11 → Point ℝ} (hs : Strict p) (e : Equiv.Perm (Fin 11)) :
    Strict (p ∘ e) := by
  intro i j k hij hjk
  exact hs.distinct (e.injective.ne hij.ne) (e.injective.ne hjk.ne)
    (e.injective.ne (hij.trans hjk).ne)

/-- Root coloring certificates exclude any placement with more free points
than color classes. Each free point supplies its own checked cell projection. -/
theorem checkColoring_sound {f : Family} {b : SupportBox} {u : Parameters}
    {p : Fin 11 → Point ℝ} {rows : List CellRow} {cuts : List SlabCut}
    {placement : PlacementBox}
    (pre : applySlabs cuts (clipPlacement f (tightenOrder f b)) = some placement)
    (retained : ∀ i j, f.count ≤ i.val → f.count ≤ j.val → placement i = placement j)
    (coverage : rows.map Prod.fst = allCells)
    (valid : validCellRows f placement rows = true)
    (h : checkClasses f (10 - f.count) (projectedCells rows) = true)
    (hn : Normalized f u p) (hb : InSupportBox b u) : ¬Strict p := by
  intro hs
  have hp := applySlabs_sound pre (fun i =>
    clipPlacement_contains hn (tightenOrder_sound hb hn.2.2.1) hs i) hs
  let free (i : Fin (11 - f.count)) : Fin 11 := ⟨f.count + i.val, by
    have := i.isLt
    have : f.count ≤ 11 := by cases f <;> decide
    omega⟩
  have hf (i : Fin (11 - f.count)) : f.count ≤ (free i).val := by simp [free]
  have freeInj : Function.Injective free := by
    intro i j e
    apply Fin.ext
    have e := congrArg Fin.val e
    simpa [free] using e
  choose cell hcell using fun i => gridCell_covers (hn.1 i)
  have distinct := grid_assignment_injective hn.1 hs hcell
  have placeIn (i : Fin (11 - f.count)) : ∃ r ∈ projectedCells rows,
      r.cell = cell (free i) ∧ (r.bounds (freeSlot f)).Contains (p (free i)) ∧
      ∀ j, j.val < f.count → (r.bounds j).Contains (p j) := by
    let point := free i
    let c := cell point
    have hcover : c ∈ rows.map Prod.fst := coverage.symm ▸ mem_allCells c
    let e := Equiv.swap (freeSlot f) point
    have hstart : InPlacementBox (cellStart f placement c) (p ∘ e) := by
      intro j
      by_cases hj : j = freeSlot f
      · subst j
        have hr := hp point
        rw [retained point (freeSlot f) (hf i) (by rfl)] at hr
        simpa [cellStart, clippedCell, e] using Rectangle.contains_intersect hr (hcell point)
      · simp only [cellStart, Function.update_of_ne hj]
        by_cases hjp : j = point
        · subst j
          rw [Function.comp_apply, Equiv.swap_apply_right (a := freeSlot f) (b := point)]
          rw [retained point (freeSlot f) (hf i) (by rfl)]
          exact hp _
        · simpa only [e, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hj hjp] using hp j
    obtain ⟨r, hr, he, hin⟩ := cellRows_sound valid hcover hstart (strictPerm hs e)
    refine ⟨r, hr, he, ?_, ?_⟩
    · simpa [e] using hin (freeSlot f)
    · intro j hj
      have hs₁ : j ≠ freeSlot f := by intro eq; subst j; exact (lt_irrefl f.count) hj
      have hs₂ : j ≠ point := by intro eq; subst j; exact (not_lt_of_ge (hf i)) hj
      simpa [e, Equiv.swap_apply_of_ne_of_ne hs₁ hs₂] using hin j
  choose r hrmem hc hfree hsupp using placeIn
  let label (i : Fin (11 - f.count)) : Fin (10 - f.count) :=
    ⟨(r i).label, checkClasses_label h (hrmem i)⟩
  have labelInj : Function.Injective label := by
    intro i j eq
    by_contra hne
    have nc : (r i).cell ≠ (r j).cell := by
      rw [hc i, hc j]
      exact distinct.ne (freeInj.ne hne)
    have same : (r i).label = (r j).label := congrArg Fin.val eq
    rcases checkClasses_pair h (hrmem i) (hrmem j) nc same with hblocked | hblocked
    · exact pairBlocked_sound (hf i) (hf j) (freeInj.ne hne) (hsupp i) (hsupp j)
        (hfree i) (hfree j) hblocked hs
    · exact pairBlocked_sound (hf j) (hf i) (freeInj.ne (Ne.symm hne)) (hsupp j) (hsupp i)
        (hfree j) (hfree i) hblocked hs
  have hcard := Fintype.card_le_of_injective label labelInj
  simp only [Fintype.card_fin] at hcard
  cases f <;> simp [Family.count] at hcard


def rootTrim (f : Family) (b : SupportBox) (cuts : List SlabCut) : Option PlacementBox :=
  applySlabs cuts (clipPlacement f (tightenOrder f b))

def checkRootTrim (f : Family) (b : SupportBox) (cuts : List SlabCut) (p : PlacementBox) : Bool :=
  match rootTrim f b cuts with
  | none => false
  | some fromCuts => sameProjection fromCuts p && ((List.finRange 11).all fun i =>
      if f.count ≤ i.val then decide (p i = p (freeSlot f)) else true)

theorem checkColorCertificate_sound {f : Family} {b : SupportBox} {u : Parameters}
    {p : Fin 11 → Point ℝ} {cuts : List SlabCut} {rows : List CellRow} {placement : PlacementBox}
    (hroot : checkRootTrim f b cuts placement = true) (cover : rows.map Prod.fst = allCells)
    (hrows : validCellRows f placement rows = true)
    (hclasses : checkClasses f (10 - f.count) (projectedCells rows) = true)
    (hn : Normalized f u p) (hb : InSupportBox b u) : ¬Strict p := by
  cases htrim : rootTrim f b cuts with
  | none => simp [checkRootTrim, htrim] at hroot
  | some fromCuts =>
    rw [checkRootTrim, htrim] at hroot
    obtain ⟨eq, uniform⟩ := Bool.and_eq_true_iff.mp hroot
    rw [sameProjection_sound eq] at htrim
    apply checkColoring_sound htrim _ cover hrows hclasses hn hb
    have same (i : Fin 11) (hi : f.count ≤ i.val) : placement i = placement (freeSlot f) := by
      have := List.all_eq_true.mp uniform i (List.mem_finRange i)
      simp only [hi, if_true] at this
      exact of_decide_eq_true this
    exact fun i j hi hj => (same i hi).trans (same j hj).symm

#print axioms checkColoring_sound
#print axioms checkColorCertificate_sound

end Heilbronn
