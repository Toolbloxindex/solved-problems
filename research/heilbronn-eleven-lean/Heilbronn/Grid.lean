import Heilbronn.Local
import Heilbronn.OrderCuts
import Mathlib.Data.Finset.Card

namespace Heilbronn

/-- The selected vertices may rule out further candidates. The concrete instance
uses incompatible support-cell pairs and incompatible triples of free cells. -/
def checkCompletion {α : Type} (keep : List α → α → Bool) :
    ℕ → List α → List α → Bool
  | 0, _, _ => false
  | n + 1, selected, candidates =>
    let rec visit : List α → Bool
      | [] => true
      | v :: tail =>
        if tail.length < n then true
        else checkCompletion keep n (v :: selected) (tail.filter (keep (v :: selected))) &&
          visit tail
    visit candidates

private theorem checkCompletion_sound {α : Type} [DecidableEq α]
    (keep : List α → α → Bool) (actual : Finset α)
    (compat : ∀ selected, (∀ v ∈ selected, v ∈ actual) →
      ∀ a ∈ actual, a ∉ selected → keep selected a = true)
    {n : ℕ} {sel cand : List α} {unseen : Finset α}
    (h : checkCompletion keep n sel cand = true)
    (selected : ∀ v ∈ sel, v ∈ actual)
    (remaining : ∀ v ∈ unseen, v ∈ cand ∧ v ∈ actual ∧ v ∉ sel) :
    unseen.card < n := by
  induction n generalizing sel cand unseen with
  | zero => simp [checkCompletion] at h
  | succ n ih =>
    induction cand generalizing unseen with
    | nil =>
      have hz : unseen = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        simpa using (remaining v hv).1
      simp [hz]
    | cons v tail it =>
      by_cases short : tail.length < n
      · have small : unseen.card ≤ (v :: tail).toFinset.card :=
          Finset.card_le_card (fun a ha => List.mem_toFinset.mpr (remaining a ha).1)
        have bound := List.toFinset_card_le (v :: tail)
        simp only [List.length_cons] at bound
        omega
      have hc : checkCompletion keep n (v :: sel) (tail.filter (keep (v :: sel))) = true ∧
          checkCompletion keep (n + 1) sel tail = true := by
        simpa only [checkCompletion, checkCompletion.visit, short, if_false, Bool.and_eq_true] using h
      by_cases hv : v ∈ unseen
      · have hr := remaining v hv
        have hs : ∀ a ∈ v :: sel, a ∈ actual := by
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hr.2.1
          · exact selected a ha
        have small := ih hc.1 hs (unseen := unseen.erase v) (by
          intro a ha
          obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
          obtain ⟨hmem, hact, hsel⟩ := remaining a ha
          have ht : a ∈ tail := (List.mem_cons.mp hmem).resolve_left hne
          have hns : a ∉ v :: sel := by simp [hne, hsel]
          exact ⟨List.mem_filter.mpr ⟨ht, compat _ hs a hact hns⟩, hact, hns⟩)
        have := Finset.card_erase_add_one hv
        omega
      · exact it hc.2 (fun a ha => by
          obtain ⟨hmem, hact, hsel⟩ := remaining a ha
          exact ⟨(List.mem_cons.mp hmem).resolve_left (fun e => hv (e ▸ ha)), hact, hsel⟩)

/-- All 1,024 closed grid cells, in lexicographic coordinate order. -/
def allCells : List Cell :=
  (List.finRange 32).flatMap fun x => (List.finRange 32).map fun y => (x, y)

theorem mem_allCells (c : Cell) : c ∈ allCells := by
  rcases c with ⟨x, y⟩
  exact List.mem_flatMap.mpr ⟨x, List.mem_finRange x,
    List.mem_map.mpr ⟨y, List.mem_finRange y, rfl⟩⟩

def freeSlot (f : Family) : Fin 11 := ⟨f.count, by cases f <;> decide⟩

def supports (f : Family) : List (Fin 11) :=
  (List.finRange 11).filter fun i => decide (i.val < f.count)

def clippedCell (f : Family) (b : PlacementBox) (c : Cell) : Rectangle :=
  (b (freeSlot f)).intersect (gridCell c)

def Rectangle.checkNonempty (b : Rectangle) : Bool :=
  decide (b.x.lo ≤ b.x.hi ∧ b.y.lo ≤ b.y.hi)

theorem Rectangle.checkNonempty_of_contains {b : Rectangle} {p : Point ℝ}
    (h : b.Contains p) : b.checkNonempty = true := by
  apply decide_eq_true
  constructor
  · exact_mod_cast h.1.1.trans h.1.2
  · exact_mod_cast h.2.1.trans h.2.2

def cellPossible (f : Family) (b : PlacementBox) (c : Cell) : Bool :=
  let r := clippedCell f b c
  r.checkNonempty && (supports f).all fun i => (supports f).all fun j =>
    !(decide (i < j) && cornerExcludes (b i) (b j) r)

def cellPairPossible (f : Family) (b : PlacementBox) (a c : Cell) : Bool :=
  (supports f).all fun i => !cornerExcludes (b i) (clippedCell f b a) (clippedCell f b c)

def keepCell (f : Family) (b : PlacementBox) (triples : Bool) (chosen : List Cell) (v : Cell) : Bool :=
  chosen.all fun a => cellPairPossible f b a v &&
    (!triples || chosen.all fun c =>
      !(decide (a ≠ c) && cornerExcludes (gridCell a) (gridCell c) (gridCell v)))

def checkGrid (f : Family) (b : SupportBox) (triples : Bool) : Bool :=
  let placement := clipPlacement f (tightenOrder f b)
  checkCompletion (keepCell f placement triples) (11 - f.count) []
    (allCells.filter (cellPossible f placement))

private theorem clipPlacement_free {f : Family} {b : SupportBox} {i : Fin 11}
    (hi : f.count ≤ i.val) : clipPlacement f b i = clipPlacement f b (freeSlot f) := by
  cases f <;> fin_cases i <;> first | contradiction | rfl

theorem checkGrid_sound {f : Family} {b : SupportBox} {u : Parameters} {p : Fin 11 → Point ℝ}
    {triples : Bool} (cn : checkGrid f b triples = true) (hn : Normalized f u p)
    (hb : InSupportBox b u) : ¬Strict p := by
  intro hs
  let placement := clipPlacement f (tightenOrder f b)
  have inPlacement (i : Fin 11) : (placement i).Contains (p i) :=
    clipPlacement_contains hn (tightenOrder_sound hb hn.2.2.1) hs i
  choose cells hcells using fun i => gridCell_covers (hn.1 i)
  have injective := grid_assignment_injective hn.1 hs hcells
  let freeIndices : Finset (Fin 11) := Finset.univ.filter fun i => f.count ≤ i.val
  let actual := freeIndices.image cells
  have actualCard : actual.card = 11 - f.count := by
    rw [Finset.card_image_of_injective _ injective]
    cases f <;> decide
  have representative {a : Cell} (ha : a ∈ actual) :
      ∃ i : Fin 11, f.count ≤ i.val ∧ cells i = a := by
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp ha
    exact ⟨i, (Finset.mem_filter.mp hi).2, he⟩
  have clipped {i : Fin 11} (hi : f.count ≤ i.val) :
      (clippedCell f placement (cells i)).Contains (p i) := by
    have hb := inPlacement i
    rw [show placement i = placement (freeSlot f) from clipPlacement_free hi] at hb
    exact Rectangle.contains_intersect hb (hcells i)
  have low {i : Fin 11} (hi : i ∈ supports f) : i.val < f.count :=
    of_decide_eq_true (List.mem_filter.mp hi).2
  have possible {a : Cell} (ha : a ∈ actual) : cellPossible f placement a = true := by
    obtain ⟨k, hk, rfl⟩ := representative ha
    apply Bool.and_eq_true_iff.mpr
    refine ⟨Rectangle.checkNonempty_of_contains (clipped hk), List.all_eq_true.mpr ?_⟩
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    by_contra h
    have hcut : (decide (i < j) && cornerExcludes (placement i) (placement j)
        (clippedCell f placement (cells k))) = true := by simpa using h
    obtain ⟨hij, hsmall⟩ := Bool.and_eq_true_iff.mp hcut
    exact incompatible_triple (inPlacement i) (inPlacement j) (clipped hk)
      (ne_of_lt (of_decide_eq_true hij)) (by have := low hj; intro e; subst j; omega)
      (by have := low hi; intro e; subst i; omega) hsmall hs
  have pairPossible {a c : Cell} (ha : a ∈ actual) (hc : c ∈ actual) (hne : a ≠ c) :
      cellPairPossible f placement a c = true := by
    obtain ⟨i, hi, rfl⟩ := representative ha
    obtain ⟨j, hj, rfl⟩ := representative hc
    apply List.all_eq_true.mpr
    intro k hk
    by_contra h
    have hsmall : cornerExcludes (placement k) (clippedCell f placement (cells i))
        (clippedCell f placement (cells j)) = true := by simpa using h
    exact incompatible_triple (inPlacement k) (clipped hi) (clipped hj)
      (by have := low hk; intro e; subst k; omega) (fun e => hne (congrArg cells e))
      (by have := low hk; intro e; subst k; omega) hsmall hs
  have compat (sel : List Cell) (hsel : ∀ a ∈ sel, a ∈ actual) (v : Cell) (hv : v ∈ actual)
      (hnv : v ∉ sel) : keepCell f placement triples sel v = true := by
    apply List.all_eq_true.mpr
    intro a ha
    have hav : a ≠ v := fun e => hnv (e ▸ ha)
    refine Bool.and_eq_true_iff.mpr ⟨pairPossible (hsel a ha) hv hav, ?_⟩
    apply Bool.or_eq_true_iff.mpr
    cases triples
    · exact Or.inl rfl
    · right
      apply List.all_eq_true.mpr
      intro c hc
      by_contra h
      have hcut : (decide (a ≠ c) && cornerExcludes (gridCell a) (gridCell c) (gridCell v)) =
          true := by simpa using h
      obtain ⟨hac, hsmall⟩ := Bool.and_eq_true_iff.mp hcut
      obtain ⟨i, _, rfl⟩ := representative (hsel a ha)
      obtain ⟨j, _, rfl⟩ := representative (hsel c hc)
      obtain ⟨k, _, rfl⟩ := representative hv
      exact incompatible_triple (hcells i) (hcells j) (hcells k)
        (fun e => (of_decide_eq_true hac) (congrArg cells e))
        (fun e => hnv (congrArg cells e ▸ hc)) (fun e => hav (congrArg cells e)) hsmall hs
  have small := checkCompletion_sound _ actual compat cn (by simp)
    (unseen := actual) (fun a ha => ⟨List.mem_filter.mpr ⟨mem_allCells a, possible ha⟩, ha, by simp⟩)
  omega

#print axioms checkGrid_sound

end Heilbronn
