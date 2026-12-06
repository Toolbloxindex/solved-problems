import Heilbronn.Support

namespace Heilbronn

inductive SplitTree (α : Type)
  | leaf (certificate : α)
  | cut (axis : Fin 6) (atValue : ℤ) (left right : SplitTree α)

def below (b : SupportBox) (axis : Fin 6) (cut : ℤ) : SupportBox :=
  fun i => if i = axis then ⟨(b i).lo, cut⟩ else b i

def above (b : SupportBox) (axis : Fin 6) (cut : ℤ) : SupportBox :=
  fun i => if i = axis then ⟨cut, (b i).hi⟩ else b i

/-- Each child is closed. Their union includes the cut coordinate in both children. -/
theorem split_covers {b : SupportBox} {u : Parameters} (h : InSupportBox b u)
    (axis : Fin 6) (cut : ℤ) :
    InSupportBox (below b axis cut) u ∨ InSupportBox (above b axis cut) u := by
  rcases le_total ((scale : ℝ) * u axis) (cut : ℝ) with hcut | hcut
  · left
    intro i
    by_cases hi : i = axis
    · subst i
      simpa [below, Interval.Contains] using And.intro (h axis).1 hcut
    · simpa [below, hi] using h i
  · right
    intro i
    by_cases hi : i = axis
    · subst i
      simpa [above, Interval.Contains] using And.intro hcut (h axis).2
    · simpa [above, hi] using h i

def SplitTree.leaves {α : Type} (b : SupportBox) : SplitTree α → List (SupportBox × α)
  | .leaf val => [(b, val)]
  | .cut i c left right => left.leaves (below b i c) ++ right.leaves (above b i c)

theorem SplitTree.covers {α : Type} (tree : SplitTree α) (b : SupportBox)
    {u : Parameters} (h : InSupportBox b u) :
    ∃ B a, (B, a) ∈ tree.leaves b ∧ InSupportBox B u := by
  induction tree generalizing b with
  | leaf a => exact ⟨b, a, by simp [SplitTree.leaves], h⟩
  | cut i c left right hl hr =>
      rcases split_covers h i c with hleft | hright
      · obtain ⟨B, a, hm, hu⟩ := hl _ hleft
        exact ⟨B, a, by simp [SplitTree.leaves, hm], hu⟩
      · obtain ⟨B, a, hm, hu⟩ := hr _ hright
        exact ⟨B, a, by simp [SplitTree.leaves, hm], hu⟩

def SplitTree.valid {α : Type} (d : ℕ) (b : SupportBox) : SplitTree α → Bool
  | .leaf _ => true
  | .cut i c left right =>
    decide (i.val < d ∧ (b i).lo < c ∧ c < (b i).hi) &&
      left.valid d (below b i c) && right.valid d (above b i c)

def SplitTree.count {α : Type} : SplitTree α → ℕ
  | .leaf _ => 1
  | .cut _ _ left right => left.count + right.count

def SplitTree.checkedCount {α : Type} (test : SupportBox → α → Bool) (b : SupportBox) :
    SplitTree α → ℕ
  | .leaf a => if test b a then 1 else 0
  | .cut i c left right =>
    left.checkedCount test (below b i c) + right.checkedCount test (above b i c)

theorem SplitTree.mem_checked {α : Type} (tree : SplitTree α) (test : SupportBox → α → Bool)
    (b B : SupportBox) (a : α) (h : (B, a) ∈ tree.leaves b)
    (checked : tree.checkedCount test b = tree.count) : test B a = true := by
  have bound (T : SplitTree α) (C : SupportBox) : T.checkedCount test C ≤ T.count := by
    induction T generalizing C with
    | leaf a => simp [checkedCount, count]; split <;> decide
    | cut i c left right hl hr => exact Nat.add_le_add (hl _) (hr _)
  induction tree generalizing b with
  | leaf v =>
    simp only [leaves, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa [checkedCount, count] using checked
  | cut i c left right hl hr =>
    simp only [checkedCount, count] at checked
    simp only [leaves, List.mem_append] at h
    have hₗ := bound left (below b i c)
    have hᵣ := bound right (above b i c)
    rcases h with h | h
    · exact hl _ h (by omega)
    · exact hr _ h (by omega)

#print axioms SplitTree.covers
#print axioms SplitTree.mem_checked

end Heilbronn
