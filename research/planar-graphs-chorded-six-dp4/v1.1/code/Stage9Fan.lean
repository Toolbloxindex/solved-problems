import Std

/-! Two local coloring arguments for a fan with faces tbd, bcd and bca.
Each fiber is labeled independently by `Fin 4`. Edges carry partial matchings. -/
namespace ChordedSix.Fan

abbrev Color := Fin 4

structure TwoColors where
  first : Color
  second : Color
  distinct : first ≠ second

def TwoColors.Allows (s : TwoColors) (x : Color) : Prop :=
  x = s.first ∨ x = s.second

structure ThreeColors where
  first : Color
  second : Color
  third : Color
  first_ne_second : first ≠ second
  first_ne_third : first ≠ third
  second_ne_third : second ≠ third

def ThreeColors.Allows (s : ThreeColors) (x : Color) : Prop :=
  x = s.first ∨ x = s.second ∨ x = s.third

structure Matching where
  forbids : Color → Color → Prop
  left_unique : ∀ {x y z}, forbids x z → forbids y z → x = y
  right_unique : ∀ {x y z}, forbids x y → forbids x z → y = z

structure Cover where
  tb : Matching
  td : Matching
  bc : Matching
  bd : Matching
  ba : Matching
  cd : Matching
  ac : Matching

def Cover.Coloring (m : Cover) (t b c d a : Color) : Prop :=
  ¬ m.tb.forbids t b ∧ ¬ m.td.forbids t d ∧ ¬ m.bc.forbids b c ∧
  ¬ m.bd.forbids b d ∧ ¬ m.ba.forbids b a ∧ ¬ m.cd.forbids c d ∧ ¬ m.ac.forbids a c

private def AtMostOne (p : Color → Prop) : Prop :=
  ∀ {x y}, p x → p y → x = y

private theorem avoid_one (s : TwoColors) (p : Color → Prop) (hp : AtMostOne p) :
    ∃ x, s.Allows x ∧ ¬ p x := by
  classical
  by_cases h : p s.first
  · exact ⟨s.second, Or.inr rfl, fun h' => s.distinct (hp h h')⟩
  · exact ⟨s.first, Or.inl rfl, h⟩

private theorem avoid_two (s : ThreeColors) (p q : Color → Prop)
    (hp : AtMostOne p) (hq : AtMostOne q) :
    ∃ x, s.Allows x ∧ ¬ p x ∧ ¬ q x := by
  classical
  unfold AtMostOne at hp hq
  unfold ThreeColors.Allows
  by_cases h₁ : ¬ p s.first ∧ ¬ q s.first
  · exact ⟨s.first, Or.inl rfl, h₁⟩
  by_cases h₂ : ¬ p s.second ∧ ¬ q s.second
  · exact ⟨s.second, Or.inr (Or.inl rfl), h₂⟩
  refine ⟨s.third, Or.inr (Or.inr rfl), ?_⟩
  have h12 := s.first_ne_second
  have h13 := s.first_ne_third
  have h23 := s.second_ne_third
  grind

private theorem avoid_three (p q r : Color → Prop)
    (hp : AtMostOne p) (hq : AtMostOne q) (hr : AtMostOne r) :
    ∃ x, ¬ p x ∧ ¬ q x ∧ ¬ r x := by
  classical
  unfold AtMostOne at hp hq hr
  by_cases h₀ : ¬ p 0 ∧ ¬ q 0 ∧ ¬ r 0
  · exact ⟨0, h₀⟩
  by_cases h₁ : ¬ p 1 ∧ ¬ q 1 ∧ ¬ r 1
  · exact ⟨1, h₁⟩
  by_cases h₂ : ¬ p 2 ∧ ¬ q 2 ∧ ¬ r 2
  · exact ⟨2, h₂⟩
  refine ⟨3, ?_⟩
  have h01 : (0 : Color) ≠ 1 := by decide
  have h02 : (0 : Color) ≠ 2 := by decide
  have h03 : (0 : Color) ≠ 3 := by decide
  have h12 : (1 : Color) ≠ 2 := by decide
  have h13 : (1 : Color) ≠ 3 := by decide
  have h23 : (2 : Color) ≠ 3 := by decide
  grind

/-- The fan extends from any two-element tip lists, a three-element far-middle
list, a two-element near-middle list and a full hub fiber. -/
theorem two_tip_sets (m : Cover) (ts as ds : TwoColors) (cs : ThreeColors) :
    ∃ t b c d a, ts.Allows t ∧ cs.Allows c ∧ ds.Allows d ∧ as.Allows a ∧
      m.Coloring t b c d a := by
  obtain ⟨c, hc, hca₀, hca₁⟩ :=
    avoid_two cs (m.ac.forbids as.first) (m.ac.forbids as.second)
      (fun h h' => m.ac.right_unique h h') (fun h h' => m.ac.right_unique h h')
  obtain ⟨d, hd, hcd⟩ := avoid_one ds (m.cd.forbids c) (fun h h' => m.cd.right_unique h h')
  obtain ⟨t, ht, htd⟩ := avoid_one ts (fun x => m.td.forbids x d) (fun h h' => m.td.left_unique h h')
  obtain ⟨b, htb, hbc, hbd⟩ :=
    avoid_three (m.tb.forbids t) (fun x => m.bc.forbids x c) (fun x => m.bd.forbids x d)
      (fun h h' => m.tb.right_unique h h') (fun h h' => m.bc.left_unique h h')
      (fun h h' => m.bd.left_unique h h')
  obtain ⟨a, ha, hba⟩ := avoid_one as (m.ba.forbids b) (fun h h' => m.ba.right_unique h h')
  have hac : ¬ m.ac.forbids a c := by
    rcases ha with rfl | rfl
    · exact hca₀
    · exact hca₁
  exact ⟨t, b, c, d, a, ht, hc, hd, ha, htb, htd, hbc, hbd, hba, hcd, hac⟩

/-- A fixed near tip that misses both available near-middle colors leaves at
most one forbidden far-tip color. The certificate is a single far-middle
color that misses the near-middle pair. -/
theorem near_tip_miss (m : Cover) (t : Color) (ds : TwoColors) (cs : ThreeColors)
    (miss : ∀ d, ds.Allows d → ¬ m.td.forbids t d) :
    ∃ blocked : Color → Prop, (∀ {x y}, blocked x → blocked y → x = y) ∧
      ∀ a, ¬ blocked a → ∃ b c d, cs.Allows c ∧ ds.Allows d ∧ m.Coloring t b c d a := by
  obtain ⟨c, hc, hcd₀, hcd₁⟩ :=
    avoid_two cs (fun x => m.cd.forbids x ds.first) (fun x => m.cd.forbids x ds.second)
      (fun h h' => m.cd.left_unique h h') (fun h h' => m.cd.left_unique h h')
  refine ⟨fun a => m.ac.forbids a c, (fun h h' => m.ac.left_unique h h'), ?_⟩
  intro a hac
  obtain ⟨b, htb, hbc, hba⟩ :=
    avoid_three (m.tb.forbids t) (fun x => m.bc.forbids x c) (fun x => m.ba.forbids x a)
      (fun h h' => m.tb.right_unique h h') (fun h h' => m.bc.left_unique h h')
      (fun h h' => m.ba.left_unique h h')
  obtain ⟨d, hd, hbd⟩ := avoid_one ds (m.bd.forbids b) (fun h h' => m.bd.right_unique h h')
  have hcd : ¬ m.cd.forbids c d := by
    rcases hd with rfl | rfl
    · exact hcd₀
    · exact hcd₁
  exact ⟨b, c, d, hc, hd, htb, miss d hd, hbc, hbd, hba, hcd, hac⟩

#print axioms two_tip_sets
#print axioms near_tip_miss
end ChordedSix.Fan
