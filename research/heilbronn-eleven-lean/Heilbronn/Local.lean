import Heilbronn.SearchRules

namespace Heilbronn

abbrev PlacementBox := Fin 11 → Rectangle

def InPlacementBox (b : PlacementBox) (p : Fin 11 → Point ℝ) : Prop :=
  ∀ i, (b i).Contains (p i)

def Rectangle.axis (b : Rectangle) (y : Bool) : Interval :=
  if y then b.y else b.x

def Rectangle.updateAxis (b : Rectangle) (y : Bool) (v : Interval) : Rectangle :=
  if y then ⟨b.x, v⟩ else ⟨v, b.y⟩

def PlacementBox.half (b : PlacementBox) (i : Fin 11) (y upper : Bool) (v : ℤ) : PlacementBox :=
  let a := (b i).axis y
  Function.update b i ((b i).updateAxis y (if upper then ⟨v, a.hi⟩ else ⟨a.lo, v⟩))

theorem PlacementBox.half_covers {b : PlacementBox} {p : Fin 11 → Point ℝ}
    (h : InPlacementBox b p) (i : Fin 11) (y : Bool) (v : ℤ) :
    InPlacementBox (b.half i y false v) p ∨ InPlacementBox (b.half i y true v) p := by
  cases y
  · rcases le_total (scale * (p i).1) (v : ℝ) with hl | hr
    · left; intro j; by_cases he : j = i
      · subst j; simpa [half, Rectangle.axis, Rectangle.updateAxis, Rectangle.Contains,
          Interval.Contains] using And.intro (And.intro (h i).1.1 hl) (h i).2
      · simpa [half, Function.update_of_ne he] using h j
    · right; intro j; by_cases he : j = i
      · subst j; simpa [half, Rectangle.axis, Rectangle.updateAxis, Rectangle.Contains,
          Interval.Contains] using And.intro (And.intro hr (h i).1.2) (h i).2
      · simpa [half, Function.update_of_ne he] using h j
  · rcases le_total (scale * (p i).2) (v : ℝ) with hl | hr
    · left; intro j; by_cases he : j = i
      · subst j; simpa [half, Rectangle.axis, Rectangle.updateAxis, Rectangle.Contains,
          Interval.Contains] using And.intro (h i).1 (And.intro (h i).2.1 hl)
      · simpa [half, Function.update_of_ne he] using h j
    · right; intro j; by_cases he : j = i
      · subst j; simpa [half, Rectangle.axis, Rectangle.updateAxis, Rectangle.Contains,
          Interval.Contains] using And.intro (h i).1 (And.intro hr (h i).2.2)
      · simpa [half, Function.update_of_ne he] using h j

def PlacementBox.checkEmpty (b : PlacementBox) (i : Fin 11) (y : Bool) : Bool :=
  decide (((b i).axis y).hi < ((b i).axis y).lo)

theorem PlacementBox.checkEmpty_sound {b : PlacementBox} {p : Fin 11 → Point ℝ}
    {i : Fin 11} {y : Bool} (h : b.checkEmpty i y = true) (hp : InPlacementBox b p) : False := by
  have hempty := of_decide_eq_true h
  have hi := hp i
  cases y <;> simp only [Rectangle.axis, Bool.false_eq_true, if_false, if_true] at hempty
  case false =>
    have hne : (b i).x.lo ≤ (b i).x.hi := by exact_mod_cast hi.1.1.trans hi.1.2
    exact (not_lt_of_ge hne) hempty
  case true =>
    have hne : (b i).y.lo ≤ (b i).y.hi := by exact_mod_cast hi.2.1.trans hi.2.2
    exact (not_lt_of_ge hne) hempty

def PlacementBox.checkTriangle (b : PlacementBox) (i j k : Fin 11) : Bool :=
  decide (i ≠ j ∧ j ≠ k ∧ i ≠ k) && cornerExcludes (b i) (b j) (b k)

theorem PlacementBox.checkTriangle_sound {b : PlacementBox} {p : Fin 11 → Point ℝ}
    {i j k : Fin 11} (h : b.checkTriangle i j k = true) (hp : InPlacementBox b p) : ¬Strict p := by
  obtain ⟨indices, corners⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hij, hjk, hik⟩ := of_decide_eq_true indices
  exact incompatible_triple (hp i) (hp j) (hp k) hij hjk hik corners

/-- A contraction discards one closed half after checking it against a triangle.
The retained half stays closed, including the cut itself. -/
structure SlabCut where
  point : Fin 11
  yAxis : Bool
  keepUpper : Bool
  atCoord : ℤ
  i : Fin 11
  j : Fin 11
  k : Fin 11

def SlabCut.trim (c : SlabCut) (b : PlacementBox) : PlacementBox :=
  b.half c.point c.yAxis c.keepUpper c.atCoord

def SlabCut.check (c : SlabCut) (b : PlacementBox) : Bool :=
  (b.half c.point c.yAxis (!c.keepUpper) c.atCoord).checkTriangle c.i c.j c.k

theorem SlabCut.trim_sound {b : PlacementBox} {p : Fin 11 → Point ℝ} {c : SlabCut}
    (h : c.check b = true) (hp : InPlacementBox b p) (hs : Strict p) :
    InPlacementBox (c.trim b) p := by
  rcases b.half_covers hp c.point c.yAxis c.atCoord with hlo | hhi
  · cases hk : c.keepUpper
    · simpa only [SlabCut.trim, hk] using hlo
    · have hcut := PlacementBox.checkTriangle_sound (p := p) h
      exact False.elim (hcut (by simpa only [hk, Bool.not_true] using hlo) hs)
  · cases hk : c.keepUpper
    · have hcut := PlacementBox.checkTriangle_sound (p := p) h
      exact False.elim (hcut (by simpa only [hk, Bool.not_false] using hhi) hs)
    · simpa only [SlabCut.trim, hk] using hhi

/-- Witness format for local refinement under any checked placement bounds. -/
inductive LocalWitness
  | empty (point : Fin 11) (yAxis : Bool)
  | triangle (i j k : Fin 11)
  | trim (cut : SlabCut) (next : LocalWitness)
  | split (point : Fin 11) (yAxis : Bool) (atCoord : ℤ) (lower upper : LocalWitness)

def LocalWitness.check (b : PlacementBox) : LocalWitness → Bool
  | .empty i y => b.checkEmpty i y
  | .triangle i j k => b.checkTriangle i j k
  | .trim c next => c.check b && next.check (c.trim b)
  | .split i y v l r => l.check (b.half i y false v) && r.check (b.half i y true v)

theorem LocalWitness.sound {b : PlacementBox} {p : Fin 11 → Point ℝ} {w : LocalWitness}
    (h : w.check b = true) (hp : InPlacementBox b p) : ¬Strict p := by
  intro hs
  induction w generalizing b with
  | empty i y => exact PlacementBox.checkEmpty_sound h hp
  | triangle i j k => exact PlacementBox.checkTriangle_sound h hp hs
  | trim c next ih =>
    obtain ⟨hcut, hnext⟩ := Bool.and_eq_true_iff.mp h
    exact ih hnext (SlabCut.trim_sound hcut hp hs)
  | split i y v l r il ir =>
    obtain ⟨hlo, hhi⟩ := Bool.and_eq_true_iff.mp h
    rcases b.half_covers hp i y v with hleft | hright
    · exact il hlo hleft
    · exact ir hhi hright

/-- Local preprocessing whose output remains constrained by all successful cuts. -/
def applySlabs : List SlabCut → PlacementBox → Option PlacementBox
  | [], b => some b
  | c :: rest, b => if c.check b then applySlabs rest (c.trim b) else none

theorem applySlabs_sound {cuts : List SlabCut} {b out : PlacementBox} {p : Fin 11 → Point ℝ}
    (h : applySlabs cuts b = some out) (hp : InPlacementBox b p) (hs : Strict p) :
    InPlacementBox out p := by
  induction cuts generalizing b with
  | nil =>
    have he : b = out := Option.some_inj.mp h
    simpa [← he] using hp
  | cons c rest ih =>
    by_cases hc : c.check b = true
    · exact ih (by simpa [applySlabs, hc] using h) (SlabCut.trim_sound hc hp hs)
    · simp [applySlabs, hc] at h

#print axioms LocalWitness.sound
#print axioms applySlabs_sound

end Heilbronn
