import Heilbronn.Local
import Heilbronn.Symmetry

namespace Heilbronn

private def flipInterval (b : Interval) : Interval := ⟨scale - b.hi, scale - b.lo⟩

private theorem flipInterval_contains {b : Interval} {x : ℝ} (h : b.Contains x) :
    (flipInterval b).Contains (1 - x) := by
  obtain ⟨hl, hh⟩ := h
  simp only [Interval.Contains, flipInterval, Int.cast_sub, mul_sub, mul_one]
  exact ⟨sub_le_sub_left hh _, sub_le_sub_left hl _⟩

private def symRectangle (s h v : Bool) (b : Rectangle) : Rectangle :=
  let x := if h then flipInterval b.x else b.x
  let y := if v then flipInterval b.y else b.y
  if s then ⟨y, x⟩ else ⟨x, y⟩

private theorem symRectangle_contains (s h v : Bool) {b : Rectangle} {p : Point ℝ}
    (hp : b.Contains p) : (symRectangle s h v b).Contains (squareSymmetry s h v p) := by
  have hx := hp.1
  have hy := hp.2
  have fx := flipInterval_contains hx
  have fy := flipInterval_contains hy
  cases s <;> cases h <;> cases v <;>
    simp [symRectangle, squareSymmetry, reflectX, reflectY, Rectangle.Contains] <;> tauto

/-- Integer comparison with the closed radius-1/120 neighborhood, using the
native box scale and Goldberg coordinates at scale 18. -/
def checkNearGoldberg (b : Interval) (center : ℤ) : Bool :=
  decide (120 * (scale * center - 18 * b.lo) ≤ 18 * scale ∧
          120 * (18 * b.hi - scale * center) ≤ 18 * scale)

private theorem checkNearGoldberg_sound {b : Interval} {g : ℤ} {x : ℝ}
    (h : checkNearGoldberg b g = true) (hx : b.Contains x) : |x - (g : ℝ) / 18| ≤ 1 / 120 := by
  obtain ⟨hl, hh⟩ := of_decide_eq_true h
  have hl' : 120 * ((scale : ℝ) * g - 18 * b.lo) ≤ 18 * (scale : ℝ) := by exact_mod_cast hl
  have hh' : 120 * (18 * (b.hi : ℝ) - (scale : ℝ) * g) ≤ 18 * (scale : ℝ) := by exact_mod_cast hh
  obtain ⟨hxl, hxh⟩ := hx
  rw [abs_le]
  norm_num [scale] at *
  constructor <;> linarith

/-- The caller supplies the labeling. The checker verifies its bijectivity and
containment for every coordinate under the supplied square symmetry. -/
def checkShenTerminal (b : PlacementBox) (s h v : Bool) (label : Fin 11 → Fin 11) : Bool :=
  decide (Function.Injective label) && (List.finRange 11).all fun i =>
    let r := symRectangle s h v (b (label i))
    checkNearGoldberg r.x (goldbergInt i).1 && checkNearGoldberg r.y (goldbergInt i).2

theorem checkShenTerminal_sound {b : PlacementBox} {p : Fin 11 → Point ℝ} {s h v : Bool}
    {label : Fin 11 → Fin 11} (shen : ShenIsolation) (hsq : ∀ i, InSquare (p i))
    (hp : InPlacementBox b p) (hcheck : checkShenTerminal b s h v label = true) : ¬Strict p := by
  obtain ⟨hinj, hcoords⟩ := Bool.and_eq_true_iff.mp hcheck
  let e := Equiv.ofBijective label (Finite.injective_iff_bijective.mp (of_decide_eq_true hinj))
  apply shen_symmetry_excludes shen hsq
  refine ⟨s, h, v, e, ?_⟩
  intro i
  have hx := symRectangle_contains s h v (hp (label i))
  obtain ⟨hxcheck, hycheck⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcoords i (List.mem_finRange i))
  exact ⟨checkNearGoldberg_sound hxcheck hx.1, checkNearGoldberg_sound hycheck hx.2⟩

#print axioms checkShenTerminal_sound

end Heilbronn
