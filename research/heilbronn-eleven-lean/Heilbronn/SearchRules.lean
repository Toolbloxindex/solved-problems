import Heilbronn.Citations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity

namespace Heilbronn

abbrev Cell := Fin 32 × Fin 32

def gridInterval (i : Fin 32) : Interval :=
  ⟨2048 * i.val, 2048 * (i.val + 1)⟩

def gridCell (c : Cell) : Rectangle :=
  ⟨gridInterval c.1, gridInterval c.2⟩

theorem gridInterval_covers {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) :
    ∃ i : Fin 32, (gridInterval i).Contains x := by
  by_cases hx : x = 1
  · exact ⟨31, by norm_num [hx, gridInterval, Interval.Contains, scale]⟩
  let k := ⌊32 * x⌋
  have hk₀ : 0 ≤ k := Int.floor_nonneg.mpr (by linarith [h.1])
  have hk₁ : k < 32 := Int.floor_lt.mpr (by push_cast; linarith [lt_of_le_of_ne h.2 hx])
  have he := Int.toNat_of_nonneg hk₀
  have hkNat : k.toNat < 32 := by omega
  have hleft := Int.floor_le (32 * x)
  have hright := Int.lt_floor_add_one (32 * x)
  change (k : ℝ) ≤ 32 * x at hleft
  change 32 * x < (k : ℝ) + 1 at hright
  refine ⟨⟨k.toNat, hkNat⟩, ?_⟩
  norm_num [gridInterval, Interval.Contains, scale, he]
  exact ⟨by linarith, by linarith⟩

theorem gridCell_covers {p : Point ℝ} (hp : InSquare p) :
    ∃ c : Cell, (gridCell c).Contains p := by
  obtain ⟨i, hi⟩ := gridInterval_covers hp.1
  obtain ⟨j, hj⟩ := gridInterval_covers hp.2
  exact ⟨(i, j), hi, hj⟩

private theorem abs_grid_difference {i : Fin 32} {x y : ℝ}
    (hx : (gridInterval i).Contains x) (hy : (gridInterval i).Contains y) :
    |x - y| ≤ 1 / 32 := by
  simp only [gridInterval, Interval.Contains, scale] at hx hy
  push_cast at hx hy
  exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private theorem abs_unit_difference {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- §6: two points of one closed 32×32 cell make a small triangle with every
third point of the square, irrespective of how a boundary cell is selected. -/
theorem same_cell_excludes {p q r : Point ℝ} {c : Cell} (hp : InSquare p) (hr : InSquare r)
    (hpc : (gridCell c).Contains p) (hqc : (gridCell c).Contains q) :
    area p q r ≤ 1 / 32 := by
  have h₁ := mul_le_mul (abs_grid_difference hqc.1 hpc.1)
    (abs_unit_difference hr.2 hp.2) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 32)
  have h₂ := mul_le_mul (abs_grid_difference hqc.2 hpc.2)
    (abs_unit_difference hr.1 hp.1) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 32)
  have h := abs_sub_le
    ((q.1 - p.1) * (r.2 - p.2)) 0 ((q.2 - p.2) * (r.1 - p.1))
  simp only [sub_zero, zero_sub, abs_neg, abs_mul] at h
  unfold area det
  linarith

theorem grid_assignment_injective {p : Fin 11 → Point ℝ} {cells : Fin 11 → Cell}
    (square : ∀ i, InSquare (p i)) (strict : Strict p)
    (inCells : ∀ i, (gridCell (cells i)).Contains (p i)) : Function.Injective cells := by
  intro i j hc
  by_contra hij
  have ht : ∃ k : Fin 11, i ≠ k ∧ j ≠ k := by
    by_cases h0 : i ≠ 0 ∧ j ≠ 0
    · exact ⟨0, h0⟩
    by_cases h1 : i ≠ 1 ∧ j ≠ 1
    · exact ⟨1, h1⟩
    exact ⟨2, by omega⟩
  obtain ⟨k, hik, hjk⟩ := ht
  have hi := inCells i
  rw [hc] at hi
  have hb := same_cell_excludes (square i) (square k) hi (inCells j)
  have ha := strict.distinct hij hjk hik
  norm_num [threshold] at ha
  linarith

def Interval.intersect (a b : Interval) : Interval :=
  ⟨max a.lo b.lo, min a.hi b.hi⟩

def Rectangle.intersect (a b : Rectangle) : Rectangle :=
  ⟨a.x.intersect b.x, a.y.intersect b.y⟩

theorem Interval.contains_intersect {a b : Interval} {x : ℝ}
    (ha : a.Contains x) (hb : b.Contains x) : (a.intersect b).Contains x := by
  simp [Interval.intersect, Interval.Contains, Int.cast_max, Int.cast_min, ha.1, ha.2, hb.1, hb.2]

theorem Rectangle.contains_intersect {a b : Rectangle} {p : Point ℝ}
    (ha : a.Contains p) (hb : b.Contains p) : (a.intersect b).Contains p :=
  ⟨Interval.contains_intersect ha.1 hb.1, Interval.contains_intersect ha.2 hb.2⟩

/-- §6: a support coordinate shared by two projections cannot belong to an
empty intersection. -/
theorem empty_projection_excludes {a b : Interval} {x : ℝ}
    (empty : (a.intersect b).hi < (a.intersect b).lo)
    (ha : a.Contains x) (hb : b.Contains x) : False := by
  have h := Interval.contains_intersect ha hb
  have hle : (a.intersect b).lo ≤ (a.intersect b).hi := by exact_mod_cast h.1.trans h.2
  exact (not_lt_of_ge hle) empty

/-- §6: a checked support-cell pair or cell triple cannot occur in a strict
configuration. The rectangles can be the original grid cells or any checked
contractions containing the same hypothetical points. -/
theorem incompatible_triple {p : Fin 11 → Point ℝ} {a b c : Rectangle} {i j k : Fin 11}
    (hi : a.Contains (p i)) (hj : b.Contains (p j)) (hk : c.Contains (p k))
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (small : cornerExcludes a b c = true) : ¬Strict p := by
  intro hs
  exact (not_lt_of_ge (cornerExcludes_sound small hi hj hk)) (hs.distinct hij hjk hik)

/-- §6: a proper coloring of the surviving candidate graph bounds the size of
every compatible completion. `edge` represents the surviving pair checks. -/
theorem coloring_bound {α : Type} {n colors : ℕ} (edge : α → α → Prop)
    (assign : Fin n → α) (color : α → Fin colors)
    (complete : ∀ i j, i ≠ j → edge (assign i) (assign j))
    (proper : ∀ a b, edge a b → color a ≠ color b) : n ≤ colors := by
  have h : Function.Injective (color ∘ assign) := by
    intro i j heq
    by_contra hne
    exact proper _ _ (complete i j hne) heq
  simpa using Fintype.card_le_of_injective (color ∘ assign) h

noncomputable def detLinear (p q r dp dq dr : Point ℝ) : ℝ :=
  (q.2 - r.2) * dp.1 + (r.1 - q.1) * dp.2 +
  (r.2 - p.2) * dq.1 + (p.1 - r.1) * dq.2 +
  (p.2 - q.2) * dr.1 + (q.1 - p.1) * dr.2

private def shift (p d : Point ℝ) : Point ℝ := (p.1 + d.1, p.2 + d.2)

/-- The determinant's exact expansion in the six scaled center displacements. -/
theorem center_expansion (p q r dp dq dr : Point ℝ) :
    det (shift p dp) (shift q dq) (shift r dr) =
      det p q r + detLinear p q r dp dq dr + det dp dq dr := by
  simp only [shift, detLinear, det]
  ring

/-- The sum of six products of coordinate radii used for the remainder in §5. -/
theorem quadratic_radius_bound {p q r : Point ℝ} {a b c d e f : ℝ}
    (ha : |p.1| ≤ a) (hb : |p.2| ≤ b) (hc : |q.1| ≤ c)
    (hd : |q.2| ≤ d) (he : |r.1| ≤ e) (hf : |r.2| ≤ f) :
    |det p q r| ≤ a*(d+f) + c*(b+f) + e*(b+d) := by
  have hp := mul_le_mul ha hd (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hq := mul_le_mul ha hf (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hr := mul_le_mul hc hb (abs_nonneg _) ((abs_nonneg _).trans hc)
  have ht := mul_le_mul hc hf (abs_nonneg _) ((abs_nonneg _).trans hc)
  have hu := mul_le_mul he hb (abs_nonneg _) ((abs_nonneg _).trans he)
  have hv := mul_le_mul he hd (abs_nonneg _) ((abs_nonneg _).trans he)
  have expand : det p q r =
      p.1*q.2 + (-(p.1*r.2)) + (-(q.1*p.2)) + q.1*r.2 + r.1*p.2 + (-(r.1*q.2)) := by
    unfold det
    ring
  rw [expand]
  let t₁ := p.1*q.2
  let t₂ := -(p.1*r.2)
  let t₃ := -(q.1*p.2)
  let t₄ := q.1*r.2
  let t₅ := r.1*p.2
  let t₆ := -(r.1*q.2)
  have h₁ := abs_add_le t₁ t₂
  have h₂ := abs_add_le (t₁+t₂) t₃
  have h₃ := abs_add_le (t₁+t₂+t₃) t₄
  have h₄ := abs_add_le (t₁+t₂+t₃+t₄) t₅
  have h₅ := abs_add_le (t₁+t₂+t₃+t₄+t₅) t₆
  simp only [t₁, t₂, t₃, t₄, t₅, t₆, abs_neg, abs_mul] at h₁ h₂ h₃ h₄ h₅
  nlinarith

/-- §5 signed relaxation. `d = c + g*z + rest` is the scaled oriented
determinant, `totalError` bounds all deviations, and `remainingError` bounds
the terms other than this coordinate. `Tlo` is the outward-rounded threshold. -/
theorem signed_contraction_bound {d c g z rest totalError remainingError T Tlo : ℝ}
    (expand : d = c + g*z + rest) (lower : c - totalError ≤ d)
    (forceSign : -Tlo ≤ c - totalError) (rounded : Tlo ≤ T)
    (remain : rest ≤ remainingError) (large : T < |d|) :
    Tlo - c - remainingError < g*z := by
  by_cases h : 0 ≤ d
  · rw [abs_of_nonneg h] at large
    linarith
  · rw [abs_of_neg (lt_of_not_ge h)] at large
    linarith

open scoped BigOperators

/-- The box-wide contact aggregate of §6.2. The weighted linear contact
term is at most `-s*d_j` because the other terms are the nonnegative wall
contributions. `cap` is the checked upper bound on the weighted quadratic. -/
theorem contact_aggregate_excludes {ι : Type} [Fintype ι]
    (weight oriented : ι → ℝ) (signedCoordinate cap : ℝ)
    (nonneg : ∀ i, 0 ≤ weight i) (positive : ∃ i, 0 < weight i)
    (aggregate : ∑ i, weight i * oriented i ≤
      (2 / 27) * (∑ i, weight i) - signedCoordinate + cap)
    (hcap : cap ≤ signedCoordinate) :
    ∃ i, oriented i ≤ 2 / 27 := by
  by_contra! h
  obtain ⟨i, hi⟩ := positive
  have hlt : ∑ j, weight j * (2 / 27) < ∑ j, weight j * oriented j :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j).le (nonneg j))
      ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (h i) hi⟩
  rw [← Finset.sum_mul] at hlt
  nlinarith

/-- The radius-based terminal of §6.1 at `r > 0`. The bound 1268/15
is an input to this implication, as is the weighted contact estimate. -/
theorem neighborhood_estimate_excludes {ι : Type} [Fintype ι]
    (weight oriented : ι → ℝ) (r quadratic : ℝ)
    (nonneg : ∀ i, 0 ≤ weight i) (positive : ∃ i, 0 < weight i)
    (hr : 0 < r) (radius : r ≤ 1 / 85) (bound : quadratic ≤ 1268 / 15)
    (aggregate : ∑ i, weight i * oriented i ≤
      (2 / 27) * (∑ i, weight i) - r + r^2 * quadratic) :
    ∃ i, oriented i ≤ 2 / 27 := by
  have h₁ := mul_le_mul_of_nonneg_left bound hr.le
  have h₂ := mul_le_mul_of_nonneg_right radius (by norm_num : (0 : ℝ) ≤ 1268 / 15)
  have hc : r * quadratic ≤ 1 := by linarith
  have hq : r^2 * quadratic ≤ r := by
    nlinarith [mul_le_mul_of_nonneg_left hc hr.le]
  exact contact_aggregate_excludes weight oriented r (r^2 * quadratic) nonneg positive aggregate hq

#print axioms gridCell_covers
#print axioms grid_assignment_injective
#print axioms empty_projection_excludes
#print axioms incompatible_triple
#print axioms coloring_bound
#print axioms center_expansion
#print axioms quadratic_radius_bound
#print axioms signed_contraction_bound
#print axioms contact_aggregate_excludes
#print axioms neighborhood_estimate_excludes

end Heilbronn
