import Heilbronn.Citations

namespace Heilbronn

/-- The oriented determinant's lower corner test at an arbitrary coordinate scale. -/
def cornerLower (a b c : Rectangle) (sign bound : ℤ) : Bool :=
  a.vertices.all fun p => b.vertices.all fun q => c.vertices.all fun r =>
    decide (bound ≤ sign * det p q r)

private theorem affine_lower_endpoints {f : ℝ → ℝ} {b : Interval} {x slope bound : ℝ}
    (hlo : (b.lo : ℝ) ≤ x) (hhi : x ≤ (b.hi : ℝ))
    (ends : ∀ u ∈ b.ends, bound ≤ f (u : ℝ))
    (diff : ∀ u v, f v - f u = (v - u) * slope) : bound ≤ f x := by
  rcases le_total 0 slope with hs | hs
  · have hm := mul_nonneg (sub_nonneg.mpr hlo) hs
    rw [← diff] at hm
    exact (ends b.lo b.lo_mem_ends).trans (sub_nonneg.mp hm)
  · have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hhi) hs
    rw [← diff] at hm
    exact (ends b.hi b.hi_mem_ends).trans (sub_nonpos.mp hm)

def Rectangle.ContainsAt (S : ℝ) (b : Rectangle) (p : Point ℝ) : Prop :=
  ((b.x.lo : ℝ) ≤ S * p.1 ∧ S * p.1 ≤ (b.x.hi : ℝ)) ∧
  ((b.y.lo : ℝ) ≤ S * p.2 ∧ S * p.2 ≤ (b.y.hi : ℝ))

theorem cornerLower_sound {a b c : Rectangle} {p q r : Point ℝ} {S : ℝ} {sign bound : ℤ}
    (h : cornerLower a b c sign bound = true) (hp : a.ContainsAt S p)
    (hq : b.ContainsAt S q) (hr : c.ContainsAt S r) :
    (bound : ℝ) ≤ S ^ 2 * ((sign : ℝ) * det p q r) := by
  have corners (ax ay bx byCoord cx cy : ℤ)
      (hax : ax ∈ a.x.ends) (hay : ay ∈ a.y.ends) (hbx : bx ∈ b.x.ends)
      (hby : byCoord ∈ b.y.ends) (hcx : cx ∈ c.x.ends) (hcy : cy ∈ c.y.ends) :
      (bound : ℝ) ≤ (sign : ℝ) * det ((ax : ℝ), (ay : ℝ)) ((bx : ℝ), (byCoord : ℝ))
        ((cx : ℝ), (cy : ℝ)) := by
    have mem_vertices {B : Rectangle} {x y : ℤ} (hx : x ∈ B.x.ends) (hy : y ∈ B.y.ends) :
        (x, y) ∈ B.vertices :=
      List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩
    have h₁ := List.all_eq_true.mp h (ax, ay) (mem_vertices hax hay)
    have h₂ := List.all_eq_true.mp h₁ (bx, byCoord) (mem_vertices hbx hby)
    have h₃ := of_decide_eq_true (List.all_eq_true.mp h₂ (cx, cy) (mem_vertices hcx hcy))
    have hc : (bound : ℝ) ≤ ((sign * det (ax, ay) (bx, byCoord) (cx, cy) : ℤ) : ℝ) := by
      exact_mod_cast h₃
    push_cast [det] at hc
    exact hc
  have hb : (bound : ℝ) ≤ (sign : ℝ) *
      det (S * p.1, S * p.2) (S * q.1, S * q.2) (S * r.1, S * r.2) := by
    refine affine_lower_endpoints (f := fun x => (sign : ℝ) *
        det (x, S * p.2) (S * q.1, S * q.2) (S * r.1, S * r.2))
      (slope := sign * (S * q.2 - S * r.2)) hp.1.1 hp.1.2 (fun ax hax => ?_)
      (by intro u v; simp only [det]; ring)
    refine affine_lower_endpoints (f := fun y => (sign : ℝ) *
        det ((ax : ℝ), y) (S * q.1, S * q.2) (S * r.1, S * r.2))
      (slope := sign * (S * r.1 - S * q.1)) hp.2.1 hp.2.2 (fun ay hay => ?_)
      (by intro u v; simp only [det]; ring)
    refine affine_lower_endpoints (f := fun x => (sign : ℝ) *
        det ((ax : ℝ), (ay : ℝ)) (x, S * q.2) (S * r.1, S * r.2))
      (slope := (sign : ℝ) * (S * r.2 - (ay : ℝ))) hq.1.1 hq.1.2 (fun bx hbx => ?_)
      (by intro u v; simp only [det]; ring)
    refine affine_lower_endpoints (f := fun y => (sign : ℝ) *
        det ((ax : ℝ), (ay : ℝ)) ((bx : ℝ), y) (S * r.1, S * r.2))
      (slope := (sign : ℝ) * ((ax : ℝ) - S * r.1)) hq.2.1 hq.2.2 (fun byCoord hby => ?_)
      (by intro u v; simp only [det]; ring)
    refine affine_lower_endpoints (f := fun x => (sign : ℝ) *
        det ((ax : ℝ), (ay : ℝ)) ((bx : ℝ), (byCoord : ℝ)) (x, S * r.2))
      (slope := (sign : ℝ) * ((ay : ℝ) - (byCoord : ℝ))) hr.1.1 hr.1.2 (fun cx hcx => ?_)
      (by intro u v; simp only [det]; ring)
    refine affine_lower_endpoints (f := fun y => (sign : ℝ) *
        det ((ax : ℝ), (ay : ℝ)) ((bx : ℝ), (byCoord : ℝ)) ((cx : ℝ), y))
      (slope := (sign : ℝ) * ((bx : ℝ) - (ax : ℝ))) hr.2.1 hr.2.2 (fun cy hcy => ?_)
      (by intro u v; simp only [det]; ring)
    exact corners ax ay bx byCoord cx cy hax hay hbx hby hcx hcy
  have scaled : det (S * p.1, S * p.2) (S * q.1, S * q.2) (S * r.1, S * r.2) =
      S ^ 2 * det p q r := by
    simp only [det]
    ring
  rwa [scaled, mul_left_comm] at hb

/-- The intersection of the unit interval with the radius-1/85 interval
around a Goldberg coordinate. Endpoints are integers at scale 18 × 85. -/
def goldbergRadiusInterval (z : ℤ) : Interval :=
  ⟨max 0 (85 * z - 18), min 1530 (85 * z + 18)⟩

def goldbergRadiusBox (i : Fin 11) : Rectangle :=
  ⟨goldbergRadiusInterval (goldbergInt i).1, goldbergRadiusInterval (goldbergInt i).2⟩

def goldbergOrientation (i j k : Fin 11) : ℤ :=
  if goldbergDet i j k < 0 then -1 else 1

private theorem radius_interval_sound {x : ℝ} {z : ℤ} (hx : 0 ≤ x ∧ x ≤ 1)
    (hd : |x - (z : ℝ) / 18| ≤ 1 / 85) :
    ((goldbergRadiusInterval z).lo : ℝ) ≤ 1530 * x ∧
    1530 * x ≤ ((goldbergRadiusInterval z).hi : ℝ) := by
  rw [abs_le] at hd
  simp only [goldbergRadiusInterval, Int.cast_max, Int.cast_min, Int.cast_zero, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat, Int.cast_add, max_le_iff, le_min_iff]
  exact ⟨⟨by linarith [hx.1], by linarith [hd.1]⟩, by linarith [hx.2], by linarith [hd.2]⟩

private theorem radius_contains {p : Fin 11 → Point ℝ} (sq : ∀ i, InSquare (p i))
    (near : NearGoldberg (1 / 85) p) (i : Fin 11) : (goldbergRadiusBox i).ContainsAt 1530 (p i) :=
  ⟨radius_interval_sound (sq i).1 (near i).1, radius_interval_sound (sq i).2 (near i).2⟩

private def contactCorners : Bool := goldbergTriples.all fun (i, j, k) =>
  if |goldbergDet i j k| = 24 then
    cornerLower (goldbergRadiusBox i) (goldbergRadiusBox j) (goldbergRadiusBox k)
      (goldbergOrientation i j k) 84660
  else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem contactCorners_checked : contactCorners = true := by decide

/-- Correia v3.0 §6.1, the oriented lower bound at the stronger radius.
This verifies the sign estimate used before the weighted facet argument. -/
theorem radius_contact_orientation {p : Fin 11 → Point ℝ} (sq : ∀ i, InSquare (p i))
    (near : NearGoldberg (1 / 85) p) {i j k : Fin 11} (hij : i < j) (hjk : j < k)
    (contact : |goldbergDet i j k| = 24) :
    (83 : ℝ) / 2295 ≤ (goldbergOrientation i j k : ℝ) * det (p i) (p j) (p k) := by
  have hmem : (i, j, k) ∈ goldbergTriples := by simp [goldbergTriples, hij, hjk]
  have checked := List.all_eq_true.mp contactCorners_checked (i, j, k) hmem
  have hc : cornerLower (goldbergRadiusBox i) (goldbergRadiusBox j) (goldbergRadiusBox k)
      (goldbergOrientation i j k) 84660 = true := by simpa [contact] using checked
  have hb := cornerLower_sound hc (radius_contains sq near i) (radius_contains sq near j)
    (radius_contains sq near k)
  norm_num at hb
  linarith

#print axioms cornerLower_sound
#print axioms contactCorners_checked
#print axioms radius_contact_orientation

end Heilbronn
