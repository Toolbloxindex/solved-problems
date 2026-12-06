import Heilbronn.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Heilbronn

def scale : ℤ := 65536

structure Interval where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

structure Rectangle where
  x : Interval
  y : Interval
  deriving DecidableEq, Repr

def Interval.Contains (b : Interval) (v : ℝ) : Prop :=
  b.lo ≤ (scale : ℝ) * v ∧ (scale : ℝ) * v ≤ b.hi

def Rectangle.Contains (b : Rectangle) (p : Point ℝ) : Prop :=
  b.x.Contains p.1 ∧ b.y.Contains p.2

def Interval.ends (b : Interval) : List ℤ :=
  if b.lo = b.hi then [b.lo] else [b.lo, b.hi]

@[simp] theorem Interval.lo_mem_ends (b : Interval) : b.lo ∈ b.ends := by
  by_cases h : b.lo = b.hi <;> simp [ends, h]

@[simp] theorem Interval.hi_mem_ends (b : Interval) : b.hi ∈ b.ends := by
  by_cases h : b.lo = b.hi <;> simp [ends, h]

def Rectangle.vertices (b : Rectangle) : List (Point ℤ) :=
  b.x.ends.flatMap fun x => b.y.ends.map fun y => (x, y)

/-- Panorias v1.1, Lemma 7.1, at doubled area 2/27 and scale 65536. -/
def cornerExcludes (a b c : Rectangle) : Bool :=
  a.vertices.all fun p => b.vertices.all fun q => c.vertices.all fun r =>
    decide (27 * |det p q r| ≤ 2 * scale ^ 2)

private theorem affine_between {f : ℝ → ℝ} {a b x s t : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) (ha : |f a| ≤ t) (hb : |f b| ≤ t)
    (diff : ∀ u v, f v - f u = (v - u) * s) :
    |f x| ≤ t := by
  rw [abs_le] at ha hb ⊢
  rcases le_total 0 s with hs | hs
  · have h₁ := mul_nonneg (sub_nonneg.mpr hax) hs
    have h₂ := mul_nonneg (sub_nonneg.mpr hxb) hs
    rw [← diff a x] at h₁
    rw [← diff x b] at h₂
    exact ⟨le_trans ha.1 (sub_nonneg.mp h₁), le_trans (sub_nonneg.mp h₂) hb.2⟩
  · have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hax) hs
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxb) hs
    rw [← diff a x] at h₁
    rw [← diff x b] at h₂
    exact ⟨le_trans hb.1 (sub_nonpos.mp h₂), le_trans (sub_nonpos.mp h₁) ha.2⟩

private theorem affine_endpoints {f : ℝ → ℝ} {b : Interval} {x s t : ℝ}
    (h : b.Contains x) (ends : ∀ u ∈ b.ends, |f (u : ℝ)| ≤ t)
    (diff : ∀ u v, f v - f u = (v - u) * s) :
    |f ((scale : ℝ) * x)| ≤ t :=
  affine_between h.1 h.2 (ends b.lo b.lo_mem_ends)
    (ends b.hi b.hi_mem_ends) diff

private theorem mem_vertices {b : Rectangle} {x y : ℤ}
    (hx : x ∈ b.x.ends) (hy : y ∈ b.y.ends) : (x, y) ∈ b.vertices :=
  List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

private theorem cast_det (p q r : Point ℤ) :
    ((det p q r : ℤ) : ℝ) = det ((p.1 : ℝ), (p.2 : ℝ)) ((q.1 : ℝ), (q.2 : ℝ))
      ((r.1 : ℝ), (r.2 : ℝ)) := by
  simp [det]

private theorem det_scale (s : ℝ) (p q r : Point ℝ) :
    det (s * p.1, s * p.2) (s * q.1, s * q.2) (s * r.1, s * r.2) =
      s ^ 2 * det p q r := by
  simp only [det]
  ring

theorem cornerExcludes_sound {a b c : Rectangle} {p q r : Point ℝ}
    (h : cornerExcludes a b c = true)
    (hp : a.Contains p) (hq : b.Contains q) (hr : c.Contains r) :
    area p q r ≤ threshold := by
  let S : ℝ := scale
  let t : ℝ := 2 * S ^ 2 / 27
  have hc (ax ay bx byCoord cx cy : ℤ)
      (hax : ax ∈ a.x.ends) (hay : ay ∈ a.y.ends) (hbx : bx ∈ b.x.ends)
      (hby : byCoord ∈ b.y.ends) (hcx : cx ∈ c.x.ends) (hcy : cy ∈ c.y.ends) :
      |det ((ax : ℝ), (ay : ℝ)) ((bx : ℝ), (byCoord : ℝ)) ((cx : ℝ), (cy : ℝ))| ≤ t := by
    have h₁ := List.all_eq_true.mp h (ax, ay) (mem_vertices hax hay)
    have h₂ := List.all_eq_true.mp h₁ (bx, byCoord) (mem_vertices hbx hby)
    have h₃ := of_decide_eq_true (List.all_eq_true.mp h₂ (cx, cy) (mem_vertices hcx hcy))
    have h₄ : (27 : ℝ) * ((|det (ax, ay) (bx, byCoord) (cx, cy)| : ℤ) : ℝ) ≤ 2 * (scale : ℝ) ^ 2 := by
      exact_mod_cast h₃
    rw [Int.cast_abs, cast_det] at h₄
    dsimp [t, S]
    linarith
  have hb : |det (S * p.1, S * p.2) (S * q.1, S * q.2) (S * r.1, S * r.2)| ≤ t := by
    refine affine_endpoints (f := fun x => det (x, S * p.2) (S * q.1, S * q.2) (S * r.1, S * r.2))
      (s := S * q.2 - S * r.2) hp.1 (fun ax hax => ?_) (by intro u v; simp only [det]; ring)
    refine affine_endpoints (f := fun y => det (ax, y) (S * q.1, S * q.2) (S * r.1, S * r.2))
      (s := S * r.1 - S * q.1) hp.2 (fun ay hay => ?_) (by intro u v; simp only [det]; ring)
    refine affine_endpoints (f := fun x => det (ax, ay) (x, S * q.2) (S * r.1, S * r.2))
      (s := S * r.2 - ay) hq.1 (fun bx hbx => ?_) (by intro u v; simp only [det]; ring)
    refine affine_endpoints (f := fun y => det (ax, ay) (bx, y) (S * r.1, S * r.2))
      (s := ax - S * r.1) hq.2 (fun byCoord hy => ?_) (by intro u v; simp only [det]; ring)
    refine affine_endpoints (f := fun x => det (ax, ay) (bx, byCoord) (x, S * r.2))
      (s := ay - byCoord) hr.1 (fun cx hcx => ?_) (by intro u v; simp only [det]; ring)
    refine affine_endpoints (f := fun y => det (ax, ay) (bx, byCoord) (cx, y))
      (s := bx - ax) hr.2 (fun cy hcy => ?_) (by intro u v; simp only [det]; ring)
    exact hc ax ay bx byCoord cx cy hax hay hbx hy hcx hcy
  rw [det_scale, abs_mul, abs_of_nonneg (sq_nonneg S)] at hb
  norm_num [t, S, scale] at hb
  unfold area threshold
  linarith

#print axioms cornerExcludes_sound

end Heilbronn
