module

public import SierksmaTv42.Defs
public import SierksmaTv42.LocalCertificate
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Local Angular Words and Triangle-Partition Counts (Section 2.1)

This module develops the exact planar geometry of generic 10-point drawings in `ℝ^2`
entirely via 2x2 and 3x3 determinant algebra (with zero trigonometry):

1. Determinant identities (`det2`, `orient`, `homLine`, `det3`), Plucker and Cramer
   identities, projective nonconcurrence, and proper segment crossings (`SegCross`,
   `crossPt`).
2. Generic 10-point drawings (`IsGeneric`).
3. Elementary 2D Caratheodory theorem (`caratheodory_2d`).
4. Half-plane ray ordering (`bitOf`, `repRay`, `rayLt`, `sortedBy`, `angularWord`),
   triangle `0`-containment (`101` / `010`), and exact equality `triPartCount = birch`.
5. Classification of all 4-part Tverberg partitions of a generic 10-point drawing into
   `(1, 3, 3, 3)` point locations and `(2, 2, 3, 3)` crossing locations, yielding the
   exact total count identity Eq. (2.1).
-/

@[expose] public section

namespace SierksmaTv42

open scoped BigOperators

/-- A point or vector in the Euclidean plane `ℝ^2`. -/
abbrev Pt := Fin 2 → ℝ

/-- Two-dimensional determinant `u_0 v_1 - u_1 v_0`. -/
def det2 (u v : Pt) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Signed orientation `det2 (q - p) (r - p)` of a triple `(p, q, r)` in `ℝ^2`. -/
def orient (p q r : Pt) : ℝ :=
  det2 (q - p) (r - p)

/-- Homogeneous line vector `(p_1 - q_1, q_0 - p_0, det2 p q)` of the line through `p` and `q`. -/
def homLine (p q : Pt) : Fin 3 → ℝ :=
  ![p 1 - q 1, q 0 - p 0, det2 p q]

/-- Three-dimensional determinant of three vectors in `ℝ^3`. -/
def det3 (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
  u 1 * (v 0 * w 2 - v 2 * w 0) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

/-! ### Determinant and orientation identities -/

theorem det2_self (u : Pt) : det2 u u = 0 := by
  simp [det2]; ring

theorem det2_antisymm (u v : Pt) : det2 u v = -det2 v u := by
  simp [det2]; ring

theorem det2_neg_left (u v : Pt) : det2 (-u) v = -det2 u v := by
  simp [det2]; ring

theorem det2_neg_right (u v : Pt) : det2 u (-v) = -det2 u v := by
  simp [det2]; ring

theorem det2_smul_left (c : ℝ) (u v : Pt) : det2 (c • u) v = c * det2 u v := by
  simp [det2]; ring

theorem det2_smul_right (c : ℝ) (u v : Pt) : det2 u (c • v) = c * det2 u v := by
  simp [det2]; ring

theorem det2_add_left (u1 u2 v : Pt) : det2 (u1 + u2) v = det2 u1 v + det2 u2 v := by
  simp [det2]; ring

theorem det2_add_right (u v1 v2 : Pt) : det2 u (v1 + v2) = det2 u v1 + det2 u v2 := by
  simp [det2]; ring

theorem det2_sub_left (u1 u2 v : Pt) : det2 (u1 - u2) v = det2 u1 v - det2 u2 v := by
  simp [det2]; ring

theorem det2_sub_right (u v1 v2 : Pt) : det2 u (v1 - v2) = det2 u v1 - det2 u v2 := by
  simp [det2]; ring

theorem det2_sum_left {ι : Type*} (s : Finset ι) (u : ι → Pt) (v : Pt) :
    det2 (∑ i ∈ s, u i) v = ∑ i ∈ s, det2 (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [det2]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, det2_add_left, ih, Finset.sum_insert ha]

/-- Plucker identity for 2D determinants. -/
theorem plucker_det2 (r u v w : Pt) :
    det2 r v * det2 u w = det2 r u * det2 v w + det2 r w * det2 u v := by
  simp [det2]; ring

/-- Cramer's 3-vector linear relation in `ℝ^2`. -/
theorem cramer_2d (u1 u2 u3 : Pt) :
    det2 u2 u3 • u1 - det2 u1 u3 • u2 + det2 u1 u2 • u3 = 0 := by
  ext i
  fin_cases i <;> simp [det2] <;> ring

theorem orient_swap_12 (p q r : Pt) : orient q p r = -orient p q r := by
  simp [orient, det2]; ring

theorem orient_swap_23 (p q r : Pt) : orient p r q = -orient p q r := by
  simp [orient, det2]; ring

theorem orient_cyclic (p q r : Pt) : orient q r p = orient p q r := by
  simp [orient, det2]; ring

theorem orient_self_12 (p r : Pt) : orient p p r = 0 := by
  simp [orient, det2]

theorem orient_self_13 (p q : Pt) : orient p q p = 0 := by
  simp [orient, det2]

theorem orient_self_23 (p q : Pt) : orient p q q = 0 := by
  simp [orient, det2]; ring

theorem orient_affine_comb {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → Pt)
    (hw : ∑ i ∈ s, w i = 1) (p q : Pt) :
    orient p q (∑ i ∈ s, w i • f i) = ∑ i ∈ s, w i * orient p q (f i) := by
  have hsub : (∑ i ∈ s, w i • f i) - p = ∑ i ∈ s, w i • (f i - p) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
  rw [orient, hsub, det2_antisymm, det2_sum_left]
  simp_rw [det2_smul_left, det2_antisymm (f _ - p) (q - p)]
  simp only [mul_neg, Finset.sum_neg_distrib, neg_neg, orient]

theorem homLine_dot (p q r : Pt) :
    homLine p q 0 * r 0 + homLine p q 1 * r 1 + homLine p q 2 = orient p q r := by
  simp [homLine, orient, det2]; ring

/-- Projective concurrence identity: if `z` lies on lines `p1 q1`, `p2 q2`, and `p3 q3`,
then `det3 (homLine p1 q1) (homLine p2 q2) (homLine p3 q3) = 0`. -/
theorem det3_homLine_eq_zero_of_concurrent (p1 q1 p2 q2 p3 q3 z : Pt)
    (h1 : orient p1 q1 z = 0) (h2 : orient p2 q2 z = 0) (h3 : orient p3 q3 z = 0) :
    det3 (homLine p1 q1) (homLine p2 q2) (homLine p3 q3) = 0 := by
  have he1 : homLine p1 q1 0 * z 0 + homLine p1 q1 1 * z 1 + homLine p1 q1 2 = 0 := by
    rw [homLine_dot]; exact h1
  have he2 : homLine p2 q2 0 * z 0 + homLine p2 q2 1 * z 1 + homLine p2 q2 2 = 0 := by
    rw [homLine_dot]; exact h2
  have he3 : homLine p3 q3 0 * z 0 + homLine p3 q3 1 * z 1 + homLine p3 q3 2 = 0 := by
    rw [homLine_dot]; exact h3
  have hid :
      det3 (homLine p1 q1) (homLine p2 q2) (homLine p3 q3) =
        (homLine p1 q1 0 * z 0 + homLine p1 q1 1 * z 1 + homLine p1 q1 2) *
          (homLine p2 q2 0 * homLine p3 q3 1 - homLine p2 q2 1 * homLine p3 q3 0) -
        (homLine p2 q2 0 * z 0 + homLine p2 q2 1 * z 1 + homLine p2 q2 2) *
          (homLine p1 q1 0 * homLine p3 q3 1 - homLine p1 q1 1 * homLine p3 q3 0) +
        (homLine p3 q3 0 * z 0 + homLine p3 q3 1 * z 1 + homLine p3 q3 2) *
          (homLine p1 q1 0 * homLine p2 q2 1 - homLine p1 q1 1 * homLine p2 q2 0) := by
    simp only [det3]
    ring
  rw [hid, he1, he2, he3]
  ring

theorem det3_homLine_swap1 (p1 q1 p2 q2 p3 q3 : Pt) :
    det3 (homLine q1 p1) (homLine p2 q2) (homLine p3 q3) =
      -det3 (homLine p1 q1) (homLine p2 q2) (homLine p3 q3) := by
  simp only [det3, homLine, det2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem orient_sub_orient (p q r s : Pt) :
    orient r s p - orient r s q = det2 (q - p) (s - r) := by
  simp [orient, det2]; ring

/-- Proper crossing predicate for two segments `pq` and `rs`. -/
def SegCross (p q r s : Pt) : Prop :=
  orient p q r * orient p q s < 0 ∧ orient r s p * orient r s q < 0

/-- Unique intersection point of lines `pq` and `rs` (when `det2 (q - p) (s - r) ≠ 0`). -/
noncomputable def crossPt (p q r s : Pt) : Pt :=
  p + (orient r s p / det2 (q - p) (s - r)) • (q - p)

theorem segCross_symm_left {p q r s : Pt} (h : SegCross p q r s) : SegCross q p r s := by
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rw [orient_swap_12 p q r, orient_swap_12 p q s]; linarith
  · linarith

theorem segCross_symm_right {p q r s : Pt} (h : SegCross p q r s) : SegCross p q s r := by
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · linarith
  · rw [orient_swap_12 r s p, orient_swap_12 r s q]; linarith

theorem segCross_symm {p q r s : Pt} (h : SegCross p q r s) : SegCross r s p q :=
  ⟨h.2, h.1⟩

theorem det2_ne_zero_of_segCross {p q r s : Pt} (h : SegCross p q r s) :
    det2 (q - p) (s - r) ≠ 0 := by
  rw [← orient_sub_orient]
  intro heq
  have h2 := h.2
  have hsq : orient r s p * orient r s q = (orient r s p) ^ 2 := by
    have : orient r s p = orient r s q := by linarith
    rw [this]; ring
  have hnn : 0 ≤ (orient r s p) ^ 2 := sq_nonneg _
  linarith

theorem orient_crossPt_left {p q r s : Pt} :
    orient p q (crossPt p q r s) = 0 := by
  simp [crossPt, orient, det2]; ring

theorem orient_crossPt_right {p q r s : Pt} (hne : det2 (q - p) (s - r) ≠ 0) :
    orient r s (crossPt p q r s) = 0 := by
  have hsub : crossPt p q r s - r = (p - r) + (orient r s p / det2 (q - p) (s - r)) • (q - p) := by
    simp [crossPt]; abel
  rw [orient, hsub, det2_add_right, det2_smul_right, det2_antisymm (s - r) (q - p)]
  change orient r s p + orient r s p / det2 (q - p) (s - r) * -det2 (q - p) (s - r) = 0
  field_simp [hne]
  ring

theorem eq_crossPt_of_orient_zero {p q r s z : Pt} (hne : det2 (q - p) (s - r) ≠ 0)
    (h1 : orient p q z = 0) (h2 : orient r s z = 0) :
    z = crossPt p q r s := by
  have hc1 : det2 (q - p) (z - crossPt p q r s) = 0 := by
    have hdiff : z - crossPt p q r s = (z - p) - (crossPt p q r s - p) := by abel
    rw [hdiff, det2_sub_right]
    change orient p q z - orient p q (crossPt p q r s) = 0
    rw [h1, orient_crossPt_left, sub_zero]
  have hc2 : det2 (s - r) (z - crossPt p q r s) = 0 := by
    have hdiff : z - crossPt p q r s = (z - r) - (crossPt p q r s - r) := by abel
    rw [hdiff, det2_sub_right]
    change orient r s z - orient r s (crossPt p q r s) = 0
    rw [h2, orient_crossPt_right hne, sub_zero]
  have hcr := cramer_2d (q - p) (s - r) (z - crossPt p q r s)
  rw [hc2, hc1, zero_smul, zero_smul, sub_zero, zero_add] at hcr
  have hzero : z - crossPt p q r s = 0 := by
    rcases smul_eq_zero.mp hcr with hdet | hz
    · exact (hne hdet).elim
    · exact hz
  exact sub_eq_zero.mp hzero

theorem crossPt_symm_left {p q r s : Pt} (hne : det2 (q - p) (s - r) ≠ 0) :
    crossPt q p r s = crossPt p q r s := by
  apply eq_crossPt_of_orient_zero hne
  · rw [← neg_eq_zero, ← orient_swap_12]; exact orient_crossPt_left
  · have hne' : det2 (p - q) (s - r) ≠ 0 := by
      have : p - q = -(q - p) := by abel
      rw [this, det2_neg_left]; exact neg_ne_zero.mpr hne
    exact orient_crossPt_right hne'

theorem crossPt_symm_right {p q r s : Pt} (hne : det2 (q - p) (s - r) ≠ 0) :
    crossPt p q s r = crossPt p q r s := by
  apply eq_crossPt_of_orient_zero hne
  · exact orient_crossPt_left
  · have hne' : det2 (q - p) (r - s) ≠ 0 := by
      have : r - s = -(s - r) := by abel
      rw [this, det2_neg_right]; exact neg_ne_zero.mpr hne
    rw [← neg_eq_zero, ← orient_swap_12]
    exact orient_crossPt_right hne'

theorem crossPt_symm {p q r s : Pt} (hne : det2 (q - p) (s - r) ≠ 0) :
    crossPt r s p q = crossPt p q r s := by
  have hne' : det2 (s - r) (q - p) ≠ 0 := by
    rw [det2_antisymm]; exact neg_ne_zero.mpr hne
  apply eq_crossPt_of_orient_zero hne
  · exact orient_crossPt_right hne'
  · exact orient_crossPt_left

theorem crossPt_mem_convexHull_left {p q r s : Pt} (h : SegCross p q r s) :
    crossPt p q r s ∈ convexHull ℝ ({p, q} : Set Pt) := by
  have hne := det2_ne_zero_of_segCross h
  set a := orient r s p
  set b := orient r s q
  have hdiff : det2 (q - p) (s - r) = a - b := (orient_sub_orient p q r s).symm
  set t := a / (a - b)
  have ht0 : 0 < t := by
    have hmul : a * (a - b) > 0 := by
      have : a * (a - b) = a * a - a * b := by ring
      have hsq : 0 ≤ a * a := mul_self_nonneg a
      linarith [h.2]
    exact div_pos_iff.mpr (by
      rcases mul_pos_iff.mp hmul with ⟨ha, hab⟩ | ⟨ha, hab⟩
      · exact Or.inl ⟨ha, hab⟩
      · exact Or.inr ⟨ha, hab⟩)
  have ht1 : t < 1 := by
    have hsub : 1 - t = (-b) / (a - b) := by
      have hab : a - b ≠ 0 := hdiff ▸ hne
      simp only [t]
      field_simp [hab]; ring
    have hmul : (-b) * (a - b) > 0 := by
      have : (-b) * (a - b) = b * b - a * b := by ring
      have hsq : 0 ≤ b * b := mul_self_nonneg b
      linarith [h.2]
    have hpos : 0 < (-b) / (a - b) := div_pos_iff.mpr (by
      rcases mul_pos_iff.mp hmul with ⟨hb, hab⟩ | ⟨hb, hab⟩
      · exact Or.inl ⟨hb, hab⟩
      · exact Or.inr ⟨hb, hab⟩)
    linarith
  have heq : crossPt p q r s = (1 - t) • p + t • q := by
    simp only [crossPt, hdiff, t]
    ext i
    simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    ring
  rw [heq]
  exact (convex_convexHull ℝ ({p, q} : Set Pt)) (subset_convexHull ℝ _ (Set.mem_insert p _))
    (subset_convexHull ℝ _ (Set.mem_insert_of_mem p (Set.mem_singleton q)))
    (by linarith) (by linarith) (by ring)

theorem crossPt_mem_convexHull_right {p q r s : Pt} (h : SegCross p q r s) :
    crossPt p q r s ∈ convexHull ℝ ({r, s} : Set Pt) := by
  rw [← crossPt_symm (det2_ne_zero_of_segCross h)]
  exact crossPt_mem_convexHull_left (segCross_symm h)

theorem segCross_of_mem_convexHull {p q r s z : Pt}
    (hpqr : orient p q r ≠ 0) (hpqs : orient p q s ≠ 0)
    (hrsp : orient r s p ≠ 0) (hrsq : orient r s q ≠ 0)
    (hz1 : z ∈ convexHull ℝ ({p, q} : Set Pt))
    (hz2 : z ∈ convexHull ℝ ({r, s} : Set Pt)) :
    SegCross p q r s ∧ z = crossPt p q r s := by
  have hseg : ∀ (u v w : Pt), w ∈ convexHull ℝ ({u, v} : Set Pt) →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ w = (1 - t) • u + t • v := by
    intro u v w hw
    have hcoe : ({u, v} : Set Pt) = id '' (({u, v} : Finset Pt) : Set Pt) := by simp
    rw [hcoe, mem_convexHull_image_iff_exists_weights] at hw
    rcases hw with ⟨wt, hwt0, hwt1, hsum⟩
    by_cases huv : u = v
    · subst huv
      refine ⟨0, le_rfl, zero_le_one, ?_⟩
      simp at hwt1 hsum
      simpa [hwt1] using hsum.symm
    · rw [Finset.sum_pair huv] at hwt1 hsum
      refine ⟨wt v, hwt0 v (by simp), ?_, ?_⟩
      · have := hwt0 u (by simp); linarith
      · have : wt u = 1 - wt v := by linarith
        rw [← hsum, this]
        simp
  rcases hseg p q z hz1 with ⟨t, ht0, ht1, hzt⟩
  rcases hseg r s z hz2 with ⟨u, hu0, hu1, hzu⟩
  have hor1 : orient p q z = 0 := by
    rw [hzt]; simp [orient, det2]; ring
  have hor2 : orient r s z = 0 := by
    rw [hzu]; simp [orient, det2]; ring
  have hrel1 : (1 - u) * orient p q r + u * orient p q s = 0 := by
    have : orient p q ((1 - u) • r + u • s) = (1 - u) * orient p q r + u * orient p q s := by
      simp [orient, det2]; ring
    rw [← this, ← hzu, hor1]
  have hrel2 : (1 - t) * orient r s p + t * orient r s q = 0 := by
    have : orient r s ((1 - t) • p + t • q) = (1 - t) * orient r s p + t * orient r s q := by
      simp [orient, det2]; ring
    rw [← this, ← hzt, hor2]
  have hu_pos : 0 < u := by
    by_contra hle
    have hu0' : u = 0 := le_antisymm (not_lt.mp hle) hu0
    rw [hu0'] at hrel1
    simp [hpqr] at hrel1
  have hu_lt1 : u < 1 := by
    by_contra hle
    have hu1' : u = 1 := le_antisymm hu1 (not_lt.mp hle)
    rw [hu1'] at hrel1
    simp [hpqs] at hrel1
  have ht_pos : 0 < t := by
    by_contra hle
    have ht0' : t = 0 := le_antisymm (not_lt.mp hle) ht0
    rw [ht0'] at hrel2
    simp [hrsp] at hrel2
  have ht_lt1 : t < 1 := by
    by_contra hle
    have ht1' : t = 1 := le_antisymm ht1 (not_lt.mp hle)
    rw [ht1'] at hrel2
    simp [hrsq] at hrel2
  have hcross : SegCross p q r s := by
    refine ⟨?_, ?_⟩
    · have h1 : orient p q s = -((1 - u) / u) * orient p q r := by
        field_simp [ne_of_gt hu_pos]; linarith
      rw [h1]
      have hsq : 0 < orient p q r * orient p q r := mul_self_pos.mpr hpqr
      have hfrac : 0 < (1 - u) / u := div_pos (by linarith) hu_pos
      nlinarith
    · have h2 : orient r s q = -((1 - t) / t) * orient r s p := by
        field_simp [ne_of_gt ht_pos]; linarith
      rw [h2]
      have hsq : 0 < orient r s p * orient r s p := mul_self_pos.mpr hrsp
      have hfrac : 0 < (1 - t) / t := div_pos (by linarith) ht_pos
      nlinarith
  exact ⟨hcross, eq_crossPt_of_orient_zero (det2_ne_zero_of_segCross hcross) hor1 hor2⟩

/-! ### Generic 10-point configurations in `ℝ^2` -/

/-- A planar 10-point configuration is generic if no three points are collinear and no
three lines determined by pairwise-disjoint pairs of points concur (even projectively). -/
def IsGeneric (a : Fin 10 → Pt) : Prop :=
  (∀ i j k : Fin 10, i ≠ j → i ≠ k → j ≠ k → orient (a i) (a j) (a k) ≠ 0) ∧
  (∀ i1 j1 i2 j2 i3 j3 : Fin 10,
    ({i1, j1, i2, j2, i3, j3} : Finset (Fin 10)).card = 6 →
    det3 (homLine (a i1) (a j1)) (homLine (a i2) (a j2)) (homLine (a i3) (a j3)) ≠ 0)

theorem isGeneric_injective {a : Fin 10 → Pt} (hgen : IsGeneric a) :
    Function.Injective a := by
  intro i j hij
  by_contra hne
  have hex : ∃ k : Fin 10, k ≠ i ∧ k ≠ j := by
    have hlt : ({i, j} : Finset (Fin 10)).card < (Finset.univ : Finset (Fin 10)).card := by
      calc ({i, j} : Finset (Fin 10)).card ≤ 2 := Finset.card_le_two
        _ < 10 := by decide
        _ = (Finset.univ : Finset (Fin 10)).card := by simp
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨k, fun h => hk (by simp [h]), fun h => hk (by simp [h])⟩
  rcases hex with ⟨k, hki, hkj⟩
  have hor := hgen.1 i j k hne hki.symm hkj.symm
  rw [hij, orient_self_12] at hor
  exact hor rfl

/-! ### Elementary 2D Caratheodory theorem -/

/-- Any four points in `ℝ^2` admit a nontrivial affine dependence. -/
private theorem exists_affine_dep_four (p0 p1 p2 p3 : Pt) :
    ∃ c0 c1 c2 c3 : ℝ, (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0) ∧
      c0 + c1 + c2 + c3 = 0 ∧
      c0 • p0 + c1 • p1 + c2 • p2 + c3 • p3 = 0 := by
  set v1 := p1 - p0
  set v2 := p2 - p0
  set v3 := p3 - p0
  by_cases h : det2 v2 v3 ≠ 0 ∨ det2 v1 v3 ≠ 0 ∨ det2 v1 v2 ≠ 0
  · refine ⟨-(det2 v2 v3 - det2 v1 v3 + det2 v1 v2), det2 v2 v3, -det2 v1 v3, det2 v1 v2,
      ?_, by ring, ?_⟩
    · rcases h with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl (neg_ne_zero.mpr h2)))
      · exact Or.inr (Or.inr (Or.inr h3))
    · have hcr := cramer_2d v1 v2 v3
      ext i
      have hi := congrFun hcr i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, v1, v2, v3]
        at hi ⊢
      linarith
  · push Not at h
    rcases h with ⟨_, _, h12⟩
    by_cases hv1 : v1 0 = 0 ∧ v1 1 = 0
    · refine ⟨-1, 1, 0, 0, Or.inl (by norm_num), by ring, ?_⟩
      ext i
      fin_cases i
      · have : p1 0 - p0 0 = 0 := hv1.1
        simp; linarith
      · have : p1 1 - p0 1 = 0 := hv1.2
        simp; linarith
    · by_cases hv10 : v1 0 ≠ 0
      · refine ⟨-(v2 0 - v1 0), v2 0, -v1 0, 0,
          Or.inr (Or.inr (Or.inl (neg_ne_zero.mpr hv10))), by ring, ?_⟩
        ext i
        fin_cases i
        · change (-(v2 0 - v1 0)) * p0 0 + v2 0 * p1 0 + (-v1 0) * p2 0 + 0 * p3 0 = 0
          simp only [v1, v2, Pi.sub_apply]
          ring
        · have hdet : (p1 0 - p0 0) * (p2 1 - p0 1) - (p1 1 - p0 1) * (p2 0 - p0 0) = 0 := h12
          change (-(v2 0 - v1 0)) * p0 1 + v2 0 * p1 1 + (-v1 0) * p2 1 + 0 * p3 1 = 0
          simp only [v1, v2, Pi.sub_apply]
          linarith
      · have hv11 : v1 1 ≠ 0 := fun h1 => hv1 ⟨not_not.mp hv10, h1⟩
        refine ⟨-(v2 1 - v1 1), v2 1, -v1 1, 0,
          Or.inr (Or.inr (Or.inl (neg_ne_zero.mpr hv11))), by ring, ?_⟩
        ext i
        fin_cases i
        · have hdet : (p1 0 - p0 0) * (p2 1 - p0 1) - (p1 1 - p0 1) * (p2 0 - p0 0) = 0 := h12
          change (-(v2 1 - v1 1)) * p0 0 + v2 1 * p1 0 + (-v1 1) * p2 0 + 0 * p3 0 = 0
          simp only [v1, v2, Pi.sub_apply]
          linarith
        · change (-(v2 1 - v1 1)) * p0 1 + v2 1 * p1 1 + (-v1 1) * p2 1 + 0 * p3 1 = 0
          simp only [v1, v2, Pi.sub_apply]
          ring

/-- **2D Caratheodory theorem**: Every point in the convex hull of a finite set of planar
points lies in the convex hull of a subset of size at most 3 (and at least 1). -/
theorem caratheodory_2d {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → Pt) (q : Pt)
    (hq : q ∈ convexHull ℝ (f '' (S : Set ι))) :
    ∃ T ⊆ S, 1 ≤ T.card ∧ T.card ≤ 3 ∧ q ∈ convexHull ℝ (f '' (T : Set ι)) := by
  classical
  -- Strong induction on `n = S.card`.
  suffices hstrong : ∀ n : ℕ, ∀ S : Finset ι, S.card ≤ n →
      q ∈ convexHull ℝ (f '' (S : Set ι)) →
      ∃ T ⊆ S, 1 ≤ T.card ∧ T.card ≤ 3 ∧ q ∈ convexHull ℝ (f '' (T : Set ι)) from
    hstrong S.card S le_rfl hq
  intro n
  induction n with
  | zero =>
    intro S hcard hqS
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hS
    simp at hqS
  | succ n ih =>
    intro S hcard hqS
    by_cases hle3 : S.card ≤ 3
    · have hne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        subst hempty
        simp at hqS
      exact ⟨S, Finset.Subset.refl S, Finset.card_pos.mpr hne, hle3, hqS⟩
    · have hge4 : 4 ≤ S.card := by omega
      rcases (mem_convexHull_image_iff_exists_weights S f q).mp hqS with ⟨w, hw0, hw1, hsum⟩
      -- If some weight is 0, drop that element and apply IH.
      by_cases hzero : ∃ i ∈ S, w i = 0
      · rcases hzero with ⟨i0, hi0, hwi0⟩
        have hq' : q ∈ convexHull ℝ (f '' ((S.erase i0 : Finset ι) : Set ι)) := by
          rw [mem_convexHull_image_iff_exists_weights]
          refine ⟨w, fun i hi => hw0 i (Finset.mem_of_mem_erase hi), ?_, ?_⟩
          · rw [← hw1, ← Finset.add_sum_erase S w hi0, hwi0, zero_add]
          · rw [← hsum, ← Finset.add_sum_erase S (fun i => w i • f i) hi0, hwi0, zero_smul,
              zero_add]
        have hcard' : (S.erase i0).card ≤ n := by
          rw [Finset.card_erase_of_mem hi0]; omega
        rcases ih (S.erase i0) hcard' hq' with ⟨T, hTsub, hT1, hT3, hTq⟩
        exact ⟨T, hTsub.trans (Finset.erase_subset i0 S), hT1, hT3, hTq⟩
      · -- All weights on `S` are strictly positive. Pick 4 distinct elements of `S`.
        push Not at hzero
        have hwpos : ∀ i ∈ S, 0 < w i := fun i hi => lt_of_le_of_ne (hw0 i hi) (Ne.symm (hzero i hi))
        obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        obtain ⟨i1, hi1⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hi0]; omega : 0 < (S.erase i0).card)
        obtain ⟨i2, hi2⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hi1, Finset.card_erase_of_mem hi0]; omega :
            0 < ((S.erase i0).erase i1).card)
        obtain ⟨i3, hi3⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hi2, Finset.card_erase_of_mem hi1,
              Finset.card_erase_of_mem hi0]; omega :
            0 < (((S.erase i0).erase i1).erase i2).card)
        have h10 : i1 ≠ i0 := Finset.ne_of_mem_erase hi1
        have hi1S : i1 ∈ S := Finset.mem_of_mem_erase hi1
        have h21 : i2 ≠ i1 := Finset.ne_of_mem_erase hi2
        have h20 : i2 ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi2)
        have hi2S : i2 ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi2)
        have h32 : i3 ≠ i2 := Finset.ne_of_mem_erase hi3
        have h31 : i3 ≠ i1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi3)
        have h30 : i3 ≠ i0 := Finset.ne_of_mem_erase
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi3))
        have hi3S : i3 ∈ S := Finset.mem_of_mem_erase
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi3))
        rcases exists_affine_dep_four (f i0) (f i1) (f i2) (f i3) with
          ⟨c0, c1, c2, c3, hcne, hcsum, hcvec⟩
        let c : ι → ℝ := fun i =>
          if i = i0 then c0 else if i = i1 then c1 else if i = i2 then c2
          else if i = i3 then c3 else 0
        have hc_i0 : c i0 = c0 := by simp [c]
        have hc_i1 : c i1 = c1 := by simp [c, h10]
        have hc_i2 : c i2 = c2 := by simp [c, h20, h21]
        have hc_i3 : c i3 = c3 := by simp [c, h30, h31, h32]
        have hQsub : ({i0, i1, i2, i3} : Finset ι) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hsum_c : ∑ i ∈ S, c i = 0 := by
          rw [← Finset.sum_subset hQsub]
          · rw [Finset.sum_insert (by simp [h10.symm, h20.symm, h30.symm]),
                Finset.sum_insert (by simp [h21.symm, h31.symm]),
                Finset.sum_insert (by simp [h32.symm]), Finset.sum_singleton]
            rw [hc_i0, hc_i1, hc_i2, hc_i3]
            linarith
          · intro x _ hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp [c, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
        have hsum_cf : ∑ i ∈ S, c i • f i = 0 := by
          rw [← Finset.sum_subset hQsub]
          · rw [Finset.sum_insert (by simp [h10.symm, h20.symm, h30.symm]),
                Finset.sum_insert (by simp [h21.symm, h31.symm]),
                Finset.sum_insert (by simp [h32.symm]), Finset.sum_singleton]
            rw [hc_i0, hc_i1, hc_i2, hc_i3]
            simpa [add_assoc] using hcvec
          · intro x _ hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp [c, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
        -- Since `∑ c = 0` and some `c_k ≠ 0`, some `c_k > 0`.
        have hex_pos : ∃ i ∈ S, 0 < c i := by
          by_contra hle
          push Not at hle
          have hall0 : ∀ i ∈ S, c i = 0 := by
            intro i hi
            by_contra hne
            have hlt : c i < 0 := lt_of_le_of_ne (hle i hi) hne
            have hlt_sum : ∑ j ∈ S, c j < ∑ _j ∈ S, (0 : ℝ) :=
              Finset.sum_lt_sum (fun j hj => hle j hj) ⟨i, hi, hlt⟩
            simp [hsum_c] at hlt_sum
          rcases hcne with h0 | h1 | h2 | h3
          · exact h0 (hc_i0 ▸ hall0 i0 hi0)
          · exact h1 (hc_i1 ▸ hall0 i1 hi1S)
          · exact h2 (hc_i2 ▸ hall0 i2 hi2S)
          · exact h3 (hc_i3 ▸ hall0 i3 hi3S)
        let Ppos : Finset ι := S.filter (fun i => 0 < c i)
        have hPpos_ne : Ppos.Nonempty := by
          rcases hex_pos with ⟨i, hi, hci⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
        obtain ⟨imin, himin_mem, himin_le⟩ :=
          Finset.exists_min_image Ppos (fun i => w i / c i) hPpos_ne
        have himinS : imin ∈ S := (Finset.mem_filter.mp himin_mem).1
        have hcmin_pos : 0 < c imin := (Finset.mem_filter.mp himin_mem).2
        set t := w imin / c imin
        have ht_pos : 0 < t := div_pos (hwpos imin himinS) hcmin_pos
        let w' : ι → ℝ := fun i => w i - t * c i
        have hw'_min : w' imin = 0 := by
          simp only [w', t]
          field_simp [ne_of_gt hcmin_pos]
          ring
        have hw'_nn : ∀ i ∈ S, 0 ≤ w' i := by
          intro i hi
          simp only [w']
          by_cases hci : 0 < c i
          · have hle := himin_le i (Finset.mem_filter.mpr ⟨hi, hci⟩)
            have hmul : t * c i ≤ w i := (le_div_iff₀ hci).mp hle
            linarith
          · have hcle : c i ≤ 0 := not_lt.mp hci
            have hmul : t * c i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hcle
            linarith [hw0 i hi]
        have hq' : q ∈ convexHull ℝ (f '' ((S.erase imin : Finset ι) : Set ι)) := by
          rw [mem_convexHull_image_iff_exists_weights]
          refine ⟨w', fun i hi => hw'_nn i (Finset.mem_of_mem_erase hi), ?_, ?_⟩
          · have hsum_all : ∑ i ∈ S, w' i = 1 := by
              simp only [w', Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, hsum_c, mul_zero,
                sub_zero]
            rw [← hsum_all, ← Finset.add_sum_erase S w' himinS, hw'_min, zero_add]
          · have hvec_all : ∑ i ∈ S, w' i • f i = q := by
              simp only [w', sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum,
                hsum, hsum_cf, smul_zero, sub_zero]
            rw [← hvec_all, ← Finset.add_sum_erase S (fun i => w' i • f i) himinS, hw'_min,
              zero_smul, zero_add]
        have hcard' : (S.erase imin).card ≤ n := by
          rw [Finset.card_erase_of_mem himinS]; omega
        rcases ih (S.erase imin) hcard' hq' with ⟨T, hTsub, hT1, hT3, hTq⟩
        exact ⟨T, hTsub.trans (Finset.erase_subset imin S), hT1, hT3, hTq⟩

/-! ### Strict-order sorted lists (existence and uniqueness) -/

/-- Existence of a strictly increasing list for any strict total order on a `Finset`. -/
theorem exists_sorted_list {ι : Type*} [DecidableEq ι] (lt : ι → ι → Prop)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (htrich : ∀ a b, a ≠ b → lt a b ∨ lt b a) :
    ∀ S : Finset ι, ∃ L : List ι, L.Nodup ∧ L.toFinset = S ∧ L.Pairwise lt := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨[], List.nodup_nil, rfl, List.Pairwise.nil⟩
  | insert a s ha ih =>
    rcases ih with ⟨L, hnodup, hto, hpw⟩
    -- Insert `a` into the sorted list `L`.
    suffices hins : ∀ M : List ι, M.Nodup → M.Pairwise lt → a ∉ M →
        ∃ M' : List ι, M'.Nodup ∧ M'.toFinset = insert a M.toFinset ∧ M'.Pairwise lt by
      have haL : a ∉ L := by
        intro hmem
        exact ha (hto ▸ List.mem_toFinset.mpr hmem)
      rcases hins L hnodup hpw haL with ⟨L', h1, h2, h3⟩
      exact ⟨L', h1, hto ▸ h2, h3⟩
    intro M
    induction M with
    | nil =>
      intro _ _ _
      exact ⟨[a], List.nodup_singleton a, by simp, List.pairwise_singleton lt a⟩
    | cons b t ihM =>
      intro hMnd hMpw haM
      have hab : a ≠ b := fun h => haM (by simp [h])
      have hat : a ∉ t := fun h => haM (List.mem_cons_of_mem b h)
      have hb_not_t : b ∉ t := (List.nodup_cons.mp hMnd).1
      have ht_nd : t.Nodup := (List.nodup_cons.mp hMnd).2
      have hbt : ∀ x ∈ t, lt b x := (List.pairwise_cons.mp hMpw).1
      have ht_pw : t.Pairwise lt := (List.pairwise_cons.mp hMpw).2
      rcases htrich a b hab with hlt | hgt
      · refine ⟨a :: b :: t, List.nodup_cons.mpr ⟨haM, hMnd⟩, by simp, ?_⟩
        refine List.pairwise_cons.mpr ⟨?_, hMpw⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hlt
        · exact htrans a b x hlt (hbt x hxt)
      · rcases ihM ht_nd ht_pw hat with ⟨t', ht'nd, ht'to, ht'pw⟩
        have hb_not_t' : b ∉ t' := by
          intro hmem
          have hm : b ∈ insert a t.toFinset := ht'to ▸ List.mem_toFinset.mpr hmem
          rcases Finset.mem_insert.mp hm with rfl | hbt'
          · exact hab rfl
          · exact hb_not_t (List.mem_toFinset.mp hbt')
        refine ⟨b :: t', List.nodup_cons.mpr ⟨hb_not_t', ht'nd⟩, ?_, ?_⟩
        · ext x
          simp only [List.toFinset_cons, Finset.mem_insert, ht'to]
          tauto
        · refine List.pairwise_cons.mpr ⟨?_, ht'pw⟩
          intro x hx
          have hm : x ∈ insert a t.toFinset := ht'to ▸ List.mem_toFinset.mpr hx
          rcases Finset.mem_insert.mp hm with rfl | hxt
          · exact hgt
          · exact hbt x (List.mem_toFinset.mp hxt)

/-- Uniqueness of a strictly increasing list for any irreflexive asymmetric relation. -/
theorem sorted_list_unique {ι : Type*} [DecidableEq ι] (lt : ι → ι → Prop)
    (hasym : ∀ a b, lt a b → ¬ lt b a) :
    ∀ {L1 L2 : List ι}, L1.toFinset = L2.toFinset →
      L1.Pairwise lt → L2.Pairwise lt → L1 = L2 := by
  intro L1
  induction L1 with
  | nil =>
    intro L2 hto _ _
    cases L2 with
    | nil => rfl
    | cons y t =>
      have : y ∈ (∅ : Finset ι) := by
        rw [show (∅ : Finset ι) = ([] : List ι).toFinset from rfl, hto]
        simp
      simp at this
  | cons x t1 ih =>
    intro L2 hto hpw1 hpw2
    cases L2 with
    | nil =>
      have : x ∈ (∅ : Finset ι) := by
        rw [show (∅ : Finset ι) = ([] : List ι).toFinset from rfl, ← hto]
        simp
      simp at this
    | cons y t2 =>
      have hx_t1 : ∀ z ∈ t1, lt x z := (List.pairwise_cons.mp hpw1).1
      have hy_t2 : ∀ z ∈ t2, lt y z := (List.pairwise_cons.mp hpw2).1
      have hxy : x = y := by
        by_contra hne
        have hx_in : x ∈ y :: t2 := List.mem_toFinset.mp (hto ▸ List.mem_toFinset.mpr (by simp))
        have hy_in : y ∈ x :: t1 := List.mem_toFinset.mp (hto.symm ▸ List.mem_toFinset.mpr (by simp))
        have hx_t2 : x ∈ t2 := (List.mem_cons.mp hx_in).resolve_left hne
        have hy_t1 : y ∈ t1 := (List.mem_cons.mp hy_in).resolve_left (Ne.symm hne)
        exact hasym x y (hx_t1 y hy_t1) (hy_t2 x hx_t2)
      subst hxy
      have hx_not_t1 : x ∉ t1 := fun h => hasym x x (hx_t1 x h) (hx_t1 x h)
      have hx_not_t2 : x ∉ t2 := fun h => hasym x x (hy_t2 x h) (hy_t2 x h)
      have hto_tail : t1.toFinset = t2.toFinset := by
        ext z
        by_cases hzx : z = x
        · subst hzx
          simp [hx_not_t1, hx_not_t2]
        · have hz1 : z ∈ (x :: t1).toFinset ↔ z ∈ t1.toFinset := by simp [hzx]
          have hz2 : z ∈ (x :: t2).toFinset ↔ z ∈ t2.toFinset := by simp [hzx]
          rw [← hz1, ← hz2, hto]
      congr 1
      exact ih hto_tail (List.pairwise_cons.mp hpw1).2 (List.pairwise_cons.mp hpw2).2

/-! ### Half-plane ray ordering and angular words -/

/-- Sign bit of a vector `u` relative to reference vector `r`: `true` (`1`) if `det2 r u > 0`,
`false` (`0`) otherwise. -/
noncomputable def bitOf (r u : Pt) : Bool := by
  classical
  exact decide (0 < det2 r u)

/-- Representative ray of `u` lying in the open counterclockwise half-plane `{w | det2 r w > 0}`. -/
noncomputable def repRay (r u : Pt) : Pt := by
  classical
  exact if 0 < det2 r u then u else -u

theorem det2_repRay_pos {r u : Pt} (hne : det2 r u ≠ 0) : 0 < det2 r (repRay r u) := by
  classical
  simp only [repRay]
  split_ifs with h
  · exact h
  · rw [det2_neg_right]
    have hlt : det2 r u < 0 := lt_of_le_of_ne (not_lt.mp h) hne
    linarith

theorem repRay_eq_sign_smul (r u : Pt) :
    u = (if bitOf r u then (1 : ℝ) else -1) • repRay r u := by
  classical
  simp only [bitOf, repRay]
  by_cases h : 0 < det2 r u
  · simp [h]
  · simp [h]

theorem bitOf_neg_ref {r u : Pt} (hne : det2 r u ≠ 0) :
    bitOf (-r) u = !(bitOf r u) := by
  classical
  simp only [bitOf, det2_neg_left]
  by_cases h : 0 < det2 r u
  · have hneg : ¬ (0 < -det2 r u) := by linarith
    simp [h, hneg]
  · have hneg : 0 < -det2 r u := by
      have hlt : det2 r u < 0 := lt_of_le_of_ne (not_lt.mp h) hne
      linarith
    simp [h, hneg]

theorem repRay_neg_ref {r u : Pt} (hne : det2 r u ≠ 0) :
    repRay (-r) u = -repRay r u := by
  classical
  simp only [repRay, det2_neg_left]
  by_cases h : 0 < det2 r u
  · have hneg : ¬ (0 < -det2 r u) := by linarith
    simp [h, hneg]
  · have hneg : 0 < -det2 r u := by
      have hlt : det2 r u < 0 := lt_of_le_of_ne (not_lt.mp h) hne
      linarith
    simp [h, hneg]

/-- Strict counterclockwise ray order in `(0, π)` from reference vector `r`. -/
def rayLt (r : Pt) (u w : Pt) : Prop :=
  0 < det2 (repRay r u) (repRay r w)

theorem rayLt_irrefl (r u : Pt) : ¬ rayLt r u u := by
  simp [rayLt, det2_self]

theorem rayLt_asymm {r u w : Pt} (h : rayLt r u w) : ¬ rayLt r w u := by
  simp only [rayLt] at *
  rw [det2_antisymm]
  linarith

theorem rayLt_trans {r u v w : Pt}
    (hru : det2 r u ≠ 0) (hrv : det2 r v ≠ 0) (hrw : det2 r w ≠ 0)
    (h1 : rayLt r u v) (h2 : rayLt r v w) : rayLt r u w := by
  have hp1 : 0 < det2 r (repRay r u) := det2_repRay_pos hru
  have hp2 : 0 < det2 r (repRay r v) := det2_repRay_pos hrv
  have hp3 : 0 < det2 r (repRay r w) := det2_repRay_pos hrw
  have hpl := plucker_det2 r (repRay r u) (repRay r v) (repRay r w)
  have hrhs : 0 < det2 r (repRay r u) * det2 (repRay r v) (repRay r w) +
      det2 r (repRay r w) * det2 (repRay r u) (repRay r v) :=
    add_pos (mul_pos hp1 h2) (mul_pos hp3 h1)
  have hmul : 0 < det2 r (repRay r v) * det2 (repRay r u) (repRay r w) := hpl ▸ hrhs
  exact (mul_pos_iff_of_pos_left hp2).mp hmul

theorem rayLt_trich {r u w : Pt} (hdet : det2 u w ≠ 0) :
    rayLt r u w ∨ rayLt r w u := by
  have hrep_ne : det2 (repRay r u) (repRay r w) ≠ 0 := by
    have h1 := repRay_eq_sign_smul r u
    have h2 := repRay_eq_sign_smul r w
    intro h0
    apply hdet
    rw [h1, h2, det2_smul_left, det2_smul_right, h0, mul_zero, mul_zero]
  rcases lt_or_gt_of_ne hrep_ne with hlt | hgt
  · exact Or.inr (by simp only [rayLt]; rw [det2_antisymm]; linarith)
  · exact Or.inl hgt

/-- Existence of a strictly increasing list on a subset `S` when `lt` is a strict total order
on elements of `S`. -/
theorem exists_sorted_list_on {ι : Type*} [DecidableEq ι] (lt : ι → ι → Prop) (S : Finset ι)
    (htrans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, lt a b → lt b c → lt a c)
    (htrich : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → lt a b ∨ lt b a) :
    ∃ L : List ι, L.Nodup ∧ L.toFinset = S ∧ L.Pairwise lt := by
  rcases exists_sorted_list (lt := fun (x y : S) => lt x.1 y.1)
    (fun a b c h1 h2 => htrans a.1 a.2 b.1 b.2 c.1 c.2 h1 h2)
    (fun a b hab => htrich a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h)))
    (Finset.univ : Finset S) with ⟨L, hnd, hto, hpw⟩
  refine ⟨L.map Subtype.val, hnd.map Subtype.val_injective, ?_, ?_⟩
  · ext x
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.2
    · intro hx
      have hmem : (⟨x, hx⟩ : S) ∈ L := List.mem_toFinset.mp (hto.symm ▸ Finset.mem_univ _)
      exact ⟨⟨x, hx⟩, hmem, rfl⟩
  · exact List.pairwise_map.mpr hpw

/-- Canonical strictly increasing list of a finite set `S` under `rayLt r (v ·) (v ·)`. -/
noncomputable def sortedByRay {ι : Type*} [DecidableEq ι] (r : Pt) (v : ι → Pt)
    (S : Finset ι) : List ι := by
  classical
  exact if h : (∀ i ∈ S, det2 r (v i) ≠ 0) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → det2 (v i) (v j) ≠ 0) then
    Classical.choose (exists_sorted_list_on (lt := fun i j => rayLt r (v i) (v j)) S
      (fun a ha b hb c hc => rayLt_trans (h.1 a ha) (h.1 b hb) (h.1 c hc))
      (fun a ha b hb hab => rayLt_trich (h.2 a ha b hb hab)))
  else []

theorem sortedByRay_spec {ι : Type*} [DecidableEq ι] {r : Pt} {v : ι → Pt} {S : Finset ι}
    (hr : ∀ i ∈ S, det2 r (v i) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → det2 (v i) (v j) ≠ 0) :
    (sortedByRay r v S).Nodup ∧
    (sortedByRay r v S).toFinset = S ∧
    (sortedByRay r v S).Pairwise (fun i j => rayLt r (v i) (v j)) := by
  classical
  simp only [sortedByRay]
  split_ifs with h'
  · exact Classical.choose_spec (exists_sorted_list_on (lt := fun i j => rayLt r (v i) (v j)) S
      (fun a ha b hb c hc => rayLt_trans (hr a ha) (hr b hb) (hr c hc))
      (fun a ha b hb hab => rayLt_trich (hsep a ha b hb hab)))
  · exact (h' ⟨hr, hsep⟩).elim

theorem sortedByRay_eq_of_pairwise {ι : Type*} [DecidableEq ι] {r : Pt} {v : ι → Pt}
    {S : Finset ι} {L : List ι}
    (hr : ∀ i ∈ S, det2 r (v i) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → det2 (v i) (v j) ≠ 0)
    (hto : L.toFinset = S)
    (hpw : L.Pairwise (fun i j => rayLt r (v i) (v j))) :
    sortedByRay r v S = L := by
  have hspec := sortedByRay_spec hr hsep
  exact sorted_list_unique (fun i j => rayLt r (v i) (v j))
    (fun a b h => rayLt_asymm h) (hspec.2.1.trans hto.symm) hspec.2.2 hpw

theorem sortedByRay_length {ι : Type*} [DecidableEq ι] {r : Pt} {v : ι → Pt} {S : Finset ι}
    (hr : ∀ i ∈ S, det2 r (v i) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → det2 (v i) (v j) ≠ 0) :
    (sortedByRay r v S).length = S.card := by
  have hspec := sortedByRay_spec hr hsep
  calc (sortedByRay r v S).length
      = (sortedByRay r v S).toFinset.card := (List.toFinset_card_of_nodup hspec.1).symm
    _ = S.card := congrArg Finset.card hspec.2.1

/-- The binary angular word of vectors `v` on `S` relative to reference ray `r`. -/
noncomputable def angularWord {ι : Type*} [DecidableEq ι] (r : Pt) (v : ι → Pt)
    (S : Finset ι) : List Bool :=
  (sortedByRay r v S).map (fun i => bitOf r (v i))

theorem angularWord_length {ι : Type*} [DecidableEq ι] {r : Pt} {v : ι → Pt} {S : Finset ι}
    (hr : ∀ i ∈ S, det2 r (v i) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → det2 (v i) (v j) ≠ 0) :
    (angularWord r v S).length = S.card := by
  simp [angularWord, sortedByRay_length hr hsep]

theorem sortedByRay_neg_ref {ι : Type*} [DecidableEq ι] {r : Pt} {v : ι → Pt} {S : Finset ι}
    (hr : ∀ i ∈ S, det2 r (v i) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → det2 (v i) (v j) ≠ 0) :
    sortedByRay (-r) v S = sortedByRay r v S := by
  have hr' : ∀ i ∈ S, det2 (-r) (v i) ≠ 0 := fun i hi => by
    rw [det2_neg_left]; exact neg_ne_zero.mpr (hr i hi)
  have hspec := sortedByRay_spec hr hsep
  apply sortedByRay_eq_of_pairwise hr' hsep hspec.2.1
  refine (List.pairwise_iff_getElem.mpr ?_)
  intro a b ha hb hab
  have hpw := List.pairwise_iff_getElem.mp hspec.2.2 a b ha hb hab
  have haS : (sortedByRay r v S)[a] ∈ S := by
    have h1 : (sortedByRay r v S)[a] ∈ (sortedByRay r v S).toFinset :=
      List.mem_toFinset.mpr (List.getElem_mem ha)
    rwa [hspec.2.1] at h1
  have hbS : (sortedByRay r v S)[b] ∈ S := by
    have h1 : (sortedByRay r v S)[b] ∈ (sortedByRay r v S).toFinset :=
      List.mem_toFinset.mpr (List.getElem_mem hb)
    rwa [hspec.2.1] at h1
  simp only [rayLt, repRay_neg_ref (hr _ haS), repRay_neg_ref (hr _ hbS),
    det2_neg_left, det2_neg_right, neg_neg]
  exact hpw

theorem angularWord_neg_ref {ι : Type*} [DecidableEq ι] {r : Pt} {v : ι → Pt} {S : Finset ι}
    (hr : ∀ i ∈ S, det2 r (v i) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → det2 (v i) (v j) ≠ 0) :
    angularWord (-r) v S = flipWord (angularWord r v S) := by
  have hspec := sortedByRay_spec hr hsep
  simp only [angularWord, flipWord, sortedByRay_neg_ref hr hsep, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have hiS : i ∈ S := hspec.2.1 ▸ List.mem_toFinset.mpr hi
  exact bitOf_neg_ref (hr i hiS)

/-! ### Triangle `0`-containment (`101` / `010`) and Birch recursion -/

/-- Three rays ordered `rayLt r v1 v2` and `rayLt r v2 v3` contain `0` in their triangle
if and only if their sign bits alternate (`101` or `010`). -/
theorem zero_mem_convexHull_tri_iff {r v1 v2 v3 : Pt}
    (hr1 : det2 r v1 ≠ 0) (hr2 : det2 r v2 ≠ 0) (hr3 : det2 r v3 ≠ 0)
    (h12 : rayLt r v1 v2) (h23 : rayLt r v2 v3) :
    (0 : Pt) ∈ convexHull ℝ ({v1, v2, v3} : Set Pt) ↔
      bitOf r v1 ≠ bitOf r v2 ∧ bitOf r v1 = bitOf r v3 := by
  set u1 := repRay r v1
  set u2 := repRay r v2
  set u3 := repRay r v3
  set s1 : ℝ := if bitOf r v1 then 1 else -1
  set s2 : ℝ := if bitOf r v2 then 1 else -1
  set s3 : ℝ := if bitOf r v3 then 1 else -1
  have hv1 : v1 = s1 • u1 := repRay_eq_sign_smul r v1
  have hv2 : v2 = s2 • u2 := repRay_eq_sign_smul r v2
  have hv3 : v3 = s3 • u3 := repRay_eq_sign_smul r v3
  have hd12 : 0 < det2 u1 u2 := h12
  have hd23 : 0 < det2 u2 u3 := h23
  have hd13 : 0 < det2 u1 u3 := rayLt_trans hr1 hr2 hr3 h12 h23
  have hfin : ({v1, v2, v3} : Set Pt) =
      (fun k : Fin 3 => ![v1, v2, v3] k) '' (Finset.univ : Finset (Fin 3)) := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Finset.coe_univ,
      Set.mem_univ, true_and, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
    tauto
  rw [hfin, mem_convexHull_image_iff_exists_weights]
  constructor
  · rintro ⟨w, hw0, hw1, hsum⟩
    rw [Fin.sum_univ_three] at hw1 hsum
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsum
    set w0 := w 0
    set w1 := w 1
    set w2 := w 2
    have hw0_nn : 0 ≤ w0 := hw0 0 (Finset.mem_univ _)
    have hw1_nn : 0 ≤ w1 := hw0 1 (Finset.mem_univ _)
    have hw2_nn : 0 ≤ w2 := hw0 2 (Finset.mem_univ _)
    have hcomb : (w0 * s1) • u1 + (w1 * s2) • u2 + (w2 * s3) • u3 = 0 := by
      simpa [hv1, hv2, hv3, smul_smul] using hsum
    have hdet0 : ∀ z : Pt, det2 (0 : Pt) z = 0 := fun z => by simp [det2]
    have heq1 : -(w1 * s2 * det2 u1 u2) - (w2 * s3 * det2 u1 u3) = 0 := by
      have h0 := congrArg (fun z => det2 z u1) hcomb
      rw [det2_add_left, det2_add_left, det2_smul_left, det2_smul_left, det2_smul_left,
        det2_self, det2_antisymm u2 u1, det2_antisymm u3 u1, hdet0] at h0
      linarith
    have heq2 : w0 * s1 * det2 u1 u2 - w2 * s3 * det2 u2 u3 = 0 := by
      have h0 := congrArg (fun z => det2 z u2) hcomb
      rw [det2_add_left, det2_add_left, det2_smul_left, det2_smul_left, det2_smul_left,
        det2_self, det2_antisymm u3 u2, hdet0] at h0
      linarith
    have heq3 : w0 * s1 * det2 u1 u3 + w1 * s2 * det2 u2 u3 = 0 := by
      have h0 := congrArg (fun z => det2 z u3) hcomb
      rw [det2_add_left, det2_add_left, det2_smul_left, det2_smul_left, det2_smul_left,
        det2_self, hdet0] at h0
      linarith
    have hs1_ne : s1 ≠ 0 := by simp only [s1]; split_ifs <;> norm_num
    have hs2_ne : s2 ≠ 0 := by simp only [s2]; split_ifs <;> norm_num
    have hs3_ne : s3 ≠ 0 := by simp only [s3]; split_ifs <;> norm_num
    have hw2_pos : 0 < w2 := by
      by_contra hle
      have hw2z : w2 = 0 := le_antisymm (not_lt.mp hle) hw2_nn
      rw [hw2z, zero_mul, zero_mul, sub_zero] at heq1 heq2
      have hw1z : w1 = 0 := by
        have h1 : w1 * s2 * det2 u1 u2 = 0 := by linarith
        have := mul_eq_zero.mp h1
        have h2 := this.resolve_right (ne_of_gt hd12)
        exact (mul_eq_zero.mp h2).resolve_right hs2_ne
      have hw0z : w0 = 0 := by
        have := mul_eq_zero.mp heq2
        have h2 := this.resolve_right (ne_of_gt hd12)
        exact (mul_eq_zero.mp h2).resolve_right hs1_ne
      linarith
    have hw1_pos : 0 < w1 := by
      by_contra hle
      have hw1z : w1 = 0 := le_antisymm (not_lt.mp hle) hw1_nn
      rw [hw1z, zero_mul, zero_mul, neg_zero, zero_sub] at heq1
      have hprod : w2 * s3 * det2 u1 u3 = 0 := by linarith
      have h2 := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hd13)
      have hw2z := (mul_eq_zero.mp h2).resolve_right hs3_ne
      linarith
    have hw0_pos : 0 < w0 := by
      by_contra hle
      have hw0z : w0 = 0 := le_antisymm (not_lt.mp hle) hw0_nn
      rw [hw0z, zero_mul, zero_mul, zero_sub] at heq2
      have hprod : w2 * s3 * det2 u2 u3 = 0 := by linarith
      have h2 := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hd23)
      have hw2z := (mul_eq_zero.mp h2).resolve_right hs3_ne
      linarith
    -- From `heq2` and `heq3`, compare the signs of `s1, s2, s3`.
    have hb12 : bitOf r v1 ≠ bitOf r v2 := by
      intro hsame
      have hs12 : s1 = s2 := by simp [s1, s2, hsame]
      rw [← hs12] at heq3
      have hfac : s1 * (w0 * det2 u1 u3 + w1 * det2 u2 u3) = 0 := by linarith
      have hpos : 0 < w0 * det2 u1 u3 + w1 * det2 u2 u3 :=
        add_pos (mul_pos hw0_pos hd13) (mul_pos hw1_pos hd23)
      exact hs1_ne ((mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos))
    have hb13 : bitOf r v1 = bitOf r v3 := by
      by_contra hdiff
      have hs13 : s3 = -s1 := by
        cases h1 : bitOf r v1 <;> cases h3 : bitOf r v3
        · exact (hdiff (h1.trans h3.symm)).elim
        · simp [s1, s3, h1, h3]
        · simp [s1, s3, h1, h3]
        · exact (hdiff (h1.trans h3.symm)).elim
      rw [hs13] at heq2
      have hfac : s1 * (w0 * det2 u1 u2 + w2 * det2 u2 u3) = 0 := by linarith
      have hpos : 0 < w0 * det2 u1 u2 + w2 * det2 u2 u3 :=
        add_pos (mul_pos hw0_pos hd12) (mul_pos hw2_pos hd23)
      exact hs1_ne ((mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos))
    exact ⟨hb12, hb13⟩
  · rintro ⟨hb12, hb13⟩
    have hs13 : s3 = s1 := by simp [s1, s3, hb13]
    have hs12 : s2 = -s1 := by
      cases h1 : bitOf r v1 <;> cases h2 : bitOf r v2
      · exact (hb12 (h1.trans h2.symm)).elim
      · simp [s1, s2, h1, h2]
      · simp [s1, s2, h1, h2]
      · exact (hb12 (h1.trans h2.symm)).elim
    set D := det2 u2 u3 + det2 u1 u3 + det2 u1 u2
    have hD_pos : 0 < D := by linarith
    refine ⟨![det2 u2 u3 / D, det2 u1 u3 / D, det2 u1 u2 / D], ?_, ?_, ?_⟩
    · intro i _
      fin_cases i
      · exact div_nonneg (le_of_lt hd23) (le_of_lt hD_pos)
      · exact div_nonneg (le_of_lt hd13) (le_of_lt hD_pos)
      · exact div_nonneg (le_of_lt hd12) (le_of_lt hD_pos)
    · rw [Fin.sum_univ_three]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ne_of_gt hD_pos]
      ring
    · rw [Fin.sum_univ_three]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hcr := cramer_2d u1 u2 u3
      ext i
      have hi := congrFun hcr i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      rw [hv1, hv2, hv3, hs12, hs13]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hD_pos]
      have hlin : det2 u2 u3 * u1 i - det2 u1 u3 * u2 i + det2 u1 u2 * u3 i = 0 := hi
      trans (s1 * (det2 u2 u3 * u1 i - det2 u1 u3 * u2 i + det2 u1 u2 * u3 i))
      · ring
      · rw [hlin]; ring

/-- Valid unordered partition of `S` into triangles containing `0`. -/
def IsTriPartition {ι : Type*} [DecidableEq ι] (v : ι → Pt) (S : Finset ι)
    (T : Finset (Finset ι)) : Prop :=
  (∀ t ∈ T, t.card = 3 ∧ (0 : Pt) ∈ convexHull ℝ (v '' (t : Set ι))) ∧
  (T : Set (Finset ι)).PairwiseDisjoint id ∧
  T.biUnion id = S

/-- The finite set of all unordered triangle partitions of `S` around `0`. -/
noncomputable def triPartitions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Pt) (S : Finset ι) : Finset (Finset (Finset ι)) := by
  classical
  exact Finset.univ.filter (fun T => IsTriPartition v S T)

/-- Number of unordered triangle partitions of `S` around `0`. -/
noncomputable def triPartCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Pt) (S : Finset ι) : ℕ :=
  (triPartitions v S).card

theorem mem_triPartitions_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → Pt} {S : Finset ι} {T : Finset (Finset ι)} :
    T ∈ triPartitions v S ↔ IsTriPartition v S T := by
  classical
  simp [triPartitions]

/-! ### Exact equivalence `triPartCount = birch (angularWord ...)` -/

/-- All ordered pairs `(i, j)` in a list `rest` together with the remaining list after
removing `i` and `j`, keeping relative order. -/
def orderedPairsJ {ι : Type*} (i : ι) (pre mid : List ι) : List ι → List (ι × ι × List ι)
  | [] => []
  | j :: suf => (i, j, pre.reverse ++ mid.reverse ++ suf) :: orderedPairsJ i pre (j :: mid) suf

def orderedPairsAux {ι : Type*} (pre : List ι) : List ι → List (ι × ι × List ι)
  | [] => []
  | i :: rest => orderedPairsJ i pre [] rest ++ orderedPairsAux (i :: pre) rest

def orderedPairs {ι : Type*} (rest : List ι) : List (ι × ι × List ι) :=
  orderedPairsAux [] rest

private theorem birchPickJ_eq_sum_orderedPairsJ {ι : Type*} (recFn : List Bool → ℕ)
    (bit : ι → Bool) (b : Bool) (i : ι) (pre mid suf : List ι) :
    birchPickJ recFn b (pre.map bit) (mid.map bit) (suf.map bit) =
      ((orderedPairsJ i pre mid suf).map fun p =>
        if b == bit p.2.1 then recFn (p.2.2.map bit) else 0).sum := by
  induction suf generalizing mid with
  | nil => simp [birchPickJ, orderedPairsJ]
  | cons j suf ih =>
    simp only [List.map_cons, birchPickJ, orderedPairsJ, List.sum_cons]
    congr 1
    · simp [List.map_append, List.map_reverse]
    · simpa [List.map_cons] using ih (j :: mid)

private theorem birchPickI_eq_sum_orderedPairsAux {ι : Type*} (recFn : List Bool → ℕ)
    (bit : ι → Bool) (b : Bool) (pre rest : List ι) :
    birchPickI recFn b (pre.map bit) (rest.map bit) =
      ((orderedPairsAux pre rest).map fun p =>
        if b != bit p.1 && b == bit p.2.1 then recFn (p.2.2.map bit) else 0).sum := by
  induction rest generalizing pre with
  | nil => simp [birchPickI, orderedPairsAux]
  | cons i rest ih =>
    simp only [List.map_cons, birchPickI, orderedPairsAux, List.map_append, List.sum_append]
    congr 1
    · by_cases hbi : b != bit i
      · simp only [hbi, ↓reduceIte]
        have hmem : ∀ p ∈ orderedPairsJ i pre [] rest, p.1 = i := by
          intro p hp
          suffices hgen : ∀ mid suf, p ∈ orderedPairsJ i pre mid suf → p.1 = i from hgen [] rest hp
          intro mid suf
          induction suf generalizing mid with
          | nil => simp [orderedPairsJ]
          | cons j s ihs =>
            simp only [orderedPairsJ, List.mem_cons]
            rintro (rfl | htail)
            · rfl
            · exact ihs (j :: mid) htail
        change birchPickJ recFn b (pre.map bit) (([] : List ι).map bit) (rest.map bit) = _
        rw [birchPickJ_eq_sum_orderedPairsJ recFn bit b i pre [] rest]
        congr 1
        refine List.map_congr_left fun p hp => ?_
        rw [hmem p hp, hbi, Bool.true_and]
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte]
        have hmem : ∀ p ∈ orderedPairsJ i pre [] rest, p.1 = i := by
          intro p hp
          suffices hgen : ∀ mid suf, p ∈ orderedPairsJ i pre mid suf → p.1 = i from hgen [] rest hp
          intro mid suf
          induction suf generalizing mid with
          | nil => simp [orderedPairsJ]
          | cons j s ihs =>
            simp only [orderedPairsJ, List.mem_cons]
            rintro (rfl | htail)
            · rfl
            · exact ihs (j :: mid) htail
        symm
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        rw [hmem p hp]
        simp [hbi]
    · simpa [List.map_cons] using ih (i :: pre)

/-- Structural characterization of membership in `orderedPairsJ`. -/
private theorem mem_orderedPairsJ_iff {ι : Type*} {i : ι} {pre mid suf : List ι}
    {p : ι × ι × List ι} :
    p ∈ orderedPairsJ i pre mid suf ↔
      ∃ mid' suf', suf = mid' ++ [p.2.1] ++ suf' ∧
        p.1 = i ∧ p.2.2 = pre.reverse ++ mid.reverse ++ mid' ++ suf' := by
  induction suf generalizing mid with
  | nil =>
    simp [orderedPairsJ]
  | cons j s ih =>
    simp only [orderedPairsJ, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨mid', suf', hs, h1, h2⟩)
      · exact ⟨[], s, by simp, rfl, by simp⟩
      · refine ⟨j :: mid', suf', by simp [hs], h1, ?_⟩
        simpa [List.reverse_cons, List.append_assoc] using h2
    · rintro ⟨mid', suf', hs, h1, h2⟩
      cases mid' with
      | nil =>
        simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        left
        rcases p with ⟨p1, p2, p3⟩
        simp only at h1 h2
        subst h1
        simpa [List.append_assoc] using h2
      | cons m ms =>
        simp only [List.cons_append, List.cons.injEq] at hs
        rcases hs with ⟨rfl, hs'⟩
        right
        refine ⟨ms, suf', hs', h1, ?_⟩
        simpa [List.reverse_cons, List.append_assoc] using h2

/-- Structural characterization of membership in `orderedPairsAux`. -/
private theorem mem_orderedPairsAux_iff {ι : Type*} {pre rest : List ι}
    {p : ι × ι × List ι} :
    p ∈ orderedPairsAux pre rest ↔
      ∃ a b c, rest = a ++ [p.1] ++ b ++ [p.2.1] ++ c ∧
        p.2.2 = pre.reverse ++ a ++ b ++ c := by
  induction rest generalizing pre with
  | nil =>
    simp [orderedPairsAux]
  | cons i s ih =>
    simp only [orderedPairsAux, List.mem_append, mem_orderedPairsJ_iff, ih]
    constructor
    · rintro (⟨mid', suf', hs, h1, h2⟩ | ⟨a, b, c, hs, h2⟩)
      · refine ⟨[], mid', suf', ?_, ?_⟩
        · simp [h1, hs, List.append_assoc]
        · simpa [List.append_assoc] using h2
      · refine ⟨i :: a, b, c, by simp [hs, List.append_assoc], ?_⟩
        simpa [List.reverse_cons, List.append_assoc] using h2
    · rintro ⟨a, b, c, hs, h2⟩
      cases a with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hs
        rcases hs with ⟨rfl, hs'⟩
        left
        refine ⟨b, c, by simpa [List.append_assoc] using hs', rfl, ?_⟩
        simpa [List.append_assoc] using h2
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq] at hs
        rcases hs with ⟨rfl, hs'⟩
        right
        refine ⟨xs, b, c, hs', ?_⟩
        simpa [List.reverse_cons, List.append_assoc] using h2

private theorem mem_orderedPairs_iff {ι : Type*} {rest : List ι} {p : ι × ι × List ι} :
    p ∈ orderedPairs rest ↔
      ∃ a b c, rest = a ++ [p.1] ++ b ++ [p.2.1] ++ c ∧ p.2.2 = a ++ b ++ c := by
  simpa [orderedPairs] using mem_orderedPairsAux_iff (pre := []) (rest := rest) (p := p)

private theorem orderedPairs_nodup_of_nodup {ι : Type*} {rest : List ι} (hnd : rest.Nodup) :
    ((orderedPairs rest).map (fun p => (p.1, p.2.1))).Nodup := by
  suffices hgen : ∀ pre rest : List ι, rest.Nodup →
      ((orderedPairsAux pre rest).map (fun p => (p.1, p.2.1))).Nodup from
    hgen [] rest hnd
  intro pre rest
  induction rest generalizing pre with
  | nil => intro _; simp [orderedPairsAux]
  | cons i s ih =>
    intro hnd'
    have hi_not : i ∉ s := (List.nodup_cons.mp hnd').1
    have hs_nd : s.Nodup := (List.nodup_cons.mp hnd').2
    simp only [orderedPairsAux, List.map_append, List.nodup_append]
    have hmapJ : ∀ mid (t : List ι), (orderedPairsJ i pre mid t).map (fun p => (p.1, p.2.1)) =
        t.map (fun j => (i, j)) := by
      intro mid t
      induction t generalizing mid with
      | nil => rfl
      | cons j t' iht => simp [orderedPairsJ, iht]
    refine ⟨?_, ih (i :: pre) hs_nd, ?_⟩
    · rw [hmapJ]
      exact hs_nd.map (fun x y h => (Prod.mk.inj h).2)
    · intro x hx1 y hy2 hxy
      subst hxy
      rw [hmapJ] at hx1
      rcases List.mem_map.mp hx1 with ⟨j, _, rfl⟩
      rcases List.mem_map.mp hy2 with ⟨p, hp, hpeq⟩
      rcases mem_orderedPairsAux_iff.mp hp with ⟨a, b, c, hs, _⟩
      have hp1 : p.1 = i := congrArg Prod.fst hpeq
      have hi_in_s : i ∈ s := by rw [hs, hp1]; simp
      exact hi_not hi_in_s

private theorem pairwise_sublist_remove {ι : Type*} {lt : ι → ι → Prop}
    {a b c : List ι} {i j : ι}
    (hpw : (a ++ [i] ++ b ++ [j] ++ c).Pairwise lt) :
    (a ++ b ++ c).Pairwise lt ∧ lt i j := by
  have hsub : (a ++ b ++ c).Sublist (a ++ [i] ++ b ++ [j] ++ c) := by
    have h1 : (a ++ b).Sublist (a ++ [i] ++ b) := by
      simp [List.append_assoc]
    have h2 : (a ++ b ++ c).Sublist ((a ++ [i] ++ b) ++ ([j] ++ c)) :=
      List.Sublist.append h1 (List.sublist_cons_self j c)
    simp [List.append_assoc]
  have hpw_sub : (a ++ b ++ c).Pairwise lt := hpw.sublist hsub
  have hsub2 : [i, j].Sublist (a ++ [i] ++ b ++ [j] ++ c) := by
    simp [List.append_assoc]
  have hij : lt i j := by
    have := hpw.sublist hsub2
    simp at this
    exact this
  exact ⟨hpw_sub, hij⟩

/-- Auxiliary induction proving `triPartCount = birchTri` on any ray-sorted list. -/
private theorem triPartCount_eq_birchTri {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : Pt) (v : ι → Pt) :
    ∀ (k : ℕ) (L : List ι), L.length = 3 * k → L.Nodup →
      (∀ i ∈ L, det2 r (v i) ≠ 0) →
      L.Pairwise (fun i j => rayLt r (v i) (v j)) →
      triPartCount v L.toFinset = birchTri k (L.map (fun i => bitOf r (v i)))
  | 0, L, hlen, _, _, _ => by
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hL
    have heq : triPartitions v (∅ : Finset ι) = {∅} := by
      ext T
      rw [mem_triPartitions_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, _, h3⟩
        by_contra hne
        obtain ⟨t, ht⟩ := Finset.ne_empty_iff_nonempty.mp hne
        have ht3 := (h1 t ht).1
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
        have : x ∈ (∅ : Finset ι) := h3 ▸ Finset.mem_biUnion.mpr ⟨t, ht, hx⟩
        simp at this
      · rintro rfl
        exact ⟨by simp, by simp, by simp⟩
    simp [triPartCount, heq, birchTri]
  | k + 1, L, hlen, hnd, hr, hpw => by
    classical
    cases L with
    | nil => simp at hlen
    | cons i0 rest =>
      have hi0_not : i0 ∉ rest := (List.nodup_cons.mp hnd).1
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hri0 : det2 r (v i0) ≠ 0 := hr i0 (by simp)
      have hr_rest : ∀ i ∈ rest, det2 r (v i) ≠ 0 := fun i hi => hr i (List.mem_cons_of_mem i0 hi)
      have hi0_lt : ∀ i ∈ rest, rayLt r (v i0) (v i) := (List.pairwise_cons.mp hpw).1
      have hrest_pw : rest.Pairwise (fun i j => rayLt r (v i) (v j)) :=
        (List.pairwise_cons.mp hpw).2
      -- Structural properties of each `p ∈ orderedPairs rest`.
      have hp_struct : ∀ p ∈ orderedPairs rest,
          p.1 ∈ rest ∧ p.2.1 ∈ rest ∧ p.1 ≠ p.2.1 ∧
          rayLt r (v p.1) (v p.2.1) ∧
          p.2.2.Nodup ∧ p.2.2.length = 3 * k ∧
          (∀ x ∈ p.2.2, det2 r (v x) ≠ 0) ∧
          p.2.2.Pairwise (fun x y => rayLt r (v x) (v y)) ∧
          p.2.2.toFinset = (rest.toFinset.erase p.1).erase p.2.1 := by
        intro p hp
        rcases mem_orderedPairs_iff.mp hp with ⟨a, b, c, hrest_eq, hrem_eq⟩
        have hpw_sub := pairwise_sublist_remove (hrest_eq ▸ hrest_pw)
        have hsub : (a ++ b ++ c).Sublist rest := by
          rw [hrest_eq]
          simp [List.append_assoc]
        have hp1_mem : p.1 ∈ rest := by rw [hrest_eq]; simp
        have hp2_mem : p.2.1 ∈ rest := by rw [hrest_eq]; simp
        have hp_ne : p.1 ≠ p.2.1 := fun h => rayLt_irrefl r (v p.1) (h ▸ hpw_sub.2)
        have hrem_nd : p.2.2.Nodup := hrem_eq ▸ hrest_nd.sublist hsub
        have hrem_len : p.2.2.length = 3 * k := by
          have hlen_rest : rest.length = 3 * k + 2 := by simp at hlen; omega
          have hlen_eq : rest.length = a.length + b.length + c.length + 2 := by
            rw [hrest_eq]; simp; omega
          rw [hrem_eq]; simp; omega
        have hrem_r : ∀ x ∈ p.2.2, det2 r (v x) ≠ 0 := fun x hx =>
          hr_rest x (hsub.subset (hrem_eq ▸ hx))
        have hrem_pw : p.2.2.Pairwise (fun x y => rayLt r (v x) (v y)) := hrem_eq ▸ hpw_sub.1
        have hrest_nd' : (a ++ [p.1] ++ b ++ [p.2.1] ++ c).Nodup := by
          rw [← hrest_eq]; exact hrest_nd
        have hp1_not_rem : p.1 ∉ a ++ b ++ c := by
          have hnd1 : (a ++ p.1 :: (b ++ p.2.1 :: c)).Nodup := by
            simpa [List.append_assoc] using hrest_nd'
          rcases List.nodup_append.mp hnd1 with ⟨_, hcons, hdisj⟩
          have hp1_not_bc : p.1 ∉ b ++ p.2.1 :: c := (List.nodup_cons.mp hcons).1
          intro hin
          simp only [List.mem_append] at hin
          rcases hin with (ha | hb) | hc
          · exact hdisj p.1 ha p.1 (by simp) rfl
          · exact hp1_not_bc (List.mem_append_left _ hb)
          · exact hp1_not_bc (List.mem_append_right _ (List.mem_cons_of_mem _ hc))
        have hp2_not_rem : p.2.1 ∉ a ++ b ++ c := by
          have hnd2 : ((a ++ p.1 :: b) ++ p.2.1 :: c).Nodup := by
            simpa [List.append_assoc] using hrest_nd'
          rcases List.nodup_append.mp hnd2 with ⟨_, hcons, hdisj⟩
          have hp2_not_c : p.2.1 ∉ c := (List.nodup_cons.mp hcons).1
          intro hin
          simp only [List.mem_append] at hin
          rcases hin with (ha | hb) | hc
          · exact hdisj p.2.1 (List.mem_append_left _ ha) p.2.1 (by simp) rfl
          · exact hdisj p.2.1 (List.mem_append_right _ (List.mem_cons_of_mem _ hb)) p.2.1 (by simp) rfl
          · exact hp2_not_c hc
        have hrem_to : p.2.2.toFinset = (rest.toFinset.erase p.1).erase p.2.1 := by
          ext x
          rw [hrem_eq, hrest_eq]
          simp only [List.mem_toFinset, Finset.mem_erase]
          constructor
          · intro hx
            refine ⟨fun h2 => hp2_not_rem (h2 ▸ hx), fun h1 => hp1_not_rem (h1 ▸ hx), ?_⟩
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
            tauto
          · rintro ⟨hx2, hx1, hx⟩
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
            tauto
        exact ⟨hp1_mem, hp2_mem, hp_ne, hpw_sub.2, hrem_nd, hrem_len, hrem_r, hrem_pw, hrem_to⟩
      have hp_tri : ∀ p ∈ orderedPairs rest,
          ((0 : Pt) ∈ convexHull ℝ ({v i0, v p.1, v p.2.1} : Set Pt)) ↔
            ((bitOf r (v i0) != bitOf r (v p.1) && bitOf r (v i0) == bitOf r (v p.2.1)) = true) := by
        intro p hp
        rcases hp_struct p hp with ⟨hp1, hp2, _, hp12, _, _, _, _, _⟩
        rw [zero_mem_convexHull_tri_iff hri0 (hr_rest p.1 hp1) (hr_rest p.2.1 hp2)
          (hi0_lt p.1 hp1) hp12]
        simp [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      have hrhs : birchTri (k + 1) ((i0 :: rest).map (fun i => bitOf r (v i))) =
          ((orderedPairs rest).map fun p =>
            if (bitOf r (v i0) != bitOf r (v p.1) && bitOf r (v i0) == bitOf r (v p.2.1))
            then triPartCount v p.2.2.toFinset else 0).sum := by
        simp only [List.map_cons, birchTri]
        rw [show birchPickI (birchTri k) (bitOf r (v i0)) [] (rest.map (fun i => bitOf r (v i))) =
            birchPickI (birchTri k) (bitOf r (v i0)) (([] : List ι).map (fun i => bitOf r (v i)))
              (rest.map (fun i => bitOf r (v i))) from rfl]
        rw [birchPickI_eq_sum_orderedPairsAux]
        congr 1
        refine List.map_congr_left fun p hp => ?_
        rcases hp_struct p hp with ⟨_, _, _, _, hnd', hlen', hr', hpw', _⟩
        split_ifs
        · exact (triPartCount_eq_birchTri r v k p.2.2 hlen' hnd' hr' hpw').symm
        · rfl
      rw [hrhs]
      let piece (p : ι × ι × List ι) : Finset (Finset (Finset ι)) :=
        if (bitOf r (v i0) != bitOf r (v p.1) && bitOf r (v i0) == bitOf r (v p.2.1))
        then (triPartitions v p.2.2.toFinset).image (insert ({i0, p.1, p.2.1} : Finset ι))
        else ∅
      have hpiece_card : ∀ p ∈ orderedPairs rest,
          (piece p).card =
            if (bitOf r (v i0) != bitOf r (v p.1) && bitOf r (v i0) == bitOf r (v p.2.1))
            then triPartCount v p.2.2.toFinset else 0 := by
        intro p hp
        rcases hp_struct p hp with ⟨_, _, _, _, _, _, _, _, hrem_to⟩
        simp only [piece]
        split_ifs
        · rw [Finset.card_image_of_injOn]
          · rfl
          · intro T1 hT1 T2 hT2 heq
            have hnot1 : ({i0, p.1, p.2.1} : Finset ι) ∉ T1 := by
              intro hmem
              have hi0_in : i0 ∈ p.2.2.toFinset :=
                (mem_triPartitions_iff.mp hT1).2.2 ▸
                  Finset.mem_biUnion.mpr ⟨{i0, p.1, p.2.1}, hmem, by simp⟩
              rw [hrem_to] at hi0_in
              exact hi0_not (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi0_in)))
            have hnot2 : ({i0, p.1, p.2.1} : Finset ι) ∉ T2 := by
              intro hmem
              have hi0_in : i0 ∈ p.2.2.toFinset :=
                (mem_triPartitions_iff.mp hT2).2.2 ▸
                  Finset.mem_biUnion.mpr ⟨{i0, p.1, p.2.1}, hmem, by simp⟩
              rw [hrem_to] at hi0_in
              exact hi0_not (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi0_in)))
            have her := congrArg (fun X => X.erase ({i0, p.1, p.2.1} : Finset ι)) heq
            simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using her
        · simp
      have htri_eq : triPartitions v (i0 :: rest).toFinset =
          (orderedPairs rest).toFinset.biUnion piece := by
        ext T
        rw [mem_triPartitions_iff, Finset.mem_biUnion]
        constructor
        · rintro ⟨hT1, hTdisj, hTunion⟩
          have hi0_mem : i0 ∈ T.biUnion id := by rw [hTunion]; simp
          rcases Finset.mem_biUnion.mp hi0_mem with ⟨t0, ht0T, hi0_t0⟩
          change i0 ∈ t0 at hi0_t0
          have ht0_sub : t0 ⊆ (i0 :: rest).toFinset := by
            intro x hx; rw [← hTunion]; exact Finset.mem_biUnion.mpr ⟨t0, ht0T, hx⟩
          have ht0_er_card : (t0.erase i0).card = 2 := by
            rw [Finset.card_erase_of_mem hi0_t0, (hT1 t0 ht0T).1]
          rcases Finset.card_eq_two.mp ht0_er_card with ⟨x, y, hxy, ht0_er⟩
          have hx_rest : x ∈ rest := by
            have hx_er : x ∈ t0.erase i0 := ht0_er ▸ by simp
            have hx_in := ht0_sub (Finset.mem_of_mem_erase hx_er)
            simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hx_in
            exact hx_in.resolve_left (Finset.ne_of_mem_erase hx_er)
          have hy_rest : y ∈ rest := by
            have hy_er : y ∈ t0.erase i0 := ht0_er ▸ by simp
            have hy_in := ht0_sub (Finset.mem_of_mem_erase hy_er)
            simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hy_in
            exact hy_in.resolve_left (Finset.ne_of_mem_erase hy_er)
          have hex_pair : ∃ p ∈ orderedPairs rest, ({p.1, p.2.1} : Finset ι) = {x, y} := by
            rcases List.append_of_mem hx_rest with ⟨u, w, hrest_uw⟩
            have hy_uw : y ∈ u ∨ y ∈ w := by
              have hy' : y ∈ u ++ x :: w := hrest_uw ▸ hy_rest
              simp only [List.mem_append, List.mem_cons] at hy'
              rcases hy' with hu | rfl | hw
              · exact Or.inl hu
              · exact (hxy rfl).elim
              · exact Or.inr hw
            rcases hy_uw with hy_u | hy_w
            · rcases List.append_of_mem hy_u with ⟨u1, u2, hu_eq⟩
              refine ⟨(y, x, u1 ++ u2 ++ w), mem_orderedPairs_iff.mpr
                ⟨u1, u2, w, by simp [hrest_uw, hu_eq, List.append_assoc], rfl⟩, ?_⟩
              exact Finset.pair_comm y x
            · rcases List.append_of_mem hy_w with ⟨w1, w2, hw_eq⟩
              refine ⟨(x, y, u ++ w1 ++ w2), mem_orderedPairs_iff.mpr
                ⟨u, w1, w2, by simp [hrest_uw, hw_eq, List.append_assoc], rfl⟩, rfl⟩
          rcases hex_pair with ⟨p, hp_mem, hp_pair⟩
          have ht0_eq : t0 = {i0, p.1, p.2.1} := by
            ext z
            by_cases hzi : z = i0
            · subst hzi; simp [hi0_t0]
            · have hz1 : z ∈ t0 ↔ z ∈ t0.erase i0 := by simp [hzi]
              rw [hz1, ht0_er, ← hp_pair]
              simp [hzi]
          have hcvx : (0 : Pt) ∈ convexHull ℝ ({v i0, v p.1, v p.2.1} : Set Pt) := by
            have himg : v '' ((t0 : Finset ι) : Set ι) = {v i0, v p.1, v p.2.1} := by
              rw [ht0_eq]; ext z; simp
            rw [← himg]; exact (hT1 t0 ht0T).2
          have hcond : (bitOf r (v i0) != bitOf r (v p.1) &&
              bitOf r (v i0) == bitOf r (v p.2.1)) = true := (hp_tri p hp_mem).mp hcvx
          refine ⟨p, List.mem_toFinset.mpr hp_mem, ?_⟩
          simp only [piece, hcond, ↓reduceIte, Finset.mem_image]
          refine ⟨T.erase t0, ?_, by rw [← ht0_eq, Finset.insert_erase ht0T]⟩
          rw [mem_triPartitions_iff]
          rcases hp_struct p hp_mem with ⟨_, _, _, _, _, _, _, _, hrem_to⟩
          refine ⟨fun t ht => hT1 t (Finset.mem_of_mem_erase ht),
            hTdisj.subset (by intro t ht; exact Finset.mem_of_mem_erase ht), ?_⟩
          ext z
          rw [hrem_to, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_erase]
          constructor
          · rintro ⟨t, ht_er, hzt⟩
            have hzt_disj : z ∉ t0 := fun hzt0 =>
              Finset.disjoint_left.mp (hTdisj (Finset.mem_of_mem_erase ht_er) ht0T
                (Finset.ne_of_mem_erase ht_er)) hzt hzt0
            have hz_all : z ∈ (i0 :: rest).toFinset :=
              hTunion ▸ Finset.mem_biUnion.mpr ⟨t, Finset.mem_of_mem_erase ht_er, hzt⟩
            rw [ht0_eq] at hzt_disj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzt_disj
            simp only [List.toFinset_cons, Finset.mem_insert] at hz_all
            exact ⟨hzt_disj.2.2, hzt_disj.2.1, hz_all.resolve_left hzt_disj.1⟩
          · rintro ⟨hzp2, hzp1, hzrest⟩
            have hz_all : z ∈ T.biUnion id := by
              rw [hTunion]; simp [hzrest]
            rcases Finset.mem_biUnion.mp hz_all with ⟨t, htT, hzt⟩
            refine ⟨t, Finset.mem_erase.mpr ⟨?_, htT⟩, hzt⟩
            intro htt0
            subst htt0
            rw [ht0_eq] at hzt
            change z ∈ ({i0, p.1, p.2.1} : Finset ι) at hzt
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzt
            rcases hzt with rfl | rfl | rfl
            · exact hi0_not (List.mem_toFinset.mp hzrest)
            · exact hzp1 rfl
            · exact hzp2 rfl
        · rintro ⟨p, hp_fin, hTp⟩
          have hp_mem : p ∈ orderedPairs rest := List.mem_toFinset.mp hp_fin
          rcases hp_struct p hp_mem with ⟨hp1, hp2, hpne, _, _, _, _, _, hrem_to⟩
          simp only [piece] at hTp
          split_ifs at hTp with hcond
          · rcases Finset.mem_image.mp hTp with ⟨T', hT', rfl⟩
            rcases mem_triPartitions_iff.mp hT' with ⟨hT'1, hT'disj, hT'union⟩
            have hi0_ne1 : i0 ≠ p.1 := fun h => hi0_not (h ▸ hp1)
            have hi0_ne2 : i0 ≠ p.2.1 := fun h => hi0_not (h ▸ hp2)
            have hcard3 : ({i0, p.1, p.2.1} : Finset ι).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hi0_ne1, hi0_ne2]),
                Finset.card_pair hpne]
            have hcvx : (0 : Pt) ∈ convexHull ℝ (v '' (({i0, p.1, p.2.1} : Finset ι) : Set ι)) := by
              have himg : v '' (({i0, p.1, p.2.1} : Finset ι) : Set ι) = {v i0, v p.1, v p.2.1} := by
                ext z; simp
              rw [himg]
              exact (hp_tri p hp_mem).mpr hcond
            refine ⟨?_, ?_, ?_⟩
            · intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact ⟨hcard3, hcvx⟩
              · exact hT'1 t ht'
            · intro t1 ht1 t2 ht2 hne12
              have hdisj_t0 : ∀ t ∈ T', Disjoint ({i0, p.1, p.2.1} : Finset ι) t := by
                intro t ht
                rw [Finset.disjoint_left]
                intro x hx hxt
                have hx_rem : x ∈ p.2.2.toFinset := hT'union ▸ Finset.mem_biUnion.mpr ⟨t, ht, hxt⟩
                rw [hrem_to] at hx_rem
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                simp only [Finset.mem_erase, List.mem_toFinset] at hx_rem
                rcases hx with rfl | rfl | rfl
                · exact hi0_not hx_rem.2.2
                · exact hx_rem.2.1 rfl
                · exact hx_rem.1 rfl
              rcases Finset.mem_insert.mp ht1 with rfl | ht1' <;>
              rcases Finset.mem_insert.mp ht2 with rfl | ht2'
              · exact (hne12 rfl).elim
              · exact hdisj_t0 t2 ht2'
              · exact (hdisj_t0 t1 ht1').symm
              · exact hT'disj ht1' ht2' hne12
            · rw [Finset.biUnion_insert, id_eq, hT'union, hrem_to]
              ext x
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_erase, List.toFinset_cons, List.mem_toFinset]
              constructor
              · rintro ((rfl | rfl | rfl) | ⟨_, _, hx⟩)
                · exact Or.inl rfl
                · exact Or.inr hp1
                · exact Or.inr hp2
                · exact Or.inr hx
              · rintro (rfl | hx)
                · exact Or.inl (Or.inl rfl)
                · by_cases hx2 : x = p.2.1
                  · exact Or.inl (Or.inr (Or.inr hx2))
                  · by_cases hx1 : x = p.1
                    · exact Or.inl (Or.inr (Or.inl hx1))
                    · exact Or.inr ⟨hx2, hx1, hx⟩
          · simp at hTp
      have hnd_pairs := orderedPairs_nodup_of_nodup hrest_nd
      have hnd_op : (orderedPairs rest).Nodup := hnd_pairs.of_map _
      have hpair_disj : ((orderedPairs rest).toFinset : Set (ι × ι × List ι)).PairwiseDisjoint piece := by
        intro p1 hp1 p2 hp2 hne12
        have hp1' : p1 ∈ orderedPairs rest := List.mem_toFinset.mp hp1
        have hp2' : p2 ∈ orderedPairs rest := List.mem_toFinset.mp hp2
        change Disjoint (piece p1) (piece p2)
        rw [Finset.disjoint_left]
        intro T hT1 hT2
        simp only [piece] at hT1 hT2
        split_ifs at hT1 with hc1
        · split_ifs at hT2 with hc2
          · rcases Finset.mem_image.mp hT1 with ⟨T1', hT1', rfl⟩
            rcases Finset.mem_image.mp hT2 with ⟨T2', _, heq⟩
            have hmem2 : ({i0, p2.1, p2.2.1} : Finset ι) ∈ insert ({i0, p1.1, p1.2.1} : Finset ι) T1' := by
              rw [← heq]; exact Finset.mem_insert_self _ _
            have hT_part : IsTriPartition v (i0 :: rest).toFinset (insert ({i0, p1.1, p1.2.1} : Finset ι) T1') := by
              have hmem_tri : insert ({i0, p1.1, p1.2.1} : Finset ι) T1' ∈ triPartitions v (i0 :: rest).toFinset := by
                rw [htri_eq]
                refine Finset.mem_biUnion.mpr ⟨p1, hp1, ?_⟩
                simp only [piece, hc1, ↓reduceIte, Finset.mem_image]
                exact ⟨T1', hT1', rfl⟩
              exact mem_triPartitions_iff.mp hmem_tri
            have htri_eq_set : ({i0, p1.1, p1.2.1} : Finset ι) = {i0, p2.1, p2.2.1} := by
              by_contra hne_t
              have hd : Disjoint ({i0, p1.1, p1.2.1} : Finset ι) {i0, p2.1, p2.2.1} :=
                hT_part.2.1 (Finset.mem_insert_self _ _) hmem2 hne_t
              exact Finset.disjoint_left.mp hd (Finset.mem_insert_self i0 _)
                (Finset.mem_insert_self i0 _)
            rcases hp_struct p1 hp1' with ⟨h1a, h1b, _, h1lt, _, _, _, _, _⟩
            rcases hp_struct p2 hp2' with ⟨h2a, h2b, _, h2lt, _, _, _, _, _⟩
            have hset2 : ({p1.1, p1.2.1} : Finset ι) = {p2.1, p2.2.1} := by
              have her := congrArg (fun S => S.erase i0) htri_eq_set
              have hni1a : i0 ≠ p1.1 := fun h => hi0_not (h ▸ h1a)
              have hni1b : i0 ≠ p1.2.1 := fun h => hi0_not (h ▸ h1b)
              have hni2a : i0 ≠ p2.1 := fun h => hi0_not (h ▸ h2a)
              have hni2b : i0 ≠ p2.2.1 := fun h => hi0_not (h ▸ h2b)
              simpa [Finset.erase_insert, hni1a, hni1b, hni2a, hni2b] using her
            have hp_fst_eq : (p1.1, p1.2.1) = (p2.1, p2.2.1) := by
              have hm1 : p1.1 ∈ ({p2.1, p2.2.1} : Finset ι) := hset2 ▸ by simp
              have hm2 : p1.2.1 ∈ ({p2.1, p2.2.1} : Finset ι) := hset2 ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
              rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
              · rw [h11, h21] at h1lt; exact (rayLt_irrefl r (v p2.1) h1lt).elim
              · exact Prod.ext h11 h22
              · exfalso
                rw [h12, h21] at h1lt
                exact rayLt_asymm h2lt h1lt
              · rw [h12, h22] at h1lt; exact (rayLt_irrefl r (v p2.2.1) h1lt).elim
            have hinj : ∀ a ∈ orderedPairs rest, ∀ b ∈ orderedPairs rest,
                (a.1, a.2.1) = (b.1, b.2.1) → a = b := by
              clear hne12 hp_fst_eq
              intro a ha b hb hab
              suffices hgen : ∀ (M : List (ι × ι × List ι)),
                  (M.map (fun p => (p.1, p.2.1))).Nodup →
                  ∀ x ∈ M, ∀ y ∈ M, (x.1, x.2.1) = (y.1, y.2.1) → x = y from
                hgen (orderedPairs rest) hnd_pairs a ha b hb hab
              intro M
              induction M with
              | nil => intro _ x hx; simp at hx
              | cons z zs ihM =>
                intro hndM x hx y hy hxy
                have hz_not : (z.1, z.2.1) ∉ zs.map (fun p => (p.1, p.2.1)) :=
                  (List.nodup_cons.mp hndM).1
                have hzs_nd : (zs.map (fun p => (p.1, p.2.1))).Nodup :=
                  (List.nodup_cons.mp hndM).2
                rcases List.mem_cons.mp hx with rfl | hx' <;>
                rcases List.mem_cons.mp hy with rfl | hy'
                · rfl
                · exact (hz_not (List.mem_map.mpr ⟨y, hy', hxy.symm⟩)).elim
                · exact (hz_not (List.mem_map.mpr ⟨x, hx', hxy⟩)).elim
                · exact ihM hzs_nd x hx' y hy' hxy
            exact hne12 (hinj p1 hp1' p2 hp2' hp_fst_eq)
          · simp at hT2
        · simp at hT1
      rw [triPartCount, htri_eq, Finset.card_biUnion hpair_disj]
      rw [Finset.sum_congr rfl fun p hp => hpiece_card p (List.mem_toFinset.mp hp)]
      rw [List.sum_toFinset _ hnd_op]

/-- **Section 2.1 Birch equivalence**: For any finite set `S` of vectors (with `|S|` a multiple
of 3, no vector parallel to `r`, and no two vectors collinear with `0`), the number of unordered
partitions of `S` into triangles containing `0` equals `birch (angularWord r v S)`. -/
theorem triPartCount_eq_birch {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : Pt) (v : ι → Pt) (S : Finset ι)
    (hr : ∀ i ∈ S, det2 r (v i) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → det2 (v i) (v j) ≠ 0)
    (h3 : S.card % 3 = 0) :
    triPartCount v S = birch (angularWord r v S) := by
  have hspec := sortedByRay_spec hr hsep
  have hlen := sortedByRay_length hr hsep
  have htri := triPartCount_eq_birchTri r v (S.card / 3) (sortedByRay r v S)
    (by omega) hspec.1 (fun i hi => hr i (hspec.2.1 ▸ List.mem_toFinset.mpr hi)) hspec.2.2
  rw [hspec.2.1] at htri
  rw [htri, birch, angularWord, List.length_map, hlen]
  simp [h3]

/-! ### Section 2.1 classification of 4-part Tverberg partitions of generic 10-point drawings -/

/-- An unordered pair of disjoint edges forming a proper crossing of `a`. -/
def IsProperCrossing (a : Fin 10 → Pt) (X : Finset (Finset (Fin 10))) : Prop :=
  X.card = 2 ∧
  ∃ i j k l : Fin 10,
    ({i, j, k, l} : Finset (Fin 10)).card = 4 ∧
    X = {{i, j}, {k, l}} ∧
    SegCross (a i) (a j) (a k) (a l)

/-- All 45 unordered pairs (edges) of `Fin 10`. -/
def allEdges10 : Finset (Finset (Fin 10)) :=
  (Finset.univ : Finset (Fin 10)).powersetCard 2

/-- All proper crossings of a 10-point planar configuration. -/
noncomputable def properCrossings (a : Fin 10 → Pt) : Finset (Finset (Finset (Fin 10))) := by
  letI : DecidablePred (IsProperCrossing a) := Classical.decPred _
  exact (allEdges10.powersetCard 2).filter (fun X => IsProperCrossing a X)

theorem mem_properCrossings_iff {a : Fin 10 → Pt} {X : Finset (Finset (Fin 10))} :
    X ∈ properCrossings a ↔ IsProperCrossing a X := by
  unfold properCrossings
  simp only [Finset.mem_filter, Finset.mem_powersetCard, and_iff_right_iff_imp]
  intro hX
  refine ⟨?_, hX.1⟩
  rcases hX with ⟨_, i, j, k, l, hcard4, hXeq, _⟩
  have hne_ij : i ≠ j := by
    intro h; subst h
    have hle : ({i, i, k, l} : Finset (Fin 10)).card ≤ 3 := by
      have : ({i, i, k, l} : Finset (Fin 10)) = {i, k, l} := by ext x; simp
      rw [this]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  have hne_kl : k ≠ l := by
    intro h; subst h
    have hle : ({i, j, k, k} : Finset (Fin 10)).card ≤ 3 := by
      have : ({i, j, k, k} : Finset (Fin 10)) = {i, j, k} := by ext x; simp
      rw [this]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  intro e he
  rw [hXeq] at he
  simp only [allEdges10, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  rcases Finset.mem_insert.mp he with rfl | h2
  · exact Finset.card_pair hne_ij
  · rw [Finset.mem_singleton.mp h2]; exact Finset.card_pair hne_kl

/-- The unique intersection point of a proper crossing `X`. -/
noncomputable def crossingPt (a : Fin 10 → Pt) (X : Finset (Finset (Fin 10))) : Pt := by
  classical
  exact if h : IsProperCrossing a X then
    let i := Classical.choose h.2
    let j := Classical.choose (Classical.choose_spec h.2)
    let k := Classical.choose (Classical.choose_spec (Classical.choose_spec h.2))
    let l := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h.2)))
    crossPt (a i) (a j) (a k) (a l)
  else 0

theorem crossingPt_eq {a : Fin 10 → Pt} {X : Finset (Finset (Fin 10))}
    {i j k l : Fin 10} (h4 : ({i, j, k, l} : Finset (Fin 10)).card = 4)
    (hX : X = {{i, j}, {k, l}}) (hcr : SegCross (a i) (a j) (a k) (a l)) :
    crossingPt a X = crossPt (a i) (a j) (a k) (a l) := by
  classical
  have hcardX : X.card = 2 := by
    rw [hX, Finset.card_pair]
    intro heq
    have hi : i ∈ ({k, l} : Finset (Fin 10)) := heq ▸ by simp
    have hsub : ({i, j, k, l} : Finset (Fin 10)) ⊆ {j, k, l} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hi ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> tauto
    have hle := Finset.card_le_card hsub
    have hle3 : ({j, k, l} : Finset (Fin 10)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  have his : IsProperCrossing a X := ⟨hcardX, i, j, k, l, h4, hX, hcr⟩
  simp only [crossingPt, his, ↓reduceDIte]
  set i' := Classical.choose his.2
  set j' := Classical.choose (Classical.choose_spec his.2)
  set k' := Classical.choose (Classical.choose_spec (Classical.choose_spec his.2))
  set l' := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec his.2)))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec his.2)))
  rcases hspec with ⟨_, hX', hcr'⟩
  have hpair_eq : ({{i', j'}, {k', l'}} : Finset (Finset (Fin 10))) = {{i, j}, {k, l}} :=
    hX'.symm.trans hX
  have hmem_ij : ({i, j} : Finset (Fin 10)) ∈ ({{i', j'}, {k', l'}} : Finset (Finset (Fin 10))) := by
    rw [hpair_eq]; simp
  have hmem_kl : ({k, l} : Finset (Fin 10)) ∈ ({{i', j'}, {k', l'}} : Finset (Finset (Fin 10))) := by
    rw [hpair_eq]; simp
  have hor_of_pair : ∀ (u v x y : Fin 10) (z : Pt),
      ({u, v} : Finset (Fin 10)) = {x, y} → orient (a x) (a y) z = 0 → orient (a u) (a v) z = 0 := by
    intro u v x y z heq hor
    have hu : u ∈ ({x, y} : Finset (Fin 10)) := heq ▸ by simp
    have hv : v ∈ ({x, y} : Finset (Fin 10)) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact orient_self_12 _ _
    · exact hor
    · rw [orient_swap_12, hor, neg_zero]
    · exact orient_self_12 _ _
  apply eq_crossPt_of_orient_zero (det2_ne_zero_of_segCross hcr)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_ij
    rcases hmem_ij with h1 | h2
    · exact hor_of_pair i j i' j' _ h1 orient_crossPt_left
    · exact hor_of_pair i j k' l' _ h2 (orient_crossPt_right (det2_ne_zero_of_segCross hcr'))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_kl
    rcases hmem_kl with h1 | h2
    · exact hor_of_pair k l i' j' _ h1 orient_crossPt_left
    · exact hor_of_pair k l k' l' _ h2 (orient_crossPt_right (det2_ne_zero_of_segCross hcr'))

/-- Translation of `convexHull` by `-q`. -/
theorem mem_convexHull_sub_iff {ι : Type*} (S : Finset ι) (a : ι → Pt) (q : Pt) :
    (0 : Pt) ∈ convexHull ℝ ((fun i => a i - q) '' (S : Set ι)) ↔
      q ∈ convexHull ℝ (a '' (S : Set ι)) := by
  rw [mem_convexHull_image_iff_exists_weights, mem_convexHull_image_iff_exists_weights]
  constructor <;> rintro ⟨w, hw0, hw1, hsum⟩ <;> refine ⟨w, hw0, hw1, ?_⟩
  · have hsub : ∑ i ∈ S, w i • a i - q = 0 := by
      calc ∑ i ∈ S, w i • a i - q
          = ∑ i ∈ S, w i • a i - (∑ i ∈ S, w i) • q := by rw [hw1, one_smul]
        _ = ∑ i ∈ S, w i • (a i - q) := by
            simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
        _ = 0 := hsum
    exact sub_eq_zero.mp hsub
  · calc ∑ i ∈ S, w i • (a i - q)
        = ∑ i ∈ S, w i • a i - (∑ i ∈ S, w i) • q := by
          simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      _ = q - q := by rw [hsum, hw1, one_smul]
      _ = 0 := sub_self q

/-- Type-1 (`(1, 3, 3, 3)`) partitions centered at each input point. -/
noncomputable def pointPartitions (a : Fin 10 → Pt) :
    Finset (Finset (Finset (Fin 10))) :=
  (Finset.univ : Finset (Fin 10)).biUnion fun p =>
    (triPartitions (fun i => a i - a p) (Finset.univ.erase p)).image (insert ({p} : Finset (Fin 10)))

/-- Type-2 (`(2, 2, 3, 3)`) partitions centered at each proper crossing. -/
noncomputable def crossingPartitions (a : Fin 10 → Pt) :
    Finset (Finset (Finset (Fin 10))) :=
  (properCrossings a).biUnion fun X =>
    (triPartitions (fun i => a i - crossingPt a X) (Finset.univ \ X.biUnion id)).image (X ∪ ·)

private theorem tverbergPartitions_subset_union {a : Fin 10 → Pt} (hgen : IsGeneric a) :
    tverbergPartitions 4 a ⊆ pointPartitions a ∪ crossingPartitions a := by
  have hinj := isGeneric_injective hgen
  have hnot_on_seg : ∀ (p u v : Fin 10), p ≠ u → p ≠ v → u ≠ v →
      a p ∉ convexHull ℝ (a '' (({u, v} : Finset (Fin 10)) : Set (Fin 10))) := by
    intro p u v hpu hpv huv hmem
    rcases (mem_convexHull_image_iff_exists_weights {u, v} a (a p)).mp hmem with ⟨w, _, hw1, hsum⟩
    have hor := orient_affine_comb {u, v} w a hw1 (a u) (a v)
    rw [hsum, Finset.sum_pair huv, orient_self_13, orient_self_23] at hor
    simp only [mul_zero, add_zero] at hor
    exact hgen.1 u v p huv hpu.symm hpv.symm hor
  intro P hP
  rw [mem_tverbergPartitions_iff] at hP
  rw [Finset.mem_union]
  rcases hP with ⟨⟨hcardP, _, hdisjP, hunionP⟩, q, hqP⟩
  have hsup_ex : ∀ K ∈ P, ∃ T ⊆ K, 1 ≤ T.card ∧ T.card ≤ 3 ∧
      q ∈ convexHull ℝ (a '' (T : Set (Fin 10))) := fun K hK =>
    caratheodory_2d K a q (hqP K hK)
  choose sup hsup_sub hsup_ge1 hsup_le3 hsup_q using hsup_ex
  have hsum_P : ∑ K ∈ P, K.card = 10 := by
    have hb := Finset.card_biUnion hdisjP
    rw [hunionP] at hb
    simpa using hb.symm
  let sup0 : Finset (Fin 10) → Finset (Fin 10) := fun K =>
    if h : K ∈ P then sup K h else ∅
  have hsup0_sub : ∀ K ∈ P, sup0 K ⊆ K := fun K hK => by simp [sup0, hK, hsup_sub K hK]
  have hsup0_ge1 : ∀ K ∈ P, 1 ≤ (sup0 K).card := fun K hK => by simp [sup0, hK, hsup_ge1 K hK]
  have hsup0_le3 : ∀ K ∈ P, (sup0 K).card ≤ 3 := fun K hK => by simp [sup0, hK, hsup_le3 K hK]
  have hsup0_q : ∀ K ∈ P, q ∈ convexHull ℝ (a '' (sup0 K : Set (Fin 10))) := fun K hK => by
    simp [sup0, hK, hsup_q K hK]
  have hsum_sup0_le : ∑ K ∈ P, (sup0 K).card ≤ 10 := by
    calc ∑ K ∈ P, (sup0 K).card
        ≤ ∑ K ∈ P, K.card := Finset.sum_le_sum fun K hK => Finset.card_le_card (hsup0_sub K hK)
      _ = 10 := hsum_P
  by_cases h1 : ∃ K0 ∈ P, (sup0 K0).card = 1
  · left
    rcases h1 with ⟨K0, hK0P, hK0_card1⟩
    rcases Finset.card_eq_one.mp hK0_card1 with ⟨p, hp_eq⟩
    have hq_eq : q = a p := by
      have hmem := hsup0_q K0 hK0P
      rw [hp_eq] at hmem
      simpa using hmem
    have hother3 : ∀ K ∈ P.erase K0, (sup0 K).card = 3 := by
      intro K hK
      have hKP : K ∈ P := Finset.mem_of_mem_erase hK
      have hKne : K ≠ K0 := Finset.ne_of_mem_erase hK
      have hp_not_sup : p ∉ sup0 K := by
        intro hpK
        have hpK0 : p ∈ K0 := hsup0_sub K0 hK0P (hp_eq ▸ Finset.mem_singleton_self p)
        exact Finset.disjoint_left.mp (hdisjP hK0P hKP hKne.symm) hpK0 (hsup0_sub K hKP hpK)
      have hge1 := hsup0_ge1 K hKP
      have hle3 := hsup0_le3 K hKP
      have hne1 : (sup0 K).card ≠ 1 := by
        intro hc1
        rcases Finset.card_eq_one.mp hc1 with ⟨r, hr_eq⟩
        have hqr : q = a r := by
          have hmem := hsup0_q K hKP
          rw [hr_eq] at hmem
          simpa using hmem
        have hpr : p = r := hinj (hq_eq.symm.trans hqr)
        exact hp_not_sup (hr_eq ▸ hpr ▸ Finset.mem_singleton_self p)
      have hne2 : (sup0 K).card ≠ 2 := by
        intro hc2
        rcases Finset.card_eq_two.mp hc2 with ⟨u, v, huv, huv_eq⟩
        have hmem := hsup0_q K hKP
        rw [hq_eq, huv_eq] at hmem
        have hpu : p ≠ u := fun h => hp_not_sup (huv_eq ▸ h ▸ by simp)
        have hpv : p ≠ v := fun h => hp_not_sup (huv_eq ▸ h ▸ by simp)
        exact hnot_on_seg p u v hpu hpv huv hmem
      omega
    have hsum_sup0_eq : ∑ K ∈ P, (sup0 K).card = 10 := by
      rw [← Finset.add_sum_erase P (fun K => (sup0 K).card) hK0P, hK0_card1]
      have h3 : ∑ K ∈ P.erase K0, (sup0 K).card = ∑ _K ∈ P.erase K0, 3 :=
        Finset.sum_congr rfl fun K hK => hother3 K hK
      rw [h3, Finset.sum_const, Finset.card_erase_of_mem hK0P, hcardP]
      simp
    have hsup_eq_K : ∀ K ∈ P, sup0 K = K := by
      intro K hK
      apply Finset.eq_of_subset_of_card_le (hsup0_sub K hK)
      by_contra hlt
      have hlt' : (sup0 K).card < K.card := not_le.mp hlt
      have hstrict := Finset.sum_lt_sum
        (fun T hT => Finset.card_le_card (hsup0_sub T hT)) ⟨K, hK, hlt'⟩
      omega
    have hK0_eq : K0 = {p} := (hsup_eq_K K0 hK0P).symm.trans hp_eq
    rw [pointPartitions, Finset.mem_biUnion]
    refine ⟨p, Finset.mem_univ p, Finset.mem_image.mpr ⟨P.erase K0, ?_, ?_⟩⟩
    · rw [mem_triPartitions_iff]
      refine ⟨?_, hdisjP.subset (fun K hK => Finset.mem_of_mem_erase hK), ?_⟩
      · intro t ht
        have htP := Finset.mem_of_mem_erase ht
        refine ⟨(hsup_eq_K t htP) ▸ hother3 t ht, ?_⟩
        rw [mem_convexHull_sub_iff, ← hq_eq, ← hsup_eq_K t htP]
        exact hsup0_q t htP
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨t, ⟨htne, htP⟩, hxt⟩ hxp
          have hpK0 : p ∈ K0 := hK0_eq ▸ Finset.mem_singleton_self p
          exact Finset.disjoint_left.mp (hdisjP hK0P htP htne.symm) hpK0 (hxp ▸ hxt)
        · intro hxp
          have hx_all : x ∈ P.biUnion id := by rw [hunionP]; exact Finset.mem_univ x
          rcases Finset.mem_biUnion.mp hx_all with ⟨t, htP, hxt⟩
          change x ∈ t at hxt
          refine ⟨t, ⟨?_, htP⟩, hxt⟩
          intro htK0
          rw [htK0, hK0_eq, Finset.mem_singleton] at hxt
          exact hxp hxt
    · rw [← hK0_eq, Finset.insert_erase hK0P]
  · right
    push Not at h1
    have hge2 : ∀ K ∈ P, 2 ≤ (sup0 K).card := fun K hK => by
      have := hsup0_ge1 K hK; have := h1 K hK; omega
    let P2 : Finset (Finset (Fin 10)) := P.filter (fun K => (sup0 K).card = 2)
    let P3 : Finset (Finset (Fin 10)) := P.filter (fun K => (sup0 K).card = 3)
    have hP_split : P = P2 ∪ P3 := by
      ext K
      simp only [P2, P3, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hK
        have := hge2 K hK; have := hsup0_le3 K hK
        by_cases hc2 : (sup0 K).card = 2
        · exact Or.inl ⟨hK, hc2⟩
        · exact Or.inr ⟨hK, by omega⟩
      · rintro (⟨hK, _⟩ | ⟨hK, _⟩) <;> exact hK
    have hP23_disj : Disjoint P2 P3 := by
      rw [Finset.disjoint_left]
      intro K hK2 hK3
      have := (Finset.mem_filter.mp hK2).2
      have := (Finset.mem_filter.mp hK3).2
      omega
    have hcard_23 : P2.card + P3.card = 4 := by
      rw [← Finset.card_union_of_disjoint hP23_disj, ← hP_split, hcardP]
    have hsum_23 : 2 * P2.card + 3 * P3.card = ∑ K ∈ P, (sup0 K).card := by
      rw [hP_split, Finset.sum_union hP23_disj]
      have h2 : ∑ K ∈ P2, (sup0 K).card = 2 * P2.card := by
        rw [Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).2, Finset.sum_const,
          smul_eq_mul, mul_comm]
      have h3 : ∑ K ∈ P3, (sup0 K).card = 3 * P3.card := by
        rw [Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).2, Finset.sum_const,
          smul_eq_mul, mul_comm]
      omega
    have hP2_ge2 : 2 ≤ P2.card := by omega
    have hP2_le2 : P2.card ≤ 2 := by
      by_contra hgt2
      have hge3 : 3 ≤ P2.card := by omega
      obtain ⟨K1, hK1⟩ := Finset.card_pos.mp (by omega : 0 < P2.card)
      obtain ⟨K2, hK2⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hK1]; omega : 0 < (P2.erase K1).card)
      obtain ⟨K3, hK3⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hK2, Finset.card_erase_of_mem hK1]; omega :
          0 < ((P2.erase K1).erase K2).card)
      have hK1P : K1 ∈ P := (Finset.mem_filter.mp hK1).1
      have hK2P : K2 ∈ P := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hK2)).1
      have hK3P : K3 ∈ P := (Finset.mem_filter.mp
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hK3))).1
      have h12 : K1 ≠ K2 := (Finset.ne_of_mem_erase hK2).symm
      have h13 : K1 ≠ K3 := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hK3)).symm
      have h23 : K2 ≠ K3 := (Finset.ne_of_mem_erase hK3).symm
      rcases Finset.card_eq_two.mp (Finset.mem_filter.mp hK1).2 with ⟨i1, j1, hij1, heq1⟩
      rcases Finset.card_eq_two.mp
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hK2)).2 with ⟨i2, j2, hij2, heq2⟩
      rcases Finset.card_eq_two.mp (Finset.mem_filter.mp
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hK3))).2 with ⟨i3, j3, hij3, heq3⟩
      have hor_of_q : ∀ (K : Finset (Fin 10)) (hKP : K ∈ P) (u v : Fin 10),
          u ≠ v → sup0 K = {u, v} → orient (a u) (a v) q = 0 := by
        intro K hKP u v huv heq
        have hqK := hsup0_q K hKP
        rw [heq] at hqK
        rcases (mem_convexHull_image_iff_exists_weights {u, v} a q).mp hqK with ⟨w, _, hw1, hsum⟩
        have hor := orient_affine_comb {u, v} w a hw1 (a u) (a v)
        rw [hsum, Finset.sum_pair huv, orient_self_13, orient_self_23] at hor
        simpa using hor
      have hor1 := hor_of_q K1 hK1P i1 j1 hij1 heq1
      have hor2 := hor_of_q K2 hK2P i2 j2 hij2 heq2
      have hor3 := hor_of_q K3 hK3P i3 j3 hij3 heq3
      have hd12 : Disjoint (sup0 K1) (sup0 K2) :=
        (hdisjP hK1P hK2P h12).mono (hsup0_sub K1 hK1P) (hsup0_sub K2 hK2P)
      have hd13 : Disjoint (sup0 K1) (sup0 K3) :=
        (hdisjP hK1P hK3P h13).mono (hsup0_sub K1 hK1P) (hsup0_sub K3 hK3P)
      have hd23 : Disjoint (sup0 K2) (sup0 K3) :=
        (hdisjP hK2P hK3P h23).mono (hsup0_sub K2 hK2P) (hsup0_sub K3 hK3P)
      have hcard6 : ({i1, j1, i2, j2, i3, j3} : Finset (Fin 10)).card = 6 := by
        have hunion6 : ({i1, j1, i2, j2, i3, j3} : Finset (Fin 10)) =
            sup0 K1 ∪ (sup0 K2 ∪ sup0 K3) := by
          rw [heq1, heq2, heq3]
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
          tauto
        rw [hunion6, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
          Finset.card_union_of_disjoint hd23, heq1, heq2, heq3,
          Finset.card_pair hij1, Finset.card_pair hij2, Finset.card_pair hij3]
      exact hgen.2 i1 j1 i2 j2 i3 j3 hcard6
        (det3_homLine_eq_zero_of_concurrent (a i1) (a j1) (a i2) (a j2) (a i3) (a j3) q
          hor1 hor2 hor3)
    have hP2_eq2 : P2.card = 2 := by omega
    have hsum_sup0_eq : ∑ K ∈ P, (sup0 K).card = 10 := by omega
    have hsup_eq_K : ∀ K ∈ P, sup0 K = K := by
      intro K hK
      apply Finset.eq_of_subset_of_card_le (hsup0_sub K hK)
      by_contra hlt
      have hlt' : (sup0 K).card < K.card := not_le.mp hlt
      have hstrict := Finset.sum_lt_sum
        (fun T hT => Finset.card_le_card (hsup0_sub T hT)) ⟨K, hK, hlt'⟩
      omega
    have hP2_eq_card2 : P2 = P.filter (fun K => K.card = 2) := by
      ext K
      simp only [P2, Finset.mem_filter]
      constructor
      · rintro ⟨hKP, hc⟩; exact ⟨hKP, hsup_eq_K K hKP ▸ hc⟩
      · rintro ⟨hKP, hc⟩; exact ⟨hKP, (hsup_eq_K K hKP).symm ▸ hc⟩
    have hP3_eq_card3 : P3 = P.filter (fun K => K.card = 3) := by
      ext K
      simp only [P3, Finset.mem_filter]
      constructor
      · rintro ⟨hKP, hc⟩; exact ⟨hKP, hsup_eq_K K hKP ▸ hc⟩
      · rintro ⟨hKP, hc⟩; exact ⟨hKP, (hsup_eq_K K hKP).symm ▸ hc⟩
    rw [hP2_eq_card2] at hP2_eq2 hP_split hP23_disj
    rw [hP3_eq_card3] at hP_split hP23_disj
    set Q2 : Finset (Finset (Fin 10)) := P.filter (fun K => K.card = 2)
    set Q3 : Finset (Finset (Fin 10)) := P.filter (fun K => K.card = 3)
    clear hP2_eq_card2 hP3_eq_card3 hcard_23 P2 P3 sup0 hsup0_sub hsup0_ge1 hsup0_le3 hsup0_q
      hsum_sup0_le h1 hge2 hsum_23 hP2_ge2 hP2_le2 hsum_sup0_eq hsup_eq_K sup hsup_sub hsup_ge1
      hsup_le3 hsup_q
    rcases Finset.card_eq_two.mp hP2_eq2 with ⟨e1, e2, he12, hP2_eq⟩
    have he1_mem : e1 ∈ Q2 := hP2_eq ▸ by simp
    have he2_mem : e2 ∈ Q2 := hP2_eq ▸ by simp
    have he1P : e1 ∈ P := (Finset.mem_filter.mp he1_mem).1
    have he2P : e2 ∈ P := (Finset.mem_filter.mp he2_mem).1
    have he1_card : e1.card = 2 := (Finset.mem_filter.mp he1_mem).2
    have he2_card : e2.card = 2 := (Finset.mem_filter.mp he2_mem).2
    rcases Finset.card_eq_two.mp he1_card with ⟨i, j, hij, he1_eq⟩
    rcases Finset.card_eq_two.mp he2_card with ⟨k, l, hkl, he2_eq⟩
    have hdisj12 : Disjoint e1 e2 := hdisjP he1P he2P he12
    have hcard4 : ({i, j, k, l} : Finset (Fin 10)).card = 4 := by
      have hun4 : ({i, j, k, l} : Finset (Fin 10)) = e1 ∪ e2 := by
        rw [he1_eq, he2_eq]; ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro ((rfl | rfl) | (rfl | rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
      rw [hun4, Finset.card_union_of_disjoint hdisj12, he1_card, he2_card]
    have hik : i ≠ k := fun h => Finset.disjoint_left.mp hdisj12
      (by rw [he1_eq]; exact Finset.mem_insert_self i {j}) (by rw [he2_eq, h]; simp)
    have hil : i ≠ l := fun h => Finset.disjoint_left.mp hdisj12
      (by rw [he1_eq]; exact Finset.mem_insert_self i {j}) (by rw [he2_eq, h]; simp)
    have hjk : j ≠ k := fun h => Finset.disjoint_left.mp hdisj12
      (by rw [he1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) (by rw [he2_eq, h]; simp)
    have hjl : j ≠ l := fun h => Finset.disjoint_left.mp hdisj12
      (by rw [he1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) (by rw [he2_eq, h]; simp)
    have hqe1 : q ∈ convexHull ℝ ({a i, a j} : Set Pt) := by
      have h := hqP e1 he1P
      rw [he1_eq] at h
      have himg : a '' (({i, j} : Finset (Fin 10)) : Set (Fin 10)) = {a i, a j} := by
        ext z; simp
      rwa [himg] at h
    have hqe2 : q ∈ convexHull ℝ ({a k, a l} : Set Pt) := by
      have h := hqP e2 he2P
      rw [he2_eq] at h
      have himg : a '' (({k, l} : Finset (Fin 10)) : Set (Fin 10)) = {a k, a l} := by
        ext z; simp
      rwa [himg] at h
    rcases segCross_of_mem_convexHull (hgen.1 i j k hij hik hjk) (hgen.1 i j l hij hil hjl)
      (hgen.1 k l i hkl hik.symm hil.symm) (hgen.1 k l j hkl hjk.symm hjl.symm)
      hqe1 hqe2 with ⟨hcross, hq_eq⟩
    have hP2_is : IsProperCrossing a Q2 := ⟨hP2_eq2, i, j, k, l, hcard4,
      by rw [hP2_eq, he1_eq, he2_eq], hcross⟩
    have hq_cross : q = crossingPt a Q2 := by
      rw [hq_eq, crossingPt_eq hcard4 (by rw [hP2_eq, he1_eq, he2_eq]) hcross]
    rw [crossingPartitions, Finset.mem_biUnion]
    refine ⟨Q2, mem_properCrossings_iff.mpr hP2_is, Finset.mem_image.mpr ⟨Q3, ?_, hP_split.symm⟩⟩
    rw [mem_triPartitions_iff]
    refine ⟨?_, hdisjP.subset (fun K hK => (Finset.mem_filter.mp hK).1), ?_⟩
    · intro t ht
      have htF := Finset.mem_filter.mp ht
      refine ⟨htF.2, ?_⟩
      rw [mem_convexHull_sub_iff, ← hq_cross]
      exact hqP t htF.1
    · ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, htP3, hxt⟩ ⟨e, heP2, hxe⟩
        have hne : t ≠ e := fun h =>
          Finset.disjoint_left.mp hP23_disj heP2 (h ▸ htP3)
        exact Finset.disjoint_left.mp
          (hdisjP (Finset.mem_filter.mp htP3).1 (Finset.mem_filter.mp heP2).1 hne) hxt hxe
      · intro hnot
        have hx_all : x ∈ P.biUnion id := by rw [hunionP]; exact Finset.mem_univ x
        rcases Finset.mem_biUnion.mp hx_all with ⟨t, htP, hxt⟩
        have ht_split : t ∈ Q2 ∨ t ∈ Q3 := by
          rw [hP_split, Finset.mem_union] at htP; exact htP
        rcases ht_split with ht2 | ht3
        · exact (hnot ⟨t, ht2, hxt⟩).elim
        · exact ⟨t, ht3, hxt⟩

private theorem pointPartitions_subset (a : Fin 10 → Pt) :
    pointPartitions a ⊆ tverbergPartitions 4 a := by
  intro P hpt
  rw [mem_tverbergPartitions_iff]
  rw [pointPartitions, Finset.mem_biUnion] at hpt
  rcases hpt with ⟨p, _, hmem⟩
  rcases Finset.mem_image.mp hmem with ⟨T, hT, rfl⟩
  rcases mem_triPartitions_iff.mp hT with ⟨hT1, hTdisj, hTunion⟩
  have hTcard : T.card = 3 := by
    have hb := Finset.card_biUnion hTdisj
    rw [hTunion, Finset.card_erase_of_mem (Finset.mem_univ p)] at hb
    have hsum : ∑ t ∈ T, t.card = 9 := by simpa using hb.symm
    have h3 : ∑ t ∈ T, t.card = 3 * T.card := by
      rw [Finset.sum_congr rfl fun t ht => (hT1 t ht).1, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hp_not_T : ({p} : Finset (Fin 10)) ∉ T := by
    intro hmem
    have := (hT1 {p} hmem).1
    simp at this
  have hdisj_p : ∀ t ∈ T, Disjoint ({p} : Finset (Fin 10)) t := by
    intro t ht
    rw [Finset.disjoint_singleton_left]
    intro hpt'
    have : p ∈ Finset.univ.erase p := hTunion ▸ Finset.mem_biUnion.mpr ⟨t, ht, hpt'⟩
    simp at this
  refine ⟨⟨?_, ?_, ?_, ?_⟩, a p, ?_⟩
  · rw [Finset.card_insert_of_notMem hp_not_T, hTcard]
  · intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hST
    · exact Finset.singleton_nonempty p
    · exact Finset.card_pos.mp (by rw [(hT1 S hST).1]; decide)
  · intro S1 hS1 S2 hS2 hne
    rcases Finset.mem_insert.mp hS1 with rfl | h1 <;>
    rcases Finset.mem_insert.mp hS2 with rfl | h2
    · exact (hne rfl).elim
    · exact hdisj_p S2 h2
    · exact (hdisj_p S1 h1).symm
    · exact hTdisj h1 h2 hne
  · rw [Finset.biUnion_insert, id_eq, hTunion]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ,
      and_true, iff_true]
    exact em (x = p)
  · intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hST
    · exact subset_convexHull ℝ _ (by simp)
    · exact (mem_convexHull_sub_iff S a (a p)).mp (hT1 S hST).2

private theorem properCrossing_edge_props {a : Fin 10 → Pt} {X : Finset (Finset (Fin 10))}
    (hX : IsProperCrossing a X) :
    (∀ e ∈ X, e.card = 2) ∧ (X : Set (Finset (Fin 10))).PairwiseDisjoint id ∧
      (X.biUnion id).card = 4 := by
  rcases hX with ⟨_, i, j, k, l, hcard4, hXeq, _⟩
  have hne_ij : i ≠ j := by
    intro h; subst h
    have hle : ({i, i, k, l} : Finset (Fin 10)).card ≤ 3 := by
      have : ({i, i, k, l} : Finset (Fin 10)) = {i, k, l} := by ext x; simp
      rw [this]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  have hne_kl : k ≠ l := by
    intro h; subst h
    have hle : ({i, j, k, k} : Finset (Fin 10)).card ≤ 3 := by
      have : ({i, j, k, k} : Finset (Fin 10)) = {i, j, k} := by ext x; simp
      rw [this]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  have hd_ijkl : Disjoint ({i, j} : Finset (Fin 10)) {k, l} := by
    by_contra hnot
    rw [Finset.not_disjoint_iff] at hnot
    rcases hnot with ⟨x, hx1, hx2⟩
    have hlt : (({i, j} : Finset (Fin 10)) ∪ {k, l}).card < 4 := by
      have hle := Finset.card_union_add_card_inter ({i, j} : Finset (Fin 10)) {k, l}
      have hpos : 0 < (({i, j} : Finset (Fin 10)) ∩ {k, l}).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
      rw [Finset.card_pair hne_ij, Finset.card_pair hne_kl] at hle
      omega
    have heq4 : ({i, j} : Finset (Fin 10)) ∪ {k, l} = {i, j, k, l} := by
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((h | h) | (h | h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    rw [heq4, hcard4] at hlt
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [hXeq] at he
    rcases Finset.mem_insert.mp he with rfl | he2
    · exact Finset.card_pair hne_ij
    · rw [Finset.mem_singleton.mp he2]; exact Finset.card_pair hne_kl
  · intro S1 hS1 S2 hS2 hne
    rw [Finset.mem_coe, hXeq] at hS1 hS2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS1 hS2
    rcases hS1 with rfl | rfl <;> rcases hS2 with rfl | rfl
    · exact (hne rfl).elim
    · exact hd_ijkl
    · exact hd_ijkl.symm
    · exact (hne rfl).elim
  · have heq4 : X.biUnion id = {i, j, k, l} := by
      rw [hXeq]; ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨e, rfl | rfl, hxe⟩
        · rcases Finset.mem_insert.mp hxe with rfl | hxj
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Finset.mem_singleton.mp hxj))
        · rcases Finset.mem_insert.mp hxe with rfl | hxl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hxl)))
      · rintro (hx | hx | hx | hx)
        · exact ⟨{i, j}, Or.inl rfl, by simp [hx]⟩
        · exact ⟨{i, j}, Or.inl rfl, by simp [hx]⟩
        · exact ⟨{k, l}, Or.inr rfl, by simp [hx]⟩
        · exact ⟨{k, l}, Or.inr rfl, by simp [hx]⟩
    rw [heq4, hcard4]

private theorem crossingPartitions_subset (a : Fin 10 → Pt) :
    crossingPartitions a ⊆ tverbergPartitions 4 a := by
  intro P hcr
  rw [mem_tverbergPartitions_iff]
  rw [crossingPartitions, Finset.mem_biUnion] at hcr
  rcases hcr with ⟨X, hX_mem, hmem⟩
  have hX := mem_properCrossings_iff.mp hX_mem
  rcases properCrossing_edge_props hX with ⟨hX_elems_card, hX_pw_disj, hX_bi_card⟩
  rcases hX with ⟨hXcard, i, j, k, l, hcard4, hXeq, hseg⟩
  rcases Finset.mem_image.mp hmem with ⟨T, hT, rfl⟩
  rcases mem_triPartitions_iff.mp hT with ⟨hT1, hTdisj, hTunion⟩
  have hTcard : T.card = 2 := by
    have hb := Finset.card_biUnion hTdisj
    rw [hTunion, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      hX_bi_card] at hb
    have hsum : ∑ t ∈ T, t.card = 6 := by simpa using hb.symm
    have h3 : ∑ t ∈ T, t.card = 3 * T.card := by
      rw [Finset.sum_congr rfl fun t ht => (hT1 t ht).1, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hXT_disj : Disjoint X T := by
    rw [Finset.disjoint_left]
    intro S hSX hST
    have := hX_elems_card S hSX
    have := (hT1 S hST).1
    omega
  have hdisj_XT_elem : ∀ e ∈ X, ∀ t ∈ T, Disjoint e t := by
    intro e he t ht
    rw [Finset.disjoint_left]
    intro x hxe hxt
    have hxT : x ∈ Finset.univ \ X.biUnion id :=
      hTunion ▸ Finset.mem_biUnion.mpr ⟨t, ht, hxt⟩
    exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_biUnion.mpr ⟨e, he, hxe⟩)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, crossingPt a X, ?_⟩
  · rw [Finset.card_union_of_disjoint hXT_disj, hXcard, hTcard]
  · intro S hS
    rcases Finset.mem_union.mp hS with hSX | hST
    · exact Finset.card_pos.mp (by rw [hX_elems_card S hSX]; decide)
    · exact Finset.card_pos.mp (by rw [(hT1 S hST).1]; decide)
  · intro S1 hS1 S2 hS2 hne
    rcases Finset.mem_union.mp hS1 with h1X | h1T <;>
    rcases Finset.mem_union.mp hS2 with h2X | h2T
    · exact hX_pw_disj h1X h2X hne
    · exact hdisj_XT_elem S1 h1X S2 h2T
    · exact (hdisj_XT_elem S2 h2X S1 h1T).symm
    · exact hTdisj h1T h2T hne
  · rw [Finset.union_biUnion, hTunion, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  · intro S hS
    rcases Finset.mem_union.mp hS with hSX | hST
    · rw [crossingPt_eq hcard4 hXeq hseg]
      rw [hXeq] at hSX
      rcases Finset.mem_insert.mp hSX with rfl | hS2
      · have himg : a '' (({i, j} : Finset (Fin 10)) : Set (Fin 10)) = {a i, a j} := by
          ext z; simp
        rw [himg]; exact crossPt_mem_convexHull_left hseg
      · rw [Finset.mem_singleton.mp hS2]
        have himg : a '' (({k, l} : Finset (Fin 10)) : Set (Fin 10)) = {a k, a l} := by
          ext z; simp
        rw [himg]; exact crossPt_mem_convexHull_right hseg
    · exact (mem_convexHull_sub_iff S a (crossingPt a X)).mp (hT1 S hST).2

private theorem disjoint_point_crossing_partitions (a : Fin 10 → Pt) :
    Disjoint (pointPartitions a) (crossingPartitions a) := by
  rw [Finset.disjoint_left]
  intro P hP1 hP2
  rw [pointPartitions, Finset.mem_biUnion] at hP1
  rcases hP1 with ⟨p, _, hm1⟩
  rcases Finset.mem_image.mp hm1 with ⟨T1, _, rfl⟩
  rw [crossingPartitions, Finset.mem_biUnion] at hP2
  rcases hP2 with ⟨X, hX_mem, hm2⟩
  rcases Finset.mem_image.mp hm2 with ⟨T2, hT2, heq⟩
  have hp_mem : ({p} : Finset (Fin 10)) ∈ X ∪ T2 := heq ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_union.mp hp_mem with hpX | hpT2
  · have h2 := (properCrossing_edge_props (mem_properCrossings_iff.mp hX_mem)).1 {p} hpX
    simp at h2
  · have h3 := ((mem_triPartitions_iff.mp hT2).1 {p} hpT2).1
    simp at h3

private theorem card_pointPartitions (a : Fin 10 → Pt) :
    (pointPartitions a).card =
      ∑ p : Fin 10, triPartCount (fun i => a i - a p) (Finset.univ.erase p) := by
  rw [pointPartitions, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_image_of_injOn]
    · rfl
    · intro T1 hT1 T2 hT2 heq
      have hnot1 : ({p} : Finset (Fin 10)) ∉ T1 := fun h => by
        have := ((mem_triPartitions_iff.mp hT1).1 {p} h).1; simp at this
      have hnot2 : ({p} : Finset (Fin 10)) ∉ T2 := fun h => by
        have := ((mem_triPartitions_iff.mp hT2).1 {p} h).1; simp at this
      have her := congrArg (fun X => X.erase ({p} : Finset (Fin 10))) heq
      simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using her
  · intro p1 _ p2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    rcases Finset.mem_image.mp hP1 with ⟨T1, hT1, rfl⟩
    rcases Finset.mem_image.mp hP2 with ⟨T2, _, heq⟩
    have hm : ({p2} : Finset (Fin 10)) ∈ insert ({p1} : Finset (Fin 10)) T1 :=
      heq ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hm with h12 | hmemT1
    · exact hne (Finset.singleton_injective h12).symm
    · have := ((mem_triPartitions_iff.mp hT1).1 {p2} hmemT1).1
      simp at this

private theorem card_crossingPartitions (a : Fin 10 → Pt) :
    (crossingPartitions a).card =
      ∑ X ∈ properCrossings a,
        triPartCount (fun i => a i - crossingPt a X) (Finset.univ \ X.biUnion id) := by
  have hX_size2 : ∀ X ∈ properCrossings a, ∀ e ∈ X, e.card = 2 := fun X hX =>
    (properCrossing_edge_props (mem_properCrossings_iff.mp hX)).1
  rw [crossingPartitions, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun X hX => ?_
    rw [Finset.card_image_of_injOn]
    · rfl
    · intro T1 hT1 T2 hT2 heq
      have hd1 : Disjoint X T1 := by
        rw [Finset.disjoint_left]
        intro S hSX hST
        have := hX_size2 X hX S hSX
        have := ((mem_triPartitions_iff.mp hT1).1 S hST).1
        omega
      have hd2 : Disjoint X T2 := by
        rw [Finset.disjoint_left]
        intro S hSX hST
        have := hX_size2 X hX S hSX
        have := ((mem_triPartitions_iff.mp hT2).1 S hST).1
        omega
      have hs := congrArg (fun Y => Y \ X) heq
      simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using hs
  · intro X1 hX1 X2 hX2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    rcases Finset.mem_image.mp hP1 with ⟨T1, hT1, rfl⟩
    rcases Finset.mem_image.mp hP2 with ⟨T2, hT2, heq⟩
    have hX1_eq : X1 = (X1 ∪ T1).filter (fun S => S.card = 2) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro hS; exact ⟨Or.inl hS, hX_size2 X1 hX1 S hS⟩
      · rintro ⟨hS1 | hST1, hc2⟩
        · exact hS1
        · have := ((mem_triPartitions_iff.mp hT1).1 S hST1).1; omega
    have hX2_eq : X2 = (X2 ∪ T2).filter (fun S => S.card = 2) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro hS; exact ⟨Or.inl hS, hX_size2 X2 hX2 S hS⟩
      · rintro ⟨hS2 | hST2, hc2⟩
        · exact hS2
        · have := ((mem_triPartitions_iff.mp hT2).1 S hST2).1; omega
    exact hne (by rw [hX1_eq, hX2_eq, heq])

/-- **Section 2.1 Classification Theorem**: For every generic 10-point configuration `a`,
`tverbergPartitions 4 a` is the disjoint union of `pointPartitions a` and `crossingPartitions a`,
yielding Eq. (2.1):
`tverbergCount 4 a = ∑_p triPartCount(p) + ∑_X triPartCount(X)`. -/
theorem generic_tverbergCount_eq_sum_triPartCount {a : Fin 10 → Pt} (hgen : IsGeneric a) :
    tverbergCount 4 a =
      (∑ p : Fin 10, triPartCount (fun i => a i - a p) (Finset.univ.erase p)) +
      (∑ X ∈ properCrossings a,
        triPartCount (fun i => a i - crossingPt a X) (Finset.univ \ X.biUnion id)) := by
  have hpart_eq : tverbergPartitions 4 a = pointPartitions a ∪ crossingPartitions a :=
    Finset.Subset.antisymm (tverbergPartitions_subset_union hgen)
      (Finset.union_subset (pointPartitions_subset a) (crossingPartitions_subset a))
  rw [tverbergCount, hpart_eq,
    Finset.card_union_of_disjoint (disjoint_point_crossing_partitions a),
    card_pointPartitions a, card_crossingPartitions a]

end SierksmaTv42
