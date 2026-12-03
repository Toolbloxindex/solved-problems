import OMAStatements.S_mo_215848

-- The diamond witness is recorded in @advancedsuperintelligence's problem note.

namespace OMA.Mo215848

open S_mo_215848 MeasureTheory
open scoped ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

def p2 (a b : ℝ) : Plane := WithLp.toLp 2 ![a, b]
def p3 (a b c : ℝ) : Space := WithLp.toLp 2 ![a, b, c]

@[simp] theorem p2_zero (a b : ℝ) : p2 a b 0 = a := rfl
@[simp] theorem p2_one (a b : ℝ) : p2 a b 1 = b := rfl
@[simp] theorem p3_zero (a b c : ℝ) : p3 a b c 0 = a := rfl
@[simp] theorem p3_one (a b c : ℝ) : p3 a b c 1 = b := rfl
@[simp] theorem p3_two (a b c : ℝ) : p3 a b c 2 = c := rfl

theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

theorem space_ext {p q : Space} (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (h2 : p 2 = q 2) : p = q := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

@[simp] theorem p2_origin : p2 0 0 = 0 := plane_ext rfl rfl
@[simp] theorem p3_origin : p3 0 0 0 = 0 := space_ext rfl rfl rfl

@[simp] theorem lift_coords (p : Plane) (h : ℝ) : lift p h = p3 (p 0) (p 1) h := rfl

noncomputable def vertices : Fin 4 → Plane :=
  ![p2 1 0, p2 0 2, p2 (-1) 0, p2 0 (-2)]

def heights : Fin 4 → ℝ := ![0, 4, 0, 4]

noncomputable def lifted (i : Fin 4) : Space := lift (vertices i) (heights i)

theorem rotate_table (i : Fin 4) : finRotate 4 i = ![(1 : Fin 4), 2, 3, 0] i := by
  fin_cases i <;> decide

theorem vertices_convex : IsConvexPolygon 4 vertices := by
  intro i j hji hjnext
  rw [rotate_table] at hjnext ⊢
  fin_cases i <;> fin_cases j <;>
    norm_num [vertices, orient, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at *
  all_goals exact hjnext rfl

theorem origin_interior : (0 : Plane) ∈ interior (convexHull ℝ (Set.range vertices)) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro p hp
  have hn : ‖p‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hp
  have h0 : |p 0| ≤ ‖p‖ := PiLp.norm_apply_le p 0
  have h1 : |p 1| ≤ ‖p‖ := PiLp.norm_apply_le p 1
  let w : Fin 4 → ℝ := ![1/4 + p 0/2, 1/4 + p 1/4, 1/4 - p 0/2, 1/4 - p 1/4]
  have hw (i : Fin 4) : 0 ≤ w i := by
    fin_cases i <;>
      simp [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three] <;>
      linarith [le_abs_self (p 0), neg_abs_le (p 0), le_abs_self (p 1), neg_abs_le (p 1)]
  have hs : ∑ i, w i = 1 := by
    simp [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    ring
  have hsum : (∑ i, w i • vertices i) = p := by
    apply plane_ext <;>
      simp [Fin.sum_univ_four, w, vertices, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, PiLp.add_apply, PiLp.smul_apply] <;> ring
  rw [← hsum]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hs
    (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)

theorem lifted_noncoplanar : ¬ Coplanar ℝ (Set.range lifted) := by
  have hind : AffineIndependent ℝ lifted := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hv i
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : Space)] at hv
    have h0 := congrArg (fun p : Space => p 0) hv
    have h1 := congrArg (fun p : Space => p 1) hv
    have h2 := congrArg (fun p : Space => p 2) hv
    simp [Finset.weightedVSubOfPoint, Fin.sum_univ_four, lifted, heights, vertices,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      PiLp.add_apply, PiLp.smul_apply] at h0 h1 h2
    rw [Fin.sum_univ_four] at hw
    have hw0 : w 0 = 0 := by linarith
    have hw1 : w 1 = 0 := by linarith
    have hw2 : w 2 = 0 := by linarith
    have hw3 : w 3 = 0 := by linarith
    fin_cases i
    · exact hw0
    · exact hw1
    · exact hw2
    · exact hw3
  rw [coplanar_iff_finrank_le_two, hind.finrank_vectorSpan (n := 3) (by decide)]
  decide

theorem dist_coords (a b c x y z : ℝ) :
    dist (p3 a b c) (p3 x y z) = √((a-x)^2 + (b-y)^2 + (c-z)^2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_succ, Real.dist_eq, sq_abs, add_assoc,
    p3, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ]

theorem inner_coords (a b c x y z : ℝ) :
    inner ℝ (p3 a b c) (p3 x y z) = a*x + b*y + c*z := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ,
    p3, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ]
  ring

theorem support_bound (a b c x y z : ℝ) (hw : x^2 + y^2 + z^2 = 1) :
    a*x + b*y + c*z ≤ √(a^2 + b^2 + c^2) := by
  have h := real_inner_le_norm (p3 a b c) (p3 x y z)
  rw [inner_coords, ← dist_zero_right (p3 a b c), ← dist_zero_right (p3 x y z),
    ← p3_origin, dist_coords, dist_coords] at h
  simpa [hw] using h

theorem distance_sum (a b c : ℝ) :
    ∑ i, dist (p3 a b c) (lifted i) =
      √((a-1)^2 + b^2 + c^2) + √(a^2 + (b-2)^2 + (c-4)^2) +
      √((a+1)^2 + b^2 + c^2) + √(a^2 + (b+2)^2 + (c-4)^2) := by
  simp [Fin.sum_univ_four, lifted, heights, vertices, dist_coords, sub_neg_eq_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]

theorem distance_sum_lower (a b c : ℝ) : 10 ≤ ∑ i, dist (p3 a b c) (lifted i) := by
  rw [distance_sum]
  have h0 := support_bound (a-1) b c (-3/5) 0 (4/5) (by norm_num)
  have h1 := support_bound a (b-2) (c-4) 0 (-3/5) (-4/5) (by norm_num)
  have h2 := support_bound (a+1) b c (3/5) 0 (4/5) (by norm_num)
  have h3 := support_bound a (b+2) (c-4) 0 (3/5) (-4/5) (by norm_num)
  linarith

theorem median_distance_sum : ∑ i, dist (p3 0 0 (4/3)) (lifted i) = 10 := by
  rw [distance_sum]
  have ha : √(1 + (4/3 : ℝ)^2) = 5/3 := by
    rw [show (1 + (4/3 : ℝ)^2) = (5/3)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb : √(4 + (4/3 - 4 : ℝ)^2) = 10/3 := by
    rw [show (4 + (4/3 - 4 : ℝ)^2) = (10/3)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num at ha hb ⊢

theorem median_height : IsGeometricMedian lifted (lift 0 (4/3)) := by
  intro q
  have hq : q = p3 (q 0) (q 1) (q 2) := space_ext rfl rfl rfl
  change ∑ i, dist (p3 0 0 (4/3)) (lifted i) ≤ _
  rw [median_distance_sum, hq]
  exact distance_sum_lower _ _ _

theorem area_height_not_median : ¬ IsGeometricMedian lifted (lift 0 (4/5)) := by
  intro h
  have hcomp := h (lift 0 (4/3))
  change ∑ i, dist (p3 0 0 (4/5)) (lifted i) ≤
    ∑ i, dist (p3 0 0 (4/3)) (lifted i) at hcomp
  rw [median_distance_sum, distance_sum] at hcomp
  have hc : 5/4 < √(1 + (4/5 : ℝ)^2) := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have hd : 15/4 < √(4 + (4/5 - 4 : ℝ)^2) := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  norm_num at hc hd hcomp
  linarith

-- Each panel is an affine image of the same reference triangle.
noncomputable def panelLinear (a b c d : ℝ) : Plane →ₗ[ℝ] Space where
  toFun p := p3 (a * p 0) (b * p 1) (c * p 0 + d * p 1)
  map_add' p q := by
    apply space_ext <;>
      simp [PiLp.add_apply] <;> ring
  map_smul' t p := by
    apply space_ext <;>
      simp [PiLp.smul_apply] <;> ring

noncomputable def panel (h a b c d : ℝ) : Plane →ᵃ[ℝ] Space where
  toFun p := panelLinear a b c d p + p3 0 0 h
  linear := panelLinear a b c d
  map_vadd' p q := by
    change panelLinear a b c d (q + p) + p3 0 0 h =
      panelLinear a b c d q + (panelLinear a b c d p + p3 0 0 h)
    rw [map_add, add_assoc]

theorem panel_coords (h a b c d : ℝ) (p : Plane) :
    panel h a b c d p = p3 (a * p 0) (b * p 1) (c * p 0 + d * p 1 + h) := by
  apply space_ext <;> simp [panel, panelLinear, PiLp.add_apply]

theorem panel_image_measure (h a b c d : ℝ) (s : Set Plane) :
    μHE[2] (panel h a b c d '' s) =
      ENNReal.ofReal (panelLinear a b c d).normDet * volume s := by
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  change μHE[2] ((fun p => panelLinear a b c d p + p3 0 0 h) '' s) = _
  have himage :
      (fun p : Plane => panelLinear a b c d p + p3 0 0 h) '' s =
        (fun z : Space => z + p3 0 0 h) '' (panelLinear a b c d '' s) := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
  rw [himage, (isometry_add_right (p3 0 0 h)).euclideanHausdorffMeasure_image]
  simpa only [hdim] using
    (panelLinear a b c d).euclideanHausdorffMeasure_image_eq_normDet_mul_volume s

theorem panel_det_sq (a b c d : ℝ) :
    (panelLinear a b c d).normDet ^ 2 = a^2*b^2 + a^2*d^2 + b^2*c^2 := by
  have e0 : EuclideanSpace.basisFun (Fin 2) ℝ 0 = p2 1 0 := by
    rw [EuclideanSpace.basisFun_apply]
    apply plane_ext <;> norm_num [PiLp.single_apply]
  have e1 : EuclideanSpace.basisFun (Fin 2) ℝ 1 = p2 0 1 := by
    rw [EuclideanSpace.basisFun_apply]
    apply plane_ext <;> norm_num [PiLp.single_apply]
  have col0 : panelLinear a b c d (p2 1 0) = p3 a 0 c := by
    apply space_ext <;> simp [panelLinear]
  have col1 : panelLinear a b c d (p2 0 1) = p3 0 b d := by
    apply space_ext <;> simp [panelLinear]
  have h := (panelLinear a b c d).normDet_sq_eq_det_gram
    (EuclideanSpace.basisFun (Fin 2) ℝ)
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.gram_apply, e0, e1, col0, col1, inner_coords] at h
  change (panelLinear a b c d).normDet ^ 2 = _ at h
  rw [h]
  ring

def referenceTriangle : Set Plane := convexHull ℝ {0, p2 1 0, p2 0 1}

def coordinate (i : Fin 2) : Plane →ₗ[ℝ] ℝ where
  toFun p := p i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reference_nonneg {p : Plane} (hp : p ∈ referenceTriangle) (i : Fin 2) : 0 ≤ p i := by
  have hsub : referenceTriangle ⊆ coordinate i ⁻¹' Set.Ici 0 := by
    apply convexHull_min _ ((convex_Ici (0 : ℝ)).linear_preimage (coordinate i))
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl <;> fin_cases i <;>
      first | exact (show (0 : ℝ) ≤ 0 by norm_num) | exact (show (0 : ℝ) ≤ 1 by norm_num)
  exact hsub hp

def xSign : Fin 4 → ℝ := ![1, -1, -1, 1]
def ySign : Fin 4 → ℝ := ![1, 1, -1, -1]

theorem xSign_sq (i : Fin 4) : (xSign i)^2 = 1 := by
  fin_cases i <;> norm_num [xSign, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]

theorem ySign_sq (i : Fin 4) : (ySign i)^2 = 1 := by
  fin_cases i <;> norm_num [ySign, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]

theorem opposite_sign (i j : Fin 4) (hij : i ≠ j) :
    xSign i = -xSign j ∨ ySign i = -ySign j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [xSign, ySign, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at *

noncomputable def fanPanel (h : ℝ) (i : Fin 4) : Plane →ᵃ[ℝ] Space :=
  panel h (xSign i) (2 * ySign i) (-h) (4 - h)

theorem fanPanel_image (h : ℝ) (i : Fin 4) :
    fanPanel h i '' referenceTriangle =
      convexHull ℝ {lift (0 : Plane) h, lifted i, lifted (finRotate 4 i)} := by
  rw [referenceTriangle, AffineMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton, rotate_table]
  have center : fanPanel h i 0 = p3 0 0 h := by simp [fanPanel, panel_coords]
  have xvertex : fanPanel h i (p2 1 0) = p3 (xSign i) 0 0 := by
    simp [fanPanel, panel_coords]
  have yvertex : fanPanel h i (p2 0 1) = p3 0 (2 * ySign i) 4 := by
    simp [fanPanel, panel_coords]
  rw [center, xvertex, yvertex]
  congr 1
  fin_cases i <;>
    norm_num [lifted, heights, vertices, xSign, ySign, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    rw [Set.pair_comm]

theorem fanPanel_measurable (h : ℝ) (i : Fin 4) :
    MeasurableSet (fanPanel h i '' referenceTriangle) := by
  rw [fanPanel_image]
  exact ((Set.finite_singleton _).insert _ |>.insert _ |>.isCompact_convexHull ℝ).isClosed.measurableSet

-- Deleting either column gives a panel whose two-dimensional measure is zero.
theorem panel_zero_x_null (h b d : ℝ) :
    μHE[2] (panel h 0 b 0 d '' (Set.univ : Set Plane)) = 0 := by
  rw [panel_image_measure]
  have hs := panel_det_sq 0 b 0 d
  simp at hs
  have hz : (panelLinear 0 b 0 d).normDet = 0 := by nlinarith
  simp [hz]

theorem panel_zero_y_null (h a c : ℝ) :
    μHE[2] (panel h a 0 c 0 '' (Set.univ : Set Plane)) = 0 := by
  rw [panel_image_measure]
  have hs := panel_det_sq a 0 c 0
  simp at hs
  have hz : (panelLinear a 0 c 0).normDet = 0 := by nlinarith
  simp [hz]

theorem both_zero_of_scaled_opposite {s t a b : ℝ} (hs : s^2 = 1) (hst : s = -t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : s*a = t*b) : a = 0 := by
  have hs' : s ≠ 0 := by
    intro hz
    simp [hz] at hs
  have hh : s * (a + b) = 0 := by
    have ht : t = -s := by linarith
    rw [ht] at he
    linear_combination he
  have hsum : a + b = 0 := (mul_eq_zero.mp hh).resolve_left hs'
  linarith

theorem fanPanels_aeDisjoint (h : ℝ) :
    Pairwise (Function.onFun (AEDisjoint (μHE[2])) (fun i => fanPanel h i '' referenceTriangle)) := by
  intro i j hij
  change μHE[2] ((fanPanel h i '' referenceTriangle) ∩
    (fanPanel h j '' referenceTriangle)) = 0
  rcases opposite_sign i j hij with hx | hy
  · apply measure_mono_null _ (panel_zero_x_null h (2 * ySign i) (4 - h))
    rintro z ⟨⟨p, hp, hpz⟩, ⟨q, hq, hqz⟩⟩
    have he := congrArg (fun z : Space => z 0) (hpz.trans hqz.symm)
    simp only [fanPanel, panel_coords, p3_zero] at he
    have hzero := both_zero_of_scaled_opposite (xSign_sq i) hx
      (reference_nonneg hp 0) (reference_nonneg hq 0) he
    exact ⟨p, Set.mem_univ _, by simpa [fanPanel, panel_coords, hzero] using hpz⟩
  · apply measure_mono_null _ (panel_zero_y_null h (xSign i) (-h))
    rintro z ⟨⟨p, hp, hpz⟩, ⟨q, hq, hqz⟩⟩
    have he := congrArg (fun z : Space => z 1) (hpz.trans hqz.symm)
    simp only [fanPanel, panel_coords, p3_one] at he
    have he' : ySign i * p 1 = ySign j * q 1 := by linear_combination he / 2
    have hzero := both_zero_of_scaled_opposite (ySign_sq i) hy
      (reference_nonneg hp 1) (reference_nonneg hq 1) he'
    exact ⟨p, Set.mem_univ _, by simpa [fanPanel, panel_coords, hzero] using hpz⟩

theorem fanPanel_det (h : ℝ) (i : Fin 4) :
    (panelLinear (xSign i) (2 * ySign i) (-h) (4-h)).normDet =
      √(4 + (4-h)^2 + 4*h^2) := by
  have hs := panel_det_sq (xSign i) (2 * ySign i) (-h) (4-h)
  rw [mul_pow, xSign_sq, ySign_sq, neg_sq] at hs
  have hnonneg : 0 ≤ (panelLinear (xSign i) (2 * ySign i) (-h) (4-h)).normDet :=
    LinearMap.normDet_nonneg _
  rw [← Real.sqrt_sq hnonneg, hs]
  congr 1
  ring

theorem area_formula (h : ℝ) :
    fanArea 4 vertices heights 0 h =
      ∑ _i : Fin 4, ENNReal.ofReal (√(4 + (4-h)^2 + 4*h^2)) * volume referenceTriangle := by
  have hgraph : fanGraph 4 vertices heights 0 h = ⋃ i, fanPanel h i '' referenceTriangle := by
    unfold fanGraph
    simp only [fanPanel_image, lifted]
  rw [fanArea, hgraph, measure_iUnion₀ (fanPanels_aeDisjoint h)
    (fun i => (fanPanel_measurable h i).nullMeasurableSet), tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [fanPanel, panel_image_measure, fanPanel_det]

theorem area_minimum (h : ℝ) : fanArea 4 vertices heights 0 (4/5) ≤ fanArea 4 vertices heights 0 h := by
  rw [area_formula, area_formula]
  apply Finset.sum_le_sum
  intro i hi
  have hrad : 4 + (4 - (4/5 : ℝ))^2 + 4*(4/5)^2 ≤ 4 + (4-h)^2 + 4*h^2 := by
    nlinarith [sq_nonneg (h - 4/5)]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hrad)) zero_le

end OMA.Mo215848

open OMA.Mo215848

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215848.main) := by
  intro h
  exact area_height_not_median
    (h 4 vertices heights 0 (by decide) vertices_convex origin_interior lifted_noncoplanar
      ⟨4/3, median_height⟩ (4/5) area_minimum)
