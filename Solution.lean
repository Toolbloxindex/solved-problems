module

public import OriginalClaim

@[expose] public section

-- sprint: S65

namespace S65Prism

open OMA.S_mo_38413

abbrev S := Surface 1 1

def X (p : S) : ℝ := p.val.1.1
def Y (p : S) : ℝ := p.val.1.2
def Z (p : S) : ℝ := p.val.2

theorem coordinate_bounds (p : S) :
    0 ≤ X p ∧ X p ≤ 9 ∧ 0 ≤ Y p ∧ Y p ≤ 4 ∧ 0 ≤ Z p ∧ Z p ≤ 1 := by
  have hp := p.property.1
  norm_num [X, Y, Z] at hp ⊢
  exact hp

noncomputable def centered (p : S) : ℝ × ℝ := (X p - 3/2, Y p - 3/2)

noncomputable def normInf (q : ℝ × ℝ) : ℝ := max |q.1| |q.2|

noncomputable def radius (p : S) : ℝ := normInf (centered p)

theorem radius_half_le (p : S) : (1/2 : ℝ) ≤ radius p := by
  have hp := p.property.2.1 (0 : Fin 1)
  unfold radius normInf centered
  by_contra! h
  have hx := abs_lt.mp ((max_lt_iff.mp h).1)
  have hy := abs_lt.mp ((max_lt_iff.mp h).2)
  apply hp
  norm_num [inOpenSquare, X, Y] at hx hy ⊢
  exact ⟨by linarith [hx.1], by linarith [hx.2], by linarith [hy.1], by linarith [hy.2]⟩

theorem radius_pos (p : S) : 0 < radius p :=
  (by norm_num : (0 : ℝ) < 1/2).trans_le (radius_half_le p)

noncomputable def direction (p : S) : ℝ × ℝ :=
  ((centered p).1 / radius p, (centered p).2 / radius p)

theorem normInf_direction (p : S) : normInf (direction p) = 1 := by
  unfold normInf direction
  simp only [abs_div, abs_of_pos (radius_pos p), max_div_div_right (radius_pos p).le]
  change radius p / radius p = 1
  exact div_self (radius_pos p).ne'

noncomputable def gauge (q : ℝ × ℝ) : ℝ :=
  max (max (q.1 / (15/2)) (-q.1 / (3/2))) (max (q.2 / (5/2)) (-q.2 / (3/2)))

theorem gauge_pos {q : ℝ × ℝ} (h : normInf q = 1) : 0 < gauge q := by
  by_contra! hb
  have hx := max_le_iff.mp ((max_le_iff.mp hb).1)
  have hy := max_le_iff.mp ((max_le_iff.mp hb).2)
  have hx0 : q.1 = 0 := by linarith
  have hy0 : q.2 = 0 := by linarith
  simp [normInf, hx0, hy0] at h

theorem gauge_le_two_thirds {q : ℝ × ℝ} (h : normInf q = 1) :
    gauge q ≤ (2/3 : ℝ) := by
  have hx : |q.1| ≤ 1 := h ▸ le_max_left |q.1| |q.2|
  have hy : |q.2| ≤ 1 := h ▸ le_max_right |q.1| |q.2|
  obtain ⟨hx0, hx1⟩ := abs_le.mp hx
  obtain ⟨hy0, hy1⟩ := abs_le.mp hy
  unfold gauge
  simp only [max_le_iff]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem gauge_centered_le (p : S) : gauge (centered p) ≤ 1 := by
  obtain ⟨hx0, hx1, hy0, hy1, _, _⟩ := coordinate_bounds p
  unfold gauge centered
  simp only [max_le_iff]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem gauge_direction (p : S) : gauge (direction p) = gauge (centered p) / radius p := by
  simp only [gauge, direction, ← neg_div]
  have hdiv (a b : ℝ) : a / radius p / b = a / b / radius p := by
    simp only [div_div]
    rw [mul_comm]
  simp only [hdiv, max_div_div_right (radius_pos p).le]

noncomputable def outerRadius (p : S) : ℝ := (gauge (direction p))⁻¹

theorem outerRadius_ge (p : S) : (3/2 : ℝ) ≤ outerRadius p := by
  unfold outerRadius
  rw [← one_div]
  apply (le_div_iff₀ (gauge_pos (normInf_direction p))).mpr
  linarith [gauge_le_two_thirds (normInf_direction p)]

theorem radius_le_outer (p : S) : radius p ≤ outerRadius p := by
  unfold outerRadius
  rw [← one_div]
  apply (le_div_iff₀ (gauge_pos (normInf_direction p))).mpr
  rw [gauge_direction, mul_div_cancel₀ _ (radius_pos p).ne']
  exact gauge_centered_le p

noncomputable def radialCoordinate (p : S) : ℝ :=
  (radius p - 1/2) / (outerRadius p - 1/2)

theorem radial_bounds (p : S) : 0 ≤ radialCoordinate p ∧ radialCoordinate p ≤ 1 := by
  have hOuter : 0 < outerRadius p - 1/2 := by linarith [outerRadius_ge p]
  exact ⟨div_nonneg (sub_nonneg.mpr (radius_half_le p)) hOuter.le,
    (div_le_one hOuter).mpr (sub_le_sub_right (radius_le_outer p) _)⟩

theorem gauge_on_outer_edge (p : S) (hp : X p = 0 ∨ X p = 9 ∨ Y p = 0 ∨ Y p = 4) :
    gauge (centered p) = 1 := by
  apply le_antisymm (gauge_centered_le p)
  rcases hp with hx | hx | hy | hy
  · have h : -(centered p).1 / (3/2) = 1 := by norm_num [centered, hx]
    rw [← h]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · have h : (centered p).1 / (15/2) = 1 := by norm_num [centered, hx]
    rw [← h]
    exact (le_max_left _ _).trans (le_max_left _ _)
  · have h : -(centered p).2 / (3/2) = 1 := by norm_num [centered, hy]
    rw [← h]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · have h : (centered p).2 / (5/2) = 1 := by norm_num [centered, hy]
    rw [← h]
    exact (le_max_left _ _).trans (le_max_right _ _)

theorem radial_on_outer_edge (p : S) (hp : X p = 0 ∨ X p = 9 ∨ Y p = 0 ∨ Y p = 4) :
    radialCoordinate p = 1 := by
  have h : outerRadius p = radius p := by
    simp [outerRadius, gauge_direction, gauge_on_outer_edge p hp]
  have hn : radius p - 1/2 ≠ 0 := by linarith [h, outerRadius_ge p]
  rw [radialCoordinate, h, div_self hn]

theorem radial_on_inner_rim (p : S) (hp : onSquareRim (0 : ℕ) p.val.1) :
    radialCoordinate p = 0 := by
  have hp' : 1 ≤ X p ∧ X p ≤ 2 ∧ 1 ≤ Y p ∧ Y p ≤ 2 := by
    norm_num [onSquareRim] at hp
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  obtain ⟨hx0,hx1,hy0,hy1⟩ := hp' 
  have h : radius p ≤ 1/2 := by
    simp only [radius, normInf, centered, max_le_iff, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [radialCoordinate, le_antisymm h (radius_half_le p), sub_self, zero_div]

noncomputable def secondCoordinate (p : S) : ℝ × ℝ :=
  (2 * radialCoordinate p - 1, 2 * Z p - 1)

theorem normInf_second (p : S) : normInf (secondCoordinate p) = 1 := by
  have hr := radial_bounds p
  obtain ⟨_,_,_,_,hz0,hz1⟩ := coordinate_bounds p
  have hb₁ : |2 * radialCoordinate p - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hb₂ : |2 * Z p - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  apply le_antisymm (max_le hb₁ hb₂)
  have hside := p.property.2.2.1
  change Z p = 0 ∨ Z p = 1 ∨ X p = 0 ∨ X p = 9 ∨ Y p = 0 ∨ Y p = 4 ∨
    (∃ i : Fin 1, onSquareRim i.val p.val.1) at hside
  have finishZ (h : |2 * Z p - 1| = 1) : 1 ≤ normInf (secondCoordinate p) :=
    h ▸ le_max_right _ _
  have finishR (h : |2 * radialCoordinate p - 1| = 1) : 1 ≤ normInf (secondCoordinate p) :=
    h ▸ le_max_left _ _
  rcases hside with (h | h | h | h | h | h | ⟨i, hi⟩)
  · apply finishZ; norm_num [h]
  · apply finishZ; norm_num [h]
  · apply finishR; norm_num [radial_on_outer_edge p (Or.inl h)]
  · apply finishR; norm_num [radial_on_outer_edge p (Or.inr (Or.inl h))]
  · apply finishR; norm_num [radial_on_outer_edge p (Or.inr (Or.inr (Or.inl h)))]
  · apply finishR; norm_num [radial_on_outer_edge p (Or.inr (Or.inr (Or.inr h)))]
  · have hi0 : i = 0 := Subsingleton.elim _ _
    subst i
    apply finishR
    norm_num [radial_on_inner_rim p hi]

abbrev Square := {q : ℝ × ℝ // normInf q = 1}

noncomputable def intoTorus (p : S) : Square × Square :=
  (⟨direction p, normInf_direction p⟩, ⟨secondCoordinate p, normInf_second p⟩)

theorem intoTorus_injective : Function.Injective intoTorus := by
  intro p q hpq
  have hDir : direction p = direction q := congrArg (fun w : Square × Square => w.1.val) hpq
  have hOut : outerRadius p = outerRadius q := congrArg (fun d => (gauge d)⁻¹) hDir
  have hCo : secondCoordinate p = secondCoordinate q :=
    congrArg (fun w : Square × Square => w.2.val) hpq
  have hRad : radialCoordinate p = radialCoordinate q := by
    have hh := congrArg Prod.fst hCo
    change 2 * radialCoordinate p - 1 = 2 * radialCoordinate q - 1 at hh
    linarith
  have hZ : Z p = Z q := by
    have hh := congrArg Prod.snd hCo
    change 2 * Z p - 1 = 2 * Z q - 1 at hh
    linarith
  have hr : radius p = radius q := by
    unfold radialCoordinate at hRad
    rw [← hOut, div_left_inj' (by linarith [outerRadius_ge p])] at hRad
    linarith
  have hXY : centered p = centered q := by
    apply Prod.ext
    · have h := congrArg Prod.fst hDir
      change (centered p).1 / radius p = (centered q).1 / radius q at h
      rw [← hr, div_left_inj' (radius_pos p).ne'] at h
      exact h
    · have h := congrArg Prod.snd hDir
      change (centered p).2 / radius p = (centered q).2 / radius q at h
      rw [← hr, div_left_inj' (radius_pos p).ne'] at h
      exact h
  apply Subtype.ext
  apply Prod.ext _ hZ
  apply Prod.ext
  · have h := congrArg Prod.fst hXY
    change X p - 3/2 = X q - 3/2 at h
    apply sub_left_inj.mp h
  · have h := congrArg Prod.snd hXY
    change Y p - 3/2 = Y q - 3/2 at h
    apply sub_left_inj.mp h

theorem intoTorus_continuous : Continuous intoTorus := by
  have hX : Continuous X := by unfold X; fun_prop
  have hY : Continuous Y := by unfold Y; fun_prop
  have hZ : Continuous Z := by unfold Z; fun_prop
  have hC : Continuous centered := by unfold centered; fun_prop
  have hR : Continuous radius := by unfold radius normInf; fun_prop
  have hD : Continuous direction := by
    exact (hC.fst.div hR (fun p => (radius_pos p).ne')).prodMk
      (hC.snd.div hR (fun p => (radius_pos p).ne'))
  have hG : Continuous gauge := by unfold gauge; fun_prop
  have hO : Continuous outerRadius := (hG.comp hD).inv₀ (fun p => (gauge_pos (normInf_direction p)).ne')
  have hRad : Continuous radialCoordinate :=
    (hR.sub continuous_const).div (hO.sub continuous_const) (fun p => by linarith [outerRadius_ge p])
  have hS : Continuous secondCoordinate := by unfold secondCoordinate; fun_prop
  exact (hD.subtype_mk _).prodMk (hS.subtype_mk _)


noncomputable def torusRadius (q : Square × Square) : ℝ :=
  1/2 + ((q.2.val.1+1)/2) * ((gauge q.1.val)⁻¹ - 1/2)

noncomputable def torusRead (q : Square × Square) : (ℝ × ℝ) × ℝ :=
  ((torusRadius q * q.1.val.1 + 3/2, torusRadius q * q.1.val.2 + 3/2),
    (q.2.val.2+1)/2)

theorem torusRead_continuous : Continuous torusRead := by
  have h₁ : Continuous (fun q : Square × Square => q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous (fun q : Square × Square => q.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hg : Continuous gauge := by unfold gauge; fun_prop
  have hgInv : Continuous (fun q : Square × Square => (gauge q.1.val)⁻¹) :=
    (hg.comp h₁).inv₀ (fun q => (gauge_pos q.1.property).ne')
  have hr : Continuous torusRadius := by unfold torusRadius; fun_prop
  unfold torusRead
  fun_prop

theorem torusRead_intoTorus (p : S) : torusRead (intoTorus p) = p.val := by
  have hrad : torusRadius (intoTorus p) = radius p := by
    change 1/2 + ((2 * radialCoordinate p - 1 + 1)/2) * (outerRadius p - 1/2) = radius p
    have hg : (2 * radialCoordinate p - 1 + 1) / 2 = radialCoordinate p := by ring
    rw [hg, radialCoordinate, div_mul_cancel₀ _ (by linarith [outerRadius_ge p])]
    ring
  unfold torusRead
  rw [hrad]
  apply Prod.ext
  · apply Prod.ext
    · change radius p * ((X p - 3/2)/radius p) + 3/2 = X p
      rw [mul_div_cancel₀ _ (radius_pos p).ne']
      ring
    · change radius p * ((Y p - 3/2)/radius p) + 3/2 = Y p
      rw [mul_div_cancel₀ _ (radius_pos p).ne']
      ring
  · change ((2 * Z p - 1)+1)/2 = Z p
    ring

theorem intoTorus_embedding : Topology.IsEmbedding intoTorus := by
  refine ⟨Topology.IsInducing.of_comp intoTorus_continuous torusRead_continuous ?_, intoTorus_injective⟩
  have he : torusRead ∘ intoTorus = (Subtype.val : S → (ℝ × ℝ) × ℝ) :=
    funext torusRead_intoTorus
  rw [he]
  exact Topology.IsInducing.subtypeVal

end S65Prism
namespace S65Winding
open Set
open scoped unitInterval

abbrev Punctured := {z : ℂ // z ≠ 0}

noncomputable def one : Punctured := ⟨1, one_ne_zero⟩

noncomputable def normalized (f : C(unitInterval, ℂ)) (w : ℂ) (h : ∀ t, f t ≠ w) :
    C(unitInterval, Punctured) :=
  ⟨fun t => ⟨(f t - w)/(f 0 - w), div_ne_zero (sub_ne_zero.mpr (h t)) (sub_ne_zero.mpr (h 0))⟩,
    ((f.continuous.sub continuous_const).div continuous_const (fun _ => sub_ne_zero.mpr (h 0))).subtype_mk _⟩

theorem moving_puncture (f w : C(unitInterval, ℂ)) (h : ∀ s t, f t ≠ w s)
    (hf : f 1 = f 0) :
    (normalized f (w 0) (h 0)).HomotopicRel (normalized f (w 1) (h 1)) ({0, 1} : Set unitInterval) := by
  let F : unitInterval × unitInterval → ℂ :=
    fun p => (f p.2 - w p.1) / (f 0 - w p.1)
  have hc : Continuous F :=
    ((f.continuous.comp continuous_snd).sub (w.continuous.comp continuous_fst)).div
      (continuous_const.sub (w.continuous.comp continuous_fst)) (fun p => sub_ne_zero.mpr (h p.1 0))
  refine ⟨⟨⟨⟨fun p => ⟨F p, div_ne_zero (sub_ne_zero.mpr (h p.1 p.2)) (sub_ne_zero.mpr (h p.1 0))⟩,
    hc.subtype_mk _⟩, fun _ => rfl, fun _ => rfl⟩, ?_⟩⟩
  intro t x hx
  rcases (mem_insert_iff.mp hx) with hx | hx
  · subst x
    apply Subtype.ext
    change (f 0 - w t) / (f 0 - w t) = (f 0 - w 0) / (f 0 - w 0)
    rw [div_self (sub_ne_zero.mpr (h t 0)), div_self (sub_ne_zero.mpr (h 0 0))]
  · have hx' : x = 1 := mem_singleton_iff.mp hx
    subst x
    apply Subtype.ext
    change (f 1 - w t) / (f 0 - w t) = (f 1 - w 0) / (f 0 - w 0)
    rw [hf, div_self (sub_ne_zero.mpr (h t 0)), div_self (sub_ne_zero.mpr (h 0 0))]

noncomputable def dot (d z : ℂ) : ℝ := z.re * d.re + z.im * d.im

theorem dot_continuous (d : ℂ) : Continuous (dot d) :=
  (Complex.continuous_re.mul continuous_const).add (Complex.continuous_im.mul continuous_const)

theorem dot_add (d a b : ℂ) : dot d (a+b) = dot d a + dot d b := by
  simp only [dot, Complex.add_re, Complex.add_im]
  ring

theorem dot_smul (d z : ℂ) (a : ℝ) : dot d (a • z) = a * dot d z := by
  simp only [dot, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

theorem outside_halfplane (f : C(unitInterval, ℂ)) (d w : ℂ)
    (h : ∀ t, dot d (f t) < dot d w) (hf : f 1 = f 0) :
    (normalized f w (fun t e => (h t).ne (congrArg (dot d) e))).HomotopicRel
      (ContinuousMap.const _ one) ({0, 1} : Set unitInterval) := by
  let a : unitInterval × unitInterval → ℂ := fun p =>
    (1-(p.1 : ℝ)) • f p.2 + (p.1 : ℝ) • f 0
  have ha (p : unitInterval × unitInterval) : dot d (a p) < dot d w := by
    change dot d ((1-(p.1 : ℝ)) • f p.2 + (p.1 : ℝ) • f 0) < _
    rw [dot_add, dot_smul, dot_smul]
    have hupper := max_lt (h p.2) (h 0)
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (dot d (f p.2)) (dot d (f 0)))
      (sub_nonneg.mpr p.1.property.2)
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (dot d (f p.2)) (dot d (f 0))) p.1.property.1
    nlinarith
  have hne (p) : a p ≠ w := fun e => (ha p).ne (congrArg (dot d) e)
  have hn : f 0 - w ≠ 0 := sub_ne_zero.mpr (fun e => (h 0).ne (congrArg (dot d) e))
  have hc : Continuous a := by
    unfold a
    fun_prop
  refine ⟨⟨⟨⟨fun p => ⟨(a p-w)/(f 0-w), div_ne_zero (sub_ne_zero.mpr (hne p)) hn⟩,
    ((hc.sub continuous_const).div continuous_const (fun _ => hn)).subtype_mk _⟩, ?_, ?_⟩, ?_⟩⟩
  · intro t
    apply Subtype.ext
    change (a (0,t)-w)/(f 0-w) = _
    simp [a, normalized]
  · intro t
    apply Subtype.ext
    change (a (1,t)-w)/(f 0-w) = 1
    simp [a, hn]
  · intro t x hx
    rcases mem_insert_iff.mp hx with hx | hx
    · subst x
      apply Subtype.ext
      change ((1-(t : ℝ)) • f 0 + (t : ℝ) • f 0 - w)/(f 0-w) = (f 0-w)/(f 0-w)
      rw [← add_smul, sub_add_cancel, one_smul]
    · have h1 : x = 1 := mem_singleton_iff.mp hx
      subst x
      apply Subtype.ext
      change ((1-(t : ℝ)) • f 1 + (t : ℝ) • f 0 - w)/(f 0-w) = (f 1-w)/(f 0-w)
      rw [hf, ← add_smul, sub_add_cancel, one_smul]

def shorten (t s : unitInterval) : unitInterval :=
  ⟨(s : ℝ) * (t : ℝ), mul_nonneg s.property.1 t.property.1,
    mul_le_one₀ s.property.2 t.property.1 t.property.2⟩

theorem shifted_loop_null (f : C(unitInterval, ℂ)) (d : ℂ)
    (hd : d ≠ 0) (hdisj : ∀ s t, f t ≠ f s + d) (hf : f 1 = f 0) :
    (normalized f (f 0 + d) (hdisj 0)).HomotopicRel (ContinuousMap.const _ one)
      ({0, 1} : Set unitInterval) := by
  have hc := (dot_continuous d).comp f.continuous
  obtain ⟨tm, _, hMax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hrep (t : unitInterval) : dot d (f t) ≤ dot d (f tm) := hMax (mem_univ t)
  have hdpos : 0 < dot d d := by
    simpa [dot, Complex.normSq_apply] using Complex.normSq_pos.mpr hd
  have hSh : Continuous (shorten tm) := by
    exact (continuous_subtype_val.mul continuous_const).subtype_mk _
  let w : C(unitInterval, ℂ) :=
    ⟨fun t => f (shorten tm t) + d,
      (f.continuous.comp hSh).add continuous_const⟩
  have h0 : w 0 = f 0 + d := by
    have hz : shorten tm 0 = 0 := Subtype.ext (by simp [shorten])
    change f (shorten tm 0)+d = _
    rw [hz]
  have h1 : w 1 = f tm + d := by
    have ht : shorten tm 1 = tm := Subtype.ext (by simp [shorten])
    change f (shorten tm 1)+d = _
    rw [ht]
  have hstrict (t : unitInterval) : dot d (f t) < dot d (w 1) := by
    rw [h1, dot_add]
    linarith [hrep t]
  have hmove := moving_puncture f w (fun s t => hdisj (shorten tm s) t) hf
  have hend := outside_halfplane f d (w 1) hstrict hf
  simpa only [h0] using hmove.trans hend

theorem disjoint_translate_of_simple {X : Type*} (P : ℂ → X) (f : C(unitInterval, ℂ))
    (d : ℂ) (hd : d ≠ 0) (hperiodic : ∀ z, P (z+d) = P z) (hf : f 1 = f 0)
    (hs : ∀ s t, P (f s) = P (f t) →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    ∀ s t, f t ≠ f s + d := by
  intro s t h
  have hst := congrArg P h
  rw [hperiodic] at hst
  have hSame : f s = f t := by
    rcases hs t s hst with e | ⟨e, e'⟩ | ⟨e,e'⟩
    · rw [e]
    · rw [e, e', hf]
    · rw [e, e', hf]
  rw [hSame] at h
  exact hd (add_left_cancel (show f t + d = f t + 0 from h.symm.trans (add_zero _).symm))

end S65Winding

namespace S65Prism

open OMA.S_mo_38413
open scoped commutatorElement

theorem disproof_of_character
    {K : Type*} [Group K] (p : S) (hp : p ∈ surfaceBoundary 1 1)
    (χ : commutator (FundamentalGroup S p) →* K)
    (hzero : ∀ a : commutator (FundamentalGroup S p), a.val ∈ torusLoopClasses p → χ a = 1)
    (hnonzero : ∃ a : commutator (FundamentalGroup S p), χ a ≠ 1) :
    ¬ (@OMA.S_mo_38413.claim) := by
  intro h
  have he := h 1 1 (by decide) p hp
  let B : Subgroup (FundamentalGroup S p) :=
    χ.ker.map (commutator (FundamentalGroup S p)).subtype
  have hB : torusLoopClasses p ⊆ B := by
    intro a ha
    have hg : a ∈ commutator (FundamentalGroup S p) :=
      he ▸ Subgroup.subset_closure ha
    exact ⟨⟨a,hg⟩, hzero ⟨a,hg⟩ ha, rfl⟩
  have hle : commutator (FundamentalGroup S p) ≤ B :=
    he ▸ (Subgroup.closure_le B).mpr hB
  obtain ⟨a, hna⟩ := hnonzero
  obtain ⟨b, hb, heq⟩ := hle a.property
  have heq' : b = a := Subtype.ext heq
  exact hna (heq' ▸ hb)

end S65Prism
namespace S65Prism

open OMA.S_mo_38413 Set
open scoped unitInterval

theorem square_bounds (q : Square) :
    |q.val.1| ≤ 1 ∧ |q.val.2| ≤ 1 := by
  have h : max |q.val.1| |q.val.2| = 1 := q.property
  exact ⟨(le_max_left _ _).trans_eq h, (le_max_right _ _).trans_eq h⟩

theorem square_edge (q : Square) :
    q.val.1 = -1 ∨ q.val.1 = 1 ∨ q.val.2 = -1 ∨ q.val.2 = 1 := by
  have hh := q.property
  unfold normInf at hh
  rcases max_cases |q.val.1| |q.val.2| with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at hh
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hh with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inl h'
  · rw [h] at hh
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hh with h' | h'
    · exact Or.inr (Or.inr (Or.inr h'))
    · exact Or.inr (Or.inr (Or.inl h'))

theorem gauge_scale (r : ℝ) (hr : 0 ≤ r) (q : ℝ × ℝ) :
    gauge (r * q.1, r * q.2) = r * gauge q := by
  have hg (x c : ℝ) : r * x / c = r * (x / c) := by ring
  simp only [gauge, ← mul_neg, hg, mul_max_of_nonneg _ _ hr]

theorem normInf_scale (r : ℝ) (hr : 0 ≤ r) (q : ℝ × ℝ) :
    normInf (r * q.1, r * q.2) = r * normInf q := by
  simp only [normInf, abs_mul, abs_of_nonneg hr, mul_max_of_nonneg _ _ hr]

theorem torusRadius_bounds (q : Square × Square) :
    1/2 ≤ torusRadius q ∧ torusRadius q ≤ (gauge q.1.val)⁻¹ := by
  obtain ⟨h, _⟩ := square_bounds q.2
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have houter : (3/2 : ℝ) ≤ (gauge q.1.val)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ (gauge_pos q.1.property)).mpr
      (by linarith [gauge_le_two_thirds q.1.property])
  unfold torusRadius
  constructor
  · linarith [mul_nonneg (show 0 ≤ (q.2.val.1 + 1) / 2 by linarith)
      (show 0 ≤ (gauge q.1.val)⁻¹ - 1 / 2 by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 1 - (q.2.val.1 + 1) / 2 by linarith)
      (show 0 ≤ (gauge q.1.val)⁻¹ - 1 / 2 by linarith)]

theorem gauge_eq_one_outer {x y : ℝ} (h : gauge (x - 3/2, y - 3/2) = 1) :
    x = 0 ∨ x = 9 ∨ y = 0 ∨ y = 4 := by
  unfold gauge at h
  dsimp only at h
  rcases max_cases ((x - 3/2)/(15/2)) (-(x - 3/2)/(3/2)) with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;>
    rcases max_cases ((y - 3/2)/(5/2)) (-(y - 3/2)/(3/2)) with ⟨h₂, _⟩ | ⟨h₂, _⟩ <;>
    rw [h₁, h₂, max_def] at h <;>
    (split at h <;> first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
      exact Or.inr (Or.inr (Or.inl (by linarith))) | exact Or.inr (Or.inr (Or.inr (by linarith))))

def TorusPuncture (q : Square × Square) : Prop :=
  (torusRead q).2 = 1 ∧ inOpenSquare (1 : ℕ) (torusRead q).1

/-- The torus coordinates fill the prism surface except for the deleted top square. -/
theorem torusRead_surface (q : Square × Square) (hq : ¬ TorusPuncture q) :
    surfacePoint 1 1 (torusRead q) := by
  let r := torusRadius q
  let x := (torusRead q).1.1
  let y := (torusRead q).1.2
  let z := (torusRead q).2
  have hr := torusRadius_bounds q
  have hR : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hr.1
  have hxy : (x - 3/2, y - 3/2) = (r * q.1.val.1, r * q.1.val.2) := by
    dsimp [x, y, torusRead, r]
    apply Prod.ext <;> dsimp <;> ring
  have hn : normInf (x - 3/2, y - 3/2) = r := by
    rw [hxy, normInf_scale r hR.le, q.1.property, mul_one]
  have hg : gauge (x - 3/2, y - 3/2) ≤ 1 := by
    rw [hxy, gauge_scale r hR.le]
    have hn' := mul_le_mul_of_nonneg_right hr.2 (gauge_pos q.1.property).le
    rw [inv_mul_cancel₀ (gauge_pos q.1.property).ne'] at hn'
    exact hn'
  have hg' := hg
  simp only [gauge, max_le_iff] at hg'
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := hg'
  obtain ⟨hz0, hz1⟩ := abs_le.mp (square_bounds q.2).2
  have hb : (0 ≤ x ∧ x ≤ 9 ∧ 0 ≤ y ∧ y ≤ 4 ∧ 0 ≤ z ∧ z ≤ 1) := by
    have hz : z = (q.2.val.2 + 1) / 2 := rfl
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hthrough : ¬ inOpenSquare (0 : ℕ) (x,y) := by
    intro ht
    norm_num [inOpenSquare] at ht
    have hxa : |x - 3/2| < 1/2 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2.1]⟩
    have hya : |y - 3/2| < 1/2 := abs_lt.mpr ⟨by linarith [ht.2.2.1], by linarith [ht.2.2.2]⟩
    have hh : normInf (x - 3/2, y - 3/2) < 1/2 := max_lt_iff.mpr ⟨hxa, hya⟩
    rw [hn] at hh
    exact hh.not_ge hr.1
  have hedge : z = 0 ∨ z = 1 ∨ x = 0 ∨ x = 9 ∨ y = 0 ∨ y = 4 ∨ onSquareRim (0 : ℕ) (x,y) := by
    rcases square_edge q.2 with he | he | he | he
    · have hrad : r = 1/2 := by simp [r, torusRadius, he]
      have hxb : |x - 3/2| ≤ 1/2 :=
        (le_max_left _ _).trans_eq (hn.trans hrad)
      have hyb : |y - 3/2| ≤ 1/2 :=
        (le_max_right _ _).trans_eq (hn.trans hrad)
      obtain ⟨ha,hb⟩ := abs_le.mp hxb
      obtain ⟨hc,hd⟩ := abs_le.mp hyb
      right; right; right; right; right; right
      norm_num [onSquareRim]
      exact ⟨by linarith, by linarith, by linarith, by linarith, hthrough⟩
    · have hrad : r = (gauge q.1.val)⁻¹ := by norm_num [r, torusRadius, he]
      have hgate : gauge (x - 3/2, y - 3/2) = 1 := by
        rw [hxy, gauge_scale r hR.le, hrad, inv_mul_cancel₀ (gauge_pos q.1.property).ne']
      rcases gauge_eq_one_outer hgate with ho | ho | ho | ho
      · exact Or.inr (Or.inr (Or.inl ho))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ho)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ho))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ho)))))
    · left
      norm_num [z, torusRead, he]
    · right; left
      norm_num [z, torusRead, he]
  have hpunct : z = 1 → ¬ inOpenSquare (1 : ℕ) (x,y) :=
    fun h₁ h₂ => hq ⟨h₁, h₂⟩
  have hoff : surfacePoint 1 1 ((x,y),z) := by
    simpa [surfacePoint, Fin.forall_fin_one, Fin.exists_fin_one] using
      And.intro hb (And.intro hthrough (And.intro hedge hpunct))
  exact hoff

theorem torusPoint_no_puncture (p : S) : ¬ TorusPuncture (intoTorus p) := by
  rw [TorusPuncture, torusRead_intoTorus]
  rintro ⟨hz, hbad⟩
  have hp := p.property.2.2.2 hz (0 : Fin 1)
  exact hp hbad

theorem intoTorus_torusRead (q : Square × Square) (hq : ¬ TorusPuncture q) :
    intoTorus ⟨torusRead q, torusRead_surface q hq⟩ = q := by
  let p : S := ⟨torusRead q, torusRead_surface q hq⟩
  let r := torusRadius q
  have hr : 0 < r := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (torusRadius_bounds q).1
  have hc : centered p = (r * q.1.val.1, r * q.1.val.2) := by
    dsimp [p, centered, X, Y, torusRead, r]
    apply Prod.ext <;> dsimp <;> ring
  have hrad : radius p = r := by
    rw [radius, hc, normInf_scale r hr.le, q.1.property, mul_one]
  have hd : direction p = q.1.val := by
    unfold direction
    rw [hc, hrad]
    apply Prod.ext <;> dsimp <;> rw [mul_comm, mul_div_cancel_right₀ _ hr.ne']
  have ho : outerRadius p = (gauge q.1.val)⁻¹ := by rw [outerRadius, hd]
  have hrad' : radialCoordinate p = (q.2.val.1 + 1) / 2 := by
    have hne : (gauge q.1.val)⁻¹ - 1 / 2 ≠ 0 := by
      rw [← ho]
      linarith [outerRadius_ge p]
    rw [radialCoordinate, hrad, ho]
    change (1 / 2 + ((q.2.val.1 + 1) / 2) * ((gauge q.1.val)⁻¹ - 1 / 2) - 1 / 2) /
      ((gauge q.1.val)⁻¹ - 1 / 2) = _
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hne]
  change intoTorus p = q
  apply Prod.ext
  · exact Subtype.ext hd
  · apply Subtype.ext
    apply Prod.ext
    · change 2 * radialCoordinate p - 1 = q.2.val.1
      rw [hrad']
      ring
    · change 2 * ((q.2.val.2 + 1) / 2) - 1 = q.2.val.2
      ring

end S65Prism
namespace S65Prism

open OMA.S_mo_38413 Set
open scoped unitInterval

abbrev RP := ℝ × ℝ

def asComplex (z : RP) : ℂ := ⟨z.1, z.2⟩

theorem asComplex_injective : Function.Injective asComplex := by
  intro p q h
  exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

theorem asComplex_continuous : Continuous asComplex :=
  Complex.equivRealProdCLM.symm.continuous

theorem complex_of_square_ne_zero (q : Square) : asComplex q.val ≠ 0 := by
  intro h
  have he : q.val = (0,0) := asComplex_injective h
  have hp := q.property
  change normInf q.val = 1 at hp
  rw [he] at hp
  norm_num [normInf] at hp

noncomputable def squareToCircle (q : Square) : Circle :=
  ⟨‖asComplex q.val‖⁻¹ • asComplex q.val, by
    have hpos := norm_pos_iff.mpr (complex_of_square_ne_zero q)
    change (‖asComplex q.val‖⁻¹ : ℝ) • asComplex q.val ∈ Metric.sphere (0 : ℂ) 1
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']⟩

theorem squareToCircle_continuous : Continuous squareToCircle := by
  have hc : Continuous (fun q : Square => asComplex q.val) :=
    asComplex_continuous.comp continuous_subtype_val
  have hd := hc.norm.inv₀ (fun q => (norm_pos_iff.mpr (complex_of_square_ne_zero q)).ne')
  exact (hd.smul hc).subtype_mk _

noncomputable def circleNormInf (q : Circle) : ℝ := normInf ((q : ℂ).re, (q : ℂ).im)

theorem circleNormInf_pos (q : Circle) : 0 < circleNormInf q := by
  by_contra! h
  have hRe : (q : ℂ).re = 0 := abs_eq_zero.mp <|
    le_antisymm ((le_max_left |(q : ℂ).re| |(q : ℂ).im|).trans h) (abs_nonneg _)
  have hIm : (q : ℂ).im = 0 := abs_eq_zero.mp <|
    le_antisymm ((le_max_right |(q : ℂ).re| |(q : ℂ).im|).trans h) (abs_nonneg _)
  exact q.coe_ne_zero (Complex.ext hRe hIm)

noncomputable def circleToSquare (q : Circle) : Square :=
  ⟨((circleNormInf q)⁻¹ * (q : ℂ).re, (circleNormInf q)⁻¹ * (q : ℂ).im), by
    rw [normInf_scale _ (inv_nonneg.mpr (circleNormInf_pos q).le) ((q : ℂ).re, (q : ℂ).im)]
    exact inv_mul_cancel₀ (circleNormInf_pos q).ne'⟩

theorem circleToSquare_continuous : Continuous circleToSquare := by
  have hC : Continuous (fun q : Circle => (q : ℂ)) := continuous_subtype_val
  have hf : Continuous circleNormInf := by unfold circleNormInf normInf; fun_prop
  have hi := hf.inv₀ (fun q => (circleNormInf_pos q).ne')
  exact ((hi.mul (Complex.continuous_re.comp hC)).prodMk
    (hi.mul (Complex.continuous_im.comp hC))).subtype_mk _

theorem square_circle_left (q : Square) : circleToSquare (squareToCircle q) = q := by
  let r := ‖asComplex q.val‖
  have hr : 0 < r := norm_pos_iff.mpr (complex_of_square_ne_zero q)
  have he : (squareToCircle q : ℂ) = r⁻¹ • asComplex q.val := rfl
  have hre : (squareToCircle q : ℂ).re = r⁻¹ * q.val.1 := by
    rw [he]
    simp [Complex.real_smul, Complex.mul_re, asComplex]
  have him : (squareToCircle q : ℂ).im = r⁻¹ * q.val.2 := by
    rw [he]
    simp [Complex.real_smul, Complex.mul_im, asComplex]
  have hm : circleNormInf (squareToCircle q) = r⁻¹ := by
    rw [circleNormInf, hre, him, normInf_scale _ (inv_nonneg.mpr hr.le) q.val, q.property, mul_one]
  apply Subtype.ext
  apply Prod.ext
  · change (circleNormInf (squareToCircle q))⁻¹ * (squareToCircle q : ℂ).re = q.val.1
    rw [hre, hm, inv_inv, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  · change (circleNormInf (squareToCircle q))⁻¹ * (squareToCircle q : ℂ).im = q.val.2
    rw [him, hm, inv_inv, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

theorem square_circle_right (q : Circle) : squareToCircle (circleToSquare q) = q := by
  let r := circleNormInf q
  have hr : 0 < r := circleNormInf_pos q
  have hv : asComplex (circleToSquare q).val = r⁻¹ • (q : ℂ) := by
    apply Complex.ext <;> simp [asComplex, circleToSquare, r, Complex.real_smul, Complex.mul_re, Complex.mul_im]
  have hn : ‖asComplex (circleToSquare q).val‖ = r⁻¹ := by
    rw [hv, norm_smul, q.norm_coe, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_one]
  apply Subtype.ext
  change (‖asComplex (circleToSquare q).val‖)⁻¹ • asComplex (circleToSquare q).val = (q : ℂ)
  rw [hn, hv, inv_inv, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

noncomputable def squareHomeo : Square ≃ₜ Circle :=
  ⟨⟨squareToCircle, circleToSquare, square_circle_left, square_circle_right⟩,
    squareToCircle_continuous, circleToSquare_continuous⟩

abbrev TwoCircles := Circle × Circle

noncomputable def cover (z : RP) : TwoCircles := (Circle.exp z.1, Circle.exp z.2)

noncomputable abbrev Period := AddSubgroup.zmultiples (2 * Real.pi)
noncomputable abbrev Deck := Period.prod Period

theorem cover_quotient : IsAddQuotientCoveringMap cover Deck := by
  have hOpen : IsOpenMap cover :=
    Circle.isCoveringMap_exp.isOpenMap.prodMap Circle.isCoveringMap_exp.isOpenMap
  have hcont : Continuous cover :=
    Circle.isCoveringMap_exp.continuous.prodMap Circle.isCoveringMap_exp.continuous
  have hsurj : Function.Surjective cover :=
    Circle.exp_surjective.prodMap Circle.exp_surjective
  letI : DiscreteTopology Period := NormedSpace.discreteTopology_zmultiples _
  let eqv : (Deck : Set RP) ≃ₜ (Period × Period) :=
    Homeomorph.Set.prod (Period : Set ℝ) (Period : Set ℝ)
  refine (hOpen.isQuotientMap hcont hsurj).isAddQuotientCoveringMap_of_addSubgroup
    Deck ⟨eqv.symm.discreteTopology⟩ ?_
  intro a b
  have hp (x y : ℝ) : Circle.exp x = Circle.exp y ↔ y - x ∈ Period := by
    rw [eq_comm, Circle.exp_eq_exp, AddSubgroup.mem_zmultiples_iff]
    simp only [zsmul_eq_mul, ← sub_eq_iff_eq_add', eq_comm]
  change ((Circle.exp a.1, Circle.exp a.2) = (Circle.exp b.1, Circle.exp b.2)) ↔
    b.1 - a.1 ∈ Period ∧ b.2 - a.2 ∈ Period
  rw [Prod.mk.injEq, hp, hp]

noncomputable def circlesToSquares (q : TwoCircles) : Square × Square :=
  (squareHomeo.prodCongr squareHomeo).symm q

noncomputable def squaresToCircles (q : Square × Square) : TwoCircles :=
  (squareHomeo.prodCongr squareHomeo) q

def Legal (q : TwoCircles) : Prop := ¬ TorusPuncture (circlesToSquares q)

theorem ambient_legal (p : S) : Legal (squaresToCircles (intoTorus p)) := by
  change ¬ TorusPuncture ((squareHomeo.prodCongr squareHomeo).symm
    ((squareHomeo.prodCongr squareHomeo) (intoTorus p)))
  rw [Homeomorph.symm_apply_apply]
  exact torusPoint_no_puncture p

noncomputable def puncturedTorusHomeo : S ≃ₜ {q : TwoCircles // Legal q} where
  toFun p := ⟨squaresToCircles (intoTorus p), ambient_legal p⟩
  invFun q := ⟨torusRead (circlesToSquares q.val), torusRead_surface _ q.property⟩
  left_inv p := by
    apply Subtype.ext
    change torusRead ((squareHomeo.prodCongr squareHomeo).symm
      ((squareHomeo.prodCongr squareHomeo) (intoTorus p))) = p.val
    rw [Homeomorph.symm_apply_apply, torusRead_intoTorus]
  right_inv q := by
    apply Subtype.ext
    change squaresToCircles (intoTorus ⟨torusRead (circlesToSquares q.val), _⟩) = q.val
    rw [intoTorus_torusRead _ q.property]
    exact (squareHomeo.prodCongr squareHomeo).apply_symm_apply _
  continuous_toFun := ((squareHomeo.prodCongr squareHomeo).continuous.comp
    intoTorus_continuous).subtype_mk ambient_legal
  continuous_invFun := (torusRead_continuous.comp ((squareHomeo.prodCongr squareHomeo).symm.continuous.comp
    continuous_subtype_val)).subtype_mk _

abbrev LiftSpace := {z : RP // Legal (cover z)}

noncomputable def projection (z : LiftSpace) : S :=
  puncturedTorusHomeo.symm ⟨cover z.val, z.property⟩

theorem projection_cover : IsCoveringMap projection := by
  let U : Set TwoCircles := {q | Legal q}
  exact (cover_quotient.isCoveringMap.restrictPreimage U).homeomorph_comp puncturedTorusHomeo.symm

end S65Prism
namespace S65Prism

open OMA.S_mo_38413 Set
open scoped unitInterval

noncomputable def ambientMap : C(S, TwoCircles) :=
  ⟨fun p => (puncturedTorusHomeo p).val,
    continuous_subtype_val.comp puncturedTorusHomeo.continuous⟩

theorem ambientMap_injective : Function.Injective ambientMap :=
  fun _ _ h => puncturedTorusHomeo.injective (Subtype.ext h)

@[simp] theorem ambient_projection (z : LiftSpace) :
    ambientMap (projection z) = cover z.val := by
  change (puncturedTorusHomeo (puncturedTorusHomeo.symm ⟨cover z.val, z.property⟩)).val = _
  rw [Homeomorph.apply_symm_apply]

/-- The period homomorphism has abelian image, so commutator loops lift closed. -/
theorem closed_lift (b : LiftSpace) (γ : Path (projection b) (projection b))
    (hγ : (Path.Homotopic.Quotient.mk γ : FundamentalGroup S (projection b)) ∈
      commutator (FundamentalGroup S (projection b))) :
    ∃ Γ : Path b b, ∀ t, projection (Γ t) = γ t := by
  let cov := cover_quotient.isCoveringMap
  let e : cover ⁻¹' ({ambientMap (projection b)} : Set TwoCircles) :=
    ⟨b.val, ambient_projection b |>.symm⟩
  let w := cover_quotient.fundamentalGroupToMulOpposite e
  have ha := Abelianization.commutator_subset_ker
    (w.comp (FundamentalGroup.map ambientMap (projection b))) hγ
  have hmon := (cover_quotient.fundamentalGroupToMulOpposite_eq_one_iff (e := e)).mp ha
  let γ' : Path (ambientMap (projection b)) (ambientMap (projection b)) :=
    γ.map ambientMap.continuous
  have he : γ' 0 = cover b.val := γ'.source.trans (ambient_projection b)
  let f := cov.liftPath (γ' : C(unitInterval, TwoCircles)) b.val he
  have hstart : f 0 = b.val := cov.liftPath_zero ..
  have hfinish : f 1 = b.val := congrArg Subtype.val hmon
  have hcover (t : unitInterval) : cover (f t) = ambientMap (γ t) :=
    congrFun (cov.liftPath_lifts ..) t
  have hlegal (t : unitInterval) : Legal (cover (f t)) := hcover t ▸ (puncturedTorusHomeo (γ t)).property
  let Γ : Path b b := ⟨⟨fun t => ⟨f t, hlegal t⟩, f.continuous.subtype_mk _⟩,
    Subtype.ext hstart, Subtype.ext hfinish⟩
  refine ⟨Γ, fun t => ambientMap_injective ?_⟩
  rw [ambient_projection]
  exact hcover t

noncomputable def projectionMap : C(LiftSpace, S) := ⟨projection, projection_cover.continuous⟩

noncomputable def projectionHom (b : LiftSpace) :
    FundamentalGroup LiftSpace b →* FundamentalGroup S (projection b) :=
  FundamentalGroup.map projectionMap b

theorem projectionHom_injective (b : LiftSpace) : Function.Injective (projectionHom b) :=
  projection_cover.injective_path_homotopic_map b b

theorem commutator_lifts (b : LiftSpace) :
    commutator (FundamentalGroup S (projection b)) ≤ (projectionHom b).range := by
  intro a ha
  obtain ⟨γ, rfl⟩ := Quotient.exists_rep a
  obtain ⟨Γ, hΓ⟩ := closed_lift b γ ha
  refine ⟨Path.Homotopic.Quotient.mk Γ, ?_⟩
  change (Path.Homotopic.Quotient.mk Γ).map projectionMap = _
  rw [← Path.Homotopic.Quotient.mk_map]
  apply congrArg Path.Homotopic.Quotient.mk
  ext1
  exact funext hΓ

noncomputable def commutatorLiftHom (b : LiftSpace) :
    commutator (FundamentalGroup S (projection b)) →* FundamentalGroup LiftSpace b :=
  ((MonoidHom.ofInjective (projectionHom_injective b)).symm.toMonoidHom).comp
    (Subgroup.inclusion (commutator_lifts b))

theorem projection_lift (b : LiftSpace) (a : commutator (FundamentalGroup S (projection b))) :
    projectionHom b (commutatorLiftHom b a) = a.val :=
  MonoidHom.apply_ofInjective_symm (projectionHom_injective b) (Subgroup.inclusion (commutator_lifts b) a)

open S65Winding

theorem lift_not_omitted (w : RP) (hw : ¬ Legal (cover w)) (z : LiftSpace) :
    asComplex z.val ≠ asComplex w := by
  intro h
  have he := asComplex_injective h
  exact hw (he ▸ z.property)

noncomputable def windMap (b : LiftSpace) (w : RP) (hw : ¬ Legal (cover w)) :
    C(LiftSpace, Punctured) :=
  let f : LiftSpace → ℂ := fun z => asComplex z.val
  have hf : Continuous f := asComplex_continuous.comp continuous_subtype_val
  ⟨fun z => ⟨(f z - asComplex w)/(f b - asComplex w),
    div_ne_zero (sub_ne_zero.mpr (lift_not_omitted w hw z))
      (sub_ne_zero.mpr (lift_not_omitted w hw b))⟩,
    ((hf.sub continuous_const).div continuous_const
      (fun _ => sub_ne_zero.mpr (lift_not_omitted w hw b))).subtype_mk _⟩

theorem windMap_base (b : LiftSpace) (w : RP) (hw : ¬ Legal (cover w)) :
    windMap b w hw b = one := by
  apply Subtype.ext
  exact div_self (sub_ne_zero.mpr (lift_not_omitted w hw b))

noncomputable def liftedWindHom (b : LiftSpace) (w : RP) (hw : ¬ Legal (cover w)) :
    FundamentalGroup LiftSpace b →* FundamentalGroup Punctured one :=
  FundamentalGroup.mapOfEq (windMap b w hw) (windMap_base b w hw)

noncomputable def windCharacter (b : LiftSpace) (w : RP) (hw : ¬ Legal (cover w)) :
    commutator (FundamentalGroup S (projection b)) →* FundamentalGroup Punctured one :=
  (liftedWindHom b w hw).comp (commutatorLiftHom b)

theorem liftedWindHom_mk_null (b : LiftSpace) (w : RP) (hw : ¬ Legal (cover w))
    (Γ : Path b b) (h : ((windMap b w hw).comp (Γ : C(unitInterval, LiftSpace))).HomotopicRel
      (ContinuousMap.const _ one) ({0, 1} : Set unitInterval)) :
    liftedWindHom b w hw (Path.Homotopic.Quotient.mk Γ) = 1 := by
  rw [liftedWindHom, FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast, FundamentalGroup.one_def, ← Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.eq]
  exact h

end S65Prism
namespace S65Prism

open OMA.S_mo_38413 Set
open scoped unitInterval

theorem gauge_on_right {u : ℝ} (h : |u| ≤ 1/5) : gauge (1,u) = 2/15 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  norm_num [gauge]
  constructor <;> linarith

theorem puncture_coordinates {q : Square × Square} (h : TorusPuncture q) :
    ∃ (u v : ℝ), q.1.val = (1,u) ∧ |u| < 1/5 ∧ q.2.val = (v,1) ∧
      -(3/7) < v ∧ v < -(1/7) := by
  obtain ⟨ht, hxy⟩ := h
  let r := torusRadius q
  let x := (torusRead q).1.1
  let y := (torusRead q).1.2
  have hr : 0 < r := (by norm_num : (0 : ℝ) < 1/2).trans_le (torusRadius_bounds q).1
  change inOpenSquare 1 (x,y) at hxy
  norm_num [inOpenSquare] at hxy
  obtain ⟨hx0, hx1, hy0, hy1⟩ := hxy
  have hx : x - 3/2 = r * q.1.val.1 := by dsimp [x, r, torusRead]; ring
  have hy : y - 3/2 = r * q.1.val.2 := by dsimp [y, r, torusRead]; ring
  have hrad : r = x - 3/2 := by
    have hh := normInf_scale r hr.le q.1.val
    rw [q.1.property, mul_one, ← hx, ← hy] at hh
    have hxa : 0 ≤ x - 3/2 := by linarith
    have hya : |y - 3/2| ≤ x - 3/2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rwa [normInf, abs_of_nonneg hxa, max_eq_left hya, eq_comm] at hh
  have hxv : q.1.val.1 = 1 := by
    have he : r * 1 = r * q.1.val.1 := by simpa [← hrad] using hx
    exact ((mul_left_cancel_iff_of_pos hr).mp he).symm
  have hyv : |q.1.val.2| < 1/5 := by
    apply (mul_lt_mul_iff_right₀ hr).mp
    calc
      r * |q.1.val.2| = |y - 3/2| := by rw [hy, abs_mul, abs_of_pos hr]
      _ < r * (1/5) := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdir : q.1.val = (1,q.1.val.2) := Prod.ext hxv rfl
  have hg : gauge q.1.val = 2/15 := hdir ▸ gauge_on_right hyv.le
  have hrad' : r = 1/2 + ((q.2.val.1 + 1)/2) * (15/2 - 1/2) := by
    simp [r, torusRadius, hg]
  have hz : q.2.val.2 = 1 := by
    change (q.2.val.2 + 1) / 2 = 1 at ht
    linarith
  refine ⟨q.1.val.2, q.2.val.1, hdir, hyv, Prod.ext rfl hz, ?_, ?_⟩
  · linarith
  · linarith

theorem normalized_circle_coords {q : Circle} {r : ℝ} (hr : 0 < r) {z : RP}
    (hn : normInf z = 1) (he : (q : ℂ).re = r * z.1) (hi : (q : ℂ).im = r * z.2) :
    (circleToSquare q).val = z := by
  have hnorm : circleNormInf q = r := by
    rw [circleNormInf, he, hi, normInf_scale _ hr.le z, hn, mul_one]
  change ((circleNormInf q)⁻¹ * (q : ℂ).re, (circleNormInf q)⁻¹ * (q : ℂ).im) = z
  rw [hnorm, he, hi, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul, one_mul]

theorem circle_re (t : ℝ) : (Circle.exp t : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

theorem circle_im (t : ℝ) : (Circle.exp t : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

theorem square_at_arctan (u : ℝ) (hu : |u| ≤ 1) :
    (circleToSquare (Circle.exp (Real.arctan u))).val = (1,u) := by
  let r := (Real.sqrt (1 + u ^ 2))⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  apply normalized_circle_coords hr
  · simp [normInf, max_eq_left hu]
  · rw [circle_re, Real.cos_arctan]
    simp [r, one_div]
  · rw [circle_im, Real.sin_arctan]
    simp [r, div_eq_mul_inv, mul_comm]

theorem square_at_top (u : ℝ) (hu : |u| ≤ 1) :
    (circleToSquare (Circle.exp (Real.pi / 2 - Real.arctan u))).val = (u,1) := by
  let r := (Real.sqrt (1 + u ^ 2))⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  apply normalized_circle_coords hr
  · simp [normInf, max_eq_right hu]
  · rw [circle_re, Real.cos_pi_div_two_sub, Real.sin_arctan]
    simp [r, div_eq_mul_inv, mul_comm]
  · rw [circle_im, Real.sin_pi_div_two_sub, Real.cos_arctan]
    simp [r, one_div]

noncomputable def β (v : ℝ) : ℝ := Real.pi / 2 - Real.arctan v

noncomputable def θmid : ℝ := β (-(2/7))

noncomputable def θbase : ℝ := β (-(3/7))

noncomputable def radialAngle : ℝ := Real.pi / 2

noncomputable def translation : RP := (2 * Real.pi, 0)

noncomputable def puncture : RP := (0, θmid)

noncomputable def baseLift : RP := (0, θbase)

theorem puncture_angle_data (z : RP) (h : ¬ Legal (cover z)) :
    ∃ (u v : ℝ) (m n : ℤ), |u| < 1/5 ∧ -(3/7) < v ∧ v < -(1/7) ∧
      z.1 = Real.arctan u + m * (2 * Real.pi) ∧ z.2 = β v + n * (2 * Real.pi) := by
  classical
  have hp : TorusPuncture (circlesToSquares (cover z)) := by
    exact Classical.not_not.mp h
  obtain ⟨u,v,hu,hu',hv,hvl,hvu⟩ := puncture_coordinates hp
  have hc : Circle.exp z.1 = Circle.exp (Real.arctan u) := by
    apply squareHomeo.symm.injective
    apply Subtype.ext
    have hh : (circleToSquare (Circle.exp z.1)).val = (1,u) := hu
    exact hh.trans (square_at_arctan u (by linarith)).symm
  have hcv : Circle.exp z.2 = Circle.exp (β v) := by
    apply squareHomeo.symm.injective
    apply Subtype.ext
    have hh : (circleToSquare (Circle.exp z.2)).val = (v,1) := hv
    have hav : |v| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact hh.trans (square_at_top v hav).symm
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hc
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp hcv
  exact ⟨u,v,m,n,hu',hvl,hvu,hm,hn⟩

theorem arctan_small {u : ℝ} (hu : |u| < 1) : |Real.arctan u| < Real.pi / 4 := by
  obtain ⟨hl,hh⟩ := abs_lt.mp hu
  have hlo := Real.arctan_strictMono hl
  have hhi := Real.arctan_strictMono hh
  simp at hlo hhi
  exact abs_lt.mpr ⟨hlo,hhi⟩

theorem beta_mid_small (v : ℝ) (h₁ : -1 < v) (h₂ : v < 0) :
    |β v - θmid| < Real.pi / 4 := by
  have hv := abs_lt.mp (arctan_small (u := v) (abs_lt.mpr ⟨h₁, by linarith⟩))
  have hx := abs_lt.mp (arctan_small (u := -(2/7)) (by norm_num))
  have hvn := Real.arctan_lt_zero.mpr h₂
  have hxn := Real.arctan_lt_zero.mpr (show -(2/7 : ℝ) < 0 by norm_num)
  unfold θmid β
  exact abs_lt.mpr ⟨by linarith [hv.1, hv.2, hx.1, hx.2], by linarith [hv.1, hv.2, hx.1, hx.2]⟩

theorem period_coeff_zero {k : ℤ} (h : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi) :
    k = 0 := by
  by_contra hk
  have hki : 1 ≤ |k| := Int.one_le_abs hk
  have hkr : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hki
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
  exact h.not_ge (by simpa using mul_le_mul_of_nonneg_right hkr (by positivity : 0 ≤ 2 * Real.pi))

theorem abs_difference (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

theorem horizontal_legal (x : ℝ) : Legal (cover (x, θbase)) := by
  by_contra h
  obtain ⟨u,v,m,n,hu,hv₁,hv₂,hm,hn⟩ := puncture_angle_data (x, θbase) h
  change θbase = β v + (n : ℝ) * (2 * Real.pi) at hn
  have hv := beta_mid_small v (by linarith) (by linarith)
  have hb := beta_mid_small (-(3/7)) (by norm_num) (by norm_num)
  change |θbase - θmid| < Real.pi / 4 at hb
  have hdiff : |(n : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
    rw [show (n : ℝ) * (2 * Real.pi) = (θbase - θmid) - (β v - θmid) by linarith]
    exact (abs_difference _ _).trans_lt (by linarith [Real.pi_pos])
  have hn0 := period_coeff_zero hdiff
  have hlt : β v < θbase := by
    have hh := Real.arctan_strictMono hv₁
    unfold θbase β
    linarith
  simp [hn0] at hn
  linarith

theorem ring_legal {z : RP} (h : normInf (z.1, z.2 - θmid) = radialAngle) : Legal (cover z) := by
  by_contra hbad
  obtain ⟨u,v,m,n,hu,hv₁,hv₂,hm,hn⟩ := puncture_angle_data z hbad
  have ha := arctan_small (u := u) (by linarith)
  have hb := beta_mid_small v (by linarith) (by linarith)
  have hx : |z.1| ≤ radialAngle :=
    (le_max_left |z.1| |z.2 - θmid|).trans_eq h
  have hy : |z.2 - θmid| ≤ radialAngle :=
    (le_max_right |z.1| |z.2 - θmid|).trans_eq h
  have hm0 : m = 0 := period_coeff_zero (by
    rw [show (m : ℝ) * (2 * Real.pi) = z.1 - Real.arctan u by linarith]
    exact (abs_difference _ _).trans_lt (by unfold radialAngle at hx; linarith [Real.pi_pos]))
  have hn0 : n = 0 := period_coeff_zero (by
    rw [show (n : ℝ) * (2 * Real.pi) = (z.2 - θmid) - (β v - θmid) by linarith]
    exact (abs_difference _ _).trans_lt (by unfold radialAngle at hy; linarith [Real.pi_pos]))
  simp [hm0] at hm
  simp [hn0] at hn
  rw [normInf, hm, hn] at h
  have hlt : max |Real.arctan u| |β v - θmid| < radialAngle := by
    apply max_lt_iff.mpr
    unfold radialAngle
    constructor <;> linarith [Real.pi_pos]
  exact hlt.ne h

theorem vertical_legal {y : ℝ} (hlo : θbase ≤ y) (hhi : y ≤ θmid + radialAngle) :
    Legal (cover (0,y)) := by
  by_contra h
  obtain ⟨u,v,m,n,hu,hv₁,hv₂,hm,hn⟩ := puncture_angle_data (0,y) h
  change y = β v + (n : ℝ) * (2 * Real.pi) at hn
  have hbase : θmid < θbase := by
    have hr := Real.arctan_strictMono (show -(3/7 : ℝ) < -(2/7) by norm_num)
    unfold θmid θbase β
    linarith
  have hx : |y-θmid| ≤ radialAngle := by
    apply abs_le.mpr
    unfold radialAngle at *
    constructor <;> linarith [Real.pi_pos]
  have hb := beta_mid_small v (by linarith) (by linarith)
  have hn0 : n = 0 := period_coeff_zero (by
    rw [show (n : ℝ) * (2 * Real.pi) = (y - θmid) - (β v - θmid) by linarith]
    exact (abs_difference _ _).trans_lt (by unfold radialAngle at hx; linarith [Real.pi_pos]))
  have hlt : β v < θbase := by
    have hh := Real.arctan_strictMono hv₁
    unfold θbase β
    linarith
  simp [hn0] at hn
  linarith

theorem vertical_trace {a : ℝ} (ha₁ : -(3/7) ≤ a) (ha₂ : a ≤ -(2/7)) :
    torusRead (circlesToSquares (cover (0, β a))) =
      ((2 + (a + 1) * (7/2), 3/2), 1) := by
  have hA : (circleToSquare (Circle.exp 0)).val = (1,0) := by
    simpa using square_at_arctan 0 (by norm_num)
  have hB : (circleToSquare (Circle.exp (β a))).val = (a,1) :=
    square_at_top a (abs_le.mpr ⟨by linarith, by linarith⟩)
  let q := circlesToSquares (cover (0, β a))
  have h₁ : q.1.val = (1,0) := hA
  have h₂ : q.2.val = (a,1) := hB
  change torusRead q = _
  unfold torusRead torusRadius
  rw [h₁, h₂]
  norm_num [gauge, max_def]
  ring

theorem interior_puncture_trace {a : ℝ} (ha₁ : -(3/7) < a) (ha₂ : a ≤ -(2/7)) :
    ¬ Legal (cover (0, β a)) := by
  intro h
  apply h
  unfold TorusPuncture
  rw [vertical_trace ha₁.le ha₂]
  norm_num [inOpenSquare]
  constructor <;> linarith

theorem puncture_omitted : ¬ Legal (cover puncture) :=
  interior_puncture_trace (by norm_num) le_rfl

noncomputable def boundaryLift : LiftSpace := ⟨baseLift, horizontal_legal 0⟩

theorem boundaryLift_on_boundary : projection boundaryLift ∈ surfaceBoundary 1 1 := by
  change punctureRimPoint 1 1 (torusRead (circlesToSquares (cover baseLift)))
  change punctureRimPoint 1 1 (torusRead (circlesToSquares (cover (0, β (-(3/7))))))
  rw [vertical_trace le_rfl (by norm_num)]
  norm_num [punctureRimPoint, onSquareRim, inOpenSquare, Fin.exists_fin_one]

end S65Prism
namespace S65Prism

open OMA.S_mo_38413 Set S65Winding
open scoped unitInterval

theorem cover_translate (z : RP) : cover (z + translation) = cover z := by
  apply Prod.ext
  · exact Circle.periodic_exp z.1
  · change Circle.exp (z.2 + 0) = Circle.exp z.2
    rw [add_zero]

noncomputable def shift (z : LiftSpace) : LiftSpace :=
  ⟨z.val + translation, by rw [cover_translate]; exact z.property⟩

theorem shift_continuous : Continuous shift :=
  (continuous_subtype_val.add continuous_const).subtype_mk _

theorem projection_shift (z : LiftSpace) : projection (shift z) = projection z := by
  apply puncturedTorusHomeo.injective
  apply Subtype.ext
  change ambientMap (projection (shift z)) = ambientMap (projection z)
  simp [ambient_projection, shift, cover_translate]

noncomputable def far : RP := puncture + translation

theorem far_omitted : ¬ Legal (cover far) := by
  rw [far, cover_translate]
  exact puncture_omitted

theorem translation_ne_zero : asComplex translation ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  change 2 * Real.pi = 0 at he
  linarith [Real.pi_pos]

theorem asComplex_add (x y : RP) : asComplex (x + y) = asComplex x + asComplex y := by
  apply Complex.ext <;> rfl

noncomputable def puncturePath : C(unitInterval, RP) :=
  ⟨fun t => (0, β (-(3/7) + (t : ℝ) / 7)) + translation, by
    have hc : Continuous β := continuous_const.sub Real.continuous_arctan
    exact (continuous_const.prodMk (hc.comp (continuous_const.add
      (continuous_subtype_val.div_const 7)))).add continuous_const⟩

theorem puncturePath_zero : puncturePath 0 = baseLift + translation := by
  change (0, β (-(3/7) + (0 : ℝ) / 7)) + translation = (0, β (-(3/7))) + translation
  norm_num

theorem puncturePath_one : puncturePath 1 = far := by
  change (0, β (-(3/7) + (1 : ℝ) / 7)) + translation = (0, β (-(2/7))) + translation
  rw [show -(3/7 : ℝ) + 1/7 = -(2/7) by norm_num]

theorem puncture_real_parameter (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    ¬ Legal (cover ((0, β (-(3/7) + r / 7)) + translation)) := by
  rw [cover_translate]
  exact interior_puncture_trace (a := -(3/7) + r / 7)
    (by linarith only [hr]) (by linarith only [hr'])

theorem puncturePath_omitted (t : unitInterval) (ht : t ≠ 0) : ¬ Legal (cover (puncturePath t)) := by
  have ht' : 0 < (t : ℝ) := by
    refine lt_of_le_of_ne t.property.1 ?_
    intro h
    apply ht
    exact Subtype.ext h.symm
  exact puncture_real_parameter (t : ℝ) ht' t.property.2

theorem windCharacter_of_lift (b : LiftSpace) (w : RP) (hw : ¬ Legal (cover w))
    (a : commutator (FundamentalGroup S (projection b))) (Γ : Path b b)
    (hΓ : projectionHom b (Path.Homotopic.Quotient.mk Γ) = a.val) :
    windCharacter b w hw a = liftedWindHom b w hw (Path.Homotopic.Quotient.mk Γ) := by
  have h := (projectionHom_injective b) ((projection_lift b a).trans hΓ.symm)
  exact congrArg (liftedWindHom b w hw) h

/-- A simple projected loop cannot hit its nonzero translate. Move the puncture
from the translated basepoint into the translated hole. -/
theorem simple_winding_vanishes
    (a : commutator (FundamentalGroup S (projection boundaryLift)))
    (ha : a.val ∈ torusLoopClasses (projection boundaryLift)) :
    windCharacter boundaryLift far far_omitted a = 1 := by
  obtain ⟨γ,hγ,_,he⟩ := ha
  have hc : (Path.Homotopic.Quotient.mk γ : FundamentalGroup S (projection boundaryLift)) ∈
      commutator (FundamentalGroup S (projection boundaryLift)) := he.symm ▸ a.property
  obtain ⟨Γ,hΓ⟩ := closed_lift boundaryLift γ hc
  have hProj : projectionHom boundaryLift (Path.Homotopic.Quotient.mk Γ) = a.val := by
    change (Path.Homotopic.Quotient.mk Γ).map projectionMap = _
    rw [← Path.Homotopic.Quotient.mk_map, ← he]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hΓ))
  rw [windCharacter_of_lift _ _ _ a Γ hProj]
  apply liftedWindHom_mk_null
  let f : C(unitInterval, ℂ) :=
    ⟨fun t => asComplex (Γ t).val,
      (asComplex_continuous.comp continuous_subtype_val).comp Γ.continuous⟩
  have hf : f 1 = f 0 := by change asComplex (Γ 1).val = asComplex (Γ 0).val; simp
  have hz : f 0 = asComplex baseLift := by change asComplex (Γ 0).val = _; rw [Γ.source]; rfl
  let P (z : ℂ) := cover (z.re,z.im)
  have hp (z : ℂ) : P (z + asComplex translation) = P z := cover_translate (z.re,z.im)
  have hsim (s t : unitInterval) : P (f s) = P (f t) →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    intro heq
    apply hγ s t
    apply ambientMap_injective
    rw [← hΓ s, ← hΓ t, ambient_projection, ambient_projection]
    exact heq
  have hdis := disjoint_translate_of_simple P f (asComplex translation) translation_ne_zero hp hf hsim
  let g : C(unitInterval, ℂ) := (⟨asComplex, asComplex_continuous⟩ : C(RP, ℂ)).comp puncturePath
  have hg (s t : unitInterval) : f t ≠ g s := by
    by_cases h : s = 0
    · subst s
      change f t ≠ asComplex (puncturePath 0)
      rw [puncturePath_zero, asComplex_add, ← hz]
      exact hdis 0 t
    · exact lift_not_omitted (puncturePath s) (puncturePath_omitted s h) (Γ t)
  have hg₀ : g 0 = f 0 + asComplex translation := by
    change asComplex (puncturePath 0) = _
    rw [puncturePath_zero, asComplex_add, hz]
  have hg₁ : g 1 = asComplex far := congrArg asComplex puncturePath_one
  have hm := moving_puncture f g hg hf
  have hnull := shifted_loop_null f _ translation_ne_zero hdis hf
  have h' : (normalized f (asComplex far) (fun t => lift_not_omitted far far_omitted (Γ t))).HomotopicRel
      (ContinuousMap.const _ one) ({0, 1} : Set unitInterval) := by
    have eqnorm {x y : ℂ} (e : x = y) (hx : ∀ t, f t ≠ x) (hy : ∀ t, f t ≠ y) :
        normalized f x hx = normalized f y hy := by subst y; rfl
    rw [eqnorm hg₀ (hg 0) (hdis 0),
      eqnorm hg₁ (hg 1) (fun t => lift_not_omitted far far_omitted (Γ t))] at hm
    exact hm.symm.trans hnull
  convert h' using 1
  ext t
  change (asComplex (Γ t).val - asComplex far) / (asComplex boundaryLift.val - asComplex far) =
    (asComplex (Γ t).val - asComplex far) / (asComplex (Γ 0).val - asComplex far)
  rw [Γ.source]

noncomputable def horizontal : Path boundaryLift (shift boundaryLift) :=
  ⟨⟨fun t => ⟨((t : ℝ) * (2 * Real.pi), θbase), horizontal_legal _⟩,
    ((continuous_subtype_val.mul continuous_const).prodMk continuous_const).subtype_mk _⟩,
    Subtype.ext (by change ((0 : ℝ) * (2 * Real.pi), θbase) = (0,θbase); simp),
    Subtype.ext (by change ((1 : ℝ) * (2 * Real.pi), θbase) = (0,θbase) + (2*Real.pi,0); simp)⟩

theorem radialAngle_pos : 0 < radialAngle := by unfold radialAngle; positivity

theorem θbase_between : θmid < θbase ∧ θbase < θmid + radialAngle := by
  have hh : θmid < θbase := by
    have h := Real.arctan_strictMono (show -(3/7 : ℝ) < -(2/7) by norm_num)
    unfold θbase θmid β
    linarith
  have hb := beta_mid_small (-(3/7)) (by norm_num) (by norm_num)
  change |θbase - θmid| < Real.pi / 4 at hb
  exact ⟨hh, by unfold radialAngle; linarith [le_abs_self (θbase - θmid), Real.pi_pos]⟩

noncomputable def north : LiftSpace :=
  ⟨(0,θmid + radialAngle), vertical_legal θbase_between.2.le le_rfl⟩

noncomputable def vertical : Path boundaryLift north := by
  let y (t : unitInterval) := θbase + (t : ℝ) * (θmid + radialAngle - θbase)
  have hlo (t : unitInterval) : θbase ≤ y t := by
    unfold y
    linarith [mul_nonneg t.property.1 (sub_nonneg.mpr θbase_between.2.le)]
  have hhi (t : unitInterval) : y t ≤ θmid + radialAngle := by
    unfold y
    nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr θbase_between.2.le)]
  have hy : Continuous y := continuous_const.add (continuous_subtype_val.mul continuous_const)
  refine ⟨⟨fun t => ⟨(0,y t), vertical_legal (hlo t) (hhi t)⟩,
    (continuous_const.prodMk hy).subtype_mk _⟩, ?_, ?_⟩
  · apply Subtype.ext
    change (0, θbase + (0 : ℝ) * (θmid + radialAngle - θbase)) = (0,θbase)
    simp
  · apply Subtype.ext
    change (0, θbase + (1 : ℝ) * (θmid + radialAngle - θbase)) = (0,θmid+radialAngle)
    apply Prod.ext <;> dsimp <;> ring

noncomputable def ringDirection (t : unitInterval) : Square :=
  circleToSquare (Circle.exp (Real.pi / 2 + (t : ℝ) * (2 * Real.pi)))

theorem ringDirection_continuous : Continuous ringDirection :=
  circleToSquare_continuous.comp (Circle.isCoveringMap_exp.continuous.comp
    (continuous_const.add (continuous_subtype_val.mul continuous_const)))

theorem ringDirection_zero : (ringDirection 0).val = (0,1) := by
  have h := square_at_top 0 (by norm_num)
  simpa [ringDirection] using h

theorem ringDirection_one : (ringDirection 1).val = (0,1) := by
  change (circleToSquare (Circle.exp (Real.pi / 2 + (1 : ℝ) * (2 * Real.pi)))).val = _
  rw [one_mul, Circle.periodic_exp]
  have h := square_at_top 0 (by norm_num)
  simpa using h

noncomputable def ringPosition (t : unitInterval) : RP :=
  (radialAngle * (ringDirection t).val.1, θmid + radialAngle * (ringDirection t).val.2)

theorem ringPosition_norm (t : unitInterval) :
    normInf ((ringPosition t).1, (ringPosition t).2 - θmid) = radialAngle := by
  unfold ringPosition
  dsimp only
  rw [add_sub_cancel_left, normInf_scale _ radialAngle_pos.le (ringDirection t).val,
    (ringDirection t).property, mul_one]

theorem ringPosition_continuous : Continuous ringPosition := by
  have hc := continuous_subtype_val.comp ringDirection_continuous
  exact (continuous_const.mul hc.fst).prodMk (continuous_const.add (continuous_const.mul hc.snd))

noncomputable def ringLoop : Path north north :=
  ⟨⟨fun t => ⟨ringPosition t, ring_legal (ringPosition_norm t)⟩,
    ringPosition_continuous.subtype_mk _⟩,
    Subtype.ext (by change ringPosition 0 = (0, θmid + radialAngle); simp [ringPosition,ringDirection_zero]),
    Subtype.ext (by change ringPosition 1 = (0, θmid + radialAngle); simp [ringPosition,ringDirection_one])⟩

noncomputable def nearMeridian : Path boundaryLift boundaryLift :=
  (vertical.trans ringLoop).trans vertical.symm

theorem nearMeridian_re (t : unitInterval) : (nearMeridian t).val.1 < 2 * Real.pi := by
  have hvert (t : unitInterval) : (vertical t).val.1 = 0 := rfl
  have hring (t : unitInterval) : (ringLoop t).val.1 ≤ radialAngle := by
    have h : (ringDirection t).val.1 ≤ 1 :=
      (le_abs_self _).trans (square_bounds (ringDirection t)).1
    change radialAngle * (ringDirection t).val.1 ≤ radialAngle
    simpa using mul_le_mul_of_nonneg_left h radialAngle_pos.le
  have h := mem_range_self (f := nearMeridian) t
  change nearMeridian t ∈ range ((vertical.trans ringLoop).trans vertical.symm) at h
  rw [Path.trans_range, Path.trans_range, Path.symm_range] at h
  rcases h with (⟨s,hs⟩ | ⟨s,hs⟩) | ⟨s,hs⟩
  · rw [← hs, hvert]
    positivity
  · rw [← hs]
    exact (hring s).trans_lt (by unfold radialAngle; linarith [Real.pi_pos])
  · rw [← hs, hvert]
    positivity

end S65Prism
namespace S65Prism

open OMA.S_mo_38413 Set S65Winding
open scoped unitInterval commutatorElement

theorem exp_loop_not_null {x : Punctured} (γ : Path x x) (F : C(unitInterval, ℂ))
    (hF : ∀ t, Complex.exp (F t) = (γ t).val) (hne : F 1 ≠ F 0) :
    Path.Homotopic.Quotient.mk γ ≠ Path.Homotopic.Quotient.refl x := by
  intro he
  rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq] at he
  let E (z : ℂ) : Punctured := ⟨z.exp, z.exp_ne_zero⟩
  have cov : IsCoveringMap E := Complex.isCoveringMap_exp
  have hl (t : unitInterval) : E (F t) = γ t := Subtype.ext (hF t)
  have he₀ : (γ : C(unitInterval, Punctured)) 0 = E (F 0) := (hl 0).symm
  have hr₀ : (ContinuousMap.const unitInterval x) 0 = E (F 0) := γ.source.symm.trans he₀
  have hL : F = cov.liftPath (γ : C(unitInterval, Punctured)) (F 0) he₀ :=
    (cov.eq_liftPath_iff' he₀).mpr ⟨funext hl, rfl⟩
  have hR := cov.liftPath_apply_one_eq_of_homotopicRel he (F 0) he₀ hr₀
  apply hne
  calc
    F 1 = cov.liftPath (γ : C(unitInterval, Punctured)) (F 0) he₀ 1 :=
      congrArg (fun q : C(unitInterval, ℂ) => q 1) hL
    _ = cov.liftPath (ContinuousMap.const unitInterval x) (F 0) hr₀ 1 := hR
    _ = F 0 := congrArg (fun q : C(unitInterval, ℂ) => q 1) (cov.liftPath_const hr₀)

noncomputable def W : C(LiftSpace, Punctured) := windMap boundaryLift far far_omitted

noncomputable def speed (t : unitInterval) : ℝ := (t : ℝ) * (2 * Real.pi)

noncomputable def ringScale (t : unitInterval) : ℝ :=
  radialAngle * (circleNormInf (Circle.exp (Real.pi / 2 + speed t)))⁻¹

theorem ringScale_pos (t : unitInterval) : 0 < ringScale t :=
  mul_pos radialAngle_pos (inv_pos.mpr (circleNormInf_pos _))

theorem ringScale_continuous : Continuous ringScale := by
  have hc : Continuous circleNormInf := by unfold circleNormInf normInf; fun_prop
  have hs : Continuous speed := continuous_subtype_val.mul continuous_const
  have h : Continuous (fun t => circleNormInf (Circle.exp (Real.pi / 2 + speed t))) :=
    hc.comp (Circle.isCoveringMap_exp.continuous.comp (continuous_const.add hs))
  exact continuous_const.mul (h.inv₀ (fun t => (circleNormInf_pos (Circle.exp (Real.pi / 2 + speed t))).ne'))

theorem scale_one_eq_zero : ringScale 1 = ringScale 0 := by
  change radialAngle * (circleNormInf (Circle.exp (Real.pi / 2 + (1 : ℝ) * (2 * Real.pi))))⁻¹ =
    radialAngle * (circleNormInf (Circle.exp (Real.pi / 2 + (0 : ℝ) * (2 * Real.pi))))⁻¹
  rw [one_mul, zero_mul, add_zero, Circle.periodic_exp]

theorem circle_quarter : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
  apply Complex.ext
  · rw [circle_re, Real.cos_pi_div_two, Complex.I_re]
  · rw [circle_im, Real.sin_pi_div_two, Complex.I_im]

theorem circle_square_scale (q : Circle) :
    asComplex (circleToSquare q).val = (circleNormInf q)⁻¹ • (q : ℂ) := by
  apply Complex.ext <;> simp [asComplex, circleToSquare, Complex.real_smul, Complex.mul_re, Complex.mul_im]

theorem shifted_ring_offset (t : unitInterval) :
    asComplex (shift (ringLoop t)).val - asComplex far =
      (ringScale t : ℂ) * (Circle.exp (Real.pi / 2 + speed t) : ℂ) := by
  have h : asComplex (shift (ringLoop t)).val - asComplex far =
      radialAngle • asComplex (ringDirection t).val := by
    apply Complex.ext
    · change radialAngle * (ringDirection t).val.1 + 2 * Real.pi - (0 + 2 * Real.pi) =
        (radialAngle • asComplex (ringDirection t).val).re
      rw [Complex.real_smul, Complex.mul_re]
      simp [asComplex]
    · change θmid + radialAngle * (ringDirection t).val.2 + 0 - (θmid + 0) =
        (radialAngle • asComplex (ringDirection t).val).im
      rw [Complex.real_smul, Complex.mul_im]
      simp [asComplex]
  rw [h, ringDirection, circle_square_scale, smul_smul, ringScale, Complex.real_smul]
  rfl

noncomputable def Den : ℂ := asComplex boundaryLift.val - asComplex far

theorem Den_ne : Den ≠ 0 :=
  sub_ne_zero.mpr (lift_not_omitted far far_omitted boundaryLift)

/-- The logarithm lifted along the translated meridian gains one full turn. -/
theorem remote_ring_not_null :
    Path.Homotopic.Quotient.mk ((ringLoop.map shift_continuous).map W.continuous) ≠
      Path.Homotopic.Quotient.refl (W (shift north)) := by
  let K := Complex.I / Den
  have hK : K ≠ 0 := div_ne_zero Complex.I_ne_zero Den_ne
  have hlog : Continuous (fun t : unitInterval => Real.log (ringScale t)) :=
    ringScale_continuous.log (fun t => (ringScale_pos t).ne')
  let F : C(unitInterval, ℂ) :=
    ⟨fun t => Complex.log K + (Real.log (ringScale t) : ℂ) + (speed t : ℂ) * Complex.I, by
      have hs : Continuous speed := continuous_subtype_val.mul continuous_const
      exact (continuous_const.add (Complex.continuous_ofReal.comp hlog)).add
        ((Complex.continuous_ofReal.comp hs).mul continuous_const)⟩
  have hF (t : unitInterval) : Complex.exp (F t) = (W (shift (ringLoop t))).val := by
    change Complex.exp (Complex.log K + (Real.log (ringScale t) : ℂ) + (speed t : ℂ) * Complex.I) =
      (asComplex (shift (ringLoop t)).val - asComplex far) / Den
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log hK, ← Complex.ofReal_exp,
      Real.exp_log (ringScale_pos t), shifted_ring_offset, Circle.exp_add, Circle.coe_mul, circle_quarter,
      Circle.coe_exp]
    dsimp [K]
    ring
  have hne : F 1 ≠ F 0 := by
    intro he
    have hh := congrArg Complex.im he
    change (Complex.log K + (Real.log (ringScale 1) : ℂ) + (speed 1 : ℂ) * Complex.I).im =
      (Complex.log K + (Real.log (ringScale 0) : ℂ) + (speed 0 : ℂ) * Complex.I).im at hh
    simp [scale_one_eq_zero, speed, Complex.add_im, Complex.mul_im] at hh
  exact exp_loop_not_null _ F hF hne

theorem near_meridian_null :
    Path.Homotopic.Quotient.mk (nearMeridian.map W.continuous) =
      Path.Homotopic.Quotient.refl (W boundaryLift) := by
  rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]
  let f : C(unitInterval, ℂ) :=
    ⟨fun t => asComplex (nearMeridian t).val,
      (asComplex_continuous.comp continuous_subtype_val).comp nearMeridian.continuous⟩
  have hf : f 1 = f 0 := by change asComplex (nearMeridian 1).val = asComplex (nearMeridian 0).val; simp
  have hlt (t : unitInterval) : dot (1 : ℂ) (f t) < dot 1 (asComplex far) := by
    simpa [f, dot, asComplex, far, puncture, translation] using nearMeridian_re t
  change ((W.comp (nearMeridian : C(unitInterval, LiftSpace)))).HomotopicRel
    (ContinuousMap.const _ (W boundaryLift)) ({0, 1} : Set unitInterval)
  rw [show W boundaryLift = one from windMap_base boundaryLift far far_omitted]
  have hnull := outside_halfplane f 1 (asComplex far) hlt hf
  convert hnull using 1
  ext t
  change (asComplex (nearMeridian t).val - asComplex far) / Den =
    (asComplex (nearMeridian t).val - asComplex far) / (asComplex (nearMeridian 0).val - asComplex far)
  rw [nearMeridian.source]
  rfl

theorem whisker_not_null {X : Type*} [TopologicalSpace X] {x y : X}
    (a : Path.Homotopic.Quotient x y) (b : Path.Homotopic.Quotient y y)
    (hb : b ≠ Path.Homotopic.Quotient.refl y) :
    (a.trans b).trans a.symm ≠ Path.Homotopic.Quotient.refl x := by
  intro he
  apply hb
  have hh := congrArg (fun c : Path.Homotopic.Quotient x x => a.symm.trans (c.trans a)) he
  simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc a.symm a b] using hh

theorem remote_meridian_not_null :
    Path.Homotopic.Quotient.mk ((nearMeridian.map shift_continuous).map W.continuous) ≠
      Path.Homotopic.Quotient.refl (W (shift boundaryLift)) := by
  rw [nearMeridian]
  simp only [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]
  exact whisker_not_null _ _ remote_ring_not_null

noncomputable def commutatorPath : Path boundaryLift boundaryLift :=
  ((horizontal.trans (nearMeridian.map shift_continuous)).trans horizontal.symm).trans nearMeridian.symm

theorem quotient_symm_refl {X : Type*} [TopologicalSpace X] (x : X) :
    (Path.Homotopic.Quotient.refl x).symm = Path.Homotopic.Quotient.refl x := by
  rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]

theorem quotient_symm_symm {X : Type*} [TopologicalSpace X] {x y : X}
    (a : Path.Homotopic.Quotient x y) : a.symm.symm = a := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  change (Path.Homotopic.Quotient.mk p).symm.symm = Path.Homotopic.Quotient.mk p
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

theorem commutatorPath_not_null :
    Path.Homotopic.Quotient.mk (commutatorPath.map W.continuous) ≠
      Path.Homotopic.Quotient.refl (W boundaryLift) := by
  rw [commutatorPath]
  simp only [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, near_meridian_null, quotient_symm_refl,
    Path.Homotopic.Quotient.trans_refl]
  exact whisker_not_null _ _ remote_meridian_not_null

noncomputable def hProj : Path (projection boundaryLift) (projection boundaryLift) :=
  (horizontal.map projection_cover.continuous).cast rfl (projection_shift _).symm

noncomputable def mProj : Path (projection boundaryLift) (projection boundaryLift) :=
  nearMeridian.map projection_cover.continuous

theorem commutatorPath_projection :
    commutatorPath.map projection_cover.continuous =
      ((hProj.trans mProj).trans hProj.symm).trans mProj.symm := by
  unfold commutatorPath
  apply Path.ext
  funext t
  simp only [Path.map_coe, Path.cast_coe, Path.symm_apply, Path.trans_apply,
    Function.comp_apply, hProj, mProj]
  split_ifs <;> simp only [projection_shift]

theorem commutatorPath_in_commutator :
    projectionHom boundaryLift (Path.Homotopic.Quotient.mk commutatorPath) ∈
      commutator (FundamentalGroup S (projection boundaryLift)) := by
  let A : FundamentalGroup S (projection boundaryLift) := Path.Homotopic.Quotient.mk hProj
  let B : FundamentalGroup S (projection boundaryLift) := Path.Homotopic.Quotient.mk mProj
  have hp : projectionHom boundaryLift (Path.Homotopic.Quotient.mk commutatorPath) = ⁅B⁻¹,A⁻¹⁆ := by
    change (Path.Homotopic.Quotient.mk commutatorPath).map projectionMap = _
    rw [← Path.Homotopic.Quotient.mk_map]
    change Path.Homotopic.Quotient.mk (commutatorPath.map projection_cover.continuous) = _
    rw [commutatorPath_projection, commutatorElement_def]
    simp only [FundamentalGroup.inv_def, FundamentalGroup.mul_def, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, quotient_symm_symm, A, B,
      Path.Homotopic.Quotient.trans_assoc]
  rw [hp]
  rw [commutator_eq_closure]
  exact Subgroup.subset_closure (commutator_mem_commutatorSet _ _)

theorem lifted_commutator_nontrivial :
    liftedWindHom boundaryLift far far_omitted (Path.Homotopic.Quotient.mk commutatorPath) ≠ 1 := by
  intro h
  have hf := commutatorPath_not_null
  apply hf
  rw [liftedWindHom, FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast, FundamentalGroup.one_def, ← Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.eq] at h
  rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]
  change ((W.comp (commutatorPath : C(unitInterval, LiftSpace)))).HomotopicRel
    (ContinuousMap.const _ (W boundaryLift)) ({0, 1} : Set unitInterval)
  rw [show W boundaryLift = one from windMap_base boundaryLift far far_omitted]
  exact h

theorem sprint_disproof : ¬ (@OMA.S_mo_38413.claim) := by
  apply disproof_of_character (projection boundaryLift) boundaryLift_on_boundary
    (windCharacter boundaryLift far far_omitted) simple_winding_vanishes
  let a : commutator (FundamentalGroup S (projection boundaryLift)) :=
    ⟨projectionHom boundaryLift (Path.Homotopic.Quotient.mk commutatorPath),
      commutatorPath_in_commutator⟩
  refine ⟨a, ?_⟩
  rw [windCharacter_of_lift _ _ _ a commutatorPath rfl]
  exact lifted_commutator_nontrivial

end S65Prism

theorem OMA.disproof : ¬ (@OMA.S_mo_38413.claim) := S65Prism.sprint_disproof
