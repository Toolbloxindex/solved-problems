import OMAStatements.S_mo_348654

open OMA.S_mo_348654
open scoped ContDiff

namespace OMA.Mo348654

noncomputable def coords : Ambient ≃L[ℝ] (Fin 3 → ℝ) :=
  EuclideanSpace.equiv (Fin 3) ℝ

noncomputable def xyz (a b c : ℝ) : Ambient :=
  coords.symm ![a, b, c]

@[simp] lemma xyz_zero (a b c : ℝ) : coords (xyz a b c) 0 = a := rfl
@[simp] lemma xyz_one (a b c : ℝ) : coords (xyz a b c) 1 = b := rfl
@[simp] lemma xyz_two (a b c : ℝ) : coords (xyz a b c) 2 = c := rfl

lemma xyz_ext (x y : Ambient) (h0 : coords x 0 = coords y 0)
    (h1 : coords x 1 = coords y 1) (h2 : coords x 2 = coords y 2) : x = y := by
  apply coords.injective
  funext i
  fin_cases i <;> assumption

lemma xyz_eta (x : Ambient) : xyz (coords x 0) (coords x 1) (coords x 2) = x := by
  apply xyz_ext <;> simp

noncomputable def energy (x : Ambient) : ℝ :=
  coords x 0 ^ 2 + coords x 1 ^ 2 + coords x 2 ^ 2

lemma energy_nonneg (x : Ambient) : 0 ≤ energy x := by
  unfold energy
  positivity

lemma energy_pos {x : Ambient} (hx : x ≠ 0) : 0 < energy x := by
  by_contra! h
  have ha := sq_nonneg (coords x 0)
  have hb := sq_nonneg (coords x 1)
  have hc := sq_nonneg (coords x 2)
  unfold energy at h
  apply hx
  apply xyz_ext <;> simp <;> nlinarith

noncomputable def rot (θ : ℝ) (x : Ambient) : Ambient :=
  xyz (Real.cos θ * coords x 0 - Real.sin θ * coords x 1)
      (Real.sin θ * coords x 0 + Real.cos θ * coords x 1) (coords x 2)

lemma rot_energy (θ : ℝ) (x : Ambient) : energy (rot θ x) = energy x := by
  unfold energy rot
  simp only [xyz_zero, xyz_one, xyz_two]
  linear_combination
    (coords x 0 ^ 2 + coords x 1 ^ 2) * Real.sin_sq_add_cos_sq θ

lemma rot_add (s t : ℝ) (x : Ambient) : rot s (rot t x) = rot (s + t) x := by
  apply xyz_ext <;> simp [rot, Real.sin_add, Real.cos_add] <;> ring

@[simp] lemma rot_zero (x : Ambient) : rot 0 x = x := by
  apply xyz_ext <;> simp [rot]

noncomputable def lat (x : Ambient) : ℝ :=
  coords x 2 / Real.sqrt (energy x)

lemma rot_lat (θ : ℝ) (x : Ambient) : lat (rot θ x) = lat x := by
  simp only [lat, rot_energy]
  rfl

noncomputable def twist (t : ℝ) : Equiv.Perm Ambient where
  toFun x := rot (t * lat x) x
  invFun x := rot (-t * lat x) x
  left_inv x := by
    dsimp
    rw [rot_lat, rot_add]
    convert rot_zero x using 2; ring
  right_inv x := by
    dsimp
    rw [rot_lat, rot_add]
    convert rot_zero x using 2; ring

noncomputable def halfX : Equiv.Perm Ambient where
  toFun x := xyz (coords x 0) (-coords x 1) (-coords x 2)
  invFun x := xyz (coords x 0) (-coords x 1) (-coords x 2)
  left_inv x := by apply xyz_ext <;> simp
  right_inv x := by apply xyz_ext <;> simp

noncomputable def halfY : Equiv.Perm Ambient where
  toFun x := xyz (-coords x 0) (coords x 1) (-coords x 2)
  invFun x := xyz (-coords x 0) (coords x 1) (-coords x 2)
  left_inv x := by apply xyz_ext <;> simp
  right_inv x := by apply xyz_ext <;> simp

@[simp] lemma halfX_lat (x : Ambient) : lat (halfX x) = -lat x := by
  simp [lat, energy, halfX, neg_div]

@[simp] lemma halfY_lat (x : Ambient) : lat (halfY x) = -lat x := by
  simp [lat, energy, halfY, neg_div]

lemma halfX_rot (θ : ℝ) (x : Ambient) : halfX (rot θ x) = rot (-θ) (halfX x) := by
  apply xyz_ext <;> simp [halfX, rot] <;> ring

lemma halfY_rot (θ : ℝ) (x : Ambient) : halfY (rot θ x) = rot (-θ) (halfY x) := by
  apply xyz_ext <;> simp [halfY, rot] <;> ring

lemma halfX_commute_twist (t : ℝ) : Commute halfX (twist t) := by
  show halfX * twist t = twist t * halfX
  apply Equiv.ext
  intro x
  change halfX (rot (t * lat x) x) = rot (t * lat (halfX x)) (halfX x)
  rw [halfX_rot, halfX_lat, mul_neg]

lemma halfY_commute_twist (t : ℝ) : Commute halfY (twist t) := by
  show halfY * twist t = twist t * halfY
  apply Equiv.ext
  intro x
  change halfY (rot (t * lat x) x) = rot (t * lat (halfY x)) (halfY x)
  rw [halfY_rot, halfY_lat, mul_neg]

lemma halfX_commute_halfY : Commute halfX halfY := by
  show halfX * halfY = halfY * halfX
  apply Equiv.ext
  intro x
  apply xyz_ext <;> simp [halfX, halfY, Equiv.Perm.mul_apply]

lemma halfX_mul_self : halfX * halfX = 1 := by
  apply Equiv.ext
  intro x
  apply xyz_ext <;> simp [halfX, Equiv.Perm.mul_apply]

lemma halfY_mul_self : halfY * halfY = 1 := by
  apply Equiv.ext
  intro x
  apply xyz_ext <;> simp [halfY, Equiv.Perm.mul_apply]

lemma twist_sq (t : ℝ) : twist t * twist t = twist (2 * t) := by
  apply Equiv.ext
  intro x
  change rot (t * lat (rot (t * lat x) x)) (rot (t * lat x) x) = _
  rw [rot_lat, rot_add]
  change rot (t * lat x + t * lat x) x = rot (2 * t * lat x) x
  congr 1
  ring

lemma twist_two_ne_one : twist 2 ≠ 1 := by
  intro h
  let x := xyz 1 0 1
  have hl : lat x = 1 / Real.sqrt 2 := by
    norm_num [x, lat, energy]
  have hb : 1 < Real.sqrt (2 : ℝ) := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn := Real.sqrt_nonneg (2 : ℝ)
    nlinarith
  have ha : 0 < 2 * lat x := by rw [hl]; positivity
  have hc : 2 * lat x < Real.pi := by
    rw [hl, ← mul_div_assoc]
    have hlt : 2 * 1 / Real.sqrt 2 < 2 := by
      exact (div_lt_iff₀ (by linarith)).2 (by linarith)
    linarith [Real.pi_gt_three]
  have he := congrArg (fun f : Equiv.Perm Ambient => coords (f x) 1) h
  change coords (rot (2 * lat x) x) 1 = coords x 1 at he
  simp [x, rot] at he
  exact (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ha hc)) he

lemma twisted_commute (t : ℝ) : Commute (halfX * twist t) (halfY * twist t) :=
  ((halfX_commute_halfY.mul_right (halfX_commute_twist t)).mul_left
    ((halfY_commute_twist t).symm.mul_right (Commute.refl _)))

lemma twisted_orderX : orderOf (halfX * twist 1) ≠ 2 := by
  intro h
  have he := pow_orderOf_eq_one (halfX * twist 1)
  rw [h, (halfX_commute_twist 1).mul_pow 2, pow_two halfX, pow_two (twist 1),
    halfX_mul_self, one_mul, twist_sq, mul_one] at he
  exact twist_two_ne_one he

lemma twisted_orderY : orderOf (halfY * twist 1) ≠ 2 := by
  intro h
  have he := pow_orderOf_eq_one (halfY * twist 1)
  rw [h, (halfY_commute_twist 1).mul_pow 2, pow_two halfY, pow_two (twist 1),
    halfY_mul_self, one_mul, twist_sq, mul_one] at he
  exact twist_two_ne_one he

lemma norm_eq_energy (x : Ambient) : ‖x‖ = Real.sqrt (energy x) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

noncomputable def coord (i : Fin 3) : Ambient →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp coords.toContinuousLinearMap

@[simp] lemma coord_apply (i : Fin 3) (x : Ambient) : coord i x = coords x i := rfl
@[simp] lemma coord_smul (t : ℝ) (x : Ambient) (i : Fin 3) :
    coords (t • x) i = t * coords x i := by
  change coord i (t • x) = _
  simp only [map_smul, smul_eq_mul, coord_apply]

lemma energy_smul (t : ℝ) (x : Ambient) : energy (t • x) = t ^ 2 * energy x := by
  unfold energy
  simp only [coord_smul]
  ring

lemma lat_smul (t : ℝ) (ht : 0 < t) (x : Ambient) : lat (t • x) = lat x := by
  simp only [lat, coord_smul, ← norm_eq_energy, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  exact mul_div_mul_left _ _ (ne_of_gt ht)

lemma rot_smul (θ r : ℝ) (x : Ambient) : rot θ (r • x) = r • rot θ x := by
  apply xyz_ext
  · simp only [rot, xyz_zero, coord_smul]; ring
  · simp only [rot, xyz_one, coord_smul]; ring
  · simp only [rot, xyz_two, coord_smul]

lemma punctured_open : IsOpen punctured := isClosed_singleton.isOpen_compl

lemma contDiffAt_xyz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : E → ℝ} {x : E} (ha : ContDiffAt ℝ ∞ a x)
    (hb : ContDiffAt ℝ ∞ b x) (hc : ContDiffAt ℝ ∞ c x) :
    ContDiffAt ℝ ∞ (fun y => xyz (a y) (b y) (c y)) x := by
  apply coords.symm.contDiff.contDiffAt.comp
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

lemma contDiffAt_energy (x : Ambient) : ContDiffAt ℝ ∞ energy x :=
  (((coord 0).contDiff.contDiffAt.pow 2).add
    ((coord 1).contDiff.contDiffAt.pow 2)).add ((coord 2).contDiff.contDiffAt.pow 2)

lemma contDiffAt_lat (x : Ambient) (hx : x ≠ 0) : ContDiffAt ℝ ∞ lat x :=
  (coord 2).contDiff.contDiffAt.div
    ((contDiffAt_energy x).sqrt (ne_of_gt (energy_pos hx)))
    (ne_of_gt (Real.sqrt_pos.2 (energy_pos hx)))

lemma twist_joint {p : ℝ × Ambient} (hx : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Ambient => twist q.1 q.2) p := by
  have hcoord (i : Fin 3) : ContDiffAt ℝ ∞ (fun q : ℝ × Ambient => coords q.2 i) p :=
    (coord i).contDiff.contDiffAt.comp p contDiff_snd.contDiffAt
  have ht : ContDiffAt ℝ ∞ (fun q : ℝ × Ambient => q.1 * lat q.2) p :=
    contDiff_fst.contDiffAt.mul
    ((contDiffAt_lat p.2 hx).comp p contDiff_snd.contDiffAt)
  exact contDiffAt_xyz ((ht.cos.mul (hcoord 0)).sub (ht.sin.mul (hcoord 1)))
    ((ht.sin.mul (hcoord 0)).add (ht.cos.mul (hcoord 1))) (hcoord 2)

lemma contDiffAt_twist (t : ℝ) (x : Ambient) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (twist t : Ambient → Ambient) x := by
  exact (twist_joint (p := (t, x)) hx).comp x
    (contDiff_const.contDiffAt.prodMk contDiff_id.contDiffAt)

noncomputable def frameBasis : Module.Basis (Fin 3) ℝ Ambient :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

@[simp] lemma frameBasis_apply (i j : Fin 3) :
    coords (frameBasis j) i = if i = j then 1 else 0 := by
  simp [frameBasis, coords, EuclideanSpace.basisFun_apply]

lemma toMatrix_entry (D : Ambient →L[ℝ] Ambient) (i j : Fin 3) :
    LinearMap.toMatrix frameBasis frameBasis D.toLinearMap i j =
      coords (D (frameBasis j)) i := by
  rw [LinearMap.toMatrix_apply]
  rfl

lemma det_twist (t : ℝ) (x : Ambient) (hx : x ≠ 0) :
    LinearMap.det (fderiv ℝ (twist t : Ambient → Ambient) x).toLinearMap = 1 := by
  let X := coords x 0
  let Y := coords x 1
  let θ := t * lat x
  let d := fderiv ℝ (fun y : Ambient => t * lat y) x
  let D := fderiv ℝ (twist t : Ambient → Ambient) x
  have hd : HasFDerivAt (fun y : Ambient => t * lat y) d x :=
    ((contDiffAt_const.mul (contDiffAt_lat x hx)).differentiableAt (by simp)).hasFDerivAt
  have hD : HasFDerivAt (twist t : Ambient → Ambient) D x :=
    ((contDiffAt_twist t x hx).differentiableAt (by simp)).hasFDerivAt
  have e0 (v : Ambient) : coords (D v) 0 =
      Real.cos θ * coords v 0 - Real.sin θ * coords v 1 -
        (Real.sin θ * X + Real.cos θ * Y) * d v := by
    have hc := (hd.cos.mul (coord 0).hasFDerivAt).sub (hd.sin.mul (coord 1).hasFDerivAt)
    have he := ((coord 0).hasFDerivAt.comp x hD).unique hc
    have hv := congrArg (fun L : Ambient →L[ℝ] ℝ => L v) he
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      sub_apply, smul_apply, smul_eq_mul,
      coord_apply] at hv
    linear_combination hv
  have e1 (v : Ambient) : coords (D v) 1 =
      Real.sin θ * coords v 0 + Real.cos θ * coords v 1 +
        (Real.cos θ * X - Real.sin θ * Y) * d v := by
    have hc := (hd.sin.mul (coord 0).hasFDerivAt).add (hd.cos.mul (coord 1).hasFDerivAt)
    have he := ((coord 1).hasFDerivAt.comp x hD).unique hc
    have hv := congrArg (fun L : Ambient →L[ℝ] ℝ => L v) he
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      sub_apply, smul_apply, smul_eq_mul,
      coord_apply] at hv
    linear_combination hv
  have e2 (v : Ambient) : coords (D v) 2 = coords v 2 := by
    have he := ((coord 2).hasFDerivAt.comp x hD).unique (coord 2).hasFDerivAt
    exact congrArg (fun L : Ambient →L[ℝ] ℝ => L v) he
  have hdxy : X * d (frameBasis 1) - Y * d (frameBasis 0) = 0 := by
    have hEn := (((coord 0).hasFDerivAt (x := x)).pow 2).add
      (((coord 1).hasFDerivAt (x := x)).pow 2)
    have hEn' := hEn.add (((coord 2).hasFDerivAt (x := x)).pow 2)
    have hSq := hEn'.sqrt (by exact ne_of_gt (energy_pos hx))
    have hinv := (hasDerivAt_inv (ne_of_gt (Real.sqrt_pos.2 (energy_pos hx)))).comp_hasFDerivAt x hSq
    have hLt := (((coord 2).hasFDerivAt (x := x)).mul hinv).const_mul t
    rw [show (fun y : Ambient => t * lat y) =
      (fun y => t * (coord 2 y * (Real.sqrt (energy y))⁻¹)) by
      funext y; simp [lat, div_eq_mul_inv]] at hd
    rw [hd.unique hLt]
    simp [X, Y, frameBasis_apply, div_eq_mul_inv, Function.comp_def,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    <;> ring
  change LinearMap.det D.toLinearMap = _
  rw [← LinearMap.det_toMatrix frameBasis, Matrix.det_fin_three]
  simp only [toMatrix_entry, e0, e1, e2, frameBasis_apply]
  norm_num [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
  have hc := Real.sin_sq_add_cos_sq θ
  linear_combination
    (1 + (X * d (frameBasis 1) - Y * d (frameBasis 0))) * hc + hdxy

lemma twist_symplectic (t : ℝ) : IsSymplecticRadialExtension (twist t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change ‖rot (t * lat x) x‖ = ‖x‖
    simp only [norm_eq_energy, rot_energy]
  · intro r x hr
    change rot (t * lat (r • x)) (r • x) = r • rot (t * lat x) x
    rw [lat_smul r hr, rot_smul]
  · exact fun x hx => (contDiffAt_twist t x hx).contDiffWithinAt
  · exact fun x hx => (contDiffAt_twist (-t) x hx).contDiffWithinAt
  · exact fun x hx => det_twist t x hx

noncomputable def diag (a b c : ℝ) (x : Ambient) : Ambient :=
  xyz (a * coords x 0) (b * coords x 1) (c * coords x 2)

lemma diag_symplectic (f : Equiv.Perm Ambient) (a b c : ℝ)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    (hd : a * b * c = 1)
    (hf : ∀ x, f x = diag a b c x) (hfs : ∀ x, f.symm x = diag a b c x) :
    IsSymplecticRadialExtension f := by
  have hsm (x : Ambient) : ContDiffAt ℝ ∞ (diag a b c) x :=
    contDiffAt_xyz (contDiffAt_const.mul (coord 0).contDiff.contDiffAt)
      (contDiffAt_const.mul (coord 1).contDiff.contDiffAt)
      (contDiffAt_const.mul (coord 2).contDiff.contDiffAt)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hf, norm_eq_energy, norm_eq_energy]
    congr 1
    simp [diag, energy, mul_pow, ha, hb, hc]
  · intro r x _
    rw [hf, hf]
    apply xyz_ext <;> simp only [diag, xyz_zero, xyz_one, xyz_two, coord_smul] <;> ring
  · exact (contDiffOn_congr (fun x _ => hf x)).2 (fun x _ => (hsm x).contDiffWithinAt)
  · exact (contDiffOn_congr (fun x _ => hfs x)).2 (fun x _ => (hsm x).contDiffWithinAt)
  · intro x _
    have hfun : (f : Ambient → Ambient) = diag a b c := funext hf
    rw [hfun]
    let D := fderiv ℝ (diag a b c) x
    have hD : HasFDerivAt (diag a b c) D x :=
      ((hsm x).differentiableAt (by simp)).hasFDerivAt
    have e0 (v : Ambient) : coords (D v) 0 = a * coords v 0 := by
      exact congrArg (fun L : Ambient →L[ℝ] ℝ => L v)
        (((coord 0).hasFDerivAt.comp x hD).unique ((coord 0).hasFDerivAt.const_mul a))
    have e1 (v : Ambient) : coords (D v) 1 = b * coords v 1 := by
      exact congrArg (fun L : Ambient →L[ℝ] ℝ => L v)
        (((coord 1).hasFDerivAt.comp x hD).unique ((coord 1).hasFDerivAt.const_mul b))
    have e2 (v : Ambient) : coords (D v) 2 = c * coords v 2 := by
      exact congrArg (fun L : Ambient →L[ℝ] ℝ => L v)
        (((coord 2).hasFDerivAt.comp x hD).unique ((coord 2).hasFDerivAt.const_mul c))
    change LinearMap.det D.toLinearMap = 1
    rw [← LinearMap.det_toMatrix frameBasis, Matrix.det_fin_three]
    simp only [toMatrix_entry, e0, e1, e2, frameBasis_apply]
    norm_num [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide] <;> exact hd

lemma halfX_symplectic : IsSymplecticRadialExtension halfX := by
  apply diag_symplectic halfX 1 (-1) (-1) <;> try norm_num
  all_goals intro x; simp [diag, halfX]

lemma halfY_symplectic : IsSymplecticRadialExtension halfY := by
  apply diag_symplectic halfY (-1) 1 (-1) <;> try norm_num
  all_goals intro x; simp [diag, halfY]

lemma symplectic_mapsTo (f : Equiv.Perm Ambient) (hf : IsSymplecticRadialExtension f) :
    Set.MapsTo f punctured punctured := by
  intro x hx
  change f x ≠ 0
  intro h
  apply hx
  exact norm_eq_zero.mp (by simpa [h] using (hf.1 x).symm)

lemma symplectic_symm_mapsTo (f : Equiv.Perm Ambient) (hf : IsSymplecticRadialExtension f) :
    Set.MapsTo f.symm punctured punctured := by
  intro x hx
  change f.symm x ≠ 0
  intro h
  have he := hf.1 (f.symm x)
  rw [Equiv.apply_symm_apply, h, norm_zero] at he
  exact hx (norm_eq_zero.mp he)

lemma symplectic_mul (f g : Equiv.Perm Ambient) (hf : IsSymplecticRadialExtension f)
    (hg : IsSymplecticRadialExtension g) : IsSymplecticRadialExtension (f * g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change ‖f (g x)‖ = ‖x‖
    rw [hf.1, hg.1]
  · intro r x hr
    change f (g (r • x)) = r • f (g x)
    rw [hg.2.1 r x hr, hf.2.1 r (g x) hr]
  · exact hf.2.2.1.comp hg.2.2.1 (symplectic_mapsTo g hg)
  · exact hg.2.2.2.1.comp hf.2.2.2.1 (symplectic_symm_mapsTo f hf)
  · intro x hx
    have hfx := symplectic_mapsTo g hg hx
    have hdg := ((hg.2.2.1 x hx).contDiffAt (punctured_open.mem_nhds hx)).differentiableAt (by simp)
    have hdf := ((hf.2.2.1 (g x) hfx).contDiffAt
      (punctured_open.mem_nhds hfx)).differentiableAt (by simp)
    change LinearMap.det (fderiv ℝ (f ∘ g) x).toLinearMap = 1
    rw [(hdf.hasFDerivAt.comp x hdg.hasFDerivAt).fderiv]
    change LinearMap.det ((fderiv ℝ f (g x)).toLinearMap.comp
      (fderiv ℝ g x).toLinearMap) = 1
    rw [LinearMap.det_comp, hf.2.2.2.2 _ hfx, hg.2.2.2.2 _ hx, mul_one]

end OMA.Mo348654

namespace OMA.Mo348654

section Lifts

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

abbrev Total (r : X → Y) (p : E → Y) :=
  {z : X × E // r z.1 = p z.2}

lemma commuting_lifts_of_deformation {r : X → Y} (hr : Continuous r)
    {p : E → Y} (hp : IsCoveringMap p)
    (A B : C(unitInterval × X, X))
    (hAB : ∀ t x, A (t, B (t, x)) = B (t, A (t, x)))
    (a b : C(Total r p, Total r p))
    (ha : ∀ z, (a z).val.1 = A (0, z.val.1))
    (hb : ∀ z, (b z).val.1 = B (0, z.val.1))
    (hab : ∀ z, a (b z) = b (a z)) :
    ∃ a' b' : C(Total r p, Total r p),
      (∀ z, (a' z).val.1 = A (1, z.val.1)) ∧
      (∀ z, (b' z).val.1 = B (1, z.val.1)) ∧
      (∀ z, a' (b' z) = b' (a' z)) := by
  let R : C(X, Y) := ⟨r, hr⟩
  let L (F : C(unitInterval × X, X)) (f : C(Total r p, Total r p))
      (hf : ∀ z, (f z).val.1 = F (0, z.val.1)) :
      C(unitInterval × Total r p, Total r p) := by
    let H : C(unitInterval × Total r p, X) :=
      ⟨fun z => F (z.1, z.2.val.1), F.continuous.comp (by fun_prop)⟩
    let f₂ : C(Total r p, E) := ⟨fun z => (f z).val.2, by fun_prop⟩
    have h₀ (z : Total r p) : (R.comp H) (0, z) = p (f₂ z) := by
      change r (F (0, z.val.1)) = p (f z).val.2
      rw [← hf z]
      exact (f z).property
    let G := hp.liftHomotopy (R.comp H) f₂ h₀
    have hG := (hp.eq_liftHomotopy_iff' h₀ G).mp rfl
    refine ⟨fun z => ⟨(H z, G z), ?_⟩, ?_⟩
    · exact (congrFun hG.1 z).symm
    · exact (H.continuous.prodMk G.continuous).subtype_mk _
  have proj (F : C(unitInterval × X, X)) (f : C(Total r p, Total r p))
      (hf : ∀ z, (f z).val.1 = F (0, z.val.1)) (t : unitInterval) (z : Total r p) :
      (L F f hf (t, z)).val.1 = F (t, z.val.1) := rfl
  have start (F : C(unitInterval × X, X)) (f : C(Total r p, Total r p))
      (hf : ∀ z, (f z).val.1 = F (0, z.val.1)) (z : Total r p) :
      L F f hf (0, z) = f z := by
    apply Subtype.ext
    apply Prod.ext
    · exact (hf z).symm
    · unfold L
      exact (hp.eq_liftHomotopy_iff' _ _).mp rfl |>.2 z
  let LA := L A a ha
  let LB := L B b hb
  have comm (t : unitInterval) (z : Total r p) : LA (t, LB (t, z)) = LB (t, LA (t, z)) := by
    let u : unitInterval → Total r p := fun s => LA (s, LB (s, z))
    let v : unitInterval → Total r p := fun s => LB (s, LA (s, z))
    have hπ (s : unitInterval) : (u s).val.1 = (v s).val.1 := hAB s z.val.1
    have h0 : u 0 = v 0 := by
      change LA (0, LB (0, z)) = LB (0, LA (0, z))
      simp only [LA, LB, start]
      exact hab z
    have hU : Continuous u := by unfold u; fun_prop
    have hV : Continuous v := by unfold v; fun_prop
    have hv (s : unitInterval) : p (u s).val.2 = p (v s).val.2 := by
      rw [← (u s).property, ← (v s).property, hπ s]
    have he := hp.eq_of_comp_eq
      (continuous_snd.comp (continuous_subtype_val.comp hU))
      (continuous_snd.comp (continuous_subtype_val.comp hV))
      (funext hv) 0 (congrArg (fun w : Total r p => w.val.2) h0)
    exact Subtype.ext (Prod.ext (hπ t) (congrFun he t))
  exact ⟨⟨fun z => LA (1, z), LA.continuous.comp (by fun_prop)⟩,
    ⟨fun z => LB (1, z), LB.continuous.comp (by fun_prop)⟩,
    proj _ _ ha 1, proj _ _ hb 1, comm 1⟩

end Lifts

end OMA.Mo348654

namespace OMA.Mo348654

abbrev H := Quaternion ℝ
abbrev Spins := Metric.sphere (0 : H) 1
abbrev Frames := {p : H × H // p.1 * p.1 = -1 ∧ p.2 * p.2 = -1 ∧ p.1 * p.2 = -(p.2 * p.1)}

def qi : H := ⟨0, 1, 0, 0⟩
def qj : H := ⟨0, 0, 1, 0⟩
noncomputable def qk : H := qi * qj

@[simp] lemma qi_sq : qi * qi = -1 := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg, QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg] <;>
    norm_num [qi, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]

@[simp] lemma qj_sq : qj * qj = -1 := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg, QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg] <;>
    norm_num [qj, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]

lemma qi_mul_qj : qi * qj = -(qj * qi) := by
  apply Quaternion.ext
  · change (qi * qj).re = -(qj * qi).re
    simp only [Quaternion.re_mul]
    norm_num [qi, qj]
  · change (qi * qj).imI = -(qj * qi).imI
    simp only [Quaternion.imI_mul]
    norm_num [qi, qj]
  · change (qi * qj).imJ = -(qj * qi).imJ
    simp only [Quaternion.imJ_mul]
    norm_num [qi, qj]
  · change (qi * qj).imK = -(qj * qi).imK
    simp only [Quaternion.imK_mul]
    norm_num [qi, qj]

lemma spin_norm (q : Spins) : ‖(q : H)‖ = 1 := by
  simpa [Metric.mem_sphere, dist_eq_norm] using q.property

lemma spin_normSq (q : Spins) : Quaternion.normSq (q : H) = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, spin_norm, mul_one]

lemma spin_inv (q : Spins) : star (q : H) * q = 1 := by
  rw [Quaternion.star_mul_self, spin_normSq q]
  norm_num

lemma spin_inv' (q : Spins) : (q : H) * star (q : H) = 1 := by
  rw [Quaternion.self_mul_star, spin_normSq q]
  norm_num

noncomputable def asSpin (a : H) (ha : Quaternion.normSq a = 1) : Spins :=
  ⟨a, by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
    rw [Quaternion.normSq_eq_norm_mul_self] at ha
    nlinarith [norm_nonneg a]⟩

noncomputable def spinMul (a b : Spins) : Spins := a * b

noncomputable def spinNeg (a : Spins) : Spins :=
  ⟨-(a : H), by simp [Metric.mem_sphere, dist_eq_norm, spin_norm]⟩

noncomputable def spinId : Spins := 1

noncomputable def spinI : Spins := asSpin qi (by rw [Quaternion.normSq_def']; norm_num [qi])
noncomputable def spinJ : Spins := asSpin qj (by rw [Quaternion.normSq_def']; norm_num [qj])

noncomputable def adj (q : Spins) (x : H) : H := (q : H) * x * star (q : H)

@[simp] lemma adj_mul (q : Spins) (x y : H) :
    adj q (x * y) = adj q x * adj q y := by
  unfold adj
  rw [show (q : H) * x * star (q : H) * ((q : H) * y * star (q : H)) =
    (q : H) * x * (star (q : H) * (q : H)) * y * star (q : H) by noncomm_ring,
    spin_inv, mul_one, mul_assoc (q : H) x y]

@[simp] lemma adj_neg (q : Spins) (x : H) : adj q (-x) = -adj q x := by simp [adj]
@[simp] lemma adj_one (q : Spins) : adj q 1 = 1 := by simpa [adj] using spin_inv' q

lemma adj_spinMul (p q : Spins) (x : H) : adj (spinMul p q) x = adj p (adj q x) := by
  simp only [adj, spinMul, Metric.unitSphere.coe_mul, star_mul]
  noncomm_ring

noncomputable def spinCover (q : Spins) : Frames :=
  ⟨(adj q qi, adj q qj), by
    refine ⟨?_, ?_, ?_⟩
    · change adj q qi * adj q qi = -1
      rw [← adj_mul, qi_sq, adj_neg, adj_one]
    · change adj q qj * adj q qj = -1
      rw [← adj_mul, qj_sq, adj_neg, adj_one]
    · change adj q qi * adj q qj = -(adj q qj * adj q qi)
      rw [← adj_mul, ← adj_mul, qi_mul_qj, adj_neg]⟩

lemma spinCover_cont : Continuous spinCover := by
  apply Continuous.subtype_mk
  unfold adj
  fun_prop

lemma spinCover_neg (q : Spins) : spinCover (spinNeg q) = spinCover q := by
  apply Subtype.ext
  change (adj (spinNeg q) qi, adj (spinNeg q) qj) = (adj q qi, adj q qj)
  simp [adj, spinNeg]

noncomputable def rotor (v : Frames) (a : H) : H :=
  a - v.val.1 * a * qi - v.val.2 * a * qj - (v.val.1 * v.val.2) * a * qk

lemma rotor_intertwines (v : Frames) (a : H) :
    rotor v a * qi = v.val.1 * rotor v a ∧ rotor v a * qj = v.val.2 * rotor v a := by
  rcases v with ⟨⟨u, v⟩, hu, hv, huv⟩
  change u * u = -1 at hu
  change v * v = -1 at hv
  change u * v = -(v * u) at huv
  change
    (a - u*a*qi - v*a*qj - u*v*a*qk) * qi = u * (a - u*a*qi - v*a*qj - u*v*a*qk) ∧
    (a - u*a*qi - v*a*qj - u*v*a*qk) * qj = v * (a - u*a*qi - v*a*qj - u*v*a*qk)
  have hji : qj * qi = -(qi * qj) := by rw [qi_mul_qj, neg_neg]
  constructor
  · have hk : qk * qi = qj := by
      rw [qk, mul_assoc, hji, mul_neg, ← mul_assoc, qi_sq, neg_mul, one_mul, neg_neg]
    calc
      _ = a * qi - u*a*(qi*qi) - v*a*(qj*qi) - u*v*a*(qk*qi) := by noncomm_ring
      _ = u * (a - u*a*qi - v*a*qj - u*v*a*qk) := by
        rw [qi_sq, hji, hk, ← qk]
        conv_rhs =>
          rw [show u * (a - u*a*qi - v*a*qj - u*v*a*qk) =
            u*a - (u*u)*a*qi - u*v*a*qj - (u*u)*v*a*qk by noncomm_ring, hu]
        noncomm_ring
  · have hk : qk * qj = -qi := by
      rw [qk, mul_assoc, qj_sq, mul_neg, mul_one]
    have hvu : v*u = -(u*v) := by rw [huv, neg_neg]
    have hvuv : v*u*v = u := by rw [hvu, neg_mul, mul_assoc, hv, mul_neg, mul_one, neg_neg]
    calc
      _ = a * qj - u*a*(qi*qj) - v*a*(qj*qj) - u*v*a*(qk*qj) := by noncomm_ring
      _ = v * (a - u*a*qi - v*a*qj - u*v*a*qk) := by
        rw [qj_sq, hk, ← qk]
        conv_rhs =>
          rw [show v * (a - u*a*qi - v*a*qj - u*v*a*qk) =
            v*a - (v*u)*a*qi - (v*v)*a*qj - (v*u*v)*a*qk by noncomm_ring, hvuv, hv, hvu]
        noncomm_ring

set_option maxHeartbeats 800000 in
lemma rotor_exists (v : Frames) : ∃ a : H, rotor v a ≠ 0 := by
  by_contra! h
  have hij : qi * qj = qk := rfl
  have hji : qj * qi = -qk := by rw [← hij, qi_mul_qj, neg_neg]
  have hik : qi * qk = -qj := by rw [← hij, ← mul_assoc, qi_sq, neg_mul, one_mul]
  have hki : qk * qi = qj := by
    calc
      qk * qi = qi * (qj * qi) := by rw [← hij, mul_assoc]
      _ = qj := by rw [hji, mul_neg, hik, neg_neg]
  have hjk : qj * qk = qi := by
    calc
      qj * qk = (qj * qi) * qj := by rw [← hij, mul_assoc]
      _ = -(qk * qj) := by rw [hji, neg_mul]
      _ = qi := by rw [← hij, mul_assoc, qj_sq, mul_neg, mul_one, neg_neg]
  have hkj : qk * qj = -qi := by rw [← hij, mul_assoc, qj_sq, mul_neg, mul_one]
  have hkk : qk * qk = -1 := by
    calc
      qk * qk = (qk * qi) * qj := by rw [mul_assoc, hij]
      _ = -1 := by rw [hki, qj_sq]
  have he : rotor v 1 - rotor v qi * qi - rotor v qj * qj - rotor v qk * qk =
      1 + 1 + 1 + 1 := by
    rcases v with ⟨⟨u, v⟩, hv⟩
    have hu : ∀ a : H, rotor ⟨(u, v), hv⟩ a = a - u*a*qi - v*a*qj - u*v*a*qk := fun _ => rfl
    simp only [hu]
    calc
      _ = (1 - qi*qi - qj*qj - qk*qk)
          + u * (-qi + (qi*qi)*qi + (qj*qi)*qj + (qk*qi)*qk)
          + v * (-qj + (qi*qj)*qi + (qj*qj)*qj + (qk*qj)*qk)
          + (u*v) * (-qk + (qi*qk)*qi + (qj*qk)*qj + (qk*qk)*qk) := by
        noncomm_ring
      _ = _ := by
        simp only [qi_sq, qj_sq, hij, hji, hik, hki, hjk, hkj, hkk, neg_mul, one_mul, neg_neg]
        noncomm_ring
  simp only [h, zero_mul, sub_zero] at he
  have he' := congrArg (fun q : H => q.re) he
  change (0 : ℝ) = 1 + 1 + 1 + 1 at he'
  norm_num at he'

lemma rotor_cont (a : H) : Continuous (fun v => rotor v a) := by
  unfold rotor
  fun_prop

noncomputable def normalizeSpin (q : H) (hq : q ≠ 0) : Spins :=
  ⟨‖q‖⁻¹ • q, by
    have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    have h : ‖‖q‖⁻¹ • q‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg q), inv_mul_cancel₀ hn]
    simpa [Metric.mem_sphere, dist_eq_norm] using h⟩

lemma rotor_cover (v : Frames) (a : H) (ha : rotor v a ≠ 0) :
    spinCover (normalizeSpin (rotor v a) ha) = v := by
  let q := normalizeSpin (rotor v a) ha
  have hq : (q : H) * qi = v.val.1 * (q : H) ∧ (q : H) * qj = v.val.2 * (q : H) := by
    obtain ⟨hx, hy⟩ := rotor_intertwines v a
    change (‖rotor v a‖⁻¹ • rotor v a) * qi = v.val.1 * (‖rotor v a‖⁻¹ • rotor v a) ∧
      (‖rotor v a‖⁻¹ • rotor v a) * qj = v.val.2 * (‖rotor v a‖⁻¹ • rotor v a)
    simp only [smul_mul_assoc, mul_smul_comm, hx, hy, and_self]
  apply Subtype.ext
  change (adj q qi, adj q qj) = v.val
  apply Prod.ext
  · change adj q qi = v.val.1
    rw [adj, hq.1, mul_assoc, spin_inv', mul_one]
  · change adj q qj = v.val.2
    rw [adj, hq.2, mul_assoc, spin_inv', mul_one]

lemma spinCover_surj : Function.Surjective spinCover := by
  intro v
  obtain ⟨a, ha⟩ := rotor_exists v
  exact ⟨normalizeSpin (rotor v a) ha, rotor_cover v a ha⟩

lemma spinCover_fiber (p q : Spins) :
    spinCover p = spinCover q ↔ q = p ∨ q = spinNeg p := by
  constructor
  · intro h
    let r : H := star (p : H) * (q : H)
    have hmul (x : H) (he : adj p x = adj q x) : r * x = x * r := by
      calc
        r * x = star (p : H) * (adj q x) * (q : H) := by
          unfold adj r
          rw [show star (p : H) * ((q : H) * x * star (q : H)) * (q : H) =
            star (p : H) * (q : H) * x * (star (q : H) * (q : H)) by noncomm_ring,
            spin_inv, mul_one]
        _ = x * r := by
          rw [← he]
          unfold adj r
          rw [show star (p : H) * ((p : H) * x * star (p : H)) * (q : H) =
            (star (p : H) * (p : H)) * x * (star (p : H) * (q : H)) by noncomm_ring,
            spin_inv, one_mul]
    have hi := hmul qi (congrArg (fun v : Frames => v.val.1) h)
    have hj := hmul qj (congrArg (fun v : Frames => v.val.2) h)
    have hI := congrArg QuaternionAlgebra.imK hj
    have hJ := congrArg QuaternionAlgebra.imK hi
    have hK := congrArg QuaternionAlgebra.imJ hi
    simp only [Quaternion.imJ_mul, Quaternion.imK_mul] at hI hJ hK
    norm_num [qi, qj] at hI hJ hK
    have hrI : r.imI = 0 := by linarith
    have hrJ : r.imJ = 0 := by linarith
    have hrK : r.imK = 0 := by linarith
    have hn : Quaternion.normSq r = 1 := by
      dsimp only [r]
      rw [map_mul, Quaternion.normSq_star, spin_normSq, spin_normSq, mul_one]
    rw [Quaternion.normSq_def', hrI, hrJ, hrK] at hn
    have hr : r.re = 1 ∨ r.re = -1 := by
      have hfac : (r.re - 1) * (r.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with hh | hh
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hpr : (p : H) * r = (q : H) := by
      dsimp only [r]
      rw [← mul_assoc, spin_inv', one_mul]
    rcases hr with hr | hr
    · left
      apply Subtype.ext
      have hh : r = 1 := by
        apply Quaternion.ext <;> simp [hr, hrI, hrJ, hrK, Quaternion.re_one,
          Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
      simpa only [hh, mul_one] using hpr.symm
    · right
      apply Subtype.ext
      have hh : r = -1 := by
        apply Quaternion.ext <;> simp [hr, hrI, hrJ, hrK, Quaternion.re_one,
          Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
      simpa only [hh, mul_neg, mul_one, spinNeg] using hpr.symm
  · rintro (rfl | rfl)
    · rfl
    · exact (spinCover_neg p).symm

@[simp] lemma spinNeg_mul_left (q : Spins) : spinNeg 1 * q = spinNeg q := by
  apply Subtype.ext
  change (-1 : H) * (q : H) = -(q : H)
  simp

lemma spinNeg_sq : (spinNeg 1 : Spins) * spinNeg 1 = 1 := by
  apply Subtype.ext
  change (-1 : H) * (-1) = 1
  simp

noncomputable def spinSigns : Subgroup Spins where
  carrier := {q | q = 1 ∨ q = spinNeg 1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl spinNeg_sq
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right spinNeg_sq)

lemma spinCover_cov : IsCoveringMap spinCover := by
  have hd : IsDiscrete (spinSigns : Set Spins) := by
    apply Set.Finite.isDiscrete
    have he : (spinSigns : Set Spins) = {1, spinNeg 1} := by ext x; rfl
    rw [he]
    exact (Set.finite_singleton _).insert _
  have hf {p q : Spins} :
      spinCover p = spinCover q ↔ q * p⁻¹ ∈ spinSigns := by
    rw [spinCover_fiber]
    change (q = p ∨ q = spinNeg p) ↔ (q * p⁻¹ = 1 ∨ q * p⁻¹ = spinNeg 1)
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl (mul_inv_cancel _)
      · right
        rw [← spinNeg_mul_left p, mul_assoc, mul_inv_cancel, mul_one]
    · rintro (h | h)
      · exact Or.inl (eq_of_mul_inv_eq_one h)
      · right
        have he := congrArg (fun x : Spins => x * p) h
        simpa [mul_assoc] using he
  have hp := spinCover_cont.isClosedMap.isQuotientMap spinCover_cont spinCover_surj
  exact (hp.isQuotientCoveringMap_of_subgroup spinSigns hd (fun {_ _} => hf)).isCoveringMap

end OMA.Mo348654

open OMA.S_mo_348654

namespace OMA.Mo348654

noncomputable def dot (x y : Ambient) : ℝ :=
  coords x 0 * coords y 0 + coords x 1 * coords y 1 + coords x 2 * coords y 2

lemma dot_self (x : Ambient) : dot x x = energy x := by unfold dot energy; ring

@[simp] lemma coords_sub (x y : Ambient) (i : Fin 3) :
    coords (x - y) i = coords x i - coords y i := by
  change coord i (x - y) = _
  rw [map_sub]
  rfl

@[simp] lemma coords_add (x y : Ambient) (i : Fin 3) :
    coords (x + y) i = coords x i + coords y i := by
  change coord i (x + y) = _
  rw [map_add]
  rfl

@[simp] lemma coords_neg (x : Ambient) (i : Fin 3) :
    coords (-x) i = -(coords x i) := by
  change coord i (-x) = _
  rw [map_neg]
  rfl

lemma dot_comm (x y : Ambient) : dot x y = dot y x := by unfold dot; ring
lemma dot_smul_left (r : ℝ) (x y : Ambient) : dot (r • x) y = r * dot x y := by
  simp only [dot, coord_smul]
  ring
lemma dot_sub_right (x y z : Ambient) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot, coords_sub]
  ring

lemma energy_line (a b : Ambient) (r : ℝ) :
    energy (a + r • b) = energy a + 2 * r * dot a b + r ^ 2 * energy b := by
  simp only [energy, dot, coord_smul, coords_add]
  ring

abbrev Triangles := {p : Ambient × Ambient × Ambient //
  energy p.1 = 1 ∧ energy p.2.1 = 1 ∧ energy p.2.2 = 1 ∧
  p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}

noncomputable def edge1 (p : Triangles) : Ambient :=
  p.val.2.1 - p.val.1

noncomputable def edge2 (p : Triangles) : Ambient :=
  p.val.2.2 - p.val.1

noncomputable def orthoEdge (p : Triangles) : Ambient :=
  edge2 p - (dot (edge1 p) (edge2 p) / energy (edge1 p)) • edge1 p

lemma edge1_ne (p : Triangles) : edge1 p ≠ 0 :=
  sub_ne_zero.mpr p.property.2.2.2.1.symm

lemma orthoEdge_ne (p : Triangles) : orthoEdge p ≠ 0 := by
  intro h
  rcases p with ⟨⟨a, b, c⟩, ha, hb, hc, hab, hac, hbc⟩
  let e := b - a
  let r := dot e (c - a) / energy e
  have he : 0 < energy e := energy_pos (sub_ne_zero.mpr hab.symm)
  change c - a - r • e = 0 at h
  have hce : c = a + r • e := by
    have hh := sub_eq_zero.mp h
    rw [sub_eq_iff_eq_add] at hh
    simpa [add_comm] using hh
  have hbe : b = a + (1 : ℝ) • e := by simp [e]
  change energy a = 1 at ha
  change energy b = 1 at hb
  change energy c = 1 at hc
  rw [hce, energy_line, ha] at hc
  rw [hbe, energy_line, ha] at hb
  have hab' : 2 * dot a e = - energy e := by linarith
  have hfac : r * (r - 1) * energy e = 0 := by
    calc
      _ = r * (2 * dot a e) + r ^ 2 * energy e := by rw [hab']; ring
      _ = 0 := by linarith [hc]
  rcases mul_eq_zero.mp hfac with h₀ | h₀
  · rcases mul_eq_zero.mp h₀ with h₁ | h₁
    · exact hac (by simpa [h₁] using hce.symm)
    · have h₁' : r = 1 := sub_eq_zero.mp h₁
      exact hbc (by rw [hce, h₁', ← hbe])
  · exact (ne_of_gt he) h₀

lemma orthoEdge_dot (p : Triangles) : dot (edge1 p) (orthoEdge p) = 0 := by
  unfold orthoEdge
  rw [dot_sub_right, dot_comm (edge1 p) (_ • _), dot_smul_left, dot_self]
  field_simp [ne_of_gt (energy_pos (edge1_ne p))]
  <;> ring

noncomputable def normalizeVec (x : Ambient) : Ambient :=
  (Real.sqrt (energy x))⁻¹ • x

lemma normalizeVec_energy {x : Ambient} (hx : x ≠ 0) : energy (normalizeVec x) = 1 := by
  rw [normalizeVec, energy_smul, inv_pow, Real.sq_sqrt (energy_nonneg x),
    inv_mul_cancel₀ (ne_of_gt (energy_pos hx))]

lemma normalizeVec_cont (f : Triangles → Ambient) (hf : Continuous f)
    (hn : ∀ p, f p ≠ 0) : Continuous (fun p => normalizeVec (f p)) := by
  unfold normalizeVec
  have h : Continuous (fun p => Real.sqrt (energy (f p))) := by
    unfold energy
    have he (i : Fin 3) : Continuous fun p => coords (f p) i :=
      (coord i).continuous.comp hf
    fun_prop
  exact (h.inv₀ (fun p => ne_of_gt (Real.sqrt_pos.2 (energy_pos (hn p))))).smul hf

noncomputable def toH (x : Ambient) : H := ⟨0, coords x 0, coords x 1, coords x 2⟩

noncomputable def fromH (x : H) : Ambient := xyz x.imI x.imJ x.imK

@[simp] lemma fromH_toH (x : Ambient) : fromH (toH x) = x := xyz_eta x

lemma toH_fromH {x : H} (hx : x.re = 0) : toH (fromH x) = x :=
  Quaternion.ext _ _ hx.symm rfl rfl rfl

lemma pure_sq (x : Ambient) : toH x * toH x = -(energy x : H) := by
  apply Quaternion.ext
  · rw [Quaternion.re_mul]
    change _ = -energy x
    simp [toH, energy]
    ring
  · rw [Quaternion.imI_mul]
    change _ = -(0 : ℝ)
    simp [toH]
    ring
  · rw [Quaternion.imJ_mul]
    change _ = -(0 : ℝ)
    simp [toH]
    ring
  · rw [Quaternion.imK_mul]
    change _ = -(0 : ℝ)
    simp [toH]
    ring

lemma pure_anti (x y : Ambient) (h : dot x y = 0) :
    toH x * toH y = -(toH y * toH x) := by
  apply Quaternion.ext
  · change (toH x * toH y).re = -(toH y * toH x).re
    simp only [Quaternion.re_mul]
    simp [toH]
    unfold dot at h
    linear_combination -2 * h
  · change (toH x * toH y).imI = -(toH y * toH x).imI
    simp only [Quaternion.imI_mul]
    simp [toH]
    ring
  · change (toH x * toH y).imJ = -(toH y * toH x).imJ
    simp only [Quaternion.imJ_mul]
    simp [toH]
    ring
  · change (toH x * toH y).imK = -(toH y * toH x).imK
    simp only [Quaternion.imK_mul]
    simp [toH]
    ring

lemma fromH_sq {u : H} (hu : u * u = -1) :
    u.re = 0 ∧ energy (fromH u) = 1 := by
  have h0 := congrArg QuaternionAlgebra.re hu
  have h1 := congrArg QuaternionAlgebra.imI hu
  have h2 := congrArg QuaternionAlgebra.imJ hu
  have h3 := congrArg QuaternionAlgebra.imK hu
  change (u * u).re = (-1 : ℝ) at h0
  change (u * u).imI = -(0 : ℝ) at h1
  change (u * u).imJ = -(0 : ℝ) at h2
  change (u * u).imK = -(0 : ℝ) at h3
  rw [Quaternion.re_mul] at h0
  rw [Quaternion.imI_mul] at h1
  rw [Quaternion.imJ_mul] at h2
  rw [Quaternion.imK_mul] at h3
  simp only [neg_zero] at h1 h2 h3
  have hr : u.re = 0 := by
    by_contra hn
    have hI : u.imI = 0 := by
      have hh : u.re * u.imI = 0 := by linarith
      exact (mul_eq_zero.mp hh).resolve_left hn
    have hJ : u.imJ = 0 := by
      have hh : u.re * u.imJ = 0 := by linarith
      exact (mul_eq_zero.mp hh).resolve_left hn
    have hK : u.imK = 0 := by
      have hh : u.re * u.imK = 0 := by linarith
      exact (mul_eq_zero.mp hh).resolve_left hn
    rw [hI, hJ, hK] at h0
    nlinarith [sq_nonneg u.re]
  refine ⟨hr, ?_⟩
  rw [hr] at h0
  simp only [energy, fromH, xyz_zero, xyz_one, xyz_two]
  linarith

lemma fromH_dot {u v : H} (hu : u.re = 0) (hv : v.re = 0)
    (h : u * v = -(v * u)) : dot (fromH u) (fromH v) = 0 := by
  have h0 := congrArg QuaternionAlgebra.re h
  change (u * v).re = -(v * u).re at h0
  rw [Quaternion.re_mul, Quaternion.re_mul, hu, hv] at h0
  simp only [dot, fromH, xyz_zero, xyz_one, xyz_two]
  linarith

noncomputable def triFrame (p : Triangles) : Frames := by
  let u := normalizeVec (edge1 p)
  let v := normalizeVec (orthoEdge p)
  refine ⟨(toH u, toH v), ?_, ?_, ?_⟩
  · simp [pure_sq, u, normalizeVec_energy (edge1_ne p)]
  · simp [pure_sq, v, normalizeVec_energy (orthoEdge_ne p)]
  · apply pure_anti
    simp only [u, v, normalizeVec, dot_smul_left,
      dot_comm (edge1 p) (_ • _), dot_comm (orthoEdge p) (edge1 p),
      orthoEdge_dot, mul_zero]

lemma triFrame_cont : Continuous triFrame := by
  apply Continuous.subtype_mk
  have he : Continuous edge1 := by unfold edge1; fun_prop
  have hf : Continuous (fun p => orthoEdge p) := by
    have hg : Continuous edge2 := by unfold edge2; fun_prop
    have h₁ (i : Fin 3) : Continuous (fun p => coords (edge1 p) i) :=
      (coord i).continuous.comp he
    have h₂ (i : Fin 3) : Continuous (fun p => coords (edge2 p) i) :=
      (coord i).continuous.comp hg
    unfold orthoEdge
    apply hg.sub
    have hd : Continuous (fun p => dot (edge1 p) (edge2 p) / energy (edge1 p)) := by
      apply Continuous.div
      · unfold dot; fun_prop
      · unfold energy; fun_prop
      · exact fun p => ne_of_gt (energy_pos (edge1_ne p))
    exact hd.smul he
  have hu := normalizeVec_cont edge1 he edge1_ne
  have hv := normalizeVec_cont orthoEdge hf orthoEdge_ne
  have ht : Continuous toH := by
    let L : Ambient →ₗ[ℝ] H := {
      toFun := toH
      map_add' := by
        intro x y
        apply Quaternion.ext
        · change (0 : ℝ) = 0 + 0
          ring
        · exact coords_add x y 0
        · exact coords_add x y 1
        · exact coords_add x y 2
      map_smul' := by
        intro r x
        apply Quaternion.ext
        · change (0 : ℝ) = r * 0
          ring
        · exact coord_smul r x 0
        · exact coord_smul r x 1
        · exact coord_smul r x 2 }
    exact L.continuous_of_finiteDimensional
  exact (ht.comp hu).prodMk (ht.comp hv)

lemma energy_neg (x : Ambient) : energy (-x) = energy x := by simp [energy]

noncomputable def triSection (p : Frames) : Triangles := by
  let u := fromH p.val.1
  let v := fromH p.val.2
  have hu : energy u = 1 := (fromH_sq p.property.1).2
  have hv : energy v = 1 := (fromH_sq p.property.2.1).2
  have hd : dot u v = 0 := fromH_dot (fromH_sq p.property.1).1
    (fromH_sq p.property.2.1).1 p.property.2.2
  refine ⟨(-u, u, v), by rw [energy_neg]; exact hu, hu, hv, ?_, ?_, ?_⟩
  · intro h
    change -u = u at h
    have he : u = 0 := by
      have hh : u + u = 0 := by
        calc
          u + u = u + -u := congrArg (fun w : Ambient => u + w) h.symm
          _ = 0 := add_neg_cancel u
      rw [← two_smul ℝ u] at hh
      exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
    simp [he, energy] at hu
  · intro h
    change -u = v at h
    have he := dot_smul_left (-1) u u
    rw [neg_one_smul, dot_self] at he
    rw [← h, dot_comm, he, hu] at hd
    norm_num at hd
  · intro h
    change u = v at h
    rw [← h, dot_self, hu] at hd
    norm_num at hd

lemma triSection_cont : Continuous triSection := by
  apply Continuous.subtype_mk
  have h : Continuous fromH := by
    unfold fromH xyz
    apply coords.symm.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact Quaternion.continuous_imI
    · exact Quaternion.continuous_imJ
    · exact Quaternion.continuous_imK
  fun_prop

lemma triFrame_section (p : Frames) : triFrame (triSection p) = p := by
  let u := fromH p.val.1
  let v := fromH p.val.2
  have hu : energy u = 1 := (fromH_sq p.property.1).2
  have hv : energy v = 1 := (fromH_sq p.property.2.1).2
  have hd : dot u v = 0 := fromH_dot (fromH_sq p.property.1).1
    (fromH_sq p.property.2.1).1 p.property.2.2
  have he : edge1 (triSection p) = (2 : ℝ) • u := by
    change u - (-u) = (2 : ℝ) • u
    rw [sub_neg_eq_add, two_smul]
  have hf : edge2 (triSection p) = v + u := by
    change v - (-u) = v + u
    rw [sub_neg_eq_add]
  have hoa : orthoEdge (triSection p) = v := by
    rw [orthoEdge, he, hf, energy_smul, hu, dot_smul_left]
    have hdd : dot u (v + u) = 1 := by
      simp only [dot, coords_add] at hd ⊢
      simp only [energy] at hu
      linear_combination hd + hu
    rw [hdd]
    have hcoef : (2 : ℝ) * 1 / (2 ^ 2 * 1) = 1 / 2 := by norm_num
    rw [hcoef, smul_smul]
    norm_num
  have h₁ : normalizeVec (edge1 (triSection p)) = u := by
    rw [he, normalizeVec, energy_smul, hu, mul_one,
      show (2 : ℝ) ^ 2 = 4 by norm_num, show Real.sqrt 4 = 2 by norm_num, smul_smul]
    norm_num
  have h₂ : normalizeVec (orthoEdge (triSection p)) = v := by
    rw [hoa, normalizeVec, hv, Real.sqrt_one, inv_one, one_smul]
  apply Subtype.ext
  change (toH (normalizeVec (edge1 (triSection p))),
    toH (normalizeVec (orthoEdge (triSection p)))) = p.val
  rw [h₁, h₂, toH_fromH (fromH_sq p.property.1).1,
    toH_fromH (fromH_sq p.property.2.1).1]

lemma normPres_energy {f : Ambient → Ambient} (hf : ∀ x, ‖f x‖ = ‖x‖)
    (x : Ambient) : energy (f x) = energy x := by
  have he := hf x
  rw [norm_eq_energy, norm_eq_energy] at he
  exact (Real.sqrt_inj (energy_nonneg (f x)) (energy_nonneg x)).1 he

noncomputable def triMap (f : Equiv.Perm Ambient) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (p : Triangles) : Triangles :=
  ⟨(f p.val.1, f p.val.2.1, f p.val.2.2),
    by
      rcases p.property with ⟨h0, h1, h2, h01, h02, h12⟩
      exact ⟨(normPres_energy hf _).trans h0, (normPres_energy hf _).trans h1,
        (normPres_energy hf _).trans h2, fun h => h01 (f.injective h),
        fun h => h02 (f.injective h), fun h => h12 (f.injective h)⟩⟩

lemma triMap_comm (f g : Equiv.Perm Ambient) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (hg : ∀ x, ‖g x‖ = ‖x‖) (h : Commute f g) (p : Triangles) :
    triMap f hf (triMap g hg p) = triMap g hg (triMap f hf p) := by
  apply Subtype.ext
  have he (x : Ambient) : f (g x) = g (f x) :=
    congrArg (fun k : Equiv.Perm Ambient => k x) h.eq
  exact Prod.ext (he _) (Prod.ext (he _) (he _))

lemma triMap_cont (f : unitInterval → Equiv.Perm Ambient)
    (hf : ∀ t x, ‖f t x‖ = ‖x‖)
    (hc : ContinuousOn (fun p : unitInterval × Ambient => f p.1 p.2)
      (Set.univ ×ˢ punctured)) :
    Continuous (fun p : unitInterval × Triangles => triMap (f p.1) (hf p.1) p.2) := by
  apply Continuous.subtype_mk
  have h (g : Triangles → Ambient) (hg : Continuous g) (hgn : ∀ p, energy (g p) = 1) :
      Continuous (fun p : unitInterval × Triangles => f p.1 (g p.2)) := by
    apply hc.comp_continuous (continuous_fst.prodMk (hg.comp continuous_snd))
    intro p
    refine ⟨Set.mem_univ _, ?_⟩
    change g p.2 ≠ 0
    intro hz
    have he := hgn p.2
    rw [hz] at he
    norm_num [energy] at he
  exact (h (fun p => p.val.1) (by fun_prop) (fun p => p.property.1)).prodMk
    ((h (fun p => p.val.2.1) (by fun_prop) (fun p => p.property.2.1)).prodMk
      (h (fun p => p.val.2.2) (by fun_prop) (fun p => p.property.2.2.1)))

end OMA.Mo348654
open OMA.S_mo_348654
open scoped ContDiff

namespace OMA.Mo348654

lemma fromH_adjI (z : H) : fromH (adj spinI z) = halfX (fromH z) := by
  apply xyz_ext
  · change (qi * z * star qi).imI = z.imI
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    norm_num [qi]
  · change (qi * z * star qi).imJ = -z.imJ
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    norm_num [qi]
  · change (qi * z * star qi).imK = -z.imK
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    norm_num [qi]

lemma fromH_adjJ (z : H) : fromH (adj spinJ z) = halfY (fromH z) := by
  apply xyz_ext
  · change (qj * z * star qj).imI = -z.imI
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    norm_num [qj]
  · change (qj * z * star qj).imJ = z.imJ
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    norm_num [qj]
  · change (qj * z * star qj).imK = -z.imK
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    norm_num [qj]

lemma halfX_neg (x : Ambient) : halfX (-x) = -halfX x := by
  apply xyz_ext <;> simp [halfX]

lemma halfY_neg (x : Ambient) : halfY (-x) = -halfY x := by
  apply xyz_ext <;> simp [halfY]

lemma triSection_mapI (q : Spins) :
    triMap halfX halfX_symplectic.1 (triSection (spinCover q)) =
      triSection (spinCover (spinMul spinI q)) := by
  apply Subtype.ext
  change
    (halfX (-fromH (adj q qi)), halfX (fromH (adj q qi)), halfX (fromH (adj q qj))) =
    (-fromH (adj (spinMul spinI q) qi), fromH (adj (spinMul spinI q) qi),
      fromH (adj (spinMul spinI q) qj))
  rw [halfX_neg, adj_spinMul, adj_spinMul, fromH_adjI, fromH_adjI]

lemma triSection_mapJ (q : Spins) :
    triMap halfY halfY_symplectic.1 (triSection (spinCover q)) =
      triSection (spinCover (spinMul spinJ q)) := by
  apply Subtype.ext
  change
    (halfY (-fromH (adj q qi)), halfY (fromH (adj q qi)), halfY (fromH (adj q qj))) =
    (-fromH (adj (spinMul spinJ q) qi), fromH (adj (spinMul spinJ q) qi),
      fromH (adj (spinMul spinJ q) qj))
  rw [halfY_neg, adj_spinMul, adj_spinMul, fromH_adjJ, fromH_adjJ]

abbrev LiftedTriangles := Total triFrame spinCover

noncomputable def basedTriangle (q : Spins) : LiftedTriangles :=
  ⟨(triSection (spinCover q), q), triFrame_section _⟩

lemma basedTriangle_cont : Continuous basedTriangle :=
  ((triSection_cont.comp spinCover_cont).prodMk continuous_id).subtype_mk _

lemma quaternion_spin_obstruction [PreconnectedSpace Spins]
    (a b : C(LiftedTriangles, LiftedTriangles))
    (ha : ∀ z, (a z).val.1 = triMap halfX halfX_symplectic.1 z.val.1)
    (hb : ∀ z, (b z).val.1 = triMap halfY halfY_symplectic.1 z.val.1)
    (hab : ∀ z, a (b z) = b (a z)) : False := by
  let d := (a (basedTriangle 1)).val.2
  let e := (b (basedTriangle 1)).val.2
  have aux (c : C(LiftedTriangles, LiftedTriangles)) (k : Spins)
      (hc : ∀ q, (c (basedTriangle q)).val.1 = (basedTriangle (k * q)).val.1) :
      let u := (c (basedTriangle 1)).val.2
      (u = k ∨ u = spinNeg k) ∧ ∀ q, c (basedTriangle q) = basedTriangle (u * q) := by
    intro u
    have hproj (q : Spins) : spinCover (k * q) = spinCover (c (basedTriangle q)).val.2 := by
      rw [← (c (basedTriangle q)).property, hc q]
      exact (basedTriangle (k * q)).property.symm
    have hu := (spinCover_fiber k u).mp (by simpa only [mul_one] using hproj 1)
    have hpu (q : Spins) : spinCover (u * q) = spinCover (k * q) := by
      rcases hu with hu | hu
      · rw [hu]
      · rw [hu, ← spinNeg_mul_left k, mul_assoc, spinNeg_mul_left, spinCover_neg]
    have he := spinCover_cov.eq_of_comp_eq
      (continuous_snd.comp (continuous_subtype_val.comp (c.continuous.comp basedTriangle_cont)))
      (continuous_const.mul continuous_id)
      (funext fun q => (hproj q).symm.trans (hpu q).symm) (1 : Spins) (by simp [u])
    refine ⟨hu, ?_⟩
    intro q
    apply Subtype.ext
    apply Prod.ext
    · change (c (basedTriangle q)).val.1 = triSection (spinCover (u * q))
      rw [hpu q]
      exact hc q
    · exact congrFun he q
  obtain ⟨hd, hda⟩ := aux a spinI (fun q => (ha _).trans (triSection_mapI q))
  obtain ⟨he, heb⟩ := aux b spinJ (fun q => (hb _).trans (triSection_mapJ q))
  change (d = spinI ∨ d = spinNeg spinI) at hd
  change (e = spinJ ∨ e = spinNeg spinJ) at he
  change ∀ q, a (basedTriangle q) = basedTriangle (d * q) at hda
  change ∀ q, b (basedTriangle q) = basedTriangle (e * q) at heb
  have h := hab (basedTriangle 1)
  rw [heb, hda, hda, heb, mul_one, mul_one] at h
  have heq : (d : H) * (e : H) = (e : H) * (d : H) :=
    congrArg (fun z : LiftedTriangles => (z.val.2 : H)) h
  have hNe : qi * qj ≠ qj * qi := by
    intro he
    have hh := congrArg (fun q : H => q.imK) he
    simp only [Quaternion.imK_mul] at hh
    norm_num [qi, qj] at hh
  rcases hd with hd | hd <;> rcases he with he | he <;> rw [hd, he] at heq
  · exact hNe heq
  · change qi * (-qj) = (-qj) * qi at heq
    exact hNe (by simpa only [mul_neg, neg_mul, neg_inj] using heq)
  · change (-qi) * qj = qj * (-qi) at heq
    exact hNe (by simpa only [mul_neg, neg_mul, neg_inj] using heq)
  · change (-qi) * (-qj) = (-qj) * (-qi) at heq
    exact hNe (by simpa only [neg_mul_neg] using heq)

lemma eval_cont_of_smooth (f : unitInterval → Equiv.Perm Ambient)
    (hf : IsContinuousInSmoothTopology f) :
    ContinuousOn (fun p : unitInterval × Ambient => f p.1 p.2)
      (Set.univ ×ˢ punctured) := by
  simpa only [Function.comp_def, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_zero_apply] using
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Ambient) Ambient
      (fun _ => 0)).continuous.comp_continuousOn (hf 0)

lemma twist_zero_eq : twist 0 = 1 := by
  apply Equiv.ext
  intro x
  change rot (0 * lat x) x = x
  rw [zero_mul, rot_zero]

lemma twist_path_cont (f : Equiv.Perm Ambient) (hf : IsSymplecticRadialExtension f) :
    ContinuousOn (fun p : unitInterval × Ambient => (f * twist (1 - (p.1 : ℝ))) p.2)
      (Set.univ ×ˢ punctured) := by
  have hw : ContinuousOn (fun q : ℝ × Ambient => twist q.1 q.2)
      (Set.univ ×ˢ punctured) := fun q hq =>
    (twist_joint hq.2).continuousAt.continuousWithinAt
  have H : Continuous (fun p : unitInterval × Ambient => (1 - (p.1 : ℝ), p.2)) := by
    fun_prop
  have hm : Set.MapsTo (fun p : unitInterval × Ambient => (1 - (p.1 : ℝ), p.2))
      (Set.univ ×ˢ punctured) (Set.univ ×ˢ punctured) :=
    fun p hp => ⟨Set.mem_univ _, hp.2⟩
  have hc := hw.comp H.continuousOn hm
  have ht : Set.MapsTo (fun p : unitInterval × Ambient => twist (1 - (p.1 : ℝ)) p.2)
      (Set.univ ×ˢ punctured) punctured :=
    fun p hp => symplectic_mapsTo _ (twist_symplectic _) hp.2
  exact hf.2.2.1.continuousOn.comp hc ht

end OMA.Mo348654

open OMA.S_mo_348654 OMA.Mo348654

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348654.main) := by
  intro h
  obtain ⟨F, hF0, hF1, hF, hFcontX, hFcontY⟩ :=
    h (halfX * twist 1) (halfY * twist 1) ⟨
      symplectic_mul _ _ halfX_symplectic (twist_symplectic 1),
      symplectic_mul _ _ halfY_symplectic (twist_symplectic 1),
      twisted_commute 1, twisted_orderX, twisted_orderY⟩
  let A : C(unitInterval × Triangles, Triangles) :=
    ⟨fun z => triMap (F (unitInterval.symm z.1)).1 (hF _).1.1 z.2,
      (triMap_cont _ (fun t => (hF t).1.1) (eval_cont_of_smooth _ hFcontX)).comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
  let B : C(unitInterval × Triangles, Triangles) :=
    ⟨fun z => triMap (F (unitInterval.symm z.1)).2 (hF _).2.1.1 z.2,
      (triMap_cont _ (fun t => (hF t).2.1.1) (eval_cont_of_smooth _ hFcontY)).comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
  have hcAB (t : unitInterval) (p : Triangles) :
      A (t, B (t, p)) = B (t, A (t, p)) :=
    triMap_comm _ _ (hF (unitInterval.symm t)).1.1 (hF (unitInterval.symm t)).2.1.1
      (hF (unitInterval.symm t)).2.2 p
  have hA0 (z : LiftedTriangles) : z.val.1 = A (0, z.val.1) := by
    apply Subtype.ext
    change z.val.1.val = (((F (unitInterval.symm 0)).1) z.val.1.val.1,
      ((F (unitInterval.symm 0)).1) z.val.1.val.2.1, ((F (unitInterval.symm 0)).1) z.val.1.val.2.2)
    rw [unitInterval.symm_zero, hF1]
    rfl
  have hB0 (z : LiftedTriangles) : z.val.1 = B (0, z.val.1) := by
    apply Subtype.ext
    change z.val.1.val = (((F (unitInterval.symm 0)).2) z.val.1.val.1,
      ((F (unitInterval.symm 0)).2) z.val.1.val.2.1, ((F (unitInterval.symm 0)).2) z.val.1.val.2.2)
    rw [unitInterval.symm_zero, hF1]
    rfl
  obtain ⟨a, b, ha, hb, hab⟩ :=
    commuting_lifts_of_deformation triFrame_cont spinCover_cov A B hcAB
      (ContinuousMap.id _) (ContinuousMap.id _) hA0 hB0 (fun _ => rfl)
  let fA (t : unitInterval) := halfX * twist (1 - (t : ℝ))
  let fB (t : unitInterval) := halfY * twist (1 - (t : ℝ))
  have hfA (t : unitInterval) : ∀ x, ‖fA t x‖ = ‖x‖ :=
    (symplectic_mul _ _ halfX_symplectic (twist_symplectic _)).1
  have hfB (t : unitInterval) : ∀ x, ‖fB t x‖ = ‖x‖ :=
    (symplectic_mul _ _ halfY_symplectic (twist_symplectic _)).1
  let A' : C(unitInterval × Triangles, Triangles) :=
    ⟨fun z => triMap (fA z.1) (hfA z.1) z.2,
      triMap_cont fA hfA (twist_path_cont halfX halfX_symplectic)⟩
  let B' : C(unitInterval × Triangles, Triangles) :=
    ⟨fun z => triMap (fB z.1) (hfB z.1) z.2,
      triMap_cont fB hfB (twist_path_cont halfY halfY_symplectic)⟩
  have hcAB' (t : unitInterval) (p : Triangles) :
      A' (t, B' (t, p)) = B' (t, A' (t, p)) :=
    triMap_comm _ _ (hfA t) (hfB t) (twisted_commute _) p
  have ht0 (z : LiftedTriangles) : A (1, z.val.1) = A' (0, z.val.1) := by
    apply Subtype.ext
    have hh : (F (unitInterval.symm 1)).1 = halfX * twist (1 - ((0 : unitInterval) : ℝ)) := by
      rw [unitInterval.symm_one, hF0]
      simp
    simp only [A, A', ContinuousMap.coe_mk, triMap, fA, hh]
  have hs0 (z : LiftedTriangles) : B (1, z.val.1) = B' (0, z.val.1) := by
    apply Subtype.ext
    have hh : (F (unitInterval.symm 1)).2 = halfY * twist (1 - ((0 : unitInterval) : ℝ)) := by
      rw [unitInterval.symm_one, hF0]
      simp
    simp only [B, B', ContinuousMap.coe_mk, triMap, fB, hh]
  obtain ⟨a', b', ha', hb', hab'⟩ :=
    commuting_lifts_of_deformation triFrame_cont spinCover_cov A' B' hcAB' a b
      (fun z => (ha z).trans (ht0 z)) (fun z => (hb z).trans (hs0 z)) hab
  have hLast (f : Equiv.Perm Ambient) (hf : IsSymplecticRadialExtension f)
      (z : Triangles) :
      triMap (f * twist (1 - ((1 : unitInterval) : ℝ)))
        (symplectic_mul _ _ hf (twist_symplectic _)).1 z = triMap f hf.1 z := by
    apply Subtype.ext
    have he : f * twist (1 - ((1 : unitInterval) : ℝ)) = f := by
      change f * twist (1 - 1) = f
      rw [sub_self, twist_zero_eq, mul_one]
    simp only [triMap, he]
  have hRank : 1 < Module.rank ℝ H := by
    rw [← Module.finrank_eq_rank, Quaternion.finrank_eq_four]
    norm_num
  letI : PreconnectedSpace Spins :=
    isPreconnected_iff_preconnectedSpace.mp
      (isConnected_sphere hRank (0 : H) (by norm_num : (0 : ℝ) ≤ 1)).isPreconnected
  exact quaternion_spin_obstruction a' b'
    (fun z => (ha' z).trans (hLast halfX halfX_symplectic z.val.1))
    (fun z => (hb' z).trans (hLast halfY halfY_symplectic z.val.1)) hab'
