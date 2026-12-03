import OMAStatements.S_mo_40670

open scoped Manifold ContDiff
open Set Filter Topology
open OMA.S_mo_40670

namespace OMA.Mo40670

noncomputable section

abbrev Coord := Fin 2 → ℂ
abbrev Curve := Real.Angle × Real.Angle
abbrev Surface := Curve × Curve

instance anglePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

instance angleCompact : CompactSpace Real.Angle :=
  inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))

def angleChart (a : Real.Angle) : OpenPartialHomeomorph Real.Angle ℝ :=
  (AddCircle.openPartialHomeomorphCoe (2 * Real.pi) (a.toReal - Real.pi)).symm

theorem mem_angleChart (a : Real.Angle) : a ∈ (angleChart a).source := by
  have ha : a.toReal ∈ (angleChart a).target := by
    change a.toReal - Real.pi < a.toReal ∧
      a.toReal < a.toReal - Real.pi + 2 * Real.pi
    have := Real.pi_pos
    constructor <;> linarith
  have hh := (angleChart a).map_target ha
  change (↑a.toReal : Real.Angle) ∈ (angleChart a).source at hh
  rwa [Real.Angle.coe_toReal] at hh

def curveChart (a : Curve) : OpenPartialHomeomorph Curve ℂ :=
  ((angleChart a.1).prod (angleChart a.2)).trans
    Complex.equivRealProdCLM.symm.toHomeomorph.toOpenPartialHomeomorph

def surfaceChart (p : Surface) : OpenPartialHomeomorph Surface Coord :=
  ((curveChart p.1).prod (curveChart p.2)).trans
    (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm.toHomeomorph.toOpenPartialHomeomorph

instance surfaceCharted : ChartedSpace Coord Surface where
  atlas := range surfaceChart
  chartAt := surfaceChart
  mem_chart_source p := by simp [surfaceChart, curveChart, mem_angleChart]
  chart_mem_atlas p := mem_range_self p

def cover : Coord →+ Surface where
  toFun z := ((↑(z 0).re, ↑(z 0).im), (↑(z 1).re, ↑(z 1).im))
  map_zero' := by
    simp [AddCircle.coe_zero]
  map_add' x y := by
    simp [Complex.add_re, Complex.add_im, AddCircle.coe_add]

theorem cover_apply (z : Coord) :
    cover z = ((↑(z 0).re, ↑(z 0).im), (↑(z 1).re, ↑(z 1).im)) := rfl

theorem surfaceChart_symm (p : Surface) (z : Coord) : (surfaceChart p).symm z = cover z := rfl

theorem cover_chart (p : Surface) : cover (surfaceChart p p) = p := by
  rw [← surfaceChart_symm p]
  exact (surfaceChart p).left_inv (mem_chart_source Coord p)

theorem cover_surj : Function.Surjective cover :=
  fun p => ⟨surfaceChart p p, cover_chart p⟩

theorem surfaceTransition (p q : Surface) :
    ContDiffOn ℂ ω (fun z => surfaceChart q ((surfaceChart p).symm z))
      ((surfaceChart p).symm.trans (surfaceChart q)).source := by
  intro z hz
  rw [OpenPartialHomeomorph.trans_source] at hz
  let w := surfaceChart q (cover z)
  have hz' : cover z ∈ (surfaceChart q).source := by
    simpa only [mem_preimage, surfaceChart_symm] using hz.2
  have hw : w ∈ (surfaceChart q).target := (surfaceChart q).map_source hz'
  have hwz : cover w = cover z := by
    rw [← surfaceChart_symm q]
    exact (surfaceChart q).left_inv hz'
  have ht : Continuous (fun t : Coord => w + (t - z)) :=
    continuous_const.add (continuous_id.sub continuous_const)
  have he : ∀ᶠ t in 𝓝 z, w + (t - z) ∈ (surfaceChart q).target :=
    ht.continuousAt.preimage_mem_nhds
      ((surfaceChart q).open_target.mem_nhds (by simpa using hw))
  have hEq : (fun t : Coord => surfaceChart q ((surfaceChart p).symm t))
      =ᶠ[𝓝 z] (fun t : Coord => w + (t - z)) := by
    filter_upwards [he] with t ht'
    have hc : cover (w + (t - z)) = cover t := by
      rw [map_add, map_sub, hwz]
      abel
    rw [surfaceChart_symm, ← hc, ← surfaceChart_symm q]
    exact (surfaceChart q).right_inv ht'
  exact ((contDiff_const.add (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
    hEq).contDiffWithinAt

instance surfaceManifold : IsManifold 𝓘(ℂ, Coord) ω Surface := by
  letI : HasGroupoid Surface (contDiffGroupoid ω 𝓘(ℂ, Coord)) := by
    constructor
    intro e e' he he'
    obtain ⟨p, rfl⟩ := he
    obtain ⟨q, rfl⟩ := he'
    change ContDiffOn ℂ ω (fun z => surfaceChart q ((surfaceChart p).symm z))
          _ ∧ ContDiffOn ℂ ω (fun z => surfaceChart p ((surfaceChart q).symm z)) _
    simpa using And.intro (surfaceTransition p q) (surfaceTransition q p)
  exact IsManifold.mk

theorem trace_ne_zero
    (a d x y e s t : ℝ)
    (h : 2 * a * d - 2 * (x^2 + y^2) + a * e -
      2 * (x * s + y * t) - 2 * (s^2 + t^2) = 0)
    (hne : s ≠ 0 ∨ t ≠ 0) : a ≠ 0 := by
  intro ha
  have hp : 0 < s^2 + t^2 := by
    rcases hne with hs | ht
    · nlinarith [sq_pos_of_ne_zero hs, sq_nonneg t]
    · nlinarith [sq_nonneg s, sq_pos_of_ne_zero ht]
  rw [ha] at h
  nlinarith [sq_nonneg (2*x+s), sq_nonneg (2*y+t)]

theorem matrix_obstruction (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (ha : A 1 0 = star (A 0 1)) (hb : B 1 0 = star (B 0 1))
    (hA : (A 0 0).im = 0) (hB : B 0 0 = 0) (hne : B 0 1 ≠ 0)
    (h : wedgeCoefficient A A + wedgeCoefficient A B + wedgeCoefficient B B = 0) :
    (A 0 0).re ≠ 0 := by
  have hr := congrArg Complex.re h
  simp only [wedgeCoefficient, ha, hb, hB, mul_zero, zero_mul,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.zero_re] at hr
  apply trace_ne_zero (A 0 0).re (A 1 1).re (A 0 1).re (A 0 1).im
    (B 1 1).re (B 0 1).re (B 0 1).im
  · rw [hA] at hr
    linear_combination hr
  · by_contra! hboth
    apply hne
    exact Complex.ext hboth.1 hboth.2

def sigma (p : Surface) : ℝ :=
  p.1.1.cos * p.2.1.sin + p.1.1.sin * p.2.2.sin

def reAt (i : Fin 2) : Coord →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj i)

def imAt (i : Fin 2) : Coord →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj i)

def sigmaLift (z : Coord) : ℝ :=
  Real.cos (reAt 0 z) * Real.sin (reAt 1 z) +
    Real.sin (reAt 0 z) * Real.sin (imAt 1 z)

theorem sigma_cover : sigma ∘ cover = sigmaLift := by
  funext z
  simp [sigma, sigmaLift, cover_apply, reAt, imAt, Real.Angle.sin_coe, Real.Angle.cos_coe]

theorem sigmaLift_smooth : ContDiff ℝ ∞ sigmaLift := by
  unfold sigmaLift
  fun_prop

theorem sigma_smooth : ContMDiff 𝓘(ℝ, Coord) 𝓘(ℝ, ℝ) ∞ sigma := by
  intro p
  rw [contMDiffAt_iff]
  constructor
  · have hc₀ := Real.Angle.continuous_cos.comp (continuous_fst.comp continuous_fst :
        Continuous (fun q : Surface => q.1.1))
    have hs₀ := Real.Angle.continuous_sin.comp (continuous_fst.comp continuous_fst :
        Continuous (fun q : Surface => q.1.1))
    have hs₁ := Real.Angle.continuous_sin.comp (continuous_fst.comp continuous_snd :
        Continuous (fun q : Surface => q.2.1))
    have hs₂ := Real.Angle.continuous_sin.comp (continuous_snd.comp continuous_snd :
        Continuous (fun q : Surface => q.2.2))
    exact ((hc₀.mul hs₁).add (hs₀.mul hs₂)).continuousAt
  · change ContDiffWithinAt ℝ ∞ (sigma ∘ (surfaceChart p).symm) _ _
    have he : (sigma ∘ (surfaceChart p).symm) = sigma ∘ cover := by
      funext z
      rw [Function.comp_apply, Function.comp_apply, surfaceChart_symm]
    rw [he, sigma_cover]
    exact sigmaLift_smooth.contDiffAt.contDiffWithinAt

def basisX (i : Fin 2) : Coord := Pi.single i 1
def basisY (i : Fin 2) : Coord := Pi.single i Complex.I

abbrev Hess {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (z v w : E) : ℝ := fderiv ℝ (fderiv ℝ f) z v w

theorem hess_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (z v w : E) :
    Hess f z v w = fderiv ℝ (fun t => fderiv ℝ f t w) z v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.contDiffAt.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

theorem sigmaLift_fderiv (z v : Coord) :
    fderiv ℝ sigmaLift z v =
      (-(Real.sin (reAt 0 z)) * reAt 0 v) * Real.sin (reAt 1 z) +
      Real.cos (reAt 0 z) * (Real.cos (reAt 1 z) * reAt 1 v) +
      (Real.cos (reAt 0 z) * reAt 0 v) * Real.sin (imAt 1 z) +
      Real.sin (reAt 0 z) * (Real.cos (imAt 1 z) * imAt 1 v) := by
  have h : HasFDerivAt sigmaLift _ z :=
    ((reAt 0).hasFDerivAt.cos.mul (reAt 1).hasFDerivAt.sin).add
      ((reAt 0).hasFDerivAt.sin.mul (imAt 1).hasFDerivAt.sin)
  rw [h.fderiv]
  simp
  ring

theorem sigmaLift_X (z : Coord) :
    fderiv ℝ sigmaLift z (basisX 0) =
      -(Real.sin (reAt 0 z)) * Real.sin (reAt 1 z) +
        Real.cos (reAt 0 z) * Real.sin (imAt 1 z) := by
  rw [sigmaLift_fderiv]
  norm_num [reAt, imAt, basisX, Pi.single_apply]

theorem sigmaLift_Y (z : Coord) : fderiv ℝ sigmaLift z (basisY 0) = 0 := by
  rw [sigmaLift_fderiv]
  norm_num [reAt, imAt, basisY, Pi.single_apply]

theorem sigmaLift_hess (z v : Coord) (hz : z 1 = 0) :
    Hess sigmaLift z v (basisX 0) =
      -(Real.sin (reAt 0 z)) * reAt 1 v + Real.cos (reAt 0 z) * imAt 1 v := by
  rw [hess_apply sigmaLift_smooth]
  simp only [sigmaLift_X]
  have h : HasFDerivAt (fun t => -Real.sin (reAt 0 t) * Real.sin (reAt 1 t) +
      Real.cos (reAt 0 t) * Real.sin (imAt 1 t)) _ z :=
    ((reAt 0).hasFDerivAt.sin.neg.mul (reAt 1).hasFDerivAt.sin).add
      ((reAt 0).hasFDerivAt.cos.mul (imAt 1).hasFDerivAt.sin)
  rw [h.fderiv]
  have hr : reAt 1 z = 0 := by simp [reAt, hz]
  have hi : imAt 1 z = 0 := by simp [imAt, hz]
  simp [hr, hi]

theorem sigmaLift_hess_Y (z v : Coord) : Hess sigmaLift z v (basisY 0) = 0 := by
  rw [hess_apply sigmaLift_smooth]
  simp only [sigmaLift_Y]
  have h : HasFDerivAt (fun _ : Coord => (0 : ℝ)) 0 z := hasFDerivAt_const (𝕜 := ℝ) _ _
  rw [h.fderiv]
  rfl

theorem dolbeault_diag_re (f : Coord → ℝ) (z : Coord) (i : Fin 2) :
    (dolbeaultMatrix f z i i).re =
      Hess f z (basisX i) (basisX i) + Hess f z (basisY i) (basisY i) := by
  simp [dolbeaultMatrix, basisX, basisY, Complex.mul_re]

theorem dolbeault_diag_im {f : Coord → ℝ} (hf : ContDiff ℝ ∞ f) (z : Coord) (i : Fin 2) :
    (dolbeaultMatrix f z i i).im = 0 := by
  have h := hf.contDiffAt.isSymmSndFDerivAt (x := z) (by simp; exact WithTop.coe_le_coe.mpr le_top : minSmoothness ℝ 2 ≤ ∞)
  simp [dolbeaultMatrix, Complex.mul_im, h.eq (Pi.single i Complex.I) (Pi.single i 1)]

theorem dolbeault_offdiag {f : Coord → ℝ} (hf : ContDiff ℝ ∞ f) (z : Coord) :
    dolbeaultMatrix f z 1 0 = star (dolbeaultMatrix f z 0 1) := by
  have h := hf.contDiffAt.isSymmSndFDerivAt (x := z) (by simp; exact WithTop.coe_le_coe.mpr le_top : minSmoothness ℝ 2 ≤ ∞)
  apply Complex.ext
  · simp [dolbeaultMatrix, Complex.star_def, Complex.mul_re,
      h.eq (Pi.single 0 1) (Pi.single 1 1),
      h.eq (Pi.single 0 Complex.I) (Pi.single 1 Complex.I)]
  · simp [dolbeaultMatrix, Complex.star_def, Complex.mul_im,
      h.eq (Pi.single 0 Complex.I) (Pi.single 1 1),
      h.eq (Pi.single 0 1) (Pi.single 1 Complex.I)]

theorem sigmaLift_diag (z : Coord) (hz : z 1 = 0) : dolbeaultMatrix sigmaLift z 0 0 = 0 := by
  apply Complex.ext
  · rw [dolbeault_diag_re, sigmaLift_hess _ _ hz, sigmaLift_hess_Y]
    norm_num [reAt, imAt, basisX, Pi.single_apply]
  · exact dolbeault_diag_im sigmaLift_smooth z 0

theorem sigmaLift_offdiag (z : Coord) (hz : z 1 = 0) : dolbeaultMatrix sigmaLift z 0 1 ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  change (Complex.ofReal (Hess sigmaLift z (basisX 1) (basisX 0)) +
    Complex.ofReal (Hess sigmaLift z (basisY 1) (basisY 0)) +
    Complex.I * (Complex.ofReal (Hess sigmaLift z (basisY 1) (basisX 0)) -
      Complex.ofReal (Hess sigmaLift z (basisX 1) (basisY 0)))).re = 0 at hr
  change (Complex.ofReal (Hess sigmaLift z (basisX 1) (basisX 0)) +
    Complex.ofReal (Hess sigmaLift z (basisY 1) (basisY 0)) +
    Complex.I * (Complex.ofReal (Hess sigmaLift z (basisY 1) (basisX 0)) -
      Complex.ofReal (Hess sigmaLift z (basisX 1) (basisY 0)))).im = 0 at hi
  rw [sigmaLift_hess _ _ hz, sigmaLift_hess _ _ hz, sigmaLift_hess_Y, sigmaLift_hess_Y] at hr hi
  norm_num [Complex.mul_re, Complex.mul_im, reAt, imAt, basisX, basisY, Pi.single_apply] at hr hi
  rw [Complex.sin_ofReal_re] at hr
  rw [Complex.cos_ofReal_re] at hi
  have hh := Real.sin_sq_add_cos_sq (z 0).re
  rw [hr, hi] at hh
  norm_num at hh

theorem lift_period (f : Surface → ℝ) (c : Coord) (hc : cover c = 0) :
    (fun z => (f ∘ cover) (z + c)) = f ∘ cover := by
  funext z
  simp [map_add, hc]

theorem dolbeault_period (f : Surface → ℝ) (z c : Coord) (hc : cover c = 0) :
    dolbeaultMatrix (f ∘ cover) (z + c) = dolbeaultMatrix (f ∘ cover) z := by
  have hd := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f ∘ cover) 2 c z
  rw [lift_period f c hc] at hd
  have hv (v w : Coord) : Hess (f ∘ cover) (z + c) v w = Hess (f ∘ cover) z v w := by
    have hh := DFunLike.congr_fun hd ![v, w]
    simpa [iteratedFDeriv_two_apply] using hh.symm
  ext i j : 2
  simp only [dolbeaultMatrix, hv]

theorem cover_chart_symm_fun (p : Surface) : ⇑(surfaceChart p).symm = cover :=
  funext (surfaceChart_symm p)

theorem lift_smooth {f : Surface → ℝ} (hf : ContMDiff 𝓘(ℝ, Coord) 𝓘(ℝ, ℝ) ∞ f) :
    ContDiff ℝ ∞ (f ∘ cover) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let p := cover z
  let w := surfaceChart p p
  let c := w - z
  have hc : cover c = 0 := by
    dsimp [c, w]
    rw [map_sub, cover_chart]
    exact sub_self _
  have hw := (contMDiffAt_iff.mp (hf p)).2
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at hw
  change ContDiffAt ℝ ∞ (f ∘ (surfaceChart p).symm) w at hw
  rw [cover_chart_symm_fun] at hw
  have hzw : z + c = w := by dsimp [c]; abel
  have hw' : ContDiffAt ℝ ∞ (f ∘ cover) ((fun t : Coord => t + c) z) := by
    change ContDiffAt ℝ ∞ (f ∘ cover) (z + c)
    rwa [hzw]
  have h := hw'.comp z (contDiff_id.add contDiff_const).contDiffAt
  change ContDiffAt ℝ ∞ (fun t => (f ∘ cover) (t + c)) z at h
  rwa [lift_period f c hc] at h

theorem equation_on_cover {f : Surface → ℝ}
    (heq : ∀ p : Surface,
      let e := chartAt Coord p
      let A := dolbeaultMatrix (f ∘ e.symm) (e p)
      let B := dolbeaultMatrix (sigma ∘ e.symm) (e p)
      wedgeCoefficient A A + wedgeCoefficient A B + wedgeCoefficient B B = 0)
    (z : Coord) :
    let A := dolbeaultMatrix (f ∘ cover) z
    let B := dolbeaultMatrix sigmaLift z
    wedgeCoefficient A A + wedgeCoefficient A B + wedgeCoefficient B B = 0 := by
  let p := cover z
  let w := surfaceChart p p
  let c := w - z
  have hc : cover c = 0 := by
    dsimp [c, w]
    rw [map_sub, cover_chart]
    exact sub_self _
  have hzw : z + c = w := by dsimp [c]; abel
  have he := heq p
  change wedgeCoefficient (dolbeaultMatrix (f ∘ (surfaceChart p).symm) w)
    (dolbeaultMatrix (f ∘ (surfaceChart p).symm) w) +
    wedgeCoefficient (dolbeaultMatrix (f ∘ (surfaceChart p).symm) w)
      (dolbeaultMatrix (sigma ∘ (surfaceChart p).symm) w) +
    wedgeCoefficient (dolbeaultMatrix (sigma ∘ (surfaceChart p).symm) w)
      (dolbeaultMatrix (sigma ∘ (surfaceChart p).symm) w) = 0 at he
  rw [cover_chart_symm_fun, ← hzw, dolbeault_period f z c hc,
    dolbeault_period sigma z c hc, sigma_cover] at he
  exact he

theorem hess_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v w : E) :
    Continuous (fun z => Hess f z v w) := by
  have hh : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)).fderiv_right (by simp)
  exact (hh.continuous.clm_apply continuous_const).clm_apply continuous_const

theorem deriv2_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (z v : E) (t : ℝ) :
    deriv (deriv (fun s : ℝ => f (z + s • v))) t = Hess f (z + t • v) v v := by
  have hline (s : ℝ) : HasDerivAt (fun x : ℝ => z + x • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add z
  have he : deriv (fun s : ℝ => f (z + s • v)) =
      (fun s : ℝ => fderiv ℝ f (z + s • v) v) := by
    funext s
    exact (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s (hline s)).deriv
  rw [he, hess_apply hf]
  have hg : ContDiff ℝ ∞ (fun p => fderiv ℝ f p v) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  exact (((hg.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hline t)).deriv

theorem hess_nonpos_of_line_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (z v : E)
    (hmax : ∀ t : ℝ, f (z + t • v) ≤ f z) : Hess f z v v ≤ 0 := by
  by_contra! h
  let g := fun t : ℝ => f (z + t • v)
  have hc : Continuous g := by
    exact hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hd : Continuous (fun t => deriv (deriv g) t) := by
    simp only [g, deriv2_line hf]
    exact (hess_continuous hf v v).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hpos : (0 : ℝ) ∈ {t | 0 < deriv (deriv g) t} := by
    simpa [g, deriv2_line hf] using h
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const hd).mem_nhds hpos)
  have hconv := strictConvexOn_of_deriv2_pos' (convex_Ioo (-ε) ε) hc.continuousOn
    (fun x hx => hb (by
      have hh := mem_Ioo.mp hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact hh))
  have hl : -(ε / 2) ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hr : ε / 2 ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hmid := hconv.2 hl hr (by linarith : -(ε/2) ≠ ε/2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hzero : (1 / 2 : ℝ) • (-(ε / 2)) + (1 / 2 : ℝ) • (ε / 2) = 0 := by
    simp [smul_eq_mul]
  rw [hzero] at hmid
  simp only [g, zero_smul, add_zero, smul_eq_mul] at hmid
  linarith [hmax (-(ε / 2)), hmax (ε / 2)]

theorem hess_nonneg_of_line_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (z v : E)
    (hmin : ∀ t : ℝ, f z ≤ f (z + t • v)) : 0 ≤ Hess f z v v := by
  have hh := hess_nonpos_of_line_max hf.neg z v (fun t => neg_le_neg (hmin t))
  rw [hess_apply hf.neg] at hh
  rw [hess_apply hf]
  simpa only [fderiv_fun_neg, ContinuousLinearMap.neg_apply, neg_nonpos] using hh

theorem no_solution_on_torus (f : Surface → ℝ)
    (hf : ContMDiff 𝓘(ℝ, Coord) 𝓘(ℝ, ℝ) ∞ f)
    (heq : ∀ p : Surface,
      let e := chartAt Coord p
      let A := dolbeaultMatrix (f ∘ e.symm) (e p)
      let B := dolbeaultMatrix (sigma ∘ e.symm) (e p)
      wedgeCoefficient A A + wedgeCoefficient A B + wedgeCoefficient B B = 0) : False := by
  let u := f ∘ cover
  have hu : ContDiff ℝ ∞ u := lift_smooth hf
  let d := fun z : Coord => (dolbeaultMatrix u z 0 0).re
  have hd : Continuous d := by
    simp only [d, dolbeault_diag_re]
    exact (hess_continuous hu _ _).add (hess_continuous hu _ _)
  have hnz (z : Coord) (hz : z 1 = 0) : d z ≠ 0 :=
    matrix_obstruction _ _ (dolbeault_offdiag hu z) (dolbeault_offdiag sigmaLift_smooth z)
      (dolbeault_diag_im hu z 0) (sigmaLift_diag z hz) (sigmaLift_offdiag z hz)
      (equation_on_cover heq z)
  let slice := {z : Coord | z 1 = 0}
  have hpre : IsPreconnected slice :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 1).ker.convex).isPreconnected
  let w := fun a : Curve => f (a, 0)
  have hw : Continuous w := hf.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (univ : Set Curve).Nonempty)
    hw.continuousOn
  obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (univ : Set Curve).Nonempty)
    hw.continuousOn
  let liftPoint (q : Curve) : Coord := Pi.single 0 (Complex.mk q.1.toReal q.2.toReal)
  have hpoint (q : Curve) : cover (liftPoint q) = (q, 0) := by
    rcases q with ⟨q₁, q₂⟩
    simp [liftPoint, cover_apply, Pi.single_apply, Real.Angle.coe_toReal, AddCircle.coe_zero]
  have hz (q : Curve) : liftPoint q ∈ slice := by simp [slice, liftPoint, Pi.single_apply]
  have hval (z : Coord) (hs : z 1 = 0) :
      u z = w (cover z).1 := by
    have ht : (cover z).2 = 0 := by
      simp [cover_apply, hs, AddCircle.coe_zero]
    change f (cover z) = f ((cover z).1, 0)
    rw [← ht]
  have hx (v : Coord) (hv : v 1 = 0) :
      Hess u (liftPoint a) v v ≤ 0 := by
    apply hess_nonpos_of_line_max hu
    intro t
    rw [hval _ (by simp [liftPoint, Pi.single_apply, hv]),
      hval _ (hz a), hpoint a]
    exact ha (mem_univ _)
  have hy (v : Coord) (hv : v 1 = 0) :
      0 ≤ Hess u (liftPoint b) v v := by
    apply hess_nonneg_of_line_min hu
    intro t
    rw [hval _ (hz b), hpoint b,
      hval _ (by simp [liftPoint, Pi.single_apply, hv])]
    exact hb (mem_univ _)
  have he₁ : d (liftPoint a) ≤ 0 := by
    exact (dolbeault_diag_re u _ 0).trans_le
      (add_nonpos (hx _ (by simp [basisX, Pi.single_apply]))
        (hx _ (by simp [basisY, Pi.single_apply])))
  have he₂ : 0 ≤ d (liftPoint b) := by
    change 0 ≤ (dolbeaultMatrix u (liftPoint b) 0 0).re
    rw [dolbeault_diag_re]
    exact add_nonneg (hy _ (by simp [basisX, Pi.single_apply]))
      (hy _ (by simp [basisY, Pi.single_apply]))
  obtain ⟨z, hzs, hd0⟩ := hpre.intermediate_value (hz a) (hz b) hd.continuousOn ⟨he₁, he₂⟩
  exact hnz z hzs hd0

universe v

abbrev LargeSurface :=  ULift.{v} Surface

def largeChart (p : LargeSurface.{v}) : OpenPartialHomeomorph LargeSurface.{v} Coord :=
  (Homeomorph.ulift : LargeSurface.{v} ≃ₜ Surface).toOpenPartialHomeomorph.trans
    (surfaceChart p.down)

instance largeCharted : ChartedSpace Coord LargeSurface.{v} where
  atlas := range largeChart
  chartAt := largeChart
  mem_chart_source p := by
    simp [largeChart]
    change p.down ∈ (surfaceChart p.down).source
    exact mem_chart_source Coord p.down
  chart_mem_atlas p := mem_range_self p

theorem largeTransition (p q : LargeSurface.{v}) :
    ContDiffOn ℂ ω (fun z => largeChart q ((largeChart p).symm z))
      ((largeChart p).symm.trans (largeChart q)).source := by
  apply (surfaceTransition p.down q.down).mono
  intro z hz
  simpa [OpenPartialHomeomorph.trans_source, largeChart] using hz

instance largeManifold : IsManifold 𝓘(ℂ, Coord) ω LargeSurface.{v} := by
  letI : HasGroupoid LargeSurface.{v} (contDiffGroupoid ω 𝓘(ℂ, Coord)) := by
    constructor
    intro e e' he he'
    obtain ⟨p, rfl⟩ := he
    obtain ⟨q, rfl⟩ := he'
    change ContDiffOn ℂ ω (fun z => largeChart q ((largeChart p).symm z)) _ ∧
      ContDiffOn ℂ ω (fun z => largeChart p ((largeChart q).symm z)) _
    simpa using And.intro (largeTransition p q) (largeTransition q p)
  exact IsManifold.mk

instance largeCompact : CompactSpace LargeSurface.{v} :=
  Homeomorph.ulift.symm.compactSpace

theorem large_sigma_smooth :
    ContMDiff 𝓘(ℝ, Coord) 𝓘(ℝ, ℝ) ∞ (sigma ∘ (ULift.down : LargeSurface.{v} → Surface)) := by
  intro p
  rw [contMDiffAt_iff]
  have h := contMDiffAt_iff.mp (sigma_smooth p.down)
  exact ⟨h.1.comp Homeomorph.ulift.continuous.continuousAt, h.2⟩

theorem small_smooth {f : LargeSurface.{v} → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Coord) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff 𝓘(ℝ, Coord) 𝓘(ℝ, ℝ) ∞ (f ∘ ULift.up : Surface → ℝ) := by
  intro p
  rw [contMDiffAt_iff]
  have h := contMDiffAt_iff.mp (hf (ULift.up p))
  exact ⟨h.1.comp Homeomorph.ulift.symm.continuous.continuousAt, h.2⟩

end
end OMA.Mo40670

open OMA.Mo40670

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_40670.main) := by
  intro solvable
  obtain ⟨ρ, hρ, heq⟩ := solvable LargeSurface (sigma ∘ ULift.down) large_sigma_smooth
  apply no_solution_on_torus (ρ ∘ ULift.up) (small_smooth hρ)
  intro p
  exact heq (ULift.up p)
