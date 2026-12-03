import OMAStatements.S_mo_462304

open scoped Manifold ContDiff Topology
open OMA.S_mo_462304
open TopologicalSpace

namespace WickCounterexample
noncomputable section

-- The real spacetime is the punctured plane times two spatial coordinates.
-- Its complexification removes the two complex lines on which the metric degenerates.
def rad {K : Type} [Ring K] (e : K) (x : E K 4) : K :=
  x 0 ^ 2 + e * x 1 ^ 2

def dom {K : Type} [NontriviallyNormedField K] (e : K) : Opens (E K 4) :=
  ⟨{x | rad e x ≠ 0}, isOpen_ne.preimage (by unfold rad; fun_prop)⟩

abbrev Pdom := dom (1 : ℝ)
abbrev Adom := dom (1 : ℂ)

def Qdom : Opens (E ℝ 4) :=
  ⟨{x | 0 < x 0 + x 1 ∧ 0 < x 0 - x 1},
    show IsOpen ({x : E ℝ 4 | 0 < x 0 + x 1} ∩ {x : E ℝ 4 | 0 < x 0 - x 1}) from
      (isOpen_lt continuous_const (by fun_prop : Continuous (fun x : E ℝ 4 => x 0 + x 1))).inter
        (isOpen_lt continuous_const (by fun_prop : Continuous (fun x : E ℝ 4 => x 0 - x 1)))⟩

lemma qrad (x : Qdom) : rad (-1 : ℝ) x.val ≠ 0 := by
  obtain ⟨hp, hm⟩ := x.property
  have he : rad (-1 : ℝ) x.val = (x.val 0 + x.val 1) * (x.val 0 - x.val 1) := by
    unfold rad; ring
  exact he ▸ (mul_pos hp hm).ne'

def point (z : ℂ) (u v : ℝ) : E ℝ 4 := ![z.re, z.im, u, v]
def plane (x : E ℝ 4) : ℂ := ⟨x 0, x 1⟩

@[simp] lemma plane_point (z : ℂ) (u v : ℝ) : plane (point z u v) = z := by
  cases z; rfl

lemma point_plane (x : E ℝ 4) : point (plane x) (x 2) (x 3) = x := by
  ext i
  fin_cases i <;> rfl

lemma rad_plane (x : E ℝ 4) : rad (1 : ℝ) x = Complex.normSq (plane x) := by
  simp [rad, Complex.normSq_apply, plane, pow_two]

def ppoint (z : ℂ) (hz : z ≠ 0) (u v : ℝ) : Pdom :=
  ⟨point z u v, by
    change rad (1 : ℝ) (point z u v) ≠ 0
    rw [rad_plane, plane_point]
    exact fun h => hz (Complex.normSq_eq_zero.mp h)⟩

lemma pplane_ne (x : Pdom) : plane x.val ≠ 0 := by
  intro h
  have hx : rad (1 : ℝ) x.val ≠ 0 := x.property
  rw [rad_plane, h, map_zero] at hx
  exact hx rfl

instance pconn : ConnectedSpace Pdom := by
  let f : ℂ × ℝ × ℝ → Pdom :=
    fun a => ppoint (Complex.exp a.1) (Complex.exp_ne_zero _) a.2.1 a.2.2
  apply Function.Surjective.connectedSpace (f := f)
  · intro x
    refine ⟨(Complex.log (plane x.val), x.val 2, x.val 3), Subtype.ext ?_⟩
    change point (Complex.exp _) _ _ = _
    rw [Complex.exp_log (pplane_ne x), point_plane]
  · apply Continuous.subtype_mk
    unfold point
    fun_prop

lemma factor_rad (x : E ℂ 4) :
    rad (1 : ℂ) x = (x 0 + Complex.I * x 1) * (x 0 - Complex.I * x 1) := by
  unfold rad
  linear_combination x 1 ^ 2 * Complex.I_sq

def apoint (z w u v : ℂ) : E ℂ 4 :=
  ![(z + w) / 2, (z - w) / (2 * Complex.I), u, v]

lemma apoint_left (z w u v : ℂ) :
    apoint z w u v 0 + Complex.I * apoint z w u v 1 = z := by
  change (z + w) / 2 + Complex.I * ((z - w) / (2 * Complex.I)) = z
  field_simp [Complex.I_ne_zero]
  <;> ring

lemma apoint_right (z w u v : ℂ) :
    apoint z w u v 0 - Complex.I * apoint z w u v 1 = w := by
  change (z + w) / 2 - Complex.I * ((z - w) / (2 * Complex.I)) = w
  field_simp [Complex.I_ne_zero]
  <;> ring

lemma apoint_coords (x : E ℂ 4) :
    apoint (x 0 + Complex.I * x 1) (x 0 - Complex.I * x 1) (x 2) (x 3) = x := by
  ext i
  fin_cases i
  · change ((x 0 + Complex.I * x 1) + (x 0 - Complex.I * x 1)) / 2 = x 0
    ring
  · change ((x 0 + Complex.I * x 1) - (x 0 - Complex.I * x 1)) / (2 * Complex.I) = x 1
    field_simp [Complex.I_ne_zero] <;> ring
  · rfl
  · rfl

instance aconn : ConnectedSpace Adom := by
  let f : ℂ × ℂ × ℂ × ℂ → Adom :=
    fun a => ⟨apoint (Complex.exp a.1) (Complex.exp a.2.1) a.2.2.1 a.2.2.2, by
      change rad (1 : ℂ) (apoint _ _ _ _) ≠ 0
      rw [factor_rad, apoint_left, apoint_right]
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)⟩
  apply Function.Surjective.connectedSpace (f := f)
  · intro x
    have h : (x.val 0 + Complex.I * x.val 1) * (x.val 0 - Complex.I * x.val 1) ≠ 0 :=
      factor_rad x.val ▸ x.property
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp h
    refine ⟨(Complex.log (x.val 0 + Complex.I * x.val 1),
      Complex.log (x.val 0 - Complex.I * x.val 1), x.val 2, x.val 3), Subtype.ext ?_⟩
    change apoint (Complex.exp _) (Complex.exp _) _ _ = _
    rw [Complex.exp_log h₁, Complex.exp_log h₂, apoint_coords]
  · apply Continuous.subtype_mk
    unfold apoint
    fun_prop

def baseR : E ℝ 4 := ![1, 0, 0, 0]

lemma baseQmem : baseR ∈ Qdom := by
  change 0 < (1 : ℝ) + 0 ∧ 0 < (1 : ℝ) - 0
  norm_num

instance qconn : ConnectedSpace Qdom := by
  apply isConnected_iff_connectedSpace.mp
  refine ⟨⟨baseR, baseQmem⟩, Convex.isPreconnected ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 < x 0 + x 1 ∧ 0 < x 0 - x 1 at hx
  change 0 < y 0 + y 1 ∧ 0 < y 0 - y 1 at hy
  change 0 < (a * x 0 + b * y 0) + (a * x 1 + b * y 1) ∧
    0 < (a * x 0 + b * y 0) - (a * x 1 + b * y 1)
  have aux (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : 0 < a*u + b*v := by
    rcases ha.eq_or_lt with he | hp
    · have : b = 1 := by linarith
      simp [← he, this, hv]
    · exact add_pos_of_pos_of_nonneg (mul_pos hp hu) (mul_nonneg hb hv.le)
  constructor
  · convert aux _ _ hx.1 hy.1 using 1 <;> ring
  · convert aux _ _ hx.2 hy.2 using 1 <;> ring

abbrev openMfd {K : Type} [NontriviallyNormedField K] {k : ℕ∞ω}
    (U : Opens (E K 4)) [SecondCountableTopology (E K 4)] [ConnectedSpace U] :
    Mfd K 4 k where
  X := U
  top := inferInstance
  charts := inferInstance
  reg := inferInstance
  sep := inferInstance
  count := inferInstance
  conn := inferInstance

abbrev P : R4 := openMfd Pdom
abbrev Q : R4 := openMfd Qdom
abbrev A : C4 := openMfd Adom


def axis {K : Type} [NontriviallyNormedField K] (i : Fin 4) : E K 4 →L[K] K :=
  ContinuousLinearMap.proj i

def radialCL {K : Type} [NontriviallyNormedField K] (e : K) (x : E K 4) :
    E K 4 →L[K] K :=
  x 0 • axis 0 + (e * x 1) • axis 1

def angularCL {K : Type} [NontriviallyNormedField K] (x : E K 4) :
    E K 4 →L[K] K :=
  x 0 • axis 1 - x 1 • axis 0

-- The real Lorentzian metric is a positive multiple of
-- d(log r)^2 - d(theta)^2 + dx₂^2 + dx₃^2 in local polar coordinates.
def bil {K : Type} [NontriviallyNormedField K] (e : K) (x : E K 4) :
    E K 4 →L[K] E K 4 →L[K] K :=
  (radialCL e x).smulRight (radialCL e x) -
    e • (angularCL x).smulRight (angularCL x) +
    rad e x ^ 2 • ((axis 2).smulRight (axis 2) + (axis 3).smulRight (axis 3))

@[simp] lemma radial_eval {K : Type} [NontriviallyNormedField K] (e : K) (x v : E K 4) :
    radialCL e x v = x 0 * v 0 + e * x 1 * v 1 := rfl

@[simp] lemma angular_eval {K : Type} [NontriviallyNormedField K] (x v : E K 4) :
    angularCL x v = x 0 * v 1 - x 1 * v 0 := rfl

lemma bil_eval {K : Type} [NontriviallyNormedField K] (e : K) (x v w : E K 4) :
    bil e x v w = radialCL e x v * radialCL e x w -
      e * (angularCL x v * angularCL x w) +
      rad e x ^ 2 * (v 2 * w 2 + v 3 * w 3) := rfl

def angular {K : Type} [NontriviallyNormedField K] (e : K) (x : E K 4) : E K 4 :=
  ![-e * x 1, x 0, 0, 0]

def radial {K : Type} [NontriviallyNormedField K] (x : E K 4) : E K 4 :=
  ![x 0, x 1, 0, 0]

@[simp] lemma radial_angular {K : Type} [NontriviallyNormedField K] (e : K) (x : E K 4) :
    radialCL e x (angular e x) = 0 := by
  simp [angular]
  ring

@[simp] lemma angular_angular {K : Type} [NontriviallyNormedField K] (e : K) (x : E K 4) :
    angularCL x (angular e x) = rad e x := by
  simp [angular, rad]
  ring

@[simp] lemma radial_radial {K : Type} [NontriviallyNormedField K] (e : K) (x : E K 4) :
    radialCL e x (radial x) = rad e x := by
  simp [radial, rad]
  ring

@[simp] lemma angular_radial {K : Type} [NontriviallyNormedField K] (x : E K 4) :
    angularCL x (radial x) = 0 := by
  simp [radial, mul_comm]

lemma coordinates_zero {K : Type} [NontriviallyNormedField K] {e : K} {x v : E K 4}
    (hx : rad e x ≠ 0) (h₀ : radialCL e x v = 0) (h₁ : angularCL x v = 0)
    (h₂ : v 2 = 0) (h₃ : v 3 = 0) : v = 0 := by
  simp only [radial_eval, angular_eval] at h₀ h₁
  have hv₀ : rad e x * v 0 = 0 := by
    unfold rad
    linear_combination x 0 * h₀ - e * x 1 * h₁
  have hv₁ : rad e x * v 1 = 0 := by
    unfold rad
    linear_combination x 1 * h₀ + x 0 * h₁
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp hv₀).resolve_left hx
  · exact (mul_eq_zero.mp hv₁).resolve_left hx
  · exact h₂
  · exact h₃

lemma bil_nd {K : Type} [NontriviallyNormedField K] {e : K} (he : e ≠ 0) {x : E K 4}
    (hx : rad e x ≠ 0) (v : E K 4) (h : ∀ w, bil e x v w = 0) : v = 0 := by
  apply coordinates_zero hx
  · have hh := h (radial x)
    rw [bil_eval, radial_radial, angular_radial] at hh
    simp [radial] at hh
    exact hh.resolve_right hx
  · have hh := h (angular e x)
    rw [bil_eval, radial_angular, angular_angular] at hh
    simp [angular] at hh
    exact (hh.resolve_left he).resolve_right hx
  · have hh := h (![0,0,1,0] : E K 4)
    simp [bil_eval, hx] at hh
    exact hh
  · have hh := h (![0,0,0,1] : E K 4)
    simp [bil_eval, hx] at hh
    exact hh

lemma bil_regular {K : Type} [NontriviallyNormedField K] {k : ℕ∞ω}
    (e : K) (v w : E K 4) : ContDiff K k (fun x => bil e x v w) := by
  simp only [bil_eval, radial_eval, angular_eval, rad]
  fun_prop


section OpenCharts

variable {K V W M : Type} [NontriviallyNormedField K]
  [NormedAddCommGroup V] [NormedSpace K V]
  [NormedAddCommGroup W] [NormedSpace K W]

lemma open_chart (U : Opens V) (x : U) :
    (chartAt V x : U → V) = Subtype.val := by
  rw [Opens.chartAt_eq, chartAt_self_eq]
  rfl

lemma open_extchart (U : Opens V) (x : U) :
    (extChartAt 𝓘(K, V) x : U → V) = Subtype.val := by
  change (chartAt V x : U → V) = _
  exact open_chart U x

lemma open_chart_inv (U : Opens V) (x : U) {y : V}
    (hy : y ∈ (chartAt V x).target) : ((chartAt V x).symm y).val = y := by
  simpa only [open_chart] using (chartAt V x).right_inv hy

lemma open_val_deriv (U : Opens V) (x : U) :
    HasMFDerivAt 𝓘(K, V) 𝓘(K, V) (Subtype.val : U → V) x (ContinuousLinearMap.id K V) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have he : (Subtype.val ∘ (chartAt V x).symm : V → V) =ᶠ[𝓝 x.val] id := by
    have hx : x.val ∈ (chartAt V x).target := by
      rw [← congrFun (open_chart U x) x]
      exact (chartAt V x).map_source (mem_chart_source V x)
    filter_upwards [(chartAt V x).open_target.mem_nhds hx] with y hy
    exact open_chart_inv U x hy
  have hid : HasFDerivAt (id : V → V) (ContinuousLinearMap.id K V) x.val := hasFDerivAt_id x.val
  have hd := hid.congr_of_eventuallyEq he
  change HasFDerivWithinAt (Subtype.val ∘ (chartAt V x).symm : V → V)
    (ContinuousLinearMap.id K V) (Set.range (𝓘(K, V) : V → V)) x.val
  exact hd.hasFDerivWithinAt

variable [TopologicalSpace M] [ChartedSpace W M]

lemma open_lift_smooth {U : Opens V} {f : M → U} {k : ℕ∞ω}
    (hf : ContMDiff 𝓘(K, W) 𝓘(K, V) k (Subtype.val ∘ f)) :
    ContMDiff 𝓘(K, W) 𝓘(K, V) k f := by
  have hc : Continuous f := Topology.IsEmbedding.subtypeVal.continuous_iff.mpr hf.continuous
  intro x
  apply contMDiffAt_iff_target.mpr
  rw [open_extchart]
  exact ⟨hc.continuousAt, hf x⟩

lemma open_lift_deriv {U : Opens V} {f : M → U} {x : M}
    {L : W →L[K] V} (hc : ContinuousAt f x)
    (hf : HasMFDerivAt 𝓘(K, W) 𝓘(K, V) (Subtype.val ∘ f) x L) :
    HasMFDerivAt 𝓘(K, W) 𝓘(K, V) f x L := by
  refine ⟨hc, ?_⟩
  have h := hf.2
  simp only [writtenInExtChartAt, open_extchart, extChartAt_model_space_eq_id,
    Function.comp_assoc] at h ⊢
  exact h

lemma open_chart_inv_deriv (U : Opens V) (x : U) (y : V)
    (hy : y ∈ (chartAt V x).target) :
    mfderiv 𝓘(K, V) 𝓘(K, V) (chartAt V x).symm y = ContinuousLinearMap.id K V := by
  have ho := (chartAt V x).open_target.mem_nhds hy
  have hc : ContinuousAt ((chartAt V x).symm : V → U) y :=
    ((chartAt V x).symm.continuousOn y hy).continuousAt ho
  have he : (Subtype.val ∘ (chartAt V x).symm : V → V) =ᶠ[𝓝 y] id := by
    filter_upwards [ho] with z hz
    exact open_chart_inv U x hz
  have hid : HasFDerivAt (id : V → V) (ContinuousLinearMap.id K V) y := hasFDerivAt_id y
  have hd := hid.congr_of_eventuallyEq he
  exact (open_lift_deriv hc (hasMFDerivAt_iff_hasFDerivAt.mpr hd)).mfderiv

end OpenCharts

def openMetric {K : Type} [NontriviallyNormedField K] {k : ℕ∞ω}
    (U : Opens (E K 4)) [SecondCountableTopology (E K 4)] [ConnectedSpace U]
    (e : K) (he : e ≠ 0) (hU : ∀ x : U, rad e x.val ≠ 0) :
    Metric (openMfd (k := k) U) where
  g x := bil e x.val
  symm x v w := by
    change E K 4 at v w
    change bil e x.val v w = bil e x.val w v
    simp only [bil_eval]
    ring
  nd x v h := bil_nd he (hU x) v h
  regular p v w := by
    change ContDiffOn K k
      (fun a => bil e ((chartAt (E K 4) p).symm a).val
        (mfderiv (I K 4) (I K 4) (chartAt (E K 4) p).symm a v)
        (mfderiv (I K 4) (I K 4) (chartAt (E K 4) p).symm a w))
      (chartAt (E K 4) p).target
    apply (bil_regular e v w).contDiffOn.congr
    intro a ha
    rw [open_chart_inv U p ha, open_chart_inv_deriv U p a ha]
    rfl

abbrev pm : Metric P := openMetric Pdom 1 one_ne_zero (fun x => x.property)
abbrev qm : Metric Q := openMetric Qdom (-1) (by norm_num) qrad
abbrev am : Metric A := openMetric Adom 1 one_ne_zero (fun x => x.property)


-- Multiplication of the second coordinate by I gives the Riemannian slice.
def sliceCL (e : ℂ) : E ℝ 4 →L[ℝ] E ℂ 4 :=
  ContinuousLinearMap.pi fun j =>
    (if j = 1 then e else 1) • (Complex.ofRealCLM.comp (axis j))

@[simp] lemma sliceCL_eval (e : ℂ) (v : E ℝ 4) (j : Fin 4) :
    sliceCL e v j = (if j = 1 then e else 1) * (v j : ℂ) := rfl

lemma rad_slice (e : ℂ) (x : E ℝ 4) :
    rad 1 (sliceCL e x) = (x 0 : ℂ)^2 + e^2 * (x 1 : ℂ)^2 := by
  simp [rad]
  ring

lemma pSlice_mem (x : Pdom) : sliceCL 1 x.val ∈ Adom := by
  change rad 1 (sliceCL 1 x.val) ≠ 0
  rw [rad_slice]
  have hx : rad (1 : ℝ) x.val ≠ 0 := x.property
  change x.val 0 ^ 2 + 1 * x.val 1 ^ 2 ≠ 0 at hx
  simpa only [one_pow, one_mul] using (show (x.val 0 : ℂ)^2 + (x.val 1 : ℂ)^2 ≠ 0 by
    exact_mod_cast (show x.val 0 ^ 2 + x.val 1 ^ 2 ≠ 0 by simpa only [one_mul] using hx))

lemma qSlice_mem (x : Qdom) : sliceCL Complex.I x.val ∈ Adom := by
  change rad 1 (sliceCL Complex.I x.val) ≠ 0
  rw [rad_slice, Complex.I_sq]
  change (x.val 0 : ℂ)^2 + (-1 : ℂ) * (x.val 1 : ℂ)^2 ≠ 0
  exact_mod_cast (show x.val 0 ^ 2 + (-1 : ℝ) * x.val 1 ^ 2 ≠ 0 from qrad x)

def unslice (e : ℂ) (x : E ℂ 4) : E ℝ 4 :=
  fun j => (((if j = 1 then e else 1) : ℂ) * x j).re

lemma unslice_continuous (e : ℂ) : Continuous (unslice e) := by
  unfold unslice
  fun_prop

lemma slice_leftInv {e : ℂ} (he : e ≠ 0) :
    Function.LeftInverse (unslice e⁻¹) (sliceCL e) := by
  intro x
  ext j
  by_cases hj : j = 1
  · simp [unslice, hj, he]
  · simp [unslice, hj]

lemma slice_bil_one (x v w : E ℝ 4) :
    bil 1 (sliceCL 1 x) (sliceCL 1 v) (sliceCL 1 w) = (bil 1 x v w : ℂ) := by
  simp [bil_eval, rad]

lemma slice_bil_I (x v w : E ℝ 4) :
    bil 1 (sliceCL Complex.I x) (sliceCL Complex.I v) (sliceCL Complex.I w) =
      (bil (-1) x v w : ℂ) := by
  have hi (a b : ℂ) : (Complex.I * a) * (Complex.I * b) = -(a * b) := by
    calc
      _ = Complex.I ^ 2 * (a * b) := by ring
      _ = _ := by rw [Complex.I_sq, neg_one_mul]
  have hw (a b c d : ℂ) :
      a * (Complex.I * b) - Complex.I * c * d = Complex.I * (a*b-c*d) := by ring
  simp only [bil_eval, radial_eval, angular_eval, rad_slice, sliceCL_eval]
  unfold rad
  norm_num [Complex.I_sq, hi, hw]
  push_cast
  ring_nf <;> simp

def conjMap (e : ℝ) : E ℂ 4 →ₗ[ℝ] E ℂ 4 :=
  LinearMap.pi fun j => (if j = 1 then e else 1) •
    (Complex.conjCLE.toContinuousLinearMap.toLinearMap.comp
      ((axis j).restrictScalars ℝ).toLinearMap)

@[simp] lemma conjMap_eval (e : ℝ) (x : E ℂ 4) (j : Fin 4) :
    conjMap e x j = (if j = 1 then e else 1) • (starRingEnd ℂ (x j)) := rfl

lemma conjMap_invol {e : ℝ} (he : e = 1 ∨ e = -1) :
    Function.Involutive (conjMap e) := by
  intro x
  ext j
  rcases he with rfl | rfl
  · simp
  · by_cases hj : j = 1 <;> simp [hj]

lemma conjMap_anti (e : ℝ) (x : E ℂ 4) :
    conjMap e (Complex.I • x) = -Complex.I • conjMap e x := by
  ext j
  by_cases hj : j = 1 <;> simp [hj, smul_eq_mul, Complex.real_smul, mul_left_comm]

lemma conjMap_real (x : E ℂ 4) :
    conjMap 1 x = x ↔ x ∈ Set.range (sliceCL 1) := by
  constructor
  · intro hx
    refine ⟨fun j => (x j).re, ?_⟩
    ext j
    have hh := congrFun hx j
    simp at hh
    exact Complex.ext (by simp) (by simp [Complex.conj_eq_iff_im.mp hh])
  · rintro ⟨v, rfl⟩
    ext j
    simp

lemma conjMap_imaginary (x : E ℂ 4) :
    conjMap (-1) x = x ↔ x ∈ Set.range (sliceCL Complex.I) := by
  constructor
  · intro hx
    refine ⟨fun j => if j = 1 then (x j).im else (x j).re, ?_⟩
    ext j
    have hh := congrFun hx j
    by_cases hj : j = 1
    · subst j
      simp at hh
      have hre := congrArg Complex.re hh
      have hzero : (x 1).re = 0 := by simp at hre; linarith
      exact Complex.ext (by simp [hzero, Complex.mul_re]) (by simp [Complex.mul_im])
    · simp [hj] at hh
      exact Complex.ext (by simp [hj])
        (by simp [hj, Complex.conj_eq_iff_im.mp hh])
  · rintro ⟨v, rfl⟩
    ext j
    by_cases hj : j = 1 <;> simp [hj]

lemma conjMap_commute : Function.Commute (conjMap 1) (conjMap (-1)) := by
  intro x
  ext j
  by_cases hj : j = 1 <;> simp [hj]


def exponentialArc (α speed : ℂ) (s : ℝ) : ℂ :=
  Complex.exp (α + (s : ℂ) * speed)

lemma exponentialArc_diff (α speed : ℂ) : ContDiff ℝ ∞ (exponentialArc α speed) := by
  let L : ℝ →L[ℝ] ℂ := speed • Complex.ofRealCLM
  have he : exponentialArc α speed = Complex.exp ∘ (fun s : ℝ => α + L s) := by
    funext s
    exact congrArg Complex.exp (congrArg (α + ·) (mul_comm (s : ℂ) speed))
  rw [he]
  exact Complex.contDiff_exp.comp (contDiff_const.add L.contDiff)

lemma exponentialArc_deriv (α speed : ℂ) (s : ℝ) :
    HasDerivAt (exponentialArc α speed) (exponentialArc α speed s * speed) s := by
  let L : ℝ →L[ℝ] ℂ := speed • Complex.ofRealCLM
  have he : exponentialArc α speed = Complex.exp ∘ (fun t : ℝ => α + L t) := by
    funext t
    exact congrArg Complex.exp (congrArg (α + ·) (mul_comm (t : ℂ) speed))
  have hd : HasFDerivAt (fun t : ℝ => α + L t) L s := L.hasFDerivAt.const_add α
  have h := (Complex.hasDerivAt_exp (α + L s)).comp_hasFDerivAt s hd
  rw [he]
  simpa [Function.comp_def, L, smul_eq_mul] using h.hasDerivAt

lemma radial_velocity (z speed : ℂ) (u v d f : ℝ) :
    radialCL 1 (point z u v) (point (z * speed) d f) =
      rad 1 (point z u v) * speed.re := by
  simp [point, rad, Complex.mul_re, Complex.mul_im]
  ring

lemma angular_velocity (z speed : ℂ) (u v d f : ℝ) :
    angularCL (point z u v) (point (z * speed) d f) =
      rad 1 (point z u v) * speed.im := by
  simp [point, rad, Complex.mul_re, Complex.mul_im]
  ring

lemma winding_speed (δ : ℂ) (d f : ℝ) :
    ∃ n : ℕ, let speed := δ + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
      0 < speed.im ∧ speed.re ^ 2 + d ^ 2 + f ^ 2 < speed.im ^ 2 := by
  let B := δ.re ^ 2 + d ^ 2 + f ^ 2
  obtain ⟨n, hn⟩ := exists_nat_gt ((B + 1 - δ.im) / (2 * Real.pi))
  have hπ : 0 < 2 * Real.pi := by positivity
  have hh := (div_lt_iff₀ hπ).mp hn
  refine ⟨n, ?_⟩
  change 0 < (δ + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im ∧
    (δ + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).re ^ 2 + d ^ 2 + f ^ 2 <
      (δ + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im ^ 2
  have hre : (δ + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).re = δ.re := by
    simp [Complex.add_re, Complex.mul_re, Complex.mul_im]
  have him : (δ + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
      δ.im + (n : ℝ) * (2 * Real.pi) := by
    simp [Complex.add_im, Complex.mul_re, Complex.mul_im]
  rw [hre, him]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hgt : B + 1 < δ.im + (n : ℝ) * (2 * Real.pi) := by linarith
  have h1 : 1 < δ.im + (n : ℝ) * (2 * Real.pi) := by linarith
  refine ⟨by linarith, ?_⟩
  dsimp [B] at hgt
  nlinarith [mul_pos (show 0 < δ.im + (n : ℝ) * (2 * Real.pi) by linarith)
    (show 0 < δ.im + (n : ℝ) * (2 * Real.pi) - 1 by linarith)]


def sliceFun (U : Opens (E ℝ 4)) (e : ℂ)
    (h : ∀ x : U, sliceCL e x.val ∈ Adom) (x : U) : Adom :=
  ⟨sliceCL e x.val, h x⟩

lemma sliceFun_cont (U : Opens (E ℝ 4)) (e : ℂ)
    (h : ∀ x : U, sliceCL e x.val ∈ Adom) : Continuous (sliceFun U e h) :=
  ((sliceCL e).continuous.comp continuous_subtype_val).subtype_mk h

lemma sliceFun_emb (U : Opens (E ℝ 4)) (e : ℂ) (he : e ≠ 0)
    (h : ∀ x : U, sliceCL e x.val ∈ Adom) : Topology.IsEmbedding (sliceFun U e h) := by
  apply Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
  exact ((slice_leftInv he).isEmbedding (unslice_continuous _) (sliceCL e).continuous).comp
    Topology.IsEmbedding.subtypeVal

lemma sliceFun_smooth (U : Opens (E ℝ 4)) (e : ℂ)
    (h : ∀ x : U, sliceCL e x.val ∈ Adom) :
    ContMDiff (I ℝ 4) IR ∞ (sliceFun U e h) :=
  open_lift_smooth ((sliceCL e).contDiff.contMDiff.comp contMDiff_subtype_val)

lemma sliceFun_deriv (U : Opens (E ℝ 4)) (e : ℂ)
    (h : ∀ x : U, sliceCL e x.val ∈ Adom) (x : U) :
    mfderiv (I ℝ 4) IR (sliceFun U e h) x = sliceCL e := by
  apply HasMFDerivAt.mfderiv
  apply open_lift_deriv (sliceFun_cont U e h).continuousAt
  have hc : HasMFDerivAt (I ℝ 4) IR (sliceCL e) x.val (sliceCL e) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr (sliceCL e).hasFDerivAt
  exact hc.comp x (open_val_deriv U x)

def baseP : Pdom := ⟨baseR, by
  change (1 : ℝ)^2 + 1 * 0^2 ≠ 0
  norm_num⟩

def baseQ : Qdom := ⟨baseR, baseQmem⟩

def leftSlice : Slice P pm A am where
  f := sliceFun Pdom 1 pSlice_mem
  emb := sliceFun_emb Pdom 1 one_ne_zero pSlice_mem
  smooth := sliceFun_smooth Pdom 1 pSlice_mem
  induced x v w := by
    change bil 1 (sliceCL 1 x.val) (mfderiv (I ℝ 4) IR (sliceFun Pdom 1 pSlice_mem) x v)
      (mfderiv (I ℝ 4) IR (sliceFun Pdom 1 pSlice_mem) x w) = (bil 1 x.val v w : ℂ)
    rw [sliceFun_deriv]
    exact slice_bil_one x.val v w

def rightSlice : Slice Q qm A am where
  f := sliceFun Qdom Complex.I qSlice_mem
  emb := sliceFun_emb Qdom Complex.I Complex.I_ne_zero qSlice_mem
  smooth := sliceFun_smooth Qdom Complex.I qSlice_mem
  induced x v w := by
    change bil 1 (sliceCL Complex.I x.val)
      (mfderiv (I ℝ 4) IR (sliceFun Qdom Complex.I qSlice_mem) x v)
      (mfderiv (I ℝ 4) IR (sliceFun Qdom Complex.I qSlice_mem) x w) = (bil (-1) x.val v w : ℂ)
    rw [sliceFun_deriv]
    exact slice_bil_I x.val v w

lemma bil_pos (e : ℝ) (he : e = -1 ∨ (e = 1)) (x v : E ℝ 4)
    (hx : rad e x ≠ 0) (hv : v ≠ 0) (horth : e = 1 → angularCL x v = 0) :
    0 < bil e x v v := by
  have hrad : 0 < rad e x ^ 2 := sq_pos_of_ne_zero hx
  have ha : 0 ≤ -e * (angularCL x v * angularCL x v) := by
    rcases he with h | h
    · simp [h, mul_self_nonneg]
    · simp [h, horth h]
  rw [bil_eval]
  by_contra! h
  have hv₀ : radialCL e x v = 0 := by
    nlinarith [mul_self_nonneg (radialCL e x v),
      mul_nonneg hrad.le (add_nonneg (mul_self_nonneg (v 2)) (mul_self_nonneg (v 3)))]
  have hv₁ : angularCL x v = 0 := by
    rcases he with hn | hp
    · rw [hn] at h
      -- The Riemannian angular term is a square.
      nlinarith [mul_self_nonneg (radialCL (-1) x v),
        mul_nonneg (sq_nonneg (rad (-1) x))
          (add_nonneg (mul_self_nonneg (v 2)) (mul_self_nonneg (v 3)))]
    · exact horth hp
  have hsum : v 2 * v 2 + v 3 * v 3 = 0 := by
    by_contra hn
    have hh : 0 < v 2 * v 2 + v 3 * v 3 :=
      (add_nonneg (mul_self_nonneg (v 2)) (mul_self_nonneg (v 3))).lt_of_ne (Ne.symm hn)
    nlinarith [mul_pos hrad hh, mul_self_nonneg (radialCL e x v)]
  exact hv (coordinates_zero hx hv₀ hv₁
    (by nlinarith [mul_self_nonneg (v 3)]) (by nlinarith [mul_self_nonneg (v 2)]))


lemma angular_model_smooth : ContDiff ℝ ∞ (angular (1 : ℝ)) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · change ContDiff ℝ ∞ (fun x : E ℝ 4 => -1 * x 1)
    fun_prop
  · change ContDiff ℝ ∞ (fun x : E ℝ 4 => x 0)
    fun_prop
  · exact contDiff_const
  · exact contDiff_const

lemma angular_smooth : ContMDiff (I ℝ 4) ((I ℝ 4).prod (I ℝ 4)) ∞
    (fun x : Pdom => (⟨x, angular 1 x.val⟩ : TangentBundle (I ℝ 4) Pdom)) := by
  let F : Pdom → TangentBundle (I ℝ 4) Pdom := fun x => ⟨x, angular 1 x.val⟩
  let G : Pdom → E ℝ 4 × E ℝ 4 := fun x => (x.val, angular 1 x.val)
  have hv : ContMDiff (I ℝ 4) (I ℝ 4) ∞ (Subtype.val : Pdom → E ℝ 4) :=
    contMDiff_subtype_val
  have hG : ContMDiff (I ℝ 4) 𝓘(ℝ, E ℝ 4 × E ℝ 4) ∞ G :=
    (contDiff_id.prodMk angular_model_smooth).contMDiff.comp hv
  intro x
  let c := chartAt (ModelProd (E ℝ 4) (E ℝ 4)) (F x)
  have hcoordinates (y : Pdom) (hy : y ∈ (chartAt (E ℝ 4) x).source) : c (F y) = (G y : ModelProd (E ℝ 4) (E ℝ 4)) := by
    change chartAt (ModelProd (E ℝ 4) (E ℝ 4)) (F x) (F y) = _
    rw [TangentBundle.chartAt, ← TangentBundle.trivializationAt_eq_localTriv]
    let t := trivializationAt (E ℝ 4) (TangentSpace (I ℝ 4)) x
    change ((chartAt (E ℝ 4) x) ((t (F y)).1), (t (F y)).2) = _
    have ht₁ : (t (F y)).1 = y := rfl
    have ht₂ : (t (F y)).2 = angular 1 y.val := by
      dsimp [t]
      rw [TangentBundle.trivializationAt_apply]
      change fderivWithin ℝ ((extChartAt (I ℝ 4) x) ∘ (extChartAt (I ℝ 4) y).symm)
        (Set.range (I ℝ 4 : E ℝ 4 → E ℝ 4)) ((extChartAt (I ℝ 4) y) y)
        (angular 1 y.val) = _
      rw [open_extchart, open_extchart]
      have hd := (open_val_deriv (K := ℝ) Pdom y).2
      change HasFDerivWithinAt (Subtype.val ∘ (extChartAt (I ℝ 4) y).symm)
        (ContinuousLinearMap.id ℝ (E ℝ 4)) (Set.range (I ℝ 4 : E ℝ 4 → E ℝ 4)) y.val at hd
      have hu : UniqueDiffWithinAt ℝ (Set.range (I ℝ 4 : E ℝ 4 → E ℝ 4)) y.val := by
        simpa using (uniqueDiffWithinAt_univ (𝕜 := ℝ) (x := y.val))
      rw [hd.fderivWithin hu]
      rfl
    rw [ht₁, ht₂, open_chart]
  have hx : F x ∈ c.source := mem_chart_source _ _
  have hx' : G x ∈ c.target := by
    rw [← hcoordinates x (mem_chart_source _ _)]
    exact c.map_source hx
  have hnear := (chartAt (E ℝ 4) x).open_source.mem_nhds (mem_chart_source (E ℝ 4) x)
  have he : F =ᶠ[𝓝 x] c.symm ∘ G := by
    filter_upwards [hnear] with y hy
    have hs : F y ∈ c.source := (TangentBundle.mem_chart_source_iff (F y) (F x)).mpr hy
    change F y = c.symm (G y)
    rw [← hcoordinates y hy, c.left_inv hs]
  have hc : ContinuousAt (c.symm ∘ G) x :=
    ((c.symm.continuousOn (G x) hx').continuousAt (c.open_target.mem_nhds hx')).comp
      hG.continuous.continuousAt
  have hcoordApprox :
      ((extChartAt ((I ℝ 4).prod (I ℝ 4)) (F x)) ∘ F) =ᶠ[𝓝 x] G := by
    filter_upwards [hnear] with y hy
    exact hcoordinates y hy
  change ContMDiffAt (I ℝ 4) ((I ℝ 4).prod (I ℝ 4)) ∞ F x
  exact contMDiffAt_iff_target.mpr ⟨hc.congr he.symm, (hG x).congr_of_eventuallyEq hcoordApprox⟩


lemma angular_pair (x v : E ℝ 4) :
    bil 1 x (angular 1 x) v = -(rad 1 x * angularCL x v) := by
  rw [bil_eval, radial_angular, angular_angular]
  change 0 * radialCL 1 x v - 1 * (rad 1 x * angularCL x v) +
    rad 1 x ^ 2 * (0 * v 2 + 0 * v 3) = _
  simp

def spacetime : Space where
  P := P
  m := pm
  T x := angular 1 x.val
  smoothT := angular_smooth
  timelike x := by
    change bil 1 x.val (angular 1 x.val) (angular 1 x.val) < 0
    rw [angular_pair, angular_angular, neg_lt_zero]
    exact mul_self_pos.mpr x.property
  spaceLike x v hv hh := by
    change Pdom at x
    change E ℝ 4 at v
    change bil 1 x.val v v > 0
    apply bil_pos 1 (Or.inr rfl) x.val v x.property hv
    intro _
    change bil 1 x.val (angular 1 x.val) v = 0 at hh
    rw [angular_pair, neg_eq_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left x.property

def wick : WickPair spacetime where
  A := A
  realSmoothA := inferInstance
  h := am
  Q := Q
  mQ := qm
  pos y v hv := bil_pos (-1) (Or.inl rfl) y.val v (qrad y) hv (by norm_num)
  l := leftSlice
  r := rightSlice

lemma standard : StandardWickRotation wick := by
  refine ⟨baseP, baseQ, ?_, conjMap 1, conjMap (-1), ?_, ?_, conjMap_commute⟩
  · apply Subtype.ext
    change sliceCL 1 baseR = sliceCL Complex.I baseR
    ext j
    fin_cases j <;> norm_num [baseR]
  · change ConjFor (Set.range (mfderiv (I ℝ 4) IR (sliceFun Pdom 1 pSlice_mem) baseP)) _
    rw [sliceFun_deriv]
    exact ⟨conjMap_invol (Or.inl rfl), conjMap_anti _, conjMap_real⟩
  · change ConjFor (Set.range (mfderiv (I ℝ 4) IR
      (sliceFun Qdom Complex.I qSlice_mem) baseQ)) _
    rw [sliceFun_deriv]
    exact ⟨conjMap_invol (Or.inr rfl), conjMap_anti _, conjMap_imaginary⟩


def modelArc (α speed : ℂ) (u v d f : ℝ) (s : ℝ) : E ℝ 4 :=
  point (exponentialArc α speed s) (u + s*d) (v + s*f)

lemma modelArc_smooth (α speed : ℂ) (u v d f : ℝ) :
    ContDiff ℝ ∞ (modelArc α speed u v d f) := by
  have h := exponentialArc_diff α speed
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · change ContDiff ℝ ∞ (fun s => (exponentialArc α speed s).re)
    exact Complex.reCLM.contDiff.comp h
  · change ContDiff ℝ ∞ (fun s => (exponentialArc α speed s).im)
    exact Complex.imCLM.contDiff.comp h
  · change ContDiff ℝ ∞ (fun s : ℝ => u + s*d)
    fun_prop
  · change ContDiff ℝ ∞ (fun s : ℝ => v + s*f)
    fun_prop

lemma modelArc_deriv (α speed : ℂ) (u v d f s : ℝ) :
    HasDerivAt (modelArc α speed u v d f)
      (point (exponentialArc α speed s * speed) d f) s := by
  rw [hasDerivAt_pi]
  intro j
  have h := (exponentialArc_deriv α speed s).hasFDerivAt
  fin_cases j
  · change HasDerivAt (fun t => (exponentialArc α speed t).re)
      (exponentialArc α speed s * speed).re s
    simpa [Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp s h).hasDerivAt
  · change HasDerivAt (fun t => (exponentialArc α speed t).im)
      (exponentialArc α speed s * speed).im s
    simpa [Function.comp_def] using (Complex.imCLM.hasFDerivAt.comp s h).hasDerivAt
  · change HasDerivAt (fun t => u + t*d) d s
    simpa using (((hasDerivAt_id s).mul_const d).const_add u)
  · change HasDerivAt (fun t => v + t*f) f s
    simpa using (((hasDerivAt_id s).mul_const f).const_add v)

def arc (α speed : ℂ) (u v d f : ℝ) (s : ℝ) : Pdom :=
  ppoint (exponentialArc α speed s) (Complex.exp_ne_zero _) (u + s*d) (v + s*f)

lemma arc_smooth (α speed : ℂ) (u v d f : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (I ℝ 4) ∞ (arc α speed u v d f) :=
  open_lift_smooth (modelArc_smooth α speed u v d f).contMDiff

lemma arc_deriv (α speed : ℂ) (u v d f s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (I ℝ 4) (arc α speed u v d f) s 1 =
      point (exponentialArc α speed s * speed) d f := by
  have hd := (modelArc_deriv α speed u v d f s).hasFDerivAt
  have h := open_lift_deriv ((arc_smooth α speed u v d f).continuous.continuousAt (x := s))
    (hasMFDerivAt_iff_hasFDerivAt.mpr hd)
  rw [h.mfderiv]
  change (1 : ℝ) • point (exponentialArc α speed s * speed) d f = _
  exact one_smul ℝ _

lemma arc_timelike (α speed : ℂ) (u v d f s : ℝ)
    (hpos : 0 < speed.im) (hfast : speed.re^2 + d^2 + f^2 < speed.im^2) :
    futureTimelike spacetime (arc α speed u v d f) s := by
  let z := exponentialArc α speed s
  let x := point z (u + s*d) (v + s*f)
  let w := point (z * speed) d f
  change bil 1 x (mfderiv 𝓘(ℝ, ℝ) (I ℝ 4) (arc α speed u v d f) s 1)
      (mfderiv 𝓘(ℝ, ℝ) (I ℝ 4) (arc α speed u v d f) s 1) < 0 ∧
    bil 1 x (angular 1 x) (mfderiv 𝓘(ℝ, ℝ) (I ℝ 4) (arc α speed u v d f) s 1) < 0
  rw [arc_deriv]
  change bil 1 x w w < 0 ∧ bil 1 x (angular 1 x) w < 0
  have hx : rad 1 x ≠ 0 := (arc α speed u v d f s).property
  have hrw : radialCL 1 x w = rad 1 x * speed.re := radial_velocity _ _ _ _ _ _
  have haw : angularCL x w = rad 1 x * speed.im := angular_velocity _ _ _ _ _ _
  constructor
  · rw [bil_eval, hrw, haw]
    change (rad 1 x * speed.re) * (rad 1 x * speed.re) -
      1 * ((rad 1 x * speed.im) * (rad 1 x * speed.im)) + rad 1 x ^ 2 * (d*d + f*f) < 0
    calc
      _ = rad 1 x ^ 2 * (speed.re^2 + d^2 + f^2 - speed.im^2) := by ring
      _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hx) (sub_neg.mpr hfast)
  · rw [angular_pair, haw, neg_lt_zero, ← mul_assoc]
    exact mul_pos (mul_self_pos.mpr hx) hpos

-- Extra turns increase the angular speed without changing the endpoints.
lemma all_chrono (a b : Pdom) : chronoBefore spacetime a b := by
  let α := Complex.log (plane a.val)
  let β := Complex.log (plane b.val)
  let d := b.val 2 - a.val 2
  let f := b.val 3 - a.val 3
  obtain ⟨n, hn⟩ := winding_speed (β - α) d f
  let speed : ℂ := β - α + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
  change 0 < speed.im ∧ speed.re^2 + d^2 + f^2 < speed.im^2 at hn
  refine ⟨arc α speed (a.val 2) (a.val 3) d f, arc_smooth α speed (a.val 2) (a.val 3) d f, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change point (exponentialArc α speed 0) (a.val 2 + 0*d) (a.val 3 + 0*f) = a.val
    simp [exponentialArc, α, Complex.exp_log (pplane_ne a), point_plane]
  · have hb : exponentialArc α speed 1 = plane b.val := by
      unfold exponentialArc
      rw [← Complex.exp_log (pplane_ne b)]
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨(n : ℤ), ?_⟩
      simp only [Complex.ofReal_one, one_mul, Int.cast_natCast, speed, β]
      ring
    apply Subtype.ext
    change point (exponentialArc α speed 1) (a.val 2 + 1*d) (a.val 3 + 1*f) = b.val
    rw [hb]
    simpa [d, f, add_comm] using point_plane b.val
  · intro s _
    exact arc_timelike α speed _ _ _ _ s hn.1 hn.2

lemma not_strongly_causal : ¬ StronglyCausal spacetime := by
  intro h
  let U : Set Pdom := {x | x.val 2 ≠ 1}
  have ho : IsOpen U := isOpen_ne.preimage ((continuous_apply 2).comp continuous_subtype_val)
  have hp : baseP ∈ U := by
    change (0 : ℝ) ≠ 1
    norm_num
  obtain ⟨a, b, _, _, hsub⟩ := h baseP U ho hp
  let q := ppoint 1 one_ne_zero 1 0
  have hq : q ∈ U := hsub ⟨all_chrono a q, all_chrono q b⟩
  exact hq rfl

end
end WickCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462304.main) := by
  intro h
  exact WickCounterexample.not_strongly_causal
    (h WickCounterexample.spacetime ⟨WickCounterexample.wick, WickCounterexample.standard⟩)
