-- sprint: S125
-- model: gpt-6.2-sol
-- The Fourier action and frequency routing build on the earlier factory draft.
import OMAStatements.S_mo_310695

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace MO310695

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Torus := UnitAddTorus (Fin 2)
abbrev Freq := Fin 2 → ℤ
abbrev Label := Bool × Bool
abbrev Acts := FreeGroup Label

def shearSign (b : Bool) : ℤ := if b then 3 else -3

def shear {G : Type*} [AddCommGroup G] (q : Label) (x : Fin 2 → G) : Fin 2 → G :=
  if q.1 then ![x 0, x 1 + shearSign q.2 • x 0]
  else ![x 0 + shearSign q.2 • x 1, x 1]

theorem shear_cancel {G : Type*} [AddCommGroup G] (a b : Bool) (x : Fin 2 → G) :
    shear (a, !b) (shear (a,b) x) = x := by
  ext i
  fin_cases i <;> cases a <;> cases b <;>
    simp [shear, shearSign, ← add_assoc, ← add_zsmul]

def shearEquiv (q : Label) : Torus ≃+ Torus where
  toFun := shear (!q.1,q.2)
  invFun := shear (!q.1,!q.2)
  left_inv := shear_cancel (!q.1) q.2
  right_inv x := by
    simpa only [Bool.not_not] using shear_cancel (!q.1) (!q.2) x
  map_add' x y := by
    rcases q with ⟨a,b⟩
    ext i
    fin_cases i <;> cases a <;> simp [shear, smul_add] <;> abel

theorem shear_continuous (q : Label) : Continuous (shear (G := UnitAddCircle) q) := by
  rcases q with ⟨a,b⟩
  apply continuous_pi
  intro i
  fin_cases i <;> cases a <;> simp [shear] <;> fun_prop

theorem shear_mp (q : Label) :
    MeasurePreserving (shearEquiv q) (volume : Measure Torus) volume := by
  have hc : Continuous (shearEquiv q) := shear_continuous (!q.1,q.2)
  refine ⟨hc.measurable, ?_⟩
  let ν := Measure.map (shearEquiv q) (volume : Measure Torus)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  haveI : ν.IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map volume (shearEquiv q).toAddMonoidHom hc
      (shearEquiv q).surjective (by simp [cocompact_eq_bot])
  let K : TopologicalSpace.PositiveCompacts Torus :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have hν := Measure.addHaarMeasure_unique ν K
  have hμ := Measure.addHaarMeasure_unique (volume : Measure Torus) K
  change ν = volume
  have hK : ν (K : Set Torus) = (volume : Measure Torus) (K : Set Torus) := by
    change ν univ = (volume : Measure Torus) univ
    rw [measure_univ, measure_univ]
  rw [hK] at hν
  exact hν.trans hμ.symm

def torusHom : Acts →* Equiv.Perm Torus :=
  FreeGroup.lift fun q => (shearEquiv q).toEquiv

instance torusAction : MulAction Acts Torus where
  smul γ x := torusHom γ x
  one_smul x := by change torusHom 1 x = x; rw [map_one]; rfl
  mul_smul γ δ x := by
    change torusHom (γ * δ) x = torusHom γ (torusHom δ x)
    rw [map_mul]
    rfl

theorem torus_of (q : Label) (x : Torus) : FreeGroup.of q • x = shearEquiv q x := by
  change torusHom (FreeGroup.of q) x = _
  simp [torusHom]

theorem torus_inv_of (q : Label) (x : Torus) :
    (FreeGroup.of q)⁻¹ • x = shearEquiv (q.1, !q.2) x := by
  change torusHom (FreeGroup.of q)⁻¹ x = _
  rw [map_inv]
  simp [torusHom]
  rfl

theorem torus_mp (γ : Acts) :
    MeasurePreserving (fun x : Torus => γ • x) volume volume := by
  induction γ using FreeGroup.induction_on with
  | C1 =>
    have he : (fun x : Torus => (1 : Acts) • x) = id := funext (one_smul Acts)
    rw [he]
    exact MeasurePreserving.id _
  | of q => simpa only [torus_of] using shear_mp q
  | inv_of q _ => simpa only [torus_inv_of] using shear_mp (q.1, !q.2)
  | mul γ δ hg hd =>
    have he : (fun x : Torus => (γ * δ) • x) =
        (fun x : Torus => γ • x) ∘ (fun x : Torus => δ • x) := funext (mul_smul γ δ)
    rw [he]
    exact hg.comp hd

theorem fourier_arg {n : ℤ} {x y : UnitAddCircle} :
    fourier n (x + y) = fourier n x * fourier n y := by
  change (↑((n • (x + y)).toCircle) : ℂ) = ↑((n • x).toCircle) * ↑((n • y).toCircle)
  rw [smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem fourier_arg_smul (n d : ℤ) (x : UnitAddCircle) :
    fourier n (d • x) = fourier (d * n) x := by
  change (↑((n • (d • x)).toCircle) : ℂ) = ↑(((d * n) • x).toCircle)
  rw [smul_smul, mul_comm n d]

theorem mFourier_shear (q : Label) (k : Freq) (x : Torus) :
    UnitAddTorus.mFourier k (shearEquiv q x) =
      UnitAddTorus.mFourier (shear q k) x := by
  rcases q with ⟨a,b⟩
  cases a <;>
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
      shearEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, shear, Bool.not_false, Bool.not_true,
      if_true, if_false, Bool.false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, fourier_arg, fourier_arg_smul, fourier_add, zsmul_eq_mul] <;> ac_rfl

theorem shear_neg (q : Label) (k : Freq) : shear q (-k) = -shear q k := by
  rcases q with ⟨a,b⟩
  ext i
  fin_cases i <;> cases a <;> simp [shear, smul_neg, add_comm]

theorem coeff_shear (q : Label) (f : Torus → ℂ) (k : Freq) :
    UnitAddTorus.mFourierCoeff f (shear q k) =
      UnitAddTorus.mFourierCoeff (fun x => f ((shearEquiv q).symm x)) k := by
  unfold UnitAddTorus.mFourierCoeff
  let e : Torus ≃ᵐ Torus :=
    { (shearEquiv q).toEquiv with
      measurable_toFun := (shear_mp q).measurable
      measurable_invFun := (shear_mp (q.1,!q.2)).measurable }
  have h := (shear_mp q).integral_comp e.measurableEmbedding
    (fun x => UnitAddTorus.mFourier (-k) x • f ((shearEquiv q).symm x))
  rw [← h]
  apply integral_congr_ae
  filter_upwards with x
  rw [mFourier_shear, shear_neg, AddEquiv.symm_apply_apply]

abbrev NonzeroFreq := {k : Freq // k ≠ 0}

def direction (k : Freq) : Bool := decide (|k 1| ≤ |k 0|)

def frequencyRoute (p : Bool × NonzeroFreq) : Freq :=
  shear (direction p.2.1, p.1) p.2.1

theorem shear_arithmetic (u v : ℤ) (b : Bool) (h : |u| ≤ |v|) (hv : v ≠ 0) :
    |v| < |u + shearSign b * v| ∧
      (((0 < u + shearSign b * v) ↔ (0 < v)) ↔ b = true) := by
  have hh := abs_le.mp h
  rcases lt_or_gt_of_ne hv with hv | hv
  · have hb := abs_of_neg hv
    rw [hb] at hh ⊢
    cases b
    · have hpos : 0 < u + (-3 : ℤ) * v := by omega
      change -v < |u + (-3 : ℤ) * v| ∧ _
      rw [abs_of_pos hpos]
      simp only [shearSign, Bool.false_eq_true, if_false, iff_false]
      constructor <;> omega
    · have hneg : u + (3 : ℤ) * v < 0 := by omega
      change -v < |u + (3 : ℤ) * v| ∧ _
      rw [abs_of_neg hneg]
      simp only [shearSign, if_true, iff_true]
      constructor <;> omega
  · have hb := abs_of_pos hv
    rw [hb] at hh ⊢
    cases b
    · have hneg : u + (-3 : ℤ) * v < 0 := by omega
      change v < |u + (-3 : ℤ) * v| ∧ _
      rw [abs_of_neg hneg]
      simp only [shearSign, Bool.false_eq_true, if_false, iff_false]
      constructor <;> omega
    · have hpos : 0 < u + (3 : ℤ) * v := by omega
      change v < |u + (3 : ℤ) * v| ∧ _
      rw [abs_of_pos hpos]
      simp only [shearSign, if_true, iff_true]
      constructor <;> omega

theorem frequencyRoute_properties (p : Bool × NonzeroFreq) :
    frequencyRoute p ≠ 0 ∧
    direction (frequencyRoute p) = !(direction p.2.1) ∧
    (((0 < frequencyRoute p 0) ↔ (0 < frequencyRoute p 1)) ↔ p.1 = true) := by
  rcases p with ⟨b, k, hk⟩
  have hn : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
    by_contra! h
    apply hk
    ext i
    fin_cases i <;> simp_all
  by_cases hd : |k 1| ≤ |k 0|
  · have h0 : k 0 ≠ 0 := by
      intro hz
      have h1 : k 1 = 0 := by simpa [hz] using hd
      exact hn.elim (fun h => h hz) (fun h => h h1)
    have h := shear_arithmetic (k 1) (k 0) b hd h0
    have e0 : frequencyRoute (b, ⟨k,hk⟩) 0 = k 0 := by
      simp [frequencyRoute, direction, hd, shear]
    have e1 : frequencyRoute (b, ⟨k,hk⟩) 1 = k 1 + shearSign b * k 0 := by
      simp [frequencyRoute, direction, hd, shear, zsmul_eq_mul]
    refine ⟨fun e => h0 (by simpa only [e0, Pi.zero_apply] using congrFun e 0), ?_, ?_⟩
    · simp [direction, hd, e0, e1, not_le.mpr h.1]
    · rw [e0,e1]
      exact Iff.trans ⟨Iff.symm,Iff.symm⟩ h.2
  · have h1 : k 1 ≠ 0 := by
      intro hz
      apply hd
      simpa [hz] using abs_nonneg (k 0)
    have h := shear_arithmetic (k 0) (k 1) b (le_of_lt (lt_of_not_ge hd)) h1
    have e0 : frequencyRoute (b, ⟨k,hk⟩) 0 = k 0 + shearSign b * k 1 := by
      simp [frequencyRoute, direction, hd, shear, zsmul_eq_mul]
    have e1 : frequencyRoute (b, ⟨k,hk⟩) 1 = k 1 := by
      simp [frequencyRoute, direction, hd, shear]
    refine ⟨fun e => h1 (by simpa only [e1, Pi.zero_apply] using congrFun e 1), ?_, ?_⟩
    · simp [direction, hd, e0, e1, le_of_lt h.1]
    · rw [e0,e1]
      exact h.2

theorem frequencyRoute_injective : Function.Injective frequencyRoute := by
  rintro ⟨b,k⟩ ⟨b',k'⟩ h
  obtain ⟨_, hd, hs⟩ := frequencyRoute_properties (b,k)
  obtain ⟨_, hd', hs'⟩ := frequencyRoute_properties (b',k')
  rw [h] at hd hs
  have hb : b = b' := by
    have := hs.symm.trans hs'
    cases b <;> cases b' <;> simp_all
  have he : direction k.1 = direction k'.1 := by
    simpa using hd.symm.trans hd'
  subst b'
  have eq : k.1 = k'.1 := by
    have h' := congrArg (shear (direction k.1, !b)) h
    simp only [frequencyRoute, ← he, shear_cancel] at h'
    exact h'
  exact Prod.ext rfl (Subtype.ext eq)

def coeffEnergy (a : Freq → ℂ) : ℝ≥0∞ :=
  ∑' k : NonzeroFreq, ENNReal.ofReal (‖a k.1‖ ^ 2)

def shearEnergy (a : Freq → ℂ) (q : Label) : ℝ≥0∞ :=
  ∑' k : Freq, ENNReal.ofReal (‖a (shear q k) - a k‖ ^ 2)

theorem sq_le_shear (z w : ℂ) : ‖z‖ ^ 2 ≤ (3/2) * ‖w‖ ^ 2 + 3 * ‖w-z‖ ^ 2 := by
  have h : ‖z‖ ≤ ‖w‖ + ‖w-z‖ := by
    have hh := dist_triangle z w 0
    rw [dist_zero_right, dist_zero_right, dist_comm z w, dist_eq_norm] at hh
    exact hh.trans_eq (add_comm _ _)
  have hn := norm_nonneg z
  have hm := norm_nonneg w
  have hp := norm_nonneg (w-z)
  nlinarith [sq_nonneg (‖w‖ - 2*‖w-z‖), mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ ‖w‖ + ‖w-z‖ + ‖z‖ by positivity)]

theorem frequency_bound (a : Freq → ℂ) :
    2 * coeffEnergy a ≤ (3/2) * coeffEnergy a + 3 * ∑ q : Label, shearEnergy a q := by
  classical
  let r : Bool × NonzeroFreq → NonzeroFreq := fun p =>
    ⟨frequencyRoute p, (frequencyRoute_properties p).1⟩
  have hr : Function.Injective r := fun _ _ h => frequencyRoute_injective (congrArg Subtype.val h)
  let A : NonzeroFreq → ℝ≥0∞ := fun k => ENNReal.ofReal (‖a k.1‖ ^ 2)
  let D : Label → Freq → ℝ≥0∞ := fun q k => ENNReal.ofReal (‖a (shear q k) - a k‖ ^ 2)
  have hp (p : Bool × NonzeroFreq) :
      A p.2 ≤ (3/2) * A (r p) + 3 * D (direction p.2.1,p.1) p.2.1 := by
    have h := ENNReal.ofReal_le_ofReal (sq_le_shear (a p.2.1) (a (r p).1))
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)] at h
    simpa [A, D, r, frequencyRoute, ENNReal.ofReal_div_of_pos] using h
  have he : (∑' p : Bool × NonzeroFreq, D (direction p.2.1,p.1) p.2.1) ≤
      ∑ q : Label, shearEnergy a q := by
    let j : Bool × NonzeroFreq → Label × Freq := fun p => ((direction p.2.1,p.1),p.2.1)
    have hj : Function.Injective j := by
      intro p p' h
      exact Prod.ext (congrArg (fun z : Label × Freq => z.1.2) h)
        (Subtype.ext (congrArg Prod.snd h))
    calc
      _ ≤ ∑' p : Label × Freq, D p.1 p.2 :=
        ENNReal.tsum_comp_le_tsum_of_injective hj (fun p => D p.1 p.2)
      _ = _ := by rw [ENNReal.tsum_prod, tsum_fintype]; rfl
  calc
    2 * coeffEnergy a = ∑' p : Bool × NonzeroFreq, A p.2 := by
      rw [ENNReal.tsum_prod' (f := fun p : Bool × NonzeroFreq => A p.2), tsum_fintype]
      simp [coeffEnergy, A, Finset.sum_const, two_mul]
    _ ≤ ∑' p : Bool × NonzeroFreq, ((3/2) * A (r p) + 3 * D (direction p.2.1,p.1) p.2.1) :=
      ENNReal.tsum_le_tsum hp
    _ ≤ _ := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      exact add_le_add (mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective hr A) _)
        (mul_le_mul_right he _)

abbrev torusVolume : Measure Torus := volume

noncomputable def ind (A : Set Torus) : Torus → ℂ := A.indicator fun _ => 1

lemma parseval (f : Torus → ℂ) (hf : MemLp f 2 torusVolume) :
    (∑' k : Freq, ENNReal.ofReal (‖UnitAddTorus.mFourierCoeff f k‖ ^ 2)) =
      ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂torusVolume) := by
  let F := hf.toLp f
  have hF : (F : Torus → ℂ) =ᵐ[torusVolume] f := hf.coeFn_toLp
  have hc (k : Freq) :
      UnitAddTorus.mFourierCoeff F k = UnitAddTorus.mFourierCoeff f k := by
    unfold UnitAddTorus.mFourierCoeff
    apply integral_congr_ae
    filter_upwards [hF] with x hx
    rw [hx]
  have hi : (∫ x, ‖F x‖ ^ 2 ∂torusVolume) = ∫ x, ‖f x‖ ^ 2 ∂torusVolume := by
    apply integral_congr_ae
    filter_upwards [hF] with x hx
    rw [hx]
  have hs := UnitAddTorus.hasSum_sq_mFourierCoeff F
  simp only [hc, hi] at hs
  rw [← hs.tsum_eq]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable).symm

lemma ind_memLp {A : Set Torus} (hA : MeasurableSet A) : MemLp (ind A) 2 torusVolume :=
  (memLp_const (1 : ℂ)).indicator hA

lemma ind_integral {A : Set Torus} (hA : MeasurableSet A) :
    (∫ x, ‖ind A x‖ ^ 2 ∂torusVolume) = torusVolume.real A := by
  rw [← integral_indicator_one hA]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ A <;> simp [ind, hx]

lemma ind_coeff_zero {A : Set Torus} (hA : MeasurableSet A) :
    UnitAddTorus.mFourierCoeff (ind A) 0 = (torusVolume.real A : ℂ) := by
  unfold UnitAddTorus.mFourierCoeff
  simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul]
  simpa [ind] using (integral_indicator_const (μ := torusVolume) (1 : ℂ) hA)

lemma ind_coeff_energy {A : Set Torus} (hA : MeasurableSet A) :
    coeffEnergy (UnitAddTorus.mFourierCoeff (ind A)) =
      ENNReal.ofReal (torusVolume.real A * (1 - torusVolume.real A)) := by
  classical
  let a := UnitAddTorus.mFourierCoeff (ind A)
  let m := torusVolume.real A
  let E := coeffEnergy a
  let u (k : Freq) := ENNReal.ofReal (‖a k‖ ^ 2)
  have h := ENNReal.sum_add_tsum_compl ({0} : Finset Freq) u
  have hsplit : u 0 + E = ∑' k, u k := by
    let e : {k : Freq // k ∈ ((({0} : Finset Freq) : Set Freq)ᶜ)} ≃ NonzeroFreq :=
      Equiv.subtypeEquivRight (by intro k; simp)
    rw [Finset.sum_singleton] at h
    change u 0 + (∑' (k : {k : Freq // k ∈ ((({0} : Finset Freq) : Set Freq)ᶜ)}), u k.1) = _ at h
    have hc : (∑' (k : {k : Freq // k ∈ ((({0} : Finset Freq) : Set Freq)ᶜ)}), u k.1) = E :=
      e.tsum_eq (fun k : NonzeroFreq => u k.1)
    rw [hc] at h
    exact h
  have hu : u 0 = ENNReal.ofReal (m ^ 2) := by
    dsimp only [u, a, m]
    rw [ind_coeff_zero hA, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have htotal : (∑' k, u k) = ENNReal.ofReal m :=
    (parseval (ind A) (ind_memLp hA)).trans (congrArg ENNReal.ofReal (ind_integral hA))
  rw [hu, htotal] at hsplit
  have hE : E ≠ ∞ := by
    intro he
    rw [he, add_top] at hsplit
    exact ENNReal.ofReal_ne_top hsplit.symm
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hreal := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hE, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal hm] at hreal
  change E = _
  rw [← ENNReal.ofReal_toReal hE]
  congr 1
  nlinarith

lemma ind_smul_integrable (k : Freq) {A : Set Torus} (hA : MeasurableSet A) :
    Integrable (fun x => UnitAddTorus.mFourier k x • ind A x) torusVolume := by
  have h : Integrable (UnitAddTorus.mFourier k : Torus → ℂ) torusVolume :=
    (UnitAddTorus.mFourier k).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (fun x => UnitAddTorus.mFourier k x • ind A x) =
      A.indicator (UnitAddTorus.mFourier k : Torus → ℂ) := by
    funext x
    by_cases hx : x ∈ A <;> simp [ind, hx, smul_eq_mul]
  rw [he]
  exact h.indicator hA

lemma ind_difference_energy (q : Label) {A : Set Torus} (hA : MeasurableSet A) :
    shearEnergy (UnitAddTorus.mFourierCoeff (ind A)) q =
      ENNReal.ofReal (torusVolume.real (symmDiff A ((shearEquiv q) '' A))) := by
  let B := (shearEquiv q) '' A
  have he : B = (shearEquiv q).symm ⁻¹' A :=
    (shearEquiv q).toEquiv.image_eq_preimage_symm A
  have hm : Measurable (shearEquiv q).symm :=
    (shear_mp (q.1, !q.2)).measurable
  have hB : MeasurableSet B := he ▸ hm hA
  have hi (x : Torus) : ind A ((shearEquiv q).symm x) = ind B x := by
    rw [he]
    unfold ind
    by_cases hx : (shearEquiv q).symm x ∈ A
    · have hxp : x ∈ (shearEquiv q).symm ⁻¹' A := hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxp]
    · have hxp : x ∉ (shearEquiv q).symm ⁻¹' A := hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxp]
  let f : Torus → ℂ := fun x => ind B x - ind A x
  have hf : MemLp f 2 torusVolume := (ind_memLp hB).sub (ind_memLp hA)
  have hc (k : Freq) :
      UnitAddTorus.mFourierCoeff (ind A) (shear q k) -
        UnitAddTorus.mFourierCoeff (ind A) k =
      UnitAddTorus.mFourierCoeff f k := by
    rw [coeff_shear, funext hi]
    unfold UnitAddTorus.mFourierCoeff
    have hh (x : Torus) : UnitAddTorus.mFourier (-k) x • f x =
        UnitAddTorus.mFourier (-k) x • ind B x -
          UnitAddTorus.mFourier (-k) x • ind A x := smul_sub _ _ _
    simp_rw [hh]
    rw [integral_sub (ind_smul_integrable _ hB) (ind_smul_integrable _ hA)]
  change (∑' k : Freq, ENNReal.ofReal (‖UnitAddTorus.mFourierCoeff (ind A) (shear q k) -
      UnitAddTorus.mFourierCoeff (ind A) k‖ ^ 2)) = _
  simp only [hc]
  rw [parseval f hf, ← integral_indicator_one (hA.symmDiff hB)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hxa : x ∈ A <;> by_cases hxb : x ∈ B <;>
    simp [f, ind, hxa, hxb, symmDiff]

lemma torus_variance_bound {A : Set Torus} (hA : MeasurableSet A) :
    torusVolume.real A * (1 - torusVolume.real A) ≤
      6 * ∑ q : Label, torusVolume.real (symmDiff A ((shearEquiv q) '' A)) := by
  let m := torusVolume.real A
  let E := m * (1 - m)
  let d (q : Label) := torusVolume.real (symmDiff A ((shearEquiv q) '' A))
  have hd (q : Label) : 0 ≤ d q := ENNReal.toReal_nonneg
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hm' : m ≤ 1 := by
    have h := ENNReal.toReal_mono (by simp : torusVolume univ ≠ ∞)
      (measure_mono (subset_univ A))
    simpa [m, Measure.real] using h
  have hE : 0 ≤ E := mul_nonneg hm (sub_nonneg.mpr hm')
  have h := frequency_bound (UnitAddTorus.mFourierCoeff (ind A))
  rw [ind_coeff_energy hA] at h
  simp_rw [ind_difference_energy _ hA] at h
  have h' : (2 : ℝ≥0∞) * ENNReal.ofReal E ≤
      (3/2) * ENNReal.ofReal E + 3 * ∑ q : Label, ENNReal.ofReal (d q) := h
  have hft : ((3/2 : ℝ≥0∞) * ENNReal.ofReal E) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num)) ENNReal.ofReal_ne_top
  have hgt : ((3 : ℝ≥0∞) * ∑ q : Label, ENNReal.ofReal (d q)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hft,hgt⟩) h'
  rw [ENNReal.toReal_add hft hgt, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal hE] at r
  simp only [ENNReal.toReal_ofReal (hd _), ENNReal.toReal_div, ENNReal.toReal_ofNat] at r
  change E ≤ 6 * ∑ q : Label, d q
  linarith

lemma torus_strong : OMA.S_mo_310695.StronglyErgodic Acts torusVolume := by
  refine ⟨torus_mp, ?_⟩
  intro A hA hInv
  have H (q : Label) : Tendsto (fun n => torusVolume.real (symmDiff (A n)
      ((shearEquiv q) '' A n))) atTop (𝓝 0) := by
    simpa only [torus_of] using hInv (FreeGroup.of q)
  have hh : Tendsto (fun n => 6 * ∑ q : Label,
      torusVolume.real (symmDiff (A n) ((shearEquiv q) '' A n))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_finset_sum Finset.univ (fun q _ => H q))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
  · intro n
    apply mul_nonneg ENNReal.toReal_nonneg
    apply sub_nonneg.mpr
    have h := ENNReal.toReal_mono (by simp : torusVolume univ ≠ ∞)
      (measure_mono (subset_univ (A n)))
    simpa [Measure.real] using h
  · intro n
    exact torus_variance_bound (hA n)

open scoped ENNReal Topology Pointwise BigOperators

section Cutoff
variable {Γ X : Type*} [Group Γ] [DecidableEq Γ] [MulAction Γ X]

def reached (S : Finset Γ) (B : Set X) (r : ℕ) : Set X :=
  ⋃ g ∈ S ^ r, (fun x : X => g • x) ⁻¹' B

lemma reached_iff {S : Finset Γ} {B : Set X} {r : ℕ} {x : X} :
    x ∈ reached S B r ↔ ∃ g ∈ S ^ r, g • x ∈ B := by
  simp [reached]

lemma reached_shift {S : Finset Γ} {B : Set X} {r : ℕ}
    {x : X} {γ : Γ} (hγ : γ⁻¹ ∈ S) (hx : x ∈ reached S B r) :
    γ • x ∈ reached S B (r + 1) := by
  obtain ⟨g, hg, hx⟩ := reached_iff.mp hx
  refine reached_iff.mpr ⟨g * γ⁻¹, ?_, ?_⟩
  · rw [pow_succ]
    exact Finset.mul_mem_mul hg hγ
  · simpa only [mul_smul, inv_smul_smul] using hx

lemma reached_zero (S : Finset Γ) (B : Set X) : reached S B 0 = B := by
  ext x
  simp [reached_iff, Finset.mem_one]

lemma reached_mono {S : Finset Γ} (h1 : 1 ∈ S) (B : Set X) :
    Monotone (reached S B) := by
  apply monotone_nat_of_le_succ
  intro r x hx
  simpa only [one_smul] using
    (reached_shift (γ := (1 : Γ)) (by simpa using h1) hx)

noncomputable def hit (S : Finset Γ) (B : Set X) (r : ℕ) (x : X) : ℝ := by
  classical
  exact if x ∈ reached S B r then 1 else 0

noncomputable def bump (S : Finset Γ) (B : Set X) (n : ℕ) (x : X) : ℝ :=
  (∑ r ∈ Finset.range (n + 1), hit S B r x) / ((n : ℝ) + 1)

lemma hit_mem {S : Finset Γ} {B : Set X} {r : ℕ} {x : X} (h : x ∈ reached S B r) :
    hit S B r x = 1 := by
  classical
  simp [hit, h]

lemma hit_not_mem {S : Finset Γ} {B : Set X} {r : ℕ} {x : X} (h : x ∉ reached S B r) :
    hit S B r x = 0 := by
  classical
  simp [hit, h]

lemma hit_nonneg (S : Finset Γ) (B : Set X) (r : ℕ) (x : X) : 0 ≤ hit S B r x := by
  classical
  by_cases h : x ∈ reached S B r <;> simp [hit, h]

lemma hit_le_one (S : Finset Γ) (B : Set X) (r : ℕ) (x : X) : hit S B r x ≤ 1 := by
  classical
  by_cases h : x ∈ reached S B r <;> simp [hit, h]

lemma hit_shift {S : Finset Γ} (B : Set X) (r : ℕ) (x : X) {γ : Γ} (hγ : γ⁻¹ ∈ S) :
    hit S B r x ≤ hit S B (r + 1) (γ • x) := by
  by_cases h : x ∈ reached S B r
  · rw [hit_mem h, hit_mem (reached_shift hγ h)]
  · rw [hit_not_mem h]
    exact hit_nonneg .. 

lemma bump_one {S : Finset Γ} (h1 : 1 ∈ S) {B : Set X} (n : ℕ) {x : X} (hx : x ∈ B) :
    bump S B n x = 1 := by
  have hh (r : ℕ) : hit S B r x = 1 := hit_mem <|
    reached_mono h1 B (Nat.zero_le r) (by rwa [reached_zero])
  simp only [bump, hh, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  exact div_self (by positivity)

lemma bump_zero {S : Finset Γ} (h1 : 1 ∈ S) {B : Set X} {n : ℕ} {x : X}
    (hx : x ∉ reached S B n) : bump S B n x = 0 := by
  unfold bump
  rw [Finset.sum_eq_zero, zero_div]
  intro r hr
  apply hit_not_mem
  intro h
  exact hx (reached_mono h1 B (Nat.le_of_lt_succ (Finset.mem_range.mp hr)) h)

lemma sum_shift (S : Finset Γ) (B : Set X) (n : ℕ) (x : X) :
    (∑ r ∈ Finset.range (n+1), hit S B (r+1) x) ≤
      (∑ r ∈ Finset.range (n+1), hit S B r x) + 1 := by
  have h := Finset.sum_range_succ' (fun r => hit S B r x) (n+1)
  rw [Finset.sum_range_succ (fun r => hit S B r x) (n+1)] at h
  linarith [hit_nonneg S B 0 x, hit_le_one S B (n+1) x]

lemma bump_variation {S : Finset Γ} (B : Set X) (n : ℕ) (x : X) {γ : Γ}
    (hγ : γ ∈ S) (hg : γ⁻¹ ∈ S) :
    dist (bump S B n x) (bump S B n (γ • x)) ≤ 1 / ((n : ℝ) + 1) := by
  have hh : (∑ r ∈ Finset.range (n+1), hit S B r x) ≤
      (∑ r ∈ Finset.range (n+1), hit S B r (γ • x)) + 1 :=
    (Finset.sum_le_sum (fun r _ => hit_shift B r x hg)).trans (sum_shift S B n (γ • x))
  have hi : (∑ r ∈ Finset.range (n+1), hit S B r (γ • x)) ≤
      (∑ r ∈ Finset.range (n+1), hit S B r x) + 1 := by
    have H := (Finset.sum_le_sum (s := Finset.range (n+1))
      (fun r _ => hit_shift B r (γ • x) (γ := γ⁻¹) (by simpa using hγ))).trans
      (sum_shift S B n (γ⁻¹ • (γ • x)))
    simpa only [inv_smul_smul] using H
  have hn : 0 < (n : ℝ) + 1 := by positivity
  rw [Real.dist_eq, bump, bump, ← sub_div, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [MeasurableSpace X] {μ : Measure X}

lemma measurable_reached (hp : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ)
    (S : Finset Γ) {B : Set X} (hB : MeasurableSet B) (r : ℕ) :
    MeasurableSet (reached S B r) := by
  exact MeasurableSet.biUnion (S ^ r : Finset Γ).finite_toSet.countable
    fun i _ => (hp i).measurable hB

lemma measurable_bump (hp : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ)
    (S : Finset Γ) {B : Set X} (hB : MeasurableSet B) (n : ℕ) :
    Measurable (bump S B n) := by
  classical
  have hm (r : ℕ) : Measurable (hit S B r) :=
    measurable_const.piecewise (measurable_reached hp S hB r) measurable_const
  exact (Finset.measurable_sum _ fun i _ => hm i).div_const _

lemma measure_reached_le (hp : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ)
    (S : Finset Γ) {B : Set X} (hB : MeasurableSet B) (n : ℕ) :
    μ (reached S B n) ≤ (((S ^ n : Finset Γ).card : ℕ) : ℝ≥0∞) * μ B := by
  calc
    _ ≤ ∑ g ∈ S ^ n, μ ((fun x : X => g • x) ⁻¹' B) := measure_biUnion_finset_le _ _
    _ = _ := by
      simp only [fun g : Γ => (hp g).measure_preimage hB.nullMeasurableSet, Finset.sum_const, nsmul_eq_mul]

end Cutoff

lemma small_open_cover {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] (μ : Measure X) [μ.OuterRegular] [NullSingletonClass μ]
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ (m : ℕ) (B : Fin m → Set X), (∀ i, IsOpen (B i) ∧ μ (B i) < ε) ∧
      ∀ x, ∃ i, x ∈ B i := by
  classical
  have h (x : X) : ∃ U : Set X, {x} ⊆ U ∧ IsOpen U ∧ μ U < ε :=
    ({x} : Set X).exists_isOpen_lt_of_lt ε (by simpa using he)
  choose U hU hOpen hSmall using h
  have hcover : (univ : Set X) ⊆ ⋃ x, U x := fun x _ =>
    mem_iUnion.mpr ⟨x, hU x (mem_singleton x)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hOpen hcover
  refine ⟨t.card, fun i => U (t.equivFin.symm i), fun i => ⟨hOpen _, hSmall _⟩, ?_⟩
  intro x
  have h := ht (mem_univ x)
  obtain ⟨y, hy, hx⟩ := mem_iUnion₂.mp h
  exact ⟨t.equivFin ⟨y,hy⟩, by simpa only [Equiv.symm_apply_apply] using hx⟩

section Patches

variable {Γ X : Type*} [Group Γ] [DecidableEq Γ] [MulAction Γ X] [MeasurableSpace X]

noncomputable def flattenAt {m : ℕ → ℕ} (f : ∀ n, Fin (m n) → X → ℝ)
    (p : ℕ × ℕ) : X → ℝ :=
  if h : p.2 < m p.1 then f p.1 ⟨p.2, h⟩ else fun _ => 0

noncomputable def flatten {m : ℕ → ℕ} (f : ∀ n, Fin (m n) → X → ℝ) (k : ℕ) : X → ℝ :=
  flattenAt f (Nat.unpair k)

lemma flatten_pair {m : ℕ → ℕ} (f : ∀ n, Fin (m n) → X → ℝ) (n : ℕ) (i : Fin (m n)) :
    flatten f (Nat.pair n i.1) = f n i := by
  rw [flatten, Nat.unpair_pair]
  simp [flattenAt, i.2]

lemma eventual_late_pair (m : ℕ → ℕ) (N : ℕ) :
    ∀ᶠ k in atTop, (Nat.unpair k).2 < m (Nat.unpair k).1 → N ≤ (Nat.unpair k).1 := by
  classical
  let early := (Finset.range N).biUnion fun n => (Finset.range (m n)).image (Nat.pair n)
  filter_upwards [eventually_gt_atTop (early.sup id)] with k hk hi
  by_contra! h
  have hm : k ∈ early := by
    apply Finset.mem_biUnion.mpr
    refine ⟨(Nat.unpair k).1, Finset.mem_range.mpr h, ?_⟩
    exact Finset.mem_image.mpr ⟨(Nat.unpair k).2, Finset.mem_range.mpr hi, Nat.pair_unpair k⟩
  exact (not_le_of_gt hk) (Finset.le_sup (f := id) hm)

set_option maxHeartbeats 600000 in
lemma cutoffs_counterexample [Countable Γ] [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    (μ : Measure X) [μ.OuterRegular] [NullSingletonClass μ] [IsProbabilityMeasure μ]
    (hp : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) μ μ) :
    ∃ σ : ℕ → X → ℝ, (∀ k, Measurable (σ k)) ∧
      (∀ (x : X) (γ : Γ), Tendsto (fun k => dist (σ k x) (σ k (γ • x))) atTop (𝓝 0)) ∧
      ¬ (∀ᵐ p ∂(μ.prod μ), Tendsto (fun k => dist (σ k p.1) (σ k p.2)) atTop (𝓝 0)) := by
  classical
  letI : Encodable Γ := Encodable.ofCountable Γ
  let A (n : ℕ) : Finset Γ :=
    (Finset.range (n+1)).image (fun j => (Encodable.decode (α := Γ) j).getD 1)
  let S (n : ℕ) : Finset Γ := insert 1 (A n ∪ (A n).image Inv.inv)
  have hOne (n : ℕ) : (1 : Γ) ∈ S n := Finset.mem_insert_self _ _
  have hS (γ : Γ) {n : ℕ} (hγ : Encodable.encode γ ≤ n) : γ ∈ S n ∧ γ⁻¹ ∈ S n := by
    have h : γ ∈ A n :=
      Finset.mem_image.mpr ⟨Encodable.encode γ, Finset.mem_range.mpr (Nat.lt_succ_of_le hγ),
        by rw [Encodable.encodek]; rfl⟩
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ h),
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))⟩
  let c (n : ℕ) : ℝ≥0∞ := ((S n ^ n : Finset Γ).card : ℕ)
  let ε (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ n
  let δ (n : ℕ) : ℝ≥0∞ := ε n / (c n + 1)
  have hct (n : ℕ) : c n + 1 ≠ ∞ := by simp [c]
  have hcz (n : ℕ) : c n + 1 ≠ 0 := by simp
  have hδ (n : ℕ) : 0 < δ n := ENNReal.div_pos (pow_ne_zero _ (by norm_num)) (hct n)
  choose m B hB hCover using (fun n => small_open_cover μ (hδ n))
  have hSmall (n : ℕ) (i : Fin (m n)) : μ (reached (S n) (B n i) n) ≤ ε n := by
    calc
      _ ≤ c n * μ (B n i) := measure_reached_le hp (S n) (hB n i).1.measurableSet n
      _ ≤ (c n + 1) * δ n := mul_le_mul' (by simp) (hB n i).2.le
      _ = ε n := ENNReal.mul_div_cancel (hcz n) (hct n)
  let f (n : ℕ) (i : Fin (m n)) := bump (S n) (B n i) n
  let σ := flatten f
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro k
    unfold σ flatten flattenAt
    split
    · exact measurable_bump hp _ (hB _ _).1.measurableSet _
    · exact measurable_const
  · intro x γ
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ht) e he)
    filter_upwards [eventual_late_pair m (max N (Encodable.encode γ))] with k hk
    unfold σ flatten flattenAt
    split
    next hi =>
      have hn := hk hi
      have ⟨hg, hgi⟩ := hS γ ((le_max_right _ _).trans hn)
      have hd := bump_variation (B (Nat.unpair k).1 ⟨_, hi⟩) (Nat.unpair k).1 x hg hgi
      have h := hN _ ((le_max_left _ _).trans hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      exact hd.trans_lt h
    · simpa using he
  · intro h
    obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod h).exists
    choose i hi using (fun n => hCover n x)
    let k (n : ℕ) := Nat.pair n (i n).1
    have hk : Tendsto k atTop atTop := by
      apply tendsto_atTop.mpr
      intro N
      exact eventually_atTop.mpr ⟨N, fun n hn => hn.trans (Nat.left_le_pair _ _)⟩
    let D (n : ℕ) := reached (S n) (B n (i n)) n
    have hD : (∑' n, μ (D n)) ≠ ∞ := by
      apply ne_top_of_le_ne_top (show (2 : ℝ≥0∞) ≠ ∞ from ENNReal.ofNat_ne_top)
      exact (ENNReal.tsum_le_tsum fun n => hSmall n (i n)).trans_eq ENNReal.tsum_geometric_two
    obtain ⟨y, hy⟩ := (hx.and (ae_eventually_notMem hD)).exists
    have hz := hy.1.comp hk
    have he : ∀ᶠ n in atTop, dist (σ (k n) x) (σ (k n) y) = (1 : ℝ) := by
      filter_upwards [hy.2] with n hn
      change dist (flatten f (Nat.pair n (i n).1) x) (flatten f (Nat.pair n (i n).1) y) = _
      rw [flatten_pair, show f n (i n) x = 1 from bump_one (hOne n) n (hi n),
        show f n (i n) y = 0 from bump_zero (hOne n) hn]
      norm_num [Real.dist_eq]
    have hOneLim : Tendsto (fun n => dist (σ (k n) x) (σ (k n) y)) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds.congr' (he.mono fun _ eq => eq.symm)
    exact zero_ne_one (tendsto_nhds_unique hz hOneLim)

end Patches

local instance circleNontrivial : Nontrivial UnitAddCircle := by
  letI : Nontrivial Circle := ⟨1, -1, by
    intro he
    have hh := congrArg (fun z : Circle => (z : ℂ)) he
    norm_num at hh⟩
  exact (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective.nontrivial

local instance circleNull : NullSingletonClass (volume : Measure UnitAddCircle) :=
  Measure.IsAddHaarMeasure.nullSingletonClass _

local instance torusNull : NullSingletonClass torusVolume := by
  change NullSingletonClass (Measure.pi (fun _ : Fin 2 => (volume : Measure UnitAddCircle)))
  exact Measure.pi_nullSingletonClass (0 : Fin 2)

universe uG uX uY

abbrev LiftedActs := ULift.{uG} Acts
abbrev LiftedTorus := ULift.{uX} Torus

local instance liftedAction : MulAction LiftedActs.{uG} LiftedTorus.{uX} where
  smul g x := ULift.up (g.down • x.down)
  one_smul x := by
    change ULift.up ((1 : Acts) • x.down) = x
    rw [one_smul]
  mul_smul g h x := by change ULift.up ((g.down * h.down) • x.down) = _; rw [mul_smul]; rfl

noncomputable abbrev liftedVol : Measure LiftedTorus.{uX} := torusVolume.map ULift.up

lemma up_mp : MeasurePreserving (ULift.up : Torus → LiftedTorus.{uX}) torusVolume liftedVol :=
  ⟨measurable_up, rfl⟩

lemma lifted_mp (g : LiftedActs.{uG}) :
    MeasurePreserving (fun x : LiftedTorus.{uX} => g • x) liftedVol liftedVol :=
  up_mp.comp ((torus_mp g.down).comp
    (MeasurePreserving.symm (MeasurableEquiv.ulift.symm : Torus ≃ᵐ LiftedTorus.{uX}) up_mp))

lemma lifted_mass (A : Set LiftedTorus.{uX}) (hA : MeasurableSet A) :
    torusVolume.real ((ULift.up : Torus → LiftedTorus.{uX}) ⁻¹' A) = liftedVol.real A :=
  congrArg ENNReal.toReal (up_mp.measure_preimage hA.nullMeasurableSet)

lemma lifted_strong : OMA.S_mo_310695.StronglyErgodic LiftedActs.{uG} liftedVol.{uX} := by
  refine ⟨lifted_mp, ?_⟩
  intro A hA hInv
  let B (n : ℕ) := (ULift.up : Torus → LiftedTorus.{uX}) ⁻¹' A n
  have hB (n : ℕ) : MeasurableSet (B n) := measurable_up (hA n)
  have he (g : LiftedActs.{uG}) (n : ℕ) :
      (ULift.up : Torus → LiftedTorus.{uX}) ⁻¹' ((fun x : LiftedTorus.{uX} => g • x) '' A n) =
        (fun x : Torus => g.down • x) '' B n := by
    ext x
    constructor
    · rintro ⟨y, hy, hx⟩
      exact ⟨y.down, hy, congrArg ULift.down hx⟩
    · rintro ⟨y, hy, hx⟩
      exact ⟨ULift.up y, hy, congrArg ULift.up hx⟩
  have hinv (g : Acts) :
      Tendsto (fun n => torusVolume.real (symmDiff (B n) ((fun x : Torus => g • x) '' B n)))
        atTop (𝓝 0) := by
    let gu : LiftedActs.{uG} := ULift.up g
    apply (hInv gu).congr'
    filter_upwards with n
    change liftedVol.real (symmDiff (A n) ((fun x : LiftedTorus.{uX} => gu • x) '' A n)) =
      torusVolume.real (symmDiff (B n) ((fun x : Torus => gu.down • x) '' B n))
    have hm : MeasurableSet ((fun x : LiftedTorus.{uX} => gu • x) '' A n) := by
      change MeasurableSet ((MulAction.toPerm gu) '' A n)
      rw [Equiv.image_eq_preimage_symm]
      exact (lifted_mp gu⁻¹).measurable (hA n)
    rw [← he gu n]
    change liftedVol.real _ = torusVolume.real (symmDiff
      ((ULift.up : Torus → LiftedTorus.{uX}) ⁻¹' A n) _)
    rw [← Set.preimage_symmDiff]
    exact (lifted_mass _ ((hA n).symmDiff hm)).symm
  apply (torus_strong.2 B hB hinv).congr'
  filter_upwards with n
  rw [lifted_mass (A n) (hA n)]

lemma contradicts_main : ¬ (type_of% @OMA.S_mo_310695.main.{uG,uX,uY}) := by
  intro h
  classical
  let E : Torus ≃ₜ LiftedTorus.{uX} := Homeomorph.ulift.symm
  letI : liftedVol.{uX}.OuterRegular := Measure.OuterRegular.map E torusVolume
  letI : NullSingletonClass liftedVol.{uX} := ⟨fun x => by
    have hm := up_mp.measure_preimage (measurableSet_singleton x).nullMeasurableSet
    rw [← hm]
    have he : (ULift.up : Torus → LiftedTorus.{uX}) ⁻¹' {x} = {x.down} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => congrArg ULift.down h, fun h => congrArg ULift.up h⟩
    rw [he, measure_singleton]⟩
  obtain ⟨σ, hm, ha, hn⟩ := cutoffs_counterexample (Γ := LiftedActs.{uG}) liftedVol.{uX} lifted_mp
  let Y := ULift.{uY} ℝ
  letI : TopologicalSpace.SeparableSpace Y :=
    (Homeomorph.ulift : Y ≃ₜ ℝ).isOpenEmbedding.separableSpace
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  let τ (n : ℕ) (x : LiftedTorus.{uX}) : Y := ULift.up (σ n x)
  have hmτ (n : ℕ) : Measurable (τ n) :=
    (Homeomorph.ulift.symm : ℝ ≃ₜ Y).continuous.measurable.comp (hm n)
  have haτ : ∀ᵐ x ∂liftedVol.{uX}, ∀ γ : LiftedActs.{uG},
      Tendsto (fun n => dist (τ n x) (τ n (γ • x))) atTop (𝓝 0) := by
    exact Filter.Eventually.of_forall ha
  exact hn (h LiftedActs.{uG} LiftedTorus.{uX} liftedVol.{uX} lifted_strong Y τ hmτ haτ)

end MO310695

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310695.main) := MO310695.contradicts_main
