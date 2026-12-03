-- sprint: S118
-- model: gpt-6.2-sol
import OMAStatements.S_mo_420270


-- Quaternion algebra from factory attempt 35e54a0330d2443b95aba9eb429b0f00.

namespace Mo420270Quaternion

abbrev UnitQuaternion := {q : Quaternion ℝ // Quaternion.normSq q = 1}

noncomputable instance : Group UnitQuaternion where
  mul a b := ⟨a.val * b.val, by rw [map_mul, a.property, b.property, one_mul]⟩
  one := ⟨1, map_one _⟩
  inv a := ⟨a.val⁻¹, by rw [map_inv₀, a.property, inv_one]⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)
  inv_mul_cancel a := by
    apply Subtype.ext
    have ha : a.val ≠ 0 := by
      intro he
      have hh := a.property
      rw [he, map_zero] at hh
      exact zero_ne_one hh
    exact inv_mul_cancel₀ ha

@[simp] lemma uq_val_mul (a b : UnitQuaternion) :
    (a * b).val = a.val * b.val := rfl

@[simp] lemma uq_val_one : (1 : UnitQuaternion).val = 1 := rfl

noncomputable def imaginaryI : Quaternion ℝ := ⟨0, 1, 0, 0⟩
noncomputable def imaginaryJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩

lemma normSq_eq_sum_sq (q : Quaternion ℝ) :
    Quaternion.normSq q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  simp [Quaternion.normSq_def, Quaternion.re_mul]
  ring

noncomputable def unitI : UnitQuaternion :=
  ⟨imaginaryI, by
    change Quaternion.normSq imaginaryI = 1
    rw [normSq_eq_sum_sq]
    norm_num [imaginaryI]⟩

noncomputable def unitJ : UnitQuaternion :=
  ⟨imaginaryJ, by
    change Quaternion.normSq imaginaryJ = 1
    rw [normSq_eq_sum_sq]
    norm_num [imaginaryJ]⟩

lemma center_square (z : UnitQuaternion) (hz : ∀ q : UnitQuaternion, z * q = q * z) :
    z * z = 1 := by
  have hI := congrArg Subtype.val (hz unitI)
  have hJ := congrArg Subtype.val (hz unitJ)
  change z.val * imaginaryI = imaginaryI * z.val at hI
  change z.val * imaginaryJ = imaginaryJ * z.val at hJ
  have hK := congrArg (fun q : Quaternion ℝ => q.imJ) hI
  have hJJ := congrArg (fun q : Quaternion ℝ => q.imK) hI
  have hII := congrArg (fun q : Quaternion ℝ => q.imK) hJ
  change (z.val * imaginaryI).imJ = (imaginaryI * z.val).imJ at hK
  change (z.val * imaginaryI).imK = (imaginaryI * z.val).imK at hJJ
  change (z.val * imaginaryJ).imK = (imaginaryJ * z.val).imK at hII
  rw [Quaternion.imJ_mul z.val imaginaryI, Quaternion.imJ_mul imaginaryI z.val] at hK
  rw [Quaternion.imK_mul z.val imaginaryI, Quaternion.imK_mul imaginaryI z.val] at hJJ
  rw [Quaternion.imK_mul z.val imaginaryJ, Quaternion.imK_mul imaginaryJ z.val] at hII
  simp [imaginaryI] at hK hJJ
  simp [imaginaryJ] at hII
  have hi : z.val.imI = 0 := by linarith
  have hj : z.val.imJ = 0 := by linarith
  have hk : z.val.imK = 0 := by linarith
  have hre : z.val.re * z.val.re = 1 := by
    have hh : Quaternion.normSq z.val = 1 := z.property
    rw [normSq_eq_sum_sq] at hh
    simpa [pow_two, hi, hj, hk] using hh
  apply Subtype.ext
  change z.val * z.val = 1
  apply Quaternion.ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, hre, hi, hj, hk] <;> rfl

end Mo420270Quaternion

namespace Mo420270Twist

variable {Q : Type*} [Group Q]

def NontrivialCentralCommutatorSquare (A : Type*) [Group A] : Prop :=
  ∃ z a b : A, (∀ x : A, z * x = x * z) ∧
    z * z = a * b * a⁻¹ * b⁻¹ ∧ z * z ≠ 1

lemma has_commutator_square {T : Type*} [CommGroup T] (action : T →* MulAut Q)
    (u : T) (i j : Q) (hu : u * u = 1)
    (fixed : ∀ t, action t i = i)
    (commute : ∀ x, i * action u x = x * i)
    (commutator : i * i = i * j * i⁻¹ * j⁻¹) (hne : i * i ≠ 1) :
    NontrivialCentralCommutatorSquare (SemidirectProduct Q T action) := by
  let ι : Q →* SemidirectProduct Q T action :=
    { toFun := fun q => ⟨q, 1⟩
      map_one' := rfl
      map_mul' := by
        intro a b
        apply SemidirectProduct.ext
        · change a * b = a * action 1 b
          rw [map_one action] <;> rfl
        · exact (one_mul (1 : T)).symm }
  let z : SemidirectProduct Q T action := ⟨i, u⟩
  have hz : z * z = ι (i * i) := by
    apply SemidirectProduct.ext
    · change i * action u i = i * i
      rw [fixed]
    · exact hu
  refine ⟨z, ι i, ι j, ?_, ?_, ?_⟩
  · intro x
    apply SemidirectProduct.ext
    · change i * action u x.left = x.left * action x.right i
      rw [fixed]
      exact commute x.left
    · exact mul_comm u x.right
  · rw [hz, commutator]
    simp only [map_mul, map_inv]
  · intro e
    apply hne
    exact congrArg SemidirectProduct.left (hz.symm.trans e)

end Mo420270Twist

namespace Mo420270Quaternion

noncomputable def rotate (z : Circle) (q : Quaternion ℝ) : Quaternion ℝ :=
  ⟨q.re, q.imI, (z : ℂ).re * q.imJ - (z : ℂ).im * q.imK,
    (z : ℂ).im * q.imJ + (z : ℂ).re * q.imK⟩

lemma circle_coords (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  calc
    _ = Complex.normSq z := by rw [Complex.normSq_apply]; ring
    _ = 1 := by rw [← Complex.sq_norm, Circle.norm_coe, one_pow]

lemma rotate_normSq (z : Circle) (q : Quaternion ℝ) :
    Quaternion.normSq (rotate z q) = Quaternion.normSq q := by
  rw [normSq_eq_sum_sq (rotate z q), normSq_eq_sum_sq q]
  simp only [rotate]
  linear_combination (q.imJ ^ 2 + q.imK ^ 2) * circle_coords z

lemma rotate_one (q : Quaternion ℝ) : rotate 1 q = q := by
  apply Quaternion.ext <;> simp [rotate, Circle.coe_one]

lemma rotate_comp (z w : Circle) (q : Quaternion ℝ) :
    rotate (z * w) q = rotate z (rotate w q) := by
  apply Quaternion.ext <;> simp [rotate, Circle.coe_mul, Complex.mul_re, Complex.mul_im] <;> ring

lemma rotate_mul (z : Circle) (a b : Quaternion ℝ) :
    rotate z (a * b) = rotate z a * rotate z b := by
  apply Quaternion.ext
  · change (a * b).re = (rotate z a * rotate z b).re
    rw [Quaternion.re_mul a b, Quaternion.re_mul (rotate z a) (rotate z b)]
    simp only [rotate]
    linear_combination (a.imJ * b.imJ + a.imK * b.imK) * circle_coords z
  · change (a * b).imI = (rotate z a * rotate z b).imI
    rw [Quaternion.imI_mul a b, Quaternion.imI_mul (rotate z a) (rotate z b)]
    simp only [rotate]
    linear_combination -(a.imJ * b.imK - a.imK * b.imJ) * circle_coords z
  · change (z : ℂ).re * (a * b).imJ - (z : ℂ).im * (a * b).imK =
      (rotate z a * rotate z b).imJ
    rw [Quaternion.imJ_mul a b, Quaternion.imK_mul a b, Quaternion.imJ_mul (rotate z a) (rotate z b)]
    simp only [rotate]
    ring
  · change (z : ℂ).im * (a * b).imJ + (z : ℂ).re * (a * b).imK =
      (rotate z a * rotate z b).imK
    rw [Quaternion.imJ_mul a b, Quaternion.imK_mul a b, Quaternion.imK_mul (rotate z a) (rotate z b)]
    simp only [rotate]
    ring

noncomputable def rotateUnit (z : Circle) (q : UnitQuaternion) : UnitQuaternion :=
  ⟨rotate z q.val, (rotate_normSq z q.val).trans q.property⟩

noncomputable def circleAction : Circle →* MulAut UnitQuaternion where
  toFun z :=
    { toFun := rotateUnit z
      invFun := rotateUnit z⁻¹
      left_inv := by
        intro q
        apply Subtype.ext
        change rotate z⁻¹ (rotate z q.val) = q.val
        rw [← rotate_comp, inv_mul_cancel, rotate_one]
      right_inv := by
        intro q
        apply Subtype.ext
        change rotate z (rotate z⁻¹ q.val) = q.val
        rw [← rotate_comp, mul_inv_cancel, rotate_one]
      map_mul' := by
        intro a b
        apply Subtype.ext
        exact rotate_mul z a.val b.val }
  map_one' := by
    apply MulEquiv.ext
    intro q
    apply Subtype.ext
    exact rotate_one q.val
  map_mul' z w := by
    apply MulEquiv.ext
    intro q
    apply Subtype.ext
    exact rotate_comp z w q.val

noncomputable def circleMinusOne : Circle :=
  ⟨-1, by
    change dist (-1 : ℂ) 0 = 1
    simp [dist_zero_right]⟩

lemma circleMinusOne_sq : circleMinusOne * circleMinusOne = 1 := by
  apply Subtype.ext
  change (-1 : ℂ) * -1 = 1
  ring

lemma fixedI (z : Circle) : circleAction z unitI = unitI := by
  apply Subtype.ext
  change rotate z imaginaryI = imaginaryI
  apply Quaternion.ext <;> simp [rotate, imaginaryI]

lemma twisted_commute (q : UnitQuaternion) :
    unitI * circleAction circleMinusOne q = q * unitI := by
  apply Subtype.ext
  change imaginaryI * rotate circleMinusOne q.val = q.val * imaginaryI
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [rotate, circleMinusOne, imaginaryI]

lemma commutator_IJ : unitI * unitI = unitI * unitJ * unitI⁻¹ * unitJ⁻¹ := by
  have he : unitI * unitJ = (unitI * unitI) * (unitJ * unitI) := by
    apply Subtype.ext
    change imaginaryI * imaginaryJ = (imaginaryI * imaginaryI) * (imaginaryJ * imaginaryI)
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
      norm_num [imaginaryI, imaginaryJ]
  calc
    unitI * unitI = (unitI * unitI) * (unitJ * unitI) * unitI⁻¹ * unitJ⁻¹ := by group
    _ = unitI * unitJ * unitI⁻¹ * unitJ⁻¹ := by rw [← he]

lemma I_sq_ne_one : unitI * unitI ≠ 1 := by
  intro hi
  have h := congrArg (fun q : UnitQuaternion => q.val.re) hi
  change (imaginaryI * imaginaryI).re = (1 : Quaternion ℝ).re at h
  rw [Quaternion.re_mul imaginaryI imaginaryI] at h
  change _ = (1 : ℝ) at h
  norm_num [imaginaryI] at h

end Mo420270Quaternion

namespace Mo420270Quaternion

lemma normSq_eq_one_iff_norm_eq_one (q : Quaternion ℝ) :
    Quaternion.normSq q = 1 ↔ ‖q‖ = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self]
  constructor
  · intro h
    nlinarith [norm_nonneg q]
  · intro h
    rw [h, one_mul]

noncomputable def unitSphereHomeomorph :
    UnitQuaternion ≃ₜ Metric.sphere (0 : Quaternion ℝ) 1 where
  toFun q := ⟨q.val, by
    change dist q.val 0 = 1
    rw [dist_zero_right]
    exact (normSq_eq_one_iff_norm_eq_one q.val).mp q.property⟩
  invFun q := ⟨q.val, by
    apply (normSq_eq_one_iff_norm_eq_one q.val).mpr
    have h : dist q.val 0 = 1 := q.property
    simpa only [dist_zero_right] using h⟩
  left_inv q := rfl
  right_inv q := rfl
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact (continuous_subtype_val : Continuous (fun q : UnitQuaternion => q.val))
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact (continuous_subtype_val :
      Continuous (fun q : Metric.sphere (0 : Quaternion ℝ) 1 => q.val))

instance : CompactSpace UnitQuaternion :=
  isCompact_univ_iff.mp
    (by simpa only [Set.image_univ, unitSphereHomeomorph.symm.surjective.range_eq] using
      isCompact_univ.image unitSphereHomeomorph.symm.continuous)

end Mo420270Quaternion

open Mo420270Quaternion in
lemma quaternion_twisted_witness :
    Mo420270Twist.NontrivialCentralCommutatorSquare
      (SemidirectProduct UnitQuaternion Circle circleAction) :=
  Mo420270Twist.has_commutator_square circleAction circleMinusOne unitI unitJ
    circleMinusOne_sq fixedI twisted_commute commutator_IJ I_sq_ne_one


namespace S118GroupPair

open Mo420270Quaternion Topology Set
open scoped Manifold ContDiff

noncomputable section

abbrev Q : Type := Metric.sphere (0 : Quaternion ℝ) 1

noncomputable instance qGroup : Group Q := unitSphereHomeomorph.symm.toEquiv.group

noncomputable def qEquiv : Q ≃* UnitQuaternion :=
  unitSphereHomeomorph.symm.toEquiv.mulEquiv

lemma qmul (x y : Q) : ((x * y : Q) : Quaternion ℝ) = (x : Quaternion ℝ) * (y : Quaternion ℝ) := rfl
lemma qinv (x : Q) : ((x⁻¹ : Q) : Quaternion ℝ) = star (x : Quaternion ℝ) := by
  change (x : Quaternion ℝ)⁻¹ = star (x : Quaternion ℝ)
  rw [Quaternion.inv_def]
  have hx : Quaternion.normSq (x : Quaternion ℝ) = 1 := (qEquiv x).property
  rw [hx, inv_one, one_smul]

instance qRank : Fact (Module.finrank ℝ (Quaternion ℝ) = 3 + 1) :=
  ⟨Quaternion.finrank_eq_four⟩

instance : IsManifold (𝓡 3) ω Q := EuclideanSpace.instIsManifoldSphere

def starLinear : Quaternion ℝ →ₗ[ℝ] Quaternion ℝ where
  toFun := star
  map_add' := star_add
  map_smul' r q := Quaternion.star_smul r q

instance qLieGroup : LieGroup (𝓡 3) ω Q where
  contMDiff_mul := by
    let c : Q → Quaternion ℝ := (↑)
    have h : ContMDiff (𝓘(ℝ, Quaternion ℝ).prod 𝓘(ℝ, Quaternion ℝ)) 𝓘(ℝ, Quaternion ℝ) ω
        (fun z : Quaternion ℝ × Quaternion ℝ => z.1 * z.2) := by
      rw [contMDiff_iff]
      exact ⟨continuous_mul, fun _ _ => contDiff_mul.contDiffOn⟩
    have hc : ContMDiff ((𝓡 3).prod (𝓡 3))
        (𝓘(ℝ, Quaternion ℝ).prod 𝓘(ℝ, Quaternion ℝ)) ω (Prod.map c c) :=
      ContMDiff.prodMap contMDiff_coe_sphere contMDiff_coe_sphere
    exact (h.comp hc).codRestrict_sphere (fun p : Q × Q => (p.1 * p.2).property)
  contMDiff_inv := by
    have hc : ContMDiff (𝓡 3) 𝓘(ℝ, Quaternion ℝ) ω (fun x : Q => star (x : Quaternion ℝ)) :=
      (starLinear.toContinuousLinearMap.contDiff.contMDiff).comp contMDiff_coe_sphere
    have h : ∀ x : Q, star (x : Quaternion ℝ) ∈ Metric.sphere (0 : Quaternion ℝ) 1 :=
      fun x => qinv x ▸ (x⁻¹ : Q).property
    have e : (fun x : Q => x⁻¹) =
        Set.codRestrict (fun x : Q => star (x : Quaternion ℝ)) _ h := by
      funext x
      exact Subtype.ext (qinv x)
    exact e.symm ▸ (hc.codRestrict_sphere h :
      ContMDiff (𝓡 3) (𝓡 3) ω (Set.codRestrict (fun x : Q => star (x : Quaternion ℝ)) _ h))

instance : ConnectedSpace Q := by
  apply isConnected_iff_connectedSpace.mp
  apply isConnected_sphere _ _ (by norm_num)
  rw [Quaternion.rank_eq_four]
  norm_num

abbrev Torus := Circle × Circle
abbrev Product := Torus × Q

noncomputable def qAction (z : Circle) : MulAut Q :=
  (qEquiv.trans (circleAction z)).trans qEquiv.symm

noncomputable def torusAction : Torus →* MulAut Q where
  toFun z := qAction z.1
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply qEquiv.injective
    change qEquiv (qEquiv.symm (circleAction (1 : Circle) (qEquiv x))) = qEquiv x
    simp
  map_mul' z w := by
    apply MulEquiv.ext
    intro x
    apply qEquiv.injective
    change qEquiv (qEquiv.symm (circleAction (z.1 * w.1) (qEquiv x))) =
      qEquiv (qEquiv.symm (circleAction z.1 (qEquiv (qEquiv.symm (circleAction w.1 (qEquiv x))))))
    simp [MulAut.mul_apply]

lemma torusAction_eval (t : Torus) (x : Q) :
    qEquiv (torusAction t x) = circleAction t.1 (qEquiv x) :=
  qEquiv.apply_symm_apply _

noncomputable instance semGroup : Group (SemidirectProduct Q Torus torusAction) :=
  @SemidirectProduct.instGroup Q Torus qGroup inferInstance torusAction

def Twisted : Type := Product

noncomputable def twistUnderlying : Twisted ≃ SemidirectProduct Q Torus torusAction where
  toFun x := ⟨x.2, x.1⟩
  invFun x := ⟨x.right, x.left⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Group Twisted := twistUnderlying.group
noncomputable def twistMulEquiv : Twisted ≃* SemidirectProduct Q Torus torusAction :=
  twistUnderlying.mulEquiv

instance : TopologicalSpace Twisted := inferInstanceAs (TopologicalSpace Product)
instance : T2Space Twisted := inferInstanceAs (T2Space Product)
instance : CompactSpace Twisted := inferInstanceAs (CompactSpace Product)
instance : ConnectedSpace Twisted := inferInstanceAs (ConnectedSpace Product)
instance : SecondCountableTopology Twisted := inferInstanceAs (SecondCountableTopology Product)

def sameSpace : Twisted ≃ₜ Product :=
  Homeomorph.refl Product

lemma qEquiv_inv_symm (a : UnitQuaternion) :
    qEquiv ((qEquiv.symm a)⁻¹) = a⁻¹ :=
  (qEquiv.map_inv _).trans (congrArg Inv.inv (qEquiv.apply_symm_apply a))

lemma product_rigidity_algebra : IsEmpty (Twisted ≃* Product) := by
  classical
  refine ⟨fun e => ?_⟩
  have hh : Mo420270Twist.NontrivialCentralCommutatorSquare
      (SemidirectProduct Q Torus torusAction) := by
    apply Mo420270Twist.has_commutator_square torusAction (circleMinusOne, 1)
      (qEquiv.symm unitI) (qEquiv.symm unitJ)
    · exact Prod.ext circleMinusOne_sq (by simp)
    · intro t
      apply qEquiv.injective
      have h := torusAction_eval t (qEquiv.symm unitI)
      rw [qEquiv.apply_symm_apply, fixedI] at h
      exact h.trans (qEquiv.apply_symm_apply _).symm
    · intro q
      apply qEquiv.injective
      let i := qEquiv.symm unitI
      let r := torusAction (circleMinusOne, 1) q
      have hi := qEquiv.apply_symm_apply unitI
      have hr : qEquiv r = circleAction circleMinusOne (qEquiv q) :=
        torusAction_eval (circleMinusOne, 1) q
      have hl := (qEquiv.map_mul i r).trans (congrArg₂ (fun a b : UnitQuaternion => a * b) hi hr)
      have hh := (qEquiv.map_mul q i).trans (congrArg (fun a : UnitQuaternion => qEquiv q * a) hi)
      exact hl.trans ((twisted_commute (qEquiv q)).trans hh.symm)
    · apply qEquiv.injective
      let i := qEquiv.symm unitI
      let j := qEquiv.symm unitJ
      change qEquiv (i * i) = qEquiv (i * j * i⁻¹ * j⁻¹)
      rw [qEquiv.map_mul i i, qEquiv.map_mul (i * j * i⁻¹) j⁻¹,
        qEquiv.map_mul (i * j) i⁻¹, qEquiv.map_mul i j]
      erw [qEquiv_inv_symm unitI, qEquiv_inv_symm unitJ, qEquiv.apply_symm_apply unitI,
        qEquiv.apply_symm_apply unitJ]
      exact commutator_IJ
    · intro h
      have hh : qEquiv (qEquiv.symm unitI * qEquiv.symm unitI) = qEquiv (1 : Q) :=
        congrArg qEquiv h
      rw [qEquiv.map_mul, qEquiv.apply_symm_apply] at hh
      exact I_sq_ne_one (hh.trans qEquiv.map_one)
  let f := twistMulEquiv.symm.trans e
  obtain ⟨z,a,b,hz,hab,hne⟩ := hh
  have hc : (f z).1 * (f z).1 = 1 := by
    calc
      (f z).1 * (f z).1 = (f a).1 * (f b).1 * (f a).1⁻¹ * (f b).1⁻¹ := by
        let p := (MonoidHom.fst Torus Q).comp f.toMonoidHom
        have h := congrArg p hab
        simp only [p.map_mul, p.map_inv] at h
        exact h
      _ = 1 := by simp [mul_comm (f a).1 (f b).1, mul_assoc]
  have hq : (f z).2 * (f z).2 = 1 := by
    apply qEquiv.injective
    simp only [qEquiv.map_mul, qEquiv.map_one]
    apply center_square
    intro w
    obtain ⟨s,hs⟩ := f.surjective (1, qEquiv.symm w)
    have he := congrArg (fun x => (f x).2) (hz s)
    simpa only [qEquiv.map_mul, qEquiv.apply_symm_apply] using
      congrArg qEquiv (show (f z).2 * qEquiv.symm w = qEquiv.symm w * (f z).2 from by
        simpa only [f.map_mul, hs, Prod.snd_mul] using he)
  apply hne
  apply f.injective
  rw [f.map_mul, f.map_one]
  exact Prod.ext hc hq

end

end S118GroupPair



namespace S118GroupPair

open Mo420270Quaternion Topology
open scoped Manifold ContDiff

noncomputable section

def rotateRaw (z : ℂ) (q : Quaternion ℝ) : Quaternion ℝ :=
  ⟨q.re, q.imI, z.re * q.imJ - z.im * q.imK, z.im * q.imJ + z.re * q.imK⟩

lemma rotateRaw_contDiff :
    ContDiff ℝ ω (fun p : ℂ × Quaternion ℝ => rotateRaw p.1 p.2) := by
  let e := Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv
  have hc (i : Fin 4) :
      ContDiff ℝ ω (fun p : ℂ × Quaternion ℝ => e p.2 i) :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i).contDiff.comp (e.contDiff.comp contDiff_snd)
  have hc0 : ContDiff ℝ ω (fun p : ℂ × Quaternion ℝ => p.2.re) := hc 0
  have hc1 : ContDiff ℝ ω (fun p : ℂ × Quaternion ℝ => p.2.imI) := hc 1
  have hc2 : ContDiff ℝ ω (fun p : ℂ × Quaternion ℝ => p.2.imJ) := hc 2
  have hc3 : ContDiff ℝ ω (fun p : ℂ × Quaternion ℝ => p.2.imK) := hc 3
  have hr : ContDiff ℝ ω (fun p : ℂ × Quaternion ℝ => p.1.re) :=
    Complex.reCLM.contDiff.comp contDiff_fst
  have hi : ContDiff ℝ ω (fun p : ℂ × Quaternion ℝ => p.1.im) :=
    Complex.imCLM.contDiff.comp contDiff_fst
  have h : ContDiff ℝ ω (fun p : ℂ × Quaternion ℝ => e (rotateRaw p.1 p.2)) := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact (hr.mul hc2).sub (hi.mul hc3)
    · exact (hi.mul hc2).add (hr.mul hc3)
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    e.symm.contDiff.comp h

lemma qAction_smooth : ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 3) ω
    (fun p : Circle × Q => qAction p.1 p.2) := by
  have hraw : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Quaternion ℝ)) 𝓘(ℝ, Quaternion ℝ) ω
      (fun p : ℂ × Quaternion ℝ => rotateRaw p.1 p.2) := by
    rw [contMDiff_iff]
    exact ⟨rotateRaw_contDiff.continuous, fun _ _ => rotateRaw_contDiff.contDiffOn⟩
  let a : Circle → ℂ := (↑)
  let b : Q → Quaternion ℝ := (↑)
  have hc : ContMDiff ((𝓡 1).prod (𝓡 3))
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Quaternion ℝ)) ω (Prod.map a b) := by
    let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    exact ContMDiff.prodMap contMDiff_coe_sphere contMDiff_coe_sphere
  exact (hraw.comp hc).codRestrict_sphere (fun p => (qAction p.1 p.2).property)

abbrev E1 := EuclideanSpace ℝ (Fin 1)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev HModel := ModelProd (ModelProd E1 E1) E3
abbrev IProduct := ((𝓡 1).prod (𝓡 1)).prod (𝓡 3)

instance : ChartedSpace HModel Twisted := inferInstanceAs (ChartedSpace HModel Product)

def sameSmooth : Twisted ≃ₘ^ω⟮IProduct, IProduct⟯ Product :=
  Diffeomorph.refl IProduct Product ω

def untwistedInv (p : Product) : Product :=
  (p.1⁻¹, qAction p.1.1⁻¹ p.2⁻¹)

lemma twisted_inv_eq (p : Twisted) :
    p⁻¹ = (untwistedInv p : Twisted) := rfl

lemma second_factor_inv_smooth :
    ContMDiff IProduct (𝓡 3) ω (fun p : Product => (p.2 : Q)⁻¹) := by
  have invQ : ContMDiff (𝓡 3) (𝓡 3) ω (fun q : Q => q⁻¹) := qLieGroup.contMDiff_inv
  exact invQ.comp (contMDiff_snd : ContMDiff IProduct (𝓡 3) ω (Prod.snd : Product → Q))

lemma torus_inv_smooth :
    ContMDiff IProduct ((𝓡 1).prod (𝓡 1)) ω (fun p : Product => (p.1 : Torus)⁻¹) := by
  have h : LieGroup ((𝓡 1).prod (𝓡 1)) ω Torus := inferInstance
  exact h.contMDiff_inv.comp
    (contMDiff_fst : ContMDiff IProduct ((𝓡 1).prod (𝓡 1)) ω (Prod.fst : Product → Torus))

lemma first_circle_inv_smooth :
    ContMDiff IProduct (𝓡 1) ω (fun p : Product => (p.1.1 : Circle)⁻¹) := by
  have h : LieGroup (𝓡 1) ω Circle := inferInstance
  have hh : ContMDiff IProduct ((𝓡 1).prod (𝓡 1)) ω (Prod.fst : Product → Torus) := contMDiff_fst
  exact h.contMDiff_inv.comp hh.fst

lemma untwistedInv_smooth : ContMDiff IProduct IProduct ω untwistedInv := by
  let c : Product → Circle × Q := fun p => (p.1.1⁻¹, p.2⁻¹)
  have hc : ContMDiff IProduct ((𝓡 1).prod (𝓡 3)) ω c :=
    first_circle_inv_smooth.prodMk second_factor_inv_smooth
  have hg : ContMDiff IProduct (𝓡 3) ω
      ((fun p : Circle × Q => qAction p.1 p.2) ∘ c) := qAction_smooth.comp hc
  have h := torus_inv_smooth.prodMk hg
  exact h

set_option maxHeartbeats 450000 in
instance twistedLieGroup : LieGroup IProduct ω Twisted where
  compatible := by
    intro a b ha hb
    let h : IsManifold IProduct ω Product := inferInstance
    exact h.compatible ha hb
  contMDiff_mul := by
    change ContMDiff (IProduct.prod IProduct) IProduct ω
      (fun p : Product × Product =>
        (p.1.1 * p.2.1, p.1.2 * qAction p.1.1.1 p.2.2))
    have h₁ : ContMDiff (IProduct.prod IProduct) IProduct ω (fun p : Product × Product => p.1) :=
      contMDiff_fst
    have h₂ : ContMDiff (IProduct.prod IProduct) IProduct ω (fun p : Product × Product => p.2) :=
      contMDiff_snd
    have ht := h₁.fst.mul h₂.fst
    have hq := qAction_smooth.comp (h₁.fst.fst.prodMk h₂.snd)
    exact ht.prodMk (qLieGroup.contMDiff_mul.comp (h₁.snd.prodMk hq))
  contMDiff_inv := by
    simp only [twisted_inv_eq]
    exact untwistedInv_smooth

end

end S118GroupPair




namespace S118GroupPair

open Mo420270Quaternion Set
open scoped Manifold ContDiff

noncomputable section

def axisIValue (t : ℝ) : Quaternion ℝ := ⟨Real.cos t, Real.sin t, 0, 0⟩
def axisJValue (t : ℝ) : Quaternion ℝ := ⟨Real.cos t, 0, Real.sin t, 0⟩

def axisI (t : ℝ) : UnitQuaternion :=
  ⟨axisIValue t, by
    rw [normSq_eq_sum_sq]
    simpa [axisIValue, add_comm] using Real.sin_sq_add_cos_sq t⟩

def axisJ (t : ℝ) : UnitQuaternion :=
  ⟨axisJValue t, by
    rw [normSq_eq_sum_sq]
    simpa [axisJValue, add_comm] using Real.sin_sq_add_cos_sq t⟩

@[simp] lemma axisI_zero : axisI 0 = 1 := by
  apply Subtype.ext
  change axisIValue 0 = (⟨1, 0, 0, 0⟩ : Quaternion ℝ)
  exact congrArg₂ (fun r i => (⟨r, i, 0, 0⟩ : Quaternion ℝ)) Real.cos_zero Real.sin_zero
@[simp] lemma axisJ_zero : axisJ 0 = 1 := by
  apply Subtype.ext
  change axisJValue 0 = (⟨1, 0, 0, 0⟩ : Quaternion ℝ)
  exact congrArg₂ (fun r j => (⟨r, 0, j, 0⟩ : Quaternion ℝ)) Real.cos_zero Real.sin_zero

lemma axisI_add (s t : ℝ) : axisI (s + t) = axisI s * axisI t := by
  apply Subtype.ext
  change axisIValue (s + t) = axisIValue s * axisIValue t
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [axisIValue, Real.cos_add, Real.sin_add] <;> ring

lemma axisJ_add (s t : ℝ) : axisJ (s + t) = axisJ s * axisJ t := by
  apply Subtype.ext
  change axisJValue (s + t) = axisJValue s * axisJValue t
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [axisJValue, Real.cos_add, Real.sin_add] <;> ring

lemma axisI_inv (t : ℝ) : (axisI t)⁻¹ = axisI (-t) := by
  have h : axisI t * axisI (-t) = 1 := by rw [← axisI_add, add_neg_cancel, axisI_zero]
  calc
    (axisI t)⁻¹ = (axisI t)⁻¹ * (axisI t * axisI (-t)) := by rw [h, mul_one]
    _ = _ := by group

lemma axisJ_inv (t : ℝ) : (axisJ t)⁻¹ = axisJ (-t) := by
  have h : axisJ t * axisJ (-t) = 1 := by rw [← axisJ_add, add_neg_cancel, axisJ_zero]
  calc
    (axisJ t)⁻¹ = (axisJ t)⁻¹ * (axisJ t * axisJ (-t)) := by rw [h, mul_one]
    _ = _ := by group

lemma axisI_conj_J (t : ℝ) : axisI (Real.pi / 2) * axisJ t * (axisI (Real.pi / 2))⁻¹ = axisJ (-t) := by
  rw [axisI_inv]
  apply Subtype.ext
  change axisIValue (Real.pi / 2) * axisJValue t * axisIValue (-(Real.pi / 2)) = axisJValue (-t)
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [axisIValue, axisJValue, Real.cos_neg, Real.sin_neg]

lemma axisJ_conj_I (t : ℝ) : axisJ (Real.pi / 2) * axisI t * (axisJ (Real.pi / 2))⁻¹ = axisI (-t) := by
  rw [axisJ_inv]
  apply Subtype.ext
  change axisJValue (Real.pi / 2) * axisIValue t * axisJValue (-(Real.pi / 2)) = axisIValue (-t)
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [axisIValue, axisJValue, Real.cos_neg, Real.sin_neg]

theorem quaternion_euler (q : UnitQuaternion) :
    ∃ a θ b : ℝ, q = axisI a * axisJ θ * axisI b := by
  let z : ℂ := ⟨q.val.re, q.val.imI⟩
  let w : ℂ := ⟨q.val.imJ, q.val.imK⟩
  have hs : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have hq : Quaternion.normSq q.val = 1 := q.property
    rw [normSq_eq_sum_sq] at hq
    change q.val.re * q.val.re + q.val.imI * q.val.imI +
      (q.val.imJ * q.val.imJ + q.val.imK * q.val.imK) = 1
    nlinarith
  let θ := Real.arccos ‖z‖
  let a := (Complex.arg z + Complex.arg w) / 2
  let b := (Complex.arg z - Complex.arg w) / 2
  have ha : a + b = Complex.arg z := by dsimp [a, b]; ring
  have hb : a - b = Complex.arg w := by dsimp [a, b]; ring
  have hz : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z, sq_nonneg ‖w‖]
  have hcos : Real.cos θ = ‖z‖ :=
    Real.cos_arccos (by linarith [norm_nonneg z]) hz
  have hsin : Real.sin θ = ‖w‖ := by
    change Real.sin (Real.arccos ‖z‖) = _
    rw [Real.sin_arccos, show 1 - ‖z‖ ^ 2 = ‖w‖ ^ 2 by linarith,
      Real.sqrt_sq (norm_nonneg _)]
  have hre : q.val.re = Real.cos θ * Real.cos (a + b) := by
    rw [hcos, ha]
    exact (Complex.norm_mul_cos_arg z).symm
  have hi : q.val.imI = Real.cos θ * Real.sin (a + b) := by
    rw [hcos, ha]
    exact (Complex.norm_mul_sin_arg z).symm
  have hj : q.val.imJ = Real.sin θ * Real.cos (a - b) := by
    rw [hsin, hb]
    exact (Complex.norm_mul_cos_arg w).symm
  have hk : q.val.imK = Real.sin θ * Real.sin (a - b) := by
    rw [hsin, hb]
    exact (Complex.norm_mul_sin_arg w).symm
  refine ⟨a, θ, b, ?_⟩
  apply Subtype.ext
  change q.val = axisIValue a * axisJValue θ * axisIValue b
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    first | rw [hre] | rw [hi] | rw [hj] | rw [hk]
  all_goals
    simp [axisIValue, axisJValue, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] <;>
    ring

def flowI (t : ℝ) : Product := ((Circle.exp t, 1), qEquiv.symm (axisI t))
def flowJ (t : ℝ) : Product := ((1, Circle.exp t), qEquiv.symm (axisJ t))

theorem flow_generators :
    Subgroup.closure (range flowI ∪ range flowJ) = ⊤ := by
  let L : Subgroup Product := Subgroup.closure (range flowI ∪ range flowJ)
  have fI (t : ℝ) : flowI t ∈ L := Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)
  have fJ (t : ℝ) : flowJ t ∈ L := Subgroup.subset_closure (Or.inr ⟨t, rfl⟩)
  have comm_mem {x y : Product} (hx : x ∈ L) (hy : y ∈ L) :
      x * y * x⁻¹ * y⁻¹ ∈ L :=
    L.mul_mem (L.mul_mem (L.mul_mem hx hy) (L.inv_mem hx)) (L.inv_mem hy)
  have qI (t : ℝ) : ((1 : Torus), qEquiv.symm (axisI t)) ∈ L := by
    let x := flowJ (Real.pi / 2)
    let y := flowI (-t / 2)
    have h : x * y * x⁻¹ * y⁻¹ = ((1 : Torus), qEquiv.symm (axisI t)) := by
      apply Prod.ext
      · change x.1 * y.1 * x.1⁻¹ * y.1⁻¹ = 1
        rw [mul_comm x.1 y.1]
        group
      · apply qEquiv.injective
        simp only [x, y, flowI, flowJ, Prod.snd_mul, Prod.snd_inv, qEquiv.map_mul,
          qEquiv.apply_symm_apply]
        erw [qEquiv_inv_symm (axisJ (Real.pi / 2)), qEquiv_inv_symm (axisI (-t / 2))]
        rw [axisJ_conj_I, axisI_inv, ← axisI_add]
        congr 1
        ring
    exact h ▸ comm_mem (fJ _) (fI _)
  have qJ (t : ℝ) : ((1 : Torus), qEquiv.symm (axisJ t)) ∈ L := by
    let x := flowI (Real.pi / 2)
    let y := flowJ (-t / 2)
    have h : x * y * x⁻¹ * y⁻¹ = ((1 : Torus), qEquiv.symm (axisJ t)) := by
      apply Prod.ext
      · change x.1 * y.1 * x.1⁻¹ * y.1⁻¹ = 1
        rw [mul_comm x.1 y.1]
        group
      · apply qEquiv.injective
        simp only [x, y, flowI, flowJ, Prod.snd_mul, Prod.snd_inv, qEquiv.map_mul,
          qEquiv.apply_symm_apply]
        erw [qEquiv_inv_symm (axisI (Real.pi / 2)), qEquiv_inv_symm (axisJ (-t / 2))]
        rw [axisI_conj_J, axisJ_inv, ← axisJ_add]
        congr 1
        ring
    exact h ▸ comm_mem (fI _) (fJ _)
  have torusI (z : Circle) : ((z, 1), (1 : Q)) ∈ L := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have hh := L.mul_mem (fI t) (L.inv_mem (qI t))
    simpa [flowI] using hh
  have torusJ (z : Circle) : ((1, z), (1 : Q)) ∈ L := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have hh := L.mul_mem (fJ t) (L.inv_mem (qJ t))
    simpa [flowJ] using hh
  change L = ⊤
  apply top_unique
  rintro ⟨⟨z,w⟩,q⟩ _
  obtain ⟨a, θ, b, hq⟩ := quaternion_euler (qEquiv q)
  have hq' : q = qEquiv.symm (axisI a) * qEquiv.symm (axisJ θ) * qEquiv.symm (axisI b) := by
    apply qEquiv.injective
    simpa only [map_mul, MulEquiv.apply_symm_apply] using hq
  have hqt := L.mul_mem (L.mul_mem (qI a) (qJ θ)) (qI b)
  have hT := L.mul_mem (torusI z) (torusJ w)
  rw [hq']
  convert L.mul_mem hT hqt using 1
  apply Prod.ext
  · change (z, w) = ((z, 1) * (1, w)) * ((1 : Torus) * 1 * 1)
    simp
  · let r := qEquiv.symm (axisI a) * qEquiv.symm (axisJ θ) * qEquiv.symm (axisI b)
    change r = ((1 : Q) * 1) * r
    exact ((congrArg (fun k : Q => k * r) (one_mul (1 : Q))).trans (one_mul r)).symm

end

end S118GroupPair



open Function Set Topology
open scoped Manifold ContDiff

namespace S118Rechart

section

variable {E F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]

def translatedCharts (e : E ≃L[ℝ] F) : ChartedSpace F M where
  atlas := (fun a : OpenPartialHomeomorph M E => a.trans e.toHomeomorph.toOpenPartialHomeomorph) ''
    atlas E M
  chartAt x := (chartAt E x).trans e.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := by simp only [mfld_simps]
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas E x)

lemma extendedChart_eq (e : E ≃L[ℝ] F) (x : M) :
    letI : ChartedSpace F M := translatedCharts e
    extChartAt 𝓘(ℝ, F) x = (extChartAt 𝓘(ℝ, E) x).trans e.toEquiv.toPartialEquiv := by
  letI : ChartedSpace F M := translatedCharts e
  apply PartialEquiv.ext
  · intro y
    rfl
  · intro z
    rfl
  · simp only [extChartAt, mfld_simps]
    change ((chartAt E x).trans e.toHomeomorph.toOpenPartialHomeomorph).source = _
    simp only [mfld_simps]

lemma translated_manifold (e : E ≃L[ℝ] F) (n : ℕ∞ω)
    [IsManifold 𝓘(ℝ, E) n M] :
    letI : ChartedSpace F M := translatedCharts e
    IsManifold 𝓘(ℝ, F) n M := by
  letI : ChartedSpace F M := translatedCharts e
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  let h := e.toHomeomorph.toOpenPartialHomeomorph
  have hc := ((contDiffGroupoid n 𝓘(ℝ, E)).compatible ha hb).1
  have hc' : ContDiffOn ℝ n (a.symm.trans b) (a.symm.trans b).source := by
    simpa only [contDiffPregroupoid, mfld_simps, Function.comp_def] using hc
  have hd : ContDiffOn ℝ n (e ∘ (a.symm.trans b) ∘ e.symm)
      (e.symm ⁻¹' (a.symm.trans b).source) :=
    e.contDiff.comp_contDiffOn (hc'.comp e.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
  convert hd using 1 <;> ext x <;>
    simp only [h, mfld_simps, mem_inter_iff, mem_preimage, Function.comp_def] <;> rfl

def translated_diffeo (e : E ≃L[ℝ] F) (n : ℕ∞ω) :
    letI : ChartedSpace F M := translatedCharts e
    M ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ M := by
  letI : ChartedSpace F M := translatedCharts e
  refine ⟨Equiv.refl M, ?_, ?_⟩
  · intro x
    refine contMDiffWithinAt_iff'.2 ⟨continuousWithinAt_id, ?_⟩
    refine e.contDiff.contDiffWithinAt.congr_of_mem (fun y hy => ?_) ?_
    · have h := (extChartAt 𝓘(ℝ, E) x).right_inv hy.1
      simp only [Equiv.coe_refl, Function.id_def, Function.comp_def, extendedChart_eq,
        PartialEquiv.trans_apply, Equiv.toPartialEquiv_apply, h] <;> rfl
    · refine ⟨(extChartAt 𝓘(ℝ, E) x).map_source (mem_extChartAt_source x), ?_⟩
      simp [mfld_simps, extChartAt, translatedCharts]
  · intro x
    refine contMDiffWithinAt_iff'.2 ⟨continuousWithinAt_id, ?_⟩
    refine e.symm.contDiff.contDiffWithinAt.congr_of_mem (fun y hy => ?_) ?_
    · have htarget := hy.1
      rw [extendedChart_eq, PartialEquiv.trans_target] at htarget
      have hh := (extChartAt 𝓘(ℝ, E) x).right_inv htarget.2
      simp only [Equiv.refl_symm, Equiv.coe_refl, Function.id_def, Function.comp_def,
        extendedChart_eq]
      exact hh
    · refine ⟨(extChartAt 𝓘(ℝ, F) x).map_source (mem_extChartAt_source x), ?_⟩
      simp [mfld_simps, extChartAt, translatedCharts]

lemma translated_lie_group (e : E ≃L[ℝ] F) (n : ℕ∞ω)
    [Group M] [LieGroup 𝓘(ℝ, E) n M] :
    letI : ChartedSpace F M := translatedCharts e
    LieGroup 𝓘(ℝ, F) n M := by
  letI : ChartedSpace F M := translatedCharts e
  let i := translated_diffeo (M := M) e n
  have him := translated_manifold (M := M) e n
  refine { compatible := him.compatible, contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · have hm : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) n
        (fun p : M × M => p.1 * p.2) := contMDiff_mul _ _
    have hi := ContMDiff.prodMap i.symm.contMDiff i.symm.contMDiff
    exact i.contMDiff.comp (hm.comp hi)
  · have hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n (fun x : M => x⁻¹) :=
      contMDiff_inv _ _
    exact i.contMDiff.comp (hi.comp i.symm.contMDiff)

end

end S118Rechart




open scoped Manifold ContDiff

namespace S118GroupPair

noncomputable section

abbrev EProduct := (E1 × E1) × E3
abbrev E5 := EuclideanSpace ℝ (Fin 5)

lemma IProduct_flat : IProduct = 𝓘(ℝ, EProduct) := by
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod]

def euclidean5 : EProduct ≃L[ℝ] E5 :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [EProduct, E1, E3, E5, Module.finrank_prod, finrank_euclideanSpace])

def productCharts5 : ChartedSpace E5 Product :=
  letI : ChartedSpace EProduct Product := inferInstanceAs (ChartedSpace HModel Product)
  S118Rechart.translatedCharts euclidean5

def twistedCharts5 : ChartedSpace E5 Twisted :=
  letI : ChartedSpace EProduct Twisted := inferInstanceAs (ChartedSpace HModel Twisted)
  S118Rechart.translatedCharts euclidean5

lemma productLieRaw : LieGroup IProduct ω Product :=
  Prod.instLieGroup (I := (𝓡 1).prod (𝓡 1)) (I' := 𝓡 3)

lemma productLie5 :
    letI : ChartedSpace E5 Product := productCharts5
    LieGroup (𝓡 5) ω Product := by
  letI : ChartedSpace EProduct Product := inferInstanceAs (ChartedSpace HModel Product)
  letI h : LieGroup 𝓘(ℝ, EProduct) ω Product := by
    rw [← IProduct_flat]
    exact productLieRaw
  exact S118Rechart.translated_lie_group (M := Product) euclidean5 ω

lemma twistedLie5 :
    letI : ChartedSpace E5 Twisted := twistedCharts5
    LieGroup (𝓡 5) ω Twisted := by
  letI : ChartedSpace EProduct Twisted := inferInstanceAs (ChartedSpace HModel Twisted)
  letI h : LieGroup 𝓘(ℝ, EProduct) ω Twisted := by
    rw [← IProduct_flat]
    exact twistedLieGroup
  exact S118Rechart.translated_lie_group (M := Twisted) euclidean5 ω

def sameSmooth5 :
    letI : ChartedSpace E5 Product := productCharts5
    letI : ChartedSpace E5 Twisted := twistedCharts5
    Twisted ≃ₘ^ω⟮𝓡 5, 𝓡 5⟯ Product :=
  letI : ChartedSpace E5 Product := productCharts5
  letI : ChartedSpace E5 Twisted := twistedCharts5
  Diffeomorph.refl (𝓡 5) Product ω

end

end S118GroupPair



open Function Mo420270Quaternion
open scoped Manifold ContDiff

namespace S118GroupPair

noncomputable section

lemma circle_exp_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ω Circle.exp := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hh : ContDiff ℝ ω (fun t : ℝ => Complex.exp (t * Complex.I)) :=
    Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  exact hh.contMDiff.codRestrict_sphere (fun t => (Circle.exp t).property)

lemma axis_raw_smooth (f : ℝ → Quaternion ℝ)
    (hre : ContDiff ℝ ω (fun t => (f t).re)) (hi : ContDiff ℝ ω (fun t => (f t).imI))
    (hj : ContDiff ℝ ω (fun t => (f t).imJ)) (hk : ContDiff ℝ ω (fun t => (f t).imK)) :
    ContDiff ℝ ω f := by
  let e := Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv
  have h : ContDiff ℝ ω (fun t => e (f t)) := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i
    · exact hre
    · exact hi
    · exact hj
    · exact hk
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    e.symm.contDiff.comp h

lemma axisI_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ω (fun t => qEquiv.symm (axisI t)) := by
  have h : ContDiff ℝ ω axisIValue :=
    axis_raw_smooth _ Real.contDiff_cos Real.contDiff_sin contDiff_const contDiff_const
  exact h.contMDiff.codRestrict_sphere (fun t => (qEquiv.symm (axisI t)).property)

lemma axisJ_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ω (fun t => qEquiv.symm (axisJ t)) := by
  have h : ContDiff ℝ ω axisJValue :=
    axis_raw_smooth _ Real.contDiff_cos contDiff_const Real.contDiff_sin contDiff_const
  exact h.contMDiff.codRestrict_sphere (fun t => (qEquiv.symm (axisJ t)).property)

lemma flowI_smooth : ContMDiff 𝓘(ℝ, ℝ) IProduct ω flowI :=
  (circle_exp_smooth.prodMk contMDiff_const).prodMk axisI_smooth

lemma flowJ_smooth : ContMDiff 𝓘(ℝ, ℝ) IProduct ω flowJ :=
  (contMDiff_const.prodMk circle_exp_smooth).prodMk axisJ_smooth

@[simp] lemma flowI_zero : flowI 0 = 1 := by simp [flowI, qEquiv.symm.map_one] <;> rfl
@[simp] lemma flowJ_zero : flowJ 0 = 1 := by simp [flowJ, qEquiv.symm.map_one] <;> rfl

lemma flowI_add (s t : ℝ) : flowI (s+t) = flowI s * flowI t := by
  simp [flowI, axisI_add, Circle.exp_add]
lemma flowJ_add (s t : ℝ) : flowJ (s+t) = flowJ s * flowJ t := by
  simp [flowJ, axisJ_add, Circle.exp_add]

lemma circle_exp_periodic : Periodic Circle.exp (2 * Real.pi) := by
  intro t
  have h : Circle.exp (2 * Real.pi) = 1 := by
    apply Subtype.ext
    simpa [Circle.coe_exp] using Complex.exp_two_pi_mul_I
  rw [Circle.exp_add, h, mul_one]

lemma flowI_periodic : Periodic flowI (2 * Real.pi) := by
  intro t
  have h : axisI (t + 2 * Real.pi) = axisI t := by
    apply Subtype.ext
    change axisIValue (t + 2 * Real.pi) = axisIValue t
    exact congrArg₂ (fun r i => (⟨r, i, 0, 0⟩ : Quaternion ℝ))
      (Real.cos_add_two_pi t) (Real.sin_add_two_pi t)
  unfold flowI
  rw [circle_exp_periodic t, h]

lemma flowJ_periodic : Periodic flowJ (2 * Real.pi) := by
  intro t
  have h : axisJ (t + 2 * Real.pi) = axisJ t := by
    apply Subtype.ext
    change axisJValue (t + 2 * Real.pi) = axisJValue t
    exact congrArg₂ (fun r j => (⟨r, 0, j, 0⟩ : Quaternion ℝ))
      (Real.cos_add_two_pi t) (Real.sin_add_two_pi t)
  unfold flowJ
  rw [circle_exp_periodic t, h]

end

end S118GroupPair



open ContinuousLinearMap Filter Set
open scoped RealInnerProductSpace

namespace S118Calibration

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def residual (p q : V →L[ℝ] ℝ) (u v : V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - (p.smulRight u) - (q.smulRight v)

lemma residual_apply (p q : V →L[ℝ] ℝ) (u v w : V) :
    residual p q u v w = w - p w • u - q w • v := rfl

def calibrationBilinear (p q : V →L[ℝ] ℝ) (u v : V) : V →L[ℝ] V →L[ℝ] ℝ := by
  let B : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let C : V →L[ℝ] V →L[ℝ] ℝ := B.bilinearComp (residual p q u v) (residual p q u v)
  exact (ContinuousLinearMap.mul ℝ ℝ).bilinearComp p p +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp q q + C

lemma calibrationBilinear_apply (p q : V →L[ℝ] ℝ) (u v x y : V) :
    calibrationBilinear p q u v x y =
      p x * p y + q x * q y + ⟪residual p q u v x, residual p q u v y⟫ := rfl

theorem calibration_symm (p q : V →L[ℝ] ℝ) (u v x y : V) :
    calibrationBilinear p q u v x y = calibrationBilinear p q u v y x := by
  simp only [calibrationBilinear_apply]
  rw [real_inner_comm (residual p q u v x), mul_comm (p x), mul_comm (q x)]

lemma calibration_normSq (p q : V →L[ℝ] ℝ) (u v x : V) :
    calibrationBilinear p q u v x x = (p x)^2 + (q x)^2 + ‖residual p q u v x‖^2 := by
  simp only [calibrationBilinear_apply, real_inner_self_eq_norm_sq, pow_two]

theorem calibration_pos (p q : V →L[ℝ] ℝ) (u v x : V) (hx : x ≠ 0) :
    0 < calibrationBilinear p q u v x x := by
  rw [calibration_normSq]
  by_cases hp : p x = 0
  · by_cases hq : q x = 0
    · have h : residual p q u v x = x := by simp [residual_apply, hp, hq]
      rw [h, hp, hq]
      exact add_pos_of_nonneg_of_pos (by positivity) (pow_pos (norm_pos_iff.mpr hx) _)
    · exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
  · exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)

theorem calibration_dual (p q : V →L[ℝ] ℝ) (u v : V)
    (hpu : p u = 1) (hqu : q u = 0) (hpv : p v = 0) (hqv : q v = 1) :
    (∀ x, calibrationBilinear p q u v u x = p x) ∧
    (∀ x, calibrationBilinear p q u v v x = q x) := by
  have hu : residual p q u v u = 0 := by simp [residual_apply, hpu, hqu]
  have hv : residual p q u v v = 0 := by simp [residual_apply, hpv, hqv]
  constructor
  · intro x
    simp [calibrationBilinear_apply, hu, hpu, hqu]
  · intro x
    simp [calibrationBilinear_apply, hv, hpv, hqv]

theorem calibration_bounded (p q : V →L[ℝ] ℝ) (u v : V) :
    Bornology.IsBounded {x | calibrationBilinear p q u v x x < 1} := by
  refine (Metric.isBounded_closedBall (x := (0 : V)) (r := 1 + ‖u‖ + ‖v‖)).subset ?_
  intro x hx
  have h : (p x)^2 + (q x)^2 + ‖residual p q u v x‖^2 < 1 := by
    exact (calibration_normSq p q u v x) ▸ hx
  have hp : |p x| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]
    nlinarith [sq_nonneg (q x), sq_nonneg ‖residual p q u v x‖]
  have hq : |q x| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]
    nlinarith [sq_nonneg (p x), sq_nonneg ‖residual p q u v x‖]
  have hr : ‖residual p q u v x‖ ≤ 1 := by
    nlinarith [norm_nonneg (residual p q u v x), sq_nonneg (p x), sq_nonneg (q x)]
  have he : x = residual p q u v x + p x • u + q x • v := by
    rw [residual_apply]
    abel
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖x‖ = ‖residual p q u v x + p x • u + q x • v‖ := congrArg norm he
    _ ≤ ‖residual p q u v x‖ + ‖p x • u‖ + ‖q x • v‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ 1 + ‖u‖ + ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hp' : |p x| * ‖u‖ ≤ ‖u‖ := by simpa using
        (mul_le_mul_of_nonneg_right hp (norm_nonneg u))
      have hq' : |q x| * ‖v‖ ≤ ‖v‖ := by simpa using
        (mul_le_mul_of_nonneg_right hq (norm_nonneg v))
      exact add_le_add (add_le_add hr hp') hq'

end

end S118Calibration


namespace S118Calibration

theorem angle_correction_derivative
    {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (hf0 : f t ≠ 0) (hg0 : g t ≠ 0) (hslit : f t / g t ∈ Complex.slitPlane) :
    HasDerivAt (fun s => Complex.arg (f s / g s)) (f' / f t - g' / g t).im t := by
  have hd := hf.fun_div hg hg0
  have he := hd.clog_real hslit
  have hform : ((f' * g t - f t * g') / g t ^ 2) / (f t / g t) =
      f' / f t - g' / g t := by
    field_simp [hf0, hg0]
  rw [hform] at he
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t he

end S118Calibration


namespace S118Calibration

theorem periodic_calibration
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x ≠ 0, 0 < B x x)
    (X : V) (W : ℝ → V) (a : ℝ → ℝ) (P : ℝ)
    (hP : 0 < P) (hper : Function.Periodic a P)
    (hX : B X X = 1) (hW : ∀ t, B (W t) (W t) = 1)
    (ha : ∀ t, HasDerivAt a (B X (W t) - 1) t) :
    ∀ t, W t = X := by
  have hn (t : ℝ) : 0 ≤ B (W t - X) (W t - X) := by
    by_cases h : W t - X = 0
    · simp [h]
    · exact (hp _ h).le
  have hnorm (t : ℝ) : B (W t - X) (W t - X) = 2 - 2 * B X (W t) := by
    simp only [map_sub, ContinuousLinearMap.sub_apply, hX, hW]
    rw [hs (W t) X]
    ring
  have hm := antitone_of_deriv_nonpos (fun t => (ha t).differentiableAt) (fun t => by
    rw [(ha t).deriv]
    linarith [hn t, hnorm t])
  intro t
  let l := t - P / 2
  have hl : l < t := by dsimp [l]; linarith
  have hr : t < l + P := by dsimp [l]; linarith
  have he : a =ᶠ[nhds t] (fun _ => a l) := by
    filter_upwards [Ioo_mem_nhds hl hr] with s h
    have hu := hm h.1.le
    have hd := hm h.2.le
    rw [hper] at hd
    exact le_antisymm hu hd
  have hz : deriv a t = 0 := by
    rw [EventuallyEq.deriv_eq he, deriv_const]
  by_contra ht
  have hg := hp (W t - X) (sub_ne_zero.mpr ht)
  rw [(ha t).deriv] at hz
  linarith [hnorm t]

end S118Calibration



open Bundle Set Function
open scoped Manifold ContDiff

namespace S118FlowRigidity

variable {E H G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [T2Space G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] [BoundarylessManifold I G]

lemma commute_of_preserves_flow {X : (x : G) → TangentSpace I x} {γ : ℝ → G}
    (hγ0 : γ 0 = 1)
    (hX : ContMDiff I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I G)))
    (hγ : ∀ x : G, IsMIntegralCurve (fun t => x * γ t) X)
    (f : G ≃ₘ⟮I, I⟯ G)
    (hf : ∀ x, mfderiv I I f x (X x) = X (f x)) :
    ∀ x t, f (x * γ t) = f x * γ t := by
  intro x t
  have hpush : IsMIntegralCurve (fun s => f (x * γ s)) X := by
    intro s
    have hh := ((f.mdifferentiable (by simp) (x * γ s)).hasMFDerivAt).comp s (hγ x s)
    have hcomp :
        (mfderiv I I f (x * γ s)).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (X (x * γ s))) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (X (f (x * γ s))) := by
      ext r
      simp [hf]
    change HasMFDerivAt 𝓘(ℝ, ℝ) I (fun r => f (x * γ r)) s
      ((mfderiv I I f (x * γ s)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (x * γ s)))) at hh
    exact hcomp ▸ hh
  have eq0 : (fun s => f (x * γ s)) 0 = (fun s => f x * γ s) 0 := by simp [hγ0]
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hX hpush (hγ (f x)) eq0) t

theorem left_of_preserves_generating_flows {X Y : (x : G) → TangentSpace I x}
    {γ δ : ℝ → G}
    (hγ0 : γ 0 = 1) (hδ0 : δ 0 = 1)
    (hX : ContMDiff I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I G)))
    (hY : ContMDiff I I.tangent 1 (fun x => (⟨x, Y x⟩ : TangentBundle I G)))
    (hγ : ∀ x : G, IsMIntegralCurve (fun t => x * γ t) X)
    (hδ : ∀ x : G, IsMIntegralCurve (fun t => x * δ t) Y)
    (hgen : Subgroup.closure (range γ ∪ range δ) = ⊤)
    (f : G ≃ₘ⟮I, I⟯ G)
    (hfX : ∀ x, mfderiv I I f x (X x) = X (f x))
    (hfY : ∀ x, mfderiv I I f x (Y x) = Y (f x)) :
    ∀ x, f x = f 1 * x := by
  have hcommI := commute_of_preserves_flow hγ0 hX hγ f hfX
  have hcommJ := commute_of_preserves_flow hδ0 hY hδ f hfY
  let S : Subgroup G := {
    carrier := {g | ∀ x, f (x * g) = f x * g}
    one_mem' := by
      change ∀ x : G, f (x * 1) = f x * 1
      simp
    mul_mem' := by
      intro a b ha hb
      change ∀ x : G, f (x * (a * b)) = f x * (a * b)
      intro x
      change ∀ x, f (x * a) = f x * a at ha
      change ∀ x, f (x * b) = f x * b at hb
      rw [← mul_assoc, hb, ha, mul_assoc]
    inv_mem' := by
      intro a ha
      change ∀ x : G, f (x * a⁻¹) = f x * a⁻¹
      intro x
      change ∀ x, f (x * a) = f x * a at ha
      have hh := ha (x * a⁻¹)
      rw [mul_assoc, inv_mul_cancel, mul_one] at hh
      rw [hh, mul_assoc, mul_inv_cancel, mul_one] }
  have hs : range γ ∪ range δ ⊆ S := by
    rintro a (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact fun x => hcommI x t
    · exact fun x => hcommJ x t
  have hle : Subgroup.closure (range γ ∪ range δ) ≤ S := (Subgroup.closure_le (k := range γ ∪ range δ) (K := S)).2 hs
  intro x
  have hh : x ∈ S := hle (hgen ▸ Subgroup.mem_top x)
  have hx : ∀ y, f (y * x) = f y * x := hh
  simpa only [one_mul] using hx 1

end S118FlowRigidity



open Function Bundle
open scoped Manifold ContDiff

namespace S118InvariantFlow

variable {E H G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

theorem invariant_flow (γ : ℝ → G) (h0 : γ 0 = 1)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (x : G) :
    IsMIntegralCurve (fun t => x * γ t)
      (mulInvariantVectorField (I := I) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)) := by
  intro t
  let c : ℝ → G := fun r => x * γ r
  let s : ℝ → ℝ := fun r => t + r
  let l : G → G := fun g => (x * γ t) * g
  have hc : MDifferentiable 𝓘(ℝ, ℝ) I c :=
    (contMDiff_mul_left.comp hγ).mdifferentiable (by simp)
  have hl_smooth : ContMDiff I I ∞ l := contMDiff_mul_left
  have hl : MDifferentiable I I l := hl_smooth.mdifferentiable (by simp)
  have hd : HasDerivAt s 1 0 := by
    exact (hasDerivAt_id (0 : ℝ)).const_add t
  have hds : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s 0 :=
    hd.differentiableAt.mdifferentiableAt
  have hseq : c ∘ s = l ∘ γ := by
    funext r
    simp [c, s, l, hadd, mul_assoc]
  have hcl := mfderiv_comp 0 (hc (s 0)) hds
  have hcr := mfderiv_comp 0 (hl (γ 0)) (hγ.mdifferentiable (by simp) 0)
  rw [hseq] at hcl
  have hre := DFunLike.congr_fun (hcl.symm.trans hcr) (1 : ℝ)
  have hds1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s 0 1 = 1 := by
    rw [mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv).trans hd.deriv
  have hzero : s 0 = t := add_zero t
  have hre' :
      (mfderiv 𝓘(ℝ, ℝ) I c (s 0) : ℝ →L[ℝ] E)
        ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s 0 : ℝ →L[ℝ] ℝ) 1) =
      (mfderiv I I l (γ 0) : E →L[ℝ] E) ((mfderiv 𝓘(ℝ, ℝ) I γ 0 : ℝ →L[ℝ] E) 1) := hre
  let d : ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s 0 1
  let v : E := mfderiv 𝓘(ℝ, ℝ) I γ 0 1
  let dc (r : ℝ) : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I c r
  let dl (z : G) : E →L[ℝ] E := mfderiv I I l z
  have he₁ : dc t 1 = dc t d := congrArg (dc t) hds1.symm
  have he₂ : dc t d = dc (s 0) d := congrArg (fun r => dc r d) hzero.symm
  have he₃ : dl (γ 0) v = dl 1 v := congrArg (fun z => dl z v) h0
  have hrec : dc (s 0) d = dl (γ 0) v := hre'
  have hex : dc t 1 = dl 1 v := he₁.trans (he₂.trans (hrec.trans he₃))
  have hderiv : HasMFDerivAt 𝓘(ℝ, ℝ) I c t (mfderiv 𝓘(ℝ, ℝ) I c t) :=
    (hc t).hasMFDerivAt
  let a : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight (dl 1 v)
  have hmap : a = dc t := by
    apply ContinuousLinearMap.ext
    intro r
    change r • (dl 1 v) = dc t r
    calc
      _ = r • dc t 1 := congrArg (fun z : E => r • z) hex.symm
      _ = dc t (r • (1 : ℝ)) := ((dc t).map_smul r (1 : ℝ)).symm
      _ = dc t r := congrArg (dc t) (mul_one r)
  have hh : HasMFDerivAt 𝓘(ℝ, ℝ) I c t (dc t) := hderiv
  have ha : HasMFDerivAt 𝓘(ℝ, ℝ) I c t a := hmap.symm ▸ hh
  exact ha

end S118InvariantFlow



open Function Bundle Filter Set
open scoped Manifold ContDiff

namespace S118MetricFrame

variable {E H G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

noncomputable def leftFrame (x : G) : TangentSpace I x →L[ℝ] TangentSpace I (1 : G) :=
  mfderiv I I (fun y : G => x⁻¹ * y) x

theorem smooth_leftFrame_in_coordinates (x₀ : G) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates I I id (fun _ : G => (1 : G)) (leftFrame (I := I)) x₀) x₀ := by
  let f : G → G → G := fun x y => x⁻¹ * y
  have hf : ContMDiff (I.prod I) I ∞ (Function.uncurry f) :=
    contMDiff_fst.inv.mul contMDiff_snd
  have h := ContMDiffAt.mfderiv f (id : G → G) (hf.contMDiffAt (x := (x₀, x₀)))
    (contMDiffAt_id (n := ∞) (x := x₀)) (by simp)
  have he : (fun x => f x (id x)) = (fun _ : G => (1 : G)) := by
    funext x
    simp [f]
  rw [he] at h
  exact h

end S118MetricFrame


namespace S118MetricFrame

open ContinuousLinearMap

variable {E H G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

lemma reverse_leftFrame (x : G) :
    (mfderiv I I (fun y : G => x * y) 1 : E →L[ℝ] E).comp
      (leftFrame (I := I) x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
  let f : G → G := fun y => x * y
  let g : G → G := fun y => x⁻¹ * y
  have hf : ContMDiff I I ∞ f := contMDiff_mul_left
  have hg : ContMDiff I I ∞ g := contMDiff_mul_left
  have hcomp := mfderiv_comp x (hf.mdifferentiable (by simp) (g x))
    (hg.mdifferentiable (by simp) x)
  have he : f ∘ g = (id : G → G) := by
    funext y
    simp [f, g]
  have hid : (mfderiv I I (id : G → G) x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
    mfderiv_id
  have hg1 : g x = 1 := inv_mul_cancel _
  have h' : (mfderiv I I (f ∘ g) x : E →L[ℝ] E) =
      (mfderiv I I f (g x) : E →L[ℝ] E).comp (mfderiv I I g x : E →L[ℝ] E) := hcomp
  rw [he, hid, hg1] at h'
  exact h'.symm

lemma leftFrame_apply_in_coordinates (x₀ : G) :
    inTangentCoordinates I I id (fun _ : G => (1 : G)) (leftFrame (I := I)) x₀ =
      (fun x => (leftFrame (I := I) x : E →L[ℝ] E).comp
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x)) := by
  funext x
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, id_eq]
  apply ContinuousLinearMap.ext
  intro v
  let w : E := (leftFrame (I := I) x : E →L[ℝ] E)
    ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v)
  change (trivializationAt E (TangentSpace I) (1 : G)).continuousLinearMapAt ℝ 1 w = w
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (mem_baseSet_trivializationAt
    E (TangentSpace I) (1 : G)), TangentBundle.trivializationAt_apply]
  change tangentCoordChange I (1 : G) 1 1 w = w
  exact tangentCoordChange_self (mem_extChartAt_source (I := I) (1 : G))

noncomputable def leftMetricForm (B : E →L[ℝ] E →L[ℝ] ℝ) (x : G) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := by
  let A : E →L[ℝ] E := leftFrame (I := I) x
  let C : E →L[ℝ] E →L[ℝ] ℝ := B.bilinearComp A A
  exact C

theorem smooth_leftMetric (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : G => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun b => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ) x
        (leftMetricForm (I := I) B x)) := by
  intro x₀
  rw [contMDiffAt_section]
  let A := inTangentCoordinates I I id (fun _ : G => (1 : G)) (leftFrame (I := I)) x₀
  have hA := smooth_leftFrame_in_coordinates (I := I) x₀
  have hB : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (fun _ : G => B) x₀ :=
    contMDiffAt_const
  have hc : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun x => B.bilinearComp (A x) (A x)) x₀ :=
    (hA.clm_precomp (F₃ := ℝ)).clm_comp (hB.clm_comp hA)
  refine hc.congr_of_eventuallyEq ?_
  have hU := (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) x₀)
  filter_upwards [hU] with x hx
  rw [hom_trivializationAt_apply]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [inCoordinates_apply_eq₂ hx hx (by simp)]
  simp only [A, leftMetricForm, leftFrame_apply_in_coordinates,
    Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization, LinearMap.id_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply]
  let e := trivializationAt E (TangentSpace I) x₀
  let L : E →L[ℝ] E := leftFrame (I := I) x
  have hv := e.symmL_apply (R := ℝ) hx v
  have hw := e.symmL_apply (R := ℝ) hx w
  exact congrArg₂ (fun a b : E => B (L a) (L b)) hv.symm hw.symm

noncomputable def leftMetric (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ x y, B x y = B y x) (hp : ∀ x ≠ 0, 0 < B x x)
    (hb : Bornology.IsBounded {x | B x x < 1}) :
    Bundle.ContMDiffRiemannianMetric I ∞ E (TangentSpace I : G → Type _) where
  inner := leftMetricForm (I := I) B
  symm x v w := hs _ _
  pos x v hv := by
    apply hp
    intro he
    let r : E →L[ℝ] E := mfderiv I I (fun y : G => x * y) 1
    let a : E →L[ℝ] E := leftFrame (I := I) x
    have hh : r (a v) = v := DFunLike.congr_fun (reverse_leftFrame (I := I) x) v
    have he' : a v = 0 := he
    exact hv (hh.symm.trans ((congrArg r he').trans r.map_zero))
  isVonNBounded x := by
    let r : E →L[ℝ] TangentSpace I x := mfderiv I I (fun y : G => x * y) 1
    have h := (NormedSpace.isVonNBounded_iff ℝ).2 hb
    refine Bornology.IsVonNBounded.subset ?_ (h.image r)
    intro v hv
    refine ⟨leftFrame (I := I) x v, hv, ?_⟩
    exact DFunLike.congr_fun (reverse_leftFrame (I := I) x) v
  contMDiff := smooth_leftMetric B

end S118MetricFrame



open Set

namespace S118AngleSlit

def nearDiagonal {G : Type*} (p q : G → Circle) : Set (G × G) :=
  {z | ((p z.2 : ℂ) / (p z.1 : ℂ)) ∈ Complex.slitPlane ∧
       ((q z.2 : ℂ) / (q z.1 : ℂ)) ∈ Complex.slitPlane}

theorem nearDiagonal_open {G : Type*} [TopologicalSpace G] (p q : G → Circle)
    (hp : Continuous p) (hq : Continuous q) : IsOpen (nearDiagonal p q) := by
  let a : G × G → ℂ := fun z => (p z.2 : ℂ) / (p z.1 : ℂ)
  let b : G × G → ℂ := fun z => (q z.2 : ℂ) / (q z.1 : ℂ)
  have hc : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
  have ha : Continuous a :=
    (hc.comp (hp.comp continuous_snd)).div (hc.comp (hp.comp continuous_fst))
      (fun z => Circle.coe_ne_zero (p z.1))
  have hb : Continuous b :=
    (hc.comp (hq.comp continuous_snd)).div (hc.comp (hq.comp continuous_fst))
      (fun z => Circle.coe_ne_zero (q z.1))
  exact (Complex.isOpen_slitPlane.preimage ha).inter (Complex.isOpen_slitPlane.preimage hb)

theorem diagonal_mem {G : Type*} (p q : G → Circle) (x : G) : (x, x) ∈ nearDiagonal p q := by
  have h : (1 : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    exact .inl (by simp)
  exact ⟨by simpa only [div_self (Circle.coe_ne_zero (p x))] using h,
    by simpa only [div_self (Circle.coe_ne_zero (q x))] using h⟩

end S118AngleSlit



open Function Bundle Set
open scoped Manifold ContDiff

namespace S118CalibratedRigidity

variable {E H G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [T2Space G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] [BoundarylessManifold I G]

variable (B : E →L[ℝ] E →L[ℝ] ℝ)
  (A : (x : G) → TangentSpace I x →L[ℝ] E)
  (f : G ≃ₘ⟮I, I⟯ G)

def PreservesForm : Prop :=
  ∀ (x : G) (v : TangentSpace I x),
    B (A (f x) (mfderiv I I f x v)) (A (f x) (mfderiv I I f x v)) = B (A x v) (A x v)

def HasAngularRates (X : (x : G) → TangentSpace I x) (γ : ℝ → G) (u : E) : Prop :=
  ∀ x : G, ∃ a : ℝ → ℝ, Periodic a (2 * Real.pi) ∧
    ∀ t : ℝ,
      HasDerivAt a (B u (A (f (x * γ t)) (mfderiv I I f (x * γ t) (X (x * γ t)))) - 1) t

theorem preserves_field {X : (x : G) → TangentSpace I x} {γ : ℝ → G} {u : E}
    (hs : ∀ x y, B x y = B y x) (hp : ∀ x ≠ 0, 0 < B x x)
    (hA : ∀ x, Injective (A x))
    (hf : PreservesForm B A f) (h0 : γ 0 = 1)
    (hu : B u u = 1) (hX : ∀ x, A x (X x) = u) (hArg : HasAngularRates B A f X γ u) :
    ∀ x, mfderiv I I f x (X x) = X (f x) := by
  intro x
  obtain ⟨a, hper, hder⟩ := hArg x
  let W (t : ℝ) : E := A (f (x * γ t)) (mfderiv I I f (x * γ t) (X (x * γ t)))
  have hW (t : ℝ) : B (W t) (W t) = 1 := by
    change B (A (f (x * γ t)) (mfderiv I I f (x * γ t) (X (x * γ t))))
      (A (f (x * γ t)) (mfderiv I I f (x * γ t) (X (x * γ t)))) = 1
    rw [hf, hX, hu]
  have hP : 0 < 2 * Real.pi := by positivity
  have he := S118Calibration.periodic_calibration B hs hp u W a _ hP hper hu hW hder 0
  have hx0 : x * γ 0 = x := by rw [h0, mul_one]
  have he' : (fun y : G => A (f y) (mfderiv I I f y (X y))) (x * γ 0) = u := he
  rw [hx0] at he'
  apply hA (f x)
  exact he'.trans (hX (f x)).symm

theorem rigid
    {X Y : (x : G) → TangentSpace I x} {γ δ : ℝ → G} {u v : E}
    (hs : ∀ x y, B x y = B y x) (hp : ∀ x ≠ 0, 0 < B x x)
    (hA : ∀ x, Injective (A x)) (hf : PreservesForm B A f)
    (hγ0 : γ 0 = 1) (hδ0 : δ 0 = 1)
    (hu : B u u = 1) (hv : B v v = 1)
    (hAX : ∀ x, A x (X x) = u) (hAY : ∀ x, A x (Y x) = v)
    (hX : ContMDiff I I.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I G)))
    (hY : ContMDiff I I.tangent 1 (fun x => (⟨x, Y x⟩ : TangentBundle I G)))
    (hγ : ∀ x : G, IsMIntegralCurve (fun t => x * γ t) X)
    (hδ : ∀ x : G, IsMIntegralCurve (fun t => x * δ t) Y)
    (hgen : Subgroup.closure (range γ ∪ range δ) = ⊤)
    (hArgI : HasAngularRates B A f X γ u) (hArgJ : HasAngularRates B A f Y δ v) :
    ∀ x, f x = f 1 * x :=
  S118FlowRigidity.left_of_preserves_generating_flows hγ0 hδ0 hX hY hγ hδ hgen f
    (preserves_field B A f hs hp hA hf hγ0 hu hAX hArgI)
    (preserves_field B A f hs hp hA hf hδ0 hv hAY hArgJ)

end S118CalibratedRigidity



open Function Bundle Set ContinuousLinearMap
open scoped Manifold ContDiff

namespace S118AngularRates

variable {E H G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

noncomputable def complexScalar (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.mul ℂ ℂ) z).restrictScalars ℝ

@[simp] lemma complexScalar_apply (z w : ℂ) : complexScalar z w = z * w := rfl

noncomputable def dComplex (φ : G → ℂ) (x : G) : E →L[ℝ] ℂ :=
  mfderiv I 𝓘(ℝ, ℂ) φ x

noncomputable def angular (φ : G → ℂ) (x : G) : E →L[ℝ] ℝ :=
  Complex.imCLM.comp ((complexScalar (φ x)⁻¹).comp (dComplex (I := I) φ x))

lemma angular_apply (φ : G → ℂ) (x : G) (v : E) :
    angular (I := I) φ x v = (dComplex (I := I) φ x v / φ x).im := by
  change ((φ x)⁻¹ * dComplex (I := I) φ x v).im = _
  rw [div_eq_mul_inv, mul_comm]

lemma angular_left_frame (χ : G →* Circle) (φ : G → ℂ)
    (hφ : ∀ x, φ x = (χ x : ℂ))
    (hs : MDifferentiable I 𝓘(ℝ, ℂ) φ) (x : G) (v : E) :
    angular (I := I) φ x v =
      angular (I := I) φ 1 (S118MetricFrame.leftFrame (I := I) x v) := by
  let l : G → G := fun y => x⁻¹ * y
  let c := complexScalar (φ x)⁻¹
  have hl : ContMDiff I I ∞ l := contMDiff_mul_left
  have hx1 : l x = 1 := inv_mul_cancel _
  have hφ1 : φ 1 = 1 := by rw [hφ, map_one, Circle.coe_one]
  have he : φ ∘ l = c ∘ φ := by
    funext y
    change φ (x⁻¹ * y) = (φ x)⁻¹ * φ y
    simp only [hφ, map_mul, map_inv, Circle.coe_mul, Circle.coe_inv]
  let r (z : G) := dComplex (I := I) φ z
  let a : E →L[ℝ] E := S118MetricFrame.leftFrame (I := I) x
  have h1 : dComplex (I := I) (φ ∘ l) x = (r (l x)).comp a :=
    mfderiv_comp _ (hs (l x)) (hl.mdifferentiable (by simp) x)
  have hc : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c := c.differentiable.mdifferentiable
  have hcc : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (φ x) = c := by
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  have h21 : dComplex (I := I) (c ∘ φ) x =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (φ x) : ℂ →L[ℝ] ℂ).comp (r x) :=
    mfderiv_comp _ (hc (φ x)) (hs x)
  have h2 : dComplex (I := I) (c ∘ φ) x = c.comp (r x) :=
    h21.trans (congrArg (fun b : ℂ →L[ℝ] ℂ => b.comp (r x)) hcc)
  have h3 := h2.symm.trans ((congrArg (fun g => dComplex (I := I) g x) he).symm.trans h1)
  have h4 : (r (l x)).comp a = (r 1).comp a := congrArg (fun z => (r z).comp a) hx1
  have h := DFunLike.congr_fun (h3.trans h4) v
  have hm : (φ x)⁻¹ * dComplex (I := I) φ x v =
      dComplex (I := I) φ 1 (S118MetricFrame.leftFrame (I := I) x v) := h
  change ((φ x)⁻¹ * dComplex (I := I) φ x v).im =
    ((φ 1)⁻¹ * dComplex (I := I) φ 1 (S118MetricFrame.leftFrame (I := I) x v)).im
  rw [hφ1, inv_one, one_mul, hm]

lemma complex_rate_of_curve (φ : G → ℂ) (hφ : MDifferentiable I 𝓘(ℝ, ℂ) φ)
    {c : ℝ → G} {t : ℝ} {w : TangentSpace I (c t)}
    (hc : HasMFDerivAt 𝓘(ℝ, ℝ) I c t ((1 : ℝ →L[ℝ] ℝ).smulRight w)) :
    HasDerivAt (fun s => φ (c s)) (dComplex (I := I) φ (c t) w) t := by
  have h := (hφ (c t)).hasMFDerivAt.comp t hc
  let L : ℝ →L[ℝ] ℂ := (dComplex (I := I) φ (c t)).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight (w : E))
  have h' : HasFDerivAt (fun s : ℝ => φ (c s)) L t := hasMFDerivAt_iff_hasFDerivAt.mp h
  have hd : HasDerivAt (fun s : ℝ => φ (c s)) (L 1) t := h'.hasDerivAt
  let v : E := w
  have hh : L 1 = dComplex (I := I) φ (c t) v := by
    change dComplex (I := I) φ (c t) ((1 : ℝ) • v) = dComplex (I := I) φ (c t) v
    exact congrArg (dComplex (I := I) φ (c t)) (one_smul ℝ v)
  exact hh ▸ hd

end S118AngularRates


namespace S118AngularRates

variable {E H G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] [T2Space G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] [BoundarylessManifold I G]

theorem calibrated_angle_rates
    (B : E →L[ℝ] E →L[ℝ] ℝ) (f : G ≃ₘ⟮I, I⟯ G)
    (u : E) (X : (x : G) → TangentSpace I x) (γ : ℝ → G)
    (χ : G →* Circle) (φ : G → ℂ) (hφ : ∀ x, φ x = (χ x : ℂ))
    (hφs : MDifferentiable I 𝓘(ℝ, ℂ) φ)
    (hB : B u = angular (I := I) φ 1) (hu : B u u = 1)
    (hX : ∀ x, S118MetricFrame.leftFrame (I := I) x (X x) = u)
    (hγ : ∀ x : G, IsMIntegralCurve (fun t => x * γ t) X) (hper : Periodic γ (2 * Real.pi))
    (hslit : ∀ x, φ (f x) / φ x ∈ Complex.slitPlane) :
    S118CalibratedRigidity.HasAngularRates B (S118MetricFrame.leftFrame (I := I)) f X γ u := by
  intro x
  let c : ℝ → G := fun t => x * γ t
  let a : ℝ → ℝ := fun t => Complex.arg (φ (f (c t)) / φ (c t))
  refine ⟨a, ?_, ?_⟩
  · intro t
    change Complex.arg (φ (f (x * γ (t + 2 * Real.pi))) /
      φ (x * γ (t + 2 * Real.pi))) = _
    rw [hper t]
  · intro t
    let W : TangentSpace I (f (c t)) := mfderiv I I f (c t) (X (c t))
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ) I c t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (c t))) :=
      hγ x t
    have hh := ((f.mdifferentiable (by simp) (c t)).hasMFDerivAt).comp t hc
    have hcomp :
        (mfderiv I I f (c t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X (c t))) =
          (1 : ℝ →L[ℝ] ℝ).smulRight W := by
      ext
      simp [W]
    have hfc : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => f (c s)) t ((1 : ℝ →L[ℝ] ℝ).smulRight W) :=
      hcomp ▸ hh
    have hg := complex_rate_of_curve φ hφs hc
    have hf := complex_rate_of_curve φ hφs hfc
    have hz (y : G) : φ y ≠ 0 := by
      rw [hφ]
      exact Circle.coe_ne_zero _
    have ha := S118Calibration.angle_correction_derivative hf hg (hz _) (hz _) (hslit (c t))
    have hq₁ : ((dComplex (I := I) φ (f (c t))) W / φ (f (c t))).im =
        B u (S118MetricFrame.leftFrame (I := I) (f (c t)) W) := by
      have h := angular_left_frame χ φ hφ hφs (f (c t)) (W : E)
      exact (angular_apply (I := I) φ (f (c t)) (W : E)).symm.trans
        (h.trans (DFunLike.congr_fun hB (S118MetricFrame.leftFrame (I := I) (f (c t)) W)).symm)
    have hq₂ : ((dComplex (I := I) φ (c t)) (X (c t)) / φ (c t)).im = 1 := by
      have h := angular_left_frame χ φ hφ hφs (c t) (X (c t) : E)
      have hd := DFunLike.congr_fun hB (S118MetricFrame.leftFrame (I := I) (c t) (X (c t)))
      have ht := congrArg (B u) (hX (c t))
      exact (angular_apply (I := I) φ (c t) (X (c t) : E)).symm.trans
        (h.trans (hd.symm.trans (ht.trans hu)))
    have hsum : ((dComplex (I := I) φ (f (c t))) W / φ (f (c t)) -
        (dComplex (I := I) φ (c t)) (X (c t)) / φ (c t)).im =
        B u (S118MetricFrame.leftFrame (I := I) (f (c t)) W) - 1 := by
      rw [Complex.sub_im]
      exact congrArg₂ (fun x y : ℝ => x - y) hq₁ hq₂
    have ha' : HasDerivAt a (B u (S118MetricFrame.leftFrame (I := I) (f (c t)) W) - 1) t :=
      hsum ▸ ha
    exact ha'

end S118AngularRates



open Function Bundle Set ContinuousLinearMap OMA.S_mo_420270
open S118MetricFrame S118Calibration S118AngularRates
open scoped Manifold ContDiff

namespace S118GroupPair

noncomputable section

local instance : ChartedSpace EProduct Product := inferInstanceAs (ChartedSpace HModel Product)
local instance : ChartedSpace E5 Product := productCharts5
local instance : LieGroup (𝓡 5) ω Product := productLie5
local instance : ChartedSpace E5 Twisted := twistedCharts5
local instance : LieGroup (𝓡 5) ω Twisted := twistedLie5

def productRechart : Product ≃ₘ^ω⟮𝓘(ℝ, EProduct), 𝓡 5⟯ Product :=
  S118Rechart.translated_diffeo euclidean5 ω

lemma flowI5 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 5) ∞ flowI :=
  (productRechart.contMDiff.comp (IProduct_flat ▸ flowI_smooth)).of_le le_top

lemma flowJ5 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 5) ∞ flowJ :=
  (productRechart.contMDiff.comp (IProduct_flat ▸ flowJ_smooth)).of_le le_top

def projI : Product →* Circle :=
  { toFun := fun x => x.1.1, map_one' := rfl, map_mul' := fun _ _ => rfl }

def projJ : Product →* Circle :=
  { toFun := fun x => x.1.2, map_one' := rfl, map_mul' := fun _ _ => rfl }

def phiI (x : Product) : ℂ := projI x
def phiJ (x : Product) : ℂ := projJ x

lemma projI_smooth : ContMDiff (𝓡 5) (𝓡 1) ∞ projI := by
  have h : ContMDiff IProduct (𝓡 1) ω (fun x : Product => x.1.1) :=
    (contMDiff_fst : ContMDiff IProduct ((𝓡 1).prod (𝓡 1)) ω
      (Prod.fst : Product → Torus)).fst
  exact ((IProduct_flat ▸ h).comp productRechart.symm.contMDiff).of_le le_top

lemma projJ_smooth : ContMDiff (𝓡 5) (𝓡 1) ∞ projJ := by
  have h : ContMDiff IProduct (𝓡 1) ω (fun x : Product => x.1.2) :=
    (contMDiff_fst : ContMDiff IProduct ((𝓡 1).prod (𝓡 1)) ω
      (Prod.fst : Product → Torus)).snd
  exact ((IProduct_flat ▸ h).comp productRechart.symm.contMDiff).of_le le_top

lemma phiI_diff : MDifferentiable (𝓡 5) 𝓘(ℝ, ℂ) phiI := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact (contMDiff_coe_sphere.comp projI_smooth).mdifferentiable (by simp)

lemma phiJ_diff : MDifferentiable (𝓡 5) 𝓘(ℝ, ℂ) phiJ := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact (contMDiff_coe_sphere.comp projJ_smooth).mdifferentiable (by simp)

def uI : E5 := mfderiv 𝓘(ℝ, ℝ) (𝓡 5) flowI 0 1
def uJ : E5 := mfderiv 𝓘(ℝ, ℝ) (𝓡 5) flowJ 0 1

def X (x : Product) : TangentSpace (𝓡 5) x := mulInvariantVectorField (I := 𝓡 5) uI x
def Y (x : Product) : TangentSpace (𝓡 5) x := mulInvariantVectorField (I := 𝓡 5) uJ x

lemma X_smooth : ContMDiff (𝓡 5) (𝓡 5).tangent 1
    (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 5) Product)) := by
  exact (contMDiff_mulInvariantVectorField (I := 𝓡 5) (G := Product) uI).of_le
    (by simp)

lemma Y_smooth : ContMDiff (𝓡 5) (𝓡 5).tangent 1
    (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 5) Product)) := by
  exact (contMDiff_mulInvariantVectorField (I := 𝓡 5) (G := Product) uJ).of_le
    (by simp)

lemma X_curve (x : Product) : IsMIntegralCurve (fun t => x * flowI t) X :=
  S118InvariantFlow.invariant_flow flowI flowI_zero flowI_add flowI5 x

lemma Y_curve (x : Product) : IsMIntegralCurve (fun t => x * flowJ t) Y :=
  S118InvariantFlow.invariant_flow flowJ flowJ_zero flowJ_add flowJ5 x

lemma frame_invariant (x : Product) (u : E5) :
    leftFrame (I := 𝓡 5) x (mulInvariantVectorField (I := 𝓡 5) u x) = u := by
  let f : Product → Product := fun y => x * y
  let g : Product → Product := fun y => x⁻¹ * y
  have hm : ContMDiff ((𝓡 5).prod (𝓡 5)) (𝓡 5) ω (fun p : Product × Product => p.1 * p.2) :=
    productLie5.contMDiff_mul
  have hi : ContMDiff (𝓡 5) (𝓡 5) ω (id : Product → Product) := contMDiff_id
  have hf : ContMDiff (𝓡 5) (𝓡 5) ∞ f :=
    (hm.comp ((contMDiff_const (c := x)).prodMk hi)).of_le le_top
  have hg : ContMDiff (𝓡 5) (𝓡 5) ∞ g :=
    (hm.comp ((contMDiff_const (c := x⁻¹)).prodMk hi)).of_le le_top
  have h := mfderiv_comp 1 (hg.mdifferentiable (by simp) (f 1))
    (hf.mdifferentiable (by simp) 1)
  have he : g ∘ f = id := funext (fun y => inv_mul_cancel_left x y)
  let d (z : Product) : E5 →L[ℝ] E5 := mfderiv (𝓡 5) (𝓡 5) g z
  let df : E5 →L[ℝ] E5 := mfderiv (𝓡 5) (𝓡 5) f 1
  have h₁ : (mfderiv (𝓡 5) (𝓡 5) (g ∘ f) 1 : E5 →L[ℝ] E5) = (d (f 1)).comp df := h
  have hid : (mfderiv (𝓡 5) (𝓡 5) (id : Product → Product) 1 : E5 →L[ℝ] E5) =
      ContinuousLinearMap.id ℝ E5 := mfderiv_id
  rw [he, hid] at h₁
  have h₂ : (d (f 1)).comp df = (d x).comp df := congrArg (fun z => (d z).comp df) (mul_one x)
  exact DFunLike.congr_fun (h₁.trans h₂).symm u

def p : E5 →L[ℝ] ℝ := angular (I := 𝓡 5) phiI 1
def q : E5 →L[ℝ] ℝ := angular (I := 𝓡 5) phiJ 1

lemma curveAtZero {γ : ℝ → Product} (h0 : γ 0 = 1)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 5) ∞ γ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 5) γ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ, ℝ) (𝓡 5) γ 0 1)) := by
  let d : ℝ →L[ℝ] E5 := mfderiv 𝓘(ℝ, ℝ) (𝓡 5) γ 0
  let a : ℝ →L[ℝ] E5 := (1 : ℝ →L[ℝ] ℝ).smulRight (d 1)
  have h : a = d := by
    apply ContinuousLinearMap.ext
    intro t
    change t • (d 1) = d t
    exact ((d.map_smul t (1 : ℝ)).symm).trans (congrArg d (mul_one t))
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 5) γ 0 d :=
    (hγ.mdifferentiable (by simp) 0).hasMFDerivAt
  have ha : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 5) γ 0 a := h.symm ▸ hd
  exact ha

lemma exp_rate : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) Complex.I 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
  simpa only [Circle.coe_exp, id_eq, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    using h

lemma pairing_at_zero (φ : Product → ℂ) (hφ : MDifferentiable (𝓡 5) 𝓘(ℝ, ℂ) φ)
    (h₁ : φ 1 = 1) (γ : ℝ → Product) (h0 : γ 0 = 1)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 5) ∞ γ)
    (z : ℂ) (hz : HasDerivAt (fun t => φ (γ t)) z 0) :
    angular (I := 𝓡 5) φ 1 (mfderiv 𝓘(ℝ, ℝ) (𝓡 5) γ 0 1) = z.im := by
  let u : E5 := mfderiv 𝓘(ℝ, ℝ) (𝓡 5) γ 0 1
  have h := complex_rate_of_curve φ hφ (curveAtZero h0 hγ)
  have he : dComplex (I := 𝓡 5) φ (γ 0) u = z := h.unique hz
  have hrate : dComplex (I := 𝓡 5) φ 1 u = z :=
    (congrArg (fun x => dComplex (I := 𝓡 5) φ x u) h0).symm.trans he
  change angular (I := 𝓡 5) φ 1 u = z.im
  rw [angular_apply, h₁, div_one]
  exact congrArg Complex.im hrate

lemma p_uI : p uI = 1 :=
  pairing_at_zero phiI phiI_diff rfl flowI flowI_zero flowI5 Complex.I exp_rate
lemma p_uJ : p uJ = 0 :=
  pairing_at_zero phiI phiI_diff rfl flowJ flowJ_zero flowJ5 0 (hasDerivAt_const _ _)
lemma q_uI : q uI = 0 :=
  pairing_at_zero phiJ phiJ_diff rfl flowI flowI_zero flowI5 0 (hasDerivAt_const _ _)
lemma q_uJ : q uJ = 1 :=
  pairing_at_zero phiJ phiJ_diff rfl flowJ flowJ_zero flowJ5 Complex.I exp_rate

end

end S118GroupPair


-- Obstruction reduction and translation-frame identity from factory attempt 35e54a0330d2443b95aba9eb429b0f00.


open scoped Manifold ContDiff
open OMA.S_mo_420270

namespace OMA.Mo420270

section Metric

variable {n : ℕ} {G H K : Type*}
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) G]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) K]
  [IsManifold (𝓡 n) ∞ G] [IsManifold (𝓡 n) ∞ H] [IsManifold (𝓡 n) ∞ K]

def MetricPullsBack (g : SmoothMetric n G) (h : SmoothMetric n H)
    (f : G ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ H) : Prop :=
  ∀ (x : G) (v w : TangentSpace (𝓡 n) x),
    h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) =
      g.inner x v w

lemma preserves_trans {g : SmoothMetric n G} {h : SmoothMetric n H} {k : SmoothMetric n K}
    {f : G ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ H} {e : H ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ K}
    (hf : MetricPullsBack g h f) (he : MetricPullsBack h k e) :
    MetricPullsBack g k (f.trans e) := by
  intro x v w
  have hd := mfderiv_comp x (e.mdifferentiable (by simp) (f x))
    (f.mdifferentiable (by simp) x)
  change k.inner (e (f x)) (mfderiv (𝓡 n) (𝓡 n) (e ∘ f) x v)
    (mfderiv (𝓡 n) (𝓡 n) (e ∘ f) x w) = g.inner x v w
  rw [hd]
  exact (he _ _ _).trans (hf _ _ _)

lemma preserves_symm {g : SmoothMetric n G} {h : SmoothMetric n H}
    {f : G ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ H} (hf : MetricPullsBack g h f) :
    MetricPullsBack h g f.symm := by
  intro y v w
  have hd := mfderiv_comp y (f.mdifferentiable (by simp) (f.symm y))
    (f.symm.mdifferentiable (by simp) y)
  have he : (f : G → H) ∘ (f.symm : H → G) = id := by
    funext x
    exact f.apply_symm_apply x
  rw [he, mfderiv_id] at hd
  have hv : mfderiv (𝓡 n) (𝓡 n) f (f.symm y) (mfderiv (𝓡 n) (𝓡 n) f.symm y v) = v :=
    (DFunLike.congr_fun hd v).symm
  have hw : mfderiv (𝓡 n) (𝓡 n) f (f.symm y) (mfderiv (𝓡 n) (𝓡 n) f.symm y w) = w :=
    (DFunLike.congr_fun hd w).symm
  have hh := hf (f.symm y) (mfderiv (𝓡 n) (𝓡 n) f.symm y v)
    (mfderiv (𝓡 n) (𝓡 n) f.symm y w)
  exact hh.symm.trans
    ((congrArg₂ (fun v w : TangentSpace (𝓡 n) (f (f.symm y)) => h.inner (f (f.symm y)) v w)
      hv hw).trans (congrArg (fun x : H => h.inner x v w) (f.apply_symm_apply y)))

end Metric

section PeriodicFlow

open Filter Set

lemma periodic_anti_deriv_zero {correction : ℝ → ℝ} {D : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hp : ∀ t, correction (t + T) = correction t)
    (hd : ∀ t, HasDerivAt correction (D t) t) (hn : ∀ t, D t ≤ 0) :
    ∀ t, D t = 0 := by
  have ha : Antitone correction :=
    antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv.symm ▸ hn t)
  intro t
  have hleft : correction (t - T) = correction t := by
    simpa only [sub_add_cancel] using (hp (t - T)).symm
  have he : correction =ᶠ[nhds t] (fun _ => correction t) := by
    filter_upwards [Ioo_mem_nhds (sub_lt_self t hT) (lt_add_of_pos_right t hT)] with s hs
    exact le_antisymm ((ha hs.1.le).trans_eq hleft)
      ((hp t).symm.trans_le (ha hs.2.le))
  exact (hd t).unique ((hasDerivAt_const t (correction t)).congr_of_eventuallyEq he)

lemma calibrated_periodic_velocity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : E) (v : ℝ → E) (hX : ‖X‖ = 1) (hv : ∀ t, ‖v t‖ = 1)
    {correction : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hp : ∀ t, correction (t + T) = correction t)
    (hd : ∀ t, HasDerivAt correction (@inner ℝ E _ X (v t) - 1) t) :
    ∀ t, v t = X := by
  have hn (t : ℝ) : @inner ℝ E _ X (v t) - 1 ≤ 0 := by
    have hh := real_inner_le_norm X (v t)
    rw [hX, hv t, one_mul] at hh
    exact sub_nonpos.mpr hh
  intro t
  have he := sub_eq_zero.mp (periodic_anti_deriv_zero hT hp hd hn t)
  have hz : ‖v t - X‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hv t, hX, real_inner_comm X (v t), he]
    norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

end PeriodicFlow

section Algebra

variable {A B C : Type*} [Group A] [Group B] [CommGroup C]

def NontrivialCentralCommutatorSquare (A : Type*) [Group A] : Prop :=
  ∃ z a b : A, (∀ x : A, z * x = x * z) ∧
    z * z = a * b * a⁻¹ * b⁻¹ ∧ z * z ≠ 1

lemma central_commutator_square_map (e : A ≃* B)
    (h : NontrivialCentralCommutatorSquare A) :
    NontrivialCentralCommutatorSquare B := by
  obtain ⟨z, a, b, hz, hab, hne⟩ := h
  refine ⟨e z, e a, e b, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    simpa only [map_mul] using congrArg e (hz y)
  · simpa only [map_mul, map_inv] using congrArg e hab
  · intro h
    apply hne
    apply e.injective
    simpa only [map_mul, map_one] using h

lemma no_central_commutator_square_prod
    (center_sq : ∀ z : B, (∀ y : B, z * y = y * z) → z * z = 1) :
    ¬ NontrivialCentralCommutatorSquare (C × B) := by
  rintro ⟨z, a, b, hz, hab, hne⟩
  have hc : z.1 * z.1 = 1 := by
    calc
      z.1 * z.1 = a.1 * b.1 * a.1⁻¹ * b.1⁻¹ := congrArg Prod.fst hab
      _ = 1 := by simp [mul_comm a.1 b.1, mul_assoc]
  have hb : z.2 * z.2 = 1 :=
    center_sq z.2 (fun y => congrArg Prod.snd (hz (1, y)))
  exact hne (Prod.ext hc hb)

end Algebra

lemma eq_left_of_right_generators {A : Type*} [Group A]
    (s : Set A) (gen : Subgroup.closure s = ⊤) (f : A → A)
    (hf : ∀ a ∈ s, ∀ x, f (x * a) = f x * a) :
    ∀ x, f x = f 1 * x := by
  let R : Subgroup A :=
    { carrier := {a | ∀ x, f (x * a) = f x * a}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change ∀ x, f (x * a) = f x * a at ha
        change ∀ x, f (x * b) = f x * b at hb
        change ∀ x, f (x * (a * b)) = f x * (a * b)
        intro x
        rw [← mul_assoc, hb (x * a), ha x, mul_assoc]
      inv_mem' := by
        intro a ha
        change ∀ x, f (x * a) = f x * a at ha
        change ∀ x, f (x * a⁻¹) = f x * a⁻¹
        intro x
        simpa [mul_assoc] using (congrArg (fun y => y * a⁻¹) (ha (x * a⁻¹))).symm }
  have hsub : s ⊆ (R : Set A) := hf
  have hle : Subgroup.closure s ≤ R := by
    first
    | exact (Subgroup.closure_le).2 hsub
    | exact Subgroup.closure_le hsub
    | exact (Subgroup.closure_le_iff).2 hsub
    | exact?
  intro x
  have hx : x ∈ R := hle (by rw [gen]; exact Subgroup.mem_top x)
  change ∀ y, f (y * x) = f y * x at hx
  simpa only [one_mul] using hx (1 : A)

open Filter Set in
lemma eventually_on_compact {A H : Type*} [TopologicalSpace A] [TopologicalSpace H]
    [CompactSpace H] (a : A) (V : Set (A × H)) (hV : IsOpen V)
    (ha : ∀ x : H, (a, x) ∈ V) :
    ∀ᶠ b in nhds a, ∀ x : H, (b, x) ∈ V := by
  classical
  have hc : IsClosed (Prod.fst '' Vᶜ) := isClosedMap_fst_of_compactSpace _ hV.isClosed_compl
  have hna : a ∈ (Prod.fst '' Vᶜ)ᶜ := by
    rintro ⟨⟨b, x⟩, hbx, rfl⟩
    exact hbx (ha x)
  filter_upwards [hc.isOpen_compl.mem_nhds hna] with b hb x
  by_contra hb'
  exact hb ⟨(b, x), hb', rfl⟩

section Obstruction

universe u v

variable {n : ℕ} {G : Type u} {H : Type v}
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [CompactSpace G] [ConnectedSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin n)) G]
  [LieGroup (𝓡 n) ∞ G]
  [Group H] [TopologicalSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin n)) H]
  [LieGroup (𝓡 n) ∞ H]

lemma obstruction {g : SmoothMetric n G} {k : SmoothMetric n H}
    (e : G ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ H) (he : MetricPullsBack g k e)
    (hk : ∀ a : H, PreservesMetric k k (leftTranslation a))
    (rigid : ∀ F : G → H ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ H,
      Continuous (Function.uncurry fun a x => F a x) →
      F 1 = Diffeomorph.refl (𝓡 n) H ∞ →
      (∀ a, PreservesMetric k k (F a)) →
      ∀ᶠ a in nhds (1 : G), ∀ x, F a x = F a 1 * x)
    (different : IsEmpty (G ≃* H)) : ¬ (type_of% @OMA.S_mo_420270.main.{u}) := by
  intro universal
  letI : ContinuousMul G := ⟨(contMDiff_mul (𝓡 n) ∞).continuous⟩
  have homog : ∀ x y : G, ∃ f : G ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ G,
      PreservesMetric g g f ∧ f x = y := by
    intro x y
    refine ⟨(e.trans (leftTranslation (e y * (e x)⁻¹))).trans e.symm,
      preserves_trans (preserves_trans he (hk _)) (preserves_symm he), ?_⟩
    change e.symm ((e y * (e x)⁻¹) * e x) = y
    simp [mul_assoc]
  obtain ⟨h, lh, f, hf⟩ := universal n G g homog
  let d := e.symm.trans f
  have hd : MetricPullsBack k h d := preserves_trans (preserves_symm he) hf
  let F (a : G) := (d.trans (leftTranslation a)).trans d.symm
  have Fa (a : G) (x : H) : F a x = d.symm (a * d x) := rfl
  have hc : Continuous (Function.uncurry fun a x => F a x) :=
    d.symm.continuous.comp (continuous_fst.mul (d.continuous.comp continuous_snd))
  have hi : F 1 = Diffeomorph.refl (𝓡 n) H ∞ := by
    ext x
    simp [Fa]
  have hF (a : G) : PreservesMetric k k (F a) :=
    preserves_trans (preserves_trans hd (lh a)) (preserves_symm hd)
  have Fmul (a b : G) (x : H) : F (a * b) x = F a (F b x) := by
    simp [Fa, mul_assoc]
  let S : Subgroup G :=
    { carrier := {a | ∀ x, F a x = F a 1 * x}
      one_mem' := by
        change ∀ x, F 1 x = F 1 1 * x
        simp [Fa]
      mul_mem' := by
        intro a b ha hb
        change ∀ x, F a x = F a 1 * x at ha
        change ∀ x, F b x = F b 1 * x at hb
        change ∀ x, F (a * b) x = F (a * b) 1 * x
        intro x
        rw [Fmul a b x, Fmul a b 1, ha (F b x), ha (F b 1), hb x, mul_assoc]
      inv_mem' := by
        intro a ha
        change ∀ x, F a x = F a 1 * x at ha
        change ∀ x, F a⁻¹ x = F a⁻¹ 1 * x
        have hh (x : H) : F a⁻¹ x = (F a 1)⁻¹ * x := by
          calc
            F a⁻¹ x = (F a 1)⁻¹ * F a (F a⁻¹ x) := by
              rw [ha (F a⁻¹ x)]
              simp
            _ = (F a 1)⁻¹ * x := by rw [← Fmul, mul_inv_cancel]; simp [Fa]
        intro x
        rw [hh x, hh 1, mul_one]
    }
  have hS : (S : Set G) ∈ nhds (1 : G) := rigid F hc hi hF
  have hopen : IsOpen (S : Set G) := S.isOpen_of_mem_nhds hS
  have hclosed : IsClosed (S : Set G) := S.isClosed_of_isOpen hopen
  have hwhole : (S : Set G) = Set.univ :=
    (show IsClopen (S : Set G) from ⟨hclosed, hopen⟩).eq_univ ⟨1, S.one_mem⟩
  have hl (a : G) : ∀ x, F a x = F a 1 * x :=
    show a ∈ (S : Set G) by rw [hwhole]; exact Set.mem_univ _
  let p : G ≃ H := (Equiv.mulRight (d 1)).trans d.symm.toEquiv
  refine different.false ⟨p, ?_⟩
  intro a b
  change F (a * b) 1 = F a 1 * F b 1
  rw [Fmul, hl a (F b 1)]

lemma obstruction_of_diagonal [CompactSpace H] {g : SmoothMetric n G} {k : SmoothMetric n H}
    (e : G ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ H) (he : MetricPullsBack g k e)
    (hk : ∀ a : H, PreservesMetric k k (leftTranslation a))
    (U : Set (H × H)) (hU : IsOpen U) (hdiag : ∀ x : H, (x, x) ∈ U)
    (rigid : ∀ f : H ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ H, PreservesMetric k k f →
      (∀ x : H, (x, f x) ∈ U) → ∀ x, f x = f 1 * x)
    (different : IsEmpty (G ≃* H)) : ¬ (type_of% @OMA.S_mo_420270.main.{u}) := by
  refine obstruction e he hk ?_ different
  intro F hc hi hF
  let V : Set (G × H) := (fun z : G × H => (z.2, F z.1 z.2)) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_snd.prodMk hc)
  have h1 : ∀ x : H, ((1 : G), x) ∈ V := by
    intro x
    change (x, F 1 x) ∈ U
    rw [hi]
    exact hdiag x
  exact (eventually_on_compact (1 : G) V hV h1).mono (fun a ha => rigid (F a) (hF a) ha)

end Obstruction

universe u

structure CounterexampleData where
  n : ℕ
  G : Type u
  H : Type u
  [groupG : Group G]
  [topG : TopologicalSpace G]
  [hausdorffG : T2Space G]
  [secondG : SecondCountableTopology G]
  [compactG : CompactSpace G]
  [connectedG : ConnectedSpace G]
  [chartedG : ChartedSpace (EuclideanSpace ℝ (Fin n)) G]
  [lieG : LieGroup (𝓡 n) ∞ G]
  [groupH : Group H]
  [topH : TopologicalSpace H]
  [chartedH : ChartedSpace (EuclideanSpace ℝ (Fin n)) H]
  [lieH : LieGroup (𝓡 n) ∞ H]
  [compactH : CompactSpace H]
  g : SmoothMetric n G
  k : SmoothMetric n H
  e : G ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ H
  isometry : MetricPullsBack g k e
  leftInvariant : ∀ a : H, PreservesMetric k k (leftTranslation a)
  U : Set (H × H)
  isOpen_U : IsOpen U
  diagonal_mem : ∀ x : H, (x, x) ∈ U
  rigid : ∀ f : H ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ H, PreservesMetric k k f →
    (∀ x : H, (x, f x) ∈ U) → ∀ x, f x = f 1 * x
  different : IsEmpty (G ≃* H)

lemma disproof_of_data (w : CounterexampleData.{u}) :
    ¬ (type_of% @OMA.S_mo_420270.main.{u}) := by
  exact @obstruction_of_diagonal w.n w.G w.H w.groupG w.topG w.hausdorffG w.secondG
    w.compactG w.connectedG w.chartedG w.lieG w.groupH w.topH w.chartedH w.lieH w.compactH
    w.g w.k w.e w.isometry w.leftInvariant w.U w.isOpen_U w.diagonal_mem w.rigid w.different

end OMA.Mo420270


open scoped Manifold ContDiff
open OMA.S_mo_420270

lemma mo420270_left_invariant_of_translation_frame {n : ℕ} {G : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin n)) G]
    [LieGroup (𝓡 n) ∞ G] (h : SmoothMetric n G)
    (B : TangentSpace (𝓡 n) (1 : G) → TangentSpace (𝓡 n) (1 : G) → ℝ)
    (hB : ∀ (x : G) (v w : TangentSpace (𝓡 n) x),
      h.inner x v w = B (mfderiv (𝓡 n) (𝓡 n) (leftTranslation (n := n) x⁻¹) x v)
        (mfderiv (𝓡 n) (𝓡 n) (leftTranslation (n := n) x⁻¹) x w)) :
    ∀ a : G, PreservesMetric h h (leftTranslation (n := n) a) := by
  intro a x v w
  let f : G ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ G := leftTranslation (n := n) a
  let r : G ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ G := leftTranslation (n := n) (f x)⁻¹
  have he : (r : G → G) ∘ f = (leftTranslation (n := n) x⁻¹ : G → G) := by
    funext y
    change (a * x)⁻¹ * (a * y) = x⁻¹ * y
    simp [mul_assoc]
  have hd := mfderiv_comp x (r.mdifferentiable (by simp) (f x))
    (f.mdifferentiable (by simp) x)
  rw [he] at hd
  change h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) =
    h.inner x v w
  rw [hB (f x), hB x]
  exact congrArg₂ B (DFunLike.congr_fun hd v).symm (DFunLike.congr_fun hd w).symm


open Function Bundle Set ContinuousLinearMap OMA.S_mo_420270
open S118MetricFrame S118Calibration S118AngularRates
open scoped Manifold ContDiff

namespace S118GroupPair

noncomputable section

local instance : ChartedSpace E5 Product := productCharts5
local instance : LieGroup (𝓡 5) ω Product := productLie5
local instance : ChartedSpace E5 Twisted := twistedCharts5
local instance : LieGroup (𝓡 5) ω Twisted := twistedLie5

def B : E5 →L[ℝ] E5 →L[ℝ] ℝ := calibrationBilinear p q uI uJ

lemma Bsymm (x y : E5) : B x y = B y x := calibration_symm p q uI uJ x y

lemma Bpos (x : E5) (hx : x ≠ 0) : 0 < B x x :=
  calibration_pos p q uI uJ x hx

lemma BdualI : B uI = p :=
  ContinuousLinearMap.ext ((calibration_dual p q uI uJ p_uI q_uI p_uJ q_uJ).1)

lemma BdualJ : B uJ = q :=
  ContinuousLinearMap.ext ((calibration_dual p q uI uJ p_uI q_uI p_uJ q_uJ).2)

lemma BunitI : B uI uI = 1 :=
  (DFunLike.congr_fun BdualI uI).trans p_uI

lemma BunitJ : B uJ uJ = 1 :=
  (DFunLike.congr_fun BdualJ uJ).trans q_uJ

def k : SmoothMetric 5 Product := leftMetric B Bsymm Bpos (calibration_bounded p q uI uJ)
def g : SmoothMetric 5 Twisted := k
def e : Twisted ≃ₘ^∞⟮𝓡 5, 𝓡 5⟯ Product := Diffeomorph.refl (𝓡 5) Product ∞

def U : Set (Product × Product) := S118AngleSlit.nearDiagonal projI projJ

lemma k_rigid (f : Product ≃ₘ^∞⟮𝓡 5, 𝓡 5⟯ Product) (hf : PreservesMetric k k f)
    (hU : ∀ x : Product, (x, f x) ∈ U) :
    ∀ x, f x = f 1 * x := by
  let A (x : Product) := leftFrame (I := 𝓡 5) x
  have hA (x : Product) : Injective (A x) := by
    let r : E5 →L[ℝ] E5 := mfderiv (𝓡 5) (𝓡 5) (fun y : Product => x * y) 1
    have hh : ∀ v : E5, r (A x v) = v :=
      fun v => DFunLike.congr_fun (reverse_leftFrame (I := 𝓡 5) x) v
    intro v w he
    exact (hh v).symm.trans ((congrArg r he).trans (hh w))
  have hi : S118CalibratedRigidity.PreservesForm B A f :=
    fun x v => hf x v v
  have hX (x : Product) : A x (X x) = uI := frame_invariant x uI
  have hY (x : Product) : A x (Y x) = uJ := frame_invariant x uJ
  have hI := calibrated_angle_rates B f uI X flowI projI phiI (fun _ => rfl) phiI_diff
    BdualI BunitI hX X_curve flowI_periodic (fun x => (hU x).1)
  have hJ := calibrated_angle_rates B f uJ Y flowJ projJ phiJ (fun _ => rfl) phiJ_diff
    BdualJ BunitJ hY Y_curve flowJ_periodic (fun x => (hU x).2)
  exact S118CalibratedRigidity.rigid B A f Bsymm Bpos hA hi flowI_zero flowJ_zero BunitI BunitJ
    hX hY X_smooth Y_smooth X_curve Y_curve flow_generators hI hJ

lemma k_left_invariant : ∀ a : Product, PreservesMetric k k (leftTranslation a) :=
  mo420270_left_invariant_of_translation_frame k (fun v w => B v w) (fun _ _ _ => rfl)

lemma e_metric : OMA.Mo420270.MetricPullsBack g k e := by
  intro x v w
  let y : Product := x
  let vv : E5 := v
  let ww : E5 := w
  let d : E5 →L[ℝ] E5 := mfderiv (𝓡 5) (𝓡 5) (id : Product → Product) y
  have hd : d = ContinuousLinearMap.id ℝ E5 := mfderiv_id
  change k.inner y (d vv) (d ww) = k.inner y vv ww
  rw [hd]
  rfl

def counterexample : OMA.Mo420270.CounterexampleData where
  n := 5
  G := Twisted
  H := Product
  g := g
  k := k
  e := e
  isometry := e_metric
  leftInvariant := k_left_invariant
  U := U
  isOpen_U := S118AngleSlit.nearDiagonal_open projI projJ
    projI_smooth.continuous projJ_smooth.continuous
  diagonal_mem := S118AngleSlit.diagonal_mem projI projJ
  rigid := k_rigid
  different := product_rigidity_algebra

end

end S118GroupPair

theorem S118GroupPair.disproofZero : ¬ (type_of% @OMA.S_mo_420270.main.{0}) :=
  OMA.Mo420270.disproof_of_data S118GroupPair.counterexample



open Function Bundle Filter Set
open scoped Manifold ContDiff

namespace S118Lift

universe u v w

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (E n) M]

instance liftCharts : ChartedSpace (E n) (ULift.{u} M) where
  atlas := (fun a : OpenPartialHomeomorph M (E n) =>
      (Homeomorph.ulift : ULift.{u} M ≃ₜ M).toOpenPartialHomeomorph.trans a) '' atlas (E n) M
  chartAt x := (Homeomorph.ulift : ULift.{u} M ≃ₜ M).toOpenPartialHomeomorph.trans
    (chartAt (E n) x.down)
  mem_chart_source x := by
    simp only [mfld_simps]
    exact mem_chart_source (E n) x.down
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas (E n) x.down)

lemma source_lift (x : ULift.{u} M) :
    (extChartAt (𝓡 n) x).source = ULift.down ⁻¹' (extChartAt (𝓡 n) x.down).source := by
  simp only [extChartAt, mfld_simps]
  change ((Homeomorph.ulift : ULift.{u} M ≃ₜ M).toOpenPartialHomeomorph.trans
    (chartAt (E n) x.down)).source = _
  simp only [mfld_simps]
  rfl

lemma target_lift (x : ULift.{u} M) :
    (extChartAt (𝓡 n) x).target = (extChartAt (𝓡 n) x.down).target := by
  simp only [extChartAt, mfld_simps]
  change ((Homeomorph.ulift : ULift.{u} M ≃ₜ M).toOpenPartialHomeomorph.trans
    (chartAt (E n) x.down)).target = _
  simp only [mfld_simps]

lemma extChart_lift_apply (x y : ULift.{u} M) :
    extChartAt (𝓡 n) x y = extChartAt (𝓡 n) x.down y.down := rfl

lemma extChart_lift_symm (x : ULift.{u} M) (y : E n) :
    (extChartAt (𝓡 n) x).symm y = ULift.up ((extChartAt (𝓡 n) x.down).symm y) := rfl

instance liftIsManifold [IsManifold (𝓡 n) ∞ M] : IsManifold (𝓡 n) ∞ (ULift.{u} M) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  have hc := ((contDiffGroupoid ∞ (𝓡 n)).compatible ha hb).1
  have hc' : ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source := by
    simpa only [contDiffPregroupoid, mfld_simps, Function.comp_def] using hc
  convert hc' using 1 <;> ext x <;>
    simp only [mfld_simps, mem_inter_iff, mem_preimage, Function.comp_def] <;> rfl

def liftDiffeo : ULift.{u} M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M where
  __ := Equiv.ulift
  contMDiff_toFun x := by
    refine contMDiffWithinAt_iff'.2 ⟨Homeomorph.ulift.continuous.continuousWithinAt, ?_⟩
    refine contDiff_id.contDiffWithinAt.congr_of_mem (fun z hz => ?_) ?_
    · have h : z ∈ (extChartAt (𝓡 n) x.down).target := (target_lift (n := n) x) ▸ hz.1
      change extChartAt (𝓡 n) x.down ((extChartAt (𝓡 n) x.down).symm z) = z
      exact (extChartAt (𝓡 n) x.down).right_inv h
    · refine ⟨(extChartAt (𝓡 n) x).map_source (mem_extChartAt_source x), ?_⟩
      simp only [mfld_simps, Equiv.ulift_apply, extChart_lift_symm, extChart_lift_apply,
        PartialEquiv.left_inv _ (mem_extChartAt_source x.down), mem_extChartAt_source]
  contMDiff_invFun x := by
    refine contMDiffWithinAt_iff'.2 ⟨Homeomorph.ulift.symm.continuous.continuousWithinAt, ?_⟩
    refine contDiff_id.contDiffWithinAt.congr_of_mem (fun z hz => ?_) ?_
    · change extChartAt (𝓡 n) x ((extChartAt (𝓡 n) x).symm z) = z
      exact (extChartAt (𝓡 n) x).right_inv hz.1
    · refine ⟨(extChartAt (𝓡 n) x).map_source (mem_extChartAt_source x), ?_⟩
      simp only [mfld_simps, Equiv.ulift_symm_apply, source_lift,
        PartialEquiv.left_inv _ (mem_extChartAt_source x), mem_extChartAt_source,
        mem_preimage, ULift.down_up]

instance liftLie [Group M] [LieGroup (𝓡 n) ∞ M] :
    LieGroup (𝓡 n) ∞ (ULift.{u} M) where
  compatible := (liftIsManifold (M := M)).compatible
  contMDiff_mul := by
    let d : ULift.{u} M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M := liftDiffeo
    have hm : ContMDiff ((𝓡 n).prod (𝓡 n)) (𝓡 n) ∞ (fun z : M × M => z.1 * z.2) :=
      contMDiff_mul _ _
    exact d.symm.contMDiff.comp (hm.comp (d.contMDiff.prodMap d.contMDiff))
  contMDiff_inv := by
    let d : ULift.{u} M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M := liftDiffeo
    have hi : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun z : M => z⁻¹) := contMDiff_inv _ _
    exact d.symm.contMDiff.comp (hi.comp d.contMDiff)

variable {N : Type w} [TopologicalSpace N] [ChartedSpace (E n) N]

def liftFun (f : M → N) (x : ULift.{u} M) : ULift.{u} N := ULift.up (f x.down)

def liftDiff (f : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) :
    ULift.{u} M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ ULift.{u} N :=
  liftDiffeo.trans (f.trans liftDiffeo.symm)

lemma lift_derivative (f : M → N) (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f) (x : ULift.{u} M) :
    (mfderiv (𝓡 n) (𝓡 n) (liftFun f) x : E n →L[ℝ] E n) =
      (mfderiv (𝓡 n) (𝓡 n) f x.down : E n →L[ℝ] E n) := by
  let dm : ULift.{u} M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M := liftDiffeo
  let dn : ULift.{u} N ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N := liftDiffeo
  have hl : ContMDiff (𝓡 n) (𝓡 n) ∞ (liftFun f) :=
    dn.symm.contMDiff.comp (hf.comp dm.contMDiff)
  let L : E n →L[ℝ] E n := fderivWithin ℝ (writtenInExtChartAt (𝓡 n) (𝓡 n) x.down f)
    (range (𝓡 n)) (extChartAt (𝓡 n) x.down x.down)
  have hl' : (mfderiv (𝓡 n) (𝓡 n) (liftFun f) x : E n →L[ℝ] E n) = L :=
    (hl.mdifferentiable (by simp) x).mfderiv
  have hr' : (mfderiv (𝓡 n) (𝓡 n) f x.down : E n →L[ℝ] E n) = L :=
    (hf.mdifferentiable (by simp) x.down).mfderiv
  exact hl'.trans hr'.symm

end

end S118Lift



open Function Bundle Filter Set OMA.S_mo_420270
open scoped Manifold ContDiff

namespace S118Lift

universe u v w

noncomputable section

variable {n : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold (𝓡 n) ∞ M]

lemma triv_lift_mem (x y : ULift.{u} M) :
    y ∈ (trivializationAt (E n) (TangentSpace (𝓡 n)) x).baseSet ↔
      y.down ∈ (trivializationAt (E n) (TangentSpace (𝓡 n)) x.down).baseSet := by
  simp only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (𝓡 n), source_lift,
    mem_preimage]

lemma trivialization_symm_lift (x y : ULift.{u} M) (v : E n)
    (hy : y ∈ (trivializationAt (E n) (TangentSpace (𝓡 n)) x).baseSet) :
    ((trivializationAt (E n) (TangentSpace (𝓡 n)) x).symm y v : E n) =
      ((trivializationAt (E n) (TangentSpace (𝓡 n)) x.down).symm y.down v : E n) := by
  have hz := (triv_lift_mem x y).1 hy
  let r : E n := tangentCoordChange (𝓡 n) x.down y.down y.down v
  have h₁ : ((trivializationAt (E n) (TangentSpace (𝓡 n)) x).symm y v : E n) = r :=
    (tangentBundleCore (𝓡 n) (ULift.{u} M)).localTriv_symm_apply (achart (E n) x) hy v
  have h₂ : ((trivializationAt (E n) (TangentSpace (𝓡 n)) x.down).symm y.down v : E n) = r :=
    (tangentBundleCore (𝓡 n) M).localTriv_symm_apply (achart (E n) x.down) hz v
  exact h₁.trans h₂.symm

def liftInner (g : SmoothMetric n M) (x : ULift.{u} M) :
    TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ :=
  g.inner x.down

def liftMetric (g : SmoothMetric n M) : SmoothMetric n (ULift.{u} M) where
  inner := liftInner g
  symm x v w := g.symm x.down v w
  pos x v hv := g.pos x.down v hv
  isVonNBounded x := g.isVonNBounded x.down
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    have hm := (contMDiffAt_section (s := g.inner) x.down).1 (g.contMDiff x.down)
    let d : ULift.{u} M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M := liftDiffeo
    refine (hm.comp x d.contMDiffAt).congr_of_eventuallyEq ?_
    have hU := (trivializationAt (E n) (TangentSpace (𝓡 n)) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (E n) (TangentSpace (𝓡 n)) x)
    filter_upwards [hU] with y hy
    have hz := (triv_lift_mem x y).1 hy
    dsimp only [Function.comp_def]
    rw [hom_trivializationAt_apply, hom_trivializationAt_apply]
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [inCoordinates_apply_eq₂ hy hy (by simp), inCoordinates_apply_eq₂ hz hz (by simp)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_apply, liftInner]
    let B : E n →L[ℝ] E n →L[ℝ] ℝ := g.inner y.down
    exact congrArg₂ (fun a b : E n => B a b)
      (trivialization_symm_lift x y v hy) (trivialization_symm_lift x y w hy)

section Isometry

variable {N : Type w} [TopologicalSpace N] [ChartedSpace (E n) N]
  [IsManifold (𝓡 n) ∞ N]

lemma lift_metric_pres {g : SmoothMetric n M} {h : SmoothMetric n N}
    {f : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N}
    (hf : OMA.Mo420270.MetricPullsBack g h f) :
    OMA.Mo420270.MetricPullsBack (liftMetric.{u} g) (liftMetric.{u} h) (liftDiff.{u} f) := by
  intro x v w
  let d : E n →L[ℝ] E n := mfderiv (𝓡 n) (𝓡 n) (liftDiff.{u} f) x
  let d₀ : E n →L[ℝ] E n := mfderiv (𝓡 n) (𝓡 n) f x.down
  have hd : d = d₀ := lift_derivative (f : M → N) f.contMDiff x
  let B : E n →L[ℝ] E n →L[ℝ] ℝ := h.inner (f x.down)
  let A : E n →L[ℝ] E n →L[ℝ] ℝ := g.inner x.down
  let vv : E n := v
  let ww : E n := w
  change B (d vv) (d ww) = A vv ww
  rw [hd]
  exact hf x.down v w

def lowerDiff (f : ULift.{u} M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ ULift.{u} N) :
    M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N :=
  liftDiffeo.symm.trans (f.trans liftDiffeo)

lemma lower_metric_pres {g : SmoothMetric n M} {h : SmoothMetric n N}
    {f : ULift.{u} M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ ULift.{u} N}
    (hf : OMA.Mo420270.MetricPullsBack (liftMetric.{u} g) (liftMetric.{u} h) f) :
    OMA.Mo420270.MetricPullsBack g h (lowerDiff f) := by
  intro x v w
  let f₀ := lowerDiff f
  let d : E n →L[ℝ] E n := mfderiv (𝓡 n) (𝓡 n) f (ULift.up x)
  let d₀ : E n →L[ℝ] E n := mfderiv (𝓡 n) (𝓡 n) f₀ x
  have hd : d = d₀ := lift_derivative (f₀ : M → N) f₀.contMDiff (ULift.up x)
  let B : E n →L[ℝ] E n →L[ℝ] ℝ := h.inner (f₀ x)
  let A : E n →L[ℝ] E n →L[ℝ] ℝ := g.inner x
  let vv : E n := v
  let ww : E n := w
  have he : B (d vv) (d ww) = A vv ww := hf (ULift.up x) v w
  change B (d₀ vv) (d₀ ww) = A vv ww
  exact hd ▸ he

end Isometry

end

end S118Lift



open Function Bundle Filter Set OMA.S_mo_420270 OMA.Mo420270
open scoped Manifold ContDiff

namespace S118Lift

universe u

noncomputable section

def liftCounterexample (w : CounterexampleData.{0}) : CounterexampleData.{u} := by
  let G := w.G
  let H := w.H
  letI : Group G := w.groupG
  letI : TopologicalSpace G := w.topG
  letI : T2Space G := w.hausdorffG
  letI : SecondCountableTopology G := w.secondG
  letI : CompactSpace G := w.compactG
  letI : ConnectedSpace G := w.connectedG
  letI : ChartedSpace (E w.n) G := w.chartedG
  letI : LieGroup (𝓡 w.n) ∞ G := w.lieG
  letI : Group H := w.groupH
  letI : TopologicalSpace H := w.topH
  letI : CompactSpace H := w.compactH
  letI : ChartedSpace (E w.n) H := w.chartedH
  letI : LieGroup (𝓡 w.n) ∞ H := w.lieH
  letI : SecondCountableTopology (ULift.{u} G) := Homeomorph.ulift.secondCountableTopology
  letI : ConnectedSpace (ULift.{u} G) := Homeomorph.ulift.connectedSpace_iff.mpr w.connectedG
  let g : SmoothMetric w.n (ULift.{u} G) := liftMetric w.g
  let k : SmoothMetric w.n (ULift.{u} H) := liftMetric w.k
  let R : ULift.{u} H × ULift.{u} H → H × H := Prod.map ULift.down ULift.down
  have hc : Continuous R :=
    Homeomorph.ulift.continuous.prodMap Homeomorph.ulift.continuous
  refine {
    n := w.n, G := ULift.{u} G, H := ULift.{u} H
    g := g, k := k, e := liftDiff w.e
    isometry := lift_metric_pres w.isometry
    leftInvariant := ?_
    U := R ⁻¹' w.U
    isOpen_U := w.isOpen_U.preimage hc
    diagonal_mem := fun x => w.diagonal_mem x.down
    rigid := ?_
    different := ?_ }
  · intro a
    have h := lift_metric_pres.{u}
      (w.leftInvariant a.down : MetricPullsBack w.k w.k (leftTranslation (n := w.n) a.down))
    have he : liftDiff.{u} (leftTranslation (n := w.n) a.down) = leftTranslation (n := w.n) a := by
      ext x
      rfl
    exact he ▸ h
  · intro f hf hU x
    let f₀ := lowerDiff f
    have hf₀ : PreservesMetric w.k w.k f₀ :=
      lower_metric_pres (g := w.k) (h := w.k) hf
    have hfU (y : H) : (y, f₀ y) ∈ w.U := hU (ULift.up y)
    exact congrArg ULift.up (w.rigid f₀ hf₀ hfU x.down)
  · refine ⟨fun f => w.different.false ?_⟩
    exact MulEquiv.ulift.symm.trans (f.trans MulEquiv.ulift)

end

end S118Lift


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420270.main) :=
  OMA.Mo420270.disproof_of_data (S118Lift.liftCounterexample S118GroupPair.counterexample)
