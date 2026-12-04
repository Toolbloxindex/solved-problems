module

public import OriginalClaim

section

-- sprint: S126
-- model: gpt-6.2-sol
-- The sphere bundle and compact-action obstruction are adapted from
-- Toolbloxindex's S123 proof of mo-410058 (Apache-2.0).

open scoped Manifold ContDiff

namespace MO410058

universe u v

abbrev Heis := EuclideanSpace ℝ (Fin 5)

def heisMul (a b : Heis) : Heis := WithLp.toLp 2
  ![a 0 + b 0, a 1 + b 1, a 2 + b 2, a 3 + b 3,
    a 4 + b 4 + a 0 * b 2 + a 1 * b 3]

def heisInv (a : Heis) : Heis := WithLp.toLp 2
  ![-a 0, -a 1, -a 2, -a 3, -a 4 + a 0 * a 2 + a 1 * a 3]

lemma heisExt {a b : Heis} (h : ∀ i, a i = b i) : a = b :=
  (EuclideanSpace.equiv (Fin 5) ℝ).injective (funext h)

instance heisGroup : Group Heis where
  one := 0
  mul := heisMul
  inv := heisInv
  mul_assoc a b c := by
    change heisMul (heisMul a b) c = heisMul a (heisMul b c)
    apply heisExt
    intro i
    fin_cases i <;> simp [heisMul] <;> ring
  one_mul a := by
    change heisMul 0 a = a
    apply heisExt
    intro i
    fin_cases i <;> simp [heisMul]
  mul_one a := by
    change heisMul a 0 = a
    apply heisExt
    intro i
    fin_cases i <;> simp [heisMul]
  inv_mul_cancel a := by
    change heisMul (heisInv a) a = 0
    apply heisExt
    intro i
    fin_cases i <;> simp [heisMul, heisInv] <;> ring

lemma smooth_heisMul : ContDiff ℝ ∞ (fun ab : Heis × Heis => heisMul ab.1 ab.2) := by
  change ContDiff ℝ ∞ ((EuclideanSpace.equiv (Fin 5) ℝ).symm ∘ fun ab : Heis × Heis =>
    ![ab.1 0 + ab.2 0, ab.1 1 + ab.2 1, ab.1 2 + ab.2 2, ab.1 3 + ab.2 3,
      ab.1 4 + ab.2 4 + ab.1 0 * ab.2 2 + ab.1 1 * ab.2 3])
  apply (EuclideanSpace.equiv (Fin 5) ℝ).symm.contDiff.comp
  rw [contDiff_pi]
  intro i
  have hfst (j : Fin 5) : ContDiff ℝ ∞ (fun ab : Heis × Heis => ab.1 j) := by
    let pj : Heis →L[ℝ] ℝ := EuclideanSpace.proj j
    exact pj.contDiff.comp contDiff_fst
  have hsnd (j : Fin 5) : ContDiff ℝ ∞ (fun ab : Heis × Heis => ab.2 j) := by
    let pj : Heis →L[ℝ] ℝ := EuclideanSpace.proj j
    exact pj.contDiff.comp contDiff_snd
  fin_cases i <;> simp <;> fun_prop

lemma smooth_heisInv : ContDiff ℝ ∞ heisInv := by
  change ContDiff ℝ ∞ ((EuclideanSpace.equiv (Fin 5) ℝ).symm ∘ fun a : Heis =>
    ![-a 0, -a 1, -a 2, -a 3, -a 4 + a 0 * a 2 + a 1 * a 3])
  apply (EuclideanSpace.equiv (Fin 5) ℝ).symm.contDiff.comp
  rw [contDiff_pi]
  intro i
  have hcoord (j : Fin 5) : ContDiff ℝ ∞ (fun a : Heis => a j) := by
    let pj : Heis →L[ℝ] ℝ := EuclideanSpace.proj j
    exact pj.contDiff
  fin_cases i <;> simp <;> fun_prop

instance heisLieGroup : LieGroup (𝓡 5) ∞ Heis where
  contMDiff_mul := by
    change ContMDiff ((𝓡 5).prod (𝓡 5)) (𝓡 5) ∞
      ((EuclideanSpace.equiv (Fin 5) ℝ).symm ∘ fun ab : Heis × Heis =>
        ![ab.1 0 + ab.2 0, ab.1 1 + ab.2 1, ab.1 2 + ab.2 2, ab.1 3 + ab.2 3,
          ab.1 4 + ab.2 4 + ab.1 0 * ab.2 2 + ab.1 1 * ab.2 3])
    apply (EuclideanSpace.equiv (Fin 5) ℝ).symm.contDiff.contMDiff.comp
    rw [contMDiff_pi_space]
    intro i
    have hfst (j : Fin 5) : ContMDiff ((𝓡 5).prod (𝓡 5)) 𝓘(ℝ, ℝ) ∞
        (fun ab : Heis × Heis => ab.1 j) := by
      let pj : Heis →L[ℝ] ℝ := EuclideanSpace.proj j
      exact pj.contDiff.contMDiff.comp contMDiff_fst
    have hsnd (j : Fin 5) : ContMDiff ((𝓡 5).prod (𝓡 5)) 𝓘(ℝ, ℝ) ∞
        (fun ab : Heis × Heis => ab.2 j) := by
      let pj : Heis →L[ℝ] ℝ := EuclideanSpace.proj j
      exact pj.contDiff.contMDiff.comp contMDiff_snd
    fin_cases i
    · exact (hfst 0).add (hsnd 0)
    · exact (hfst 1).add (hsnd 1)
    · exact (hfst 2).add (hsnd 2)
    · exact (hfst 3).add (hsnd 3)
    · exact (((hfst 4).add (hsnd 4)).add ((hfst 0).mul (hsnd 2))).add
        ((hfst 1).mul (hsnd 3))
  contMDiff_inv := contMDiff_iff_contDiff.mpr smooth_heisInv

abbrev QuaternionSphere := {q : Quaternion ℝ // ‖q‖ = 1}

lemma quaternion_ne_zero (q : QuaternionSphere) : q.val ≠ 0 := by
  intro h
  have hq := q.property
  rw [h, norm_zero] at hq
  exact zero_ne_one hq

noncomputable instance quaternionSphereGroup : Group QuaternionSphere where
  one := ⟨1, norm_one⟩
  mul q r := ⟨q.val * r.val, by rw [norm_mul, q.property, r.property, mul_one]⟩
  inv q := ⟨q.val⁻¹, by rw [norm_inv, q.property, inv_one]⟩
  mul_assoc q r s := Subtype.ext (mul_assoc q.val r.val s.val)
  one_mul q := Subtype.ext (one_mul q.val)
  mul_one q := Subtype.ext (mul_one q.val)
  inv_mul_cancel q := Subtype.ext (inv_mul_cancel₀ (quaternion_ne_zero q))

@[simp] lemma quaternionSphere_one_val : (1 : QuaternionSphere).val = 1 := rfl

@[simp] lemma quaternionSphere_mul_val (q r : QuaternionSphere) :
    (q * r).val = q.val * r.val := rfl

lemma quaternionSphere_continuousMul : Continuous (fun qr : QuaternionSphere × QuaternionSphere =>
    qr.1 * qr.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)

noncomputable def phase (t : ℝ) : QuaternionSphere :=
  ⟨Quaternion.ofComplex (Circle.exp (t * (2 * Real.pi))), by
    let z := Circle.exp (t * (2 * Real.pi))
    have he : ‖Quaternion.ofComplex (z : ℂ)‖ = ‖(z : ℂ)‖ := by
      change Real.sqrt (Quaternion.normSq (Quaternion.ofComplex (z : ℂ))) = ‖(z : ℂ)‖
      rw [Complex.norm_def, Quaternion.normSq_def]
      congr 1
      simp [Complex.normSq_apply]
    exact he.trans (Circle.norm_coe z)⟩

lemma phase_add (t s : ℝ) : phase (t + s) = phase t * phase s := by
  apply Subtype.ext
  change Quaternion.ofComplex (↑(Circle.exp ((t + s) * (2 * Real.pi))) : ℂ) =
    Quaternion.ofComplex (↑(Circle.exp (t * (2 * Real.pi))) : ℂ) *
      Quaternion.ofComplex (↑(Circle.exp (s * (2 * Real.pi))) : ℂ)
  rw [add_mul, Circle.exp_add]
  exact map_mul Quaternion.ofComplex _ _

lemma phase_int (z : ℤ) : phase z = 1 := by
  have h : Circle.exp ((z : ℝ) * (2 * Real.pi)) = 1 :=
    Circle.exp_eq_one.mpr ⟨z, rfl⟩
  apply Subtype.ext
  change Quaternion.ofComplex (↑(Circle.exp ((z : ℝ) * (2 * Real.pi))) : ℂ) = 1
  rw [h]
  exact map_one Quaternion.ofComplex

lemma phase_zero : phase 0 = 1 := by simpa using phase_int 0

lemma phase_continuous : Continuous phase := by
  apply Continuous.subtype_mk
  exact Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_subtype_val.comp ((Circle.exp).continuous.comp (continuous_id.mul continuous_const)))

abbrev Base := Fin 4 → ℝ
abbrev DiscreteLattice := Multiplicative (Fin 4 → ℤ)
abbrev Cover := Base × QuaternionSphere
abbrev ActingGroup := Heis × QuaternionSphere

def heisBase (h : Heis) : Base := ![h 0, h 1, h 2, h 3]

def baseCross (a b : Base) : ℝ := a 0 * b 2 + a 1 * b 3

lemma baseCross_add_left (a b c : Base) : baseCross (a + b) c = baseCross a c + baseCross b c := by
  simp [baseCross]
  ring

lemma baseCross_add_right (a b c : Base) : baseCross a (b + c) = baseCross a b + baseCross a c := by
  simp [baseCross]
  ring

lemma baseCross_zero_left (a : Base) : baseCross 0 a = 0 := by simp [baseCross]

lemma baseCross_zero_right (a : Base) : baseCross a 0 = 0 := by simp [baseCross]

def latticeBase (n : DiscreteLattice) : Base := fun i => (Multiplicative.toAdd n i : ℝ)

lemma latticeBase_one : latticeBase 1 = 0 := by
  funext i
  exact Int.cast_zero

lemma latticeBase_mul (n m : DiscreteLattice) : latticeBase (n * m) = latticeBase n + latticeBase m := by
  funext i
  exact Int.cast_add _ _

lemma phase_lattice_cross (n m : DiscreteLattice) : phase (baseCross (latticeBase n) (latticeBase m)) = 1 := by
  let k : ℤ := n.toAdd 0 * m.toAdd 2 + n.toAdd 1 * m.toAdd 3
  convert phase_int k using 1
  push_cast [k]
  rfl

lemma heisBase_one : heisBase 1 = 0 := by
  funext i
  fin_cases i <;> rfl

lemma heisBase_mul (h k : Heis) : heisBase (h * k) = heisBase h + heisBase k := by
  funext i
  fin_cases i <;> rfl

lemma heisCenter_mul (h k : Heis) : (h * k) 4 = h 4 + k 4 + baseCross (heisBase h) (heisBase k) := by
  change h 4 + k 4 + h 0 * k 2 + h 1 * k 3 = h 4 + k 4 + (h 0 * k 2 + h 1 * k 3)
  ring

noncomputable def latticeSMul (n : DiscreteLattice) (v : Cover) : Cover :=
  (latticeBase n + v.1, v.2 * phase (baseCross v.1 (latticeBase n)))

noncomputable instance latticeAction : MulAction DiscreteLattice Cover where
  smul := latticeSMul
  one_smul v := by
    change latticeSMul 1 v = v
    simp [latticeSMul, latticeBase_one, baseCross_zero_right, phase_zero]
  mul_smul n m v := by
    change latticeSMul (n * m) v = latticeSMul n (latticeSMul m v)
    simp only [latticeSMul, latticeBase_mul, add_assoc, baseCross_add_left, baseCross_add_right,
      phase_add, phase_lattice_cross, one_mul, mul_assoc]
    rw [← phase_add, ← phase_add, add_comm (baseCross v.1 (latticeBase n))]

noncomputable def heisSMul (h : ActingGroup) (v : Cover) : Cover :=
  (heisBase h.1 + v.1, h.2 * v.2 * phase (h.1 4 + baseCross (heisBase h.1) v.1))

noncomputable instance coverAction : MulAction ActingGroup Cover where
  smul := heisSMul
  one_smul v := by
    change heisSMul 1 v = v
    simp [heisSMul, heisBase_one, baseCross_zero_left, phase_zero, show (1 : Heis) 4 = 0 from rfl]
  mul_smul h k v := by
    change heisSMul (h * k) v = heisSMul h (heisSMul k v)
    apply Prod.ext
    · simp [heisSMul, heisBase_mul, add_assoc]
    · simp only [heisSMul, Prod.fst_mul, Prod.snd_mul, heisBase_mul, heisCenter_mul,
        baseCross_add_left, baseCross_add_right, mul_assoc]
      rw [← phase_add]
      congr 4
      ring

instance coverActionsCommute : SMulCommClass ActingGroup DiscreteLattice Cover where
  smul_comm h n v := by
    change heisSMul h (latticeSMul n v) = latticeSMul n (heisSMul h v)
    simp only [heisSMul, latticeSMul, baseCross_add_left, baseCross_add_right]
    apply Prod.ext
    · change heisBase h.1 + (latticeBase n + v.1) = latticeBase n + (heisBase h.1 + v.1)
      abel
    · simp only [mul_assoc]
      rw [← phase_add, ← phase_add]
      congr 3
      ring

instance coverActionTransitive : MulAction.IsPretransitive ActingGroup Cover where
  exists_smul_eq a b := by
    let v := b.1 - a.1
    let h : Heis := WithLp.toLp 2 ![v 0, v 1, v 2, v 3, -baseCross v a.1]
    have hb : heisBase h = v := by
      funext i
      fin_cases i <;> rfl
    have hc : h 4 + baseCross v a.1 = 0 := neg_add_cancel _
    refine ⟨(h, b.2 * a.2⁻¹), ?_⟩
    change heisSMul (h, b.2 * a.2⁻¹) a = b
    simp [heisSMul, hb, hc, phase_zero, v, mul_assoc]

def CompactTransitive (M : Type u) [TopologicalSpace M] : Prop :=
  ∃ (K : Type u) (groupK : Group K) (topologyK : TopologicalSpace K),
    letI : Group K := groupK
    letI : TopologicalSpace K := topologyK
    T2Space K ∧ CompactSpace K ∧ IsTopologicalGroup K ∧
      (∃ actionK : MulAction K M,
        letI : MulAction K M := actionK
        ContinuousSMul K M ∧ MulAction.IsPretransitive K M)

abbrev Torus := Fin 4 → Circle

abbrev ExampleManifold := Quotient (MulAction.orbitRel DiscreteLattice Cover)

lemma continuous_heisBase : Continuous heisBase := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (0 : Fin 5)).continuous
  · exact (EuclideanSpace.proj (1 : Fin 5)).continuous
  · exact (EuclideanSpace.proj (2 : Fin 5)).continuous
  · exact (EuclideanSpace.proj (3 : Fin 5)).continuous

lemma continuous_baseCross : Continuous (fun ab : Base × Base => baseCross ab.1 ab.2) := by
  unfold baseCross
  fun_prop

instance coverActionContinuous : ContinuousSMul ActingGroup Cover where
  continuous_smul := by
    change Continuous (fun hv : ActingGroup × Cover => heisSMul hv.1 hv.2)
    have hb : Continuous (fun hv : ActingGroup × Cover => heisBase hv.1.1) :=
      continuous_heisBase.comp (continuous_fst.comp continuous_fst)
    have hc : Continuous (fun hv : ActingGroup × Cover => hv.1.1 4) :=
      (EuclideanSpace.proj (4 : Fin 5)).continuous.comp (continuous_fst.comp continuous_fst)
    have hd : Continuous (fun hv : ActingGroup × Cover => baseCross (heisBase hv.1.1) hv.2.1) :=
      continuous_baseCross.comp (hb.prodMk (continuous_fst.comp continuous_snd))
    unfold heisSMul
    apply Continuous.prodMk (hb.add (continuous_fst.comp continuous_snd))
    have hm : Continuous (fun hv : ActingGroup × Cover => hv.1.2 * hv.2.2) :=
      quaternionSphere_continuousMul.comp
        ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
    exact quaternionSphere_continuousMul.comp (hm.prodMk (phase_continuous.comp (hc.add hd)))

instance latticeContinuousConstSMul : ContinuousConstSMul DiscreteLattice Cover where
  continuous_const_smul n := by
    change Continuous (latticeSMul n)
    have hb : Continuous (fun v : Cover => baseCross v.1 (latticeBase n)) :=
      continuous_baseCross.comp (continuous_fst.prodMk (continuous_const (y := latticeBase n)))
    unfold latticeSMul
    exact (continuous_const.add continuous_fst).prodMk
      (quaternionSphere_continuousMul.comp (continuous_snd.prodMk (phase_continuous.comp hb)))

lemma latticeFree (n : DiscreteLattice) (v : Cover) (h : n • v = v) : n = 1 := by
  have hbase : latticeBase n + v.1 = v.1 := congrArg Prod.fst h
  have hzero : latticeBase n = 0 := add_right_cancel (hbase.trans (zero_add v.1).symm)
  apply Multiplicative.toAdd.injective
  funext i
  have hi : ((n.toAdd i : ℤ) : ℝ) = 0 := congrFun hzero i
  exact_mod_cast hi

lemma cover_fundamental_box (v : Cover) :
    ∃ n : DiscreteLattice, (n • v).1 ∈ Set.Icc (0 : Base) 1 := by
  let n : DiscreteLattice := Multiplicative.ofAdd (fun i => -⌊v.1 i⌋)
  refine ⟨n, ?_, ?_⟩
  · intro i
    change 0 ≤ ((-⌊v.1 i⌋ : ℤ) : ℝ) + v.1 i
    rw [Int.cast_neg]
    linarith [Int.floor_le (v.1 i)]
  · intro i
    change ((-⌊v.1 i⌋ : ℤ) : ℝ) + v.1 i ≤ 1
    rw [Int.cast_neg]
    linarith [Int.lt_floor_add_one (v.1 i)]

noncomputable def coverProjection : C(Cover, Torus) :=
  ⟨fun v i => Circle.exp (v.1 i * (2 * Real.pi)), by
    apply continuous_pi
    intro i
    exact (Circle.exp).continuous.comp (((continuous_apply i).comp continuous_fst).mul continuous_const)⟩

lemma coverProjection_smul (n : DiscreteLattice) (v : Cover) :
    coverProjection (n • v) = coverProjection v := by
  funext i
  change Circle.exp (((n.toAdd i : ℤ) + v.1 i) * (2 * Real.pi)) =
    Circle.exp (v.1 i * (2 * Real.pi))
  rw [add_mul, Circle.exp_add,
    Circle.exp_eq_one.mpr ⟨n.toAdd i, rfl⟩, one_mul]


end MO410058

open Set Filter Topology
open scoped Topology

namespace MO410058

-- The construction starts from the checked Heisenberg and lattice actions of the prior worker.

private theorem quaternionRank : Module.finrank ℝ (Quaternion ℝ) = 4 := by
  rw [Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

instance quaternionSphereCompact : CompactSpace QuaternionSphere := by
  have h : {x : Quaternion ℝ | ‖x‖ = 1} = Metric.sphere 0 1 := by
    ext x; simp [Metric.mem_sphere, dist_zero_right]
  change CompactSpace {x : Quaternion ℝ | ‖x‖ = 1}
  rw [h]
  infer_instance

private theorem quaternionSpherePathConnected : PathConnectedSpace QuaternionSphere := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  have h : {x : Quaternion ℝ | ‖x‖ = 1} = Metric.sphere 0 1 := by
    ext x; simp [Metric.mem_sphere, dist_zero_right]
  change IsPathConnected {x : Quaternion ℝ | ‖x‖ = 1}
  rw [h]
  apply isPathConnected_sphere _ _ (by norm_num)
  rw [← Module.finrank_eq_rank, quaternionRank]
  norm_num

private noncomputable abbrev quotMk : Cover → ExampleManifold := Quotient.mk _

private theorem quotMk_open : IsOpenMap quotMk := isOpenMap_quotient_mk'_mul

private theorem quotMk_continuous : Continuous quotMk := continuous_quotient_mk'

private theorem quotMk_surjective : Function.Surjective quotMk := Quotient.mk_surjective

private theorem castLattice_injective : Function.Injective latticeBase := by
  intro a b h
  apply Multiplicative.toAdd.injective
  funext i
  have h' : ((a.toAdd i : ℤ) : ℝ) = (b.toAdd i : ℝ) := congrFun h i
  exact_mod_cast h'

instance latticeCancel : IsCancelSMul DiscreteLattice Cover := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  exact latticeFree

private theorem compact_baseBound {S : Set Cover} (hS : IsCompact S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S, ‖x.1‖ ≤ B := by
  obtain ⟨B, hB⟩ := (hS.image continuous_fst).isBounded.exists_norm_le
  exact ⟨max B 0, le_max_right _ _, fun x hx => (hB _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩

instance latticeProperlyDiscontinuous : ProperlyDiscontinuousSMul DiscreteLattice Cover := by
  constructor
  intro K L hK hL
  obtain ⟨B, hB, hBK⟩ := compact_baseBound hK
  obtain ⟨C, hC, hCL⟩ := compact_baseBound hL
  let r : ℤ := ⌈B + C⌉
  have hr : B + C ≤ (r : ℝ) := Int.le_ceil _
  let X : Set (Fin 4 → ℤ) := Icc (fun _ => -r) (fun _ => r)
  have hX : X.Finite := Set.finite_Icc _ _
  apply (hX.preimage Multiplicative.toAdd.injective.injOn).subset
  intro n hn
  obtain ⟨l, ⟨k, hk, hkl⟩, hl⟩ := hn
  have he : latticeBase n = l.1 - k.1 := by
    have hlk : latticeBase n + k.1 = l.1 := congrArg Prod.fst hkl
    exact eq_sub_of_add_eq hlk
  have hnB : ‖latticeBase n‖ ≤ (r : ℝ) := by
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith [hBK k hk, hCL l hl])
  change n.toAdd ∈ X
  constructor
  · intro i
    have hi := (norm_le_pi_norm (latticeBase n) i).trans hnB
    rw [Real.norm_eq_abs, abs_le] at hi
    have h : -(r : ℝ) ≤ ((n.toAdd i : ℤ) : ℝ) := hi.1
    exact_mod_cast h
  · intro i
    have hi := (norm_le_pi_norm (latticeBase n) i).trans hnB
    rw [Real.norm_eq_abs, abs_le] at hi
    have h : ((n.toAdd i : ℤ) : ℝ) ≤ (r : ℝ) := hi.2
    exact_mod_cast h

private theorem covering : IsQuotientCoveringMap quotMk DiscreteLattice :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

instance exampleHausdorff : T2Space ExampleManifold := inferInstance

instance exampleSecondCountable : SecondCountableTopology ExampleManifold :=
  ContinuousConstSMul.secondCountableTopology

instance exampleCompact : CompactSpace ExampleManifold := by
  apply isCompact_univ_iff.mp
  have h : quotMk '' (Icc (0 : Base) 1 ×ˢ (univ : Set QuaternionSphere)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨v, rfl⟩ := quotMk_surjective x
    obtain ⟨n, hn⟩ := cover_fundamental_box v
    exact ⟨n • v, ⟨hn, mem_univ _⟩, covering.map_smul n⟩
  rw [← h]
  exact (isCompact_Icc.prod isCompact_univ).image quotMk_continuous

instance exampleConnected : ConnectedSpace ExampleManifold := by
  haveI := quaternionSpherePathConnected
  exact quotMk_surjective.connectedSpace quotMk_continuous

noncomputable def exampleProjection : C(ExampleManifold, Torus) :=
  ⟨Quotient.lift coverProjection (fun a b hab => by
    obtain ⟨n, hn⟩ := hab
    rw [← hn]
    exact coverProjection_smul n b),
   isQuotientMap_quotient_mk'.continuous_iff.mpr coverProjection.continuous⟩

@[simp] private theorem exampleProjection_apply (a : Cover) :
    exampleProjection (quotMk a) = coverProjection a := rfl

private noncomputable def quotientAction (h : ActingGroup) : ExampleManifold → ExampleManifold :=
  Quotient.map' (h • ·) fun a b hab => by
    obtain ⟨n, hn⟩ := hab
    refine ⟨n, ?_⟩
    change n • (h • b) = h • a
    change n • b = a at hn
    rw [← smul_comm, hn]

noncomputable instance exampleAction : MulAction ActingGroup ExampleManifold where
  smul := quotientAction
  one_smul x := Quotient.inductionOn x fun a => by
    change quotMk ((1 : ActingGroup) • a) = quotMk a
    rw [one_smul]
  mul_smul h k x := Quotient.inductionOn x fun a => by
    change quotMk ((h * k) • a) = quotMk (h • (k • a))
    rw [mul_smul]

@[simp] private theorem quotientAction_apply (h : ActingGroup) (v : Cover) :
    h • quotMk v = quotMk (h • v) := rfl

instance exampleActionTransitive : MulAction.IsPretransitive ActingGroup ExampleManifold where
  exists_smul_eq a b := by
    obtain ⟨a, rfl⟩ := quotMk_surjective a
    obtain ⟨b, rfl⟩ := quotMk_surjective b
    obtain ⟨h, rfl⟩ := MulAction.IsPretransitive.exists_smul_eq (M := ActingGroup) a b
    exact ⟨h, rfl⟩

instance exampleActionContinuous : ContinuousSMul ActingGroup ExampleManifold where
  continuous_smul := by
    have hq : IsOpenQuotientMap quotMk := MulAction.isOpenQuotientMap_quotientMk
    have hq' := (Homeomorph.refl ActingGroup).isOpenQuotientMap.prodMap hq
    apply hq'.isQuotientMap.continuous_iff.mpr
    change Continuous (fun p : ActingGroup × Cover => quotMk (p.1 • p.2))
    exact quotMk_continuous.comp continuous_smul

private noncomputable def modelEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) (h : Module.finrank ℝ E = n) :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, h])

private noncomputable def sphereHomeo : QuaternionSphere ≃ₜ Metric.sphere (0 : Quaternion ℝ) 1 :=
  Homeomorph.setCongr (by ext x; change ‖x‖ = 1 ↔ dist x 0 = 1; rw [dist_zero_right])

private instance quaternionDimFact : Fact (Module.finrank ℝ (Quaternion ℝ) = 3 + 1) := ⟨quaternionRank⟩

private noncomputable def exampleFGEquiv (x : Cover) [SimplyConnectedSpace Cover] :
    FundamentalGroup ExampleManifold (quotMk x) ≃* DiscreteLatticeᵐᵒᵖ :=
  covering.fundamentalGroupEquiv ⟨x, rfl⟩

end MO410058

open Set Filter Topology
open scoped unitInterval

namespace MO410058

private def pathIn {X : Type*} [TopologicalSpace X] {s : Set X} {a b : X}
    (p : Path a b) (hs : ∀ t, p t ∈ s) (ha : a ∈ s) (hb : b ∈ s) :
    Path (⟨a, ha⟩ : s) ⟨b, hb⟩ where
  toFun t := ⟨p t, hs t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private theorem homotopic_of_in_simplyConnected {X : Type*} [TopologicalSpace X] {s : Set X}
    (hS : IsSimplyConnected s) {a b : X} {p q : Path a b}
    (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s) : p.Homotopic q := by
  haveI := hS.simplyConnectedSpace
  have ha : a ∈ s := p.source ▸ hp 0
  have hb : b ∈ s := p.target ▸ hp 1
  have H := SimplyConnectedSpace.paths_homotopic (pathIn p hp ha hb) (pathIn q hq ha hb)
  obtain ⟨F⟩ := H
  have h₁ : (pathIn p hp ha hb).map continuous_subtype_val = p := by ext t; rfl
  have h₂ : (pathIn q hq ha hb).map continuous_subtype_val = q := by ext t; rfl
  exact ⟨(F.map ⟨Subtype.val, continuous_subtype_val⟩).cast h₁ h₂⟩

private theorem two_open_simplyConnected {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {s t : Set X} (hs : IsOpen s) (ht : IsOpen t) (hu : s ∪ t = univ)
    (hS : IsSimplyConnected s) (hT : IsSimplyConnected t)
    (hi : IsPathConnected (s ∩ t)) : SimplyConnectedSpace X := by
  classical
  obtain ⟨b, hb⟩ := hi.nonempty
  have based (p : Path b b) : p.Homotopic (Path.refl b) := by
    let V : Bool → Set X := fun k => if k then t else s
    have vo : ∀ k, IsOpen (V k) := by intro k; cases k <;> simp [V, hs, ht]
    have hV : ∀ k, IsSimplyConnected (V k) := by
      intro k
      cases k
      · exact hS
      · exact hT
    have hc : univ ⊆ ⋃ k, (p : I → X) ⁻¹' (V k) := by
      intro u _
      have hx : p u ∈ s ∪ t := by rw [hu]; trivial
      rcases hx with hx | hx
      · exact mem_iUnion.mpr ⟨false, hx⟩
      · exact mem_iUnion.mpr ⟨true, hx⟩
    obtain ⟨u, hu0, hum, ⟨n, hn⟩, huv⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (fun k => (vo k).preimage p.continuous) hc
    have paths (x : X) : ∃ q : Path b x, ∀ k : Bool, x ∈ V k → ∀ r, q r ∈ V k := by
      by_cases hx : x ∈ s ∩ t
      · obtain ⟨q, hq⟩ := hi.joinedIn b hb x hx
        refine ⟨q, ?_⟩
        intro k _ r
        cases k
        · exact (hq r).1
        · exact (hq r).2
      · have hxU : x ∈ s ∪ t := by rw [hu]; trivial
        rcases hxU with hxS | hxT
        · obtain ⟨q, hq⟩ := hS.isPathConnected.joinedIn b hb.1 x hxS
          refine ⟨q, ?_⟩
          intro k hk r
          cases k
          · exact hq r
          · exact False.elim (hx ⟨hxS, hk⟩)
        · obtain ⟨q, hq⟩ := hT.isPathConnected.joinedIn b hb.2 x hxT
          refine ⟨q, ?_⟩
          intro k hk r
          cases k
          · exact False.elim (hx ⟨hk, hxT⟩)
          · exact hq r
    choose q hq using fun m : ℕ => paths (p (u m))
    have hb0 : b = p (u 0) := by rw [hu0, p.source]
    have hpref : ∀ m : ℕ, ((p.subpath (u 0) (u m)).cast hb0 rfl).Homotopic (q m) := by
      intro m
      induction m with
      | zero =>
        have h0 : ((p.subpath (u 0) (u 0)).cast hb0 rfl) = (Path.refl (p (u 0))).cast hb0 rfl := by
          rw [Path.subpath_self]
        rw [h0]
        apply homotopic_of_in_simplyConnected hS
        · intro r
          change p (u 0) ∈ s
          rw [← hb0]
          exact hb.1
        · exact hq 0 false (hb0 ▸ hb.1)
      | succ m ih =>
        obtain ⟨k, hk⟩ := huv m
        have hu₁ := hum (Nat.le_succ m)
        have hq₁ := hq m k (hk ⟨le_rfl, hu₁⟩)
        have hq₂ := hq (m+1) k (hk ⟨hu₁, le_rfl⟩)
        have hid : ∀ r, p.subpath (u m) (u (m+1)) r ∈ V k := by
          intro r
          change p (Icc.convexComb (u m) (u (m+1)) r) ∈ V k
          apply hk
          rw [← uIcc_of_le hu₁, ← Path.range_subpathAux]
          exact mem_range_self r
        have hstep : ((q m).trans (p.subpath (u m) (u (m+1)))).Homotopic (q (m+1)) := by
          apply homotopic_of_in_simplyConnected (hV k) _ hq₂
          intro r
          rcases Path.trans_range (q m) (p.subpath (u m) (u (m+1))) ▸
              (mem_range_self r : ((q m).trans (p.subpath (u m) (u (m+1)))) r ∈ _) with
            ⟨w, hw⟩ | ⟨w, hw⟩
          · exact hw ▸ hq₁ w
          · exact hw ▸ hid w
        have hprev : (((p.subpath (u 0) (u m)).cast hb0 rfl).trans
            (p.subpath (u m) (u (m+1)))).Homotopic ((p.subpath (u 0) (u (m+1))).cast hb0 rfl) := by
          -- Changing the initial endpoint does not change the path or its homotopy.
          have H := (Path.Homotopy.subpathTransSubpath p (u 0) (u m) (u (m+1))).pathCast hb0 rfl
          have he : (((p.subpath (u 0) (u m)).cast hb0 rfl).trans (p.subpath (u m) (u (m+1)))) =
              (((p.subpath (u 0) (u m)).trans (p.subpath (u m) (u (m+1)))).cast hb0 rfl) := by
            ext r
            rfl
          rw [he]
          exact ⟨H⟩
        exact hprev.symm.trans ((ih.hcomp (Path.Homotopic.refl _)).trans hstep)
    have hbn : b = p (u n) := by rw [hn n le_rfl, p.target]
    have hqn : ((q n).cast rfl hbn).Homotopic (Path.refl b) := by
      apply homotopic_of_in_simplyConnected hS
      · intro r
        exact hq n false (hbn ▸ hb.1) r
      · intro r
        exact hb.1
    have hh := hpref n
    have hh' : p.Homotopic ((q n).cast rfl hbn) := by
      have H := hh.pathCast rfl hbn
      have hEq : (((p.subpath (u 0) (u n)).cast hb0 rfl).cast rfl hbn) = p := by
        ext r
        change p (Icc.convexComb (u 0) (u n) r) = p r
        rw [hu0, hn n le_rfl, Icc.convexComb_zero_one]
      rwa [hEq] at H
    exact hh'.trans hqn
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, ?_⟩
  haveI : Subsingleton (FundamentalGroup X b) := by
    constructor
    intro a c
    induction a using Quotient.inductionOn with
    | _ a =>
      induction c using Quotient.inductionOn with
      | _ c => exact Quotient.sound ((based a).trans (based c).symm)
  intro x p
  let E := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (x₀ := x) (x₁ := b)
  have hh : (FundamentalGroup.fromPath ⟦p⟧ : FundamentalGroup X x) =
      FundamentalGroup.fromPath ⟦Path.refl x⟧ := E.injective (Subsingleton.elim _ _)
  exact Quotient.eq.mp (show (⟦p⟧ : Path.Homotopic.Quotient x x) = ⟦Path.refl x⟧ from hh)

end MO410058

namespace MO410058

private theorem quaternionSphereSimplyConnected : SimplyConnectedSpace QuaternionSphere := by
  haveI := quaternionSpherePathConnected
  let X := Metric.sphere (0 : Quaternion ℝ) 1
  haveI : PathConnectedSpace X := sphereHomeo.surjective.pathConnectedSpace sphereHomeo.continuous
  suffices hh : SimplyConnectedSpace X by
    letI := hh
    exact sphereHomeo.toHomotopyEquiv.simplyConnectedSpace
  let n : X := sphereHomeo 1
  let s : X := -n
  have hns : n ≠ s := ne_neg_of_mem_unit_sphere ℝ n
  let U : Set X := {n}ᶜ
  let V : Set X := {s}ᶜ
  have hX : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x = n
    · exact Or.inr (by simpa [V, h] using hns)
    · exact Or.inl (by simpa [U] using h)
  have port (a : X) : IsSimplyConnected ({a}ᶜ : Set X) := by
    let e := stereographic' 3 a
    let h₁ : ({a}ᶜ : Set X) ≃ₜ e.source := Homeomorph.setCongr (stereographic'_source a).symm
    let h₂ : e.target ≃ₜ EuclideanSpace ℝ (Fin 3) :=
      (Homeomorph.setCongr (stereographic'_target a)).trans (Homeomorph.Set.univ _)
    exact (h₁.trans (e.toHomeomorphSourceTarget.trans h₂)).toHomotopyEquiv.simplyConnectedSpace
  apply two_open_simplyConnected (isOpen_compl_singleton) (isOpen_compl_singleton) hX
    (port n) (port s)
  let e := stereographic' 3 n
  have hsource : e.source = U := stereographic'_source n
  have hs : s ∈ e.source := by rw [hsource]; exact fun h => hns (Set.mem_singleton_iff.mp h).symm
  have htrg : e.target = univ := stereographic'_target n
  have hcont : Continuous e.symm := continuousOn_univ.mp (htrg ▸ e.continuousOn_symm)
  have hI : e.symm '' ({e s}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) = U ∩ V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have ht : y ∈ e.target := htrg.symm ▸ trivial
      refine ⟨hsource ▸ e.map_target ht, ?_⟩
      intro h
      apply hy
      change e.symm y = s at h
      exact (e.right_inv ht).symm.trans (congrArg e h)
    · rintro ⟨hx, hx'⟩
      have hs' : x ∈ e.source := hsource.symm ▸ hx
      refine ⟨e x, ?_, e.left_inv hs'⟩
      intro h
      apply hx'
      change e x = e s at h
      exact e.injOn hs' hs h
  rw [← hI]
  exact (isPathConnected_compl_singleton_of_one_lt_rank (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num) (e s)).image hcont

private theorem productSimplyConnected {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y) := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, ?_⟩
  intro x p
  obtain ⟨h₁⟩ := SimplyConnectedSpace.paths_homotopic (p.map continuous_fst) (Path.refl x.1)
  obtain ⟨h₂⟩ := SimplyConnectedSpace.paths_homotopic (p.map continuous_snd) (Path.refl x.2)
  refine ⟨{ toFun := fun z => (h₁ z, h₂ z)
            continuous_toFun := h₁.continuous.prodMk h₂.continuous
            map_zero_left := fun t => Prod.ext (h₁.apply_zero t) (h₂.apply_zero t)
            map_one_left := fun t => Prod.ext (h₁.apply_one t) (h₂.apply_one t)
            prop' := ?_ }⟩
  intro a t ht
  rcases ht with rfl | rfl
  · change (h₁ (a, 0), h₂ (a, 0)) = p 0
    rw [p.source, h₁.source, h₂.source]
  · change (h₁ (a, 1), h₂ (a, 1)) = p 1
    rw [p.target, h₁.target, h₂.target]

private theorem coverSimplyConnected : SimplyConnectedSpace Cover := by
  haveI := quaternionSphereSimplyConnected
  exact productSimplyConnected

end MO410058

open Set Filter Topology
open scoped Manifold ContDiff Topology

namespace MO410058

-- Use the open quaternion units as the Lie group acting on the sphere by normalization.
abbrev GenuineGroup := Heis × (Quaternion ℝ)ˣ
abbrev AmbientGroup := Heis × Quaternion ℝ

private noncomputable def chartLinear : AmbientGroup ≃L[ℝ] EuclideanSpace ℝ (Fin 9) :=
  modelEquiv AmbientGroup 9 (by rw [Module.finrank_prod, quaternionRank, finrank_euclideanSpace_fin])

private def ambientPair (x : GenuineGroup) : AmbientGroup := (x.1, x.2.val)

private noncomputable def groupCoordinate : GenuineGroup → EuclideanSpace ℝ (Fin 9) :=
  chartLinear ∘ ambientPair

private theorem groupCoordinate_open : IsOpenEmbedding groupCoordinate :=
  chartLinear.toHomeomorph.isOpenEmbedding.comp
    ((IsOpenEmbedding.id (X := Heis)).prodMap Units.isOpenEmbedding_val)

noncomputable instance genuineGroupChart : ChartedSpace (EuclideanSpace ℝ (Fin 9)) GenuineGroup :=
  groupCoordinate_open.singletonChartedSpace

private noncomputable def ambientMul (ab : AmbientGroup × AmbientGroup) : AmbientGroup :=
  (heisMul ab.1.1 ab.2.1, ab.1.2 * ab.2.2)

private theorem ambientMul_smooth : ContDiff ℝ ∞ ambientMul := by
  have h₁ : ContDiff ℝ ∞ (fun ab : AmbientGroup × AmbientGroup => (ab.1.1, ab.2.1)) := by fun_prop
  exact (smooth_heisMul.comp h₁).prodMk (by fun_prop)

private noncomputable def ambientInv (x : AmbientGroup) : AmbientGroup := (heisInv x.1, Ring.inverse x.2)

private theorem ambientInv_smooth (x : GenuineGroup) : ContDiffAt ℝ ∞ ambientInv (ambientPair x) := by
  have hi : ContDiffAt ℝ ∞ (Ring.inverse : Quaternion ℝ → Quaternion ℝ) x.2.val :=
    contDiffAt_ringInverse ℝ x.2
  exact (smooth_heisInv.contDiffAt.comp _ contDiff_fst.contDiffAt).prodMk
    (hi.comp (ambientPair x) contDiff_snd.contDiffAt)

private theorem ambientPair_mul (x y : GenuineGroup) :
    ambientPair (x*y) = ambientMul (ambientPair x, ambientPair y) := rfl

private theorem ambientPair_inv (x : GenuineGroup) : ambientPair x⁻¹ = ambientInv (ambientPair x) := by
  apply Prod.ext
  · rfl
  · exact (Ring.inverse_unit x.2).symm

private noncomputable def unitNormalize : (Quaternion ℝ)ˣ →* QuaternionSphere where
  toFun x := ⟨‖x.val‖⁻¹ • x.val, by
    have hz : 0 < ‖x.val‖ := norm_pos_iff.mpr (Units.ne_zero x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz), inv_mul_cancel₀ hz.ne']⟩
  map_one' := by
    apply Subtype.ext
    change ‖(1 : Quaternion ℝ)‖⁻¹ • (1 : Quaternion ℝ) = 1
    rw [norm_one, inv_one, one_smul]
  map_mul' x y := by
    apply Subtype.ext
    change ‖x.val*y.val‖⁻¹ • (x.val*y.val) = (‖x.val‖⁻¹ • x.val)*(‖y.val‖⁻¹ • y.val)
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, norm_mul, mul_inv_rev, mul_comm ‖y.val‖⁻¹]

private theorem unitNormalize_continuous : Continuous unitNormalize := by
  apply Continuous.subtype_mk
  have hq : Continuous (Units.val : (Quaternion ℝ)ˣ → Quaternion ℝ) := Units.continuous_val
  exact (hq.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (Units.ne_zero x))).smul hq

private theorem unitNormalize_surj : Function.Surjective unitNormalize := by
  intro q
  refine ⟨Units.mk0 q.val (quaternion_ne_zero q), Subtype.ext ?_⟩
  change ‖q.val‖⁻¹ • q.val = q.val
  rw [q.property, inv_one, one_smul]

private noncomputable def genuineActionHom : GenuineGroup →* ActingGroup :=
  (MonoidHom.id Heis).prodMap unitNormalize

private theorem genuineActionHom_continuous : Continuous genuineActionHom :=
  continuous_fst.prodMk (unitNormalize_continuous.comp continuous_snd)

noncomputable instance genuineExampleAction : MulAction GenuineGroup ExampleManifold :=
  MulAction.compHom ExampleManifold genuineActionHom

instance genuineExampleActionContinuous : ContinuousSMul GenuineGroup ExampleManifold :=
  MulAction.continuousSMul_compHom genuineActionHom_continuous

instance genuineExampleActionTransitive : MulAction.IsPretransitive GenuineGroup ExampleManifold where
  exists_smul_eq a b := by
    obtain ⟨g, hg⟩ := MulAction.IsPretransitive.exists_smul_eq (M := ActingGroup) a b
    obtain ⟨q, hq⟩ := unitNormalize_surj g.2
    refine ⟨(g.1, q), ?_⟩
    change (g.1, unitNormalize q) • a = b
    rw [hq]
    exact hg

end MO410058

open Set Filter Topology
open scoped unitInterval

namespace MO410058

abbrev ParameterCircle := AddCircle (1 : ℝ)
abbrev ParameterTorus := Fin 4 → ParameterCircle

private instance periodOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def parameterLoop : Path (0 : ParameterCircle) 0 where
  toFun t := (t.val : ParameterCircle)
  continuous_toFun := (AddCircle.continuous_mk' 1).comp continuous_subtype_val
  source' := AddCircle.coe_zero (1 : ℝ)
  target' := by simpa using AddCircle.coe_period (1 : ℝ)

private noncomputable def loopMap {Y : Type*} [TopologicalSpace Y] {x : Y} (p : Path x x) :
    C(ParameterCircle, Y) :=
  ⟨AddCircle.liftIco 1 0 p.extend,
    AddCircle.liftIco_zero_continuous (by simp) p.continuous_extend.continuousOn⟩

private theorem loopMap_zero {Y : Type*} [TopologicalSpace Y] {x : Y} (p : Path x x) :
    loopMap p 0 = x := by
  change AddCircle.liftIco 1 0 p.extend ((0 : ℝ) : ParameterCircle) = x
  rw [AddCircle.liftIco_zero_coe_apply (show (0 : ℝ) ∈ Ico 0 1 by simp)]
  simp

private theorem parameterLoop_map {Y : Type*} [TopologicalSpace Y] {x : Y} (p : Path x x) :
    ((parameterLoop.map (loopMap p).continuous).cast (loopMap_zero p).symm (loopMap_zero p).symm) = p := by
  ext t
  change AddCircle.liftIco 1 0 p.extend (t.val : ParameterCircle) = p t
  by_cases ht : (t : ℝ) = 1
  · have h : t = 1 := Subtype.ext ht
    subst t
    change loopMap p ((1 : ℝ) : ParameterCircle) = p 1
    rw [AddCircle.coe_period, loopMap_zero, p.target]
  · rw [AddCircle.liftIco_zero_coe_apply ⟨t.property.1, lt_of_le_of_ne t.property.2 ht⟩]
    exact Path.extend_apply p t.property

private noncomputable def coordinateCircle (i : Fin 4) : C(ParameterCircle, ParameterTorus) :=
  ⟨fun z j => if i = j then z else 0, by
    apply continuous_pi
    intro j
    by_cases h : i = j
    · simp only [h, if_true]
      exact continuous_id
    · simpa only [h, if_false] using (continuous_const : Continuous (fun _ : ParameterCircle => (0 : ParameterCircle)))⟩

end MO410058

open Set Filter Topology
open scoped Topology

namespace MO410058

instance baseLatticeAction : MulAction DiscreteLattice Base where
  smul n a := latticeBase n + a
  one_smul a := by change latticeBase 1 + a = a; rw [latticeBase_one, zero_add]
  mul_smul n m a := by
    change latticeBase (n*m) + a = latticeBase n + (latticeBase m + a)
    rw [latticeBase_mul, add_assoc]

instance baseActionContinuous : ContinuousConstSMul DiscreteLattice Base where
  continuous_const_smul n := continuous_const.add continuous_id

private noncomputable def baseExp : C(Base, Torus) :=
  ⟨fun a i => Circle.exp (a i * (2 * Real.pi)), by
    apply continuous_pi
    intro i
    exact Circle.exp.continuous.comp ((continuous_apply i).mul continuous_const)⟩

private theorem baseExp_openQuotient : IsOpenQuotientMap baseExp := by
  have h : IsOpenQuotientMap Circle.exp :=
    ⟨Circle.exp_surjective, Circle.exp.continuous, Circle.isCoveringMap_exp.isOpenMap⟩
  have he : (2 * Real.pi) ≠ 0 := by positivity
  let r := Homeomorph.mulRight₀ (2 * Real.pi) he
  have hh : IsOpenQuotientMap (fun x : ℝ => Circle.exp (x * (2 * Real.pi))) :=
    h.comp r.isOpenQuotientMap
  exact IsOpenQuotientMap.piMap (fun _ : Fin 4 => hh)

private theorem baseExp_eq_orbit (a b : Base) : baseExp a = baseExp b ↔ a ∈ MulAction.orbit DiscreteLattice b := by
  constructor
  · intro h
    have H (i : Fin 4) := Circle.exp_eq_exp.mp (congrFun h i)
    choose n hn using H
    refine ⟨Multiplicative.ofAdd n, ?_⟩
    funext i
    change (n i : ℝ) + b i = a i
    have hπ : (2 * Real.pi) ≠ 0 := by positivity
    apply (mul_left_inj' hπ).mp
    rw [add_mul]
    linarith only [hn i]
  · rintro ⟨n, hn⟩
    replace hn : latticeBase n + b = a := hn
    rw [← hn]
    exact coverProjection_smul n (b, (1 : QuaternionSphere))

private theorem disjoint_base (a : Base) : ∃ U ∈ 𝓝 a,
    ∀ n : DiscreteLattice, ((n • ·) '' U ∩ U).Nonempty → n = 1 := by
  refine ⟨Metric.ball a (1 / 3), Metric.ball_mem_nhds _ (by norm_num), ?_⟩
  intro n hn
  obtain ⟨v, ⟨w, hw, hvw⟩, hv⟩ := hn
  have hx : latticeBase n = (v - a) + (a - w) := by
    have h : latticeBase n + w = v := hvw
    rw [← h]
    abel
  have hnorm : ‖latticeBase n‖ < 1 := by
    rw [hx]
    have hv' : ‖v - a‖ < 1 / 3 := Metric.mem_ball.mp hv
    have hw' : ‖w - a‖ < 1 / 3 := Metric.mem_ball.mp hw
    have hw'' : ‖a - w‖ < 1 / 3 := by rwa [norm_sub_rev]
    exact (norm_add_le _ _).trans_lt (by linarith)
  apply Multiplicative.toAdd.injective
  funext i
  have hi := (norm_le_pi_norm (latticeBase n) i).trans_lt hnorm
  rw [Real.norm_eq_abs, abs_lt] at hi
  have h₁ : -(1 : ℝ) < ((n.toAdd i : ℤ) : ℝ) := hi.1
  have h₂ : ((n.toAdd i : ℤ) : ℝ) < 1 := hi.2
  have h₁' : -(1 : ℤ) < n.toAdd i := by exact_mod_cast h₁
  have h₂' : n.toAdd i < (1 : ℤ) := by exact_mod_cast h₂
  change n.toAdd i = 0
  omega

private theorem baseCovering : IsQuotientCoveringMap baseExp DiscreteLattice where
  __ := baseExp_openQuotient.isQuotientMap
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := baseExp_eq_orbit _ _
  disjoint := disjoint_base

end MO410058

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace MO410058

private def axis (j : Fin 4) : Base := Pi.single j 1

private noncomputable def partialCoord (f : Base → ℝ) (i : Fin 4) (x : Base) : ℝ :=
  fderiv ℝ f x (axis i)

private noncomputable def curl (u : Fin 4 → Base → ℝ) (i j : Fin 4) (x : Base) : ℝ :=
  partialCoord (u j) i x - partialCoord (u i) j x

private noncomputable def pf (c : Fin 4 → Fin 4 → ℝ) : ℝ :=
  c 0 1 * c 2 3 - c 0 2 * c 1 3 + c 0 3 * c 1 2

private lemma periodicPartial {f : Base → ℝ} (hf : Differentiable ℝ f)
    (hp : ∀ i x, f (x + axis i) = f x) (j i : Fin 4) (x : Base) :
    partialCoord f j (x + axis i) = partialCoord f j x := by
  have h := (hf (x + axis i)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (axis i))
  have he : f ∘ (fun y => y + axis i) = f := funext (hp i)
  change HasFDerivAt (f ∘ fun y => y + axis i)
    ((fderiv ℝ f (x + axis i)).comp (ContinuousLinearMap.id ℝ Base)) x at h
  rw [he, ContinuousLinearMap.comp_id] at h
  exact DFunLike.congr_fun h.fderiv.symm (axis j)

private lemma periodicDivergence {F : Fin 4 → Base → ℝ}
    (hF : ∀ i, ContDiff ℝ 1 (F i))
    (hp : ∀ i x, F i (x+axis i) = F i x) :
    (∫ x in Icc (0 : Base) 1, ∑ i, partialCoord (F i) i x) = 0 := by
  have hc : Continuous (fun x => ∑ i, partialCoord (F i) i x) :=
    continuous_finsetSum _ (fun i _ => (hF i).continuous_fderiv_apply one_ne_zero |>.comp
      (continuous_id.prodMk continuous_const))
  change (∫ x in Icc (0 : Base) 1, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 0
  rw [MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' (0 : Base) 1 zero_le_one F
    (fun i x => fderiv ℝ (F i) x) ∅ Set.countable_empty
    (fun i => (hF i).continuous.continuousOn)
    (fun x _ i => ((hF i).differentiable one_ne_zero x).hasFDerivAt)
    (hc.continuousOn.integrableOn_compact isCompact_Icc)]
  apply Finset.sum_eq_zero
  intro i _
  apply sub_eq_zero.mpr
  congr 1
  funext y
  have he : i.insertNth (1 : ℝ) y = i.insertNth 0 y + axis i := by
    funext j
    by_cases h : j = i
    · subst j
      simp [axis]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
      simp [axis, Fin.succAbove_ne]
  change F i (i.insertNth (1 : ℝ) y) = F i (i.insertNth 0 y)
  rw [he, hp]

private lemma partialSmooth {f : Base → ℝ} (h : ContDiff ℝ 2 f) (j : Fin 4) :
    ContDiff ℝ 1 (partialCoord f j) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  exact hD.clm_apply contDiff_const

private lemma partialComm {f : Base → ℝ} (h : ContDiff ℝ 2 f) (x : Base) (i j : Fin 4) :
    partialCoord (partialCoord f j) i x = partialCoord (partialCoord f i) j x := by
  have hD : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  have hSymm := h.contDiffAt (x := x) |>.isSymmSndFDerivAt (by norm_num [minSmoothness])
  have hcalc (a b : Fin 4) : partialCoord (partialCoord f b) a x =
      fderiv ℝ (fderiv ℝ f) x (axis a) (axis b) := by
    have H := ((hD.differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (axis b) x)).fderiv
    change fderiv ℝ (fun y => (fderiv ℝ f y) (axis b)) x (axis a) = _
    rw [H]
    simp only [add_apply, zero_apply, ContinuousLinearMap.comp_zero,
      ContinuousLinearMap.flip_apply, zero_add]
  rw [hcalc, hcalc, hSymm]

private noncomputable def triCurrent (u : Fin 4 → Base → ℝ) (a b c : Fin 4) (x : Base) : ℝ :=
  u a x * curl u b c x - u b x * curl u a c x + u c x * curl u a b x

private noncomputable def primitiveCurrent (u : Fin 4 → Base → ℝ) : Fin 4 → Base → ℝ :=
  ![triCurrent u 1 2 3, fun x => -triCurrent u 0 2 3 x,
    triCurrent u 0 1 3, fun x => -triCurrent u 0 1 2 x]

private lemma curlSmooth {u : Fin 4 → Base → ℝ} (hu : ∀ i, ContDiff ℝ 2 (u i))
    (i j : Fin 4) : ContDiff ℝ 1 (curl u i j) :=
  (partialSmooth (hu j) i).sub (partialSmooth (hu i) j)

private lemma currentSmooth {u : Fin 4 → Base → ℝ} (hu : ∀ i, ContDiff ℝ 2 (u i))
    (i : Fin 4) : ContDiff ℝ 1 (primitiveCurrent u i) := by
  have hc (j : Fin 4) : ContDiff ℝ 1 (u j) := (hu j).of_le (by norm_num)
  have hm (i j k : Fin 4) : ContDiff ℝ 1 (fun x => u i x * curl u j k x) :=
    (hc i).mul (curlSmooth hu j k)
  fin_cases i
  · exact ((hm 1 2 3).sub (hm 2 1 3)).add (hm 3 1 2)
  · exact (((hm 0 2 3).sub (hm 2 0 3)).add (hm 3 0 2)).neg
  · exact ((hm 0 1 3).sub (hm 1 0 3)).add (hm 3 0 1)
  · exact (((hm 0 1 2).sub (hm 1 0 2)).add (hm 2 0 1)).neg

private lemma partialAdd {f g : Base → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 4) (x : Base) :
    partialCoord (fun y => f y + g y) i x = partialCoord f i x + partialCoord g i x := by
  rw [partialCoord, fderiv_fun_add (hf x) (hg x)]
  rfl

private lemma partialSub {f g : Base → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 4) (x : Base) :
    partialCoord (fun y => f y - g y) i x = partialCoord f i x - partialCoord g i x := by
  rw [partialCoord, fderiv_fun_sub (hf x) (hg x)]
  rfl

private lemma partialMul {f g : Base → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 4) (x : Base) :
    partialCoord (fun y => f y * g y) i x = partialCoord f i x * g x + f x * partialCoord g i x := by
  rw [partialCoord, fderiv_fun_mul (hf x) (hg x)]
  simp [partialCoord, mul_comm, add_comm]

private lemma partialNeg {f : Base → ℝ} (i : Fin 4) (x : Base) :
    partialCoord (fun y => -f y) i x = -partialCoord f i x := by
  rw [partialCoord, fderiv_fun_neg]
  rfl

set_option maxHeartbeats 600000 in
private lemma divergenceCurrent {u : Fin 4 → Base → ℝ} (hu : ∀ i, ContDiff ℝ 2 (u i)) (x : Base) :
    (∑ i, partialCoord (primitiveCurrent u i) i x) = 2 * pf (fun i j => curl u i j x) := by
  have hU (i : Fin 4) := (hu i).differentiable (by norm_num : (2 : ℕ∞ω) ≠ 0)
  have hC (i j : Fin 4) := (curlSmooth hu i j).differentiable one_ne_zero
  have hP (i j : Fin 4) := (partialSmooth (hu i) j).differentiable one_ne_zero
  have hM (i j k : Fin 4) : Differentiable ℝ (fun y => u i y * curl u j k y) :=
    (hU i).mul (hC j k)
  have hB (i j k : Fin 4) :
      partialCoord (curl u j k) i x = partialCoord (partialCoord (u k) j) i x -
        partialCoord (partialCoord (u j) k) i x := partialSub (hP k j) (hP j k) i x
  have triD (i a b c : Fin 4) : partialCoord (triCurrent u a b c) i x =
      (partialCoord (u a) i x * curl u b c x + u a x * partialCoord (curl u b c) i x) -
      (partialCoord (u b) i x * curl u a c x + u b x * partialCoord (curl u a c) i x) +
      (partialCoord (u c) i x * curl u a b x + u c x * partialCoord (curl u a b) i x) := by
    unfold triCurrent
    have H : Differentiable ℝ (fun y => u a y * curl u b c y - u b y * curl u a c y) :=
      (hM a b c).sub (hM b a c)
    rw [partialAdd H (hM c a b), partialSub (hM a b c) (hM b a c),
      partialMul (hU a) (hC b c), partialMul (hU b) (hC a c), partialMul (hU c) (hC a b)]
  rw [Fin.sum_univ_four]
  change partialCoord (triCurrent u 1 2 3) 0 x + partialCoord (fun y => -triCurrent u 0 2 3 y) 1 x +
    partialCoord (triCurrent u 0 1 3) 2 x + partialCoord (fun y => -triCurrent u 0 1 2 y) 3 x = _
  simp only [partialNeg, triD, hB, pf]
  simp only [partialComm (hu _) x 1 0, partialComm (hu _) x 2 0,
    partialComm (hu _) x 3 0, partialComm (hu _) x 2 1,
    partialComm (hu _) x 3 1, partialComm (hu _) x 3 2, curl]
  ring

private theorem integralCurlPf_zero {u : Fin 4 → Base → ℝ} (hu : ∀ i, ContDiff ℝ 2 (u i))
    (hper : ∀ i j x, u i (x + axis j) = u i x) :
    (∫ x in Icc (0 : Base) 1, pf (fun i j => curl u i j x)) = 0 := by
  have hc (i j k : Fin 4) (x : Base) : curl u i j (x + axis k) = curl u i j x := by
    unfold curl
    rw [periodicPartial ((hu j).differentiable (by norm_num)) (hper j),
      periodicPartial ((hu i).differentiable (by norm_num)) (hper i)]
  have hp (i : Fin 4) (x : Base) : primitiveCurrent u i (x+axis i) = primitiveCurrent u i x := by
    have H (a b c j : Fin 4) : triCurrent u a b c (x+axis j) = triCurrent u a b c x := by
      simp only [triCurrent, hper, hc]
    fin_cases i
    · exact H 1 2 3 0
    · exact congrArg Neg.neg (H 0 2 3 1)
    · exact H 0 1 3 2
    · exact congrArg Neg.neg (H 0 1 2 3)
  have h := periodicDivergence (currentSmooth hu) hp
  simp_rw [divergenceCurrent hu] at h
  rw [integral_const_mul] at h
  linarith

end MO410058

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace MO410058

private noncomputable def standardPotential (c : ℝ) (i : Fin 4) : Base →L[ℝ] ℝ :=
  ![c • ContinuousLinearMap.proj 2, c • ContinuousLinearMap.proj 3, 0, 0] i

private lemma standardPartial (c : ℝ) (i j : Fin 4) (x : Base) :
    partialCoord (standardPotential c j) i x = if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then c else 0 := by
  rw [partialCoord, ContinuousLinearMap.fderiv]
  fin_cases i <;> fin_cases j <;> simp [standardPotential, axis, Pi.single_apply]

private theorem integralCurlCross_zero {u : Fin 4 → Base → ℝ} (hu : ∀ i, ContDiff ℝ 2 (u i))
    (hp : ∀ i j x, u i (x + axis j) = u i x) :
    (∫ x in Icc (0 : Base) 1, (curl u 0 2 x + curl u 1 3 x)) = 0 := by
  let F : Fin 4 → Base → ℝ := ![u 2, u 3, fun x => -u 0 x, fun x => -u 1 x]
  have hF (i : Fin 4) : ContDiff ℝ 1 (F i) := by
    have H (i : Fin 4) := (hu i).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
    fin_cases i
    · exact H 2
    · exact H 3
    · exact (H 0).neg
    · exact (H 1).neg
  have hper (j : Fin 4) (x : Base) : F j (x + axis j) = F j x := by
    fin_cases j
    · exact hp 2 0 x
    · exact hp 3 1 x
    · exact congrArg Neg.neg (hp 0 2 x)
    · exact congrArg Neg.neg (hp 1 3 x)
  have h := periodicDivergence hF hper
  have he (x : Base) : (∑ i, partialCoord (F i) i x) = curl u 0 2 x + curl u 1 3 x := by
    rw [Fin.sum_univ_four]
    change partialCoord (u 2) 0 x + partialCoord (u 3) 1 x +
      partialCoord (fun y => -u 0 y) 2 x + partialCoord (fun y => -u 1 y) 3 x = _
    rw [partialNeg, partialNeg]
    unfold curl
    ring
  simpa only [he] using h

private theorem noTwistedPotential {A : Fin 4 → Base → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hA : ∀ i, ContDiff ℝ 2 (A i))
    (hper : ∀ i j x, A i (x + axis j) = A i x + standardPotential c i (axis j))
    (hflat : ∀ x, pf (fun i j => curl A i j x) = 0) : False := by
  let u : Fin 4 → Base → ℝ := fun i x => A i x - standardPotential c i x
  have hu (i : Fin 4) : ContDiff ℝ 2 (u i) := (hA i).sub (standardPotential c i).contDiff
  have hpu (i j : Fin 4) (x : Base) : u i (x + axis j) = u i x := by
    dsimp [u]
    rw [hper, map_add]
    ring
  have ha (i j : Fin 4) (x : Base) : partialCoord (A i) j x =
      partialCoord (u i) j x + partialCoord (standardPotential c i) j x := by
    have h := partialSub ((hA i).differentiable (by norm_num)) (standardPotential c i).differentiable j x
    change partialCoord (u i) j x = _ at h
    linarith
  have hshear (x : Base) : pf (fun i j => curl A i j x) =
      pf (fun i j => curl u i j x) + c * (curl u 0 2 x + curl u 1 3 x) - c^2 := by
    simp only [pf, curl, ha, standardPartial]
    norm_num [Fin.ext_iff]
    ring
  let J := Icc (0 : Base) 1
  let P (x : Base) := pf (fun i j => curl u i j x)
  let C (x : Base) := curl u 0 2 x + curl u 1 3 x
  have hP : Continuous P := by
    unfold P pf
    have hd (i j : Fin 4) := (curlSmooth hu i j).continuous
    fun_prop
  have hC : Continuous C := (curlSmooth hu 0 2).continuous.add (curlSmooth hu 1 3).continuous
  have hp0 : (∫ x in J, P x) = 0 := integralCurlPf_zero hu hpu
  have hc0 : (∫ x in J, C x) = 0 := integralCurlCross_zero hu hpu
  have hvol : volume J = 1 := by
    simpa [J] using (Real.volume_Icc_pi (a := (0 : Base)) (b := 1))
  have hconst : (∫ _ : Base in J, c^2) = c^2 := by
    rw [setIntegral_const]
    simp [measureReal_def, hvol]
  have hPint := hP.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc : IsCompact J)
  have hCint := hC.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc : IsCompact J)
  have hCint' := hCint.const_mul c
  have hComb := hPint.add hCint'
  have he (x : Base) : P x + c * C x = c^2 := by
    have h := (hflat x).symm.trans (hshear x)
    change 0 = P x + c * C x - c^2 at h
    linarith
  have h := calc
    (0 : ℝ) = (∫ x in J, P x) + c * ∫ x in J, C x := by rw [hp0, hc0]; ring
    _ = ∫ x in J, P x + c * C x := by rw [integral_add hPint hCint', integral_const_mul]
    _ = c^2 := by simp_rw [he]; exact hconst
  exact hc (by nlinarith [sq_pos_of_ne_zero hc])

-- A skew form evaluated on four linearly dependent vectors has square zero.
private theorem skewPf_zero_of_kernel (a b c d e f x y z w : ℝ)
    (hx : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0)
    (h₀ : a*y+b*z+c*w=0) (h₁ : -a*x+d*z+e*w=0)
    (h₂ : -b*x-d*y+f*w=0) (h₃ : -c*x-e*y-f*z=0) : a*f-b*e+c*d = 0 := by
  have Hx : (a*f-b*e+c*d)*x=0 := by linear_combination -f*h₁ + e*h₂ - d*h₃
  have Hy : (a*f-b*e+c*d)*y=0 := by linear_combination f*h₀ - c*h₂ + b*h₃
  have Hz : (a*f-b*e+c*d)*z=0 := by linear_combination -e*h₀ + c*h₁ - a*h₃
  have Hw : (a*f-b*e+c*d)*w=0 := by linear_combination d*h₀ - b*h₁ + a*h₂
  rcases hx with hx | hy | hz | hw
  · exact (mul_eq_zero.mp Hx).resolve_right hx
  · exact (mul_eq_zero.mp Hy).resolve_right hy
  · exact (mul_eq_zero.mp Hz).resolve_right hz
  · exact (mul_eq_zero.mp Hw).resolve_right hw

end MO410058

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace InnerProductSpace

namespace MO410058

abbrev QField := Quaternion ℝ

private noncomputable def velocity (Q : Base → QField) (i : Fin 4) (x : Base) : QField :=
  fderiv ℝ Q x (axis i)

private noncomputable def contactPotential (Q : Base → QField) (J : QField) (i : Fin 4) (x : Base) : ℝ :=
  inner ℝ (velocity Q i x) (Q x * J)

private theorem velocityDerivative {Q : Base → QField} (hQ : ContDiff ℝ ∞ Q) (i : Fin 4) (x : Base) :
    HasFDerivAt (velocity Q i) ((fderiv ℝ (fderiv ℝ Q) x).flip (axis i)) x := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ Q) := hQ.fderiv_right (by simp)
  have h := ((hD.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const (axis i) x))
  change HasFDerivAt (fun y => (fderiv ℝ Q y) (axis i)) _ x
  exact h.congr_fderiv (by rw [ContinuousLinearMap.comp_zero, zero_add])

private theorem contactPotential_contDiff {Q : Base → QField} (hQ : ContDiff ℝ ∞ Q) (J : QField)
    (i : Fin 4) : ContDiff ℝ 2 (contactPotential Q J i) := by
  have h2 : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hD : ContDiff ℝ 2 (fderiv ℝ Q) := (hQ.fderiv_right (m := ∞) (by simp)).of_le h2
  have hv : ContDiff ℝ 2 (velocity Q i) := hD.clm_apply contDiff_const
  have hJ : ContDiff ℝ 2 (fun x => Q x * J) := (hQ.of_le h2).mul contDiff_const
  exact hv.inner ℝ hJ

private theorem contact_curl {Q : Base → QField} (hQ : ContDiff ℝ ∞ Q) (J : QField) (x : Base)
    (i j : Fin 4) : curl (contactPotential Q J) i j x =
      inner ℝ (velocity Q j x) (velocity Q i x * J) - inner ℝ (velocity Q i x) (velocity Q j x * J) := by
  have hD := (hQ.differentiable (by simp) x).hasFDerivAt.mul_const' J
  have hh (a b : Fin 4) : partialCoord (contactPotential Q J a) b x =
      inner ℝ (velocity Q a x) (velocity Q b x * J) +
        inner ℝ (fderiv ℝ (fderiv ℝ Q) x (axis b) (axis a)) (Q x * J) := by
    have H := (velocityDerivative hQ a x).inner ℝ hD
    change fderiv ℝ (fun y => inner ℝ (velocity Q a y) (Q y * J)) x (axis b) = _
    rw [H.fderiv]
    rfl
  have h2 : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hsymm := hQ.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simpa [minSmoothness] using h2)
  rw [curl, hh, hh, hsymm (axis i) (axis j)]
  ring

private theorem tangentVelocity {Q : Base → QField} (hQ : ContDiff ℝ ∞ Q)
    (hn : ∀ x, ‖Q x‖ = 1) (x : Base) (i : Fin 4) :
    velocity Q i x ∈ (ℝ ∙ Q x)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  have hd := (hQ.differentiable (by simp) x).hasFDerivAt
  have hh := DFunLike.congr_fun (hd.inner ℝ hd).fderiv (axis i)
  have he : (fun y => inner ℝ (Q y) (Q y)) = fun _ => (1 : ℝ) := by
    funext y
    simp [real_inner_self_eq_norm_sq, hn]
  rw [he] at hh
  have hz : fderiv ℝ (fun _ : Base => (1 : ℝ)) x = 0 := (hasFDerivAt_const (1 : ℝ) x).fderiv
  rw [hz, zero_apply] at hh
  change 0 = inner ℝ (Q x) (velocity Q i x) + inner ℝ (velocity Q i x) (Q x) at hh
  rw [real_inner_comm (velocity Q i x) (Q x)] at hh
  linarith

private theorem pfBilin_vanish {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ u v, B v u = - B u v)
    (v : Fin 4 → E) (hv : ¬ LinearIndependent ℝ v) : pf (fun i j => B (v i) (v j)) = 0 := by
  classical
  rw [Fintype.linearIndependent_iff] at hv
  push_neg at hv
  obtain ⟨c, hc, j, hj⟩ := hv
  have hc' : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 := by
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr (Or.inl hj))
    · exact Or.inr (Or.inr (Or.inr hj))
  have hd (u : E) : B u u = 0 := by linarith [hB u u]
  have he (i : Fin 4) : ∑ j, c j * B (v i) (v j) = 0 := by
    have h := congrArg (B (v i)) hc
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using h
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  simp only [Fin.sum_univ_four, hd, mul_zero, zero_add, add_zero,
    hB (v 0) (v 1), hB (v 0) (v 2), hB (v 0) (v 3), hB (v 1) (v 2), hB (v 1) (v 3),
    hB (v 2) (v 3)] at h0 h1 h2 h3
  exact skewPf_zero_of_kernel _ _ _ _ _ _ _ _ _ _ hc'
    (by linear_combination h0) (by linear_combination h1) (by linear_combination h2) (by linear_combination h3)

private theorem contactPf_zero {Q : Base → QField} (hQ : ContDiff ℝ ∞ Q)
    (hn : ∀ x, ‖Q x‖ = 1) (J : QField) (x : Base) :
    pf (fun i j => curl (contactPotential Q J) i j x) = 0 := by
  let E := (ℝ ∙ Q x)ᗮ
  let v (i : Fin 4) : E := ⟨velocity Q i x, tangentVelocity hQ hn x i⟩
  have hnz : Q x ≠ 0 := by intro h; simpa [h] using hn x
  have hdim : Module.finrank ℝ E = 3 := Submodule.finrank_orthogonal_span_singleton hnz
  have hdep : ¬ LinearIndependent ℝ v := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [Fintype.card_fin, hdim] at hh
    omega
  let Jm : QField →L[ℝ] QField := (ContinuousLinearMap.mul ℝ QField).flip J
  let M : E →L[ℝ] QField := E.subtypeL
  let R := Jm.comp M
  let L : E →L[ℝ] E →L[ℝ] ℝ :=
    (((ContinuousLinearMap.compL ℝ E QField ℝ).flip M).comp ((innerSL ℝ).comp R))
  let B := L - L.flip
  have hb (a b : E) : B a b = inner ℝ (b : QField) ((a : QField) * J) -
      inner ℝ (a : QField) ((b : QField) * J) := by
    change inner ℝ ((a : QField) * J) (b : QField) - inner ℝ ((b : QField) * J) (a : QField) = _
    rw [real_inner_comm ((a : QField) * J), real_inner_comm ((b : QField) * J)]
  have hskew : ∀ a b, B b a = -B a b := by intro a b; rw [hb, hb]; ring
  have heq : (fun i j => curl (contactPotential Q J) i j x) = fun i j => B (v i) (v j) := by
    funext i j
    rw [contact_curl hQ, hb]
  rw [heq]
  exact pfBilin_vanish B hskew v hdep

private theorem contactCannotHaveTwist {Q : Base → QField} (hQ : ContDiff ℝ ∞ Q)
    (hn : ∀ x, ‖Q x‖ = 1) (J : QField) {c : ℝ} (hc : c ≠ 0)
    (hper : ∀ i j x, contactPotential Q J i (x + axis j) =
      contactPotential Q J i x + standardPotential c i (axis j)) : False :=
  noTwistedPotential hc (contactPotential_contDiff hQ J) hper (contactPf_zero hQ hn J)

end MO410058

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace MO410058

private noncomputable def phaseValue (t : ℝ) : QField := (phase t).val
private noncomputable def imaginaryUnit : QField := Quaternion.ofComplex Complex.I

private theorem phaseValue_formula (t : ℝ) : phaseValue t =
    Quaternion.ofComplex (Complex.exp ((t * (2 * Real.pi) : ℝ) * Complex.I)) := rfl

private theorem phaseValue_norm (t : ℝ) : ‖phaseValue t‖ = 1 := (phase t).property

private theorem imaginaryUnit_norm : ‖imaginaryUnit‖ = 1 := by
  change Real.sqrt (Quaternion.normSq (Quaternion.ofComplex Complex.I)) = 1
  rw [Quaternion.normSq_def]
  norm_num

private theorem phaseValue_imaginaryComm (t : ℝ) : phaseValue t * imaginaryUnit = imaginaryUnit * phaseValue t := by
  rw [phaseValue_formula, imaginaryUnit, ← map_mul, ← map_mul, mul_comm]

private theorem phaseValue_derivative (t : ℝ) :
    HasDerivAt phaseValue ((2 * Real.pi) • (phaseValue t * imaginaryUnit)) t := by
  have h₀ : HasDerivAt (fun x : ℝ => x * (2 * Real.pi)) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).mul_const (2 * Real.pi)
  have h₁ := (h₀.ofReal_comp.mul_const Complex.I).cexp
  let L : ℂ →L[ℝ] QField := Quaternion.ofComplex.toLinearMap.toContinuousLinearMap
  have h₂ := L.hasFDerivAt.comp_hasDerivAt t h₁
  have he : Complex.exp ((t * (2 * Real.pi) : ℝ) * Complex.I) * ((2 * Real.pi : ℝ) * Complex.I) =
      (2 * Real.pi) • (Complex.exp ((t * (2 * Real.pi) : ℝ) * Complex.I) * Complex.I) := by
    rw [Complex.real_smul]
    ring
  change HasDerivAt (fun x => Quaternion.ofComplex (Complex.exp ((x * (2 * Real.pi) : ℝ) * Complex.I)))
    (Quaternion.ofComplex (Complex.exp ((t * (2 * Real.pi) : ℝ) * Complex.I) * ((2 * Real.pi : ℝ) * Complex.I))) t at h₂
  rw [he, map_smul, map_mul, ← phaseValue_formula] at h₂
  have hf : (fun x => Quaternion.ofComplex (Complex.exp ((x * (2 * Real.pi) : ℝ) * Complex.I))) = phaseValue :=
    funext fun x => (phaseValue_formula x).symm
  rwa [hf] at h₂

private theorem inner_mul_unit (a b k : QField) (hk : ‖k‖ = 1) :
    inner ℝ (a*k) (b*k) = inner ℝ a b := by
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    ← sub_mul, norm_mul, norm_mul, norm_mul, hk]
  ring

private noncomputable def gaugeCross (j : Fin 4) : Base →L[ℝ] ℝ :=
  axis j 2 • ContinuousLinearMap.proj 0 + axis j 3 • ContinuousLinearMap.proj 1

private theorem gaugeCross_apply (j : Fin 4) (x : Base) : gaugeCross j x = baseCross x (axis j) := by
  simp [gaugeCross, baseCross, mul_comm]

private theorem gaugeCross_std (k : ℝ) (i j : Fin 4) :
    ((k • gaugeCross j) (axis i)) * (2 * Real.pi) = standardPotential (k * (2 * Real.pi)) i (axis j) := by
  fin_cases i <;> fin_cases j <;>
    simp [gaugeCross, standardPotential, axis, Pi.single_apply, Fin.ext_iff]

private theorem gaugePeriod {Q : Base → QField} (hQ : ContDiff ℝ ∞ Q) (hn : ∀ x, ‖Q x‖ = 1) (k : ℝ)
    (hper : ∀ j x, Q (x + axis j) = Q x * phaseValue (k * baseCross x (axis j)))
    (i j : Fin 4) (x : Base) : contactPotential Q imaginaryUnit i (x+axis j) =
      contactPotential Q imaginaryUnit i x + standardPotential (k * (2 * Real.pi)) i (axis j) := by
  let C := k • gaugeCross j
  let M := phaseValue (C x)
  have hCx (z : Base) : C z = k * baseCross z (axis j) := by
    change k * gaugeCross j z = _
    rw [gaugeCross_apply]
  have hshift : (Q ∘ fun z => z + axis j) = fun z => Q z * phaseValue (C z) := by
    funext z
    rw [Function.comp_apply, hCx, hper]
  have hQd := (hQ.differentiable (by simp) x).hasFDerivAt
  have hshiftD : HasFDerivAt (fun z : Base => z + axis j) (ContinuousLinearMap.id ℝ Base) x :=
    (hasFDerivAt_id x).add_const (axis j)
  have hLeft := ((hQ.differentiable (by simp) (x + axis j)).hasFDerivAt).comp x hshiftD
  rw [hshift, ContinuousLinearMap.comp_id] at hLeft
  have hm := (phaseValue_derivative (C x)).hasFDerivAt.comp x C.hasFDerivAt
  have hRight := hQd.mul' hm
  have hd := DFunLike.congr_fun (hLeft.unique hRight) (axis i)
  change velocity Q i (x+axis j) =
    Q x * (C (axis i) • ((2 * Real.pi) • (M * imaginaryUnit))) + velocity Q i x * M at hd
  have hM : M * imaginaryUnit = imaginaryUnit * M := phaseValue_imaginaryComm (C x)
  have hV : velocity Q i (x+axis j) = velocity Q i x * M +
      standardPotential (k * (2 * Real.pi)) i (axis j) • ((Q x * imaginaryUnit) * M) := by
    have hcoef : C (axis i) * (2 * Real.pi) = _ := gaugeCross_std k i j
    rw [hd, hM, smul_smul, hcoef, Algebra.mul_smul_comm, ← mul_assoc, add_comm]
    rw [mul_assoc (Q x) imaginaryUnit M]
  have hb : Q (x+axis j) * imaginaryUnit = (Q x * imaginaryUnit) * M := by
    have H := congrFun hshift x
    change Q (x+axis j) = Q x * M at H
    rw [H, mul_assoc, hM, mul_assoc]
  have hUnit : ‖Q x * imaginaryUnit‖ = 1 := by rw [norm_mul, hn, imaginaryUnit_norm, one_mul]
  have hMnorm : ‖M‖ = 1 := phaseValue_norm (C x)
  unfold contactPotential
  rw [hV, hb, inner_add_left, real_inner_smul_left, inner_mul_unit _ _ M hMnorm,
    inner_mul_unit _ _ M hMnorm, real_inner_self_eq_norm_sq, hUnit, one_pow, mul_one]

private theorem noSmoothQuaternionTwist {Q : Base → QField} (hQ : ContDiff ℝ ∞ Q)
    (hn : ∀ x, ‖Q x‖ = 1) {k : ℝ} (hk : k ≠ 0)
    (hper : ∀ j x, Q (x + axis j) = Q x * phaseValue (k * baseCross x (axis j))) : False :=
  contactCannotHaveTwist hQ hn imaginaryUnit (mul_ne_zero hk (by positivity)) (gaugePeriod hQ hn k hper)

end MO410058

open Set Filter
open scoped ContDiff Topology

namespace MO410058

private def deckAxis (N : ℤ) (j : Fin 4) : DiscreteLattice := Multiplicative.ofAdd (Pi.single j N)

private lemma deckAxis_base (N : ℤ) (j : Fin 4) : latticeBase (deckAxis N j) = (N : ℝ) • axis j := by
  funext i
  by_cases h : i = j
  · subst i
    simp [latticeBase, deckAxis, axis]
  · simp [latticeBase, deckAxis, axis, Pi.single_eq_of_ne h]

private lemma baseCross_smul_left (r : ℝ) (x y : Base) : baseCross (r • x) y = r * baseCross x y := by
  simp [baseCross]
  ring

private lemma baseCross_smul_right (r : ℝ) (x y : Base) : baseCross x (r • y) = r * baseCross x y := by
  simp [baseCross]
  ring

private theorem phaseValue_mul (t s : ℝ) : phaseValue (t+s) = phaseValue t * phaseValue s :=
  congrArg Subtype.val (phase_add t s)

private theorem phaseValue_smooth : ContDiff ℝ ∞ phaseValue := by
  have hh : ContDiff ℝ ∞ (fun t : ℝ => ((t * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
    have H : ContDiff ℝ ∞ (fun t : ℝ => t * (2 * Real.pi)) := contDiff_id.mul contDiff_const
    exact (Complex.ofRealCLM.contDiff.comp H).mul contDiff_const
  have Hcomplex : ContDiff ℂ ∞ (Complex.exp : ℂ → ℂ) := Complex.contDiff_exp
  have Hexp : ContDiff ℝ ∞ (Complex.exp : ℂ → ℂ) := Hcomplex.restrict_scalars ℝ
  let L : ℂ →L[ℝ] QField := Quaternion.ofComplex.toLinearMap.toContinuousLinearMap
  have he : (fun t => L (Complex.exp ((t * (2 * Real.pi) : ℝ) * Complex.I))) = phaseValue :=
    funext fun t => (phaseValue_formula t).symm
  rw [← he]
  exact L.contDiff.comp (Hexp.comp hh)

private noncomputable def correctingPhase (F : Base → Cover) (N : ℤ) (x : Base) : ℝ :=
  -baseCross ((F x).1 - (N : ℝ) • x) ((N : ℝ) • x)

private noncomputable def normalizedLift (F : Base → Cover) (N : ℤ) (x : Base) : QField :=
  (F x).2.val * phaseValue (correctingPhase F N x)

private theorem normalizedLift_norm (F : Base → Cover) (N : ℤ) (x : Base) : ‖normalizedLift F N x‖ = 1 := by
  rw [normalizedLift, norm_mul, phaseValue_norm, mul_one]
  exact (F x).2.property

private theorem normalizedLift_period {F : Base → Cover} (N : ℤ)
    (hstep : ∀ j x, F (x+axis j) = deckAxis N j • F x) (j : Fin 4) (x : Base) :
    normalizedLift F N (x+axis j) = normalizedLift F N x * phaseValue (((N : ℝ)^2) * baseCross x (axis j)) := by
  let r : ℝ := N
  let b := (F x).1
  let e := axis j
  let δ := b - r • x
  have hbase : (F (x+e)).1 = r • e + b := by
    have h := congrArg Prod.fst (hstep j x)
    change (F (x+e)).1 = latticeBase (deckAxis N j) + b at h
    rw [h, deckAxis_base]
  have hΔ : (F (x+e)).1 - r • (x+e) = δ := by
    rw [hbase, smul_add]
    dsimp [δ]
    abel
  have hq : (F (x+e)).2.val = (F x).2.val * phaseValue (baseCross b (r • e)) := by
    have h := congrArg (fun z : Cover => z.2.val) (hstep j x)
    change (F (x+e)).2.val = (F x).2.val * phaseValue (baseCross b (latticeBase (deckAxis N j))) at h
    rwa [deckAxis_base] at h
  have hE : baseCross b (r • e) + correctingPhase F N (x+e) =
      correctingPhase F N x + r^2 * baseCross x e := by
    change baseCross b (r • e) + -baseCross ((F (x+e)).1 - r • (x+e)) (r • (x+e)) =
      -baseCross δ (r • x) + r^2 * baseCross x e
    rw [hΔ]
    have hb : b = δ + r • x := (sub_add_cancel _ _).symm
    nth_rw 1 [hb]
    rw [smul_add r x e, baseCross_add_left, baseCross_add_right,
      baseCross_smul_left]
    simp only [baseCross_smul_right]
    ring
  change (F (x+e)).2.val * phaseValue (correctingPhase F N (x+e)) =
    ((F x).2.val * phaseValue (correctingPhase F N x)) * phaseValue (r^2 * baseCross x e)
  rw [hq, mul_assoc, mul_assoc, ← phaseValue_mul, ← phaseValue_mul, hE]

end MO410058

open Set Filter
open scoped unitInterval

namespace MO410058

private noncomputable def axisPath (j : Fin 4) : Path (0 : Base) (axis j) where
  toFun t := (t : ℝ) • axis j
  continuous_toFun := continuous_subtype_val.smul continuous_const
  source' := zero_smul _ _
  target' := one_smul _ _

private theorem baseExp_axis (j : Fin 4) : baseExp (axis j) = baseExp 0 := by
  have hd : (deckAxis 1 j) • (0 : Base) = axis j := by
    change latticeBase (deckAxis 1 j) + 0 = axis j
    rw [deckAxis_base]
    simp
  rw [← hd, baseCovering.map_smul]

private noncomputable def axisLoop (j : Fin 4) : Path (baseExp 0) (baseExp 0) :=
  ((axisPath j).map baseExp.continuous).cast rfl (baseExp_axis j).symm

private theorem liftTorusWithDiagonalTwist (f : C(Torus, ExampleManifold)) (x₀ : Cover)
    (h₀ : f (baseExp 0) = quotMk x₀) (N : ℤ)
    (hloop : letI := coverSimplyConnected
      ∀ j, exampleFGEquiv x₀
        (FundamentalGroup.mapOfEq f h₀ (FundamentalGroup.fromPath ⟦axisLoop j⟧)) =
        MulOpposite.op (deckAxis N j)) :
    ∃ F : C(Base, Cover), F 0 = x₀ ∧ quotMk ∘ F = f ∘ baseExp ∧
      ∀ j x, F (x + axis j) = deckAxis N j • F x := by
  obtain ⟨F, ⟨hF0, hF⟩, _⟩ := covering.isCoveringMap.existsUnique_continuousMap_lifts
    (f.comp baseExp) (0 : Base) x₀ h₀.symm
  haveI := coverSimplyConnected
  refine ⟨F, hF0, hF, ?_⟩
  intro j x
  let L : Path (quotMk x₀) (quotMk x₀) :=
    ((axisLoop j).map f.continuous).cast h₀.symm h₀.symm
  let V := (axisPath j).map F.continuous
  let V' : Path x₀ (F (axis j)) := V.cast hF0.symm rfl
  have hv : quotMk (F (axis j)) = quotMk x₀ := by
    trans f (baseExp (axis j))
    · exact congrFun hF (axis j)
    · rw [baseExp_axis, h₀]
  have hmap : V'.map quotMk_continuous = L.cast rfl hv := by
    ext t
    exact congrFun hF (axisPath j t)
  have hπ : FundamentalGroup.mapOfEq f h₀ (FundamentalGroup.fromPath ⟦axisLoop j⟧) =
      FundamentalGroup.fromPath ⟦L⟧ := by
    rw [FundamentalGroup.mapOfEq_apply]
    change ((Path.Homotopic.Quotient.mk (axisLoop j)).map f).cast h₀.symm h₀.symm =
      Path.Homotopic.Quotient.mk L
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  have hc : exampleFGEquiv x₀ (FundamentalGroup.fromPath ⟦L⟧) = MulOpposite.op (deckAxis N j) :=
    hπ ▸ hloop j
  have he : deckAxis N j • x₀ = F (axis j) := by
    have hg := (covering.fundamentalGroupToMulOpposite_apply_eq_Iff).mp hc
    have hm := covering.isCoveringMap.monodromy_eq_of_map_eq (γ := ⟦L⟧)
      (ex := ⟨x₀, rfl⟩) (ey := ⟨F (axis j), hv⟩) ⟦V'⟧
      (congrArg Path.Homotopic.Quotient.mk hmap)
    exact hg.trans (congrArg Subtype.val hm)
  have hshift (y : Base) : baseExp (y + axis j) = baseExp y := by
    have hd : (deckAxis 1 j) • y = y + axis j := by
      change latticeBase (deckAxis 1 j) + y = y + axis j
      rw [deckAxis_base]
      simp [add_comm]
    rw [← hd, baseCovering.map_smul]
  have H := covering.isCoveringMap.eq_of_comp_eq
    (g₁ := fun y : Base => F (y + axis j)) (g₂ := fun y : Base => deckAxis N j • F y)
    (F.continuous.comp (continuous_id.add continuous_const))
    ((continuous_const_smul _).comp F.continuous)
    (funext fun y => by
      change quotMk (F (y + axis j)) = quotMk (deckAxis N j • F y)
      rw [covering.map_smul]
      exact (congrFun hF _).trans ((congrArg f (hshift y)).trans (congrFun hF _).symm))
    (0 : Base) (by rwa [zero_add, hF0, eq_comm])
  exact congrFun H x

end MO410058

open Set Filter
open scoped unitInterval

namespace MO410058

private noncomputable def parameterTorusHomeo : ParameterTorus ≃ₜ Torus :=
  Homeomorph.piCongrRight (fun _ => AddCircle.homeomorphCircle one_ne_zero)

private theorem parameterTorusHomeo_mk (a : Base) :
    parameterTorusHomeo (fun j => (a j : ParameterCircle)) = baseExp a := by
  funext j
  change AddCircle.homeomorphCircle one_ne_zero (a j : ParameterCircle) = Circle.exp (a j * (2 * Real.pi))
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  congr 1
  ring

private theorem parameterTorusHomeo_zero : parameterTorusHomeo 0 = baseExp 0 := by
  change parameterTorusHomeo (fun _ => 0) = baseExp 0
  simpa only [Pi.zero_apply, AddCircle.coe_zero] using parameterTorusHomeo_mk (0 : Base)

private theorem parameterTorusHomeo_axis (j : Fin 4) (t : unitInterval) :
    parameterTorusHomeo (coordinateCircle j (parameterLoop t)) = axisLoop j t := by
  change parameterTorusHomeo (coordinateCircle j (parameterLoop t)) = baseExp (axisPath j t)
  rw [← parameterTorusHomeo_mk]
  apply congrArg parameterTorusHomeo
  funext i
  by_cases h : j = i
  · subst i
    simp only [coordinateCircle, ContinuousMap.coe_mk, if_pos rfl]
    change ((t : ℝ) : ParameterCircle) = (((t : ℝ) * axis j j : ℝ) : ParameterCircle)
    simp [axis]
  · have h' : i ≠ j := Ne.symm h
    simp only [coordinateCircle, ContinuousMap.coe_mk, if_neg h]
    change (0 : ParameterCircle) = (((t : ℝ) * axis j i : ℝ) : ParameterCircle)
    simp [axis, Pi.single_eq_of_ne h']
 

end MO410058

open Set Filter
open scoped unitInterval

namespace MO410058

private theorem deckAxis_pow (n : ℕ) (j : Fin 4) :
    deckAxis 1 j ^ n = deckAxis (n : ℤ) j := by
  apply Multiplicative.toAdd.injective
  change n • (Pi.single j (1 : ℤ) : Fin 4 → ℤ) = (Pi.single j (n : ℤ) : Fin 4 → ℤ)
  funext i
  by_cases h : i = j
  · subst i
    simp
  · simp [Pi.single_eq_of_ne h]

end MO410058

open Set Filter Function Metric MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology Convolution

namespace MO410058

private noncomputable def smoothKernel (φ : ContDiffBump (0 : Base)) (k : ℝ)
    (x v : Base) : QField :=
  φ.normed volume v • phaseValue (k * baseCross v x)

private noncomputable def smoothTwist (φ : ContDiffBump (0 : Base)) (k : ℝ)
    (Q : Base → QField) (x : Base) : QField :=
  (Q ⋆[ContinuousLinearMap.mul ℝ QField, volume] smoothKernel φ k x) x

private theorem contDiffCross : ContDiff ℝ ∞ (fun ab : Base × Base => baseCross ab.1 ab.2) := by
  have h₁ (i : Fin 4) : ContDiff ℝ ∞ (fun ab : Base × Base => ab.1 i) :=
    (ContinuousLinearMap.proj i : Base →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have h₂ (i : Fin 4) : ContDiff ℝ ∞ (fun ab : Base × Base => ab.2 i) :=
    (ContinuousLinearMap.proj i : Base →L[ℝ] ℝ).contDiff.comp contDiff_snd
  exact ((h₁ 0).mul (h₂ 2)).add ((h₁ 1).mul (h₂ 3))

private theorem smoothTwist_contDiff (φ : ContDiffBump (0 : Base)) (k : ℝ)
    {Q : Base → QField} (hQ : Continuous Q) : ContDiff ℝ ∞ (smoothTwist φ k Q) := by
  have hs : ContDiff ℝ ∞ (Function.uncurry (smoothKernel φ k)) := by
    have hc : ContDiff ℝ ∞ (fun ab : Base × Base => k * baseCross ab.2 ab.1) :=
      contDiff_const.mul (contDiffCross.comp (contDiff_snd.prodMk contDiff_fst))
    exact (φ.contDiff_normed.comp contDiff_snd).smul (phaseValue_smooth.comp hc)
  apply contDiffOn_univ.mp
  refine contDiffOn_convolution_right_with_param_comp (ContinuousLinearMap.mul ℝ QField)
    (μ := volume) (v := id) contDiffOn_id isOpen_univ
    (isCompact_closedBall (0 : Base) φ.rOut) ?_ hQ.locallyIntegrable hs.contDiffOn
  intro p v _ hv
  have hnv : φ.normed volume v = 0 := by
    have hh : v ∉ Function.support (φ.normed volume) := by
      rw [φ.support_normed_eq]
      exact fun h => hv (ball_subset_closedBall h)
    simpa only [Function.mem_support, not_not] using hh
  simp [smoothKernel, hnv]

private theorem smoothTwist_integral (φ : ContDiffBump (0 : Base)) (k : ℝ)
    (Q : Base → QField) (x : Base) :
    smoothTwist φ k Q x = ∫ v, φ.normed volume v • (Q (x-v) * phaseValue (k * baseCross v x)) := by
  rw [smoothTwist, convolution_eq_swap]
  simp only [ContinuousLinearMap.mul_apply', smoothKernel, mul_smul_comm]

private theorem continuous_twistIntegrand (k : ℝ) {Q : Base → QField} (hQ : Continuous Q) :
    Continuous (fun p : Base × Base => Q (p.1-p.2) * phaseValue (k * baseCross p.2 p.1)) := by
  have hc : Continuous (fun p : Base × Base => k * baseCross p.2 p.1) :=
    continuous_const.mul (continuous_baseCross.comp (continuous_snd.prodMk continuous_fst))
  exact (hQ.comp (continuous_fst.sub continuous_snd)).mul (phaseValue_smooth.continuous.comp hc)

private theorem smoothTwist_equivariant (φ : ContDiffBump (0 : Base)) (k : ℝ)
    {Q : Base → QField} (hQ : Continuous Q)
    (hstep : ∀ j x, Q (x+axis j) = Q x * phaseValue (k * baseCross x (axis j)))
    (j : Fin 4) (x : Base) :
    smoothTwist φ k Q (x+axis j) =
      smoothTwist φ k Q x * phaseValue (k * baseCross x (axis j)) := by
  let L : QField →L[ℝ] QField :=
    (ContinuousLinearMap.mul ℝ QField).flip (phaseValue (k * baseCross x (axis j)))
  let integrand : Base → QField := fun v =>
    φ.normed volume v • (Q (x-v) * phaseValue (k * baseCross v x))
  have hi : Continuous integrand := φ.continuous_normed.smul
    ((continuous_twistIntegrand k hQ).comp (continuous_const.prodMk continuous_id))

  have hc : HasCompactSupport integrand := by
    change HasCompactSupport (φ.normed volume • (fun v => Q (x-v) * phaseValue (k * baseCross v x)))
    exact (φ.hasCompactSupport_normed (μ := volume)).smul_right
  rw [smoothTwist_integral, smoothTwist_integral]
  change (∫ v, φ.normed volume v • (Q (x+axis j-v) * phaseValue (k * baseCross v (x+axis j)))) =
    L (∫ v, integrand v)
  rw [← L.integral_comp_comm (hi.integrable_of_hasCompactSupport hc)]
  apply integral_congr_ae
  filter_upwards with v
  have hv : x + axis j - v = x - v + axis j := by abel
  rw [hv, hstep]
  change φ.normed volume v •
      ((Q (x-v) * phaseValue (k * baseCross (x-v) (axis j))) *
        phaseValue (k * baseCross v (x+axis j))) =
    (φ.normed volume v • (Q (x-v) * phaseValue (k * baseCross v x))) *
      phaseValue (k * baseCross x (axis j))
  have hb : baseCross (x-v) (axis j) + baseCross v (axis j) = baseCross x (axis j) := by
    rw [← baseCross_add_left, sub_add_cancel]
  have hphase : k * baseCross (x-v) (axis j) + k * baseCross v (x+axis j) =
      k * baseCross v x + k * baseCross x (axis j) := by
    rw [baseCross_add_right]
    linear_combination k * hb
  rw [smul_mul_assoc, mul_assoc, mul_assoc, ← phaseValue_mul, ← phaseValue_mul, hphase]

private theorem continuedNorm_on_cube {V : Base → QField}
    (hper : ∀ j x, ‖V (x+axis j)‖ = ‖V x‖)
    (h : ∀ x ∈ Icc (0 : Base) 1, V x ≠ 0) : ∀ x, V x ≠ 0 := by
  intro x
  let y : Base := fun i => Int.fract (x i)
  have hy : y ∈ Icc (0 : Base) 1 := ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
  let p : Base := ∑ i : Fin 4, ⌊x i⌋ • axis i
  have hp : Function.Periodic (fun w : Base => ‖V w‖) p := by
    have hsum (s : Finset (Fin 4)) : Function.Periodic (fun w : Base => ‖V w‖) (∑ i ∈ s, ⌊x i⌋ • axis i) := by
      induction s using Finset.induction_on with
      | empty => simp [Function.Periodic]
      | insert i s his ih =>
        rw [Finset.sum_insert his]
        exact ((show Function.Periodic (fun w : Base => ‖V w‖) (axis i) from hper i).zsmul _).add_period ih
    exact hsum Finset.univ
  have hxp : y + p = x := by
    funext j
    have hj : p j = (⌊x j⌋ : ℝ) := by
      simp [p, Finset.sum_apply, Pi.smul_apply, axis, Pi.single_apply, Finset.sum_ite_eq']
    change y j + p j = x j
    rw [hj]
    exact Int.fract_add_floor _
  have hnorm : ‖V (y+p)‖ = ‖V y‖ := hp y
  rw [hxp] at hnorm
  exact norm_ne_zero_iff.mp (hnorm.symm ▸ norm_ne_zero_iff.mpr (h y hy))

private theorem approximateTwistOnCube (k : ℝ) {Q : Base → QField} (hQ : Continuous Q) :
    ∃ φ : ContDiffBump (0 : Base), ∀ x ∈ Icc (0 : Base) 1,
      dist (smoothTwist φ k Q x) (Q x) ≤ 1/2 := by
  let G : Base × Base → QField := fun p => Q (p.1-p.2) * phaseValue (k * baseCross p.2 p.1)
  have hG : Continuous G := continuous_twistIntegrand k hQ
  let C := Icc (0 : Base) 1 ×ˢ closedBall (0 : Base) 1
  have hC : IsCompact C := (isCompact_Icc : IsCompact (Icc (0 : Base) 1)).prod
    (isCompact_closedBall (0 : Base) 1)
  have hU : UniformContinuousOn G C := hC.uniformContinuousOn_of_continuous hG.continuousOn
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp hU (1/2) (by norm_num)
  let r := min 1 δ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrδ : r < δ := by dsimp [r]; linarith [min_le_right (1 : ℝ) δ]
  have hr₁ : r ≤ 1 := by dsimp [r]; linarith [min_le_left (1 : ℝ) δ]
  let φ : ContDiffBump (0 : Base) := ⟨r/2, r, by positivity, by linarith⟩
  refine ⟨φ, ?_⟩
  intro x hx
  let W : Base → QField := fun v => G (x,-v)
  have hW : Continuous W := hG.comp (continuous_const.prodMk continuous_neg)
  have hx0 : W 0 = Q x := by simp [W, G, baseCross_zero_left, phaseValue, phase_zero]
  have hc : (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) (0 : Base) =
      smoothTwist φ k Q x := by
    rw [convolution, smoothTwist_integral]
    simp [W, G, sub_eq_add_neg]
  rw [← hx0, ← hc]
  apply φ.dist_normed_convolution_le hW.aestronglyMeasurable
  intro v hv
  have hv' : dist v 0 < r := hv
  have hvC : (x,-v) ∈ C := by
    refine ⟨hx, ?_⟩
    rw [mem_closedBall, dist_zero_right, norm_neg, ← dist_zero_right]
    exact hv'.le.trans hr₁
  have h0C : (x, (0 : Base)) ∈ C := ⟨hx, mem_closedBall_self zero_le_one⟩
  have hxy : dist (x,-v) (x,(0 : Base)) < δ := by
    rw [Prod.dist_eq, dist_self, dist_zero_right, norm_neg, max_eq_right (norm_nonneg _), ← dist_zero_right]
    exact hv'.trans hrδ
  have hg := (hdist _ hvC _ h0C hxy).le
  simpa only [W, neg_zero] using hg

private noncomputable def normalizeQuaternionMap (V : Base → QField) (x : Base) : QField :=
  ‖V x‖⁻¹ • V x

private theorem noContinuousQuaternionTwist {Q : Base → QField} {k : ℝ}
    (hQ : Continuous Q) (hnorm : ∀ x, ‖Q x‖ = 1) (hk : k ≠ 0)
    (hstep : ∀ j x, Q (x+axis j) = Q x * phaseValue (k * baseCross x (axis j))) : False := by
  obtain ⟨φ, hφ⟩ := approximateTwistOnCube k hQ
  let V := smoothTwist φ k Q
  have hV : ContDiff ℝ ∞ V := smoothTwist_contDiff φ k hQ
  have hVp (j : Fin 4) (x : Base) : V (x+axis j) = V x * phaseValue (k * baseCross x (axis j)) :=
    smoothTwist_equivariant φ k hQ hstep j x
  have hVn (j : Fin 4) (x : Base) : ‖V (x+axis j)‖ = ‖V x‖ := by
    rw [hVp, norm_mul, phaseValue_norm, mul_one]
  have hne : ∀ x, V x ≠ 0 := by
    apply continuedNorm_on_cube hVn
    intro x hx he
    have hd := hφ x hx
    change dist (V x) (Q x) ≤ _ at hd
    rw [he, dist_zero_left, hnorm] at hd
    norm_num at hd
  have hN : ContDiff ℝ ∞ (fun x => ‖V x‖) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (contDiffAt_norm ℝ (hne x)).comp x (hV.contDiffAt (x := x))
  have hs : ContDiff ℝ ∞ (normalizeQuaternionMap V) :=
    (hN.inv (fun x => norm_ne_zero_iff.mpr (hne x))).smul hV
  have hu (x : Base) : ‖normalizeQuaternionMap V x‖ = 1 := by
    rw [normalizeQuaternionMap, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne x))
  apply noSmoothQuaternionTwist hs hu hk
  intro j x
  rw [normalizeQuaternionMap, hVn, hVp, ← smul_mul_assoc, normalizeQuaternionMap]

end MO410058

open Set Filter
open scoped ContDiff

namespace MO410058

private theorem noContinuousDiagonalLift {F : C(Base, Cover)} {N : ℤ} (hN : N ≠ 0)
    (hstep : ∀ j x, F (x+axis j) = deckAxis N j • F x) : False := by
  have hb : Continuous (fun x => (F x).1) := continuous_fst.comp F.continuous
  have hq : Continuous (fun x => (F x).2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp F.continuous)
  have hr : Continuous (fun x : Base => (N : ℝ) • x) := continuous_id.const_smul (N : ℝ)
  have hc : Continuous (correctingPhase F N) :=
    (continuous_baseCross.comp ((hb.sub hr).prodMk hr)).neg
  have hQ : Continuous (normalizedLift F N) := hq.mul (phaseValue_smooth.continuous.comp hc)
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  exact noContinuousQuaternionTwist hQ (normalizedLift_norm F N) (pow_ne_zero 2 hNr)
    (normalizedLift_period N hstep)

private theorem noDiagonalTorusMap (f : C(Torus, ExampleManifold)) (x₀ : Cover)
    (h₀ : f (baseExp 0) = quotMk x₀) (N : ℤ) (hN : N ≠ 0)
    (hloop : letI := coverSimplyConnected
      ∀ j, exampleFGEquiv x₀
        (FundamentalGroup.mapOfEq f h₀ (FundamentalGroup.fromPath ⟦axisLoop j⟧)) =
        MulOpposite.op (deckAxis N j)) : False := by
  obtain ⟨F, _, _, hstep⟩ := liftTorusWithDiagonalTwist f x₀ h₀ N hloop
  exact noContinuousDiagonalLift hN hstep

end MO410058

open Set Filter Function Metric
open scoped unitInterval Topology

namespace MO410058

private def chord {E : Type*} [AddCommGroup E] [Module ℝ E] (t : unitInterval) (a b : E) : E :=
  a + (t : ℝ) • (b-a)

private theorem chord_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) :
    chord 0 a b = a := by simp [chord]

private theorem chord_one {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) :
    chord 1 a b = b := by simp [chord, add_sub_cancel]

private theorem chord_self {E : Type*} [AddCommGroup E] [Module ℝ E] (t : unitInterval) (a : E) :
    chord t a a = a := by simp [chord]

private def pairDelta (ab : Cover × Cover) : Base := ab.2.1 - ab.1.1

private noncomputable def pairAdjusted (ab : Cover × Cover) : QField :=
  ab.2.2.val * phaseValue (-baseCross (pairDelta ab) ab.1.1)

private theorem phaseValue_zero : phaseValue 0 = 1 :=
  congrArg Subtype.val phase_zero

private theorem pairDelta_continuous : Continuous pairDelta :=
  (continuous_fst.comp continuous_snd).sub (continuous_fst.comp continuous_fst)

private theorem pairAdjusted_continuous : Continuous pairAdjusted := by
  have hc : Continuous (fun ab : Cover × Cover => -baseCross (pairDelta ab) ab.1.1) :=
    (continuous_baseCross.comp (pairDelta_continuous.prodMk (continuous_fst.comp continuous_fst))).neg
  exact (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).mul
    (phaseValue_smooth.continuous.comp hc)

private def shortPairs : Set (Cover × Cover) :=
  {ab | ‖pairDelta ab‖ < 1 / 3 ∧ ‖pairAdjusted ab - ab.1.2.val‖ < 1}

private theorem shortPairs_open : IsOpen shortPairs :=
  (isOpen_lt pairDelta_continuous.norm continuous_const).inter
    (isOpen_lt (pairAdjusted_continuous.sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).norm continuous_const)

private theorem shortPairs_diag (a : Cover) : (a,a) ∈ shortPairs := by
  change ‖pairDelta (a,a)‖ < 1/3 ∧ ‖pairAdjusted (a,a)-a.2.val‖ < 1
  simp [pairDelta, pairAdjusted, baseCross_zero_left, phaseValue_zero]

private noncomputable def segmentQuaternion (t : unitInterval) (ab : shortPairs) : QField :=
  chord t ab.val.1.2.val (pairAdjusted ab.val)

private theorem segmentQuaternion_ne_zero (t : unitInterval) (ab : shortPairs) :
    segmentQuaternion t ab ≠ 0 := by
  have hd : ‖segmentQuaternion t ab - ab.val.1.2.val‖ < 1 := by
    change ‖ab.val.1.2.val + (t : ℝ) • (pairAdjusted ab.val - ab.val.1.2.val) -
      ab.val.1.2.val‖ < 1
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    have h := mul_le_of_le_one_left (norm_nonneg (pairAdjusted ab.val - ab.val.1.2.val)) t.property.2
    exact h.trans_lt ab.property.2
  intro hn
  rw [hn, zero_sub, norm_neg, ab.val.1.2.property] at hd
  exact (lt_irrefl _ hd)

private noncomputable def normalizeQ (q : QField) : QField := ‖q‖⁻¹ • q

private theorem normalizeQ_norm {q : QField} (hq : q ≠ 0) : ‖normalizeQ q‖ = 1 := by
  rw [normalizeQ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)

private theorem normalizeQ_eq_of_unit {q : QField} (hq : ‖q‖ = 1) : normalizeQ q = q := by
  simp [normalizeQ, hq]

private theorem norm_pairAdjusted (ab : Cover × Cover) : ‖pairAdjusted ab‖ = 1 := by
  rw [pairAdjusted, norm_mul, phaseValue_norm, mul_one]
  exact ab.2.2.property

private noncomputable def coverInterpolation (t : unitInterval) (ab : shortPairs) : Cover :=
  (chord t ab.val.1.1 ab.val.2.1,
    ⟨normalizeQ (segmentQuaternion t ab) *
      phaseValue (baseCross ((t : ℝ) • pairDelta ab.val) ab.val.1.1), by
        rw [norm_mul, normalizeQ_norm (segmentQuaternion_ne_zero t ab), phaseValue_norm, mul_one]⟩)

private theorem coverInterpolation_continuous :
    Continuous (fun p : unitInterval × shortPairs => coverInterpolation p.1 p.2) := by
  have ht : Continuous (fun p : unitInterval × shortPairs => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hab : Continuous (fun p : unitInterval × shortPairs => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hb : Continuous (fun p : unitInterval × shortPairs => p.2.val.1.1) :=
    continuous_fst.comp (continuous_fst.comp hab)
  have hq : Continuous (fun p : unitInterval × shortPairs => p.2.val.1.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp hab))
  have hd := pairDelta_continuous.comp hab
  have hp := pairAdjusted_continuous.comp hab
  have hS : Continuous (fun p : unitInterval × shortPairs => segmentQuaternion p.1 p.2) :=
    hq.add (ht.smul (hp.sub hq))
  have hq' := (hS.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (segmentQuaternion_ne_zero p.1 p.2))).smul hS
  have hp' : Continuous (fun p : unitInterval × shortPairs =>
      baseCross ((p.1 : ℝ) • pairDelta p.2.val) p.2.val.1.1) :=
    continuous_baseCross.comp ((ht.smul hd).prodMk hb)
  exact (hb.add (ht.smul hd)).prodMk
    ((hq'.mul (phaseValue_smooth.continuous.comp hp')).subtype_mk _)

private theorem coverInterpolation_zero (ab : shortPairs) : coverInterpolation 0 ab = ab.val.1 := by
  apply Prod.ext
  · exact chord_zero _ _
  · apply Subtype.ext
    change normalizeQ (chord 0 ab.val.1.2.val (pairAdjusted ab.val)) *
        phaseValue (baseCross ((0 : ℝ) • pairDelta ab.val) ab.val.1.1) = ab.val.1.2.val
    rw [chord_zero, normalizeQ_eq_of_unit ab.val.1.2.property,
      zero_smul, baseCross_zero_left, phaseValue_zero, mul_one]

private theorem coverInterpolation_one (ab : shortPairs) : coverInterpolation 1 ab = ab.val.2 := by
  apply Prod.ext
  · exact chord_one _ _
  · apply Subtype.ext
    change normalizeQ (chord 1 ab.val.1.2.val (pairAdjusted ab.val)) *
        phaseValue (baseCross ((1 : ℝ) • pairDelta ab.val) ab.val.1.1) = ab.val.2.2.val
    rw [chord_one, normalizeQ_eq_of_unit (norm_pairAdjusted ab.val),
      one_smul, pairAdjusted, mul_assoc, ← phaseValue_mul, neg_add_cancel, phaseValue_zero, mul_one]

private theorem coverInterpolation_diag (t : unitInterval) (a : Cover) :
    coverInterpolation t ⟨(a,a),shortPairs_diag a⟩ = a := by
  apply Prod.ext
  · exact chord_self _ _
  · apply Subtype.ext
    change normalizeQ (chord t a.2.val (pairAdjusted (a,a))) *
      phaseValue (baseCross ((t : ℝ) • pairDelta (a,a)) a.1) = a.2.val
    simp [pairAdjusted, pairDelta, chord_self, baseCross_zero_left, phaseValue_zero,
      normalizeQ_eq_of_unit a.2.property]

private theorem norm_lattice_lt_one_eq_one (n : DiscreteLattice) (h : ‖latticeBase n‖ < 1) : n = 1 := by
  apply castLattice_injective
  rw [latticeBase_one]
  funext i
  have hi := (norm_le_pi_norm (latticeBase n) i).trans_lt h
  rw [Real.norm_eq_abs, abs_lt] at hi
  change -(1 : ℝ) < (n.toAdd i : ℝ) ∧ (n.toAdd i : ℝ) < 1 at hi
  have hL : (-1 : ℤ) < n.toAdd i := by exact_mod_cast hi.1
  have hR : n.toAdd i < (1 : ℤ) := by exact_mod_cast hi.2
  change (n.toAdd i : ℝ) = 0
  have hn : n.toAdd i = 0 := by omega
  simp [hn]

private theorem nearPair_sameDeck (ab cd : shortPairs)
    (n m : DiscreteLattice)
    (h₁ : n • ab.val.1 = cd.val.1) (h₂ : m • ab.val.2 = cd.val.2) : n = m := by
  have hn : latticeBase n + ab.val.1.1 = cd.val.1.1 := congrArg Prod.fst h₁
  have hm : latticeBase m + ab.val.2.1 = cd.val.2.1 := congrArg Prod.fst h₂
  have hinv : latticeBase n⁻¹ = -latticeBase n := by
    funext j
    change ((-n.toAdd j : ℤ) : ℝ) = -(n.toAdd j : ℝ)
    push_cast
    rfl
  have hdelta : latticeBase (m*n⁻¹) = pairDelta cd.val - pairDelta ab.val := by
    rw [latticeBase_mul, hinv, pairDelta, pairDelta, ← hn, ← hm]
    abel
  have hb : ‖latticeBase (m*n⁻¹)‖ < 1 := by
    rw [hdelta]
    exact (norm_sub_le _ _).trans_lt (by linarith [ab.property.1, cd.property.1])
  have he := norm_lattice_lt_one_eq_one (m*n⁻¹) hb
  exact (mul_inv_eq_one.mp he).symm

private theorem coverInterpolation_smul (t : unitInterval) (ab cd : shortPairs)
    (n : DiscreteLattice)
    (h₁ : n • ab.val.1 = cd.val.1) (h₂ : n • ab.val.2 = cd.val.2) :
    coverInterpolation t cd = n • coverInterpolation t ab := by
  let v := latticeBase n
  let a := ab.val.1.1
  let b := ab.val.2.1
  let d := pairDelta ab.val
  let z := phaseValue (baseCross a v)
  have ha : cd.val.1.1 = v + a := (congrArg Prod.fst h₁).symm
  have hb : cd.val.2.1 = v + b := (congrArg Prod.fst h₂).symm
  have hΔ : pairDelta cd.val = d := by
    change cd.val.2.1 - cd.val.1.1 = b-a
    rw [ha,hb]
    abel
  have hqa : cd.val.1.2.val = ab.val.1.2.val * z := (congrArg (fun p : Cover => p.2.val) h₁).symm
  have hqb : cd.val.2.2.val = ab.val.2.2.val * phaseValue (baseCross b v) :=
    (congrArg (fun p : Cover => p.2.val) h₂).symm
  have hadj : pairAdjusted cd.val = pairAdjusted ab.val * z := by
    rw [pairAdjusted, pairAdjusted, hΔ, hqb, ha]
    change (ab.val.2.2.val * phaseValue (baseCross b v)) * phaseValue (-baseCross d (v+a)) =
      (ab.val.2.2.val * phaseValue (-baseCross d a)) * phaseValue (baseCross a v)
    rw [mul_assoc, mul_assoc, ← phaseValue_mul, ← phaseValue_mul]
    congr 2
    rw [baseCross_add_right]
    have hbd : b = d+a := sub_add_cancel _ _ |>.symm
    rw [hbd, baseCross_add_left]
    ring
  have hs : segmentQuaternion t cd = segmentQuaternion t ab * z := by
    change cd.val.1.2.val + (t : ℝ) • (pairAdjusted cd.val - cd.val.1.2.val) =
      (ab.val.1.2.val + (t : ℝ) • (pairAdjusted ab.val - ab.val.1.2.val)) * z
    rw [hqa, hadj, add_mul, smul_mul_assoc, sub_mul]
  have hnrm : normalizeQ (segmentQuaternion t cd) = normalizeQ (segmentQuaternion t ab) * z := by
    simp only [hs, normalizeQ, norm_mul, z, phaseValue_norm, mul_one, smul_mul_assoc]
  apply Prod.ext
  · change cd.val.1.1 + (t : ℝ) • pairDelta cd.val = v + (a + (t : ℝ) • d)
    rw [ha,hΔ]
    exact add_assoc _ _ _
  · apply Subtype.ext
    change normalizeQ (segmentQuaternion t cd) *
        phaseValue (baseCross ((t : ℝ) • pairDelta cd.val) cd.val.1.1) =
      (normalizeQ (segmentQuaternion t ab) * phaseValue (baseCross ((t : ℝ) • d) a)) *
        phaseValue (baseCross (a + (t : ℝ) • d) v)
    rw [hnrm,hΔ,ha]
    change (normalizeQ (segmentQuaternion t ab) * phaseValue (baseCross a v)) *
        phaseValue (baseCross ((t : ℝ) • d) (v+a)) = _
    rw [mul_assoc, mul_assoc, ← phaseValue_mul, ← phaseValue_mul]
    congr 2
    rw [baseCross_add_right, baseCross_add_left]
    ring

private noncomputable def quotientPairs : Cover × Cover → ExampleManifold × ExampleManifold :=
  Prod.map quotMk quotMk

private def nearPairs : Set (ExampleManifold × ExampleManifold) :=
  quotientPairs '' shortPairs

private theorem nearPairs_open : IsOpen nearPairs :=
  (quotMk_open.prodMap quotMk_open) shortPairs shortPairs_open

private theorem nearPairs_diag (x : ExampleManifold) : (x,x) ∈ nearPairs := by
  obtain ⟨a,rfl⟩ := quotMk_surjective x
  exact ⟨(a,a), shortPairs_diag a, rfl⟩

private noncomputable def quotientNear : shortPairs → nearPairs :=
  Subtype.map quotientPairs (fun x hx => ⟨x,hx,rfl⟩)

private theorem quotientNear_quotient : IsOpenQuotientMap quotientNear := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, ⟨a,ha,rfl⟩⟩
    exact ⟨⟨a,ha⟩, rfl⟩
  · exact (quotMk_continuous.prodMap quotMk_continuous).subtype_map _
  · exact (quotMk_open.prodMap quotMk_open).subtype_map shortPairs_open _

private noncomputable def interpolateCoverMap : C(unitInterval × shortPairs, ExampleManifold) :=
  ⟨fun p => quotMk (coverInterpolation p.1 p.2), quotMk_continuous.comp coverInterpolation_continuous⟩

private theorem interpolateCover_same_fiber :
    Function.FactorsThrough interpolateCoverMap (Prod.map id quotientNear) := by
  rintro ⟨t,ab⟩ ⟨s,cd⟩ h
  have hs : t = s := congrArg Prod.fst h
  subst s
  have hc : quotientPairs ab.val = quotientPairs cd.val :=
    congrArg (fun p : unitInterval × nearPairs => p.2.val) h
  obtain ⟨n, hn⟩ := covering.apply_eq_iff_mem_orbit.mp (congrArg Prod.fst hc).symm
  obtain ⟨m, hm⟩ := covering.apply_eq_iff_mem_orbit.mp (congrArg Prod.snd hc).symm
  have hnm := nearPair_sameDeck ab cd n m hn hm
  subst m
  change quotMk (coverInterpolation t ab) = quotMk (coverInterpolation t cd)
  rw [coverInterpolation_smul t ab cd n hn hm, covering.map_smul]

private theorem quotientNear_time : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval) quotientNear) :=
  (show IsOpenQuotientMap (id : unitInterval → unitInterval) from
    ⟨Function.surjective_id, continuous_id, IsOpenMap.id⟩).prodMap quotientNear_quotient

private noncomputable def quotientNearTimeMap : C(unitInterval × shortPairs, unitInterval × nearPairs) :=
  ⟨Prod.map id quotientNear, quotientNear_time.continuous⟩

private noncomputable def shortInterpolate : C(unitInterval × nearPairs, ExampleManifold) :=
  quotientNear_time.isQuotientMap.lift (f := quotientNearTimeMap) interpolateCoverMap interpolateCover_same_fiber

private theorem shortInterpolate_apply (t : unitInterval) (ab : shortPairs) :
    shortInterpolate (t, quotientNear ab) = quotMk (coverInterpolation t ab) := by
  have H := quotientNear_time.isQuotientMap.lift_comp (f := quotientNearTimeMap)
    interpolateCoverMap interpolateCover_same_fiber
  exact congrArg (fun f : C(unitInterval × shortPairs, ExampleManifold) => f (t,ab)) H

private theorem shortInterpolate_zero (ab : nearPairs) : shortInterpolate (0,ab) = ab.val.1 := by
  obtain ⟨w,rfl⟩ := quotientNear_quotient.surjective ab
  rw [shortInterpolate_apply, coverInterpolation_zero]
  rfl

private theorem shortInterpolate_one (ab : nearPairs) : shortInterpolate (1,ab) = ab.val.2 := by
  obtain ⟨w,rfl⟩ := quotientNear_quotient.surjective ab
  rw [shortInterpolate_apply, coverInterpolation_one]
  rfl

private theorem shortInterpolate_diag (t : unitInterval) (x : ExampleManifold) :
    shortInterpolate (t, ⟨(x,x), nearPairs_diag x⟩) = x := by
  obtain ⟨a,rfl⟩ := quotMk_surjective x
  change shortInterpolate (t, quotientNear ⟨(a,a),shortPairs_diag a⟩) = quotMk a
  rw [shortInterpolate_apply, coverInterpolation_diag]

end MO410058

open Set Filter Function Topology
open scoped unitInterval

namespace MO410058

private abbrev SelfMaps := C(ExampleManifold, ExampleManifold)

private noncomputable def selfId : SelfMaps := ContinuousMap.id ExampleManifold

private noncomputable def evaluateAt (x : ExampleManifold) : C(SelfMaps, ExampleManifold) :=
  ⟨fun f => f x, continuous_id.eval_const x⟩

private noncomputable def interpolateMaps (f g : SelfMaps)
    (h : ∀ x, (f x,g x) ∈ nearPairs) : Path f g where
  toFun := (⟨fun tx : unitInterval × ExampleManifold =>
      shortInterpolate (tx.1, ⟨(f tx.2,g tx.2), h tx.2⟩),
    shortInterpolate.continuous.comp
      (continuous_fst.prodMk (((f.continuous.prodMk g.continuous).comp continuous_snd).subtype_mk _))⟩ :
    C(unitInterval × ExampleManifold, ExampleManifold)).curry
  source' := by
    ext x
    exact shortInterpolate_zero ⟨(f x,g x), h x⟩
  target' := by
    ext x
    exact shortInterpolate_one ⟨(f x,g x), h x⟩

private theorem interpolateMaps_apply (f g : SelfMaps) (h : ∀ x, (f x,g x) ∈ nearPairs)
    (t : unitInterval) (x : ExampleManifold) :
    interpolateMaps f g h t x = shortInterpolate (t, ⟨(f x,g x), h x⟩) := rfl

private theorem interpolateMaps_fixed (f g : SelfMaps) (h : ∀ x, (f x,g x) ∈ nearPairs)
    {x : ExampleManifold} (hx : f x = g x) (t : unitInterval) :
    interpolateMaps f g h t x = f x := by
  rw [interpolateMaps_apply]
  have hpair : (⟨(f x,g x), h x⟩ : nearPairs) = ⟨(f x,f x), nearPairs_diag (f x)⟩ :=
    Subtype.ext (Prod.ext rfl hx.symm)
  rw [hpair, shortInterpolate_diag]

private noncomputable def originCover : Cover := (0,1)

private noncomputable def originPoint : ExampleManifold := quotMk originCover

private noncomputable def stage (j : Fin 4) (t : unitInterval) : Cover := ((t : ℝ) • axis j,1)

private theorem stage_continuous (j : Fin 4) : Continuous (stage j) :=
  (continuous_subtype_val.smul continuous_const).prodMk continuous_const

private theorem stage_zero (j : Fin 4) : stage j 0 = originCover := by simp [stage, originCover]

private theorem stage_one (j : Fin 4) : stage j 1 = deckAxis 1 j • originCover := by
  apply Prod.ext
  · change (1 : ℝ) • axis j = latticeBase (deckAxis 1 j) + 0
    rw [deckAxis_base]
    simp
  · apply Subtype.ext
    change (1 : QField) = 1 * phaseValue (baseCross 0 (latticeBase (deckAxis 1 j)))
    rw [baseCross_zero_left, phaseValue_zero, mul_one]

private noncomputable def stagePath (j : Fin 4) : Path originCover (deckAxis 1 j • originCover) where
  toFun := stage j
  continuous_toFun := stage_continuous j
  source' := stage_zero j
  target' := stage_one j

private noncomputable def exampleAxisLoop (j : Fin 4) : Path originPoint originPoint :=
  ((stagePath j).map quotMk_continuous).cast rfl (covering.map_smul (deckAxis 1 j)).symm

private theorem exampleAxisLoop_apply (j : Fin 4) (t : unitInterval) :
    exampleAxisLoop j t = quotMk (stage j t) := rfl

private theorem stagePair_delta (j : Fin 4) (u v : unitInterval) :
    pairDelta (stage j u,stage j v) = ((v : ℝ) - (u : ℝ)) • axis j := by
  change (v : ℝ) • axis j - (u : ℝ) • axis j = _
  rw [sub_smul]

private theorem baseCross_axis_self (j : Fin 4) : baseCross (axis j) (axis j) = 0 := by
  fin_cases j <;> norm_num [axis, baseCross, Pi.single_apply, Fin.ext_iff]

private theorem stagePair_adjusted (j : Fin 4) (u v : unitInterval) :
    pairAdjusted (stage j u,stage j v) = 1 := by
  rw [pairAdjusted, stagePair_delta]
  change 1 * phaseValue (-baseCross (((v : ℝ) - (u : ℝ)) • axis j) ((u : ℝ) • axis j)) = 1
  simp [baseCross_smul_left, baseCross_smul_right, baseCross_axis_self, phaseValue_zero]

private theorem interpolate_stages (j : Fin 4) (t u v : unitInterval)
    (h : (stage j u,stage j v) ∈ shortPairs) :
    coverInterpolation t ⟨(stage j u,stage j v),h⟩ = stage j (Set.Icc.convexComb u v t) := by
  apply Prod.ext
  · change (u : ℝ) • axis j + (t : ℝ) • pairDelta (stage j u,stage j v) =
      ((Set.Icc.convexComb u v t : unitInterval) : ℝ) • axis j
    rw [stagePair_delta, smul_smul, ← add_smul, Set.Icc.coe_convexComb]
    congr 1
    ring
  · apply Subtype.ext
    change normalizeQ (chord t (1 : QField) (pairAdjusted (stage j u,stage j v))) *
      phaseValue (baseCross ((t : ℝ) • pairDelta (stage j u,stage j v)) ((u : ℝ) • axis j)) = 1
    rw [stagePair_adjusted, chord_self, normalizeQ_eq_of_unit (norm_one : ‖(1 : QField)‖ = 1), stagePair_delta]
    simp [baseCross_smul_left, baseCross_smul_right, baseCross_axis_self, phaseValue_zero]

private theorem shortInterpolate_exampleAxis (j : Fin 4) (t u v : unitInterval)
    (h : (stage j u,stage j v) ∈ shortPairs)
    (hn : (exampleAxisLoop j u,exampleAxisLoop j v) ∈ nearPairs) :
    shortInterpolate (t, ⟨(exampleAxisLoop j u, exampleAxisLoop j v), hn⟩) =
      (exampleAxisLoop j).subpath u v t := by
  change shortInterpolate (t, quotientNear ⟨(stage j u,stage j v),h⟩) =
    quotMk (stage j (Set.Icc.convexComb u v t))
  rw [shortInterpolate_apply, interpolate_stages]

section GroupAction

variable {K : Type*} [Group K] [TopologicalSpace K] [MulAction K ExampleManifold]
  [ContinuousSMul K ExampleManifold]

private def actionMap (k : K) : SelfMaps :=
  ⟨fun x => k • x, continuous_const_smul k⟩

private theorem actionMap_one : actionMap (1 : K) = selfId := by
  ext x
  exact one_smul _ _

private theorem actionMap_mul (a b : K) : actionMap (a*b) = (actionMap a).comp (actionMap b) := by
  ext x
  exact mul_smul _ _ _

private theorem smallMoves :
    ∃ U : Set K, IsOpen U ∧ 1 ∈ U ∧ ∀ u ∈ U, ∀ x : ExampleManifold, (x,u • x) ∈ nearPairs := by
  let V : Set (K × ExampleManifold) := (fun kx => (kx.2,kx.1 • kx.2)) ⁻¹' nearPairs
  have hV : IsOpen V := nearPairs_open.preimage (continuous_snd.prodMk continuous_smul)
  have hc : ({1} : Set K) ×ˢ (univ : Set ExampleManifold) ⊆ V := by
    rintro ⟨u,x⟩ ⟨hu,_⟩
    have hu' : u = 1 := hu
    subst u
    change (x,(1 : K) • x) ∈ nearPairs
    rw [one_smul]
    exact nearPairs_diag x
  obtain ⟨U, W, hU, _, h1, hW, hprod⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hV hc
  refine ⟨U,hU,h1 (mem_singleton 1),?_⟩
  intro u hu x
  have hh : (u,x) ∈ V := hprod (show (u,x) ∈ U ×ˢ W from ⟨hu,hW (mem_univ x)⟩)
  exact hh

variable [IsTopologicalGroup K] [CompactSpace K] [MulAction.IsPretransitive K ExampleManifold]

private def moveRelation (U : Set K) : Set (ExampleManifold × ExampleManifold) :=
  {p | ∃ u ∈ U, u • p.1 = p.2}

private theorem moveRelation_open {U : Set K} (hU : IsOpen U) : IsOpen (moveRelation U) := by
  let q : K → ExampleManifold := fun k => k • originPoint
  let R : Set (K × K) := (fun p => p.2 * p.1⁻¹) ⁻¹' U
  have hR : IsOpen R := hU.preimage (continuous_snd.mul (continuous_fst.inv))
  have hq : IsOpenMap q := isOpenMap_smul_of_sigmaCompact originPoint
  have hEq : moveRelation U = (Prod.map q q) '' R := by
    ext p
    constructor
    · rintro ⟨u,hu,he⟩
      obtain ⟨k,hk⟩ := MulAction.exists_smul_eq K originPoint p.1
      refine ⟨(k,u*k), ?_, Prod.ext hk ?_⟩
      · change (u*k)*k⁻¹ ∈ U
        simpa [mul_assoc] using hu
      · change (u*k) • originPoint = p.2
        rw [mul_smul,hk,he]
    · rintro ⟨⟨k,l⟩, hkl, rfl⟩
      refine ⟨l*k⁻¹,hkl,?_⟩
      change (l*k⁻¹) • (k • originPoint) = l • originPoint
      rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
  rw [hEq]
  exact (hq.prodMap hq) R hR

set_option maxHeartbeats 1200000 in
private theorem chooseAxisPartition (j : Fin 4) {U : Set K} (hU : IsOpen U) (h1 : 1 ∈ U) :
    ∃ (u : ℕ → unitInterval) (n : ℕ), u 0 = 0 ∧ u n = 1 ∧
      ∀ i, (stage j (u i),stage j (u (i+1))) ∈ shortPairs ∧
        ∃ v ∈ U, v • exampleAxisLoop j (u i) = exampleAxisLoop j (u (i+1)) := by
  let R : Set (unitInterval × unitInterval) := {st |
    (stage j st.1,stage j st.2) ∈ shortPairs ∧
    (exampleAxisLoop j st.1,exampleAxisLoop j st.2) ∈ moveRelation U}
  have hR : IsOpen R :=
    (shortPairs_open.preimage
      (((stage_continuous j).comp continuous_fst).prodMk ((stage_continuous j).comp continuous_snd))).inter
    ((moveRelation_open hU).preimage
      (((exampleAxisLoop j).continuous.comp continuous_fst).prodMk
        ((exampleAxisLoop j).continuous.comp continuous_snd)))
  have hdiag (t : unitInterval) : (t,t) ∈ R :=
    ⟨shortPairs_diag _, ⟨1,h1,one_smul _ _⟩⟩
  have hnbd (t : unitInterval) : ∃ V : Set unitInterval, IsOpen V ∧ t ∈ V ∧ V ×ˢ V ⊆ R := by
    obtain ⟨V,W,hV,hW,htV,htW,hVW⟩ := isOpen_prod_iff.mp hR t t (hdiag t)
    exact ⟨V∩W,hV.inter hW,⟨htV,htW⟩,fun p hp => hVW ⟨hp.1.1,hp.2.2⟩⟩
  choose V hV ht hVV using hnbd
  have hcover : (univ : Set unitInterval) ⊆ ⋃ t, V t := by
    intro t _
    exact mem_iUnion.mpr ⟨t,ht t⟩
  obtain ⟨u,hu,hm,⟨n,hn⟩,has⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hV hcover
  refine ⟨u,n,hu,hn n le_rfl,?_⟩
  intro i
  obtain ⟨t,hi⟩ := has i
  have hh : (u i,u (i+1)) ∈ R :=
    hVV t (show (u i,u (i+1)) ∈ V t ×ˢ V t from
      ⟨hi ⟨le_rfl,hm (Nat.le_succ i)⟩,hi ⟨hm (Nat.le_succ i),le_rfl⟩⟩)
  exact hh

end GroupAction

private theorem returns_near_one {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] (a : K) {U : Set K} (hU : IsOpen U) (h1 : 1 ∈ U) :
    ∃ n : ℕ, 0 < n ∧ a^n ∈ U := by
  obtain ⟨x,hx⟩ := exists_clusterPt_of_compactSpace (map (fun n : ℕ => a^n) atTop)
  let R : Set (K × K) := (fun p => p.2 * p.1⁻¹) ⁻¹' U
  have hR : IsOpen R := hU.preimage (continuous_snd.mul continuous_fst.inv)
  have hc : (x,x) ∈ R := by
    change x*x⁻¹ ∈ U
    rwa [mul_inv_cancel]
  obtain ⟨A,B,hA,hB,ha,hb,hsub⟩ := isOpen_prod_iff.mp hR x x hc
  have hfreq : ∃ᶠ n : ℕ in atTop, a^n ∈ A ∩ B :=
    (show MapClusterPt x atTop (fun n : ℕ => a^n) from hx).frequently
      ((hA.inter hB).mem_nhds ⟨ha,hb⟩)
  obtain ⟨i,_,hi⟩ := frequently_atTop.mp hfreq 0
  obtain ⟨j,hij,hj⟩ := frequently_atTop'.mp hfreq i
  refine ⟨j-i, Nat.sub_pos_of_lt hij,?_⟩
  have hhR : (a^i,a^j) ∈ R := hsub (show (a^i,a^j) ∈ A ×ˢ B from ⟨hi.1,hj.2⟩)
  have hh : a^j * (a^i)⁻¹ ∈ U := hhR
  have hpow : a^j = a^(j-i) * a^i := by rw [← pow_add, Nat.sub_add_cancel hij.le]
  rwa [hpow, mul_assoc, mul_inv_cancel, mul_one] at hh

end MO410058

open Set Filter Function Topology
open scoped unitInterval

namespace MO410058

private noncomputable def basedEval {a b : SelfMaps} (P : Path a b)
    (ha : a originPoint = originPoint) (hb : b originPoint = originPoint) : Path originPoint originPoint :=
  (P.map (evaluateAt originPoint).continuous).cast ha.symm hb.symm

private theorem basedEval_trans {a b c : SelfMaps} (P : Path a b) (Q : Path b c)
    (ha : a originPoint = originPoint) (hb : b originPoint = originPoint) (hc : c originPoint = originPoint) :
    basedEval (P.trans Q) ha hc = (basedEval P ha hb).trans (basedEval Q hb hc) := by
  unfold basedEval
  rw [Path.map_trans]
  ext t
  rfl

private theorem pathTrans_class {X : Type*} [TopologicalSpace X] {x : X} (p q : Path x x) :
    (FundamentalGroup.fromPath ⟦p.trans q⟧ : FundamentalGroup X x) =
      FundamentalGroup.fromPath ⟦q⟧ * FundamentalGroup.fromPath ⟦p⟧ := rfl

private theorem pathRefl_class {X : Type*} [TopologicalSpace X] (x : X) :
    (FundamentalGroup.fromPath ⟦Path.refl x⟧ : FundamentalGroup X x) = 1 := rfl

private theorem selfId_fixes : selfId originPoint = originPoint := rfl

section CompactAction

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MulAction K ExampleManifold] [ContinuousSMul K ExampleManifold] [MulAction.IsPretransitive K ExampleManifold]

set_option maxHeartbeats 1500000 in
private theorem actionApproximatesAxis (j : Fin 4) {U : Set K} (hU : IsOpen U) (h1 : 1 ∈ U)
    (hsmall : ∀ u ∈ U, ∀ x : ExampleManifold, (x,u • x) ∈ nearPairs) :
    ∃ (k : K) (hk : k • originPoint = originPoint) (P : Path selfId (actionMap k)),
      (basedEval P selfId_fixes hk).Homotopic (exampleAxisLoop j) := by
  let γ := exampleAxisLoop j
  obtain ⟨u,n,hu,hn,hsteps⟩ := chooseAxisPartition j hU h1
  have hstart : γ (u 0) = selfId originPoint := by
    rw [hu, γ.source, selfId_fixes]
  have hprefix (m : ℕ) : ∃ (k : K) (P : Path selfId (actionMap k))
      (hk : (actionMap k) originPoint = γ (u m)),
      ((P.map (evaluateAt originPoint).continuous).cast hstart hk.symm).Homotopic
        (γ.subpath (u 0) (u m)) := by
    induction m with
    | zero =>
      have hk : (actionMap (1 : K)) originPoint = γ (u 0) := by
        rw [actionMap_one,hstart]
      refine ⟨1,(Path.refl selfId).cast rfl actionMap_one,hk,?_⟩
      rw [Path.subpath_self]
      have he : (((Path.refl selfId).cast rfl (actionMap_one (K := K))).map
          (evaluateAt originPoint).continuous).cast hstart hk.symm = Path.refl (γ (u 0)) := by
        ext t
        exact hstart.symm
      rw [he]
    | succ m ih =>
      obtain ⟨k,P,hk,hP⟩ := ih
      obtain ⟨hstage,l,hl,hact⟩ := hsteps m
      have hk' : (actionMap (l*k)) originPoint = γ (u (m+1)) := by
        change (l*k) • originPoint = _
        rw [mul_smul]
        exact ((congrArg (l • ·) hk).trans hact)
      have hnear (x : ExampleManifold) : (actionMap k x, actionMap (l*k) x) ∈ nearPairs := by
        change (k • x,(l*k) • x) ∈ _
        rw [mul_smul]
        exact hsmall l hl (k • x)
      let Q := interpolateMaps (actionMap k) (actionMap (l*k)) hnear
      have hQ : ((Q.map (evaluateAt originPoint).continuous).cast hk.symm hk'.symm) =
          γ.subpath (u m) (u (m+1)) := by
        ext t
        change Q t originPoint = _
        rw [interpolateMaps_apply]
        have hpair : (⟨(actionMap k originPoint, actionMap (l*k) originPoint), hnear originPoint⟩ : nearPairs) =
            ⟨(γ (u m),γ (u (m+1))), by rw [← hk,← hk']; exact hnear _⟩ :=
          Subtype.ext (Prod.ext hk hk')
        rw [hpair]
        exact shortInterpolate_exampleAxis j t (u m) (u (m+1)) hstage _
      refine ⟨l*k,P.trans Q,hk',?_⟩
      have he : ((P.trans Q).map (evaluateAt originPoint).continuous).cast hstart hk'.symm =
          (((P.map (evaluateAt originPoint).continuous).cast hstart hk.symm).trans
            ((Q.map (evaluateAt originPoint).continuous).cast hk.symm hk'.symm)) := by
        rw [Path.map_trans]
        ext t
        rfl
      rw [he,hQ]
      exact (hP.hcomp (Path.Homotopic.refl _)).trans
        ⟨Path.Homotopy.subpathTransSubpath γ (u 0) (u m) (u (m+1))⟩
  obtain ⟨k,P,hk,hP⟩ := hprefix n
  have hlast : γ (u n) = originPoint := by rw [hn,γ.target]
  refine ⟨k,hk.trans hlast,P,?_⟩
  have H := hP.pathCast (selfId_fixes.symm.trans hstart.symm) hlast.symm
  have he : ((γ.subpath (u 0) (u n)).cast (selfId_fixes.symm.trans hstart.symm) hlast.symm) = γ := by
    ext t
    change γ (Icc.convexComb (u 0) (u n) t) = γ t
    rw [hu,hn,Icc.convexComb_zero_one]
  rw [he] at H
  exact H

private theorem groupPowersFix {a : K} (ha : a • originPoint = originPoint) (n : ℕ) :
    a ^ n • originPoint = originPoint := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, ih, ha]

private noncomputable def rightCompose (g : SelfMaps) : C(SelfMaps, SelfMaps) :=
  ⟨fun f => f.comp g, ContinuousMap.continuous_comp'.comp (continuous_const.prodMk continuous_id)⟩

private theorem iterateActionPath {a : K} (ha : a • originPoint = originPoint)
    (P : Path selfId (actionMap a)) (n : ℕ) :
    ∃ Q : Path selfId (actionMap (a^n)),
      (FundamentalGroup.fromPath ⟦basedEval Q selfId_fixes (groupPowersFix ha n)⟧ :
        FundamentalGroup ExampleManifold originPoint) =
      (FundamentalGroup.fromPath ⟦basedEval P selfId_fixes ha⟧)^n := by
  induction n with
  | zero =>
    have hz : actionMap (a ^ 0) = selfId := by rw [pow_zero,actionMap_one]
    let Q := (Path.refl selfId).cast rfl hz
    refine ⟨Q,?_⟩
    have he : basedEval Q selfId_fixes (groupPowersFix ha 0) = Path.refl originPoint := by
      ext t
      rfl
    rw [he,pathRefl_class,pow_zero]
  | succ n ih =>
    obtain ⟨Q,hQ⟩ := ih
    let C := rightCompose (actionMap (a^n))
    have hsrc : actionMap (a^n) = C selfId := by
      ext x
      rfl
    have htgt : actionMap (a^(n+1)) = C (actionMap a) := by
      rw [pow_succ',actionMap_mul]
      rfl
    let R : Path (actionMap (a^n)) (actionMap (a^(n+1))) := (P.map C.continuous).cast hsrc htgt
    have hR : basedEval R (groupPowersFix ha n) (groupPowersFix ha (n+1)) = basedEval P selfId_fixes ha := by
      ext t
      change P t (a^n • originPoint) = P t originPoint
      rw [groupPowersFix ha n]
    refine ⟨Q.trans R,?_⟩
    rw [basedEval_trans Q R selfId_fixes (groupPowersFix ha n) (groupPowersFix ha (n+1)),
      pathTrans_class,hR,hQ,pow_succ']

include K in
private theorem compactActionAxisLoops (j : Fin 4) :
    ∃ (n : ℕ) (ℓ : Path selfId selfId), 0 < n ∧
      (FundamentalGroup.map (evaluateAt originPoint) selfId) (FundamentalGroup.fromPath ⟦ℓ⟧) =
        (FundamentalGroup.fromPath ⟦exampleAxisLoop j⟧)^n := by
  obtain ⟨U,hU,h1,hsmall⟩ := smallMoves (K := K)
  obtain ⟨a,ha,P,hP⟩ := actionApproximatesAxis j hU h1 hsmall
  obtain ⟨n,hn,han⟩ := returns_near_one a hU h1
  obtain ⟨Q,hQ⟩ := iterateActionPath ha P n
  let R := interpolateMaps selfId (actionMap (a^n)) (hsmall (a^n) han)
  have he : basedEval R.symm (groupPowersFix ha n) selfId_fixes = Path.refl originPoint := by
    ext t
    change R.symm t originPoint = originPoint
    exact interpolateMaps_fixed selfId (actionMap (a^n)) (hsmall (a^n) han)
      (groupPowersFix ha n).symm (unitInterval.symm t)
  refine ⟨n,Q.trans R.symm,hn,?_⟩
  change FundamentalGroup.fromPath ⟦basedEval (Q.trans R.symm) selfId_fixes selfId_fixes⟧ = _
  rw [basedEval_trans _ _ selfId_fixes (groupPowersFix ha n) selfId_fixes,
    pathTrans_class,he,pathRefl_class,one_mul,hQ,Quotient.sound hP]

end CompactAction

end MO410058

open Set Filter Function Topology
open scoped unitInterval Manifold ContDiff

namespace MO410058

private noncomputable def evaluateProduct (ℓ : Fin 4 → Path selfId selfId) :
    C(ParameterTorus, ExampleManifold) :=
  ⟨fun z => loopMap (ℓ 0) (z 0) (loopMap (ℓ 1) (z 1) (loopMap (ℓ 2) (z 2)
      (loopMap (ℓ 3) (z 3) originPoint))), by
    have hc (i : Fin 4) : Continuous (fun z : ParameterTorus => loopMap (ℓ i) (z i)) :=
      (loopMap (ℓ i)).continuous.comp (continuous_apply i)
    exact (hc 0).eval ((hc 1).eval ((hc 2).eval ((hc 3).eval continuous_const)))⟩

private theorem loopSelf_zero (p : Path selfId selfId) (x : ExampleManifold) :
    loopMap p 0 x = x :=
  congrArg (fun f : SelfMaps => f x) (loopMap_zero p)

private theorem evaluateProduct_zero (ℓ : Fin 4 → Path selfId selfId) :
    evaluateProduct ℓ 0 = originPoint := by
  simp [evaluateProduct, loopSelf_zero]

private theorem evaluateProduct_coordinate (ℓ : Fin 4 → Path selfId selfId) (j : Fin 4) :
    (evaluateProduct ℓ).comp (coordinateCircle j) = (evaluateAt originPoint).comp (loopMap (ℓ j)) := by
  ext z
  fin_cases j <;> simp [evaluateProduct, coordinateCircle, loopSelf_zero, evaluateAt]

private theorem exampleAxisDeck (j : Fin 4) :
    letI := coverSimplyConnected
    exampleFGEquiv originCover (FundamentalGroup.fromPath ⟦exampleAxisLoop j⟧) =
      MulOpposite.op (deckAxis 1 j) := by
  haveI := coverSimplyConnected
  change covering.fundamentalGroupToMulOpposite ⟨originCover,rfl⟩ _ = _
  apply covering.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
  rw [MulOpposite.unop_op]
  have hmap : (stagePath j).map quotMk_continuous =
      (exampleAxisLoop j).cast rfl (covering.map_smul (deckAxis 1 j)) := by
    ext t
    rfl
  have h := covering.isCoveringMap.monodromy_eq_of_map_eq (γ := ⟦exampleAxisLoop j⟧)
    (ex := ⟨originCover,rfl⟩) (ey := ⟨deckAxis 1 j • originCover,covering.map_smul (deckAxis 1 j)⟩)
    ⟦stagePath j⟧ (congrArg Path.Homotopic.Quotient.mk hmap)
  exact congrArg Subtype.val h.symm

private theorem diagonalSelfLoopsImpossible (N : ℕ) (hN : 0 < N)
    (ℓ : Fin 4 → Path selfId selfId)
    (hℓ : ∀ j, (FundamentalGroup.map (evaluateAt originPoint) selfId)
        (FundamentalGroup.fromPath ⟦ℓ j⟧) =
      (FundamentalGroup.fromPath ⟦exampleAxisLoop j⟧)^N) : False := by
  let f : C(Torus, ExampleManifold) :=
    (evaluateProduct ℓ).comp ⟨parameterTorusHomeo.symm, parameterTorusHomeo.symm.continuous⟩
  have hf0 : f (baseExp 0) = quotMk originCover := by
    change evaluateProduct ℓ (parameterTorusHomeo.symm (baseExp 0)) = originPoint
    rw [← parameterTorusHomeo_zero, parameterTorusHomeo.symm_apply_apply, evaluateProduct_zero]
  have hline (j : Fin 4) (t : unitInterval) : f (axisLoop j t) = ℓ j t originPoint := by
    change evaluateProduct ℓ (parameterTorusHomeo.symm (axisLoop j t)) = ℓ j t originPoint
    rw [← parameterTorusHomeo_axis, parameterTorusHomeo.symm_apply_apply]
    change ((evaluateProduct ℓ).comp (coordinateCircle j)) (parameterLoop t) = ℓ j t originPoint
    rw [evaluateProduct_coordinate]
    exact congrArg (fun p : Path selfId selfId => p t originPoint) (parameterLoop_map (ℓ j))
  haveI := coverSimplyConnected
  apply noDiagonalTorusMap f originCover hf0 (N : ℤ) (by exact_mod_cast hN.ne')
  intro j
  have ht : FundamentalGroup.mapOfEq f hf0 (FundamentalGroup.fromPath ⟦axisLoop j⟧) =
      FundamentalGroup.map (evaluateAt originPoint) selfId (FundamentalGroup.fromPath ⟦ℓ j⟧) := by
    rw [FundamentalGroup.mapOfEq_apply]
    change ((Path.Homotopic.Quotient.mk (axisLoop j)).map f).cast hf0.symm hf0.symm =
      (Path.Homotopic.Quotient.mk (ℓ j)).map (evaluateAt originPoint)
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg Path.Homotopic.Quotient.mk ?_
    ext t
    exact hline j t
  rw [ht, hℓ]
  let g : FundamentalGroup ExampleManifold (quotMk originCover) := FundamentalGroup.fromPath ⟦exampleAxisLoop j⟧
  change exampleFGEquiv originCover (g^N) = _
  calc
    exampleFGEquiv originCover (g^N) = (exampleFGEquiv originCover g)^N :=
      map_pow (exampleFGEquiv originCover) g N
    _ = _ := by
      have hh : exampleFGEquiv originCover g = MulOpposite.op (deckAxis 1 j) := exampleAxisDeck j
      rw [hh, ← MulOpposite.op_pow, deckAxis_pow]

private theorem noCompactTransitiveAction (K : Type*) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MulAction K ExampleManifold]
    [ContinuousSMul K ExampleManifold] [MulAction.IsPretransitive K ExampleManifold] : False := by
  classical
  choose n ℓ hn hℓ using fun j : Fin 4 => compactActionAxisLoops (K := K) j
  let N := ∏ j : Fin 4, n j
  have hN : 0 < N := Finset.prod_pos (fun j _ => hn j)
  have hrep (j : Fin 4) : ∃ p : Path selfId selfId,
      (FundamentalGroup.map (evaluateAt originPoint) selfId) (FundamentalGroup.fromPath ⟦p⟧) =
        (FundamentalGroup.fromPath ⟦exampleAxisLoop j⟧)^N := by
    have hdiv : n j ∣ N := Finset.dvd_prod_of_mem n (Finset.mem_univ j)
    obtain ⟨r,hr⟩ := hdiv
    let P : FundamentalGroup SelfMaps selfId := (FundamentalGroup.fromPath ⟦ℓ j⟧)^r
    obtain ⟨p,hp⟩ : ∃ p : Path selfId selfId, (FundamentalGroup.fromPath ⟦p⟧ :
        FundamentalGroup SelfMaps selfId) = P := Quotient.exists_rep P.toPath
    refine ⟨p,?_⟩
    rw [hp]
    change (FundamentalGroup.map (evaluateAt originPoint) selfId)
        ((FundamentalGroup.fromPath ⟦ℓ j⟧)^r) = _
    rw [map_pow, hℓ]
    let g : FundamentalGroup ExampleManifold originPoint := FundamentalGroup.fromPath ⟦exampleAxisLoop j⟧
    change (g ^ n j) ^ r = g ^ N
    rw [hr]
    exact (pow_mul g (n j) r).symm
  choose p hp using hrep
  exact diagonalSelfLoopsImpossible N hN p hp

end MO410058


open Set Function Topology Filter MeasureTheory Manifold Bundle
open scoped Manifold ContDiff Bundle ENNReal NNReal InnerProductSpace unitInterval

namespace MO410547Metric

section Riemannian

variable {n : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  [T3Space X]


private noncomputable abbrev riemannianSpace
    (g : Bundle.ContMDiffRiemannianMetric ((𝓡 n)) ∞ (EuclideanSpace ℝ (Fin n)) (TangentSpace ((𝓡 n)) (M := X))) : EMetricSpace X := by
  letI : RiemannianBundle (TangentSpace ((𝓡 n)) (M := X)) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (TangentSpace ((𝓡 n)) (M := X)) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  exact EMetricSpace.ofRiemannianMetric ((𝓡 n)) X

private theorem metricPreserving_isometry (g : Bundle.ContMDiffRiemannianMetric ((𝓡 n)) ∞ (EuclideanSpace ℝ (Fin n)) (TangentSpace ((𝓡 n)) (M := X)))
    (f : Diffeomorph ((𝓡 n)) ((𝓡 n)) X X ∞)
    (h : ∀ (z : X) (u v : (TangentSpace ((𝓡 n)) (M := X)) z),
      g.inner (f z) (mfderiv ((𝓡 n)) ((𝓡 n)) f z u) (mfderiv ((𝓡 n)) ((𝓡 n)) f z v) = g.inner z u v) :
    letI : EMetricSpace X := riemannianSpace g
    Isometry f := by
  letI : RiemannianBundle (TangentSpace ((𝓡 n)) (M := X)) := ⟨g.toRiemannianMetric⟩
  letI : EMetricSpace X := riemannianSpace g
  intro x y
  change riemannianEDist ((𝓡 n)) (f x) (f y) = riemannianEDist ((𝓡 n)) x y
  have hn (z : X) (u : (TangentSpace ((𝓡 n)) (M := X)) z) : ‖mfderiv ((𝓡 n)) ((𝓡 n)) f z u‖ₑ = ‖u‖ₑ := by
    have hh := h z u u
    change ⟪mfderiv ((𝓡 n)) ((𝓡 n)) f z u, mfderiv ((𝓡 n)) ((𝓡 n)) f z u⟫_ℝ = ⟪u,u⟫_ℝ at hh
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
    have he : ‖mfderiv ((𝓡 n)) ((𝓡 n)) f z u‖ = ‖u‖ := by
      nlinarith [norm_nonneg (mfderiv ((𝓡 n)) ((𝓡 n)) f z u), norm_nonneg u]
    simpa only [← ofReal_norm] using congrArg ENNReal.ofReal he
  have f1 : ContMDiff ((𝓡 n)) ((𝓡 n)) 1 f := f.contMDiff.of_le (by norm_num)
  have f1inv : ContMDiff ((𝓡 n)) ((𝓡 n)) 1 f.symm := f.symm.contMDiff.of_le (by norm_num)
  have len {a b : X} (p : Path a b) (hp : ContMDiff (𝓡∂ 1) ((𝓡 n)) 1 p) :
      (∫⁻ t : unitInterval, ‖mfderiv (𝓡∂ 1) ((𝓡 n)) (p.map f.continuous) t 1‖ₑ) =
        (∫⁻ t : unitInterval, ‖mfderiv (𝓡∂ 1) ((𝓡 n)) p t 1‖ₑ) := by
    apply lintegral_congr
    intro t
    change ‖mfderiv (𝓡∂ 1) ((𝓡 n)) (f ∘ p) t 1‖ₑ = _
    rw [mfderiv_comp _ (f1.mdifferentiableAt one_ne_zero) (hp.mdifferentiableAt one_ne_zero)]
    exact hn _ _
  rw [riemannianEDist, riemannianEDist]
  apply le_antisymm
  · refine le_iInf fun p => le_iInf fun hp => ?_
    have hp' : ContMDiff (𝓡∂ 1) ((𝓡 n)) 1 (p.map f.continuous) := f1.comp hp
    exact (biInf_le _ hp').trans_eq (len p hp)
  · refine le_iInf fun p => le_iInf fun hp => ?_
    let q := (p.map f.symm.continuous).cast (f.symm_apply_apply x).symm (f.symm_apply_apply y).symm
    have hq : ContMDiff (𝓡∂ 1) ((𝓡 n)) 1 q := f1inv.comp hp
    have hqp : q.map f.continuous = p := by
      ext t
      exact f.apply_symm_apply _
    have hpq := len q hq
    rw [hqp] at hpq
    exact (biInf_le _ hq).trans_eq hpq.symm

end Riemannian

section CompactIsometries

variable (X : Type) [EMetricSpace X] [CompactSpace X]

private def maps (k : ((X ≃ᵢ X))) : (C(X,X)) × (C(X,X)) :=
  (⟨k,k.isometry.continuous⟩, ⟨k.symm,k.symm.isometry.continuous⟩)

local instance : TopologicalSpace ((X ≃ᵢ X)) := TopologicalSpace.induced (maps X) inferInstance

private theorem maps_inducing : IsInducing (maps X) := ⟨rfl⟩

private theorem maps_continuous : Continuous (maps X) := (maps_inducing X).continuous

local instance : IsTopologicalGroup ((X ≃ᵢ X)) where
  continuous_mul := (maps_inducing X).continuous_iff.mpr (by
    have hₗ : Continuous (fun p : ((X ≃ᵢ X)) × ((X ≃ᵢ X)) => maps X p.1) :=
      (maps_continuous X).comp continuous_fst
    have hᵣ : Continuous (fun p : ((X ≃ᵢ X)) × ((X ≃ᵢ X)) => maps X p.2) :=
      (maps_continuous X).comp continuous_snd
    have h₁ : Continuous (fun p : ((X ≃ᵢ X)) × ((X ≃ᵢ X)) => (maps X p.1).1.comp (maps X p.2).1) :=
      ContinuousMap.continuous_comp'.comp (hᵣ.fst.prodMk hₗ.fst)
    have h₂ : Continuous (fun p : ((X ≃ᵢ X)) × ((X ≃ᵢ X)) => (maps X p.2).2.comp (maps X p.1).2) :=
      ContinuousMap.continuous_comp'.comp (hₗ.snd.prodMk hᵣ.snd)
    exact h₁.prodMk h₂)
  continuous_inv := (maps_inducing X).continuous_iff.mpr
    (continuous_swap.comp (maps_continuous X))

local instance : MulAction ((X ≃ᵢ X)) X where
  smul k x := k x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local instance : ContinuousSMul ((X ≃ᵢ X)) X where
  continuous_smul := (continuous_eval : Continuous fun p : (C(X,X)) × X => p.1 p.2).comp
    ((continuous_fst.comp ((maps_continuous X).comp continuous_fst)).prodMk continuous_snd)

private theorem allIsometries_compact : IsCompact {f : (C(X,X)) | Isometry f} := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have hs : ContinuousMap.toFun '' {f : (C(X,X)) | Isometry f} = {f : X → X | Isometry f} := by
      ext f
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact hp
      · intro hf
        exact ⟨⟨f, hf.continuous⟩, hf, rfl⟩
    rw [hs]
    have heq : {f : X → X | Isometry f} =
        ⋂ x : X, ⋂ y : X, {f | edist (f x) (f y) = edist x y} := by
      ext f
      simp only [mem_ofPred_eq, mem_iInter, Isometry]
    rw [heq]
    apply IsClosed.isCompact
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq ((continuous_apply x).edist (continuous_apply y)) continuous_const
  · apply UniformEquicontinuous.equicontinuous
    rw [Filter.HasBasis.uniformEquicontinuous_iff uniformity_basis_edist uniformity_basis_edist]
    intro e he
    refine ⟨e,he,fun x y hxy f => ?_⟩
    change edist (f.val x) (f.val y) < e
    rw [f.property x y]
    exact hxy

private theorem compactIsometryGroup : CompactSpace ((X ≃ᵢ X)) := by
  let S : Set (C(X,X)) := {f | Isometry f}
  let R : Set ((C(X,X)) × (C(X,X))) := {p | p.1.comp p.2 = ContinuousMap.id X ∧
                           p.2.comp p.1 = ContinuousMap.id X}
  have hR : IsClosed R :=
    (isClosed_eq (ContinuousMap.continuous_comp'.comp continuous_swap) continuous_const).inter
      (isClosed_eq ContinuousMap.continuous_comp' continuous_const)
  have hr : range (maps X) = (S ×ˢ S) ∩ R := by
    ext p
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨⟨k.isometry,k.symm.isometry⟩,
        ⟨ContinuousMap.ext k.apply_symm_apply,ContinuousMap.ext k.symm_apply_apply⟩⟩
    · rintro ⟨⟨h₁,h₂⟩, hi, hj⟩
      let k : ((X ≃ᵢ X)) :=
        ⟨⟨p.1,p.2,fun x => DFunLike.congr_fun hj x, fun x => DFunLike.congr_fun hi x⟩,h₁⟩
      exact ⟨k,rfl⟩
  constructor
  apply (maps_inducing X).isCompact_iff.mpr
  rw [image_univ, hr]
  exact ((allIsometries_compact X).prod (allIsometries_compact X)).inter_right hR

private theorem exists_compact_transitive_isometry_group
    (h : ∀ x y : X, ∃ f : ((X ≃ᵢ X)), f x = y) :
    ∃ (G : Type) (grp : Group G) (top : TopologicalSpace G),
      letI := grp
      letI := top
      CompactSpace G ∧ IsTopologicalGroup G ∧
        ∃ act : MulAction G X,
          letI := act
          ContinuousSMul G X ∧ MulAction.IsPretransitive G X :=
  ⟨((X ≃ᵢ X)), inferInstance, inferInstance, compactIsometryGroup X, inferInstance,
    inferInstance, inferInstance, ⟨h⟩⟩

end CompactIsometries

end MO410547Metric


open Set Function Topology Filter Manifold
open scoped Manifold ContDiff

namespace MO410547Smooth

section Quotient

variable {E M Q D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [TopologicalSpace Q] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

variable {q : M → Q} (hq : IsLocalHomeomorph q) {r : Q → M} (hr : RightInverse r q)
  (d : D → M → M) (hd : ∀ a, ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (d a))
  (hπ : ∀ a x, q (d a x) = q x)
  (hdeck : ∀ x y, q x = q y → ∃ a, d a x = y)

include hd hπ hdeck in
private theorem inverse_germ {Z : Type} [TopologicalSpace Z] {k : Z → M} {z : Z}
    (hk : ContinuousAt k z) (m : M) (hm : q (k z) ∈ (hq.localInverseAt m).source) :
    ∃ a, (hq.localInverseAt m ∘ q ∘ k) =ᶠ[𝓝 z] d a ∘ k := by
  let e := hq.localInverseAt m
  have hc : q (e (q (k z))) = q (k z) := hq.apply_localInverseAt_of_mem hm
  obtain ⟨a, ha⟩ := hdeck (k z) (e (q (k z))) hc.symm
  have h₁ : ∀ᶠ t in 𝓝 z, q (k t) ∈ e.source :=
    (hq.continuous.continuousAt.comp hk) (e.open_source.mem_nhds hm)
  have h₂ : ∀ᶠ t in 𝓝 z, d a (k t) ∈ e.target := by
    refine ((hd a).continuous.continuousAt.comp hk) (e.open_target.mem_nhds ?_)
    change d a (k z) ∈ e.target
    rw [ha]
    exact e.map_source hm
  refine ⟨a, ?_⟩
  filter_upwards [h₁, h₂] with t ht ht'
  exact hq.injOn_localInverseAt_target (e.map_source ht) ht'
    ((hq.apply_localInverseAt_of_mem ht).trans (hπ a (k t)).symm)

include hd hπ hdeck in
private theorem quotient_manifold :
    letI := hq.chartedSpaceOfRightInverse (H := E) hr
    IsManifold (𝓘(ℝ,E)) ∞ Q := by
  letI := hq.chartedSpaceOfRightInverse (H := E) hr
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
  let e := hq.localInverseAt (r u)
  let e' := hq.localInverseAt (r v)
  let c := chartAt E (r u)
  let c' := chartAt E (r v)
  let A := e.trans c
  let B := e'.trans c'
  change ContDiffOn ℝ ∞ ((𝓘(ℝ,E)) ∘ (A.symm.trans B) ∘ ((𝓘(ℝ,E))).symm)
    (((𝓘(ℝ,E))).symm ⁻¹' (A.symm.trans B).source ∩ range (𝓘(ℝ,E)))
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id,
    preimage_id_eq, range_id, inter_univ]
  intro z hz
  have hzA : z ∈ A.target := hz.1
  have hzB : A.symm z ∈ B.source := hz.2
  have hc : z ∈ c.target := hzA.1
  have heq (w : E) : A.symm w = q (c.symm w) := by
    change e.symm (c.symm w) = q (c.symm w)
    exact congrFun (hq.localInverseAt_symm (r u)) _
  have hx : q (c.symm z) ∈ e'.source := by
    rw [← heq z]
    exact hzB.1
  obtain ⟨a, ha⟩ := inverse_germ hq d hd hπ hdeck
    ((c.continuousOn_symm.continuousAt (c.open_target.mem_nhds hc))) (r v) hx
  have hya : d a (c.symm z) = e' (q (c.symm z)) := (ha.eq_of_nhds).symm
  have hcy : d a (c.symm z) ∈ c'.source := by
    rw [hya, ← heq z]
    exact hzB.2
  have H : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (c' ∘ d a ∘ c.symm) z :=
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (r v)) hcy).comp z
      (((hd a).contMDiffAt).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (r u)) hc))
  apply ContDiffAt.contDiffWithinAt
  apply H.contDiffAt.congr_of_eventuallyEq
  filter_upwards [ha] with w hw
  change c' (e' (A.symm w)) = c' (d a (c.symm w))
  rw [heq w]
  exact congrArg c' hw

include hd hπ hdeck in
private theorem quotient_smooth :
    letI := hq.chartedSpaceOfRightInverse (H := E) hr
    ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ q := by
  letI := hq.chartedSpaceOfRightInverse (H := E) hr
  intro x
  let y := q x
  let e := hq.localInverseAt (r y)
  let c := chartAt E (r y)
  refine contMDiffAt_iff_target.mpr ⟨hq.continuous.continuousAt, ?_⟩
  have hx : y ∈ e.source := hr y ▸ hq.apply_self_mem_localInverseAt_source (x := r y)
  obtain ⟨a, ha⟩ := inverse_germ hq d hd hπ hdeck
    (continuousAt_id (x := x)) (r y) hx
  have hax : d a x = r y := by
    have H := ha.eq_of_nhds.symm
    change d a x = e y at H
    have hh : e (q (r y)) = r y := hq.localInverseAt_apply_self (x := r y)
    rw [hr y] at hh
    exact H.trans hh
  have hs : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (c ∘ d a) x :=
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (r y))
      (hax.symm ▸ mem_chart_source E (r y))).comp x ((hd a).contMDiffAt)
  apply hs.congr_of_eventuallyEq
  filter_upwards [ha] with u hu
  change c (e (q u)) = c (d a u)
  exact congrArg c hu

private theorem chosen_section_smooth (y : Q) :
    letI := hq.chartedSpaceOfRightInverse (H := E) hr
    ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (hq.localInverseAt (r y)) y := by
  letI := hq.chartedSpaceOfRightInverse (H := E) hr
  let e := hq.localInverseAt (r y)
  let c := chartAt E (r y)
  let A := e.trans c
  have hy : y ∈ A.source := mem_chart_source E y
  have hx : A y ∈ A.target := A.map_source hy
  rw [contMDiffAt_iff_source, show range (𝓘(ℝ,E)) = univ by simp, contMDiffWithinAt_univ]
  change ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ (e ∘ A.symm) (A y)
  have hc : ContMDiffAt (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ c.symm (A y) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (r y)) hx.1
  apply hc.congr_of_eventuallyEq
  filter_upwards [A.open_target.mem_nhds hx] with z hz
  change e (e.symm (c.symm z)) = c.symm z
  exact e.right_inv hz.2

include hd hπ hdeck in
private theorem smooth_descent {G E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace G] [ChartedSpace E' G]
    (F : G × M → M) (hF : ContMDiff (𝓘(ℝ,E').prod (𝓘(ℝ,E))) (𝓘(ℝ,E)) ∞ F)
    (F' : G × Q → Q) (hF' : ∀ g x, F' (g,q x) = q (F (g,x))) :
    letI := hq.chartedSpaceOfRightInverse (H := E) hr
    ContMDiff (𝓘(ℝ,E').prod (𝓘(ℝ,E))) (𝓘(ℝ,E)) ∞ F' := by
  letI := hq.chartedSpaceOfRightInverse (H := E) hr
  rintro ⟨g,y⟩
  let e := hq.localInverseAt (r y)
  have he := chosen_section_smooth (E := E) hq hr y
  have hmap : ContMDiffAt (𝓘(ℝ,E').prod (𝓘(ℝ,E))) (𝓘(ℝ,E').prod (𝓘(ℝ,E))) ∞
      (fun z : G × Q => (z.1, e z.2)) (g,y) :=
    contMDiff_fst.contMDiffAt.prodMk ((he.comp _ contMDiff_snd.contMDiffAt))
  have hs := (quotient_smooth hq hr d hd hπ hdeck).contMDiffAt.comp _
    (hF.contMDiffAt.comp _ hmap)
  apply hs.congr_of_eventuallyEq
  have hy : y ∈ e.source := hr y ▸ hq.apply_self_mem_localInverseAt_source (x := r y)
  have hf : ∀ᶠ z : G × Q in 𝓝 (g,y), z.2 ∈ e.source :=
    continuousAt_snd (e.open_source.mem_nhds hy)
  filter_upwards [hf] with z hz
  change F' (z.1,z.2) = q (F (z.1,e z.2))
  rw [← hF', hq.apply_localInverseAt_of_mem hz]

end Quotient

end MO410547Smooth


open Set Function Topology Filter Manifold
open scoped Manifold ContDiff

namespace MO410547Smooth

section Rechart

variable {E E' M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace M] [ChartedSpace E M] (e : E ≃L[ℝ] E')

private def linearRechart : ChartedSpace E' M where
  atlas := (fun c : OpenPartialHomeomorph M E => c ≫ₕ e.toHomeomorph.toOpenPartialHomeomorph) '' atlas E M
  chartAt x := chartAt E x ≫ₕ e.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := by simpa using mem_chart_source E x
  chart_mem_atlas x := ⟨chartAt E x, chart_mem_atlas E x, rfl⟩

private theorem linearRechart_manifold [IsManifold (𝓘(ℝ,E)) ∞ M] :
    letI := linearRechart (M := M) e
    IsManifold (𝓘(ℝ,E')) ∞ M := by
  letI := linearRechart (M := M) e
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  let t := e.toHomeomorph.toOpenPartialHomeomorph
  change ContDiffOn ℝ ∞ ((𝓘(ℝ,E')) ∘ ((c.trans t).symm.trans (c'.trans t)) ∘ ((𝓘(ℝ,E'))).symm) _
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id,
    preimage_id_eq, range_id, inter_univ]
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
    ← OpenPartialHomeomorph.trans_assoc c.symm c' t]
  have h : ContDiffOn ℝ ∞ (c.symm.trans c') (c.symm.trans c').source := by
    have hg := StructureGroupoid.compatible (G := contDiffGroupoid ∞ (𝓘(ℝ,E))) hc hc'
    exact (contMDiffOn_of_mem_contDiffGroupoid hg).contDiffOn
  change ContDiffOn ℝ ∞ (e ∘ (c.symm.trans c') ∘ e.symm) _
  refine (e.contDiff.comp_contDiffOn (h.comp e.symm.contDiff.contDiffOn ?_))
  intro x hx
  exact hx.2.1

private theorem linearRechart_to_old :
    letI := linearRechart (M := M) e
    ContMDiff (𝓘(ℝ,E')) (𝓘(ℝ,E)) ∞ (id : M → M) := by
  letI := linearRechart (M := M) e
  intro x
  refine contMDiffAt_iff.mpr ⟨continuousAt_id, ?_⟩
  let c := chartAt E x
  change ContDiffWithinAt ℝ ∞ (c ∘ c.symm ∘ e.symm) (range (𝓘(ℝ,E'))) (e (c x))
  apply ContDiffAt.contDiffWithinAt
  apply e.symm.contDiff.contDiffAt.congr_of_eventuallyEq
  have hc : c.target ∈ 𝓝 (c x) := c.open_target.mem_nhds (c.map_source (mem_chart_source E x))
  have H : ∀ᶠ z in 𝓝 (e (c x)), e.symm z ∈ c.target :=
    e.symm.continuous.continuousAt (by simpa using hc)
  filter_upwards [H] with z hz
  exact c.right_inv hz

private theorem linearRechart_from_old :
    letI := linearRechart (M := M) e
    ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E')) ∞ (id : M → M) := by
  letI := linearRechart (M := M) e
  intro x
  refine contMDiffAt_iff.mpr ⟨continuousAt_id, ?_⟩
  let c := chartAt E x
  change ContDiffWithinAt ℝ ∞ (e ∘ c ∘ c.symm) (range (𝓘(ℝ,E))) (c x)
  apply ContDiffAt.contDiffWithinAt
  apply e.contDiff.contDiffAt.congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds (c.map_source (mem_chart_source E x))] with z hz
  exact congrArg e (c.right_inv hz)

end Rechart

end MO410547Smooth

open Set Function Topology Filter Manifold
open scoped Manifold ContDiff

namespace MO410058

open MO410547Smooth

private abbrev StandardSphere := Metric.sphere (0 : Quaternion ℝ) 1
private abbrev V3 := EuclideanSpace ℝ (Fin 3)
private abbrev V7 := EuclideanSpace ℝ (Fin 7)
private abbrev CoverModel := Base × V3

private theorem sphereHomeoLocal : IsLocalHomeomorph (sphereHomeo.symm : StandardSphere → QuaternionSphere) :=
  sphereHomeo.symm.isLocalHomeomorph

private theorem sphereHomeoRight :
    RightInverse (sphereHomeo : QuaternionSphere → StandardSphere) sphereHomeo.symm :=
  sphereHomeo.symm_apply_apply

private noncomputable instance sphereChart : ChartedSpace V3 QuaternionSphere :=
  sphereHomeoLocal.chartedSpaceOfRightInverse sphereHomeoRight

private theorem trivialDeck {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ∀ x y, e x = e y → ∃ d : Unit, (id : X → X) x = y :=
  fun _ _ h => ⟨(), e.injective h⟩

private instance quaternionSphere_manifold : IsManifold ((𝓡 3)) ∞ QuaternionSphere :=
  quotient_manifold sphereHomeoLocal sphereHomeoRight (fun _ : Unit => id)
    (fun _ => contMDiff_id) (by intros; rfl) (trivialDeck sphereHomeo.symm)

private theorem sphereHomeoSymm_smooth : ContMDiff ((𝓡 3)) ((𝓡 3)) ∞ sphereHomeo.symm :=
  quotient_smooth sphereHomeoLocal sphereHomeoRight (fun _ : Unit => id)
    (fun _ => contMDiff_id) (by intros; rfl) (trivialDeck sphereHomeo.symm)

private theorem sphereHomeo_smooth : ContMDiff ((𝓡 3)) ((𝓡 3)) ∞ sphereHomeo := by
  intro x
  let e := sphereHomeoLocal.localInverseAt (sphereHomeo x)
  have he : x ∈ e.source := sphereHomeoRight x ▸ sphereHomeoLocal.apply_self_mem_localInverseAt_source
  apply (chosen_section_smooth (E := V3) sphereHomeoLocal sphereHomeoRight x).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds he] with y hy
  exact sphereHomeo.symm.injective ((sphereHomeoRight y).trans
    (sphereHomeoLocal.apply_localInverseAt_of_mem hy).symm)

private theorem qs_coe_smooth :
    ContMDiff ((𝓡 3)) (𝓘(ℝ,Quaternion ℝ)) ∞ (Subtype.val : QuaternionSphere → Quaternion ℝ) := by
  exact (contMDiff_coe_sphere (n := 3) (m := ∞)).comp sphereHomeo_smooth

private theorem qs_smooth_of_coe {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold J ∞ X]
    (f : X → QuaternionSphere) (hf : ContMDiff J (𝓘(ℝ,Quaternion ℝ)) ∞ fun x => (f x).val) :
    ContMDiff J ((𝓡 3)) ∞ f := by
  have hh := hf.codRestrict_sphere (n := 3) (fun x => by
    change dist (f x).val 0 = 1
    rw [dist_zero_right, (f x).property])
  exact sphereHomeoSymm_smooth.comp hh

private noncomputable instance coverProdChart : ChartedSpace CoverModel Cover :=
  prodChartedSpace Base Base V3 QuaternionSphere

private instance coverProd_manifold : IsManifold (𝓘(ℝ,CoverModel)) ∞ Cover := by
  rw [modelWithCornersSelf_prod]
  exact (IsManifold.prod Base QuaternionSphere :
    IsManifold (𝓘(ℝ, Base).prod ((𝓡 3))) ∞ (Base × QuaternionSphere))

private noncomputable def coverLinear : CoverModel ≃L[ℝ] V7 :=
  modelEquiv CoverModel 7 (by
    rw [Module.finrank_prod, Module.finrank_fin_fun, finrank_euclideanSpace_fin])

private noncomputable instance coverChart : ChartedSpace V7 Cover :=
  linearRechart coverLinear

private instance cover_manifold : IsManifold ((𝓡 7)) ∞ Cover :=
  linearRechart_manifold coverLinear

private theorem coverOld_fst : ContMDiff (𝓘(ℝ,CoverModel)) 𝓘(ℝ,Base) ∞ (Prod.fst : Cover → Base) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

private theorem coverOld_snd : ContMDiff (𝓘(ℝ,CoverModel)) ((𝓡 3)) ∞ (Prod.snd : Cover → QuaternionSphere) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

private theorem cover_fst_smooth : ContMDiff ((𝓡 7)) 𝓘(ℝ,Base) ∞ (Prod.fst : Cover → Base) :=
  coverOld_fst.comp (linearRechart_to_old coverLinear)

private theorem cover_snd_smooth : ContMDiff ((𝓡 7)) ((𝓡 3)) ∞ (Prod.snd : Cover → QuaternionSphere) :=
  coverOld_snd.comp (linearRechart_to_old coverLinear)

private theorem cover_mk_smooth {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    (J : ModelWithCorners ℝ E H) {f : X → Base} {g : X → QuaternionSphere}
    (hf : ContMDiff J 𝓘(ℝ,Base) ∞ f) (hg : ContMDiff J ((𝓡 3)) ∞ g) :
    ContMDiff J ((𝓡 7)) ∞ (fun x => (f x,g x) : X → Cover) := by
  apply (linearRechart_from_old coverLinear).comp
  rw [modelWithCornersSelf_prod]
  exact hf.prodMk hg

private theorem baseCross_smooth : ContDiff ℝ ∞ (fun z : Base × Base => baseCross z.1 z.2) := by
  unfold baseCross
  fun_prop

private instance quaternion_smooth_mul : ContMDiffMul (𝓘(ℝ,Quaternion ℝ)) ∞ (Quaternion ℝ) where
  contMDiff_mul := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_mul : ContDiff ℝ ∞
      (fun p : Quaternion ℝ × Quaternion ℝ => p.1 * p.2)).contMDiff

private theorem lattice_smooth (a : DiscreteLattice) :
    ContMDiff ((𝓡 7)) ((𝓡 7)) ∞ (a • · : Cover → Cover) := by
  have h₁ : ContMDiff ((𝓡 7)) 𝓘(ℝ,Base) ∞ (fun v : Cover => latticeBase a + v.1) :=
    contMDiff_const.add cover_fst_smooth
  have hb : ContMDiff ((𝓡 7)) 𝓘(ℝ,ℝ) ∞ (fun v : Cover => baseCross v.1 (latticeBase a)) := by
    change ContMDiff ((𝓡 7)) 𝓘(ℝ,ℝ) ∞ ((fun z : Base × Base => baseCross z.1 z.2) ∘
      fun v : Cover => (v.1, latticeBase a))
    apply baseCross_smooth.contMDiff.comp
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact cover_fst_smooth.prodMk contMDiff_const
  have h₂ : ContMDiff ((𝓡 7)) ((𝓡 3)) ∞ (fun v : Cover => (latticeSMul a v).2) := by
    apply qs_smooth_of_coe ((𝓡 7))
    exact (qs_coe_smooth.comp cover_snd_smooth).mul (phaseValue_smooth.contMDiff.comp hb)
  exact cover_mk_smooth ((𝓡 7)) h₁ h₂

private noncomputable def exampleSection : ExampleManifold → Cover :=
  quotMk_surjective.hasRightInverse.choose

private theorem exampleSection_rightInverse : RightInverse exampleSection quotMk :=
  quotMk_surjective.hasRightInverse.choose_spec

private theorem quotMk_local : IsLocalHomeomorph quotMk :=
  covering.isCoveringMap.isLocalHomeomorph

private theorem quotMk_deck (x y : Cover) (h : quotMk x = quotMk y) :
    ∃ a : DiscreteLattice, a • x = y :=
  covering.apply_eq_iff_mem_orbit.mp h.symm

private noncomputable instance exampleChart : ChartedSpace V7 ExampleManifold :=
  quotMk_local.chartedSpaceOfRightInverse exampleSection_rightInverse

private instance exampleManifold_smooth : IsManifold ((𝓡 7)) ∞ ExampleManifold :=
  quotient_manifold quotMk_local exampleSection_rightInverse (fun a : DiscreteLattice => (a • ·))
    lattice_smooth (fun a _ => covering.map_smul a) quotMk_deck

private theorem genuineCoordinate_smooth : ContMDiff ((𝓡 9)) ((𝓡 9)) ∞ groupCoordinate :=
  contMDiff_isOpenEmbedding groupCoordinate_open

private theorem ambientPair_smooth :
    ContMDiff ((𝓡 9)) 𝓘(ℝ,AmbientGroup) ∞ ambientPair := by
  have h := chartLinear.symm.contDiff.contMDiff.comp genuineCoordinate_smooth
  apply h.congr
  intro x
  exact (chartLinear.symm_apply_apply (ambientPair x)).symm

private instance genuineLie : LieGroup ((𝓡 9)) ∞ GenuineGroup where
  toIsManifold := groupCoordinate_open.isManifold_singleton
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding groupCoordinate_open
    have h₀ : ContMDiff (((𝓡 9)).prod ((𝓡 9))) 𝓘(ℝ, AmbientGroup × AmbientGroup) ∞
        (fun p : GenuineGroup × GenuineGroup => (ambientPair p.1, ambientPair p.2)) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact (ambientPair_smooth.comp contMDiff_fst).prodMk (ambientPair_smooth.comp contMDiff_snd)
    have h := chartLinear.contDiff.contMDiff.comp (ambientMul_smooth.contMDiff.comp h₀)
    apply h.congr
    intro p
    exact congrArg chartLinear (ambientPair_mul p.1 p.2).symm
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding groupCoordinate_open
    intro x
    have hInv : ContMDiffAt 𝓘(ℝ, AmbientGroup) 𝓘(ℝ, AmbientGroup) ∞ ambientInv (ambientPair x) :=
      contMDiffAt_iff_contDiffAt.mpr (ambientInv_smooth x)
    have h := chartLinear.contDiff.contMDiff.contMDiffAt.comp x
      (hInv.comp x (ambientPair_smooth x))
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall fun y => congrArg chartLinear (ambientPair_inv y)

private abbrev ActionDomain := GenuineGroup × Cover

set_option maxHeartbeats 1000000 in
private theorem genuine_cover_smooth :
    ContMDiff ((((𝓡 9)).prod ((𝓡 7)))) ((𝓡 7)) ∞ (fun p : ActionDomain => (genuineActionHom p.1) • p.2) := by
  have ha : ContMDiff ((((𝓡 9)).prod ((𝓡 7)))) (𝓘(ℝ,Heis)) ∞ (fun p : ActionDomain => p.1.1) :=
    (ContinuousLinearMap.fst ℝ Heis (Quaternion ℝ)).contMDiff.comp
      (ambientPair_smooth.comp contMDiff_fst)
  have hg : ContMDiff ((((𝓡 9)).prod ((𝓡 7)))) (𝓘(ℝ,Quaternion ℝ)) ∞ (fun p : ActionDomain => p.1.2.val) :=
    (ContinuousLinearMap.snd ℝ Heis (Quaternion ℝ)).contMDiff.comp
      (ambientPair_smooth.comp contMDiff_fst)
  have hx : ContMDiff ((((𝓡 9)).prod ((𝓡 7)))) (𝓘(ℝ,Base)) ∞ (fun p : ActionDomain => p.2.1) :=
    cover_fst_smooth.comp contMDiff_snd
  have hq : ContMDiff ((((𝓡 9)).prod ((𝓡 7)))) (𝓘(ℝ,Quaternion ℝ)) ∞ (fun p : ActionDomain => p.2.2.val) :=
    qs_coe_smooth.comp (cover_snd_smooth.comp contMDiff_snd)
  have hb' : ContDiff ℝ ∞ heisBase := by
    apply contDiff_pi.mpr
    intro i
    have he (h : Heis) : heisBase h i = h (Fin.castLE (by decide : 4 ≤ 5) i) := by
      fin_cases i <;> rfl
    rw [show (fun h : Heis => heisBase h i) =
      (fun h : Heis => h (Fin.castLE (by decide : 4 ≤ 5) i)) from funext he]
    exact (EuclideanSpace.proj (Fin.castLE (by decide : 4 ≤ 5) i) : Heis →L[ℝ] ℝ).contDiff
  have hb : ContMDiff ((((𝓡 9)).prod ((𝓡 7)))) (𝓘(ℝ,Base)) ∞ (fun p : ActionDomain => heisBase p.1.1) :=
    hb'.contMDiff.comp ha
  have ht : ContMDiff ((((𝓡 9)).prod ((𝓡 7)))) (𝓘(ℝ,ℝ)) ∞ (fun p : ActionDomain => p.1.1 4) :=
    (EuclideanSpace.proj (4 : Fin 5) : Heis →L[ℝ] ℝ).contDiff.contMDiff.comp ha
  have hcross : ContMDiff ((((𝓡 9)).prod ((𝓡 7)))) (𝓘(ℝ,ℝ)) ∞ (fun p : ActionDomain => baseCross (heisBase p.1.1) p.2.1) := by
    change ContMDiff ((((𝓡 9)).prod ((𝓡 7)))) (𝓘(ℝ,ℝ)) ∞ ((fun z : Base × Base => baseCross z.1 z.2) ∘
      fun p : ActionDomain => (heisBase p.1.1, p.2.1))
    apply baseCross_smooth.contMDiff.comp
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hb.prodMk hx
  have hnorm : ContMDiff ((((𝓡 9)).prod ((𝓡 7)))) (𝓘(ℝ,ℝ)) ∞ (fun p : ActionDomain => ‖p.1.2.val‖) := by
    intro p
    exact (contMDiffAt_iff_contDiffAt.mpr
      (contDiffAt_norm ℝ (Units.ne_zero p.1.2))).comp p (hg p)
  have hN : ContMDiff ((((𝓡 9)).prod ((𝓡 7)))) (𝓘(ℝ,Quaternion ℝ)) ∞ (fun p : ActionDomain => (unitNormalize p.1.2).val) :=
    (hnorm.inv₀ (fun p => norm_ne_zero_iff.mpr (Units.ne_zero p.1.2))).smul hg
  have h₁ : ContMDiff ((((𝓡 9)).prod ((𝓡 7)))) (𝓘(ℝ,Base)) ∞
      (fun p : ActionDomain => ((genuineActionHom p.1) • p.2).1) := hb.add hx
  have h₂ : ContMDiff ((((𝓡 9)).prod ((𝓡 7)))) ((𝓡 3)) ∞
      (fun p : ActionDomain => ((genuineActionHom p.1) • p.2).2) := by
    apply qs_smooth_of_coe ((((𝓡 9)).prod ((𝓡 7))))
    exact (hN.mul hq).mul (phaseValue_smooth.contMDiff.comp (ht.add hcross))
  exact cover_mk_smooth ((((𝓡 9)).prod ((𝓡 7)))) h₁ h₂

private instance genuineExample_smooth : ContMDiffSMul ((𝓡 9)) ((𝓡 7)) ∞ GenuineGroup ExampleManifold :=
  ⟨smooth_descent quotMk_local exampleSection_rightInverse (fun a : DiscreteLattice => (a • ·))
      lattice_smooth (fun a _ => covering.map_smul a) quotMk_deck
      (fun p : ActionDomain => genuineActionHom p.1 • p.2) genuine_cover_smooth
      (fun p : GenuineGroup × ExampleManifold => p.1 • p.2) (fun _ _ => rfl)⟩

private theorem exampleCommutatorFinite :
    Finite ↥(commutator (FundamentalGroup ExampleManifold originPoint)) := by
  haveI := coverSimplyConnected
  let e := exampleFGEquiv originCover
  have h : commutator (FundamentalGroup ExampleManifold originPoint) = ⊥ := by
    refine (commutator_eq_bot_iff _).mpr ⟨⟨fun a b => e.injective ?_⟩⟩
    exact (map_mul e a b).trans ((mul_comm (e a) (e b)).trans (map_mul e b a).symm)
  rw [h]
  infer_instance

private theorem exampleSmoothHomogeneous : OMA.S_mo_410547.SmoothHomogeneous 7 ExampleManifold := by
  haveI : SecondCountableTopology GenuineGroup := groupCoordinate_open.isEmbedding.secondCountableTopology
  exact ⟨9,GenuineGroup,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,genuineExampleAction,inferInstance,inferInstance⟩

private theorem example_not_homogeneous :
    ¬ OMA.S_mo_410547.RiemannianHomogeneous 7 ExampleManifold := by
  intro h
  obtain ⟨g, hg⟩ := h
  have hc : CompactSpace ExampleManifold := inferInstance
  letI : EMetricSpace ExampleManifold := MO410547Metric.riemannianSpace g
  have hs : ∀ x y : ExampleManifold, ∃ f : ExampleManifold ≃ᵢ ExampleManifold, f x = y := by
    intro x y
    obtain ⟨f, hf, hmetric⟩ := hg x y
    exact ⟨⟨f.toEquiv, MO410547Metric.metricPreserving_isometry g f hmetric⟩, hf⟩
  obtain ⟨G, group, top, compact, topological, act, cont, trans⟩ :=
    @MO410547Metric.exists_compact_transitive_isometry_group ExampleManifold
      (MO410547Metric.riemannianSpace g) hc hs
  letI : Group G := group
  letI : TopologicalSpace G := top
  letI : CompactSpace G := compact
  letI : IsTopologicalGroup G := topological
  letI : MulAction G ExampleManifold := act
  letI : ContinuousSMul G ExampleManifold := cont
  letI : MulAction.IsPretransitive G ExampleManifold := trans
  exact noCompactTransitiveAction G

end MO410058

open MO410058

public theorem OMA.disproof : ¬ (@OMA.S_mo_410547.claim) := by
  intro h
  exact example_not_homogeneous
    (h 7 ExampleManifold originPoint exampleSmoothHomogeneous exampleCommutatorFinite)

end
