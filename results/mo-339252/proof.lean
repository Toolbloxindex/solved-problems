-- sprint: S118
-- model: gpt-6.2-sol
-- The free topological group and circle retraction build on the earlier factory attempt.
import OMAStatements.S_mo_339252

open AlgebraicTopology CategoryTheory Topology
open OMA.S_mo_339252

universe u

open MeasureTheory
open scoped ENNReal

namespace OMA.Mo339252

noncomputable def intervalVolume : Measure ℝ :=
  volume.restrict (Set.Ioc 0 1)

lemma intervalVolume_univ : intervalVolume Set.univ = 1 := by
  simp [intervalVolume, Measure.restrict_apply, Real.volume_Ioc]

instance : IsFiniteMeasure intervalVolume := ⟨by rw [intervalVolume_univ]; simp⟩

instance : NeZero intervalVolume := ⟨by
  intro h
  have hh := congrArg (fun μ : Measure ℝ => μ Set.univ) h
  simp [intervalVolume_univ] at hh⟩

abbrev CircleFunctions := AEEqFun ℝ Circle intervalVolume

lemma circle_dist_le_two (a b : Circle) : dist a b ≤ 2 := by
  change dist (a : ℂ) (b : ℂ) ≤ 2
  calc
    dist (a : ℂ) (b : ℂ) ≤ dist (a : ℂ) 0 + dist 0 (b : ℂ) := dist_triangle _ _ _
    _ = 2 := by rw [dist_zero_right, dist_zero_left, Circle.norm_coe, Circle.norm_coe]; norm_num

lemma circle_dist_mul_right (a b c : Circle) : dist (a * c) (b * c) = dist a b := by
  change dist ((a : ℂ) * (c : ℂ)) ((b : ℂ) * (c : ℂ)) = dist (a : ℂ) (b : ℂ)
  rw [dist_eq_norm, dist_eq_norm, ← sub_mul, norm_mul]
  rw [Circle.norm_coe, mul_one]

lemma circle_dist_inv (a b : Circle) : dist a⁻¹ b⁻¹ = dist a b := by
  rw [← circle_dist_mul_right _ _ (a * b), inv_mul_cancel_left, mul_comm a b, inv_mul_cancel_left,
    dist_comm]

noncomputable def functionDist (f g : CircleFunctions) : ℝ :=
  ∫ x, dist (f x) (g x) ∂intervalVolume

lemma integrable_functionDist (f g : CircleFunctions) :
    Integrable (fun x => dist (f x) (g x)) intervalVolume := by
  apply (integrable_const (2 : ℝ)).mono'
  · exact f.stronglyMeasurable.dist g.stronglyMeasurable |>.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_of_nonneg dist_nonneg] using circle_dist_le_two (f x) (g x)

noncomputable instance : MetricSpace CircleFunctions where
  dist := functionDist
  dist_self f := by simp [functionDist]
  dist_comm f g := by simp only [functionDist, dist_comm (f _) (g _)]
  dist_triangle f g h := by
    unfold functionDist
    rw [← integral_add (integrable_functionDist f g) (integrable_functionDist g h)]
    exact integral_mono_ae (integrable_functionDist f h)
      ((integrable_functionDist f g).add (integrable_functionDist g h))
      (Filter.Eventually.of_forall fun x => dist_triangle _ _ _)
  eq_of_dist_eq_zero {f g} h := by
    have hz := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall
      (fun x => dist_nonneg (x := f x) (y := g x))) (integrable_functionDist f g)).mp h
    exact AEEqFun.ext (hz.mono fun _ hx => dist_eq_zero.mp hx)

lemma functionDist_mul_right (f g h : CircleFunctions) :
    dist (f * h) (g * h) = dist f g := by
  change functionDist (f * h) (g * h) = functionDist f g
  apply integral_congr_ae
  filter_upwards [AEEqFun.coeFn_mul f h, AEEqFun.coeFn_mul g h] with x hf hg
  rw [hf, hg]
  exact circle_dist_mul_right _ _ _

lemma functionDist_inv (f g : CircleFunctions) : dist f⁻¹ g⁻¹ = dist f g := by
  change functionDist f⁻¹ g⁻¹ = functionDist f g
  apply integral_congr_ae
  filter_upwards [AEEqFun.coeFn_inv f, AEEqFun.coeFn_inv g] with x hf hg
  rw [hf, hg]
  exact circle_dist_inv _ _

instance : IsTopologicalGroup CircleFunctions where
  continuous_inv := (Isometry.of_dist_eq functionDist_inv).continuous
  continuous_mul := by
    apply (LipschitzWith.continuous (K := 2)) 
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      dist (x.1 * x.2) (y.1 * y.2) ≤ dist (x.1 * x.2) (y.1 * x.2) +
          dist (y.1 * x.2) (y.1 * y.2) := dist_triangle _ _ _
      _ = dist x.1 y.1 + dist x.2 y.2 := by
        rw [functionDist_mul_right, mul_comm y.1 x.2, mul_comm y.1 y.2,
          functionDist_mul_right]
      _ ≤ (2 : ℝ) * dist x y := by
        rw [Prod.dist_eq]
        linarith [le_max_left (dist x.1 y.1) (dist x.2 y.2),
          le_max_right (dist x.1 y.1) (dist x.2 y.2)]

noncomputable def constantCircle : Circle →* CircleFunctions where
  toFun := AEEqFun.const ℝ
  map_one' := by rfl
  map_mul' x y := by
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_mul (AEEqFun.const ℝ x) (AEEqFun.const ℝ y)] with t h
    rw [h]
    change (AEEqFun.const ℝ (μ := intervalVolume) (x * y)) t =
      (AEEqFun.const ℝ (μ := intervalVolume) x) t * (AEEqFun.const ℝ (μ := intervalVolume) y) t
    rw [AEEqFun.coeFn_const_eq, AEEqFun.coeFn_const_eq, AEEqFun.coeFn_const_eq]

lemma constantCircle_isometry : Isometry constantCircle := by
  apply Isometry.of_dist_eq
  intro x y
  change functionDist (AEEqFun.const ℝ x) (AEEqFun.const ℝ y) = dist x y
  calc
    _ = ∫ _, dist x y ∂intervalVolume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        change dist ((AEEqFun.const ℝ (μ := intervalVolume) x) t)
          ((AEEqFun.const ℝ (μ := intervalVolume) y) t) = dist x y
        rw [AEEqFun.coeFn_const_eq, AEEqFun.coeFn_const_eq]
    _ = dist x y := by simp [integral_const, Measure.real, intervalVolume_univ]

noncomputable def cutRaw (t : unitInterval) (z : Circle) : ℝ → Circle :=
  Set.piecewise (Set.Ioc 0 (t : ℝ)) (fun _ => z) fun _ => 1

noncomputable def cutCircle (t : unitInterval) (z : Circle) : CircleFunctions :=
  AEEqFun.mk (cutRaw t z) ((stronglyMeasurable_const.piecewise
    measurableSet_Ioc stronglyMeasurable_const).aestronglyMeasurable)

lemma cutCircle_coe (t : unitInterval) (z : Circle) :
    (cutCircle t z : ℝ → Circle) =ᵐ[intervalVolume] cutRaw t z :=
  AEEqFun.coeFn_mk _ _

lemma cutCircle_zero (z : Circle) : cutCircle 0 z = 1 := by
  apply AEEqFun.ext
  filter_upwards [cutCircle_coe 0 z, AEEqFun.coeFn_one (α := ℝ) (β := Circle) (μ := intervalVolume)]
    with x hx h1
  simp [hx, h1, cutRaw]

lemma cutCircle_one (z : Circle) : cutCircle 1 z = constantCircle z := by
  apply AEEqFun.ext
  have hm : ∀ᵐ x ∂intervalVolume, x ∈ Set.Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [cutCircle_coe 1 z, hm] with x hx hm
  change _ = (AEEqFun.const ℝ (μ := intervalVolume) z) x
  rw [hx, AEEqFun.coeFn_const_eq]
  exact Set.piecewise_eq_of_mem _ _ _ hm

lemma cutCircle_at_one (t : unitInterval) : cutCircle t 1 = 1 := by
  apply AEEqFun.ext
  filter_upwards [cutCircle_coe t 1, AEEqFun.coeFn_one (α := ℝ) (β := Circle) (μ := intervalVolume)]
    with x hx h1
  rw [hx, h1]
  by_cases hm : x ∈ Set.Ioc 0 (t : ℝ) <;> simp [cutRaw, hm]

lemma cutCircle_dist_same_cut (t : unitInterval) (z w : Circle) :
    dist (cutCircle t z) (cutCircle t w) ≤ dist z w := by
  change functionDist _ _ ≤ _
  calc
    _ ≤ ∫ _, dist z w ∂intervalVolume := by
      apply integral_mono_ae (integrable_functionDist _ _) (integrable_const _)
      filter_upwards [cutCircle_coe t z, cutCircle_coe t w] with x hx hy
      rw [hx, hy]
      by_cases hm : x ∈ Set.Ioc 0 (t : ℝ) <;> simp [cutRaw, hm, dist_nonneg]
    _ = _ := by simp [integral_const, Measure.real, intervalVolume_univ]

lemma cutCircle_dist_same_value_of_le {s t : unitInterval} (hst : (s : ℝ) ≤ t) (z : Circle) :
    dist (cutCircle s z) (cutCircle t z) ≤ 2 * ((t : ℝ) - s) := by
  change functionDist _ _ ≤ _
  let J := Set.Ioc (s : ℝ) (t : ℝ)
  have hm : MeasurableSet J := measurableSet_Ioc
  have hi : J ∩ Set.Ioc 0 1 = J := by
    apply Set.inter_eq_left.mpr
    intro x hx
    exact ⟨lt_of_le_of_lt s.property.1 hx.1, le_trans hx.2 t.property.2⟩
  calc
    _ ≤ ∫ x, J.indicator (fun _ => (2 : ℝ)) x ∂intervalVolume := by
      apply integral_mono_ae (integrable_functionDist _ _) ((integrable_const (2 : ℝ)).indicator hm)
      filter_upwards [cutCircle_coe s z, cutCircle_coe t z] with x hx hy
      rw [hx, hy]
      by_cases hJ : x ∈ J
      · rw [Set.indicator_of_mem hJ]
        exact circle_dist_le_two _ _
      · rw [Set.indicator_of_notMem hJ]
        have hiff : x ∈ Set.Ioc 0 (s : ℝ) ↔ x ∈ Set.Ioc 0 (t : ℝ) := by
          constructor
          · exact fun h => ⟨h.1, h.2.trans hst⟩
          · intro h
            exact ⟨h.1, le_of_not_gt (fun hs => hJ ⟨hs, h.2⟩)⟩
        by_cases h : x ∈ Set.Ioc 0 (s : ℝ)
        · simp [cutRaw, h, hiff.mp h]
        · simp [cutRaw, h, mt hiff.mpr h]
    _ = _ := by
      rw [integral_indicator hm, integral_const, smul_eq_mul]
      unfold Measure.real
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      unfold intervalVolume
      rw [Measure.restrict_apply hm, hi, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]
      ring

lemma cutCircle_dist_same_value (s t : unitInterval) (z : Circle) :
    dist (cutCircle s z) (cutCircle t z) ≤ 2 * dist s t := by
  change _ ≤ 2 * dist (s : ℝ) (t : ℝ)
  rw [Real.dist_eq]
  rcases le_total (s : ℝ) (t : ℝ) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact cutCircle_dist_same_value_of_le h z
  · rw [abs_of_nonneg (sub_nonneg.mpr h), dist_comm]
    exact cutCircle_dist_same_value_of_le h z

lemma continuous_cutCircle : Continuous (fun p : unitInterval × Circle => cutCircle p.1 p.2) := by
  apply (LipschitzWith.continuous (K := 3))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    _ ≤ dist (cutCircle x.1 x.2) (cutCircle x.1 y.2) +
        dist (cutCircle x.1 y.2) (cutCircle y.1 y.2) := dist_triangle _ _ _
    _ ≤ dist x.2 y.2 + 2 * dist x.1 y.1 :=
      add_le_add (cutCircle_dist_same_cut _ _ _) (cutCircle_dist_same_value _ _ _)
    _ ≤ (3 : ℝ) * dist x y := by
      rw [Prod.dist_eq]
      linarith [le_max_left (dist x.1 y.1) (dist x.2 y.2),
        le_max_right (dist x.1 y.1) (dist x.2 y.2)]

end OMA.Mo339252

namespace OMA.Mo339252

structure PointedTest (X : Type u) [TopologicalSpace X] (x₀ : X) where
  H : Type u
  [group : Group H]
  [top : TopologicalSpace H]
  [topGroup : IsTopologicalGroup H]
  f : C(X, H)
  at_base : f x₀ = 1

instance {X : Type u} [TopologicalSpace X] {x₀ : X} (T : PointedTest X x₀) :
    Group T.H := T.group

instance {X : Type u} [TopologicalSpace X] {x₀ : X} (T : PointedTest X x₀) :
    TopologicalSpace T.H := T.top

instance {X : Type u} [TopologicalSpace X] {x₀ : X} (T : PointedTest X x₀) :
    IsTopologicalGroup T.H := T.topGroup

abbrev PointedFree {X : Type u} (x₀ : X) := FreeGroup {x : X // x ≠ x₀}

noncomputable def generator {X : Type u} (x₀ : X) (x : X) : PointedFree x₀ := by
  classical
  exact if h : x = x₀ then 1 else FreeGroup.of ⟨x, h⟩

lemma generator_base {X : Type u} (x₀ : X) : generator x₀ x₀ = 1 := by
  classical
  simp [generator]

noncomputable def testLift {X : Type u} [TopologicalSpace X] {x₀ : X}
    (T : PointedTest X x₀) : PointedFree x₀ →* T.H :=
  FreeGroup.lift (fun x : {x : X // x ≠ x₀} => T.f x)

lemma testLift_generator {X : Type u} [TopologicalSpace X] {x₀ : X}
    (T : PointedTest X x₀) (x : X) : testLift T (generator x₀ x) = T.f x := by
  classical
  by_cases hx : x = x₀
  · subst x
    rw [generator_base, map_one, T.at_base]
  · rw [generator, dif_neg hx]
    exact congrFun (FreeGroup.lift.symm_apply_apply
      (fun y : {x : X // x ≠ x₀} => T.f y)) ⟨x, hx⟩

noncomputable def allTests {X : Type u} [TopologicalSpace X] (x₀ : X) :
    PointedFree x₀ →* ((T : PointedTest X x₀) → T.H) where
  toFun g T := testLift T g
  map_one' := funext fun T => (testLift T).map_one
  map_mul' x y := funext fun T => (testLift T).map_mul x y

noncomputable instance {X : Type u} [TopologicalSpace X] (x₀ : X) :
    TopologicalSpace (PointedFree x₀) :=
  TopologicalSpace.induced (allTests x₀) inferInstance

lemma continuous_allTests {X : Type u} [TopologicalSpace X] (x₀ : X) :
    Continuous (allTests x₀) := continuous_induced_dom

instance {X : Type u} [TopologicalSpace X] (x₀ : X) :
    IsTopologicalGroup (PointedFree x₀) where
  continuous_mul := continuous_induced_rng.2 (by
    simp only [Function.comp_def, map_mul]
    exact ((continuous_allTests x₀).comp continuous_fst).mul
      ((continuous_allTests x₀).comp continuous_snd))
  continuous_inv := continuous_induced_rng.2 (by
    simp only [Function.comp_def, map_inv]
    exact (continuous_allTests x₀).inv)

noncomputable def continuousGenerator {X : Type u} [TopologicalSpace X] (x₀ : X) :
    C(X, PointedFree x₀) :=
  ⟨generator x₀, continuous_induced_rng.2 (continuous_pi fun T => by
    change Continuous (fun x => testLift T (generator x₀ x))
    simpa only [testLift_generator] using T.f.continuous)⟩

lemma continuous_testLift {X : Type u} [TopologicalSpace X] {x₀ : X}
    (T : PointedTest X x₀) : Continuous (testLift T) :=
  (continuous_apply T).comp (continuous_allTests x₀)

lemma pointedFree_universal {X : Type u} [TopologicalSpace X] (x₀ : X) :
    IsReducedFreeTopologicalGroup x₀ (continuousGenerator x₀) := by
  refine ⟨generator_base x₀, ?_⟩
  intro H _ _ _ f hf
  let T : PointedTest X x₀ := ⟨H, f, hf⟩
  let g : ContinuousMonoidHom (PointedFree x₀) H :=
    ⟨testLift T, continuous_testLift T⟩
  refine ⟨g, testLift_generator T, ?_⟩
  intro k hk
  have heq : k.toMonoidHom = g.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro x
    have hg : continuousGenerator x₀ x = FreeGroup.of x := by
      classical
      change generator x₀ x = _
      rw [generator, dif_neg x.property]
    rw [← hg]
    exact (hk x).trans (testLift_generator T x).symm
  ext x
  exact DFunLike.congr_fun heq x

end OMA.Mo339252

namespace OMA.Mo339252

noncomputable abbrev integralHomology (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  ((singularHomologyFunctor AddCommGrpCat.{u} n).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))).obj (TopCat.of X)

lemma noRationalModule_of_integer_character {A : Type u} [AddCommGroup A]
    (w : A →+ ℤ) (a : A) (ha : w a = 1) : ¬ Nonempty (Module ℚ A) := by
  rintro ⟨m⟩
  let : Module ℚ A := m
  have hdiv : (2 : ℕ) • ((1 / 2 : ℚ) • a) = a := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    norm_num
  have hw := congrArg w hdiv
  rw [map_nsmul, ha, nsmul_eq_mul] at hw
  omega

lemma generator_endomorphism {X G : Type u} [TopologicalSpace X] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {x₀ : X}
    {ι : C(X, G)} (hf : IsReducedFreeTopologicalGroup x₀ ι)
    (e r : C(X, X)) (he : e x₀ = x₀) (hr : r x₀ = x₀)
    (hre : ∀ x, r (e x) = x)
    (N : Subgroup G) (hN : ∀ x, ι (e x) ∈ N) :
    ∃ h : ContinuousMonoidHom G N, IsEmbedding h := by
  obtain ⟨a, ha, _⟩ := hf.2 G (ι.comp e) (by change ι (e x₀) = 1; rw [he, hf.1])
  obtain ⟨b, hb, _⟩ := hf.2 G (ι.comp r) (by change ι (r x₀) = 1; rw [hr, hf.1])
  obtain ⟨c, _, hc⟩ := hf.2 G ι hf.1
  have hba : b.comp a = ContinuousMonoidHom.id G := by
    trans c
    · apply hc
      intro x
      change b (a (ι x)) = ι x
      rw [ha]
      change b (ι (e x)) = ι x
      rw [hb]
      exact congrArg ι (hre x)
    · symm
      apply hc
      intro x
      rfl
  have hmem : ∀ g, a g ∈ N := by
    let en : C(X, N) := ⟨fun x => ⟨ι (e x), hN x⟩,
      (ι.continuous.comp e.continuous).subtype_mk _⟩
    have hen : en x₀ = 1 := Subtype.ext (by change ι (e x₀) = 1; rw [he, hf.1])
    obtain ⟨d, hd, _⟩ := hf.2 N en hen
    let j : ContinuousMonoidHom N G := ⟨N.subtype, continuous_subtype_val⟩
    have hda : j.comp d = a := by
      obtain ⟨k, _, hk⟩ := hf.2 G (ι.comp e)
        (by change ι (e x₀) = 1; rw [he, hf.1])
      trans k
      · apply hk
        intro x
        change (d (ι x) : G) = ι (e x)
        rw [hd]
        rfl
      · exact (hk a ha).symm
    intro g
    have hh := DFunLike.congr_fun hda g
    change (d g : G) = a g at hh
    exact hh ▸ (d g).property
  let an : ContinuousMonoidHom G N :=
    ⟨a.toMonoidHom.codRestrict N hmem, a.continuous.subtype_mk _⟩
  refine ⟨an, ?_⟩
  have hleft : Function.LeftInverse (fun n : N => b (n : G)) an := by
    intro g
    exact DFunLike.congr_fun hba g
  exact hleft.isEmbedding (b.continuous.comp continuous_subtype_val) an.continuous

lemma subgroup_counterexample {X G : Type u} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] (hcw : Nonempty (CWComplex (Set.univ : Set X)))
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (x₀ : X)
    (ι : C(X, G)) (hf : IsReducedFreeTopologicalGroup x₀ ι)
    (N : Subgroup G) (hconn : IsConnected (N : Set G)) (hn : N.Normal)
    (hclosed : IsClosed (N : Set G)) (e r : C(X, X)) (he : e x₀ = x₀)
    (hr : r x₀ = x₀) (hre : ∀ x, r (e x) = x) (hN : ∀ x, ι (e x) ∈ N)
    (hx : HasRationalIntegralHomology X)
    (n : ℕ) (hnpos : 0 < n) (w : integralHomology N n →+ ℤ)
    (a : integralHomology N n) (ha : w a = 1) :
    ¬ (type_of% @OMA.S_mo_339252.main.{u}) := by
  intro h
  exact noRationalModule_of_integer_character w a ha
    (h X hcw x₀ G ι hf N hconn hn hclosed
      (generator_endomorphism hf e r he hr hre N hN) hx n hnpos)

lemma homology_character_pullback {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (s : C(A, B)) (r : C(B, A)) (hrs : ∀ a, r (s a) = a)
    (n : ℕ) (w : integralHomology A n →+ ℤ) (a : integralHomology A n)
    (ha : w a = 1) : ∃ v : integralHomology B n →+ ℤ, ∃ b, v b = 1 := by
  let F := (singularHomologyFunctor AddCommGrpCat.{u} n).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  let sf := F.map (TopCat.ofHom s)
  let rf := F.map (TopCat.ofHom r)
  have heq : TopCat.ofHom s ≫ TopCat.ofHom r = 𝟙 (TopCat.of A) := by
    ext x
    exact hrs x
  have heq' : sf ≫ rf = 𝟙 (F.obj (TopCat.of A)) := by
    change F.map (TopCat.ofHom s) ≫ F.map (TopCat.ofHom r) = _
    rw [← F.map_comp, heq, F.map_id]
  have hpt : rf (sf a) = a := by
    have hh := congrArg (fun (k : F.obj (TopCat.of A) ⟶ F.obj (TopCat.of A)) =>
      k.hom a) heq'
    exact hh
  exact ⟨w.comp rf.hom, sf a, (congrArg w hpt).trans ha⟩

abbrev relativeComponent {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) : Subgroup G :=
  (Subgroup.connectedComponentOfOne K).map K.subtype

lemma relativeComponent_connected {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) : IsConnected (relativeComponent K : Set G) := by
  exact isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn

lemma relativeComponent_closed {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    IsClosed (relativeComponent K : Set G) := by
  exact hK.isClosedMap_subtype_val _ isClosed_connectedComponent

lemma relativeComponent_normal {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) (hK : K.Normal) :
    (relativeComponent K).Normal := by
  constructor
  intro x hx g
  rcases hx with ⟨y, hy, rfl⟩
  let f : K → K := fun k => ⟨g * (k : G) * g⁻¹, hK.conj_mem k k.property g⟩
  have hf : Continuous f :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have fone : f 1 = 1 := Subtype.ext (by change g * 1 * g⁻¹ = 1; simp)
  have hfy := hf.mapsTo_connectedComponent (1 : K) hy
  rw [fone] at hfy
  exact ⟨f y, hfy, rfl⟩

lemma relativeComponent_contains {X G : Type u} [TopologicalSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G)
    (A : Set X) (hA : IsPreconnected A) {x₀ : X} (hx₀ : x₀ ∈ A)
    (ι : C(X, G)) (hι : ι x₀ = 1) (hιK : ∀ x ∈ A, ι x ∈ K) :
    ∀ x ∈ A, ι x ∈ relativeComponent K := by
  let f : A → K := fun x => ⟨ι x, hιK x x.property⟩
  have hf : Continuous f := (ι.continuous.comp continuous_subtype_val).subtype_mk _
  let : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hA
  have hpre : IsPreconnected (Set.range f) := isPreconnected_range hf
  have h1 : (1 : K) ∈ Set.range f := ⟨⟨x₀, hx₀⟩, Subtype.ext hι⟩
  intro x hx
  exact ⟨f ⟨x, hx⟩, hpre.subset_connectedComponent h1 ⟨⟨x, hx⟩, rfl⟩, rfl⟩

lemma disproof_of_retract {X C D : Type u} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] (hcw : Nonempty (CWComplex (Set.univ : Set X)))
    [TopologicalSpace C] [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    (x₀ : X) (A : Set X) (hA : IsPreconnected A) (hx₀ : x₀ ∈ A)
    (f : C(X, D)) (hf : f x₀ = 1)
    (B : Subgroup D) (hB : B.Normal) (hBc : IsClosed (B : Set D))
    (hfB : ∀ x ∈ A, f x ∈ B)
    (e r : C(X, X)) (he : e x₀ = x₀) (hr : r x₀ = x₀)
    (hre : ∀ x, r (e x) = x) (heA : ∀ x, e x ∈ A)
    (s : C(C, X)) (hsA : ∀ c, s c ∈ A) (p : C(B, C))
    (hps : ∀ c, p ⟨f (s c), hfB _ (hsA c)⟩ = c)
    (hx : HasRationalIntegralHomology X)
    (n : ℕ) (hnpos : 0 < n) (w : integralHomology C n →+ ℤ)
    (a : integralHomology C n) (ha : w a = 1) :
    ¬ (type_of% @OMA.S_mo_339252.main.{u}) := by
  let G := PointedFree x₀
  let ι := continuousGenerator x₀
  have hu := pointedFree_universal x₀
  obtain ⟨φ, hφ, _⟩ := hu.2 D f hf
  let K := B.comap φ.toMonoidHom
  have hK : IsClosed (K : Set G) := hBc.preimage φ.continuous
  let : B.Normal := hB
  have hKn : K.Normal := inferInstance
  let N := relativeComponent K
  have hιK : ∀ x ∈ A, ι x ∈ K := by
    intro x hxa
    change φ (ι x) ∈ B
    rw [hφ]
    exact hfB x hxa
  have hιN := relativeComponent_contains K A hA hx₀ ι hu.1 hιK
  have hNsub : N ≤ K := by
    rintro z ⟨y, _, rfl⟩
    exact y.property
  let sN : C(C, N) :=
    ⟨fun c => ⟨ι (s c), hιN _ (hsA c)⟩, (ι.continuous.comp s.continuous).subtype_mk _⟩
  let φN : C(N, B) :=
    ⟨fun z => ⟨φ z, hNsub z.property⟩,
      (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hpN : ∀ c, (p.comp φN) (sN c) = c := by
    intro c
    have hh : φN (sN c) = ⟨f (s c), hfB _ (hsA c)⟩ := Subtype.ext (hφ (s c))
    change p (φN (sN c)) = c
    rw [hh]
    exact hps c
  obtain ⟨v, b, hb⟩ := homology_character_pullback sN (p.comp φN) hpN n w a ha
  exact subgroup_counterexample hcw x₀ ι hu N (relativeComponent_connected K)
    (relativeComponent_normal K hKn) (relativeComponent_closed K hK)
    e r he hr hre (fun x => hιN _ (heA x)) hx n hnpos v b hb

abbrev SignedInterval := Set.Icc (-1 : ℝ) 1
abbrev Square := SignedInterval × SignedInterval

def signedZero : SignedInterval := ⟨0, by norm_num⟩
def squareZero : Square := (signedZero, signedZero)

lemma signedInterval_connected : ConnectedSpace SignedInterval :=
  isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))

noncomputable def squareShrink : C(Square, Square) := by
  have hk (x : SignedInterval) : (x : ℝ) / 4 ∈ SignedInterval := by
    constructor <;> linarith [x.property.1, x.property.2]
  let k : C(SignedInterval, SignedInterval) :=
    ⟨fun x => ⟨(x : ℝ) / 4, hk x⟩, (continuous_subtype_val.div_const 4).subtype_mk hk⟩
  exact ⟨fun p => (k p.1, k p.2), (k.continuous.comp continuous_fst).prodMk
    (k.continuous.comp continuous_snd)⟩

noncomputable def squareExpand : C(Square, Square) := by
  have hk (x : SignedInterval) : max (-1) (min 1 (4 * (x : ℝ))) ∈ SignedInterval :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let k : C(SignedInterval, SignedInterval) :=
    ⟨fun x => ⟨max (-1) (min 1 (4 * (x : ℝ))), hk x⟩,
      (continuous_const.max (continuous_const.min
        (continuous_const.mul continuous_subtype_val))).subtype_mk hk⟩
  exact ⟨fun p => (k p.1, k p.2), (k.continuous.comp continuous_fst).prodMk
    (k.continuous.comp continuous_snd)⟩

lemma squareShrink_zero : squareShrink squareZero = squareZero := by
  ext <;> norm_num [squareShrink, squareZero, signedZero]

lemma squareExpand_zero : squareExpand squareZero = squareZero := by
  ext <;> norm_num [squareExpand, squareZero, signedZero]

lemma squareExpand_shrink (p : Square) : squareExpand (squareShrink p) = p := by
  have hh (x : SignedInterval) : max (-1) (min 1 (4 * ((x : ℝ) / 4))) = x := by
    have e : 4 * ((x : ℝ) / 4) = x := by ring
    rw [e, min_eq_right x.property.2, max_eq_right x.property.1]
  exact Prod.ext (Subtype.ext (hh p.1)) (Subtype.ext (hh p.2))

noncomputable def squareComplex : C(Square, ℂ) :=
  ⟨fun p => (p.1 : ℝ) + (p.2 : ℝ) * Complex.I,
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
        continuous_const)⟩

lemma norm_squareComplex_shrink (p : Square) :
    ‖squareComplex (squareShrink p)‖ ≤ 1 / 2 := by
  change ‖((p.1 : ℝ) / 4 : ℝ) + (((p.2 : ℝ) / 4 : ℝ) : ℂ) * Complex.I‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
  have h (x : SignedInterval) : |(x : ℝ) / 4| ≤ 1 / 4 := abs_le.mpr
    ⟨by linarith [x.property.1], by linarith [x.property.2]⟩
  simpa only [Real.norm_eq_abs] using (show |(p.1 : ℝ) / 4| + |(p.2 : ℝ) / 4| ≤ 1 / 2 by
    linarith [h p.1, h p.2])

noncomputable def squareCircle : C(Circle, Square) := by
  have ha (z : Circle) : (z : ℂ).re ∈ SignedInterval := by
    have hh := Complex.abs_re_le_norm (z : ℂ)
    rw [Circle.norm_coe] at hh
    exact abs_le.mp hh
  have hb (z : Circle) : (z : ℂ).im ∈ SignedInterval := by
    have hh := Complex.abs_im_le_norm (z : ℂ)
    rw [Circle.norm_coe] at hh
    exact abs_le.mp hh
  let a : C(Circle, SignedInterval) :=
    ⟨fun z => ⟨(z : ℂ).re, ha z⟩,
      (Complex.continuous_re.comp continuous_subtype_val).subtype_mk ha⟩
  let b : C(Circle, SignedInterval) :=
    ⟨fun z => ⟨(z : ℂ).im, hb z⟩,
      (Complex.continuous_im.comp continuous_subtype_val).subtype_mk hb⟩
  exact ⟨fun z => (a z, b z), a.continuous.prodMk b.continuous⟩

lemma squareComplex_circle (z : Circle) : squareComplex (squareCircle z) = (z : ℂ) := by
  change ((z : ℂ).re : ℂ) + ((z : ℂ).im : ℂ) * Complex.I = (z : ℂ)
  exact Complex.re_add_im _

def squareRadial : C(unitInterval, Square) :=
  ⟨fun x => (⟨x, ⟨by linarith [x.property.1], x.property.2⟩⟩, signedZero),
    (continuous_subtype_val.subtype_mk _).prodMk continuous_const⟩

lemma squareComplex_radial (x : unitInterval) : squareComplex (squareRadial x) = (x : ℝ) := by
  change ((x : ℝ) : ℂ) + (0 : ℝ) * Complex.I = _
  simp

lemma squareRadial_zero : squareRadial 0 = squareZero := rfl

lemma squareRadial_one : squareRadial 1 = squareCircle 1 := by
  apply Prod.ext <;> apply Subtype.ext
  · change (1 : ℝ) = ((1 : Circle) : ℂ).re
    simp
  · change (0 : ℝ) = ((1 : Circle) : ℂ).im
    simp

noncomputable def cutTime (z : ℂ) : unitInterval :=
  ⟨min 1 (max 0 (2 * ‖z‖ - 1)), ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩

lemma continuous_cutTime : Continuous cutTime :=
  (continuous_const.min (continuous_const.max
    ((continuous_const.mul continuous_norm).sub continuous_const))).subtype_mk _

lemma cutTime_zero_of_norm_le {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : cutTime z = 0 := by
  apply Subtype.ext
  change min 1 (max 0 (2 * ‖z‖ - 1)) = 0
  rw [max_eq_left (by linarith), min_eq_right (by norm_num)]

noncomputable def circleDirection (z : ℂ) : Circle := by
  classical
  exact if hz : z = 0 then 1 else ⟨z / (‖z‖ : ℂ), by
    change dist (z / (‖z‖ : ℂ)) 0 = 1
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]⟩

lemma continuousAt_circleDirection {z : ℂ} (hz : z ≠ 0) : ContinuousAt circleDirection z := by
  have hi : IsInducing (fun c : Circle => (c : ℂ)) := ⟨rfl⟩
  apply hi.continuousAt_iff.2
  have hev : ∀ᶠ x in 𝓝 z, x ≠ 0 := isOpen_ne.mem_nhds hz
  have hdiv : ContinuousAt (fun x : ℂ => x / (‖x‖ : ℂ)) z :=
    continuousAt_id.div
      (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
      (by exact_mod_cast norm_ne_zero_iff.mpr hz)
  apply hdiv.congr_of_eventuallyEq
  filter_upwards [hev] with x hx
  simp [circleDirection, hx]

noncomputable def radialCut (z : ℂ) : CircleFunctions :=
  cutCircle (cutTime z) (circleDirection z)

lemma radialCut_one_of_small {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : radialCut z = 1 := by
  rw [radialCut, cutTime_zero_of_norm_le hz, cutCircle_zero]

lemma continuous_radialCut : Continuous radialCut := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply continuousAt_const.congr_of_eventuallyEq
    have h : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < 1 / 2 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by norm_num)
    exact h.mono fun w hw => radialCut_one_of_small hw.le
  · exact continuous_cutCircle.continuousAt.comp
      (continuous_cutTime.continuousAt.prodMk (continuousAt_circleDirection hz))

lemma radialCut_circle (z : Circle) : radialCut (z : ℂ) = constantCircle z := by
  have ht : cutTime (z : ℂ) = 1 := by
    apply Subtype.ext
    change min 1 (max 0 (2 * ‖(z : ℂ)‖ - 1)) = 1
    rw [Circle.norm_coe]
    norm_num
  have hd : circleDirection (z : ℂ) = z := by
    have hn : (z : ℂ) ≠ 0 := by
      intro h
      have := Circle.norm_coe z
      rw [h, norm_zero] at this
      norm_num at this
    apply Subtype.ext
    simp [circleDirection, hn, Circle.norm_coe]
  rw [radialCut, ht, hd, cutCircle_one]

lemma radialCut_real (x : unitInterval) : radialCut ((x : ℝ) : ℂ) = 1 := by
  have hd : circleDirection ((x : ℝ) : ℂ) = 1 := by
    by_cases h : (x : ℝ) = 0
    · simp [circleDirection, h]
    · have h' : ((x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
      apply Subtype.ext
      simp [circleDirection, h', Complex.norm_real, abs_of_nonneg x.property.1]
  rw [radialCut, hd, cutCircle_at_one]

lemma rational_of_contraction {X : Type u} [TopologicalSpace X] (x₀ : X)
    (h : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x₀)) :
    HasRationalIntegralHomology X := by
  intro n hn
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  let F := (singularHomologyFunctor AddCommGrpCat.{u} n).obj R
  let T := TopCat.of X
  let U := ULift.{u} Unit
  let p : C(X, U) := ContinuousMap.const X (ULift.up ())
  let q : C(U, X) := ContinuousMap.const U x₀
  let k := TopCat.ofHom (ContinuousMap.const X x₀)
  have heq : TopCat.ofHom p ≫ TopCat.ofHom q = k := by ext x; rfl
  have hz : Limits.IsZero (F.obj (TopCat.of U)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ n R _ hn.ne'
  have hk : F.map k = 0 := by
    rw [← heq, F.map_comp, hz.eq_of_tgt (F.map (TopCat.ofHom p)) 0]
    simp
  have h' : TopCat.Homotopy (𝟙 T) k := h
  have hh := h'.congr_homologyMap_singularChainComplexFunctor R n
  change F.map (𝟙 T) = F.map k at hh
  rw [F.map_id, hk] at hh
  let : Subsingleton (integralHomology X n) := ⟨fun a b => by
    have eq_zero (x : integralHomology X n) : x = 0 := by
      have hzero := congrArg (fun (t : F.obj T ⟶ F.obj T) => t.hom x) hh
      exact hzero
    exact (eq_zero a).trans (eq_zero b).symm⟩
  exact ⟨{
    smul := fun _ _ => 0
    one_smul := fun _ => Subsingleton.elim _ _
    mul_smul := fun _ _ _ => Subsingleton.elim _ _
    smul_zero := fun _ => Subsingleton.elim _ _
    smul_add := fun _ _ _ => Subsingleton.elim _ _
    add_smul := fun _ _ _ => Subsingleton.elim _ _
    zero_smul := fun _ => Subsingleton.elim _ _ }⟩

noncomputable def squareContraction : (ContinuousMap.id Square).Homotopy
    (ContinuousMap.const Square squareZero) := by
  have hb (t : unitInterval) (x : SignedInterval) : (1 - (t : ℝ)) * (x : ℝ) ∈ SignedInterval := by
    have ht : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
    have ht' : 1 - (t : ℝ) ≤ 1 := by linarith [t.property.1]
    constructor
    · calc
        -1 ≤ (1 - (t : ℝ)) * (-1) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left x.property.1 ht
    · calc
        _ ≤ (1 - (t : ℝ)) * 1 := mul_le_mul_of_nonneg_left x.property.2 ht
        _ ≤ 1 := by linarith
  let b : C(unitInterval × SignedInterval, SignedInterval) :=
    ⟨fun p => ⟨(1 - (p.1 : ℝ)) * (p.2 : ℝ), hb p.1 p.2⟩,
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk (fun p => hb p.1 p.2)⟩
  let con : C(unitInterval × Square, Square) :=
    ⟨fun p => (b (p.1, p.2.1), b (p.1, p.2.2)),
      (b.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (b.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
  refine ⟨con, ?_, ?_⟩
  · intro x
    apply Prod.ext <;> apply Subtype.ext <;> simp [con, b]
  · intro x
    apply Prod.ext <;> apply Subtype.ext <;> simp [con, b, squareZero, signedZero]

abbrev SquareLift := ULift.{u} Square
abbrev CircleLift := ULift.{u} Circle
abbrev FunctionsLift := ULift.{u} CircleFunctions

noncomputable def liftContinuous {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : C(ULift.{u} A, ULift.{u} B) :=
  ⟨fun a => ULift.up (f a.down),
    Homeomorph.ulift.symm.continuous.comp (f.continuous.comp Homeomorph.ulift.continuous)⟩

instance : IsTopologicalGroup FunctionsLift.{u} where
  continuous_mul := Homeomorph.ulift.symm.continuous.comp
    ((Homeomorph.ulift.continuous.comp continuous_fst).mul
      (Homeomorph.ulift.continuous.comp continuous_snd))
  continuous_inv := Homeomorph.ulift.symm.continuous.comp Homeomorph.ulift.continuous.inv

noncomputable def liftedConstants : CircleLift.{u} →* FunctionsLift.{u} where
  toFun c := ULift.up (constantCircle c.down)
  map_one' := congrArg ULift.up constantCircle.map_one
  map_mul' x y := congrArg ULift.up (constantCircle.map_mul x.down y.down)

lemma liftedConstants_embedding : IsEmbedding liftedConstants.{u} :=
  Homeomorph.ulift.symm.isEmbedding.comp
    (constantCircle_isometry.isEmbedding.comp Homeomorph.ulift.isEmbedding)

lemma squareLift_rational : HasRationalIntegralHomology SquareLift.{u} := by
  apply rational_of_contraction (ULift.up squareZero)
  refine ⟨⟨fun p => ULift.up (squareContraction (p.1, p.2.down)),
    Homeomorph.ulift.symm.continuous.comp (squareContraction.continuous.comp
      (continuous_fst.prodMk (Homeomorph.ulift.continuous.comp continuous_snd)))⟩, ?_, ?_⟩
  · intro x
    exact congrArg ULift.up (squareContraction.map_zero_left x.down)
  · intro x
    exact congrArg ULift.up (squareContraction.map_one_left x.down)

lemma square_disproof_of_inputs
    (hcw : Nonempty (CWComplex (Set.univ : Set SquareLift.{u})))
    (hw : ∃ w : integralHomology CircleLift.{u} 1 →+ ℤ,
      ∃ a : integralHomology CircleLift.{u} 1, w a = 1) :
    ¬ (type_of% @OMA.S_mo_339252.main.{u}) := by
  let : ConnectedSpace SignedInterval := signedInterval_connected
  let : ConnectedSpace SquareLift.{u} :=
    Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
  let : ConnectedSpace CircleLift.{u} :=
    Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
  let x₀ : SquareLift.{u} := ULift.up squareZero
  let e : C(SquareLift.{u}, SquareLift.{u}) := liftContinuous squareShrink
  let r : C(SquareLift.{u}, SquareLift.{u}) := liftContinuous squareExpand
  let s : C(CircleLift.{u}, SquareLift.{u}) := liftContinuous squareCircle
  let j : C(unitInterval, SquareLift.{u}) :=
    ⟨fun t => ULift.up (squareRadial t), Homeomorph.ulift.symm.continuous.comp squareRadial.continuous⟩
  let A := (Set.range e ∪ Set.range j) ∪ Set.range s
  have hAZ : x₀ ∈ A := Or.inl (Or.inr ⟨0, congrArg ULift.up squareRadial_zero⟩)
  have hA : _root_.IsPreconnected A := by
    apply _root_.IsPreconnected.union (j 1)
    · exact Or.inr ⟨1, rfl⟩
    · exact ⟨1, (congrArg ULift.up squareRadial_one).symm⟩
    · exact _root_.IsPreconnected.union x₀ ⟨x₀, congrArg ULift.up squareShrink_zero⟩
        ⟨0, congrArg ULift.up squareRadial_zero⟩
        (isPreconnected_range e.continuous) (isPreconnected_range j.continuous)
    · exact isPreconnected_range s.continuous
  let f : C(SquareLift.{u}, FunctionsLift.{u}) := liftContinuous
    ⟨fun x => radialCut (squareComplex x), continuous_radialCut.comp squareComplex.continuous⟩
  have hf : f x₀ = 1 := by
    apply congrArg ULift.up
    change radialCut (squareComplex squareZero) = 1
    rw [← squareRadial_zero, squareComplex_radial]
    exact radialCut_real 0
  let B := liftedConstants.{u}.range
  have hcl : IsClosed (B : Set FunctionsLift.{u}) := by
    change IsClosed (Set.range liftedConstants.{u})
    exact (isCompact_range liftedConstants_embedding.continuous).isClosed
  have hfS (c : CircleLift.{u}) : f (s c) = liftedConstants c := by
    apply congrArg ULift.up
    change radialCut (squareComplex (squareCircle c.down)) = constantCircle c.down
    rw [squareComplex_circle, radialCut_circle]
  have hfB : ∀ x ∈ A, f x ∈ B := by
    intro x hx
    rcases hx with (⟨y, rfl⟩ | ⟨t, rfl⟩) | ⟨c, rfl⟩
    · have h : f (e y) = 1 := congrArg ULift.up
        (radialCut_one_of_small (norm_squareComplex_shrink y.down))
      rw [h]
      exact B.one_mem
    · have h : f (j t) = 1 := by
        apply congrArg ULift.up
        change radialCut (squareComplex (squareRadial t)) = 1
        rw [squareComplex_radial]
        exact radialCut_real t
      rw [h]
      exact B.one_mem
    · exact ⟨c, (hfS c).symm⟩
  let p₀ : B → CircleLift.{u} := fun b => Classical.choose b.property
  have hp₀ (b : B) : liftedConstants (p₀ b) = (b : FunctionsLift.{u}) :=
    Classical.choose_spec b.property
  let p : C(B, CircleLift.{u}) := ⟨p₀, liftedConstants_embedding.isInducing.continuous_iff.2 (by
    simpa only [Function.comp_def, hp₀] using (continuous_subtype_val (p := fun b => b ∈ B)))⟩
  obtain ⟨w, a, ha⟩ := hw
  refine disproof_of_retract hcw x₀ A hA hAZ f hf B inferInstance hcl hfB e r ?_ ?_ ?_ ?_
    s (fun c => Or.inr ⟨c, rfl⟩) p ?_ squareLift_rational 1 (by decide) w a ha
  · exact congrArg ULift.up squareShrink_zero
  · exact congrArg ULift.up squareExpand_zero
  · intro x
    exact congrArg ULift.up (squareExpand_shrink x.down)
  · intro x
    exact Or.inl (Or.inl ⟨x, rfl⟩)
  · intro c
    apply liftedConstants_embedding.injective
    change liftedConstants (p₀ ⟨f (s c), _⟩) = liftedConstants c
    rw [hp₀]
    exact hfS c

end OMA.Mo339252


open AlgebraicTopology CategoryTheory CategoryTheory.Limits Topology
open scoped Simplicial

noncomputable section

namespace S118Winding


abbrev Domain (n : ℕ) := stdSimplex ℝ (Fin (n + 1))
def angle (z : Circle) : ℝ := Complex.arg (z : ℂ)

@[simp] lemma exp_angle (z : Circle) : Circle.exp (angle z) = z := Circle.exp_arg z

abbrev vertex {n : ℕ} (i : Fin (n + 1)) : Domain n := stdSimplex.vertex i

lemma liftSimplex {n : ℕ} (f : C(Domain n, Circle)) :
    ∃! F : C(Domain n, ℝ), F (vertex 0) = angle (f (vertex 0)) ∧ Circle.exp ∘ F = f := by
  let : ContractibleSpace (Domain n) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨_, (vertex (0 : Fin (n + 1))).property⟩
  let : LocallyPathConnectedSpace (Domain n) := (convex_stdSimplex ℝ _).locallyPathConnectedSpace
  exact Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts _ _ _ (Circle.exp_arg _)

def edgeLift (f : C(Domain 1, Circle)) : C(Domain 1, ℝ) :=
  (liftSimplex f).exists.choose

lemma edgeLift_spec (f : C(Domain 1, Circle)) :
    edgeLift f (vertex 0) = angle (f (vertex 0)) ∧ Circle.exp ∘ edgeLift f = f :=
  (liftSimplex f).exists.choose_spec

lemma edgeLift_unique (f : C(Domain 1, Circle)) (F : C(Domain 1, ℝ))
    (h : F (vertex 0) = angle (f (vertex 0)) ∧ Circle.exp ∘ F = f) :
    F = edgeLift f :=
  (liftSimplex f).unique h (edgeLift_spec _)

lemma endpointOffset (f : C(Domain 1, Circle)) :
    ∃ k : ℤ, edgeLift f (vertex 1) = angle (f (vertex 1)) + (k : ℝ) * (2 * Real.pi) := by
  apply Circle.exp_eq_exp.mp
  rw [exp_angle]
  exact congrFun (edgeLift_spec f).2 (vertex 1)

def winding (f : C(Domain 1, Circle)) : ℤ := (endpointOffset f).choose

lemma winding_eq (f : C(Domain 1, Circle)) (F : C(Domain 1, ℝ))
    (h : Circle.exp ∘ F = f) :
    (winding f : ℝ) * (2 * Real.pi) =
      (F (vertex 1) - angle (f (vertex 1))) -
        (F (vertex 0) - angle (f (vertex 0))) := by
  let a := angle (f (vertex 0)) - F (vertex 0)
  let F' : C(Domain 1, ℝ) := ⟨fun x => a + F x, continuous_const.add F.continuous⟩
  have ha : Circle.exp a = 1 := by
    change Circle.exp (angle (f (vertex 0)) - F (vertex 0)) = 1
    rw [Circle.exp_sub, exp_angle, show Circle.exp (F (vertex 0)) = f (vertex 0)
      from congrFun h _]
    simp
  have hF' : F' = edgeLift f := by
    apply edgeLift_unique
    constructor
    · change a + F (vertex 0) = _
      dsimp [a]
      ring
    · funext x
      change Circle.exp (a + F x) = f x
      rw [Circle.exp_add, ha, one_mul]
      exact congrFun h x
  have hw := (endpointOffset f).choose_spec
  change edgeLift f (vertex 1) = angle (f (vertex 1)) + (winding f : ℝ) * _ at hw
  rw [← hF'] at hw
  change a + F (vertex 1) = _ at hw
  dsimp [a] at hw
  linarith

def face (i : Fin 3) : C(Domain 1, Domain 2) := ⟨stdSimplex.map i.succAbove, by continuity⟩

lemma winding_face (f : C(Domain 2, Circle)) (F : C(Domain 2, ℝ))
    (h : Circle.exp ∘ F = f) (i : Fin 3) :
    (winding (f.comp (face i)) : ℝ) * (2 * Real.pi) =
      (F (vertex (i.succAbove 1)) - angle (f (vertex (i.succAbove 1)))) -
        (F (vertex (i.succAbove 0)) - angle (f (vertex (i.succAbove 0)))) := by
  simpa only [face, ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex.map_vertex]
    using winding_eq (f.comp (face i)) (F.comp (face i)) (by
      funext x
      exact congrFun h (face i x))

lemma winding_triangle (f : C(Domain 2, Circle)) :
    winding (f.comp (face 0)) - winding (f.comp (face 1)) + winding (f.comp (face 2)) = 0 := by
  obtain ⟨F, ⟨_, h⟩, _⟩ := liftSimplex f
  have h0 := winding_face f F h 0
  have h1 := winding_face f F h 1
  have h2 := winding_face f F h 2
  have e01 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  have e00 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
  have e11 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  have e10 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  have e21 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
  have e20 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  rw [e01, e00] at h0
  rw [e11, e10] at h1
  rw [e21, e20] at h2
  apply Int.cast_injective (α := ℝ)
  push_cast
  apply (mul_left_inj' (show 2 * Real.pi ≠ 0 by positivity)).mp
  rw [zero_mul, add_mul, sub_mul, h0, h1, h2]
  ring

def turnLift : C(Domain 1, ℝ) :=
  ⟨fun x => x.val 1 * (2 * Real.pi), (continuous_apply 1 |>.comp continuous_subtype_val).mul
    continuous_const⟩

def turn : C(Domain 1, Circle) := ⟨Circle.exp ∘ turnLift, Circle.exp.continuous.comp turnLift.continuous⟩

lemma turn_zero : turn (vertex 0) = 1 := by
  simp [turn, turnLift]
lemma turn_one : turn (vertex 1) = 1 := by simp [turn, turnLift]

lemma turn_winding : winding turn = 1 := by
  have hw := winding_eq turn turnLift rfl
  rw [turn_zero, turn_one] at hw
  have h0 : angle (1 : Circle) = 0 := Circle.arg_eq_zero.2 rfl
  rw [h0] at hw
  simpa [turnLift] using hw

end S118Winding

namespace S118Winding


abbrev CircleLift := ULift.{u} Circle
abbrev circleTop := TopCat.of CircleLift.{u}
abbrev circleSimplicial := TopCat.toSSet.obj circleTop.{u}
abbrev coeff := AddCommGrpCat.of (ULift.{u} ℤ)
abbrev chains := circleSimplicial.{u}.chainComplex coeff.{u}

def unlift : C(CircleLift.{u}, Circle) := ⟨ULift.down, Homeomorph.ulift.continuous⟩

def singularMap {n : ℕ} (x : circleSimplicial.{u} _⦋n⦌) : C(Domain n, Circle) :=
  unlift.comp (circleTop.toSSetObjEquiv _ x)

lemma singularMap_face (x : circleSimplicial.{u} _⦋2⦌) (i : Fin 3) :
    singularMap (circleSimplicial.δ i x) = (singularMap x).comp (face i) := by
  ext t : 1
  change unlift (circleTop.toSSetObjEquiv _ (circleSimplicial.δ i x) t) = _
  rw [TopCat.toSSetObjEquiv_δ_apply]
  rfl

def weight (k : ℤ) : coeff.{u} ⟶ coeff.{u} :=
  AddCommGrpCat.ofHom
    { toFun := fun z => ⟨z.down * k⟩
      map_zero' := by change ULift.up (0 * k) = ULift.up 0; simp
      map_add' := by intro a b; apply ULift.ext; change (a.down + b.down) * k = _
                     rw [add_mul]; rfl }

def cochain : chains.{u}.X 1 ⟶ coeff.{u} :=
  Sigma.desc (fun x : circleSimplicial.{u} _⦋1⦌ => weight (winding (singularMap x)))

lemma cochain_on_edge (x : circleSimplicial.{u} _⦋1⦌) :
    circleSimplicial.ιChainComplex x ≫ cochain = weight (winding (singularMap x)) := by
  unfold cochain SSet.ιChainComplex
  exact Sigma.ι_desc _ _

lemma cochain_closed : chains.{u}.d 2 1 ≫ cochain = 0 := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [← Category.assoc, SSet.ιChainComplex_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, cochain_on_edge, comp_zero]
  have hw := winding_triangle (singularMap x)
  simp only [singularMap_face] 
  ext a
  have hsum : ∀ F : Fin 3 → ℤ, ∀ G : Fin 3 → (coeff.{u} ⟶ coeff.{u}),
      ((∑ i, F i • G i).hom a).down = ∑ i, F i * (G i a).down := by
    intro F G
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    rfl
  rw [hsum]
  rw [Fin.sum_univ_three]
  change 1 * (a.down * winding ((singularMap x).comp (face 0))) +
    (-1) * (a.down * winding ((singularMap x).comp (face 1))) +
    1 * (a.down * winding ((singularMap x).comp (face 2))) = 0
  linear_combination a.down * hw

def turnSingular : circleSimplicial.{u} _⦋1⦌ :=
  circleTop.toSSetObjEquiv _ |>.symm
    ⟨fun x => ULift.up (turn x), Homeomorph.ulift.symm.continuous.comp turn.continuous⟩

lemma singularMap_turn : singularMap turnSingular.{u} = turn := by
  unfold singularMap turnSingular
  rw [Equiv.apply_symm_apply]
  rfl

lemma turn_faces_agree : circleSimplicial.{u}.δ (0 : Fin 2) turnSingular =
    circleSimplicial.{u}.δ (1 : Fin 2) turnSingular := by
  apply TopCat.toSSetObj₀Equiv.injective
  change circleTop.toSSetObjEquiv _ (circleSimplicial.δ (0 : Fin 2) turnSingular) default =
    circleTop.toSSetObjEquiv _ (circleSimplicial.δ (1 : Fin 2) turnSingular) default
  have hd : (default : Domain 0) = vertex 0 := Subsingleton.elim _ _
  rw [hd, TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply]
  rw [stdSimplex.map_vertex, stdSimplex.map_vertex]
  have h0 : (0 : Fin 2).succAbove (0 : Fin 1) = 1 := by decide
  have h1 : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := by decide
  rw [h0, h1]
  apply ULift.ext
  change singularMap turnSingular.{u} (vertex 1) = singularMap turnSingular.{u} (vertex 0)
  rw [singularMap_turn, turn_zero, turn_one]

lemma turn_cycle :
    circleSimplicial.{u}.ιChainComplex turnSingular ≫ chains.{u}.d 1 0 = 0 := by
  rw [SSet.ιChainComplex_d, Fin.sum_univ_two, turn_faces_agree]
  simp

def liftCycle : coeff.{u} ⟶ chains.{u}.cycles 1 :=
  chains.liftCycles (circleSimplicial.ιChainComplex turnSingular) 0 (ChainComplex.next_nat_succ 0) turn_cycle

def classMap : chains.{u}.homology 1 ⟶ coeff.{u} :=
  (chains.sc 1).descHomology (chains.iCycles 1 ≫ cochain) (by
    let S := chains.sc 1
    let ψ : S.X₂ ⟶ coeff := cochain
    change S.toCycles ≫ (S.iCycles ≫ ψ) = 0
    rw [← Category.assoc, ShortComplex.toCycles_i]
    change chains.d ((ComplexShape.down ℕ).prev 1) 1 ≫ cochain = 0
    rw [ChainComplex.prev]
    exact cochain_closed)

lemma classMap_eval :
    liftCycle.{u} ≫ chains.homologyπ 1 ≫ classMap = weight 1 := by
  have he : chains.{u}.homologyπ 1 ≫ classMap = chains.iCycles 1 ≫ cochain :=
    (chains.sc 1).π_descHomology _ _
  rw [he, ← Category.assoc, liftCycle, HomologicalComplex.liftCycles_i, cochain_on_edge,
    singularMap_turn, turn_winding]

theorem winding_homology :
    ∃ w : (((singularHomologyFunctor AddCommGrpCat.{u} 1).obj coeff.{u}).obj circleTop) →+ ℤ,
      ∃ a : (((singularHomologyFunctor AddCommGrpCat.{u} 1).obj coeff.{u}).obj circleTop), w a = 1 := by
  change ∃ w : chains.{u}.homology 1 →+ ℤ, ∃ a : chains.{u}.homology 1, w a = 1
  let z : coeff.{u} := ULift.up 1
  refine ⟨(AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).toAddMonoidHom.comp classMap.hom, (liftCycle ≫ chains.homologyπ 1) z, ?_⟩
  have he := ConcreteCategory.congr_hom classMap_eval.{u} z
  exact congrArg ULift.down he

end S118Winding


open Metric Set Topology

noncomputable section

namespace S118Square


abbrev Interval := Icc (-1 : ℝ) 1
abbrev Square := Interval × Interval
abbrev SquareLift := ULift.{u} Square

def coord (p : SquareLift.{u}) (i : Fin 2) : Interval :=
  if i = 0 then p.down.1 else p.down.2

def ofCoords (f : Fin 2 → Interval) : SquareLift.{u} :=
  ULift.up (f 0, f 1)

@[simp] lemma coord_ofCoords (f : Fin 2 → Interval) (i : Fin 2) :
    coord (ofCoords.{u} f) i = f i := by
  fin_cases i <;> simp [coord, ofCoords]

lemma coord_ext {p q : SquareLift.{u}} (h : ∀ i, coord p i = coord q i) : p = q := by
  apply ULift.ext
  exact Prod.ext (by simpa [coord] using h 0) (by simpa [coord] using h 1)

lemma continuous_coord (i : Fin 2) : Continuous (fun p : SquareLift.{u} => coord p i) := by
  unfold coord
  split
  · exact continuous_fst.comp Homeomorph.ulift.continuous
  · exact continuous_snd.comp Homeomorph.ulift.continuous

def endpoint (b : Bool) : Interval :=
  if b then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩

def label (x : Interval) : Option Bool :=
  if (x : ℝ) = -1 then some false else if (x : ℝ) = 1 then some true else none

@[simp] lemma label_endpoint (b : Bool) : label (endpoint b) = some b := by
  cases b <;> norm_num [label, endpoint]

lemma label_eq_some {x : Interval} (b : Bool) :
    label x = some b ↔ x = endpoint b := by
  constructor
  · intro hx
    apply Subtype.ext
    cases b <;> simp only [label, endpoint, Bool.false_eq_true, if_false, if_true] at hx ⊢
    · split at hx
      · assumption
      · split at hx <;> contradiction
    · split at hx
      · contradiction
      · split at hx <;> first | assumption | contradiction
  · rintro rfl
    simp

lemma label_eq_none (x : Interval) :
    label x = none ↔ |(x : ℝ)| < 1 := by
  rw [abs_lt]
  have hx := x.property
  have hl : -1 ≤ (x : ℝ) := hx.1
  have hu : (x : ℝ) ≤ 1 := hx.2
  unfold label
  split
  · rename_i h
    simp [h]
  · rename_i h
    split
    · rename_i h'
      simp [h']
    · exact iff_of_true rfl ⟨lt_of_le_of_ne hl (Ne.symm h), lt_of_le_of_ne hu (by assumption)⟩

def labels (p : SquareLift.{u}) : Fin 2 → Option Bool := fun i => label (coord p i)

def active (f : Fin 2 → Option Bool) : Finset (Fin 2) :=
  Finset.univ.filter (fun i => f i = none)

@[simp] lemma mem_active {f : Fin 2 → Option Bool} {i : Fin 2} :
    i ∈ active f ↔ f i = none := by simp [active]

abbrev Cell (n : ℕ) : Type u :=
  ULift.{u} {f : Fin 2 → Option Bool // (active f).card = n}

abbrev kind {n : ℕ} (a : Cell.{u} n) : Fin 2 → Option Bool := a.down.val

def axis {n : ℕ} (a : Cell.{u} n) : Fin n ≃ ↥(active (kind a)) :=
  (Finset.equivFinOfCardEq a.down.property).symm

def clip (x : ℝ) : Interval := projIcc (-1 : ℝ) 1 (by norm_num) x

lemma val_clip {x : ℝ} (h : |x| ≤ 1) : (clip x : ℝ) = x := by
  rw [clip, projIcc_of_mem]
  exact ⟨(abs_le.mp h).1, (abs_le.mp h).2⟩

def forwardCoord {n : ℕ} (a : Cell.{u} n) (t : Fin n → ℝ) (i : Fin 2) : Interval :=
  if hi : i ∈ active (kind a) then clip (t ((axis a).symm ⟨i, hi⟩))
  else endpoint ((kind a i).getD false)

def forward {n : ℕ} (a : Cell.{u} n) (t : Fin n → ℝ) : SquareLift.{u} :=
  ofCoords (forwardCoord a t)

def backward {n : ℕ} (a : Cell.{u} n) (p : SquareLift.{u}) (j : Fin n) : ℝ :=
  coord p (axis a j).val

lemma continuous_forward {n : ℕ} (a : Cell.{u} n) : Continuous (forward a) := by
  have h (i : Fin 2) : Continuous (fun t => forwardCoord a t i) := by
    unfold forwardCoord
    split
    · exact continuous_projIcc.comp (continuous_apply _)
    · exact continuous_const
  exact Homeomorph.ulift.symm.continuous.comp ((h 0).prodMk (h 1))

lemma continuous_backward {n : ℕ} (a : Cell.{u} n) : Continuous (backward a) :=
  continuous_pi fun j => continuous_subtype_val.comp (continuous_coord (axis a j).val)

lemma in_ball {n : ℕ} {t : Fin n → ℝ} :
    t ∈ ball (0 : Fin n → ℝ) 1 ↔ ∀ j, |t j| < 1 := by
  rw [mem_ball, dist_pi_lt_iff zero_lt_one]
  simp

lemma in_closedBall {n : ℕ} {t : Fin n → ℝ} :
    t ∈ closedBall (0 : Fin n → ℝ) 1 ↔ ∀ j, |t j| ≤ 1 := by
  rw [mem_closedBall, dist_pi_le_iff zero_le_one]
  simp

lemma active_coord {n : ℕ} (a : Cell.{u} n) (t : Fin n → ℝ) (j : Fin n) :
    coord (forward a t) (axis a j).val = clip (t j) := by
  simp [forward, forwardCoord, (axis a j).property]

lemma fixed_coord {n : ℕ} (a : Cell.{u} n) (t : Fin n → ℝ) {i : Fin 2} {b : Bool}
    (hi : kind a i = some b) :
    coord (forward a t) i = endpoint b := by
  simp [forward, forwardCoord, hi]

lemma forward_labels {n : ℕ} (a : Cell.{u} n) (t : Fin n → ℝ) (ht : t ∈ ball 0 1) :
    labels (forward a t) = kind a := by
  funext i
  cases hi : kind a i with
  | none =>
    let j := (axis a).symm ⟨i, mem_active.2 hi⟩
    have hj : (axis a j).val = i := congrArg Subtype.val ((axis a).apply_symm_apply _)
    change label (coord (forward a t) i) = none
    rw [← hj, active_coord, label_eq_none, val_clip ((in_ball.mp ht j).le)]
    exact in_ball.mp ht j
  | some b =>
    change label (coord (forward a t) i) = some b
    rw [fixed_coord a t hi, label_endpoint]

lemma backward_closed {n : ℕ} (a : Cell.{u} n) (p : SquareLift.{u}) :
    backward a p ∈ closedBall 0 1 := by
  apply in_closedBall.mpr
  intro j
  exact abs_le.mpr (coord p (axis a j).val).property

lemma backward_open {n : ℕ} (a : Cell.{u} n) (p : SquareLift.{u}) (hp : labels p = kind a) :
    backward a p ∈ ball 0 1 := by
  apply in_ball.mpr
  intro j
  have hh := congrFun hp (axis a j).val
  have hnone := mem_active.mp (axis a j).property
  rw [hnone] at hh
  exact (label_eq_none _).mp hh

lemma backward_forward {n : ℕ} (a : Cell.{u} n) (t : Fin n → ℝ) (ht : t ∈ closedBall 0 1) :
    backward a (forward a t) = t := by
  funext j
  change (coord (forward a t) (axis a j).val : ℝ) = t j
  rw [active_coord, val_clip (in_closedBall.mp ht j)]

lemma forward_backward {n : ℕ} (a : Cell.{u} n) (p : SquareLift.{u})
    (hp : ∀ i b, kind a i = some b → label (coord p i) = some b) :
    forward a (backward a p) = p := by
  apply coord_ext
  intro i
  cases hi : kind a i with
  | none =>
    let j := (axis a).symm ⟨i, mem_active.2 hi⟩
    have hj : (axis a j).val = i := congrArg Subtype.val ((axis a).apply_symm_apply _)
    rw [← hj, active_coord]
    apply Subtype.ext
    exact val_clip (in_closedBall.mp (backward_closed a p) j)
  | some b =>
    rw [fixed_coord a _ hi]
    exact ((label_eq_some b).mp (hp i b hi)).symm

def map {n : ℕ} (a : Cell.{u} n) : PartialEquiv (Fin n → ℝ) SquareLift.{u} where
  toFun := forward a
  invFun := backward a
  source := ball 0 1
  target := {p | labels p = kind a}
  map_source' := forward_labels a
  map_target' := fun p hp => backward_open a p hp
  left_inv' := fun t ht => backward_forward a t (ball_subset_closedBall ht)
  right_inv' := fun p hp => forward_backward a p (fun i _ hi => (congrFun hp i).trans hi)

def chosenCell (p : SquareLift.{u}) : Cell.{u} (active (labels p)).card :=
  ULift.up ⟨labels p, rfl⟩

lemma in_chosenCell (p : SquareLift.{u}) :
    p ∈ map (chosenCell p) '' closedBall 0 1 := by
  refine ⟨backward (chosenCell p) p, backward_closed _ _, ?_⟩
  exact forward_backward _ _ (fun _ _ h => h)

lemma cellsDisjoint :
    (univ : Set (Σ n, Cell.{u} n)).PairwiseDisjoint (fun x => map x.2 '' ball 0 1) := by
  rintro ⟨n, a⟩ _ ⟨m, b⟩ _ hne
  apply Set.disjoint_left.mpr
  rintro p ⟨t, ht, rfl⟩ ⟨s, hs, he⟩
  change forward b s = forward a t at he
  have hkind : kind a = kind b := by rw [← forward_labels a t ht, ← forward_labels b s hs, he]
  have hdim : n = m := a.down.property.symm.trans ((congrArg (fun f => (active f).card) hkind).trans b.down.property)
  subst m
  have hab : a = b := ULift.ext a b (Subtype.ext hkind)
  exact hne (congrArg (Sigma.mk n) hab)

lemma attachingDimension {n : ℕ} (a : Cell.{u} n) (t : Fin n → ℝ) (ht : t ∈ sphere 0 1) :
    (active (labels (forward a t))).card < n := by
  have hclosed : t ∈ closedBall 0 1 := sphere_subset_closedBall ht
  have hsub : active (labels (forward a t)) ⊆ active (kind a) := by
    intro i hi
    cases h : kind a i with
    | none => exact mem_active.mpr h
    | some b =>
      have hh := mem_active.mp hi
      change label (coord (forward a t) i) = none at hh
      rw [fixed_coord a t h, label_endpoint] at hh
      contradiction
  have hnot : ¬ ∀ j, |t j| < 1 := by
    intro h
    have hb : dist t 0 < 1 := in_ball.mpr h
    have hs : dist t 0 = 1 := ht
    rw [hs] at hb
    exact (lt_irrefl _ hb)
  push Not at hnot
  obtain ⟨j, hj⟩ := hnot
  have hmissing : (axis a j).val ∉ active (labels (forward a t)) := by
    intro hm
    have hh := mem_active.mp hm
    change label (coord (forward a t) (axis a j).val) = none at hh
    rw [active_coord, label_eq_none, val_clip (in_closedBall.mp hclosed j)] at hh
    exact (not_lt_of_ge hj) hh
  have hproper : active (labels (forward a t)) ⊂ active (kind a) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hmissing (he.symm ▸ (axis a j).property)⟩
  exact (Finset.card_lt_card hproper).trans_le a.down.property.le

theorem squareCW : Nonempty (CWComplex (univ : Set SquareLift.{u})) := by
  refine ⟨CWComplex.mkFinite _ Cell (fun _ => map) ?_ (fun _ => inferInstance)
    (fun _ _ => rfl) (fun _ a => (continuous_forward a).continuousOn)
    (fun _ a => (continuous_backward a).continuousOn) cellsDisjoint ?_ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn
    refine ⟨fun a => ?_⟩
    have hh := Finset.card_le_univ (active (kind a))
    rw [a.down.property] at hh
    simp at hh
    omega
  · intro n a t ht
    let p : SquareLift.{u} := forward a t
    exact mem_iUnion.mpr ⟨(active (labels p)).card, mem_iUnion.mpr
      ⟨attachingDimension a t ht, mem_iUnion.mpr ⟨chosenCell p, in_chosenCell p⟩⟩⟩
  · apply eq_univ_of_forall
    intro p
    exact mem_iUnion.mpr ⟨(active (labels p)).card, mem_iUnion.mpr
      ⟨chosenCell p, in_chosenCell p⟩⟩

end S118Square


namespace OMA.Mo339252

lemma liftedSquare_disproof : ¬ (type_of% @OMA.S_mo_339252.main.{u}) := by
  exact square_disproof_of_inputs S118Square.squareCW S118Winding.winding_homology

end OMA.Mo339252

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339252.main) := by
  exact OMA.Mo339252.liftedSquare_disproof
