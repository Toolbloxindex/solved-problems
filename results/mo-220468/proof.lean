import OMAStatements.S_mo_220468
open scoped Manifold ContDiff Topology
open OMA.S_mo_220468
open Filter

noncomputable section
universe u v

-- The shift homotopy keeps the real sequence nonzero throughout the contraction.
abbrev moY := {x : ℕ → ℝ // x ≠ 0}

def moShift (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => x n

def moBasis : ℕ → ℝ
  | 0 => 1
  | _ + 1 => 0

lemma moBasis_ne : moBasis ≠ 0 := by
  intro h
  have hh := congrFun h 0
  norm_num [moBasis] at hh

lemma moShift_ne (x : moY) : moShift x.val ≠ 0 := by
  intro h
  apply x.property
  funext n
  exact congrFun h (n + 1)

def moFirst (p : unitInterval × moY) : ℕ → ℝ :=
  fun n => (1 - (p.1 : ℝ)) * p.2.val n + (p.1 : ℝ) * moShift p.2.val n

lemma moFirst_ne (p : unitInterval × moY) : moFirst p ≠ 0 := by
  intro h
  by_cases ht : (p.1 : ℝ) = 1
  · have hs : moShift p.2.val = 0 := by
      funext n
      simpa [moFirst, ht] using congrFun h n
    exact moShift_ne p.2 hs
  · apply p.2.property
    funext n
    change p.2.val n = 0
    have hc : 1 - (p.1 : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
    induction n with
    | zero =>
        have hn : (1 - (p.1 : ℝ)) * p.2.val 0 = 0 := by
          simpa [moFirst, moShift] using congrFun h 0
        exact (mul_eq_zero.mp hn).resolve_left hc
    | succ n ih =>
        have hn : (1 - (p.1 : ℝ)) * p.2.val (n + 1) = 0 := by
          simpa [moFirst, moShift, ih] using congrFun h (n + 1)
        exact (mul_eq_zero.mp hn).resolve_left hc

lemma moContinuous_shift (n : ℕ) :
    Continuous (fun x : moY => moShift x.val n) := by
  cases n with
  | zero => exact continuous_const
  | succ n => exact (continuous_apply n).comp continuous_subtype_val

def moSecond (p : unitInterval × moY) : ℕ → ℝ :=
  fun n => (1 - (p.1 : ℝ)) * moShift p.2.val n + (p.1 : ℝ) * moBasis n

lemma moSecond_ne (p : unitInterval × moY) : moSecond p ≠ 0 := by
  intro h
  have ht : (p.1 : ℝ) = 0 := by
    simpa [moSecond, moShift, moBasis] using congrFun h 0
  have hs : moShift p.2.val = 0 := by
    funext n
    simpa [moSecond, ht] using congrFun h n
  exact moShift_ne p.2 hs

lemma moContractible : ContractibleSpace moY := by
  let shift : C(moY, moY) :=
    ⟨fun x => ⟨moShift x.val, moShift_ne x⟩,
      (continuous_pi moContinuous_shift).subtype_mk _⟩
  let t : unitInterval × moY → ℝ := fun p => p.1.val
  have ht : Continuous t := continuous_subtype_val.comp continuous_fst
  let F : (ContinuousMap.id moY).Homotopy shift := by
    refine ⟨⟨fun p => ⟨moFirst p, moFirst_ne p⟩, ?_⟩, ?_, ?_⟩
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro n
      exact ((continuous_const.sub ht).mul
          ((continuous_apply n).comp (continuous_subtype_val.comp continuous_snd))).add
        (ht.mul ((moContinuous_shift n).comp continuous_snd))
    · intro x
      apply Subtype.ext
      funext n
      simp [moFirst]
    · intro x
      apply Subtype.ext
      funext n
      simp [moFirst, shift]
  let G : shift.Homotopy (ContinuousMap.const moY ⟨moBasis, moBasis_ne⟩) := by
    refine ⟨⟨fun p => ⟨moSecond p, moSecond_ne p⟩, ?_⟩, ?_, ?_⟩
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro n
      exact ((continuous_const.sub ht).mul ((moContinuous_shift n).comp continuous_snd)).add
        (ht.mul continuous_const)
    · intro x
      apply Subtype.ext
      funext n
      simp [moSecond, shift]
    · intro x
      apply Subtype.ext
      funext n
      simp [moSecond]
  exact (contractible_iff_id_nullhomotopic moY).mpr ⟨⟨moBasis, moBasis_ne⟩, ⟨F.trans G⟩⟩
-- Encode circle points as sets so that the finite subgroups have literal inclusions.
def moNatCode (n : ℕ) : ZFSet.{u} :=
  (n : Ordinal.{u}).toZFSet

lemma moNatCode_injective : Function.Injective moNatCode.{u} := by
  intro a b h
  have hh := Ordinal.toZFSet_injective h
  exact_mod_cast hh

def moRealCode (r : ℝ) : ZFSet.{u} :=
  ZFSet.range (fun q : {q : ℚ // (q : ℝ) < r} => moNatCode (Encodable.encode q.val))

lemma moRealCode_injective : Function.Injective moRealCode.{u} := by
  have no_lt : ∀ {a b : ℝ}, moRealCode.{u} a = moRealCode.{u} b → ¬ a < b := by
    intro a b h hab
    obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
    have hmem : moNatCode.{u} (Encodable.encode q) ∈ moRealCode.{u} b :=
      ZFSet.mem_range.mpr ⟨⟨q, hqb⟩, rfl⟩
    rw [← h] at hmem
    obtain ⟨p, hp⟩ := ZFSet.mem_range.mp hmem
    have he : p.val = q := Encodable.encode_injective (moNatCode_injective hp)
    exact (not_lt_of_ge haq.le) (he ▸ p.property)
  intro a b h
  exact le_antisymm (le_of_not_gt (no_lt h.symm)) (le_of_not_gt (no_lt h))

def moCircleCode (z : Circle) : ZFSet.{u} :=
  ZFSet.pair (moRealCode (z : ℂ).re) (moRealCode (z : ℂ).im)

lemma moCircleCode_injective : Function.Injective moCircleCode.{u} := by
  intro x y h
  obtain ⟨hre, him⟩ := ZFSet.pair_inj.mp h
  exact Subtype.ext (Complex.ext (moRealCode_injective hre) (moRealCode_injective him))

def moA : Circle := Circle.exp (Real.pi / 2)

lemma moExp_pow (r : ℝ) (m : ℕ) : Circle.exp r ^ m = Circle.exp ((m : ℝ) * r) := by
  induction m with
  | zero => simp [Circle.exp_zero]
  | succ m ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, Circle.exp_add]

lemma moA_four : moA ^ 4 = 1 := by
  rw [moA, moExp_pow]
  convert Circle.exp_two_pi using 2 <;> norm_num <;> ring

lemma moA_sq_ne : moA ^ 2 ≠ 1 := by
  rw [moA, moExp_pow]
  intro h
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h
  have hh : (1 : ℝ) = (n : ℝ) * 2 := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    push_cast at hn
    linarith
  have hn' : (1 : ℤ) = n * 2 := by exact_mod_cast hh
  omega

lemma moA_inv : moA⁻¹ = moA ^ 2 * moA := by
  apply mul_left_cancel (a := moA)
  rw [mul_inv_cancel]
  calc
    1 = moA ^ 4 := moA_four.symm
    _ = moA * (moA ^ 2 * moA) := by rw [← pow_succ, ← pow_succ']

-- The twist fixes the fourth roots and reverses the sequence used below.
def moTwist (z : Circle) : Circle :=
  @ite Circle (z ^ 4 = 1) (Classical.propDecidable _) z z⁻¹

lemma moTwist_involutive : Function.Involutive moTwist := by
  intro z
  by_cases h : z ^ 4 = 1 <;> simp [moTwist, h, inv_pow]

def moTwistEquiv : Circle ≃ Circle :=
  moTwist_involutive.toPerm moTwist

abbrev moRoots (m : ℕ) : Subgroup Circle := (powMonoidHom (α := Circle) m).ker

lemma moRoots_finite (m : ℕ) [NeZero m] : Finite (moRoots m) := by
  let f : moRoots m → rootsOfUnity m ℂ := fun z =>
    ⟨Circle.toUnits z.val, (mem_rootsOfUnity _ _).mpr (by
      have hz : z.val ^ m = 1 := z.property
      rw [← map_pow, hz, map_one])⟩
  apply Finite.of_injective f
  intro x y h
  have hh : Circle.toUnits x.val = Circle.toUnits y.val := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext (congrArg Units.val hh))

lemma moTwist_roots (m : ℕ) (z : moRoots (2 * (4 * m + 1))) :
    moTwist z.val = z.val⁻¹ := by
  by_cases hz : z.val ^ 4 = 1
  · have hs : z.val ^ 2 = 1 := by
      have hh : z.val ^ (2 * (4 * m + 1)) = 1 := z.property
      have he : 2 * (4 * m + 1) = 4 * (2 * m) + 2 := by omega
      calc
        z.val ^ 2 = z.val ^ (4 * (2 * m) + 2) := by
          rw [pow_add, pow_mul, hz, one_pow, one_mul]
        _ = z.val ^ (2 * (4 * m + 1)) := congrArg (fun k : ℕ => z.val ^ k) he.symm
        _ = 1 := hh
    have he : z.val * z.val = 1 := by simpa [pow_two] using hs
    simpa [moTwist, hz] using (eq_inv_of_mul_eq_one_left he)
  · simp [moTwist, hz]

def moAngle (m : ℕ) : ℝ :=
  Real.pi / 2 - (Real.pi / 2) / ((4 : ℝ) * (m : ℝ) + 1)

def moSeq (m : ℕ) : Circle := Circle.exp (moAngle m)

lemma moSeq_mem (m : ℕ) : moSeq m ∈ moRoots (2 * (4 * m + 1)) := by
  have h : moSeq m ^ (4 * m + 1) = 1 := by
    rw [moSeq, moExp_pow, Circle.exp_eq_one]
    refine ⟨(m : ℤ), ?_⟩
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Int.cast_natCast, moAngle]
    have hn : (4 : ℝ) * (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    <;> ring
  change moSeq m ^ (2 * (4 * m + 1)) = 1
  rw [Nat.mul_comm, pow_mul, h, one_pow]

lemma moSeq_tendsto : Tendsto moSeq atTop (𝓝 moA) := by
  have h₀ : Tendsto (fun n : ℕ => (4 : ℝ) * (n : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ))) r,
      Filter.Eventually.of_forall (fun n : ℕ => Nat.cast_nonneg (α := ℝ) n)] with n hn hn'
    linarith
  have h₁ := tendsto_inv_atTop_zero.comp h₀
  have h₂ : Tendsto moAngle atTop (𝓝 (Real.pi / 2)) := by
    change Tendsto (fun n => moAngle n) atTop (𝓝 (Real.pi / 2))
    simpa [moAngle, div_eq_mul_inv, Function.comp_def] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => Real.pi / 2) atTop (𝓝 (Real.pi / 2))).sub
        (h₁.const_mul (Real.pi / 2)))
  exact (Circle.exp.continuous.tendsto _).comp h₂
-- Pull back the atlas along the homeomorphism used to represent a carrier.
def moPullCharts {A : Type u} {B : Type v} {E : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]
    [ChartedSpace E B] (h : A ≃ₜ B) : ChartedSpace E A where
  atlas := h.transOpenPartialHomeomorph '' atlas E B
  chartAt x := h.transOpenPartialHomeomorph (chartAt E (h x))
  mem_chart_source x := by
    rw [Homeomorph.transOpenPartialHomeomorph_source]
    exact mem_chart_source E (h x)
  chart_mem_atlas x := ⟨_, chart_mem_atlas E (h x), rfl⟩

lemma moTransition {A : Type u} {B : Type v} {E : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]
    (h : A ≃ₜ B) (e f : OpenPartialHomeomorph B E) :
    (h.transOpenPartialHomeomorph e).symm.trans (h.transOpenPartialHomeomorph f) =
      e.symm.trans f := by
  apply OpenPartialHomeomorph.ext
  · intro x
    change f (h (h.symm (e.symm x))) = f (e.symm x)
    rw [h.apply_symm_apply]
  · intro x
    change e (h (h.symm (f.symm x))) = e (f.symm x)
    rw [h.apply_symm_apply]
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    change e.target ∩ (fun x => h.symm (e.symm x)) ⁻¹' (h ⁻¹' f.source) =
      e.target ∩ e.symm ⁻¹' f.source
    ext x
    simp

lemma moPullManifold {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
    (h : A ≃ₜ B) :
    @IsManifold ℝ _ _ _ _ _ _ (𝓡 n) ∞ A _ (moPullCharts h) := by
  letI := moPullCharts (E := EuclideanSpace ℝ (Fin n)) h
  letI : HasGroupoid A (contDiffGroupoid ∞ (𝓡 n)) := by
    constructor
    intro e f he hf
    obtain ⟨e', he', rfl⟩ := he
    obtain ⟨f', hf', rfl⟩ := hf
    rw [moTransition]
    exact (contDiffGroupoid ∞ (𝓡 n)).compatible he' hf'
  exact IsManifold.mk

lemma moPullSmooth {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] (h : A ≃ₜ B) :
    letI := moPullCharts (E := EuclideanSpace ℝ (Fin n)) h
    ContMDiff (𝓡 n) (𝓡 n) ∞ h ∧ ContMDiff (𝓡 n) (𝓡 n) ∞ h.symm := by
  letI := moPullCharts (E := EuclideanSpace ℝ (Fin n)) h
  constructor
  · intro x
    refine contMDiffAt_iff.mpr ⟨h.continuous.continuousAt, ?_⟩
    have hh := (contMDiffAt_iff.mp
      ((contMDiff_id : ContMDiff (𝓡 n) (𝓡 n) ∞ (id : B → B)) (h x))).2
    change ContDiffWithinAt ℝ ∞
      (fun z => extChartAt (𝓡 n) (h x)
        (h (h.symm ((extChartAt (𝓡 n) (h x)).symm z))))
      (Set.range (𝓡 n : _ → _)) (extChartAt (𝓡 n) (h x) (h x))
    simp only [Homeomorph.apply_symm_apply]
    exact hh
  · intro x
    refine contMDiffAt_iff.mpr ⟨h.symm.continuous.continuousAt, ?_⟩
    have hh := (contMDiffAt_iff.mp
      ((contMDiff_id : ContMDiff (𝓡 n) (𝓡 n) ∞ (id : B → B)) x)).2
    have hx : h (h.symm x) = x := h.apply_symm_apply x
    change ContDiffWithinAt ℝ ∞
      (fun z => extChartAt (𝓡 n) (h (h.symm x))
        (h (h.symm ((extChartAt (𝓡 n) x).symm z))))
      (Set.range (𝓡 n : _ → _)) (extChartAt (𝓡 n) x x)
    simp only [hx, Homeomorph.apply_symm_apply]
    exact hh

def moDiscreteChart (A : Type u) [TopologicalSpace A] [DiscreteTopology A] (x : A) :
    OpenPartialHomeomorph A (EuclideanSpace ℝ (Fin 0)) where
  toFun := fun _ => 0
  invFun := fun _ => x
  source := {x}
  target := Set.univ
  map_source' := fun _ _ => Set.mem_univ _
  map_target' := fun _ _ => Set.mem_singleton x
  left_inv' := fun _ h => (Set.mem_singleton_iff.mp h).symm
  right_inv' := fun _ _ => Subsingleton.elim _ _
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const
  open_source := isOpen_discrete _
  open_target := isOpen_univ

lemma moFiniteSmooth (A : Type) [Group A] [TopologicalSpace A] [DiscreteTopology A] :
    ∃ (n : ℕ) (charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) A),
      @IsManifold ℝ _ _ _ _ _ _ (𝓡 n) ∞ A _ charts ∧
        @LieGroup ℝ _ _ _ _ _ _ (𝓡 n) ∞ A _ _ charts := by
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) A :=
    ⟨Set.range (moDiscreteChart A), moDiscreteChart A, (fun x => Set.mem_singleton x), Set.mem_range_self⟩
  have smooth (f : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0))
      (s : Set (EuclideanSpace ℝ (Fin 0))) : ContDiffOn ℝ ∞ f s := by
    have hf : f = fun _ => 0 := funext (fun _ => Subsingleton.elim _ _)
    rw [hf]
    exact contDiffOn_const
  letI : HasGroupoid A (contDiffGroupoid ∞ (𝓡 0)) := by
    constructor
    intro e f _ _
    exact ⟨smooth _ _, smooth _ _⟩
  letI : IsManifold (𝓡 0) ∞ A := IsManifold.mk
  letI : ContMDiffMul (𝓡 0) ∞ A := ⟨contMDiff_of_discreteTopology⟩
  exact ⟨0, inferInstance, inferInstance, ⟨contMDiff_of_discreteTopology⟩⟩
def moCarrier (S : Set Circle) : ZFSet.{u} :=
  ZFSet.range (fun z : S => moCircleCode z.val)

def moLabel (S : Set Circle) (z : S) : (moCarrier.{u} S).toSet :=
  ⟨moCircleCode z.val, ZFSet.mem_range.mpr ⟨z, rfl⟩⟩

def moRepSet (S : Set Circle) : (moCarrier.{u} S).toSet ≃ S :=
  (Equiv.ofBijective (moLabel S) ⟨by
    intro x y h
    exact Subtype.ext (moCircleCode_injective (congrArg Subtype.val h)), by
    intro x
    obtain ⟨z, hz⟩ := ZFSet.mem_range.mp x.property
    exact ⟨z, Subtype.ext hz⟩⟩).symm

lemma moRepSet_apply (S : Set Circle) (z : S) :
    moRepSet.{u} S (moLabel S z) = z :=
  (moRepSet S).apply_symm_apply z

def moRep (p : Circle ≃ Circle) : (moCarrier.{u} Set.univ).toSet ≃ Circle :=
  (moRepSet Set.univ).trans ((Equiv.Set.univ Circle).trans p)

def moPoint (z : Circle) : (moCarrier.{u} Set.univ).toSet :=
  moLabel Set.univ ⟨z, Set.mem_univ _⟩

lemma moRep_point (p : Circle ≃ Circle) (z : Circle) :
    moRep.{u} p (moPoint z) = p z := by
  change p ((moRepSet Set.univ (moLabel Set.univ ⟨z, Set.mem_univ z⟩)).val) = p z
  rw [moRepSet_apply]

abbrev moPack (c : ZFSet.{u}) {A : Type} [Group A] [TopologicalSpace A]
    [CompactSpace A] [T2Space A] (e : c.toSet ≃ A)
    (smooth : ∃ (n : ℕ) (charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) A),
      @IsManifold ℝ _ _ _ _ _ _ (𝓡 n) ∞ A _ charts ∧
        @LieGroup ℝ _ _ _ _ _ _ (𝓡 n) ∞ A _ _ charts) : CompactLieGroup.{u} := by
  letI : Group c.toSet := e.group
  letI : TopologicalSpace c.toSet := e.topologicalSpace
  let h : c.toSet ≃ₜ A := e.homeomorph
  refine ⟨c, ‹Group c.toSet›, ‹TopologicalSpace c.toSet›, ?_, ?_, ?_⟩
  · exact h.symm.compactSpace
  · exact h.isEmbedding.t2Space
  · obtain ⟨n, charts, hM, hL⟩ := smooth
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) A := charts
    letI : IsManifold (𝓡 n) ∞ A := hM
    letI : LieGroup (𝓡 n) ∞ A := hL
    letI := moPullCharts (E := EuclideanSpace ℝ (Fin n)) h
    letI := moPullManifold (n := n) h
    have hs := moPullSmooth (n := n) h
    refine ⟨n, ‹ChartedSpace (EuclideanSpace ℝ (Fin n)) c.toSet›, ‹IsManifold (𝓡 n) ∞ c.toSet›, ?_⟩
    letI : ContMDiffMul (𝓡 n) ∞ c.toSet := by
      constructor
      have hh := (hs.1.comp contMDiff_fst).prodMk (hs.1.comp contMDiff_snd)
      exact hs.2.comp ((contMDiff_mul (𝓡 n) ∞).comp hh)
    exact ⟨hs.2.comp ((contMDiff_inv (𝓡 n) ∞).comp hs.1)⟩

lemma moCircleSmooth :
    ∃ (n : ℕ) (charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) Circle),
      @IsManifold ℝ _ _ _ _ _ _ (𝓡 n) ∞ Circle _ charts ∧
        @LieGroup ℝ _ _ _ _ _ _ (𝓡 n) ∞ Circle _ _ charts :=
  ⟨1, inferInstance, inferInstance, inferInstance⟩

def moGroup (p : Circle ≃ Circle) : CompactLieGroup.{u} :=
  moPack _ (moRep p) moCircleSmooth

def moRootGroup (m : ℕ) [NeZero m] : CompactLieGroup.{u} := by
  letI := moRoots_finite m
  letI := Finite.compactSpace (X := moRoots m)
  exact moPack _ (moRepSet (moRoots m : Set Circle)) (moFiniteSmooth (moRoots m))

def moGroupRep (p : Circle ≃ Circle) : (moGroup.{u} p).carrier.toSet ≃ Circle :=
  moRep p

def moGroupPoint (p : Circle ≃ Circle) (z : Circle) : (moGroup.{u} p).carrier.toSet :=
  moPoint z

lemma moGroupRep_point (p : Circle ≃ Circle) (z : Circle) :
    moGroupRep.{u} p (moGroupPoint p z) = p z := moRep_point p z

abbrev moRootRep (m : ℕ) [NeZero m] :
    (moRootGroup.{u} m).carrier.toSet ≃ moRoots m := moRepSet _

abbrev moRootPoint (m : ℕ) [NeZero m] (z : moRoots m) :
    (moRootGroup.{u} m).carrier.toSet := moLabel _ z

lemma moRootRep_apply (m : ℕ) [NeZero m] (z : moRoots m) :
    moRootRep.{u} m (moRootPoint m z) = z := moRepSet_apply _ z

lemma moRootRep_mul (m : ℕ) [NeZero m] (x y : (moRootGroup.{u} m).carrier.toSet) :
    moRootRep m (x * y) = moRootRep m x * moRootRep m y := by
  exact (moRootRep m).apply_symm_apply _

lemma moRootRep_one (m : ℕ) [NeZero m] :
    moRootRep.{u} m 1 = 1 := by
  exact (moRootRep m).apply_symm_apply _

lemma moRep_mul (p : Circle ≃ Circle) (x y : (moGroup.{u} p).carrier.toSet) :
    moGroupRep p (x * y) = moGroupRep p x * moGroupRep p y := by
  exact (moGroupRep p).apply_symm_apply _

lemma moRoot_discrete (m : ℕ) [NeZero m] :
    DiscreteTopology (moRootGroup.{u} m).carrier.toSet := by
  letI := moRoots_finite m
  letI : Finite (moRootGroup.{u} m).carrier.toSet :=
    Finite.of_injective _ (moRootRep.{u} m).injective
  letI := (moRootGroup.{u} m).hausdorff
  infer_instance

def moRootToRoot (m n : ℕ) [NeZero m] [NeZero n] (hle : moRoots m ≤ moRoots n) :
    Inclusion (moRootGroup.{u} m) (moRootGroup.{u} n) := by
  have sub : (moRootGroup.{u} m).carrier.toSet ⊆ (moRootGroup.{u} n).carrier.toSet := by
    intro x hx
    obtain ⟨z, hz⟩ := ZFSet.mem_range.mp hx
    exact ZFSet.mem_range.mpr ⟨⟨z.val, hle z.property⟩, hz⟩
  have rep (x : (moRootGroup.{u} m).carrier.toSet) :
      (moRootRep n (Set.inclusion sub x)).val = (moRootRep m x).val := by
    let z := moRootRep m x
    have h₀ : moRootPoint m z = x := (moRootRep m).symm_apply_apply _
    have h₁ : Set.inclusion sub x = moRootPoint n ⟨z.val, hle z.property⟩ := by
      apply Subtype.ext
      exact congrArg (fun y : (moRootGroup.{u} m).carrier.toSet => y.val) h₀.symm
    rw [h₁, moRootRep_apply]
  refine ⟨sub, ?_, ?_⟩
  · intro x y
    apply (moRootRep n).injective
    apply Subtype.ext
    rw [moRootRep_mul]
    change (moRootRep n (Set.inclusion sub (x * y))).val =
      (moRootRep n (Set.inclusion sub x)).val * (moRootRep n (Set.inclusion sub y)).val
    rw [rep, rep, rep, moRootRep_mul]
    rfl
  · letI := moRoot_discrete.{u} m
    letI := (moRootGroup.{u} m).compact
    letI := (moRootGroup.{u} n).hausdorff
    exact (continuous_of_discreteTopology.isClosedEmbedding (Set.inclusion_injective sub)).isEmbedding

def moRootToGroup (m : ℕ) [NeZero m] (p : Circle ≃ Circle)
    (hp : ∀ x y : moRoots m, p (x.val * y.val) = p x.val * p y.val) :
    Inclusion (moRootGroup.{u} m) (moGroup.{u} p) := by
  have sub : (moRootGroup.{u} m).carrier.toSet ⊆ (moGroup.{u} p).carrier.toSet := by
    intro x hx
    obtain ⟨z, hz⟩ := ZFSet.mem_range.mp hx
    exact ZFSet.mem_range.mpr ⟨⟨z.val, Set.mem_univ _⟩, hz⟩
  have repr (x : (moRootGroup.{u} m).carrier.toSet) :
      moGroupRep p (Set.inclusion sub x) = p (moRootRep m x).val := by
    let z := moRootRep m x
    have h₀ : moRootPoint m z = x := (moRootRep m).symm_apply_apply _
    have h₁ : Set.inclusion sub x = moGroupPoint p z.val := by
      apply Subtype.ext
      exact congrArg (fun y : (moRootGroup.{u} m).carrier.toSet => y.val) h₀.symm
    rw [h₁, moGroupRep_point]
  refine ⟨sub, ?_, ?_⟩
  · intro x y
    apply (moGroupRep p).injective
    rw [moRep_mul, repr, repr, repr, moRootRep_mul]
    exact hp _ _
  · letI := moRoot_discrete.{u} m
    letI := (moRootGroup.{u} m).compact
    letI := (moGroup.{u} p).hausdorff
    exact (continuous_of_discreteTopology.isClosedEmbedding (Set.inclusion_injective sub)).isEmbedding

-- The order-two group acts on the target by the antipodal involution.
abbrev moK := moRootGroup.{u} 2

def moKneg : moK.{u}.carrier.toSet :=
  moRootPoint 2 ⟨moA ^ 2, by change (moA ^ 2) ^ 2 = 1; rw [← pow_mul]; exact moA_four⟩

lemma moKrep_neg : (moRootRep 2 moKneg.{u}).val = moA ^ 2 :=
  congrArg Subtype.val (moRootRep_apply 2 _)

lemma moKneg_ne : moKneg.{u} ≠ 1 := by
  intro h
  apply moA_sq_ne
  rw [← moKrep_neg.{u}, h, moRootRep_one]
  rfl

lemma moKneg_mul : moKneg.{u} * moKneg.{u} = 1 := by
  apply (moRootRep 2).injective
  apply Subtype.ext
  rw [moRootRep_mul, moRootRep_one]
  change (moRootRep 2 moKneg.{u}).val * (moRootRep 2 moKneg.{u}).val = 1
  rw [moKrep_neg, ← pow_add]
  exact moA_four

lemma moRoots_two_class (x : moRoots 2) :
    (x.val : ℂ) = 1 ∨ (x.val : ℂ) = -1 := by
  have h : x.val ^ 2 = 1 := x.property
  have hc : (x.val : ℂ) ^ 2 = 1 := by
    simpa only [Circle.coe_pow, Circle.coe_one] using congrArg (fun z : Circle => (z : ℂ)) h
  exact sq_eq_one_iff.mp hc

lemma moKcases (x : moK.{u}.carrier.toSet) : x = 1 ∨ x = moKneg := by
  rcases moRoots_two_class (moRootRep 2 x) with hx | hx
  · left
    apply (moRootRep 2).injective
    rw [moRootRep_one]
    exact Subtype.ext (Subtype.ext hx)
  · right
    have hk : ((moRootRep 2 moKneg.{u}).val : ℂ) = -1 := by
      rcases moRoots_two_class (moRootRep 2 moKneg.{u}) with h | h
      · exact (moA_sq_ne (by rw [← moKrep_neg.{u}]; exact Subtype.ext h)).elim
      · exact h
    exact (moRootRep 2).injective (Subtype.ext (Subtype.ext (hx.trans hk.symm)))

def moNeg (y : ULift.{v} moY) : ULift.{v} moY :=
  ⟨⟨-y.down.val, neg_ne_zero.mpr y.down.property⟩⟩

lemma moNeg_neg (y : ULift.{v} moY) : moNeg (moNeg y) = y := by
  apply ULift.ext
  apply Subtype.ext
  exact neg_neg _

lemma moNeg_ne (y : ULift.{v} moY) : moNeg y ≠ y := by
  intro h
  apply y.down.property
  funext n
  have hn := congrArg (fun y : ULift.{v} moY => y.down.val n) h
  change -y.down.val n = y.down.val n at hn
  change y.down.val n = 0
  linarith

lemma moNeg_continuous : Continuous (moNeg.{v}) := by
  have hn : Continuous (fun y : moY => (⟨-y.val, neg_ne_zero.mpr y.property⟩ : moY)) :=
    (continuous_neg.comp continuous_subtype_val).subtype_mk _
  exact Homeomorph.ulift.symm.continuous.comp (hn.comp Homeomorph.ulift.continuous)

def moSmul (k : moK.{u}.carrier.toSet) (y : ULift.{v} moY) : ULift.{v} moY :=
  @ite _ (k = 1) (Classical.propDecidable _) y (moNeg y)

def moAction : MulAction moK.{u}.carrier.toSet (ULift.{v} moY) where
  smul := moSmul
  one_smul y := if_pos rfl
  mul_smul x y z := by
    change moSmul (x * y) z = moSmul x (moSmul y z)
    rcases moKcases x with hx | hx <;> rcases moKcases y with hy | hy <;>
      simp [hx, hy, moSmul, moKneg_ne, moKneg_mul, moNeg_neg]

lemma moAction_neg (y : ULift.{v} moY) :
    letI := moAction.{u,v}
    moKneg.{u} • y = moNeg y :=
  if_neg moKneg_ne

lemma moAction_continuous :
    letI := moAction.{u,v}
    ContinuousSMul moK.{u}.carrier.toSet (ULift.{v} moY) := by
  letI := moAction.{u,v}
  letI := moRoot_discrete.{u} 2
  constructor
  apply continuous_prod_of_discrete_left.mpr
  intro k
  change Continuous (moSmul k : ULift.{v} moY → ULift.{v} moY)
  by_cases hk : k = 1
  · have hh : (moSmul k : ULift.{v} moY → ULift.{v} moY) = id := funext (fun _ => if_pos hk)
    rw [hh]
    exact continuous_id
  · have hh : (moSmul k : ULift.{v} moY → ULift.{v} moY) = moNeg := funext (fun _ => if_neg hk)
    rw [hh]
    exact moNeg_continuous

lemma moFixed_empty :
    letI := moAction.{u,v}
    IsEmpty (MulAction.fixedPoints moK.{u}.carrier.toSet (ULift.{v} moY)) := by
  letI := moAction.{u,v}
  refine ⟨fun y => moNeg_ne y.val ?_⟩
  exact (moAction_neg y.val).symm.trans (y.property moKneg)

lemma moProper_contractible (L : Subgroup moK.{u}.carrier.toSet) (hL : L ≠ ⊤) :
    letI := moAction.{u,v}
    ContractibleSpace (MulAction.fixedPoints L (ULift.{v} moY)) := by
  letI := moAction.{u,v}
  have hneg : moKneg ∉ L := by
    intro hn
    apply hL
    apply top_unique
    intro x _
    rcases moKcases x with h | h
    · exact h ▸ L.one_mem
    · exact h ▸ hn
  have hOne (x : L) : x.val = 1 := by
    rcases moKcases x.val with hx | hx
    · exact hx
    · exact (hneg (hx ▸ x.property)).elim
  have hf (y : ULift.{v} moY) : y ∈ MulAction.fixedPoints L (ULift.{v} moY) := by
    intro x
    change x.val • y = y
    rw [hOne x, one_smul]
  let e : MulAction.fixedPoints L (ULift.{v} moY) ≃ₜ ULift.{v} moY :=
    { toFun := Subtype.val
      invFun := fun y => ⟨y, hf y⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  letI : ContractibleSpace moY := moContractible
  letI : ContractibleSpace (ULift.{v} moY) := Homeomorph.ulift.contractibleSpace
  exact e.contractibleSpace
lemma moTwo_le (m : ℕ) : moRoots 2 ≤ moRoots (2 * m) := by
  intro z hz
  change z ^ 2 = 1 at hz
  change z ^ (2 * m) = 1
  rw [pow_mul, hz, one_pow]

lemma moTwist_small (z : moRoots 4) : moTwist z.val = z.val :=
  if_pos z.property

lemma moTwist_two (z : moRoots 2) : moTwist z.val = z.val :=
  moTwist_small ⟨z.val, moTwo_le 2 z.property⟩

abbrev moM (n : ℕ) := 2 * (4 * n + 1)

instance (n : ℕ) : NeZero (moM n) := ⟨by unfold moM; omega⟩

lemma moTwist_mul (n : ℕ) (x y : moRoots (moM n)) :
    moTwist (x.val * y.val) = moTwist x.val * moTwist y.val := by
  change moTwist (x * y : moRoots (moM n)).val = _
  rw [moTwist_roots n (x * y), moTwist_roots n x, moTwist_roots n y]
  exact mul_inv_rev _ _ |>.trans (mul_comm _ _)

abbrev moKObject (m : ℕ) [NeZero (2 * m)] : {G : CompactLieGroup.{u} // Inclusion moK G} :=
  ⟨moRootGroup (2 * m), moRootToRoot 2 (2 * m) (moTwo_le m)⟩

abbrev moTopObject (p : Circle ≃ Circle)
    (hp : ∀ x y : moRoots 2, p (x.val * y.val) = p x.val * p y.val) :
    {G : CompactLieGroup.{u} // Inclusion moK G} :=
  ⟨moGroup p, moRootToGroup 2 p hp⟩

set_option maxHeartbeats 1500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220468.main) := by
  intro claim
  letI action := moAction
  letI actionContinuous := moAction_continuous
  letI := moRoot_discrete 2
  obtain ⟨extend, hext, _, hcomp⟩ :=
    @claim moK (ULift moY) inferInstance action actionContinuous
      (fun L hL => moProper_contractible L hL.2) moFixed_empty
  let B := moKObject 1
  let p₀ := Equiv.refl Circle
  let p₁ := moTwistEquiv
  let T₀ := moTopObject p₀ (fun _ _ => rfl)
  let T₁ := moTopObject p₁ (fun x y => by
    change moTwist (x * y : moRoots 2).val = moTwist x.val * moTwist y.val
    rw [moTwist_two (x * y), moTwist_two x, moTwist_two y]
    rfl)
  let f : EquivariantMaps B.property (ULift moY) := by
    let y : ULift moY := ⟨⟨moBasis, moBasis_ne⟩⟩
    refine ⟨⟨fun x => x • y, continuous_of_discreteTopology⟩, ?_⟩
    intro k g
    change (k * g) • y = k • g • y
    exact mul_smul k g y
  let i₀ : Inclusion B.val T₀.val := T₀.property
  let i₁ : Inclusion B.val T₁.val := T₁.property
  let g₀ := extend B T₀ i₀ f
  let g₁ := extend B T₁ i₁ f
  let e₀ : T₀.val.carrier.toSet ≃ₜ Circle := (moGroupRep p₀).homeomorph
  let e₁ : T₁.val.carrier.toSet ≃ₜ Circle := (moGroupRep p₁).homeomorph
  let F₀ := g₀.val.comp ⟨e₀.symm, e₀.symm.continuous⟩
  let F₁ := g₁.val.comp ⟨e₁.symm, e₁.symm.continuous⟩
  -- Factoring through a common finite subgroup forces agreement at each of its points.
  have hagree (m : ℕ) [NeZero (2 * m)]
      (hp : ∀ x y : moRoots (2 * m), p₁ (x.val * y.val) = p₁ x.val * p₁ y.val)
      (z : moRoots (2 * m)) : F₀ z.val = F₁ (p₁ z.val) := by
    let H := moKObject m
    let j₀ : Inclusion H.val T₀.val := moRootToGroup (2 * m) p₀ (fun _ _ => rfl)
    let j₁ : Inclusion H.val T₁.val := moRootToGroup (2 * m) p₁ hp
    let x := moRootPoint (2 * m) z
    let fH := extend B H H.property f
    have hg₀ : g₀ = extend H T₀ j₀ fH :=
      DFunLike.congr_fun (hcomp B H T₀ H.property j₀ i₀) f
    have hg₁ : g₁ = extend H T₁ j₁ fH :=
      DFunLike.congr_fun (hcomp B H T₁ H.property j₁ i₁) f
    have hx₀ : e₀.symm z.val = Set.inclusion j₀.subset x := by
      apply e₀.injective
      rw [e₀.apply_symm_apply]
      exact (moGroupRep_point p₀ z.val).symm
    have hx₁ : e₁.symm (p₁ z.val) = Set.inclusion j₁.subset x := by
      apply e₁.injective
      rw [e₁.apply_symm_apply]
      exact (moGroupRep_point p₁ z.val).symm
    change g₀.val (e₀.symm z.val) = g₁.val (e₁.symm (p₁ z.val))
    rw [hx₀, hx₁, hg₀, hg₁]
    exact (hext H T₀ j₀ fH x).trans (hext H T₁ j₁ fH x).symm
  have hA : F₀ moA = F₁ moA := by
    have h := hagree 2 (fun x y => by
      change moTwist (x * y : moRoots 4).val = moTwist x.val * moTwist y.val
      rw [moTwist_small (x * y), moTwist_small x, moTwist_small y]
      rfl) ⟨moA, moA_four⟩
    change F₀ moA = F₁ (moTwist moA) at h
    rwa [moTwist_small ⟨moA, moA_four⟩] at h
  have hseq : (fun n => F₀ (moSeq n)) = fun n => F₁ ((moSeq n)⁻¹) := by
    funext n
    have h := hagree (4 * n + 1) (moTwist_mul n) ⟨moSeq n, moSeq_mem n⟩
    change F₀ (moSeq n) = F₁ (moTwist (moSeq n)) at h
    rwa [moTwist_roots n ⟨moSeq n, moSeq_mem n⟩] at h
  have ht₀ := (F₀.continuous.tendsto moA).comp moSeq_tendsto
  have ht₁ := ((F₁.continuous.tendsto moA⁻¹).comp
    (continuous_inv.tendsto moA)).comp moSeq_tendsto
  have hlimits : F₀ moA = F₁ moA⁻¹ := by
    change Tendsto (fun n => F₀ (moSeq n)) atTop (𝓝 (F₀ moA)) at ht₀
    rw [hseq] at ht₀
    exact tendsto_nhds_unique ht₀ ht₁
  have harg : Set.inclusion i₁.subset moKneg * e₁.symm moA = e₁.symm moA⁻¹ := by
    apply e₁.injective
    rw [e₁.apply_symm_apply]
    change moGroupRep p₁ (Set.inclusion i₁.subset moKneg * e₁.symm moA) = moA⁻¹
    rw [moRep_mul]
    have ha : moGroupRep p₁ (e₁.symm moA) = moA := e₁.apply_symm_apply _
    rw [ha]
    have hk : moGroupRep p₁ (Set.inclusion i₁.subset moKneg) = moA ^ 2 :=
      (moGroupRep_point p₁ (moA ^ 2)).trans (moTwist_two ⟨moA ^ 2, by
        change (moA ^ 2) ^ 2 = 1
        rw [← pow_mul]
        exact moA_four⟩)
    rw [hk, moA_inv]
  have hfree := g₁.property moKneg (e₁.symm moA)
  rw [harg, moAction_neg] at hfree
  change F₁ moA⁻¹ = moNeg (F₁ moA) at hfree
  exact moNeg_ne (F₁ moA) (hfree.symm.trans (hlimits.symm.trans hA))

end
