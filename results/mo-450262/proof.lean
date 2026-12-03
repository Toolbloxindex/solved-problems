import OMAStatements.S_mo_450262

open MeasureTheory Set TopologicalSpace Filter
open OMA.S_mo_450262

namespace OMA

private theorem mo450262_closed_code (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] :
    ∃ c : {s : Set X // IsClosed s} → (ℕ → Bool), Function.Injective c := by
  classical
  obtain ⟨B, hBcnt, -, hB⟩ := TopologicalSpace.exists_countable_basis X
  let : Countable B := hBcnt
  obtain ⟨b, hb⟩ := exists_injective_nat B
  let c (s : {s : Set X // IsClosed s}) (n : ℕ) : Bool :=
    decide (∃ U : B, b U = n ∧ (U : Set X) ⊆ s.valᶜ)
  refine ⟨c, fun s t hst => Subtype.ext (compl_injective ?_)⟩
  have aux (s t : {s : Set X // IsClosed s}) (h : c s = c t) : s.valᶜ ⊆ t.valᶜ := by
    intro x hx
    obtain ⟨U, hU, hxU, hsU⟩ := hB.mem_nhds_iff.mp (s.property.isOpen_compl.mem_nhds hx)
    have hc : c s (b ⟨U, hU⟩) = true := decide_eq_true ⟨⟨U, hU⟩, rfl, hsU⟩
    rw [h] at hc
    obtain ⟨V, hV, htV⟩ := of_decide_eq_true hc
    have e : V = (⟨U, hU⟩ : B) := hb hV
    exact htV (by simpa only [e] using hxU)
  exact Subset.antisymm (aux s t hst) (aux t s hst.symm)

private theorem mo450262_borel_code (X : Type*) [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    ∃ c : {s : Set X // MeasurableSet s} → (ℕ → Bool), Function.Injective c := by
  classical
  obtain ⟨c, hc⟩ := mo450262_closed_code ((ℕ → ℕ) × X)
  have project (s : {s : Set X // MeasurableSet s}) :
      ∃ t : {t : Set ((ℕ → ℕ) × X) // IsClosed t}, Prod.snd '' t.val = s.val := by
    have h := s.property.analyticSet
    rw [AnalyticSet_def] at h
    rcases h with h | ⟨f, hf, hr⟩
    · exact ⟨⟨∅, isClosed_empty⟩, by simp [h]⟩
    · refine ⟨⟨{p | f p.1 = p.2}, isClosed_eq (hf.comp continuous_fst) continuous_snd⟩, ?_⟩
      rw [← hr]
      ext x
      constructor
      · rintro ⟨⟨y, z⟩, hyz, rfl⟩
        exact ⟨y, hyz⟩
      · rintro ⟨y, rfl⟩
        exact ⟨(y, f y), rfl, rfl⟩
  choose p hp using project
  exact ⟨c ∘ p, fun s t h => Subtype.ext ((hp s).symm.trans (by rw [hc h, hp t]))⟩

private theorem mo450262_continuous_cantor {P Z : Type*}
    [MetricSpace P] [CompleteSpace P] [SecondCountableTopology P]
    [TopologicalSpace Z] [T2Space Z] (f : P → Z) (hf : Continuous f)
    (hu : ¬ (range f).Countable) :
    ∃ j : (ℕ → Bool) → Z, Function.Injective j ∧ range j ⊆ range f := by
  classical
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis P
  let K := {U ∈ B | (f '' U).Countable}
  let bad : Set Z := ⋃ U : K, f '' (U : Set P)
  have : Countable K := (hBc.mono (show K ⊆ B from fun _ h => h.1))
  have hbad : bad.Countable := countable_iUnion (fun U : K => U.prop.2)
  have good (x : P) (hx : f x ∉ bad) (V : Set P) (hV : IsOpen V) (hxV : x ∈ V) :
      ¬ (f '' V).Countable := by
    intro hcount
    obtain ⟨U, hU, hxU, hUV⟩ := hB.mem_nhds_iff.mp (hV.mem_nhds hxV)
    exact hx (mem_iUnion.mpr ⟨⟨U, hU, hcount.mono (image_mono hUV)⟩, mem_image_of_mem f hxU⟩)
  let G := {U : Set P // IsOpen U ∧ ¬ (f '' U).Countable}
  have small (U : Set P) (hU : IsOpen U) (x : P) (hxU : x ∈ U) (hx : f x ∉ bad) (n : ℕ) :
      ∃ V : G, closure V.val ⊆ U ∧ Metric.ediam V.val ≤ (2⁻¹ : ENNReal) ^ n := by
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
    let r : ℝ := min (δ / 2) ((2⁻¹ : ℝ) ^ n / 2)
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
    refine ⟨⟨Metric.ball x r, Metric.isOpen_ball, good x hx _ Metric.isOpen_ball
      (Metric.mem_ball_self hr)⟩, ?_, ?_⟩
    · exact Metric.closure_ball_subset_closedBall.trans ((Metric.closedBall_subset_ball hrδ).trans hδU)
    · apply Metric.ediam_le
      intro y hy z hz
      have hy' : dist y x < r := hy
      have hz' : dist z x < r := hz
      have hsum : dist y z ≤ (2⁻¹ : ℝ) ^ n := by
        have hmin : r ≤ (2⁻¹ : ℝ) ^ n / 2 := min_le_right _ _
        linarith [dist_triangle_right y z x]
      rw [edist_dist]
      have hpow : ENNReal.ofReal ((2⁻¹ : ℝ) ^ n) = (2⁻¹ : ENNReal) ^ n := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [← hpow]
      exact ENNReal.ofReal_le_ofReal hsum
  have split (U : G) (n : ℕ) :
      ∃ V : Bool → G, (∀ a, closure (V a).val ⊆ U.val ∧
        Metric.ediam (V a).val ≤ (2⁻¹ : ENNReal) ^ n) ∧
        Pairwise (fun a b => Disjoint (f '' (V a).val) (f '' (V b).val)) := by
    have hn : ¬ ((f '' U.val) \ bad).Countable := by
      intro h
      apply U.prop.2 ((h.union hbad).mono ?_)
      intro z hz
      by_cases hzb : z ∈ bad
      · exact Or.inr hzb
      · exact Or.inl ⟨hz, hzb⟩
    obtain ⟨p, hp, q, hq, hpq⟩ := Set.not_subsingleton_iff.mp
      (fun h => hn h.countable)
    obtain ⟨⟨x, hxU, rfl⟩, hx⟩ := hp
    obtain ⟨⟨y, hyU, rfl⟩, hy⟩ := hq
    obtain ⟨W, T, hW, hT, hxW, hyT, hWT⟩ := t2_separation hpq
    obtain ⟨V₀, hV₀, hd₀⟩ := small (U.val ∩ f ⁻¹' W) (U.prop.1.inter (hW.preimage hf))
      x ⟨hxU, hxW⟩ hx n
    obtain ⟨V₁, hV₁, hd₁⟩ := small (U.val ∩ f ⁻¹' T) (U.prop.1.inter (hT.preimage hf))
      y ⟨hyU, hyT⟩ hy n
    have hd : Disjoint (f '' V₀.val) (f '' V₁.val) := hWT.mono
      (image_subset_iff.mpr (subset_closure.trans (hV₀.trans inter_subset_right)))
      (image_subset_iff.mpr (subset_closure.trans (hV₁.trans inter_subset_right)))
    refine ⟨fun a => if a then V₁ else V₀, ?_, ?_⟩
    · intro a
      cases a
      · exact ⟨hV₀.trans inter_subset_left, hd₀⟩
      · exact ⟨hV₁.trans inter_subset_left, hd₁⟩
    · intro a b hab
      cases a <;> cases b <;> first | exact (hab rfl).elim | exact hd | exact hd.symm
  let root : G := ⟨univ, isOpen_univ, by simpa using hu⟩
  let T : List Bool → G := List.rec root (fun a l U => (split U (l.length + 1)).choose a)
  let A (l : List Bool) := (T l).val
  have hstep (l : List Bool) := (split (T l) (l.length + 1)).choose_spec
  have hanti : CantorScheme.ClosureAntitone A := fun l a => (hstep l).1 a |>.1
  have hdisj (l : List Bool) (a b : Bool) (h : a ≠ b) :
      Disjoint (f '' A (a :: l)) (f '' A (b :: l)) := (hstep l).2 h
  have hdiam : CantorScheme.VanishingDiam A := by
    intro a
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ENNReal) < 1))
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [PiNat.res_succ]
      simpa only [PiNat.res_length] using ((hstep (PiNat.res a n)).1 (a n)).2
  have hdom := hanti.map_of_vanishingDiam hdiam (fun l => by
    by_contra hl
    have he : A l = ∅ := not_nonempty_iff_eq_empty.mp hl
    exact (T l).prop.2 (by simp [← show A l = (T l).val from rfl, he]))
  let branch (a : ℕ → Bool) : (CantorScheme.inducedMap A).1 := ⟨a, hdom.symm ▸ mem_univ a⟩
  let j (a : ℕ → Bool) := f ((CantorScheme.inducedMap A).2 (branch a))
  have hj (a : ℕ → Bool) (n : ℕ) : j a ∈ f '' A (PiNat.res a n) :=
    mem_image_of_mem f (CantorScheme.map_mem (branch a) n)
  refine ⟨j, ?_, range_comp_subset_range _ _⟩
  intro a b e
  have heq (n : ℕ) : PiNat.res a n = PiNat.res b n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [PiNat.res_succ, PiNat.res_succ, ← ih]
      congr 1
      by_contra hab
      have ha := hj a (n + 1)
      have hb := hj b (n + 1)
      rw [PiNat.res_succ] at ha hb
      rw [← e, ← ih] at hb
      exact Set.disjoint_left.mp (hdisj _ _ _ hab) ha hb
  funext n
  exact (List.cons.inj (by simpa only [PiNat.res_succ] using heq (n + 1))).1

private theorem mo450262_partition {X ι : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [Uncountable X]
    (U : ι → Set X) (hne : ∀ i, (U i).Nonempty)
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hm : ∀ s : Set ι, MeasurableSet (⋃ i ∈ s, U i)) : Countable ι := by
  classical
  by_contra hcount
  let eX := PolishSpace.measurableEquivNatBoolOfNotCountable (α := X) (not_countable (α := X))
  let e (i : ι) := eX (hne i).choose
  have he : Function.Injective e := by
    intro i j h
    by_contra hij
    exact Set.disjoint_left.mp (hd hij) (hne i).choose_spec
      ((eX.injective h).symm ▸ (hne j).choose_spec)
  let D := ⋃ i, U i
  have hD : MeasurableSet D := by simpa [D] using hm univ
  let : StandardBorelSpace D := hD.standardBorel
  let q (x : D) : ι := (mem_iUnion.mp x.prop).choose
  have hq (x : D) (i : ι) (h : x.val ∈ U i) : q x = i := by
    by_contra hij
    exact Set.disjoint_left.mp (hd hij) (mem_iUnion.mp x.prop).choose_spec h
  let f : D → (ℕ → Bool) := e ∘ q
  have hf : Measurable f := by
    intro s _
    have eq : f ⁻¹' s = Subtype.val ⁻¹' (⋃ i ∈ e ⁻¹' s, U i) := by
      ext x
      simp only [mem_preimage, mem_iUnion]
      constructor
      · intro hx
        exact ⟨q x, hx, (mem_iUnion.mp x.prop).choose_spec⟩
      · rintro ⟨i, hi, hxi⟩
        change e (q x) ∈ s
        rw [hq x i hxi]
        exact hi
    rw [eq]
    exact measurable_subtype_coe (hm _)
  have hsurj : Function.Surjective q := by
    intro i
    exact ⟨⟨(hne i).choose, mem_iUnion.mpr ⟨i, (hne i).choose_spec⟩⟩, hq _ _ (hne i).choose_spec⟩
  have hfr : range f = range e := by
    exact hsurj.range_comp e
  have hn : ¬ (range f).Countable := by
    intro h
    let _ : Countable (range f) := h
    let a (i : ι) : range f := ⟨e i, hfr.symm ▸ mem_range_self i⟩
    exact hcount (Function.Injective.countable (f := a)
      (fun _ _ h' => he (congrArg Subtype.val h')))
  have ha : AnalyticSet (range f) := by
    rw [← image_univ]
    exact MeasurableSet.univ.analyticSet_image hf
  rw [AnalyticSet_def] at ha
  obtain ⟨p, hp, hpr⟩ := ha.resolve_left (fun h => hn (h ▸ countable_empty))
  obtain ⟨m, hmt, hmc⟩ := IsCompletelyMetrizableSpace.complete (X := ℕ → ℕ)
  have hsc : @SecondCountableTopology (ℕ → ℕ) m.toUniformSpace.toTopologicalSpace := by
    rw [hmt]
    infer_instance
  have hp' : @Continuous (ℕ → ℕ) (ℕ → Bool) m.toUniformSpace.toTopologicalSpace _ p := by
    rw [hmt]
    exact hp
  obtain ⟨j, hj, hjr⟩ := @mo450262_continuous_cantor _ _ m hmc hsc _ _ p hp' (by rwa [hpr])
  have hr (a : ℕ → Bool) : j a ∈ range e := by
    rw [← hfr, ← hpr]
    exact hjr (mem_range_self a)
  choose k hk using hr
  have hk' : Function.Injective k := fun a b h => hj ((hk a).symm.trans ((congrArg e h).trans (hk b)))
  obtain ⟨code, hcode⟩ := mo450262_borel_code X
  let F (s : Set (ℕ → Bool)) := code ⟨⋃ i ∈ k '' s, U i, hm _⟩
  apply Function.cantor_injective F
  intro s t h
  have hst := congrArg Subtype.val (hcode h)
  have aux (s t : Set (ℕ → Bool)) (h : (⋃ i ∈ k '' s, U i) = ⋃ i ∈ k '' t, U i) : s ⊆ t := by
    intro a ha
    have hm' : (hne (k a)).choose ∈ ⋃ i ∈ k '' t, U i := by
      rw [← h]
      exact mem_iUnion.mpr ⟨k a, mem_iUnion.mpr ⟨mem_image_of_mem k ha, (hne (k a)).choose_spec⟩⟩
    rcases mem_iUnion.mp hm' with ⟨i, hi⟩
    rcases mem_iUnion.mp hi with ⟨⟨b, hb, rfl⟩, hab⟩
    have hkb : k a = k b := by
      by_contra hneq
      exact Set.disjoint_left.mp (hd hneq) (hne (k a)).choose_spec hab
    simpa only [← hk' hkb] using hb
  exact Subset.antisymm (aux s t hst) (aux t s hst.symm)

private theorem mo450262_emetric {X Z : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [Uncountable X]
    [PseudoEMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] (g : X → Z) (hg : Measurable g) :
    SeparableSpace (range g) := by
  classical
  have cover (r : ENNReal) (hr : 0 < r) :
      ∃ A : Set (range g), A.Countable ∧ ∀ z : range g, ∃ a ∈ A, edist z a < r := by
    let S : Set (Set (range g)) := {A | A.Pairwise fun x y => r ≤ edist x y}
    have chain (c : Set (Set (range g))) (hc : c ⊆ S) (hch : IsChain (· ⊆ ·) c) (_ : c.Nonempty) :
        ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
      refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
      intro a ha b hb hab
      obtain ⟨A, hA, ha⟩ := mem_sUnion.mp ha
      obtain ⟨B, hB, hb⟩ := mem_sUnion.mp hb
      rcases hch.total hA hB with h | h
      · exact hc hB (h ha) hb hab
      · exact hc hA ha (h hb) hab
    obtain ⟨A, -, hA⟩ := zorn_subset_nonempty S chain ∅ (by simp [S])
    let U (a : A) := g ⁻¹' Metric.eball a.val.val (r / 2)
    have hne (a : A) : (U a).Nonempty := by
      obtain ⟨x, hx⟩ := a.val.prop
      exact ⟨x, by simp [U, hx, Metric.mem_eball, ENNReal.half_pos hr.ne']⟩
    have hd : Pairwise (fun a b : A => Disjoint (U a) (U b)) := by
      intro a b hab
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hx' : edist (g x) a.val.val < r / 2 := hx
      have hy' : edist (g x) b.val.val < r / 2 := hy
      have hdist : r ≤ edist a.val.val b.val.val :=
        hA.1 a.prop b.prop (fun h => hab (Subtype.ext h))
      have hadd := ENNReal.add_lt_add hx' hy'
      rw [ENNReal.add_halves] at hadd
      exact (not_lt_of_ge hdist) ((edist_triangle_left _ _ _).trans_lt hadd)
    have hm (s : Set A) : MeasurableSet (⋃ a ∈ s, U a) := by
      simp only [U, preimage_iUnion.symm]
      exact hg (isOpen_iUnion (fun a => isOpen_iUnion (fun _ : a ∈ s => Metric.isOpen_eball))).measurableSet
    refine ⟨A, mo450262_partition U hne hd hm, ?_⟩
    intro z
    by_contra hn
    push Not at hn
    have hz : z ∉ A := by
      intro hz
      simpa [hr.not_ge] using hn z hz
    have hzA : insert z A ∈ S := by
      intro a ha b hb hab
      rcases mem_insert_iff.mp ha with hae | haA
      · rcases mem_insert_iff.mp hb with hbe | hbA
        · exact (hab (hae.trans hbe.symm)).elim
        · rw [hae]
          exact hn b hbA
      · rcases mem_insert_iff.mp hb with hbe | hbA
        · rw [hbe, edist_comm a z]
          exact hn a haA
        · exact hA.1 haA hbA hab
    exact hz (hA.2 hzA (subset_insert z A) (mem_insert z A))
  have hseq (n : ℕ) : 0 < (2⁻¹ : ENNReal) ^ n :=
    bot_lt_iff_ne_bot.mpr (pow_ne_zero n (ENNReal.inv_ne_zero.mpr (by simp)))
  choose A hAc hA using fun n => cover _ (hseq n)
  refine ⟨⟨⋃ n, A n, countable_iUnion hAc, ?_⟩⟩
  intro z
  apply EMetric.mem_closure_iff.mpr
  intro r hr
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ENNReal) < 1)
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const hr).exists
  obtain ⟨a, ha, hza⟩ := hA n z
  exact ⟨a, mem_iUnion.mpr ⟨n, ha⟩, hza.trans hn⟩

private noncomputable abbrev mo450262_variation_emetric (Y : Type*) [MeasurableSpace Y] :
    PseudoEMetricSpace (ProbabilityMeasure Y) :=
  PseudoEMetricSpace.ofEDist variationDistance
    (by intro x; simp [variationDistance, SignedMeasure.totalVariation_zero])
    (by intro x y; rw [variationDistance, variationDistance, ← neg_sub, SignedMeasure.totalVariation_neg])
    (by
      intro x y z
      simp only [variationDistance, SignedMeasure.totalVariation_eq_variation]
      have h := VectorMeasure.variation_add_le
        (μ := x.toMeasure.toSignedMeasure - y.toMeasure.toSignedMeasure)
        (ν := y.toMeasure.toSignedMeasure - z.toMeasure.toSignedMeasure)
      have hu := Measure.le_iff'.mp h Set.univ
      rw [sub_add_sub_cancel, Measure.add_apply] at hu
      exact hu)

private theorem mo450262_variation_topology (Y : Type*) [MeasurableSpace Y] :
    (mo450262_variation_emetric Y).toUniformSpace.toTopologicalSpace = variationTopology Y := by
  let := mo450262_variation_emetric Y
  let : TopologicalSpace (ProbabilityMeasure Y) :=
    (mo450262_variation_emetric Y).toUniformSpace.toTopologicalSpace
  change (inferInstance : TopologicalSpace (ProbabilityMeasure Y)) = variationTopology Y
  apply le_antisymm
  · apply le_generateFrom
    rintro U ⟨x, r, hr, rfl⟩
    change IsOpen {y | edist x y < (r : ENNReal)}
    convert Metric.isOpen_eball (x := x) (ε := (r : ENNReal)) using 1
    ext y
    change edist x y < (r : ENNReal) ↔ edist y x < (r : ENNReal)
    rw [edist_comm x y]
  · intro U hU
    have hex (x : ProbabilityMeasure Y) (hx : x ∈ U) :
        ∃ r : NNReal, 0 < r ∧ {y | variationDistance x y < (r : ENNReal)} ⊆ U := by
      obtain ⟨r, hr, hsub⟩ := EMetric.mem_nhds_iff.mp (hU.mem_nhds hx)
      obtain ⟨s, hs, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
      refine ⟨s, by exact_mod_cast hs, fun y hy => hsub ?_⟩
      change edist y x < r
      rw [edist_comm y x]
      exact hy.trans hsr
    choose r hr hsub using hex
    have heq : U = ⋃ x : U, {y | variationDistance x.val y < (r x x.prop : ENNReal)} := by
      ext x
      refine ⟨fun hx => mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩, ?_⟩
      · change variationDistance x x < _
        simpa [variationDistance, SignedMeasure.totalVariation_zero] using
          (show (0 : ENNReal) < (r x hx : ENNReal) by exact_mod_cast hr x hx)
      · intro hx
        obtain ⟨a, ha⟩ := mem_iUnion.mp hx
        exact hsub a a.prop ha
    rw [heq]
    let : TopologicalSpace (ProbabilityMeasure Y) := variationTopology Y
    exact isOpen_iUnion (fun x => isOpen_generateFrom_of_mem ⟨x, r x x.prop, hr x x.prop, rfl⟩)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_450262.main := by
  intro X Y tx px ty py hX hY
  let : MeasurableSpace Y := borel Y
  intro g hg
  let m := mo450262_variation_emetric Y
  let t := m.toUniformSpace.toTopologicalSpace
  have ht : t = variationTopology Y := mo450262_variation_topology Y
  have hgm : @Measurable X (ProbabilityMeasure Y) (borel X) (@borel (ProbabilityMeasure Y) t) g := by
    rw [ht]
    exact hg
  let mX : MeasurableSpace X := borel X
  let mZ : MeasurableSpace (ProbabilityMeasure Y) := @borel (ProbabilityMeasure Y) t
  have hsep := @mo450262_emetric X (ProbabilityMeasure Y) tx px mX ⟨rfl⟩ hX
    m mZ ⟨rfl⟩ g hgm
  change @SeparableSpace (range g) (induced Subtype.val (variationTopology Y))
  rw [← ht]
  exact hsep

