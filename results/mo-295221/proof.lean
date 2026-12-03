import OMAStatements.S_mo_295221

open scoped Manifold ContDiff
open Set Filter Topology

namespace OMA.Mo295221

universe u

abbrev P := Fin 2 → ℂ
abbrev S := OnePoint ℂ
abbrev Q := ℂ × S × S

noncomputable def infinityChart (w : ℂ) : S := by
  classical
  exact if w = 0 then OnePoint.infty else OnePoint.some w⁻¹

def finiteCoord (w : S) : ℂ := w.elim 0 id
noncomputable def inverseCoord (w : S) : ℂ := w.elim 0 Inv.inv

@[simp] lemma finiteCoord_some (w : ℂ) : finiteCoord (OnePoint.some w) = w := rfl
@[simp] lemma inverseCoord_some (w : ℂ) : inverseCoord (OnePoint.some w) = w⁻¹ := rfl
@[simp] lemma inverseCoord_infty : inverseCoord OnePoint.infty = 0 := rfl

@[simp] lemma infinityChart_zero : infinityChart 0 = OnePoint.infty := by
  simp [infinityChart]

lemma infinityChart_ne {w : ℂ} (h : w ≠ 0) :
    infinityChart w = OnePoint.some w⁻¹ := by simp [infinityChart, h]

@[simp] lemma inverseCoord_chart (w : ℂ) : inverseCoord (infinityChart w) = w := by
  by_cases h : w = 0
  · simp [h]
  · simp [infinityChart_ne h]

lemma infinityChart_ne_zero (w : ℂ) : infinityChart w ≠ OnePoint.some 0 := by
  by_cases h : w = 0
  · subst w
    rw [infinityChart_zero]
    exact (OnePoint.coe_ne_infty (0 : ℂ)).symm
  · simp [infinityChart_ne h, h]

lemma inverseCoord_cont {w : S} (h : w ≠ OnePoint.some 0) :
    ContinuousAt inverseCoord w := by
  induction w using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', inverseCoord_infty, coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  | coe x =>
    apply OnePoint.continuousAt_coe.mpr
    exact continuousAt_inv₀ (fun hx => h (congrArg OnePoint.some hx))

lemma infinityChart_cont : Continuous infinityChart := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst w
    rw [continuousAt_iff_punctured_nhds, infinityChart_zero]
    have ht : Tendsto (OnePoint.some : ℂ → S) (Bornology.cobounded ℂ) (𝓝 OnePoint.infty) := by
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact,
        ← OnePoint.comap_coe_nhds_infty]
      exact (tendsto_comap_iff (f := (id : ℂ → ℂ)) (g := OnePoint.some)).mp tendsto_id
    apply (ht.comp tendsto_inv₀_nhdsNE_zero).congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ)) (s := ({0} : Set ℂ)ᶜ)] with t ht
    exact (infinityChart_ne (by simpa using ht)).symm
  · have hh : ContinuousAt (fun t : ℂ => OnePoint.some t⁻¹) w :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hw)
    apply hh.congr
    filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds hw] with t ht
    exact (infinityChart_ne ht).symm

-- The end charts add the two points at infinity of each nonzero fiber.
def middle (p : P) : Q := (p 0 * p 1, OnePoint.some (p 0), OnePoint.some (p 1))
noncomputable def leftEnd (p : P) : Q :=
  (p 0, infinityChart (p 1), OnePoint.some (p 0 * p 1))
noncomputable def rightEnd (p : P) : Q :=
  (p 0, OnePoint.some (p 0 * p 1), infinityChart (p 1))

def Surface := ULift.{u} {p : Q // p ∈ range middle ∪ range leftEnd ∪ range rightEnd}

instance : TopologicalSpace Surface := inferInstanceAs (TopologicalSpace (ULift _))
instance : T2Space Surface := inferInstanceAs (T2Space (ULift _))

def coord (p : Surface) : Q := p.down.val

lemma surface_ext {p q : Surface} (h : coord p = coord q) : p = q :=
  ULift.ext p q (Subtype.ext h)

lemma continuous_coord : Continuous (coord : Surface → Q) :=
  continuous_subtype_val.comp continuous_uliftDown

def m (p : P) : Surface := ⟨⟨middle p, Or.inl (Or.inl ⟨p, rfl⟩)⟩⟩
noncomputable def l (p : P) : Surface := ⟨⟨leftEnd p, Or.inl (Or.inr ⟨p, rfl⟩)⟩⟩
noncomputable def r (p : P) : Surface := ⟨⟨rightEnd p, Or.inr ⟨p, rfl⟩⟩⟩

lemma surface_cases (p : Surface) : (∃ q, m q = p) ∨ (∃ q, l q = p) ∨ (∃ q, r q = p) := by
  rcases p.down.property with (⟨q, hq⟩ | ⟨q, hq⟩) | ⟨q, hq⟩
  · exact Or.inl ⟨q, surface_ext hq⟩
  · exact Or.inr (Or.inl ⟨q, surface_ext hq⟩)
  · exact Or.inr (Or.inr ⟨q, surface_ext hq⟩)

lemma vector_eq (p : P) : ![p 0, p 1] = p := by
  funext i
  fin_cases i <;> rfl

lemma lm (p : P) (h : p 1 ≠ 0) : l p = m ![(p 1)⁻¹, p 0 * p 1] := by
  apply surface_ext
  change leftEnd p = middle ![(p 1)⁻¹, p 0 * p 1]
  simp [leftEnd, middle, infinityChart_ne h]
  field_simp

lemma rm (p : P) (h : p 1 ≠ 0) : r p = m ![p 0 * p 1, (p 1)⁻¹] := by
  apply surface_ext
  change rightEnd p = middle ![p 0 * p 1, (p 1)⁻¹]
  simp [rightEnd, middle, infinityChart_ne h]
  field_simp

lemma ml (p : P) (h : p 0 ≠ 0) : m p = l ![p 0 * p 1, (p 0)⁻¹] := by
  rw [lm _ (by simpa)]
  simp [mul_comm, h, vector_eq]

lemma mr (p : P) (h : p 1 ≠ 0) : m p = r ![p 0 * p 1, (p 1)⁻¹] := by
  rw [rm _ (by simpa)]
  simp [h, vector_eq]

lemma range_m : range m = {p : Surface | (coord p).2.1 ≠ OnePoint.infty ∧
    (coord p).2.2 ≠ OnePoint.infty} := by
  ext p
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _⟩
  · intro hp
    rcases surface_cases p with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨q, rfl⟩
    · have hq : q 1 ≠ 0 := by
        intro h
        exact hp.1 (by simp [l, leftEnd, coord, h])
      exact ⟨_, (lm q hq).symm⟩
    · have hq : q 1 ≠ 0 := by
        intro h
        exact hp.2 (by simp [r, rightEnd, coord, h])
      exact ⟨_, (rm q hq).symm⟩

lemma range_l : range l = {p : Surface | (coord p).2.1 ≠ OnePoint.some 0} := by
  ext p
  constructor
  · rintro ⟨p, rfl⟩
    exact infinityChart_ne_zero _
  · intro hp
    rcases surface_cases p with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · change OnePoint.some (q 0) ≠ OnePoint.some 0 at hp
      exact ⟨_, (ml q (fun h => hp (congrArg OnePoint.some h))).symm⟩
    · exact ⟨q, rfl⟩
    · change OnePoint.some (q 0 * q 1) ≠ OnePoint.some 0 at hp
      have hq : q 0 * q 1 ≠ 0 := fun h => hp (congrArg OnePoint.some h)
      rw [rm q (right_ne_zero_of_mul hq)]
      exact ⟨_, (ml _ (by simpa using hq)).symm⟩

lemma range_r : range r = {p : Surface | (coord p).2.2 ≠ OnePoint.some 0} := by
  ext p
  constructor
  · rintro ⟨p, rfl⟩
    exact infinityChart_ne_zero _
  · intro hp
    rcases surface_cases p with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · change OnePoint.some (q 1) ≠ OnePoint.some 0 at hp
      exact ⟨_, (mr q (fun h => hp (congrArg OnePoint.some h))).symm⟩
    · change OnePoint.some (q 0 * q 1) ≠ OnePoint.some 0 at hp
      have hq : q 0 * q 1 ≠ 0 := fun h => hp (congrArg OnePoint.some h)
      rw [lm q (right_ne_zero_of_mul hq)]
      exact ⟨_, (mr _ (by simpa using hq)).symm⟩
    · exact ⟨q, rfl⟩

lemma continuous_m : Continuous m := by
  apply continuous_uliftUp.comp
  apply Continuous.subtype_mk
  exact ((continuous_apply 0).mul (continuous_apply 1)).prodMk
    ((OnePoint.continuous_coe.comp (continuous_apply 0)).prodMk
      (OnePoint.continuous_coe.comp (continuous_apply 1)))

lemma continuous_l : Continuous l := by
  apply continuous_uliftUp.comp
  apply Continuous.subtype_mk
  exact (continuous_apply 0).prodMk ((infinityChart_cont.comp (continuous_apply 1)).prodMk
    (OnePoint.continuous_coe.comp ((continuous_apply 0).mul (continuous_apply 1))))

lemma continuous_r : Continuous r := by
  apply continuous_uliftUp.comp
  apply Continuous.subtype_mk
  exact (continuous_apply 0).prodMk
    ((OnePoint.continuous_coe.comp ((continuous_apply 0).mul (continuous_apply 1))).prodMk
      (infinityChart_cont.comp (continuous_apply 1)))

noncomputable def chartOf (f : P → Surface) (g : Surface → P) (h : Function.LeftInverse g f)
    (ho : IsOpen (range f)) (hf : Continuous f) (hg : ContinuousOn g (range f)) :
    OpenPartialHomeomorph Surface P where
  toPartialEquiv :=
    { toFun := g
      invFun := f
      source := range f
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun p _ => ⟨p, rfl⟩
      left_inv' := by rintro _ ⟨p, rfl⟩; rw [h p]
      right_inv' := fun p _ => h p }
  open_source := ho
  open_target := isOpen_univ
  continuousOn_toFun := hg
  continuousOn_invFun := hf.continuousOn

lemma continuousAt_vec {f g : Surface → ℂ} {p : Surface}
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) :
    ContinuousAt (fun x => ![f x, g x]) p := by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg

lemma continuousAt_finite {w : S} (h : w ≠ OnePoint.infty) : ContinuousAt finiteCoord w := by
  induction w using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe a => exact OnePoint.continuousAt_coe.mpr continuousAt_id

noncomputable def middleChart : OpenPartialHomeomorph Surface P :=
  chartOf m (fun p => ![finiteCoord (coord p).2.1, finiteCoord (coord p).2.2])
    (fun p => vector_eq p)
    (by
      rw [range_m]
      exact (isOpen_ne_fun continuous_coord.snd.fst continuous_const).inter
        (isOpen_ne_fun continuous_coord.snd.snd continuous_const))
    continuous_m (by
      intro p hp
      rw [range_m] at hp
      exact (continuousAt_vec
        ((continuousAt_finite hp.1).comp (f := fun x : Surface => (coord x).2.1)
          continuous_coord.snd.fst.continuousAt)
        ((continuousAt_finite hp.2).comp (f := fun x : Surface => (coord x).2.2)
          continuous_coord.snd.snd.continuousAt)).continuousWithinAt)

noncomputable def leftChart : OpenPartialHomeomorph Surface P :=
  chartOf l (fun p => ![(coord p).1, inverseCoord (coord p).2.1])
    (fun p => by simp [l, leftEnd, coord, vector_eq])
    (by rw [range_l]; exact isOpen_ne_fun (continuous_coord.snd.fst) continuous_const)
    continuous_l (by
      intro p hp
      rw [range_l] at hp
      exact (continuousAt_vec continuous_coord.fst.continuousAt
        ((inverseCoord_cont hp).comp (f := fun x : Surface => (coord x).2.1)
          continuous_coord.snd.fst.continuousAt)).continuousWithinAt)

noncomputable def rightChart : OpenPartialHomeomorph Surface P :=
  chartOf r (fun p => ![(coord p).1, inverseCoord (coord p).2.2])
    (fun p => by simp [r, rightEnd, coord, vector_eq])
    (by rw [range_r]; exact isOpen_ne_fun (continuous_coord.snd.snd) continuous_const)
    continuous_r (by
      intro p hp
      rw [range_r] at hp
      exact (continuousAt_vec continuous_coord.fst.continuousAt
        ((inverseCoord_cont hp).comp (f := fun x : Surface => (coord x).2.2)
          continuous_coord.snd.snd.continuousAt)).continuousWithinAt)

noncomputable def selectedChart (p : Surface) : OpenPartialHomeomorph Surface P := by
  classical
  exact if p ∈ range m then middleChart else if p ∈ range l then leftChart else rightChart

noncomputable instance : ChartedSpace P Surface where
  atlas := {middleChart, leftChart, rightChart}
  chartAt := selectedChart
  mem_chart_source p := by
    classical
    unfold selectedChart
    split_ifs with hm hl
    · change p ∈ range m
      exact hm
    · change p ∈ range l
      exact hl
    · change p ∈ range r
      rcases surface_cases p with h | h | h
      · exact (hm h).elim
      · exact (hl h).elim
      · exact h
  chart_mem_atlas p := by
    classical
    unfold selectedChart
    split_ifs <;> simp

lemma coordinate_pair_on {s : Set P} {f g : P → ℂ}
    (hf : ContDiffOn ℂ ω f s) (hg : ContDiffOn ℂ ω g s) :
    ContDiffOn ℂ ω (fun p => ![f p, g p]) s := by
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg

lemma trans_analytic {e e' : OpenPartialHomeomorph Surface.{u} P}
    (he : e ∈ atlas P Surface.{u}) (he' : e' ∈ atlas P Surface.{u}) :
    ContDiffOn ℂ ω (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  change e ∈ ({middleChart.{u}, leftChart.{u}, rightChart.{u}} : Set _) at he
  change e' ∈ ({middleChart.{u}, leftChart.{u}, rightChart.{u}} : Set _) at he'
  simp only [mem_insert_iff, mem_singleton_iff] at he he'
  have h₀ : ContDiff ℂ ω (fun p : P => p 0) := contDiff_apply ℂ ℂ 0
  have h₁ : ContDiff ℂ ω (fun p : P => p 1) := contDiff_apply ℂ ℂ 1
  have hp := h₀.mul h₁
  rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl
  · exact contDiff_id.contDiffOn.congr fun q _ => middleChart.{u}.right_inv (x := q) trivial
  · have hn : ∀ q ∈ (middleChart.{u}.symm ≫ₕ leftChart.{u}).source, q 0 ≠ 0 := by
      intro q hq
      have hh : m.{u} q ∈ range l.{u} := hq.2
      rw [range_l.{u}] at hh
      change OnePoint.some (q 0) ≠ OnePoint.some 0 at hh
      exact fun h => hh (congrArg OnePoint.some h)
    exact (coordinate_pair_on hp.contDiffOn (h₀.contDiffOn.inv hn)).congr (by
      intro q _
      rfl)
  · have hn : ∀ q ∈ (middleChart.{u}.symm ≫ₕ rightChart.{u}).source, q 1 ≠ 0 := by
      intro q hq
      have hh : m.{u} q ∈ range r.{u} := hq.2
      rw [range_r.{u}] at hh
      change OnePoint.some (q 1) ≠ OnePoint.some 0 at hh
      exact fun h => hh (congrArg OnePoint.some h)
    exact (coordinate_pair_on hp.contDiffOn (h₁.contDiffOn.inv hn)).congr (by
      intro q _
      rfl)
  · have hn : ∀ q ∈ (leftChart.{u}.symm ≫ₕ middleChart.{u}).source, q 1 ≠ 0 := by
      intro q hq hz
      have hh : l.{u} q ∈ range m.{u} := hq.2
      rw [range_m.{u}] at hh
      have hfinite : infinityChart (q 1) ≠ OnePoint.infty := hh.1
      exact hfinite ((congrArg infinityChart hz).trans infinityChart_zero)
    refine (coordinate_pair_on (h₁.contDiffOn.inv hn) hp.contDiffOn).congr ?_
    intro q hq
    change ![finiteCoord (infinityChart (q 1)), q 0 * q 1] = _
    rw [infinityChart_ne (hn q hq), finiteCoord_some]
    rfl
  · exact contDiff_id.contDiffOn.congr fun q _ => leftChart.{u}.right_inv (x := q) trivial
  · have hn : ∀ q ∈ (leftChart.{u}.symm ≫ₕ rightChart.{u}).source, q 0 * q 1 ≠ 0 := by
      intro q hq
      have hh : l.{u} q ∈ range r.{u} := hq.2
      rw [range_r.{u}] at hh
      change OnePoint.some (q 0 * q 1) ≠ OnePoint.some 0 at hh
      exact fun h => hh (congrArg OnePoint.some h)
    exact (coordinate_pair_on h₀.contDiffOn (hp.contDiffOn.inv hn)).congr (by
      intro q _
      rfl)
  · have hn : ∀ q ∈ (rightChart.{u}.symm ≫ₕ middleChart.{u}).source, q 1 ≠ 0 := by
      intro q hq hz
      have hh : r.{u} q ∈ range m.{u} := hq.2
      rw [range_m.{u}] at hh
      have hfinite : infinityChart (q 1) ≠ OnePoint.infty := hh.2
      exact hfinite ((congrArg infinityChart hz).trans infinityChart_zero)
    refine (coordinate_pair_on hp.contDiffOn (h₁.contDiffOn.inv hn)).congr ?_
    intro q hq
    change ![q 0 * q 1, finiteCoord (infinityChart (q 1))] = _
    rw [infinityChart_ne (hn q hq), finiteCoord_some]
    rfl
  · have hn : ∀ q ∈ (rightChart.{u}.symm ≫ₕ leftChart.{u}).source, q 0 * q 1 ≠ 0 := by
      intro q hq
      have hh : r.{u} q ∈ range l.{u} := hq.2
      rw [range_l.{u}] at hh
      change OnePoint.some (q 0 * q 1) ≠ OnePoint.some 0 at hh
      exact fun h => hh (congrArg OnePoint.some h)
    exact (coordinate_pair_on h₀.contDiffOn (hp.contDiffOn.inv hn)).congr (by
      intro q _
      rfl)
  · exact contDiff_id.contDiffOn.congr fun q _ => rightChart.{u}.right_inv (x := q) trivial

lemma analytic_inverse_transition {e e' : OpenPartialHomeomorph Surface P}
    (he : e ∈ atlas P Surface) (he' : e' ∈ atlas P Surface) :
    ContDiffOn ℂ ω (↑(e.symm ≫ₕ e').symm) (e.symm ≫ₕ e').target := by
  have hsymm := OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm e.symm e'
  change (e.symm ≫ₕ e').symm = e'.symm ≫ₕ e at hsymm
  exact Eq.mpr
    (congrArg (fun t : OpenPartialHomeomorph P P => ContDiffOn ℂ ω (↑t) t.source) hsymm)
    (trans_analytic he' he)

instance : IsManifold 𝓘(ℂ, P) ω Surface where
  compatible := by
    intro e e' he he'
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · simpa [contDiffPregroupoid] using trans_analytic he he'
    · simpa [contDiffPregroupoid] using analytic_inverse_transition he he'

lemma chart_image_open (e : OpenPartialHomeomorph Surface P) (h : e.target = univ) :
    IsOpenMap e.symm := by
  intro s hs
  apply e.symm.isOpen_image_of_subset_source hs
  rw [OpenPartialHomeomorph.symm_source, h]
  exact subset_univ _

instance : SecondCountableTopology Surface := by
  let B := TopologicalSpace.countableBasis P
  let bm := (fun s => m '' s) '' B
  let bl := (fun s => l '' s) '' B
  let br := (fun s => r '' s) '' B
  have hb : TopologicalSpace.IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis P
  have hc : B.Countable := TopologicalSpace.countable_countableBasis P
  have hm : IsOpenMap (m : P → Surface) := chart_image_open middleChart rfl
  have hl : IsOpenMap (l : P → Surface) := chart_image_open leftChart rfl
  have hr : IsOpenMap (r : P → Surface) := chart_image_open rightChart rfl
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (s := bm ∪ bl ∪ br) ?_ ?_).secondCountableTopology
    ((hc.image _ |>.union (hc.image _)).union (hc.image _))
  · rintro _ ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact hm _ (hb.isOpen hs)
    · exact hl _ (hb.isOpen hs)
    · exact hr _ (hb.isOpen hs)
  · intro p s hp hs
    have H (f : P → Surface) (hf : Continuous f) (q : P) (hq : f q = p) :
        ∃ t ∈ B, p ∈ f '' t ∧ f '' t ⊆ s := by
      have hq' : q ∈ f ⁻¹' s := by
        change f q ∈ s
        rwa [hq]
      obtain ⟨t, ht, hqt, hts⟩ := hb.exists_subset_of_mem_open hq' (hs.preimage hf)
      exact ⟨t, ht, ⟨q, hqt, hq⟩, image_subset_iff.mpr hts⟩
    rcases surface_cases p with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
    · obtain ⟨t, ht, hpt, hts⟩ := H m continuous_m q hq
      exact ⟨_, Or.inl (Or.inl ⟨t, ht, rfl⟩), hpt, hts⟩
    · obtain ⟨t, ht, hpt, hts⟩ := H l continuous_l q hq
      exact ⟨_, Or.inl (Or.inr ⟨t, ht, rfl⟩), hpt, hts⟩
    · obtain ⟨t, ht, hpt, hts⟩ := H r continuous_r q hq
      exact ⟨_, Or.inr ⟨t, ht, rfl⟩, hpt, hts⟩

lemma surface_connected : IsConnected (univ : Set Surface) := by
  have hcover : range m ∪ range l ∪ range r = (univ : Set Surface) := by
    apply eq_univ_of_forall
    intro p
    rcases surface_cases p with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [← hcover]
  have hm := isConnected_univ.image m continuous_m.continuousOn
  have hl := isConnected_univ.image l continuous_l.continuousOn
  have hr := isConnected_univ.image r continuous_r.continuousOn
  rw [image_univ] at hm hl hr
  have hml : (range m ∩ range l).Nonempty :=
    ⟨m ![1, 1], ⟨_, rfl⟩, ⟨_, (ml ![1, 1] (by simp)).symm⟩⟩
  have hmr : ((range m ∪ range l) ∩ range r).Nonempty :=
    ⟨m ![1, 1], Or.inl ⟨_, rfl⟩, ⟨_, (mr ![1, 1] (by simp)).symm⟩⟩
  exact (hm.union hml hl).union hmr hr

noncomputable abbrev I := 𝓘(ℂ, P)
noncomputable abbrev J := 𝓘(ℂ, ℂ)

def projection (p : Surface) : ℂ := (coord p).1

lemma middle_mem : middleChart ∈ atlas P Surface := by
  change middleChart ∈ ({middleChart, leftChart, rightChart} : Set _)
  simp

lemma left_mem : leftChart ∈ atlas P Surface := by
  change leftChart ∈ ({middleChart, leftChart, rightChart} : Set _)
  simp

lemma right_mem : rightChart ∈ atlas P Surface := by
  change rightChart ∈ ({middleChart, leftChart, rightChart} : Set _)
  simp

lemma analytic_chart_inv {e : OpenPartialHomeomorph Surface P}
    (he : e ∈ atlas P Surface) (ht : e.target = univ) :
    ContMDiff I I ω e.symm := by
  rw [← contMDiffOn_univ, ← ht]
  exact contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)

lemma analytic_l : ContMDiff I I ω l := analytic_chart_inv left_mem rfl

lemma analytic_projection : ContMDiff I J ω projection := by
  have H (e : OpenPartialHomeomorph Surface P) (he : e ∈ atlas P Surface)
      (hd : ContDiff ℂ ω (projection ∘ e.symm)) :
      ContMDiffOn I J ω projection e.source := by
    refine ((hd.contMDiff.contMDiffOn (s := univ)).comp
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he))
      (by intro x _; trivial)).congr ?_
    intro x hx
    change projection x = projection (e.symm (e x))
    rw [e.left_inv hx]
  have h₀ : ContDiff ℂ ω (fun p : P => p 0) := contDiff_apply ℂ ℂ 0
  have h₁ : ContDiff ℂ ω (fun p : P => p 1) := contDiff_apply ℂ ℂ 1
  intro p
  rcases surface_cases p with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact (H middleChart middle_mem (h₀.mul h₁)).contMDiffAt
      (middleChart.open_source.mem_nhds ⟨q, rfl⟩)
  · exact (H leftChart left_mem h₀).contMDiffAt
      (leftChart.open_source.mem_nhds ⟨q, rfl⟩)
  · exact (H rightChart right_mem h₀).contMDiffAt
      (rightChart.open_source.mem_nhds ⟨q, rfl⟩)

lemma analytic_pair {a b : ℂ → ℂ} (ha : ContDiff ℂ ω a) (hb : ContDiff ℂ ω b) :
    ContDiff ℂ ω (fun z => ![a z, b z]) := by
  rw [← contDiffOn_univ]
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact ha.contDiffOn
  · exact hb.contDiffOn

lemma lr (p : P) (h : p 0 * p 1 ≠ 0) :
    l p = r ![p 0, (p 0 * p 1)⁻¹] := by
  apply surface_ext
  change (p 0, infinityChart (p 1), OnePoint.some (p 0 * p 1)) =
    (p 0, OnePoint.some (p 0 * (p 0 * p 1)⁻¹), infinityChart (p 0 * p 1)⁻¹)
  have hi : infinityChart (p 0 * p 1)⁻¹ = OnePoint.some (p 0 * p 1) := by
    rw [infinityChart_ne (inv_ne_zero h), inv_inv]
  have hmid : (p 1)⁻¹ = p 0 * (p 0 * p 1)⁻¹ := by
    field_simp [left_ne_zero_of_mul h, right_ne_zero_of_mul h]
  rw [infinityChart_ne (right_ne_zero_of_mul h), hi, hmid]

noncomputable def compactFiber (z : ℂ) : S → Surface :=
  fun p => p.elim (r ![z, 0]) (fun w => l ![z, w])

lemma continuous_compactFiber {z : ℂ} (hz : z ≠ 0) :
    Continuous (compactFiber z : S → Surface) := by
  apply (OnePoint.continuous_iff _).mpr
  constructor
  · change Tendsto (fun w : ℂ => l ![z, w]) (coclosedCompact ℂ) (𝓝 (r ![z, 0]))
    have hlim0 : Tendsto (fun w : ℂ => (z * w)⁻¹) (coclosedCompact ℂ) (𝓝 0) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      simpa [mul_inv, mul_comm] using (tendsto_inv₀_cobounded (α := ℂ)).const_mul z⁻¹
    have hlim : Tendsto (fun w : ℂ => ![z, (z * w)⁻¹]) (coclosedCompact ℂ) (𝓝 ![z, 0]) := by
      apply tendsto_pi_nhds.mpr
      intro i
      fin_cases i
      · exact tendsto_const_nhds
      · exact hlim0
    have hne : ∀ᶠ w : ℂ in coclosedCompact ℂ, w ≠ 0 := by
      rw [coclosedCompact_eq_cocompact]
      exact isCompact_singleton.compl_mem_cocompact
    apply (continuous_r.continuousAt.tendsto.comp hlim).congr'
    filter_upwards [hne] with w hw
    exact (lr ![z, w] (by simpa using mul_ne_zero hz hw)).symm
  · exact continuous_l.comp ((analytic_pair contDiff_const contDiff_id).continuous)

lemma eq_of_agree_on_dense {A : Type*} [TopologicalSpace A] {s : Set A}
    {f g : A → ℂ} (hs : Dense s) (hf : Continuous f) (hg : Continuous g)
    (he : EqOn f g s) (x : A) : f x = g x :=
  he.closure hf hg (hs x)

-- Liouville applies because the entire restriction extends continuously to the compact fiber.
lemma restrict_fiber {f : Surface → ℂ} (hf : ContMDiff I J ω f)
    {z : ℂ} (hz : z ≠ 0) :
    ∀ w : S, f (compactFiber z w) = f (l ![z, 0]) := by
  have hc := hf.continuous.comp (continuous_compactFiber hz)
  have han : ContDiff ℂ ω (fun w => f (l ![z, w])) := by
    exact contMDiff_iff_contDiff.mp ((hf.comp analytic_l).comp
      (analytic_pair contDiff_const contDiff_id).contMDiff)
  have hb : Bornology.IsBounded (range fun w : ℂ => f (l ![z, w])) :=
    (isCompact_range hc).isBounded.subset (by
      rintro _ ⟨w, rfl⟩
      exact ⟨OnePoint.some w, rfl⟩)
  apply eq_of_agree_on_dense OnePoint.denseRange_coe hc continuous_const
  rintro _ ⟨w, rfl⟩
  exact (han.differentiable (by simp)).apply_eq_apply_of_bounded hb w 0

noncomputable def restrictBase (f : Surface → ℂ) : ℂ → ℂ := fun z => f (l ![z, 0])

lemma analytic_restrictBase {f : Surface → ℂ} (hf : ContMDiff I J ω f) :
    ContDiff ℂ ω (restrictBase f) :=
  contMDiff_iff_contDiff.mp ((hf.comp analytic_l).comp
    (analytic_pair contDiff_id contDiff_const).contMDiff)

lemma fiber_constancy {f : Surface → ℂ} (hf : ContMDiff I J ω f) (p : Surface) :
    f p = restrictBase f (projection p) := by
  have hl (z w : ℂ) : f (l ![z, w]) = restrictBase f z := by
    refine eq_of_agree_on_dense (dense_compl_singleton (0 : ℂ))
      (hf.continuous.comp (continuous_l.comp (analytic_pair contDiff_id contDiff_const).continuous))
      (analytic_restrictBase hf).continuous ?_ z
    intro t ht
    exact restrict_fiber hf (by simpa using ht) (OnePoint.some w)
  have hr₀ (z w : ℂ) (hz : z ≠ 0) : f (r ![z, w]) = restrictBase f z := by
    by_cases hw : w = 0
    · subst w
      exact restrict_fiber hf hz OnePoint.infty
    · have hq : r ![z, w] ∈ range l := by
        rw [range_l]
        change OnePoint.some (z * w) ≠ OnePoint.some 0
        simpa using mul_ne_zero hz hw
      obtain ⟨q, hq⟩ := hq
      have hqz : q 0 = z := congrArg projection hq
      calc
        f (r ![z, w]) = f (l ![q 0, q 1]) := by rw [vector_eq, hq]
        _ = restrictBase f z := by rw [hl, hqz]
  have hr (z w : ℂ) : f (r ![z, w]) = restrictBase f z := by
    refine eq_of_agree_on_dense (dense_compl_singleton (0 : ℂ))
      (hf.continuous.comp (continuous_r.comp (analytic_pair contDiff_id contDiff_const).continuous))
      (analytic_restrictBase hf).continuous ?_ z
    intro t ht
    exact hr₀ t w (by simpa using ht)
  have hm (x y : ℂ) : f (m ![x, y]) = restrictBase f (x * y) := by
    refine eq_of_agree_on_dense (dense_compl_singleton (0 : ℂ))
      (hf.continuous.comp (continuous_m.comp (analytic_pair contDiff_id contDiff_const).continuous))
      ((analytic_restrictBase hf).continuous.comp (continuous_id.mul continuous_const)) ?_ x
    intro t ht
    change f (m ![t, y]) = restrictBase f (t * y)
    rw [ml ![t, y] (by simpa using ht)]
    exact hl _ _
  rcases surface_cases p with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · change f (m q) = restrictBase f (q 0 * q 1)
    simpa only [vector_eq] using hm (q 0) (q 1)
  · change f (l q) = restrictBase f (q 0)
    simpa only [vector_eq] using hl (q 0) (q 1)
  · change f (r q) = restrictBase f (q 0)
    simpa only [vector_eq] using hr (q 0) (q 1)

abbrev whole : TopologicalSpace.Opens Surface := ⊤

def intoWhole (p : Surface) : (whole : TopologicalSpace.Opens Surface) := ⟨p, trivial⟩

lemma target_chart (p : Surface) : (chartAt P p).target = univ := by
  change (selectedChart p).target = univ
  classical
  unfold selectedChart
  split_ifs <;> rfl

lemma analytic_intoWhole : ContMDiff I I ω intoWhole := by
  intro p
  apply contMDiffAt_iff.mpr
  refine ⟨(continuous_id.subtype_mk (fun _ => trivial)).continuousAt, ?_⟩
  have h : (↑(extChartAt I (intoWhole p)) ∘ intoWhole ∘ ↑(extChartAt I p).symm) =
      (id : P → P) := by
    funext q
    change (chartAt P p) ((chartAt P p).symm q) = q
    apply OpenPartialHomeomorph.right_inv
    rw [target_chart]
    exact mem_univ _
  rw [h]
  exact contDiff_id.contDiffWithinAt

abbrev A := OMA.S_mo_295221.HolomorphicFunctions 2 whole

noncomputable def onBase (f : A) : ℂ → ℂ := restrictBase (f ∘ intoWhole)

lemma analytic_onBase (f : A) : ContDiff ℂ ω (onBase f) :=
  analytic_restrictBase (f.contMDiff.comp analytic_intoWhole)

lemma eval_onBase (f : A) (p : (whole : TopologicalSpace.Opens Surface)) :
    f p = onBase f (projection p.val) :=
  fiber_constancy (f.contMDiff.comp analytic_intoWhole) p.val

lemma analytic_deriv_onBase (f : A) : ContDiff ℂ ω (deriv (onBase f)) := by
  rw [contDiff_omega_iff_analyticOnNhd]
  intro z hz
  exact ((contDiff_omega_iff_analyticOnNhd.mp (analytic_onBase f)) z hz).deriv

noncomputable def baseFunction : A :=
  ⟨projection ∘ Subtype.val, analytic_projection.comp contMDiff_subtype_val⟩

noncomputable def derivationFun (f : A) : A :=
  ⟨deriv (onBase f) ∘ baseFunction, (analytic_deriv_onBase f).contMDiff.comp baseFunction.contMDiff⟩

noncomputable def baseDerivation : Derivation ℂ A A where
  toLinearMap :=
    { toFun := derivationFun
      map_add' := by
        intro f g
        apply ContMDiffMap.ext
        intro p
        change deriv (onBase f + onBase g) (projection p.val) =
          deriv (onBase f) (projection p.val) + deriv (onBase g) (projection p.val)
        exact deriv_add ((analytic_onBase f).differentiable (by simp)).differentiableAt
          ((analytic_onBase g).differentiable (by simp)).differentiableAt
      map_smul' := by
        intro a f
        apply ContMDiffMap.ext
        intro p
        change deriv (fun z => a * onBase f z) (projection p.val) =
          a * deriv (onBase f) (projection p.val)
        exact deriv_const_mul a ((analytic_onBase f).differentiable (by simp)).differentiableAt }
  map_one_eq_zero' := by
    apply ContMDiffMap.ext
    intro p
    change deriv (fun _ : ℂ => (1 : ℂ)) (projection p.val) = 0
    simp
  leibniz' := by
    intro f g
    apply ContMDiffMap.ext
    intro p
    change deriv (onBase f * onBase g) (projection p.val) =
      f p * deriv (onBase g) (projection p.val) + g p * deriv (onBase f) (projection p.val)
    rw [deriv_mul ((analytic_onBase f).differentiable (by simp)).differentiableAt
      ((analytic_onBase g).differentiable (by simp)).differentiableAt,
      eval_onBase f p, eval_onBase g p]
    ring

lemma derivation_projection (p : (whole : TopologicalSpace.Opens Surface)) :
    (baseDerivation baseFunction) p = 1 := by
  change deriv (onBase baseFunction) (projection p.val) = 1
  have h : onBase baseFunction = (id : ℂ → ℂ) := by funext z; rfl
  rw [h]
  simp

lemma critical_projection : mfderiv I J projection (m (0 : P)) = 0 := by
  have he : chartAt P (m (0 : P)) = middleChart := by
    change selectedChart _ = _
    classical
    simp [selectedChart, show m (0 : P) ∈ range m from ⟨0, rfl⟩]
  have hp : extChartAt I (m (0 : P)) (m (0 : P)) = 0 := by
    change (chartAt P (m (0 : P))) (m (0 : P)) = 0
    rw [he]
    change ![(0 : P) 0, (0 : P) 1] = (0 : P)
    exact vector_eq (0 : P)
  have hf : writtenInExtChartAt I J (m (0 : P)) projection = (fun q : P => q 0 * q 1) := by
    funext q
    change projection ((chartAt P (m (0 : P))).symm q) = q 0 * q 1
    rw [he]
    rfl
  have hd : MDifferentiableAt I J projection (m (0 : P)) :=
    (analytic_projection (m (0 : P))).mdifferentiableAt (by simp)
  have hformula :
      (mfderiv I J projection (m (0 : P)) : P →L[ℂ] ℂ) =
        fderivWithin ℂ (writtenInExtChartAt I J (m (0 : P)) projection)
          (range (I : P → P)) (extChartAt I (m (0 : P)) (m (0 : P))) := by
    unfold mfderiv
    exact if_pos hd
  change (mfderiv I J projection (m (0 : P)) : P →L[ℂ] ℂ) = 0
  rw [hformula, hf, hp]
  change fderivWithin ℂ (fun q : P => q 0 * q 1) (range (id : P → P)) 0 = 0
  rw [range_id, fderivWithin_univ]
  have h₀ : HasFDerivAt (fun q : P => q 0)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0) (0 : P) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt
  have h₁ : HasFDerivAt (fun q : P => q 1)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1) (0 : P) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt
  have hprod := (h₀.mul h₁).fderiv
  change fderiv ℂ (fun q : P => q 0 * q 1) 0 =
    (0 : ℂ) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1) +
    (0 : ℂ) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0) at hprod
  refine hprod.trans ?_
  apply ContinuousLinearMap.ext
  intro q
  change (0 : ℂ) * q 1 + (0 : ℂ) * q 0 = 0
  simp

lemma critical_baseFunction : mfderiv I J baseFunction (intoWhole (m (0 : P))) = 0 := by
  let p := intoWhole (m (0 : P))
  let L : P →L[ℂ] P := mfderiv I I (Subtype.val : ↥(whole : TopologicalSpace.Opens Surface) → Surface) p
  have hval : ContMDiff I I ω (Subtype.val : ↥(whole : TopologicalSpace.Opens Surface) → Surface) :=
    contMDiff_subtype_val
  have h : (mfderiv I J baseFunction p : P →L[ℂ] ℂ) =
      (mfderiv I J projection (m (0 : P))).comp L :=
    mfderiv_comp p ((analytic_projection (m (0 : P))).mdifferentiableAt (by simp))
      ((hval p).mdifferentiableAt (by simp))
  have hz : (mfderiv I J projection (m (0 : P)) : P →L[ℂ] ℂ) = 0 := critical_projection
  have hzL : (0 : P →L[ℂ] ℂ).comp L = (0 : P →L[ℂ] ℂ) := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  exact h.trans ((congrArg (fun T : P →L[ℂ] ℂ => T.comp L) hz).trans hzL)

end OMA.Mo295221

open OMA.Mo295221

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295221.main) := by
  intro hall
  obtain ⟨X, _, hX⟩ := hall 2 Surface whole surface_connected baseDerivation
  have h := hX baseFunction (intoWhole (m (0 : P)))
  rw [derivation_projection, critical_baseFunction, zero_apply] at h
  exact (one_ne_zero : (1 : ℂ) ≠ 0) h
