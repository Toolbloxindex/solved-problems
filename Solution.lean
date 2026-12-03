module

public import Mathlib

/-!
# Bundle metrics do not force paracompactness

A Hausdorff space can admit continuous inner products on every finite-rank real vector bundle and still fail to be paracompact.

Mathematical source: https://mathoverflow.net/questions/149138
-/

@[expose] public section

namespace OMA.S_mo_149138

universe u v

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X],
      ((∀ (n : ℕ) (E : X → Type v)
          [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
          [∀ x, TopologicalSpace (E x)]
          [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
          [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
          [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E],
          Nonempty (Bundle.ContinuousRiemannianMetric (EuclideanSpace ℝ (Fin n)) E)) →
        ParacompactSpace X)

end OMA.S_mo_149138

open Set Filter Cardinal Ordinal
open scoped Topology

universe u w

noncomputable abbrev mo149138Omega : Ordinal.{u} := (Cardinal.aleph 1).ord

lemma mo149138_sup_lt (f : ℕ → Ordinal.{u}) (hf : ∀ n, f n < mo149138Omega) :
    (⨆ n, f n) < mo149138Omega := by
  have hcard : Cardinal.mk (ULift.{u} ℕ) < (mo149138Omega.{u}).cof := by
    rw [Cardinal.IsRegular.cof_ord Cardinal.isRegular_aleph_one]
    simp
  have h := Ordinal.iSup_lt_of_lt_cof (f := fun n : ULift.{u} ℕ => f n.down)
    hcard (fun n => hf n.down)
  exact lt_of_le_of_lt (Ordinal.iSup_le fun n => Ordinal.le_iSup (fun i : ULift.{u} ℕ => f i.down) (ULift.up n)) h

-- A countable sequence of oscillations would accumulate strictly below the endpoint.
lemma mo149138_eventually_constant {M : Type w} [MetricSpace M]
    {f : Ordinal.{u} → M} {a : Ordinal.{u}} (ha : a < mo149138Omega)
    (hf : ContinuousOn f (Ico a mo149138Omega)) :
    ∃ b ∈ Ico a mo149138Omega, ∀ x ∈ Ico b mo149138Omega, f x = f b := by
  classical
  have hdiam (ε : ℝ) (hε : 0 < ε) :
      ∃ b ∈ Ico a mo149138Omega,
        ∀ x ∈ Ico b mo149138Omega, ∀ y ∈ Ico b mo149138Omega, dist (f x) (f y) < ε := by
    by_contra! h
    have h' (b : Ico a mo149138Omega) :
        ∃ x ∈ Ico b.val mo149138Omega,
          ∃ y ∈ Ico b.val mo149138Omega, x ≤ y ∧ ε ≤ dist (f x) (f y) := by
      obtain ⟨x, hx, y, hy, hxy⟩ := h b b.property
      rcases le_total x y with hle | hle
      · exact ⟨x, hx, y, hy, hle, hxy⟩
      · exact ⟨y, hy, x, hx, hle, by rwa [dist_comm]⟩
    choose x hx y hy hxy hdist using h'
    let next (b : Ico a mo149138Omega) : Ico a mo149138Omega :=
      ⟨y b, b.property.1.trans (hy b).1, (hy b).2⟩
    let g : ℕ → Ico a mo149138Omega := Nat.rec ⟨a, le_rfl, ha⟩ (fun _ z => next z)
    have hg : Monotone fun n => (g n).val := monotone_nat_of_le_succ (fun n => (hy (g n)).1)
    let c := ⨆ n, (g n).val
    have hc : c ∈ Ico a mo149138Omega :=
      ⟨(g 0).property.1.trans (Ordinal.le_iSup (fun n => (g n).val) 0), mo149138_sup_lt _ fun n => (g n).property.2⟩
    have hg' : Tendsto (fun n => (g n).val) atTop (𝓝 c) :=
      tendsto_atTop_ciSup hg ⟨c, by rintro _ ⟨n, rfl⟩; exact Ordinal.le_iSup (fun n => (g n).val) n⟩
    have hshift : Tendsto (fun n => (g (n + 1)).val) atTop (𝓝 c) :=
      hg'.comp (tendsto_add_atTop_nat 1)
    have hx' : Tendsto (fun n => x (g n)) atTop (𝓝 c) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hg' hshift
        (fun n => (hx (g n)).1) (fun n => hxy (g n))
    have hfx : Tendsto (fun n => f (x (g n))) atTop (𝓝 (f c)) :=
      (hf c hc).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx'
        (Eventually.of_forall fun n => ⟨(g n).property.1.trans (hx (g n)).1, (hx (g n)).2⟩))
    have hfy : Tendsto (fun n => f (y (g n))) atTop (𝓝 (f c)) :=
      (hf c hc).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hshift
        (Eventually.of_forall fun n => (g (n + 1)).property))
    have hev : ∀ᶠ n in atTop, dist (f (x (g n))) (f (y (g n))) < ε :=
      (Metric.tendsto_nhds.mp hfx (ε / 2) (by linarith)).mp
        ((Metric.tendsto_nhds.mp hfy (ε / 2) (by linarith)).mono fun n hy' hx' => by
          have ht := dist_triangle (f (x (g n))) (f c) (f (y (g n)))
          rw [dist_comm (f c)] at ht
          linarith)
    obtain ⟨n, hn⟩ := hev.exists
    exact (not_lt_of_ge (hdist (g n))) hn
  choose b hb hbd using fun n : ℕ => hdiam (1 / (n + 1)) (by positivity)
  let c := ⨆ n, b n
  have hc : c ∈ Ico a mo149138Omega :=
    ⟨(hb 0).1.trans (Ordinal.le_iSup b 0), mo149138_sup_lt _ fun n => (hb n).2⟩
  refine ⟨c, hc, fun x hx => dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact le_of_lt ((hbd n x ⟨(Ordinal.le_iSup b n).trans hx.1, hx.2⟩
    c ⟨Ordinal.le_iSup b n, hc.2⟩).trans (by simpa using hn))
open Set Filter
open scoped Topology

-- A neighborhood of the corner contains every sufficiently late punctured column.
inductive Mo149138Plank (Y : Type u) (tip : Y) : Type u
  | corner
  | cell (n : ℕ) (y : Y)

namespace Mo149138Plank

variable {Y : Type u} [TopologicalSpace Y] {tip : Y}

instance : TopologicalSpace (Mo149138Plank Y tip) where
  IsOpen U := (∀ n, IsOpen (cell n ⁻¹' U)) ∧
    (corner ∈ U → ∃ N : ℕ, ∀ n ≥ N, ∀ y ≠ tip, cell n y ∈ U)
  isOpen_univ := ⟨fun _ => isOpen_univ, fun _ => ⟨0, fun _ _ _ _ => mem_univ _⟩⟩
  isOpen_inter := by
    rintro U V ⟨hU, hU'⟩ ⟨hV, hV'⟩
    refine ⟨fun n => (hU n).inter (hV n), ?_⟩
    intro hp
    obtain ⟨i, hi⟩ := hU' hp.1
    obtain ⟨j, hj⟩ := hV' hp.2
    exact ⟨max i j, fun n hn y hy =>
      ⟨hi n ((le_max_left _ _).trans hn) y hy, hj n ((le_max_right _ _).trans hn) y hy⟩⟩
  isOpen_sUnion := by
    intro S hS
    refine ⟨fun n => ?_, ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_iUnion fun U => isOpen_iUnion fun hU => (hS U hU).1 n
    · rintro ⟨U, hU, hp⟩
      obtain ⟨N, hN⟩ := (hS U hU).2 hp
      exact ⟨N, fun n hn y hy => mem_sUnion_of_mem (hN n hn y hy) hU⟩

lemma isOpen_def {U : Set (Mo149138Plank Y tip)} : IsOpen U ↔
    (∀ n, IsOpen (cell n ⁻¹' U)) ∧
    (corner ∈ U → ∃ N : ℕ, ∀ n ≥ N, ∀ y ≠ tip, cell n y ∈ U) := Iff.rfl

lemma continuous_cell (n : ℕ) : Continuous (cell (Y := Y) (tip := tip) n) :=
  continuous_def.mpr fun _ hU => (isOpen_def.mp hU).1 n

lemma isOpen_image_cell (n : ℕ) {U : Set Y} (hU : IsOpen U) :
    IsOpen (cell (tip := tip) n '' U) := by
  refine isOpen_def.mpr ⟨fun j => ?_, by simp⟩
  by_cases h : j = n
  · subst j
    simpa [preimage_image_eq _ (by intro a b hab; cases hab; rfl : Function.Injective (cell n))] using hU
  · convert isOpen_empty (X := Y) using 1
    ext y
    simp [Ne.symm h]

lemma isOpen_compl_range_cell (n : ℕ) :
    IsOpen (range (cell (Y := Y) (tip := tip) n))ᶜ := by
  refine isOpen_def.mpr ⟨fun j => ?_, fun _ => ⟨n + 1, ?_⟩⟩
  · by_cases h : j = n
    · subst j
      convert isOpen_empty (X := Y) using 1
      ext y
      simp
    · convert isOpen_univ (X := Y) using 1
      ext y
      simp [Ne.symm h]
  · intro j hj y _
    have h : j ≠ n := by omega
    simpa using Ne.symm h

instance [T2Space Y] : T2Space (Mo149138Plank Y tip) := by
  constructor
  intro x y hxy
  cases x with
  | corner =>
    cases y with
    | corner => exact (hxy rfl).elim
    | cell n b =>
      exact ⟨_, _, isOpen_compl_range_cell n, by rw [← image_univ]; exact isOpen_image_cell n isOpen_univ,
        by simp, mem_range_self _, disjoint_compl_left⟩
  | cell n a =>
    cases y with
    | corner =>
      exact ⟨_, _, by rw [← image_univ]; exact isOpen_image_cell n isOpen_univ, isOpen_compl_range_cell n,
        mem_range_self _, by simp, disjoint_compl_right⟩
    | cell j b =>
      by_cases h : n = j
      · subst j
        have hab : a ≠ b := fun he => hxy (congrArg (cell n) he)
        obtain ⟨U, V, hU, hV, ha, hb, hd⟩ := t2_separation hab
        refine ⟨_, _, isOpen_image_cell n hU, isOpen_image_cell n hV, mem_image_of_mem _ ha,
          mem_image_of_mem _ hb, ?_⟩
        exact Set.disjoint_left.mpr fun _ ⟨a, ha, he⟩ ⟨b, hb, he'⟩ =>
          Set.disjoint_left.mp hd ha (by simpa using (Mo149138Plank.cell.inj (he.trans he'.symm)).2 ▸ hb)
      · refine ⟨_, _, by rw [← image_univ]; exact isOpen_image_cell n isOpen_univ,
          isOpen_compl_range_cell n, mem_range_self _, ?_, disjoint_compl_right⟩
        simpa using h

lemma not_paracompact [T2Space Y] (htip : tip ∈ closure ({tip}ᶜ : Set Y)) :
    ¬ ParacompactSpace (Mo149138Plank Y tip) := by
  intro h
  let : ParacompactSpace (Mo149138Plank Y tip) := h
  let A : Set (Mo149138Plank Y tip) := range fun n : ℕ => cell n tip
  have hA : IsClosed A := by
    constructor
    apply isOpen_def.mpr
    refine ⟨fun n => ?_, fun _ => ⟨0, ?_⟩⟩
    · convert (isClosed_singleton (x := tip)).isOpen_compl using 1
      ext y
      simp [A, eq_comm]
    · intro n hn y hy
      simp [A, Ne.symm hy]
  have hp : IsClosed ({corner} : Set (Mo149138Plank Y tip)) := isClosed_singleton
  have hd : Disjoint ({corner} : Set (Mo149138Plank Y tip)) A := by
    simp [A]
  obtain ⟨U, V, hU, hV, hsubU, hsubV, hdUV⟩ := normal_separation hp hA hd
  have hpc : corner ∈ U := hsubU (mem_singleton _)
  obtain ⟨n, hn⟩ := (isOpen_def.mp hU).2 hpc
  have hnt : tip ∈ cell n ⁻¹' V := hsubV (mem_range_self n)
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.mp htip _ ((isOpen_def.mp hV).1 n) hnt
  exact Set.disjoint_left.mp hdUV (hn n le_rfl y hy) hyV

end Mo149138Plank
open Topology

noncomputable abbrev Mo149138Column := (Order.succ mo149138Omega.{u}).ToType

noncomputable def mo149138Ord (y : Mo149138Column.{u}) : Ordinal.{u} :=
  ((Ordinal.ToType.mk (o := Order.succ mo149138Omega)).symm y).val

noncomputable def mo149138CellOf (a : Ordinal.{u}) (ha : a ≤ mo149138Omega) : Mo149138Column.{u} :=
  Ordinal.ToType.mk ⟨a, Order.lt_succ_iff.mpr ha⟩

@[simp] lemma mo149138_ord_cellOf (a : Ordinal.{u}) (ha : a ≤ mo149138Omega) :
    mo149138Ord (mo149138CellOf a ha) = a := by
  simp [mo149138Ord, mo149138CellOf]

lemma mo149138_ord_le (y : Mo149138Column.{u}) : mo149138Ord y ≤ mo149138Omega :=
  Order.lt_succ_iff.mp ((Ordinal.ToType.mk (o := Order.succ mo149138Omega)).symm y).property

lemma mo149138_ord_injective : Function.Injective mo149138Ord.{u} :=
  Subtype.val_injective.comp (Ordinal.ToType.mk (o := Order.succ mo149138Omega)).symm.injective

noncomputable def mo149138Tip : Mo149138Column.{u} := mo149138CellOf mo149138Omega le_rfl

noncomputable instance : TopologicalSpace Mo149138Column.{u} := TopologicalSpace.induced mo149138Ord inferInstance

lemma mo149138_ord_embedding : IsEmbedding mo149138Ord.{u} :=
  IsEmbedding.induced mo149138_ord_injective

instance : T2Space Mo149138Column.{u} := mo149138_ord_embedding.t2Space

instance : CompactSpace Mo149138Column.{u} := by
  constructor
  apply mo149138_ord_embedding.isCompact_iff.mpr
  rw [image_univ]
  convert (isCompact_Icc : IsCompact (Icc (0 : Ordinal.{u}) mo149138Omega)) using 1
  ext a
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨bot_le, mo149138_ord_le y⟩
  · intro ha
    exact ⟨mo149138CellOf a ha.2, mo149138_ord_cellOf a ha.2⟩

lemma mo149138_omega_limit : Order.IsSuccLimit mo149138Omega.{u} :=
  Cardinal.isSuccLimit_ord Cardinal.isRegular_aleph_one.aleph0_le

lemma mo149138_omega_pos : (0 : Ordinal.{u}) < mo149138Omega := by
  apply bot_lt_iff_ne_bot.mpr
  intro h
  apply mo149138_omega_limit.not_isMin
  rw [h]
  exact isMin_bot

lemma mo149138_column_tail {U : Set Mo149138Column.{u}} (hU : IsOpen U) (ht : mo149138Tip ∈ U) :
    ∃ a < mo149138Omega, ∀ y, a < mo149138Ord y → y ∈ U := by
  change ∃ V : Set Ordinal.{u}, IsOpen V ∧ mo149138Ord ⁻¹' V = U at hU
  obtain ⟨V, hV, rfl⟩ := hU
  have ht' : mo149138Omega ∈ V := by simpa [mo149138Tip] using ht
  obtain ⟨a, ha, hs⟩ := exists_Ioc_subset_of_mem_nhds (hV.mem_nhds ht') ⟨0, mo149138_omega_pos⟩
  exact ⟨a, ha, fun y hy => hs ⟨hy, mo149138_ord_le y⟩⟩

lemma mo149138_tip_closure : mo149138Tip.{u} ∈ closure ({mo149138Tip}ᶜ : Set Mo149138Column.{u}) := by
  apply mem_closure_iff.mpr
  intro U hU htip
  obtain ⟨a, ha, htail⟩ := mo149138_column_tail hU htip
  have hs : Order.succ a < mo149138Omega := mo149138_omega_limit.succ_lt ha
  refine ⟨mo149138CellOf (Order.succ a) hs.le, htail _ ?_, ?_⟩
  · simp
  · intro he
    apply hs.ne
    simpa [mo149138Tip] using congrArg mo149138Ord (mem_singleton_iff.mp he)

lemma mo149138_ord_clopen (a : Ordinal.{u}) : IsClopen (Iic a) := by
  refine ⟨isClosed_Iic, ?_⟩
  convert (isOpen_Iio (a := Order.succ a)) using 1
  ext b
  exact (Order.lt_succ_iff (a := b) (b := a)).symm

instance : TotallyDisconnectedSpace Mo149138Column.{u} := by
  constructor
  intro s _ hs x hx y hy
  have hle (x y : Mo149138Column.{u}) (hx : x ∈ s) (hy : y ∈ s) :
      mo149138Ord y ≤ mo149138Ord x := by
    let U : Set Mo149138Column.{u} := mo149138Ord ⁻¹' Iic (mo149138Ord x)
    have hU : IsClopen U := (mo149138_ord_clopen _).preimage mo149138_ord_embedding.continuous
    exact hs.subset_left_of_subset_union hU.2 hU.1.isOpen_compl disjoint_compl_right
      (by rw [union_compl_self]; exact subset_univ _) ⟨x, hx, show mo149138Ord x ≤ mo149138Ord x from le_rfl⟩ hy
  exact mo149138_ord_injective (le_antisymm (hle y x hy hx) (hle x y hx hy))

lemma mo149138_column_constant {M : Type w} [MetricSpace M] {f : Mo149138Column.{u} → M}
    {a : Ordinal.{u}} (ha : a < mo149138Omega)
    (hf : ContinuousOn f {y | a ≤ mo149138Ord y ∧ mo149138Ord y < mo149138Omega}) :
    ∃ b ∈ Ico a mo149138Omega, ∃ z : Mo149138Column.{u},
      mo149138Ord z = b ∧ ∀ y, b ≤ mo149138Ord y → mo149138Ord y < mo149138Omega → f y = f z := by
  let g (t : Ordinal.{u}) := if h : t ≤ mo149138Omega then mo149138CellOf t h else mo149138Tip
  have hg (t : Ordinal.{u}) (ht : t ≤ mo149138Omega) : mo149138Ord (g t) = t := by
    change mo149138Ord (if h : t ≤ mo149138Omega then mo149138CellOf t h else mo149138Tip) = t
    rw [dif_pos ht, mo149138_ord_cellOf]
  have hgc : ContinuousOn g (Ico a mo149138Omega) := by
    rw [mo149138_ord_embedding.isInducing.continuousOn_iff]
    exact continuous_id.continuousOn.congr (fun t ht => hg t ht.2.le)
  obtain ⟨b, hb, heq⟩ := mo149138_eventually_constant ha
    (hf.comp hgc (fun t ht => by simpa [hg t ht.2.le] using ht))
  refine ⟨b, hb, g b, hg b hb.2.le, fun y hy hy' => ?_⟩
  have hi : g (mo149138Ord y) = y := mo149138_ord_injective (hg _ hy'.le)
  simpa only [Function.comp_apply, hi] using heq (mo149138Ord y) ⟨hy, hy'⟩
open Bundle

lemma mo149138_selector {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] (V : Y → Set Y) (ho : ∀ y, IsOpen (V y)) (hm : ∀ y, y ∈ V y) :
    ∃ f : Y → Y, ∀ y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∀ z ∈ U, f z = f y ∧ z ∈ V (f y) := by
  classical
  have h (y : Y) : ∃ U : Set Y, IsClopen U ∧ y ∈ U ∧ U ⊆ V y :=
    isTopologicalBasis_isClopen.mem_nhds_iff.mp ((ho y).mem_nhds (hm y))
  choose U hU hmem hsub using h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U (fun y => (hU y).2)
    (fun y _ => mem_iUnion.mpr ⟨y, hmem y⟩)
  let D (i : ↥s) := U i.val
  obtain ⟨C, hC, _, hCD, hDC, hd⟩ := exists_clopen_partition_of_clopen_cover
    (Z := fun _ : ↥s => (∅ : Set Y)) (D := D) (fun _ => isClosed_empty)
    (fun i => hU i.val) (fun _ => empty_subset _) (fun _ _ _ _ _ => Set.disjoint_left.mpr fun _ h _ => h)
  have hcover (y : Y) : ∃ i : ↥s, y ∈ C i := by
    apply mem_iUnion.mp
    apply hDC
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (mem_univ y))
    obtain ⟨his, huy⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, his⟩, huy⟩
  choose i hi using hcover
  refine ⟨fun y => (i y).val, fun y => ⟨C (i y), (hC (i y)).2, hi y, ?_⟩⟩
  intro z hz
  have he : i z = i y := by
    by_contra hn
    exact Set.disjoint_left.mp (hd (mem_univ _) (mem_univ _) hn) (hi z) hz
  exact ⟨congrArg Subtype.val he, hsub _ (hCD _ hz)⟩
noncomputable abbrev Mo149138Base := Mo149138Plank Mo149138Column.{u} mo149138Tip

lemma mo149138_ord_lt_of_ne {y : Mo149138Column.{u}} (h : y ≠ mo149138Tip) :
    mo149138Ord y < mo149138Omega := by
  refine lt_of_le_of_ne (mo149138_ord_le y) (fun he => h (mo149138_ord_injective ?_))
  simpa [mo149138Tip] using he

lemma mo149138_open_end (N : ℕ) :
    IsOpen ({Mo149138Plank.corner} ∪
      {z : Mo149138Base.{u} | ∃ n ≥ N, ∃ y ≠ mo149138Tip, z = Mo149138Plank.cell n y}) := by
  apply Mo149138Plank.isOpen_def.mpr
  refine ⟨fun n => ?_, fun _ => ⟨N, fun n hn y hy => Or.inr ⟨n, hn, y, hy, rfl⟩⟩⟩
  by_cases hn : N ≤ n
  · convert (isClosed_singleton (x := mo149138Tip.{u})).isOpen_compl using 1
    ext y
    simp [hn]
  · convert isOpen_empty (X := Mo149138Column.{u}) using 1
    ext y
    simp [hn]

section Frames

universe v f
variable {F : Type f} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E : Mo149138Base.{u} → Type v} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

set_option maxHeartbeats 800000 in
lemma mo149138_local_frames :
    ∃ L : (x : Mo149138Base.{u}) → E x ≃L[ℝ] F,
      ∀ x, ∃ (a : Mo149138Base.{u}) (A : F ≃L[ℝ] F) (U : Set Mo149138Base.{u}),
        IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U,
          ∃ hz : z ∈ (trivializationAt F E a).baseSet,
            L z = ((trivializationAt F E a).continuousLinearEquivAt ℝ z hz).trans A := by
  classical
  let p : Mo149138Base.{u} := Mo149138Plank.corner
  let c (n : ℕ) (y : Mo149138Column.{u}) : Mo149138Base.{u} := Mo149138Plank.cell n y
  let T (a : Mo149138Base.{u}) := trivializationAt F E a
  have hself (a : Mo149138Base.{u}) : a ∈ (T a).baseSet := mem_baseSet_trivializationAt F E a
  obtain ⟨N, hN⟩ := (Mo149138Plank.isOpen_def.mp (T p).open_baseSet).2 (hself p)
  have hearly (n : ℕ) := mo149138_selector (fun y => c n ⁻¹' (T (c n y)).baseSet)
    (fun y => (T (c n y)).open_baseSet.preimage (Mo149138Plank.continuous_cell n))
    (fun y => hself (c n y))
  choose sel hsel using hearly
  have hs (n : ℕ) (y : Mo149138Column.{u}) : c n y ∈ (T (c n (sel n y))).baseSet := by
    obtain ⟨U, _, hy, hU⟩ := hsel n y
    exact (hU y hy).2
  -- Extend the corner coordinates at each tip using the eventual transition map.
  have hext (n : ℕ) (hn : N ≤ n) :
      ∃ b < mo149138Omega.{u}, ∃ A : F ≃L[ℝ] F,
        ∀ y, b < mo149138Ord y → c n y ∈ (T (c n mo149138Tip)).baseSet ∧
          (y ≠ mo149138Tip → (T (c n mo149138Tip)).coordChangeL ℝ (T p) (c n y) = A) := by
    let q := c n mo149138Tip
    obtain ⟨a, ha, htail⟩ := mo149138_column_tail
      ((T q).open_baseSet.preimage (Mo149138Plank.continuous_cell n)) (hself q)
    have ha' := mo149138_omega_limit.succ_lt ha
    let K (y : Mo149138Column.{u}) : F →L[ℝ] F := (T q).coordChangeL ℝ (T p) (c n y)
    have hK : ContinuousOn K {y | Order.succ a ≤ mo149138Ord y ∧ mo149138Ord y < mo149138Omega} := by
      apply (continuousOn_coordChange ℝ (T q) (T p)).comp (Mo149138Plank.continuous_cell n).continuousOn
      intro y hy
      refine ⟨htail y ((Order.lt_succ a).trans_le hy.1), hN n hn y ?_⟩
      intro e
      subst y
      simpa [mo149138Tip] using hy.2
    obtain ⟨b, hb, z, hz, hconst⟩ := mo149138_column_constant ha' hK
    refine ⟨b, hb.2, (T q).coordChangeL ℝ (T p) (c n z), fun y hy => ⟨?_, ?_⟩⟩
    · exact htail y ((Order.lt_succ a).trans_le (hb.1.trans hy.le))
    · intro hyp
      ext w
      exact congrArg (fun M : F →L[ℝ] F => M w) (hconst y hy.le (mo149138_ord_lt_of_ne hyp))
  choose b hb A hA using hext
  let anchor (x : Mo149138Base.{u}) : Mo149138Base.{u} := match x with
    | .corner => p
    | .cell n y => if n < N then c n (sel n y) else if y = mo149138Tip then c n mo149138Tip else p
  let twist (x : Mo149138Base.{u}) : F ≃L[ℝ] F := match x with
    | .corner => ContinuousLinearEquiv.refl ℝ F
    | .cell n y => if hn : N ≤ n then
        if y = mo149138Tip then A n hn else ContinuousLinearEquiv.refl ℝ F
      else ContinuousLinearEquiv.refl ℝ F
  have hanchor (x : Mo149138Base.{u}) : x ∈ (T (anchor x)).baseSet := by
    cases x with
    | corner => exact hself p
    | cell n y =>
      by_cases hn : n < N
      · simpa only [anchor, if_pos hn] using hs n y
      · by_cases hy : y = mo149138Tip
        · subst y
          simpa only [anchor, if_neg hn, if_true] using hself (c n mo149138Tip)
        · simpa only [anchor, if_neg hn, if_neg hy] using hN n (Nat.le_of_not_gt hn) y hy
  let L (x : Mo149138Base.{u}) := ((T (anchor x)).continuousLinearEquivAt ℝ x (hanchor x)).trans (twist x)
  have hL (z a : Mo149138Base.{u}) (S : F ≃L[ℝ] F) (hz : z ∈ (T a).baseSet)
      (ha : anchor z = a) (hS : twist z = S) :
      L z = ((T a).continuousLinearEquivAt ℝ z hz).trans S := by
    subst a
    subst S
    rfl
  let U : Set Mo149138Base.{u} := {p} ∪ {z | ∃ n ≥ N, ∃ y ≠ mo149138Tip, z = c n y}
  have hU : IsOpen U := mo149138_open_end N
  have hU' (z : Mo149138Base.{u}) (hz : z ∈ U) :
      ∃ h : z ∈ (T p).baseSet,
        L z = ((T p).continuousLinearEquivAt ℝ z h).trans (ContinuousLinearEquiv.refl ℝ F) := by
    rcases hz with hp | ⟨n, hn, y, hy, rfl⟩
    · obtain rfl := mem_singleton_iff.mp hp
      exact ⟨hself p, hL p p _ (hself p) rfl rfl⟩
    · have h := hN n hn y hy
      refine ⟨h, hL (c n y) p _ h ?_ ?_⟩
      · exact if_neg (Nat.not_lt.mpr hn) |>.trans (if_neg hy)
      · change (if h : N ≤ n then if y = mo149138Tip then A n h else _ else _) = _
        rw [dif_pos hn, if_neg hy]
  refine ⟨L, fun x => ?_⟩
  cases x with
  | corner => exact ⟨p, _, U, hU, Or.inl (mem_singleton _), hU'⟩
  | cell n y =>
    by_cases hn : N ≤ n
    · by_cases hy : y = mo149138Tip
      · subst y
        let q := c n mo149138Tip
        let V := {y : Mo149138Column.{u} | b n hn < mo149138Ord y}
        refine ⟨q, A n hn, c n '' V, Mo149138Plank.isOpen_image_cell n
          (isOpen_Ioi.preimage mo149138_ord_embedding.continuous), mem_image_of_mem _ ?_, ?_⟩
        · exact show b n hn < mo149138Ord mo149138Tip from by simpa [mo149138Tip] using hb n hn
        · rintro _ ⟨y, hy, rfl⟩
          obtain ⟨hq, hA'⟩ := hA n hn y hy
          refine ⟨hq, ?_⟩
          by_cases hyt : y = mo149138Tip
          · subst y
            apply hL (c n mo149138Tip) q (A n hn) hq
            · exact (if_neg (Nat.not_lt.mpr hn)).trans (if_pos rfl)
            · change (if h : N ≤ n then if mo149138Tip = mo149138Tip then A n h else _ else _) = _
              rw [dif_pos hn, if_pos rfl]
          · obtain ⟨hp, hl⟩ := hU' (c n y) (Or.inr ⟨n, hn, y, hyt, rfl⟩)
            rw [hl, ← hA' hyt]
            ext w
            simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.refl_apply]
            rw [Trivialization.coordChangeL_apply (T q) (T p) ⟨hq, hp⟩]
            simp only [Trivialization.continuousLinearEquivAt_apply]
            rw [show (T q).symm (c n y) ((T q) ⟨c n y, w⟩).2 = w from
              (T q).symm_apply_apply_mk hq w]
      · exact ⟨p, _, U, hU, Or.inr ⟨n, hn, y, hy, rfl⟩, hU'⟩
    · obtain ⟨V, hV, hy, hselV⟩ := hsel n y
      refine ⟨c n (sel n y), ContinuousLinearEquiv.refl ℝ F, c n '' V,
        Mo149138Plank.isOpen_image_cell n hV, mem_image_of_mem _ hy, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨he, h⟩ := hselV z hz
      refine ⟨h, hL (c n z) (c n (sel n y)) _ h ?_ ?_⟩
      · exact (if_pos (Nat.lt_of_not_ge hn)).trans (congrArg (c n) he)
      · change (if h : N ≤ n then if z = mo149138Tip then A n h else _ else _) = _
        rw [dif_neg hn]

end Frames
section Metric

universe v f
variable {B : Type u} [TopologicalSpace B]
variable {F : Type f} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {E : B → Type v} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

set_option maxHeartbeats 1400000 in
lemma mo149138_metric (L : (x : B) → E x ≃L[ℝ] F)
    (hloc : ∀ x, ∃ (a : B) (A : F ≃L[ℝ] F) (U : Set B),
      IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, ∃ hz : z ∈ (trivializationAt F E a).baseSet,
        L z = ((trivializationAt F E a).continuousLinearEquivAt ℝ z hz).trans A) :
    Nonempty (ContinuousRiemannianMetric F E) := by
  classical
  let R := Trivial B ℝ
  let D := F →L[ℝ] ℝ
  let H₁ (x : B) := E x →L[ℝ] R x
  let G := F →L[ℝ] D
  let H (x : B) := E x →L[ℝ] H₁ x
  let T (a : B) := trivializationAt F E a
  let C₁ (a : B) := trivializationAt D H₁ a
  let C (a : B) := trivializationAt G H a
  have hR (a x : B) : x ∈ (trivializationAt ℝ R a).baseSet := by
    change x ∈ (Trivial.trivialization B ℝ).baseSet
    trivial
  have h₁ (a x : B) (hx : x ∈ (T a).baseSet) : x ∈ (C₁ a).baseSet := by
    change x ∈ (trivializationAt (F →L[ℝ] ℝ) (fun x => E x →L[ℝ] R x) a).baseSet
    rw [hom_trivializationAt_baseSet (RingHom.id ℝ)]
    exact ⟨hx, hR a x⟩
  have hC (a x : B) (hx : x ∈ (T a).baseSet) : x ∈ (C a).baseSet := by
    change x ∈ (trivializationAt (F →L[ℝ] D) (fun x => E x →L[ℝ] H₁ x) a).baseSet
    rw [hom_trivializationAt_baseSet (RingHom.id ℝ)]
    exact ⟨hx, h₁ a x hx⟩
  have hcoords (a x : B) (hx : x ∈ (T a).baseSet) (M : H x) (v w : E x) :
      ((C a ⟨x, M⟩).2) ((T a).continuousLinearEquivAt ℝ x hx v)
        ((T a).continuousLinearEquivAt ℝ x hx w) = M v w := by
    change ((trivializationAt (F →L[ℝ] D) (fun x => E x →L[ℝ] H₁ x) a ⟨x, M⟩).2)
      ((T a).continuousLinearEquivAt ℝ x hx v) ((T a).continuousLinearEquivAt ℝ x hx w) = M v w
    rw [hom_trivializationAt_apply (RingHom.id ℝ)]
    rw [ContinuousLinearMap.inCoordinates_eq hx (h₁ a x hx)]
    change ((C₁ a).continuousLinearEquivAt ℝ x (h₁ a x hx)
      (M (((T a).continuousLinearEquivAt ℝ x hx).symm
        ((T a).continuousLinearEquivAt ℝ x hx v))))
      ((T a).continuousLinearEquivAt ℝ x hx w) = M v w
    rw [ContinuousLinearEquiv.symm_apply_apply]
    have he : (C₁ a).continuousLinearEquivAt ℝ x (h₁ a x hx) (M v) =
        ContinuousLinearMap.inCoordinates F E ℝ R a x a x (M v) := by
      rw [Trivialization.continuousLinearEquivAt_apply]
      exact congrArg Prod.snd (hom_trivializationAt_apply (RingHom.id ℝ) a
        (TotalSpace.mk' D x (M v)))
    rw [he, ContinuousLinearMap.inCoordinates_eq hx (hR a x)]
    change (trivializationAt ℝ R a).continuousLinearEquivAt ℝ x (hR a x)
      (M v (((T a).continuousLinearEquivAt ℝ x hx).symm
        ((T a).continuousLinearEquivAt ℝ x hx w))) = M v w
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [Trivialization.continuousLinearEquivAt_apply]
    rfl
  -- Constant coordinate forms give continuous sections in the bilinear-form bundle.
  let K (A : F ≃L[ℝ] F) : G :=
    (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).bilinearComp A.toContinuousLinearMap A.toContinuousLinearMap
  let loc (a : B) (A : F ≃L[ℝ] F) (x : B) : H x := (C a).symm x (K A)
  have hloc_eval (a : B) (A : F ≃L[ℝ] F) (x : B) (hx : x ∈ (T a).baseSet) (v w : E x) :
      loc a A x v w = inner ℝ (A ((T a).continuousLinearEquivAt ℝ x hx v))
        (A ((T a).continuousLinearEquivAt ℝ x hx w)) := by
    have he := hcoords a x hx (loc a A x) v w
    change ((C a ⟨x, (C a).symm x (K A)⟩).2) _ _ = _ at he
    rw [(C a).apply_mk_symm (hC a x hx)] at he
    rw [← he]
    rfl
  have hpoint (x : B) : ∃ (a : B) (A : F ≃L[ℝ] F),
      ∃ hx : x ∈ (T a).baseSet, L x = ((T a).continuousLinearEquivAt ℝ x hx).trans A := by
    obtain ⟨a, A, U, _, hx, hU⟩ := hloc x
    obtain ⟨h, he⟩ := hU x hx
    exact ⟨a, A, h, he⟩
  choose a A ha he using hpoint
  let S (x : B) : H x := loc (a x) (A x) x
  have hS (x : B) (v w : E x) : S x v w = inner ℝ (L x v) (L x w) := by
    rw [he x]
    exact hloc_eval (a x) (A x) x (ha x) v w
  refine ⟨⟨S, ?_, ?_, ?_, ?_⟩⟩
  · intro x v w
    rw [hS, hS]
    exact real_inner_comm _ _
  · intro x v hv
    rw [hS, real_inner_self_eq_norm_sq]
    have hne : L x v ≠ 0 := fun hzero => hv ((L x).injective (by simpa using hzero))
    positivity
  · intro x
    have hset : {v | S x v v < 1} = (L x).symm '' Metric.ball (0 : F) 1 := by
      ext v
      change S x v v < 1 ↔ v ∈ (L x).symm '' Metric.ball (0 : F) 1
      rw [hS, real_inner_self_eq_norm_sq]
      have hb : ∀ w : F, w ∈ Metric.ball (0 : F) 1 ↔ ‖w‖ ^ 2 < 1 := by
        intro w
        rw [Metric.mem_ball, dist_zero_right]
        rw [← sq_lt_sq₀ (norm_nonneg w) zero_le_one, one_pow]
      constructor
      · intro hv
        exact ⟨L x v, (hb _).2 hv, (L x).symm_apply_apply v⟩
      · rintro ⟨w, hw, rfl⟩
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using (hb w).1 hw
    rw [hset]
    exact (NormedSpace.isVonNBounded_ball ℝ F 1).image (L x).symm.toContinuousLinearMap
  · apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨b, Q, U, ho, hx, hU⟩ := hloc x
    have hcont : ContinuousOn (fun z => TotalSpace.mk' G z (loc b Q z)) U := by
      apply ((C b).continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn)
      intro z hz
      exact ⟨hC b z (hU z hz).choose, mem_univ _⟩
    have heq : ∀ z ∈ U, TotalSpace.mk' G z (S z) = TotalSpace.mk' G z (loc b Q z) := by
      intro z hz
      obtain ⟨hz', hL⟩ := hU z hz
      congr 1
      ext v w
      rw [hS, hL]
      exact (hloc_eval b Q z hz' v w).symm
    exact ho.continuousOn_iff.mp (hcont.congr heq) hx

end Metric

theorem OMA.disproof : ¬ (@OMA.S_mo_149138.claim) := by
  intro h
  apply Mo149138Plank.not_paracompact mo149138_tip_closure
  apply h Mo149138Base
  intro n E _ _ _ _ _ _
  obtain ⟨L, hL⟩ := mo149138_local_frames (F := EuclideanSpace ℝ (Fin n)) (E := E)
  exact mo149138_metric L hL
