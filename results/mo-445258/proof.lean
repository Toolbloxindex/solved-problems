import OMAStatements.S_mo_445258

open Set TopologicalSpace OMA.S_mo_445258

private theorem mo445258_dim_lt {X : Type*} [TopologicalSpace X] (k : ℕ) :
    smallInductiveDimension X < (k : WithBot ℕ∞) ↔ HasSmallInductiveDimensionLT X k := by
  cases k with
  | zero =>
    have hzero (a : WithBot ℕ∞) : a < (0 : WithBot ℕ∞) ↔ a = ⊥ := by
      induction a using WithBot.recBotCoe with
      | bot =>
        exact iff_of_true (WithBot.bot_lt_coe 0) rfl
      | coe a =>
        change ((↑a : WithBot ℕ∞) < ↑(0 : ℕ∞)) ↔ _
        simp
    rw [Nat.cast_zero, hzero, smallInductiveDimension_eq_bot]
    constructor
    · intro h
      letI := h
      exact .zero
    · intro h
      cases h
      infer_instance
  | succ k =>
    have hsucc (a : WithBot ℕ∞) : a < ((k + 1 : ℕ) : WithBot ℕ∞) ↔
        a ≤ (k : WithBot ℕ∞) := by
      induction a using WithBot.recBotCoe with
      | bot =>
        exact iff_of_true (WithBot.bot_lt_coe _) bot_le
      | coe a =>
        change ((↑a : WithBot ℕ∞) < ↑((k + 1 : ℕ) : ℕ∞)) ↔
          (↑a : WithBot ℕ∞) ≤ ↑(k : ℕ∞)
        rw [WithBot.coe_lt_coe, WithBot.coe_le_coe]
        induction a using ENat.recTopCoe with
        | top => simp
        | coe a =>
          rw [ENat.natCast_lt_natCast, ENat.natCast_le_natCast]
          omega
    rw [hsucc, smallInductiveDimension_le_iff]

private theorem mo445258_dim_pullback {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsEmbedding f) (k : ℕ)
    (h : HasSmallInductiveDimensionLT Y k) : HasSmallInductiveDimensionLT X k := by
  induction k generalizing X Y with
  | zero =>
    cases h
    letI : IsEmpty X := Function.isEmpty f
    exact .zero
  | succ k ih =>
    cases h with
    | succ k b hb hfront =>
      let c : Set (Set X) := {u | ∃ v ∈ b, f ⁻¹' v = u}
      have hc : IsTopologicalBasis c := by
        apply isTopologicalBasis_of_isOpen_of_nhds
        · rintro u ⟨v, hv, rfl⟩
          exact (hb.isOpen hv).preimage hf.continuous
        · intro x u hx hu
          obtain ⟨v, hv, rfl⟩ := hf.isInducing.isOpen_iff.mp hu
          obtain ⟨w, hw, hxw, hwv⟩ := hb.exists_subset_of_mem_open hx hv
          exact ⟨f ⁻¹' w, ⟨w, hw, rfl⟩, hxw, preimage_mono hwv⟩
      apply HasSmallInductiveDimensionLT.succ k c hc
      rintro u ⟨v, hv, rfl⟩
      have hsub : frontier (f ⁻¹' v) ⊆ f ⁻¹' frontier v := by
        rw [((hb.isOpen hv).preimage hf.continuous).frontier_eq, (hb.isOpen hv).frontier_eq]
        intro x hx
        refine ⟨?_, hx.2⟩
        rw [hf.isInducing.closure_eq_preimage_closure_image] at hx
        exact closure_mono (image_preimage_subset f v) hx.1
      let g : frontier (f ⁻¹' v) → frontier v := fun x => ⟨f x, hsub x.property⟩
      have hg : Topology.IsEmbedding g := by
        exact (Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
          (hf.comp Topology.IsEmbedding.subtypeVal))
      exact ih hg (hfront v hv)

private theorem mo445258_local_bound {X : Type*} [TopologicalSpace X] {n : ℕ}
    (h : HasSmallInductiveDimensionLE X n) (s : Set X) (x : s) :
    hasSmallInductiveDimensionAtMost s x n := by
  have hs := mo445258_dim_pullback (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ s)) (n + 1) h
  cases hs with
  | succ n b hb hfront =>
    intro V hV
    obtain ⟨U, hU, hx, hUV⟩ := hb.exists_subset_of_mem_open hV.2 hV.1
    exact ⟨U, hb.isOpen hU, hx, hUV, (mo445258_dim_lt n).mpr (hfront U hU)⟩

private theorem mo445258_local_zero {X : Type*} [TopologicalSpace X]
    (s : Set X) (x : s) :
    hasSmallInductiveDimensionAtMost s x 0 ↔
      ∀ V : Set s, IsOpen V → x ∈ V →
        ∃ U : Set s, IsClopen U ∧ x ∈ U ∧ U ⊆ V := by
  constructor
  · intro h V hV hx
    obtain ⟨U, _, hxU, hUV, hfront⟩ := h V ⟨hV, hx⟩
    rw [mo445258_dim_lt] at hfront
    cases hfront
    exact ⟨U, isClopen_iff_frontier_eq_empty.mpr (Set.isEmpty_coe_sort.mp inferInstance), hxU, hUV⟩
  · intro h V hV
    obtain ⟨U, hU, hxU, hUV⟩ := h V hV.1 hV.2
    refine ⟨U, hU.2, hxU, hUV, (mo445258_dim_lt 0).mpr ?_⟩
    haveI : IsEmpty (frontier U) :=
      Set.isEmpty_coe_sort.mpr (isClopen_iff_frontier_eq_empty.mp hU)
    exact .zero

namespace Mo445258

open Filter

abbrev Code := ℕ → Fin 3
abbrev Point := Code × ℝ

def FiniteCode (b : Code) : Prop := ∃ n : ℕ, ∀ j ≥ n, b j = 0

def cut (d : Fin 3) (p : ℚ × ℚ) : ℚ × ℚ :=
  if d = 0 then p else
    if d = 1 then (p.1, (p.1 + p.2) / 2) else ((p.1 + p.2) / 2, p.2)

def bounds (b : Code) : ℕ → ℚ × ℚ
  | 0 => (0, 1)
  | n + 1 => cut (b n) (bounds b n)

def interval (p : ℚ × ℚ) : Set ℝ := Icc (p.1 : ℝ) (p.2 : ℝ)

def ambient : Set Point := {p | ∀ n, p.2 ∈ interval (bounds p.1 n)}

def rationalHeights : Set ℝ := range ((↑) : ℚ → ℝ)

def wall : Set Point :=
  {p | p ∈ ambient ∧ (FiniteCode p.1 → p.2 ∈ rationalHeights)}

def nodes : Set Point := {p | p ∈ wall ∧ FiniteCode p.1}

def ends : Set Point := {p | p ∈ ambient ∧ ¬ FiniteCode p.1}

theorem cut_subset (d : Fin 3) {p : ℚ × ℚ} (h : p.1 ≤ p.2) :
    interval (cut d p) ⊆ interval p := by
  have hr : (p.1 : ℝ) ≤ p.2 := by exact_mod_cast h
  unfold cut
  split_ifs
  · exact Subset.rfl
  · intro x hx
    simp [interval] at hx ⊢
    constructor <;> linarith
  · intro x hx
    simp [interval] at hx ⊢
    constructor <;> linarith

theorem bounds_strict (b : Code) (n : ℕ) : (bounds b n).1 < (bounds b n).2 := by
  induction n with
  | zero => norm_num [bounds]
  | succ n ih =>
    simp only [bounds, cut]
    split_ifs <;> linarith

theorem bounds_antitone (b : Code) : Antitone (fun n => interval (bounds b n)) :=
  antitone_nat_of_succ_le fun n => cut_subset (b n) (bounds_strict b n).le

theorem bounds_congr {b c : Code} {n : ℕ} (h : ∀ i < n, b i = c i) :
    bounds b n = bounds c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bounds]
    rw [h n (by omega), ih (fun i hi => h i (by omega))]

theorem bounds_stop {b : Code} {n : ℕ} (h : ∀ j ≥ n, b j = 0)
    {m : ℕ} (hm : n ≤ m) : bounds b m = bounds b n := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => simp [bounds, cut, h m hm, ih]

theorem mem_ambient_stop {b : Code} {n : ℕ} (h : ∀ j ≥ n, b j = 0) {t : ℝ} :
    (b, t) ∈ ambient ↔ t ∈ interval (bounds b n) := by
  refine ⟨fun hp => hp n, fun ht m => ?_⟩
  rcases le_total m n with hm | hm
  · exact bounds_antitone b hm ht
  · rwa [bounds_stop h hm]

theorem update_stop {b : Code} {j : ℕ} (h : ∀ i ≥ j, b i = 0) (d : Fin 3) :
    ∀ i ≥ j + 1, Function.update b j d i = 0 := by
  intro i hi
  rw [Function.update_of_ne (by omega : i ≠ j)]
  exact h i (by omega)

theorem mem_ambient_update {b : Code} {n j : ℕ} (h : ∀ i ≥ n, b i = 0)
    (hj : n ≤ j) (d : Fin 3) {t : ℝ} :
    (Function.update b j d, t) ∈ ambient ↔ t ∈ interval (cut d (bounds b n)) := by
  rw [mem_ambient_stop (update_stop (fun i hi => h i (hj.trans hi)) d),
    bounds, Function.update_self, bounds_congr (c := b)
      (fun i hi => Function.update_of_ne (by omega : i ≠ j) d b), bounds_stop h hj]

theorem exists_child {p : ℚ × ℚ} {t : ℝ} (ht : t ∈ interval p) :
    ∃ d : Fin 3, d ≠ 0 ∧ t ∈ interval (cut d p) := by
  by_cases hh : t ≤ (((p.1 + p.2) / 2 : ℚ) : ℝ)
  · exact ⟨1, by decide, by simpa [cut, interval] using And.intro ht.1 hh⟩
  · exact ⟨2, by decide, by simpa [cut, interval] using And.intro (le_of_not_ge hh) ht.2⟩

theorem update_tendsto (b : Code) (d : Fin 3) (t : ℝ) (k : ℕ) :
    Tendsto (fun j => (Function.update b (k + j) d, t)) atTop (nhds (b, t)) := by
  refine (tendsto_pi_nhds.mpr fun i => ?_).prodMk_nhds tendsto_const_nhds
  exact tendsto_atTop_of_eventually_const (i₀ := i + 1)
    fun j hj => Function.update_of_ne (by omega : i ≠ k + j) d b

theorem bounds_continuous (n : ℕ) :
    @Continuous Code (ℚ × ℚ) inferInstance ⊥ (bounds · n) := by
  letI : TopologicalSpace (ℚ × ℚ) := ⊥
  letI : DiscreteTopology (ℚ × ℚ) := ⟨rfl⟩
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change @Continuous Code (ℚ × ℚ) inferInstance ⊥
      (fun b : Code => cut (b n) (bounds b n))
    exact (continuous_of_discreteTopology : Continuous (fun p : Fin 3 × (ℚ × ℚ) =>
      cut p.1 p.2)).comp ((continuous_apply n).prodMk ih)

theorem ambient_closed : IsClosed ambient := by
  have he (f : ℚ × ℚ → ℝ) (n : ℕ) : Continuous (fun b : Code => f (bounds b n)) := by
    letI : TopologicalSpace (ℚ × ℚ) := ⊥
    letI : DiscreteTopology (ℚ × ℚ) := ⟨rfl⟩
    exact (continuous_of_discreteTopology : Continuous f).comp (bounds_continuous n)
  have heq : ambient = ⋂ n : ℕ, {p : Point | p.2 ∈ interval (bounds p.1 n)} := by
    ext p
    simp [ambient]
  rw [heq]
  exact isClosed_iInter fun n =>
    (isClosed_le ((he (fun p => p.1) n).comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd ((he (fun p => p.2) n).comp continuous_fst))

theorem ambient_compact : IsCompact ambient := by
  apply (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    ambient_closed
  intro p hp
  exact ⟨mem_univ _, by simpa [interval, bounds] using hp 0⟩

theorem finiteCode_countable : Set.Countable {b : Code | FiniteCode b} := by
  apply Countable.mono (s₂ := ⋃ n : ℕ, range
    (fun f : Fin n → Fin 3 => fun j : ℕ => if hj : j < n then f ⟨j, hj⟩ else 0))
  · rintro b ⟨n, hn⟩
    refine mem_iUnion.mpr ⟨n, fun i => b i, ?_⟩
    funext j
    change (if hj : j < n then b j else 0) = b j
    split_ifs with hj
    · rfl
    · exact (hn j (by omega)).symm
  · exact countable_iUnion fun _ => countable_range _

theorem nodes_countable : nodes.Countable := by
  apply (finiteCode_countable.prod (countable_range ((↑) : ℚ → ℝ))).mono
  intro p hp
  exact ⟨hp.2, hp.1.2 hp.2⟩


theorem ends_subset_wall : ends ⊆ wall :=
  fun _ hp => ⟨hp.1, fun h => (hp.2 h).elim⟩

theorem ambient_ends_dense :
    Dense {p : ambient | p.val ∈ ends} := by
  letI : CompactSpace ambient := isCompact_iff_compactSpace.mp ambient_compact
  let opens (n : ℕ) : Set ambient := {p | ∃ j ≥ n, p.val.1 j ≠ 0}
  have hopen (n : ℕ) : IsOpen (opens n) := by
    have heq : opens n = ⋃ j : ℕ, ⋃ (_ : n ≤ j),
        {p : ambient | p.val.1 j ≠ 0} := by ext; simp [opens]
    rw [heq]
    apply isOpen_iUnion
    intro j
    apply isOpen_iUnion
    intro _
    have hc : Continuous (fun p : ambient => p.val.1 j) :=
      (continuous_apply j).comp (continuous_fst.comp continuous_subtype_val)
    exact (isOpen_discrete {d : Fin 3 | d ≠ 0}).preimage hc
  have hdense (n : ℕ) : Dense (opens n) := by
    intro p
    by_cases hp : p ∈ opens n
    · exact subset_closure hp
    · have hstop : ∀ j ≥ n, p.val.1 j = 0 := by
        intro j hj
        by_contra h
        exact hp ⟨j, hj, h⟩
      obtain ⟨d, hd, ht⟩ := exists_child (p.property n)
      let f (j : ℕ) : ambient := ⟨(Function.update p.val.1 (n + j) d, p.val.2),
        (mem_ambient_update hstop (by omega) d).mpr ht⟩
      have hf : Tendsto f atTop (nhds p) := tendsto_subtype_rng.mpr
        (update_tendsto p.val.1 d p.val.2 n)
      apply mem_closure_of_tendsto hf
      exact Eventually.of_forall fun j =>
        ⟨n + j, by omega, by simpa [f] using hd⟩
  have heq : {p : ambient | p.val ∈ ends} = ⋂ n, opens n := by
    ext p
    change (p.val ∈ ambient ∧ ¬ ∃ n : ℕ, ∀ j ≥ n, p.val.1 j = 0) ↔ _
    simp [p.property, opens, not_exists, not_forall]
  rw [heq]
  exact dense_iInter_of_isOpen hopen hdense

theorem closure_ends : closure ends = ambient := by
  apply Subset.antisymm (closure_minimal (fun _ hp => hp.1) ambient_closed)
  intro p hp
  have hc := ambient_ends_dense (⟨p, hp⟩ : ambient)
  rw [closure_subtype] at hc
  exact closure_mono (by
    rintro _ ⟨q, hq, rfl⟩
    exact hq) hc

theorem closure_wall : closure wall = ambient :=
  Subset.antisymm (closure_minimal (fun _ hp => hp.1) ambient_closed)
    (closure_ends ▸ closure_mono ends_subset_wall)

def width (p : ℚ × ℚ) : ℝ := (p.2 : ℝ) - (p.1 : ℝ)

theorem width_cut (d : Fin 3) (p : ℚ × ℚ) :
    width (cut d p) = if d = 0 then width p else width p / 2 := by
  simp only [cut, width]
  split_ifs <;> push_cast <;> ring

theorem end_fiber_unique {b : Code} (hb : ¬ FiniteCode b) {s t : ℝ}
    (hs : (b, s) ∈ ambient) (ht : (b, t) ∈ ambient) : s = t := by
  by_contra hne
  let d : ℝ := |s - t|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hlo (n : ℕ) : d ≤ width (bounds b n) := by
    have hn₁ := hs n
    have hn₂ := ht n
    change (↑(bounds b n).1 : ℝ) ≤ s ∧ s ≤ (↑(bounds b n).2 : ℝ) at hn₁
    change (↑(bounds b n).1 : ℝ) ≤ t ∧ t ≤ (↑(bounds b n).2 : ℝ) at hn₂
    unfold width
    exact abs_le.mpr ⟨by linarith [hn₁.1, hn₂.2], by linarith [hn₁.2, hn₂.1]⟩
  let widths := range (fun n => width (bounds b n))
  have hnonempty : widths.Nonempty := ⟨_, mem_range_self 0⟩
  have hbound : BddBelow widths := ⟨d, by rintro _ ⟨n, rfl⟩; exact hlo n⟩
  let a := sInf widths
  have ha : d ≤ a := le_csInf hnonempty (by rintro _ ⟨n, rfl⟩; exact hlo n)
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_csInf_lt hnonempty
    (show a < a + d by linarith)
  have hdecr : Antitone (fun n => width (bounds b n)) := by
    apply antitone_nat_of_succ_le
    intro m
    rw [bounds, width_cut]
    split_ifs
    · exact le_rfl
    · linarith [hlo m]
  obtain ⟨j, hj, hj'⟩ : ∃ j ≥ n, b j ≠ 0 := by
    by_contra! h
    exact hb ⟨n, h⟩
  have hjnext : a ≤ width (bounds b (j + 1)) := csInf_le hbound (mem_range_self _)
  rw [bounds, width_cut, if_neg hj'] at hjnext
  linarith [hdecr hj]

def ZeroAt {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∀ V : Set X, IsOpen V → x ∈ V → ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ U ⊆ V

theorem zero_pullback {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsEmbedding f) {x : X} (hx : ZeroAt (f x)) :
    ZeroAt x := by
  intro V hV hxV
  obtain ⟨W, hW, rfl⟩ := hf.isInducing.isOpen_iff.mp hV
  obtain ⟨U, hU, hfx, hUW⟩ := hx W hW hxV
  exact ⟨f ⁻¹' U, hU.preimage hf.continuous, hfx, preimage_mono hUW⟩

theorem open_rectangle {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} {V : Set (X × Y)} (hV : IsOpen V) (hp : (x, y) ∈ V) :
    ∃ U W, IsOpen U ∧ IsOpen W ∧ x ∈ U ∧ y ∈ W ∧ U ×ˢ W ⊆ V := by
  have hn := hV.mem_nhds hp
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hn
  obtain ⟨U, hU, W, hW, hsub⟩ := hn
  obtain ⟨U', hU', hoU, hx⟩ := mem_nhds_iff.mp hU
  obtain ⟨W', hW', hoW, hy⟩ := mem_nhds_iff.mp hW
  exact ⟨U', W', hoU, hoW, hx, hy, fun p hp => hsub ⟨hU' hp.1, hW' hp.2⟩⟩

theorem zero_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (hx : ZeroAt x) (hy : ZeroAt y) : ZeroAt (x, y) := by
  intro V hV hp
  obtain ⟨U, W, hU, hW, hxU, hyW, hsub⟩ := open_rectangle hV hp
  obtain ⟨U', hcU, hx', hU'⟩ := hx U hU hxU
  obtain ⟨W', hcW, hy', hW'⟩ := hy W hW hyW
  exact ⟨U' ×ˢ W', ⟨hcU.1.prod hcW.1, hcU.2.prod hcW.2⟩, ⟨hx', hy'⟩,
    fun p hp => hsub ⟨hU' hp.1, hW' hp.2⟩⟩

theorem zero_code (b : Code) : ZeroAt b := by
  intro U hU hb
  have hn := hU.mem_nhds hb
  rw [nhds_pi, Filter.mem_pi] at hn
  obtain ⟨J, hJ, V, hV, hsub⟩ := hn
  exact ⟨J.pi V, ⟨isClosed_set_pi (fun i _ => isClosed_discrete (V i)),
    isOpen_set_pi hJ (fun i _ => isOpen_discrete (V i))⟩,
    fun i _ => mem_of_mem_nhds (hV i), hsub⟩

theorem zero_ends (p : wall) (hp : p.val ∈ ends) : ZeroAt p := by
  intro V hV hpV
  obtain ⟨U, hU, rfl⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hV
  let bad := Prod.fst '' (ambient \ U)
  have hbad : IsClosed bad := ((ambient_compact.diff hU).image continuous_fst).isClosed
  have hpbad : p.val.1 ∈ badᶜ := by
    rintro ⟨q, hq, hqeq⟩
    have hq' : (p.val.1, q.2) ∈ ambient := by simpa only [← hqeq, Prod.eta] using hq.1
    have heq := end_fiber_unique hp.2 hq' hp.1
    have : q = p.val := Prod.ext hqeq heq
    exact hq.2 (this ▸ hpV)
  obtain ⟨C, hC, hpC, hsub⟩ := zero_code p.val.1 badᶜ hbad.isOpen_compl hpbad
  refine ⟨(fun q : wall => q.val.1) ⁻¹' C,
    hC.preimage (continuous_fst.comp continuous_subtype_val), hpC, ?_⟩
  intro q hq
  by_contra hnU
  exact hsub hq ⟨q.val, ⟨q.property.1, hnU⟩, rfl⟩


theorem wall_decomposition : wall = nodes ∪ ends := by
  ext p
  constructor
  · intro hp
    by_cases hf : FiniteCode p.1
    · exact Or.inl ⟨hp, hf⟩
    · exact Or.inr ⟨hp.1, hf⟩
  · rintro (hp | hp)
    · exact hp.1
    · exact ends_subset_wall hp

theorem node_other {p : Point} (hp : p ∈ nodes) :
    ∃ q ∈ nodes, q.1 = p.1 ∧ q ≠ p := by
  obtain ⟨n, hn⟩ := hp.2
  have hlt : ((bounds p.1 n).1 : ℝ) < ((bounds p.1 n).2 : ℝ) := by
    exact_mod_cast bounds_strict p.1 n
  have he (r : ℚ) (hr : (r : ℝ) ∈ interval (bounds p.1 n)) :
      (p.1, (r : ℝ)) ∈ nodes :=
    ⟨⟨(mem_ambient_stop hn).mpr hr, fun _ => mem_range_self r⟩, ⟨n, hn⟩⟩
  by_cases h : ((bounds p.1 n).1 : ℝ) = p.2
  · exact ⟨_, he _ ⟨hlt.le, le_rfl⟩, rfl, fun heq =>
      hlt.ne (h.trans (congrArg Prod.snd heq).symm)⟩
  · exact ⟨_, he _ ⟨le_rfl, hlt.le⟩, rfl, fun heq => h (congrArg Prod.snd heq)⟩

theorem nodes_nonempty : nodes.Nonempty := by
  have h : ∀ j ≥ (0 : ℕ), (fun _ : ℕ => (0 : Fin 3)) j = 0 := fun _ _ => rfl
  refine ⟨(fun _ => 0, (0 : ℚ)), ⟨(mem_ambient_stop h).mpr ?_, fun _ =>
    mem_range_self (0 : ℚ)⟩, ⟨0, h⟩⟩
  simp [interval, bounds]

def nodeAt (b : Code) (n : ℕ) (h : ∀ j ≥ n, b j = 0) (t : ℝ)
    (ht : t ∈ interval (bounds b n)) (hr : t ∈ rationalHeights) : wall :=
  ⟨(b, t), (mem_ambient_stop h).mpr ht, fun _ => hr⟩

theorem no_node_split (U : Set wall) (hU : IsClopen U) :
    ∀ (b : Code) (n : ℕ) (_hn : ∀ j ≥ n, b j = 0) (p q : wall),
      p.val.1 = b → q.val.1 = b → p ∈ U → q ∉ U → False := by
  let S : Set Code := {b | ∃ n : ℕ, (∀ j ≥ n, b j = 0) ∧
    ∃ p q : wall, p.val.1 = b ∧ q.val.1 = b ∧ p ∈ U ∧ q ∉ U}
  have hperfect : Preperfect S := by
    rintro b ⟨n, hn, p, q, hp, hq, hpU, hqU⟩
    let a := bounds b n
    let m : ℚ := (a.1 + a.2) / 2
    have ha := bounds_strict b n
    have hma : (m : ℝ) ∈ interval a := by
      have h₁ : a.1 ≤ m := by dsimp [m]; linarith
      have h₂ : m ≤ a.2 := by dsimp [m]; linarith
      exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
    let mid := nodeAt b n hn (m : ℝ) hma (mem_range_self m)
    have hchild (r : wall) (hr : r.val.1 = b) :
        ∃ d : Fin 3, d ≠ 0 ∧ r.val.2 ∈ interval (cut d a) ∧
          (m : ℝ) ∈ interval (cut d a) := by
      have ht : r.val.2 ∈ interval a := by simpa only [a, ← hr] using r.property.1 n
      by_cases hle : r.val.2 ≤ (m : ℝ)
      · exact ⟨1, by decide, by simpa [cut, interval, m] using And.intro ht.1 hle,
          by simpa [cut, interval, m] using And.intro hma.1 (le_refl (m : ℝ))⟩
      · refine ⟨2, by decide, ?_, ?_⟩
        · simpa [cut, interval, m] using And.intro (le_of_not_ge hle) ht.2
        · simpa [cut, interval, m] using And.intro (le_refl (m : ℝ)) hma.2
    have hpair : ∃ (d : Fin 3) (r s : wall), d ≠ 0 ∧
        r.val.1 = b ∧ s.val.1 = b ∧ r ∈ U ∧ s ∉ U ∧
        r.val.2 ∈ interval (cut d a) ∧ s.val.2 ∈ interval (cut d a) := by
      by_cases hm : mid ∈ U
      · obtain ⟨d, hd, hq', hm'⟩ := hchild q hq
        exact ⟨d, mid, q, hd, rfl, hq, hm, hqU, hm', hq'⟩
      · obtain ⟨d, hd, hp', hm'⟩ := hchild p hp
        exact ⟨d, p, mid, hd, hp, rfl, hpU, hm, hp', hm'⟩
    obtain ⟨d, r, s, hd, hr, hs, hrU, hsU, hrt, hst⟩ := hpair
    let c (j : ℕ) := Function.update b (n + j) d
    have hcstop (j : ℕ) : ∀ i ≥ n + j + 1, c j i = 0 :=
      update_stop (fun i hi => hn i (by omega)) d
    let lift (v : wall) (hv : v.val.1 = b) (ht : v.val.2 ∈ interval (cut d a))
        (j : ℕ) : wall :=
      ⟨(c j, v.val.2), (mem_ambient_update hn (by omega) d).mpr ht,
        fun _ => v.property.2 (hv ▸ ⟨n, hn⟩)⟩
    have hlim (v : wall) (hv : v.val.1 = b) (ht : v.val.2 ∈ interval (cut d a)) :
        Tendsto (lift v hv ht) atTop (nhds v) := by
      apply tendsto_subtype_rng.mpr
      simpa only [lift, c, ← hv, Prod.eta] using update_tendsto b d v.val.2 n
    have hmem := (hlim r hr hrt).eventually (hU.2.mem_nhds hrU)
    have hnot := (hlim s hs hst).eventually (hU.1.isOpen_compl.mem_nhds hsU)
    have hc : Tendsto c atTop (nhds b) :=
      continuous_fst.continuousAt.tendsto.comp (update_tendsto b d (0 : ℝ) n)
    apply accPt_iff_frequently.mpr
    apply hc.frequently
    apply Eventually.frequently
    filter_upwards [hmem, hnot] with j hjr hjs
    refine ⟨?_, n + j + 1, hcstop j, lift r hr hrt j, lift s hs hst j,
      rfl, rfl, hjr, hjs⟩
    intro heq
    apply hd
    simpa [c, hn (n + j) (by omega)] using congrFun heq (n + j)
  let A := closure (Subtype.val '' U : Set Point)
  let B := closure (Subtype.val '' Uᶜ : Set Point)
  have hcover : ambient ⊆ A ∪ B := by
    change ambient ⊆ closure (Subtype.val '' U) ∪ closure (Subtype.val '' Uᶜ)
    rw [← closure_union, ← image_union, union_compl_self]
    have heq : Subtype.val '' (univ : Set wall) = wall := by ext; simp
    rw [heq, closure_wall]
  have hleft (p : wall) (hp : p ∈ U) : p.val ∉ B := by
    intro hb
    have hb' : p ∈ closure Uᶜ := closure_subtype.mpr hb
    rw [hU.2.isClosed_compl.closure_eq] at hb'
    exact hb' hp
  have hright (p : wall) (hp : p ∉ U) : p.val ∉ A := by
    intro ha
    have ha' : p ∈ closure U := closure_subtype.mpr ha
    rw [hU.1.closure_eq] at ha'
    exact hp ha'
  have hproj : S ⊆ Prod.fst '' (A ∩ B) := by
    rintro b ⟨n, hn, p, q, hp, hq, hpU, hqU⟩
    let I := Prod.mk b '' interval (bounds b n)
    have hI : I ⊆ ambient := by
      rintro _ ⟨t, ht, rfl⟩
      exact (mem_ambient_stop hn).mpr ht
    have hpI (r : wall) (hr : r.val.1 = b) : r.val ∈ I := by
      refine ⟨r.val.2, ?_, Prod.ext hr.symm rfl⟩
      simpa only [← hr] using r.property.1 n
    have hpc : IsPreconnected I :=
      isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn
    by_contra hb
    have hu : I ⊆ Aᶜ ∪ Bᶜ := by
      intro x hx
      by_contra h
      have hxA : x ∈ A := by by_contra hn; exact h (Or.inl hn)
      have hxB : x ∈ B := by by_contra hn; exact h (Or.inr hn)
      exact hb ⟨x, ⟨hxA, hxB⟩, by obtain ⟨t, _, rfl⟩ := hx; rfl⟩
    obtain ⟨x, hx, hxA, hxB⟩ := hpc Aᶜ Bᶜ isClosed_closure.isOpen_compl
      isClosed_closure.isOpen_compl hu
      ⟨q.val, hpI q hq, hright q hqU⟩ ⟨p.val, hpI p hp, hleft p hpU⟩
    exact (hcover (hI hx)).elim hxA hxB
  have hAB : A ∩ B ⊆ ambient := fun p hp =>
    closure_minimal (by rintro _ ⟨q, _, rfl⟩; exact q.property.1) ambient_closed hp.1
  have hcompact : IsCompact (A ∩ B) :=
    ambient_compact.of_isClosed_subset (isClosed_closure.inter isClosed_closure) hAB
  have hfinite : Prod.fst '' (A ∩ B) ⊆ {b : Code | FiniteCode b} := by
    rintro b ⟨p, hp, rfl⟩
    by_contra h
    let q : wall := ⟨p, ends_subset_wall ⟨hAB hp, h⟩⟩
    by_cases hq : q ∈ U
    · exact hleft q hq hp.2
    · exact hright q hq hp.1
  have hcount : (closure S).Countable := finiteCode_countable.mono
    ((closure_minimal hproj (hcompact.image continuous_fst).isClosed).trans hfinite)
  intro b n hn p q hp hq hpU hqU
  have hnonempty : (closure S).Nonempty :=
    ⟨b, subset_closure ⟨n, hn, p, q, hp, hq, hpU, hqU⟩⟩
  letI : Countable (closure S) := hcount.to_subtype
  letI : CompactSpace (closure S) := isCompact_iff_compactSpace.mp
    (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))
  have hdense (z : closure S) : Dense ({z}ᶜ : Set (closure S)) := by
    intro w
    by_cases hw : w = z
    · subst w
      apply closure_subtype.mpr
      apply mem_closure_iff_nhds.mpr
      intro V hV
      by_contra hn
      have hf := accPt_iff_frequently.mp (hperfect.perfect_closure.acc z.val z.property)
      apply hf
      filter_upwards [hV] with y hyV
      rintro ⟨hne, hy⟩
      exact hn ⟨y, hyV, ⟨⟨y, hy⟩, fun h => hne (congrArg Subtype.val h), rfl⟩⟩
    · exact subset_closure hw
  have hd := dense_iInter_of_isOpen (fun z : closure S =>
    (isClosed_singleton (x := z)).isOpen_compl) hdense
  have he : (⋂ z : closure S, ({z}ᶜ : Set (closure S))) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact (mem_iInter.mp hz z) (mem_singleton z)
  rw [he] at hd
  obtain ⟨z, hz⟩ := hnonempty
  simpa using hd ⟨z, hz⟩

theorem ends_dense_in_wall : Dense {p : wall | p.val ∈ ends} := by
  intro p
  apply closure_subtype.mpr
  have heq : Subtype.val '' {p : wall | p.val ∈ ends} = ends := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hx
      exact ⟨⟨x, ends_subset_wall hx⟩, hx, rfl⟩
  rw [heq, closure_ends]
  exact p.property.1

theorem exists_traces :
    ∃ B : Set Point, B ⊆ ends ∧ B.Countable ∧ Dense {p : wall | p.val ∈ B} := by
  obtain ⟨T, hT, hcount, hd⟩ := ends_dense_in_wall.exists_countable_dense_subset
  refine ⟨Subtype.val '' T, ?_, hcount.image _, hd.mono ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hT hp
  · intro p hp
    exact ⟨p, hp, rfl⟩

theorem pick_outside {D : Set ℝ} (hD : D.Countable) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Ioo a b, r ∉ D := by
  have hd := hD.dense_compl ℝ
  obtain ⟨r, hr, hr'⟩ := mem_closure_iff.mp (hd ((a + b) / 2)) (Ioo a b) isOpen_Ioo
    ⟨by linarith, by linarith⟩
  exact ⟨r, hr, hr'⟩

theorem zero_countable {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [Countable X]
    (x : X) : ZeroAt x := by
  letI : MetricSpace X := metrizableSpaceMetric X
  intro V hV hx
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hV x hx
  obtain ⟨r, hr, hr'⟩ := pick_outside (countable_range (fun y : X => dist y x)) hε
  refine ⟨Metric.ball x r, isClopen_iff_frontier_eq_empty.mpr ?_,
    Metric.mem_ball_self hr.1, (Metric.ball_subset_ball hr.2.le).trans hsub⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact hr' ⟨y, Metric.frontier_ball_subset_sphere hy⟩

theorem zero_clopen {X : Type*} [TopologicalSpace X] {C : Set X} (hC : IsClopen C)
    (x : C) (hx : ZeroAt x) : ZeroAt x.val := by
  intro V hV hxV
  obtain ⟨U, hU, hxU, hsub⟩ :=
    hx (Subtype.val ⁻¹' V) (hV.preimage continuous_subtype_val) hxV
  exact ⟨Subtype.val '' U, ⟨hC.1.isClosedEmbedding_subtypeVal.isClosedMap U hU.1,
    hC.2.isOpenEmbedding_subtypeVal.isOpenMap U hU.2⟩,
    mem_image_of_mem _ hxU, by rintro _ ⟨y, hy, rfl⟩; exact hsub hy⟩

def spaceSet (B : Set Point) : Set (Point × Point) :=
  (wall ×ˢ nodes) ∪ (B ×ˢ ends)

abbrev Space (B : Set Point) := ↥(spaceSet B)

def layerOne (B : Set Point) : Set (Space B) := {x | x.val.2 ∈ nodes}

def layerTwo (B : Set Point) : Set (Space B) :=
  {x | x.val.1 ∈ nodes ∧ x.val.2 ∈ nodes}

theorem mem_wall_pair {B : Set Point} (hB : B ⊆ ends) (x : Space B) :
    x.val.1 ∈ wall ∧ x.val.2 ∈ wall := by
  rcases x.property with h | h
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨ends_subset_wall (hB h.1), ends_subset_wall h.2⟩

theorem zero_space_iff {B : Set Point} (hB : B ⊆ ends)
    (hd : Dense {p : wall | p.val ∈ B}) (x : Space B) :
    ZeroAt x ↔ x.val.2 ∉ nodes := by
  constructor
  · intro hz hx
    obtain ⟨q, hq, heq, hne⟩ := node_other hx
    let x' : Space B := ⟨(x.val.1, q), Or.inl ⟨(mem_wall_pair hB x).1, hq⟩⟩
    have hxx' : x ≠ x' := fun e => hne (congrArg (fun t : Space B => t.val.2) e).symm
    obtain ⟨U, hU, hxU, hsub⟩ :=
      hz {x'}ᶜ isClosed_singleton.isOpen_compl (by simpa using hxx')
    let f (z : wall) : Space B := ⟨(z.val, x.val.2), Or.inl ⟨z.property, hx⟩⟩
    let g (z : wall) : Space B := ⟨(z.val, q), Or.inl ⟨z.property, hq⟩⟩
    have hf : Continuous f := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    have hg : Continuous g := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
    let V := f ⁻¹' U ∩ g ⁻¹' Uᶜ
    have hV : IsOpen V := (hU.2.preimage hf).inter (hU.1.isOpen_compl.preimage hg)
    let w : wall := ⟨x.val.1, (mem_wall_pair hB x).1⟩
    have hw : w ∈ V := ⟨hxU, fun h => hsub h (mem_singleton x')⟩
    obtain ⟨z, hzV, hzB⟩ := mem_closure_iff.mp (hd w) V hV hw
    let k (v : wall) : Space B := ⟨(z.val, v.val), by
      have hv := (Set.ext_iff.mp wall_decomposition v.val).mp v.property
      rcases hv with hv | hv
      · exact Or.inl ⟨z.property, hv⟩
      · exact Or.inr ⟨hzB, hv⟩⟩
    have hk : Continuous k := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    obtain ⟨n, hn⟩ := hx.2
    exact no_node_split (k ⁻¹' U) (hU.preimage hk) x.val.2.1 n hn
      ⟨x.val.2, hx.1⟩ ⟨q, hq.1⟩ rfl heq hzV.1 hzV.2
  · intro hx
    have hp : x.val ∈ B ×ˢ ends := x.property.resolve_left (fun h => hx h.2)
    let f (x : Space B) : wall × wall :=
      (⟨x.val.1, (mem_wall_pair hB x).1⟩, ⟨x.val.2, (mem_wall_pair hB x).2⟩)
    have hf : Topology.IsEmbedding f :=
      (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal).of_comp_iff.mp
        Topology.IsEmbedding.subtypeVal
    exact zero_pullback hf (zero_prod (zero_ends (f x).1 (hB hp.1)) (zero_ends (f x).2 hp.2))

theorem zero_layerOne_iff {B : Set Point} (hB : B ⊆ ends) (x : layerOne B) :
    ZeroAt x ↔ x.val.val.1 ∉ nodes := by
  constructor
  · intro hz hx
    obtain ⟨q, hq, heq, hne⟩ := node_other hx
    let f (p : wall) : layerOne B :=
      ⟨⟨(p.val, x.val.val.2), Or.inl ⟨p.property, x.property⟩⟩, x.property⟩
    have hf : Continuous f :=
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _
    let x' := f ⟨q, hq.1⟩
    have hne' : x ≠ x' := fun e => hne (congrArg (fun t : layerOne B => t.val.val.1) e).symm
    obtain ⟨U, hU, hxU, hsub⟩ :=
      hz {x'}ᶜ isClosed_singleton.isOpen_compl (by simpa using hne')
    obtain ⟨n, hn⟩ := hx.2
    exact no_node_split (f ⁻¹' U) (hU.preimage hf) x.val.val.1.1 n hn
      ⟨x.val.val.1, hx.1⟩ ⟨q, hq.1⟩ rfl heq hxU (fun h => hsub h (mem_singleton x'))
  · intro hx
    let f (p : layerOne B) : wall × nodes :=
      (⟨p.val.val.1, (mem_wall_pair hB p.val).1⟩, ⟨p.val.val.2, p.property⟩)
    have hf : Topology.IsEmbedding f :=
      (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal).of_comp_iff.mp
        (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
    have hp : x.val.val.1 ∈ ends := by
      have h := (Set.ext_iff.mp wall_decomposition x.val.val.1).mp (mem_wall_pair hB x.val).1
      exact h.resolve_left hx
    letI : Countable nodes := nodes_countable.to_subtype
    exact zero_pullback hf (zero_prod (zero_ends (f x).1 hp) (zero_countable (f x).2))

theorem zero_layerTwo {B : Set Point} (x : layerTwo B) : ZeroAt x := by
  let f (p : layerTwo B) : nodes × nodes :=
    (⟨p.val.val.1, p.property.1⟩, ⟨p.val.val.2, p.property.2⟩)
  have hf : Topology.IsEmbedding f :=
    (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal).of_comp_iff.mp
      (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
  letI : Countable nodes := nodes_countable.to_subtype
  exact zero_pullback hf (zero_prod (zero_countable (f x).1) (zero_countable (f x).2))

theorem layerTwo_nonempty (B : Set Point) : (layerTwo B).Nonempty := by
  obtain ⟨p, hp⟩ := nodes_nonempty
  exact ⟨⟨(p, p), Or.inl ⟨hp.1, hp⟩⟩, hp, hp⟩


theorem dimLT_one_of_zero {X : Type*} [TopologicalSpace X] (h : ∀ x : X, ZeroAt x) :
    HasSmallInductiveDimensionLT X 1 := by
  apply HasSmallInductiveDimensionLT.succ 0 {U : Set X | IsClopen U}
  · apply isTopologicalBasis_of_isOpen_of_nhds
    · exact fun _ hU => hU.2
    · intro x U hx hU
      exact h x U hU hx
  · intro U hU
    letI : IsEmpty (frontier U) :=
      Set.isEmpty_coe_sort.mpr (isClopen_iff_frontier_eq_empty.mp hU)
    exact .zero

theorem zero_of_dimLT_one {X : Type*} [TopologicalSpace X]
    (h : HasSmallInductiveDimensionLT X 1) (x : X) : ZeroAt x := by
  cases h with
  | succ _ b hb hfront =>
    intro V hV hx
    obtain ⟨U, hU, hxU, hUV⟩ := hb.exists_subset_of_mem_open hx hV
    have hh := hfront U hU
    cases hh
    exact ⟨U, isClopen_iff_frontier_eq_empty.mpr (Set.isEmpty_coe_sort.mp inferInstance),
      hxU, hUV⟩

theorem point_box {D : Set ℝ} (hD : D.Countable) (p : Point) {V : Set Point}
    (hV : IsOpen V) (hp : p ∈ V) :
    ∃ (C : Set Code) (a b : ℝ), IsClopen C ∧ a ∉ D ∧ b ∉ D ∧
      p ∈ C ×ˢ Ioo a b ∧ C ×ˢ Ioo a b ⊆ V := by
  obtain ⟨U, W, hU, hW, hpU, hpW, hsub⟩ := open_rectangle hV hp
  obtain ⟨C, hC, hpC, hCU⟩ := zero_code p.1 U hU hpU
  obtain ⟨l, u, hlu, hW'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hW.mem_nhds hpW)
  obtain ⟨a, ha, haD⟩ := pick_outside hD hlu.1
  obtain ⟨b, hb, hbD⟩ := pick_outside hD hlu.2
  exact ⟨C, a, b, hC, haD, hbD, ⟨hpC, ha.2, hb.1⟩,
    fun x hx => hsub ⟨hCU hx.1, hW' ⟨ha.1.trans hx.2.1, hx.2.2.trans hb.2⟩⟩⟩

def edge (a b : ℝ) : Set ℝ := {a} ∪ {b}

theorem edge_closed (a b : ℝ) : IsClosed (edge a b) :=
  isClosed_singleton.union isClosed_singleton

theorem edge_countable (a b : ℝ) : Set.Countable (edge a b) :=
  (countable_singleton a).union (countable_singleton b)

theorem frontier_box {B : Set Point} (hB : B.Countable)
    {C D : Set Code} (hC : IsClopen C) (hD : IsClopen D)
    {a b c d : ℝ} (ha : a ∉ Prod.snd '' B) (hb : b ∉ Prod.snd '' B)
    (hc : c ∉ rationalHeights) (hd : d ∉ rationalHeights) :
    HasSmallInductiveDimensionLT
      (frontier (Subtype.val ⁻¹' ((C ×ˢ Ioo a b) ×ˢ (D ×ˢ Ioo c d)) : Set (Space B))) 1 := by
  let U : Set (Space B) := Subtype.val ⁻¹' ((C ×ˢ Ioo a b) ×ˢ (D ×ˢ Ioo c d))
  let F := frontier U
  let V : Set F := {p | p.val.val.1.2 ∈ edge a b}
  let H : Set F := {p | p.val.val.2.2 ∈ edge c d}
  have ho : IsOpen U := ((hC.2.prod isOpen_Ioo).prod (hD.2.prod isOpen_Ioo)).preimage
    continuous_subtype_val
  have hclosed : IsClosed
      (Subtype.val ⁻¹' ((C ×ˢ Icc a b) ×ˢ (D ×ˢ Icc c d)) : Set (Space B)) :=
    ((hC.1.prod isClosed_Icc).prod (hD.1.prod isClosed_Icc)).preimage continuous_subtype_val
  have hcl := closure_minimal
    (show U ⊆ Subtype.val ⁻¹' ((C ×ˢ Icc a b) ×ˢ (D ×ˢ Icc c d)) from
      fun _ hp => ⟨⟨hp.1.1, hp.1.2.1.le, hp.1.2.2.le⟩, ⟨hp.2.1, hp.2.2.1.le, hp.2.2.2.le⟩⟩)
    hclosed
  have hcover (p : F) : p ∈ V ∨ p ∈ H := by
    have h := hcl (frontier_subset_closure p.property)
    have h₀ : p.val ∉ U := by
      have hp : p.val ∈ frontier U := p.property
      rw [ho.frontier_eq] at hp
      exact hp.2
    by_contra! hnot
    have hv (r : ℝ) (hr : r ∈ edge a b) : p.val.val.1.2 ≠ r := by
      intro he
      apply hnot.1
      change p.val.val.1.2 ∈ edge a b
      rwa [he]
    have hh (r : ℝ) (hr : r ∈ edge c d) : p.val.val.2.2 ≠ r := by
      intro he
      apply hnot.2
      change p.val.val.2.2 ∈ edge c d
      rwa [he]
    exact h₀ ⟨⟨h.1.1, lt_of_le_of_ne h.1.2.1 (Ne.symm (hv a (Or.inl rfl))),
      lt_of_le_of_ne h.1.2.2 (hv b (Or.inr rfl))⟩,
      ⟨h.2.1, lt_of_le_of_ne h.2.2.1 (Ne.symm (hh c (Or.inl rfl))),
      lt_of_le_of_ne h.2.2.2 (hh d (Or.inr rfl))⟩⟩
  have hv (p : V) : p.val.val.val.2 ∈ nodes := by
    rcases p.val.val.property with hp | hp
    · exact hp.2
    · have hmem : p.val.val.val.1.2 ∈ Prod.snd '' B := ⟨_, hp.1, rfl⟩
      rcases p.property with ha' | hb'
      · exact (ha (ha' ▸ hmem)).elim
      · exact (hb (hb' ▸ hmem)).elim
  have hh (p : H) : p.val.val.val.1 ∈ B := by
    rcases p.val.val.property with hp | hp
    · have hmem : p.val.val.val.2.2 ∈ rationalHeights := hp.2.1.2 hp.2.2
      rcases p.property with hc' | hd'
      · exact (hc (hc' ▸ hmem)).elim
      · exact (hd (hd' ▸ hmem)).elim
    · exact hp.1
  have hdis (p : F) (hpV : p ∈ V) (hpH : p ∈ H) : False := by
    have hmem : p.val.val.1.2 ∈ Prod.snd '' B := ⟨_, hh ⟨p, hpH⟩, rfl⟩
    rcases hpV with ha' | hb'
    · exact ha (ha' ▸ hmem)
    · exact hb (hb' ▸ hmem)
  have heq : Vᶜ = H := by
    ext p
    exact ⟨fun hp => (hcover p).resolve_left hp, fun hh hv => hdis p hv hh⟩
  have hVc : IsClosed V := (edge_closed a b).preimage
    (continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))
  have hHc : IsClosed H := (edge_closed c d).preimage
    (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
  have hV : IsClopen V := ⟨hVc, isClosed_compl_iff.mp (heq ▸ hHc)⟩
  have hH : IsClopen H := heq ▸ hV.compl
  apply dimLT_one_of_zero
  intro p
  letI : Countable nodes := nodes_countable.to_subtype
  letI : Countable B := hB.to_subtype
  letI : Countable (edge a b) := (edge_countable a b).to_subtype
  letI : Countable (edge c d) := (edge_countable c d).to_subtype
  rcases hcover p with hp | hp
  · let f (z : V) : (Code × edge a b) × nodes :=
      ((z.val.val.val.1.1, ⟨z.val.val.val.1.2, z.property⟩), ⟨z.val.val.val.2, hv z⟩)
    have hf : Topology.IsEmbedding f :=
      ((Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal).prodMap
        Topology.IsEmbedding.subtypeVal).of_comp_iff.mp
        (Topology.IsEmbedding.subtypeVal.comp
          (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal))
    let z : V := ⟨p, hp⟩
    exact zero_clopen hV z (zero_pullback hf
      (zero_prod (zero_prod (zero_code (f z).1.1) (zero_countable (f z).1.2))
        (zero_countable (f z).2)))
  · let f (z : H) : B × (Code × edge c d) :=
      (⟨z.val.val.val.1, hh z⟩, (z.val.val.val.2.1, ⟨z.val.val.val.2.2, z.property⟩))
    have hf : Topology.IsEmbedding f :=
      (Topology.IsEmbedding.subtypeVal.prodMap
        (Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal)).of_comp_iff.mp
        (Topology.IsEmbedding.subtypeVal.comp
          (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal))
    let z : H := ⟨p, hp⟩
    exact zero_clopen hH z (zero_pullback hf
      (zero_prod (zero_countable (f z).1)
        (zero_prod (zero_code (f z).2.1) (zero_countable (f z).2.2))))

theorem space_dim_le {B : Set Point} (hB : B.Countable) :
    HasSmallInductiveDimensionLE (Space B) 1 := by
  let base : Set (Set (Space B)) := {U | IsOpen U ∧ HasSmallInductiveDimensionLT (frontier U) 1}
  apply HasSmallInductiveDimensionLT.succ 1 base
  · apply isTopologicalBasis_of_isOpen_of_nhds (fun _ hU => hU.1)
    intro x U hx hU
    obtain ⟨V, hV, rfl⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hU
    obtain ⟨V₁, V₂, h₁, h₂, hx₁, hx₂, hsub⟩ := open_rectangle hV hx
    obtain ⟨C, a, b, hC, ha, hb, hCmem, hCsub⟩ :=
      point_box (hB.image Prod.snd) x.val.1 h₁ hx₁
    obtain ⟨D, c, d, hD, hc, hd, hDmem, hDsub⟩ :=
      point_box (countable_range ((↑) : ℚ → ℝ)) x.val.2 h₂ hx₂
    exact ⟨Subtype.val ⁻¹' ((C ×ˢ Ioo a b) ×ˢ (D ×ˢ Ioo c d)),
      ⟨((hC.2.prod isOpen_Ioo).prod (hD.2.prod isOpen_Ioo)).preimage continuous_subtype_val,
        frontier_box hB hC hD ha hb hc hd⟩,
      ⟨hCmem, hDmem⟩, fun y hy => hsub ⟨hCsub hy.1, hDsub hy.2⟩⟩
  · intro U hU
    exact hU.2

theorem kernel_one_iff {X : Type*} [TopologicalSpace X]
    (h : HasSmallInductiveDimensionLE X 1) (s : Set X) (x : X) :
    x ∈ dimensionalKernel 1 s ↔ ∃ hx : x ∈ s, ¬ ZeroAt (⟨x, hx⟩ : s) := by
  constructor
  · rintro ⟨⟨x, hx⟩, hy, rfl⟩
    exact ⟨hx, fun hz => hy.2 ⟨0, Nat.zero_lt_one,
      (mo445258_local_zero s ⟨x, hx⟩).mpr hz⟩⟩
  · rintro ⟨hx, hzero⟩
    refine ⟨⟨x, hx⟩, ⟨mo445258_local_bound h s ⟨x, hx⟩, ?_⟩, rfl⟩
    rintro ⟨k, hk, hl⟩
    have heq : k = 0 := by omega
    subst k
    exact hzero ((mo445258_local_zero s ⟨x, hx⟩).mp hl)

theorem zero_univ_iff {X : Type*} [TopologicalSpace X] (x : X) :
    ZeroAt (⟨x, mem_univ x⟩ : (univ : Set X)) ↔ ZeroAt x := by
  constructor
  · exact zero_pullback (Homeomorph.Set.univ X).symm.isEmbedding
  · intro h
    exact zero_pullback
      (Topology.IsEmbedding.subtypeVal (p := fun y : X => y ∈ (univ : Set X))) h

theorem kernel_one_preimage {X : Type*} {Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (hX : HasSmallInductiveDimensionLE X 1)
    (hY : HasSmallInductiveDimensionLE Y 1) (s : Set Y) :
    dimensionalKernel 1 (e ⁻¹' s) = e ⁻¹' dimensionalKernel 1 s := by
  let f (z : e ⁻¹' s) : s := ⟨e z.val, z.property⟩
  let g (z : s) : e ⁻¹' s := ⟨e.symm z.val, by
    change e (e.symm z.val) ∈ s
    rw [e.apply_symm_apply]
    exact z.property⟩
  have hf : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    (e.isEmbedding.comp Topology.IsEmbedding.subtypeVal)
  have hg : Topology.IsEmbedding g := Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    (e.symm.isEmbedding.comp Topology.IsEmbedding.subtypeVal)
  have hzero (z : e ⁻¹' s) : ZeroAt z ↔ ZeroAt (f z) := by
    constructor
    · intro hz
      have heq : g (f z) = z := Subtype.ext (e.symm_apply_apply z.val)
      apply zero_pullback hg
      rw [heq]
      exact hz
    · exact zero_pullback hf
  ext x
  rw [mem_preimage, kernel_one_iff hX, kernel_one_iff hY]
  constructor
  · rintro ⟨hx, hz⟩
    exact ⟨hx, fun h => hz ((hzero ⟨x, hx⟩).mpr h)⟩
  · rintro ⟨hx, hz⟩
    exact ⟨hx, fun h => hz ((hzero ⟨x, hx⟩).mp h)⟩

end Mo445258

universe u

theorem Mo445258.noStabilizationAtOne
    (h : ∀ (Y : Type u) [MetricSpace Y] [SeparableSpace Y],
      smallInductiveDimension Y = (1 : WithBot ℕ∞) →
      let K := dimensionalKernel 1 (dimensionalKernel 1 (univ : Set Y))
      dimensionalKernel 1 K = K) : False := by
  classical
  obtain ⟨B, hB, hcount, hd⟩ := Mo445258.exists_traces
  let X := Mo445258.Space B
  letI : MetricSpace X := metrizableSpaceMetric X
  have hle : HasSmallInductiveDimensionLE X 1 := Mo445258.space_dim_le hcount
  have hdim : smallInductiveDimension X = (1 : WithBot ℕ∞) := by
    apply le_antisymm (smallInductiveDimension_le_iff.mpr hle)
    apply le_of_not_gt
    intro hlt
    have hzero := (mo445258_dim_lt (X := X) 1).mp hlt
    obtain ⟨p, hp⟩ := Mo445258.layerTwo_nonempty B
    exact ((Mo445258.zero_space_iff hB hd p).mp
      (Mo445258.zero_of_dimLT_one hzero p)) hp.2
  have h₁ : dimensionalKernel 1 (univ : Set X) = Mo445258.layerOne B := by
    ext p
    rw [Mo445258.kernel_one_iff hle]
    exact ⟨fun ⟨hp, hz⟩ => Classical.not_not.mp (fun hn =>
      hz ((Mo445258.zero_univ_iff p).mpr ((Mo445258.zero_space_iff hB hd p).mpr hn))),
      fun hp => ⟨mem_univ _, fun hz =>
        ((Mo445258.zero_space_iff hB hd p).mp ((Mo445258.zero_univ_iff p).mp hz)) hp⟩⟩
  have h₂ : dimensionalKernel 1 (Mo445258.layerOne B) = Mo445258.layerTwo B := by
    ext p
    rw [Mo445258.kernel_one_iff hle]
    exact ⟨fun ⟨hp, hz⟩ => ⟨Classical.not_not.mp (fun hn =>
      hz ((Mo445258.zero_layerOne_iff hB ⟨p, hp⟩).mpr hn)), hp⟩,
      fun hp => ⟨hp.2, fun hz => ((Mo445258.zero_layerOne_iff hB ⟨p, hp.2⟩).mp hz) hp.1⟩⟩
  have h₃ : dimensionalKernel 1 (Mo445258.layerTwo B) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp', hz⟩ := (Mo445258.kernel_one_iff hle _ _).mp hp
    exact hz (Mo445258.zero_layerTwo ⟨p, hp'⟩)
  let Y := ULift.{u} X
  letI : MetricSpace Y := metrizableSpaceMetric Y
  let e : Y ≃ₜ X := Homeomorph.ulift
  letI : SeparableSpace Y := by
    obtain ⟨D, hD, hdense⟩ := exists_countable_dense X
    constructor
    refine ⟨e.symm '' D, hD.image _, ?_⟩
    intro y
    apply mem_closure_iff.mpr
    intro V hV hy
    obtain ⟨z, hzV, hzD⟩ := mem_closure_iff.mp (hdense (e y))
      (e.symm ⁻¹' V) (hV.preimage e.symm.continuous) (by simpa using hy)
    exact ⟨e.symm z, hzV, z, hzD, rfl⟩
  have hleY : HasSmallInductiveDimensionLE Y 1 :=
    mo445258_dim_pullback e.isEmbedding 2 hle
  have hdimY : smallInductiveDimension Y = (1 : WithBot ℕ∞) := by
    apply le_antisymm (smallInductiveDimension_le_iff.mpr hleY)
    apply le_of_not_gt
    intro hlt
    have hh := mo445258_dim_pullback e.symm.isEmbedding 1
      ((mo445258_dim_lt (X := Y) 1).mp hlt)
    have hc := (mo445258_dim_lt (X := X) 1).mpr hh
    exact (lt_irrefl _ : ¬ (1 : WithBot ℕ∞) < 1) (by simpa only [hdim, Nat.cast_one] using hc)
  have h₁Y : dimensionalKernel 1 (univ : Set Y) = e ⁻¹' Mo445258.layerOne B := by
    rw [← h₁, ← Mo445258.kernel_one_preimage e hleY hle, preimage_univ]
  have h₂Y : dimensionalKernel 1 (e ⁻¹' Mo445258.layerOne B) = e ⁻¹' Mo445258.layerTwo B :=
    (Mo445258.kernel_one_preimage e hleY hle _).trans (congrArg (fun s => e ⁻¹' s) h₂)
  have h₃Y : dimensionalKernel 1 (e ⁻¹' Mo445258.layerTwo B) = ∅ := by
    rw [Mo445258.kernel_one_preimage e hleY hle, h₃, preimage_empty]
  have heq := h Y hdimY
  change dimensionalKernel 1 (dimensionalKernel 1 (dimensionalKernel 1 (univ : Set Y))) =
    dimensionalKernel 1 (dimensionalKernel 1 (univ : Set Y)) at heq
  rw [h₁Y, h₂Y, h₃Y] at heq
  obtain ⟨p, hp⟩ := Mo445258.layerTwo_nonempty B
  have hpY : e.symm p ∈ e ⁻¹' Mo445258.layerTwo B := by
    change e (e.symm p) ∈ Mo445258.layerTwo B
    rwa [e.apply_symm_apply]
  exact (notMem_empty _) (heq.symm ▸ hpY)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445258.main) := by
  intro h
  exact Mo445258.noStabilizationAtOne (h 1)
