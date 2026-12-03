import OMAStatements.S_mo_33928

open Set Filter Topology

theorem mo33928_mem_closure_of_no_acc {M : Type*} [TopologicalSpace M]
    {H : Set M} {p : M} (h : p ∈ closure H) (hp : ¬ AccPt p (𝓟 H)) :
    p ∈ H := by
  by_contra hn
  apply hp
  rw [accPt_iff_clusterPt]
  rw [mem_closure_iff_clusterPt] at h
  have hh : {p}ᶜ ∩ H = H := by
    refine inter_eq_right.mpr ?_
    intro x hx
    simpa using fun hxp : x = p => hn (hxp ▸ hx)
  rwa [inf_principal, hh]

theorem mo33928_wide_excludes_witness {M : Type*} [TopologicalSpace M] [T1Space M]
    {S : Set M}
    (wide : ∀ H : Set M, H ⊆ S → H.Nontrivial → IsConnected H → S ⊆ closure H) :
    ¬ ∃ (H : Set M) (p : M), H ⊂ S ∧ H.Infinite ∧ IsConnected H ∧
      p ∈ S ∧ ¬ AccPt p (𝓟 H) := by
  rintro ⟨H, p, hHS, hi, hc, hp, hn⟩
  have hc' := wide H hHS.subset hi.nontrivial hc hp
  have hpH := mo33928_mem_closure_of_no_acc hc' hn
  obtain ⟨U, hUo, hpU, hUH⟩ : ∃ U, IsOpen U ∧ p ∈ U ∧ U ∩ H ⊆ {p} := by
    rw [accPt_iff_nhds] at hn
    push Not at hn
    obtain ⟨V, hV, hVp⟩ := hn
    obtain ⟨U, hUV, hUo, hpU⟩ := mem_nhds_iff.mp hV
    exact ⟨U, hUo, hpU, fun x hx => hVp x ⟨hUV hx.1, hx.2⟩⟩
  have hClosed : IsOpen ({p}ᶜ : Set M) := isClosed_singleton.isOpen_compl
  have hsep : Disjoint U ({p}ᶜ ∩ H) := disjoint_left.mpr
    (fun x hx hy => hy.1 (hUH ⟨hx, hy.2⟩))
  obtain ⟨x, hx, y, hy, hxy⟩ := hi.nontrivial
  have hq : ∃ q ∈ H, q ≠ p := by
    by_cases h : x = p
    · exact ⟨y, hy, fun h' => hxy (h.trans h'.symm)⟩
    · exact ⟨x, hx, h⟩
  obtain ⟨q, hqH, hqp⟩ := hq
  have hcover : H ⊆ U ∪ {p}ᶜ := by
    intro z hz
    by_cases hzp : z = p
    · exact Or.inl (hzp.symm ▸ hpU)
    · exact Or.inr hzp
  obtain ⟨z, hzH, hzU, hzp⟩ := hc.2 U {p}ᶜ hUo hClosed hcover
    ⟨p, hpH, hpU⟩ ⟨q, hqH, hqp⟩
  exact hsep.le_bot ⟨hzU, hzp, hzH⟩

theorem mo33928_baire_connected_complement {X I : Type*} [Countable I]
    [MetricSpace X] [CompleteSpace X] [ConnectedSpace X] (F : I → Set X)
    (hclosed : ∀ i, IsClosed (F i)) (hdense : ∀ i, Dense (F i)ᶜ)
    (hloc : ∀ i (R A B : Set X), IsOpen R → IsOpen A → IsOpen B →
      Disjoint A B → R \ F i ⊆ A ∪ B →
      R ∩ (closure A ∩ closure B) = ∅) :
    IsConnected (⋂ i, (F i)ᶜ) := by
  let W := ⋂ i, (F i)ᶜ
  have hd : Dense W := dense_iInter_of_isOpen (fun i => (hclosed i).isOpen_compl) hdense
  refine ⟨hd.nonempty, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V huo hvo hcov huv
  by_contra hn
  rw [not_or] at hn
  obtain ⟨x, hxW, hxU⟩ : (W ∩ U).Nonempty := by
    by_contra hx
    apply hn.2
    intro w hw
    exact (hcov hw).resolve_left (fun h => hx ⟨w, hw, h⟩)
  obtain ⟨y, hyW, hyV⟩ : (W ∩ V).Nonempty := by
    by_contra hy
    apply hn.1
    intro w hw
    exact (hcov hw).resolve_right (fun h => hy ⟨w, hw, h⟩)
  let A := closure (W ∩ U)
  let B := closure (W ∩ V)
  have hc : A ∪ B = univ := by
    have he : (W ∩ U) ∪ (W ∩ V) = W := by
      ext z
      exact ⟨fun hz => hz.elim And.left And.left,
        fun hz => (hcov hz).elim (fun h => Or.inl ⟨hz, h⟩) (fun h => Or.inr ⟨hz, h⟩)⟩
    rw [show A ∪ B = closure ((W ∩ U) ∪ (W ∩ V)) from closure_union.symm, he,
      hd.closure_eq]
  have hdis : W ∩ (U ∩ V) = ∅ := huv
  have hBWU : Disjoint B U := by
    refine disjoint_left.mpr ?_
    intro z hzB hzU
    obtain ⟨w, hwU, hwW, hwV⟩ := mem_closure_iff.mp hzB U huo hzU
    have hw : w ∈ W ∩ (U ∩ V) := ⟨hwW, hwU, hwV⟩
    rwa [hdis] at hw
  have hAWV : Disjoint A V := by
    refine disjoint_left.mpr ?_
    intro z hzA hzV
    obtain ⟨w, hwV, hwW, hwU⟩ := mem_closure_iff.mp hzA V hvo hzV
    have hw : w ∈ W ∩ (U ∩ V) := ⟨hwW, hwU, hwV⟩
    rwa [hdis] at hw
  let L := A ∩ B
  have hL : L.Nonempty := by
    by_contra hnil
    have hAB : Disjoint A B := disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp hnil)
    have hAc : Aᶜ = B := by
      ext z
      constructor
      · intro hz
        exact (show z ∈ A ∪ B by rw [hc]; trivial).resolve_left hz
      · intro hz hb
        exact disjoint_left.mp hAB hb hz
    have hAop : IsOpen A := by
      have hh := isClosed_closure (s := W ∩ V) |>.isOpen_compl
      rw [← show Aᶜ = closure (W ∩ V) from hAc, compl_compl] at hh
      exact hh
    have hBop : IsOpen B := hAc ▸ (isClosed_closure (s := W ∩ U)).isOpen_compl
    obtain ⟨z, -, hzA, hzB⟩ := (isConnected_univ (α := X)).2 A B hAop hBop
      (by rw [hc]) ⟨x, mem_univ _, subset_closure ⟨hxW, hxU⟩⟩
      ⟨y, mem_univ _, subset_closure ⟨hyW, hyV⟩⟩
    exact disjoint_left.mp hAB hzA hzB
  have hLclosed : IsClosed L := isClosed_closure.inter isClosed_closure
  let : CompleteSpace L := hLclosed.completeSpace_coe
  have hsub : L ⊆ ⋃ i, F i := by
    intro z hz
    by_contra hzF
    have hzW : z ∈ W := mem_iInter.mpr (fun i hi => hzF (mem_iUnion.mpr ⟨i, hi⟩))
    exact (hcov hzW).elim (fun h => disjoint_left.mp hBWU hz.2 h)
      (fun h => disjoint_left.mp hAWV hz.1 h)
  have he : ∃ i, ¬ Dense ((Subtype.val : L → X) ⁻¹' F i)ᶜ := by
    by_contra hh
    push Not at hh
    have hd' := dense_iInter_of_isOpen
      (fun i => ((hclosed i).preimage continuous_subtype_val).isOpen_compl) hh
    have : Nonempty L := ⟨⟨hL.choose, hL.choose_spec⟩⟩
    obtain ⟨z, hz⟩ := hd'.nonempty
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub z.property)
    exact (mem_iInter.mp hz i) hi
  obtain ⟨i, hi⟩ := he
  rw [← interior_eq_empty_iff_dense_compl] at hi
  have hnon := Classical.byContradiction (fun h => hi (not_nonempty_iff_eq_empty.mp h))
  obtain ⟨z, hz⟩ := hnon
  obtain ⟨R, hRo, hR⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior ((Subtype.val : L → X) ⁻¹' F i)))
  have hzR : z.val ∈ R := by
    change z ∈ (Subtype.val : L → X) ⁻¹' R
    rwa [hR]
  have hRL : R ∩ L ⊆ F i := by
    intro w hw
    have hw' : (⟨w, hw.2⟩ : L) ∈ interior ((Subtype.val : L → X) ⁻¹' F i) := by
      rw [← hR]
      exact hw.1
    show (⟨w, hw.2⟩ : L) ∈ (Subtype.val : L → X) ⁻¹' F i
    exact interior_subset hw'
  have hABdis : Disjoint Aᶜ Bᶜ := disjoint_left.mpr (fun w hwa hwb =>
    (show w ∈ A ∪ B by rw [hc]; trivial).elim hwa hwb)
  have hcover : R \ F i ⊆ Aᶜ ∪ Bᶜ := by
    intro w hw
    by_cases hwa : w ∈ A
    · exact Or.inr (fun hwb => hw.2 (hRL ⟨hw.1, hwa, hwb⟩))
    · exact Or.inl hwa
  have hzero := hloc i R Aᶜ Bᶜ hRo isClosed_closure.isOpen_compl
    isClosed_closure.isOpen_compl hABdis hcover
  have hBA : W ∩ U ⊆ Bᶜ := fun _ h hh => disjoint_left.mp hBWU hh h.2
  have hAB : W ∩ V ⊆ Aᶜ := fun _ h hh => disjoint_left.mp hAWV hh h.2
  have hxzero : z.val ∈ R ∩ (closure Aᶜ ∩ closure Bᶜ) :=
    ⟨hzR, closure_mono hAB z.property.2, closure_mono hBA z.property.1⟩
  rwa [hzero] at hxzero

theorem mo33928_open_rectangle {C : Type*} [TopologicalSpace C]
    {R : Set (C × ℝ)} (hR : IsOpen R) {c : C} {t : ℝ} (ht : (c,t) ∈ R) :
    ∃ V : Set C, ∃ a b : ℝ, IsOpen V ∧ c ∈ V ∧ a < t ∧ t < b ∧
      V ×ˢ Ioo a b ⊆ R := by
  obtain ⟨U, hU, W, hW, hsub⟩ := mem_nhds_prod_iff.mp (hR.mem_nhds ht)
  obtain ⟨V, hVU, hVo, hcV⟩ := mem_nhds_iff.mp hU
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨V, t - ε, t + ε, hVo, hcV, by linarith, by linarith, ?_⟩
  intro x hx
  apply hsub
  refine ⟨hVU hx.1, hεW ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩

def mo33928_split_at {C : Type*} [TopologicalSpace C]
    (F : Set (C × ℝ)) (c : C) (l r : ℝ) : Prop :=
  l < r ∧ (∀ t, (c,t) ∈ F → t = l ∨ t = r) ∧
    ∀ V ∈ 𝓝 c, ∀ ε > (0 : ℝ),
      (∃ d ∈ V, ∀ t, (d,t) ∈ F → |t-l| < ε) ∧
      (∃ d ∈ V, ∀ t, (d,t) ∈ F → |t-r| < ε)

theorem mo33928_vertical_cut {C : Type*} [TopologicalSpace C]
    {A B F : Set (C × ℝ)} {d : C} {s t : ℝ} (hst : s ≤ t)
    (hA : IsOpen A) (hB : IsOpen B) (hdis : Disjoint A B)
    (hs : (d,s) ∈ A) (ht : (d,t) ∈ B)
    (hcov : ∀ u ∈ Icc s t, (d,u) ∉ F → (d,u) ∈ A ∪ B) :
    ∃ u ∈ Icc s t, (d,u) ∈ F := by
  by_contra hn
  have hc : IsPreconnected ((fun u : ℝ => (d,u)) '' Icc s t) :=
    isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn
  have hcov' : (fun u : ℝ => (d,u)) '' Icc s t ⊆ A ∪ B := by
    rintro _ ⟨u, hu, rfl⟩
    exact hcov u hu (fun hf => hn ⟨u, hu, hf⟩)
  obtain ⟨z, -, hzA, hzB⟩ := hc A B hA hB hcov'
    ⟨(d,s), ⟨s, ⟨le_rfl, hst⟩, rfl⟩, hs⟩
    ⟨(d,t), ⟨t, ⟨hst, le_rfl⟩, rfl⟩, ht⟩
  exact disjoint_left.mp hdis hzA hzB

theorem mo33928_split_no_opposite_order {C : Type*} [TopologicalSpace C]
    {A B F : Set (C × ℝ)} {V : Set C} {a b : ℝ}
    (hVo : IsOpen V) (hA : IsOpen A) (hB : IsOpen B) (hdis : Disjoint A B)
    (hcov : (V ×ˢ Ioo a b) \ F ⊆ A ∪ B)
    (hsp : ∀ U : Set C, IsOpen U → U.Nonempty → ∃ c ∈ U, ∃ l r, mo33928_split_at F c l r)
    {d : C} (hd : d ∈ V) {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hst : s < t) (hdA : (d,s) ∈ A) (hdB : (d,t) ∈ B) : False := by
  obtain ⟨VA, aA, bA, hVA, hdVA, haA, hbA, hboxA⟩ := mo33928_open_rectangle hA hdA
  obtain ⟨VB, aB, bB, hVB, hdVB, haB, hbB, hboxB⟩ := mo33928_open_rectangle hB hdB
  let U := V ∩ VA ∩ VB
  have hU : IsOpen U := (hVo.inter hVA).inter hVB
  have hdU : d ∈ U := ⟨⟨hd, hdVA⟩, hdVB⟩
  obtain ⟨s', hss', hs'm⟩ := exists_between (lt_min (show s < (s+t)/2 by linarith) hbA)
  obtain ⟨t', hmt', ht't⟩ := exists_between (max_lt (show (s+t)/2 < t by linarith) haB)
  have hs't' : s' < t' := lt_trans (lt_of_lt_of_le hs'm (min_le_left _ _))
    (lt_of_le_of_lt (le_max_left _ _) hmt')
  have hs'A : ∀ e ∈ U, (e,s') ∈ A := fun e he =>
    hboxA ⟨he.1.2, haA.trans hss', hs'm.trans_le (min_le_right _ _)⟩
  have ht'B : ∀ e ∈ U, (e,t') ∈ B := fun e he =>
    hboxB ⟨he.2, (le_max_right _ _).trans_lt hmt', ht't.trans hbB⟩
  have hsA : ∀ e ∈ U, (e,s) ∈ A := fun e he => hboxA ⟨he.1.2, haA, hbA⟩
  have htB : ∀ e ∈ U, (e,t) ∈ B := fun e he => hboxB ⟨he.2, haB, hbB⟩
  have hcov' : ∀ e ∈ U, ∀ u ∈ Icc s t, (e,u) ∉ F → (e,u) ∈ A ∪ B :=
    fun e he u hu hf => hcov ⟨⟨he.1.1, Icc_subset_Ioo hs.1 ht.2 hu⟩, hf⟩
  have hcut : ∀ e ∈ U, ∃ u ∈ Icc s' t', (e,u) ∈ F := by
    intro e he
    apply mo33928_vertical_cut hs't'.le hA hB hdis (hs'A e he) (ht'B e he)
    intro u hu hf
    exact hcov' e he u ⟨hss'.le.trans hu.1, hu.2.trans ht't.le⟩ hf
  obtain ⟨c, hcU, l, r, hlr, hfiber, hj⟩ := hsp U hU ⟨d, hdU⟩
  have hjU := hj U (hU.mem_nhds hcU)
  have hlimit (x : ℝ)
      (hx : ∀ ε > (0 : ℝ), ∃ e ∈ U, ∀ u, (e,u) ∈ F → |u-x| < ε) :
      s < x ∧ x < t := by
    constructor
    · by_contra hn
      obtain ⟨e, he, heclose⟩ := hx (s'-s) (sub_pos.mpr hss')
      obtain ⟨u, hu, huF⟩ := hcut e he
      have hh := (abs_lt.mp (heclose u huF)).2
      linarith [hu.1, le_of_not_gt hn]
    · by_contra hn
      obtain ⟨e, he, heclose⟩ := hx (t-t') (sub_pos.mpr ht't)
      obtain ⟨u, hu, huF⟩ := hcut e he
      have hh := (abs_lt.mp (heclose u huF)).1
      linarith [hu.2, le_of_not_gt hn]
  have hl := hlimit l (fun ε hε => (hjU ε hε).1)
  have hr := hlimit r (fun ε hε => (hjU ε hε).2)
  obtain ⟨w, hwL, hwR⟩ := exists_between hlr
  have hsw := hl.1.trans hwL
  have hwt := hwR.trans hr.2
  have hwF : (c,w) ∉ F := fun hf =>
    (hfiber w hf).elim hwL.ne.symm hwR.ne
  rcases hcov' c hcU w ⟨hsw.le, hwt.le⟩ hwF with hwA | hwB
  · obtain ⟨T, aT, bT, hTo, hcT, haT, hbT, hT⟩ := mo33928_open_rectangle hA hwA
    obtain ⟨e, he, hclose⟩ := (hj (U ∩ T) ((hU.inter hTo).mem_nhds ⟨hcU,hcT⟩)
      (w-l) (sub_pos.mpr hwL)).1
    have hcutt := mo33928_vertical_cut hwt.le hA hB hdis
      (hT ⟨he.2, haT, hbT⟩) (htB e he.1) (fun u hu hf =>
        hcov' e he.1 u ⟨hsw.le.trans hu.1, hu.2⟩ hf)
    obtain ⟨u, hu, huF⟩ := hcutt
    linarith [(abs_lt.mp (hclose u huF)).2, hu.1]
  · obtain ⟨T, aT, bT, hTo, hcT, haT, hbT, hT⟩ := mo33928_open_rectangle hB hwB
    obtain ⟨e, he, hclose⟩ := (hj (U ∩ T) ((hU.inter hTo).mem_nhds ⟨hcU,hcT⟩)
      (r-w) (sub_pos.mpr hwR)).2
    have hcutt := mo33928_vertical_cut hsw.le hA hB hdis
      (hsA e he.1) (hT ⟨he.2, haT, hbT⟩) (fun u hu hf =>
        hcov' e he.1 u ⟨hu.1, hu.2.trans hwt.le⟩ hf)
    obtain ⟨u, hu, huF⟩ := hcutt
    linarith [(abs_lt.mp (hclose u huF)).1, hu.2]

theorem mo33928_split_does_not_separate {C : Type*} [TopologicalSpace C]
    {F : Set (C × ℝ)}
    (hsparse : ∀ (c : C) (a b : ℝ), a < b → ∃ t ∈ Ioo a b, (c,t) ∉ F)
    (hsp : ∀ U : Set C, IsOpen U → U.Nonempty → ∃ c ∈ U, ∃ l r, mo33928_split_at F c l r)
    (R A B : Set (C × ℝ)) (hRo : IsOpen R) (hA : IsOpen A) (hB : IsOpen B)
    (hdis : Disjoint A B) (hcov : R \ F ⊆ A ∪ B) :
    R ∩ (closure A ∩ closure B) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨c,t⟩ ⟨hctR, hctA, hctB⟩
  obtain ⟨V, a, b, hV, hcV, hat, htb, hbox⟩ := mo33928_open_rectangle hRo hctR
  have hboxcov : (V ×ˢ Ioo a b) \ F ⊆ A ∪ B :=
    fun z hz => hcov ⟨hbox hz.1, hz.2⟩
  have hsame {d : C} (hd : d ∈ V) {s u : ℝ} (hs : s ∈ Ioo a b) (hu : u ∈ Ioo a b)
      (hsA : (d,s) ∈ A) (huB : (d,u) ∈ B) : False := by
    rcases lt_trichotomy s u with hlt | heq | hgt
    · exact mo33928_split_no_opposite_order hV hA hB hdis hboxcov hsp hd hs hu hlt hsA huB
    · subst u
      exact disjoint_left.mp hdis hsA huB
    · exact mo33928_split_no_opposite_order hV hB hA hdis.symm
        (fun z hz => (hboxcov hz).symm) hsp hd hu hs hgt huB hsA
  obtain ⟨v, hv, hvF⟩ := hsparse c a b (hat.trans htb)
  rcases hboxcov (show (c,v) ∈ (V ×ˢ Ioo a b) \ F from ⟨⟨hcV,hv⟩,hvF⟩) with hvA | hvB
  · obtain ⟨T, aT, bT, hT, hcT, hav, hvb, hTbox⟩ := mo33928_open_rectangle hA hvA
    obtain ⟨z, hzbox, hzB⟩ := mem_closure_iff.mp hctB ((V ∩ T) ×ˢ Ioo a b)
      ((hV.inter hT).prod isOpen_Ioo) ⟨⟨hcV,hcT⟩,hat,htb⟩
    exact hsame hzbox.1.1 hv hzbox.2 (hTbox ⟨hzbox.1.2,hav,hvb⟩) hzB
  · obtain ⟨T, aT, bT, hT, hcT, hav, hvb, hTbox⟩ := mo33928_open_rectangle hB hvB
    obtain ⟨z, hzbox, hzA⟩ := mem_closure_iff.mp hctA ((V ∩ T) ×ˢ Ioo a b)
      ((hV.inter hT).prod isOpen_Ioo) ⟨⟨hcV,hcT⟩,hat,htb⟩
    exact hsame hzbox.1.1 hzbox.2 hv hzA (hTbox ⟨hzbox.1.2,hav,hvb⟩)

theorem mo33928_mem_closure_preimage_open_embedding {D X : Type*}
    [TopologicalSpace D] [TopologicalSpace X] {e : D → X} (he : IsOpenEmbedding e)
    {A : Set X} {d : D} (hd : e d ∈ closure A) :
    d ∈ closure (e ⁻¹' A) := by
  rw [mem_closure_iff]
  intro U hU hdU
  obtain ⟨_, ⟨w, hwU, rfl⟩, hwA⟩ := mem_closure_iff.mp hd (e '' U)
    (he.isOpenMap U hU) ⟨d,hdU,rfl⟩
  exact ⟨w,hwU,hwA⟩

theorem mo33928_image_cut_does_not_separate {C X : Type*}
    [TopologicalSpace C] [TopologicalSpace X]
    {e : C × ℝ → X} (he : IsOpenEmbedding e) {F : Set (C × ℝ)}
    (hsparse : ∀ (c : C) (a b : ℝ), a < b → ∃ t ∈ Ioo a b, (c,t) ∉ F)
    (hsp : ∀ U : Set C, IsOpen U → U.Nonempty → ∃ c ∈ U, ∃ l r, mo33928_split_at F c l r)
    (R A B : Set X) (hR : IsOpen R) (hA : IsOpen A) (hB : IsOpen B)
    (hdis : Disjoint A B) (hcov : R \ (e '' F) ⊆ A ∪ B) :
    R ∩ (closure A ∩ closure B) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxF : x ∈ e '' F := by
    by_contra hn
    rcases hcov ⟨hx.1,hn⟩ with hxA | hxB
    · obtain ⟨z,hzA,hzB⟩ := mem_closure_iff.mp hx.2.2 A hA hxA
      exact disjoint_left.mp hdis hzA hzB
    · obtain ⟨z,hzB,hzA⟩ := mem_closure_iff.mp hx.2.1 B hB hxB
      exact disjoint_left.mp hdis hzA hzB
  obtain ⟨d,hdF,rfl⟩ := hxF
  have hcov' : (e ⁻¹' R) \ F ⊆ (e ⁻¹' A) ∪ (e ⁻¹' B) := by
    intro w hw
    apply hcov
    refine ⟨hw.1, ?_⟩
    rintro ⟨z,hz,heq⟩
    exact hw.2 ((he.injective heq) ▸ hz)
  have heq := mo33928_split_does_not_separate hsparse hsp (e ⁻¹' R) (e ⁻¹' A) (e ⁻¹' B)
    (hR.preimage he.continuous) (hA.preimage he.continuous) (hB.preimage he.continuous)
    (disjoint_left.mpr (fun z hzA hzB => disjoint_left.mp hdis hzA hzB)) hcov'
  have hz : d ∈ (e ⁻¹' R) ∩ (closure (e ⁻¹' A) ∩ closure (e ⁻¹' B)) :=
    ⟨hx.1, mo33928_mem_closure_preimage_open_embedding he hx.2.1,
      mo33928_mem_closure_preimage_open_embedding he hx.2.2⟩
  rwa [heq] at hz

theorem mo33928_image_cut_dense_compl {C X : Type*}
    [TopologicalSpace C] [TopologicalSpace X]
    {e : C × ℝ → X} (he : IsOpenEmbedding e) {F : Set (C × ℝ)}
    (hsparse : ∀ (c : C) (a b : ℝ), a < b → ∃ t ∈ Ioo a b, (c,t) ∉ F) :
    Dense (e '' F)ᶜ := by
  rw [← interior_eq_empty_iff_dense_compl]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨⟨c,t⟩, _, rfl⟩ := interior_subset hx
  obtain ⟨V,a,b,_,hcV,hat,htb,hbox⟩ := mo33928_open_rectangle
    (isOpen_interior.preimage he.continuous) (show (c,t) ∈ e ⁻¹' interior (e '' F) from hx)
  obtain ⟨v,hv,hvF⟩ := hsparse c a b (hat.trans htb)
  obtain ⟨z,hz,hze⟩ := interior_subset
    (show e (c,v) ∈ interior (e '' F) from hbox ⟨hcV,hv⟩)
  exact hvF (he.injective hze ▸ hz)

theorem mo33928_chart_counterexample {C X I : Type*} [Countable I] [TopologicalSpace C] [Nonempty C]
    [MetricSpace X] [CompleteSpace X] [ConnectedSpace X]
    (e : C × ℝ → X) (he : IsOpenEmbedding e) (F : I → Set (C × ℝ))
    (hclosed : ∀ i, IsCompact (F i))
    (hsparse : ∀ i (c : C) (a b : ℝ), a < b → ∃ t ∈ Ioo a b, (c,t) ∉ F i)
    (hsp : ∀ i (U : Set C), IsOpen U → U.Nonempty →
      ∃ c ∈ U, ∃ l r, mo33928_split_at (F i) c l r)
    (hcuts : ∀ (c : C) (a b : ℝ), a < b → ∃ t ∈ Ioo a b, ∃ i, (c,t) ∈ F i)
    (hsegments : ∀ H : Set X, H.Nontrivial → IsConnected H → ¬ Dense H →
      ∃ (c : C) (a b : ℝ), a < b ∧ (fun t => e (c,t)) '' Ioo a b ⊆ H) :
    ∃ S : Set X, S.Infinite ∧ IsConnected S ∧ IsGδ S ∧
      (∀ H : Set X, H ⊆ S → H.Nontrivial → IsConnected H → S ⊆ closure H) := by
  classical
  let G := fun i => e '' F i
  have hGclosed : ∀ i, IsClosed (G i) := fun i =>
    ((hclosed i).image he.continuous).isClosed
  have hGdense : ∀ i, Dense (G i)ᶜ := fun i =>
    mo33928_image_cut_dense_compl he (hsparse i)
  let W := ⋂ i, (G i)ᶜ
  have hWdens : Dense W := dense_iInter_of_isOpen (fun i => (hGclosed i).isOpen_compl) hGdense
  have hWinf : W.Infinite := by
    intro hfinite
    have hc : W = univ := hfinite.isClosed.closure_eq.symm.trans hWdens.closure_eq
    obtain ⟨c⟩ := ‹Nonempty C›
    have hX : (univ : Set X).Infinite :=
      infinite_of_injective_forall_mem (f := fun t : ℝ => e (c,t))
        (fun s t hst => congrArg Prod.snd (he.injective hst)) (fun _ => trivial)
    exact hX (hc ▸ hfinite)
  have hWcon : IsConnected W := mo33928_baire_connected_complement G hGclosed hGdense
    (fun i => mo33928_image_cut_does_not_separate he (hsparse i) (hsp i))
  refine ⟨W, hWinf, hWcon, IsGδ.iInter (fun i => (hGclosed i).isOpen_compl.isGδ), ?_⟩
  intro H hsub hn hc
  suffices hh : Dense H by rw [hh.closure_eq]; exact subset_univ _
  by_contra hh
  obtain ⟨c,a,b,hab,hseg⟩ := hsegments H hn hc hh
  obtain ⟨t,ht,i,hti⟩ := hcuts c a b hab
  have htW : e (c,t) ∈ W := hsub (hseg ⟨t,ht,rfl⟩)
  exact (mem_iInter.mp htW i) ⟨(c,t),hti,rfl⟩

abbrev Mo33928Cantor := ℕ → Bool

def mo33928_lt (x y : Mo33928Cantor) : Prop :=
  ∃ n : ℕ, (∀ m < n, x m = y m) ∧ x n = false ∧ y n = true

theorem mo33928_lt_ne {x y : Mo33928Cantor} (h : mo33928_lt x y) : x ≠ y := by
  obtain ⟨n, -, hx, hy⟩ := h
  intro heq
  rw [heq, hy] at hx
  contradiction

theorem mo33928_lt_asymm {x y : Mo33928Cantor} (h : mo33928_lt x y) :
    ¬ mo33928_lt y x := by
  rintro ⟨m, hm, hy, hx⟩
  obtain ⟨n, hn, hx', hy'⟩ := h
  rcases lt_trichotomy n m with hlt | heq | hgt
  · have hh := hm n hlt
    rw [hx', hy'] at hh
    contradiction
  · subst m
    rw [hx'] at hx
    contradiction
  · have hh := hn m hgt
    rw [hx, hy] at hh
    contradiction

theorem mo33928_lt_total (x y : Mo33928Cantor) :
    mo33928_lt x y ∨ x = y ∨ mo33928_lt y x := by
  classical
  by_cases h : x = y
  · exact Or.inr (Or.inl h)
  have he : ∃ n, x n ≠ y n := by
    by_contra hn
    push Not at hn
    exact h (funext hn)
  let n := Nat.find he
  have hn : x n ≠ y n := Nat.find_spec he
  have hm : ∀ m < n, x m = y m := by
    intro m hm
    by_contra hh
    exact (Nat.not_lt_of_ge (Nat.find_min' he hh)) hm
  cases hxn : x n <;> cases hyn : y n
  · exact (hn (hxn.trans hyn.symm)).elim
  · exact Or.inl ⟨n, hm, hxn, hyn⟩
  · exact Or.inr (Or.inr ⟨n, fun m hm' => (hm m hm').symm, hyn, hxn⟩)
  · exact (hn (hxn.trans hyn.symm)).elim

theorem mo33928_cyl_open (x : Mo33928Cantor) (n : ℕ) :
    IsOpen {y : Mo33928Cantor | ∀ k < n, y k = x k} := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : {y : Mo33928Cantor | ∀ k < n+1, y k = x k} =
        {y : Mo33928Cantor | ∀ k < n, y k = x k} ∩
          (fun y : Mo33928Cantor => y n) ⁻¹' {x n} := by
      ext y
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact ⟨fun h => ⟨fun k hk => h k (by omega), h n (by omega)⟩,
        fun ⟨h, hn⟩ k hk => by
          by_cases hkn : k = n
          · rwa [hkn]
          · exact h k (by omega)⟩
    rw [he]
    exact ih.inter ((isOpen_discrete _).preimage (continuous_apply n))

theorem mo33928_lt_open_left (y : Mo33928Cantor) :
    IsOpen {x | mo33928_lt x y} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨n, hxy, hx, hy⟩ := hx
  refine mem_nhds_iff.mpr ⟨_, ?_, mo33928_cyl_open x (n+1), ?_⟩
  · intro z hz
    exact ⟨n, fun m hm => (hz m (by omega)).trans (hxy m hm),
      (hz n (by omega)).trans hx, hy⟩
  · intro k _
    rfl

theorem mo33928_lt_open_right (x : Mo33928Cantor) :
    IsOpen {y | mo33928_lt x y} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨n, hxy, hx, hy⟩ := hy
  refine mem_nhds_iff.mpr ⟨_, ?_, mo33928_cyl_open y (n+1), ?_⟩
  · intro z hz
    exact ⟨n, fun m hm => (hxy m hm).trans (hz m (by omega)).symm,
      hx, (hz n (by omega)).trans hy⟩
  · intro k _
    rfl

def mo33928_list_tail (l : List Bool) (k : ℕ) : Bool :=
  (l[k]?).getD (decide (k % 2 = 0))

def mo33928_jump_point (n : ℕ) : Mo33928Cantor :=
  mo33928_list_tail ((Encodable.decode (α := List Bool) n).getD [])

theorem mo33928_jump_dense : DenseRange mo33928_jump_point := by
  intro x
  let l (n : ℕ) := List.ofFn (fun j : Fin n => x j)
  let f (n : ℕ) := mo33928_jump_point (Encodable.encode (l n))
  have hh (n k : ℕ) (hk : k < n) : f n k = x k := by
    simp [f, mo33928_jump_point, mo33928_list_tail, l, hk]
  have htend : Tendsto f atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro k
    apply tendsto_const_nhds.congr'
    exact (eventually_gt_atTop k).mono (fun n hn => (hh n k hn).symm)
  exact mem_closure_of_tendsto htend (Eventually.of_forall (fun n => mem_range_self (Encodable.encode (l n))))

def mo33928_flip (x : Mo33928Cantor) (k : ℕ) : Mo33928Cantor :=
  fun i => if i = k then !x k else x i

theorem mo33928_flip_tendsto (x : Mo33928Cantor) (f : ℕ → ℕ) (hf : ∀ n, n ≤ f n) :
    Tendsto (fun n => mo33928_flip x (f n)) atTop (𝓝 x) := by
  rw [tendsto_pi_nhds]
  intro k
  apply tendsto_const_nhds.congr'
  exact (eventually_gt_atTop k).mono (fun n hn => by
    simp [mo33928_flip, (lt_of_lt_of_le hn (hf n)).ne])

theorem mo33928_jump_two_sided (j : ℕ) :
    ∀ U ∈ 𝓝 (mo33928_jump_point j),
      (∃ x ∈ U, mo33928_lt x (mo33928_jump_point j)) ∧
        (∃ x ∈ U, mo33928_lt (mo33928_jump_point j) x) := by
  intro U hU
  let l := (Encodable.decode (α := List Bool) j).getD []
  let x := mo33928_jump_point j
  have hb (n : ℕ) : x (2*(l.length+n)) = true := by
    have hle : l.length ≤ 2*(l.length+n) := by omega
    change (l[2*(l.length+n)]?).getD _ = _
    rw [List.getElem?_eq_none (by omega)]
    simp
  have hc (n : ℕ) : x (2*(l.length+n)+1) = false := by
    change (l[2*(l.length+n)+1]?).getD _ = _
    rw [List.getElem?_eq_none (by omega)]
    simp
  have hleft := (mo33928_flip_tendsto x (fun n => 2*(l.length+n)) (by intro n; omega)).eventually_mem hU
  have hright := (mo33928_flip_tendsto x (fun n => 2*(l.length+n)+1) (by intro n; omega)).eventually_mem hU
  obtain ⟨n,hn⟩ := hleft.exists
  obtain ⟨m,hm⟩ := hright.exists
  refine ⟨⟨_, hn, _, ?_, ?_, hb n⟩, ⟨_, hm, _, ?_, hc m, ?_⟩⟩
  · intro k hk
    simp [mo33928_flip, hk.ne, x]
  · simp [mo33928_flip, hb]
  · intro k hk
    simp [mo33928_flip, hk.ne, x]
  · simp [mo33928_flip, hc]

noncomputable def mo33928_weight (p : ℕ → Prop) (n : ℕ) : ℝ := by
  classical
  exact if p n then (1/2)^n else 0

theorem mo33928_weight_nonneg (p : ℕ → Prop) (n : ℕ) :
    0 ≤ mo33928_weight p n := by
  classical
  unfold mo33928_weight
  split <;> positivity

theorem mo33928_weight_le (p : ℕ → Prop) (n : ℕ) :
    mo33928_weight p n ≤ (1/2:ℝ)^n := by
  classical
  unfold mo33928_weight
  split
  · rfl
  · positivity

theorem mo33928_weight_summable (p : ℕ → Prop) : Summable (mo33928_weight p) :=
  Summable.of_nonneg_of_le (mo33928_weight_nonneg p) (mo33928_weight_le p) summable_geometric_two

theorem mo33928_weight_tail (p : ℕ → Prop) (N : ℕ) :
    0 ≤ ∑' n, mo33928_weight p (n+N) ∧
      (∑' n, mo33928_weight p (n+N)) ≤ 2*(1/2:ℝ)^N := by
  have hg : Summable (fun n : ℕ => (1/2:ℝ)^(n+N)) :=
    (summable_nat_add_iff N).mpr summable_geometric_two
  have hp := Summable.of_nonneg_of_le (fun n => mo33928_weight_nonneg p (n+N))
    (fun n => mo33928_weight_le p (n+N)) hg
  refine ⟨tsum_nonneg (fun n => mo33928_weight_nonneg p (n+N)), ?_⟩
  have h := Summable.tsum_le_tsum (fun n => mo33928_weight_le p (n+N)) hp hg
  simpa only [pow_add, tsum_mul_right, hasSum_geometric_two.tsum_eq] using h

noncomputable def mo33928_sum (p : ℕ → Prop) : ℝ := ∑' n, mo33928_weight p n

theorem mo33928_sum_close (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p q : ℕ → Prop, (∀ n < N, p n ↔ q n) →
      |mo33928_sum p - mo33928_sum q| < ε := by
  have hlim : Tendsto (fun n : ℕ => 2 * (1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).const_mul 2
  obtain ⟨N,hN⟩ := (hlim.eventually_mem (Iio_mem_nhds hε)).exists
  refine ⟨N, ?_⟩
  intro p q hpq
  classical
  have hf : (∑ n ∈ Finset.range N, mo33928_weight p n) =
      ∑ n ∈ Finset.range N, mo33928_weight q n := by
    refine Finset.sum_congr rfl ?_
    intro n hn
    simp [mo33928_weight, hpq n (Finset.mem_range.mp hn)]
  unfold mo33928_sum
  rw [← (mo33928_weight_summable p).sum_add_tsum_nat_add N,
    ← (mo33928_weight_summable q).sum_add_tsum_nat_add N, hf, add_sub_add_left_eq_sub]
  have hp := mo33928_weight_tail p N
  have hq := mo33928_weight_tail q N
  change 2 * (1/2:ℝ)^N < ε at hN
  exact abs_lt.mpr ⟨by linarith [hp.1, hq.2], by linarith [hp.2,hq.1]⟩

noncomputable def mo33928_low (c : Mo33928Cantor) : ℝ :=
  mo33928_sum (fun n => mo33928_lt (mo33928_jump_point n) c)

noncomputable def mo33928_high (c : Mo33928Cantor) : ℝ :=
  mo33928_sum (fun n => mo33928_lt (mo33928_jump_point n) c ∨ mo33928_jump_point n = c)

theorem mo33928_jump_positive (j : ℕ) :
    mo33928_low (mo33928_jump_point j) < mo33928_high (mo33928_jump_point j) := by
  classical
  let c := mo33928_jump_point j
  let p := fun n => mo33928_lt (mo33928_jump_point n) c
  let q := fun n => p n ∨ mo33928_jump_point n = c
  have hle (n : ℕ) : mo33928_weight p n ≤ mo33928_weight q n := by
    by_cases hn : p n
    · simp [mo33928_weight, hn, q]
    · simpa [mo33928_weight, hn] using mo33928_weight_nonneg q n
  have hlt : mo33928_weight p j < mo33928_weight q j := by
    have hfalse : ¬ p j := fun h => mo33928_lt_ne h rfl
    have htrue : q j := Or.inr rfl
    simp [mo33928_weight, hfalse, htrue]
  exact Summable.tsum_lt_tsum hle hlt (mo33928_weight_summable p) (mo33928_weight_summable q)

theorem mo33928_prefix_stable (c : Mo33928Cantor) (N : ℕ) :
    ∃ U : Set Mo33928Cantor, IsOpen U ∧ c ∈ U ∧
      ∀ d ∈ U, ∀ n < N,
        (mo33928_lt (mo33928_jump_point n) c → mo33928_lt (mo33928_jump_point n) d) ∧
        (mo33928_lt c (mo33928_jump_point n) → mo33928_lt d (mo33928_jump_point n)) := by
  induction N with
  | zero =>
    exact ⟨univ, isOpen_univ, trivial, fun _ _ n hn => (Nat.not_lt_zero n hn).elim⟩
  | succ N ih =>
    obtain ⟨U, hU, hcU, hstable⟩ := ih
    let x := mo33928_jump_point N
    have hV : ∃ V : Set Mo33928Cantor, IsOpen V ∧ c ∈ V ∧ ∀ d ∈ V,
        (mo33928_lt x c → mo33928_lt x d) ∧ (mo33928_lt c x → mo33928_lt d x) := by
      rcases mo33928_lt_total x c with h | h | h
      · exact ⟨_, mo33928_lt_open_right x, h,
          fun _ hd => ⟨fun _ => hd, fun h' => (mo33928_lt_asymm h h').elim⟩⟩
      · subst c
        exact ⟨univ, isOpen_univ, trivial, fun _ _ =>
          ⟨fun h => (mo33928_lt_ne h rfl).elim, fun h => (mo33928_lt_ne h rfl).elim⟩⟩
      · exact ⟨_, mo33928_lt_open_left x, h,
          fun _ hd => ⟨fun h' => (mo33928_lt_asymm h h').elim, fun _ => hd⟩⟩
    obtain ⟨V,hV,hcV,hVd⟩ := hV
    refine ⟨U ∩ V,hU.inter hV,⟨hcU,hcV⟩,?_⟩
    intro d hd n hn
    by_cases he : n = N
    · subst n
      exact hVd d hd.2
    · exact hstable d hd.1 n (by omega)

theorem mo33928_height_near (c : Mo33928Cantor) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set Mo33928Cantor, IsOpen U ∧ c ∈ U ∧ ∀ d ∈ U,
      ((mo33928_lt d c ∨ d = c) → |mo33928_low d - mo33928_low c| < ε) ∧
      (mo33928_lt c d → |mo33928_low d - mo33928_high c| < ε) := by
  obtain ⟨N,hN⟩ := mo33928_sum_close ε hε
  obtain ⟨U,hU,hcU,hstable⟩ := mo33928_prefix_stable c N
  refine ⟨U,hU,hcU,?_⟩
  intro d hd
  constructor
  · rintro (h | rfl)
    · apply hN
      intro n hn
      obtain ⟨hleft,hright⟩ := hstable d hd n hn
      rcases mo33928_lt_total (mo33928_jump_point n) c with hl | he | hr
      · exact iff_of_true (hleft hl) hl
      · rw [he]
        exact iff_of_false (mo33928_lt_asymm h) (fun hh => mo33928_lt_ne hh rfl)
      · exact iff_of_false (mo33928_lt_asymm (hright hr)) (mo33928_lt_asymm hr)
    · simpa
  · intro h
    apply hN
    intro n hn
    obtain ⟨hleft,hright⟩ := hstable d hd n hn
    rcases mo33928_lt_total (mo33928_jump_point n) c with hl | he | hr
    · exact iff_of_true (hleft hl) (Or.inl hl)
    · rw [he]
      exact iff_of_true h (Or.inr rfl)
    · exact iff_of_false (mo33928_lt_asymm (hright hr)) (fun h' =>
        h'.elim (mo33928_lt_asymm hr) (fun he => mo33928_lt_ne hr he.symm))

def mo33928_jump_graph (q : ℝ) : Set (Mo33928Cantor × ℝ) :=
  closure (range fun c : Mo33928Cantor => (c, mo33928_low c + q))

theorem mo33928_graph_mem_closed {q : ℝ} {c : Mo33928Cantor} {t : ℝ}
    (ht : (c,t) ∈ mo33928_jump_graph q)
    {U : Set Mo33928Cantor} (hU : IsOpen U) (hcU : c ∈ U)
    {T : Set ℝ} (hT : IsClosed T) (hUT : ∀ d ∈ U, mo33928_low d + q ∈ T) :
    t ∈ T := by
  by_contra htT
  obtain ⟨_, hzUT, d, rfl⟩ := mem_closure_iff.mp ht (U ×ˢ Tᶜ)
    (hU.prod hT.isOpen_compl) ⟨hcU, htT⟩
  exact hzUT.2 (hUT d hzUT.1)

theorem mo33928_mem_height_ball {s t q ε : ℝ} (h : |s-t| < ε) :
    s + q ∈ Metric.closedBall (t+q) ε := by
  rw [Metric.mem_closedBall, Real.dist_eq, add_sub_add_right_eq_sub]
  exact h.le

theorem mo33928_graph_fiber {q : ℝ} {c : Mo33928Cantor} {t : ℝ}
    (ht : (c,t) ∈ mo33928_jump_graph q) :
    t = mo33928_low c + q ∨ t = mo33928_high c + q := by
  by_contra h
  rw [not_or] at h
  let ε := min |t-(mo33928_low c+q)| |t-(mo33928_high c+q)| / 2
  have hpL : 0 < |t-(mo33928_low c+q)| := abs_pos.mpr (sub_ne_zero.mpr h.1)
  have hpR : 0 < |t-(mo33928_high c+q)| := abs_pos.mpr (sub_ne_zero.mpr h.2)
  have hε : 0 < ε := div_pos (lt_min hpL hpR) (by norm_num)
  obtain ⟨U,hU,hcU,hnear⟩ := mo33928_height_near c ε hε
  have hmem : t ∈ Metric.closedBall (mo33928_low c+q) ε ∪
      Metric.closedBall (mo33928_high c+q) ε :=
    mo33928_graph_mem_closed ht hU hcU (Metric.isClosed_closedBall.union Metric.isClosed_closedBall)
      (fun d hd => by
        rcases mo33928_lt_total d c with hl | he | hr
        · exact Or.inl (mo33928_mem_height_ball ((hnear d hd).1 (Or.inl hl)))
        · exact Or.inl (mo33928_mem_height_ball ((hnear d hd).1 (Or.inr he)))
        · exact Or.inr (mo33928_mem_height_ball ((hnear d hd).2 hr)))
  rcases hmem with hh | hh
  · rw [Metric.mem_closedBall, Real.dist_eq] at hh
    have hm := min_le_left |t-(mo33928_low c+q)| |t-(mo33928_high c+q)|
    dsimp [ε] at hh
    linarith
  · rw [Metric.mem_closedBall, Real.dist_eq] at hh
    have hm := min_le_right |t-(mo33928_low c+q)| |t-(mo33928_high c+q)|
    dsimp [ε] at hh
    linarith

def mo33928_cut (i : ℕ × ℚ) : Set (Mo33928Cantor × ℝ) :=
  mo33928_jump_graph i.2 ∩ (univ ×ˢ Icc (-(i.1 : ℝ)) i.1)

theorem mo33928_cut_compact (i : ℕ × ℚ) : IsCompact (mo33928_cut i) :=
  (isCompact_univ.prod isCompact_Icc).inter_left isClosed_closure

theorem mo33928_cut_sparse (i : ℕ × ℚ) (c : Mo33928Cantor) (a b : ℝ) (hab : a < b) :
    ∃ t ∈ Ioo a b, (c,t) ∉ mo33928_cut i := by
  let L : ℝ := mo33928_low c + i.2
  let R : ℝ := mo33928_high c + i.2
  obtain ⟨u,hau,hub⟩ := exists_between hab
  obtain ⟨v,hav,hvu⟩ := exists_between hau
  obtain ⟨w,huw,hwb⟩ := exists_between hub
  by_cases hu : (c,u) ∈ mo33928_cut i
  · by_cases hv : (c,v) ∈ mo33928_cut i
    · refine ⟨w,⟨hau.trans huw,hwb⟩,?_⟩
      intro hw
      have huf : u = L ∨ u = R := mo33928_graph_fiber hu.1
      have hvf : v = L ∨ v = R := mo33928_graph_fiber hv.1
      have hwf : w = L ∨ w = R := mo33928_graph_fiber hw.1
      rcases huf with h | h <;> rcases hvf with h' | h' <;>
        rcases hwf with h'' | h'' <;> linarith
    · exact ⟨v,⟨hav,hvu.trans hub⟩,hv⟩
  · exact ⟨u,⟨hau,hub⟩,hu⟩

theorem mo33928_cut_split (i : ℕ × ℚ) (U : Set Mo33928Cantor)
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ c ∈ U, ∃ l r, mo33928_split_at (mo33928_cut i) c l r := by
  have hd : Dense (range mo33928_jump_point) := mo33928_jump_dense
  obtain ⟨_,hcU,j,rfl⟩ := hd.inter_open_nonempty U hU hne
  let c := mo33928_jump_point j
  let q : ℝ := i.2
  refine ⟨c,hcU,mo33928_low c+q,mo33928_high c+q,?_,?_,?_⟩
  · linarith [mo33928_jump_positive j]
  · exact fun t ht => mo33928_graph_fiber ht.1
  intro V hV ε hε
  obtain ⟨W,hW,hcW,hnear⟩ := mo33928_height_near c (ε/2) (by positivity)
  have hvw := inter_mem hV (hW.mem_nhds hcW)
  obtain ⟨⟨x,hx,hxc⟩, ⟨y,hy,hcy⟩⟩ := mo33928_jump_two_sided j (V ∩ W) hvw
  constructor
  · refine ⟨x,hx.1,?_⟩
    intro t ht
    have hb : t ∈ Metric.closedBall (mo33928_low c+q) (ε/2) :=
      mo33928_graph_mem_closed ht.1 (hW.inter (mo33928_lt_open_left c)) ⟨hx.2,hxc⟩
        Metric.isClosed_closedBall (fun d hd =>
          mo33928_mem_height_ball ((hnear d hd.1).1 (Or.inl hd.2)))
    rw [Metric.mem_closedBall, Real.dist_eq] at hb
    linarith
  · refine ⟨y,hy.1,?_⟩
    intro t ht
    have hb : t ∈ Metric.closedBall (mo33928_high c+q) (ε/2) :=
      mo33928_graph_mem_closed ht.1 (hW.inter (mo33928_lt_open_right c)) ⟨hy.2,hcy⟩
        Metric.isClosed_closedBall (fun d hd =>
          mo33928_mem_height_ball ((hnear d hd.1).2 hd.2))
    rw [Metric.mem_closedBall, Real.dist_eq] at hb
    linarith

theorem mo33928_cuts_dense_fiber (c : Mo33928Cantor) (a b : ℝ) (hab : a < b) :
    ∃ t ∈ Ioo a b, ∃ i, (c,t) ∈ mo33928_cut i := by
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (show a - mo33928_low c < b - mo33928_low c by linarith)
  let t := mo33928_low c + (q : ℝ)
  obtain ⟨N,hN⟩ := exists_nat_gt |t|
  refine ⟨t,⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩,(N,q),?_⟩
  refine ⟨subset_closure (mem_range_self c),?_,?_⟩
  · trivial
  · exact (abs_le.mp hN.le)

def mo33928_tower {X : Type*} (g : X → X) : Set (ℕ → X) :=
  {a | ∀ n : ℕ, g (a (n + 1)) = a n}

theorem mo33928_tower_closed {X : Type*} [TopologicalSpace X] [T2Space X]
    {g : X → X} (hg : Continuous g) :
    IsClosed (mo33928_tower g) := by
  have he : mo33928_tower g = ⋂ n : ℕ, {a : ℕ → X | g (a (n + 1)) = a n} := by
    ext a
    simp [mo33928_tower]
  rw [he]
  exact isClosed_iInter (fun n => isClosed_eq (hg.comp (continuous_apply _)) (continuous_apply _))

theorem mo33928_tower_earlier {X : Type*} {g : X → X} {a b : ℕ → X}
    (ha : a ∈ mo33928_tower g) (hb : b ∈ mo33928_tower g)
    {i j : ℕ} (hij : i ≤ j) (hab : a j = b j) : a i = b i := by
  induction j, hij using Nat.le_induction with
  | base => exact hab
  | succ k hik ih =>
    apply ih
    rw [← ha k, ← hb k, hab]

theorem mo33928_tower_eq_closure {X Y : Type*}
    [TopologicalSpace X] [T2Space X] {g : X → X} (hg : Continuous g)
    {f : Y → ℕ → X} (hf : ∀ t, f t ∈ mo33928_tower g)
    (hs : ∀ n, Function.Surjective (fun t => f t n)) :
    mo33928_tower g = closure (range f) := by
  refine subset_antisymm ?_ (closure_minimal (range_subset_iff.mpr hf) (mo33928_tower_closed hg))
  intro x hx
  choose t ht using fun n => hs n (x n)
  have htend : Tendsto (fun n : ℕ => f (t n)) atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro i
    apply tendsto_const_nhds.congr'
    exact (eventually_ge_atTop i).mono (fun n hn => (mo33928_tower_earlier (hf (t n)) hx hn (ht n)).symm)
  exact mem_closure_of_tendsto htend (Eventually.of_forall (fun n => mem_range_self (t n)))

theorem mo33928_tower_connected {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [ConnectedSpace Y] {g : X → X} (hg : Continuous g)
    {f : Y → ℕ → X} (hfc : Continuous f) (hf : ∀ t, f t ∈ mo33928_tower g)
    (hs : ∀ n, Function.Surjective (fun t => f t n)) :
    IsConnected (mo33928_tower g) := by
  rw [mo33928_tower_eq_closure hg hf hs]
  exact (isConnected_range hfc).closure

noncomputable def mo33928_helix (t : ℝ) (n : ℕ) : UnitAddCircle :=
  (↑(t / (2 : ℝ)^n) : UnitAddCircle)

theorem mo33928_helix_mem (t : ℝ) :
    mo33928_helix t ∈ mo33928_tower (fun x : UnitAddCircle => 2 • x) := by
  intro n
  change (2 : ℕ) • (↑(t / (2 : ℝ)^(n+1)) : UnitAddCircle) =
    (↑(t / (2 : ℝ)^n) : UnitAddCircle)
  change (2 : ℕ) • (QuotientAddGroup.mk' _ (t / (2 : ℝ)^(n+1)) : UnitAddCircle) =
    QuotientAddGroup.mk' _ (t / (2 : ℝ)^n)
  rw [← map_nsmul]
  congr 1
  simp only [nsmul_eq_mul, Nat.cast_ofNat, pow_succ]
  field_simp

theorem mo33928_helix_coordinate_surjective (n : ℕ) :
    Function.Surjective (fun t => mo33928_helix t n) := by
  intro x
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) x
  refine ⟨r * (2 : ℝ)^n, ?_⟩
  have he : r * (2 : ℝ)^n / (2 : ℝ)^n = r := mul_div_cancel_right₀ _ (by positivity)
  change (↑(r * (2 : ℝ)^n / (2 : ℝ)^n) : UnitAddCircle) =
    (↑r : UnitAddCircle)
  rw [he]

theorem mo33928_helix_continuous : Continuous mo33928_helix := by
  apply continuous_pi
  intro n
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_id.div_const _)

theorem mo33928_solenoid_compact_connected :
    IsCompact (mo33928_tower (fun x : UnitAddCircle => 2 • x)) ∧
      IsConnected (mo33928_tower (fun x : UnitAddCircle => 2 • x)) := by
  have hg : Continuous (fun x : UnitAddCircle => 2 • x) := by
    rw [show (fun x : UnitAddCircle => 2 • x) = fun x => x + x by funext x; exact two_nsmul x]
    fun_prop
  exact ⟨(mo33928_tower_closed hg).isCompact,
    mo33928_tower_connected hg mo33928_helix_continuous mo33928_helix_mem
      mo33928_helix_coordinate_surjective⟩

abbrev Mo33928Sol := ↥(mo33928_tower (fun x : UnitAddCircle => 2 • x))

theorem mo33928_sol_eq_coe {x y : Mo33928Sol} (h : ∀ n : ℕ, x.val n = y.val n) : x = y :=
  Subtype.ext (funext h)

theorem mo33928_circle_eq (r s : ℝ) :
    (↑r : UnitAddCircle) = ↑s ↔ ∃ z : ℤ, r-s = z := by
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  change f r = f s ↔ _
  rw [← sub_eq_zero, ← map_sub]
  change ((↑(r-s) : UnitAddCircle) = 0) ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  simp [eq_comm]

theorem mo33928_circle_double (r : ℝ) :
    (2 : ℕ) • (↑r : UnitAddCircle) = ↑(2*r) := by
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  change (2:ℕ) • f r = f (2*r)
  rw [← map_nsmul]
  congr 1
  simp [two_mul]

theorem mo33928_root_choice (r : ℝ) (x : UnitAddCircle)
    (hx : (2 : ℕ) • x = ↑r) :
    x = (↑(r/2) : UnitAddCircle) ∨ x = (↑((r+1)/2) : UnitAddCircle) := by
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ)) x
  change (2:ℕ) • (↑s : UnitAddCircle) = ↑r at hx
  rw [mo33928_circle_double] at hx
  obtain ⟨k,hk⟩ := (mo33928_circle_eq _ _).mp hx
  have he : k = 2*(k/2) + k%2 := by omega
  have her : (k : ℝ) = 2 * ((k/2 : ℤ) : ℝ) + ((k%2 : ℤ) : ℝ) := by exact_mod_cast he
  have hb : k%2 = 0 ∨ k%2 = 1 := by omega
  change (↑s : UnitAddCircle) = ↑(r/2) ∨ (↑s : UnitAddCircle) = ↑((r+1)/2)
  rcases hb with hb | hb
  · left
    refine (mo33928_circle_eq _ _).mpr ⟨k/2, ?_⟩
    rw [hb] at her
    norm_num at her
    linarith
  · right
    refine (mo33928_circle_eq _ _).mpr ⟨k/2, ?_⟩
    rw [hb] at her
    norm_num at her
    linarith

theorem mo33928_roots_ne (r : ℝ) :
    (↑(r/2) : UnitAddCircle) ≠ ↑((r+1)/2) := by
  intro h
  obtain ⟨k,hk⟩ := (mo33928_circle_eq _ _).mp h
  have he : (k : ℝ) = -(1/2) := by linarith
  have h0 : k < 0 := by exact_mod_cast (show (k : ℝ) < 0 by linarith)
  have h1 : -1 < k := by exact_mod_cast (show (-1:ℝ) < (k : ℝ) by linarith)
  omega

def mo33928_sol_add (x y : Mo33928Sol) : Mo33928Sol :=
  ⟨fun n => x.val n + y.val n, by
    intro n
    change (2:ℕ) • (x.val (n+1) + y.val (n+1)) = x.val n + y.val n
    rw [nsmul_add]
    exact congrArg₂ (· + ·) (x.property n) (y.property n)⟩

def mo33928_sol_sub (x y : Mo33928Sol) : Mo33928Sol :=
  ⟨fun n => x.val n - y.val n, by
    intro n
    change (2:ℕ) • (x.val (n+1) - y.val (n+1)) = x.val n - y.val n
    rw [nsmul_sub]
    exact congrArg₂ (· - ·) (x.property n) (y.property n)⟩

theorem mo33928_sol_add_cont : Continuous (fun p : Mo33928Sol × Mo33928Sol =>
    mo33928_sol_add p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  exact ((continuous_apply n).comp (continuous_subtype_val.comp continuous_fst)).add
    ((continuous_apply n).comp (continuous_subtype_val.comp continuous_snd))

theorem mo33928_sol_sub_cont : Continuous (fun p : Mo33928Sol × Mo33928Sol =>
    mo33928_sol_sub p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  exact ((continuous_apply n).comp (continuous_subtype_val.comp continuous_fst)).sub
    ((continuous_apply n).comp (continuous_subtype_val.comp continuous_snd))

noncomputable def mo33928_line (t : ℝ) : Mo33928Sol :=
  ⟨mo33928_helix t, mo33928_helix_mem t⟩

theorem mo33928_line_cont : Continuous mo33928_line :=
  mo33928_helix_continuous.subtype_mk _

theorem mo33928_line_coord (n : ℕ) (t : ℝ) :
    (mo33928_line ((2:ℝ)^n*t)).val n = ↑t := by
  change (↑((2:ℝ)^n*t / (2:ℝ)^n) : UnitAddCircle) = ↑t
  rw [mul_comm ((2:ℝ)^n) t, mul_div_cancel_right₀ _ (by positivity)]

theorem mo33928_line_add (r s : ℝ) :
    mo33928_line (r+s) = mo33928_sol_add (mo33928_line r) (mo33928_line s) := by
  apply mo33928_sol_eq_coe
  intro n
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  change f ((r+s)/(2:ℝ)^n) = f (r/(2:ℝ)^n) + f (s/(2:ℝ)^n)
  rw [add_div, map_add]

def mo33928_kernel (n : ℕ) : Set Mo33928Sol := {x | x.val n = 0}

theorem mo33928_kernel_closed (n : ℕ) : IsClosed (mo33928_kernel n) :=
  isClosed_eq ((continuous_apply n).comp continuous_subtype_val) continuous_const

theorem mo33928_two_point_preconnected {X : Type*} [TopologicalSpace X] [T1Space X]
    {S : Set X} {a b : X} (hc : IsPreconnected S) (hs : S ⊆ {a,b}) :
    S.Subsingleton := by
  intro x hx y hy
  by_contra hne
  have hsub : S ⊆ {x,y} := by
    have hxa := hs hx
    have hya := hs hy
    simp only [mem_insert_iff, mem_singleton_iff] at hxa hya
    rcases hxa with h | h <;> rcases hya with h' | h'
    · exact (hne (h.trans h'.symm)).elim
    · simpa [h,h'] using hs
    · intro w hw
      have hh := hs hw
      simpa only [mem_insert_iff, mem_singleton_iff, h, h', or_comm] using hh
    · exact (hne (h.trans h'.symm)).elim
  have hcov : S ⊆ {x}ᶜ ∪ {y}ᶜ := by
    intro w hw
    by_cases h : w = x
    · exact Or.inr (fun hw' => hne (h.symm.trans hw'))
    · exact Or.inl h
  obtain ⟨w,hw,hwx,hwy⟩ := hc {x}ᶜ {y}ᶜ isClosed_singleton.isOpen_compl
    isClosed_singleton.isOpen_compl hcov ⟨y,hy,fun h => hne h.symm⟩ ⟨x,hx,hne⟩
  have hh := hsub hw
  simp only [mem_insert_iff, mem_singleton_iff] at hh
  exact hh.elim hwx hwy

theorem mo33928_kernel_subsingleton {S : Set Mo33928Sol} {n : ℕ}
    (hc : IsConnected S) (hS : S ⊆ mo33928_kernel n) : S.Subsingleton := by
  intro x hx y hy
  have hf : ∀ k ≥ n, ∀ w ∈ S, w.val k = x.val k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro w hw
      exact (hS hw).trans (hS hx).symm
    | succ k hnk ih =>
      let J := (fun z : Mo33928Sol => z.val (k+1)) '' S
      have hJ : IsConnected J := hc.image _
        ((continuous_apply (k+1)).comp continuous_subtype_val).continuousOn
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ)) (x.val k)
      have hsub : J ⊆ ({(↑(r/2) : UnitAddCircle), ↑((r+1)/2)} : Set UnitAddCircle) := by
        rintro _ ⟨z,hz,rfl⟩
        have hrel : (2:ℕ) • z.val (k+1) = ↑r := (z.property k).trans ((ih z hz).trans hr.symm)
        simpa only [mem_insert_iff, mem_singleton_iff] using mo33928_root_choice r _ hrel
      intro w hw
      exact mo33928_two_point_preconnected hJ.2 hsub ⟨w,hw,rfl⟩ ⟨x,hx,rfl⟩
  apply mo33928_sol_eq_coe
  intro k
  by_cases hk : n ≤ k
  · exact (hf k hk y hy).symm
  · exact mo33928_tower_earlier x.property y.property (by omega) (hf n le_rfl y hy).symm

noncomputable def mo33928_angle_code (b : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | n+1 => (mo33928_angle_code b n + (if b n then 1 else 0))/2

noncomputable def mo33928_code (b : ℕ → Bool) : mo33928_kernel 0 :=
  ⟨⟨fun n => ↑(mo33928_angle_code b n), by
    intro n
    change (2:ℕ) • (↑(mo33928_angle_code b (n+1)) : UnitAddCircle) = ↑(mo33928_angle_code b n)
    rw [mo33928_circle_double, mo33928_angle_code, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply (mo33928_circle_eq _ _).mpr
    cases h : b n
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩⟩, by
    change ((↑(mo33928_angle_code b 0) : UnitAddCircle) = 0)
    simp [mo33928_angle_code]⟩

theorem mo33928_code_cont : Continuous mo33928_code := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  apply (AddCircle.continuous_mk' (1:ℝ)).comp
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun b : ℕ → Bool => (mo33928_angle_code b n +
      (if b n then (1:ℝ) else 0))/2)
    exact (ih.add ((continuous_of_discreteTopology : Continuous (fun z : Bool =>
      if z then (1:ℝ) else 0)).comp (continuous_apply n))).div_const 2

theorem mo33928_step_inj (r : ℝ) (b c : Bool)
    (h : (↑((r+(if b then 1 else 0))/2 : ℝ) : UnitAddCircle) =
      ↑((r+(if c then 1 else 0))/2 : ℝ)) : b = c := by
  cases b <;> cases c
  · rfl
  · exact (mo33928_roots_ne r (by simpa using h)).elim
  · exact (mo33928_roots_ne r (by simpa using h.symm)).elim
  · rfl

theorem mo33928_code_inj : Function.Injective mo33928_code := by
  intro b c h
  have hproj (n : ℕ) : (↑(mo33928_angle_code b n) : UnitAddCircle) = ↑(mo33928_angle_code c n) :=
    congrArg (fun x : mo33928_kernel 0 => x.val.val n) h
  have hall (n : ℕ) : mo33928_angle_code b n = mo33928_angle_code c n ∧ b n = c n := by
    have hstep (n : ℕ) (he : mo33928_angle_code b n = mo33928_angle_code c n) : b n = c n := by
      have hh := hproj (n+1)
      change (↑((mo33928_angle_code b n + (if b n then 1 else 0))/2 : ℝ) : UnitAddCircle) =
        ↑((mo33928_angle_code c n + (if c n then 1 else 0))/2 : ℝ) at hh
      rw [he] at hh
      exact mo33928_step_inj _ _ _ hh
    induction n with
    | zero => exact ⟨rfl,hstep 0 rfl⟩
    | succ n ih =>
      have he : mo33928_angle_code b (n+1) = mo33928_angle_code c (n+1) := by
        simp only [mo33928_angle_code, ih.1, ih.2]
      exact ⟨he,hstep (n+1) he⟩
  exact funext (fun n => (hall n).2)

theorem mo33928_code_surj : Function.Surjective mo33928_code := by
  intro x
  classical
  let r : ℕ → ℝ := Nat.rec 0 (fun n a => if x.val.val (n+1) = ↑(a/2 : ℝ) then a/2 else (a+1)/2)
  let b (n : ℕ) : Bool := if x.val.val (n+1) = ↑(r n/2 : ℝ) then false else true
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  have hr (n : ℕ) : q (r n) = x.val.val n := by
    induction n with
    | zero =>
      change (↑(0:ℝ) : UnitAddCircle) = x.val.val 0
      rw [x.property]
      simp
    | succ n ih =>
      have hrel : (2:ℕ) • x.val.val (n+1) = q (r n) := (x.val.property n).trans ih.symm
      change q (if x.val.val (n+1) = ↑(r n/2 : ℝ) then r n/2 else (r n+1)/2) =
        x.val.val (n+1)
      split
      · exact ‹x.val.val (n+1) = _›.symm
      · exact ((mo33928_root_choice (r n) _ hrel).resolve_left ‹¬x.val.val (n+1) = _›).symm
  have hcode (n : ℕ) : mo33928_angle_code b n = r n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [mo33928_angle_code, ih]
      change (r n + (if b n then 1 else 0))/2 =
        (if x.val.val (n+1) = ↑(r n/2 : ℝ) then r n/2 else (r n+1)/2)
      by_cases h : x.val.val (n+1) = ↑(r n/2 : ℝ) <;> simp [b,h]
  refine ⟨b, Subtype.ext (mo33928_sol_eq_coe (fun n => ?_))⟩
  change (↑(mo33928_angle_code b n) : UnitAddCircle) = _
  rw [hcode]
  exact hr n

noncomputable def mo33928_homeomorph_of_bijective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (he : IsEmbedding f) (hs : Function.Surjective f) : X ≃ₜ Y := by
  let e := Equiv.ofBijective f ⟨he.injective,hs⟩
  refine ⟨e, he.continuous, he.isInducing.continuous_iff.mpr ?_⟩
  have heq : f ∘ e.symm = id := funext (fun x => e.apply_symm_apply x)
  change Continuous (f ∘ e.symm)
  rw [heq]
  exact continuous_id

theorem mo33928_circle_open : IsOpenMap (fun x : ℝ => (↑x : UnitAddCircle)) := by
  intro U hU
  let q := fun x : ℝ => (↑x : UnitAddCircle)
  change IsOpen (q ⁻¹' (q '' U))
  have he : q ⁻¹' (q '' U) = ⋃ z : ℤ, (fun r : ℝ => r-(z:ℝ)) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,hxy⟩
      obtain ⟨z,hz⟩ := (mo33928_circle_eq x y).mp hxy.symm
      refine mem_iUnion.mpr ⟨z,?_⟩
      change x-(z:ℝ) ∈ U
      convert hy using 1
      linarith
    · intro hx
      obtain ⟨z,hz⟩ := mem_iUnion.mp hx
      refine ⟨x-(z:ℝ),hz,?_⟩
      exact (mo33928_circle_eq _ _).mpr ⟨-z, by push_cast; ring⟩
  rw [he]
  exact isOpen_iUnion (fun z => hU.preimage (continuous_id.sub continuous_const))

def mo33928_circle_domain (a : ℝ) : Set UnitAddCircle := {x | x ≠ ↑a}

theorem mo33928_angle_inj (a : ℝ) :
    Function.Injective (fun t : Ioo a (a+1) => (↑(t.val : ℝ) : UnitAddCircle)) := by
  intro t s h
  obtain ⟨z,hz⟩ := (mo33928_circle_eq _ _).mp h
  have hz0 : z < 1 := by exact_mod_cast (show (z:ℝ) < 1 by linarith [t.2.2,s.2.1])
  have hz1 : -1 < z := by exact_mod_cast (show (-1:ℝ) < (z:ℝ) by linarith [t.2.1,s.2.2])
  have hzero : z = 0 := by omega
  apply Subtype.ext
  rw [hzero] at hz
  norm_num at hz
  linarith

theorem mo33928_angle_mem (a : ℝ) (t : Ioo a (a+1)) :
    (↑(t.val : ℝ) : UnitAddCircle) ∈ mo33928_circle_domain a := by
  intro heq
  obtain ⟨z,hz⟩ := (mo33928_circle_eq _ _).mp heq
  have hz0 : z < 1 := by exact_mod_cast (show (z:ℝ) < 1 by linarith [t.2.2])
  have hz1 : 0 < z := by exact_mod_cast (show (0:ℝ) < (z:ℝ) by linarith [t.2.1])
  omega

theorem mo33928_angle_surj (a : ℝ) :
    Function.Surjective (fun t : Ioo a (a+1) =>
      (⟨↑(t.val : ℝ),mo33928_angle_mem a t⟩ : mo33928_circle_domain a)) := by
  intro x
  obtain ⟨s,hs⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ)) x.val
  let z := ⌊s-a⌋
  let t := s-(z:ℝ)
  have he : (↑(t : ℝ) : UnitAddCircle) = x.val := by
    rw [← hs]
    exact (mo33928_circle_eq _ _).mpr ⟨-z, by dsimp [t]; push_cast; ring⟩
  have hle : a ≤ t := by
    dsimp [t,z]
    linarith [Int.floor_le (s-a)]
  have hlt : t < a+1 := by
    dsimp [t,z]
    linarith [Int.lt_floor_add_one (s-a)]
  have hne : a ≠ t := by
    intro h
    exact x.property ((h ▸ rfl : (↑(t : ℝ) : UnitAddCircle) = ↑a) ▸ he.symm)
  exact ⟨⟨t,lt_of_le_of_ne hle hne,hlt⟩,Subtype.ext he⟩

noncomputable def mo33928_circle_chart (a : ℝ) : Ioo a (a+1) ≃ₜ mo33928_circle_domain a := by
  let q : Ioo a (a+1) → UnitAddCircle := fun t => ↑(t.val : ℝ)
  let f : Ioo a (a+1) → mo33928_circle_domain a := fun t => ⟨q t,mo33928_angle_mem a t⟩
  have hqo : IsOpenMap q :=
    mo33928_circle_open.comp (isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap)
  have hqc : Continuous q := (AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val
  have hf : IsOpenEmbedding f := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap (hqc.subtype_mk _)
    · exact fun x y h => mo33928_angle_inj a (congrArg Subtype.val h)
    · intro U hU
      have he : f '' U = (Subtype.val : mo33928_circle_domain a → UnitAddCircle) ⁻¹' (q '' U) := by
        ext p
        constructor
        · rintro ⟨t,ht,rfl⟩
          exact ⟨t,ht,rfl⟩
        · rintro ⟨t,ht,he⟩
          exact ⟨t,ht,Subtype.ext he⟩
      rw [he]
      exact (hqo U hU).preimage continuous_subtype_val
  exact mo33928_homeomorph_of_bijective hf.isEmbedding (mo33928_angle_surj a)

def mo33928_sol_domain (n : ℕ) (a : ℝ) : Set Mo33928Sol :=
  {x | x.val n ∈ mo33928_circle_domain a}

theorem mo33928_sol_domain_open (n : ℕ) (a : ℝ) : IsOpen (mo33928_sol_domain n a) :=
  isClosed_singleton.isOpen_compl.preimage ((continuous_apply n).comp continuous_subtype_val)

noncomputable def mo33928_sol_chart (n : ℕ) (a : ℝ) :
    (mo33928_kernel n × Ioo a (a+1)) ≃ₜ mo33928_sol_domain n a := by
  let line := fun t : Ioo a (a+1) => mo33928_line ((2:ℝ)^n * t.val)
  have hline (t : Ioo a (a+1)) : (line t).val n = ↑(t.val : ℝ) := mo33928_line_coord n t.val
  let f := fun p : mo33928_kernel n × Ioo a (a+1) => mo33928_sol_add p.1.val (line p.2)
  have hf (p : mo33928_kernel n × Ioo a (a+1)) : (f p).val n = ↑(p.2.val : ℝ) := by
    change p.1.val.val n + (line p.2).val n = _
    rw [show p.1.val.val n = 0 from p.1.property, hline, zero_add]
  let θ (x : mo33928_sol_domain n a) : Ioo a (a+1) :=
    (mo33928_circle_chart a).symm ⟨x.val.val n, x.property⟩
  have hθ (x : mo33928_sol_domain n a) : (↑((θ x).val : ℝ) : UnitAddCircle) = x.val.val n := by
    have hh := congrArg Subtype.val
      ((mo33928_circle_chart a).apply_symm_apply ⟨x.val.val n, x.property⟩)
    exact hh
  let g (x : mo33928_sol_domain n a) := mo33928_sol_sub x.val (line (θ x))
  have hg (x : mo33928_sol_domain n a) : (g x).val n = 0 := by
    change x.val.val n - (line (θ x)).val n = 0
    rw [hline,hθ,sub_self]
  let F : mo33928_kernel n × Ioo a (a+1) → mo33928_sol_domain n a :=
    fun p => ⟨f p,by change (f p).val n ∈ mo33928_circle_domain a; rw [hf]; exact mo33928_angle_mem a p.2⟩
  refine ⟨⟨F,fun x => (⟨g x,hg x⟩,θ x),?_,?_⟩,?_,?_⟩
  · intro p
    have hs : θ (F p) = p.2 := mo33928_angle_inj a ((hθ (F p)).trans (hf p))
    apply Prod.ext
    · apply Subtype.ext
      apply mo33928_sol_eq_coe
      intro k
      change (f p).val k - (line (θ (F p))).val k = p.1.val.val k
      rw [hs]
      exact add_sub_cancel_right _ _
    · exact hs
  · intro x
    apply Subtype.ext
    apply mo33928_sol_eq_coe
    intro k
    change (x.val.val k - (line (θ x)).val k) + (line (θ x)).val k = x.val.val k
    exact sub_add_cancel _ _
  · have hcont : Continuous line := mo33928_line_cont.comp (continuous_const.mul continuous_subtype_val)
    exact (mo33928_sol_add_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (hcont.comp continuous_snd))).subtype_mk _
  · have hcont : Continuous line := mo33928_line_cont.comp (continuous_const.mul continuous_subtype_val)
    have hθc : Continuous θ := (mo33928_circle_chart a).symm.continuous.comp
      (((continuous_apply n).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
    exact ((mo33928_sol_sub_cont.comp (continuous_subtype_val.prodMk (hcont.comp hθc))).subtype_mk _).prodMk hθc

noncomputable def mo33928_real_unit : ℝ ≃ₜ Ioo (0:ℝ) 1 := by
  let f (x : ℝ) := Real.exp x / (1 + Real.exp x)
  have hf (x : ℝ) : f x ∈ Ioo (0:ℝ) 1 := by
    dsimp [f]
    refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
    linarith
  let g (u : Ioo (0:ℝ) 1) := Real.log (u.val / (1-u.val))
  refine ⟨⟨fun x => ⟨f x,hf x⟩,g,?_,?_⟩,?_,?_⟩
  · intro x
    change Real.log (f x / (1-f x)) = x
    have hz : 1 + Real.exp x ≠ 0 := by positivity
    have he : f x / (1-f x) = Real.exp x := by
      have hden : 1 - f x = 1/(1+Real.exp x) := by dsimp [f]; field_simp; ring
      rw [hden]
      dsimp [f]
      field_simp
    rw [he,Real.log_exp]
  · intro u
    apply Subtype.ext
    change f (g u) = u.val
    dsimp [f,g]
    have hu := u.property
    rw [Real.exp_log (div_pos hu.1 (sub_pos.mpr hu.2))]
    have hden : 1 - u.val ≠ 0 := ne_of_gt (sub_pos.mpr hu.2)
    field_simp
    ring
  · exact (Real.continuous_exp.div (continuous_const.add Real.continuous_exp)
      (fun x => show 1+Real.exp x ≠ 0 by positivity)).subtype_mk _
  · have hg' : Continuous (fun u : Ioo (0:ℝ) 1 => u.val / (1-u.val)) :=
      continuous_subtype_val.div (continuous_const.sub continuous_subtype_val)
        (fun u => ne_of_gt (sub_pos.mpr u.property.2))
    exact Real.continuousOn_log.comp_continuous hg'
      (fun u => ne_of_gt (div_pos u.property.1 (sub_pos.mpr u.property.2)))

noncomputable def mo33928_chart_homeo :
    ((ℕ → Bool) × ℝ) ≃ₜ mo33928_sol_domain 0 0 := by
  let e : Ioo (0:ℝ) 1 ≃ₜ Ioo (0:ℝ) (0+1) := Homeomorph.setCongr (by rw [zero_add])
  exact ((mo33928_homeomorph_of_bijective (mo33928_code_cont.isClosedEmbedding mo33928_code_inj).isEmbedding
    mo33928_code_surj).prodCongr (mo33928_real_unit.trans e)).trans (mo33928_sol_chart 0 0)

noncomputable def mo33928_chart_map : (ℕ → Bool) × ℝ → Mo33928Sol :=
  Subtype.val ∘ mo33928_chart_homeo

theorem mo33928_chart_map_open : IsOpenEmbedding mo33928_chart_map :=
  (mo33928_sol_domain_open 0 0).isOpenEmbedding_subtypeVal.comp mo33928_chart_homeo.isOpenEmbedding

theorem mo33928_sol_chart_apply (n : ℕ) (a : ℝ)
    (b : mo33928_kernel n) (t : Ioo a (a+1)) :
    ((mo33928_sol_chart n a) (b,t)).val =
      mo33928_sol_add b.val (mo33928_line ((2:ℝ)^n * t.val)) := rfl

theorem mo33928_chart_slice {X B T : Type*}
    [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace T] {O H : Set X}
    (e : B × T ≃ₜ O)
    (hB : ∀ S : Set B, IsConnected S → S.Subsingleton)
    (hO : H ⊆ O) (hc : IsConnected H) (hn : H.Nontrivial) :
    ∃ b : B, ∃ V : Set T, IsConnected V ∧ V.Nontrivial ∧
      ∀ t ∈ V, (e (b,t)).val ∈ H := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp hc
  let p (x : H) : B × T := e.symm ⟨x.val,hO x.property⟩
  have hp : Continuous p := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have he (x : H) : (e (p x)).val = x.val :=
    congrArg Subtype.val (e.apply_symm_apply ⟨x.val,hO x.property⟩)
  obtain ⟨x,hx,y,hy,hxy⟩ := hn
  let x' : H := ⟨x,hx⟩
  let y' : H := ⟨y,hy⟩
  let b := (p x').1
  have hb (z : H) : (p z).1 = b :=
    hB _ (isConnected_range hp.fst) (mem_range_self z) (mem_range_self x')
  have hne : (p x').2 ≠ (p y').2 := by
    intro heq
    have hpp : p x' = p y' := Prod.ext (hb y').symm heq
    exact hxy ((he x').symm.trans ((congrArg (fun q => (e q).val) hpp).trans (he y')))
  refine ⟨b,range (fun z : H => (p z).2), isConnected_range hp.snd,
    ⟨_,mem_range_self x',_,mem_range_self y',hne⟩,?_⟩
  rintro t ⟨z,rfl⟩
  rw [← hb z, Prod.mk.eta, he]
  exact z.property

theorem mo33928_kernel_totally (n : ℕ) (S : Set (mo33928_kernel n))
    (hS : IsConnected S) : S.Subsingleton := by
  intro x hx y hy
  have hc : IsConnected ((Subtype.val : mo33928_kernel n → Mo33928Sol) '' S) :=
    hS.image _ continuous_subtype_val.continuousOn
  have hsub : (Subtype.val : mo33928_kernel n → Mo33928Sol) '' S ⊆ mo33928_kernel n := by
    rintro _ ⟨z,hz,rfl⟩
    exact z.property
  exact Subtype.ext (mo33928_kernel_subsingleton hc hsub ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩)

theorem mo33928_cantor_totally (S : Set (ℕ → Bool))
    (hS : IsConnected S) : S.Subsingleton := by
  intro x hx y hy
  exact mo33928_code_inj (mo33928_kernel_totally 0 _ (hS.image _ mo33928_code_cont.continuousOn)
    ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩)

theorem mo33928_surj_coord_dense (H : Set Mo33928Sol)
    (hs : ∀ n : ℕ, Function.Surjective (fun x : H => x.val.val n)) : Dense H := by
  let f (x : H) : ℕ → UnitAddCircle := x.val.val
  have hg : Continuous (fun x : UnitAddCircle => 2 • x) := by
    rw [show (fun x : UnitAddCircle => 2 • x) = fun x => x+x by funext x; exact two_nsmul x]
    fun_prop
  have he := mo33928_tower_eq_closure (f := f) hg (fun x => x.val.property) hs
  have hf : range f = (Subtype.val : Mo33928Sol → ℕ → UnitAddCircle) '' H := by
    ext x
    exact ⟨fun ⟨y,hy⟩ => ⟨y.val,y.property,hy⟩, fun ⟨y,hy,heq⟩ => ⟨⟨y,hy⟩,heq⟩⟩
  rw [hf] at he
  intro x
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← he]
  exact x.property

theorem mo33928_integer_zero (z : ℤ) : (↑((z : ℝ)) : UnitAddCircle) = 0 := by
  exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨z,by simp⟩

theorem mo33928_sol_segments (H : Set Mo33928Sol) (hn : H.Nontrivial) (hc : IsConnected H)
    (hnd : ¬ Dense H) :
    ∃ (c : ℕ → Bool) (a b : ℝ), a < b ∧ (fun t => mo33928_chart_map (c,t)) '' Ioo a b ⊆ H := by
  classical
  have hex : ∃ n : ℕ, ¬ Function.Surjective (fun x : H => x.val.val n) := by
    by_contra h
    push Not at h
    exact hnd (mo33928_surj_coord_dense H h)
  obtain ⟨n,hn_s⟩ := hex
  unfold Function.Surjective at hn_s
  push Not at hn_s
  obtain ⟨y,hy⟩ := hn_s
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ)) y
  have hO : H ⊆ mo33928_sol_domain n a := fun x hx hx_eq => hy ⟨x,hx⟩ (hx_eq.trans ha)
  obtain ⟨b,T,hTc,hTn,hTseg⟩ := mo33928_chart_slice (mo33928_sol_chart n a)
    (mo33928_kernel_totally n) hO hc hn
  let V := (Subtype.val : Ioo a (a+1) → ℝ) '' T
  have hVc : IsConnected V := hTc.image _ continuous_subtype_val.continuousOn
  have hVn : V.Nontrivial := hTn.image Subtype.val_injective
  have hVseg (t : ℝ) (ht : t ∈ V) :
      mo33928_sol_add b.val (mo33928_line ((2:ℝ)^n*t)) ∈ H := by
    obtain ⟨t',ht',rfl⟩ := ht
    simpa only [mo33928_sol_chart_apply] using hTseg t' ht'
  obtain ⟨u,v,hu,hv,huv⟩ : ∃ u v : ℝ, u ∈ V ∧ v ∈ V ∧ u < v := by
    obtain ⟨w,hw,z,hz,hne⟩ := hVn
    exact (lt_or_gt_of_ne hne).elim (fun h => ⟨w,z,hw,hz,h⟩) (fun h => ⟨z,w,hz,hw,h⟩)
  have hIV : Icc u v ⊆ V := hVc.2.ordConnected.out hu hv
  let A := (2:ℝ)^n*u
  let B := (2:ℝ)^n*v
  have hAB : A < B := mul_lt_mul_of_pos_left huv (by positivity)
  obtain ⟨r,hr⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ)) (b.val.val 0)
  let k := ⌊r+A⌋
  let D := min B ((k:ℝ)+1-r)
  have hAD : A < D := lt_min hAB (by
    dsimp [k]
    linarith [Int.lt_floor_add_one (r+A)])
  obtain ⟨s,hsA,hsD⟩ := exists_between hAD
  obtain ⟨t,hst,htD⟩ := exists_between hsD
  have htB := htD.trans_le (min_le_left B ((k:ℝ)+1-r))
  have hl (g : ℝ) (hg : g ∈ Icc s t) : (k:ℝ) < r+g := by
    have hh := Int.floor_le (r+A)
    exact lt_of_le_of_lt hh (by linarith [hg.1])
  have hh (g : ℝ) (hg : g ∈ Icc s t) : r+g < (k:ℝ)+1 := by
    have htg := hg.2.trans_lt (htD.trans_le (min_le_right B _))
    linarith
  let f (g : ℝ) := mo33928_sol_add b.val (mo33928_line g)
  let P := f '' Icc s t
  have hf : Continuous f := mo33928_sol_add_cont.comp (continuous_const.prodMk mo33928_line_cont)
  have hPc : IsConnected P := (isConnected_Icc hst.le).image f hf.continuousOn
  have hf0 (g : ℝ) : (f g).val 0 = (↑(r+g : ℝ) : UnitAddCircle) := by
    change b.val.val 0 + (↑(g / (2:ℝ)^0) : UnitAddCircle) = _
    rw [pow_zero, div_one, ← hr]
    exact (map_add (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))) r g).symm
  have hPn : P.Nontrivial := by
    have hs : s ∈ Icc s t := ⟨le_rfl,hst.le⟩
    have ht : t ∈ Icc s t := ⟨hst.le,le_rfl⟩
    refine ⟨f s,⟨s,hs,rfl⟩,f t,⟨t,ht,rfl⟩,?_⟩
    intro he
    have hs0 : (↑(r+s : ℝ) : UnitAddCircle) = ↑(r+t : ℝ) := by
      simpa only [hf0] using congrArg (fun x : Mo33928Sol => x.val 0) he
    have he' := mo33928_angle_inj (k:ℝ)
      (a₁ := ⟨r+s,hl s hs,hh s hs⟩) (a₂ := ⟨r+t,hl t ht,hh t ht⟩) hs0
    have hst' : r+s = r+t := congrArg Subtype.val he'
    linarith
  have hPH : P ⊆ H := by
    rintro _ ⟨g,hg,rfl⟩
    have hpos : 0 < (2:ℝ)^n := by positivity
    have hg' : g/(2:ℝ)^n ∈ Icc u v :=
      ⟨(le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact hsA.le.trans hg.1),
        (div_le_iff₀ hpos).mpr (by rw [mul_comm]; exact hg.2.trans htB.le)⟩
    have he := hVseg (g/(2:ℝ)^n) (hIV hg')
    rw [mul_div_cancel₀ _ (ne_of_gt hpos)] at he
    exact he
  have hPO : P ⊆ mo33928_sol_domain 0 0 := by
    rintro _ ⟨g,hg,rfl⟩
    have hne : (↑(r+g : ℝ) : UnitAddCircle) ≠ ↑(k:ℝ) :=
      mo33928_angle_mem (k:ℝ) ⟨r+g,hl g hg,hh g hg⟩
    change (f g).val 0 ≠ (↑(0:ℝ) : UnitAddCircle)
    rw [hf0]
    simpa [mo33928_integer_zero] using hne
  obtain ⟨c,W,hWc,hWn,hWseg⟩ := mo33928_chart_slice mo33928_chart_homeo
    mo33928_cantor_totally hPO hPc hPn
  obtain ⟨a,b,ha,hb,hab⟩ : ∃ a b : ℝ, a ∈ W ∧ b ∈ W ∧ a < b := by
    obtain ⟨x,hx,y,hy,hne⟩ := hWn
    exact (lt_or_gt_of_ne hne).elim (fun h => ⟨x,y,hx,hy,h⟩) (fun h => ⟨y,x,hy,hx,h⟩)
  refine ⟨c,a,b,hab,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  exact hPH (hWseg s (hWc.2.ordConnected.out ha hb ⟨hs.1.le,hs.2.le⟩))

noncomputable def mo33928_z (x : Mo33928Sol) (n : ℕ) : ℂ :=
  (AddCircle.toCircle (x.val n) : ℂ)

theorem mo33928_z_norm (x : Mo33928Sol) (n : ℕ) : ‖mo33928_z x n‖ = 1 :=
  by
  have h := (AddCircle.toCircle (x.val n)).property
  simpa [mo33928_z, Submonoid.unitSphere, Metric.mem_sphere, dist_zero_right] using h

theorem mo33928_z_cont (n : ℕ) : Continuous (fun x : Mo33928Sol => mo33928_z x n) :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
    ((continuous_apply n).comp continuous_subtype_val))

theorem mo33928_z_inj (x y : Mo33928Sol) (n : ℕ) (h : mo33928_z x n = mo33928_z y n) :
    x.val n = y.val n :=
  (AddCircle.homeomorphCircle (by norm_num : (1:ℝ) ≠ 0)).injective
    (by apply Subtype.ext; simpa only [AddCircle.homeomorphCircle_apply, mo33928_z] using h)

theorem mo33928_z_sq (x : Mo33928Sol) (n : ℕ) :
    mo33928_z x (n+1) * mo33928_z x (n+1) = mo33928_z x n := by
  have hh := congrArg (fun u : UnitAddCircle => (AddCircle.toCircle u : ℂ)) (x.property n)
  simpa [mo33928_z, two_nsmul, AddCircle.toCircle_add] using hh

noncomputable def mo33928_base : ℝ := 1/3

noncomputable def mo33928_term (x : Mo33928Sol) (n : ℕ) : ℂ :=
  ((mo33928_base^n : ℝ) : ℂ) * mo33928_z x n

theorem mo33928_base_pos : 0 < mo33928_base := by norm_num [mo33928_base]

theorem mo33928_base_lt : mo33928_base < 1 := by norm_num [mo33928_base]

theorem mo33928_term_norm (x : Mo33928Sol) (n : ℕ) :
    ‖mo33928_term x n‖ = mo33928_base^n := by
  rw [mo33928_term, norm_mul, mo33928_z_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg mo33928_base_pos.le _)]

theorem mo33928_term_summable (x : Mo33928Sol) : Summable (mo33928_term x) :=
  (summable_geometric_of_lt_one mo33928_base_pos.le mo33928_base_lt).of_norm_bounded
    (fun n => (mo33928_term_norm x n).le)

noncomputable def mo33928_w (x : Mo33928Sol) : ℂ := ∑' n, mo33928_term x n

theorem mo33928_w_cont : Continuous mo33928_w := by
  apply continuous_tsum
  · intro n
    exact continuous_const.mul (mo33928_z_cont n)
  · exact summable_geometric_of_lt_one mo33928_base_pos.le mo33928_base_lt
  · intro n x
    exact (mo33928_term_norm x n).le

theorem mo33928_embed_inj_pair {x y : Mo33928Sol}
    (h0 : mo33928_z x 0 = mo33928_z y 0) (hw : mo33928_w x = mo33928_w y) : x = y := by
  classical
  by_contra hne
  have hex : ∃ n : ℕ, mo33928_z x n ≠ mo33928_z y n := by
    by_contra h
    push Not at h
    exact hne (mo33928_sol_eq_coe (fun n => mo33928_z_inj x y n (h n)))
  let n := Nat.find hex
  have hn : mo33928_z x n ≠ mo33928_z y n := Nat.find_spec hex
  have hn0 : n ≠ 0 := fun h => hn (h ▸ h0)
  have hearlier : ∀ k < n, mo33928_z x k = mo33928_z y k := by
    intro k hk
    by_contra hb
    exact (Nat.not_lt_of_ge (Nat.find_min' hex hb)) hk
  obtain ⟨k,hkn⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  have hsquare : mo33928_z x n * mo33928_z x n = mo33928_z y n * mo33928_z y n := by
    rw [hkn, mo33928_z_sq, mo33928_z_sq]
    exact hearlier k (by omega)
  have hsumzero : mo33928_z x n + mo33928_z y n = 0 := by
    have hm : (mo33928_z x n - mo33928_z y n) * (mo33928_z x n + mo33928_z y n) = 0 := by
      linear_combination hsquare
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hn)
  have hnormDiff : ‖mo33928_z x n - mo33928_z y n‖ = 2 := by
    have he : mo33928_z x n - mo33928_z y n = (2:ℂ) * mo33928_z x n := by
      linear_combination -hsumzero
    rw [he, norm_mul, mo33928_z_norm, mul_one]
    norm_num
  let d (j : ℕ) := mo33928_term x j - mo33928_term y j
  have hd : Summable d := (mo33928_term_summable x).sub (mo33928_term_summable y)
  have hz : (∑' j, d j) = 0 := by
    rw [show (∑' j, d j) = mo33928_w x - mo33928_w y from
      (mo33928_term_summable x).tsum_sub (mo33928_term_summable y), hw, sub_self]
  have hprefix : (∑ j ∈ Finset.range n, d j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [d, mo33928_term, hearlier j (Finset.mem_range.mp hj)]
  have heq : d n + (∑' j, d (j+(n+1))) = 0 := by
    have hh := hd.sum_add_tsum_nat_add (n+1)
    rw [Finset.sum_range_succ, hprefix, zero_add, hz] at hh
    exact hh
  have hlarge : ‖d n‖ = mo33928_base^n*2 := by
    change ‖((mo33928_base^n : ℝ) : ℂ)*mo33928_z x n -
      ((mo33928_base^n : ℝ) : ℂ)*mo33928_z y n‖ = _
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg mo33928_base_pos.le _), hnormDiff]
  have htbound (j : ℕ) : ‖d (j+(n+1))‖ ≤ 2 * mo33928_base^(j+(n+1)) := by
    calc
      _ ≤ ‖mo33928_term x (j+(n+1))‖ + ‖mo33928_term y (j+(n+1))‖ := norm_sub_le _ _
      _ = _ := by rw [mo33928_term_norm, mo33928_term_norm, two_mul]
  have hgeos : Summable (fun j : ℕ => 2 * mo33928_base^(j+(n+1))) := by
    exact ((summable_nat_add_iff (n+1)).mpr
      (summable_geometric_of_lt_one mo33928_base_pos.le mo33928_base_lt)).mul_left 2
  have htail : ‖∑' j, d (j+(n+1))‖ ≤ mo33928_base^n := by
    calc
      _ ≤ ∑' j, 2 * mo33928_base^(j+(n+1)) := (norm_tsum_le_tsum_norm (((summable_nat_add_iff (n+1)).mpr hd).norm)).trans (Summable.tsum_le_tsum htbound
        (((summable_nat_add_iff (n+1)).mpr hd).norm) hgeos)
      _ = _ := by
        simp_rw [pow_add mo33928_base _ (n+1), ← mul_assoc, tsum_mul_right,
          tsum_mul_left, tsum_geometric_of_lt_one mo33928_base_pos.le mo33928_base_lt,
          pow_succ mo33928_base n]
        unfold mo33928_base
        ring
  have he' : d n = -(∑' j, d (j+(n+1))) := eq_neg_of_add_eq_zero_left heq
  have hnrm : ‖d n‖ = ‖∑' j, d (j+(n+1))‖ := by rw [he', norm_neg]
  linarith [pow_pos mo33928_base_pos n]

noncomputable def mo33928_embed (x : Mo33928Sol) : EuclideanSpace ℝ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![(mo33928_z x 0).re, (mo33928_z x 0).im,
    (mo33928_w x).re, (mo33928_w x).im]

theorem mo33928_embed_cont : Continuous mo33928_embed := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Complex.continuous_re.comp (mo33928_z_cont 0)
  · exact Complex.continuous_im.comp (mo33928_z_cont 0)
  · exact Complex.continuous_re.comp mo33928_w_cont
  · exact Complex.continuous_im.comp mo33928_w_cont

theorem mo33928_embed_injective : Function.Injective mo33928_embed := by
  intro x y he
  have hcoords (i : Fin 4) := congrArg (fun v => (WithLp.equiv 2 (Fin 4 → ℝ) v) i) he
  apply mo33928_embed_inj_pair
  · apply Complex.ext
    · exact hcoords 0
    · exact hcoords 1
  · apply Complex.ext
    · exact hcoords 2
    · exact hcoords 3

theorem mo33928_subtype_val_isGδ {M : Type*} [MetricSpace M] {K : Set M}
    (hK : IsClosed K) {S : Set K} (hS : IsGδ S) :
    IsGδ ((Subtype.val : K → M) '' S) := by
  obtain ⟨f, hfo, hf⟩ := isGδ_iff_eq_iInter_nat.mp hS
  have he (n : ℕ) : ∃ U : Set M, IsOpen U ∧ (Subtype.val : K → M) ⁻¹' U = f n :=
    isOpen_induced_iff.mp (hfo n)
  choose U hU hUf using he
  have hs : (Subtype.val : K → M) '' S = K ∩ ⋂ n, U n := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨y.property, mem_iInter.mpr (fun n => ?_)⟩
      change y ∈ (Subtype.val : K → M) ⁻¹' U n
      rw [hUf n]
      exact mem_iInter.mp (hf ▸ hy) n
    · rintro ⟨hxK,hxU⟩
      refine ⟨⟨x,hxK⟩, ?_, rfl⟩
      rw [hf]
      apply mem_iInter.mpr
      intro n
      rw [← hUf n]
      exact mem_iInter.mp hxU n
  rw [hs]
  exact hK.isGδ.inter (IsGδ.iInter (fun n => (hU n).isGδ))

theorem mo33928_subtype_wide_counterexample {M : Type*} [MetricSpace M]
    {K : Set M} (hK : IsClosed K)
    {W : Set K} (hi : W.Infinite) (hc : IsConnected W) (hg : IsGδ W)
    (wide : ∀ H : Set K, H ⊆ W → H.Nontrivial → IsConnected H → W ⊆ closure H) :
    ∃ S : Set M, S.Infinite ∧ IsConnected S ∧ IsGδ S ∧
      (∀ H : Set M, H ⊆ S → H.Nontrivial → IsConnected H → S ⊆ closure H) := by
  let f : K → M := Subtype.val
  let S := f '' W
  refine ⟨S, Infinite.image Subtype.val_injective.injOn hi, hc.image f continuous_subtype_val.continuousOn,
    mo33928_subtype_val_isGδ hK hg, ?_⟩
  intro H hsub hn hcon
  let H' := f ⁻¹' H
  have hH' : f '' H' = H := image_preimage_eq_of_subset
    (hsub.trans (image_subset_range _ _))
  have hsub' : H' ⊆ W := by
    intro w hw
    obtain ⟨w', hw', heq⟩ := hsub hw
    exact (Subtype.val_injective heq) ▸ hw'
  have hn' : H'.Nontrivial := by
    have hh : (f '' H').Nontrivial := hH'.symm ▸ hn
    obtain ⟨a, ⟨a', ha', rfl⟩, b, ⟨b', hb', rfl⟩, hab⟩ := hh
    exact ⟨a',ha',b',hb',fun he => hab (congrArg f he)⟩
  have hcon' : IsConnected H' := by
    refine ⟨?_, ?_⟩
    · obtain ⟨w, hw, _, _, _⟩ := hn'
      exact ⟨w, hw⟩
    · rw [isPreconnected_iff_subset_of_disjoint]
      intro U V hU hV hcov hdis
      obtain ⟨A, hA, rfl⟩ := isOpen_induced_iff.mp hU
      obtain ⟨B, hB, rfl⟩ := isOpen_induced_iff.mp hV
      have hh := isPreconnected_iff_subset_of_disjoint.mp hcon.2 A B hA hB
      have hcov' : H ⊆ A ∪ B := by
        intro x hx
        rw [← hH'] at hx
        obtain ⟨w, hw, rfl⟩ := hx
        exact hcov hw
      have hdis' : H ∩ (A ∩ B) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx, hxA, hxB⟩
        rw [← hH'] at hx
        obtain ⟨w, hw, rfl⟩ := hx
        have hbad : w ∈ H' ∩ ((Subtype.val ⁻¹' A) ∩ (Subtype.val ⁻¹' B)) :=
          ⟨hw,hxA,hxB⟩
        rwa [hdis] at hbad
      exact (hh hcov' hdis').imp (fun h _ hw => h hw) (fun h _ hw => h hw)
  intro x hx
  obtain ⟨w, hw, rfl⟩ := hx
  have hfx : f w ∈ closure (f '' H') :=
    image_closure_subset_closure_image continuous_subtype_val ⟨w, wide H' hsub' hn' hcon' hw, rfl⟩
  rwa [hH'] at hfx

theorem mo33928_compact_model_counterexample {M : Type*} [MetricSpace M]
    {K : Set M} (hK : IsCompact K) (hKc : IsConnected K)
    (e : (ℕ → Bool) × ℝ → K) (he : IsOpenEmbedding e)
    (F : (ℕ × ℚ) → Set ((ℕ → Bool) × ℝ))
    (hclosed : ∀ i, IsCompact (F i))
    (hsparse : ∀ i (c : ℕ → Bool) (a b : ℝ), a < b → ∃ t ∈ Ioo a b, (c,t) ∉ F i)
    (hsp : ∀ i (U : Set (ℕ → Bool)), IsOpen U → U.Nonempty →
      ∃ c ∈ U, ∃ l r, mo33928_split_at (F i) c l r)
    (hcuts : ∀ (c : ℕ → Bool) (a b : ℝ), a < b → ∃ t ∈ Ioo a b, ∃ i, (c,t) ∈ F i)
    (hsegments : ∀ H : Set K, H.Nontrivial → IsConnected H → ¬ Dense H →
      ∃ (c : ℕ → Bool) (a b : ℝ), a < b ∧ (fun t => e (c,t)) '' Ioo a b ⊆ H) :
    ∃ S : Set M, S.Infinite ∧ IsConnected S ∧ IsGδ S ∧
      (∀ H : Set M, H ⊆ S → H.Nontrivial → IsConnected H → S ⊆ closure H) := by
  let : CompleteSpace K := hK.isComplete.completeSpace_coe
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hKc
  obtain ⟨W, hWi, hWc, hWg, hWw⟩ :=
    mo33928_chart_counterexample e he F hclosed hsparse hsp hcuts hsegments
  exact mo33928_subtype_wide_counterexample hK.isClosed hWi hWc hWg hWw

theorem mo33928_homeomorph_segments {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X ≃ₜ Y) (e : (ℕ → Bool) × ℝ → X)
    (hs : ∀ H : Set X, H.Nontrivial → IsConnected H → ¬ Dense H →
      ∃ (c : ℕ → Bool) (a b : ℝ), a < b ∧ (fun t => e (c,t)) '' Ioo a b ⊆ H) :
    ∀ H : Set Y, H.Nontrivial → IsConnected H → ¬ Dense H →
      ∃ (c : ℕ → Bool) (a b : ℝ), a < b ∧ (fun t => g (e (c,t))) '' Ioo a b ⊆ H := by
  intro H hn hc hnd
  let A := g.symm '' H
  have hA : g '' A = H := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      simpa
    · intro hx
      exact ⟨g.symm x,⟨x,hx,rfl⟩,g.apply_symm_apply x⟩
  have hndA : ¬ Dense A := by
    intro ha
    apply hnd
    intro y
    have hy : g.symm y ∈ closure A := ha _
    have hgy := image_closure_subset_closure_image g.continuous
      (show g (g.symm y) ∈ g '' closure A from ⟨g.symm y,hy,rfl⟩)
    rwa [g.apply_symm_apply,hA] at hgy
  obtain ⟨c,a,b,hab,hseg⟩ := hs A (hn.image g.symm.injective)
    (hc.image _ g.symm.continuous.continuousOn) hndA
  refine ⟨c,a,b,hab,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  rw [← hA]
  exact ⟨e (c,t),hseg ⟨t,ht,rfl⟩,rfl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_33928.main) := by
  intro claim
  let E := EuclideanSpace ℝ (Fin 4)
  let M := ULift E
  let iso : M ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ulift ℝ E
  have ambient : (∃ n : ℕ, Nonempty (M ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) ∨
      (¬ FiniteDimensional ℝ M ∧ TopologicalSpace.SeparableSpace M ∧ CompleteSpace M) :=
    Or.inl ⟨4, ⟨iso⟩⟩
  let : CompactSpace Mo33928Sol := isCompact_iff_compactSpace.mp mo33928_solenoid_compact_connected.1
  let : ConnectedSpace Mo33928Sol := isConnected_iff_connectedSpace.mp mo33928_solenoid_compact_connected.2
  let f : Mo33928Sol → M := iso.symm ∘ mo33928_embed
  have hf : Continuous f := iso.symm.continuous.comp mo33928_embed_cont
  have hfi : Function.Injective f := iso.symm.injective.comp mo33928_embed_injective
  let K := range f
  have hK : IsCompact K := isCompact_range hf
  let e : Mo33928Sol ≃ₜ K := (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorph
  obtain ⟨S,hsi,hsc,hsG,hwide⟩ := mo33928_compact_model_counterexample hK
    (isConnected_range hf) (e ∘ mo33928_chart_map) (e.isOpenEmbedding.comp mo33928_chart_map_open)
    mo33928_cut mo33928_cut_compact mo33928_cut_sparse mo33928_cut_split mo33928_cuts_dense_fiber
    (mo33928_homeomorph_segments e mo33928_chart_map mo33928_sol_segments)
  exact mo33928_wide_excludes_witness hwide (claim M ambient S ⟨hsi,hsc,hsG⟩)
