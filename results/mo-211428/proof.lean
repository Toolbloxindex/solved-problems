-- sprint: S117
-- model: gpt-6.2-sol
-- Adapted from the preceding factory Sol proof attempt.
import OMAStatements.S_mo_211428

open MeasureTheory Set Filter
open scoped ENNReal

namespace OMA.Mo211428

noncomputable def categoryMass {K : Type*} [TopologicalSpace K] (s : Set K) : ℝ≥0∞ := by
  classical
  exact if IsMeagre s then 0 else ⊤

noncomputable def categoryMeasure (K : Type*) [TopologicalSpace K] [MeasurableSpace K] :
    Measure K := by
  classical
  refine Measure.ofMeasurable (fun s _ => categoryMass s) ?_ ?_
  · have h : IsMeagre (∅ : Set K) :=
      isMeagre_iff_countable_union_isNowhereDense.mpr
        ⟨∅, by simp, countable_empty, by simp⟩
    simp [categoryMass, h]
  · intro f _ _
    by_cases h : ∀ i, IsMeagre (f i)
    · simp [categoryMass, isMeagre_iUnion h, h]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hu : ¬IsMeagre (⋃ j, f j) := fun hu => hi (hu.mono (subset_iUnion f i))
      simp only [categoryMass, if_neg hu]
      symm
      apply top_unique
      simpa only [if_neg hi] using
        (ENNReal.le_tsum (f := fun j => if IsMeagre (f j) then 0 else ⊤) i)

lemma categoryMeasure_apply {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    (s : Set K) (hs : MeasurableSet s) :
    categoryMeasure K s = categoryMass s := by
  classical
  unfold categoryMeasure
  exact Measure.ofMeasurable_apply s hs

universe u

abbrev Slalom := ULift.{u} {p : ℕ → Finset ℕ // ∀ n : ℕ, (p n).card ≤ n + 1}

def Slalom.val (x : Slalom.{u}) : ℕ → Finset ℕ := x.down.val

lemma Slalom.property (x : Slalom.{u}) (n : ℕ) : (x.val n).card ≤ n + 1 :=
  x.down.property n

def Slalom.make (x : ℕ → Finset ℕ) (h : ∀ n : ℕ, (x n).card ≤ n + 1) : Slalom.{u} :=
  ⟨⟨x, h⟩⟩

def basic (p : Slalom.{u}) (k : ℕ) (fs : Finset (ℕ → ℕ)) : Set Slalom.{u} :=
  {x | (∀ n < k, x.val n = p.val n) ∧ ∀ f ∈ fs, ∀ n ≥ k, f n ∈ x.val n}

def slalomTopology : TopologicalSpace Slalom.{u} :=
  TopologicalSpace.generateFrom (Set.range fun c : Slalom.{u} × ℕ × Finset (ℕ → ℕ) =>
    basic c.1 c.2.1 c.2.2)

lemma open_basic (p : Slalom.{u}) (k : ℕ) (fs : Finset (ℕ → ℕ)) :
    @IsOpen Slalom.{u} slalomTopology (basic p k fs) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨⟨p, k, fs⟩, rfl⟩

lemma basic_nonempty (p : Slalom.{u}) (k : ℕ) (fs : Finset (ℕ → ℕ))
    (h : fs.card ≤ k + 1) : (basic p k fs).Nonempty := by
  classical
  let x : ℕ → Finset ℕ := fun n => if n < k then p.val n else fs.image (fun f => f n)
  have hx (n : ℕ) : (x n).card ≤ n + 1 := by
    by_cases hn : n < k
    · simpa [x, hn] using p.property n
    · simpa [x, hn] using
        (Finset.card_image_le.trans (h.trans (by omega)) :
          (fs.image (fun f => f n)).card ≤ n + 1)
  exact ⟨Slalom.make x hx, fun n hn => if_pos hn, fun f hf n hn => by
    change f n ∈ x n
    rw [show x n = fs.image (fun g => g n) from if_neg (Nat.not_lt.mpr hn)]
    exact Finset.mem_image_of_mem _ hf⟩

lemma basic_refine {p x : Slalom.{u}} {k l : ℕ} {fs gs : Finset (ℕ → ℕ)}
    (hx : x ∈ basic p k fs) (hkl : k ≤ l) (hfg : fs ⊆ gs) :
    basic x l gs ⊆ basic p k fs := by
  intro y hy
  refine ⟨fun n hn => (hy.1 n (lt_of_lt_of_le hn hkl)).trans (hx.1 n hn), ?_⟩
  intro f hf n hn
  by_cases hnl : n < l
  · rw [hy.1 n hnl]
    exact hx.2 f hf n hn
  · exact hy.2 f (hfg hf) n (Nat.le_of_not_gt hnl)

def hits (n m : ℕ) : Set Slalom.{u} := {x | m ∈ x.val n}

lemma open_hits (n m : ℕ) : @IsOpen Slalom.{u} slalomTopology (hits n m) := by
  letI : TopologicalSpace Slalom.{u} := slalomTopology
  have he : hits n m = ⋃ x : hits n m, basic x.val (n + 1) ∅ := by
    ext y
    constructor
    · intro hy
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, fun _ _ => rfl, by simp⟩
    · intro hy
      obtain ⟨x, hx⟩ := mem_iUnion.mp hy
      change m ∈ y.val n
      rw [hx.1 n (by omega)]
      exact x.property
  rw [he]
  exact isOpen_iUnion fun x => open_basic x.val (n + 1) ∅

lemma slalom_basis_at {U : Set Slalom.{u}} (hU : @IsOpen Slalom.{u} slalomTopology U)
    {x : Slalom.{u}} (hx : x ∈ U) :
    ∃ k fs, x ∈ basic x k fs ∧ basic x k fs ⊆ U := by
  classical
  revert hx
  induction hU with
  | basic _ h =>
    obtain ⟨⟨p, k, fs⟩, rfl⟩ := h
    intro hx
    exact ⟨k, fs, ⟨fun _ _ => rfl, hx.2⟩, basic_refine hx le_rfl (fun _ hf => hf)⟩
  | univ =>
    intro _
    exact ⟨0, ∅, ⟨fun _ _ => rfl, by simp⟩, subset_univ _⟩
  | inter _ _ _ _ ihU ihV =>
    rintro ⟨hxU, hxV⟩
    obtain ⟨k, fs, hxfs, hs⟩ := ihU hxU
    obtain ⟨l, gs, hxgs, ht⟩ := ihV hxV
    refine ⟨max k l, fs ∪ gs, ⟨fun _ _ => rfl, ?_⟩, ?_⟩
    · intro f hf n hn
      rcases Finset.mem_union.mp hf with hf | hf
      · exact hxfs.2 f hf n ((le_max_left k l).trans hn)
      · exact hxgs.2 f hf n ((le_max_right k l).trans hn)
    · intro y hy
      exact ⟨hs (basic_refine hxfs (le_max_left k l) Finset.subset_union_left hy),
        ht (basic_refine hxgs (le_max_right k l) Finset.subset_union_right hy)⟩
  | sUnion _ _ ih =>
    intro hx
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp hx
    obtain ⟨k, fs, hxf, hsub⟩ := ih V hV hxV
    exact ⟨k, fs, hxf, hsub.trans (subset_sUnion_of_mem hV)⟩

lemma slalom_basis_large {U : Set Slalom.{u}} (hU : @IsOpen Slalom.{u} slalomTopology U)
    {x : Slalom.{u}} (hx : x ∈ U) (N : ℕ) :
    ∃ k fs, N ≤ k ∧ x ∈ basic x k fs ∧ basic x k fs ⊆ U := by
  obtain ⟨k, fs, hxf, hsub⟩ := slalom_basis_at hU hx
  exact ⟨max k N, fs, le_max_right k N,
    ⟨fun _ _ => rfl, fun f hf n hn => hxf.2 f hf n ((le_max_left k N).trans hn)⟩,
    (basic_refine hxf (le_max_left k N) (fun _ hf => hf)).trans hsub⟩

structure Stem where
  point : Slalom.{u}
  length : ℕ
  obligations : Finset (ℕ → ℕ)
  mem_basic : point ∈ basic point length obligations

def Stem.carrier (c : Stem.{u}) : Set Slalom.{u} := basic c.point c.length c.obligations

lemma Stem.nonempty (c : Stem.{u}) : c.carrier.Nonempty := ⟨c.point, c.mem_basic⟩

lemma Stem.open_carrier (c : Stem.{u}) : @IsOpen Slalom.{u} slalomTopology c.carrier :=
  open_basic c.point c.length c.obligations

lemma slalom_fusion (c : Stem.{u}) (q : ℕ → Set Slalom.{u})
    (ho : ∀ n, @IsOpen Slalom.{u} slalomTopology (q n))
    (hd : ∀ n, @Dense Slalom.{u} slalomTopology (q n)) :
    ∃ x ∈ c.carrier, ∀ n, x ∈ q n := by
  classical
  letI : TopologicalSpace Slalom.{u} := slalomTopology
  have hex (n : ℕ) (a : Stem.{u}) :
      ∃ b : Stem.{u}, n + 1 ≤ b.length ∧ b.carrier ⊆ a.carrier ∩ q n := by
    obtain ⟨x, hxa, hxq⟩ := (hd n).inter_open_nonempty _ a.open_carrier a.nonempty
    obtain ⟨k, fs, hk, hxf, hsub⟩ :=
      slalom_basis_large (a.open_carrier.inter (ho n)) ⟨hxa, hxq⟩ (n + 1)
    exact ⟨⟨x, k, fs, hxf⟩, hk, hsub⟩
  let a : ℕ → Stem.{u} := Nat.rec c (fun n d => (hex n d).choose)
  have ha (n : ℕ) :
      n + 1 ≤ (a (n + 1)).length ∧ (a (n + 1)).carrier ⊆ (a n).carrier ∩ q n :=
    (hex n (a n)).choose_spec
  have hmono : Antitone (fun n => (a n).carrier) :=
    antitone_nat_of_succ_le fun n => (ha n).2.trans inter_subset_left
  let x : Slalom.{u} := Slalom.make (fun n => (a (n + 1)).point.val n)
    (fun n => (a (n + 1)).point.property n)
  have hval (j n : ℕ) : x.val n = (a (max j (n + 1))).point.val n := by
    have hm : (a (max j (n + 1))).point ∈ (a (n + 1)).carrier :=
      hmono (le_max_right j (n + 1)) (a (max j (n + 1))).mem_basic
    exact (hm.1 n (lt_of_lt_of_le (Nat.lt_succ_self n) (ha n).1)).symm
  have hx (j : ℕ) : x ∈ (a j).carrier := by
    have hm (n : ℕ) : (a (max j (n + 1))).point ∈ (a j).carrier :=
      hmono (le_max_left j (n + 1)) (a (max j (n + 1))).mem_basic
    refine ⟨fun n hn => (hval j n).trans ((hm n).1 n hn), ?_⟩
    intro f hf n hn
    rw [hval j n]
    exact (hm n).2 f hf n hn
  exact ⟨x, hx 0, fun n => (ha n).2 (hx (n + 1)) |>.2⟩


lemma slalom_baire : @BaireSpace Slalom.{u} slalomTopology := by
  letI : TopologicalSpace Slalom.{u} := slalomTopology
  refine ⟨fun q ho hd x => ?_⟩
  rw [mem_closure_iff]
  intro U hU hxU
  obtain ⟨k, fs, hxf, hsub⟩ := slalom_basis_at hU hxU
  obtain ⟨y, hy, hq⟩ := slalom_fusion ⟨x, k, fs, hxf⟩ q ho hd
  exact ⟨y, hsub hy, mem_iInter.mpr hq⟩
lemma slalom_large_inter {I : Type*} (hI : ¬Countable I)
    (U : I → Set Slalom.{u}) (ho : ∀ i, @IsOpen Slalom.{u} slalomTopology (U i))
    (hne : ∀ i, (U i).Nonempty) {M : ℕ} (hM : 0 < M) :
    ∃ (s : Finset I) (x : Slalom.{u}), s.card = M ∧ ∀ i ∈ s, x ∈ U i := by
  classical
  choose p hp using hne
  have hbase (i : I) := slalom_basis_at (ho i) (hp i)
  choose k fs hmem hsub using hbase
  let l (i : I) := max (k i) (M * (fs i).card)
  have hsub' (i : I) : basic (p i) (l i) (fs i) ⊆ U i :=
    (basic_refine (hmem i) (le_max_left _ _) (fun _ hf => hf)).trans (hsub i)
  let stemGraph (i : I) := (Finset.range (l i)).image (fun n => (n, (p i).val n))
  let code (i : I) := (l i, stemGraph i, (fs i).card)
  by_contra h
  have hct (a : ℕ × Finset (ℕ × Finset ℕ) × ℕ) : {i | code i = a}.Countable := by
    by_contra hc
    obtain ⟨s, hs, hsM⟩ := (show {i | code i = a}.Infinite from fun hf =>
      hc hf.countable).exists_subset_card_eq M
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (hsM ▸ hM)
    have hcode (i : I) (hi : i ∈ s) : code i = code j := (hs hi).trans (hs hj).symm
    have hl (i : I) (hi : i ∈ s) : l i = l j := congrArg Prod.fst (hcode i hi)
    have hpre (i : I) (hi : i ∈ s) (n : ℕ) (hn : n < l i) :
        (p i).val n = (p j).val n := by
      have hh : (n, (p i).val n) ∈ stemGraph i :=
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)
      have he : stemGraph i = stemGraph j := congrArg (fun x => x.2.1) (hcode i hi)
      rw [he] at hh
      obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hh
      obtain ⟨rfl, e⟩ := Prod.mk.inj hm
      exact e.symm
    let gs := s.biUnion fs
    have hgs : gs.card ≤ l j + 1 := by
      calc
        gs.card ≤ ∑ i ∈ s, (fs i).card := Finset.card_biUnion_le
        _ = ∑ _i ∈ s, (fs j).card :=
          Finset.sum_congr rfl fun i hi => congrArg (fun x => x.2.2) (hcode i hi)
        _ = M * (fs j).card := by simp [hsM]
        _ ≤ l j + 1 := (le_max_right _ _).trans (Nat.le_succ _)
    obtain ⟨x, hx⟩ := basic_nonempty (p j) (l j) gs hgs
    apply h
    refine ⟨s, x, hsM, fun i hi => hsub' i ⟨?_, ?_⟩⟩
    · intro n hn
      have hn' := hn
      rw [hl i hi] at hn'
      exact (hx.1 n hn').trans (hpre i hi n hn).symm
    · intro f hf n hn
      rw [hl i hi] at hn
      exact hx.2 f (Finset.mem_biUnion.mpr ⟨i, hi, hf⟩) n hn
  apply hI
  rw [← countable_univ_iff]
  have huniv : (⋃ a : ℕ × Finset (ℕ × Finset ℕ) × ℕ, {i | code i = a}) = univ := by
    ext i
    simp
  rw [← huniv]
  exact countable_iUnion hct

def allHits (f : ℕ → ℕ) : Set Slalom.{u} := {x | ∀ n, f n ∈ x.val n}

lemma allHits_basic (f : ℕ → ℕ) (p : Slalom.{u}) :
    allHits f = basic p 0 {f} := by
  ext x
  simp [allHits, basic]

lemma allHits_open_nonempty (f : ℕ → ℕ) :
    @IsOpen Slalom.{u} slalomTopology (allHits.{u} f) ∧ (allHits.{u} f).Nonempty := by
  classical
  let p : Slalom.{u} := Slalom.make (fun _ => ∅) (by simp)
  rw [allHits_basic f p]
  exact ⟨open_basic p 0 {f}, basic_nonempty p 0 {f} (by simp)⟩

lemma slalom_charge_contradiction
    (c : Set Slalom.{u} → ℝ)
    (hp : ∀ U, @IsOpen Slalom.{u} slalomTopology U → U.Nonempty → 0 < c U)
    (hm : Monotone c)
    (hcap : ∀ n, ∃ B : ℝ, ∀ s : Finset ℕ, ∑ m ∈ s, c (hits n m) ≤ B) :
    False := by
  classical
  have hex (n : ℕ) : ∃ m : ℕ, c (hits n m) ≤ 1 / ((n : ℝ) + 1) := by
    by_contra! hn
    obtain ⟨B, hB⟩ := hcap n
    obtain ⟨k, hk⟩ := exists_nat_gt (B * ((n : ℝ) + 1))
    have hs : (k : ℝ) * (1 / ((n : ℝ) + 1)) ≤ B := by
      calc
        _ = ∑ _m ∈ Finset.range k, 1 / ((n : ℝ) + 1) := by simp [nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.range k, c (hits n m) :=
          Finset.sum_le_sum fun m _ => (hn m).le
        _ ≤ B := hB _
    have ht : 0 < (n : ℝ) + 1 := by positivity
    have hs' : (k : ℝ) ≤ B * ((n : ℝ) + 1) := by
      apply (div_le_iff₀ ht).mp
      simpa [div_eq_mul_inv] using hs
    exact (not_lt_of_ge hs') hk
  choose f hf using hex
  obtain ⟨ho, hne⟩ := allHits_open_nonempty f
  have hpos := hp _ ho hne
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / c (allHits f))
  have hbound := (hm (show allHits f ⊆ hits n (f n) from fun _ hx => hx n)).trans (hf n)
  have hn' : 1 < (n : ℝ) * c (allHits f) := (div_lt_iff₀ hpos).mp hn
  have hbad : c (allHits f) * ((n : ℝ) + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hbound
  nlinarith

lemma category_closed_boundary {K : Type*} [TopologicalSpace K] {U : Set K} (hU : IsOpen U) :
    IsMeagre (closure U \ U) := by
  apply isMeagre_iff_countable_union_isNowhereDense.mpr
  refine ⟨{closure U \ U}, ?_, countable_singleton _, by simp⟩
  intro V hV
  obtain rfl : V = closure U \ U := hV
  change interior (closure (closure U \ U)) = ∅
  rw [(isClosed_closure.sdiff hU).closure_eq]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxcl : x ∈ closure U := (interior_subset hx).1
  obtain ⟨y, hyint, hyU⟩ := mem_closure_iff.mp hxcl _ isOpen_interior hx
  exact (interior_subset hyint).2 hyU

abbrev categorySigma (K : Type*) [TopologicalSpace K] : MeasurableSpace K where
  MeasurableSet' s := ∃ U : Set K, IsOpen U ∧ IsMeagre ((s \ U) ∪ (U \ s))
  measurableSet_empty := ⟨∅, isOpen_empty, by
    simpa using category_closed_boundary (isOpen_empty : IsOpen (∅ : Set K))⟩
  measurableSet_compl := by
    intro s hs
    obtain ⟨U, hU, hdiff⟩ := hs
    refine ⟨(closure U)ᶜ, isClosed_closure.isOpen_compl, ?_⟩
    refine ((category_closed_boundary hU).union hdiff).mono ?_
    intro x hx
    rcases hx with ⟨hs, hc⟩ | ⟨hc, hs⟩
    · by_cases hu : x ∈ U
      · exact Or.inr (Or.inr ⟨hu, hs⟩)
      · exact Or.inl ⟨not_not.mp hc, hu⟩
    · exact Or.inr (Or.inl ⟨not_not.mp hs, fun hu => hc (subset_closure hu)⟩)
  measurableSet_iUnion := by
    classical
    intro s hs
    choose U hU hdiff using hs
    refine ⟨⋃ n, U n, isOpen_iUnion hU, (isMeagre_iUnion hdiff).mono ?_⟩
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx.1
      exact mem_iUnion.mpr ⟨n, Or.inl ⟨hn, fun h => hx.2 (mem_iUnion.mpr ⟨n, h⟩)⟩⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx.1
      exact mem_iUnion.mpr ⟨n, Or.inr ⟨hn, fun h => hx.2 (mem_iUnion.mpr ⟨n, h⟩)⟩⟩

lemma category_open_measurable {K : Type*} [TopologicalSpace K] {U : Set K} (h : IsOpen U) :
    @MeasurableSet K (categorySigma K) U :=
  ⟨U, h, by simpa using category_closed_boundary (isOpen_empty : IsOpen (∅ : Set K))⟩

lemma category_null_iff {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    {s : Set K} (hs : MeasurableSet s) : categoryMeasure K s = 0 ↔ IsMeagre s := by
  classical
  rw [categoryMeasure_apply s hs]
  by_cases h : IsMeagre s <;> simp [categoryMass, h]

lemma category_nonnull_open {K : Type*} [TopologicalSpace K] [BaireSpace K]
    {s : Set K} (hs : IsOpen s) (hne : s.Nonempty) :
    (@categoryMeasure K inferInstance (categorySigma K)) s ≠ 0 := by
  letI : MeasurableSpace K := categorySigma K
  exact fun h => not_isMeagre_of_isOpen hs hne ((category_null_iff (category_open_measurable hs)).mp h)

lemma slalom_measurable_large_inter {I : Type*} (hI : ¬ Countable I)
    (A : I → Set Slalom.{u})
    (hA : ∀ i, @MeasurableSet Slalom.{u} (@categorySigma Slalom.{u} slalomTopology) (A i))
    (hpos : ∀ i, (@categoryMeasure Slalom.{u} slalomTopology
      (@categorySigma Slalom.{u} slalomTopology)) (A i) ≠ 0)
    {M : ℕ} (hM : 0 < M) :
    ∃ (s : Finset I), s.card = M ∧
      (@categoryMeasure Slalom.{u} slalomTopology (@categorySigma Slalom.{u} slalomTopology))
        (⋂ i ∈ s, A i) ≠ 0 := by
  classical
  letI : TopologicalSpace Slalom.{u} := slalomTopology
  letI : BaireSpace Slalom.{u} := slalom_baire
  letI : MeasurableSpace Slalom.{u} := categorySigma Slalom.{u}
  let μ : Measure Slalom.{u} := categoryMeasure Slalom.{u}
  change ∀ i, MeasurableSet (A i) at hA
  have hApprox := hA
  choose U hU hdiff using hApprox
  have hUne (i : I) : (U i).Nonempty := by
    by_contra hn
    have hu := not_nonempty_iff_eq_empty.mp hn
    have hmeag : IsMeagre (A i) := by simpa [hu] using hdiff i
    exact hpos i ((category_null_iff (hA i)).mpr hmeag)
  obtain ⟨s, x, hs, hx⟩ := slalom_large_inter hI U hU hUne hM
  refine ⟨s, hs, ?_⟩
  intro hnull
  have hmeas : MeasurableSet (⋂ i ∈ s, A i) := by
    have he : (⋂ i ∈ s, A i) = ⋂ i : s, A i := by
      ext y
      simp only [mem_iInter]
      exact ⟨fun h i => h i i.property, fun h i hi => h ⟨i, hi⟩⟩
    rw [he]
    exact MeasurableSet.iInter fun i => hA i
  have hmeag : IsMeagre (⋂ i ∈ s, A i) := (category_null_iff hmeas).mp hnull
  have hbig : IsMeagre ((⋂ i ∈ s, A i) ∪ (⋃ i : s, (U i \ A i))) :=
    hmeag.union (isMeagre_iUnion fun i => (hdiff i).mono subset_union_right)
  have hcover : (⋂ i ∈ s, U i) ⊆ (⋂ i ∈ s, A i) ∪ (⋃ i : s, (U i \ A i)) := by
    intro y hy
    by_cases hy' : y ∈ ⋂ i ∈ s, A i
    · exact Or.inl hy'
    · simp only [mem_iInter, not_forall] at hy'
      obtain ⟨i, hi, hya⟩ := hy'
      exact Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, mem_iInter.mp (mem_iInter.mp hy i) hi, hya⟩)
  have hopen : IsOpen (⋂ i ∈ s, U i) := isOpen_biInter_finset fun i _ => hU i
  have hne : (⋂ i ∈ s, U i).Nonempty := ⟨x, mem_iInter.mpr fun i => mem_iInter.mpr (hx i)⟩
  exact not_isMeagre_of_isOpen hopen hne (hbig.mono hcover)

abbrev slalomSigma : MeasurableSpace Slalom.{u} :=
  @categorySigma Slalom.{u} slalomTopology

noncomputable def slalomMeasure : @Measure Slalom.{u} slalomSigma :=
  @categoryMeasure Slalom.{u} slalomTopology slalomSigma

lemma slalom_countable_cover {I : Type*}
    (A : I → Set Slalom.{u}) (hA : ∀ i, @MeasurableSet Slalom.{u} slalomSigma (A i)) :
    ∃ J : Set I, J.Countable ∧ ∀ i,
      slalomMeasure (A i \ ⋃ j : J, A j) = 0 := by
  classical
  letI : MeasurableSpace Slalom.{u} := slalomSigma
  let μ : Measure Slalom.{u} := slalomMeasure
  let good (a : I × Set Slalom.{u}) := MeasurableSet a.2 ∧ μ a.2 ≠ 0 ∧ a.2 ⊆ A a.1
  let rel (a b : I × Set Slalom.{u}) := μ (a.2 ∩ b.2) = 0
  let P (S : Set (I × Set Slalom.{u})) := S ⊆ {a | good a} ∧ S.Pairwise rel
  obtain ⟨S, hS⟩ := zorn_subset {S | P S} (by
    intro C hC hc
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun S hS => subset_sUnion_of_mem hS⟩
    · intro a ha
      obtain ⟨S, hS, has⟩ := mem_sUnion.mp ha
      exact (hC hS).1 has
    · intro a ha b hb hn
      obtain ⟨S, hS, has⟩ := mem_sUnion.mp ha
      obtain ⟨T, hT, hbt⟩ := mem_sUnion.mp hb
      by_cases he : S = T
      · exact (hC hS).2 has (he ▸ hbt) hn
      · rcases hc hS hT he with h | h
        · exact (hC hT).2 (h has) hbt hn
        · exact (hC hS).2 has (h hbt) hn)
  have hc : S.Countable := by
    by_contra hn
    have hns : ¬ Countable S := fun hc => hn (countable_coe_iff.mp hc)
    obtain ⟨t, ht, hzero⟩ :=
      slalom_measurable_large_inter hns (fun a : S => a.val.2)
        (fun a => (hS.1.1 a.property).1) (fun a => (hS.1.1 a.property).2.1)
        (M := 2) (by decide)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht
    apply hzero
    have he : (⋂ i ∈ ({a,b} : Finset S), (i : I × Set Slalom.{u}).2) = a.val.2 ∩ b.val.2 := by
      ext x
      simp only [mem_iInter, Finset.mem_insert, Finset.mem_singleton, mem_inter_iff]
      constructor
      · intro h
        exact ⟨h a (Or.inl rfl), h b (Or.inr rfl)⟩
      · rintro ⟨ha, hb⟩ i (rfl | rfl) <;> assumption
    rw [he]
    exact hS.1.2 a.property b.property (fun e => hab (Subtype.ext e))
  let J := Prod.fst '' S
  refine ⟨J, hc.image _, fun i => ?_⟩
  letI : Countable J := countable_coe_iff.mpr (hc.image _)
  let B := A i \ ⋃ j : J, A j
  change μ B = 0
  by_contra hn
  have hBm : MeasurableSet B := (hA i).diff (MeasurableSet.iUnion fun j => hA j)
  have hdis (a : I × Set Slalom.{u}) (ha : a ∈ S) : B ∩ a.2 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.1.2 (mem_iUnion.mpr ⟨⟨a.1, ⟨a, ha, rfl⟩⟩, (hS.1.1 ha).2.2 hx.2⟩)
  have hP : P (insert (i,B) S) := by
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases mem_insert_iff.mp ha with rfl | ha
      · exact ⟨hBm, hn, sdiff_subset⟩
      · exact hS.1.1 ha
    · intro a ha b hb hne
      rcases mem_insert_iff.mp ha with rfl | ha <;>
        rcases mem_insert_iff.mp hb with rfl | hb
      · exact (hne rfl).elim
      · show μ (B ∩ b.2) = 0
        rw [hdis b hb, measure_empty]
      · show μ (a.2 ∩ B) = 0
        rw [inter_comm, hdis a ha, measure_empty]
      · exact hS.1.2 ha hb hne
  have hb : (i,B) ∈ S := hS.2 hP (subset_insert _ _) (mem_insert _ _)
  have he : B = ∅ := by simpa using hdis (i,B) hb
  exact hn (by rw [he, measure_empty])

abbrev TopLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) := ↥(Lp ℝ ⊤ μ)

lemma normTop_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : TopLp μ) {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top]
  constructor
  · intro hn
    have hh := ae_le_essSup (μ := μ) (f := fun x => ‖f x‖ₑ)
    have htop : eLpNormEssSup f μ ≠ ⊤ := by
      simpa only [eLpNorm_exponent_top] using Lp.eLpNorm_ne_top f
    filter_upwards [hh] with x hx
    have h' := (ENNReal.toReal_mono htop hx).trans hn
    simpa using h'
  · intro h
    have he : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ENNReal.ofReal C := by
      filter_upwards [h] with x hx
      rw [enorm_eq_nnnorm]
      change (↑‖f x‖₊ : ℝ≥0∞) ≤ (↑C.toNNReal : ℝ≥0∞)
      have hh : (‖f x‖₊ : ℝ) ≤ (C.toNNReal : ℝ) := by
        simpa [Real.toNNReal_of_nonneg hC] using hx
      exact_mod_cast hh
    have hb := eLpNormEssSup_le_of_ae_enorm_bound he
    simpa [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono (by simp) hb

noncomputable def cut {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Set Ω) (hA : MeasurableSet A) (f : TopLp μ) : TopLp μ :=
  ((Lp.mem_Lp_iff_memLp.mp f.property).indicator hA).toLp _

lemma cut_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Set Ω) (hA : MeasurableSet A) (f : TopLp μ) :
    (⇑(cut A hA f)) =ᵐ[μ] A.indicator f :=
  MemLp.coeFn_toLp _

lemma cut_contractive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Set Ω) (hA : MeasurableSet A) (f : TopLp μ) :
    ‖cut A hA f‖ ≤ ‖f‖ := by
  classical
  apply (normTop_iff _ (norm_nonneg _)).mpr
  filter_upwards [cut_ae A hA f, (normTop_iff f (norm_nonneg f)).mp le_rfl] with x hx hfx
  rw [hx]
  by_cases h : x ∈ A
  · simpa [Set.indicator_of_mem h] using hfx
  · simp [Set.indicator_of_notMem h]

lemma finiteSum_ae {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (g : I → TopLp μ) (s : Finset I) :
    (⇑(∑ i ∈ s, g i)) =ᵐ[μ] fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ ⊤ μ
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (g j) (∑ i ∈ t, g i), ih] with x hx hxt
    simpa only [Pi.add_apply, hxt] using hx

lemma dualDisjointification {I E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] (F →L[ℝ] ℝ)) (y : I → F) (w : I → ℝ)
    (g : Finset I → I → E)
    (hbound : ∀ t i, ‖g t i‖ ≤ 1)
    (hval : ∀ t i, i ∈ t → e (g t i) (y i) = w i)
    (hsum : ∀ t s : Finset I, s ⊆ t → ∀ a : I → ℝ,
      (∀ i ∈ s, ‖a i‖ ≤ 1) → ‖∑ i ∈ s, a i • g t i‖ ≤ 1) :
    ∃ G : I → E, (∀ i, e (G i) (y i) = w i) ∧
      ∀ (s : Finset I) (a : I → ℝ), (∀ i ∈ s, ‖a i‖ ≤ 1) →
        ‖∑ i ∈ s, a i • G i‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖ := by
  classical
  let U := Ultrafilter.of (atTop : Filter (Finset I))
  have hU : (U : Filter (Finset I)) ≤ atTop := Ultrafilter.of_le _
  have hx (i : I) (v : F) :
      ∃ r : ℝ, ‖r‖ ≤ ‖e.toContinuousLinearMap‖ * ‖v‖ ∧
        Tendsto (fun t => e (g t i) v) (↑U : Filter (Finset I)) (nhds r) := by
    let B := ‖e.toContinuousLinearMap‖ * ‖v‖
    have hb (t : Finset I) : ‖e (g t i) v‖ ≤ B := by
      have h := (e (g t i)).le_opNorm v
      exact h.trans (mul_le_mul_of_nonneg_right
        ((e.toContinuousLinearMap.le_opNorm _).trans
          (by simpa using mul_le_mul_of_nonneg_left (hbound t i) (norm_nonneg _)))
        (norm_nonneg _))
    let V : Ultrafilter ℝ := U.map fun t => e (g t i) v
    have hv : (V : Filter ℝ) ≤ 𝓟 (Icc (-B) B) := by
      rw [le_principal_iff]
      change ∀ᶠ t : Finset I in (U : Filter (Finset I)), e (g t i) v ∈ Icc (-B) B
      exact Eventually.of_forall fun t => abs_le.mp (by simpa [Real.norm_eq_abs] using hb t)
    obtain ⟨r, hr, hlim⟩ := isCompact_Icc.ultrafilter_le_nhds V hv
    exact ⟨r, by simpa [Real.norm_eq_abs] using abs_le.mpr hr, hlim⟩
  choose l hlbound hlim using hx
  let L (i : I) : F →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := l i
      map_add' := fun a b => tendsto_nhds_unique
        (by simpa only [map_add] using hlim i (a + b)) ((hlim i a).add (hlim i b))
      map_smul' := fun c a => tendsto_nhds_unique
        (by simpa only [map_smul, RingHom.id_apply, smul_eq_mul] using hlim i (c • a))
        ((hlim i a).const_mul c) }
    ‖e.toContinuousLinearMap‖ (hlbound i)
  refine ⟨fun i => e.symm (L i), ?_, ?_⟩
  · intro i
    rw [e.apply_symm_apply]
    change l i (y i) = w i
    have he : ∀ᶠ t : Finset I in (U : Filter (Finset I)), e (g t i) (y i) = w i :=
      (eventually_atTop.mpr ⟨{i}, fun t ht => hval t i (ht (Finset.mem_singleton_self i))⟩).filter_mono hU
    exact tendsto_nhds_unique (hlim i _) (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))
  · intro s a ha
    have hs : ‖∑ i ∈ s, a i • L i‖ ≤ ‖e.toContinuousLinearMap‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg e.toContinuousLinearMap)
      intro v
      have H : Tendsto (fun t => ∑ i ∈ s, a i * e (g t i) v)
          (U : Filter (Finset I)) (nhds (∑ i ∈ s, a i * l i v)) :=
        tendsto_finsetSum _ (fun i _ => (hlim i v).const_mul (a i))
      have Hb : ∀ᶠ t : Finset I in (U : Filter (Finset I)),
          ‖∑ i ∈ s, a i * e (g t i) v‖ ≤ ‖e.toContinuousLinearMap‖ * ‖v‖ := by
        refine (eventually_atTop.mpr ⟨s, fun t ht => ?_⟩).filter_mono hU
        have h₁ := (e (∑ i ∈ s, a i • g t i)).le_opNorm v
        have h₂ : ‖e (∑ i ∈ s, a i • g t i)‖ ≤ ‖e.toContinuousLinearMap‖ :=
          (e.toContinuousLinearMap.le_opNorm _).trans (by
            simpa using mul_le_mul_of_nonneg_left (hsum t s ht a ha) (norm_nonneg e.toContinuousLinearMap))
        simpa only [map_sum, map_smul, sum_apply, smul_apply,
          smul_eq_mul] using h₁.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
      have he (i : I) : L i v = l i v := rfl
      simpa only [sum_apply, smul_apply, smul_eq_mul, he] using
        le_of_tendsto H.norm Hb
    calc
      _ = ‖e.symm (∑ i ∈ s, a i • L i)‖ := by simp only [map_sum, map_smul]
      _ ≤ _ := (e.symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hs (norm_nonneg _))

lemma normOneExtension_of_ballIntersections {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ∀ (I : Type u) (c : I → E) (r : I → ℝ),
      (∀ i, 0 ≤ r i) → (∀ i j, ‖c i - c j‖ ≤ r i + r j) →
      ∃ v, ∀ i, ‖v - c i‖ ≤ r i) :
    OMA.S_mo_211428.IsInjectiveBanachSpace E := by
  classical
  intro X _ _ _ Y T hT
  let a : X →ₗ.[ℝ] E := ⟨Y, T.toLinearMap⟩
  let P (f : X →ₗ.[ℝ] E) := a ≤ f ∧ ∀ y : f.domain, ‖f y‖ ≤ ‖y‖
  have ha : P a := ⟨le_rfl, fun y => by simpa [a, hT] using T.le_opNorm y⟩
  obtain ⟨f, haf, hmax⟩ := zorn_le_nonempty₀ {f | P f} (by
    intro C hC hchain g hg
    have hdir := hchain.directedOn
    let b := LinearPMap.sSup C hdir
    refine ⟨b, ⟨(hC hg).1.trans (LinearPMap.le_sSup hdir hg), ?_⟩,
      fun k hk => LinearPMap.le_sSup hdir hk⟩
    intro y
    obtain ⟨k, hk, hky⟩ := (LinearPMap.mem_domain_sSup_iff ⟨g, hg⟩ hdir).mp y.property
    change ‖(LinearPMap.sSup C hdir) ⟨(y : X), y.property⟩‖ ≤ ‖(y : X)‖
    rw [LinearPMap.sSup_apply hdir hk ⟨(y : X), hky⟩]
    exact (hC hk).2 ⟨(y : X), hky⟩) a ha
  have hf : ∀ y : f.domain, ‖f y‖ ≤ ‖y‖ := hmax.1.2
  have hall (x : X) : x ∈ f.domain := by
    by_contra hx
    obtain ⟨v, hv⟩ := H f.domain (fun y => f y) (fun y => ‖x - (y : X)‖)
      (fun _ => norm_nonneg _) (by
        intro y z
        calc
          ‖f y - f z‖ = ‖f (y - z)‖ := by rw [f.map_sub]
          _ ≤ ‖(y : X) - (z : X)‖ := hf (y - z)
          _ ≤ ‖x - (y : X)‖ + ‖x - (z : X)‖ := by
            simpa only [dist_eq_norm] using dist_triangle_left (y : X) (z : X) x)
    let b := f.supSpanSingleton x v hx
    have hbDom : b.domain = f.domain ⊔ ℝ ∙ x := LinearPMap.domain_supSpanSingleton _ _ _ _
    have hfb : f ≤ b := by
      unfold b LinearPMap.supSpanSingleton
      exact LinearPMap.left_le_sup _ _ _
    have hb : P b := by
      refine ⟨haf.trans hfb, ?_⟩
      intro w
      have hw : (w : X) ∈ f.domain ⊔ ℝ ∙ x := hbDom ▸ w.property
      obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      let p : f.domain := ⟨y, hy⟩
      have hform : b w = f p + c • v := by
        simpa only [b, he, p, RingHom.id_apply] using LinearPMap.supSpanSingleton_apply_mk f x v hx y hy c
      by_cases hc : c = 0
      · simpa [hform, ← he, hc, p] using hf p
      let q : f.domain := (-c⁻¹) • p
      have harg : c • (x - (q : X)) = (w : X) := by
        have hq : (q : X) = (-c⁻¹) • y := rfl
        rw [← he, smul_sub, hq, smul_smul, mul_neg, mul_inv_cancel₀ hc, neg_one_smul,
          sub_neg_eq_add, add_comm]
      have himg : c • (v - f q) = b w := by
        rw [hform, smul_sub, show f q = (-c⁻¹) • f p from f.map_smul _ _]
        rw [smul_smul, mul_neg, mul_inv_cancel₀ hc, neg_one_smul, sub_neg_eq_add, add_comm]
      change ‖b w‖ ≤ ‖(w : X)‖
      rw [← harg, ← himg, norm_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (hv q) (norm_nonneg _)
    have hbf := hmax.2 hb hfb
    exact hx (LinearPMap.domain_mono.monotone hbf
      (show x ∈ b.domain from hbDom ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))
  let L : X →ₗ[ℝ] E := f.toFun.comp ((LinearMap.id : X →ₗ[ℝ] X).codRestrict f.domain hall)
  have hL (x : X) : ‖L x‖ ≤ ‖x‖ := hf ⟨x, hall x⟩
  let S := L.mkContinuous 1 (fun x => by simpa only [one_mul] using hL x)
  have hext (y : Y) : S (y : X) = T y := by
    change f ⟨(y : X), hall (y : X)⟩ = a y
    exact (haf.2 (x := y) (y := ⟨(y : X), hall (y : X)⟩) rfl).symm
  have hle : ‖S‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [show S x = L x from rfl, one_mul]
    exact hL x
  have hge : 1 ≤ ‖S‖ := hT ▸ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) (by
    intro y
    rw [← hext y]
    exact S.le_opNorm (y : X))
  exact ⟨S, le_antisymm hle hge, hext⟩

lemma slalom_ball_intersections
    (I : Type u) (c : I → @TopLp Slalom.{u} slalomSigma slalomMeasure) (r : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hp : ∀ i j, ‖c i - c j‖ ≤ r i + r j) :
    ∃ v, ∀ i, ‖v - c i‖ ≤ r i := by
  classical
  by_cases hn : Nonempty I
  · let i₀ := hn.some
    letI : MeasurableSpace Slalom.{u} := slalomSigma
    let μ : Measure Slalom.{u} := slalomMeasure
    let B : ℝ := ‖c i₀‖ + r i₀
    have hB : 0 ≤ B := add_nonneg (norm_nonneg _) (hr i₀)
    let f (i : I) := (Lp.aestronglyMeasurable (c i)).mk (c i)
    have hfm (i : I) : Measurable (f i) :=
      (Lp.aestronglyMeasurable (c i)).stronglyMeasurable_mk.measurable
    have hf (i : I) : (⇑(c i)) =ᵐ[μ] f i :=
      (Lp.aestronglyMeasurable (c i)).ae_eq_mk
    have hc (i j : I) : ∀ᵐ x ∂μ, f i x - r i ≤ f j x + r j := by
      have hh := (normTop_iff (c i - c j) (add_nonneg (hr i) (hr j))).mp (hp i j)
      filter_upwards [hh, Lp.coeFn_sub (c i) (c j), hf i, hf j] with x hx hsub hi hj
      rw [hsub, Pi.sub_apply, hi, hj, Real.norm_eq_abs] at hx
      linarith [(abs_le.mp hx).2]
    have hnorm₀ : ∀ᵐ x ∂μ, |f i₀ x| ≤ ‖c i₀‖ := by
      filter_upwards [(normTop_iff (c i₀) (norm_nonneg _)).mp le_rfl, hf i₀] with x hx hfx
      simpa only [hfx, Real.norm_eq_abs] using hx
    let lo (i : I) (x : Slalom.{u}) := max (-B) (min B (f i x - r i))
    have hlo (i : I) : Measurable (lo i) :=
      measurable_const.max (measurable_const.min ((hfm i).sub measurable_const))
    have hLoL (i : I) : ∀ᵐ x ∂μ, f i x - r i ≤ lo i x := by
      filter_upwards [hc i i₀, hnorm₀] with x hx hx₀
      have hu : f i x - r i ≤ B := by
        dsimp [B]
        linarith [(abs_le.mp hx₀).2]
      exact (le_min hu le_rfl).trans (le_max_right _ _)
    have hLoU (i j : I) : ∀ᵐ x ∂μ, lo i x ≤ f j x + r j := by
      filter_upwards [hc i j, hc i₀ j, hnorm₀] with x hx hx₁ hx₀
      apply max_le _ ((min_le_right _ _).trans hx)
      dsimp [B]
      linarith [(abs_le.mp hx₀).1]
    have hUp (i : I) (x : Slalom.{u}) : lo i x ≤ B :=
      max_le (by linarith) (min_le_left _ _)
    let A (q : ℚ) (i : I) : Set Slalom.{u} := {x | (q : ℝ) < lo i x}
    have hA (q : ℚ) (i : I) : MeasurableSet (A q i) := measurableSet_lt measurable_const (hlo i)
    choose J hJ hcover using fun q => slalom_countable_cover (A q) (hA q)
    let K := insert i₀ (⋃ q : ℚ, J q)
    have hK : K.Countable := (countable_iUnion hJ).insert _
    have hJK (q : ℚ) : J q ⊆ K := fun i hi => Or.inr (mem_iUnion.mpr ⟨q, hi⟩)
    letI : Countable K := countable_coe_iff.mpr hK
    let j₀ : K := ⟨i₀, mem_insert _ _⟩
    letI : Nonempty K := ⟨j₀⟩
    let v (x : Slalom.{u}) := ⨆ j : K, lo j x
    have hbounded (x : Slalom.{u}) : BddAbove (range fun j : K => lo j x) :=
      ⟨B, forall_mem_range.mpr fun j => hUp j x⟩
    have hv (j : K) (x : Slalom.{u}) : lo j x ≤ v x := le_ciSup (hbounded x) j
    have hvnorm (x : Slalom.{u}) : ‖v x‖ ≤ B := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(le_max_left _ _).trans (hv j₀ x), ciSup_le fun j => hUp j x⟩
    have hvm : Measurable v := Measurable.iSup fun j => hlo j
    have hvLp : MemLp v ⊤ μ := by
      refine ⟨hvm.aestronglyMeasurable, ?_⟩
      rw [eLpNorm_exponent_top]
      exact (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hvnorm)).trans_lt
        ENNReal.ofReal_lt_top
    refine ⟨hvLp.toLp v, fun i => (normTop_iff _ (hr i)).mpr ?_⟩
    have hub : ∀ᵐ x ∂μ, v x ≤ f i x + r i := by
      filter_upwards [ae_all_iff.mpr (fun j : K => hLoU j i)] with x hx
      exact ciSup_le hx
    have hlb : ∀ᵐ x ∂μ, lo i x ≤ v x := by
      have hq (q : ℚ) : ∀ᵐ x ∂μ, (q : ℝ) < lo i x → (q : ℝ) < v x := by
        have hnull : ∀ᵐ x ∂μ, x ∉ (A q i \ (⋃ j : J q, A q j)) := by
          rw [ae_iff]
          simpa only [not_not, setOf_mem_eq] using hcover q i
        filter_upwards [hnull] with x hx hxi
        have hj : x ∈ (⋃ j : J q, A q j) := by
          by_contra ht
          exact hx ⟨hxi, ht⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp hj
        exact (show (q : ℝ) < lo j x from hj).trans_le (hv ⟨j.val, hJK q j.property⟩ x)
      filter_upwards [ae_all_iff.mpr hq] with x hx
      by_contra! h
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h
      exact (not_lt_of_ge hq₁.le) (hx q hq₂)
    filter_upwards [Lp.coeFn_sub (hvLp.toLp v) (c i), hvLp.coeFn_toLp, hf i, hub, hlb, hLoL i]
      with x hsub hx hfx hu hl hl'
    rw [hsub, Pi.sub_apply, hx, hfx, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · letI : IsEmpty I := not_nonempty_iff.mp hn
    exact ⟨0, fun i => isEmptyElim i⟩

end OMA.Mo211428


open scoped Classical

namespace OMA.Mo211428

lemma slalom_countable_charge_kernel (d : ℕ → Set Slalom.{v} → ℝ)
    (hnonneg : ∀ j U, 0 ≤ d j U) (hm : ∀ j n f, d j (allHits f) ≤ d j (hits n (f n)))
    (hcap : ∀ j n, ∃ B : ℝ, ∀ s : Finset ℕ, ∑ m ∈ s, d j (hits n m) ≤ B) :
    ∃ f : ℕ → ℕ, ∀ j, d j (allHits f) = 0 := by
  classical
  choose B hB using hcap
  let c (n m : ℕ) := ∑ j ∈ Finset.range (n + 1), d j (hits n m)
  have hc (n : ℕ) (s : Finset ℕ) : ∑ m ∈ s, c n m ≤ ∑ j ∈ Finset.range (n + 1), B j n := by
    unfold c
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => hB j n s
  have hex (n : ℕ) : ∃ m, c n m ≤ 1 / ((n : ℝ) + 1) := by
    by_contra! h
    let C := ∑ j ∈ Finset.range (n + 1), B j n
    obtain ⟨k, hk⟩ := exists_nat_gt (C * ((n : ℝ) + 1))
    have hle : (k : ℝ) * (1 / ((n : ℝ) + 1)) ≤ C := by
      calc
        _ = ∑ _m ∈ Finset.range k, 1 / ((n : ℝ) + 1) := by simp [nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.range k, c n m := Finset.sum_le_sum fun m _ => (h m).le
        _ ≤ C := hc n _
    have ht : 0 < (n : ℝ) + 1 := by positivity
    exact (not_lt_of_ge ((div_le_iff₀ ht).mp (by simpa [div_eq_mul_inv] using hle))) hk
  choose f hf using hex
  refine ⟨f, fun j => le_antisymm ?_ (hnonneg _ _)⟩
  by_contra! h
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / d j (allHits f))
  let n := max k j
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast le_max_left k j
  have hj : j ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr ((le_max_right k j).trans_lt (Nat.lt_succ_self _))
  have hle : d j (allHits f) ≤ 1 / ((n : ℝ) + 1) :=
    (hm j n f).trans
      ((Finset.single_le_sum (fun i _ => hnonneg i _) hj).trans (hf n))
  have ht : 0 < (n : ℝ) + 1 := by positivity
  have hbad := (le_div_iff₀ ht).mp hle
  have hbig := (div_lt_iff₀ h).mp (hk.trans_le hkn)
  nlinarith

end OMA.Mo211428

namespace OMA.Mo211428

section Cuts
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def cutMap (A : Set Ω) (hA : MeasurableSet A) : TopLp μ →L[ℝ] TopLp μ :=
  LinearMap.mkContinuous
    { toFun := cut A hA
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [cut_ae A hA (f+g), cut_ae A hA f, cut_ae A hA g,
          Lp.coeFn_add f g, Lp.coeFn_add (cut A hA f) (cut A hA g)] with x h₁ h₂ h₃ h₄ h₅
        rw [h₅]
        change _ = (cut A hA f) x + (cut A hA g) x
        rw [h₁, h₂, h₃]
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, h₄]
          rfl
        · simp only [indicator_of_notMem hx, add_zero]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [cut_ae A hA (c • f), cut_ae A hA f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (cut A hA f)] with x h₁ h₂ h₃ h₄
        by_cases hx : x ∈ A <;> simp [h₁,h₂,h₃,h₄,hx,Pi.smul_apply] }
    1 (by intro f; simpa using cut_contractive A hA f)

lemma cutMap_apply (A : Set Ω) (hA : MeasurableSet A) (f : TopLp μ) :
    cutMap A hA f = cut A hA f := rfl

lemma cut_nested {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) (f : TopLp μ) : cut B hB (cut A hA f) = cut A hA f := by
  apply Lp.ext
  filter_upwards [cut_ae B hB (cut A hA f),cut_ae A hA f] with x h₁ h₂
  by_cases hx : x ∈ A
  · simp [h₁,hAB hx]
  · by_cases hy : x ∈ B <;> simp [h₁,h₂,hx,hy]

lemma cut_sdiff {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (f : TopLp μ) :
    cut (A \ B) (hA.diff hB) f = cut A hA f - cut B hB (cut A hA f) := by
  apply Lp.ext
  filter_upwards [cut_ae (A\B) (hA.diff hB) f, cut_ae A hA f,
    cut_ae B hB (cut A hA f), Lp.coeFn_sub (cut A hA f) (cut B hB (cut A hA f))]
    with x h₀ h₁ h₂ h₃
  rw [h₃]
  change _ = (cut A hA f) x - (cut B hB (cut A hA f)) x
  rw [h₀, h₂]
  by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;>
    simp [h₁,hx,hy]

lemma cut_congr {A B : Set Ω} (h : A = B) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (f : TopLp μ) : cut A hA f = cut B hB f := by
  subst B
  rfl

lemma cut_union {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (f : TopLp μ) :
    cut (A ∪ B) (hA.union hB) f = cut A hA f + cut B hB (f - cut A hA f) := by
  apply Lp.ext
  filter_upwards [cut_ae (A∪B) (hA.union hB) f, cut_ae A hA f,
    cut_ae B hB (f - cut A hA f), Lp.coeFn_sub f (cut A hA f),
    Lp.coeFn_add (cut A hA f) (cut B hB (f - cut A hA f))] with x h₀ h₁ h₂ h₃ h₄
  rw [h₄]
  change _ = (cut A hA f) x + (cut B hB (f - cut A hA f)) x
  rw [h₀, h₂]
  have he : (f - cut A hA f) x = f x - (cut A hA f) x := h₃
  by_cases hy : x ∈ B
  · rw [indicator_of_mem (s := A ∪ B) (a := x) (Or.inr hy), indicator_of_mem hy, he]
    ring
  · rw [indicator_of_notMem hy, add_zero, h₁]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem (s := A ∪ B) (a := x) (Or.inl hx), indicator_of_mem hx]
    · have hnot : x ∉ A ∪ B := by exact fun h => h.elim hx hy
      rw [indicator_of_notMem hnot, indicator_of_notMem hx]

lemma norm_comp_cut_mono (φ : TopLp μ →L[ℝ] ℝ) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    ‖φ.comp (cutMap A hA)‖ ≤ ‖φ.comp (cutMap B hB)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖φ (cut A hA x)‖ ≤ _
  have he : φ (cut A hA x) = (φ.comp (cutMap B hB)) (cut A hA x) := by
    change _ = φ (cut B hB (cut A hA x))
    rw [cut_nested hA hB hAB]
  rw [he]
  exact ((φ.comp (cutMap B hB)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (cut_contractive A hA x) (norm_nonneg _))

noncomputable def unitTop (μ : Measure Ω) : TopLp μ := (memLp_top_const (μ := μ) (1 : ℝ)).toLp _

lemma unitTop_ae : ⇑(unitTop μ) =ᵐ[μ] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _

lemma unitTop_norm_le : ‖unitTop μ‖ ≤ 1 :=
  (normTop_iff _ zero_le_one).mpr ((unitTop_ae (μ := μ)).mono fun x hx => by simp [hx])

lemma cut_unitTop_norm (A : Set Ω) (hA : MeasurableSet A) (hpos : μ A ≠ 0) :
    ‖cut A hA (unitTop μ)‖ = 1 := by
  apply le_antisymm ((cut_contractive A hA _).trans unitTop_norm_le)
  by_contra! h
  have hz : ∀ᵐ x ∂μ, x ∉ A := by
    filter_upwards [cut_ae A hA (unitTop μ), unitTop_ae (μ := μ),
      (normTop_iff (cut A hA (unitTop μ)) (norm_nonneg _)).mp le_rfl] with x hx hx₁ hh
    intro hxA
    rw [hx, indicator_of_mem hxA, hx₁, norm_one] at hh
    exact (not_le_of_gt h) hh
  exact hpos (by simpa using ae_iff.mp hz)

lemma bounded_cut_sum {I : Type*} (A : I → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (f : I → TopLp μ) (s : Finset I) (M : ℕ) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1)
    (hM : ∀ x : Ω, (s.filter fun i => x ∈ A i).card ≤ M) :
    ‖∑ i ∈ s, cut (A i) (hA i) (f i)‖ ≤ (M : ℝ) := by
  classical
  apply (normTop_iff _ (by positivity)).mpr
  have ha : ∀ᵐ x ∂μ, ∀ i : s, (cut (A i) (hA i) (f i)) x = (A i).indicator (f i) x :=
    ae_all_iff.mpr fun i => cut_ae (A i) (hA i) (f i)
  have hb : ∀ᵐ x ∂μ, ∀ i : s, ‖f i x‖ ≤ 1 :=
    ae_all_iff.mpr fun i => (normTop_iff _ zero_le_one).mp (hf i i.property)
  filter_upwards [finiteSum_ae (fun i => cut (A i) (hA i) (f i)) s, ha, hb] with x hx hxa hxb
  rw [hx]
  calc
    _ ≤ ∑ i ∈ s, ‖cut (A i) (hA i) (f i) x‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, if x ∈ A i then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [hxa ⟨i,hi⟩]
      by_cases hh : x ∈ A i
      · simpa only [hh, if_pos, indicator_of_mem] using hxb ⟨i,hi⟩
      · simp [hh]
    _ = ((s.filter fun i => x ∈ A i).card : ℝ) := by rw [← Finset.sum_filter]; simp
    _ ≤ _ := by exact_mod_cast hM x

lemma bounded_cut_functionals {I : Type*} (A : I → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (φ : TopLp μ →L[ℝ] ℝ) (s : Finset I) (M : ℕ)
    (hM : ∀ x : Ω, (s.filter fun i => x ∈ A i).card ≤ M) :
    ∑ i ∈ s, ‖φ.comp (cutMap (A i) (hA i))‖ ≤ ‖φ‖ * (M : ℝ) := by
  classical
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ : ℝ := ε / ((s.card : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let P (i : I) := φ.comp (cutMap (A i) (hA i))
  have hex (i : I) : ∃ f : TopLp μ, ‖f‖ < 1 ∧ ‖P i‖ - δ < ‖P i f‖ :=
    (P i).exists_lt_apply_of_lt_opNorm (sub_lt_self _ hδ)
  choose f hf hv using hex
  let v (i : I) := if P i (f i) < 0 then -f i else f i
  have hvl (i : I) : ‖v i‖ ≤ 1 := by dsimp [v]; split <;> simpa using (hf i).le
  have hve (i : I) : P i (v i) = ‖P i (f i)‖ := by
    dsimp [v]
    split
    · rename_i h
      rw [map_neg, abs_of_nonpos h.le]
    · rename_i h
      rw [abs_of_nonneg (le_of_not_gt h)]
  have h₁ : ∑ i ∈ s, ‖P i‖ ≤ (∑ i ∈ s, P i (v i)) + (s.card : ℝ) * δ := by
    calc
      _ ≤ ∑ i ∈ s, (P i (v i) + δ) := Finset.sum_le_sum fun i _ => by rw [hve]; linarith [hv i]
      _ = _ := by rw [Finset.sum_add_distrib]; simp [nsmul_eq_mul]
  have h₂ : (∑ i ∈ s, P i (v i)) ≤ ‖φ‖ * (M : ℝ) := by
    have hb := bounded_cut_sum A hA v s M (fun i _ => hvl i) hM
    let V := ∑ i ∈ s, cut (A i) (hA i) (v i)
    have he : φ V = ∑ i ∈ s, P i (v i) := by simp [V, P, cutMap_apply]
    rw [← he]
    exact (Real.le_norm_self _).trans ((φ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
  have h₃ : (s.card : ℝ) * δ ≤ ε := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < (s.card : ℝ) + 1)).mpr
    nlinarith only [hε.le]
  change ∑ i ∈ s, ‖P i‖ ≤ _
  linarith

end Cuts

end OMA.Mo211428

open scoped Cardinal

namespace OMA.Mo211428

section SlalomDual
universe v

local instance : TopologicalSpace Slalom.{v} := slalomTopology
local instance : MeasurableSpace Slalom.{v} := slalomSigma

abbrev SlalomLp := TopLp (@slalomMeasure.{v})

lemma slalom_cut_kernel {I : Type*} [Countable I] (φ : I → SlalomLp.{v} →L[ℝ] ℝ) :
    ∃ (A : Set Slalom.{v}) (hA : MeasurableSet A), slalomMeasure A ≠ 0 ∧
      ∀ i f, φ i (cut A hA f) = 0 := by
  classical
  letI : BaireSpace Slalom.{v} := slalom_baire
  obtain ⟨ι,hι⟩ := exists_injective_nat I
  let ψ := Function.extend ι φ (fun _ => 0)
  let d (j : ℕ) (U : Set Slalom.{v}) : ℝ :=
    if hU : MeasurableSet U then ‖(ψ j).comp (cutMap U hU)‖ else 0
  have hHits (n m : ℕ) : MeasurableSet (hits n m : Set Slalom.{v}) :=
    category_open_measurable (open_hits n m)
  have hAll (f : ℕ → ℕ) : MeasurableSet (allHits f : Set Slalom.{v}) :=
    category_open_measurable (allHits_open_nonempty f).1
  have hN (j : ℕ) (U : Set Slalom.{v}) : 0 ≤ d j U := by dsimp [d]; split <;> positivity
  have hM (j n : ℕ) (f : ℕ → ℕ) : d j (allHits f) ≤ d j (hits n (f n)) := by
    simp only [d, dif_pos (hAll f), dif_pos (hHits n (f n))]
    exact norm_comp_cut_mono _ _ _ (fun x hx => hx n)
  have hC (j n : ℕ) : ∃ B : ℝ, ∀ s : Finset ℕ, ∑ m ∈ s, d j (hits n m) ≤ B := by
    refine ⟨‖ψ j‖ * ((n + 1 : ℕ) : ℝ), fun s => ?_⟩
    have hb (x : Slalom.{v}) : (s.filter fun m => x ∈ hits n m).card ≤ n + 1 :=
      (Finset.card_le_card (fun m hm => (Finset.mem_filter.mp hm).2 :
        s.filter (fun m => x ∈ hits n m) ⊆ x.val n)).trans (x.property n)
    simpa only [d, dif_pos (hHits n _)] using
      bounded_cut_functionals (hits n) (hHits n) (ψ j) s (n+1) hb
  obtain ⟨f,hf⟩ := slalom_countable_charge_kernel d hN hM hC
  refine ⟨allHits f, hAll f,
    category_nonnull_open (allHits_open_nonempty f).1 (allHits_open_nonempty f).2, ?_⟩
  intro i g
  have he : ‖(ψ (ι i)).comp (cutMap (allHits f) (hAll f))‖ = 0 := by
    simpa only [d, dif_pos (hAll f)] using hf (ι i)
  have h0 := congrArg (fun L : SlalomLp.{v} →L[ℝ] ℝ => L g) (norm_eq_zero.mp he)
  change ψ (ι i) (cut (allHits f) (hAll f) g) = 0 at h0
  simpa only [ψ, hι.extend_apply] using h0

abbrev CountableInitialIndex := (Cardinal.ord (ℵ₁ : Cardinal.{0})).ToType

lemma countable_initial_index_uncountable : ¬ Countable CountableInitialIndex := by
  have h : ℵ₀ < Cardinal.mk CountableInitialIndex := by
    rw [Cardinal.mk_ord_toType]
    exact Cardinal.aleph0_lt_aleph_one
  exact fun hc => (not_le_of_gt h) (Cardinal.mk_le_aleph0_iff.mpr hc)

lemma countable_initial_index_Iio (i : CountableInitialIndex) : Countable (Iio i : Set CountableInitialIndex) := by
  have h : Cardinal.mk (Iio i : Set CountableInitialIndex) < ℵ₁ := Cardinal.mk_Iio_toType_ord_lt i
  exact Cardinal.mk_le_aleph0_iff.mp (Cardinal.lt_aleph_one_iff.mp h)

noncomputable def evalOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : SlalomLp.{v} ≃L[ℝ] (F →L[ℝ] ℝ)) (y : F) : SlalomLp.{v} →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ y).comp e.toContinuousLinearMap

structure SlalomPick (F : Type*) where
  set : Set Slalom.{v}
  measurable : MeasurableSet set
  test : F

lemma slalom_transfinite_family {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : SlalomLp.{v} ≃L[ℝ] (F →L[ℝ] ℝ)) :
    ∃ U : CountableInitialIndex → SlalomPick.{v,_} F,
      (∀ i, ‖(U i).test‖ ≤ 1) ∧
      (∀ i, 1/(2*(‖e.symm.toContinuousLinearMap‖+1)) <
        ‖e (cut (U i).set (U i).measurable (unitTop slalomMeasure)) (U i).test‖) ∧
      ∀ i j, i < j → ∀ f, e (cut (U j).set (U j).measurable f) (U i).test = 0 := by
  classical
  let I := CountableInitialIndex
  let C := 1/(2*(‖e.symm.toContinuousLinearMap‖+1))
  let Pick := SlalomPick.{v,_} F
  have hStep (i : I) (prev : Iio i → Pick) : ∃ A : Pick,
      ‖A.test‖ ≤ 1 ∧ C < ‖e (cut A.set A.measurable (unitTop slalomMeasure)) A.test‖ ∧
      ∀ j : Iio i, ∀ f, e (cut A.set A.measurable f) (prev j).test = 0 := by
    letI : Countable (Iio i : Set I) := countable_initial_index_Iio i
    obtain ⟨A,hA,hAp,hA0⟩ := slalom_cut_kernel (fun j : Iio i => evalOn e (prev j).test)
    let x := cut A hA (unitTop slalomMeasure)
    have hx : ‖x‖ = 1 := cut_unitTop_norm A hA hAp
    have hb := e.symm.toContinuousLinearMap.le_opNorm (e x)
    change ‖e.symm (e x)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e x‖ at hb
    rw [e.symm_apply_apply, hx] at hb
    have hc : C < ‖e x‖ := by
      dsimp [C]
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith only [hb, norm_nonneg (e x)]
    obtain ⟨y,hy,hv⟩ := (e x).exists_lt_apply_of_lt_opNorm hc
    exact ⟨⟨A,hA,y⟩, hy.le, hv, fun j f => hA0 j f⟩
  let step (i : I) (prev : ∀ j : I, j < i → Pick) : Pick :=
    (hStep i (fun j => prev j j.property)).choose
  let data : I → Pick := wellFounded_lt.fix step
  have hData (i : I) : data i = step i (fun j _ => data j) := by
    exact wellFounded_lt.fix_eq step i
  have hRec (i : I) : ‖(data i).test‖ ≤ 1 ∧
      C < ‖e (cut (data i).set (data i).measurable (unitTop slalomMeasure)) (data i).test‖ ∧
      ∀ j : Iio i, ∀ f, e (cut (data i).set (data i).measurable f) (data j).test = 0 := by
    have h := (hStep i (fun j => data j)).choose_spec
    rw [hData i]
    exact h
  exact ⟨data, fun i => (hRec i).1, fun i => (hRec i).2.1, fun i j h f => (hRec j).2.2 ⟨i,h⟩ f⟩

end SlalomDual

end OMA.Mo211428

namespace OMA.Mo211428

section Disjoint
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma measurable_finset_union {I : Type*} (A : I → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (s : Finset I) :
    MeasurableSet (⋃ i ∈ s, A i) := by
  have he : (⋃ i ∈ s, A i) = ⋃ i : s, A i := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨i,hi,hx⟩ => ⟨⟨i,hi⟩,hx⟩, fun ⟨i,hx⟩ => ⟨i,i.property,hx⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => hA i

lemma finset_union_cut_zero {I : Type*} (A : I → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (φ : TopLp μ →L[ℝ] ℝ) (s : Finset I) (h : ∀ i ∈ s, ∀ f, φ (cut (A i) (hA i) f) = 0) :
    ∀ f, φ (cut (⋃ i ∈ s, A i) (measurable_finset_union A hA s) f) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro f
    have he : (⋃ i ∈ (∅ : Finset I), A i) = ∅ := by simp
    have h0 : cut (⋃ i ∈ (∅ : Finset I), A i) (measurable_finset_union A hA ∅) f = 0 := by
      apply Lp.ext
      filter_upwards [cut_ae _ (measurable_finset_union A hA ∅) f, Lp.coeFn_zero ℝ ⊤ μ] with x hx h'
      rw [hx, h', he]
      simp only [indicator_empty, Pi.zero_apply]
    rw [h0,map_zero]
  | insert j t hj ih =>
    let V := ⋃ i ∈ t, A i
    have hV : MeasurableSet V := measurable_finset_union A hA t
    have h₀ : ∀ f, φ (cut V hV f) = 0 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have he : (⋃ i ∈ insert j t, A i) = A j ∪ V := by
      ext x
      simp [V,Finset.mem_insert]
    intro f
    have hc : cut (⋃ i ∈ insert j t, A i) (measurable_finset_union A hA _) f =
        cut (A j ∪ V) ((hA j).union hV) f :=
      cut_congr he _ _ _
    rw [hc, cut_union (hA j) hV, map_add, h j (Finset.mem_insert_self _ _), h₀, add_zero]

lemma disjointified_evaluations {I F : Type*} [LinearOrder I]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : TopLp μ ≃L[ℝ] (F →L[ℝ] ℝ)) (A : I → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (y : I → F) (hann : ∀ i j, i < j → ∀ f, e (cut (A j) (hA j) f) (y i) = 0) :
    ∃ G : I → TopLp μ, (∀ i, e (G i) (y i) = e (cut (A i) (hA i) (unitTop μ)) (y i)) ∧
      ∀ (s : Finset I) (a : I → ℝ), (∀ i ∈ s, ‖a i‖ ≤ 1) →
        ‖∑ i ∈ s, a i • G i‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖ := by
  classical
  let greater (t : Finset I) (i : I) := t.filter (fun j => i < j)
  let V (t : Finset I) (i : I) := ⋃ j ∈ greater t i, A j
  have hV (t : Finset I) (i : I) : MeasurableSet (V t i) := measurable_finset_union A hA (greater t i)
  let R (t : Finset I) (i : I) := A i \ V t i
  have hR (t : Finset I) (i : I) : MeasurableSet (R t i) := (hA i).diff (hV t i)
  let g (t : Finset I) (i : I) := cut (R t i) (hR t i) (unitTop μ)
  refine dualDisjointification e y _ g (fun t i => (cut_contractive _ _ _).trans unitTop_norm_le) ?_ ?_
  · intro t i _
    let φ := (ContinuousLinearMap.apply ℝ ℝ (y i)).comp e.toContinuousLinearMap
    change φ (cut (A i \ V t i) ((hA i).diff (hV t i)) (unitTop μ)) = φ (cut (A i) (hA i) (unitTop μ))
    have hz : ∀ f, φ (cut (V t i) (hV t i) f) = 0 :=
      finset_union_cut_zero A hA φ (greater t i) (fun j hj f => hann i j (Finset.mem_filter.mp hj).2 f)
    rw [cut_sdiff (hA i) (hV t i), map_sub, hz, sub_zero]
  · intro t s hst a ha
    have hsm (i : I) : a i • g t i = cut (R t i) (hR t i) (a i • unitTop μ) :=
      ((cutMap (R t i) (hR t i)).map_smul (a i) (unitTop μ)).symm
    simp_rw [hsm]
    have hf (i : I) (hi : i ∈ s) : ‖a i • unitTop μ‖ ≤ 1 := by
      rw [norm_smul]
      simpa using mul_le_mul (ha i hi) unitTop_norm_le (norm_nonneg _) zero_le_one
    have hcard (x : Ω) (d : DecidablePred (fun i => x ∈ R t i)) :
        (@Finset.filter I (fun i => x ∈ R t i) d s).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      obtain ⟨his,hxi⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjs,hxj⟩ := Finset.mem_filter.mp hj
      rcases lt_trichotomy i j with hij | hij | hij
      · exact False.elim (hxi.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨
          Finset.mem_filter.mpr ⟨hst hjs,hij⟩,hxj.1⟩⟩))
      · exact hij
      · exact False.elim (hxj.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨
          Finset.mem_filter.mpr ⟨hst his,hij⟩,hxi.1⟩⟩))
    simpa only [Nat.cast_one] using bounded_cut_sum (R t) (hR t) (fun i => a i • unitTop μ) s 1 hf (fun x => hcard x _)

end Disjoint

end OMA.Mo211428

namespace OMA.Mo211428

section SlalomDual
universe v

local instance : TopologicalSpace Slalom.{v} := slalomTopology
local instance : MeasurableSpace Slalom.{v} := slalomSigma

lemma finite_weighted_sum_ae {I : Type*} (G : I → SlalomLp.{v}) (a : I → ℝ) (s : Finset I) :
    ⇑(∑ i ∈ s, a i • G i) =ᵐ[slalomMeasure] fun x => ∑ i ∈ s, a i * G i x := by
  have h : ∀ᵐ x ∂slalomMeasure, ∀ i : s, (a i • G i) x = a i * G i x :=
    ae_all_iff.mpr fun i => (Lp.coeFn_smul (a i) (G i)).mono fun x hx => by
      simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [finiteSum_ae (fun i => a i • G i) s,h] with x hx h'
  rw [hx]
  exact Finset.sum_congr rfl fun i hi => h' ⟨i,hi⟩

lemma slalom_signed_bound_impossible {I : Type*} (hI : ¬ Countable I)
    (G : I → SlalomLp.{v}) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hG : ∀ i, δ < ‖G i‖)
    (hSum : ∀ (s : Finset I) (a : I → ℝ), (∀ i ∈ s, ‖a i‖ ≤ 1) → ‖∑ i ∈ s, a i • G i‖ ≤ C) : False := by
  classical
  let r (i : I) := (Lp.aestronglyMeasurable (G i)).mk (G i)
  have hr (i : I) : Measurable (r i) := (Lp.aestronglyMeasurable (G i)).measurable_mk
  let A (i : I) : Set Slalom.{v} := {x | δ < ‖r i x‖}
  have hA (i : I) : MeasurableSet (A i) := measurableSet_lt measurable_const (hr i).norm
  have ha (i : I) : slalomMeasure (A i) ≠ 0 := by
    intro h
    apply (not_lt_of_ge ((normTop_iff (G i) hδ.le).mpr ?_)) (hG i)
    have he : ∀ᵐ x ∂slalomMeasure, x ∉ A i := ae_iff.mpr (by simpa using h)
    filter_upwards [he,(Lp.aestronglyMeasurable (G i)).ae_eq_mk] with x hx h'
    rw [h']
    exact le_of_not_gt hx
  obtain ⟨M,hM⟩ := exists_nat_gt (C/δ)
  have hM' : C < (M : ℝ)*δ := (div_lt_iff₀ hδ).mp hM
  have hMp : 0 < M := by
    by_contra! h
    have : M = 0 := Nat.eq_zero_of_le_zero h
    simp [this, not_lt_of_ge hC] at hM'
  obtain ⟨s,hs,hsA⟩ := slalom_measurable_large_inter hI A hA ha hMp
  let sign (sgn : s → Bool) (i : I) : ℝ :=
    if hi : i ∈ s then if sgn ⟨i,hi⟩ then 1 else -1 else 0
  have hSign (sgn : s → Bool) (i : I) (hi : i ∈ s) : ‖sign sgn i‖ ≤ 1 := by
    dsimp [sign]
    rw [dif_pos hi]
    split <;> simp
  have hall : ∀ᵐ x ∂slalomMeasure, ∀ sgn : s → Bool, ‖∑ i ∈ s, sign sgn i * G i x‖ ≤ C :=
    ae_all_iff.mpr fun sgn => by
      have he := (normTop_iff _ hC).mp (hSum s (sign sgn) (hSign sgn))
      filter_upwards [he,finite_weighted_sum_ae G (sign sgn) s] with x hx h'
      simpa only [h'] using hx
  have hm : ∀ᵐ x ∂slalomMeasure, ∀ i : s, G i x = r i x :=
    ae_all_iff.mpr fun i => (Lp.aestronglyMeasurable (G i)).ae_eq_mk
  apply hsA
  suffices hh : ∀ᵐ x ∂slalomMeasure, x ∉ (⋂ i ∈ s, A i) by
    change slalomMeasure (⋂ i ∈ s, A i) = 0
    have heq : {x | ¬ x ∉ ⋂ i ∈ s, A i} = (⋂ i ∈ s, A i) := by ext x; simp only [mem_setOf_eq, not_not]
    rw [← heq]
    exact ae_iff.mp hh
  filter_upwards [hall,hm] with x hx he
  intro hxA
  let sgn : s → Bool := fun i => decide (0 ≤ G i x)
  have hnorm (i : I) (hi : i ∈ s) : sign sgn i * G i x = ‖G i x‖ := by
    dsimp [sign,sgn]
    rw [dif_pos hi]
    by_cases h : 0 ≤ G i x
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_nonpos (le_of_not_ge h)]
  have hLower : (M : ℝ)*δ ≤ ∑ i ∈ s, ‖G i x‖ := by
    rw [← hs]
    calc
      _ = ∑ _i ∈ s, δ := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi => by
        rw [he ⟨i,hi⟩]
        exact (mem_iInter.mp (mem_iInter.mp hxA i) hi : δ < ‖r i x‖).le
  have hUpper : (∑ i ∈ s, ‖G i x‖) ≤ C := by
    have hEq : (∑ i ∈ s, sign sgn i * G i x) = ∑ i ∈ s, ‖G i x‖ :=
      Finset.sum_congr rfl hnorm
    exact (le_abs_self _).trans (by simpa only [hEq,Real.norm_eq_abs] using hx sgn)
  exact (not_lt_of_ge (hLower.trans hUpper)) hM'

lemma slalom_cannot_be_dual {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : SlalomLp.{v} ≃L[ℝ] (F →L[ℝ] ℝ)) : False := by
  obtain ⟨U, hU, hEval, hann⟩ := slalom_transfinite_family e
  obtain ⟨G, hG, hSum⟩ := disjointified_evaluations e (fun i => (U i).set)
    (fun i => (U i).measurable) (fun i => (U i).test) hann
  let δ : ℝ := (1 / (2 * (‖e.symm.toContinuousLinearMap‖ + 1))) / (‖e.toContinuousLinearMap‖ + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  apply slalom_signed_bound_impossible countable_initial_index_uncountable G hδ (by positivity) ?_ hSum
  intro i
  have h₁ := (e (G i)).le_opNorm (U i).test
  have h₂ := e.toContinuousLinearMap.le_opNorm (G i)
  change ‖e (G i)‖ ≤ ‖e.toContinuousLinearMap‖ * ‖G i‖ at h₂
  have h₃ : ‖e (G i) (U i).test‖ ≤ ‖e.toContinuousLinearMap‖ * ‖G i‖ :=
    h₁.trans ((mul_le_mul_of_nonneg_left (hU i) (norm_nonneg _)).trans (by simpa using h₂))
  rw [hG] at h₃
  dsimp [δ]
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith only [h₃, hEval i, norm_nonneg (G i)]

end SlalomDual

end OMA.Mo211428

open OMA.Mo211428

theorem OMA.solution : type_of% @OMA.S_mo_211428.main := by
  refine ⟨Slalom, slalomSigma, slalomMeasure, ?_,
    normOneExtension_of_ballIntersections slalom_ball_intersections⟩
  rintro ⟨F, hF, hs, _, ⟨e⟩⟩
  letI : NormedAddCommGroup F := hF
  letI : NormedSpace ℝ F := hs
  exact slalom_cannot_be_dual e
