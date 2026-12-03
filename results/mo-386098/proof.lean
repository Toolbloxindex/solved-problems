import OMAStatements.S_mo_386098

open Set Filter Topology
open OMA.S_mo_386098

namespace Mo386098

abbrev E := CompleteErdosSpace
abbrev H := lp (fun _ : ℕ => ℝ) 2

instance instFact : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

noncomputable def height (x : H) : ℝ := ‖x‖ ^ 2

noncomputable def graph (x : H) : (ℕ → ℝ) × ℝ := (fun n => x n, height x)

lemma erdos_nonempty : Nonempty E := by
  let f (n : ℕ) := Real.sqrt 2 * (1 / 2 : ℝ) ^ n
  have hI (n : ℕ) : Irrational (f n) := by
    have hq : (1 / 2 : ℚ) ^ n ≠ 0 := by positivity
    simpa [f, Rat.cast_pow, Rat.cast_div] using irrational_sqrt_two.mul_ratCast hq
  have hS : Summable fun i => (f i) ^ 2 := by
    have hs : Summable fun n : ℕ => (1 / 4 : ℝ) ^ n :=
      summable_geometric_of_norm_lt_one (by norm_num)
    refine (hs.mul_left (Real.sqrt 2 ^ 2)).congr (fun n => ?_)
    dsimp [f]
    rw [mul_pow, pow_right_comm (1 / 2 : ℝ)]
    norm_num
  have hm : Memℓp f 2 := memℓp_gen (by
    have he (i : ℕ) : ‖f i‖ ^ (2 : ENNReal).toReal = (f i) ^ 2 := by
      rw [show (2 : ENNReal).toReal = 2 from by norm_num,
        Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact hS.congr (fun i => (he i).symm))
  exact ⟨⟨⟨f, hm⟩, hI⟩⟩

lemma hasSum_square (x : H) : HasSum (fun n => (x n) ^ 2) (height x) := by
  simpa only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, height]
    using (lp.hasSum_inner (𝕜 := ℝ) x x)

lemma sum_square_le (x : H) (s : Finset ℕ) :
    ∑ i ∈ s, (x i) ^ 2 ≤ height x := by
  rw [← (hasSum_square x).tsum_eq]
  exact Summable.sum_le_tsum s (fun i _ => sq_nonneg (x i)) (hasSum_square x).summable

-- The coordinates together with the squared norm recover the norm topology.
lemma graph_embedding : Topology.IsEmbedding graph := by
  have hc : Continuous graph := by
    refine (continuous_pi fun i => ?_).prodMk (continuous_norm.pow 2)
    exact (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i).continuous
  refine ⟨?_, fun x y h => lp.ext (congrArg Prod.fst h)⟩
  refine ⟨le_antisymm (continuous_iff_le_induced.mp hc) ?_⟩
  intro U hU
  apply (@isOpen_iff_mem_nhds H (TopologicalSpace.induced graph inferInstance) U).mpr
  intro x hx
  obtain ⟨ε, hε, hUε⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have he : 0 < ε ^ 2 := by positivity
  have ht := (hasSum_square (x + x)).tendsto_sum_nat
  have hb : height (x + x) - ε ^ 2 < height (x + x) := by linarith
  obtain ⟨n, hn⟩ := ((tendsto_order.mp ht).1 _ hb).exists
  let s := Finset.range n
  let F : ((ℕ → ℝ) × ℝ) → ℝ :=
    fun z => 2 * height x + 2 * z.2 - ∑ i ∈ s, (x i + z.1 i) ^ 2
  have hF : Continuous F := by
    refine (continuous_const.add (continuous_const.mul continuous_snd)).sub ?_
    exact continuous_finsetSum _ (fun i _ =>
      (continuous_const.add ((continuous_apply i).comp continuous_fst)).pow 2)
  have hid (y : H) : height (x - y) + height (x + y) = 2 * height x + 2 * height y := by
    dsimp [height]
    rw [norm_sub_sq_real, norm_add_sq_real]
    ring
  have hb' (y : H) : height (x - y) ≤ F (graph y) := by
    have h := sum_square_le (x + y) s
    have hs : (∑ i ∈ s, ((x + y) i) ^ 2) =
        ∑ i ∈ s, (x i + y i) ^ 2 := by rfl
    rw [hs] at h
    change height (x - y) ≤ 2 * height x + 2 * height y - (∑ i ∈ s, (x i + y i) ^ 2)
    linarith [hid y]
  have hxF : F (graph x) < ε ^ 2 := by
    have h := hid x
    have hz : height (x - x) = 0 := by simp [height]
    rw [hz, zero_add] at h
    change height (x + x) - ε ^ 2 < ∑ i ∈ s, (x i + x i) ^ 2 at hn
    change 2 * height x + 2 * height x - (∑ i ∈ s, (x i + x i) ^ 2) < ε ^ 2
    linarith
  have hV : {z | F z < ε ^ 2} ∈ nhds (graph x) :=
    (isOpen_lt hF continuous_const).mem_nhds hxF
  rw [@nhds_induced _ _ _ graph x]
  refine Filter.mem_comap.mpr ⟨_, hV, ?_⟩
  intro y hy
  apply hUε
  change dist y x < ε
  rw [dist_comm, dist_eq_norm]
  have h := lt_of_le_of_lt (hb' y) (show F (graph y) < ε ^ 2 from hy)
  dsimp [height] at h
  nlinarith [norm_nonneg (x - y)]

noncomputable def shift (x : E) (i : ℕ) (q : ℚ) : E :=
  ⟨x.1 + lp.single 2 i (q : ℝ), fun j => by
    by_cases h : j = i
    · subst j
      simpa [lp.single_apply] using (x.2 i).add_ratCast q
    · simpa [lp.single_apply, Pi.single_eq_of_ne h] using x.2 j⟩

lemma shift_val (x : E) (i : ℕ) (q : ℚ) :
    (shift x i q).1 = x.1 + lp.single (E := fun _ : ℕ => ℝ) 2 i (q : ℝ) := rfl

lemma dist_shift (x : E) (i : ℕ) (q : ℚ) :
    dist (shift x i q) x = |(q : ℝ)| := by
  rw [Subtype.dist_eq, shift_val, dist_eq_norm, add_sub_cancel_left]
  calc
    ‖lp.single (E := fun _ : ℕ => ℝ) 2 i (q : ℝ)‖ = ‖(q : ℝ)‖ :=
      lp.norm_single (p := 2) (by norm_num) i _
    _ = _ := Real.norm_eq_abs _

noncomputable def spike (i : ℕ) (t : ℝ) : H :=
  lp.single (E := fun _ : ℕ => ℝ) 2 i t

lemma spike_same (i : ℕ) (t : ℝ) : (spike i t) i = t := by
  simp [spike, lp.single_apply]

lemma spike_ne (i j : ℕ) (h : j ≠ i) (t : ℝ) : (spike i t) j = 0 := by
  simp [spike, lp.single_apply, Pi.single_eq_of_ne h]

lemma shift_same (x : E) (i j : ℕ) (h : j ≠ i) (q : ℚ) :
    (shift x i q).1 j = x.1 j := by
  rw [shift_val]
  change x.1 j + (spike i (q : ℝ)) j = _
  rw [spike_ne i j h, add_zero]

lemma height_add_single (x : H) (i : ℕ) (t : ℝ) :
    height (x + spike i t) = height x + 2 * (x i * t) + t ^ 2 := by
  have hn : ‖spike i t‖ ^ 2 = t ^ 2 := by
    rw [spike, lp.norm_single (by norm_num), Real.norm_eq_abs, sq_abs]
  have hi : inner ℝ x (spike i t) = x i * t := by
    rw [lp.inner_eq_tsum]
    have he (j : ℕ) : inner ℝ (x j) ((spike i t) j) =
        if j = i then x i * t else 0 := by
      by_cases h : j = i
      · subst j
        simp [spike_same, mul_comm]
      · simp [spike_ne i j h, h]
    simp only [he, tsum_ite_eq]
  unfold height
  rw [norm_add_sq_real, hi, hn]

lemma small_raise (x : E) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, dist (shift x i q) x < ε ∧ height x.1 < height (shift x i q).1 := by
  obtain ⟨p, hp, hpε⟩ := exists_rat_btwn hε
  let q := if 0 ≤ x.1 i then p else -p
  have hq : |(q : ℝ)| = (p : ℝ) := by
    unfold q
    split <;> simp [abs_of_pos hp]
  have hsign : 0 ≤ x.1 i * (q : ℝ) := by
    unfold q
    split_ifs with h
    · exact mul_nonneg h hp.le
    · push_cast
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (neg_nonpos.mpr hp.le)
  refine ⟨q, by rwa [dist_shift, hq], ?_⟩
  rw [shift_val]
  change height x.1 < height (x.1 + spike i (q : ℝ))
  rw [height_add_single]
  have hq0 : (q : ℝ) ≠ 0 := by
    intro hn
    simp [hn] at hq
    linarith
  have hp2 : 0 < (q : ℝ) ^ 2 := by positivity
  linarith

lemma shift_into_band (x : E) (i : ℕ) {a b : ℝ} (hab : a < b) (hxb : height x.1 < b) :
    ∃ q : ℚ, max a (height x.1) < height (shift x i q).1 ∧ height (shift x i q).1 < b := by
  let c := max a (height x.1)
  have hc : c < b := max_lt hab hxb
  let m := (c + b) / 2
  have hcm : c < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hxm : height x.1 < m := lt_of_le_of_lt (le_max_right _ _) hcm
  let t := Real.sqrt (m - height x.1 + (x.1 i) ^ 2) - x.1 i
  have ht : (x.1 i + t) ^ 2 = m - height x.1 + (x.1 i) ^ 2 := by
    have hz : 0 ≤ m - height x.1 + (x.1 i) ^ 2 := by linarith [sq_nonneg (x.1 i)]
    rw [show x.1 i + t = Real.sqrt (m - height x.1 + (x.1 i) ^ 2) by
      dsimp [t]; ring, Real.sq_sqrt hz]
  let f : ℝ → ℝ := fun u => height x.1 + 2 * (x.1 i * u) + u ^ 2
  have hft : f t = m := by dsimp [f]; nlinarith
  have hf : Continuous f := by fun_prop
  have ho : IsOpen (f ⁻¹' Ioo c b) := isOpen_Ioo.preimage hf
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho t
    (by change f t ∈ Ioo c b; rw [hft]; exact ⟨hcm, hmb⟩)
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show t - ε < t + ε by linarith)
  have hq : (q : ℝ) ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨q, ?_⟩
  rw [shift_val]
  change c < height (x.1 + spike i (q : ℝ)) ∧
    height (x.1 + spike i (q : ℝ)) < b
  rw [height_add_single]
  exact hball hq

lemma not_open_singleton (x : E) : ¬ IsOpen {x} := by
  intro h
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp h x (mem_singleton x)
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hε
  have hd : dist (shift x 0 q) x < ε := by
    rw [dist_shift, abs_of_pos hq]
    exact hq'
  have he : shift x 0 q = x := hb hd
  have hn := dist_shift x 0 q
  rw [he, dist_self, abs_of_pos hq] at hn
  linarith

lemma dense_compl_of_nd {α : Type*} [TopologicalSpace α] {s : Set α}
    (hc : IsClosed s) (hn : IsNowhereDense s) : Dense sᶜ :=
  interior_eq_empty_iff_dense_compl.mp (hc.isNowhereDense_iff.mp hn)

section Stages

variable {α : Type*} [TopologicalSpace α]

def allowed (holes : Finset (Set α)) : Set α := {x | ∀ U ∈ holes, x ∉ U}

lemma isClosed_allowed (holes : Finset (Set α)) (h : ∀ U ∈ holes, IsOpen U) :
    IsClosed (allowed holes) := by
  have he : allowed holes = ⋂ U ∈ holes, Uᶜ := by
    ext x
    simp [allowed]
  rw [he]
  exact isClosed_iInter fun U => isClosed_iInter fun hU => (h U hU).isClosed_compl

structure Stage (X : Set α) (boxes : Set (Set α)) where
  holes : Finset (Set α)
  keep : Set α
  holes_good : ∀ U ∈ holes, U ∈ boxes
  keep_closed : IsClosed keep
  keep_nd : IsNowhereDense keep
  safe : X ∪ keep ⊆ allowed holes

lemma closedNdUnion {A B : Set α} (ha : IsClosed A) (hb : IsClosed B)
    (hna : IsNowhereDense A) (hnb : IsNowhereDense B) :
    IsNowhereDense (A ∪ B) := by
  refine (ha.union hb).isNowhereDense_iff.mpr (interior_eq_empty_iff_dense_compl.mpr ?_)
  rw [compl_union]
  exact (dense_compl_of_nd ha hna).inter_of_isOpen_left (dense_compl_of_nd hb hnb) ha.isOpen_compl

-- Each stage removes a cut and protects a closed set of points from future cuts.
lemma staged_fence
    (hα : Nonempty α) (X : Set α) (hX : IsClosed X) (hNd : IsNowhereDense X)
    (b : ℕ → Set α) (hbOpen : ∀ n, IsOpen (b n))
    (hb : TopologicalSpace.IsTopologicalBasis (range b))
    (boxes : Set (Set α)) (hboxOpen : ∀ U ∈ boxes, IsOpen U)
    (hbox : ∀ U : Set α, IsOpen U → U.Nonempty → ∃ V ∈ boxes, V.Nonempty ∧ V ⊆ U)
    (hregen : ∀ F : Finset (Set α), (∀ U ∈ F, U ∈ boxes) →
      allowed F ⊆ closure (interior (allowed F)))
    (P : Set α → Prop)
    (hreserve : ∀ U : Set α, IsOpen U → U.Nonempty →
      ∃ A : Set α, P A ∧ A.Nonempty ∧ IsClosed A ∧ IsNowhereDense A ∧ A ⊆ U) :
    ∃ Y : Set α, IsClosed Y ∧ IsNowhereDense Y ∧ X ⊆ Y ∧
      IsNowhereDense (Subtype.val ⁻¹' X : Set Y) ∧ Y.Nonempty ∧
      ∀ n : ℕ, (∀ F : Finset (Set α), (∀ U ∈ F, U ∈ boxes) → Y ⊆ allowed F →
        (b n ∩ interior (allowed F)).Nonempty) →
        ∃ A : Set α, P A ∧ A.Nonempty ∧ A ⊆ b n ∩ (Y \ X) := by
  classical
  have hdX := dense_compl_of_nd hX hNd
  let viable (S : Stage X boxes) (n : ℕ) := (b n ∩ interior (allowed S.holes)).Nonempty
  have extend (n : ℕ) (S : Stage X boxes) :
      ∃ T : Stage X boxes, S.holes ⊆ T.holes ∧ S.keep ⊆ T.keep ∧
        (viable S n → ∃ A : Set α, P A ∧ A.Nonempty ∧ A ⊆ (b n \ X) ∩ T.keep) ∧
        ((b n).Nonempty → ∃ U ∈ T.holes, U.Nonempty ∧ U ⊆ b n) := by
    let V := b n ∩ interior (allowed S.holes)
    have hV : IsOpen V := (hbOpen n).inter isOpen_interior
    have hex : ∃ A : Set α, IsClosed A ∧ IsNowhereDense A ∧ A ⊆ V \ X ∧
        (viable S n → P A ∧ A.Nonempty) := by
      by_cases hv : viable S n
      · obtain ⟨x, hx, hxV⟩ := hdX.exists_mem_open hV hv
        obtain ⟨A, hPA, hnA, hcA, hdA, hsub⟩ :=
          hreserve (V \ X) (hV.sdiff hX) ⟨x, hxV, hx⟩
        exact ⟨A, hcA, hdA, hsub, fun _ => ⟨hPA, hnA⟩⟩
      · exact ⟨∅, isClosed_empty, isClosed_empty.isNowhereDense_iff.mpr (by simp),
          empty_subset _, fun h => (hv h).elim⟩
    obtain ⟨A, hcA, hdA, hAsub, hPA⟩ := hex
    let K := S.keep ∪ A
    have hcK : IsClosed K := S.keep_closed.union hcA
    have hdK : IsNowhereDense K := closedNdUnion S.keep_closed hcA S.keep_nd hdA
    have hK : X ∪ K ⊆ allowed S.holes := by
      intro x hx
      rcases hx with hx | hx | hx
      · exact S.safe (Or.inl hx)
      · exact S.safe (Or.inr hx)
      · exact interior_subset (hAsub hx).1.2
    have hkeep : viable S n → ∃ A : Set α, P A ∧ A.Nonempty ∧ A ⊆ (b n \ X) ∩ K := by
      intro hv
      refine ⟨A, (hPA hv).1, (hPA hv).2, ?_⟩
      exact fun _ hx => ⟨⟨(hAsub hx).1.1, (hAsub hx).2⟩, Or.inr hx⟩
    by_cases hn : (b n).Nonempty
    · have hJ : IsClosed (X ∪ K) := hX.union hcK
      have hdJ := dense_compl_of_nd hJ (closedNdUnion hX hcK hNd hdK)
      obtain ⟨x, hx, hxb⟩ := hdJ.exists_mem_open (hbOpen n) hn
      obtain ⟨U, hU, hUn, hUs⟩ :=
        hbox (b n \ (X ∪ K)) ((hbOpen n).sdiff hJ) ⟨x, hxb, hx⟩
      let F := insert U S.holes
      have hF : ∀ W ∈ F, W ∈ boxes := by
        intro W hW
        rcases Finset.mem_insert.mp hW with rfl | hW
        · exact hU
        · exact S.holes_good W hW
      have hsafe : X ∪ K ⊆ allowed F := by
        intro x hx W hW
        rcases Finset.mem_insert.mp hW with rfl | hW
        · exact fun hu => (hUs hu).2 hx
        · exact hK hx W hW
      exact ⟨⟨F, K, hF, hcK, hdK, hsafe⟩, Finset.subset_insert _ _, subset_union_left,
        hkeep, fun _ => ⟨U, Finset.mem_insert_self _ _, hUn, fun _ h => (hUs h).1⟩⟩
    · exact ⟨⟨S.holes, K, S.holes_good, hcK, hdK, hK⟩, fun _ h => h,
        subset_union_left, hkeep, fun h => (hn h).elim⟩
  have hu : (univ : Set α).Nonempty := by
    obtain ⟨x⟩ := hα
    exact ⟨x, mem_univ x⟩
  obtain ⟨B, _, hB, hBc, hBnd, _⟩ := hreserve univ isOpen_univ hu
  let S₀ : Stage X boxes := ⟨∅, B, by simp, hBc, hBnd, by simp [allowed]⟩
  let S : ℕ → Stage X boxes := Nat.rec S₀ (fun n T => (extend n T).choose)
  have step (n : ℕ) := (extend n (S n)).choose_spec
  change ∀ n : ℕ, (S n).holes ⊆ (S (n + 1)).holes ∧
      (S n).keep ⊆ (S (n + 1)).keep ∧
      (viable (S n) n → ∃ A : Set α, P A ∧ A.Nonempty ∧ A ⊆ (b n \ X) ∩ (S (n + 1)).keep) ∧
      ((b n).Nonempty → ∃ U ∈ (S (n + 1)).holes, U.Nonempty ∧ U ⊆ b n) at step
  have hmonoF : Monotone fun n => (S n).holes := monotone_nat_of_le_succ (fun n => (step n).1)
  have hmonoK : Monotone fun n => (S n).keep := monotone_nat_of_le_succ (fun n => (step n).2.1)
  let Y := ⋂ n, allowed (S n).holes
  have hcY : IsClosed Y := isClosed_iInter fun n =>
    isClosed_allowed _ (fun U hU => hboxOpen U ((S n).holes_good U hU))
  have hXY : X ⊆ Y := fun x hx => mem_iInter.mpr fun n => (S n).safe (Or.inl hx)
  have hKY (n : ℕ) : (S n).keep ⊆ Y := by
    intro x hx
    refine mem_iInter.mpr fun m => ?_
    rcases le_total n m with hm | hm
    · exact (S m).safe (Or.inr (hmonoK hm hx))
    · exact fun U hU => (S n).safe (Or.inr hx) U (hmonoF hm hU)
  have hndY : IsNowhereDense Y := by
    rw [hcY.isNowhereDense_iff, interior_eq_empty_iff_dense_compl]
    apply dense_iff_inter_open.mpr
    intro U ho hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨W, ⟨n, rfl⟩, hxW, hWU⟩ := hb.exists_subset_of_mem_open hx ho
    obtain ⟨V, hVF, ⟨y, hy⟩, hV⟩ := (step n).2.2.2 ⟨x, hxW⟩
    exact ⟨y, hWU (hV hy), fun hyY => (mem_iInter.mp hyY (n + 1)) V hVF hy⟩
  have found (n : ℕ) (hn : ∀ F : Finset (Set α), (∀ U ∈ F, U ∈ boxes) →
      Y ⊆ allowed F → (b n ∩ interior (allowed F)).Nonempty) :
      ∃ A : Set α, P A ∧ A.Nonempty ∧ A ⊆ b n ∩ (Y \ X) := by
    have hv : viable (S n) n := hn _ (S n).holes_good (fun _ hx => mem_iInter.mp hx n)
    obtain ⟨A, hA, hAn, hsub⟩ := (step n).2.2.1 hv
    exact ⟨A, hA, hAn, fun _ hx => ⟨(hsub hx).1.1, hKY (n + 1) (hsub hx).2, (hsub hx).1.2⟩⟩
  refine ⟨Y, hcY, hndY, hXY, ?_, hB.mono (hKY 0), found⟩
  rw [(hX.preimage continuous_subtype_val).isNowhereDense_iff, interior_eq_empty_iff_dense_compl]
  intro y
  apply mem_closure_iff_nhds.mpr
  intro U hU
  rw [nhds_induced] at hU
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
  have hyV : y.1 ∈ interior V := mem_interior_iff_mem_nhds.mpr hV
  obtain ⟨W, ⟨n, rfl⟩, hyW, hnV⟩ :=
    hb.exists_subset_of_mem_open hyV isOpen_interior
  have hn : ∀ F : Finset (Set α), (∀ U ∈ F, U ∈ boxes) → Y ⊆ allowed F →
      (b n ∩ interior (allowed F)).Nonempty := by
    intro F hF hYF
    have hc := hregen F hF (hYF y.2)
    exact (mem_closure_iff_nhds.mp hc) (b n) ((hbOpen n).mem_nhds hyW)
  obtain ⟨A, _, ⟨a, ha⟩, hA⟩ := found n hn
  obtain ⟨hab, haY, haX⟩ := hA ha
  have haV : a ∈ V := interior_subset (hnV hab)
  exact ⟨⟨a, haY⟩, hVU haV, haX⟩

end Stages
abbrev Constraint := ℕ × ℚ × ℚ

lemma continuous_coord (i : ℕ) : Continuous fun x : E => x.1 i :=
  (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i).continuous.comp continuous_subtype_val

lemma continuous_height : Continuous fun x : E => height x.1 :=
  (continuous_norm.pow 2).comp continuous_subtype_val

def slab (t : Constraint) : Set E :=
  {x | (t.2.1 : ℝ) < x.1 t.1 ∧ x.1 t.1 < (t.2.2 : ℝ)}

lemma coord_ne_rat (x : E) (i : ℕ) (q : ℚ) : x.1 i ≠ (q : ℝ) :=
  fun h => x.2 i ⟨q, h.symm⟩

lemma clopen_slab (t : Constraint) : IsClopen (slab t) := by
  have hc := continuous_coord t.1
  refine ⟨?_, ?_⟩
  · have he : (slab t)ᶜ = {x : E | x.1 t.1 < (t.2.1 : ℝ)} ∪
          {x : E | (t.2.2 : ℝ) < x.1 t.1} := by
      ext x
      simp only [slab, mem_compl_iff, mem_ofPred_eq, mem_union, not_and_or, not_lt]
      constructor
      · rintro (h | h)
        · exact Or.inl (lt_of_le_of_ne h (coord_ne_rat x t.1 t.2.1))
        · exact Or.inr (lt_of_le_of_ne h (Ne.symm (coord_ne_rat x t.1 t.2.2)))
      · rintro (h | h)
        · exact Or.inl h.le
        · exact Or.inr h.le
    apply isOpen_compl_iff.mp
    rw [he]
    exact (isOpen_lt hc continuous_const).union (isOpen_lt continuous_const hc)
  · exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

def cylinder (C : Finset Constraint) : Set E :=
  {x | ∀ t ∈ C, x ∈ slab t}

lemma clopen_cylinder (C : Finset Constraint) : IsClopen (cylinder C) := by
  classical
  induction C using Finset.induction_on with
  | empty => simpa [cylinder] using (isClopen_univ : IsClopen (univ : Set E))
  | insert t C _ ih =>
    have he : cylinder (insert t C) = slab t ∩ cylinder C := by
      ext x
      simp [cylinder, Finset.mem_insert, forall_eq_or_imp]
    rw [he]
    exact (clopen_slab t).inter ih

lemma mem_cylinder_congr {C : Finset Constraint} {x y : E}
    (h : ∀ t ∈ C, x.1 t.1 = y.1 t.1) :
    x ∈ cylinder C ↔ y ∈ cylinder C := by
  unfold cylinder
  simp only [mem_ofPred_eq]
  constructor <;> intro hx t ht <;> have he := h t ht
  · simpa only [slab, mem_ofPred_eq, ← he] using hx t ht
  · simpa only [slab, mem_ofPred_eq, he] using hx t ht

def cut (C : Finset Constraint) (q : ℚ) : Set E :=
  cylinder C ∩ {x | height x.1 < (q : ℝ)}

def cutFamily : Set (Set E) := range fun d : Finset Constraint × ℚ => cut d.1 d.2

lemma isOpen_cut (U : Set E) (hU : U ∈ cutFamily) : IsOpen U := by
  obtain ⟨⟨C, q⟩, rfl⟩ := hU
  exact (clopen_cylinder C).2.inter (isOpen_lt continuous_height continuous_const)

def strictAllowed (U : Finset Constraint × ℚ) : Set E :=
  (cylinder U.1)ᶜ ∪ {x | (U.2 : ℝ) < height x.1}

lemma strictAllowed_subset (U : Finset Constraint × ℚ) :
    strictAllowed U ⊆ (cut U.1 U.2)ᶜ := by
  intro x hx hh
  rcases hx with hx | hx
  · exact hx hh.1
  · exact (not_lt_of_ge (show (U.2 : ℝ) < height x.1 from hx).le) hh.2

lemma strictAllowed_open (U : Finset Constraint × ℚ) :
    IsOpen (strictAllowed U) :=
  (clopen_cylinder U.1).1.isOpen_compl.union (isOpen_lt continuous_const continuous_height)

lemma fresh_shift_allowed (F : Finset (Set E)) (hF : ∀ U ∈ F, U ∈ cutFamily)
    (J : Finset ℕ) (x : E) (hx : x ∈ allowed F) :
    ∃ i : ℕ, i ∉ J ∧ ∀ q : ℚ, height x.1 < height (shift x i q).1 →
      shift x i q ∈ interior (allowed F) := by
  classical
  have hrep (U : F) : ∃ d : Finset Constraint × ℚ, cut d.1 d.2 = U.1 :=
    hF U.1 U.2
  choose d hd using hrep
  let S : Finset ℕ := F.attach.biUnion (fun U => (d U).1.image Prod.fst)
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (S ∪ J)
  have hiS : i ∉ S := fun h => hi (Finset.mem_union.mpr (Or.inl h))
  have hiJ : i ∉ J := fun h => hi (Finset.mem_union.mpr (Or.inr h))
  have hi' (U : F) (t : Constraint) (ht : t ∈ (d U).1) : t.1 ≠ i := by
    intro he
    apply hiS
    exact Finset.mem_biUnion.mpr ⟨U, by simp, Finset.mem_image.mpr ⟨t, ht, he⟩⟩
  let W := ⋂ U : F, strictAllowed (d U)
  have hWo : IsOpen W := isOpen_iInter_of_finite (fun U => strictAllowed_open (d U))
  have hWF : W ⊆ allowed F := by
    intro z hz U hU
    let V : F := ⟨U, hU⟩
    have hz' := mem_iInter.mp hz V
    have hz'' := strictAllowed_subset (d V) hz'
    change z ∉ cut (d V).1 (d V).2 at hz''
    simpa only [hd V] using hz''
  refine ⟨i, hiJ, fun q hr => ?_⟩
  have hqW : shift x i q ∈ W := by
    refine mem_iInter.mpr fun U => ?_
    have he : shift x i q ∈ cylinder (d U).1 ↔ x ∈ cylinder (d U).1 :=
      mem_cylinder_congr (fun t ht => shift_same x i t.1 (hi' U t ht) q)
    by_cases h : x ∈ cylinder (d U).1
    · apply Or.inr
      have hh : x ∉ cut (d U).1 (d U).2 := by rw [hd U]; exact hx U.1 U.2
      have hb : ((d U).2 : ℝ) ≤ height x.1 :=
        le_of_not_gt (fun hlt => hh ⟨h, hlt⟩)
      exact lt_of_le_of_lt hb hr
    · exact Or.inl (fun h' => h (he.mp h'))
  exact (interior_maximal hWF hWo) hqW

lemma stages_regenerate (F : Finset (Set E)) (hF : ∀ U ∈ F, U ∈ cutFamily) :
    allowed F ⊆ closure (interior (allowed F)) := by
  intro x hx
  obtain ⟨i, _, hi⟩ := fresh_shift_allowed F hF ∅ x hx
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨q, hq, hr⟩ := small_raise x i hε
  exact ⟨shift x i q, hi q hr, by rwa [dist_comm]⟩

lemma height_sub_le (x y : H) (s : Finset ℕ) :
    height (x - y) ≤ 2 * height x + 2 * height y - (∑ i ∈ s, (x i + y i) ^ 2) := by
  have h := sum_square_le (x + y) s
  change (∑ i ∈ s, (x i + y i) ^ 2) ≤ height (x + y) at h
  have hp : height (x - y) + height (x + y) = 2 * height x + 2 * height y := by
    dsimp [height]
    rw [norm_sub_sq_real, norm_add_sq_real]
    ring
  linarith

lemma fin_sum_add_square (x y : H) (n : ℕ) :
    (∑ i : Fin n, (x i + y i) ^ 2) = ∑ i ∈ Finset.range n, (x i + y i) ^ 2 :=
  Fin.sum_univ_eq_sum_range (fun i : ℕ => (x i + y i) ^ 2) n

lemma cut_in_ball (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset Constraint, ∃ q : ℚ, x ∈ cut C q ∧ cut C q ⊆ Metric.ball x ε := by
  classical
  have he : 0 < ε ^ 2 := by positivity
  obtain ⟨q, hq, hqu⟩ :=
    exists_rat_btwn (show height x.1 < height x.1 + ε ^ 2 / 4 by linarith)
  have ht := (hasSum_square (x.1 + x.1)).tendsto_sum_nat
  have hxx : height (x.1 + x.1) = 4 * height x.1 := by
    dsimp [height]
    rw [norm_add_sq_real, real_inner_self_eq_norm_sq]
    ring
  let a := 2 * height x.1 + 2 * (q : ℝ) - ε ^ 2
  have ha : a < height (x.1 + x.1) := by dsimp [a]; linarith
  obtain ⟨n, hn⟩ := ((tendsto_order.mp ht).1 _ ha).exists
  let f : (Fin n → ℝ) → ℝ := fun z => ∑ i : Fin n, (x.1 i + z i) ^ 2
  have hfc : Continuous f :=
    continuous_finsetSum _ (fun i _ => (continuous_const.add (continuous_apply i)).pow 2)
  let z : Fin n → ℝ := fun i => x.1 i
  have hz : a < f z := by
    change a < ∑ i : Fin n, (x.1 i + x.1 i) ^ 2
    rw [fin_sum_add_square]
    exact hn
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hfc) z hz
  have hb (i : Fin n) : ∃ l u : ℚ,
      z i - δ < (l : ℝ) ∧ (l : ℝ) < z i ∧ z i < (u : ℝ) ∧ (u : ℝ) < z i + δ := by
    obtain ⟨l, hl, hl'⟩ := exists_rat_btwn (show z i - δ < z i by linarith)
    obtain ⟨u, hu, hu'⟩ := exists_rat_btwn (show z i < z i + δ by linarith)
    exact ⟨l, u, hl, hl', hu, hu'⟩
  choose l u hleft hl hu hright using hb
  let C := (Finset.univ : Finset (Fin n)).image (fun i => (i.val, l i, u i))
  refine ⟨C, q, ⟨?_, hq⟩, ?_⟩
  · intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨hl i, hu i⟩
  · intro y hy
    let w : Fin n → ℝ := fun i => y.1 i
    have hw : w ∈ Metric.ball z δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro i
      have hc := hy.1 (i.val, l i, u i) (Finset.mem_image.mpr ⟨i, by simp, rfl⟩)
      change (l i : ℝ) < w i ∧ w i < (u i : ℝ) at hc
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hc.1, hc.2, hleft i, hright i]
    have haf := hδsub hw
    change a < ∑ i : Fin n, (x.1 i + y.1 i) ^ 2 at haf
    rw [fin_sum_add_square] at haf
    have hb := height_sub_le x.1 y.1 (Finset.range n)
    have hqy : height y.1 < (q : ℝ) := hy.2
    have hv : height (x.1 - y.1) < ε ^ 2 := by
      dsimp [a] at haf
      linarith
    change dist y x < ε
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
    have hv' : ‖x.1 - y.1‖ ^ 2 < ε ^ 2 := hv
    nlinarith [norm_nonneg (x.1 - y.1)]

lemma cut_basis_nonempty (U : Set E) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ V ∈ cutFamily, V.Nonempty ∧ V ⊆ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hU⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨C, q, hmem, hsub⟩ := cut_in_ball x hε
  exact ⟨cut C q, ⟨(C, q), rfl⟩, ⟨x, hmem⟩, hsub.trans hU⟩

def band (C : Finset Constraint) (p q : ℚ) : Set E :=
  cut C q ∩ {x | (p : ℝ) < height x.1}

def bandFamily : Set (Set E) :=
  range fun d : Finset Constraint × ℚ × ℚ => band d.1 d.2.1 d.2.2

lemma isOpen_band (C : Finset Constraint) (p q : ℚ) : IsOpen (band C p q) :=
  (isOpen_cut _ ⟨(C, q), rfl⟩).inter (isOpen_lt continuous_const continuous_height)

lemma band_basis : TopologicalSpace.IsTopologicalBasis bandFamily := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨⟨C, p, q⟩, rfl⟩
    exact isOpen_band C p q
  · intro x U hx ho
    obtain ⟨ε, hε, hU⟩ := Metric.isOpen_iff.mp ho x hx
    obtain ⟨C, q, hmem, hsub⟩ := cut_in_ball x hε
    refine ⟨band C (-1) q, ⟨(C, -1, q), rfl⟩, ⟨hmem, ?_⟩, ?_⟩
    · change ((-1 : ℚ) : ℝ) < height x.1
      have h : 0 ≤ height x.1 := sq_nonneg _
      norm_num
      linarith
    · exact fun _ hy => hU (hsub hy.1)

lemma possible_band (C : Finset Constraint) (p q : ℚ) (hpq : (p : ℝ) < q)
    (F : Finset (Set E)) (hF : ∀ U ∈ F, U ∈ cutFamily)
    (x : E) (hx : x ∈ allowed F) (hxC : x ∈ cylinder C) (hxq : height x.1 < (q : ℝ)) :
    (band C p q ∩ interior (allowed F)).Nonempty := by
  obtain ⟨i, hi, h_i⟩ := fresh_shift_allowed F hF (C.image Prod.fst) x hx
  obtain ⟨v, hvl, hvu⟩ := shift_into_band x i hpq hxq
  have he (t : Constraint) (ht : t ∈ C) : t.1 ≠ i :=
    fun h => hi (Finset.mem_image.mpr ⟨t, ht, h⟩)
  have hC : shift x i v ∈ cylinder C :=
    (mem_cylinder_congr (fun t ht => shift_same x i t.1 (he t ht) v)).mpr hxC
  refine ⟨shift x i v, ⟨⟨hC, hvu⟩, lt_of_le_of_lt (le_max_left _ _) hvl⟩,
    h_i v (lt_of_le_of_lt (le_max_right _ _) hvl)⟩

def Anchors (A : Set E) : Prop :=
  ∃ (i : ℕ) (r : ℚ) (u : ℕ → E), A = range u ∧ StrictMono (fun n => (u n).1 i) ∧
    Tendsto (fun n => (u n).1 i) atTop (nhds (r : ℝ))

lemma anchor_local (A : Set E) (hA : Anchors A) (x : E) :
    ∃ C : Finset Constraint, x ∈ cylinder C ∧ (A ∩ cylinder C).Finite := by
  classical
  obtain ⟨i, r, u, rfl, _, ht⟩ := hA
  have hp := coord_ne_rat x i r
  have hw : ∃ a b : ℚ, (a : ℝ) < x.1 i ∧ x.1 i < (b : ℝ) ∧
      ∀ᶠ n in atTop, ¬ ((a : ℝ) < (u n).1 i ∧ (u n).1 i < (b : ℝ)) := by
    rcases lt_or_gt_of_ne hp with hp | hp
    · obtain ⟨a, _, ha⟩ := exists_rat_btwn (show x.1 i - 1 < x.1 i by linarith)
      obtain ⟨b, hb, hb'⟩ := exists_rat_btwn hp
      refine ⟨a, b, ha, hb, ?_⟩
      filter_upwards [(tendsto_order.mp ht).1 _ hb'] with n hn
      exact fun h => (not_lt_of_ge hn.le) h.2
    · obtain ⟨a, ha', ha⟩ := exists_rat_btwn hp
      obtain ⟨b, hb, _⟩ := exists_rat_btwn (show x.1 i < x.1 i + 1 by linarith)
      refine ⟨a, b, ha, hb, ?_⟩
      filter_upwards [(tendsto_order.mp ht).2 _ ha'] with n hn
      exact fun h => (not_lt_of_ge hn.le) h.1
  obtain ⟨a, b, ha, hb, he⟩ := hw
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let t : Constraint := (i, a, b)
  refine ⟨{t}, ?_, ?_⟩
  · intro j hj
    have hjt : j = t := Finset.mem_singleton.mp hj
    subst j
    exact ⟨ha, hb⟩
  · refine ((Set.finite_lt_nat N).image u).subset ?_
    rintro y ⟨⟨n, rfl⟩, hn⟩
    refine ⟨n, Nat.lt_of_not_ge ?_, rfl⟩
    intro hnN
    exact hN n hnN (hn t (Finset.mem_singleton_self t))

lemma anchor_closed (A : Set E) (hA : Anchors A) : IsClosed A := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨C, hxC, hfin⟩ := anchor_local A hA x
  have ho : IsOpen (cylinder C \ (A ∩ cylinder C)) :=
    (clopen_cylinder C).2.sdiff hfin.isClosed
  have he : x ∈ cylinder C \ (A ∩ cylinder C) := ⟨hxC, fun h => hx h.1⟩
  exact Filter.mem_of_superset (ho.mem_nhds he) (fun y hy hyA => hy.2 ⟨hyA, hy.1⟩)

lemma anchor_nd (A : Set E) (hA : Anchors A) : IsNowhereDense A := by
  rw [(anchor_closed A hA).isNowhereDense_iff]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨C, hxC, hfin⟩ := anchor_local A hA x
  let V := (interior A ∩ cylinder C) \ ((A ∩ cylinder C) \ {x})
  have hv : IsOpen V :=
    (isOpen_interior.inter (clopen_cylinder C).2).sdiff hfin.sdiff.isClosed
  have he : V = {x} := by
    apply Subset.antisymm
    · intro y hy
      by_contra h
      exact hy.2 ⟨⟨interior_subset hy.1.1, hy.1.2⟩, h⟩
    · exact singleton_subset_iff.mpr ⟨⟨hx, hxC⟩, by simp⟩
  exact not_open_singleton x (he ▸ hv)

lemma shift_coord (x : E) (i : ℕ) (q : ℚ) :
    (shift x i q).1 i = x.1 i + (q : ℝ) := by
  rw [shift_val]
  change x.1 i + (spike i (q : ℝ)) i = _
  rw [spike_same]

lemma reserves (U : Set E) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ A : Set E, Anchors A ∧ A.Nonempty ∧ IsClosed A ∧ IsNowhereDense A ∧ A ⊆ U := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show x.1 0 < x.1 0 + ε by linarith)
  let t := (r : ℝ) - x.1 0
  have ht : 0 < t := by dsimp [t]; linarith
  have ht' : t < ε := by dsimp [t]; linarith
  let g (n : ℕ) := t - t * (1 / ((n : ℝ) + 1))
  have hg (n : ℕ) : g n < g (n + 1) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h : 1 / (((n + 1 : ℕ) : ℝ) + 1) < 1 / ((n : ℝ) + 1) := by
      apply one_div_lt_one_div_of_lt hn
      push_cast
      linarith
    have h' := mul_lt_mul_of_pos_left h ht
    dsimp [g]
    exact sub_lt_sub_left h' t
  have hg0 : g 0 = 0 := by simp [g]
  have hg' (n : ℕ) : g n < t := by
    dsimp [g]
    have h : 0 < t * (1 / ((n : ℝ) + 1)) := by positivity
    linarith
  have hgMono : StrictMono g := strictMono_nat_of_lt_succ hg
  have hgLim : Tendsto g atTop (nhds t) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hc : Tendsto (fun _ : ℕ => t) atTop (nhds t) := tendsto_const_nhds
    simpa [g] using hc.sub (hc.mul h0)
  have he (n : ℕ) := exists_rat_btwn (hg n)
  choose q hql hqu using he
  have hqLim : Tendsto (fun n => (q n : ℝ)) atTop (nhds t) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hgLim
      (hgLim.comp (strictMono_nat_of_lt_succ (fun n => Nat.lt_succ_self (n + 1))).tendsto_atTop)
    · exact fun n => (hql n).le
    · exact fun n => (hqu n).le
  let u (n : ℕ) := shift x 0 (q n)
  have huCoord (n : ℕ) : (u n).1 0 = x.1 0 + (q n : ℝ) := shift_coord _ _ _
  have huLim : Tendsto (fun n => (u n).1 0) atTop (nhds (r : ℝ)) := by
    have hrx : x.1 0 + t = (r : ℝ) := by dsimp [t]; ring
    simp only [huCoord]
    rw [← hrx]
    exact (tendsto_const_nhds (x := x.1 0)).add hqLim
  have huMono : StrictMono fun n => (u n).1 0 := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [huCoord, huCoord]
    linarith [hqu n, hql (n + 1)]
  have hA : Anchors (range u) := ⟨0, r, u, rfl, huMono, huLim⟩
  refine ⟨range u, hA, ⟨u 0, mem_range_self 0⟩, anchor_closed _ hA, anchor_nd _ hA, ?_⟩
  rintro _ ⟨n, rfl⟩
  apply hb
  have h0 : 0 < (q n : ℝ) := lt_of_le_of_lt (hg0 ▸ hgMono.monotone (Nat.zero_le n)) (hql n)
  change dist (shift x 0 (q n)) x < ε
  rw [dist_shift, abs_of_pos h0]
  exact (hqu n).trans ((hg' (n + 1)).trans ht')

lemma structured_enlargement (X : Set E) (hcX : IsClosed X) (hndX : IsNowhereDense X) :
    ∃ Y : Set E, IsClosed Y ∧ IsNowhereDense Y ∧ X ⊆ Y ∧
      IsNowhereDense (Subtype.val ⁻¹' X : Set Y) ∧ Y.Nonempty ∧
      ∀ C : Finset Constraint, ∀ p q : ℚ, (p : ℝ) < q →
        (∃ x ∈ Y ∩ cylinder C, height x.1 < (q : ℝ)) →
        ∃ A : Set E, Anchors A ∧ A ⊆ band C p q ∩ (Y \ X) := by
  classical
  have hbCount : bandFamily.Countable := countable_range _
  have hbNe : bandFamily.Nonempty := ⟨band ∅ 0 1, ⟨(∅, 0, 1), rfl⟩⟩
  obtain ⟨b, hb⟩ := hbCount.exists_eq_range hbNe
  have hb' : TopologicalSpace.IsTopologicalBasis (range b) := hb ▸ band_basis
  have hbOpen (n : ℕ) : IsOpen (b n) := hb'.isOpen (mem_range_self n)
  obtain ⟨Y, hcY, hndY, hXY, hrel, hne, hfound⟩ :=
    staged_fence erdos_nonempty X hcX hndX b hbOpen hb' cutFamily isOpen_cut cut_basis_nonempty
      stages_regenerate Anchors reserves
  refine ⟨Y, hcY, hndY, hXY, hrel, hne, ?_⟩
  intro C p q hpq hx
  obtain ⟨x, ⟨hxY, hxC⟩, hxq⟩ := hx
  have hmem : band C p q ∈ bandFamily := ⟨(C, p, q), rfl⟩
  rw [hb] at hmem
  obtain ⟨n, hn⟩ := hmem
  have hposs (F : Finset (Set E)) (hF : ∀ U ∈ F, U ∈ cutFamily) (hYF : Y ⊆ allowed F) :
      (b n ∩ interior (allowed F)).Nonempty := by
    rw [hn]
    exact possible_band C p q hpq F hF x (hYF hxY) hxC hxq
  obtain ⟨A, hAn, _, hA⟩ := hfound n hposs
  exact ⟨A, hAn, hn ▸ hA⟩

lemma graph_limit_with_height (u : ℕ → H) (p : ℕ → ℝ) (r : ℝ)
    (hu : Tendsto (fun n i => (u n) i) atTop (nhds p))
    (hr : Tendsto (fun n => height (u n)) atTop (nhds r))
    (hlower : ∀ a < r, ∃ n, a < ∑ i ∈ Finset.range n, (p i) ^ 2) :
    ∃ x : H, (∀ i, x i = p i) ∧ height x = r ∧ Tendsto u atTop (nhds x) := by
  have hsum (n : ℕ) :
      Tendsto (fun k => ∑ i ∈ Finset.range n, ((u k) i) ^ 2) atTop
        (nhds (∑ i ∈ Finset.range n, (p i) ^ 2)) := by
    refine tendsto_finsetSum _ (fun i _ => ?_)
    exact ((continuous_apply i).continuousAt.tendsto.comp hu).pow 2
  have hup (n : ℕ) : ∑ i ∈ Finset.range n, (p i) ^ 2 ≤ r :=
    le_of_tendsto_of_tendsto (hsum n) hr (Eventually.of_forall fun k =>
      sum_square_le (u k) (Finset.range n))
  have hs : Summable (fun i => (p i) ^ 2) :=
    summable_of_sum_range_le (fun i => sq_nonneg (p i)) hup
  let x : H := ⟨p, memℓp_gen (by
    have htwo : (2 : ENNReal).toReal = 2 := by norm_num
    have he (i : ℕ) : ‖p i‖ ^ (2 : ENNReal).toReal = (p i) ^ 2 := by
      rw [htwo, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact hs.congr (fun i => (he i).symm))⟩
  have hx (i : ℕ) : x i = p i := rfl
  have hle : height x ≤ r := by
    refine le_of_tendsto (hasSum_square x).tendsto_sum_nat (Eventually.of_forall fun n => ?_)
    simpa only [hx] using hup n
  have he : height x = r := by
    refine le_antisymm hle (le_of_not_gt fun h => ?_)
    obtain ⟨n, hn⟩ := hlower _ h
    exact (not_lt_of_ge (sum_square_le x (Finset.range n))) (by simpa only [hx] using hn)
  refine ⟨x, hx, he, ?_⟩
  have hg : Tendsto (fun n => graph (u n)) atTop (nhds (graph x)) := by
    change Tendsto (fun n => ((fun i => (u n) i), height (u n))) atTop
      (nhds ((fun i => x i), height x))
    simpa only [hx, he] using hu.prodMk_nhds hr
  rw [graph_embedding.toIsInducing.nhds_eq_comap x]
  exact tendsto_comap_iff.mpr hg


abbrev I := {r : ℝ // Irrational r}
abbrev P := ℕ → I

def coord (x : E) : P := fun i => ⟨x.1 i, x.2 i⟩

lemma coord_continuous : Continuous coord :=
  continuous_pi fun i => (continuous_coord i).subtype_mk (fun x => x.2 i)

def intervalI (a b : ℚ) : Set I := {x | (a : ℝ) < x.1 ∧ x.1 < (b : ℝ)}

lemma intervalI_clopen (a b : ℚ) : IsClopen (intervalI a b) := by
  refine ⟨?_, (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)⟩
  apply isOpen_compl_iff.mp
  have he : (intervalI a b)ᶜ = {x : I | x.1 < (a : ℝ)} ∪ {x : I | (b : ℝ) < x.1} := by
    ext x
    simp only [intervalI, mem_compl_iff, mem_ofPred_eq, not_and_or, not_lt, mem_union]
    have ha : x.1 ≠ (a : ℝ) := fun h => x.2 ⟨a, h.symm⟩
    have hb : (b : ℝ) ≠ x.1 := fun h => x.2 ⟨b, h⟩
    constructor
    · rintro (h | h)
      · exact Or.inl (lt_of_le_of_ne h ha)
      · exact Or.inr (lt_of_le_of_ne h hb)
    · rintro (h | h)
      · exact Or.inl h.le
      · exact Or.inr h.le
  rw [he]
  exact (isOpen_lt continuous_subtype_val continuous_const).union
    (isOpen_lt continuous_const continuous_subtype_val)

def intervalBasis : Set (Set I) := range fun d : ℚ × ℚ => intervalI d.1 d.2

lemma interval_basis : TopologicalSpace.IsTopologicalBasis intervalBasis := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact (intervalI_clopen a b).2
  · intro x U hx ho
    obtain ⟨ε, hε, hU⟩ := Metric.isOpen_iff.mp ho x hx
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show x.1 - ε < x.1 by linarith)
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show x.1 < x.1 + ε by linarith)
    refine ⟨intervalI a b, ⟨(a, b), rfl⟩, ⟨ha', hb⟩, ?_⟩
    intro y hy
    apply hU
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h₁ : (a : ℝ) < y.1 := hy.1
    have h₂ : y.1 < (b : ℝ) := hy.2
    exact ⟨by linarith, by linarith⟩

def pcyl (C : Finset Constraint) : Set P :=
  {p | ∀ t ∈ C, p t.1 ∈ intervalI t.2.1 t.2.2}

lemma pcyl_clopen (C : Finset Constraint) : IsClopen (pcyl C) := by
  classical
  induction C using Finset.induction_on with
  | empty => simpa [pcyl] using (isClopen_univ : IsClopen (univ : Set P))
  | insert t C _ ih =>
    have he : pcyl (insert t C) = (fun p : P => p t.1) ⁻¹' intervalI t.2.1 t.2.2 ∩ pcyl C := by
      ext p
      simp [pcyl, Finset.mem_insert, forall_eq_or_imp]
    rw [he]
    exact ((intervalI_clopen t.2.1 t.2.2).preimage (continuous_apply t.1)).inter ih

lemma pcyl_local (p : P) (U : Set P) (hp : p ∈ U) (ho : IsOpen U) :
    ∃ C : Finset Constraint, p ∈ pcyl C ∧ pcyl C ⊆ U := by
  classical
  have hB := isTopologicalBasis_pi (X := fun _ : ℕ => I) (fun _ => interval_basis)
  obtain ⟨V, ⟨W, F, hW, rfl⟩, hpV, hVU⟩ := hB.exists_subset_of_mem_open hp ho
  have he (i : ℕ) : i ∈ F → ∃ d : ℚ × ℚ, intervalI d.1 d.2 = W i := fun hi => hW i hi
  have hd (i : ℕ) : ∃ d : ℚ × ℚ, i ∈ F → intervalI d.1 d.2 = W i := by
    by_cases hi : i ∈ F
    · obtain ⟨d, h⟩ := he i hi
      exact ⟨d, fun _ => h⟩
    · exact ⟨(0, 0), fun h => (hi h).elim⟩
  choose d hd using hd
  let C := F.image fun i => (i, (d i).1, (d i).2)
  have hc : pcyl C = (↑F : Set ℕ).pi W := by
    ext z
    constructor
    · intro hz i hi
      have hh := hz (i, (d i).1, (d i).2) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      simpa only [hd i hi] using hh
    · intro hz t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      exact (hd i hi).symm ▸ hz i hi
  exact ⟨C, hc ▸ hpV, hc ▸ hVU⟩

def trace (S : Set E) (U : Set P) : Set E := S ∩ coord ⁻¹' U

noncomputable abbrev hE (x : E) : ℝ := height x.1

def HasBands (S : Set E) : Prop :=
  ∀ U : Set P, IsOpen U → ∀ a b : ℝ, a < b →
    (∃ x ∈ trace S U, hE x < b) →
      ∃ A : Set E, Anchors A ∧ A ⊆ trace S U ∩ {x | a < hE x ∧ hE x < b}

def HasRatBands (S : Set E) : Prop :=
  ∀ C : Finset Constraint, ∀ p q : ℚ, (p : ℝ) < q →
    (∃ x ∈ S ∩ cylinder C, hE x < (q : ℝ)) →
      ∃ A : Set E, Anchors A ∧ A ⊆ band C p q ∩ S

lemma hasBands_of_rat {S : Set E} (h : HasRatBands S) : HasBands S := by
  intro U ho a b hab hex
  obtain ⟨x, ⟨hxS, hxU⟩, hxb⟩ := hex
  obtain ⟨C, hxC, hCU⟩ := pcyl_local (coord x) U hxU ho
  obtain ⟨p, hap, hpb⟩ := exists_rat_btwn hab
  obtain ⟨q, hq, hqb⟩ := exists_rat_btwn (max_lt hpb hxb)
  obtain ⟨A, hA, hs⟩ := h C p q ((le_max_left _ _).trans_lt hq)
    ⟨x, ⟨hxS, hxC⟩, (le_max_right _ _).trans_lt hq⟩
  refine ⟨A, hA, ?_⟩
  intro y hy
  obtain ⟨⟨⟨hyC, hyq⟩, hyp⟩, hyS⟩ := hs hy
  exact ⟨⟨hyS, hCU hyC⟩, hap.trans hyp, hyq.trans hqb⟩

lemma hasBands_univ : HasBands (univ : Set E) := by
  apply hasBands_of_rat
  intro C p q hpq hx
  obtain ⟨x, ⟨_, hxC⟩, hxq⟩ := hx
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (C.image Prod.fst)
  obtain ⟨v, hvl, hvu⟩ := shift_into_band x i hpq hxq
  have hy : shift x i v ∈ band C p q :=
    ⟨⟨(mem_cylinder_congr (fun t ht =>
        shift_same x i t.1 (fun h => hi (Finset.mem_image.mpr ⟨t, ht, h⟩)) v)).mpr hxC,
      hvu⟩, (le_max_left _ _).trans_lt hvl⟩
  obtain ⟨A, hA, _, _, _, hsub⟩ := reserves _ (isOpen_band C p q) ⟨_, hy⟩
  exact ⟨A, hA, fun _ hy => ⟨hsub hy, mem_univ _⟩⟩

noncomputable def lower (S : Set E) (U : Set P) : ℝ :=
  sInf (hE '' trace S U)

lemma height_bdd (S : Set E) (U : Set P) : BddBelow (hE '' trace S U) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg _⟩

lemma lower_le {S : Set E} {U : Set P} {x : E} (hx : x ∈ trace S U) :
    lower S U ≤ hE x := csInf_le (height_bdd S U) ⟨x, hx, rfl⟩

lemma exists_height_lt {S : Set E} {U : Set P} (hn : (trace S U).Nonempty)
    {r : ℝ} (hr : lower S U < r) : ∃ x ∈ trace S U, hE x < r := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := exists_lt_of_csInf_lt (hn.image hE) hr
  exact ⟨x, hx, hx'⟩

lemma le_lower {S : Set E} {U : Set P} (hn : (trace S U).Nonempty)
    {r : ℝ} (h : ∀ x ∈ trace S U, r ≤ hE x) : r ≤ lower S U :=
  le_csInf (hn.image hE) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

lemma lower_mono {S : Set E} {U V : Set P} (hVU : V ⊆ U) (hn : (trace S V).Nonempty) :
    lower S U ≤ lower S V :=
  le_lower hn (fun x hx => lower_le (show x ∈ trace S U from ⟨hx.1, hVU hx.2⟩))

def high (r : ℝ) : Set P :=
  ⋃ n : ℕ, {p | r < ∑ i ∈ Finset.range n, ((p i).1) ^ 2}

lemma high_open (r : ℝ) : IsOpen (high r) := by
  apply isOpen_iUnion
  intro n
  exact isOpen_lt continuous_const (continuous_finsetSum _ (fun i _ =>
    (continuous_subtype_val.comp (continuous_apply i)).pow 2))

lemma mem_high {x : E} {r : ℝ} (hx : r < hE x) : coord x ∈ high r := by
  obtain ⟨n, hn⟩ := ((tendsto_order.mp (hasSum_square x.1).tendsto_sum_nat).1 _ hx).exists
  exact mem_iUnion.mpr ⟨n, hn⟩

lemma hE_of_high {x : E} {r : ℝ} (hx : coord x ∈ high r) : r < hE x := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact (show r < _ from hn).trans_le (sum_square_le x.1 (Finset.range n))

-- Approaching an excluded rational gives locally finite strips in the product.
lemma anchor_strips {A : Set E} (hA : Anchors A) :
    ∃ (u : ℕ → E) (W : ℕ → Set P),
      (∀ n, u n ∈ A ∧ coord (u n) ∈ W n) ∧ (∀ n, IsClopen (W n)) ∧
      (∀ i j p, p ∈ W i → p ∈ W j → i = j) ∧ LocallyFinite W := by
  classical
  obtain ⟨i, r, a, rfl, hm, ht⟩ := hA
  have hex (n : ℕ) := exists_rat_btwn (hm (Nat.lt_succ_self n))
  choose q hql hqu using hex
  have hqMono : StrictMono fun n => (q n : ℝ) :=
    strictMono_nat_of_lt_succ (fun n => (hqu n).trans (hql (n + 1)))
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    (strictMono_nat_of_lt_succ fun n => Nat.lt_succ_self (n + 1)).tendsto_atTop
  have hqt : Tendsto (fun n => (q n : ℝ)) atTop (nhds (r : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ht (ht.comp hs)
      (fun n => (hql n).le) (fun n => (hqu n).le)
  let W (n : ℕ) := (fun p : P => p i) ⁻¹' intervalI (q n) (q (n + 1))
  have hW (n : ℕ) : IsClopen (W n) :=
    (intervalI_clopen _ _).preimage (continuous_apply i)
  have hdis (n m : ℕ) (p : P) (hn : p ∈ W n) (hm : p ∈ W m) : n = m := by
    have contra (n m : ℕ) (hlt : n < m) (hn : p ∈ W n) (hm : p ∈ W m) : False := by
      have hh := hqMono.monotone (show n + 1 ≤ m from hlt)
      have hn' : (p i).1 < (q (n + 1) : ℝ) := hn.2
      have hm' : (q m : ℝ) < (p i).1 := hm.1
      linarith
    rcases lt_trichotomy n m with h | h | h
    · exact (contra n m h hn hm).elim
    · exact h
    · exact (contra m n h hm hn).elim
  refine ⟨fun n => a (n + 1), W, fun n => ⟨mem_range_self _, hqu n, hql (n + 1)⟩,
    hW, hdis, ?_⟩
  intro p
  have hp : (p i).1 ≠ (r : ℝ) := fun h => (p i).2 ⟨r, h.symm⟩
  rcases lt_or_gt_of_ne hp with hp | hp
  · obtain ⟨c, hpc, hcr⟩ := exists_rat_btwn hp
    let V : Set P := {p | (p i).1 < (c : ℝ)}
    have ho : IsOpen V := isOpen_lt (continuous_subtype_val.comp (continuous_apply i)) continuous_const
    refine ⟨V, ho.mem_nhds hpc, ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hqt).1 _ hcr)
    apply (Set.finite_lt_nat N).subset
    rintro n ⟨p', hn, hp'⟩
    by_contra hn'
    have h := hN n (Nat.le_of_not_gt hn')
    exact (not_lt_of_ge h.le) (lt_trans (show (q n : ℝ) < (p' i).1 from hn.1) hp')
  · obtain ⟨c, hrc, hcp⟩ := exists_rat_btwn hp
    let V : Set P := {p | (c : ℝ) < (p i).1}
    have ho : IsOpen V := isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_apply i))
    refine ⟨V, ho.mem_nhds hcp, ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hqt).2 _ hrc)
    apply (Set.finite_lt_nat N).subset
    rintro n ⟨p', hn, hp'⟩
    by_contra hn'
    have h := hN (n + 1) ((Nat.le_of_not_gt hn').trans (Nat.le_succ n))
    exact (not_lt_of_ge h.le) (lt_trans hp' (show (p' i).1 < (q (n + 1) : ℝ) from hn.2))

noncomputable def bucket (S : Set E) (U V : Set P) (ε : ℝ) : ℕ :=
  ⌊(lower S V - lower S U) / ε⌋₊

lemma bucket_iff {S : Set E} {U V : Set P} {ε : ℝ} (hε : 0 < ε)
    (hVU : V ⊆ U) (hne : (trace S V).Nonempty) (k : ℕ) :
    bucket S U V ε = k ↔
      lower S U + ε * k ≤ lower S V ∧ lower S V < lower S U + ε * (k + 1 : ℝ) := by
  unfold bucket
  rw [Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr (lower_mono hVU hne)) hε.le)]
  simp only [le_div_iff₀ hε, div_lt_iff₀ hε]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith [mul_comm (k : ℝ) ε,
    mul_comm ((k : ℝ) + 1) ε]

structure Subdivision (S : Set E) (U : Set P) (ε : ℝ) (good : Set P → Prop) where
  cell : ℕ ⊕ ℕ → Set P
  clopen_cell : ∀ i, IsClopen (cell i)
  sub_cell : ∀ i, cell i ⊆ U
  good_cell : ∀ i, good (cell i)
  covers : ∀ x ∈ trace S U, ∃ i, coord x ∈ cell i
  unique_cell : ∀ i j p, p ∈ cell i → p ∈ cell j → i = j
  infinite_bucket : ∀ k : ℕ, Infinite {i : ℕ ⊕ ℕ //
    (trace S (cell i)).Nonempty ∧ bucket S U (cell i) ε = k}

-- Every bucket of height infima receives infinitely many child cells.
lemma exists_subdivision (S : Set E) (U : Set P) (hU : IsClopen U)
    (hS : HasBands S) (hne : (trace S U).Nonempty) (ε : ℝ) (hε : 0 < ε)
    (good : Set P → Prop) (hgood0 : good ∅)
    (hedit : ∀ {V W : Set P}, V ⊆ W → good W → good V)
    (hlocal : ∀ x ∈ trace S U, ∀ W : Set P, coord x ∈ W → IsOpen W →
      ∃ V : Set P, IsClopen V ∧ coord x ∈ V ∧ V ⊆ W ∧ good V) :
    Nonempty (Subdivision S U ε good) := by
  classical
  let L := lower S U
  obtain ⟨A, hA, hsA⟩ := hS U hU.2 L (L + ε) (by linarith)
    (exists_height_lt hne (show L < L + ε by linarith))
  obtain ⟨u, W, hu, hW, hwDis, hwLoc⟩ := anchor_strips hA
  let k (n : ℕ) := (Nat.pairEquiv.symm n).1
  let lo (n : ℕ) := L + ε * (k n : ℝ)
  let hi (n : ℕ) := L + ε * ((k n : ℝ) + 1)
  have hhi (n : ℕ) : L + ε ≤ hi n := by
    dsimp [hi]
    nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) (k n))]
  have hh (n : ℕ) : lo n < hi n := by
    dsimp [lo, hi]; linarith
  have hres (n : ℕ) : ∃ V : Set P, IsClopen V ∧ V ⊆ U ∩ W n ∧ good V ∧
      (trace S V).Nonempty ∧ bucket S U V ε = k n := by
    have hx := hsA (hu n).1
    have hx' : u n ∈ trace S (U ∩ W n) := ⟨hx.1.1, hx.1.2, (hu n).2⟩
    obtain ⟨B, ⟨i, r, v, rfl, hm, ht⟩, hB⟩ :=
      hS (U ∩ W n) (hU.2.inter (hW n).2) (lo n) (hi n) (hh n)
        ⟨u n, hx', hx.2.2.trans_le (hhi n)⟩
    have hv := hB (mem_range_self 0)
    let T := (U ∩ W n) ∩ high (lo n)
    have hT : IsOpen T := (hU.2.inter (hW n).2).inter (high_open _)
    obtain ⟨V, hcV, hvV, hVT, hgoodV⟩ :=
      hlocal (v 0) ⟨hv.1.1, hv.1.2.1⟩ T ⟨hv.1.2, mem_high hv.2.1⟩ hT
    have hV : V ⊆ U ∩ W n := hVT.trans inter_subset_left
    have hneV : (trace S V).Nonempty := ⟨v 0, hv.1.1, hvV⟩
    refine ⟨V, hcV, hV, hgoodV, hneV, (bucket_iff hε (hV.trans inter_subset_left) hneV _).2 ⟨?_, ?_⟩⟩
    · exact le_lower hneV (fun z hz => (hE_of_high (hVT hz.2).2).le)
    · exact (lower_le (show v 0 ∈ trace S V from ⟨hv.1.1, hvV⟩)).trans_lt hv.2.2
  choose V hVc hVW hVg hVn hVk using hres
  have hloc : LocallyFinite V := by
    intro p
    obtain ⟨t, htp, htf⟩ := hwLoc p
    refine ⟨t, htp, htf.subset ?_⟩
    rintro n ⟨z, hz, hzt⟩
    exact ⟨z, (hVW n hz).2, hzt⟩
  have hunion : IsClopen (⋃ n, V n) :=
    ⟨hloc.isClosed_iUnion (fun n => (hVc n).1), isOpen_iUnion (fun n => (hVc n).2)⟩
  let R := U \ ⋃ n, V n
  have hR : IsClopen R := hU.inter (show IsClopen (⋃ n, V n)ᶜ from ⟨hunion.2.isClosed_compl, hunion.1.isOpen_compl⟩)
  have hcount : (range pcyl).Countable := countable_range _
  obtain ⟨b, hb⟩ := hcount.exists_eq_range ⟨pcyl ∅, mem_range_self ∅⟩
  let B (n : ℕ) := if good (b n ∩ R) then b n ∩ R else ∅
  have hbcl (n : ℕ) : IsClopen (b n) := by
    have h : b n ∈ range pcyl := hb.symm ▸ mem_range_self n
    obtain ⟨C, hC⟩ := h
    rw [← hC]
    exact pcyl_clopen C
  have hBc (n : ℕ) : IsClopen (B n) := by
    unfold B
    split_ifs
    · exact (hbcl n).inter hR
    · exact isClopen_empty
  have hBg (n : ℕ) : good (B n) := by
    unfold B; split_ifs with h
    · exact h
    · exact hgood0
  have hBR (n : ℕ) : B n ⊆ R := by
    unfold B; split_ifs
    · exact inter_subset_right
    · exact empty_subset _
  have hBcover (x : E) (hx : x ∈ trace S R) : ∃ n, coord x ∈ B n := by
    obtain ⟨T, hcT, hxT, hTR, hgT⟩ :=
      hlocal x ⟨hx.1, hx.2.1⟩ R hx.2 hR.2
    obtain ⟨C, hxC, hCT⟩ := pcyl_local (coord x) T hxT hcT.2
    obtain ⟨n, hn⟩ := (show pcyl C ∈ range b from hb ▸ mem_range_self C)
    refine ⟨n, ?_⟩
    unfold B
    rw [hn, if_pos (hedit (inter_subset_left.trans hCT) hgT)]
    exact ⟨hxC, hx.2⟩
  let D (n : ℕ) := B n \ ⋃ j : Fin n, B j
  have hDc (n : ℕ) : IsClopen (D n) := by
    refine (hBc n).inter ⟨?_, ?_⟩
    · exact (isOpen_iUnion (fun j : Fin n => (hBc j).2)).isClosed_compl
    · exact (isClosed_iUnion_of_finite (fun j : Fin n => (hBc j).1)).isOpen_compl
  have hDsub (n : ℕ) : D n ⊆ B n := fun _ h => h.1
  have hDcover (x : E) (hx : x ∈ trace S R) : ∃ n, coord x ∈ D n := by
    let hex := hBcover x hx
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rintro hj
    obtain ⟨j, hj⟩ := mem_iUnion.mp hj
    exact (Nat.find_min hex j.2) hj
  have hDdis (n m : ℕ) (p : P) (hn : p ∈ D n) (hm : p ∈ D m) : n = m := by
    have contra (n m : ℕ) (hlt : n < m) (hn : p ∈ D n) (hm : p ∈ D m) : False :=
      hm.2 (mem_iUnion.mpr ⟨⟨n, hlt⟩, hn.1⟩)
    rcases lt_trichotomy n m with h | h | h
    · exact (contra n m h hn hm).elim
    · exact h
    · exact (contra m n h hm hn).elim
  let c : ℕ ⊕ ℕ → Set P := Sum.elim V D
  refine ⟨⟨c, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    cases i with
    | inl n => exact hVc n
    | inr n => exact hDc n
  · intro i
    cases i with
    | inl n => exact (hVW n).trans inter_subset_left
    | inr n => exact (hDsub n).trans ((hBR n).trans sdiff_subset)
  · intro i
    cases i with
    | inl n => exact hVg n
    | inr n => exact hedit (hDsub n) (hBg n)
  · intro x hx
    by_cases h : coord x ∈ ⋃ n, V n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp h
      exact ⟨Sum.inl n, hn⟩
    · obtain ⟨n, hn⟩ := hDcover x ⟨hx.1, hx.2, h⟩
      exact ⟨Sum.inr n, hn⟩
  · intro i j p hi hj
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (hwDis i j p (hVW i hi).2 (hVW j hj).2)
      | inr j => exact ((hBR j (hDsub j hj)).2 (mem_iUnion.mpr ⟨i, hi⟩)).elim
    | inr i =>
      cases j with
      | inl j => exact ((hBR i (hDsub i hi)).2 (mem_iUnion.mpr ⟨j, hj⟩)).elim
      | inr j => exact congrArg Sum.inr (hDdis i j p hi hj)
  · intro l
    let f (j : ℕ) : {i : ℕ ⊕ ℕ // (trace S (c i)).Nonempty ∧ bucket S U (c i) ε = l} :=
      ⟨Sum.inl (Nat.pairEquiv (l, j)), hVn _, by
        change bucket S U (V (Nat.pairEquiv (l, j))) ε = l
        simpa [k] using hVk (Nat.pairEquiv (l, j))⟩
    apply Infinite.of_injective f
    intro i j h
    have hh := congrArg Subtype.val h
    exact congrArg Prod.snd (Nat.pairEquiv.injective (Sum.inl.inj hh))

noncomputable def width (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

lemma width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

lemma width_limit : Tendsto width atTop (nhds 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma width_succ (n : ℕ) : width (n + 1) = width n / 2 := by
  unfold width
  rw [pow_succ]
  ring

noncomputable def rationalEnum : ℕ → ℚ := (Denumerable.eqv ℚ).symm

lemma rationalEnum_surj : Function.Surjective rationalEnum := (Denumerable.eqv ℚ).symm.surjective

def Narrow (n : ℕ) (V : Set P) : Prop :=
  ∀ p ∈ V, ∀ i < n + 1, ∃ l r : ℝ, r - l ≤ width n ∧
    (∀ j < n + 1, (rationalEnum j : ℝ) ∉ Icc l r) ∧
    ∀ q ∈ V, (q i).1 ∈ Icc l r

lemma narrow_local (n : ℕ) (p : P) :
    ∃ V : Set P, IsOpen V ∧ p ∈ V ∧ Narrow n V := by
  classical
  have he (i : ℕ) : ∃ l r : ℝ, (p i).1 ∈ Ioo l r ∧ r - l ≤ width n ∧
      ∀ j < n + 1, (rationalEnum j : ℝ) ∉ Icc l r := by
    let B : Set ℝ := (fun j => (rationalEnum j : ℝ)) '' {j | j < n + 1}
    have hf : B.Finite := (Set.finite_lt_nat (n + 1)).image _
    have hp : (p i).1 ∉ B := by
      rintro ⟨j, hj, hj'⟩
      exact (p i).2 ⟨rationalEnum j, hj'⟩
    obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.mp hf.isClosed.isOpen_compl _ hp
    let d := min (δ / 2) (width n / 2)
    have hd : 0 < d := lt_min (by linarith) (by linarith [width_pos n])
    refine ⟨(p i).1 - d, (p i).1 + d, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · have h := min_le_right (δ / 2) (width n / 2)
      dsimp [d]
      linarith
    · intro j hj hj'
      apply hδB ?_ ⟨j, hj, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h := min_le_left (δ / 2) (width n / 2)
      have hr := hj'.1
      have hs := hj'.2
      dsimp [d] at hr hs
      exact ⟨by linarith, by linarith⟩
  choose l r hp hl hr using he
  let V := ⋂ i : Fin (n + 1), {q : P | (q i).1 ∈ Ioo (l i) (r i)}
  have hV : IsOpen V := isOpen_iInter_of_finite (fun i =>
    isOpen_Ioo.preimage (continuous_subtype_val.comp (continuous_apply i.val)))
  refine ⟨V, hV, mem_iInter.mpr fun i => hp i, ?_⟩
  intro _ _ i hi
  refine ⟨l i, r i, hl i, hr i, ?_⟩
  intro q hq
  have h : (q i).1 ∈ Ioo (l i) (r i) := mem_iInter.mp hq ⟨i, hi⟩
  exact ⟨h.1.le, h.2.le⟩

def goodAt (S : Set E) (U : Set P) (n : ℕ) (V : Set P) : Prop :=
  V ⊆ high (lower S U - width n) ∧ Narrow n V

lemma goodAt_empty (S : Set E) (U : Set P) (n : ℕ) : goodAt S U n ∅ :=
  ⟨empty_subset _, by simp [Narrow]⟩

lemma goodAt_mono {S : Set E} {U V W : Set P} {n : ℕ}
    (hVW : V ⊆ W) (hW : goodAt S U n W) : goodAt S U n V := by
  refine ⟨hVW.trans hW.1, ?_⟩
  intro p hp i hi
  obtain ⟨a, b, h₁, h₂, h₃⟩ := hW.2 p (hVW hp) i hi
  exact ⟨a, b, h₁, h₂, fun q hq => h₃ q (hVW hq)⟩

lemma goodAt_local (S : Set E) (U : Set P) (n : ℕ)
    (x : E) (hx : x ∈ trace S U) (W : Set P) (hxW : coord x ∈ W) (hW : IsOpen W) :
    ∃ V : Set P, IsClopen V ∧ coord x ∈ V ∧ V ⊆ W ∧ goodAt S U n V := by
  obtain ⟨Z, hZo, hxZ, hZn⟩ := narrow_local n (coord x)
  have hc : coord x ∈ high (lower S U - width n) :=
    mem_high (by linarith [lower_le hx, width_pos n])
  have ho : IsOpen ((W ∩ high (lower S U - width n)) ∩ Z) :=
    (hW.inter (high_open _)).inter hZo
  obtain ⟨C, hC, hsub⟩ := pcyl_local (coord x) ((W ∩ high (lower S U - width n)) ∩ Z)
    ⟨⟨hxW, hc⟩, hxZ⟩ ho
  refine ⟨pcyl C, pcyl_clopen C, hC, fun _ h => (hsub h).1.1,
    ⟨fun _ h => (hsub h).1.2, ?_⟩⟩
  intro p hp i hi
  obtain ⟨a, b, ha, hb, h⟩ := hZn p (hsub hp).2 i hi
  exact ⟨a, b, ha, hb, fun q hq => h q (hsub hq).2⟩

lemma narrow_le_dist {n : ℕ} {V : Set P} (hn : Narrow n V)
    {p q : P} (hp : p ∈ V) (hq : q ∈ V) {i : ℕ} (hi : i < n + 1) :
    dist (p i).1 (q i).1 ≤ width n := by
  obtain ⟨a, b, hab, _, h⟩ := hn p hp i hi
  rw [Real.dist_eq, abs_le]
  have hp' := h p hp
  have hq' := h q hq
  exact ⟨by linarith [hp'.1, hq'.2], by linarith [hp'.2, hq'.1]⟩

-- Bounds on coordinates and finite sums give a norm limit along a bounded branch.
lemma branch_point (S : Set E) (hS : IsClosed S) (V : ℕ → Set P)
    (hc : ∀ n, IsClopen (V n)) (hm : Antitone V) (hne : ∀ n, (trace S (V n)).Nonempty)
    (hg : ∀ n, goodAt S (V n) n (V (n + 1)))
    (hb : BddAbove (range fun n => lower S (V n))) :
    ∃ x ∈ S, (∀ n, coord x ∈ V n) ∧ hE x = ⨆ n, lower S (V n) := by
  classical
  let L (n : ℕ) := lower S (V n)
  let r := ⨆ n, L n
  have hLm : Monotone L := fun n m h => lower_mono (hm h) (hne m)
  have hLt : Tendsto L atTop (nhds r) := tendsto_atTop_ciSup hLm hb
  have hchoose (n : ℕ) : ∃ x ∈ trace S (V n), hE x < L n + width n :=
    exists_height_lt (hne n) (by linarith [width_pos n])
  choose u hu hU using hchoose
  have hut : Tendsto (fun n => hE (u n)) atTop (nhds r) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLt ?_
      (fun n => lower_le (hu n)) (fun n => (hU n).le)
    simpa using hLt.add width_limit
  have hcoord (i : ℕ) : ∃ p : ℝ, Tendsto (fun n => (coord (u n) i).1) atTop (nhds p) := by
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp width_limit).2 _ hε)
    let k := max i N
    refine ⟨k + 1, fun m hm' n hn' => ?_⟩
    have him : coord (u m) ∈ V (k + 1) := hm hm' (hu m).2
    have hin : coord (u n) ∈ V (k + 1) := hm hn' (hu n).2
    exact (narrow_le_dist (hg k).2 him hin (Nat.lt_succ_of_le (le_max_left i N))).trans_lt
      (hN k (le_max_right i N))
  choose p hp using hcoord
  have hi (i : ℕ) : Irrational (p i) := by
    rintro ⟨q, hq⟩
    obtain ⟨j, hj⟩ := rationalEnum_surj q
    let k := max i j
    obtain ⟨l, r', _, hex, hsub⟩ :=
      (hg k).2 (coord (u (k + 1))) (hu (k + 1)).2 i (Nat.lt_succ_of_le (le_max_left i j))
    have hmem : p i ∈ Icc l r' :=
      isClosed_Icc.mem_of_tendsto (hp i) (eventually_atTop.mpr ⟨k + 1, fun n hn =>
        hsub (coord (u n)) (hm hn (hu n).2)⟩)
    exact hex j (Nat.lt_succ_of_le (le_max_right i j)) (by rwa [hj, hq])
  let q : P := fun i => ⟨p i, hi i⟩
  have hpt : Tendsto (fun n => coord (u n)) atTop (nhds q) :=
    tendsto_pi_nhds.mpr fun i => tendsto_subtype_rng.mpr (hp i)
  have hq (n : ℕ) : q ∈ V n :=
    (hc n).1.mem_of_tendsto hpt (eventually_atTop.mpr ⟨n, fun m h => hm h (hu m).2⟩)
  have hlower : ∀ a < r, ∃ n, a < ∑ i ∈ Finset.range n, (p i) ^ 2 := by
    intro a ha
    have ht : Tendsto (fun n => L n - width n) atTop (nhds r) := by simpa using hLt.sub width_limit
    obtain ⟨n, hn⟩ := ((tendsto_order.mp ht).1 _ ha).exists
    obtain ⟨k, hk⟩ := mem_iUnion.mp ((hg n).1 (hq (n + 1)))
    exact ⟨k, hn.trans (show L n - width n < _ from hk)⟩
  obtain ⟨x, hxp, hxr, hxt⟩ :=
    graph_limit_with_height (fun n => (u n).1) p r (tendsto_pi_nhds.mpr hp) hut hlower
  let y : E := ⟨x, fun i => hxp i ▸ hi i⟩
  have hyS : y ∈ S := hS.mem_of_tendsto (tendsto_subtype_rng.mpr hxt)
    (Eventually.of_forall fun n => (hu n).1)
  have hyq : coord y = q := funext fun i => Subtype.ext (hxp i)
  exact ⟨y, hyS, fun n => hyq.symm ▸ hq n, hxr⟩

lemma branch_unique {V : ℕ → Set P} (hn : ∀ n, Narrow n (V (n + 1)))
    {x y : E} (hx : ∀ n, coord x ∈ V n) (hy : ∀ n, coord y ∈ V n) : x = y := by
  apply Subtype.ext
  apply lp.ext
  funext i
  have hzero : dist (x.1 i) (y.1 i) ≤ 0 :=
    ge_of_tendsto width_limit (eventually_atTop.mpr ⟨i, fun n hin =>
      narrow_le_dist (hn n) (hx (n + 1)) (hy (n + 1)) (Nat.lt_succ_of_le hin)⟩)
  exact dist_le_zero.mp hzero

lemma branch_height {S : Set E} {V : ℕ → Set P}
    (hS : IsClosed S) (hc : ∀ n, IsClopen (V n))
    (hm : Antitone V) (hg : ∀ n, goodAt S (V n) n (V (n + 1)))
    {x : E} (hx : x ∈ S) (hv : ∀ n, coord x ∈ V n) :
    hE x = ⨆ n, lower S (V n) := by
  have hb : BddAbove (range fun n => lower S (V n)) :=
    ⟨hE x, by rintro _ ⟨n, rfl⟩; exact lower_le (show x ∈ trace S (V n) from ⟨hx, hv n⟩)⟩
  obtain ⟨y, _, hy, hY⟩ := branch_point S hS V hc hm (fun n => ⟨x, hx, hv n⟩) hg hb
  exact branch_unique (fun n => (hg n).2) hy hv ▸ hY

abbrev Subdivision.Active {S U ε g} (D : Subdivision S U ε g) :=
  {i : ℕ ⊕ ℕ // (trace S (D.cell i)).Nonempty}

noncomputable def Subdivision.grade {S U ε g} (D : Subdivision S U ε g)
    (i : D.Active) : ℕ := bucket S U (D.cell i.1) ε

noncomputable def Subdivision.fibre {S U ε g} (D : Subdivision S U ε g) (k : ℕ) :
    {i : D.Active // D.grade i = k} ≃ ℕ := by
  let α := {i : D.Active // D.grade i = k}
  letI : Infinite {i : ℕ ⊕ ℕ // (trace S (D.cell i)).Nonempty ∧ bucket S U (D.cell i) ε = k} :=
    D.infinite_bucket k
  letI : Infinite α := Infinite.of_injective
    (fun i : {i : ℕ ⊕ ℕ // (trace S (D.cell i)).Nonempty ∧ bucket S U (D.cell i) ε = k} =>
      (⟨⟨i.1, i.2.1⟩, i.2.2⟩ : α))
    (fun _ _ h => Subtype.ext (congrArg (fun x : α => x.1.1) h))
  letI : Encodable α := Encodable.ofCountable α
  letI : Denumerable α := Denumerable.ofEncodableOfInfinite α
  exact Denumerable.eqv α

noncomputable def Subdivision.index {S U ε g} (D : Subdivision S U ε g) :
    ℕ × ℕ ≃ D.Active :=
  (show ℕ × ℕ ≃ Σ _ : ℕ, ℕ from
      ⟨fun p => ⟨p.1, p.2⟩, fun p => (p.1, p.2), fun _ => rfl, fun _ => rfl⟩).trans
    ((Equiv.sigmaCongrRight fun k => (D.fibre k).symm).trans (Equiv.sigmaFiberEquiv D.grade))

lemma Subdivision.index_grade {S U ε g} (D : Subdivision S U ε g) (k : ℕ × ℕ) :
    D.grade (D.index k) = k.1 := ((D.fibre k.1).symm k.2).2

structure Link (S : Bool → Set E) where
  cell : Bool → Set P
  clopen_cell : ∀ b, IsClopen (cell b)
  nonempty_trace : ∀ b, (trace (S b) (cell b)).Nonempty

section Links

variable {S : Bool → Set E} (bands : ∀ b, HasBands (S b))

noncomputable def layout (n : ℕ) (Q : Link S) (b : Bool) :
    Subdivision (S b) (Q.cell b) (width n) (goodAt (S b) (Q.cell b) n) :=
  Classical.choice (exists_subdivision (S b) (Q.cell b) (Q.clopen_cell b)
    (bands b) (Q.nonempty_trace b) (width n) (width_pos n) _
    (goodAt_empty _ _ _) goodAt_mono (goodAt_local _ _ _))

noncomputable def child (n : ℕ) (Q : Link S) (k : ℕ × ℕ) : Link S :=
  ⟨fun b => (layout bands n Q b).cell ((layout bands n Q b).index k).1,
   fun b => (layout bands n Q b).clopen_cell _,
   fun b => ((layout bands n Q b).index k).2⟩

lemma child_sub (n : ℕ) (Q : Link S) (k : ℕ × ℕ) (b : Bool) :
    (child bands n Q k).cell b ⊆ Q.cell b := (layout bands n Q b).sub_cell _

lemma child_good (n : ℕ) (Q : Link S) (k : ℕ × ℕ) (b : Bool) :
    goodAt (S b) (Q.cell b) n ((child bands n Q k).cell b) := (layout bands n Q b).good_cell _

lemma child_grade (n : ℕ) (Q : Link S) (k : ℕ × ℕ) (b : Bool) :
    bucket (S b) (Q.cell b) ((child bands n Q k).cell b) (width n) = k.1 :=
  (layout bands n Q b).index_grade k

lemma child_cover (n : ℕ) (Q : Link S) (b : Bool) (x : E) (hx : x ∈ trace (S b) (Q.cell b)) :
    ∃ k, coord x ∈ (child bands n Q k).cell b := by
  let D := layout bands n Q b
  obtain ⟨i, hi⟩ := D.covers x hx
  let j : D.Active := ⟨i, x, hx.1, hi⟩
  refine ⟨D.index.symm j, ?_⟩
  change coord x ∈ D.cell (D.index (D.index.symm j)).1
  rw [Equiv.apply_symm_apply]
  exact hi

lemma child_unique (n : ℕ) (Q : Link S) (b : Bool) (k l : ℕ × ℕ) (p : P)
    (hk : p ∈ (child bands n Q k).cell b) (hl : p ∈ (child bands n Q l).cell b) : k = l := by
  let D := layout bands n Q b
  apply D.index.injective
  apply Subtype.ext
  exact D.unique_cell _ _ p hk hl

variable (hne : ∀ b, (S b).Nonempty)

def root : Link S :=
  ⟨fun _ => univ, fun _ => isClopen_univ,
    fun b => (hne b).mono (fun _ hx => ⟨hx, mem_univ _⟩)⟩

noncomputable def pathState (b : Bool) (x : S b) :
    ℕ → {Q : Link S // coord x.1 ∈ Q.cell b}
  | 0 => ⟨root hne, mem_univ _⟩
  | n + 1 =>
    let Q := pathState b x n
    let h := child_cover bands n Q.1 b x.1 ⟨x.2, Q.2⟩
    ⟨child bands n Q.1 h.choose, h.choose_spec⟩

noncomputable def path (b : Bool) (x : S b) (n : ℕ) : Link S :=
  (pathState bands hne b x n).1

lemma path_mem (b : Bool) (x : S b) (n : ℕ) : coord x.1 ∈ (path bands hne b x n).cell b :=
  (pathState bands hne b x n).2

lemma path_step (b : Bool) (x : S b) (n : ℕ) :
    ∃ k, path bands hne b x (n + 1) = child bands n (path bands hne b x n) k := by
  let Q := pathState bands hne b x n
  exact ⟨(child_cover bands n Q.1 b x.1 ⟨x.2, Q.2⟩).choose, rfl⟩

lemma path_sub (b : Bool) (x : S b) (c : Bool) :
    Antitone fun n => (path bands hne b x n).cell c := by
  apply antitone_nat_of_succ_le
  intro n
  obtain ⟨k, hk⟩ := path_step bands hne b x n
  rw [hk]
  exact child_sub bands _ _ _ _

lemma path_good (b : Bool) (x : S b) (n : ℕ) (c : Bool) :
    goodAt (S c) ((path bands hne b x n).cell c) n ((path bands hne b x (n + 1)).cell c) := by
  obtain ⟨k, hk⟩ := path_step bands hne b x n
  rw [hk]
  exact child_good bands _ _ _ _

lemma path_eq_of_mem (b : Bool) (x : S b) (c : Bool) (y : S c) (n : ℕ)
    (hy : coord y.1 ∈ (path bands hne b x n).cell c) :
    path bands hne c y n = path bands hne b x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨k, hk⟩ := path_step bands hne b x n
    obtain ⟨l, hl⟩ := path_step bands hne c y n
    have hep := ih (path_sub bands hne b x c (Nat.le_succ n) hy)
    rw [hep] at hl
    have hp := path_mem bands hne c y (n + 1)
    rw [hl] at hp
    rw [hk] at hy
    have hkl := child_unique bands n (path bands hne b x n) c k l (coord y.1) hy hp
    rw [hl, hk, hkl]

noncomputable def gap (b : Bool) (x : S b) (c : Bool) (n : ℕ) : ℝ :=
  lower (S c) ((path bands hne b x n).cell c) - lower (S b) ((path bands hne b x n).cell b)

-- Matching buckets controls the change in the height difference at each step.
lemma gap_step (b : Bool) (x : S b) (c : Bool) (n : ℕ) :
    |gap bands hne b x c (n + 1) - gap bands hne b x c n| ≤ width n := by
  obtain ⟨k, hk⟩ := path_step bands hne b x n
  let Q := path bands hne b x n
  have H (d : Bool) := (bucket_iff (width_pos n) (child_sub bands n Q k d)
    ((child bands n Q k).nonempty_trace d) k.1).1 (child_grade bands _ _ _ _)
  unfold gap
  rw [hk, abs_le]
  constructor <;> linarith [(H b).1, (H b).2, (H c).1, (H c).2]

end Links

lemma gap_estimate (d : ℕ → ℝ) (hd : ∀ n, |d (n + 1) - d n| ≤ width n)
    (n m : ℕ) (hnm : n ≤ m) : |d m - d n| ≤ 2 * width n - 2 * width m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction k with
  | zero => simp
  | succ k ih =>
    have h := abs_add_le (d (n + k + 1) - d (n + k)) (d (n + k) - d n)
    rw [show d (n + k + 1) - d (n + k) + (d (n + k) - d n) =
      d (n + k + 1) - d n by ring] at h
    change |d (n + k + 1) - d n| ≤ 2 * width n - 2 * width (n + k + 1)
    rw [width_succ]
    linarith [hd (n + k), ih (by omega)]

section Transport

variable {S : Bool → Set E} (bands : ∀ b, HasBands (S b))
  (hne : ∀ b, (S b).Nonempty) (hcS : ∀ b, IsClosed (S b))

lemma path_bdd (b c : Bool) (x : S b) :
    BddAbove (range fun n => lower (S c) ((path bands hne b x n).cell c)) := by
  let d := gap bands hne b x c
  refine ⟨hE x.1 + d 0 + 2 * width 0, ?_⟩
  rintro _ ⟨n, rfl⟩
  change lower (S c) ((path bands hne b x n).cell c) ≤ _
  have h := (abs_le.mp (gap_estimate d (gap_step bands hne b x c) 0 n (Nat.zero_le n))).2
  have hx := lower_le (show x.1 ∈ trace (S b) ((path bands hne b x n).cell b) from
    ⟨x.2, path_mem bands hne b x n⟩)
  change lower (S c) ((path bands hne b x n).cell c) -
    lower (S b) ((path bands hne b x n).cell b) - d 0 ≤ 2 * width 0 - 2 * width n at h
  linarith [width_pos n]

lemma transport_exists (hClosed : ∀ b, IsClosed (S b)) (b c : Bool) (x : S b) :
    ∃ y : S c, ∀ n, coord y.1 ∈ (path bands hne b x n).cell c := by
  let V (n : ℕ) := (path bands hne b x n).cell c
  obtain ⟨y, hy, hv, _⟩ := branch_point (S c) (hClosed c) V
    (fun n => (path bands hne b x n).clopen_cell c) (path_sub bands hne b x c)
    (fun n => (path bands hne b x n).nonempty_trace c) (fun n => path_good bands hne b x n c)
    (path_bdd bands hne b c x)
  exact ⟨⟨y, hy⟩, hv⟩

noncomputable def transport (b c : Bool) (x : S b) : S c :=
  (transport_exists bands hne hcS b c x).choose

lemma transport_mem (b c : Bool) (x : S b) (n : ℕ) :
    coord (transport bands hne hcS b c x).1 ∈ (path bands hne b x n).cell c :=
  (transport_exists bands hne hcS b c x).choose_spec n

lemma transport_inverse (b c : Bool) (x : S b) :
    transport bands hne hcS c b (transport bands hne hcS b c x) = x := by
  let y := transport bands hne hcS b c x
  apply Subtype.ext
  apply branch_unique (V := fun n => (path bands hne b x n).cell b)
    (fun n => (path_good bands hne b x n b).2)
  · intro n
    have hh := transport_mem bands hne hcS c b y n
    rw [path_eq_of_mem bands hne b x c y n (transport_mem bands hne hcS b c x n)] at hh
    exact hh
  · exact path_mem bands hne b x

lemma path_lower_tendsto (hClosed : ∀ b, IsClosed (S b)) (b c : Bool) (x : S b) (y : S c)
    (hy : ∀ n, coord y.1 ∈ (path bands hne b x n).cell c) :
    Tendsto (fun n => lower (S c) ((path bands hne b x n).cell c)) atTop (nhds (hE y.1)) := by
  let V (n : ℕ) := (path bands hne b x n).cell c
  have hmono : Monotone fun n => lower (S c) (V n) := fun n m h =>
    lower_mono (path_sub bands hne b x c h) ((path bands hne b x m).nonempty_trace c)
  have he := branch_height (hClosed c) (fun n => (path bands hne b x n).clopen_cell c)
    (path_sub bands hne b x c) (fun n => path_good bands hne b x n c) y.2 hy
  rw [he]
  exact tendsto_atTop_ciSup hmono (path_bdd bands hne b c x)

noncomputable def limGap (b c : Bool) (x : S b) : ℝ :=
  hE (transport bands hne hcS b c x).1 - hE x.1

lemma gap_tendsto (b c : Bool) (x : S b) :
    Tendsto (gap bands hne b x c) atTop (nhds (limGap bands hne hcS b c x)) :=
  (path_lower_tendsto bands hne hcS b c x (transport bands hne hcS b c x)
    (transport_mem bands hne hcS b c x)).sub
    (path_lower_tendsto bands hne hcS b b x x (path_mem bands hne b x))

lemma gap_error (b c : Bool) (x : S b) (n : ℕ) :
    |limGap bands hne hcS b c x - gap bands hne b x c n| ≤ 2 * width n := by
  apply le_of_tendsto ((gap_tendsto bands hne hcS b c x).sub
    (tendsto_const_nhds (x := gap bands hne b x c n))).abs
  exact eventually_atTop.mpr ⟨n, fun m hm =>
    (gap_estimate _ (gap_step bands hne b x c) n m hm).trans (by linarith [width_pos m])⟩

lemma path_nhds (b : Bool) (x : S b) (n : ℕ) :
    {z : S b | coord z.1 ∈ (path bands hne b x n).cell b} ∈ nhds x :=
  ((path bands hne b x n).clopen_cell b).2.preimage
    (coord_continuous.comp continuous_subtype_val) |>.mem_nhds (path_mem bands hne b x n)

lemma continuous_limGap (b c : Bool) : Continuous (limGap bands hne hcS b c) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := ((tendsto_order.mp width_limit).2 (ε / 4) (by linarith)).exists
  filter_upwards [path_nhds bands hne b x n] with z hz
  have he := path_eq_of_mem bands hne b x b z n hz
  have hEq : gap bands hne b z c n = gap bands hne b x c n := by
    unfold gap
    rw [he]
  let a := limGap bands hne hcS b c z
  let d := gap bands hne b x c n
  let e := limGap bands hne hcS b c x
  have ht := abs_add_le (a - d) (d - e)
  rw [show a - d + (d - e) = a - e by ring, abs_sub_comm d e] at ht
  have h₁ : |a - d| ≤ 2 * width n := by
    change |limGap bands hne hcS b c z - gap bands hne b x c n| ≤ 2 * width n
    rw [← hEq]
    exact gap_error bands hne hcS b c z n
  have h₂ : |e - d| ≤ 2 * width n := gap_error bands hne hcS b c x n
  change dist a e < ε
  rw [Real.dist_eq]
  linarith

lemma continuous_transport_coord (b c : Bool) (i : ℕ) :
    Continuous (fun x : S b => (transport bands hne hcS b c x).1.1 i) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp width_limit).2 ε hε)
  let n := max i N
  filter_upwards [path_nhds bands hne b x (n + 1)] with z hz
  have he := path_eq_of_mem bands hne b x b z (n + 1) hz
  have hz' := transport_mem bands hne hcS b c z (n + 1)
  rw [he] at hz'
  exact (narrow_le_dist (path_good bands hne b x n c).2 hz'
    (transport_mem bands hne hcS b c x (n + 1))
    (Nat.lt_succ_of_le (le_max_left i N))).trans_lt (hN n (le_max_right i N))

lemma continuous_transport (b c : Bool) : Continuous (transport bands hne hcS b c) := by
  apply Topology.IsEmbedding.subtypeVal.toIsInducing.continuous_iff.mpr
  apply Topology.IsEmbedding.subtypeVal.toIsInducing.continuous_iff.mpr
  apply graph_embedding.toIsInducing.continuous_iff.mpr
  refine (continuous_pi (continuous_transport_coord bands hne hcS b c)).prodMk ?_
  have h := (continuous_limGap bands hne hcS b c).add
    (continuous_height.comp (continuous_subtype_val (p := fun x => x ∈ S b)))
  convert h using 1
  funext x
  change hE (transport bands hne hcS b c x).1 =
    (hE (transport bands hne hcS b c x).1 - hE x.1) + hE x.1
  ring

noncomputable def linked_homeomorph : S false ≃ₜ S true :=
  ⟨⟨transport bands hne hcS false true, transport bands hne hcS true false,
      transport_inverse bands hne hcS false true, transport_inverse bands hne hcS true false⟩,
    continuous_transport bands hne hcS false true, continuous_transport bands hne hcS true false⟩

end Transport

end Mo386098

theorem OMA.solution : type_of% @OMA.S_mo_386098.main := by
  intro X hX
  obtain ⟨Y, hY, hNd, hXY, hRel, hNe, hBand⟩ :=
    Mo386098.structured_enlargement X hX.1 hX.2
  refine ⟨Y, hY, hNd, hXY, hRel, ?_⟩
  let S : Bool → Set Mo386098.E := fun b => if b then univ else Y
  have hb : ∀ b, Mo386098.HasBands (S b) := by
    intro b
    cases b with
    | false =>
        apply Mo386098.hasBands_of_rat
        intro C p q hp hx
        obtain ⟨A, hA, hs⟩ := hBand C p q hp hx
        exact ⟨A, hA, fun _ h => ⟨(hs h).1, (hs h).2.1⟩⟩
    | true => exact Mo386098.hasBands_univ
  have hc : ∀ b, IsClosed (S b) := by
    intro b
    cases b
    · exact hY
    · exact isClosed_univ
  have hn : ∀ b, (S b).Nonempty := by
    intro b
    cases b
    · exact hNe
    · obtain ⟨x⟩ := Mo386098.erdos_nonempty
      exact ⟨x, mem_univ x⟩
  exact ⟨(Mo386098.linked_homeomorph hb hn hc).trans (Homeomorph.Set.univ _)⟩
