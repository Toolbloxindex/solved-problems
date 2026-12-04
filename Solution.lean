module

public import OriginalClaim

@[expose] public section

open OMA.S_mo_49533 Set Filter Topology unitInterval

namespace OMAMappingCylinder

universe u

abbrev Coord := ℕ × ULift.{u} ℝ
abbrev Base := Coord.{u} → ℝ
abbrev Total := ℕ × Base.{u}
abbrev proj : Total.{u} → Base.{u} := Prod.snd
abbrev Cyl := MappingCylinder (proj.{u})
abbrev q : Cyl.{u} → Base.{u} := cylinderProjection proj
abbrev Test := Cyl.{u} × Base.{u}

def vertex (b : Base.{u}) : Cyl.{u} := Sum.inr b

noncomputable def cell (n : ℕ) (b : Base.{u}) (s : I) : Cyl.{u} :=
  cylinderQuotientMap proj (Sum.inl ((n, b), s))

@[simp] lemma cell_one (n : ℕ) (b : Base.{u}) : cell n b 1 = vertex b := by
  change (if h : (1 : I) = 1 then Sum.inr b
    else Sum.inl ((n, b), (⟨1, h⟩ : {t : I // t ≠ 1}))) = Sum.inr b
  rw [dif_pos rfl]

lemma cell_ne_one (n : ℕ) (b : Base.{u}) (s : I) (hs : s ≠ 1) :
    cell n b s = Sum.inl ((n, b), ⟨s, hs⟩) := by
  change (if h : s = 1 then Sum.inr b
    else Sum.inl ((n, b), (⟨s, h⟩ : {t : I // t ≠ 1}))) =
    Sum.inl ((n, b), ⟨s, hs⟩)
  rw [dif_neg hs]

lemma continuous_cell (n : ℕ) (b : Base.{u}) : Continuous (cell n b) :=
  continuous_coinduced_rng.comp (continuous_inl.comp (continuous_const.prodMk continuous_id))

lemma proj_fibration : IsHurewiczFibration (proj.{u}) := by
  refine ⟨continuous_snd, ?_⟩
  intro X _ H h hh
  refine ⟨⟨fun z => ((h z.1).1, H z), ((continuous_fst.comp h.continuous).comp
    continuous_fst).prodMk H.continuous⟩, ?_, fun _ _ => rfl⟩
  intro x
  exact Prod.ext rfl (hh x).symm

lemma continuous_q : Continuous (q.{u}) := by
  apply continuous_coinduced_dom.mpr
  apply continuous_sum_dom.mpr
  constructor
  · have heq : q ∘ cylinderQuotientMap proj ∘ Sum.inl =
        (fun z : Total.{u} × I => z.1.2) := by
      funext z
      rcases z with ⟨⟨n, b⟩, s⟩
      by_cases hs : s = 1
      · subst s
        change q (cell n b 1) = b
        rw [cell_one]
        rfl
      · change q (cell n b s) = b
        rw [cell_ne_one n b s hs]
        rfl
    rw [Function.comp_assoc, heq]
    exact continuous_snd.comp continuous_fst
  · exact continuous_id

def branch (n : ℕ) : Set (Cyl.{u}) :=
  {z | match z with
    | Sum.inl ((j, _), _) => j = n
    | Sum.inr _ => False}

lemma open_branch (n : ℕ) : IsOpen (branch.{u} n) := by
  apply isOpen_coinduced.mpr
  apply isOpen_sum_iff.mpr
  constructor
  · have heq : Sum.inl ⁻¹' (cylinderQuotientMap proj ⁻¹' branch.{u} n) =
        {z : Total.{u} × I | z.1.1 = n} ∩ {z | z.2 ≠ 1} := by
      ext z
      rcases z with ⟨⟨j, b⟩, s⟩
      change cell j b s ∈ branch n ↔ j = n ∧ s ≠ 1
      by_cases hs : s = 1
      · subst s
        rw [cell_one]
        change False ↔ j = n ∧ (1 : I) ≠ 1
        exact ⟨False.elim, fun h => h.2 rfl⟩
      · rw [cell_ne_one j b s hs]
        change j = n ↔ j = n ∧ s ≠ 1
        exact ⟨fun h => ⟨h, hs⟩, And.left⟩
    rw [heq]
    exact ((isOpen_discrete ({n} : Set ℕ)).preimage
      (continuous_fst.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)
  · change IsOpen (∅ : Set Base.{u})
    exact isOpen_empty

lemma branch_repr {n : ℕ} {z : Cyl.{u}} (hz : z ∈ branch n) :
    ∃ b : Base.{u}, ∃ s : {t : I // t ≠ 1}, z = Sum.inl ((n, b), s) := by
  rcases z with ⟨⟨j, b⟩, s⟩ | b
  · have hj : j = n := hz
    subst j
    exact ⟨b, s, rfl⟩
  · exact False.elim hz

lemma nhd_support {s : Set Base.{u}} (hs : s ∈ 𝓝 (0 : Base.{u})) :
    ∃ K : Finset Coord.{u}, ∀ b : Base.{u}, (∀ i ∈ K, b i = 0) → b ∈ s := by
  rw [nhds_pi] at hs
  obtain ⟨K, t, ht, hsub⟩ := Filter.mem_pi'.mp hs
  refine ⟨K, fun b hb => hsub (Set.mem_pi.mpr ?_)⟩
  intro i hi
  rw [hb i hi]
  exact mem_of_mem_nhds (ht i)

noncomputable def small (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

lemma small_pos (m : ℕ) : 0 < small m := by
  unfold small
  positivity

lemma small_le_one (m : ℕ) : small m ≤ 1 := by
  unfold small
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])

lemma tendsto_small : Tendsto small atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

noncomputable def sample (m : ℕ) : I :=
  ⟨1 - small m, sub_nonneg.mpr (small_le_one m), by linarith [small_pos m]⟩

lemma sample_ne_one (m : ℕ) : sample m ≠ 1 := by
  intro h
  have hc := congrArg Subtype.val h
  change 1 - small m = (1 : ℝ) at hc
  linarith [small_pos m]

lemma tendsto_sample : Tendsto sample atTop (𝓝 (1 : I)) := by
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun m => 1 - small m) atTop (𝓝 (1 : ℝ))
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_small

lemma small_time (s : Set I) (hs : s ∈ 𝓝 (0 : I)) (m : ℕ) :
    ∃ t : I, t ∈ s ∧ 0 < (t : ℝ) ∧ (t : ℝ) ≤ small m := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp hs
  let r := min (ε / 2) (small m)
  have hr : 0 < r := lt_min (by positivity) (small_pos m)
  have hrs : r ≤ small m := min_le_right _ _
  let t : I := ⟨r, hr.le, hrs.trans (small_le_one m)⟩
  refine ⟨t, hb ?_, hr, hrs⟩
  change dist r (0 : ℝ) < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.le]
  exact (min_le_left _ _).trans_lt (by linarith)

noncomputable def homotopy : C(Test.{u} × I, Base.{u}) :=
  ⟨fun z i => q z.1.1 i + (z.2 : ℝ) * z.1.2 i, by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp
      (continuous_q.comp (continuous_fst.comp continuous_fst))).add
      ((continuous_subtype_val.comp continuous_snd).mul
        ((continuous_apply i).comp (continuous_snd.comp continuous_fst)))⟩

lemma near_branch (L : C(Test.{u} × I, Cyl.{u}))
    (hL : ∀ x, L (x, 0) = x.1) (n m : ℕ) :
    ∃ K : Finset Coord.{u}, ∃ t : I, 0 < (t : ℝ) ∧ (t : ℝ) ≤ small m ∧
      ∀ y : Base.{u}, (∀ i ∈ K, y i = 0) →
        L ((cell n 0 (sample m), y), t) ∈ branch n := by
  let c : Cyl.{u} := cell n 0 (sample m)
  have hc : c ∈ branch n := by
    dsimp [c]
    rw [cell_ne_one n 0 (sample m) (sample_ne_one m)]
    rfl
  let F : Base.{u} × I → Cyl.{u} := fun z => L ((c, z.1), z.2)
  have hF : Continuous F :=
    L.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have hF0 : F (0, 0) ∈ branch n := by
    change L ((c, 0), 0) ∈ branch n
    rw [hL]
    exact hc
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    (hF.continuousAt.preimage_mem_nhds ((open_branch n).mem_nhds hF0))
  obtain ⟨K, hK⟩ := nhd_support hU
  obtain ⟨t, ht, htp, hts⟩ := small_time V hV m
  exact ⟨K, t, htp, hts, fun y hy => hUV (a := (y, t)) ⟨hK y hy, ht⟩⟩

-- Each branch has its own uncountable block of coordinates. A neighborhood
-- chosen at each sample height uses only countably many coordinates in total.
lemma fresh_coord (K : ℕ → Finset Coord.{u}) (n : ℕ) :
    ∃ r : ULift.{u} ℝ, ∀ m, (n, r) ∉ K m := by
  let s : Set (ULift.{u} ℝ) := ⋃ m, Prod.snd '' (↑(K m) : Set Coord.{u})
  have hs : s.Countable := countable_iUnion
    (fun m => ((K m).finite_toSet.countable).image Prod.snd)
  have hne : s ≠ univ := fun h => not_countable_univ (h ▸ hs)
  have hex : ∃ r, r ∉ s := by
    by_contra! h
    exact hne (eq_univ_of_forall h)
  obtain ⟨r, hr⟩ := hex
  exact ⟨r, fun m hm => hr (mem_iUnion.mpr ⟨m, _, hm, rfl⟩)⟩

def forbiddenCell (k : ℕ → ULift.{u} ℝ) (a : ℕ → ℕ → I)
    (n m : ℕ) : Set (Total.{u} × I) :=
  {z | z.1.1 = n ∧ z.1.2 (n, k n) = (m : ℝ) ∧ z.2 = a n m}

-- The integer coordinate values make the chosen points locally finite within
-- each branch, even though their cylinder heights may approach the glued end.
lemma closed_forbiddenCells (k : ℕ → ULift.{u} ℝ) (a : ℕ → ℕ → I) :
    IsClosed (⋃ n, ⋃ m, forbiddenCell k a n m) := by
  have hproj : Continuous (fun z : Total.{u} × I => z.1.1) :=
    continuous_fst.comp continuous_fst
  have hcoord (n : ℕ) : Continuous (fun z : Total.{u} × I => z.1.2 (n, k n)) :=
    (continuous_apply _).comp (continuous_snd.comp continuous_fst)
  have hfinite (n : ℕ) : LocallyFinite (forbiddenCell k a n) := by
    intro z
    let r : ℝ := z.1.2 (n, k n) + 1
    let U : Set (Total.{u} × I) := {w | w.1.2 (n, k n) < r}
    have hU : U ∈ 𝓝 z := (isOpen_lt (hcoord n) continuous_const).mem_nhds (by
      change z.1.2 (n, k n) < z.1.2 (n, k n) + 1
      linarith)
    obtain ⟨M, hM⟩ := exists_nat_gt r
    refine ⟨U, hU, (finite_Iio M).subset ?_⟩
    rintro m ⟨w, hw⟩
    have huv : w.1.2 (n, k n) < r := by
      aesop
    have hval : w.1.2 (n, k n) = (m : ℝ) := by
      aesop (add simp [forbiddenCell])
    rw [hval] at huv
    exact_mod_cast huv.trans hM
  have hfinite' : LocallyFinite (fun n => ⋃ m, forbiddenCell k a n m) := by
    intro z
    let U := (fun w : Total.{u} × I => w.1.1) ⁻¹' {z.1.1}
    have hU : U ∈ 𝓝 z :=
      ((isOpen_discrete ({z.1.1} : Set ℕ)).preimage hproj).mem_nhds rfl
    refine ⟨U, hU, (finite_singleton z.1.1).subset ?_⟩
    rintro n ⟨w, hw⟩
    have hwu : w.1.1 = z.1.1 := by aesop
    have hwn : w.1.1 = n := by aesop (add simp [forbiddenCell, mem_iUnion])
    exact hwn.symm.trans hwu
  refine hfinite'.isClosed_iUnion (fun n => (hfinite n).isClosed_iUnion (fun m => ?_))
  exact (isClosed_singleton.preimage hproj).inter
    ((isClosed_singleton.preimage (hcoord n)).inter
      (isClosed_singleton.preimage continuous_snd))

def forbidden (k : ℕ → ULift.{u} ℝ) (a : ℕ → ℕ → I) : Set Cyl.{u} :=
  {z | match z with
    | Sum.inl ((n, b), s) => ∃ m : ℕ, b (n, k n) = (m : ℝ) ∧ s.val = a n m
    | Sum.inr _ => False}

lemma closed_forbidden (k : ℕ → ULift.{u} ℝ) (a : ℕ → ℕ → I)
    (ha : ∀ n m, a n m ≠ 1) : IsClosed (forbidden k a) := by
  apply isClosed_coinduced.mpr
  apply isClosed_sum_iff.mpr
  constructor
  · have heq : Sum.inl ⁻¹' (cylinderQuotientMap proj ⁻¹' forbidden k a) =
        ⋃ n, ⋃ m, forbiddenCell k a n m := by
      ext z
      rcases z with ⟨⟨j, b⟩, s⟩
      change cell j b s ∈ forbidden k a ↔ ((j, b), s) ∈ ⋃ n, ⋃ m, forbiddenCell k a n m
      simp only [mem_iUnion, forbiddenCell, mem_ofPred_eq]
      by_cases hs : s = 1
      · subst s
        simp only [cell_one, vertex]
        change False ↔ ∃ (n m : ℕ), j = n ∧ b (n, k n) = (m : ℝ) ∧ 1 = a n m
        exact ⟨False.elim, fun ⟨n, m, _, _, h⟩ => ha n m h.symm⟩
      · rw [cell_ne_one j b s hs]
        change (∃ m : ℕ, b (j, k j) = (m : ℝ) ∧ s = a j m) ↔
          ∃ (n m : ℕ), j = n ∧ b (n, k n) = (m : ℝ) ∧ s = a n m
        constructor
        · rintro ⟨m, hm⟩
          exact ⟨j, m, rfl, hm⟩
        · rintro ⟨n, m, rfl, hm⟩
          exact ⟨m, hm⟩
    rw [heq]
    exact closed_forbiddenCells k a
  · change IsClosed (∅ : Set Base.{u})
    exact isClosed_empty

theorem not_fibration : ¬ IsHurewiczFibration (q.{u}) := by
  classical
  intro hf
  let h : C(Test.{u}, Cyl.{u}) := ⟨Prod.fst, continuous_fst⟩
  have hh (x : Test.{u}) : q (h x) = homotopy (x, 0) := by
    funext i
    change q x.1 i = q x.1 i + (0 : ℝ) * x.2 i
    simp
  obtain ⟨L, hL, hq⟩ := hf.2 Test homotopy h hh
  have hL' (x : Test.{u}) : L (x, 0) = x.1 := hL x
  choose K t htp hts hnear using near_branch L hL'
  choose k hk using (fun n => fresh_coord (K n) n)
  let y (n m : ℕ) : Base.{u} := fun i =>
    if i = (n, k n) then (m : ℝ) / (t n m : ℝ) else 0
  have hy (n m : ℕ) : ∀ i ∈ K n m, y n m i = 0 := by
    intro i hi
    have hne : i ≠ (n, k n) := fun he => hk n m (he ▸ hi)
    simp [y, hne]
  let w (n m : ℕ) : Test.{u} × I := ((cell n 0 (sample m), y n m), t n m)
  have hw (n m : ℕ) : L (w n m) ∈ branch n := hnear n m _ (hy n m)
  choose b a ha using (fun n m => branch_repr (hw n m))
  have hb (n m : ℕ) : b n m (n, k n) = (m : ℝ) := by
    have hcoord := congrFun (hq (w n m).1 (w n m).2) (n, k n)
    change q (L (w n m)) (n, k n) =
      q (cell n 0 (sample m)) (n, k n) + (t n m : ℝ) * y n m (n, k n) at hcoord
    rw [ha n m, cell_ne_one n 0 (sample m) (sample_ne_one m)] at hcoord
    change b n m (n, k n) = 0 + (t n m : ℝ) * y n m (n, k n) at hcoord
    simpa [y, mul_div_cancel₀, ne_of_gt (htp n m), mul_comm] using hcoord
  let F := forbidden k (fun n m => (a n m).val)
  have hFc : IsClosed F := closed_forbidden k _ (fun n m => (a n m).property)
  have hFw (n m : ℕ) : L (w n m) ∈ F := by
    change L (w n m) ∈ forbidden k _
    rw [ha n m]
    exact ⟨m, hb n m, rfl⟩
  -- Every basic product neighborhood at the glued point leaves some
  -- branch coordinate unrestricted. On that branch, take a late enough sample.
  let x₀ : Test.{u} := (vertex 0, 0)
  have hx₀ : L (x₀, 0) ∈ Fᶜ := by
    rw [hL']
    exact fun h => h
  obtain ⟨W, hW, D, hD, hWD⟩ := mem_nhds_prod_iff.mp
    (L.continuous.continuousAt.preimage_mem_nhds (hFc.isOpen_compl.mem_nhds hx₀))
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨J, hJ⟩ := nhd_support hV
  obtain ⟨n, hn⟩ := exists_nat_gt ((J.image Prod.fst).sup id : ℕ)
  have hnk : (n, k n) ∉ J := by
    intro hj
    exact (not_le_of_gt hn) (Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.fst hj))
  have hyV (m : ℕ) : y n m ∈ V := by
    apply hJ
    intro i hi
    have hne : i ≠ (n, k n) := fun he => hnk (he ▸ hi)
    simp [y, hne]
  have hcU : ∀ᶠ m in atTop, cell n (0 : Base.{u}) (sample m) ∈ U := by
    have hlim := (continuous_cell n (0 : Base.{u})).continuousAt.tendsto.comp tendsto_sample
    rw [cell_one] at hlim
    exact hlim hU
  have htime : Tendsto (t n) atTop (𝓝 (0 : I)) := by
    apply tendsto_subtype_rng.mpr
    exact squeeze_zero (fun m => (htp n m).le) (hts n) tendsto_small
  obtain ⟨m, hmU, hmD⟩ := (hcU.and (htime hD)).exists
  have hgood : L (w n m) ∈ Fᶜ := hWD ⟨hUV ⟨hmU, hyV m⟩, hmD⟩
  exact hgood (hFw n m)

end OMAMappingCylinder

theorem OMA.disproof : ¬ (@OMA.S_mo_49533.claim) := by
  intro h
  exact OMAMappingCylinder.not_fibration
    (h _ _ OMAMappingCylinder.proj OMAMappingCylinder.proj_fibration)
