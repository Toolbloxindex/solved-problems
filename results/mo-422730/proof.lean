import OMAStatements.S_mo_422730

namespace OMA
open Filter Topology
open OMA.S_mo_422730

abbrev JC (n : ℕ) := Fin n → ℂ

noncomputable def jErase {n : ℕ} (i : Fin n) : JC n →L[ℂ] JC n :=
  ContinuousLinearMap.pi fun j => if j = i then 0 else ContinuousLinearMap.proj j

lemma jErase_apply {n : ℕ} (i j : Fin n) (x : JC n) :
    jErase i x j = if j = i then 0 else x j := by
  simp only [jErase, ContinuousLinearMap.pi_apply]
  split <;> rfl

lemma jErase_norm {n : ℕ} (i : Fin n) : ‖jErase i‖ ≤ 1 := by
  refine (jErase i).opNorm_le_bound zero_le_one ?_
  intro x
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  rw [jErase_apply]
  split
  · simp
  · exact norm_le_pi_norm x j

def jBasis {n : ℕ} (i : Fin n) : JC n := fun j => if j = i then 1 else 0

lemma jBasis_norm {n : ℕ} (i : Fin n) : ‖jBasis i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro j
  by_cases h : j = i
  · subst j
    simp [jBasis]
  · simp [jBasis, h]

-- Replace one slot at a time in each homogeneous term of the power series.
noncomputable def jDivTerm {n m : ℕ} (i : Fin n) (s : Fin (m + 1))
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin (m + 1) => JC n) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin m => JC n) ℂ :=
  ((p.curryMid s) (jBasis i)).compContinuousLinearMap
    (fun j => if s.succAbove j < s then ContinuousLinearMap.id ℂ (JC n) else jErase i)

lemma jDivTerm_norm {n m : ℕ} (i : Fin n) (s : Fin (m + 1))
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin (m + 1) => JC n) ℂ) :
    ‖jDivTerm i s p‖ ≤ ‖p‖ := by
  unfold jDivTerm
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  calc
    ‖(p.curryMid s) (jBasis i)‖ *
        (∏ j : Fin m, ‖if s.succAbove j < s then ContinuousLinearMap.id ℂ (JC n) else jErase i‖)
      ≤ ‖(p.curryMid s) (jBasis i)‖ := by
        apply mul_le_of_le_one_right (norm_nonneg _)
        apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
        intro j _
        split
        · exact ContinuousLinearMap.norm_id_le
        · exact jErase_norm i
    _ ≤ ‖p.curryMid s‖ * ‖jBasis i‖ :=
      (p.curryMid s).le_opNorm _
    _ ≤ ‖p‖ := by
      rw [ContinuousMultilinearMap.norm_curryMid]
      exact mul_le_of_le_one_right (norm_nonneg _) (jBasis_norm i)

lemma jDivTerm_eval {n m : ℕ} (i : Fin n) (s : Fin (m + 1))
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin (m + 1) => JC n) ℂ) (x : JC n) :
    x i * jDivTerm i s p (fun _ => x) =
      p (fun j => if j.val < s.val + 1 then x else jErase i x) -
      p (fun j => if j.val < s.val then x else jErase i x) := by
  let v : Fin (m + 1) → JC n := fun j => if j.val < s.val then x else jErase i x
  have hins (w : JC n) :
      s.insertNth w (fun j => v (s.succAbove j)) = Function.update v s w := by
    funext j
    by_cases hj : j = s
    · subst j
      simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp [Fin.succAbove_ne]
  have hv : (fun j : Fin (m + 1) => if j.val < s.val + 1 then x else jErase i x) =
      Function.update v s x := by
    funext j
    by_cases hj : j = s
    · subst j
      simp
    · have hne : j.val ≠ s.val := fun h => hj (Fin.ext h)
      have he : j.val < s.val + 1 ↔ j.val < s.val := by omega
      simp [v, Function.update_of_ne hj, he]
  have hx : jErase i x + x i • jBasis i = x := by
    funext j
    by_cases h : j = i
    · subst j
      simp [jErase_apply, jBasis]
    · simp [jErase_apply, h, jBasis]
  have hbase : Function.update v s (jErase i x) = v := by
    simp [v]
  have hargs : (fun j : Fin m =>
      (if s.succAbove j < s then ContinuousLinearMap.id ℂ (JC n) else jErase i) x) =
      fun j => v (s.succAbove j) := by
    funext j
    change (if (s.succAbove j).val < s.val then ContinuousLinearMap.id ℂ (JC n) else jErase i) x =
      if (s.succAbove j).val < s.val then _ else _
    split <;> rfl
  simp only [jDivTerm, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    hargs, ContinuousMultilinearMap.curryMid_apply, hins]
  change x i * p (Function.update v s (jBasis i)) = _ - p v
  have hh : Function.update v s x = Function.update v s (jErase i x + x i • jBasis i) :=
    congrArg (Function.update v s) hx.symm
  rw [hv, hh, ContinuousMultilinearMap.map_update_add,
    ContinuousMultilinearMap.map_update_smul, hbase]
  ring

noncomputable def jDivSeries {n : ℕ} (i : Fin n) (p : FormalMultilinearSeries ℂ (JC n) ℂ) :
    FormalMultilinearSeries ℂ (JC n) ℂ :=
  fun m => ∑ s : Fin (m + 1), jDivTerm i s (p (m + 1))

lemma jDivSeries_eval {n : ℕ} (i : Fin n) (p : FormalMultilinearSeries ℂ (JC n) ℂ)
    (m : ℕ) (x : JC n) :
    x i * jDivSeries i p m (fun _ => x) =
      p (m + 1) (fun _ => x) - p (m + 1) (fun _ => jErase i x) := by
  let F : ℕ → ℂ := fun k =>
    p (m + 1) (fun j => if j.val < k then x else jErase i x)
  simp only [jDivSeries, sum_apply, Finset.mul_sum, jDivTerm_eval]
  change (∑ s : Fin (m + 1), (F (s.val + 1) - F s.val)) = _
  rw [Finset.sum_fin_eq_sum_range]
  trans F (m + 1) - F 0
  · rw [← Finset.sum_range_sub]
    apply Finset.sum_congr rfl
    intro k hk
    simp [Finset.mem_range.mp hk]
  · have hm (j : Fin (m + 1)) : j.val < m + 1 := j.isLt
    simp only [F, hm, if_true, Nat.not_lt_zero, if_false]

lemma jDivSeries_pos {n : ℕ} (i : Fin n) (p : FormalMultilinearSeries ℂ (JC n) ℂ)
    (hp : 0 < p.radius) : 0 < (jDivSeries i p).radius := by
  obtain ⟨r, hr, hpr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨C, hC, hbound⟩ := p.norm_mul_pow_le_of_lt_radius hpr
  have H := (jDivSeries i p).le_radius_of_bound (C / (r : ℝ)) (r := r / 2)
  apply (show 0 < ((r / 2 : NNReal) : ENNReal) by exact_mod_cast (div_pos (by exact_mod_cast hr : 0 < r) (by norm_num : (0 : NNReal) < 2))).trans_le
  apply H
  intro m
  have hn : ‖jDivSeries i p m‖ ≤ (m + 1 : ℝ) * ‖p (m + 1)‖ := by
    unfold jDivSeries
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _s : Fin (m + 1), ‖p (m + 1)‖ :=
        Finset.sum_le_sum fun s _ => jDivTerm_norm i s _
      _ = _ := by simp
  have ht : (m + 1 : ℝ) ≤ (2 : ℝ) ^ m := by
    clear hn
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [show 0 ≤ (m : ℝ) by positivity]
  rw [NNReal.coe_div, NNReal.coe_ofNat]
  calc
    ‖jDivSeries i p m‖ * ((r : ℝ) / 2) ^ m
      ≤ ((2 : ℝ) ^ m * ‖p (m + 1)‖) * ((r : ℝ) / 2) ^ m := by
        exact mul_le_mul_of_nonneg_right (hn.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (by positivity)
    _ = ‖p (m + 1)‖ * (r : ℝ) ^ m := by
      rw [div_pow]
      field_simp
    _ ≤ C / (r : ℝ) := by
      apply (le_div_iff₀ hr').mpr
      rw [mul_assoc, ← pow_succ]
      exact hbound (m + 1)

lemma jAnalyticDiv {n : ℕ} (i : Fin n) {f : JC n → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ g : JC n → ℂ, AnalyticAt ℂ g 0 ∧
      (fun x => f x - f (jErase i x)) =ᶠ[𝓝 0] fun x => x i * g x := by
  obtain ⟨p, hp⟩ := hf
  let q := jDivSeries i p
  have hq := (q.hasFPowerSeriesOnBall (jDivSeries_pos i p hp.radius_pos)).hasFPowerSeriesAt
  refine ⟨q.sum, hq.analyticAt, ?_⟩
  have ht : Tendsto (jErase i) (𝓝 0) (𝓝 0) := by
    simpa using (jErase i).continuous.tendsto 0
  filter_upwards [hp.eventually_hasSum, ht.eventually hp.eventually_hasSum,
    hq.eventually_hasSum] with x hx hy hz
  simp only [zero_add] at hx hy hz
  have hd := hx.sub hy
  have hd' : HasSum (fun m => p (m + 1) (fun _ => x) -
      p (m + 1) (fun _ => jErase i x)) (f x - f (jErase i x)) := by
    apply (hasSum_nat_add_iff (f := fun b => p b (fun _ => x) - p b (fun _ => jErase i x)) 1).mpr
    convert hd using 1
    have hzero : p 0 (fun _ => x) = p 0 (fun _ => jErase i x) := by congr 1; funext j; exact j.elim0
    simp [hzero]
  simp_rw [← jDivSeries_eval i p] at hd'
  exact hd'.unique (hz.mul_left (x i))


noncomputable def jMk {n : ℕ} (f : JC n → ℂ) (hf : AnalyticAt ℂ f 0) : analyticGerms n :=
  ⟨Germ.coeRingHom (𝓝 (0 : JC n)) f, Subring.mem_map.mpr ⟨f, hf, rfl⟩⟩

lemma jRepr {n : ℕ} (a : analyticGerms n) : ∃ f hf, jMk f hf = a := by
  obtain ⟨f, hf, he⟩ := Subring.mem_map.mp a.property
  exact ⟨f, hf, Subtype.ext he⟩

lemma jMk_eq {n : ℕ} {f g : JC n → ℂ} {hf hg} :
    jMk f hf = jMk g hg ↔ f =ᶠ[𝓝 0] g := by
  rw [← Germ.coe_eq]
  exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩

noncomputable def jCoord {n : ℕ} (i : Fin n) : analyticGerms n :=
  jMk (fun x => x i) ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt 0)

noncomputable def jConst {n : ℕ} : ℂ →+* analyticGerms n :=
  ((Germ.coeRingHom (𝓝 (0 : JC n))).comp (Pi.constRingHom (JC n) ℂ)).codRestrict
    (analyticGerms n) (fun c => Subring.mem_map.mpr ⟨fun _ => c, analyticAt_const, rfl⟩)

lemma jMk_zero {n : ℕ} : jMk (fun _ : JC n => (0 : ℂ)) analyticAt_const = 0 := rfl

instance jGermNontrivial {n : ℕ} : Nontrivial (analyticGerms n) :=
  ⟨⟨0, 1, fun h => zero_ne_one ((jMk_eq.mp
    (show jMk (fun _ : JC n => (0 : ℂ)) analyticAt_const =
      jMk (fun _ => (1 : ℂ)) analyticAt_const from h)).eq_of_nhds)⟩⟩

lemma jGerm_noZeroDivisors {n : ℕ} (a b : analyticGerms n) (h : a * b = 0) :
    a = 0 ∨ b = 0 := by
  obtain ⟨f, hf, rfl⟩ := jRepr a
  obtain ⟨g, hg, rfl⟩ := jRepr b
  change jMk (f * g) (hf.mul hg) = jMk (fun _ => 0) analyticAt_const at h
  have he := jMk_eq.mp h
  have hball : ∀ᶠ z in 𝓝 (0 : JC n), AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧ f z * g z = 0 :=
    hf.eventually_analyticAt.and (hg.eventually_analyticAt.and he)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hball
  by_cases hz : ∀ z ∈ Metric.ball (0 : JC n) r, f z = 0
  · left
    rw [← jMk_zero]
    exact jMk_eq.mpr (Metric.eventually_nhds_iff_ball.mpr ⟨r, hr, hz⟩)
  · push Not at hz
    obtain ⟨z, hz, hne⟩ := hz
    have han : AnalyticOnNhd ℂ g (Metric.ball (0 : JC n) r) := fun w hw => (hball w hw).2.1
    have hne' : ∀ᶠ w in 𝓝 z, f w ≠ 0 := by
      exact ((hball z hz).1.continuousAt.eventually_ne hne)
    have hgz : g =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz, hne'] with w hw hn
      rcases mul_eq_zero.mp (hball w hw).2.2 with hh | hh
      · exact (hn hh).elim
      · exact hh
    have hgb := han.eqOn_of_preconnected_of_eventuallyEq
      (fun _ _ => analyticAt_const) (convex_ball (0 : JC n) r).isPreconnected hz hgz
    right
    rw [← jMk_zero]
    exact jMk_eq.mpr (Metric.eventually_nhds_iff_ball.mpr ⟨r, hr, hgb⟩)

instance jGermNoZeroDivisors {n : ℕ} : NoZeroDivisors (analyticGerms n) :=
  ⟨jGerm_noZeroDivisors _ _⟩

instance jGermDomain {n : ℕ} : IsDomain (analyticGerms n) :=
  NoZeroDivisors.to_isDomain _

lemma jTendsto {n m : ℕ} (L : JC n →L[ℂ] JC m) :
    Tendsto L (𝓝 0) (𝓝 0) := by
  simpa using L.continuous.tendsto 0

noncomputable def jGermComp {n m : ℕ} (L : JC n →L[ℂ] JC m) :
    Germ (𝓝 (0 : JC m)) ℂ →+* Germ (𝓝 (0 : JC n)) ℂ where
  toFun g := g.compTendsto L (jTendsto L)
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by induction a using Germ.inductionOn; induction b using Germ.inductionOn; rfl
  map_mul' a b := by induction a using Germ.inductionOn; induction b using Germ.inductionOn; rfl

noncomputable def jRestrict {n m : ℕ} (L : JC n →L[ℂ] JC m) :
    analyticGerms m →+* analyticGerms n :=
  ((jGermComp L).comp (analyticGerms m).subtype).codRestrict (analyticGerms n) (by
    intro a
    obtain ⟨f, hf, rfl⟩ := jRepr a
    have hc : AnalyticAt ℂ (f ∘ L) 0 :=
      (show AnalyticAt ℂ f (L 0) by simpa using hf).comp (L.analyticAt 0)
    exact (jMk (f ∘ L) hc).property)

lemma jRestrict_const {n m : ℕ} (L : JC n →L[ℂ] JC m) (c : ℂ) :
    jRestrict L (jConst c) = jConst c := rfl

noncomputable def jR {n : ℕ} (i : Fin n) : analyticGerms n →+* analyticGerms n :=
  jRestrict (jErase i)

lemma jR_coord {n : ℕ} (i j : Fin n) :
    jR i (jCoord j) = if j = i then 0 else jCoord j := by
  classical
  by_cases h : j = i
  · rw [if_pos h, ← jMk_zero]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun x => by simp [jErase_apply, h]
  · rw [if_neg h]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun x => by simp [jErase_apply, h]

lemma jR_idem {n : ℕ} (i : Fin n) (a : analyticGerms n) :
    jR i (jR i a) = jR i a := by
  obtain ⟨f, hf, rfl⟩ := jRepr a
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro x
  change f (jErase i (jErase i x)) = f (jErase i x)
  congr 1
  funext j
  by_cases h : j = i <;> simp [jErase_apply, h]

lemma jR_diff {n : ℕ} (i : Fin n) (a : analyticGerms n) :
    jCoord i ∣ a - jR i a := by
  obtain ⟨f, hf, rfl⟩ := jRepr a
  obtain ⟨g, hg, he⟩ := jAnalyticDiv i hf
  refine ⟨jMk g hg, Subtype.ext (Germ.coe_eq.mpr ?_)⟩
  exact he

lemma jR_ker {n : ℕ} (i : Fin n) (a : analyticGerms n) :
    jR i a = 0 ↔ jCoord i ∣ a := by
  constructor
  · intro h
    simpa [h] using jR_diff i a
  · rintro ⟨c, rfl⟩
    rw [map_mul, jR_coord, if_pos rfl, zero_mul]

lemma jCoord_ne {n : ℕ} (i : Fin n) : jCoord i ≠ 0 := by
  intro h
  have he : (fun x : JC n => x i) =ᶠ[𝓝 0] fun _ => 0 :=
    jMk_eq.mp (h.trans jMk_zero.symm)
  let L : ℂ →L[ℂ] JC n := (ContinuousLinearMap.id ℂ ℂ).smulRight (jBasis i)
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by
    simpa using L.continuous.tendsto 0
  have he' : (fun z : ℂ => z) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ht.eventually he] with z hz
    change (L z) i = 0 at hz
    simpa [L, jBasis] using hz
  have hd := (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq he'.symm
  exact one_ne_zero (hd.unique (hasDerivAt_const 0 (0 : ℂ)))

lemma jCoord_prime {n : ℕ} (i : Fin n) : Prime (jCoord i) := by
  refine ⟨jCoord_ne i, ?_, ?_⟩
  · intro hu
    have h := hu.map (jR i)
    rw [jR_coord, if_pos rfl] at h
    exact not_isUnit_zero h
  · intro a b hab
    have he := (jR_ker i (a*b)).mpr hab
    rw [map_mul] at he
    rcases mul_eq_zero.mp he with h | h
    · exact Or.inl ((jR_ker i a).mp h)
    · exact Or.inr ((jR_ker i b).mp h)

lemma jCoord_ndvd {n : ℕ} {i j : Fin n} (h : j ≠ i) : ¬ jCoord i ∣ jCoord j := by
  intro hd
  have he := (jR_ker i _).mpr hd
  rw [jR_coord, if_neg h] at he
  exact jCoord_ne j he


lemma jRPair_ker {n : ℕ} (i j : Fin n) (b : analyticGerms n) :
    jR i (jR j b) = 0 ↔ b ∈ Ideal.span {jCoord i, jCoord j} := by
  constructor
  · intro hb
    obtain ⟨u, hu⟩ := jR_diff j b
    obtain ⟨v, hv⟩ := jR_diff i (jR j b)
    rw [hb, sub_zero] at hv
    exact Ideal.mem_span_pair.mpr ⟨v, u, by linear_combination -hu - hv⟩
  · intro hb
    have hi : jR i (jR j (jCoord i)) = 0 := by
      by_cases h : i = j <;> simp [jR_coord, h]
    have hj : jR i (jR j (jCoord j)) = 0 := by simp [jR_coord]
    obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hb
    simp only [map_add, map_mul, hi, hj, mul_zero, add_zero]

lemma jRPair_prime {n : ℕ} (i j : Fin n) :
    (Ideal.span {jCoord i, jCoord j} : Ideal (analyticGerms n)).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro h
    have hm : (1 : analyticGerms n) ∈ Ideal.span {jCoord i, jCoord j} := by simp [h]
    have hz := (jRPair_ker i j 1).mpr hm
    simp at hz
  · intro u v huv
    have hz := (jRPair_ker i j (u*v)).mpr huv
    simp only [map_mul] at hz
    exact (mul_eq_zero.mp hz).imp ((jRPair_ker i j u).mp) ((jRPair_ker i j v).mp)

def jx : Fin 3 := 0
def jy : Fin 3 := 1
def jt : Fin 3 := 2

lemma jxy : jx ≠ jy := by decide
lemma jxt : jx ≠ jt := by decide
lemma jyt : jy ≠ jt := by decide

noncomputable def jLine (i : Fin 3) : ℂ →L[ℂ] JC 3 :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (jBasis i)

lemma jAxis_apply (u : JC 3) :
    jErase jy (jErase jx u) = jLine jt (u jt) := by
  funext j
  fin_cases j <;> simp [jLine, jBasis, jErase_apply, jx, jy, jt]

-- Every nonzero restriction to the last coordinate axis is a power times a unit.
lemma jAxisFactor (b : analyticGerms 3)
    (hb : b ∉ Ideal.span {jCoord jx, jCoord jy}) :
    ∃ m : ℕ, ∃ c : analyticGerms 3,
      jCoord jt ^ m - c*b ∈ Ideal.span {jCoord jx, jCoord jy} := by
  have hb₀ : jR jx (jR jy b) ≠ 0 := fun h => hb ((jRPair_ker jx jy b).mp h)
  have hdiff : b - jR jx (jR jy b) ∈ Ideal.span {jCoord jx, jCoord jy} := by
    obtain ⟨u, hu⟩ := jR_diff jy b
    obtain ⟨v, hv⟩ := jR_diff jx (jR jy b)
    exact Ideal.mem_span_pair.mpr ⟨v, u, by linear_combination -hu - hv⟩
  obtain ⟨f, hf, rfl⟩ := jRepr b
  let F : ℂ → ℂ := f ∘ jLine jt
  have hF : AnalyticAt ℂ F 0 :=
    (show AnalyticAt ℂ f (jLine jt 0) by simpa using hf).comp ((jLine jt).analyticAt 0)
  obtain ⟨p, hp⟩ := hF
  let L : JC 3 →L[ℂ] ℂ := ContinuousLinearMap.proj jt
  have hL : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  have hp0 : p ≠ 0 := by
    intro he
    have hzero : F =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hp.eventually_hasSum] with z hz
      have hh : HasSum (fun _ : ℕ => (0 : ℂ)) (F z) := by simpa [he] using hz
      exact hh.unique hasSum_zero
    apply hb₀
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [hL.eventually hzero] with z hz
    change f (jErase jy (jErase jx z)) = 0
    rw [jAxis_apply]
    exact hz
  let g : ℂ → ℂ := (Function.swap dslope 0)^[p.order] F
  have hg : AnalyticAt ℂ g 0 :=
    (hp.has_fpower_series_iterate_dslope_fslope p.order).analyticAt
  have hg0 : g 0 ≠ 0 := hp.iterate_dslope_fslope_ne_zero hp0
  have hunit : AnalyticAt ℂ (fun u : JC 3 => (g (u jt))⁻¹) 0 :=
    (show AnalyticAt ℂ (g⁻¹) (L 0) by simpa using hg.inv hg0).comp (L.analyticAt 0)
  let c := jMk _ hunit
  have hc : c * jR jx (jR jy (jMk f hf)) = jCoord jt ^ p.order := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [hL.eventually (hg.continuousAt.eventually_ne hg0)] with u hu
    change g (u jt) ≠ 0 at hu
    change (g (u jt))⁻¹ * f (jErase jy (jErase jx u)) = u jt ^ p.order
    rw [jAxis_apply]
    have hh := hp.eq_pow_order_mul_iterate_dslope (u jt)
    change F (u jt) = (u jt - 0) ^ p.order • g (u jt) at hh
    change (g (u jt))⁻¹ * F (u jt) = _
    rw [hh, sub_zero, smul_eq_mul, ← mul_assoc, mul_comm ((g (u jt))⁻¹),
      mul_assoc, inv_mul_cancel₀ hu, mul_one]
  refine ⟨p.order, c, ?_⟩
  have hm := (Ideal.span {jCoord jx, jCoord jy}).mul_mem_left c hdiff
  convert (Ideal.span {jCoord jx, jCoord jy}).neg_mem hm using 1
  linear_combination -hc


section
variable {R : Type*} [CommRing R]

lemma jPrimePowCancel [IsDomain R] {y c u : R} (hy : Prime y) (hc : ¬ y ∣ c) (n : ℕ)
    (h : y ^ n ∣ c * u) : y ^ n ∣ u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have hd : y ∣ c * u :=
      (show y ∣ y ^ (n + 1) from ⟨y ^ n, by rw [pow_succ, mul_comm]⟩).trans h
    obtain ⟨v, rfl⟩ := (hy.dvd_mul.mp hd).resolve_left hc
    obtain ⟨d, hd⟩ := h
    have hh : c * v = y ^ n * d := by
      apply mul_left_cancel₀ hy.ne_zero
      rw [pow_succ] at hd
      linear_combination hd
    obtain ⟨w, hw⟩ := ih ⟨d, hh⟩
    exact ⟨w, by rw [hw, pow_succ]; ring⟩

lemma jSyz [IsDomain R] {x y a u v w : R} (hy : Prime y) (hx : ¬ y ∣ x)
    (h : (x^4 + a*x*y^3)*u + x^2*y^2*v + y^4*w = 0) :
    ∃ r s, u = y^2*r ∧ v = -x^2*r + y^2*s ∧ w = -a*x*y*r - x^2*s := by
  have hn : ¬ y ∣ x^4 + a*x*y^3 := by
    intro hd
    apply hx
    apply hy.dvd_of_dvd_pow (n := 4)
    have hm : y ∣ a*x*y^3 := ⟨a*x*y^2, by ring⟩
    convert dvd_sub hd hm using 1
    ring
  have hu : y^2 ∣ (x^4 + a*x*y^3)*u := by
    refine ⟨-(x^2*v + y^2*w), ?_⟩
    linear_combination h
  obtain ⟨r, hr⟩ := jPrimePowCancel hy hn 2 hu
  rw [hr] at h
  have he : x^2*(v + x^2*r) + y^2*(a*x*y*r + w) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hy.ne_zero)
    linear_combination h
  have hd : y^2 ∣ x^2*(v+x^2*r) := by
    refine ⟨-(a*x*y*r+w), ?_⟩
    linear_combination he
  obtain ⟨s, hs⟩ := jPrimePowCancel hy (fun hd => hx (hy.dvd_of_dvd_pow hd)) 2 hd
  refine ⟨r, s, hr, ?_, ?_⟩
  · linear_combination hs
  · apply mul_left_cancel₀ (pow_ne_zero 2 hy.ne_zero)
    linear_combination he - x^2*hs

def jIdeal (x y t a : R) : Ideal R :=
  Ideal.span {x^4 + a*x*y^3, x^2*y^2 + t*y^3, y^4}

lemma jIdeal_mem {x y t a z : R} :
    z ∈ jIdeal x y t a ↔
      ∃ u v w, z = (x^4+a*x*y^3)*u + (x^2*y^2+t*y^3)*v + y^4*w := by
  unfold jIdeal
  rw [Ideal.mem_span_insert]
  constructor
  · rintro ⟨u, z₀, hz₀, rfl⟩
    obtain ⟨v, w, hw⟩ := Ideal.mem_span_pair.mp hz₀
    exact ⟨u, v, w, by rw [← hw]; ring⟩
  · rintro ⟨u, v, w, rfl⟩
    refine ⟨u, v*(x^2*y^2+t*y^3)+w*y^4, Ideal.mem_span_pair.mpr ⟨v,w,rfl⟩, ?_⟩
    ring

lemma jIdeal_regular [IsDomain R] {x y t a : R} (ht : t ≠ 0) (hy : Prime y) (hx : ¬ y ∣ x)
    (e : R →+* R) (ex : e x = x) (ey : e y = y) (ea : e a = a) (et : e t = 0)
    (ee : ∀ z, e (e z) = e z) (ek : ∀ z, e z = 0 → t ∣ z) {z : R} (hz : t*z ∈ jIdeal x y t a) :
    z ∈ jIdeal x y t a := by
  let A := x^4 + a*x*y^3
  let B := x^2*y^2 + t*y^3
  let C := y^4
  obtain ⟨u,v,w,hh⟩ := jIdeal_mem.mp hz
  have hh' : A*e u + x^2*y^2*e v + C*e w = 0 := by
    simpa [map_mul, map_add, map_pow, ex, ey, ea, et, A, C] using (congrArg e hh).symm
  obtain ⟨r₀,s₀,hru,hsv,hrsw⟩ := jSyz hy hx hh'
  -- Lift the syzygy modulo t to one on the three Jacobian generators.
  let r := e r₀
  let s := e s₀
  let u' := y^2*r
  let v' := -(x^2-t*y)*r + y^2*s
  let w' := -(a*x*y+t^2)*r-(x^2+t*y)*s
  have hru' := congrArg e hru
  have hsv' := congrArg e hsv
  have hrsw' := congrArg e hrsw
  simp only [ee, map_mul, map_pow, map_add, map_sub, map_neg, ex, ey, ea] at hru' hsv' hrsw'
  have hu : e (u-u') = 0 := by
    simp [u', r, ey, ee, hru']
  have hv : e (v-v') = 0 := by
    simp [v', r, s, ex, ey, et, ee, hsv', neg_mul]
  have hw : e (w-w') = 0 := by
    simp [w', r, s, ea, ex, ey, et, ee, hrsw', neg_mul]
  obtain ⟨U,hU⟩ := ek _ hu
  obtain ⟨V,hV⟩ := ek _ hv
  obtain ⟨W,hW⟩ := ek _ hw
  have hsyz : A*u' + B*v' + C*w' = 0 := by
    dsimp [A, B, C, u', v', w']
    ring
  have hz' : z = A*U + B*V + C*W := by
    apply mul_left_cancel₀ ht
    calc
      t*z = A*u + B*v + C*w := hh
      _ = A*(u-u') + B*(v-v') + C*(w-w') := by linear_combination hsyz
      _ = t*(A*U + B*V + C*W) := by rw [hU,hV,hW]; ring
  exact jIdeal_mem.mpr ⟨U,V,W,hz'⟩

lemma jPrimary_of_regular {I : Ideal R} {t : R}
    (hI : I ≠ ⊤) (hreg : ∀ z, t*z ∈ I → z ∈ I)
    (hfac : ∀ b ∉ I.radical, ∃ m : ℕ, ∃ c : R, t^m - c*b ∈ I.radical) :
    I.IsPrimary := by
  refine Ideal.isPrimary_iff.mpr ⟨hI, ?_⟩
  intro a b hab
  by_cases hb : b ∈ I.radical
  · exact Or.inr hb
  · left
    obtain ⟨m,c,n,hn⟩ := hfac b hb
    let q := Ideal.Quotient.mk I
    have hzero : q a * q b = 0 := by
      rw [← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hab
    have hpow : q (t^m) * q a = q (t^m-c*b) * q a := by
      rw [map_sub, map_mul, sub_mul, mul_assoc, mul_comm (q b) (q a), hzero, mul_zero, sub_zero]
    have hi (k : ℕ) : q (t^m)^k * q a = q (t^m-c*b)^k * q a := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_assoc, hpow, ← mul_assoc, mul_comm (q (t^m)^k),
          mul_assoc, ih, ← mul_assoc, mul_comm (q (t^m-c*b)), pow_succ, mul_assoc]
    have he := hi n
    rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hn, zero_mul] at he
    rw [← pow_mul, ← map_mul] at he
    have ht : t^(m*n)*a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp he
    generalize m*n = k at ht
    induction k with
    | zero => simpa using ht
    | succ k ih =>
      apply ih
      apply hreg
      simpa [pow_succ', mul_assoc] using ht

end

open MvPolynomial

noncomputable def jPoly : MvPolynomial (Fin 3) ℂ :=
  C 12 * X jx ^ 5 + C 20 * (X jx ^ 2 * X jy ^ 3) + C 15 * (X jy ^ 4 * X jt)

lemma jPoly_homogeneous : jPoly.IsHomogeneous 5 := by
  have hx := isHomogeneous_X ℂ jx
  have hy := isHomogeneous_X ℂ jy
  have ht := isHomogeneous_X ℂ jt
  exact (((hx.pow 5).C_mul 12).add (((hx.pow 2).mul (hy.pow 3)).C_mul 20)).add
    (((hy.pow 4).mul ht).C_mul 15)

lemma jGrad_x : pderiv jx jPoly = 60 * X jx ^ 4 + 40 * X jx * X jy ^ 3 := by
  simp [jPoly, pderiv_X, jxy.symm, jxt.symm]
  simp only [map_ofNat] <;> ring

lemma jGrad_y : pderiv jy jPoly = 60 * (X jx ^ 2 * X jy ^ 2 + X jt * X jy ^ 3) := by
  simp [jPoly, pderiv_X, jxy, jyt.symm]
  simp only [map_ofNat] <;> ring

lemma jGrad_t : pderiv jt jPoly = 15 * X jy ^ 4 := by
  simp [jPoly, pderiv_X, jxt, jyt]
  simp only [map_ofNat] <;> ring

lemma jPoly_ne : jPoly ≠ 0 := by
  intro h
  have hn := jGrad_t
  rw [h, map_zero] at hn
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 4 (X_ne_zero jy))) hn.symm

lemma jPolynomialGerm_X {n : ℕ} (i : Fin n) :
    polynomialGerm n (X i) = jCoord i := by
  simp [polynomialGerm, jCoord, jMk]

noncomputable abbrev jX := jCoord jx
noncomputable abbrev jY := jCoord jy
noncomputable abbrev jT := jCoord jt
noncomputable abbrev ja : analyticGerms 3 := jConst (2/3)
noncomputable abbrev jA := jX^4 + ja*jX*jY^3
noncomputable abbrev jB := jX^2*jY^2 + jT*jY^3
noncomputable abbrev jC := jY^4
noncomputable abbrev jFull := jIdeal jX jY jT ja
noncomputable abbrev jTrans : Ideal (analyticGerms 3) := Ideal.span {jX, jY}

lemma jCoeff : (3 : analyticGerms 3) * ja = 2 := by
  calc
    (3 : analyticGerms 3) * ja = jConst ((3 : ℂ) * (2/3)) := by rw [map_mul, map_ofNat]
    _ = 2 := by norm_num [map_ofNat]

lemma jGermGrad_x : polynomialGerm 3 (pderiv jx jPoly) = 60 * jA := by
  rw [jGrad_x]
  simp only [map_add, map_mul, map_pow, map_ofNat, jPolynomialGerm_X]
  linear_combination -20*jX*jY^3*jCoeff

lemma jGermGrad_y : polynomialGerm 3 (pderiv jy jPoly) = 60 * jB := by
  rw [jGrad_y]
  simp only [map_add, map_mul, map_pow, map_ofNat, jPolynomialGerm_X]

lemma jGermGrad_t : polynomialGerm 3 (pderiv jt jPoly) = 15 * jC := by
  rw [jGrad_t]
  simp only [map_mul, map_pow, map_ofNat, jPolynomialGerm_X]

lemma jPoly_mem_full : polynomialGerm 3 jPoly ∈ jFull := by
  refine jIdeal_mem.mpr ⟨12*jX, 12*jY, 3*jT, ?_⟩
  simp only [jPoly, map_add, map_mul, map_pow, jPolynomialGerm_X, map_ofNat]
  linear_combination -4*jX^2*jY^3*jCoeff

lemma jMem_of_mul_nat {n m : ℕ} (I : Ideal (analyticGerms n)) {r : analyticGerms n}
    (hm : (m : ℂ) ≠ 0) (h : (m : analyticGerms n) * r ∈ I) : r ∈ I := by
  have hh := I.mul_mem_left (jConst ((m : ℂ)⁻¹)) h
  rw [← mul_assoc, ← map_natCast jConst m, ← map_mul, inv_mul_cancel₀ hm, map_one, one_mul] at hh
  exact hh

lemma jFull_eq : jacobian 3 jPoly = jFull := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨i,rfl⟩
    · exact jPoly_mem_full
    · fin_cases i
      · change polynomialGerm 3 (pderiv jx jPoly) ∈ jFull
        rw [jGermGrad_x]
        exact jIdeal_mem.mpr ⟨60,0,0,by ring⟩
      · change polynomialGerm 3 (pderiv jy jPoly) ∈ jFull
        rw [jGermGrad_y]
        exact jIdeal_mem.mpr ⟨0,60,0,by ring⟩
      · change polynomialGerm 3 (pderiv jt jPoly) ∈ jFull
        rw [jGermGrad_t]
        exact jIdeal_mem.mpr ⟨0,0,15,by ring⟩
  · have hh (i : Fin 3) : polynomialGerm 3 (pderiv i jPoly) ∈ jacobian 3 jPoly :=
      Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
    have hA := hh jx
    have hB := hh jy
    have hC := hh jt
    rw [jGermGrad_x] at hA
    rw [jGermGrad_y] at hB
    rw [jGermGrad_t] at hC
    have hA' : jA ∈ jacobian 3 jPoly := jMem_of_mul_nat (m := 60) _ (by norm_num) hA
    have hB' : jB ∈ jacobian 3 jPoly := jMem_of_mul_nat (m := 60) _ (by norm_num) hB
    have hC' : jC ∈ jacobian 3 jPoly := jMem_of_mul_nat (m := 15) _ (by norm_num) hC
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hA'
    · exact hB'
    · exact hC'

lemma jTrans_eq : coordinateIdeal 2 = jTrans := by
  unfold coordinateIdeal
  congr 1
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · change polynomialGerm 3 (X jx) ∈ ({jX,jY} : Set _)
      rw [jPolynomialGerm_X]
      exact Set.mem_insert _ _
    · change polynomialGerm 3 (X jy) ∈ ({jX,jY} : Set _)
      rw [jPolynomialGerm_X]
      exact Set.mem_insert_of_mem _ rfl
  · intro hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨0, jPolynomialGerm_X jx⟩
    · exact ⟨1, jPolynomialGerm_X jy⟩

lemma jFull_le_trans : jFull ≤ jTrans := by
  apply Ideal.span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact Ideal.mem_span_pair.mpr ⟨jX^3 + ja*jY^3, 0, by ring⟩
  · exact Ideal.mem_span_pair.mpr ⟨0, jX^2*jY+jT*jY^2, by ring⟩
  · exact Ideal.mem_span_pair.mpr ⟨0, jY^3, by ring⟩

lemma jFull_radical : jFull.radical = jTrans := by
  apply le_antisymm
  · calc
      jFull.radical ≤ jTrans.radical := Ideal.radical_mono jFull_le_trans
      _ = jTrans := (jRPair_prime jx jy).radical
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨8, jIdeal_mem.mpr ⟨jX^4-ja*jX*jY^3, 0, ja^2*jX^2*jY^2, by ring⟩⟩
    · exact ⟨4, jIdeal_mem.mpr ⟨0,0,1,by ring⟩⟩

lemma jFull_primary : jFull.IsPrimary := by
  apply jPrimary_of_regular (t := jT)
  · intro hh
    apply (jRPair_prime jx jy).ne_top
    exact top_unique (hh ▸ jFull_le_trans)
  · intro z hz
    exact jIdeal_regular (jCoord_ne jt) (jCoord_prime jy) (jCoord_ndvd jxy)
      (jR jt) (by simp [jR_coord, jxt]) (by simp [jR_coord, jyt]) (jRestrict_const _ _)
      (by simp [jR_coord]) (jR_idem jt) (fun u => (jR_ker jt u).mp) hz
  · simpa only [jFull_radical] using jAxisFactor

lemma jPartial_fails : (partialJacobian 2 jPoly).radical ≠ coordinateIdeal 2 := by
  intro h
  have hm : jY ∈ coordinateIdeal 2 := by
    rw [jTrans_eq]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  -- Both partials restrict to zero on the y-axis.
  let e := (jR jx).comp (jR jt)
  have ex : e jX = 0 := by simp [e, jR_coord, jxt]
  have ey : e jY = jY := by simp [e, jR_coord, jyt, jxy.symm]
  have et : e jT = 0 := by simp [e, jR_coord]
  have hle : partialJacobian 2 jPoly ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro z ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    fin_cases i
    · change e (polynomialGerm 3 (pderiv jx jPoly)) = 0
      rw [jGermGrad_x]
      simp only [map_mul, map_add, map_pow, ex, ey, zero_pow (by decide : 4 ≠ 0),
        mul_zero, zero_mul, add_zero]
    · change e (polynomialGerm 3 (pderiv jy jPoly)) = 0
      rw [jGermGrad_y]
      simp only [map_mul, map_add, map_pow, ex, ey, et, zero_pow (by decide : 2 ≠ 0),
        mul_zero, zero_mul, add_zero]
  rw [← h] at hm
  obtain ⟨m, hm⟩ := hm
  have hz : e (jY^m) = 0 := RingHom.mem_ker.mp (hle hm)
  rw [map_pow, ey] at hz
  exact pow_ne_zero m (jCoord_ne jy) hz

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422730.main) := by
  intro h
  apply OMA.jPartial_fails
  apply h 2 5 OMA.jPoly OMA.jPoly_ne OMA.jPoly_homogeneous
  · rw [OMA.jFull_eq, OMA.jFull_radical, OMA.jTrans_eq]
  · rw [OMA.jFull_eq]
    exact OMA.jFull_primary
