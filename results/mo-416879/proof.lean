-- sprint: S62
import OMAStatements.S_mo_416879

open MeasureTheory OMA.S_mo_416879
open scoped ENNReal

/-- A nonclosed set that meets every compact set only finitely obstructs compact generation. -/
theorem not_compactly_generated_of_finite_intersections
    {X : Type*} [TopologicalSpace X] [T1Space X]
    {A : Set X} {x : X} (hx : x ∈ closure A) (hn : x ∉ A)
    (hf : ∀ K : Set X, IsCompact K → (A ∩ K).Finite) :
    ¬ CompactlyGeneratedSpace X := by
  intro hcg
  have hc : IsClosed A := by
    apply UCompactlyGeneratedSpace.isClosed
    intro S f
    have hc' := (hf (Set.range f) (isCompact_range f.continuous)).isClosed
    have he : f ⁻¹' A = f ⁻¹' (A ∩ Set.range f) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_range_self, and_true]
    rw [he]
    exact hc'.preimage f.continuous
  rw [hc.closure_eq] at hx
  exact hn hx

/-- The essential supremum of a continuous real function bounds pointwise values
on Euclidean space, where every nonempty open set has positive volume. -/
theorem value_le_eLpNorm_top {d : ℕ} {f : Domain d → ℝ}
    (hf : Continuous f) (x : Domain d) :
    ‖f x‖ₑ ≤ eLpNorm f ⊤ volume := by
  rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm]
  by_contra! h
  let U := {y : Domain d | essSup (fun z => ‖f z‖ₑ) volume < ‖f y‖ₑ}
  have ho : IsOpen U := isOpen_lt continuous_const (continuous_enorm.comp hf)
  have he : volume U = 0 := by
    simpa [U, not_le] using (ae_iff).mp (ENNReal.ae_le_essSup (μ := volume) (fun z => ‖f z‖ₑ))
  exact ho.measure_ne_zero volume ⟨x, h⟩ he

open MeasureTheory OMA.S_mo_416879
open scoped ContDiff ENNReal Topology

private theorem finiteOrder {n : ℕ} : (n : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) :=
  WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top)

private theorem partial_bound {d : ℕ} (a : Fin d → ℕ) (f : Domain d → ℝ) (x : Domain d) :
    ‖partialDerivative a f x‖ ≤ ‖iteratedFDeriv ℝ (coordinateIndices a).length f x‖ := by
  unfold partialDerivative
  dsimp only
  refine ((iteratedFDeriv ℝ _ f x).le_opNorm _).trans_eq ?_
  simp

/-- All smooth compactly supported functions belong to the exact moderate-growth model. -/
theorem moderate_of_compactSupport {d : ℕ} {f : Domain d → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) :
    ∃ g : ModeratelyIncreasing d, g.val = f := by
  let sch := hc.toSchwartzMap hf
  refine ⟨⟨f, hf, fun a => ⟨0, ?_⟩⟩, rfl⟩
  have hd := sch.decay 0 (coordinateIndices a).length
  obtain ⟨C, hC, hbd⟩ := hd
  simp only [pow_zero, one_mul, eLpNorm_exponent_top]
  refine eLpNormEssSup_lt_top_of_ae_bound (C := C) (Filter.Eventually.of_forall fun x => ?_)
  have hh := hbd x
  rw [pow_zero, one_mul] at hh
  exact (partial_bound a f x).trans hh

private noncomputable def axis : Domain 1 := EuclideanSpace.single 0 1

private noncomputable def coord : Domain 1 →L[ℝ] ℝ := EuclideanSpace.proj 0

private theorem coord_axis : coord axis = 1 := by simp [coord, axis]

private theorem coordinateIndices_one (n : ℕ) :
    (coordinateIndices (fun _ : Fin 1 => n)).length = n := by
  simp [coordinateIndices, List.finRange_succ]

/-- In dimension one, the exact iterated Fréchet derivative equals the ordinary derivative
of a real-coordinate composite. -/
theorem partial_comp_coord (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : Domain 1) :
    partialDerivative (fun _ : Fin 1 => n) (f ∘ coord) x = iteratedDeriv n f (coord x) := by
  unfold partialDerivative
  dsimp only
  have hv : (fun i : Fin (coordinateIndices (fun _ : Fin 1 => n)).length =>
    EuclideanSpace.single ((coordinateIndices (fun _ : Fin 1 => n)).get i) (1 : ℝ)) =
    fun _ => axis := by
    funext i
    exact congrArg (fun j : Fin 1 => EuclideanSpace.single j (1 : ℝ)) (Subsingleton.elim _ _)
  rw [hv, coordinateIndices_one]
  rw [coord.iteratedFDeriv_comp_right hf x finiteOrder, iteratedDeriv_eq_iteratedFDeriv]
  simp [coord_axis]

private noncomputable def bump : ContDiffBump (0 : Domain 1) :=
  ⟨1/8, 1/4, by norm_num, by norm_num⟩

private noncomputable def highBump (n : ℕ) (x : Domain 1) : ℝ :=
  bump x * (coord x) ^ n / n.factorial

private theorem highBump_smooth (n : ℕ) : ContDiff ℝ ∞ (highBump n) := by
  exact ((bump.contDiff).mul (coord.contDiff.pow n)).div_const _

/-- The order-n derivative of the polynomial bump at the origin is exactly one. -/
theorem highBump_partial_at_origin (n : ℕ) :
    partialDerivative (fun _ : Fin 1 => n) (highBump n) 0 = 1 := by
  let poly : ℝ → ℝ := fun x => x ^ n / n.factorial
  have hp : ContDiff ℝ ∞ poly := by fun_prop
  have he : highBump n =ᶠ[𝓝 (0 : Domain 1)] poly ∘ coord := by
    filter_upwards [Metric.ball_mem_nhds (0 : Domain 1) bump.rIn_pos] with x hx
    simp [highBump, poly, bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
  have he' := (he.iteratedFDeriv (𝕜 := ℝ) (coordinateIndices (fun _ : Fin 1 => n)).length).eq_of_nhds
  have hpart : partialDerivative (fun _ : Fin 1 => n) (highBump n) 0 =
      partialDerivative (fun _ : Fin 1 => n) (poly ∘ coord) 0 := by
    unfold partialDerivative
    dsimp only
    rw [he']
  rw [hpart, partial_comp_coord poly hp, map_zero]
  have hden : (n.factorial : ℝ) ≠ 0 := by positivity
  change iteratedDeriv n (fun x : ℝ => x ^ n / n.factorial) 0 = 1
  rw [iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero, if_pos rfl, div_self hden]

private noncomputable def center (n : ℕ) : Domain 1 := (n : ℝ) • axis

private theorem norm_axis : ‖axis‖ = 1 := by simp [axis]

private theorem norm_center (n : ℕ) : ‖center n‖ = n := by
  simp [center, norm_smul, norm_axis]

private noncomputable def radius : ℝ := 1/4

private noncomputable def cells (n : ℕ) : Set (Domain 1) :=
  Metric.closedBall (center n) radius

private theorem unique_cell {x : Domain 1} {i j : ℕ}
    (hi : x ∈ cells i) (hj : x ∈ cells j) : i = j := by
  have he : dist (center i) (center j) = |(i : ℝ) - (j : ℝ)| := by
    rw [dist_eq_norm]
    change ‖(i : ℝ) • axis - (j : ℝ) • axis‖ = _
    rw [← sub_smul, norm_smul, norm_axis, mul_one, Real.norm_eq_abs]
  have hi' : dist x (center i) ≤ radius := hi
  have hj' : dist x (center j) ≤ radius := hj
  have hel := (dist_triangle_left (center i) (center j) x).trans
    (add_le_add (by simpa only [dist_comm] using hi') (by simpa only [dist_comm] using hj'))
  rw [he] at hel
  have hsub := abs_le.mp hel
  have hr : radius + radius = 1/2 := by norm_num [radius]
  rw [hr] at hsub
  by_contra hne
  obtain h | h := lt_or_gt_of_ne hne
  · have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith [hsub.1]
  · have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith [hsub.2]

private theorem locallyFinite_cells : LocallyFinite cells := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ zero_lt_one, ?_⟩
  apply (Set.finite_le_nat ⌈‖x‖ + 2⌉₊).subset
  rintro n ⟨y, hyc, hyx⟩
  have hs : dist y (center n) ≤ radius := hyc
  have ht : dist y x < 1 := hyx
  have hh := dist_triangle4 (center n) y x (0 : Domain 1)
  rw [dist_zero_right, dist_zero_right, norm_center] at hh
  have hn : (n : ℝ) ≤ ‖x‖ + 2 := by
    rw [dist_comm (center n) y] at hh
    dsimp [radius] at hs
    linarith
  exact_mod_cast hn.trans (Nat.le_ceil _)

private noncomputable def translateBump (n : ℕ) (x : Domain 1) : ℝ :=
  bump (x - center n)

private theorem translateBump_smooth (n : ℕ) : ContDiff ℝ ∞ (translateBump n) := by
  exact (bump.contDiff).comp (contDiff_id.sub contDiff_const)

private theorem translateBump_zero {n : ℕ} {x : Domain 1} (h : x ∉ cells n) :
    translateBump n x = 0 := by
  have hd : radius < dist x (center n) := lt_of_not_ge h
  apply bump.zero_of_le_dist
  rw [dist_zero_right, ← dist_eq_norm]
  exact hd.le

private noncomputable def interpfun (a : ℕ → ℝ) (x : Domain 1) : ℝ := by
  classical
  exact if h : ∃ n, x ∈ cells n then a h.choose * translateBump h.choose x else 0

private theorem interp_at_cell (a : ℕ → ℝ) {x : Domain 1} {n : ℕ} (hx : x ∈ cells n) :
    interpfun a x = a n * translateBump n x := by
  classical
  unfold interpfun
  have h : ∃ m, x ∈ cells m := ⟨n, hx⟩
  rw [dif_pos h, unique_cell h.choose_spec hx]

private theorem interp_eventually (a : ℕ → ℝ) {x : Domain 1} {n : ℕ} (hx : x ∈ cells n) :
    interpfun a =ᶠ[𝓝 x] fun y => a n * translateBump n y := by
  classical
  have he := locallyFinite_cells.iInter_compl_mem_nhds (fun _ => Metric.isClosed_closedBall) x
  filter_upwards [he] with y hy
  by_cases hn : y ∈ cells n
  · exact interp_at_cell a hn
  · have hnot : ¬ ∃ m, y ∈ cells m := by
      rintro ⟨m, hm⟩
      by_cases h : x ∈ cells m
      · exact hn (unique_cell h hx ▸ hm)
      · exact Set.mem_iInter₂.mp hy m h hm
    simp [interpfun, hnot, translateBump_zero hn]

private theorem interp_eventually_zero (a : ℕ → ℝ) {x : Domain 1}
    (hx : ¬ ∃ n, x ∈ cells n) :
    interpfun a =ᶠ[𝓝 x] 0 := by
  have he := locallyFinite_cells.iInter_compl_mem_nhds (fun _ => Metric.isClosed_closedBall) x
  filter_upwards [he] with y hy
  have hnot : ¬ ∃ m, y ∈ cells m := by
    rintro ⟨m, hm⟩
    exact Set.mem_iInter₂.mp hy m (fun h => hx ⟨m, h⟩) hm
  simp [interpfun, hnot]

/-- Every rapidly decaying sequence is the sequence of values of a Schwartz
multiplier at the nonnegative integer points on the axis. -/
theorem schwartz_interpolate (a : ℕ → ℝ)
    (ha : ∀ b : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ b * |a n| ≤ M) :
    ∃ φ : SchwartzMap (Domain 1) ℝ, ∀ n, φ (center n) = a n := by
  classical
  let β := bump.hasCompactSupport.toSchwartzMap bump.contDiff
  have smooth : ContDiff ℝ ∞ (interpfun a) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : ∃ n, x ∈ cells n
    · obtain ⟨n, hn⟩ := h
      have hs : ContDiff ℝ ∞ (fun y => a n * translateBump n y) :=
        contDiff_const.mul (translateBump_smooth n)
      exact hs.contDiffAt.congr_of_eventuallyEq (interp_eventually a hn)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (interp_eventually_zero a h)
  have decay (b k : ℕ) : ∃ C : ℝ, ∀ x : Domain 1,
      ‖x‖ ^ b * ‖iteratedFDeriv ℝ k (interpfun a) x‖ ≤ C := by
    obtain ⟨M, hM, hMa⟩ := ha b
    obtain ⟨C, hC, hβ⟩ := β.decay 0 k
    refine ⟨M * C, fun x => ?_⟩
    by_cases h : ∃ n, x ∈ cells n
    · obtain ⟨n, hn⟩ := h
      rw [((interp_eventually a hn).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
      change ‖x‖ ^ b * ‖iteratedFDeriv ℝ k (fun y => a n • translateBump n y) x‖ ≤ M * C
      rw [iteratedFDeriv_const_smul_apply' ((translateBump_smooth n).contDiffAt.of_le finiteOrder),
        norm_smul, Real.norm_eq_abs]
      have hnorm : ‖x‖ ≤ (n : ℝ) + 1 := by
        have hd : dist x (center n) ≤ radius := hn
        have hdist := dist_triangle x (center n) (0 : Domain 1)
        rw [dist_zero_right, dist_zero_right, norm_center] at hdist
        dsimp [radius] at hd
        linarith
      have hxl : ‖x‖ ^ b * |a n| ≤ M :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (abs_nonneg _)).trans (hMa n)
      have hd : ‖iteratedFDeriv ℝ k (translateBump n) x‖ ≤ C := by
        change ‖iteratedFDeriv ℝ k (fun y => bump (y - center n)) x‖ ≤ C
        rw [iteratedFDeriv_comp_sub']
        have hh := hβ (x - center n)
        rw [pow_zero, one_mul] at hh
        exact hh
      rw [← mul_assoc]
      exact mul_le_mul hxl hd (norm_nonneg _) hM
    · rw [((interp_eventually_zero a h).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
      simp [mul_nonneg hM hC.le]
  refine ⟨⟨interpfun a, smooth, decay⟩, ?_⟩
  intro n
  change interpfun a (center n) = a n
  have hn : center n ∈ cells n := by simp [cells, radius]
  rw [interp_at_cell a hn]
  have hb : translateBump n (center n) = 1 := by
    rw [show translateBump n (center n) = bump 0 by simp [translateBump]]
    exact bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  rw [hb, mul_one]

private theorem partial_congr {f g : Domain 1 → ℝ} {x : Domain 1}
    (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    partialDerivative (fun _ : Fin 1 => n) f x =
      partialDerivative (fun _ : Fin 1 => n) g x := by
  unfold partialDerivative
  dsimp only
  rw [(h.iteratedFDeriv (𝕜 := ℝ) (coordinateIndices (fun _ : Fin 1 => n)).length).eq_of_nhds]

private theorem partial_smul_scale (f : Domain 1 → ℝ) (hf : ContDiff ℝ ∞ f)
    (b a : ℝ) (n : ℕ) (x : Domain 1) :
    partialDerivative (fun _ : Fin 1 => n) (fun y => b * f (a • y)) x =
      (b * a ^ n) * partialDerivative (fun _ : Fin 1 => n) f (a • x) := by
  have hs : ContDiff ℝ ∞ (fun y : Domain 1 => f (a • y)) :=
    hf.comp (contDiff_id.const_smul a)
  unfold partialDerivative
  dsimp only
  change (iteratedFDeriv ℝ _ (fun y => b • f (a • y)) x) _ = _
  rw [iteratedFDeriv_const_smul_apply' (hs.contDiffAt.of_le finiteOrder)]
  rw [iteratedFDeriv_comp_const_smul a (hf.of_le finiteOrder)]
  simp [coordinateIndices_one, mul_assoc]

private noncomputable def testFun (n k : ℕ) (x : Domain 1) : ℝ :=
  ((k + 1 : ℕ) : ℝ) ^ (n + 1) * translateBump (k + 1) x +
    (((k + 1 : ℕ) : ℝ) ^ (n + 1))⁻¹ * highBump (n + 2) (((k + 1 : ℕ) : ℝ) • x)

private theorem testFun_smooth (n k : ℕ) : ContDiff ℝ ∞ (testFun n k) :=
  (contDiff_const.mul (translateBump_smooth _)).add
    (contDiff_const.mul ((highBump_smooth _).comp (contDiff_id.const_smul _)))

private theorem highBump_hasCompactSupport (n : ℕ) : HasCompactSupport (highBump n) := by
  apply HasCompactSupport.mul_right
  exact bump.hasCompactSupport.mul_right

private theorem testFun_compactSupport (n k : ℕ) : HasCompactSupport (testFun n k) := by
  have hb : HasCompactSupport (translateBump (k + 1)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (center (k + 1)) radius) ?_
    intro x h
    by_contra hb
    exact h (translateBump_zero hb)
  have hcs := (highBump_hasCompactSupport (n + 2)).comp_smul (c := ((k + 1 : ℕ) : ℝ)) (by positivity)
  exact (hb.mul_left).add hcs.mul_left

private noncomputable def testElt (n k : ℕ) : ModeratelyIncreasing 1 :=
  Classical.choose (moderate_of_compactSupport (testFun_compactSupport n k) (testFun_smooth n k))

private theorem testElt_val (n k : ℕ) : (testElt n k).val = testFun n k :=
  Classical.choose_spec (moderate_of_compactSupport (testFun_compactSupport n k) (testFun_smooth n k))

/-- The order-(n+2) evaluation at zero grows without bound along row n. -/
theorem high_test (n k : ℕ) :
    partialDerivative (fun _ : Fin 1 => n + 2) (testElt n k).val 0 = (k + 1 : ℕ) := by
  rw [testElt_val]
  have h0 : (0 : Domain 1) ∉ cells (k + 1) := by
    change ¬dist (0 : Domain 1) (center (k + 1)) ≤ radius
    rw [dist_zero_left, norm_center]
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    unfold radius
    linarith
  have hnb := Metric.isClosed_closedBall.isOpen_compl.mem_nhds h0
  have he : testFun n k =ᶠ[𝓝 (0 : Domain 1)]
      (fun y => (((k + 1 : ℕ) : ℝ) ^ (n + 1))⁻¹ * highBump (n + 2) (((k + 1 : ℕ) : ℝ) • y)) := by
    filter_upwards [hnb] with x hx
    simp [testFun, translateBump_zero hx]
  rw [partial_congr he, partial_smul_scale _ (highBump_smooth _), smul_zero,
    highBump_partial_at_origin, mul_one]
  have hex : ((k + 1 : ℕ) : ℝ) ^ (n + 2) =
      ((k + 1 : ℕ) : ℝ) ^ (n + 1) * ((k + 1 : ℕ) : ℝ) := pow_succ _ _
  rw [hex, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- At the distant bump the value grows with both indices. -/
theorem far_test (n k : ℕ) :
    (testElt n k).val (center (k + 1)) = ((k + 1 : ℕ) : ℝ) ^ (n + 1) := by
  rw [testElt_val]
  have hb : translateBump (k + 1) (center (k + 1)) = 1 := by
    have := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
    simpa [translateBump] using this
  have hz : bump (((k + 1 : ℕ) : ℝ) • center (k + 1)) = 0 := by
    apply bump.zero_of_le_dist
    rw [dist_zero_right, norm_smul, norm_center, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    change (1/4 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
    have h₁ : 1 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith
  unfold testFun highBump
  rw [hb, hz]
  simp

open MeasureTheory OMA.S_mo_416879
open scoped ContDiff ENNReal Topology


private noncomputable def wp {d : ℕ} (φ : SchwartzMap (Domain d) ℝ) (α : Fin d → ℕ)
    (f : Domain d → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => φ x * partialDerivative α f x) ⊤ volume

private theorem partial_add {d : ℕ} (α : Fin d → ℕ) {f g : Domain d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Domain d) :
    partialDerivative α (f + g) x = partialDerivative α f x + partialDerivative α g x := by
  unfold partialDerivative
  dsimp only
  rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le finiteOrder) (hg.contDiffAt.of_le finiteOrder)]
  rfl

private theorem partial_sub {d : ℕ} (α : Fin d → ℕ) {f g : Domain d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Domain d) :
    partialDerivative α (f - g) x = partialDerivative α f x - partialDerivative α g x := by
  unfold partialDerivative
  dsimp only
  rw [iteratedFDeriv_sub_apply (hf.contDiffAt.of_le finiteOrder) (hg.contDiffAt.of_le finiteOrder)]
  rfl

private theorem wp_add {d : ℕ} (φ : SchwartzMap (Domain d) ℝ) (α : Fin d → ℕ)
    {f g : Domain d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    wp φ α (f + g) ≤ wp φ α f + wp φ α g := by
  unfold wp
  simp only [eLpNorm_exponent_top, partial_add α hf hg, mul_add]
  exact eLpNormEssSup_add_le

private theorem wp_sub_swap {d : ℕ} (φ : SchwartzMap (Domain d) ℝ) (α : Fin d → ℕ)
    {f g : Domain d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    wp φ α (f - g) = wp φ α (g - f) := by
  unfold wp
  simp only [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm, partial_sub α hf hg,
    partial_sub α hg hf, enorm_mul, enorm_sub_rev]

private theorem wp_finite {d : ℕ} (φ : SchwartzMap (Domain d) ℝ) (α : Fin d → ℕ)
    (f : ModeratelyIncreasing d) : wp φ α f.val < ⊤ := by
  obtain ⟨N, hN⟩ := f.property.2 α
  let J := fun x : Domain d => Real.sqrt (1 + ‖x‖ ^ 2)
  let weighted : Domain d → ℝ := fun x => (J x)⁻¹ ^ N * partialDerivative α f.val x
  let p := eLpNorm weighted ⊤ volume
  have hp : p < ⊤ := hN
  let M := (2 : ℝ) ^ N *
    (Finset.Iic (N, 0)).sup (fun nk => SchwartzMap.seminorm ℝ nk.1 nk.2) φ
  have hM : 0 ≤ M := by positivity
  have hφ (x : Domain d) : ‖(J x) ^ N * φ x‖ ≤ M := by
    have hj : J x ≤ 1 + ‖x‖ := by
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg x]⟩
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hj _) (norm_nonneg _)).trans ?_
    have hb := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0))
      (k := N) (n := 0) le_rfl le_rfl φ x
    simpa [M] using hb
  have hweighted : ∀ᵐ x ∂(volume : Measure (Domain d)), ‖weighted x‖ₑ ≤ p := by
    change ∀ᵐ x ∂(volume : Measure (Domain d)), ‖weighted x‖ₑ ≤ eLpNorm weighted ⊤ volume
    rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm]
    exact ENNReal.ae_le_essSup (fun x => ‖weighted x‖ₑ)
  unfold wp
  rw [eLpNorm_exponent_top]
  refine (eLpNormEssSup_le_of_ae_enorm_bound (C := ENNReal.ofReal M * p) ?_).trans_lt ?_
  · filter_upwards [hweighted] with x hx
    have hj : J x ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hfactor : φ x * partialDerivative α f.val x = ((J x)^N * φ x) * weighted x := by
      dsimp only [weighted]
      rw [inv_pow]
      field_simp
    rw [hfactor, enorm_mul]
    exact mul_le_mul' (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hφ x)) hx
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp

private theorem wp_zero {d : ℕ} (φ : SchwartzMap (Domain d) ℝ) (α : Fin d → ℕ) :
    wp φ α 0 = 0 := by
  unfold wp
  have he : (fun x => φ x * partialDerivative α 0 x) = 0 := by
    funext x
    simp [partialDerivative]
  rw [he, eLpNorm_zero]

private theorem open_test {d : ℕ} (φ : SchwartzMap (Domain d) ℝ) (α : Fin d → ℕ)
    (f : ModeratelyIncreasing d) {ε : ℝ} (hε : 0 < ε) :
    @IsOpen _ (moderateTopology d) {g | wp φ α (g.val - f.val) < ENNReal.ofReal ε} := by
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  exact ⟨φ, α, f, ε, hε, rfl⟩

private theorem wp_continuous {d : ℕ} (φ : SchwartzMap (Domain d) ℝ) (α : Fin d → ℕ) :
    @Continuous _ _ (moderateTopology d) inferInstance
      (fun f : ModeratelyIncreasing d => (wp φ α f.val).toReal) := by
  let _ := moderateTopology d
  apply continuous_iff_continuousAt.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hop := open_test φ α f hε
  have hmem : f ∈ {g : ModeratelyIncreasing d | wp φ α (g.val - f.val) < ENNReal.ofReal ε} := by
    change wp φ α (f.val - f.val) < ENNReal.ofReal ε
    rw [sub_self, wp_zero]
    exact ENNReal.ofReal_pos.mpr hε
  filter_upwards [hop.mem_nhds hmem] with g hg
  rw [Real.dist_eq]
  have h₁ := wp_add φ α (g.property.1.sub f.property.1) f.property.1
  have h₂ := wp_add φ α (f.property.1.sub g.property.1) g.property.1
  change wp φ α ((g.val - f.val) + f.val) ≤
    wp φ α (g.val - f.val) + wp φ α f.val at h₁
  change wp φ α ((f.val - g.val) + g.val) ≤
    wp φ α (f.val - g.val) + wp φ α g.val at h₂
  rw [sub_add_cancel] at h₁ h₂
  rw [wp_sub_swap φ α f.property.1 g.property.1] at h₂
  have hd : wp φ α (g.val - f.val) < ⊤ := lt_trans hg ENNReal.ofReal_lt_top
  have hf := wp_finite φ α f
  have hg' := wp_finite φ α g
  have h₁' := (ENNReal.toReal_le_toReal hg'.ne (ENNReal.add_ne_top.mpr ⟨hd.ne, hf.ne⟩)).2 h₁
  have h₂' := (ENNReal.toReal_le_toReal hf.ne (ENNReal.add_ne_top.mpr ⟨hd.ne, hg'.ne⟩)).2 h₂
  rw [ENNReal.toReal_add hd.ne hf.ne] at h₁'
  rw [ENNReal.toReal_add hd.ne hg'.ne] at h₂'
  have he := (ENNReal.toReal_lt_toReal hd.ne ENNReal.ofReal_ne_top).2 hg
  rw [ENNReal.toReal_ofReal hε.le] at he
  apply abs_lt.mpr
  constructor <;> linarith

/-- Each Schwartz test is bounded on compact subsets in the topology used by the target. -/
theorem compact_tests_bounded {d : ℕ} {K : Set (ModeratelyIncreasing d)}
    (hK : @IsCompact _ (moderateTopology d) K)
    (φ : SchwartzMap (Domain d) ℝ) (α : Fin d → ℕ) :
    ∃ B : ℝ, ∀ f ∈ K, (wp φ α f.val).toReal ≤ B := by
  let _ := moderateTopology d
  obtain ⟨B, hB⟩ := (hK.image (wp_continuous φ α)).bddAbove
  exact ⟨B, fun f hf => hB ⟨f, hf, rfl⟩⟩

private theorem partial_zero {d : ℕ} (f : Domain d → ℝ) (x : Domain d) :
    partialDerivative (fun _ : Fin d => 0) f x = f x := by
  unfold partialDerivative
  dsimp only
  have hn : (coordinateIndices (fun _ : Fin d => 0)).length = 0 := by
    simp [coordinateIndices]
  have hv : (fun i : Fin (coordinateIndices (fun _ : Fin d => 0)).length =>
      EuclideanSpace.single ((coordinateIndices (fun _ : Fin d => 0)).get i) (1 : ℝ)) =
    fun _ => 0 := by
    funext i
    exact (Nat.not_lt_zero _) (by simpa only [hn] using i.isLt) |>.elim
  rw [hv, hn, iteratedFDeriv_zero_apply]

private theorem partial_continuous {d : ℕ} (α : Fin d → ℕ) {f : Domain d → ℝ}
    (hf : ContDiff ℝ ∞ f) : Continuous (partialDerivative α f) := by
  unfold partialDerivative
  dsimp only
  exact (ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin (coordinateIndices α).length => Domain d) ℝ _).continuous.comp
      ((hf.of_le finiteOrder).continuous_iteratedFDeriv')

private theorem moderateT1 (d : ℕ) : @T1Space (ModeratelyIncreasing d) (moderateTopology d) := by
  classical
  let _ := moderateTopology d
  constructor
  intro f
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  have hdf : f.val ≠ g.val := by
    intro he
    exact hg (Set.mem_singleton_iff.mpr (Subtype.ext he.symm))
  have hall : ∃ x, f.val x ≠ g.val x := by
    by_contra! h
    exact hdf (funext h)
  obtain ⟨x, hx⟩ := hall
  let β : ContDiffBump x := ⟨1, 2, by norm_num, by norm_num⟩
  let φ := β.hasCompactSupport.toSchwartzMap β.contDiff
  have hφ : φ x = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)
  let ε := ‖f.val x - g.val x‖
  have hε : 0 < ε := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let α : Fin d → ℕ := fun _ => 0
  have hop := open_test φ α g hε
  have hmem : g ∈ {z : ModeratelyIncreasing d | wp φ α (z.val - g.val) < ENNReal.ofReal ε} := by
    change wp φ α (g.val - g.val) < ENNReal.ofReal ε
    rw [sub_self, wp_zero]
    exact ENNReal.ofReal_pos.mpr hε
  apply Filter.mem_of_superset (hop.mem_nhds hmem)
  intro z hz
  change z ≠ f
  intro hzf
  subst z
  change wp φ α (f.val - g.val) < ENNReal.ofReal ε at hz
  have hc : Continuous (fun x => φ x * partialDerivative α (f.val - g.val) x) :=
    φ.continuous.mul (partial_continuous α (f.property.1.sub g.property.1))
  have hb := value_le_eLpNorm_top hc x
  change ‖φ x * partialDerivative α (f.val - g.val) x‖ₑ ≤ wp φ α (f.val - g.val) at hb
  rw [hφ, one_mul, partial_zero, Pi.sub_apply, ← ofReal_norm] at hb
  exact (not_lt_of_ge hb) hz

private theorem point_test_bounded {K : Set (ModeratelyIncreasing 1)}
    (hK : @IsCompact _ (moderateTopology 1) K)
    (φ : SchwartzMap (Domain 1) ℝ) (j : ℕ) :
    ∃ B : ℝ, ∀ f ∈ K, ∀ x : Domain 1,
      ‖φ x * partialDerivative (fun _ : Fin 1 => j) f.val x‖ ≤ B := by
  let α : Fin 1 → ℕ := fun _ => j
  obtain ⟨B, hB⟩ := compact_tests_bounded hK φ α
  refine ⟨B, fun f hf x => ?_⟩
  have hc : Continuous (fun x => φ x * partialDerivative α f.val x) :=
    φ.continuous.mul (partial_continuous α f.property.1)
  have he := value_le_eLpNorm_top hc x
  have ht := wp_finite φ α f
  have h := (ENNReal.toReal_le_toReal (enorm_ne_top) ht.ne).2 he
  exact (by simpa using h : ‖φ x * partialDerivative α f.val x‖ ≤ (wp φ α f.val).toReal).trans (hB f hf)

private noncomputable def farWeight (k : ℕ → ℕ) (j : ℕ) : ℝ :=
  (((k j + 1 : ℕ) : ℝ) ^ j)⁻¹

private theorem interpolate_farWeight (k : ℕ → ℕ) (hk : StrictMono k) :
    ∃ φ : SchwartzMap (Domain 1) ℝ, ∀ j, φ (center (k j + 1)) = farWeight k j := by
  classical
  let a (n : ℕ) : ℝ := if h : ∃ j, k j + 1 = n then farWeight k h.choose else 0
  have ha (j : ℕ) : a (k j + 1) = farWeight k j := by
    have H : ∃ i, k i + 1 = k j + 1 := ⟨j, rfl⟩
    unfold a
    rw [dif_pos H]
    have he : H.choose = j := hk.injective (Nat.add_right_cancel H.choose_spec)
    rw [he]
  have hdecay (b : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ b * |a n| ≤ M := by
    let s (i : ℕ) := (((k i + 1 : ℕ) : ℝ) + 1) ^ b * |farWeight k i|
    let S := ∑ i ∈ Finset.range b, s i
    have hs (i : ℕ) : 0 ≤ s i := by positivity
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hs i
    refine ⟨(2 : ℝ) ^ b + S, by positivity, fun n => ?_⟩
    by_cases H : ∃ j, k j + 1 = n
    · obtain ⟨j, rfl⟩ := H
      rw [ha]
      change s j ≤ _
      by_cases hj : j < b
      · exact (Finset.single_le_sum (fun i _ => hs i) (Finset.mem_range.mpr hj)).trans
          (by linarith [show (0 : ℝ) ≤ 2 ^ b by positivity])
      · let r : ℝ := ((k j + 1 : ℕ) : ℝ)
        have hr : 1 ≤ r := by
          dsimp only [r]
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k j))
        have hp : (r + 1) ^ b ≤ 2 ^ b * r ^ b := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (by linarith) _
        have hle : r ^ b ≤ r ^ j := pow_le_pow_right₀ hr (Nat.le_of_not_gt hj)
        have hpos : 0 < r ^ j := by positivity
        have hsj : s j ≤ 2 ^ b := by
          change (r + 1) ^ b * |(r ^ j)⁻¹| ≤ 2 ^ b
          rw [abs_of_pos (inv_pos.mpr hpos), ← div_eq_mul_inv, div_le_iff₀ hpos]
          exact hp.trans (mul_le_mul_of_nonneg_left hle (by positivity))
        linarith
    · simp [a, H, add_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ b) hS]
  obtain ⟨φ, hφ⟩ := schwartz_interpolate a hdecay
  exact ⟨φ, fun j => (hφ _).trans (ha j)⟩

private noncomputable def sparseSet : Set (ModeratelyIncreasing 1) :=
  {f | ∃ n k : ℕ, n ≤ k ∧ testElt n k = f}

private theorem finite_in_compact {K : Set (ModeratelyIncreasing 1)}
    (hK : @IsCompact _ (moderateTopology 1) K) : (sparseSet ∩ K).Finite := by
  classical
  let β := bump.hasCompactSupport.toSchwartzMap bump.contDiff
  have hβ : β (0 : Domain 1) = 1 :=
    bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  have hkBound (n : ℕ) :
      ∃ B : ℕ, ∀ k : ℕ, testElt n k ∈ K → k ≤ B := by
    obtain ⟨B, hB⟩ := point_test_bounded hK β (n + 2)
    obtain ⟨b, hb⟩ := exists_nat_gt B
    refine ⟨b, fun k hk => ?_⟩
    have he := hB (testElt n k) hk 0
    rw [hβ, one_mul, high_test, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at he
    rw [Nat.cast_add, Nat.cast_one] at he
    exact_mod_cast (show (k : ℝ) ≤ b by linarith)
  have hnBound : ∃ B : ℕ, ∀ n k : ℕ, n ≤ k → testElt n k ∈ K → n ≤ B := by
    by_contra! h
    choose N K' hK' hMem hN using h
    let t : ℕ → ℕ := Nat.rec 0 (fun j a => max (j + 1) (K' a))
    let n (j : ℕ) := N (t j)
    let k (j : ℕ) := K' (t j)
    have hnk (j : ℕ) : n j ≤ k j := hK' _
    have ht (j : ℕ) : t j < n j := hN _
    have hStrict : StrictMono k := by
      apply strictMono_nat_of_lt_succ
      intro j
      exact (le_max_right _ _).trans_lt ((ht (j + 1)).trans_le (hnk (j + 1)))
    have hn (j : ℕ) : j ≤ n j := by
      cases j with
      | zero => exact Nat.zero_le _
      | succ j => exact (le_max_left _ _).trans (ht (j + 1)).le
    obtain ⟨φ, hφ⟩ := interpolate_farWeight k hStrict
    obtain ⟨B, hB⟩ := point_test_bounded hK φ 0
    obtain ⟨j, hj⟩ := exists_nat_gt B
    have he := hB (testElt (n j) (k j)) (hMem (t j)) (center (k j + 1))
    rw [partial_zero, hφ, far_test] at he
    let r : ℝ := ((k j + 1 : ℕ) : ℝ)
    have hr : 1 ≤ r := by
      dsimp only [r]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k j))
    have hpos : 0 < r := zero_lt_one.trans_le hr
    have he' : (r ^ j)⁻¹ * r ^ (n j + 1) ≤ B :=
      (le_abs_self _).trans (by simpa [r, farWeight, Real.norm_eq_abs] using he)
    have hpow : r ^ (j + 1) ≤ r ^ (n j + 1) :=
      pow_le_pow_right₀ hr (Nat.succ_le_succ (hn j))
    have hrB : r ≤ B := by
      calc
        r = (r ^ j)⁻¹ * r ^ (j + 1) := by
          rw [pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hpos.ne'), one_mul]
        _ ≤ (r ^ j)⁻¹ * r ^ (n j + 1) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ B := he'
    have hcast : (j : ℝ) ≤ r := by
      dsimp only [r]
      exact_mod_cast (hn j).trans ((hnk j).trans (Nat.le_succ _))
    exact (not_lt_of_ge (hcast.trans hrB)) hj
  obtain ⟨b, hb⟩ := hnBound
  choose c hc using hkBound
  let E := ⋃ n ∈ Set.Iic b, testElt n '' Set.Iic (c n)
  have hE : E.Finite :=
    (Set.finite_le_nat b).biUnion fun n _ => (Set.finite_le_nat (c n)).image _
  apply hE.subset
  rintro f ⟨⟨n, k, hnk, rfl⟩, hKf⟩
  exact Set.mem_iUnion₂.2 ⟨n, hb n k hnk hKf, k, hc n k hKf, rfl⟩

private theorem row_wp_bound (φ : SchwartzMap (Domain 1) ℝ) (n j : ℕ) (hj : j ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      wp φ (fun _ : Fin 1 => j) (testElt n k).val ≤ ENNReal.ofReal (C / ((k + 1 : ℕ) : ℝ)) := by
  let β := bump.hasCompactSupport.toSchwartzMap bump.contDiff
  have hc := highBump_hasCompactSupport (n + 2)
  let η := hc.toSchwartzMap (highBump_smooth (n + 2))
  let L := SchwartzMap.seminorm ℝ 0 j β
  let H := SchwartzMap.seminorm ℝ 0 j η
  let A := SchwartzMap.seminorm ℝ 0 0 φ
  let B := (2 : ℝ) ^ (n + 2) *
    (Finset.Iic (n + 2, 0)).sup (fun nk => SchwartzMap.seminorm ℝ nk.1 nk.2) φ
  have hL : 0 ≤ L := apply_nonneg _ _
  have hH : 0 ≤ H := apply_nonneg _ _
  have hA : 0 ≤ A := apply_nonneg _ _
  have hB : 0 ≤ B := by positivity
  refine ⟨B * L + A * H, add_nonneg (mul_nonneg hB hL) (mul_nonneg hA hH), fun k => ?_⟩
  let r : ℝ := ((k + 1 : ℕ) : ℝ)
  have hr : 1 ≤ r := by
    dsimp only [r]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hrp : 0 < r := zero_lt_one.trans_le hr
  let α : Fin 1 → ℕ := fun _ => j
  let p : Domain 1 → ℝ := fun x => r ^ (n + 1) * translateBump (k + 1) x
  let q : Domain 1 → ℝ := fun x => (r ^ (n + 1))⁻¹ * highBump (n + 2) (r • x)
  have hp : ContDiff ℝ ∞ p := contDiff_const.mul (translateBump_smooth _)
  have hq : ContDiff ℝ ∞ q :=
    contDiff_const.mul ((highBump_smooth _).comp (contDiff_id.const_smul _))
  have hpre (x : Domain 1) :
      ‖partialDerivative α (translateBump (k + 1)) x‖ ≤ L := by
    apply (partial_bound α _ x).trans
    dsimp [α]
    rw [coordinateIndices_one]
    change ‖iteratedFDeriv ℝ j (fun y => bump (y - center (k + 1))) x‖ ≤ L
    rw [iteratedFDeriv_comp_sub]
    exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ β j _
  have hqre (x : Domain 1) : ‖partialDerivative α (highBump (n + 2)) x‖ ≤ H := by
    apply (partial_bound α _ x).trans
    dsimp [α]
    rw [coordinateIndices_one]
    exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ η j _
  have hφ (x : Domain 1) : ‖φ x‖ ≤ A := SchwartzMap.norm_le_seminorm ℝ φ x
  have hpeak (x : Domain 1) : ‖φ x * partialDerivative α p x‖ ≤ (B * L) / r := by
    have hex : partialDerivative α p x =
        r ^ (n + 1) * partialDerivative α (translateBump (k + 1)) x := by
      simpa [p, α] using
        partial_smul_scale (translateBump (k + 1)) (translateBump_smooth _) (r ^ (n + 1)) 1 j x
    rw [hex, norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hrp.le _), ← mul_assoc]
    by_cases hx : x ∈ cells (k + 1)
    · have hdist : dist x (center (k + 1)) ≤ radius := hx
      have hh := dist_triangle (center (k + 1)) x (0 : Domain 1)
      rw [dist_zero_right, dist_zero_right, norm_center, dist_comm (center (k + 1)) x] at hh
      have hxnorm : r ≤ 1 + ‖x‖ := by dsimp [r, radius] at *; linarith
      have hΦ := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
        (m := (n + 2, 0)) (k := n + 2) (n := 0) le_rfl le_rfl φ x
      have hΦ' : r ^ (n + 2) * ‖φ x‖ ≤ B :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrp.le hxnorm _) (norm_nonneg _)).trans
          (by simpa [B] using hΦ)
      have hrB : ‖φ x‖ * r ^ (n + 1) ≤ B / r := by
        apply (le_div_iff₀ hrp).2
        rw [show n + 2 = (n + 1) + 1 by omega, pow_succ] at hΦ'
        calc
          ‖φ x‖ * r ^ (n + 1) * r = r ^ (n + 1) * r * ‖φ x‖ := by ring
          _ ≤ B := hΦ'
      exact (mul_le_mul hrB (hpre x) (norm_nonneg _) (div_nonneg hB hrp.le)).trans_eq (by ring)
    · have hev : translateBump (k + 1) =ᶠ[𝓝 x] 0 := by
        have hnb := Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx
        filter_upwards [hnb] with y hy using translateBump_zero hy
      have hz : partialDerivative α (translateBump (k + 1)) x = 0 := by
        rw [partial_congr hev]
        simp [partialDerivative]
      rw [hz, norm_zero, mul_zero]
      exact div_nonneg (mul_nonneg hB hL) hrp.le
  have hhigh (x : Domain 1) : ‖φ x * partialDerivative α q x‖ ≤ (A * H) / r := by
    have hx : partialDerivative α q x =
        ((r ^ (n + 1))⁻¹ * r ^ j) * partialDerivative α (highBump (n + 2)) (r • x) :=
      partial_smul_scale _ (highBump_smooth _) _ _ _ _
    have hk : (r ^ (n + 1))⁻¹ * r ^ j ≤ 1 / r := by
      have hpow : r ^ j ≤ r ^ n := pow_le_pow_right₀ hr hj
      refine (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq ?_
      rw [pow_succ]
      field_simp
    rw [hx, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (r ^ (n + 1))⁻¹ * r ^ j)]
    exact (mul_le_mul (hφ x) (mul_le_mul hk (hqre _) (norm_nonneg _) (by positivity))
      (mul_nonneg (by positivity) (norm_nonneg _)) hA).trans_eq (by ring)
  rw [testElt_val]
  unfold wp
  rw [eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun x => ?_)
  change ‖φ x * partialDerivative α (p + q) x‖ ≤ (B * L + A * H) / r
  rw [partial_add α hp hq, mul_add, add_div]
  exact (norm_add_le _ _).trans (add_le_add (hpeak x) (hhigh x))

private theorem smooth_zero : ContDiff ℝ ∞ (0 : Domain 1 → ℝ) := contDiff_const

private noncomputable def zeroElt : ModeratelyIncreasing 1 := by
  refine ⟨0, smooth_zero, fun α => ⟨0, ?_⟩⟩
  have h : (fun x : Domain 1 =>
      (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ ^ (0 : ℕ) * partialDerivative α 0 x) = 0 := by
    funext x
    simp [partialDerivative]
  rw [h, eLpNorm_zero]
  exact ENNReal.zero_lt_top

private theorem eventually_basic_at_zero (φ : SchwartzMap (Domain 1) ℝ) (α : Fin 1 → ℕ)
    (f : ModeratelyIncreasing 1) (ε : ℝ)
    (hε : 0 < ε) (h₀ : zeroElt ∈ seminormBall φ α f ε) :
    ∀ᶠ n in Filter.atTop, ∀ᶠ k in Filter.atTop, testElt n k ∈ seminormBall φ α f ε := by
  let j := α 0
  have ha : α = fun _ => j := funext fun i => congrArg α (Subsingleton.elim i 0)
  rw [ha] at h₀ ⊢
  let w := wp φ (fun _ : Fin 1 => j) (0 - f.val)
  have hw : w < ENNReal.ofReal ε := h₀
  have hwt : w ≠ ⊤ := (hw.trans ENNReal.ofReal_lt_top).ne
  let δ := ε - w.toReal
  have hδ : 0 < δ := by
    have hh := (ENNReal.toReal_lt_toReal hwt ENNReal.ofReal_ne_top).2 hw
    simpa [δ, ENNReal.toReal_ofReal hε.le, sub_pos] using hh
  have hw_eq : ENNReal.ofReal δ + w = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hwt, ← ENNReal.ofReal_add hδ.le ENNReal.toReal_nonneg]
    congr 1
    dsimp [δ]
    ring
  filter_upwards [Filter.eventually_ge_atTop j] with n hn
  obtain ⟨C, hC, hCb⟩ := row_wp_bound φ n j hn
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (C / δ)
  filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
  let r : ℝ := ((k + 1 : ℕ) : ℝ)
  have hr : 0 < r := by positivity
  have hk' : (k₀ : ℝ) ≤ r := by
    dsimp only [r]
    exact_mod_cast hk.trans (Nat.le_succ k)
  have hl : C / r < δ := by
    apply (div_lt_iff₀ hr).2
    exact (mul_comm r δ) ▸ (div_lt_iff₀ hδ).1 (hk₀.trans_le hk')
  have hp := (hCb k).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).2 hl)
  have hh := wp_add φ (fun _ : Fin 1 => j) (testElt n k).property.1 (smooth_zero.sub f.property.1)
  have he : (testElt n k).val + (0 - f.val) = (testElt n k).val - f.val := by abel
  change wp φ (fun _ : Fin 1 => j) ((testElt n k).val + (0 - f.val)) ≤
    wp φ (fun _ : Fin 1 => j) (testElt n k).val + w at hh
  rw [he] at hh
  change wp φ (fun _ : Fin 1 => j) ((testElt n k).val - f.val) < ENNReal.ofReal ε
  refine hh.trans_lt ?_
  rw [← hw_eq]
  exact ENNReal.add_lt_add_right hwt hp

private theorem in_closure_sparse :
    @closure _ (moderateTopology 1) sparseSet zeroElt := by
  let _ := moderateTopology 1
  apply mem_closure_iff_nhds.mpr
  intro t ht
  obtain ⟨s, hst, hs, hzero⟩ := mem_nhds_iff.mp ht
  have hnested : ∀ᶠ n in Filter.atTop, ∀ᶠ k in Filter.atTop, testElt n k ∈ s := by
    clear hst ht t
    revert hzero
    change TopologicalSpace.GenerateOpen
      {s | ∃ (φ : SchwartzMap (Domain 1) ℝ) (α : Fin 1 → ℕ)
        (f : ModeratelyIncreasing 1) (ε : ℝ), 0 < ε ∧ s = seminormBall φ α f ε} s at hs
    induction hs with
    | basic s hs =>
      intro hzero
      obtain ⟨φ, α, f, ε, hε, rfl⟩ := hs
      exact eventually_basic_at_zero φ α f ε hε hzero
    | univ =>
      intro _
      exact Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun k => Set.mem_univ _
    | inter s t hs ht ihs iht =>
      intro hzero
      filter_upwards [ihs hzero.1, iht hzero.2] with n hn hm
      filter_upwards [hn, hm] with k hk hs using ⟨hk, hs⟩
    | sUnion S h ih =>
      intro hzero
      obtain ⟨s, hs, hm⟩ := Set.mem_sUnion.1 hzero
      filter_upwards [ih s hs hm] with n hn
      filter_upwards [hn] with k hk using Set.mem_sUnion.2 ⟨s, hs, hk⟩
  obtain ⟨n, hn⟩ := hnested.exists
  obtain ⟨k, hk, hs⟩ := (hn.and (Filter.eventually_ge_atTop n)).exists
  exact ⟨testElt n k, hst hk, ⟨n, k, hs, rfl⟩⟩

/-- The diagonal family of smooth compactly supported functions is compactly closed
but accumulates at zero in the Schwartz seminorm topology. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416879.main) := by
  intro H
  let _ := moderateTopology 1
  let _ := moderateT1 1
  have hn : zeroElt ∉ sparseSet := by
    rintro ⟨n, k, hnk, he⟩
    have hv := far_test n k
    rw [he] at hv
    change 0 = ((k + 1 : ℕ) : ℝ) ^ (n + 1) at hv
    exact (ne_of_gt (by positivity : 0 < ((k + 1 : ℕ) : ℝ) ^ (n + 1))) hv.symm
  exact (not_compactly_generated_of_finite_intersections in_closure_sparse hn
    (fun _ hc => finite_in_compact hc)) (H 1)
