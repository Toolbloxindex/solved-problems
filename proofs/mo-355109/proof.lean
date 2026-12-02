import OMAStatements.S_mo_355109

open Set MeasureTheory Filter OMA.S_mo_355109
open scoped ENNReal NNReal ContDiff Topology BigOperators

namespace MO355109

noncomputable section

abbrev E := Ambient 1

-- Identify the Euclidean line with the real line by a measure-preserving isometry.
def coord : E ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (EuclideanSpace.equiv (Fin 1) ℝ).toLinearEquiv.trans
    (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, abs_norm]

lemma coord_apply (x : E) : coord x = x 0 := rfl

abbrev P : E →L[ℝ] ℝ := coord.toContinuousLinearEquiv.toContinuousLinearMap

lemma coord_single : coord (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 := by
  simp [coord_apply]

def domain : Set E := coord ⁻¹' Ioo (0 : ℝ) 1

abbrev μ : Measure E := volume.restrict domain

lemma domain_open : IsOpen domain := isOpen_Ioo.preimage coord.continuous

lemma domain_volume : volume domain = 1 := by
  change volume (coord ⁻¹' Ioo (0 : ℝ) 1) = 1
  rw [coord.measurePreserving.measure_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo]
  norm_num

lemma mu_univ : μ univ = 1 := by
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, domain_volume]

instance : IsFiniteMeasure μ := ⟨by rw [mu_univ]; exact ENNReal.one_lt_top⟩

lemma domain_compact : IsCompact (closure domain) := by
  change IsCompact (closure (coord.toHomeomorph ⁻¹' Ioo (0 : ℝ) 1))
  rw [← coord.toHomeomorph.preimage_closure, closure_Ioo zero_ne_one,
    coord.toHomeomorph.isCompact_preimage]
  exact isCompact_Icc

lemma domain_smooth : IsSmoothBoundedDomain domain := by
  refine ⟨domain_open, coord.toHomeomorph.isConnected_preimage.mpr
    (isConnected_Ioo zero_lt_one), domain_compact.isBounded.subset subset_closure, ?_⟩
  intro x hx
  change x ∈ frontier (coord.toHomeomorph ⁻¹' Ioo (0 : ℝ) 1) at hx
  rw [← coord.toHomeomorph.preimage_frontier, frontier_Ioo zero_lt_one] at hx
  change coord x ∈ ({0, 1} : Set ℝ) at hx
  rcases (show coord x = 0 ∨ coord x = 1 from by simpa using hx) with h | h
  · refine ⟨coord ⁻¹' Iio 1, isOpen_Iio.preimage coord.continuous, ?_,
      fun y => 0 - P y, ?_, ?_, ?_, ?_⟩
    · change coord x < 1
      rw [h]
      norm_num
    · exact (contDiff_const.sub P.contDiff).contDiffOn
    · change 0 - coord x = 0
      rw [h, sub_zero]
    · rw [(P.hasFDerivAt.const_sub (0 : ℝ)).fderiv]
      intro he
      have hh := DFunLike.congr_fun he (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      change -coord (EuclideanSpace.single 0 1) = 0 at hh
      rw [coord_single] at hh
      norm_num at hh
    · ext y
      change ((0 < coord y ∧ coord y < 1) ∧ coord y < 1) ↔
        (coord y < 1 ∧ 0 - coord y < 0)
      constructor <;> rintro ⟨ha, hb⟩
      · exact ⟨hb, by linarith [ha.1]⟩
      · exact ⟨⟨by linarith, ha⟩, ha⟩
  · refine ⟨coord ⁻¹' Ioi 0, isOpen_Ioi.preimage coord.continuous, ?_,
      fun y => P y - 1, ?_, ?_, ?_, ?_⟩
    · change 0 < coord x
      rw [h]
      norm_num
    · exact (P.contDiff.sub contDiff_const).contDiffOn
    · change coord x - 1 = 0
      rw [h, sub_self]
    · rw [(P.hasFDerivAt.sub_const (1 : ℝ)).fderiv]
      intro he
      have hh := DFunLike.congr_fun he (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      change coord (EuclideanSpace.single 0 1) = 0 at hh
      rw [coord_single] at hh
      norm_num at hh
    · ext y
      change ((0 < coord y ∧ coord y < 1) ∧ 0 < coord y) ↔
        (0 < coord y ∧ coord y - 1 < 0)
      constructor <;> rintro ⟨ha, hb⟩
      · exact ⟨hb, by linarith [ha.2]⟩
      · exact ⟨⟨ha, by linarith⟩, ha⟩

-- The k positive intervals are disjoint and lie within distance (k + 1)⁻¹ of zero.
def step (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹ / (3 * ((k : ℝ) + 1))

lemma step_pos (k : ℕ) : 0 < step k := by unfold step; positivity

def a (k : ℕ) (i : Fin k) : ℝ := (3 * (i.val : ℝ) + 2) * step k

def bump (c r : ℝ) (hr : 0 < r) : ContDiffBump c :=
  ⟨r / 2, r, by positivity, by linarith⟩

abbrev gap (k : ℕ) (i : Fin k) : ContDiffBump (a k i + 3 * step k / 4) :=
  bump _ (3 * step k / 4) (by have := step_pos k; positivity)

abbrev test (k : ℕ) (i : Fin k) : ContDiffBump (a k i) :=
  bump _ (step k) (step_pos k)

def raw (k : ℕ) (t : ℝ) : ℝ := ∑ i : Fin k, gap k i t

lemma raw_nonneg (k : ℕ) (t : ℝ) : 0 ≤ raw k t :=
  Finset.sum_nonneg fun i _ => (gap k i).nonneg

lemma raw_smooth (k : ℕ) : ContDiff ℝ ∞ (raw k) :=
  ContDiff.sum fun i _ => (gap k i).contDiff

lemma gap_support (k : ℕ) (i : Fin k) :
    Function.support (gap k i) = Ioo (a k i) (a k i + 3 * step k / 2) := by
  rw [(gap k i).support_eq]
  ext t
  change dist t (a k i + 3 * step k / 4) < 3 * step k / 4 ↔
    a k i < t ∧ t < a k i + 3 * step k / 2
  rw [Real.dist_eq, abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

lemma test_tsupport (k : ℕ) (i : Fin k) :
    tsupport (test k i) = Icc (a k i - step k) (a k i + step k) := by
  rw [(test k i).tsupport_eq]
  ext t
  change dist t (a k i) ≤ step k ↔ a k i - step k ≤ t ∧ t ≤ a k i + step k
  rw [Real.dist_eq, abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

lemma test_left_pos (k : ℕ) (i : Fin k) : 0 < a k i - step k := by
  have hs := step_pos k
  have hi : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  unfold a
  nlinarith [mul_nonneg hi hs.le]

lemma gap_right_lt (k : ℕ) (i : Fin k) : a k i + 3 * step k / 2 < ((k : ℝ) + 1)⁻¹ := by
  have hs := step_pos k
  have hi : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
  have hscale : (3 * ((k : ℝ) + 1)) * step k = ((k : ℝ) + 1)⁻¹ := by
    unfold step
    have hk : (3 * ((k : ℝ) + 1)) ≠ 0 := by positivity
    field_simp [hk]
  unfold a
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) hs.le]

lemma test_right_lt_one (k : ℕ) (i : Fin k) : a k i + step k < 1 :=
  (show a k i + step k < ((k : ℝ) + 1)⁻¹ from by
    linarith [gap_right_lt k i, step_pos k]).trans_le (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))

lemma separates (k : ℕ) {i j : Fin k} (h : i < j) :
    a k i + 3 * step k / 2 < a k j - step k := by
  have hs := step_pos k
  have hnat : i.val + 1 ≤ j.val := h
  have hreal : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hnat
  unfold a
  nlinarith [mul_nonneg (sub_nonneg.mpr hreal) hs.le]

lemma raw_eq_zero (k : ℕ) (t : ℝ)
    (ht : ∀ i : Fin k, t ∉ Ioo (a k i) (a k i + 3 * step k / 2)) : raw k t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hn := ht i
  rw [← gap_support] at hn
  simpa [Function.mem_support] using hn

lemma raw_pos (k : ℕ) (i : Fin k) {t : ℝ}
    (ht : t ∈ Ioo (a k i) (a k i + 3 * step k / 2)) : 0 < raw k t := by
  rw [← gap_support] at ht
  exact (lt_of_le_of_ne (gap k i).nonneg (Ne.symm ht)).trans_le
    (Finset.single_le_sum (fun j _ => (gap k j).nonneg) (Finset.mem_univ i))

abbrev unitVec : E := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

def dx (u : E → ℝ) (x : E) : ℝ := fderiv ℝ u x unitVec

lemma zero_outside {X Y : Type*} [TopologicalSpace X] [Zero Y] {v : X → Y}
    {x : X} (hx : x ∉ tsupport v) : v x = 0 := by
  by_contra h
  exact hx (subset_closure (show x ∈ Function.support v from h))

lemma dx_smooth {u : E → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (dx u) := by
  have hh : ContDiff ℝ ((∞ : ℕ∞ω) + 1) u := by simpa using hu
  exact ((contDiff_succ_iff_fderiv.mp hh).2.2).clm_apply contDiff_const

lemma smooth_weak {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin 1) :
    IsWeakPartial domain i u (dx u) := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rintro η ⟨hη, hηc, hηΩ⟩
  change (∫ x in domain, u x * dx η x) = -(∫ x in domain, dx u x * η x)
  have hc : HasCompactSupport (dx η) :=
    (hηc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L unitVec) (by simp)
  have hzη : ∀ x ∉ domain, η x = 0 := fun x hx =>
    zero_outside (fun h => hx (hηΩ h))
  have hzd : ∀ x ∉ domain, dx η x = 0 := by
    intro x hx
    unfold dx
    rw [zero_outside (v := fderiv ℝ η) (fun h => hx (hηΩ (tsupport_fderiv_subset ℝ h)))]
    simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hzd x hx, mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hzη x hx, mul_zero])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((dx_smooth hu).continuous.mul hη.continuous).integrable_of_hasCompactSupport hηc.mul_left)
    ((hu.continuous.mul (dx_smooth hη).continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hu.continuous.mul hη.continuous).integrable_of_hasCompactSupport hηc.mul_left)
    (fun x _ => hu.differentiable (by simp) x)
    (fun x _ => hη.differentiable (by simp) x)

lemma dx_const_mul {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (c : ℝ) (x : E) :
    dx (fun y => c * u y) x = c * dx u x := by
  unfold dx
  rw [fderiv_const_mul (hu.differentiable (by simp) x) c]
  rfl

lemma ae_bound_one {v : E → ℝ} (h : ∀ x ∈ closure domain, ‖v x‖ ≤ 1) :
    ∀ᵐ x ∂μ, ‖v x‖ ≤ 1 :=
  (ae_restrict_mem domain_open.measurableSet).mono fun x hx => h x (subset_closure hx)

lemma lp_two_le_one {v : E → ℝ} (h : ∀ x ∈ closure domain, ‖v x‖ ≤ 1) :
    eLpNorm v 2 μ ≤ 1 := by
  calc
    _ ≤ μ univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal 1 :=
      eLpNorm_le_of_ae_bound (ae_bound_one h)
    _ = 1 := by rw [mu_univ]; simp

-- Positive rescaling bounds the first two derivatives while preserving the zero sets.
lemma normalize (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ ∞ (u k)) :
    ∃ c : ℕ → ℝ, (∀ k, 0 < c k) ∧
      UniformlyBoundedH2AndContinuous domain (fun k x => c k * u k x) := by
  have hu₁ k := dx_smooth (hu k)
  have hu₂ k := dx_smooth (hu₁ k)
  choose B₀ h₀ using fun k => domain_compact.exists_bound_of_continuousOn (hu k).continuous.continuousOn
  choose B₁ h₁ using fun k => domain_compact.exists_bound_of_continuousOn (hu₁ k).continuous.continuousOn
  choose B₂ h₂ using fun k => domain_compact.exists_bound_of_continuousOn (hu₂ k).continuous.continuousOn
  let S (k : ℕ) := |B₀ k| + |B₁ k| + |B₂ k| + 1
  have hS (k : ℕ) : 0 < S k := by unfold S; positivity
  let c (k : ℕ) := (S k)⁻¹
  have hc (k : ℕ) : 0 < c k := inv_pos.mpr (hS k)
  refine ⟨c, hc, (2 : ℝ≥0), ?_⟩
  intro k
  let v : E → ℝ := fun x => c k * u k x
  have hv : ContDiff ℝ ∞ v := contDiff_const.mul (hu k)
  have hv₁ := dx_smooth hv
  have hv₂ := dx_smooth hv₁
  have hscale {b : ℝ} (hb : ‖b‖ ≤ S k) : ‖c k * b‖ ≤ 1 := by
    rw [norm_mul, Real.norm_of_nonneg (hc k).le]
    exact (mul_le_mul_of_nonneg_left hb (hc k).le).trans_eq (inv_mul_cancel₀ (hS k).ne')
  have hvb (x : E) (hx : x ∈ closure domain) : ‖v x‖ ≤ 1 := by
    apply hscale
    refine (h₀ k x hx).trans ?_
    dsimp [S]
    linarith [le_abs_self (B₀ k), abs_nonneg (B₁ k), abs_nonneg (B₂ k)]
  have hv₁b (x : E) (hx : x ∈ closure domain) : ‖dx v x‖ ≤ 1 := by
    change ‖dx (fun y => c k * u k y) x‖ ≤ 1
    rw [dx_const_mul (hu k)]
    apply hscale
    refine (h₁ k x hx).trans ?_
    dsimp [S]
    linarith [abs_nonneg (B₀ k), le_abs_self (B₁ k), abs_nonneg (B₂ k)]
  have hv₂eq : dx v = fun y => c k * dx (u k) y := funext (dx_const_mul (hu k) _)
  have hv₂b (x : E) (hx : x ∈ closure domain) : ‖dx (dx v) x‖ ≤ 1 := by
    rw [hv₂eq, dx_const_mul (hu₁ k)]
    apply hscale
    refine (h₂ k x hx).trans ?_
    dsimp [S]
    linarith [abs_nonneg (B₀ k), abs_nonneg (B₁ k), le_abs_self (B₂ k)]
  refine ⟨hv.continuous.continuousOn, ?_, fun _ => dx v, fun _ _ => dx (dx v),
    MemLp.of_bound hv.continuous.aestronglyMeasurable 1 (ae_bound_one hvb),
    fun i => ⟨MemLp.of_bound hv₁.continuous.aestronglyMeasurable 1 (ae_bound_one hv₁b),
      smooth_weak hv i⟩,
    fun i j => ⟨MemLp.of_bound hv₂.continuous.aestronglyMeasurable 1 (ae_bound_one hv₂b),
      smooth_weak hv₁ j⟩, ?_⟩
  · intro x hx
    exact (hvb x hx).trans (by norm_num)
  · change eLpNorm v 2 μ ^ 2 + (∑ _ : Fin 1, eLpNorm (dx v) 2 μ ^ 2) +
      (∑ i : Fin 1, ∑ j : Fin 1, if i ≤ j then eLpNorm (dx (dx v)) 2 μ ^ 2 else 0) ≤
        (2 : ℝ≥0∞) ^ 2
    simp only [Fin.sum_univ_one, le_refl, if_true]
    calc
      _ ≤ (1 : ℝ≥0∞) ^ 2 + 1 ^ 2 + 1 ^ 2 := by
        exact add_le_add (add_le_add
          (pow_le_pow_left' (lp_two_le_one hvb) 2)
          (pow_le_pow_left' (lp_two_le_one hv₁b) 2))
          (pow_le_pow_left' (lp_two_le_one hv₂b) 2)
      _ ≤ _ := by norm_num

def chi (k : ℕ) : ℝ → ℝ :=
  {t | raw k t = 0}.indicator (fun _ => 1)

lemma chi_of_zero {k : ℕ} {t : ℝ} (h : raw k t = 0) : chi k t = 1 :=
  indicator_of_mem (show t ∈ {s | raw k s = 0} from h) _

lemma chi_of_pos {k : ℕ} {t : ℝ} (h : 0 < raw k t) : chi k t = 0 :=
  indicator_of_notMem (show t ∉ {s | raw k s = 0} from h.ne') _

lemma chi_measurable (k : ℕ) : Measurable (chi k) :=
  measurable_const.indicator ((measurableSet_singleton (0 : ℝ)).preimage
    (raw_smooth k).continuous.measurable)

lemma chi_bound (k : ℕ) (t : ℝ) : ‖chi k t‖ ≤ 1 := by
  by_cases h : raw k t = 0
  · rw [chi_of_zero h, norm_one]
  · rw [chi_of_pos (lt_of_le_of_ne (raw_nonneg k t) (Ne.symm h)), norm_zero]
    norm_num

def family (c : ℕ → ℝ) (k : ℕ) (x : E) : ℝ := c k * raw k (coord x)

lemma indicator_family {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (k : ℕ) (x : E) :
    zeroIndicator (family c k) x = chi k (coord x) := by
  unfold zeroIndicator chi
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, family, mul_eq_zero, (hc k).ne', false_or]

lemma weak_star {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) :
    ZeroIndicatorsWeakStarConverge domain (family c) := by
  have hm (k : ℕ) : Measurable (zeroIndicator (family c k)) := by
    have he : zeroIndicator (family c k) = chi k ∘ coord := funext (indicator_family hc k)
    rw [he]
    exact (chi_measurable k).comp coord.continuous.measurable
  have hb (k : ℕ) (x : E) : ‖zeroIndicator (family c k) x‖ ≤ 1 := by
    rw [indicator_family hc]
    exact chi_bound k (coord x)
  refine ⟨fun k => MemLp.of_bound (hm k).aestronglyMeasurable 1
    (Eventually.of_forall (hb k)), fun _ => 1, memLp_const _, ?_⟩
  intro g hg
  have hg' : Integrable g μ := hg.integrable (le_refl 1)
  simp only [one_mul]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
  · intro k
    exact (hm k).aestronglyMeasurable.mul hg'.aestronglyMeasurable
  · exact hg'.norm
  · intro k
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb k x)
  · refine (ae_restrict_mem domain_open.measurableSet).mono ?_
    intro x hx
    have hxpos : 0 < coord x := hx.1
    obtain ⟨N, hN⟩ := exists_nat_gt (coord x)⁻¹
    apply tendsto_atTop_of_eventually_const (i₀ := N)
    intro k hk
    have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
    have hlt : ((k : ℝ) + 1)⁻¹ < coord x :=
      inv_lt_of_inv_lt₀ hxpos (by linarith)
    rw [indicator_family hc, chi_of_zero, one_mul]
    apply raw_eq_zero
    intro i hi
    exact (not_lt_of_ge ((gap_right_lt k i).trans hlt).le) hi.2

def psi (k : ℕ) (t : ℝ) : ℝ := ∑ i : Fin k, test k i t

lemma psi_smooth (k : ℕ) : ContDiff ℝ ∞ (psi k) :=
  ContDiff.sum fun i _ => (test k i).contDiff

lemma test_disjoint {k : ℕ} {i j : Fin k} (hij : i ≠ j) {t : ℝ}
    (hi : t ∈ tsupport (test k i)) : t ∉ tsupport (test k j) := by
  rw [test_tsupport] at hi
  rw [test_tsupport]
  intro hj
  have hs := step_pos k
  rcases lt_or_gt_of_ne hij with h | h
  · have hsep := separates k h
    linarith [hi.2, hj.1]
  · have hsep := separates k h
    linarith [hj.2, hi.1]

lemma psi_bound (k : ℕ) (t : ℝ) : ‖psi k t‖ ≤ 1 := by
  classical
  by_cases h : ∃ i : Fin k, t ∈ tsupport (test k i)
  · obtain ⟨i, hi⟩ := h
    have he : psi k t = test k i t := by
      unfold psi
      exact Finset.sum_eq_single i (fun j _ hji => zero_outside (test_disjoint hji.symm hi))
        (fun hn => (hn (Finset.mem_univ _)).elim)
    rw [he, Real.norm_of_nonneg (test k i).nonneg]
    exact (test k i).le_one
  · have he : psi k t = 0 :=
      Finset.sum_eq_zero fun i _ => zero_outside (fun hi => h ⟨i, hi⟩)
    rw [he, norm_zero]
    norm_num

abbrev Q : ℝ →L[ℝ] E := coord.symm.toContinuousLinearEquiv.toContinuousLinearMap

def field (k : ℕ) (x : E) : E := Q (psi k (coord x))

lemma test_inside {k : ℕ} (i : Fin k) :
    tsupport (test k i) ⊆ Ioo (0 : ℝ) 1 := by
  rw [test_tsupport]
  intro t ht
  exact ⟨(test_left_pos k i).trans_le ht.1, ht.2.trans_lt (test_right_lt_one k i)⟩

lemma field_inside (k : ℕ) : tsupport (field k) ⊆ domain := by
  classical
  let K : Set E := ⋃ i : Fin k, coord ⁻¹' tsupport (test k i)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
    isClosed_closure.preimage coord.continuous
  have hsub : Function.support (field k) ⊆ K := by
    intro x hx
    by_contra hn
    have hz : psi k (coord x) = 0 := Finset.sum_eq_zero fun i _ =>
      zero_outside (fun hi => hn (mem_iUnion.mpr ⟨i, hi⟩))
    exact hx (by simp [field, hz])
  apply (closure_minimal hsub hK).trans
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact test_inside i hi

lemma field_smooth (k : ℕ) : ContDiff ℝ ∞ (field k) :=
  Q.contDiff.comp ((psi_smooth k).comp P.contDiff)

lemma field_compact (k : ℕ) : HasCompactSupport (field k) :=
  domain_compact.of_isClosed_subset isClosed_closure ((field_inside k).trans subset_closure)

lemma field_bound (k : ℕ) (x : E) : ‖field k x‖ ≤ 1 := by
  change ‖coord.symm (psi k (coord x))‖ ≤ 1
  rw [coord.symm.norm_map]
  exact psi_bound k (coord x)

lemma test_differentiable (k : ℕ) (i : Fin k) :
    Differentiable ℝ (test k i : ℝ → ℝ) :=
  (show ContDiff ℝ ∞ (test k i : ℝ → ℝ) from (test k i).contDiff).differentiable (by simp)

lemma field_div (k : ℕ) (x : E) :
    (∑ i : Fin 1, (fderiv ℝ (field k) x (EuclideanSpace.single i 1)) i) =
      ∑ i : Fin k, deriv (test k i) (coord x) := by
  have hψ := (((psi_smooth k).differentiable (by simp) (coord x)).hasDerivAt).comp_hasFDerivAt
    x P.hasFDerivAt
  have hf := Q.hasFDerivAt.comp x hψ
  rw [Fin.sum_univ_one]
  change coord (fderiv ℝ (field k) x unitVec) = _
  rw [show fderiv ℝ (field k) x = _ from hf.fderiv]
  change coord (coord.symm (deriv (psi k) (coord x) * coord unitVec)) = _
  rw [coord.apply_symm_apply, coord_single, mul_one]
  exact deriv_fun_sum fun i _ => test_differentiable k i (coord x)

lemma test_left_zero (k : ℕ) (i : Fin k) : test k i (a k i - step k) = 0 := by
  by_contra h
  have hm : a k i - step k ∈ Function.support (test k i) := h
  rw [(test k i).support_eq] at hm
  change dist (a k i - step k) (a k i) < step k at hm
  rw [Real.dist_eq, show a k i - step k - a k i = -step k by ring,
    abs_neg, abs_of_pos (step_pos k)] at hm
  exact (lt_irrefl _) hm

lemma test_center (k : ℕ) (i : Fin k) : test k i (a k i) = 1 :=
  (test k i).one_of_mem_closedBall (Metric.mem_closedBall_self (test k i).rIn_pos.le)

lemma raw_zero_on_left {k : ℕ} (i : Fin k) {t : ℝ}
    (ht : t ∈ Icc (a k i - step k) (a k i)) : raw k t = 0 := by
  apply raw_eq_zero
  intro j hj
  rcases lt_trichotomy j i with h | h | h
  · have hsep := separates k h
    exact (not_lt_of_ge (hsep.le.trans ht.1)) hj.2
  · subst j
    exact (not_lt_of_ge ht.2) hj.1
  · have hsep := separates k h
    have hs := step_pos k
    linarith [ht.2, hj.1]

lemma indicator_deriv (k : ℕ) (i : Fin k) :
    (fun t => chi k t * deriv (test k i) t) =
      (Icc (a k i - step k) (a k i)).indicator (deriv (test k i)) := by
  ext t
  by_cases ht : t ∈ Icc (a k i - step k) (a k i)
  · rw [indicator_of_mem ht, chi_of_zero (raw_zero_on_left i ht), one_mul]
  · rw [indicator_of_notMem ht]
    by_cases hts : t ∈ tsupport (test k i)
    · rw [test_tsupport] at hts
      have hleft : a k i < t := lt_of_not_ge (fun h => ht ⟨hts.1, h⟩)
      have hright : t < a k i + 3 * step k / 2 := by linarith [hts.2, step_pos k]
      rw [chi_of_pos (raw_pos k i ⟨hleft, hright⟩), zero_mul]
    · rw [zero_outside (fun hh => hts (tsupport_deriv_subset hh)), mul_zero]

lemma test_deriv_continuous (k : ℕ) (i : Fin k) : Continuous (deriv (test k i)) :=
  (show ContDiff ℝ ∞ (test k i : ℝ → ℝ) from (test k i).contDiff).continuous_deriv (by simp)

lemma test_integrable (k : ℕ) (i : Fin k) :
    Integrable (fun t => chi k t * deriv (test k i) t)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hd : Integrable (deriv (test k i)) volume :=
    (test_deriv_continuous k i).integrable_of_hasCompactSupport (test k i).hasCompactSupport.deriv
  exact hd.integrableOn.bdd_mul (chi_measurable k).aestronglyMeasurable
    (Eventually.of_forall (chi_bound k))

-- The indicator keeps the rising side of each test bump, whose derivative integrates to one.
lemma test_integral (k : ℕ) (i : Fin k) :
    (∫ t in Ioo (0 : ℝ) 1, chi k t * deriv (test k i) t) = 1 := by
  have hsub : Icc (a k i - step k) (a k i) ⊆ Ioo (0 : ℝ) 1 := by
    intro t ht
    apply test_inside i
    rw [test_tsupport]
    exact ⟨ht.1, ht.2.trans (by linarith [step_pos k])⟩
  rw [indicator_deriv, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc]
  simp only [inter_eq_left.mpr hsub]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [step_pos k]),
    intervalIntegral.integral_deriv_eq_sub (fun x _ => test_differentiable k i x)
      ((test_deriv_continuous k i).intervalIntegrable _ _),
    test_center, test_left_zero, sub_zero]

lemma variation_lower {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (k : ℕ) :
    ENNReal.ofReal (k : ℝ) ≤ bvNorm domain (zeroIndicator (family c k)) := by
  let φ : {φ : E → E // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ domain ∧ ∀ x, ‖φ x‖ ≤ 1} :=
    ⟨field k, (field_smooth k).of_le (by simp), field_compact k, field_inside k, field_bound k⟩
  have hval : (∫ x in domain, zeroIndicator (family c k) x *
      (∑ i : Fin 1, (fderiv ℝ φ.val x (EuclideanSpace.single i 1)) i)) = (k : ℝ) := by
    calc
      _ = ∫ x in domain, chi k (coord x) * (∑ i : Fin k, deriv (test k i) (coord x)) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change zeroIndicator (family c k) x *
            (∑ i : Fin 1, (fderiv ℝ (field k) x (EuclideanSpace.single i 1)) i) = _
          rw [indicator_family hc, field_div]
      _ = ∫ t in Ioo (0 : ℝ) 1, chi k t * (∑ i : Fin k, deriv (test k i) t) :=
        (coord.measurePreserving.restrict_preimage
          (s := Ioo (0 : ℝ) 1) measurableSet_Ioo).integral_comp
          coord.toMeasurableEquiv.measurableEmbedding
          (fun t => chi k t * ∑ i : Fin k, deriv (test k i) t)
      _ = ∑ i : Fin k, ∫ t in Ioo (0 : ℝ) 1, chi k t * deriv (test k i) t := by
        simp_rw [Finset.mul_sum]
        exact integral_finsetSum _ (fun i _ => test_integrable k i)
      _ = _ := by simp [test_integral]
  rw [← hval]
  unfold bvNorm
  exact (le_iSup (fun Φ : {φ : E → E // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ domain ∧ ∀ x, ‖φ x‖ ≤ 1} => ENNReal.ofReal (∫ x in domain,
          zeroIndicator (family c k) x *
            (∑ i : Fin 1, (fderiv ℝ Φ.val x (EuclideanSpace.single i 1)) i))) φ).trans
    (le_add_of_nonneg_left zero_le)

end

end MO355109

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355109.main) := by
  intro h
  obtain ⟨c, hc, hH⟩ := MO355109.normalize
    (fun k x => MO355109.raw k (MO355109.coord x))
    (fun k => (MO355109.raw_smooth k).comp MO355109.P.contDiff)
  have hpos : ∀ k, ∀ᵐ x ∂MO355109.μ, 0 ≤ MO355109.family c k x :=
    fun k => Eventually.of_forall fun x =>
      mul_nonneg (hc k).le (MO355109.raw_nonneg k (MO355109.coord x))
  obtain ⟨C, hC⟩ := h 1 (by omega) MO355109.domain MO355109.domain_smooth
    (MO355109.family c) ⟨hH, hpos, MO355109.weak_star hc⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (C : ℝ)
  have hb := (MO355109.variation_lower hc k).trans (hC k).2
  have hreal := ENNReal.toReal_mono (by simp : (C : ℝ≥0∞) ≠ ⊤) hb
  rw [ENNReal.toReal_ofReal (Nat.cast_nonneg _), ENNReal.coe_toReal] at hreal
  exact (not_lt_of_ge hreal) hk
