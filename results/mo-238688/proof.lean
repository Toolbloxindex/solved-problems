import OMAStatements.S_mo_238688

namespace OMA.JordanDistance

open Set Filter
open scoped Topology RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)

lemma periodicRepresentative {γ : ℝ → Space} {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic γ T) (a t : ℝ) :
    ∃ (r : ℝ) (n : ℤ), r ∈ Ico a (a + T) ∧ t = r + (n : ℝ) * T ∧ γ t = γ r := by
  let n : ℤ := ⌊(t - a) / T⌋
  let r : ℝ := t - (n : ℝ) * T
  have hlo : (n : ℝ) * T ≤ t - a :=
    (le_div_iff₀ hT).mp (Int.floor_le _)
  have hhi : t - a < ((n : ℝ) + 1) * T :=
    (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
  have ht : t = r + (n : ℝ) * T := by dsimp [r]; ring
  refine ⟨r, n, ⟨?_, ?_⟩, ht, ?_⟩
  · dsimp [r]; linarith
  · dsimp [r]; linarith
  · calc
      γ t = γ (r + (n : ℝ) * T) := congrArg γ ht
      _ = γ r := (hp.int_mul n) r

lemma periodicLocalInjectivity {γ : ℝ → Space} {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic γ T) (hi : InjOn γ (Ico 0 T))
    {u v : ℝ} (huv : |u - v| < T) (heq : γ u = γ v) : u = v := by
  obtain ⟨r, m, hr, hur, hγu⟩ := periodicRepresentative hT hp 0 u
  obtain ⟨s, n, hs, hvs, hγv⟩ := periodicRepresentative hT hp 0 v
  have hrs : r = s :=
    hi (by simpa only [zero_add] using hr) (by simpa only [zero_add] using hs)
      (hγu.symm.trans (heq.trans hγv))
  obtain ⟨hl, hh⟩ := abs_lt.mp huv
  have hmn : m = n := by
    rcases lt_trichotomy m n with h | h | h
    · have hcast : (m : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast (show m + 1 ≤ n by omega)
      have := mul_le_mul_of_nonneg_right hcast hT.le
      exfalso
      linarith only [this, hur, hvs, hrs, hl]
    · exact h
    · have hcast : (n : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast (show n + 1 ≤ m by omega)
      have := mul_le_mul_of_nonneg_right hcast hT.le
      exfalso
      linarith only [this, hur, hvs, hrs, hh]
  rw [hur, hvs, hrs, hmn]

lemma periodicRange {γ : ℝ → Space} {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic γ T) (a : ℝ) :
    range γ = γ '' Icc a (a + T) := by
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    obtain ⟨r, _, hr, _, htr⟩ := periodicRepresentative hT hp a t
    exact ⟨r, ⟨hr.1, hr.2.le⟩, htr.symm⟩
  · exact image_subset_range _ _

lemma localizeMinimizers {γ : ℝ → Space} {T : ℝ} (hT : 0 < T)
    (hγ : Continuous γ) (hp : Function.Periodic γ T) (hi : InjOn γ (Ico 0 T))
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 (γ a), ∀ y ∈ range γ, dist x y = Metric.infDist x (range γ) →
      ∃ t ∈ Metric.ball a δ, γ t = y := by
  let J := Icc (a - T / 2) (a - T / 2 + T)
  let bad := γ '' (J \ Metric.ball a δ)
  have hbad : IsClosed bad := ((isCompact_Icc.diff Metric.isOpen_ball).image hγ).isClosed
  have ha : γ a ∈ badᶜ := by
    rintro ⟨t, ⟨htJ, htδ⟩, ht⟩
    have hab : |t - a| < T := by
      apply abs_lt.mpr
      exact ⟨by linarith [htJ.1], by linarith [htJ.2]⟩
    have := periodicLocalInjectivity hT hp hi hab ht
    subst t
    exact htδ (Metric.mem_ball_self hδ)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hbad.isOpen_compl (γ a) ha
  filter_upwards [Metric.ball_mem_nhds (γ a) (show 0 < ε / 2 by positivity)] with x hx y hy hm
  obtain ⟨t, htJ, ht⟩ := (periodicRange hT hp (a - T / 2)).le hy
  refine ⟨t, ?_, ht⟩
  by_contra htδ
  have hnear : dist y (γ a) < ε := by
    rw [Metric.mem_ball] at hx
    have hbound := Metric.infDist_le_dist_of_mem (x := x) (mem_range_self (f := γ) a)
    have htri := dist_triangle y x (γ a)
    rw [dist_comm y x, hm] at htri
    linarith
  exact hball hnear ⟨t, ⟨htJ, htδ⟩, ht⟩

noncomputable def normal (γ : ℝ → Space) (p : Space × ℝ) : ℝ :=
  inner ℝ (γ p.2 - p.1) (deriv γ p.2)

lemma normalBranch {γ : ℝ → Space} (hγ : ContDiff ℝ 3 γ) (a : ℝ)
    (hreg : deriv γ a ≠ 0) :
    ∃ g : Space → ℝ, ContDiffAt ℝ 2 g (γ a) ∧
      ∀ᶠ p in 𝓝 (γ a, a), normal γ p = 0 → p.2 = g p.1 := by
  let c := ‖deriv γ a‖ ^ 2
  have hc : c ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hreg)
  have hγ₂ : ContDiff ℝ 2 γ := hγ.of_le (by norm_num)
  have hdγ : ContDiff ℝ 2 (deriv γ) := (hγ.of_le (by norm_num)).deriv'
  have hF : ContDiffAt ℝ 2 (normal γ) (γ a, a) := by
    have H : ContDiff ℝ 2 (normal γ) :=
      ((hγ₂.comp contDiff_snd).sub contDiff_fst).inner ℝ (hdγ.comp contDiff_snd)
    exact H.contDiffAt
  have hbase : normal γ (γ a, a) = 0 := by simp [normal]
  let L : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  have hcoeff : fderiv ℝ (normal γ) (γ a, a) ∘SL
      ContinuousLinearMap.inr ℝ Space ℝ = L := by
    have hin : HasFDerivAt (fun t => (γ a, t)) (ContinuousLinearMap.inr ℝ Space ℝ) a :=
      (hasFDerivAt_const (γ a) a).prodMk (hasFDerivAt_id a)
    have hcomp := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp a hin
    have hγa := ((hγ₂.differentiable (by norm_num) a).hasDerivAt.sub_const (γ a)).hasFDerivAt
    have hda := (hdγ.differentiable (by norm_num) a).hasFDerivAt
    have hslice := hγa.inner ℝ hda
    rw [← hcomp.fderiv]
    change fderiv ℝ (fun t => inner ℝ (γ t - γ a) (deriv γ t)) a = L
    rw [hslice.fderiv]
    ext
    simp [L, c, fderivInnerCLM_apply]
  have hinv : (fderiv ℝ (normal γ) (γ a, a) ∘SL
      ContinuousLinearMap.inr ℝ Space ℝ).IsInvertible := by
    rw [hcoeff]
    let e : ℝ ≃L[ℝ] ℝ :=
      { toLinearEquiv :=
        { toLinearMap := L.toLinearMap
          invFun := fun u => c⁻¹ * u
          left_inv := by
            intro u
            change c⁻¹ * (c * u) = u
            field_simp
          right_inv := by
            intro u
            change c * (c⁻¹ * u) = u
            field_simp }
        continuous_toFun := L.continuous
        continuous_invFun := continuous_const.mul continuous_id }
    first | exact e.isInvertible | exact ⟨e, rfl⟩
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  refine ⟨hF.implicitFunction hn hinv, hF.contDiffAt_implicitFunction hn hinv, ?_⟩
  filter_upwards [hF.eventually_apply_eq_iff_implicitFunction hn hinv] with p hp hz
  exact (hp.mp (hz.trans hbase.symm)).symm

lemma normal_of_minimizer {γ : ℝ → Space} (hγ : Differentiable ℝ γ) {x : Space}
    {t : ℝ} (ht : dist x (γ t) = Metric.infDist x (range γ)) :
    normal γ (x, t) = 0 := by
  let q : ℝ → Space := fun s => γ s - x
  have hq : HasDerivAt q (deriv γ t) t := (hγ t).hasDerivAt.sub_const x
  have hmin : IsLocalMin (fun s => inner ℝ (q s) (q s)) t := by
    apply Filter.Eventually.of_forall
    intro s
    simp only [real_inner_self_eq_norm_sq, q, ← dist_eq_norm, dist_comm (γ _) x]
    have hbound := Metric.infDist_le_dist_of_mem (x := x) (mem_range_self (f := γ) s)
    rw [← ht] at hbound
    gcongr
  have h := hmin.hasDerivAt_eq_zero (hq.hasFDerivAt.inner ℝ hq.hasFDerivAt).hasDerivAt
  simp [fderivInnerCLM_apply, real_inner_comm] at h
  change inner ℝ (q t) (deriv γ t) = 0
  exact (real_inner_comm _ _).trans h

lemma squaredDistanceHessian {U : Set Space} (hU : IsOpen U)
    {π : Space → Space} (hπ : ContDiffOn ℝ 2 π U) {f : Space → ℝ}
    (hf : ContDiffOn ℝ 2 f U)
    (heq : EqOn f (fun y => inner ℝ (y - π y) (y - π y)) U)
    {x : Space} (hx : x ∈ U) (v w : Space) :
    fderiv ℝ (fderiv ℝ f) x v w =
      -2 * inner ℝ (fderiv ℝ (fderiv ℝ π) x v w) (x - π x) +
        2 * inner ℝ (w - fderiv ℝ π x w) (v - fderiv ℝ π x v) := by
  let Q : Space → Space := fun y => y - π y
  let A : Space → Space →L[ℝ] Space :=
    (fun _ => ContinuousLinearMap.id ℝ Space) - fderiv ℝ π
  have hQ (y : Space) (hy : y ∈ U) : HasFDerivAt Q (A y) y := by
    have hπy := (hπ y hy).contDiffAt (hU.mem_nhds hy)
    exact (hasFDerivAt_id y).sub (hπy.differentiableAt (by norm_num)).hasFDerivAt
  have hfirst : (fun y => fderiv ℝ f y w) =ᶠ[𝓝 x]
      (fun y => 2 * inner ℝ (A y w) (Q y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have H : f =ᶠ[𝓝 y] fun z => inner ℝ (Q z) (Q z) :=
      Filter.Eventually.mono (hU.mem_nhds hy) fun z hz => heq hz
    rw [H.fderiv_eq, ((hQ y hy).inner ℝ (hQ y hy)).fderiv]
    simp [fderivInnerCLM_apply, real_inner_comm, two_mul]
  have hπ₂ := (hπ x hx).contDiffAt (hU.mem_nhds hx)
  have hf₂ := (hf x hx).contDiffAt (hU.mem_nhds hx)
  have hπD : DifferentiableAt ℝ (fderiv ℝ π) x :=
    (hπ₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA : HasFDerivAt A (- fderiv ℝ (fderiv ℝ π) x) x := by
    simpa only [A, zero_sub] using
      (hasFDerivAt_const (ContinuousLinearMap.id ℝ Space) x).sub hπD.hasFDerivAt
  have hAw := hA.clm_apply (hasFDerivAt_const w x)
  have hEval := hfD.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have hsecond := (hAw.inner ℝ (hQ x hx)).const_mul 2
  have H := DFunLike.congr_fun
    (hEval.fderiv.symm.trans (hfirst.fderiv_eq.trans hsecond.fderiv)) v
  simpa [Q, A, fderivInnerCLM_apply, real_inner_comm, inner_neg_left, mul_add, add_comm] using H

end OMA.JordanDistance

open Set Filter OMA.JordanDistance
open scoped Topology RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_238688.main := by
  intro γ T hT hγ hperiod hinj hreg
  classical
  have hcompact : IsCompact (range γ) := by
    rw [periodicRange hT hperiod 0]
    exact isCompact_Icc.image hγ.continuous
  have hnonempty : (range γ).Nonempty := ⟨γ 0, mem_range_self 0⟩
  have hnearest (x : Space) : ∃ y ∈ range γ, dist x y = Metric.infDist x (range γ) := by
    obtain ⟨y, hy, hmin⟩ :=
      hcompact.exists_isMinOn hnonempty (continuous_const.dist continuous_id).continuousOn
    exact ⟨y, hy, le_antisymm ((Metric.le_infDist hnonempty).2 fun _ hz => hmin hz)
      (Metric.infDist_le_dist_of_mem hy)⟩
  choose π hmem hdist using hnearest
  let good := {x : Space | (∀ y ∈ range γ, dist x y = Metric.infDist x (range γ) → y = π x) ∧
    ContDiffAt ℝ 2 π x}
  let U := interior good
  have hU : IsOpen U := isOpen_interior
  have hsubset : range γ ⊆ U := by
    rintro _ ⟨a, rfl⟩
    rw [show U = interior good from rfl, mem_interior_iff_mem_nhds]
    obtain ⟨g, hg, hroot⟩ := normalBranch hγ a (hreg a)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hroot
    have hl : ∀ᶠ x in 𝓝 (γ a), ∀ y ∈ range γ,
        dist x y = Metric.infDist x (range γ) → y = γ (g x) := by
      filter_upwards [localizeMinimizers hT hγ.continuous hperiod hinj a hδ,
        Metric.ball_mem_nhds (γ a) hδ] with x hloc hx y hy hymin
      obtain ⟨t, ht, hty⟩ := hloc y hy hymin
      have hp : (x, t) ∈ Metric.ball (γ a, a) δ := by
        change dist (x, t) (γ a, a) < δ
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hx, ht⟩
      have hz := normal_of_minimizer (hγ.differentiable (by norm_num))
        (t := t) (by simpa only [hty] using hymin)
      have htg : t = g x := hball hp hz
      exact hty.symm.trans (congrArg γ htg)
    have hEq : π =ᶠ[𝓝 (γ a)] γ ∘ g :=
      hl.mono fun x h => h (π x) (hmem x) (hdist x)
    have hg₂ : ContDiffAt ℝ 2 (γ ∘ g) (γ a) :=
      (hγ.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).contDiffAt.comp (γ a) hg
    change ∀ᶠ x in 𝓝 (γ a), x ∈ good
    filter_upwards [hl, hg₂.eventually (by norm_num), hEq.eventuallyEq_nhds] with x h hx hloc
    exact ⟨fun y hy hymin => (h y hy hymin).trans (h (π x) (hmem x) (hdist x)).symm,
      hx.congr_of_eventuallyEq hloc⟩
  have huniq : U ⊆ good := interior_subset
  have hπ₂ : ContDiffOn ℝ 2 π U := fun x hx => (huniq hx).2.contDiffWithinAt
  let f : Space → ℝ := fun y => Metric.infDist y (range γ) ^ 2
  have heq : EqOn f (fun y => inner ℝ (y - π y) (y - π y)) U := by
    intro y hy
    change Metric.infDist y (range γ) ^ 2 = inner ℝ (y - π y) (y - π y)
    rw [← hdist y, dist_eq_norm, real_inner_self_eq_norm_sq]
  have hQ : ContDiffOn ℝ 2 (fun y => y - π y) U := contDiffOn_id.sub hπ₂
  have hf₂ : ContDiffOn ℝ 2 f U := (hQ.inner ℝ hQ).congr heq
  exact ⟨U, π, hU, hsubset, fun x hx => ⟨hmem x, hdist x, (huniq hx).1⟩,
    hπ₂, hf₂, fun x hx v w => squaredDistanceHessian hU hπ₂ hf₂ heq hx v w⟩
