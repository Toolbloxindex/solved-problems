import OMAStatements.S_mo_479839

open Set Topology Filter OMA.S_mo_479839

namespace OMA.Mo479839

def coord (w : ℂ) (z : ℝ × ℂ) : ℝ × ℝ :=
  (z.1, (z.2 * starRingEnd ℂ w).im)

noncomputable def uncoord (w : ℂ) (r : ℝ × ℝ) : ℝ × ℂ :=
  (r.1, ((Real.sqrt (1 - r.2 ^ 2) : ℝ) + (r.2 : ℂ) * Complex.I) * w)

def facing (w : ℂ) (z : ℝ × ℂ) : Prop :=
  0 < (z.2 * starRingEnd ℂ w).re

theorem normSq_of_mem {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    Complex.normSq z = 1 := by
  rw [Metric.mem_sphere, dist_zero_right] at hz
  simp [Complex.normSq_eq_norm_sq, hz]

theorem mem_of_normSq {z : ℂ} (hz : Complex.normSq z = 1) :
    z ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  rw [Complex.normSq_eq_norm_sq] at hz
  nlinarith [norm_nonneg z]

theorem rot_self (w : ℂ) (hw : Complex.normSq w = 1) :
    w * starRingEnd ℂ w = 1 := by
  simp [Complex.mul_conj, hw]

theorem coord_contDiff (w : ℂ) : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (coord w) := by
  have h : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : ℝ × ℂ => z.2 * starRingEnd ℂ w) := by fun_prop
  exact contDiff_fst.prodMk (Complex.imCLM.contDiff.comp h)

theorem uncoord_continuous (w : ℂ) : Continuous (uncoord w) := by
  unfold uncoord
  fun_prop

theorem uncoord_contDiffAt (w : ℂ) {r : ℝ × ℝ} (hr : r.2 ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (uncoord w) r := by
  have hh : 0 < 1 - r.2 ^ 2 := by
    rcases hr with ⟨hl, hu⟩
    nlinarith [mul_pos (sub_pos.mpr hu) (by linarith : 0 < 1 + r.2)]
  have hs : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : ℝ × ℝ => Real.sqrt (1 - z.2 ^ 2)) r :=
    ContDiffAt.sqrt (by fun_prop) hh.ne'
  have h₁ := Complex.ofRealCLM.contDiff.contDiffAt.comp r hs
  have h₂ := Complex.ofRealCLM.contDiff.contDiffAt.comp r
    (contDiff_snd.contDiffAt (x := r) (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)))
  exact contDiff_fst.contDiffAt.prodMk ((h₁.add (h₂.mul contDiffAt_const)).mul contDiffAt_const)

theorem open_facing (w : ℂ) : IsOpen {z : ℝ × ℂ | facing w z} := by
  unfold facing
  exact isOpen_lt continuous_const (by fun_prop)

theorem facing_self {w : ℂ} (hw : Complex.normSq w = 1) (t : ℝ) :
    facing w (t, w) := by
  simp [facing, rot_self w hw]

theorem uncoord_coord {w : ℂ} (hw : Complex.normSq w = 1) {z : ℝ × ℂ}
    (hz : Complex.normSq z.2 = 1) (hp : facing w z) :
    uncoord w (coord w z) = z := by
  let v := z.2 * starRingEnd ℂ w
  have hv : Complex.normSq v = 1 := by
    simp [v, Complex.normSq_mul, hz, hw]
  have hvp : 0 < v.re := hp
  have hr : Real.sqrt (1 - v.im ^ 2) = v.re := by
    rw [Complex.normSq_apply] at hv
    have hh : 1 - v.im ^ 2 = v.re ^ 2 := by nlinarith
    rw [hh, Real.sqrt_sq_eq_abs, abs_of_pos hvp]
  have hc : ((Real.sqrt (1 - v.im ^ 2) : ℝ) + (v.im : ℂ) * Complex.I : ℂ) = v := by
    apply Complex.ext <;> simp [hr]
  change (z.1, ((Real.sqrt (1 - v.im ^ 2) : ℝ) + (v.im : ℂ) * Complex.I) * w) = z
  rw [hc]
  have he : v * w = z.2 := by
    calc
      v * w = z.2 * (w * starRingEnd ℂ w) := by simp only [v]; ring
      _ = z.2 := by rw [rot_self w hw, mul_one]
  rw [he]

theorem uncoord_props {w : ℂ} (hw : Complex.normSq w = 1) {r : ℝ × ℝ}
    (hr : r.2 ∈ Ioo (-1 : ℝ) 1) :
    Complex.normSq (uncoord w r).2 = 1 ∧ facing w (uncoord w r) ∧ coord w (uncoord w r) = r := by
  let u : ℂ := (Real.sqrt (1 - r.2 ^ 2) : ℝ) + (r.2 : ℂ) * Complex.I
  have hu₁ : u.re = Real.sqrt (1 - r.2 ^ 2) := by
    simp [u, Complex.add_re, Complex.mul_re]
  have hu₂ : u.im = r.2 := by simp [u, Complex.add_im, Complex.mul_im]
  have hh : 0 < 1 - r.2 ^ 2 := by
    rcases hr with ⟨hl, hu⟩
    nlinarith [mul_pos (sub_pos.mpr hu) (by linarith : 0 < 1 + r.2)]
  have he : (uncoord w r).2 * starRingEnd ℂ w = u := by
    change (u * w) * starRingEnd ℂ w = u
    rw [mul_assoc, rot_self w hw, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · change Complex.normSq (u * w) = 1
    rw [Complex.normSq_mul, hw, mul_one, Complex.normSq_apply, hu₁, hu₂]
    nlinarith [Real.sq_sqrt hh.le]
  · unfold facing
    rw [he, hu₁]
    exact Real.sqrt_pos.2 hh
  · change ((uncoord w r).1, ((uncoord w r).2 * starRingEnd ℂ w).im) = r
    rw [he, hu₂]
    rfl

theorem chart_extension {f : square → cylinder} (hs : smoothImmersion f) (p : square) :
    ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (U : Set (ℝ × ℝ)),
      IsOpen U ∧ p.val ∈ U ∧ U ⊆ e.source ∧
      (∀ q : square, q.val ∈ U →
        e q.val = coord (f p).val.2 (f q).val ∧ facing (f p).val.2 (f q).val) ∧
      ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) e U ∧
      Function.Injective (fderiv ℝ e p.val) := by
  obtain ⟨V, hVo, hpV, g, hg, hag, hgI⟩ := hs p
  let w := (f p).val.2
  have hw : Complex.normSq w = 1 := normSq_of_mem (f p).property.2
  have hgp : g p.val = (f p).val := hag p hpV
  have hgAt : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g p.val := hg.contDiffAt (hVo.mem_nhds hpV)
  let k := coord w ∘ g
  have hk : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) k V :=
    (coord_contDiff w).comp_contDiffOn hg
  have hpk : (k p.val).2 ∈ Ioo (-1 : ℝ) 1 := by
    change ((g p.val).2 * starRingEnd ℂ w).im ∈ Ioo (-1 : ℝ) 1
    rw [hgp]
    change (w * starRingEnd ℂ w).im ∈ Ioo (-1 : ℝ) 1
    rw [rot_self w hw]
    simp
  have hkAt := hk.contDiffAt (hVo.mem_nhds hpV)
  let D := V ∩ g ⁻¹' {z | facing w z}
  have hDo : IsOpen D := by
    refine isOpen_iff_mem_nhds.mpr (fun x hx => inter_mem (hVo.mem_nhds hx.1) ?_)
    exact (hg.continuousOn.continuousAt (hVo.mem_nhds hx.1))
      ((open_facing w).mem_nhds hx.2)
  have hpD : p.val ∈ D := ⟨hpV, by
    change facing w (g p.val)
    rw [hgp]
    exact facing_self hw _⟩
  have huniq : UniqueDiffWithinAt ℝ (square ∩ D) p.val :=
    (((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)).prod
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))) p.val p.property).inter (hDo.mem_nhds hpD)
  have heq : EqOn (uncoord w ∘ k) g (square ∩ D) := by
    intro x hx
    have h := hag ⟨x, hx.1⟩ hx.2.1
    change uncoord w (coord w (g x)) = g x
    rw [h]
    exact uncoord_coord hw (normSq_of_mem (f ⟨x, hx.1⟩).property.2) (h ▸ hx.2.2)
  have hgrad := (uncoord_contDiffAt w hpk).differentiableAt (by simp) |>.hasFDerivAt
  have hkgrad := hkAt.differentiableAt (by simp) |>.hasFDerivAt
  have hcomp := (hgrad.comp p.val hkgrad).hasFDerivWithinAt.congr heq.symm
    (heq ⟨p.property, hpD⟩).symm
  have hder := hcomp.fderivWithin huniq
  rw [(hgAt.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt.fderivWithin huniq] at hder
  have hki : Function.Injective (fderiv ℝ k p.val) := by
    intro a b hab
    apply hgI
    rw [hder]
    exact congrArg (fderiv ℝ (uncoord w) (k p.val)) hab
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ k p.val)
      (LinearMap.ker_eq_bot.mpr hki)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hki))
  have hs' : HasStrictFDerivAt k (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p.val :=
    hkAt.hasStrictFDerivAt (by simp)
  let e := hs'.toOpenPartialHomeomorph k
  have he : (e : (ℝ × ℝ) → (ℝ × ℝ)) = k := hs'.toOpenPartialHomeomorph_coe
  refine ⟨e, D ∩ e.source, hDo.inter e.open_source,
    ⟨hpD, hs'.mem_toOpenPartialHomeomorph_source⟩, inter_subset_right, ?_, ?_, ?_⟩
  · intro q hq
    have h := hag q hq.1.1
    constructor
    · rw [he]
      exact congrArg (coord w) h
    · exact h ▸ hq.1.2
  · rw [he]
    exact hk.mono (fun _ hx => hx.1.1)
  · rwa [he]

theorem exists_box {s : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hs : s ∈ 𝓝 p) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧
      Ioo (p.1 - r) (p.1 + r) ×ˢ Ioo (p.2 - r) (p.2 + r) ⊆ s := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  let d := min (r / 2) (1 / 4)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  refine ⟨d, hd, lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro x hx
  apply hsub
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  have hdr : d ≤ r := le_trans (min_le_left _ _) (by linarith)
  have hx₁ : p.1 - d < x.1 ∧ x.1 < p.1 + d := hx.1
  have hx₂ : p.2 - d < x.2 ∧ x.2 < p.2 + d := hx.2
  exact ⟨abs_lt.mpr ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩,
    abs_lt.mpr ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩⟩

theorem boundary_of_y {p : square} (hy : p.val.2 = 0 ∨ p.val.2 = 1) :
    p ∈ squareBoundary := by
  change p.val ∈ frontier square
  have hc : IsClosed square := isClosed_Icc.prod isClosed_Icc
  rw [frontier, hc.closure_eq]
  refine ⟨p.property, ?_⟩
  simp only [square, interior_prod_eq, interior_Icc]
  intro hp
  rcases hy with h | h <;> linarith [hp.2.1, hp.2.2]

theorem height_interior {f : square → cylinder}
    (hi : MapsTo f (squareBoundary \ (leftEdge ∪ rightEdge)) cylinderInterior)
    {p : square} (hx : p.val.1 ∈ Ioo (0 : ℝ) 1)
    {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {U : Set (ℝ × ℝ)}
    (hUo : IsOpen U) (hpU : p.val ∈ U) (hUs : U ⊆ e.source)
    (he : ∀ q : square, q.val ∈ U → e q.val = coord (f p).val.2 (f q).val) :
    (f p).val.1 ∈ Ioo (0 : ℝ) 1 := by
  by_cases hy : p.val.2 ∈ Ioo (0 : ℝ) 1
  · have hI : interior square = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
      simp only [square, interior_prod_eq, interior_Icc]
    let V := U ∩ interior square
    have hpV : p.val ∈ V := ⟨hpU, by rw [hI]; exact ⟨hx, hy⟩⟩
    have hh : e '' V ⊆ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
      rintro _ ⟨q, hq, rfl⟩
      have hq' := interior_subset hq.2
      rw [he ⟨q, hq'⟩ hq.1]
      exact ⟨(f ⟨q, hq'⟩).property.1, mem_univ _⟩
    have hmem := (e.isOpen_image_of_subset_source (hUo.inter isOpen_interior)
      (fun _ hz => hUs hz.1)).subset_interior_iff.mpr hh (mem_image_of_mem e hpV)
    rw [interior_prod_eq, interior_Icc, he p hpU] at hmem
    exact hmem.1
  · have hh : p.val.2 = 0 ∨ p.val.2 = 1 := by
      have h := p.property.2
      rw [mem_Ioo, not_and_or] at hy
      rcases hy with hy | hy
      · exact Or.inl (le_antisymm (le_of_not_gt hy) h.1)
      · exact Or.inr (le_antisymm h.2 (le_of_not_gt hy))
    exact hi ⟨boundary_of_y hh, fun hp => hp.elim
      (fun hp => hx.1.ne' hp) (fun hp => hx.2.ne hp)⟩

theorem inverse_chart {k : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hk : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) k p)
    (hki : Function.Injective (fderiv ℝ k p)) :
    ∃ E : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      p ∈ E.source ∧ (E : (ℝ × ℝ) → (ℝ × ℝ)) = k := by
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ k p)
      (LinearMap.ker_eq_bot.mpr hki)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hki))
  have hs : HasStrictFDerivAt k (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
    hk.hasStrictFDerivAt (by simp)
  exact ⟨hs.toOpenPartialHomeomorph k, hs.mem_toOpenPartialHomeomorph_source,
    hs.toOpenPartialHomeomorph_coe⟩

theorem height_chart {e : (ℝ × ℝ) → (ℝ × ℝ)} {p : ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hUo : IsOpen U) (hpU : p ∈ U) (hy : p.2 ∈ Icc (0 : ℝ) 1)
    (he : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) e U)
    (heI : Function.Injective (fderiv ℝ e p))
    (hline : ∀ y ∈ Icc (0 : ℝ) 1, (p.1, y) ∈ U → (e (p.1, y)).1 = p.1) :
    ∃ H : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      p ∈ H.source ∧
      (H : (ℝ × ℝ) → (ℝ × ℝ)) = fun x => ((e x).1, x.2) := by
  let D := fderiv ℝ e p
  let k := fun x : ℝ × ℝ => ((e x).1, x.2)
  have heA := he.contDiffAt (hUo.mem_nhds hpU)
  have heD : HasFDerivAt e D p := (heA.differentiableAt (by simp)).hasFDerivAt
  have hk : ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) k p :=
    heA.fst.prodMk contDiff_snd.contDiffAt
  have hlineD : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 := by
    exact (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hcomp : HasDerivAt (fun y : ℝ => (e (p.1, y)).1) (D (0, 1)).1 p.2 := by
    exact heD.fst.comp_hasDerivAt _ hlineD
  let T := (fun y : ℝ => (p.1, y)) ⁻¹' U
  have hT : T ∈ 𝓝 p.2 := ((show Continuous (fun y : ℝ => (p.1, y)) by fun_prop).isOpen_preimage _ hUo).mem_nhds hpU
  have huniq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ∩ T) p.2 :=
    (uniqueDiffOn_Icc (by norm_num) _ hy).inter hT
  have hv : (D (0, 1)).1 = 0 := by
    have hc := (hasDerivAt_const p.2 p.1).hasDerivWithinAt (s := Icc (0 : ℝ) 1 ∩ T)
    have hh := hc.congr (fun y hy' => hline y hy'.1 hy'.2) (hline _ hy hpU)
    exact (hcomp.hasDerivWithinAt.derivWithin huniq).symm.trans (hh.derivWithin huniq)
  have decomp (x : ℝ × ℝ) : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have hform (x : ℝ × ℝ) : (D x).1 = x.1 * (D (1, 0)).1 := by
    calc
      (D x).1 = (D (x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ))).1 :=
        congrArg (fun z => (D z).1) (decomp x)
      _ = _ := by rw [map_add, map_smul, map_smul]; simp [hv, smul_eq_mul]
  have hh : (D (1, 0)).1 ≠ 0 := by
    obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp heI ((1, 0) : ℝ × ℝ)
    have h := congrArg Prod.fst hx
    change (D x).1 = 1 at h
    rw [hform] at h
    intro hz
    simp [hz] at h
  have hkD := heD.fst.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  apply inverse_chart hk
  change Function.Injective ⇑(fderiv ℝ (fun x => ((e x).1, (ContinuousLinearMap.snd ℝ ℝ ℝ) x)) p)
  rw [hkD.fderiv]
  intro a b hab
  change ((D a).1, a.2) = ((D b).1, b.2) at hab
  refine Prod.ext ?_ (Prod.mk.inj hab).2
  have hab' : (D a).1 = (D b).1 := (Prod.mk.inj hab).1
  exact mul_right_cancel₀ hh ((hform a).symm.trans (hab'.trans (hform b)))

structure Parameters (f : square → cylinder) (p : square) where
  chart : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)
  center : ℝ × ℝ
  window : Set (ℝ × ℝ)
  domain : Set (ℝ × ℝ)
  open_window : IsOpen window
  open_domain : IsOpen domain
  p_window : p.val ∈ window
  center_domain : center ∈ domain
  domain_source : domain ⊆ chart.source
  center_y : center.2 = p.val.2
  center_map : chart center = coord (f p).val.2 (f p).val
  facing_window : ∀ q : square, q.val ∈ window → facing (f p).val.2 (f q).val
  height : (∀ x ∈ domain, (chart x).1 ∈ Icc (0 : ℝ) 1) ∨
    (∀ x ∈ domain, (chart x).1 = x.1)
  valid_y : ∀ x ∈ domain, (chart x).1 ∈ Icc (0 : ℝ) 1 →
    (x.2 ∈ Icc (0 : ℝ) 1 ↔ ∃ q : square, q.val ∈ window ∧ chart x = coord (f p).val.2 (f q).val)

theorem rim_parameters {f : square → cylinder} (p : square)
    (hl : MapsTo f leftEdge lowerRim) (hr : MapsTo f rightEdge upperRim)
    (hb : p.val.1 = 0 ∨ p.val.1 = 1)
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (U : Set (ℝ × ℝ))
    (hUo : IsOpen U) (hpU : p.val ∈ U) (hUs : U ⊆ e.source)
    (hEq : ∀ q : square, q.val ∈ U →
      e q.val = coord (f p).val.2 (f q).val ∧ facing (f p).val.2 (f q).val)
    (he : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) e U)
    (heI : Function.Injective (fderiv ℝ e p.val)) : Nonempty (Parameters f p) := by
  let a := p.val.1
  let b := p.val.2
  have ha : a = 0 ∨ a = 1 := hb
  have hline (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) (hU : (a, y) ∈ U) :
      (e (a, y)).1 = a := by
    let q : square := ⟨(a, y), p.property.1, hy⟩
    rw [(hEq q hU).1]
    change (f q).val.1 = a
    rcases ha with h | h
    · exact (hl (show q ∈ leftEdge from h) : (f q).val.1 = 0).trans h.symm
    · exact (hr (show q ∈ rightEdge from h) : (f q).val.1 = 1).trans h.symm
  obtain ⟨H, hpH, hH⟩ := height_chart hUo hpU p.property.2 he heI hline
  have hHp : H p.val = p.val := by
    rw [hH]
    exact Prod.ext (hline b p.property.2 hpU) rfl
  obtain ⟨r, hr0, hr1, hR⟩ := exists_box
    ((hUo.inter H.open_source).mem_nhds ⟨hpU, hpH⟩)
  let X := Ioo (a - r) (a + r)
  let Y := Ioo (b - r) (b + r)
  let R := X ×ˢ Y
  have hpR : p.val ∈ R := ⟨⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩,
    ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩⟩
  let t := if a = 0 then r / 2 else 1 - r / 2
  have htX : t ∈ X := by
    rcases ha with h | h <;> simp [t, X, h, mem_Ioo] <;> constructor <;> linarith
  have htI : t ∈ Icc (0 : ℝ) 1 := by
    rcases ha with h | h <;> simp [t, h, mem_Icc] <;> constructor <;> linarith
  have hta : t ≠ a := by
    rcases ha with h | h <;> simp [t, h] <;> linarith
  let d := fun y : ℝ => (e (t, y)).1
  have hdAt {y : ℝ} (hy : y ∈ Y) : ContinuousAt d y :=
    ((e.continuousOn.continuousAt (e.open_source.mem_nhds (hUs (@hR (t, y) ⟨htX, hy⟩).1))).comp
      (by fun_prop : ContinuousAt (fun y : ℝ => (t, y)) y)).fst
  have hda {y : ℝ} (hy : y ∈ Y) (hyI : y ∈ Icc (0 : ℝ) 1) : d y ≠ a := by
    intro hy'
    have h₁ : (t, y) ∈ H.source := (@hR (t, y) ⟨htX, hy⟩).2
    have h₂ : (a, y) ∈ H.source := (@hR (a, y) ⟨hpR.1, hy⟩).2
    have hh : H (t, y) = H (a, y) := by
      rw [hH]
      exact Prod.ext (hy'.trans (hline y hyI (@hR (a, y) ⟨hpR.1, hy⟩).1).symm) rfl
    exact hta (congrArg Prod.fst (H.injOn h₁ h₂ hh))
  let D := (H '' R) ∩ {z | z.2 ∈ Y ∧ |z.1 - a| < |d z.2 - a|}
  have hDo : IsOpen D := by
    have hO := H.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo)
      (fun z (hz : z ∈ R) => (hR hz).2)
    refine isOpen_iff_mem_nhds.mpr fun z hz => inter_mem (hO.mem_nhds hz.1) ?_
    have hj : ContinuousAt (fun z : ℝ × ℝ => |d z.2 - a|) z :=
      (((hdAt hz.2.1).comp continuousAt_snd).sub continuousAt_const).abs
    have hc : ContinuousAt (fun z : ℝ × ℝ => (|z.1 - a|, |d z.2 - a|)) z :=
      (show ContinuousAt (fun z : ℝ × ℝ => |z.1 - a|) z by fun_prop).prodMk hj
    exact inter_mem (continuous_snd.continuousAt (isOpen_Ioo.mem_nhds hz.2.1))
      (hc ((isOpen_lt continuous_fst continuous_snd).mem_nhds hz.2.2))
  have hpD : p.val ∈ D := by
    refine ⟨⟨_, hpR, hHp⟩, hpR.2, ?_⟩
    change |a - a| < |d b - a|
    rw [sub_self, abs_zero, abs_pos, sub_ne_zero]
    exact hda hpR.2 p.property.2
  have hback {z : ℝ × ℝ} (hz : z ∈ D) :
      z ∈ H.target ∧ H.symm z ∈ R ∧ (H.symm z).2 = z.2 := by
    obtain ⟨x, hx, rfl⟩ := hz.1
    have ht := (hR hx).2
    refine ⟨H.map_source ht, by rwa [H.left_inv ht], ?_⟩
    rw [H.left_inv ht, hH]
  let E := H.symm.trans e
  have hEs {z : ℝ × ℝ} (hz : z ∈ D) : z ∈ E.source :=
    ⟨(hback hz).1, hUs (hR (hback hz).2.1).1⟩
  have hEheight {z : ℝ × ℝ} (hz : z ∈ D) : (E z).1 = z.1 := by
    have hh := congrArg Prod.fst (H.right_inv (hback hz).1)
    change (H (H.symm z)).1 = z.1 at hh
    rwa [hH] at hh
  have hEp : E p.val = e p.val := by
    change e (H.symm p.val) = e p.val
    rw [← hHp, H.left_inv hpH, hHp]
  refine ⟨⟨E, p.val, U, D, hUo, hDo, hpU, hpD, fun _ => hEs, rfl,
    hEp.trans (hEq p hpU).1, fun q hq => (hEq q hq).2,
    Or.inr (fun _ => hEheight), ?_⟩⟩
  · intro z hz hzI
    rw [hEheight hz] at hzI
    constructor
    · intro hy
      have hyY : z.2 ∈ Y := hz.2.1
      have htU : (t, z.2) ∈ U := (@hR (t, z.2) ⟨htX, hyY⟩).1
      have hdI : d z.2 ∈ Icc (0 : ℝ) 1 := by
        let q : square := ⟨(t, z.2), htI, hy⟩
        change (e q.val).1 ∈ Icc (0 : ℝ) 1
        rw [(hEq q htU).1]
        exact (f q).property.1
      have habs : |z.1 - a| < |d z.2 - a| := hz.2.2
      have hzbetween : z.1 ∈ uIcc a (d z.2) := by
        rcases ha with h | h
        · rw [uIcc_of_le (by rw [h]; exact hdI.1)]
          rw [h] at habs ⊢
          rw [sub_zero, sub_zero, abs_of_nonneg hzI.1, abs_of_nonneg hdI.1] at habs
          exact ⟨hzI.1, habs.le⟩
        · rw [uIcc_comm, uIcc_of_le (by rw [h]; exact hdI.2)]
          rw [h] at habs ⊢
          rw [abs_of_nonpos (sub_nonpos.mpr hzI.2), abs_of_nonpos (sub_nonpos.mpr hdI.2)] at habs
          exact ⟨by linarith, hzI.2⟩
      let F := fun x : ℝ => (e (x, z.2)).1
      have hXX : uIcc a t ⊆ X := ordConnected_Ioo.uIcc_subset hpR.1 htX
      have hII : uIcc a t ⊆ Icc (0 : ℝ) 1 :=
        ordConnected_Icc.uIcc_subset p.property.1 htI
      have hF : ContinuousOn F (uIcc a t) := by
        apply e.continuousOn.comp (show ContinuousOn (fun x : ℝ => (x, z.2)) _ by fun_prop)
          (fun x hx => hUs (@hR (x, z.2) ⟨hXX hx, hyY⟩).1) |>.fst
      have hFa : F a = a := hline _ hy (@hR (a, z.2) ⟨hpR.1, hyY⟩).1
      have hFt : F t = d z.2 := rfl
      have hzF : z.1 ∈ F '' uIcc a t := by
        apply (isPreconnected_uIcc.image _ hF).ordConnected.uIcc_subset
          (mem_image_of_mem F left_mem_uIcc) (mem_image_of_mem F right_mem_uIcc)
        rwa [hFa, hFt]
      obtain ⟨x, hx, hxz⟩ := hzF
      have hxR : (x, z.2) ∈ R := ⟨hXX hx, hyY⟩
      let q : square := ⟨(x, z.2), hII hx, hy⟩
      have hqx : H q.val = z := by
        rw [hH]
        exact Prod.ext hxz rfl
      refine ⟨q, (hR hxR).1, ?_⟩
      change e (H.symm z) = _
      rw [← hqx, H.left_inv (hR hxR).2]
      exact (hEq q (hR hxR).1).1
    · rintro ⟨q, hq, hqz⟩
      have hh : H.symm z = q.val := e.injOn (hUs (hR (hback hz).2.1).1)
        (hUs hq) (hqz.trans (hEq q hq).1.symm)
      rw [← (hback hz).2.2, hh]
      exact q.property.2


theorem parameters {f : square → cylinder} (p : square) (hs : smoothImmersion f)
    (hl : MapsTo f leftEdge lowerRim) (hr : MapsTo f rightEdge upperRim)
    (hi : MapsTo f (squareBoundary \ (leftEdge ∪ rightEdge)) cylinderInterior) :
    Nonempty (Parameters f p) := by
  obtain ⟨e, U, hUo, hpU, hUs, hEq, he, heI⟩ := chart_extension hs p
  by_cases hx : p.val.1 ∈ Ioo (0 : ℝ) 1
  · have hh := height_interior hi hx hUo hpU hUs (fun q hq => (hEq q hq).1)
    let D := U ∩ {z | z.1 ∈ Ioo (0 : ℝ) 1 ∧ (e z).1 ∈ Ioo (0 : ℝ) 1}
    have hDo : IsOpen D := by
      refine isOpen_iff_mem_nhds.mpr fun z hz => inter_mem (hUo.mem_nhds hz.1) ?_
      have hc := (e.continuousOn.continuousAt (e.open_source.mem_nhds (hUs hz.1))).fst
      exact inter_mem (continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hz.2.1))
        (hc (isOpen_Ioo.mem_nhds hz.2.2))
    have hpD : p.val ∈ D := by
      refine ⟨hpU, hx, ?_⟩
      rw [(hEq p hpU).1]
      exact hh
    refine ⟨⟨e, p.val, U, D, hUo, hDo, hpU, hpD, fun _ hz => hUs hz.1, rfl,
      (hEq p hpU).1, fun q hq => (hEq q hq).2, Or.inl (fun _ hz => Ioo_subset_Icc_self hz.2.2), ?_⟩⟩
    intro z hz _
    constructor
    · intro hy
      let q : square := ⟨z, Ioo_subset_Icc_self hz.2.1, hy⟩
      exact ⟨q, hz.1, (hEq q hz.1).1⟩
    · rintro ⟨q, hq, heq⟩
      have hh := e.injOn (hUs hz.1) (hUs hq) (heq.trans (hEq q hq).1.symm)
      rw [hh]
      exact q.property.2
  · have hb : p.val.1 = 0 ∨ p.val.1 = 1 := by
      have h := p.property.1
      rw [mem_Ioo, not_and_or] at hx
      rcases hx with hx | hx
      · exact Or.inl (le_antisymm (le_of_not_gt hx) h.1)
      · exact Or.inr (le_antisymm h.2 (le_of_not_gt hx))
    exact rim_parameters p hl hr hb e U hUo hpU hUs hEq he heI

theorem box_local {f : square → cylinder} (hf : IsEmbedding f) (p : square)
    (P : Parameters f p) :
    (∃ W : Set cylinder, IsOpen W ∧ f p ∈ W ∧ IsPreconnected (W \ range f) ∧
      (p.val.2 ∈ Ioo (0 : ℝ) 1 → W ⊆ range f)) ∧
    (p.val.2 = 0 ∨ p.val.2 = 1 → f p ∈ closure (range f)ᶜ) := by
  classical
  let e := P.chart
  let c := P.center
  let w := (f p).val.2
  let m := uncoord w ∘ e
  have hw : Complex.normSq w = 1 := normSq_of_mem (f p).property.2
  have hce : (e c).2 ∈ Ioo (-1 : ℝ) 1 := by
    change (P.chart P.center).2 ∈ _
    rw [P.center_map]
    change (w * starRingEnd ℂ w).im ∈ Ioo (-1 : ℝ) 1
    rw [rot_self w hw]
    simp
  have hm : m c = (f p).val := by
    change uncoord w (P.chart P.center) = _
    rw [P.center_map]
    exact uncoord_coord hw hw (facing_self hw _)
  have hc : (e c).1 ∈ Icc (0 : ℝ) 1 := by
    change (P.chart P.center).1 ∈ _
    rw [P.center_map]
    exact (f p).property.1
  obtain ⟨O, hOo, hO⟩ := hf.isInducing.isOpen_iff.mp
    (P.open_window.preimage continuous_subtype_val)
  obtain ⟨V, hVo, hV⟩ := IsInducing.subtypeVal.isOpen_iff.mp hOo
  have hpV : (f p).val ∈ V := by
    change f p ∈ Subtype.val ⁻¹' V
    rw [hV]
    change p ∈ f ⁻¹' O
    rw [hO]
    exact P.p_window
  have hVwindow (q : square) (hq : (f q).val ∈ V) : q.val ∈ P.window := by
    change f q ∈ Subtype.val ⁻¹' V at hq
    rw [hV] at hq
    change q ∈ f ⁻¹' O at hq
    rwa [hO] at hq
  have hec : ContinuousAt (e : (ℝ × ℝ) → (ℝ × ℝ)) c :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds (P.domain_source P.center_domain))
  have hmc : ContinuousAt m c := (uncoord_continuous w).continuousAt.comp hec
  let Ysafe : Set (ℝ × ℝ) :=
    if p.val.2 ∈ Ioo (0 : ℝ) 1 then Prod.snd ⁻¹' Ioo (0 : ℝ) 1 else univ
  have hYs : Ysafe ∈ 𝓝 c := by
    by_cases h : p.val.2 ∈ Ioo (0 : ℝ) 1
    · simp only [Ysafe, if_pos h]
      exact continuous_snd.continuousAt (isOpen_Ioo.mem_nhds (P.center_y ▸ h))
    · simp [Ysafe, h]
  let S := (P.domain ∩ (fun z => (e z).2) ⁻¹' Ioo (-1 : ℝ) 1) ∩ (m ⁻¹' V ∩ Ysafe)
  have hSn : S ∈ 𝓝 c := inter_mem
    (inter_mem (P.open_domain.mem_nhds P.center_domain) (hec.snd (isOpen_Ioo.mem_nhds hce)))
    (inter_mem (hmc (hVo.mem_nhds (hm.symm ▸ hpV))) hYs)
  obtain ⟨r, hr, hr', hBS⟩ := exists_box hSn
  let X := Ioo (c.1 - r) (c.1 + r)
  let Y := Ioo (c.2 - r) (c.2 + r)
  let B := X ×ˢ Y
  have hcX : c.1 ∈ X := ⟨by linarith, by linarith⟩
  have hcY : c.2 ∈ Y := ⟨by linarith, by linarith⟩
  have hBc : c ∈ B := ⟨hcX, hcY⟩
  have hBD : B ⊆ P.domain := fun _ hz => (hBS hz).1.1
  have hBangle {z : ℝ × ℝ} (hz : z ∈ B) :
      (e z).2 ∈ Ioo (-1 : ℝ) 1 := (hBS hz).1.2
  have hlift {z : ℝ × ℝ} (hz : z ∈ B) (h : (e z).1 ∈ Icc (0 : ℝ) 1) :
      m z ∈ cylinder := ⟨h, mem_of_normSq (uncoord_props hw (hBangle hz)).1⟩
  let lift := fun z : ℝ × ℝ => if h : m z ∈ cylinder then (⟨m z, h⟩ : cylinder) else f p
  have hliftval {z : ℝ × ℝ} (hz : z ∈ B) (hh : (e z).1 ∈ Icc (0 : ℝ) 1) :
      (lift z).val = m z := by simp [lift, hlift hz hh] 
  let W : Set cylinder :=
    {q | facing w q.val} ∩ (fun q : cylinder => coord w q.val) ⁻¹' (e '' B)
  have hWo : IsOpen W :=
    ((open_facing w).preimage continuous_subtype_val).inter
      (((coord_contDiff w).continuous.comp continuous_subtype_val).isOpen_preimage _
        (e.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) (hBD.trans P.domain_source)))
  have hpW : f p ∈ W := ⟨facing_self hw _, ⟨c, hBc, P.center_map⟩⟩
  have hlocal {z : ℝ × ℝ} (hz : z ∈ B) (hh : (e z).1 ∈ Icc (0 : ℝ) 1) :
      lift z ∈ W ∧ (lift z ∈ range f ↔ z.2 ∈ Icc (0 : ℝ) 1) := by
    have hu := uncoord_props hw (hBangle hz)
    have hv := hliftval hz hh
    refine ⟨⟨?_, ⟨z, hz, hu.2.2.symm.trans (congrArg (coord w) hv).symm⟩⟩, ?_⟩
    · change facing w (lift z).val
      rw [hv]
      exact hu.2.1
    constructor
    · rintro ⟨q, hq⟩
      have hqv : (f q).val = m z := (congrArg Subtype.val hq).trans hv
      have hqw := hVwindow q (hqv.symm ▸ (hBS hz).2.1)
      apply (P.valid_y z (hBD hz) hh).mpr
      exact ⟨q, hqw, hu.2.2.symm.trans (congrArg (coord w) hqv).symm⟩
    · intro hy
      obtain ⟨q, hqw, heq⟩ := (P.valid_y z (hBD hz) hh).mp hy
      refine ⟨q, Subtype.ext ?_⟩
      rw [hv, show m z = uncoord w (e z) from rfl, heq]
      exact (uncoord_coord hw (normSq_of_mem (f q).property.2) (P.facing_window q hqw)).symm
  have hWparam {q : cylinder} (hq : q ∈ W) :
      ∃ z ∈ B, (e z).1 ∈ Icc (0 : ℝ) 1 ∧ lift z = q := by
    obtain ⟨z, hz, heq⟩ := hq.2
    have hh : (e z).1 ∈ Icc (0 : ℝ) 1 := heq.symm ▸ q.property.1
    refine ⟨z, hz, hh, Subtype.ext ?_⟩
    rw [hliftval hz hh, show m z = uncoord w (e z) from rfl, heq]
    exact uncoord_coord hw (normSq_of_mem q.property.2) hq.1
  have hYpre : IsPreconnected (Y \ Icc (0 : ℝ) 1) := by
    by_cases h : c.2 ≤ 1 / 2
    · have hset : Y \ Icc (0 : ℝ) 1 = Y ∩ Iio 0 := by
        ext y
        have hbound (hy : y ∈ Y) : y < 1 := by linarith [hy.2]
        constructor
        · intro hy
          exact ⟨hy.1, lt_of_not_ge (fun hh => hy.2 ⟨hh, (hbound hy.1).le⟩)⟩
        · exact fun hy => ⟨hy.1, fun hh => (not_lt_of_ge hh.1) hy.2⟩
      rw [hset]
      exact (ordConnected_Ioo.inter ordConnected_Iio).isPreconnected
    · have hset : Y \ Icc (0 : ℝ) 1 = Y ∩ Ioi 1 := by
        ext y
        have hbound (hy : y ∈ Y) : 0 < y := by linarith [hy.1]
        constructor
        · intro hy
          exact ⟨hy.1, lt_of_not_ge (fun hh => hy.2 ⟨(hbound hy.1).le, hh⟩)⟩
        · exact fun hy => ⟨hy.1, fun hh => (not_lt_of_ge hh.2) hy.2⟩
      rw [hset]
      exact (ordConnected_Ioo.inter ordConnected_Ioi).isPreconnected
  have hreg : ∃ T : Set ℝ, IsPreconnected T ∧ c.1 ∈ T ∧ T ⊆ X ∧
      ∀ z ∈ B, ((e z).1 ∈ Icc (0 : ℝ) 1 ↔ z.1 ∈ T) := by
    rcases P.height with h | h
    · exact ⟨X, isPreconnected_Ioo, hcX, Subset.rfl, fun z hz =>
        iff_of_true (h z (hBD hz)) hz.1⟩
    · have hcc : c.1 ∈ Icc (0 : ℝ) 1 := h c P.center_domain ▸ hc
      exact ⟨X ∩ Icc 0 1, (ordConnected_Ioo.inter ordConnected_Icc).isPreconnected,
        ⟨hcX, hcc⟩, inter_subset_left, fun z hz => by rw [h z (hBD hz)]; exact ⟨fun ht => ⟨hz.1, ht⟩, And.right⟩⟩
  obtain ⟨T, hT, hcT, hTX, hTiff⟩ := hreg
  have hLiftCont : ContinuousOn lift (T ×ˢ (Y \ Icc (0 : ℝ) 1)) := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    apply ((uncoord_continuous w).comp_continuousOn e.continuousOn
      |>.mono (fun z hz => P.domain_source (hBD ⟨hTX hz.1, hz.2.1⟩))).congr
    intro z hz
    have hzb : z ∈ B := ⟨hTX hz.1, hz.2.1⟩
    exact hliftval hzb ((hTiff z hzb).mpr hz.1)
  have hWim : W \ range f = lift '' (T ×ˢ (Y \ Icc (0 : ℝ) 1)) := by
    ext q
    constructor
    · intro hq
      obtain ⟨z, hz, hh, hqz⟩ := hWparam hq.1
      refine ⟨z, ⟨(hTiff z hz).mp hh, hz.2, ?_⟩, hqz⟩
      exact fun h => hq.2 (hqz ▸ (hlocal hz hh).2.mpr h)
    · rintro ⟨z, hz, rfl⟩
      have hzb : z ∈ B := ⟨hTX hz.1, hz.2.1⟩
      have hh := hlocal hzb ((hTiff z hzb).mpr hz.1)
      exact ⟨hh.1, fun h => hz.2.2 (hh.2.mp h)⟩
  refine ⟨⟨W, hWo, hpW, hWim ▸ (hT.prod hYpre).image lift hLiftCont, ?_⟩, ?_⟩
  · intro hy q hq
    obtain ⟨z, hz, hh, rfl⟩ := hWparam hq
    have hy' := (hBS hz).2.2
    rw [show Ysafe = Prod.snd ⁻¹' Ioo (0 : ℝ) 1 by simp [Ysafe, hy]] at hy'
    exact (hlocal hz hh).2.mpr (Ioo_subset_Icc_self hy')
  · intro hy
    refine mem_closure_iff.mpr fun N hNo hpN => ?_
    obtain ⟨K, hKo, hK⟩ := IsInducing.subtypeVal.isOpen_iff.mp hNo
    have hpK : (f p).val ∈ K := by
      change f p ∈ Subtype.val ⁻¹' K
      rwa [hK]
    have hBopen : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
    obtain ⟨s, hs, _, hsub⟩ := exists_box (inter_mem (hBopen.mem_nhds hBc)
      (hmc (hKo.mem_nhds (hm.symm ▸ hpK))))
    let y := if c.2 = 0 then c.2 - s / 2 else c.2 + s / 2
    let z := (c.1, y)
    have hzs : z ∈ Ioo (c.1 - s) (c.1 + s) ×ˢ Ioo (c.2 - s) (c.2 + s) := by
      refine ⟨⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩, ?_⟩
      change c.2 - s < y ∧ y < c.2 + s
      dsimp [y]
      split <;> constructor <;> linarith
    have hzn : z ∈ B ∩ m ⁻¹' K := hsub hzs
    have hzI : (e z).1 ∈ Icc (0 : ℝ) 1 := (hTiff z hzn.1).mpr hcT
    refine ⟨lift z, ?_, ?_⟩
    · rw [← hK]
      change (lift z).val ∈ K
      rw [hliftval hzn.1 hzI]
      exact hzn.2
    · intro h
      have hzy := (hlocal hzn.1 hzI).2.mp h
      have hcy : c.2 = 0 ∨ c.2 = 1 := P.center_y.symm ▸ hy
      change y ∈ Icc (0 : ℝ) 1 at hzy
      rcases hcy with h | h <;> simp [y, h] at hzy <;> linarith [hzy.1, hzy.2]


def rimPoint (z : Circle) : cylinder :=
  ⟨(0, (z : ℂ)), ⟨by norm_num, z.property⟩⟩

theorem rimPoint_continuous : Continuous rimPoint := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  exact continuous_const.prodMk continuous_subtype_val

theorem rimPoint_injective : Function.Injective rimPoint := by
  intro z w h
  exact Subtype.ext (congrArg (fun q : cylinder => q.val.2) h)

theorem punctured_rim (w : Circle) : IsPreconnected (lowerRim \ {rimPoint w}) := by
  let L : ℝ := 2 * Real.pi
  have hL : 0 < L := by dsimp [L]; positivity
  let F : ℝ → cylinder := fun t => rimPoint (w * Circle.exp t)
  have hF : Continuous F :=
    rimPoint_continuous.comp (continuous_const.mul Circle.exp.continuous)
  suffices hh : lowerRim \ {rimPoint w} = F '' Ioo 0 L by
    rw [hh]
    exact isPreconnected_Ioo.image F hF.continuousOn
  have hperiod : Circle.exp L = 1 :=
    Circle.exp_eq_one.mpr ⟨1, by simp [L]⟩
  ext q
  constructor
  · intro hq
    let v : Circle := ⟨q.val.2, q.property.2⟩
    have hqv : rimPoint v = q := by
      apply Subtype.ext
      exact Prod.ext (show 0 = q.val.1 from (show q.val.1 = 0 from hq.1).symm) rfl
    have hvw : v ≠ w := fun hh => hq.2 ((hh ▸ hqv).symm)
    let u := w⁻¹ * v
    let a := (u : ℂ).arg
    have ha : Circle.exp a = u := Circle.exp_arg u
    have ha₀ : a ≠ 0 := by
      intro hz
      have hu : u = 1 := ha.symm.trans (hz.symm ▸ (Circle.exp_eq_one.mpr ⟨0, by simp⟩))
      apply hvw
      apply mul_left_cancel (a := w⁻¹)
      simpa [u] using hu
    have ha₁ : -Real.pi < a := Complex.neg_pi_lt_arg _
    have ha₂ : a ≤ Real.pi := Complex.arg_le_pi _
    let t := if 0 < a then a else a + L
    have ht : t ∈ Ioo (0 : ℝ) L := by
      dsimp [t]
      split
      · exact ⟨by assumption, by dsimp [L]; linarith [Real.pi_pos]⟩
      · rename_i hn
        have hneg : a < 0 := lt_of_le_of_ne (le_of_not_gt hn) ha₀
        exact ⟨by dsimp [L]; linarith [Real.pi_pos], by linarith⟩
    have ht' : Circle.exp t = u := by
      dsimp [t]
      split
      · exact ha
      · rw [Circle.exp_add, hperiod, mul_one, ha]
    refine ⟨t, ht, ?_⟩
    change rimPoint (w * Circle.exp t) = q
    rw [ht']
    simpa [u] using hqv
  · rintro ⟨t, ht, rfl⟩
    refine ⟨rfl, ?_⟩
    intro heq
    have hu := rimPoint_injective (show rimPoint (w * Circle.exp t) = rimPoint w from heq)
    have hOne : Circle.exp t = 1 := mul_left_cancel (hu.trans (mul_one w).symm)
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hOne
    change t = (n : ℝ) * L at hn
    obtain ⟨ht₁, ht₂⟩ := ht
    rw [hn] at ht₁ ht₂
    have hn₀ : (0 : ℝ) < n := (mul_pos_iff_of_pos_right hL).mp ht₁
    have hn₁ : (n : ℝ) < 1 := by
      by_contra! h
      have hh := mul_le_mul_of_nonneg_right h hL.le
      linarith
    have h₀ : (0 : ℤ) < n := by exact_mod_cast hn₀
    have h₁ : n < (1 : ℤ) := by exact_mod_cast hn₁
    omega

theorem cylinder_connected : ConnectedSpace cylinder := by
  have hS : range (fun t : ℝ => (Circle.exp t : ℂ)) = Metric.sphere (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact (Circle.exp t).property
    · intro hz
      obtain ⟨t, ht⟩ := Circle.exp_surjective (⟨z, hz⟩ : Circle)
      exact ⟨t, congrArg (fun v : Circle => (v : ℂ)) ht⟩
  have hC : IsConnected (Metric.sphere (0 : ℂ) 1) := by
    rw [← hS]
    exact isConnected_range (continuous_subtype_val.comp Circle.exp.continuous)
  exact isConnected_iff_connectedSpace.mp ((isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).prod hC)

theorem square_compact : CompactSpace square :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)

theorem side_preconnected {f : square → cylinder} (hf : Continuous f)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    IsPreconnected (f '' {p : square | p.val.2 = y}) := by
  let K := Icc (0 : ℝ) 1
  let g : K → square := fun x => ⟨(x.val, y), x.property, hy⟩
  have hg : Continuous g :=
    IsInducing.subtypeVal.continuous_iff.mpr (continuous_subtype_val.prodMk continuous_const)
  have hEq : range (f ∘ g) = f '' {p : square | p.val.2 = y} := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨g x, rfl, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨p.val.1, p.property.1⟩, congrArg f (Subtype.ext ?_)⟩
      exact Prod.ext rfl (show y = p.val.2 from hp.symm)
  rw [← hEq]
  let : ConnectedSpace K :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1))
  exact isPreconnected_range (hf.comp hg)

def q0 : square := ⟨(0, 0), by constructor <;> norm_num⟩

def q1 : square := ⟨(0, 1), by constructor <;> norm_num⟩

noncomputable def qm : square := ⟨(0, 1 / 2), by constructor <;> norm_num⟩

theorem only_left_on_rim {f : square → cylinder} (hs : smoothImmersion f)
    (hr : MapsTo f rightEdge upperRim)
    (hi : MapsTo f (squareBoundary \ (leftEdge ∪ rightEdge)) cylinderInterior)
    {p : square} (hp : f p ∈ lowerRim) : p.val.1 = 0 := by
  by_contra hn
  by_cases he : p.val.1 = 1
  · have hh : (f p).val.1 = 1 := hr (show p ∈ rightEdge from he)
    have hz : (f p).val.1 = 0 := hp
    linarith
  · have hx : p.val.1 ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne p.property.1.1 (fun h => hn h.symm), lt_of_le_of_ne p.property.1.2 he⟩
    obtain ⟨e, U, hUo, hpU, hUs, hEq, _, _⟩ := chart_extension hs p
    have hh := height_interior hi hx hUo hpU hUs (fun q hq => (hEq q hq).1)
    exact hh.1.ne' (show (f p).val.1 = 0 from hp)

theorem rim_no_opposite {f : square → cylinder} (hf : IsEmbedding f)
    (hl : MapsTo f leftEdge lowerRim)
    (hleft : ∀ p : square, f p ∈ lowerRim → p.val.1 = 0)
    {A B : Set cylinder} (hA : IsClosed A) (hB : IsClosed B)
    (hdisj : Disjoint A B) (hcover : (range f)ᶜ ⊆ A ∪ B)
    (hside : ∀ p : square, f p ∈ A ∪ B → p.val.2 = 0 ∨ p.val.2 = 1)
    (h0 : f q0 ∈ A) (h1 : f q1 ∈ B) : False := by
  let := square_compact
  let P : Set square := {p | p.val.1 = 0 ∧ p.val.2 ≤ 1 / 2}
  let Q : Set square := {p | p.val.1 = 0 ∧ (1 : ℝ) / 2 ≤ p.val.2}
  let X := A ∪ f '' P
  let Y := B ∪ f '' Q
  have hPX : IsClosed P :=
    (isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const).inter
      (isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const)
  have hQY : IsClosed Q :=
    (isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const).inter
      (isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val))
  have hX : IsClosed X := hA.union ((hPX.isCompact.image hf.continuous).isClosed)
  have hY : IsClosed Y := hB.union ((hQY.isCompact.image hf.continuous).isClosed)
  have hm : f qm ∈ lowerRim := hl (show qm ∈ leftEdge from rfl)
  let w : Circle := ⟨(f qm).val.2, (f qm).property.2⟩
  have hwm : rimPoint w = f qm :=
    Subtype.ext (Prod.ext (show 0 = (f qm).val.1 from (show (f qm).val.1 = 0 from hm).symm) rfl)
  let R := lowerRim \ {f qm}
  have hR : IsPreconnected R := by
    change IsPreconnected (lowerRim \ {f qm})
    rw [← hwm]
    exact punctured_rim w
  have hcov : R ⊆ X ∪ Y := by
    intro q hq
    by_cases h : q ∈ range f
    · obtain ⟨p, rfl⟩ := h
      have hp := hleft p hq.1
      rcases le_total p.val.2 (1 / 2) with h | h
      · exact Or.inl (Or.inr ⟨p, ⟨hp, h⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨p, ⟨hp, h⟩, rfl⟩)
    · exact (hcover h).elim (fun ha => Or.inl (Or.inl ha)) (fun hb => Or.inr (Or.inl hb))
  have hAq (p : square) (hp : p ∈ Q) (ha : f p ∈ A) : False := by
    have hy : p.val.2 = 1 := by
      rcases hside p (Or.inl ha) with hh | hh
      · linarith [hp.2]
      · exact hh
    have he : p = q1 := Subtype.ext (Prod.ext hp.1 hy)
    exact (Set.disjoint_left.mp hdisj) (he ▸ ha) h1
  have hBp (p : square) (hp : p ∈ P) (hb : f p ∈ B) : False := by
    have hy : p.val.2 = 0 := by
      rcases hside p (Or.inr hb) with hh | hh
      · exact hh
      · linarith [hp.2]
    have he : p = q0 := Subtype.ext (Prod.ext hp.1 hy)
    exact (Set.disjoint_left.mp hdisj) h0 (he ▸ hb)
  have hsep : R ∩ (X ∩ Y) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    rcases hz.2.1 with hza | ⟨p, hp, rfl⟩
    · rcases hz.2.2 with hzb | ⟨q, hq, rfl⟩
      · exact (Set.disjoint_left.mp hdisj) hza hzb
      · exact hAq q hq hza
    · rcases hz.2.2 with hzb | ⟨q, hq, heq⟩
      · exact hBp p hp hzb
      · have he := hf.injective heq
        have hq' := he ▸ hq
        have hh : p = qm := Subtype.ext (Prod.ext hp.1 (le_antisymm hp.2 hq'.2))
        exact hz.1.2 (hh ▸ (rfl : f p = f p))
  have h0R : f q0 ∈ R := by
    refine ⟨hl (show q0 ∈ leftEdge from rfl), ?_⟩
    intro hh
    have he := congrArg (fun p : square => p.val.2) (hf.injective (show f q0 = f qm from hh))
    norm_num [q0, qm] at he
  have h1R : f q1 ∈ R := by
    refine ⟨hl (show q1 ∈ leftEdge from rfl), ?_⟩
    intro hh
    have he := congrArg (fun p : square => p.val.2) (hf.injective (show f q1 = f qm from hh))
    norm_num [q1, qm] at he
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hR X Y hX hY hcov hsep with h | h
  · have hz := h h1R
    have hz' : f q1 ∈ Y := Or.inl h1
    have hh : f q1 ∈ (∅ : Set cylinder) := hsep ▸ ⟨h1R, hz, hz'⟩
    exact hh
  · have hz := h h0R
    have hz' : f q0 ∈ X := Or.inl h0
    have hh : f q0 ∈ (∅ : Set cylinder) := hsep ▸ ⟨h0R, hz', hz⟩
    exact hh

theorem same_label_impossible {f : square → cylinder} (hf : IsEmbedding f)
    {A B : Set cylinder} (hA : IsClosed A) (hB : IsClosed B)
    (hdisj : Disjoint A B) (hcover : (range f)ᶜ ⊆ A ∪ B)
    (hside : ∀ p : square, f p ∈ A ∪ B ↔ p.val.2 = 0 ∨ p.val.2 = 1)
    (h0 : f q0 ∈ A) (h1 : f q1 ∈ A) (hBne : B.Nonempty) : False := by
  let := cylinder_connected
  let := square_compact
  have hedge {y : ℝ} (hy : y = 0 ∨ y = 1)
      (hq : ∃ q : square, q.val.2 = y ∧ f q ∈ A) :
      f '' {p : square | p.val.2 = y} ⊆ A := by
    have hyI : y ∈ Icc (0 : ℝ) 1 := by rcases hy with rfl | rfl <;> norm_num
    have hpre := side_preconnected hf.continuous y hyI
    have hcov : f '' {p : square | p.val.2 = y} ⊆ A ∪ B := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hside p).mpr (hp.symm ▸ hy)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre A B hA hB hcov
      (by rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, inter_empty]) with h | h
    · exact h
    · obtain ⟨q, hqy, hqA⟩ := hq
      exact ((Set.disjoint_left.mp hdisj) hqA (h ⟨q, hqy, rfl⟩)).elim
  have h0side := hedge (Or.inl (rfl : (0 : ℝ) = 0)) ⟨q0, rfl, h0⟩
  have h1side := hedge (Or.inr (rfl : (1 : ℝ) = 1)) ⟨q1, rfl, h1⟩
  have hRdisj : Disjoint (range f) B := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hp
    have h := (hside p).mp (Or.inr hp)
    rcases h with hp0 | hp1
    · exact (Set.disjoint_left.mp hdisj) (h0side ⟨p, hp0, rfl⟩) hp
    · exact (Set.disjoint_left.mp hdisj) (h1side ⟨p, hp1, rfl⟩) hp
  have hRc : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hu : (univ : Set cylinder) ⊆ (A ∪ range f) ∪ B := by
    intro x _
    by_cases hr : x ∈ range f
    · exact Or.inl (Or.inr hr)
    · exact (hcover hr).elim (fun h => Or.inl (Or.inl h)) Or.inr
  have hd : (univ : Set cylinder) ∩ ((A ∪ range f) ∩ B) = ∅ := by
    rw [Set.disjoint_iff_inter_eq_empty.mp (hdisj.union_left hRdisj), inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_univ
    (A ∪ range f) B (hA.union hRc) hB hu hd with h | h
  · obtain ⟨z, hz⟩ := hBne
    exact (Set.disjoint_left.mp (hdisj.union_left hRdisj)) (h (mem_univ z)) hz
  · exact (Set.disjoint_left.mp hdisj) h0 (h (mem_univ (f q0)))

theorem complement_connected {f : square → cylinder} (hf : IsEmbedding f)
    (hs : smoothImmersion f) (hl : MapsTo f leftEdge lowerRim)
    (hr : MapsTo f rightEdge upperRim)
    (hi : MapsTo f (squareBoundary \ (leftEdge ∪ rightEdge)) cylinderInterior) :
    IsConnected (range f)ᶜ := by
  let S := (range f)ᶜ
  have hlocal (p : square) := box_local hf p (Classical.choice (parameters p hs hl hr hi))
  have hSne : S.Nonempty := by
    have hq : f q0 ∈ closure S := (hlocal q0).2 (Or.inl rfl)
    obtain ⟨x, _, hx⟩ := mem_closure_iff.mp hq univ isOpen_univ (mem_univ _)
    exact ⟨x, hx⟩
  refine ⟨hSne, isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro U V hU hV hcov hsep
  by_contra hn
  have hnU : ¬ S ⊆ U := fun h => hn (Or.inl h)
  have hnV : ¬ S ⊆ V := fun h => hn (Or.inr h)
  let A := S ∩ U
  let B := S ∩ V
  have hAB : S = A ∪ B := by
    ext x
    exact ⟨fun h => (hcov h).elim (fun hu => Or.inl ⟨h, hu⟩) (fun hv => Or.inr ⟨h, hv⟩),
      fun h => h.elim And.left And.left⟩
  have hAn : A.Nonempty := by
    by_contra h
    apply hnV
    intro x hx
    exact (hcov hx).elim (fun hu => (h ⟨x, hx, hu⟩).elim) id
  have hBn : B.Nonempty := by
    by_contra h
    apply hnU
    intro x hx
    exact (hcov hx).elim id (fun hv => (h ⟨x, hx, hv⟩).elim)
  have hUV {x : cylinder} (hx : x ∈ S) (hu : x ∈ U) (hv : x ∈ V) : False := by
    have h : x ∈ (∅ : Set cylinder) := hsep ▸ ⟨hx, hu, hv⟩
    exact h
  have hd : Disjoint (closure A) (closure B) := by
    apply Set.disjoint_left.mpr
    intro y ha hb
    by_cases hy : y ∈ range f
    · obtain ⟨p, rfl⟩ := hy
      obtain ⟨W, hWo, hpW, hWpre, _⟩ := (hlocal p).1
      have hWcov : W \ range f ⊆ U ∪ V := fun z hz => hcov hz.2
      have hWsep : (W \ range f) ∩ (U ∩ V) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun _ hz => hUV hz.1.2 hz.2.1 hz.2.2
      rcases isPreconnected_iff_subset_of_disjoint.mp hWpre U V hU hV hWcov hWsep with h | h
      · obtain ⟨x, hx, hxB⟩ := mem_closure_iff.mp hb W hWo hpW
        exact hUV hxB.1 (h ⟨hx, hxB.1⟩) hxB.2
      · obtain ⟨x, hx, hxA⟩ := mem_closure_iff.mp ha W hWo hpW
        exact hUV hxA.1 hxA.2 (h ⟨hx, hxA.1⟩)
    · rcases hcov hy with hyU | hyV
      · obtain ⟨x, hx, hxB⟩ := mem_closure_iff.mp hb U hU hyU
        exact hUV hxB.1 hx hxB.2
      · obtain ⟨x, hx, hxA⟩ := mem_closure_iff.mp ha V hV hyV
        exact hUV hxA.1 hxA.2 hx
  have hCl : closure S = closure A ∪ closure B := by rw [hAB, closure_union]
  have hCA : IsClosed (closure A) := isClosed_closure
  have hCB : IsClosed (closure B) := isClosed_closure
  have hCC : S ⊆ closure A ∪ closure B := hCl ▸ subset_closure
  have hside (p : square) : f p ∈ closure A ∪ closure B ↔ p.val.2 = 0 ∨ p.val.2 = 1 := by
    rw [← hCl]
    refine ⟨?_, (hlocal p).2⟩
    intro hp
    by_contra! hy
    have hy' : p.val.2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne p.property.2.1 (fun h => hy.1 h.symm),
       lt_of_le_of_ne p.property.2.2 hy.2⟩
    obtain ⟨W, hWo, hpW, _, hsub⟩ := (hlocal p).1
    obtain ⟨x, hx, hxS⟩ := mem_closure_iff.mp hp W hWo hpW
    exact hxS (hsub hy' hx)
  have h0 := (hside q0).mpr (Or.inl rfl)
  have h1 := (hside q1).mpr (Or.inr rfl)
  have hleft (p : square) := only_left_on_rim hs hr hi (p := p)
  have hswap (p : square) : f p ∈ closure B ∪ closure A ↔ p.val.2 = 0 ∨ p.val.2 = 1 := by
    rw [union_comm]
    exact hside p
  have hCCswap : S ⊆ closure B ∪ closure A := by rwa [union_comm]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact same_label_impossible hf hCA hCB hd hCC hside h0 h1 (hBn.mono subset_closure)
  · exact rim_no_opposite hf hl hleft hCA hCB hd hCC (fun p => (hside p).mp) h0 h1
  · exact rim_no_opposite hf hl hleft hCB hCA hd.symm hCCswap (fun p => (hswap p).mp) h0 h1
  · exact same_label_impossible hf hCB hCA hd.symm hCCswap hswap h0 h1 (hAn.mono subset_closure)

end OMA.Mo479839

theorem OMA.solution : type_of% @OMA.S_mo_479839.main := by
  intro f hf hs hl hr hi
  exact OMA.Mo479839.complement_connected hf hs hl hr hi
