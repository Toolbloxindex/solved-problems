-- sprint: S117
-- model: gpt-6.2-sol
-- Adapted from the factory Sol proof attempt 896f361700844e2a8fb1d1eb7ef73f50.
import OMAStatements.S_mo_101969

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Elementwise

lemma mo101969_norm_sublevel_closed {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (q : ℝ → ℝ → E) (hq : ∀ t, Integrable (q t))
    (ht : ∀ x, Continuous (fun t => q t x)) (C : ℝ≥0∞) :
    IsClosed {t | (∫⁻ x, ‖q t x‖ₑ) ≤ C} := by
  apply isSeqClosed_iff_isClosed.mp
  intro u t hu hut
  have hp (x : ℝ) :
      Tendsto (fun k => ‖q (u k) x‖ₑ) atTop (𝓝 ‖q t x‖ₑ) :=
    (continuous_enorm.tendsto (q t x)).comp ((ht x).continuousAt.tendsto.comp hut)
  change (∫⁻ x, ‖q t x‖ₑ) ≤ C
  have he (x : ℝ) : (Filter.liminf (fun k => ‖q (u k) x‖ₑ) atTop) = ‖q t x‖ₑ :=
    (hp x).liminf_eq
  simp_rw [← he]
  exact (lintegral_liminf_le' (fun k => (hq (u k)).aemeasurable.enorm)).trans
    (by
      rw [← Filter.liminf_const (f := (atTop : Filter ℕ)) C]
      exact Filter.liminf_le_liminf (Filter.Eventually.of_forall hu))

lemma mo101969_automatic_local_bound (f : ℝ → ℝ)
    (hf : ∀ k : ℕ, IsClosed {t | f t ≤ k})
    (hgrowth : ∀ s : ℝ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ a b, dist a s ≤ 1 → dist b s ≤ 1 →
        uIoo a b ⊆ (⋃ k : ℕ, interior {t | f t ≤ k}) → f b ≤ K * f a) :
    (⋃ k : ℕ, interior {t | f t ≤ k}) = univ := by
  let G : Set ℝ := ⋃ k : ℕ, interior {t | f t ≤ k}
  change G = univ
  let S := Gᶜ
  have hGc : IsOpen G := isOpen_iUnion (fun _ => isOpen_interior)
  have hSc : IsClosed S := hGc.isClosed_compl
  by_contra hne
  have hs : S.Nonempty := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ G := by simpa [eq_univ_iff_forall] using hne
    exact ⟨x, hx⟩
  letI : Nonempty S := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  letI : IsClosed S := hSc
  let F (k : ℕ) : Set S := Subtype.val ⁻¹' {t | f t ≤ k}
  have hF : ∀ k, IsClosed (F k) := fun k => (hf k).preimage continuous_subtype_val
  have hcov : ⋃ k, F k = univ := by
    rw [eq_univ_iff_forall]
    intro t
    obtain ⟨k, hk⟩ := exists_nat_ge (f t)
    exact mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨k, s, hsi⟩ := nonempty_interior_of_iUnion_of_closed hF hcov
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior s hsi
  let ρ := min (r / 3) (1 / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρr : ρ ≤ r / 3 := min_le_left _ _
  have hρ1 : ρ ≤ 1 / 2 := min_le_right _ _
  have hsmall (y : ℝ) (hy : y ∈ S) (hd : dist y s.val < r) : f y ≤ k := by
    have hym : (⟨y, hy⟩ : S) ∈ Metric.ball s r := hd
    have hyF : (⟨y, hy⟩ : S) ∈ F k := interior_subset (hball hym)
    exact hyF
  obtain ⟨K, hK, hgrowth'⟩ := hgrowth s.val
  obtain ⟨m, hm⟩ := exists_nat_ge (max (k : ℝ) (K * k))
  have hbounded : Metric.ball s.val ρ ⊆ {t | f t ≤ m} := by
    intro t ht
    have ht' : dist t s.val < ρ := ht
    by_cases hts : t ∈ S
    · exact (hsmall t hts (by linarith)).trans ((le_max_left _ _).trans hm)
    let T := Metric.closedBall t (dist t s.val) ∩ S
    have hTc : IsCompact T := (isCompact_closedBall _ _).inter_right hSc
    have hTs : s.val ∈ T := ⟨by simpa [dist_comm], s.property⟩
    obtain ⟨y, hy, hmin⟩ := hTc.exists_isMinOn ⟨s.val, hTs⟩
      (continuous_id.dist continuous_const).continuousOn
    have hyd : dist y t ≤ dist t s.val := by simpa [dist_comm] using hy.1
    have hyr : dist y s.val < r := by
      have := dist_triangle y t s.val
      linarith
    have hseg : uIoo y t ⊆ G := by
      intro z hz
      by_contra hzg
      have hzs : z ∈ S := hzg
      have hzd : dist z t < dist y t := by
        rcases le_total y t with hyt | hty
        · rw [uIoo_of_le hyt] at hz
          rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [hz.2]),
            abs_of_nonpos (by linarith)]
          linarith [hz.1]
        · rw [uIoo_comm, uIoo_of_le hty] at hz
          rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [hz.1]),
            abs_of_nonneg (by linarith)]
          linarith [hz.2]
      have hzt : z ∈ T := ⟨hzd.le.trans hyd, hzs⟩
      exact (not_lt_of_ge (hmin hzt)) hzd
    have hys : dist y s.val ≤ 1 := by
      have := dist_triangle y t s.val
      linarith
    have hts' : dist t s.val ≤ 1 := by linarith
    exact (hgrowth' y t hys hts' hseg).trans <|
      (mul_le_mul_of_nonneg_left (hsmall y hy.2 hyr) hK).trans <|
        (le_max_right _ _).trans hm
  have hsG : s.val ∈ G := mem_iUnion.mpr ⟨m,
    Metric.isOpen_ball.subset_interior_iff.mpr hbounded (Metric.mem_ball_self hρ)⟩
  exact s.property hsG


lemma mo101969_matrix_spectrum {B : Type*} [NormedCommRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) B) {z : ℂ} (hz : z ∈ spectrum ℂ T) :
    ∃ ψ : WeakDual.characterSpace ℂ B,
      z ∈ spectrum ℂ (T.map (WeakDual.CharacterSpace.toAlgHom ψ)) := by
  let M := (algebraMap ℂ (Matrix (Fin n) (Fin n) B)) z - T
  have hn : ¬ IsUnit M.det := fun h =>
    (spectrum.mem_iff.mp hz) ((Matrix.isUnit_iff_isUnit_det M).mpr h : IsUnit M)
  have hz0 : (0 : ℂ) ∈ spectrum ℂ M.det := by
    apply spectrum.mem_iff.mpr
    intro hu
    rw [map_zero, zero_sub] at hu
    apply hn
    simpa using hu.neg
  rw [← spectrum.gelfandTransform_eq, ContinuousMap.spectrum_eq_range] at hz0
  obtain ⟨ψ, hψ⟩ := hz0
  let χ := WeakDual.CharacterSpace.toAlgHom ψ
  have hc : χ M.det = 0 := hψ
  have hm : χ.toRingHom.mapMatrix M =
      (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)) z - T.map χ := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    change χ ((algebraMap ℂ (Matrix (Fin n) (Fin n) B)) z i j - T i j) =
      (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)) z i j - χ (T i j)
    rw [map_sub, Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp
  change χ.toRingHom M.det = 0 at hc
  rw [χ.toRingHom.map_det, hm] at hc
  refine ⟨ψ, spectrum.mem_iff.mpr (fun hu => ?_)⟩
  have hu' := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [hc] at hu'
  exact not_isUnit_zero hu'


lemma mo101969_real_character (F : ℝ → ℂ) (hF : Continuous F)
    (h0 : F 0 = 1) (hmul : ∀ a b, F (a + b) = F a * F b)
    (hbound : ∀ a, ‖F a‖ ≤ 1) :
    ∃ ξ : ℝ, ∀ t : ℝ, F t = Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) := by
  let H (t : ℝ) := ∫ a in 0..t, F a
  have hH (t : ℝ) : HasDerivAt H (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable (μ := volume) _ _)
      hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  obtain ⟨b, hb⟩ : ∃ b, H b ≠ 0 := by
    by_contra! h
    have hz : H = fun _ => 0 := funext h
    have hd := (hH 0).deriv
    rw [hz, deriv_const, h0] at hd
    exact zero_ne_one hd
  let c := (F b - 1) / H b
  have htranslate (t : ℝ) : H (t + b) - H t = F t * H b := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (μ := volume) 0 t) (hF.intervalIntegrable (μ := volume) t (t + b))
    change H t + (∫ a in t..t + b, F a) = H (t + b) at hadd
    rw [← hadd, add_sub_cancel_left]
    have hshift := intervalIntegral.integral_comp_add_right (a := 0) (b := b) F t
    rw [zero_add, add_comm b t] at hshift
    rw [← hshift, ← intervalIntegral.integral_const_mul]
    congr 1
    funext a
    rw [add_comm, hmul]
  have hFD (t : ℝ) : HasDerivAt F (c * F t) t := by
    have he : (fun a => (H b)⁻¹ * (H (a + b) - H a)) = F := by
      funext a
      rw [htranslate, mul_comm, mul_assoc, mul_inv_cancel₀ hb, mul_one]
    have hshift := (hH (t + b)).scomp t ((hasDerivAt_id t).add_const b)
    have hd := (hshift.sub (hH t)).const_mul ((H b)⁻¹)
    change HasDerivAt (fun a => (H b)⁻¹ * (H (a + b) - H a))
      ((H b)⁻¹ * ((1 : ℝ) • F (t + b) - F t)) t at hd
    rw [he, one_smul, hmul] at hd
    convert hd using 1
    dsimp [c]
    ring
  have hE (t : ℝ) : HasDerivAt (fun a : ℝ => Complex.exp (-c * (a : ℂ)))
      (Complex.exp (-c * (t : ℂ)) * -c) t := by
    have hd : HasDerivAt (fun a : ℝ => (a : ℂ)) 1 t := by
      exact Complex.ofRealCLM.hasDerivAt (x := t)
    simpa using (hd.const_mul (-c)).cexp
  let G (t : ℝ) := Complex.exp (-c * (t : ℂ)) * F t
  have hG (t : ℝ) : HasDerivAt G 0 t := by
    have heq : Complex.exp (-c * (t : ℂ)) * -c * F t +
        Complex.exp (-c * (t : ℂ)) * (c * F t) = 0 := by ring
    simpa only [G, heq] using ((hE t).fun_mul (hFD t))
  have hconst (t : ℝ) : G t = 1 := by
    have hh := is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt)
      (fun t => (hG t).deriv) t 0
    simpa [G, h0] using hh
  have heq (t : ℝ) : F t = Complex.exp (c * (t : ℂ)) := by
    have hm := congrArg (fun z => Complex.exp (c * (t : ℂ)) * z) (hconst t)
    change Complex.exp (c * (t : ℂ)) * (Complex.exp (-c * (t : ℂ)) * F t) =
      Complex.exp (c * (t : ℂ)) * 1 at hm
    rw [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero,
      one_mul, mul_one] at hm
    exact hm
  have hpos := hbound 1
  have hneg := hbound (-1)
  rw [heq, Complex.norm_exp] at hpos hneg
  have hc : c.re = 0 := by
    have hp := Real.exp_le_one_iff.mp hpos
    have hn := Real.exp_le_one_iff.mp hneg
    push_cast at hp hn
    simp at hp hn
    linarith
  refine ⟨c.im, fun t => ?_⟩
  have hc' : c = Complex.I * (c.im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hc]
  rw [heq, ← hc']


noncomputable abbrev mo101969_L1 (E : Type*) [NormedAddCommGroup E] :=
  Lp E 1 (volume : Measure ℝ)

lemma mo101969_convolution_norm {𝕜 : Type*} [RCLike 𝕜]
    (k f : ℝ → 𝕜) (hk : Integrable k) (hf : Integrable f) :
    (∫ x, ‖MeasureTheory.convolution k f (ContinuousLinearMap.mul 𝕜 𝕜) volume x‖) ≤
      (∫ x, ‖k x‖) * ∫ x, ‖f x‖ := by
  let L := ContinuousLinearMap.mul 𝕜 𝕜
  let M := ContinuousLinearMap.mul ℝ ℝ
  rw [← show (∫ x, MeasureTheory.convolution (fun y => ‖k y‖) (fun y => ‖f y‖) M volume x) =
      (∫ x, ‖k x‖) * ∫ x, ‖f x‖ from integral_convolution M hk.norm hf.norm]
  apply integral_mono (hk.integrable_convolution L hf).norm (hk.norm.integrable_convolution M hf.norm)
  intro x
  simp only [L, M, convolution_mul]
  exact (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall (fun _ => norm_mul _ _)))

noncomputable def mo101969_convolutionL1 {𝕜 : Type*} [RCLike 𝕜]
    (k : ℝ → 𝕜) (hk : Integrable k) :
    mo101969_L1 𝕜 →L[𝕜] mo101969_L1 𝕜 := by
  let L := ContinuousLinearMap.mul 𝕜 𝕜
  let C (f : mo101969_L1 𝕜) := MeasureTheory.convolution k f L volume
  have hC (f : mo101969_L1 𝕜) : Integrable (C f) :=
    hk.integrable_convolution L (L1.integrable_coeFn f)
  let T (f : mo101969_L1 𝕜) := (hC f).toL1 (C f)
  have hT (f : mo101969_L1 𝕜) : (T f : ℝ → 𝕜) =ᵐ[volume] C f :=
    (hC f).coeFn_toL1
  let S : mo101969_L1 𝕜 →ₗ[𝕜] mo101969_L1 𝕜 :=
    { toFun := T
      map_add' := by
        intro f g
        apply Lp.ext
        have hfg : C (f + g) =
            MeasureTheory.convolution k ((f : ℝ → 𝕜) + (g : ℝ → 𝕜)) L volume :=
          convolution_congr L Filter.EventuallyEq.rfl (Lp.coeFn_add f g)
        filter_upwards [hT (f + g), hT f, hT g, Lp.coeFn_add (T f) (T g),
          hk.ae_convolution_exists L (L1.integrable_coeFn f),
          hk.ae_convolution_exists L (L1.integrable_coeFn g)] with x hx hf hg hsum hif hig
        rw [hx, hfg, hsum]
        change _ = (T f : ℝ → 𝕜) x + (T g : ℝ → 𝕜) x
        rw [hf, hg]
        change Integrable (fun y => k y * f (x - y)) at hif
        change Integrable (fun y => k y * g (x - y)) at hig
        simp only [C, L, convolution_mul, Pi.add_apply, mul_add]
        exact integral_add hif hig
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hT (c • f), hT f, Lp.coeFn_smul c (T f)] with x hx hf hs
        have hcf : C (c • f) =
            MeasureTheory.convolution k (c • (f : ℝ → 𝕜)) L volume :=
          convolution_congr L Filter.EventuallyEq.rfl (Lp.coeFn_smul c f)
        rw [RingHom.id_apply]
        rw [hx, hcf, convolution_smul, hs]
        change c • (C f x) = c • ((T f : ℝ → 𝕜) x)
        rw [hf] }
  refine S.mkContinuous (∫ x, ‖k x‖) (fun f => ?_)
  change ‖T f‖ ≤ _
  rw [L1.norm_eq_integral_norm (T f), L1.norm_eq_integral_norm f,
    show (∫ x, ‖(T f : ℝ → 𝕜) x‖) = ∫ x, ‖C f x‖ from
      integral_congr_ae ((hT f).fun_comp norm)]
  exact mo101969_convolution_norm k f hk (L1.integrable_coeFn f)

lemma mo101969_convolutionL1_apply {𝕜 : Type*} [RCLike 𝕜]
    (k : ℝ → 𝕜) (hk : Integrable k) (f : mo101969_L1 𝕜) :
    (mo101969_convolutionL1 k hk f : ℝ → 𝕜) =ᵐ[volume]
      MeasureTheory.convolution k f (ContinuousLinearMap.mul 𝕜 𝕜) volume :=
  (hk.integrable_convolution (ContinuousLinearMap.mul 𝕜 𝕜)
    (L1.integrable_coeFn f)).coeFn_toL1

lemma mo101969_convolutionL1_norm {𝕜 : Type*} [RCLike 𝕜]
    (k : ℝ → 𝕜) (hk : Integrable k) :
    ‖mo101969_convolutionL1 k hk‖ ≤ ∫ x, ‖k x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg (fun _ => norm_nonneg _))
  intro f
  rw [L1.norm_eq_integral_norm (mo101969_convolutionL1 k hk f), L1.norm_eq_integral_norm f,
    show (∫ x, ‖(mo101969_convolutionL1 k hk f : ℝ → 𝕜) x‖) =
        ∫ x, ‖MeasureTheory.convolution k f (ContinuousLinearMap.mul 𝕜 𝕜) volume x‖ from
      integral_congr_ae ((mo101969_convolutionL1_apply k hk f).fun_comp norm)]
  exact mo101969_convolution_norm k f hk (L1.integrable_coeFn f)


lemma mo101969_isClosed_centralizer {B : Type*} [NormedRing B] (S : Set B) :
    IsClosed (Set.centralizer S) := by
  have he : Set.centralizer S = ⋂ (a : B) (_ : a ∈ S), {b | a * b = b * a} := by
    ext x
    simp [Set.mem_centralizer_iff]
  rw [he]
  exact isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

def mo101969_doubleCentralizer {B : Type*} [Ring B] [Algebra ℂ B] (S : Set B) :
    Subalgebra ℂ B := Subalgebra.centralizer ℂ (Set.centralizer S)

lemma mo101969_mem_doubleCentralizer {B : Type*} [Ring B] [Algebra ℂ B]
    {S : Set B} {x : B} :
    x ∈ mo101969_doubleCentralizer S ↔ ∀ b ∈ Set.centralizer S, b * x = x * b :=
  Subalgebra.mem_centralizer_iff ℂ

lemma mo101969_subset_doubleCentralizer {B : Type*} [Ring B] [Algebra ℂ B]
    {S : Set B} : S ⊆ mo101969_doubleCentralizer S := by
  intro x hx
  exact mo101969_mem_doubleCentralizer.mpr fun b hb => (Set.mem_centralizer_iff.mp hb x hx).symm

lemma mo101969_doubleCentralizer_comm {B : Type*} [Ring B] [Algebra ℂ B]
    {S : Set B} (hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a)
    (x y : mo101969_doubleCentralizer S) : x * y = y * x := by
  have hx : (x : B) ∈ Set.centralizer S := Set.mem_centralizer_iff.mpr fun a ha =>
    (mo101969_mem_doubleCentralizer.mp x.property) a
      (Set.mem_centralizer_iff.mpr fun b hb => hS b hb a ha)
  exact Subtype.ext ((mo101969_mem_doubleCentralizer.mp y.property) x hx)

lemma mo101969_doubleCentralizer_complete {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] (S : Set B) :
    CompleteSpace (mo101969_doubleCentralizer S) := by
  letI : IsClosed (mo101969_doubleCentralizer S : Set B) :=
    mo101969_isClosed_centralizer _
  exact IsClosed.completeSpace_coe (s := (mo101969_doubleCentralizer S : Set B))

lemma mo101969_spectrum_doubleCentralizer {B : Type*} [Ring B] [Algebra ℂ B]
    {S : Set B} (x : mo101969_doubleCentralizer S) :
    spectrum ℂ x ⊆ spectrum ℂ (x : B) := by
  intro z hz
  classical
  by_contra hb
  have hu : IsUnit ((algebraMap ℂ B) z - x) := by
    simpa [spectrum.mem_iff] using hb
  let y : mo101969_doubleCentralizer S := (algebraMap ℂ _) z - x
  obtain ⟨u, hu⟩ := hu
  have hy : (u : B) ∈ mo101969_doubleCentralizer S := by
    rw [hu]
    exact y.property
  have h_inv : (↑(u⁻¹) : B) ∈ mo101969_doubleCentralizer S := by
    apply mo101969_mem_doubleCentralizer.mpr
    intro b hb'
    change Commute b (↑(u⁻¹) : B)
    exact (show Commute b (u : B) from mo101969_mem_doubleCentralizer.mp hy b hb').units_inv_right
  let v : (mo101969_doubleCentralizer S)ˣ :=
    { val := ⟨u, hy⟩
      inv := ⟨↑(u⁻¹), h_inv⟩
      val_inv := Subtype.ext u.val_inv
      inv_val := Subtype.ext u.inv_val }
  exact (spectrum.mem_iff.mp hz) ⟨v, Subtype.ext hu⟩

lemma mo101969_exp_spectralRadius_lt_one {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [NormedAlgebra ℚ B] [CompleteSpace B] [NormOneClass B] [Nontrivial B]
    (x : B) (h : ∀ z ∈ spectrum ℂ x, z.re < 0) :
    spectralRadius ℂ (NormedSpace.exp x) < 1 := by
  let S : Set B := {x}
  let C := mo101969_doubleCentralizer S
  letI : NormedCommRing C :=
    { toNormedRing := Subalgebra.normedRing _
      mul_comm := mo101969_doubleCentralizer_comm (S := S) (by simp [S, Set.mem_singleton_iff]) }
  letI : CompleteSpace C := mo101969_doubleCentralizer_complete S
  letI : NormedAlgebra ℚ C := NormedAlgebra.restrictScalars ℚ ℂ C
  let y : C := ⟨x, mo101969_subset_doubleCentralizer (Set.mem_singleton x)⟩
  have hmap : NormedSpace.exp x = C.val (NormedSpace.exp y) :=
    (NormedSpace.map_exp C.val continuous_subtype_val y).symm
  have he (z : ℂ) (hz : z ∈ spectrum ℂ (NormedSpace.exp x)) : ‖z‖₊ < 1 := by
    rw [hmap] at hz
    have hz' := AlgHom.spectrum_apply_subset (R := ℂ) C.val _ hz
    rw [← spectrum.gelfandTransform_eq, ContinuousMap.spectrum_eq_range] at hz'
    obtain ⟨ψ, hp⟩ := hz'
    let χ := WeakDual.CharacterSpace.toAlgHom ψ
    have hzχ : χ (NormedSpace.exp y) = z := hp
    have hχc : Continuous χ := by
      change Continuous (fun w : C => (ψ : WeakDual ℂ C) w)
      exact (show C →L[ℂ] ℂ from ψ.val).continuous
    rw [NormedSpace.map_exp χ hχc, ← Complex.exp_eq_exp_ℂ] at hzχ
    have hχ : χ y ∈ spectrum ℂ y :=
      WeakDual.CharacterSpace.apply_mem_spectrum ψ y
    have hr := h (χ y) (mo101969_spectrum_doubleCentralizer y hχ)
    have hnorm : ‖z‖ < 1 := by
      rw [← hzχ, Complex.norm_exp]
      exact Real.exp_lt_one_iff.mpr hr
    exact hnorm
  exact spectrum.spectralRadius_lt_of_forall_lt _ he


lemma mo101969_pow_decay {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (x : B) (hx : spectralRadius ℂ x < 1) :
    Tendsto (fun n : ℕ => ‖x ^ n‖) atTop (𝓝 0) := by
  obtain ⟨r, hrx, hr1⟩ := exists_between hx
  have hr0 : r ≠ 0 := ne_of_gt (bot_le.trans_lt hrx)
  have hrt : r ≠ ⊤ := ne_of_lt (hr1.trans ENNReal.one_lt_top)
  let a := r.toReal
  have ha0 : 0 < a := ENNReal.toReal_pos hr0 hrt
  have ha1 : a < 1 := by
    simpa [a] using ENNReal.toReal_lt_toReal hrt ENNReal.one_ne_top |>.2 hr1
  have he := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius x).eventually
    (gt_mem_nhds hrx)
  have he' : ∀ᶠ n : ℕ in atTop, ‖x ^ n‖ ≤ a ^ n := by
    filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
    change ENNReal.ofReal (‖x ^ n‖ ^ (1 / (n : ℝ))) < r at hn
    rw [← ENNReal.ofReal_toReal hrt] at hn
    have hl := (ENNReal.ofReal_lt_ofReal_iff ha0).mp hn
    have hp := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hl hn'
    rw [← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hn'.ne', Real.rpow_one,
      Real.rpow_natCast] at hp
    exact hp.le
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) he'
    (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1)

lemma mo101969_exp_decay {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [NormedAlgebra ℝ B] [NormedAlgebra ℚ B] [CompleteSpace B] [NormOneClass B]
    [Nontrivial B] (D : B) (hD : ∀ z ∈ spectrum ℂ D, z.re < 0) :
    Tendsto (fun t : ℝ => ‖NormedSpace.exp (t • D)‖) atTop (𝓝 0) := by
  letI : NormedSpace ℝ B := (inferInstance : NormedAlgebra ℝ B).toNormedSpace
  have hp := mo101969_pow_decay _ (mo101969_exp_spectralRadius_lt_one D hD)
  have hfloor : Tendsto (fun t : ℝ => ⌊t⌋₊) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (n : ℝ)] with x hx
    by_contra! h
    have h' : (⌊x⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith [Nat.lt_floor_add_one x]
  have hc : Continuous (fun t : ℝ => ‖NormedSpace.exp (t • D)‖) :=
    (NormedSpace.exp_continuous.comp (continuous_id.smul
      (continuous_const : Continuous (fun _ : ℝ => D)))).norm
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hc.continuousOn
  have hb : ∀ᶠ t : ℝ in atTop, ‖NormedSpace.exp (t • D)‖ ≤
      ‖(NormedSpace.exp D) ^ ⌊t⌋₊‖ * C := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    let r := t - (⌊t⌋₊ : ℝ)
    have hr : r ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Nat.floor_le ht), by dsimp [r]; linarith [Nat.lt_floor_add_one t]⟩
    have he : NormedSpace.exp (t • D) =
        (NormedSpace.exp D) ^ ⌊t⌋₊ * NormedSpace.exp (r • D) := by
      have hc' : Commute ((⌊t⌋₊ : ℝ) • D) (r • D) :=
        (((Commute.refl D).smul_left (⌊t⌋₊ : ℝ)).smul_right r)
      calc
        NormedSpace.exp (t • D) = NormedSpace.exp ((⌊t⌋₊ : ℝ) • D + r • D) := by
          rw [← add_smul]
          simp [r]
        _ = _ := by
          rw [NormedSpace.exp_add_of_commute hc', Nat.cast_smul_eq_nsmul ℝ, NormedSpace.exp_nsmul]
    rw [he]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC ⟨r, hr, rfl⟩) (norm_nonneg _))
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb
  simpa using (hp.comp hfloor).mul_const C

lemma mo101969_stable_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (D : E →L[ℂ] E) (Q : ℝ → E)
    (hQ : ∀ t > 0, HasDerivAt Q (D (Q t)) t)
    (hD : ∀ z ∈ spectrum ℂ D, z.re < 0) :
    Tendsto (fun t => ‖Q t‖) atTop (𝓝 0) := by
  cases subsingleton_or_nontrivial E with
  | inl he =>
    have hz : ∀ t, Q t = 0 := fun _ => Subsingleton.elim _ _
    simp [hz]
  | inr he =>
    letI : NormedAlgebra ℝ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℝ ℂ _
    letI : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
    let V (t : ℝ) := NormedSpace.exp ((t - 1) • D) (Q 1)
    have hV (t : ℝ) : HasDerivAt V (D (V t)) t := by
      have ha := (hasDerivAt_exp_smul_const' D (t - 1)).scomp t
        ((hasDerivAt_id t).sub_const 1)
      have hd := (((ContinuousLinearMap.apply ℂ E (Q 1)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t ha)
      simpa [V, Function.comp_def, mul_apply_eq_comp] using hd
    have hV1 : V 1 = Q 1 := by simp [V]
    have hEq : ∀ t : ℝ, 1 ≤ t → Q t = V t := by
      intro t ht
      let F (u : ℝ) := Q u - V u
      have hF (u : ℝ) (hu : 1 ≤ u) : HasDerivAt F (D (F u)) u := by
        have hu' : 0 < u := lt_of_lt_of_le zero_lt_one hu
        change HasDerivAt (Q - V) (D (Q u - V u)) u
        rw [map_sub]
        exact (hQ u hu').sub (hV u)
      have hc : ContinuousOn F (Icc 1 t) :=
        fun u hu => (hF u hu.1).continuousAt.continuousWithinAt
      have hg := norm_le_gronwallBound_of_norm_deriv_right_le hc
        (fun u (hu : u ∈ Ico 1 t) => (hF u hu.1).hasDerivWithinAt)
        (δ := 0) (K := ‖D‖) (ε := 0) (by simp [F, hV1])
        (fun u _ => by simpa using D.le_opNorm (F u)) t ⟨ht, le_rfl⟩
      have hzero : ‖F t‖ ≤ 0 := by simpa [gronwallBound] using hg
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)
    have hExp := (mo101969_exp_decay D hD).comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    have hbound : ∀ᶠ t : ℝ in atTop, ‖Q t‖ ≤ ‖NormedSpace.exp ((t - 1) • D)‖ * ‖Q 1‖ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [hEq t ht]
      exact ContinuousLinearMap.le_opNorm _ _
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound
    simpa [sub_eq_add_neg] using hExp.mul_const ‖Q 1‖


noncomputable def mo101969_blockRep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} : Matrix (Fin n) (Fin n) (E →L[ℂ] E) →ₐ[ℂ]
      ((Fin n → E) →L[ℂ] (Fin n → E)) where
  toFun M := ContinuousLinearMap.pi fun i =>
    ∑ j : Fin n, (M i j).comp (ContinuousLinearMap.proj j)
  map_one' := by
    ext x i
    simp only [ContinuousLinearMap.pi_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Matrix.one_apply,
      one_apply_eq_self]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  map_mul' M N := by
    ext v i
    simp only [ContinuousLinearMap.pi_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Matrix.mul_apply, mul_apply_eq_comp, map_sum]
    rw [Finset.sum_comm]
  map_zero' := by
    ext x i
    simp [sum_apply]
  map_add' M N := by
    ext v i
    simp [sum_apply, Finset.sum_add_distrib]
  commutes' z := by
    ext x i
    simp only [ContinuousLinearMap.pi_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Matrix.algebraMap_matrix_apply, ContinuousLinearMap.algebraMap_apply]
    rw [Finset.sum_eq_single i]
    · simp [ContinuousLinearMap.algebraMap_apply]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

lemma mo101969_blockRep_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) (E →L[ℂ] E)) (v : Fin n → E) (i : Fin n) :
    ((mo101969_blockRep (E := E) (n := n)) M) v i = ∑ j : Fin n, M i j (v j) := by
  change (ContinuousLinearMap.pi (fun i => ∑ j : Fin n,
    (M i j).comp (ContinuousLinearMap.proj j))) v i = _
  simp

lemma mo101969_L1_coordinate_bound {n : ℕ} (f : ℝ → Fin n → ℝ)
    (hf : Integrable f) (Q : Fin n → mo101969_L1 ℂ)
    (hQ : ∀ i : Fin n, (Q i : ℝ → ℂ) =ᵐ[volume] fun x => (f x i : ℂ)) :
    (∫ x, ‖f x‖) ≤ n * ‖Q‖ := by
  classical
  have hint (i : Fin n) : Integrable (fun x => ‖f x i‖) :=
    ((ContinuousLinearMap.proj (R := ℝ) i).integrable_comp hf).norm
  calc
    (∫ x, ‖f x‖) ≤ ∫ x, ∑ i : Fin n, ‖f x i‖ := by
      apply integral_mono hf.norm (integrable_finsetSum _ (fun i _ => hint i))
      intro x
      exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
        (fun i => Finset.single_le_sum (fun j _ => norm_nonneg (f x j)) (Finset.mem_univ i))
    _ = ∑ i : Fin n, ‖Q i‖ := by
      rw [integral_finsetSum _ (fun i _ => hint i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [L1.norm_eq_integral_norm]
      apply integral_congr_ae
      filter_upwards [hQ i] with x hx
      rw [hx, Complex.norm_real]
    _ ≤ n * ‖Q‖ := by
      simpa using Finset.sum_le_sum (s := Finset.univ)
        (fun (i : Fin n) _ => norm_le_pi_norm Q i)

noncomputable def mo101969_setIntegralCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set ℝ) : mo101969_L1 E →L[ℝ] E := by
  let L : mo101969_L1 E →ₗ[ℝ] E :=
    { toFun := fun f => ∫ x in s, f x
      map_add' := by
        intro f g
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))]
        exact integral_add (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn
      map_smul' := by
        intro c f
        rw [RingHom.id_apply, integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f))]
        exact integral_smul c (fun x => f x) }
  refine L.mkContinuous 1 (fun f => ?_)
  rw [one_mul, L1.norm_eq_integral_norm]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (L1.integrable_coeFn f).norm (Eventually.of_forall fun _ => norm_nonneg _))

lemma mo101969_L1_integral_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure ℝ} [SFinite μ]
    (u : ℝ → mo101969_L1 E) (g : ℝ → ℝ → E)
    (hu : Integrable u μ) (hg : Integrable (Function.uncurry g) (μ.prod volume))
    (h : ∀ᵐ t ∂μ, ((u t : mo101969_L1 E) : ℝ → E) =ᵐ[volume] g t) :
    ((∫ t, u t ∂μ : mo101969_L1 E) : ℝ → E) =ᵐ[volume] fun x => ∫ t, g t x ∂μ := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ _ => (L1.integrable_coeFn (∫ t, u t ∂μ)).integrableOn)
    (fun s _ _ => hg.integral_prod_right.integrableOn)
  intro s hs hsfin
  change mo101969_setIntegralCLM s (∫ t, u t ∂μ) = _
  rw [← (mo101969_setIntegralCLM s).integral_comp_comm hu]
  calc
    (∫ t, mo101969_setIntegralCLM s (u t) ∂μ) = ∫ t, (∫ x in s, g t x ∂volume) ∂μ := by
      apply integral_congr_ae
      filter_upwards [h] with t ht
      exact integral_congr_ae (ae_restrict_of_ae ht)
    _ = _ := integral_integral_swap
      (hg.mono_measure (Measure.prod_mono (le_rfl : μ ≤ μ) (Measure.restrict_le_self (μ := volume))))


noncomputable def mo101969_shift (t : ℝ) : mo101969_L1 ℂ →L[ℂ] mo101969_L1 ℂ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x - t)
    (measurePreserving_sub_right volume t)).toContinuousLinearMap

lemma mo101969_shift_ae (t : ℝ) (f : mo101969_L1 ℂ) :
    (mo101969_shift t f : ℝ → ℂ) =ᵐ[volume] fun x => f (x - t) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume t)

lemma mo101969_shift_add (s t : ℝ) :
    mo101969_shift (s + t) = mo101969_shift s * mo101969_shift t := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  change (mo101969_shift (s + t) f : ℝ → ℂ) =ᵐ[volume]
    (mo101969_shift s (mo101969_shift t f) : ℝ → ℂ)
  have he := (measurePreserving_sub_right volume s).quasiMeasurePreserving.ae (mo101969_shift_ae t f)
  filter_upwards [mo101969_shift_ae (s + t) f, mo101969_shift_ae s (mo101969_shift t f), he]
    with x hst hs ht
  change mo101969_shift t f (x - s) = f (x - s - t) at ht
  rw [hst, hs, ht, sub_sub]

lemma mo101969_shift_zero : mo101969_shift 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  simpa using mo101969_shift_ae 0 f

lemma mo101969_shift_norm (t : ℝ) (f : mo101969_L1 ℂ) :
    ‖mo101969_shift t f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x - t)
    (measurePreserving_sub_right volume t)).norm_map f

lemma mo101969_shift_continuous_good (f : mo101969_L1 ℂ)
    (g : ℝ → ℂ) (hg : Continuous g) (hfg : (f : ℝ → ℂ) =ᵐ[volume] g) :
    Continuous (fun t => mo101969_shift t f) := by
  have gi : Integrable g := (L1.integrable_coeFn f).congr hfg
  have hgi (t : ℝ) : Integrable (fun x => g (x - t)) :=
    ((measurePreserving_sub_right volume t).integrable_comp gi.aestronglyMeasurable).mpr gi
  have ha (t : ℝ) : (mo101969_shift t f : ℝ → ℂ) =ᵐ[volume] fun x => g (x - t) :=
    (mo101969_shift_ae t f).trans ((measurePreserving_sub_right volume t).quasiMeasurePreserving.ae hfg)
  rw [continuous_iff_continuousAt]
  intro s
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let w (t x : ℝ) := ‖g (x - t) - g (x - s)‖ - ‖g (x - t)‖ + ‖g (x - s)‖
  have hw (t : ℝ) : (∫ x, w t x) = ‖mo101969_shift t f - mo101969_shift s f‖ := by
    rw [L1.norm_eq_integral_norm]
    have he : (∫ x, ‖(mo101969_shift t f - mo101969_shift s f) x‖) =
        ∫ x, ‖g (x - t) - g (x - s)‖ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (mo101969_shift t f) (mo101969_shift s f), ha t, ha s]
        with x hsub ht hs
      simp only [Pi.sub_apply] at hsub
      rw [hsub, ht, hs]
    rw [he]
    let a (x : ℝ) := ‖g (x - t) - g (x - s)‖
    let b (x : ℝ) := ‖g (x - t)‖
    let c (x : ℝ) := ‖g (x - s)‖
    have haI : Integrable a := ((hgi t).sub (hgi s)).norm
    have hbI : Integrable b := (hgi t).norm
    have hcI : Integrable c := (hgi s).norm
    have hadd := integral_add (haI.sub hbI) hcI
    have hsub := integral_sub haI hbI
    change (∫ x, w t x) = ∫ x, a x
    calc
      _ = (∫ x, (a - b) x) + ∫ x, c x := hadd
      _ = _ := by
        change (∫ x, a x - b x) + (∫ x, c x) = _
        rw [hsub]
        change (∫ x, a x) - (∫ x, ‖g (x - t)‖) + (∫ x, ‖g (x - s)‖) = _
        rw [integral_sub_right_eq_self (fun x => ‖g x‖) t,
          integral_sub_right_eq_self (fun x => ‖g x‖) s, sub_add_cancel]
  have hw0 (x : ℝ) : Tendsto (fun t => w t x) (𝓝 s) (𝓝 0) := by
    have hc : Continuous (fun t => w t x) := by
      unfold w
      fun_prop
    simpa [w] using hc.continuousAt.tendsto (x := s)
  have hwle (t x : ℝ) : ‖w t x‖ ≤ 2 * ‖g (x - s)‖ := by
    have hnon : 0 ≤ w t x := by
      have hh := norm_le_insert' (g (x - t)) (g (x - s))
      dsimp [w]
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnon]
    have hh := norm_sub_le (g (x - t)) (g (x - s))
    dsimp [w]
    linarith
  have htend := tendsto_integral_filter_of_dominated_convergence
    (fun x => 2 * ‖g (x - s)‖)
    (Eventually.of_forall (fun t => (show Continuous (w t) from by
      unfold w
      fun_prop).aestronglyMeasurable))
    (Eventually.of_forall fun t => Eventually.of_forall (hwle t))
    ((hgi s).norm.const_mul 2) (Eventually.of_forall hw0)
  simpa only [hw, integral_zero] using htend

lemma mo101969_shift_continuous (f : mo101969_L1 ℂ) :
    Continuous (fun t => mo101969_shift t f) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  have hd : Dense {f : mo101969_L1 ℂ | ∃ g, (f : ℝ → ℂ) =ᵐ[volume] g ∧
      HasCompactSupport g ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) g} :=
    Lp.dense_hasCompactSupport_contDiff ENNReal.one_ne_top
  obtain ⟨v, ⟨g, hvg, _, hg⟩, hv⟩ := hd.exists_dist_lt f (show 0 < ε / 3 by positivity)
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuous_iff.mp
    (mo101969_shift_continuous_good v g hg.continuous hvg) s (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have he (r : ℝ) : dist (mo101969_shift r f) (mo101969_shift r v) = dist v f := by
    rw [dist_comm, dist_eq_norm, dist_eq_norm, ← map_sub, mo101969_shift_norm]
  have h₁ := dist_triangle (mo101969_shift t f) (mo101969_shift t v) (mo101969_shift s f)
  have h₂ := dist_triangle (mo101969_shift t v) (mo101969_shift s v) (mo101969_shift s f)
  rw [he] at h₁
  rw [dist_comm (mo101969_shift s v), he] at h₂
  rw [dist_comm] at hv
  linarith [hδg t ht]

lemma mo101969_integrable_shift_smul (k : ℝ → ℂ) (hk : Integrable k)
    (f : mo101969_L1 ℂ) :
    Integrable (fun t => k t • mo101969_shift t f) := by
  apply Integrable.mono' (hk.norm.mul_const ‖f‖)
    (hk.aestronglyMeasurable.smul (mo101969_shift_continuous f).aestronglyMeasurable)
  exact Eventually.of_forall (fun t => by
    change ‖k t • mo101969_shift t f‖ ≤ ‖k t‖ * ‖f‖
    rw [norm_smul, mo101969_shift_norm])

lemma mo101969_convolutionL1_strongIntegral (k : ℝ → ℂ) (hk : Integrable k)
    (f : mo101969_L1 ℂ) :
    mo101969_convolutionL1 k hk f = ∫ t, k t • mo101969_shift t f := by
  have hg : Integrable (fun p : ℝ × ℝ => k p.1 * f (p.2 - p.1))
      ((volume : Measure ℝ).prod volume) :=
    (hk.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) (L1.integrable_coeFn f)).swap
  have he : ∀ᵐ t : ℝ ∂volume,
      ((k t • mo101969_shift t f : mo101969_L1 ℂ) : ℝ → ℂ) =ᵐ[volume] fun x => k t * f (x - t) :=
    Eventually.of_forall fun t => by
      filter_upwards [Lp.coeFn_smul (k t) (mo101969_shift t f), mo101969_shift_ae t f] with x h₁ h₂
      simpa [h₂] using h₁
  apply Lp.ext
  exact (mo101969_convolutionL1_apply k hk f).trans
    (mo101969_L1_integral_ae (fun t => k t • mo101969_shift t f)
      (fun t x => k t * f (x - t)) (mo101969_integrable_shift_smul k hk f) hg he).symm


lemma mo101969_convolutionL1_sub_kernel (k l : ℝ → ℂ) (hk : Integrable k) (hl : Integrable l) :
    mo101969_convolutionL1 (k - l) (hk.sub hl) =
      mo101969_convolutionL1 k hk - mo101969_convolutionL1 l hl := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [sub_apply, mo101969_convolutionL1_strongIntegral]
  rw [← integral_sub (mo101969_integrable_shift_smul k hk f) (mo101969_integrable_shift_smul l hl f)]
  congr 1
  funext t
  exact sub_smul _ _ _

lemma mo101969_shift_convolutionL1 (k : ℝ → ℂ) (hk : Integrable k) (t : ℝ) :
    mo101969_shift t * mo101969_convolutionL1 k hk =
      mo101969_convolutionL1 (fun x => k (x - t))
        (((measurePreserving_sub_right volume t).integrable_comp hk.aestronglyMeasurable).mpr hk) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  let T := mo101969_convolutionL1 k hk
  let U := mo101969_convolutionL1 (fun x => k (x - t))
    (((measurePreserving_sub_right volume t).integrable_comp hk.aestronglyMeasurable).mpr hk)
  change (mo101969_shift t (T f) : ℝ → ℂ) =ᵐ[volume] (U f : ℝ → ℂ)
  have he := (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae
    (mo101969_convolutionL1_apply k hk f)
  filter_upwards [mo101969_shift_ae t (T f), he, mo101969_convolutionL1_apply _ _ f]
    with x h₁ h₂ h₃
  change T f (x - t) = _ at h₂
  rw [h₁, h₂, h₃, convolution_eq_swap, convolution_eq_swap]
  congr 1
  funext y
  change k (x - t - y) * f y = k (x - y - t) * f y
  rw [sub_right_comm]

lemma mo101969_shift_convolution_continuous (k : ℝ → ℂ) (hk : Integrable k) :
    Continuous (fun t => mo101969_shift t * mo101969_convolutionL1 k hk) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp
    (mo101969_shift_continuous (hk.toL1 k)) s ε hε
  refine ⟨δ, hδ, fun t ht => ?_⟩
  apply lt_of_le_of_lt _ (hcont t ht)
  let c (r : ℝ) := fun x => k (x - r)
  have hc (r : ℝ) : Integrable (c r) :=
    ((measurePreserving_sub_right volume r).integrable_comp hk.aestronglyMeasurable).mpr hk
  have he (r : ℝ) : (mo101969_shift r (hk.toL1 k) : ℝ → ℂ) =ᵐ[volume] c r :=
    (mo101969_shift_ae r (hk.toL1 k)).trans
      ((measurePreserving_sub_right volume r).quasiMeasurePreserving.ae hk.coeFn_toL1)
  have hr : dist (mo101969_shift t (hk.toL1 k)) (mo101969_shift s (hk.toL1 k)) =
      ∫ x, ‖(c t - c s) x‖ := by
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (mo101969_shift t (hk.toL1 k)) (mo101969_shift s (hk.toL1 k)),
      he t, he s] with x hsub ht hs
    simp only [Pi.sub_apply] at hsub ⊢
    rw [hsub, ht, hs]
  rw [hr, dist_eq_norm, mo101969_shift_convolutionL1, mo101969_shift_convolutionL1]
  change ‖mo101969_convolutionL1 (c t) (hc t) - mo101969_convolutionL1 (c s) (hc s)‖ ≤ _
  rw [← mo101969_convolutionL1_sub_kernel]
  exact mo101969_convolutionL1_norm _ _

noncomputable abbrev mo101969_shiftAlgebra :=
  mo101969_doubleCentralizer (range mo101969_shift)

lemma mo101969_shift_commute : ∀ a ∈ range mo101969_shift, ∀ b ∈ range mo101969_shift,
    a * b = b * a := by
  rintro a ⟨s, rfl⟩ b ⟨t, rfl⟩
  rw [← mo101969_shift_add, ← mo101969_shift_add, add_comm]

noncomputable instance mo101969_shiftAlgebra_normedCommRing : NormedCommRing mo101969_shiftAlgebra :=
  { toNormedRing := Subalgebra.normedRing _
    mul_comm := mo101969_doubleCentralizer_comm mo101969_shift_commute }

instance mo101969_shiftAlgebra_completeSpace : CompleteSpace mo101969_shiftAlgebra :=
  mo101969_doubleCentralizer_complete _

noncomputable def mo101969_shiftC (t : ℝ) : mo101969_shiftAlgebra :=
  ⟨mo101969_shift t, mo101969_subset_doubleCentralizer (mem_range_self t)⟩

noncomputable def mo101969_convolutionC (k : ℝ → ℂ) (hk : Integrable k) :
    mo101969_shiftAlgebra := by
  refine ⟨mo101969_convolutionL1 k hk, mo101969_mem_doubleCentralizer.mpr ?_⟩
  intro B hB
  apply ContinuousLinearMap.ext
  intro f
  simp only [mul_apply_eq_comp, mo101969_convolutionL1_strongIntegral]
  rw [← B.integral_comp_comm (mo101969_integrable_shift_smul k hk f)]
  congr 1
  funext t
  have hc := (Set.mem_centralizer_iff.mp hB (mo101969_shift t) (mem_range_self t)).symm
  have he := congrArg (fun T : mo101969_L1 ℂ →L[ℂ] mo101969_L1 ℂ => T f) hc
  change B (mo101969_shift t f) = mo101969_shift t (B f) at he
  rw [map_smul, he]

lemma mo101969_convolutionC_character (ψ : WeakDual.characterSpace ℂ mo101969_shiftAlgebra)
    (l : ℝ → ℂ) (hl : Integrable l) (hn : ψ (mo101969_convolutionC l hl) ≠ 0) :
    ∃ ξ : ℝ, ∀ k : ℝ → ℂ, ∀ hk : Integrable k,
      ψ (mo101969_convolutionC k hk) =
        ∫ t : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * k t := by
  let C := mo101969_shiftAlgebra
  let χ := WeakDual.CharacterSpace.toAlgHom ψ
  let χL : C →L[ℂ] ℂ := ψ.val
  let V := mo101969_convolutionC l hl
  have hχV : χ V ≠ 0 := hn
  let F (t : ℝ) := χ (mo101969_shiftC t)
  have hVcont : Continuous fun t => mo101969_shiftC t * V := by
    apply continuous_induced_rng.2
    exact mo101969_shift_convolution_continuous l hl
  have hF : Continuous F := by
    have he (t : ℝ) : F t = χL (mo101969_shiftC t * V) / χ V := by
      change χ (mo101969_shiftC t) = χ (mo101969_shiftC t * V) / χ V
      rw [map_mul, mul_div_cancel_right₀ _ hχV]
    rw [show F = _ from funext he]
    exact (χL.continuous.comp hVcont).div_const _
  have h0 : F 0 = 1 := by
    have e : mo101969_shiftC 0 = 1 := Subtype.ext mo101969_shift_zero
    simp [F, e]
  have hmul (s t : ℝ) : F (s + t) = F s * F t := by
    have e : mo101969_shiftC (s + t) = mo101969_shiftC s * mo101969_shiftC t :=
      Subtype.ext (mo101969_shift_add s t)
    simp [F, e]
  have hnorm (t : ℝ) : ‖mo101969_shiftC t‖ ≤ 1 := by
    change ‖mo101969_shift t‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [mo101969_shift_norm, one_mul]
  letI : Nontrivial (mo101969_L1 ℂ) := by
    cases subsingleton_or_nontrivial (mo101969_L1 ℂ) with
    | inl h => exact False.elim (hχV (by
        have hV : V = 0 := Subtype.ext (Subsingleton.elim _ _)
        simp [hV]))
    | inr h => exact h
  letI : NormOneClass C := ⟨show ‖(1 : mo101969_L1 ℂ →L[ℂ] mo101969_L1 ℂ)‖ = 1 from norm_one⟩
  letI : NormedSpace ℂ C := (mo101969_shiftAlgebra.toSubmodule).normedSpace
  letI : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ ℂ _
  have hFbound (t : ℝ) : ‖F t‖ ≤ 1 :=
    (spectrum.norm_le_norm_of_mem (WeakDual.CharacterSpace.apply_mem_spectrum ψ
      (mo101969_shiftC t))).trans (hnorm t)
  obtain ⟨ξ, hξ⟩ := mo101969_real_character F hF h0 hmul hFbound
  refine ⟨ξ, fun k hk => ?_⟩
  let W (t : ℝ) : C := k t • (mo101969_shiftC t * V)
  letI : SecondCountableTopologyEither ℝ (↥C) := ⟨Or.inl inferInstance⟩
  have hm : AEStronglyMeasurable W volume := by
    have hVsm : StronglyMeasurable (fun t : ℝ => mo101969_shiftC t * V) :=
      hVcont.stronglyMeasurable
    apply (hk.aestronglyMeasurable.stronglyMeasurable_mk.smul hVsm).aestronglyMeasurable.congr
    filter_upwards [hk.aestronglyMeasurable.ae_eq_mk] with t ht
    change hk.aestronglyMeasurable.mk k t • (mo101969_shiftC t * V) =
      k t • (mo101969_shiftC t * V)
    rw [ht]
  have hW : Integrable W := by
    apply Integrable.mono' (hk.norm.mul_const ‖V‖) hm
    refine Eventually.of_forall fun t => ?_
    change ‖k t • (mo101969_shiftC t * V)‖ ≤ _
    rw [norm_smul]
    gcongr
    exact (norm_mul_le _ _).trans
      (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right (hnorm t) (norm_nonneg V)))
  let incl : C →L[ℂ] (mo101969_L1 ℂ →L[ℂ] mo101969_L1 ℂ) :=
    mo101969_shiftAlgebra.toSubmodule.subtypeL
  have hprod : mo101969_convolutionC k hk * V = ∫ t, W t := by
    apply Subtype.ext
    change _ = incl (∫ t, W t)
    rw [← incl.integral_comp_comm hW]
    apply ContinuousLinearMap.ext
    intro f
    let ev := ContinuousLinearMap.apply ℂ (mo101969_L1 ℂ) f
    change mo101969_convolutionL1 k hk ((V : mo101969_L1 ℂ →L[ℂ] mo101969_L1 ℂ) f) =
      ev (∫ t, incl (W t))
    rw [← ev.integral_comp_comm (incl.integrable_comp hW)]
    exact mo101969_convolutionL1_strongIntegral k hk _
  have hχprod := congrArg χL hprod
  rw [← χL.integral_comp_comm hW] at hχprod
  change χ (mo101969_convolutionC k hk * V) = ∫ t, χ (W t) at hχprod
  rw [map_mul] at hχprod
  have hχW (t : ℝ) : χ (W t) =
      (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * k t) * χ V := by
    change χ (k t • (mo101969_shiftC t * V)) = _
    rw [map_smul, map_mul, smul_eq_mul, ← show F t = χ (mo101969_shiftC t) from rfl, hξ]
    ring
  simp_rw [hχW] at hχprod
  rw [integral_mul_const] at hχprod
  exact mul_right_cancel₀ hχV hχprod


lemma mo101969_block_spectrum_character {E C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    [NormedCommRing C] [NormedAlgebra ℂ C] [CompleteSpace C]
    (J : C →ₐ[ℂ] (E →L[ℂ] E))
    (M : Matrix (Fin n) (Fin n) C) {z : ℂ}
    (hz : z ∈ spectrum ℂ ((mo101969_blockRep (E := E) (n := n)) (J.mapMatrix M))) :
    ∃ ψ : WeakDual.characterSpace ℂ C,
      z ∈ spectrum ℂ (M.map (WeakDual.CharacterSpace.toAlgHom ψ)) := by
  let Φ : Matrix (Fin n) (Fin n) C →ₐ[ℂ] ((Fin n → E) →L[ℂ] (Fin n → E)) :=
    (mo101969_blockRep (E := E) (n := n)).comp (J.mapMatrix)
  exact mo101969_matrix_spectrum M (AlgHom.spectrum_apply_subset (R := ℂ) Φ M hz)

lemma mo101969_character_matrix_gap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n → Fin n → ℝ → ℂ) (hk : ∀ i j, Integrable (k i j))
    (hkdef : ∀ i j x, k i j x = (h x i j : ℂ))
    (ε : ℝ) (hA : ∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), z.re ≤ -ε)
    (hspec : ∀ t : ℝ, ∀ z ∈ spectrum ℂ
      (A.map (algebraMap ℝ ℂ) + OMA.S_mo_101969.fourier h t), z.re ≤ -ε)
    (ψ : WeakDual.characterSpace ℂ mo101969_shiftAlgebra)
    (N : Matrix (Fin n) (Fin n) ℂ)
    (hN : ∀ i j, N i j = (A i j : ℂ) + ψ (mo101969_convolutionC (k i j) (hk i j)))
    {z : ℂ} (hz : z ∈ spectrum ℂ N) : z.re ≤ -ε := by
  classical
  by_cases hn : ∃ i j : Fin n, ψ (mo101969_convolutionC (k i j) (hk i j)) ≠ 0
  · obtain ⟨i, j, hij⟩ := hn
    obtain ⟨ξ, hξ⟩ := mo101969_convolutionC_character ψ (k i j) (hk i j) hij
    have heq : N = A.map (algebraMap ℝ ℂ) + OMA.S_mo_101969.fourier h ξ := by
      ext i' j'
      rw [hN i' j', hξ (k i' j') (hk i' j')]
      simp only [hkdef, OMA.S_mo_101969.fourier, Matrix.add_apply, Matrix.map_apply,
        Matrix.of_apply] <;> rfl
    rw [heq] at hz
    exact hspec ξ z hz
  · push_neg at hn
    have heq : N = A.map (algebraMap ℝ ℂ) := by
      ext i j
      rw [hN i j, hn i j, add_zero]
      rfl
    rw [heq] at hz
    exact hA z hz

lemma mo101969_eval_convolution_entry
    (ψ : WeakDual.characterSpace ℂ mo101969_shiftAlgebra)
    (a : ℂ) (k : ℝ → ℂ) (hk : Integrable k) :
    WeakDual.CharacterSpace.toAlgHom ψ
      ((algebraMap ℂ (↥mo101969_shiftAlgebra)) a + mo101969_convolutionC k hk) =
        a + ψ (mo101969_convolutionC k hk) := by
  rw [map_add, AlgHom.map_algebraMap] <;> rfl

lemma mo101969_lift_convolution_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n → Fin n → ℝ → ℂ) (hk : ∀ i j, Integrable (k i j)) :
    mo101969_shiftAlgebra.val.mapMatrix
        (Matrix.of fun i j => algebraMap ℂ (↥mo101969_shiftAlgebra) (A i j : ℂ) +
          mo101969_convolutionC (k i j) (hk i j)) =
      Matrix.of fun i j => algebraMap ℂ (mo101969_L1 ℂ →L[ℂ] mo101969_L1 ℂ) (A i j : ℂ) +
        mo101969_convolutionL1 (k i j) (hk i j) := by
  apply Matrix.ext
  intro i j
  change mo101969_shiftAlgebra.val
    ((algebraMap ℂ (↥mo101969_shiftAlgebra)) (A i j : ℂ) + mo101969_convolutionC (k i j) (hk i j)) = _
  rw [map_add, AlgHom.map_algebraMap] <;> rfl

lemma mo101969_block_spectral_gap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (k : Fin n → Fin n → ℝ → ℂ) (hk : ∀ i j, Integrable (k i j))
    (hkdef : ∀ i j x, k i j x = (h x i j : ℂ))
    (ε : ℝ) (hA : ∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), z.re ≤ -ε)
    (hspec : ∀ t : ℝ, ∀ z ∈ spectrum ℂ
      (A.map (algebraMap ℝ ℂ) + OMA.S_mo_101969.fourier h t), z.re ≤ -ε)
    {z : ℂ}
    (hz : z ∈ spectrum ℂ ((mo101969_blockRep (E := mo101969_L1 ℂ) (n := n))
      (Matrix.of fun i j => algebraMap ℂ _ (A i j : ℂ) + mo101969_convolutionL1 (k i j) (hk i j)))) :
    z.re ≤ -ε := by
  let C := mo101969_shiftAlgebra
  letI : NormedCommRing C := mo101969_shiftAlgebra_normedCommRing
  letI : CompleteSpace C := mo101969_shiftAlgebra_completeSpace
  letI : NormedAlgebra ℂ C := {
    toAlgebra := C.algebra
    norm_smul_le := fun r x => by
      change ‖r • (x : mo101969_L1 ℂ →L[ℂ] mo101969_L1 ℂ)‖ ≤ ‖r‖ * ‖(x : mo101969_L1 ℂ →L[ℂ] mo101969_L1 ℂ)‖
      exact (norm_smul _ _).le }
  let M : Matrix (Fin n) (Fin n) C :=
    Matrix.of fun i j => algebraMap ℂ C (A i j : ℂ) + mo101969_convolutionC (k i j) (hk i j)
  have hz' : z ∈ spectrum ℂ ((mo101969_blockRep (E := mo101969_L1 ℂ) (n := n)) (C.val.mapMatrix M)) := by
    have he := mo101969_lift_convolution_matrix A k hk
    change z ∈ spectrum ℂ ((mo101969_blockRep (E := mo101969_L1 ℂ) (n := n))
      (mo101969_shiftAlgebra.val.mapMatrix
        (Matrix.of fun i j => algebraMap ℂ (↥mo101969_shiftAlgebra) (A i j : ℂ) +
          mo101969_convolutionC (k i j) (hk i j))))
    rw [he]
    exact hz
  have hex : ∃ ψ : WeakDual.characterSpace ℂ C,
      z ∈ spectrum ℂ (M.map (WeakDual.CharacterSpace.toAlgHom ψ)) :=
    mo101969_block_spectrum_character (E := mo101969_L1 ℂ) (C := C) (n := n)
      (z := z) C.val M hz'
  obtain ⟨ψ, hψ⟩ := hex
  let χ := WeakDual.CharacterSpace.toAlgHom ψ
  have hM (i j : Fin n) : M.map χ i j =
      (A i j : ℂ) + ψ (mo101969_convolutionC (k i j) (hk i j)) := by
    change χ ((algebraMap ℂ C) (A i j : ℂ) + mo101969_convolutionC (k i j) (hk i j)) = _
    exact mo101969_eval_convolution_entry ψ (A i j : ℂ) (k i j) (hk i j)
  exact mo101969_character_matrix_gap A h k hk hkdef ε hA hspec ψ (M.map χ) hM hψ



lemma mo101969_joint_deriv_measurable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q r : ℝ → ℝ → E) (hm : ∀ t, AEStronglyMeasurable (q t) volume)
    (hd : ∀ t x, HasDerivAt (fun s => q s x) (r t x) t) :
    AEStronglyMeasurable (Function.uncurry r) ((volume : Measure ℝ).prod volume) := by
  classical
  let m (a : ℚ) := (hm (a : ℝ)).mk (q a)
  have he : ∀ᵐ x ∂volume, ∀ a : ℚ, q a x = m a x :=
    ae_all_iff.mpr (fun a => (hm (a : ℝ)).ae_eq_mk)
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  let G := Nᶜ
  have hG : MeasurableSet G := hNm.compl
  have hg : ∀ᵐ x ∂volume, x ∈ G := by
    apply ae_iff.mpr
    simpa [G] using hN0
  have hqcont (x : ℝ) : Continuous (fun t => q t x) :=
    continuous_iff_continuousAt.mpr fun t => (hd t x).continuousAt
  let q' (t : ℝ) := G.indicator (q t)
  let r' (t : ℝ) := G.indicator (r t)
  have hqcont' (x : ℝ) : Continuous (fun t => q' t x) := by
    by_cases hx : x ∈ G
    · simpa only [q', indicator_of_mem hx] using hqcont x
    · simpa only [q', indicator_of_notMem hx] using
        (continuous_const : Continuous (fun _ : ℝ => (0 : E)))
  have hqm' (a : ℚ) : StronglyMeasurable (q' a) := by
    have eq : q' a = G.indicator (m a) := by
      ext x
      by_cases hx : x ∈ G
      · have hall : ∀ b : ℚ, q b x = m b x := by
          by_contra hb
          exact hx (hNsub hb)
        simp only [q', indicator_of_mem hx, hall a]
      · simp only [q', indicator_of_notMem hx]
    rw [eq]
    exact (hm (a : ℝ)).stronglyMeasurable_mk.indicator hG
  have hqmt (t : ℝ) : StronglyMeasurable (q' t) := by
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp
      ((Rat.denseRange_cast (𝕜 := ℝ)) t)
    choose v hv using hu
    apply stronglyMeasurable_of_tendsto atTop (f := fun n => q' (u n))
    · intro n
      rw [← hv n]
      exact hqm' (v n)
    · apply tendsto_pi_nhds.mpr
      intro x
      exact ((hqcont' x).tendsto t).comp hut
  have hq' := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hqcont' hqmt
  have hd' (t x : ℝ) : HasDerivAt (fun s => q' s x) (r' t x) t := by
    by_cases hx : x ∈ G
    · simpa only [q', r', indicator_of_mem hx] using hd t x
    · simpa only [q', r', indicator_of_notMem hx] using (hasDerivAt_const t (0 : E))
  let a (n : ℕ) := ((n + 1 : ℕ) : ℝ)⁻¹
  have ha : Tendsto a atTop (𝓝[({0} : Set ℝ)ᶜ] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      ((tendsto_add_atTop_iff_nat 1).mpr tendsto_natCast_atTop_atTop),
      Eventually.of_forall fun n => ?_⟩
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp [a, ne_of_gt hn]
  let D (n : ℕ) (p : ℝ × ℝ) := (a n)⁻¹ • (q' (p.1 + a n) p.2 - q' p.1 p.2)
  have hD (n : ℕ) : StronglyMeasurable (D n) := by
    have hh : Measurable (fun p : ℝ × ℝ => (p.1 + a n, p.2)) := by fun_prop
    have hc := hq'.comp_measurable hh
    exact (hc.sub hq').const_smul _
  have hr' : StronglyMeasurable (Function.uncurry r') :=
    stronglyMeasurable_of_tendsto atTop hD <| tendsto_pi_nhds.mpr
      (fun p => (hd' p.1 p.2).tendsto_slope_zero.comp ha)
  apply hr'.aestronglyMeasurable.congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hg] with p hp
  exact indicator_of_mem hp _


lemma mo101969_pointwise_timeFTC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (q r : ℝ → ℝ → E)
    (hd : ∀ t x, HasDerivAt (fun s => q s x) (r t x) t)
    {a b : ℝ} (hab : a ≤ b)
    (hi : Integrable (Function.uncurry r) ((volume.restrict (Ioc a b)).prod volume)) :
    (fun x => ∫ s in Ioc a b, r s x) =ᵐ[volume] fun x => q b x - q a x := by
  filter_upwards [hi.swap.prod_right_ae] with x hx
  have hx' : IntegrableOn (fun s => r s x) (Ioc a b) := hx
  have hInt : IntervalIntegrable (fun s => r s x) volume a b := by
    refine ⟨hx', ?_⟩
    have he : Ioc b a = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact (not_lt_of_ge (ht.2.trans hab)) ht.1
    simp [he]
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t x) hInt

lemma mo101969_pointwise_product_integrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ → ℝ → E)
    (hm : AEStronglyMeasurable (Function.uncurry r) ((volume : Measure ℝ).prod volume))
    {a b C : ℝ} (hr : ∀ t ∈ Ioc a b, Integrable (r t))
    (hC : ∀ t ∈ Ioc a b, (∫ x, ‖r t x‖) ≤ C) :
    Integrable (Function.uncurry r) ((volume.restrict (Ioc a b)).prod volume) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have hm' : AEStronglyMeasurable (Function.uncurry r) (μ.prod volume) :=
    hm.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have ha : ∀ᵐ t ∂μ, t ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
  apply (integrable_prod_iff hm').mpr
  refine ⟨ha.mono hr, ?_⟩
  apply Integrable.mono' (integrable_const C) hm'.norm.integral_prod_right'
  refine ha.mono (fun t ht => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact hC t ht

lemma mo101969_L1_time_lipschitz_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q r : ℝ → ℝ → E) (Q : ℝ → mo101969_L1 E)
    (hq : ∀ t, (Q t : ℝ → E) =ᵐ[volume] q t)
    (hd : ∀ t x, HasDerivAt (fun s => q s x) (r t x) t)
    (hm : AEStronglyMeasurable (Function.uncurry r) ((volume : Measure ℝ).prod volume))
    {a b C : ℝ} (hab : a ≤ b) (hr : ∀ t ∈ Ioc a b, Integrable (r t))
    (hC : ∀ t ∈ Ioc a b, (∫ x, ‖r t x‖) ≤ C) :
    ‖Q b - Q a‖ ≤ C * (b - a) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have hi := mo101969_pointwise_product_integrable r hm hr hC
  have he := mo101969_pointwise_timeFTC q r hd hab hi
  have hdist : ((Q b - Q a : mo101969_L1 E) : ℝ → E) =ᵐ[volume]
      (fun x => ∫ s, r s x ∂μ) := by
    filter_upwards [Lp.coeFn_sub (Q b) (Q a), hq b, hq a, he] with x hx hb ha hh
    simp only [Pi.sub_apply] at hx
    rw [hx, hb, ha, ← hh]
  rw [L1.norm_eq_integral_norm]
  calc
    _ = ∫ x, ‖∫ s, r s x ∂μ‖ := integral_congr_ae (hdist.fun_comp norm)
    _ ≤ ∫ x, (∫ s, ‖r s x‖ ∂μ) := integral_mono
      hi.integral_prod_right.norm hi.norm.integral_prod_right
      (fun x => norm_integral_le_integral_norm _)
    _ = ∫ s, (∫ x, ‖r s x‖ ∂volume) ∂μ := (integral_integral_swap hi.norm).symm
    _ ≤ ∫ _s, C ∂μ := integral_mono_ae hi.norm.integral_prod_left
      (integrable_const C) ((ae_restrict_mem measurableSet_Ioc).mono hC)
    _ = _ := by
      simp [μ, integral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]


lemma mo101969_L1_time_lipschitz {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q r : ℝ → ℝ → E) (Q R : ℝ → mo101969_L1 E)
    (hq : ∀ t, (Q t : ℝ → E) =ᵐ[volume] q t)
    (hr : ∀ t, (R t : ℝ → E) =ᵐ[volume] r t)
    (hd : ∀ t x, HasDerivAt (fun s => q s x) (r t x) t)
    (hm : AEStronglyMeasurable (Function.uncurry r) ((volume : Measure ℝ).prod volume))
    {a b C : ℝ} (hC : ∀ t ∈ uIcc a b, ‖R t‖ ≤ C) :
    ‖Q b - Q a‖ ≤ C * ‖b - a‖ := by
  have rule (u v : ℝ) (huv : u ≤ v) (hc : ∀ t ∈ Ioc u v, ‖R t‖ ≤ C) :
      ‖Q v - Q u‖ ≤ C * (v - u) :=
    mo101969_L1_time_lipschitz_aux q r Q hq hd hm huv
      (fun t _ => (L1.integrable_coeFn (R t)).congr (hr t))
      (fun t ht => by
        rw [← show (∫ x, ‖R t x‖) = ∫ x, ‖r t x‖ from integral_congr_ae ((hr t).fun_comp norm),
          ← L1.norm_eq_integral_norm]
        exact hc t ht)
  rcases le_total a b with hab | hba
  · rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)]
    exact rule a b hab (fun t ht => hC t (by rw [uIcc_of_le hab]; exact ⟨ht.1.le, ht.2⟩))
  · rw [norm_sub_rev (Q b), Real.norm_of_nonpos (sub_nonpos.mpr hba), neg_sub]
    exact rule b a hba (fun t ht => hC t (by
      rw [uIcc_comm, uIcc_of_le hba]
      exact ⟨ht.1.le, ht.2⟩))

lemma mo101969_L1_hasDerivAt_of_continuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q r : ℝ → ℝ → E) (Q R : ℝ → mo101969_L1 E)
    (hq : ∀ t, (Q t : ℝ → E) =ᵐ[volume] q t)
    (hr : ∀ t, (R t : ℝ → E) =ᵐ[volume] r t)
    (hd : ∀ t x, HasDerivAt (fun s => q s x) (r t x) t)
    (hm : AEStronglyMeasurable (Function.uncurry r) ((volume : Measure ℝ).prod volume))
    {t : ℝ} (hR : ContinuousAt R t) :
    HasDerivAt Q (R t) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hR ε hε
  let q' (s x : ℝ) := q s x - s • r t x
  let r' (s x : ℝ) := r s x - r t x
  let Q' (s : ℝ) := Q s - s • R t
  let R' (s : ℝ) := R s - R t
  have hq' (s : ℝ) : (Q' s : ℝ → E) =ᵐ[volume] q' s := by
    filter_upwards [Lp.coeFn_sub (Q s) (s • R t), Lp.coeFn_smul s (R t), hq s, hr t]
      with x h₁ h₂ h₃ h₄
    simp only [Pi.sub_apply, Pi.smul_apply] at h₁ h₂
    simp only [Q', q', h₁, h₂, h₃, h₄]
  have hr' (s : ℝ) : (R' s : ℝ → E) =ᵐ[volume] r' s := by
    filter_upwards [Lp.coeFn_sub (R s) (R t), hr s, hr t] with x h₁ h₂ h₃
    simp only [Pi.sub_apply] at h₁
    simp only [R', r', h₁, h₂, h₃]
  have hd' (s x : ℝ) : HasDerivAt (fun u => q' u x) (r' s x) s := by
    change HasDerivAt ((fun u => q u x) - (fun u => id u • r t x)) _ s
    simpa only [one_smul] using (hd s x).sub ((hasDerivAt_id s).smul_const (r t x))
  have hm' : AEStronglyMeasurable (Function.uncurry r') ((volume : Measure ℝ).prod volume) :=
    hm.sub ((L1.integrable_coeFn (R t)).aestronglyMeasurable.congr (hr t) |>.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd)
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  have hc : ∀ u ∈ uIcc t s, ‖R' u‖ ≤ ε := by
    intro u hu
    have hu' : dist u t < δ := by
      rcases le_total t s with hts | hst
      · rw [uIcc_of_le hts] at hu
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        have hh : dist s t < δ := hs
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)] at hh
        linarith [hu.2]
      · rw [uIcc_comm, uIcc_of_le hst] at hu
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2)]
        have hh : dist s t < δ := hs
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)] at hh
        linarith [hu.1]
    exact (by simpa only [R', dist_eq_norm] using (hball hu').le)
  have he := mo101969_L1_time_lipschitz q' r' Q' R' hq' hr' hd' hm' hc
  change ‖Q s - s • R t - (Q t - t • R t)‖ ≤ _ at he
  rwa [sub_smul, sub_sub_sub_comm] at ⊢


lemma mo101969_coordinate_equation {n : ℕ} (q : ℝ → ℝ → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hderiv : ∀ τ ∈ Ici (0 : ℝ), ∀ x : ℝ,
      HasDerivWithinAt (fun s => q s x)
        (A.mulVec (q τ x) + OMA.S_mo_101969.convolution h (q τ) x) (Ici 0) τ)
    (hq : ∀ τ ∈ Ici (0 : ℝ), Bornology.IsBounded (range (q τ)) ∧ Integrable (q τ))
    (k : Fin n → Fin n → ℝ → ℂ) (hk : ∀ i j, Integrable (k i j))
    (hkdef : ∀ i j x, k i j x = (h x i j : ℂ))
    (Q : ℝ → Fin n → mo101969_L1 ℂ)
    (hQ : ∀ t i, (Q t i : ℝ → ℂ) =ᵐ[volume] fun x => (q (t ^ 2) x i : ℂ)) :
    ∃ r : ℝ → Fin n → ℝ → ℂ,
      (∀ t i x, HasDerivAt (fun s : ℝ => (q (s ^ 2) x i : ℂ)) (r t i x) t) ∧
      (∀ t i, (((2 * t) • ((mo101969_blockRep (E := mo101969_L1 ℂ) (n := n))
        (Matrix.of fun i j => algebraMap ℂ _ (A i j : ℂ) +
          mo101969_convolutionL1 (k i j) (hk i j))) (Q t) i : mo101969_L1 ℂ) : ℝ → ℂ)
        =ᵐ[volume] r t i) := by
  let qp (t : ℝ) (i : Fin n) (x : ℝ) : ℂ := q (t ^ 2) x i
  let C (t : ℝ) (i j : Fin n) := MeasureTheory.convolution (k i j) (qp t j)
    (ContinuousLinearMap.mul ℂ ℂ) volume
  let r (t : ℝ) (i : Fin n) (x : ℝ) :=
    (2 * t) • ∑ j : Fin n, ((A i j : ℂ) * qp t j x + C t i j x)
  refine ⟨r, ?_, ?_⟩
  · intro t i x
    have H (i j : Fin n) : Integrable (fun y => h (x - y) i j * q (t ^ 2) y j) := by
      have hqj : Integrable (fun y => q (t ^ 2) y j) := by
        let L : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
        change Integrable (fun y => L (q (t ^ 2) y))
        exact L.integrable_comp (hq _ (sq_nonneg t)).2
      have hhij : Integrable (fun y => h y i j) := by
        simpa only [Complex.reCLM_apply, hkdef, Complex.ofReal_re] using
          Complex.reCLM.integrable_comp (hk i j)
      have hhShift : Integrable (fun y => h (x - y) i j) :=
        ((Measure.measurePreserving_sub_left volume x).integrable_comp hhij.aestronglyMeasurable).mpr hhij
      obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (hq _ (sq_nonneg t)).1
      have hb : ∀ᵐ y : ℝ ∂volume, ‖q (t ^ 2) y j‖ ≤ B :=
        Eventually.of_forall fun y => (norm_le_pi_norm (q (t ^ 2) y) j).trans (hB _ (mem_range_self y))
      exact (hhShift.bdd_mul hqj.aestronglyMeasurable hb).congr
        (Eventually.of_forall (fun _ => mul_comm _ _))
    have hvec : Integrable (fun y => (h (x-y)).mulVec (q (t ^ 2) y)) := by
      apply integrable_pi_iff.mpr
      intro i'
      simpa only [Matrix.mulVec, dotProduct] using
        (integrable_finsetSum (Finset.univ : Finset (Fin n)) (fun j _ => H i' j))
    have hconv : (OMA.S_mo_101969.convolution h (q (t ^ 2)) x i : ℂ) =
        ∑ j : Fin n, C t i j x := by
      have he := ((Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))).integral_comp_comm hvec
      change (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))
        (∫ y, (h (x - y)).mulVec (q (t ^ 2) y)) = _
      rw [← he]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        Complex.ofRealCLM_apply, Matrix.mulVec, dotProduct, map_sum, Complex.ofReal_mul]
      rw [integral_finsetSum]
      · congr 1
        funext j
        rw [show C t i j x =
            MeasureTheory.convolution (k i j) (qp t j) (ContinuousLinearMap.mul ℂ ℂ) volume x from rfl,
          convolution_eq_swap]
        simp only [ContinuousLinearMap.mul_apply', hkdef, qp]
      · intro j _
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using
          Complex.ofRealCLM.integrable_comp (H i j)
    have hd := (hderiv (t ^ 2) (sq_nonneg t) x)
    have hi := ((Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))).hasFDerivAt.comp_hasDerivWithinAt _ hd
    have ht : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have hcp := hi.scomp_hasDerivAt t (h := fun s : ℝ => s ^ 2) ht (fun s => sq_nonneg s)
    change HasDerivAt (fun s : ℝ => (q (s^2) x i : ℂ))
      ((2 * t) • (((A.mulVec (q (t^2) x) + OMA.S_mo_101969.convolution h (q (t^2)) x) i : ℝ) : ℂ)) t at hcp
    rw [Pi.add_apply, Complex.ofReal_add, hconv] at hcp
    simpa [r, qp, Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using hcp
  · intro t i
    have hCi (j : Fin n) : (mo101969_convolutionL1 (k i j) (hk i j) (Q t j) : ℝ → ℂ)
        =ᵐ[volume] C t i j := by
      apply (mo101969_convolutionL1_apply _ _ _).trans
      rw [convolution_congr _ EventuallyEq.rfl (hQ t j)]
    simp only [mo101969_blockRep_apply, Matrix.of_apply, Pi.smul_apply]
    change ((((2 * t) • ∑ j : Fin n, ((algebraMap ℂ (mo101969_L1 ℂ →L[ℂ] mo101969_L1 ℂ))
      (A i j : ℂ) + mo101969_convolutionL1 (k i j) (hk i j)) (Q t j)) : mo101969_L1 ℂ) :
        ℝ → ℂ) =ᵐ[volume] r t i
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.algebraMap_apply]
    have hterms (j : Fin n) : (((A i j : ℂ) • Q t j +
        mo101969_convolutionL1 (k i j) (hk i j) (Q t j) : mo101969_L1 ℂ) : ℝ → ℂ)
        =ᵐ[volume] fun x => (A i j : ℂ) * qp t j x + C t i j x := by
      filter_upwards [Lp.coeFn_add ((A i j : ℂ) • Q t j)
        (mo101969_convolutionL1 (k i j) (hk i j) (Q t j)),
        Lp.coeFn_smul (A i j : ℂ) (Q t j), hQ t j, hCi j] with x h₁ h₂ h₃ h₄
      simp only [Pi.add_apply, Pi.smul_apply] at h₁ h₂
      rw [h₁, h₂, h₃, h₄, smul_eq_mul]
    have hsum := Lp.coeFn_finsetSum (p := (1 : ℝ≥0∞)) (μ := volume)
      Finset.univ (fun j : Fin n =>
        (A i j : ℂ) • Q t j + mo101969_convolutionL1 (k i j) (hk i j) (Q t j))
    filter_upwards [hsum, ae_all_iff.mpr hterms,
      Lp.coeFn_smul (2 * t) (∑ j : Fin n, ((A i j : ℂ) • Q t j +
        mo101969_convolutionL1 (k i j) (hk i j) (Q t j)))] with x h₁ h₂ h₃
    rw [h₃]
    simp only [Pi.smul_apply, Finset.sum_apply] at *
    rw [h₁]
    apply congrArg (fun z : ℂ => (2 * t) • z)
    exact Finset.sum_congr rfl (fun j _ => h₂ j)


lemma mo101969_curve_sublevel_closed {n : ℕ}
    (q : ℝ → Fin n → ℝ → ℂ) (Q : ℝ → Fin n → mo101969_L1 ℂ)
    (hq : ∀ t i, (Q t i : ℝ → ℂ) =ᵐ[volume] q t i)
    (hc : ∀ i x, Continuous (fun t => q t i x))
    (W : Fin n → mo101969_L1 ℂ) {C : ℝ} (hC : 0 ≤ C) :
    IsClosed {t | ‖Q t - W‖ ≤ C} := by
  have he : {t | ‖Q t - W‖ ≤ C} = ⋂ i : Fin n,
      {t | (∫⁻ x, ‖q t i x - W i x‖ₑ) ≤ ENNReal.ofReal C} := by
    ext t
    rw [mem_iInter]
    change ‖Q t - W‖ ≤ C ↔ _
    rw [pi_norm_le_iff_of_nonneg hC]
    apply forall_congr'
    intro i
    have hqW : Integrable (fun x => q t i x - W i x) :=
      ((L1.integrable_coeFn (Q t i)).congr (hq t i)).sub (L1.integrable_coeFn (W i))
    have hx : ((Q t i - W i : mo101969_L1 ℂ) : ℝ → ℂ) =ᵐ[volume]
        fun x => q t i x - W i x := by
      filter_upwards [Lp.coeFn_sub (Q t i) (W i), hq t i] with x h₁ h₂
      simpa only [Pi.sub_apply, h₂] using h₁
    have hn : ‖Q t i - W i‖ = ∫ x, ‖q t i x - W i x‖ :=
      (L1.norm_eq_integral_norm _).trans (integral_congr_ae (hx.fun_comp norm))
    change ‖Q t i - W i‖ ≤ C ↔ _
    rw [hn, ← ENNReal.ofReal_le_ofReal_iff hC,
      ofReal_integral_eq_lintegral_ofReal hqW.norm (Eventually.of_forall fun _ => norm_nonneg _)]
    simp only [ofReal_norm, mem_setOf_eq]
  rw [he]
  apply isClosed_iInter
  intro i
  exact mo101969_norm_sublevel_closed _
    (fun t => ((L1.integrable_coeFn (Q t i)).congr (hq t i)).sub (L1.integrable_coeFn (W i)))
    (fun x => (hc i x).sub continuous_const) _

lemma mo101969_curve_eq_on_closure {E : Type*} [NormedAddCommGroup E]
    (Q W : ℝ → E) (hsub : ∀ w : E, ∀ C ≥ (0 : ℝ), IsClosed {t | ‖Q t - w‖ ≤ C})
    (hW : Continuous W) {S : Set ℝ} (h : EqOn Q W S) {t : ℝ} (ht : t ∈ closure S) :
    Q t = W t := by
  letI : (𝓝[S] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht
  have hT : Tendsto Q (𝓝[S] t) (𝓝 (W t)) :=
    (hW.continuousAt.continuousWithinAt : ContinuousWithinAt W S t).congr'
      (eventuallyEq_iff_exists_mem.mpr ⟨S, self_mem_nhdsWithin, h.symm⟩)
  by_contra hn
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have he : ∀ᶠ u in 𝓝[S] t, ‖Q u - W t‖ ≤ ‖Q t - W t‖ / 2 := by
    have hT' := tendsto_iff_norm_sub_tendsto_zero.mp hT
    exact (hT'.eventually (gt_mem_nhds (show (0 : ℝ) < ‖Q t - W t‖ / 2 by positivity))).mono
      (fun _ hu => hu.le)
  have ht' := (hsub (W t) (‖Q t - W t‖ / 2) (by positivity)).mem_of_tendsto
    (show Tendsto id (𝓝[S] t) (𝓝 t) from nhdsWithin_le_nhds) he
  change ‖Q t - W t‖ ≤ ‖Q t - W t‖ / 2 at ht'
  linarith

lemma mo101969_curve_local_ode {n : ℕ}
    (q r : ℝ → Fin n → ℝ → ℂ) (Q : ℝ → Fin n → mo101969_L1 ℂ)
    (D : (Fin n → mo101969_L1 ℂ) →L[ℂ] Fin n → mo101969_L1 ℂ)
    (hq : ∀ t i, (Q t i : ℝ → ℂ) =ᵐ[volume] q t i)
    (hr : ∀ t i, (((2 * t) • D (Q t) i : mo101969_L1 ℂ) : ℝ → ℂ) =ᵐ[volume] r t i)
    (hd : ∀ t i x, HasDerivAt (fun s => q s i x) (r t i x) t)
    {t : ℝ} {M : ℝ} (hM : 0 ≤ M) (hQ : ∀ᶠ u in 𝓝 t, ‖Q u‖ ≤ M) :
    HasDerivAt Q ((2 * t) • D (Q t)) t := by
  let R (u : ℝ) : Fin n → mo101969_L1 ℂ := (2 * u) • D (Q u)
  have hm (i : Fin n) : AEStronglyMeasurable (Function.uncurry (fun u => r u i))
      ((volume : Measure ℝ).prod volume) :=
    mo101969_joint_deriv_measurable _ _
      (fun u => (L1.integrable_coeFn (Q u i)).aestronglyMeasurable.congr (hq u i))
      (fun u => hd u i)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hQ.and (Metric.ball_mem_nhds t zero_lt_one))
  have hbound (u : ℝ) (hu : u ∈ Metric.ball t δ) (i : Fin n) :
      ‖R u i‖ ≤ (2 * (‖t‖ + 1)) * (‖D‖ * M) := by
    obtain ⟨huM, hu1⟩ := hball hu
    have hu1' : ‖u - t‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu1
    have hnu : ‖u‖ ≤ ‖t‖ + 1 := by linarith [norm_le_insert' u t]
    have hi := (norm_le_pi_norm (D (Q u)) i).trans ((D.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left huM (norm_nonneg _)))
    change ‖(2 * u) • D (Q u) i‖ ≤ _
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    gcongr
  have hc : ContinuousAt Q t := continuousAt_pi.mpr fun i => by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun u => (2 * (‖t‖ + 1)) * (‖D‖ * M) * ‖u - t‖)
    · filter_upwards [Metric.ball_mem_nhds t hδ] with u hu
      have hseg : uIcc t u ⊆ Metric.ball t δ := by
        rw [← segment_eq_uIcc]
        exact (convex_ball _ _).segment_subset (Metric.mem_ball_self hδ) hu
      exact mo101969_L1_time_lipschitz (fun s => q s i) (fun s => r s i)
        (fun s => Q s i) (fun s => R s i) (fun s => hq s i) (fun s => hr s i)
        (fun s => hd s i) (hm i) (fun v hv => hbound v (hseg hv) i)
    · have hcont : Continuous fun u : ℝ => (2 * (‖t‖ + 1)) * (‖D‖ * M) * ‖u - t‖ := by
        fun_prop
      simpa using hcont.tendsto t
  have hRc : ContinuousAt R t := by
    exact (continuous_const.mul continuous_id).continuousAt.smul (D.continuous.continuousAt.comp hc)
  apply hasDerivAt_pi.mpr
  intro i
  exact mo101969_L1_hasDerivAt_of_continuous (fun s => q s i) (fun s => r s i)
    (fun s => Q s i) (fun s => R s i) (fun s => hq s i) (fun s => hr s i)
    (fun s => hd s i) (hm i) (continuousAt_pi.mp hRc i)


lemma mo101969_curve_square_ode {n : ℕ}
    (q r : ℝ → Fin n → ℝ → ℂ) (Q : ℝ → Fin n → mo101969_L1 ℂ)
    (D : (Fin n → mo101969_L1 ℂ) →L[ℂ] Fin n → mo101969_L1 ℂ)
    (hq : ∀ t i, (Q t i : ℝ → ℂ) =ᵐ[volume] q t i)
    (hr : ∀ t i, (((2 * t) • D (Q t) i : mo101969_L1 ℂ) : ℝ → ℂ) =ᵐ[volume] r t i)
    (hd : ∀ t i x, HasDerivAt (fun s => q s i x) (r t i x) t) :
    ∀ t : ℝ, HasDerivAt Q ((2 * t) • D (Q t)) t := by
  let E := Fin n → mo101969_L1 ℂ
  letI : NormedAlgebra ℝ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℝ ℂ _
  letI : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  let G : Set ℝ := ⋃ k : ℕ, interior {t | ‖Q t‖ ≤ k}
  have hsub (W : E) (C : ℝ) (hC : 0 ≤ C) : IsClosed {t | ‖Q t - W‖ ≤ C} :=
    mo101969_curve_sublevel_closed q Q hq
      (fun i x => continuous_iff_continuousAt.mpr fun t => (hd t i x).continuousAt) W hC
  have hlocal (t : ℝ) (ht : t ∈ G) : HasDerivAt Q ((2 * t) • D (Q t)) t := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp ht
    apply mo101969_curve_local_ode q r Q D hq hr hd (M := k) (by positivity)
    exact mem_interior_iff_mem_nhds.mp hk
  let B (t : ℝ) := NormedSpace.exp ((t ^ 2) • D)
  let B' (t : ℝ) := NormedSpace.exp ((-(t ^ 2)) • D)
  have hcB : Continuous B := by
    change Continuous (fun t : ℝ => NormedSpace.exp ((t ^ 2) • D))
    exact NormedSpace.exp_continuous.comp (by fun_prop)
  have hcB' : Continuous B' := by
    change Continuous (fun t : ℝ => NormedSpace.exp ((-(t ^ 2)) • D))
    exact NormedSpace.exp_continuous.comp (by fun_prop)
  have hinv (t : ℝ) : B t * B' t = 1 := by
    have hc : Commute ((t ^ 2 : ℝ) • D) ((-(t ^ 2) : ℝ) • D) :=
      ((Commute.refl D).smul_left (t ^ 2 : ℝ)).smul_right (-(t ^ 2) : ℝ)
    dsimp [B, B']
    rw [← NormedSpace.exp_add_of_commute hc, ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  let F (t : ℝ) := B' t (Q t)
  have hF (t : ℝ) (ht : t ∈ G) : HasDerivAt F 0 t := by
    have hp : HasDerivAt (fun u : ℝ => -(u ^ 2)) (-(2 * t)) t := by
      have hp0 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact hp0.neg
    have hB : HasDerivAt B' ((-(2 * t)) • (B' t * D)) t :=
      (hasDerivAt_exp_smul_const D (-(t ^ 2))).scomp t (h := fun u : ℝ => -(u ^ 2)) hp
    let L := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
    have hL := L.hasFDerivAt.comp_hasDerivAt t hB
    have hf := hL.clm_apply (hlocal t ht)
    change HasDerivAt F (((-(2 * t)) • (B' t * D)) (Q t) +
      B' t ((2 * t) • D (Q t))) t at hf
    have hzero : ((-(2 * t)) • (B' t * D)) (Q t) + B' t ((2 * t) • D (Q t)) = 0 := by
      rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.smul_apply, mul_apply_eq_comp,
        neg_smul, neg_add_cancel]
    rwa [hzero] at hf
  have hQF (t : ℝ) : Q t = B t (F t) := by
    change Q t = (B t * B' t) (Q t)
    rw [hinv, one_apply_eq_self]
  have hG : G = univ := by
    apply mo101969_automatic_local_bound (fun t => ‖Q t‖)
    · intro k
      simpa only [sub_zero] using hsub 0 k (by positivity)
    · intro s
      obtain ⟨K₁, hK₁⟩ :=
        (isCompact_closedBall s 1).bddAbove_image hcB.norm.continuousOn
      obtain ⟨K₂, hK₂⟩ :=
        (isCompact_closedBall s 1).bddAbove_image hcB'.norm.continuousOn
      let K := max 1 (max 0 K₁ * max 0 K₂)
      have hK : 1 ≤ K := le_max_left _ _
      refine ⟨K, zero_le_one.trans hK, fun a b ha hb hseg => ?_⟩
      by_cases hab : a = b
      · subst b
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right hK (norm_nonneg (Q a)))
      let u := min a b
      let v := max a b
      have huv : u < v := by
        rcases lt_or_gt_of_ne hab with h | h <;> simp [u, v, min_eq_left, min_eq_right,
          max_eq_left, max_eq_right, h.le, h]
      let m := (u + v) / 2
      have hm : m ∈ Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have heq : EqOn F (fun _ => F m) (Ioo u v) := by
        intro t ht
        exact (convex_Ioo u v).is_const_of_fderivWithin_eq_zero
          (fun w hw => (hF w (hseg hw)).differentiableAt.differentiableWithinAt)
          (fun w hw => by
            rw [(hF w (hseg hw)).hasFDerivAt.hasFDerivWithinAt.fderivWithin
              (uniqueDiffOn_Ioo u v w hw)]
            simp) ht hm
      let W (t : ℝ) := B t (F m)
      have hcW : Continuous W := (ContinuousLinearMap.apply ℂ E (F m)).continuous.comp hcB
      have hEqW : EqOn Q W (Ioo u v) := by
        intro t ht
        rw [hQF t, heq ht]
      have hqa : Q a = W a := mo101969_curve_eq_on_closure Q W hsub hcW hEqW (by
        rw [closure_Ioo huv.ne]
        exact ⟨min_le_left _ _, le_max_left _ _⟩)
      have hqb : Q b = W b := mo101969_curve_eq_on_closure Q W hsub hcW hEqW (by
        rw [closure_Ioo huv.ne]
        exact ⟨min_le_right _ _, le_max_right _ _⟩)
      have hFa : F a = F m := by
        change B' a (Q a) = F m
        rw [hqa]
        change (B' a * B a) (F m) = _
        have hh : B' a * B a = 1 := by
          have hcomm : Commute ((-(a ^ 2) : ℝ) • D) ((a ^ 2 : ℝ) • D) :=
            ((Commute.refl D).smul_left (-(a ^ 2) : ℝ)).smul_right (a ^ 2 : ℝ)
          dsimp [B, B']
          rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, neg_add_cancel, zero_smul,
            NormedSpace.exp_zero]
        rw [hh, one_apply_eq_self]
      have hle₁ : ‖B b‖ ≤ max 0 K₁ := (hK₁ ⟨b, hb, rfl⟩).trans (le_max_right _ _)
      have hle₂ : ‖B' a‖ ≤ max 0 K₂ := (hK₂ ⟨a, ha, rfl⟩).trans (le_max_right _ _)
      calc
        ‖Q b‖ = ‖B b (B' a (Q a))‖ := by rw [hqb, show B' a (Q a) = F m from hFa]
        _ ≤ ‖B b‖ * (‖B' a‖ * ‖Q a‖) :=
          ((B b).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((B' a).le_opNorm _) (norm_nonneg _))
        _ ≤ K * ‖Q a‖ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul hle₁ hle₂ (norm_nonneg _) (le_max_left _ _)).trans (le_max_right _ _))
            (norm_nonneg _)
  exact fun t => hlocal t (hG.symm ▸ mem_univ t)


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101969.main) := by
  rintro ⟨n, q, A, h, hderiv, hq, hhcont, hhbound, hhint, ⟨ε, hε, hA, hspec⟩, hlim⟩
  let k (i j : Fin n) (x : ℝ) : ℂ := h x i j
  have hk (i j : Fin n) : Integrable (k i j) :=
    Complex.ofRealCLM.integrable_comp (hhint i j)
  let M : Matrix (Fin n) (Fin n) (mo101969_L1 ℂ →L[ℂ] mo101969_L1 ℂ) :=
    Matrix.of fun i j => algebraMap ℂ _ (A i j : ℂ) + mo101969_convolutionL1 (k i j) (hk i j)
  let D := (mo101969_blockRep (E := mo101969_L1 ℂ) (n := n)) M
  let qC (t : ℝ) (i : Fin n) (x : ℝ) : ℂ := q (max t 0) x i
  have hqC (t : ℝ) (i : Fin n) : Integrable (qC t i) := by
    let L : (Fin n → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
    change Integrable (fun x => L (q (max t 0) x))
    exact L.integrable_comp (hq _ (le_max_right t 0)).2
  let Q (t : ℝ) (i : Fin n) : mo101969_L1 ℂ := (hqC t i).toL1 (qC t i)
  let Qsq (t : ℝ) := Q (t ^ 2)
  have hQsq (t : ℝ) (i : Fin n) : (Qsq t i : ℝ → ℂ) =ᵐ[volume]
      (fun x => (q (t ^ 2) x i : ℂ)) := by
    exact (hqC (t ^ 2) i).coeFn_toL1.trans
      (Eventually.of_forall fun x => by dsimp [qC]; rw [max_eq_left (sq_nonneg t)])
  obtain ⟨r, hrDiff, hrAE⟩ :=
    mo101969_coordinate_equation q A h hderiv hq k hk (fun _ _ _ => rfl) Qsq hQsq
  have hsquare := mo101969_curve_square_ode _ r Qsq D hQsq hrAE hrDiff
  have hregular : ∀ t > 0, HasDerivAt Q (D (Q t)) t := by
    intro t ht
    have hc := (hsquare (Real.sqrt t)).scomp t (h := Real.sqrt) (Real.hasDerivAt_sqrt ht.ne')
    change HasDerivAt (fun s => Q ((Real.sqrt s) ^ 2))
      ((1 / (2 * Real.sqrt t)) • ((2 * Real.sqrt t) • D (Q ((Real.sqrt t) ^ 2)))) t at hc
    rw [Real.sq_sqrt ht.le, smul_smul, div_mul_cancel₀ _ (by positivity), one_smul] at hc
    apply hc.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (congrArg Q (Real.sq_sqrt (le_of_lt hs))).symm
  have hspecD : ∀ z ∈ spectrum ℂ D, z.re < 0 := by
    intro z hz
    exact (mo101969_block_spectral_gap A h k hk (fun _ _ _ => rfl) ε hA hspec hz).trans_lt
      (neg_lt_zero.mpr hε)
  have htend := mo101969_stable_ode D Q hregular hspecD
  apply hlim
  refine ⟨0, integrable_zero _ _ _, ?_⟩
  simp only [Pi.zero_apply, sub_zero]
  have hbounded : ∀ᶠ t : ℝ in atTop, (∫ x, ‖q t x‖) ≤ n * ‖Q t‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    apply mo101969_L1_coordinate_bound _ (hq t ht).2
    intro i
    exact (hqC t i).coeFn_toL1.trans
      (Eventually.of_forall fun x => by dsimp [qC]; rw [max_eq_left ht])
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
    hbounded
  simpa using htend.const_mul (n : ℝ)

