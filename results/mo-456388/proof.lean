import OMAStatements.S_mo_456388
open Filter Topology OMA.S_mo_456388

universe u

theorem oma_weak_iff {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : ℕ → E) :
    Tendsto (fun n => (show WeakSpace ℂ E from a n)) atTop (𝓝 0) ↔
      ∀ f : StrongDual ℂ E, Tendsto (fun n => f (a n)) atTop (𝓝 0) := by
  let j := NormedSpace.inclusionInDoubleDualWeak ℂ E
  have hj := NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℂ E
  have hh : Tendsto (fun n => j (show WeakSpace ℂ E from a n)) atTop (𝓝 (j 0)) ↔
      Tendsto (fun n => (show WeakSpace ℂ E from a n)) atTop (𝓝 0) :=
    hj.tendsto_nhds_iff.symm
  rw [map_zero] at hh
  rw [← hh, tendsto_iff_forall_eval_tendsto_topDualPairing]
  rfl

theorem oma_dp_pair {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (dp : HasDunfordPettisProperty (StrongDual ℂ A))
    (y : ℕ → StrongDual ℂ A)
    (hy : Tendsto (fun n => (show WeakSpace ℂ (StrongDual ℂ A) from y n)) atTop (𝓝 0))
    (a : ℕ → A)
    (ha : ∀ f : StrongDual ℂ A, Tendsto (fun n => f (a n)) atTop (𝓝 0)) :
    Tendsto (fun n => y n (a n)) atTop (𝓝 0) := by
  let j := NormedSpace.inclusionInDoubleDual ℂ A
  have hj : Tendsto (fun n => (show WeakSpace ℂ (StrongDual ℂ (StrongDual ℂ A)) from j (a n)))
      atTop (𝓝 0) := (oma_weak_iff (fun n => j (a n))).2 fun f => ha (f.comp j)
  exact dp y (fun n => j (a n)) hy hj

noncomputable def oma_residual {A : Type u} [NonUnitalCStarAlgebra A] (e : A) : A →L[ℂ] A :=
  ContinuousLinearMap.id ℂ A -
    (ContinuousLinearMap.mul ℂ A e + (ContinuousLinearMap.mul ℂ A).flip e -
      (ContinuousLinearMap.mul ℂ A e).comp ((ContinuousLinearMap.mul ℂ A).flip e))

-- A fixed multiplier cutoff has representatives in the original algebra.
theorem oma_dp_cut {A : Type u} [NonUnitalCStarAlgebra A]
    (dp : HasDunfordPettisProperty (StrongDual ℂ A))
    (y : ℕ → StrongDual ℂ A) (x : ℕ → multiplierAlgebra A)
    (hy : Tendsto (fun n => (show WeakSpace ℂ (StrongDual ℂ A) from y n)) atTop (𝓝 0))
    (hx : ∀ f : StrongDual ℂ A, Tendsto (fun n => (x n).val f) atTop (𝓝 0))
    (e : A) :
    Tendsto (fun n => (x n).val (y n) - (x n).val ((y n).comp (oma_residual e)))
      atTop (𝓝 0) := by
  classical
  let L := ContinuousLinearMap.mul ℂ A e
  let R := (ContinuousLinearMap.mul ℂ A).flip e
  let T := L + R - L.comp R
  change Tendsto (fun n => (x n).val (y n) -
      (x n).val ((y n).comp (ContinuousLinearMap.id ℂ A - T))) atTop (𝓝 0)
  have hm (n : ℕ) :
      (∃ b : A, ∀ f : StrongDual ℂ A, (x n).val (f.comp L) = f b) ∧
      (∃ c : A, ∀ f : StrongDual ℂ A, (x n).val (f.comp R) = f c) := (x n).property e
  choose b hb using fun n => (hm n).1
  choose c hc using fun n => (hm n).2
  let a := fun n => b n + c n - R (b n)
  have he (n : ℕ) (f : StrongDual ℂ A) : (x n).val (f.comp T) = f (a n) := by
    have hh : f.comp T = f.comp L + f.comp R - (f.comp R).comp L := by
      ext z
      simp [T, L, R, mul_assoc]
    rw [hh, map_sub, map_add, hb, hc, hb]
    simp [a, R]
  have ha := oma_dp_pair dp y hy a fun f => by
    simpa only [← he] using hx (f.comp T)
  convert ha using 1
  ext n
  rw [← he]
  have hh : (y n).comp (ContinuousLinearMap.id ℂ A - T) = y n - (y n).comp T := by
    ext z
    simp
  rw [hh, map_sub]
  abel

theorem oma_real_vanish (v : ℕ → ℝ) (C : ℝ)
    (h : ∀ s : Finset ℕ, |∑ i ∈ s, v i| ≤ C) :
    Tendsto (fun n => |v n|) atTop (𝓝 0) := by
  classical
  apply Summable.tendsto_atTop_zero
  apply summable_of_sum_le (c := C + C) (fun n => abs_nonneg (v n))
  intro s
  let p := fun i => 0 ≤ v i
  have hp := (abs_le.mp (h (s.filter p))).2
  have hn := (abs_le.mp (h (s.filter fun i => ¬ p i))).1
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  have h₁ : ∑ i ∈ s.filter p, |v i| = ∑ i ∈ s.filter p, v i :=
    Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2
  have h₂ : ∑ i ∈ s.filter (fun i => ¬ p i), |v i| =
      -(∑ i ∈ s.filter (fun i => ¬ p i), v i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2)
  rw [h₁, h₂]
  linarith

-- The positive localized terms have uniformly bounded finite sums in the unitization.
theorem oma_cutoff_weak_null {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A]
    (e z : ℕ → A) (he₀ : e 0 = 0)
    (he : ∀ n, 0 ≤ e n ∧ ‖e n‖ ≤ 1)
    (he' : ∀ n, e n ≤ e (n + 1))
    (hz : ∀ n, 0 ≤ z n ∧ ‖z n‖ ≤ 1) :
    ∀ f : StrongDual ℂ A,
      Tendsto (fun n => f ((e (n + 1) - e n) * z n * (e (n + 1) - e n))) atTop (𝓝 0) := by
  classical
  let ι := Unitization.inrNonUnitalStarAlgHom ℂ A
  let E : ℕ → Unitization ℂ A := fun n => ι (e n)
  let c : ℕ → Unitization ℂ A := fun n => E (n + 1) - E n
  let b : ℕ → A := fun n => (e (n + 1) - e n) * z n * (e (n + 1) - e n)
  have heU (n : ℕ) : E n ∈ Set.Icc (0 : Unitization ℂ A) 1 :=
    CStarAlgebra.inr_mem_Icc_iff_norm_le.mpr (he n)
  have hzU (n : ℕ) : ι (z n) ∈ Set.Icc (0 : Unitization ℂ A) 1 :=
    CStarAlgebra.inr_mem_Icc_iff_norm_le.mpr (hz n)
  have hc (n : ℕ) : 0 ≤ c n := by
    apply sub_nonneg.mpr
    exact (Unitization.inr_le_iff _ _ (IsSelfAdjoint.of_nonneg (he n).1)
      (IsSelfAdjoint.of_nonneg (he (n + 1)).1)).2 (he' n)
  have hc1 (n : ℕ) : c n ≤ 1 := (sub_le_self _ (heU n).1).trans (heU (n + 1)).2
  have hcb (n : ℕ) : star (c n) = c n := (IsSelfAdjoint.of_nonneg (hc n)).star_eq
  have hbi (n : ℕ) : ι (b n) = c n * ι (z n) * c n := by
    simp [b, c, E, map_mul, map_sub]
  have hb (n : ℕ) : 0 ≤ ι (b n) ∧ ι (b n) ≤ c n := by
    rw [hbi]
    constructor
    · have h := star_left_conjugate_le_conjugate (hzU n).1 (c n)
      simpa only [mul_zero, zero_mul, hcb] using h
    · have h := star_left_conjugate_le_conjugate (hzU n).2 (c n)
      simp only [mul_one, hcb] at h
      refine h.trans (sub_nonneg.mp ?_)
      have hcom : Commute (c n) (1 - c n) :=
        (Commute.one_right (c n)).sub_right (Commute.refl (c n))
      simpa only [mul_sub, mul_one] using Commute.mul_nonneg (hc n) (sub_nonneg.mpr (hc1 n)) hcom
  have htel (N : ℕ) : ∑ i ∈ Finset.range N, c i = E N := by
    induction N with
    | zero => simp [E, he₀]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [c]
      abel
  have hs (s : Finset ℕ) : ‖∑ i ∈ s, b i‖ ≤ 1 := by
    obtain ⟨N, hN⟩ := s.exists_nat_subset_range
    have hsum : ∑ i ∈ s, ι (b i) ∈ Set.Icc (0 : Unitization ℂ A) 1 := by
      refine ⟨Finset.sum_nonneg fun i _ => (hb i).1, ?_⟩
      calc
        ∑ i ∈ s, ι (b i) ≤ ∑ i ∈ s, c i := Finset.sum_le_sum fun i _ => (hb i).2
        _ ≤ ∑ i ∈ Finset.range N, c i := Finset.sum_le_sum_of_subset_of_nonneg hN fun i _ _ => hc i
        _ = E N := htel N
        _ ≤ 1 := (heU N).2
    rw [← map_sum ι] at hsum
    exact (CStarAlgebra.inr_mem_Icc_iff_norm_le.mp hsum).2
  intro f
  change Tendsto (fun n => f (b n)) atTop (𝓝 0)
  have hnorm (s : Finset ℕ) : ‖∑ i ∈ s, f (b i)‖ ≤ ‖f‖ := by
    rw [← map_sum f]
    exact (f.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg f) (hs s))
  have hre : Tendsto (fun n => |(f (b n)).re|) atTop (𝓝 0) := by
    apply oma_real_vanish _ ‖f‖
    intro s
    change |∑ i ∈ s, Complex.reCLM (f (b i))| ≤ ‖f‖
    rw [← map_sum Complex.reCLM]
    exact (Complex.abs_re_le_norm _).trans (hnorm s)
  have him : Tendsto (fun n => |(f (b n)).im|) atTop (𝓝 0) := by
    apply oma_real_vanish _ ‖f‖
    intro s
    change |∑ i ∈ s, Complex.imCLM (f (b i))| ≤ ‖f‖
    rw [← map_sum Complex.imCLM]
    exact (Complex.abs_im_le_norm _).trans (hnorm s)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _)
      (fun n => Complex.norm_le_abs_re_add_abs_im _)
  simpa only [add_zero] using hre.add him

theorem oma_positive_norming {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (g : StrongDual ℂ A) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ z : A, 0 ≤ z → ‖z‖ ≤ 1 → ‖g z‖ ≤ δ) : ‖g‖ ≤ 4 * δ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro z hz
  let r : A := (realPart z).val
  let s : A := (imaginaryPart z).val
  have hr : IsSelfAdjoint r := (realPart z).property
  have hs : IsSelfAdjoint s := (imaginaryPart z).property
  have htwo : ‖(⅟ (2 : ℝ))‖ = 1 / 2 := by norm_num [invOf_eq_inv, Real.norm_eq_abs]
  have hrn : ‖r‖ ≤ 1 := by
    change ‖(⅟ (2 : ℝ)) • (z + star z)‖ ≤ 1
    rw [norm_smul, htwo]
    have hsum := norm_add_le z (star z)
    rw [norm_star, hz] at hsum
    linarith
  have hsn : ‖s‖ ≤ 1 := by
    change ‖(-Complex.I) • ((⅟ (2 : ℝ)) • (z - star z))‖ ≤ 1
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, norm_smul, htwo]
    have hsum := norm_sub_le z (star z)
    rw [norm_star, hz] at hsum
    linarith
  have hself (a : A) (ha : IsSelfAdjoint a) (han : ‖a‖ ≤ 1) : ‖g a‖ ≤ 2 * δ := by
    have hp := h a⁺ (CFC.posPart_nonneg a) ((CStarAlgebra.norm_posPart_le a).trans han)
    have hm := h a⁻ (CFC.negPart_nonneg a) ((CStarAlgebra.norm_negPart_le a).trans han)
    have ht := norm_sub_le (g a⁺) (g a⁻)
    rw [← map_sub, CFC.posPart_sub_negPart a ha] at ht
    linarith
  have hsplit : r + Complex.I • s = z := realPart_add_I_smul_imaginaryPart z
  have heq : g z = g r + Complex.I • g s := by rw [← map_smul, ← map_add, hsplit]
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  linarith [hself r hr hrn, hself s hs hsn]

theorem oma_cutoff_approx {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (e z : A) (he : 0 ≤ e) (he₁ : ‖e‖ < 1)
    (η : ℝ) (hη : 0 < η) :
    ∃ t : A, 0 ≤ t ∧ ‖t‖ < 1 ∧ e ≤ t ∧
      ‖(t - e) * z * (t - e) - oma_residual e z‖ < η := by
  let w := z - e * z
  have H := CStarAlgebra.increasingApproximateUnit A
  have h₁ := (Metric.tendsto_nhds.mp (H.toIsApproximateUnit.tendsto_mul_right z))
    (η / 4) (by positivity)
  have h₂ := (Metric.tendsto_nhds.mp (H.toIsApproximateUnit.tendsto_mul_left w))
    (η / 2) (by positivity)
  have h₃ : ∀ᶠ t : A in CStarAlgebra.approximateUnit A, e ≤ t :=
    (CStarAlgebra.hasBasis_approximateUnit A).eventually_iff.mpr
      ⟨e, ⟨he, he₁⟩, fun _ h => h.1⟩
  obtain ⟨t, ht, h⟩ := (CStarAlgebra.hasBasis_approximateUnit A).eventually_iff.mp
    (h₁.and (h₂.and h₃))
  have hm : t ∈ {x : A | t ≤ x} ∩ Metric.closedBall 0 1 :=
    ⟨le_rfl, by simpa [Metric.mem_closedBall, dist_zero_right] using ht.2.le⟩
  obtain ⟨ha, hb, hc⟩ := h hm
  rw [dist_eq_norm] at ha hb
  refine ⟨t, ht.1, ht.2, hc, ?_⟩
  have hnorm : ‖t - e‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [ht.2, he₁])
  have hid : (t - e) * z * (t - e) - oma_residual e z =
      (t * z - z) * (t - e) + (w * t - w) := by
    simp [oma_residual, w]
    noncomm_ring
  rw [hid]
  calc
    ‖(t * z - z) * (t - e) + (w * t - w)‖
        ≤ ‖t * z - z‖ * ‖t - e‖ + ‖w * t - w‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
    _ ≤ ‖t * z - z‖ * 2 + ‖w * t - w‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)) le_rfl
    _ < η := by linarith

theorem OMA.solution : type_of% @OMA.S_mo_456388.main := by
  intro A _ dp y x hy hx
  classical
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have wx (f : StrongDual ℂ A) : Tendsto (fun n => (x n).val f) atTop (𝓝 0) := by
    have h := ((WeakDual.eval_continuous (𝕜 := ℂ) f).tendsto
      (0 : WeakDual ℂ (StrongDual ℂ A))).comp hx
    change Tendsto (fun n => (x n).val f) atTop
      (𝓝 ((0 : StrongDual ℂ (StrongDual ℂ A)) f)) at h
    simpa only [zero_apply] using h
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n => (x n).val) fun f => by
    obtain ⟨c, hc⟩ := (wx f).norm.bddAbove_range
    exact ⟨c, fun n => hc ⟨n, rfl⟩⟩
  let M := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hm (n : ℕ) : ‖(x n).val‖ ≤ M := (hC n).trans (le_max_left _ _)
  by_contra hn
  rw [Metric.tendsto_atTop] at hn
  push Not at hn
  obtain ⟨ε, hε, hbad⟩ := hn
  simp only [dist_zero_right] at hbad
  let δ := ε / (8 * M)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hd : M * (4 * δ) = ε / 2 := by
    dsimp [δ]
    field_simp [hM.ne']
    ring
  -- Localize successive large pairings between consecutive increasing cutoffs.
  let P := {e : A // 0 ≤ e ∧ ‖e‖ < 1}
  have step (e : P) (k : ℕ) : ∃ (n : ℕ) (t : P) (z : A),
      k ≤ n ∧ e.val ≤ t.val ∧ (0 ≤ z ∧ ‖z‖ ≤ 1) ∧
        δ / 2 < ‖y n ((t.val - e.val) * z * (t.val - e.val))‖ := by
    have hcut := oma_dp_cut dp y x hy wx e.val
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hcut (ε / 2) (by positivity)
    obtain ⟨n, hnK, hnε⟩ := hbad (max K k)
    have hsmall := hK n ((le_max_left K k).trans hnK)
    rw [dist_zero_right] at hsmall
    let g : StrongDual ℂ A := (y n).comp (oma_residual e.val)
    change ‖(x n).val (y n) - (x n).val g‖ < ε / 2 at hsmall
    have hres : ε / 2 < ‖(x n).val g‖ := by
      have h := norm_add_le ((x n).val (y n) - (x n).val g) ((x n).val g)
      rw [sub_add_cancel] at h
      linarith
    have hgn : 4 * δ < ‖g‖ := by
      by_contra! h
      have hl := ((x n).val.le_opNorm g).trans (mul_le_mul (hm n) h (norm_nonneg _) hM.le)
      rw [hd] at hl
      exact hres.not_ge hl
    obtain ⟨z, hz, hz₁, hgz⟩ : ∃ z : A, 0 ≤ z ∧ ‖z‖ ≤ 1 ∧ δ < ‖g z‖ := by
      by_contra! hz
      exact hgn.not_ge (oma_positive_norming g δ hδ.le hz)
    let η := δ / (2 * (‖y n‖ + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨t, ht, ht₁, hte, happrox⟩ :=
      oma_cutoff_approx e.val z e.property.1 e.property.2 η hη
    refine ⟨n, ⟨t, ht, ht₁⟩, z, (le_max_right K k).trans hnK, hte, ⟨hz, hz₁⟩, ?_⟩
    let b := (t - e.val) * z * (t - e.val)
    have hη' : ‖y n‖ * η ≤ δ / 2 := calc
      ‖y n‖ * η ≤ (‖y n‖ + 1) * η := by gcongr; linarith
      _ = δ / 2 := by
        dsimp [η]
        have hh : ‖y n‖ + 1 ≠ 0 := by positivity
        field_simp [hh]
    have herr : ‖y n (b - oma_residual e.val z)‖ ≤ δ / 2 :=
      ((y n).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left happrox.le (norm_nonneg _)).trans hη')
    change δ / 2 < ‖y n b‖
    have htri := norm_sub_le (y n b) (y n (b - oma_residual e.val z))
    rw [map_sub, sub_sub_cancel] at htri
    rw [map_sub] at herr
    change δ < ‖y n (oma_residual e.val z)‖ at hgz
    linarith
  choose N T Z hstep using step
  let es : ℕ → P := Nat.rec ⟨0, by simp⟩ (fun k e => T e k)
  let e : ℕ → A := fun k => (es k).val
  let z : ℕ → A := fun k => Z (es k) k
  let n : ℕ → ℕ := fun k => N (es k) k
  have hspec (k : ℕ) : k ≤ n k ∧ e k ≤ e (k + 1) ∧ (0 ≤ z k ∧ ‖z k‖ ≤ 1) ∧
      δ / 2 < ‖y (n k) ((e (k + 1) - e k) * z k * (e (k + 1) - e k))‖ :=
    hstep (es k) k
  have hn_top : Tendsto n atTop atTop := tendsto_atTop.mpr fun k =>
    (eventually_ge_atTop k).mono fun j hj => hj.trans (hspec j).1
  have hb := oma_cutoff_weak_null e z rfl
    (fun k => ⟨(es k).property.1, (es k).property.2.le⟩)
    (fun k => (hspec k).2.1) (fun k => (hspec k).2.2.1)
  have hfinal := oma_dp_pair dp (fun k => y (n k)) (hy.comp hn_top) _ hb
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hfinal) (δ / 2) (by positivity)).exists
  rw [dist_zero_right] at hk
  exact lt_asymm (hspec k).2.2.2 hk
