import OMAStatements.S_mo_393960
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Filter
open scoped Topology
open OMA.S_mo_393960

namespace OMA.Mo393960

noncomputable abbrev poly : (ℤ →₀ ℂ) →ₗ[ℂ] C(Circle, ℂ) :=
  Finsupp.linearCombination ℂ character

noncomputable def mass (a : ℤ →₀ ℂ) : ℝ :=
  a.sum fun _ z => ‖z‖

lemma eval_bound (a : ℤ →₀ ℂ) (z : Circle) : ‖poly a z‖ ≤ ‖poly a‖ :=
  ContinuousMap.norm_coe_le_norm _ _

lemma norm_poly_le_mass (a : ℤ →₀ ℂ) : ‖poly a‖ ≤ mass a := by
  have hchar (k : ℤ) : ‖character k‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).2 fun z => ?_
    change ‖((z ^ k : Circle) : ℂ)‖ ≤ 1
    rw [Circle.norm_coe]
  rw [poly, Finsupp.linearCombination_apply]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hchar k)

lemma norm_coeff_le_mass (a : ℤ →₀ ℂ) (k : ℤ) : ‖a k‖ ≤ mass a := by
  by_cases hk : k ∈ a.support
  · exact Finset.single_le_sum (f := fun i => ‖a i‖) (fun i _ => norm_nonneg _) hk
  · rw [Finsupp.notMem_support_iff.mp hk, norm_zero]
    exact Finset.sum_nonneg fun i _ => norm_nonneg _

lemma mass_add_of_disjoint {a b : ℤ →₀ ℂ} (h : Disjoint a.support b.support) :
    mass (a + b) = mass a + mass b := by
  unfold mass
  rw [Finsupp.sum_of_support_subset (a + b) Finsupp.support_add _ (by simp),
      Finsupp.sum_of_support_subset a Finset.subset_union_left _ (by simp),
      Finsupp.sum_of_support_subset b Finset.subset_union_right _ (by simp),
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hak : k ∈ a.support
  · have hbk := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hak)
    simp [Finsupp.add_apply, hbk]
  · have haz := Finsupp.notMem_support_iff.mp hak
    simp [Finsupp.add_apply, haz]

lemma approx_poly {E : Set ℤ} {f : C(Circle, ℂ)}
    (hf : f ∈ spectralSpan E) {r : ℝ} (hr : 0 < r) :
    ∃ a : ℤ →₀ ℂ, a ∈ Finsupp.supported ℂ ℂ E ∧ ‖poly a - f‖ < r := by
  change f ∈ (Submodule.span ℂ (character '' E)).topologicalClosure at hf
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hf
  obtain ⟨g, hg, hdist⟩ := hf r hr
  obtain ⟨a, ha, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp hg
  exact ⟨a, ha, by rwa [← dist_eq_norm, dist_comm]⟩

lemma one_not_isolated {r : ℝ} (hr : 0 < r) :
    ∃ z : Circle, z ≠ 1 ∧ dist z 1 < r := by
  have hc : ContinuousAt Circle.exp (0 : ℝ) := Circle.exp.continuous.continuousAt
  obtain ⟨d, hd, hh⟩ := (Metric.continuousAt_iff.mp hc) r hr
  let t := min d Real.pi / 2
  have hmin : 0 < min d Real.pi := lt_min hd Real.pi_pos
  have ht : 0 < t := by dsimp [t]; positivity
  have htd : t < d := by
    have hm := min_le_left d Real.pi
    dsimp [t]
    linarith
  have htp : t < Real.pi := by
    have hm := min_le_right d Real.pi
    dsimp [t]
    linarith
  refine ⟨Circle.exp t, ?_, ?_⟩
  · intro he
    have hi := congrArg (fun z : Circle => (z : ℂ).im) he
    change ((Circle.exp t : Circle) : ℂ).im = ((1 : Circle) : ℂ).im at hi
    rw [Circle.coe_exp, Complex.exp_mul_I] at hi
    have hs : Real.sin t = 0 := by simpa [Circle.coe_one, ← Complex.ofReal_sin] using hi
    exact (Real.sin_pos_of_pos_of_lt_pi ht htp).ne' hs
  · have h := hh (x := t) (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht])
    rwa [Circle.exp_zero] at h

lemma thin_poly {E : Set ℤ} (hE : IsBumpBasis (spectralSpan E : Set C(Circle, ℂ)))
    {t : ℝ} (ht : 0 < t) :
    ∃ a : ℤ →₀ ℂ, a ∈ Finsupp.supported ℂ ℂ E ∧
      ‖poly a‖ ≤ 1 + t ∧ ‖poly a 1 - 1‖ ≤ t ∧
      ∀ z : Circle, t < dist z 1 → ‖poly a z‖ ≤ t := by
  obtain ⟨δ, hδ, f, hf, _, h1, hnorm, hoff⟩ :=
    hE 1 IsOfFinOrder.one (t / 2) (by positivity)
  obtain ⟨a, ha, hnear⟩ := approx_poly hf (r := t / 2) (by positivity)
  have heval (z : Circle) : ‖poly a z - f z‖ < t / 2 :=
    (ContinuousMap.norm_coe_le_norm (poly a - f) z).trans_lt hnear
  refine ⟨a, ha, ?_, ?_, ?_⟩
  · have hb := norm_add_le (poly a - f) f
    rw [sub_add_cancel] at hb
    linarith
  · rw [← h1]
    have := heval 1
    linarith
  · intro z hz
    have hd : δ < ‖(z : ℂ) - ((1 : Circle) : ℂ)‖ := by
      change t < dist (z : ℂ) ((1 : Circle) : ℂ) at hz
      rw [dist_eq_norm] at hz
      linarith
    have hb := norm_add_le (poly a z - f z) (f z)
    rw [sub_add_cancel] at hb
    linarith [hoff z hd, heval z]

lemma thin_poly_sequence {E : Set ℤ}
    (hE : IsBumpBasis (spectralSpan E : Set C(Circle, ℂ))) :
    ∃ (a : ℕ → ℤ →₀ ℂ) (t : ℕ → ℝ), Tendsto t atTop (𝓝 0) ∧
      ∀ n, 0 < t n ∧ t n ≤ 1 ∧ a n ∈ Finsupp.supported ℂ ℂ E ∧
        ‖poly (a n)‖ ≤ 1 + t n ∧ ‖poly (a n) 1 - 1‖ ≤ t n ∧
        ∀ z : Circle, t n < dist z 1 → ‖poly (a n) z‖ ≤ t n := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have hbound (n : ℕ) : t n ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity)).2
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  choose a ha using fun n => thin_poly hE (ht n)
  exact ⟨a, t, tendsto_one_div_add_atTop_nhds_zero_nat,
    fun n => ⟨ht n, hbound n, ha n⟩⟩

lemma unused_poly {E : Set ℤ} {C : ℝ} (hC : 0 < C)
    (hsidon : ∀ a : ℤ →₀ ℂ, a ∈ Finsupp.supported ℂ ℂ E → mass a ≤ C * ‖poly a‖)
    (hE : IsBumpBasis (spectralSpan E : Set C(Circle, ℂ)))
    (s : Finset ℤ) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ b : ℤ →₀ ℂ, b ∈ Finsupp.supported ℂ ℂ E ∧ Disjoint s b.support ∧
      (1 / 2 : ℝ) ≤ mass b ∧ ‖poly b‖ ≤ 5 ∧ ‖poly b 1‖ ≤ η ∧
      ∀ z : Circle, r ≤ dist z 1 → ‖poly b z‖ ≤ η := by
  classical
  obtain ⟨a, t, ht, ha⟩ := thin_poly_sequence hE
  simp only [forall_and] at ha
  obtain ⟨_, ht_le, hsupp, hnorm, hone, hoff⟩ := ha
  -- The Sidon inequality bounds the restrictions to the already used frequencies.
  let x (n : ℕ) (k : s) : ℂ := a n k
  have hx (n : ℕ) : x n ∈ Metric.closedBall 0 (2 * C) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have hn : ‖poly (a n)‖ ≤ 2 := by linarith [ht_le n, hnorm n]
    exact (norm_coeff_le_mass _ _).trans ((hsidon _ (hsupp n)).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hn hC.le))
  obtain ⟨L, _, φ, hφ, hφL⟩ :=
    (isCompact_closedBall (0 : s → ℂ) (2 * C)).isSeqCompact hx
  have htφ : Tendsto (t ∘ φ) atTop (𝓝 0) := ht.comp hφ.tendsto_atTop
  let q := min (η / 4) (1 / 16)
  have hq : 0 < q := lt_min (by positivity) (by norm_num)
  have hqη : q ≤ η / 4 := min_le_left _ _
  have hq16 : q ≤ 1 / 16 := min_le_right _ _
  let κ := q / ((s.card : ℝ) + 1)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hsmall : ∀ᶠ n in atTop, t (φ n) < min q r :=
    htφ.eventually (Iio_mem_nhds (lt_min hq hr))
  have hclose : ∀ᶠ n in atTop, dist (x (φ n)) L < κ / 2 :=
    Metric.tendsto_nhds.mp hφL (κ / 2) (by positivity)
  obtain ⟨i, hi⟩ := eventually_atTop.mp (hsmall.and hclose)
  have hi₀ := hi i le_rfl
  -- Choose a point close to the peak of the first polynomial where the later one is small.
  let u := a (φ i)
  obtain ⟨d, hd, hu_near⟩ := Metric.continuousAt_iff.mp
    (poly u).continuous.continuousAt (1 / 8) (by norm_num)
  obtain ⟨z, hz, hzd⟩ := one_not_isolated hd
  have hzpos : 0 < dist z 1 := dist_pos.mpr hz
  have hsmall_z : ∀ᶠ n in atTop, t (φ n) < dist z 1 :=
    htφ.eventually (Iio_mem_nhds hzpos)
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hsmall_z.and (hsmall.and hclose))
  let m := max i j
  have hm := hj m (le_max_right _ _)
  let v := a (φ m)
  have hdif : ‖x (φ i) - x (φ m)‖ ≤ κ := by
    rw [← dist_eq_norm]
    have hb := dist_triangle_right (x (φ i)) (x (φ m)) L
    linarith [hi₀.2, hm.2.2]
  -- The convergent coefficient restrictions make this cutoff uniformly small.
  let w := u - v
  let c := w.filter (· ∈ s)
  let b := w.filter (· ∉ s)
  have hcw : c + b = u - v := Finsupp.filter_add_filter_not w (· ∈ s)
  have hcwP : poly c + poly b = poly u - poly v := by rw [← map_add, hcw, map_sub]
  have hrepr : poly b = poly u - poly v - poly c := by rw [← hcwP, add_sub_cancel_left]
  have hc_support : c.support ⊆ s := by
    intro k hk
    change k ∈ (w.filter (· ∈ s)).support at hk
    rw [Finsupp.support_filter] at hk
    exact (Finset.mem_filter.mp hk).2
  have hcMass : mass c ≤ q := by
    rw [mass, Finsupp.sum_of_support_subset c hc_support _ (by simp)]
    calc
      _ ≤ ∑ _k ∈ s, κ := Finset.sum_le_sum fun k hk => by
        have h := (norm_le_pi_norm (x (φ i) - x (φ m)) (⟨k, hk⟩ : s)).trans hdif
        simpa [c, w, Finsupp.filter_apply, hk, x, u, v, Finsupp.sub_apply] using h
      _ = (s.card : ℝ) * κ := by simp
      _ ≤ q := by
        have he : ((s.card : ℝ) + 1) * κ = q := by
          dsimp [κ]
          field_simp
        linarith
  have hcNorm : ‖poly c‖ ≤ q := (norm_poly_le_mass _).trans hcMass
  have hwsup : w ∈ Finsupp.supported ℂ ℂ E :=
    (Finsupp.supported ℂ ℂ E).sub_mem (hsupp (φ i)) (hsupp (φ m))
  have hbsup : b ∈ Finsupp.supported ℂ ℂ E := by
    rw [Finsupp.mem_supported] at hwsup ⊢
    intro k hk
    change k ∈ (w.filter (· ∉ s)).support at hk
    rw [Finsupp.support_filter] at hk
    exact hwsup (Finset.mem_filter.mp hk).1
  have hbdisj : Disjoint s b.support := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    change k ∈ (w.filter (· ∉ s)).support at hk'
    rw [Finsupp.support_filter] at hk'
    exact (Finset.mem_filter.mp hk').2 hk
  have hu_q : t (φ i) < q := hi₀.1.trans_le (min_le_left _ _)
  have hv_q : t (φ m) < q := hm.2.1.trans_le (min_le_left _ _)
  have hu_r : t (φ i) < r := hi₀.1.trans_le (min_le_right _ _)
  have hv_r : t (φ m) < r := hm.2.1.trans_le (min_le_right _ _)
  have hu_norm : ‖poly u‖ ≤ 1 + t (φ i) := hnorm (φ i)
  have hv_norm : ‖poly v‖ ≤ 1 + t (φ m) := hnorm (φ m)
  have hu1 : ‖poly u 1 - 1‖ ≤ t (φ i) := hone (φ i)
  have hv1 : ‖poly v 1 - 1‖ ≤ t (φ m) := hone (φ m)
  have hpoint (y : Circle) : poly b y = poly u y - poly v y - poly c y := by
    rw [hrepr, ContinuousMap.sub_apply, ContinuousMap.sub_apply]
  refine ⟨b, hbsup, hbdisj, ?_, ?_, ?_, ?_⟩
  · have hnear := hu_near hzd
    rw [dist_eq_norm] at hnear
    have hvz : ‖poly v z‖ ≤ t (φ m) := hoff (φ m) z hm.1
    have hcz := (eval_bound c z).trans hcNorm
    have heq : poly b z - 1 =
        (poly u z - poly u 1) + (poly u 1 - 1) - poly v z - poly c z := by
      rw [hpoint]
      ring
    have h₁ := norm_add_le (poly u z - poly u 1) (poly u 1 - 1)
    have h₂ := norm_sub_le ((poly u z - poly u 1) + (poly u 1 - 1)) (poly v z)
    have h₃ := norm_sub_le ((poly u z - poly u 1) + (poly u 1 - 1) - poly v z) (poly c z)
    rw [← heq] at h₃
    have h₄ := norm_sub_norm_le (1 : ℂ) (poly b z)
    rw [norm_one, norm_sub_rev] at h₄
    have h₅ := (eval_bound b z).trans (norm_poly_le_mass b)
    linarith
  · rw [hrepr]
    linarith [norm_sub_le (poly u - poly v) (poly c), norm_sub_le (poly u) (poly v)]
  · rw [hpoint]
    have hcancel : poly u 1 - poly v 1 = (poly u 1 - 1) - (poly v 1 - 1) := by ring
    rw [hcancel]
    have hb := norm_sub_le ((poly u 1 - 1) - (poly v 1 - 1)) (poly c 1)
    have hab := norm_sub_le (poly u 1 - 1) (poly v 1 - 1)
    linarith [(eval_bound c 1).trans hcNorm]
  · intro y hy
    rw [hpoint]
    have huy : ‖poly u y‖ ≤ t (φ i) := hoff (φ i) y (hu_r.trans_le hy)
    have hvy : ‖poly v y‖ ≤ t (φ m) := hoff (φ m) y (hv_r.trans_le hy)
    linarith [norm_sub_le (poly u y - poly v y) (poly c y),
      norm_sub_le (poly u y) (poly v y), (eval_bound c y).trans hcNorm]

lemma many_poly {E : Set ℤ} {C : ℝ} (hC : 0 < C)
    (hsidon : ∀ a : ℤ →₀ ℂ, a ∈ Finsupp.supported ℂ ℂ E → mass a ≤ C * ‖poly a‖)
    (hE : IsBumpBasis (spectralSpan E : Set C(Circle, ℂ))) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∃ a : ℤ →₀ ℂ, a ∈ Finsupp.supported ℂ ℂ E ∧
      (n : ℝ) / 2 ≤ mass a ∧ ‖poly a‖ ≤ 5 + (n : ℝ) * η ∧
      ‖poly a 1‖ ≤ (n : ℝ) * η := by
  induction n with
  | zero =>
    exact ⟨0, (Finsupp.supported ℂ ℂ E).zero_mem, by simp [mass], by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, hamass, hanorm, haone⟩ := ih
    -- Near the center the old sum is small, and outside this neighborhood the new term is small.
    obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.mp
      (poly a).continuous.continuousAt η hη
    obtain ⟨b, hb, hab, hbmass, hbnorm, hbone, hbout⟩ :=
      unused_poly hC hsidon hE a.support hr hη
    refine ⟨a + b, (Finsupp.supported ℂ ℂ E).add_mem ha hb, ?_, ?_, ?_⟩
    · rw [mass_add_of_disjoint hab, Nat.cast_succ]
      linarith
    · rw [map_add]
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun z => ?_
      rw [ContinuousMap.add_apply, Nat.cast_succ]
      have hsum := norm_add_le (poly a z) (poly b z)
      by_cases hz : dist z 1 < r
      · have hcont := hnear hz
        rw [dist_eq_norm] at hcont
        linarith [norm_sub_norm_le (poly a z) (poly a 1), (eval_bound b z).trans hbnorm]
      · linarith [(eval_bound a z).trans hanorm, hbout z (le_of_not_gt hz)]
    · rw [map_add, ContinuousMap.add_apply, Nat.cast_succ]
      linarith [norm_add_le (poly a 1) (poly b 1)]

end OMA.Mo393960

open OMA.Mo393960

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393960.main) := by
  rintro ⟨E, ⟨C, hC, hsidon⟩, _, hbump⟩
  have hmass (a : ℤ →₀ ℂ) (ha : a ∈ Finsupp.supported ℂ ℂ E) :
      mass a ≤ C * ‖poly a‖ := by
    rw [mass, poly, Finsupp.linearCombination_apply]
    rw [Finsupp.mem_supported] at ha
    exact hsidon a.support ha a
  let η := 1 / (4 * C)
  have hη : 0 < η := by dsimp [η]; positivity
  have hCη : C * η = 1 / 4 := by
    dsimp [η]
    field_simp
  obtain ⟨n, hn⟩ := exists_nat_gt (20 * C)
  obtain ⟨a, ha, hamass, hanorm, _⟩ := many_poly hC hmass hbump hη n
  have h := (hamass.trans (hmass a ha)).trans (mul_le_mul_of_nonneg_left hanorm hC.le)
  have heq : C * (5 + (n : ℝ) * η) = 5 * C + (n : ℝ) / 4 := by
    calc
      _ = 5 * C + (n : ℝ) * (C * η) := by ring
      _ = _ := by rw [hCη]; ring
  rw [heq] at h
  linarith
