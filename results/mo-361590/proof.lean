import OMAStatements.S_mo_361590

open OMA.S_mo_361590 SemidiskOpt ApertureEncoding ApertureBounds Containers
open Set Real Metric
open scoped InnerProductSpace

-- The squared sector test keeps track of the signs on both sides.
lemma mo361590_sectorTest (z q D : ℝ) (hD : 0 ≤ D) :
    sectorTest z q D ↔ q * Real.sqrt D ≤ z := by
  have hs := Real.sqrt_nonneg D
  have he := Real.sq_sqrt hD
  unfold sectorTest
  rw [show q^2 * D = (q * Real.sqrt D)^2 by
    calc
      _ = q^2 * (Real.sqrt D)^2 := congrArg (fun x => q^2 * x) he.symm
      _ = _ := (mul_pow _ _ _).symm]
  by_cases hq : 0 ≤ q
  · have hqs : 0 ≤ q * Real.sqrt D := mul_nonneg hq hs
    constructor
    · rintro (⟨_, hz, h⟩ | ⟨hqn, hz | hz⟩)
      · exact le_of_not_gt fun hh => (not_lt_of_ge h)
          (sq_lt_sq.mpr (by rwa [abs_of_nonneg hz, abs_of_nonneg hqs]))
      · have : q = 0 := le_antisymm hqn hq
        simpa [this] using hz
      · have : q = 0 := le_antisymm hqn hq
        simp [this] at hz ⊢
        nlinarith
    · intro h
      exact Or.inl ⟨hq, hqs.trans h, pow_le_pow_left₀ hqs h 2⟩
  · have hq' := le_of_lt (lt_of_not_ge hq)
    have hqs : q * Real.sqrt D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq' hs
    constructor
    · rintro (⟨h, _, _⟩ | ⟨_, hz | hz⟩)
      · exact (hq h).elim
      · exact hqs.trans hz
      · by_contra! h
        exact (not_lt_of_ge hz) (sq_lt_sq.mpr (by rw [abs_of_nonpos hqs, abs_of_neg (h.trans_le hqs)]; linarith))
    · intro h
      refine Or.inr ⟨hq', or_iff_not_imp_left.mpr fun hz => ?_⟩
      have hz' := le_of_lt (lt_of_not_ge hz)
      exact sq_le_sq.mpr (by rw [abs_of_nonpos hz', abs_of_nonpos hqs]; linarith)

-- The aperture bound and the polynomial sine and cosine numerators.
lemma mo361590_t_half {t : ℝ} (_ht : 0 ≤ t) (h : t^2 + 2*t ≤ 1) : t ≤ 1/2 := by
  nlinarith [sq_nonneg t]

lemma mo361590_angle_range {t : ℝ} (ht : 0 ≤ t) (h : t^2 + 2*t ≤ 1) :
    0 ≤ angle t ∧ angle t ≤ 2*π ∧ (angle t = 2*π ↔ t^2 + 2*t = 1) := by
  have ht' := mo361590_t_half ht h
  have hden : 0 < 1-t*t := by nlinarith [mul_nonneg ht (show 0 ≤ 1/2-t by linarith)]
  have he := arctan_add (x := t) (y := t) (show t*t < 1 by linarith)
  have hc : (t+t)/(1-t*t) ≤ 1 := (div_le_iff₀ hden).2 (by nlinarith)
  have hle := arctan_strictMono.monotone hc
  rw [← he, arctan_one] at hle
  refine ⟨mul_nonneg (by norm_num) (arctan_nonneg.mpr ht), by unfold angle; linarith, ?_⟩
  constructor
  · intro ha
    have hh : arctan ((t+t)/(1-t*t)) = arctan 1 := by
      rw [← he, arctan_one]
      unfold angle at ha
      linarith
    have hd := (div_eq_iff hden.ne').mp (arctan_strictMono.injective hh)
    nlinarith
  · intro ha
    have hd : (t+t)/(1-t*t) = 1 := (div_eq_iff hden.ne').2 (by nlinarith)
    rw [hd, arctan_one] at he
    unfold angle
    linarith

lemma mo361590_double (t : ℝ) :
    (1+t^2)*cos (2*arctan t) = 1-t^2 ∧ (1+t^2)*sin (2*arctan t) = t+t := by
  have h : 0 < 1+t^2 := by positivity
  have hs : sqrt (1+t^2) ≠ 0 := (sqrt_pos.2 h).ne'
  have he := sq_sqrt h.le
  constructor
  · rw [cos_two_mul, cos_arctan, div_pow, one_pow, he]
    field_simp
    ring
  · rw [sin_two_mul, sin_arctan, cos_arctan]
    calc
      _ = (2*t) * ((1+t^2)/(sqrt (1+t^2))^2) := by field_simp
      _ = _ := by rw [he, div_self h.ne']; ring

lemma mo361590_num (t : ℝ) (n : ℕ) :
    peval t (numerators n).1 = (1+t^2)^n * cos ((n:ℝ)*(2*arctan t)) ∧
    peval t (numerators n).2 = (1+t^2)^n * sin ((n:ℝ)*(2*arctan t)) := by
  induction n with
  | zero => simp [numerators, peval]
  | succ n ih =>
    have he : ((n+1:ℕ):ℝ)*(2*arctan t) = (n:ℝ)*(2*arctan t) + 2*arctan t := by
      push_cast
      ring
    simp only [numerators, peval, map_sub, map_add, map_mul, map_one, map_pow, Polynomial.aeval_X] at *
    rw [ih.1, ih.2, he, cos_add, sin_add]
    rw [pow_succ (1+t^2) n]
    obtain ⟨hc, hs⟩ := mo361590_double t
    rw [← hc, ← hs]
    constructor <;> ring

lemma mo361590_den (t : ℝ) (n : ℕ) : 0 < (1+t^2)^n := by positivity

lemma mo361590_num_cos (t : ℝ) :
    peval t (numerators 4).1 = (1+t^2)^4 * cos (angle t/2) := by
  rw [(mo361590_num t 4).1]
  congr 2
  push_cast
  unfold angle
  ring

lemma mo361590_num_sin (t : ℝ) :
    peval t (numerators 4).2 / (1+t^2)^4 = sin (angle t/2) ∧
    peval t (numerators 8).2 / (1+t^2)^8 = sin (angle t) := by
  constructor
  · apply (div_eq_iff (mo361590_den t 4).ne').2
    rw [(mo361590_num t 4).2, mul_comm]
    congr 1
    congr 1
    simp [angle]
    ring
  · apply (div_eq_iff (mo361590_den t 8).ne').2
    rw [(mo361590_num t 8).2, mul_comm]
    congr 1
    congr 1
    simp [angle]
    ring

-- A lower bound for each cost factor, including the cubic segment area factor.
lemma mo361590_mono {I : Set ℝ} (hI : Convex ℝ I) {f g : ℝ → ℝ}
    (h : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x ∈ I, 0 ≤ g x) :
    MonotoneOn f I :=
  monotoneOn_of_deriv_nonneg hI
    (fun x _ => (h x).continuousAt.continuousWithinAt)
    (fun x _ => (h x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(h x).deriv]; exact hg x (interior_subset hx))

lemma mo361590_angle_linear {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    8*t ≤ angle t ∧ angle t ≤ 16*t := by
  have hlo := mo361590_mono (convex_Icc (0:ℝ) (1/2))
    (f := fun x => arctan x - x/2)
    (fun x => (hasDerivAt_arctan x).sub ((hasDerivAt_id x).div_const 2))
    (by
      intro x hx
      have hd : (0:ℝ) < 1+x^2 := by positivity
      have hq : (1:ℝ)/2 ≤ 1/(1+x^2) := (le_div_iff₀ hd).2 (by
        nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
      linarith)
  have hhi := mo361590_mono (convex_Ici (0:ℝ))
    (f := fun x => x-arctan x)
    (fun x => (hasDerivAt_id x).sub (hasDerivAt_arctan x))
    (fun x _ => sub_nonneg.mpr ((div_le_iff₀ (show 0 < 1+x^2 by positivity)).2 (by nlinarith [sq_nonneg x])))
  have hl := hlo (show (0:ℝ) ∈ Icc 0 (1/2) by norm_num) ⟨ht, ht'⟩ ht
  have hh := hhi (show (0:ℝ) ∈ Ici 0 by norm_num) ht ht
  change arctan 0 - 0/2 ≤ arctan t - t/2 at hl
  change 0 - arctan 0 ≤ t - arctan t at hh
  simp only [arctan_zero, zero_div, sub_zero] at hl hh
  unfold angle
  constructor <;> linarith

lemma mo361590_area_factor {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    t^3 ≤ angle t - sin (angle t) := by
  have hm := mo361590_mono (convex_univ : Convex ℝ (univ : Set ℝ))
    (f := fun x => x-sin x) (fun x => (hasDerivAt_id x).sub (hasDerivAt_sin x))
    (fun x _ => sub_nonneg.mpr (cos_le_one x))
  have hcomp := hm (mem_univ (4*t)) (mem_univ (angle t))
    (show 4*t ≤ angle t by linarith [(mo361590_angle_linear ht ht').1])
  have hs : t/2 ≤ sin t := by
    rcases ht.eq_or_lt with he | hp
    · simp [← he]
    · have h₁ := sin_gt_sub_cube hp
      have h₂ : t^3 ≤ t := by
        have := pow_le_pow_left₀ ht (show t ≤ 1 by linarith) 2
        nlinarith [mul_nonneg ht (show 0 ≤ 1-t^2 by simpa using this)]
      linarith
  have hc : 0 ≤ cos (2*t) := by
    apply cos_nonneg_of_mem_Icc
    constructor <;> linarith [pi_gt_three]
  have h₁ : 0 ≤ sin t := by linarith
  have h₂ : (t/2)^2 ≤ (sin t)^2 := pow_le_pow_left₀ (by positivity) hs 2
  have h₃ := mul_le_mul_of_nonneg_right (sin_le (show 0 ≤ 2*t by positivity)) hc
  have h₄ := mul_le_mul_of_nonneg_left h₂ ht
  change 4*t - sin (4*t) ≤ angle t - sin (angle t) at hcomp
  rw [show 4*t = 2*(2*t) by ring, sin_two_mul] at hcomp
  have hc' : cos (2*t) = 1-2*(sin t)^2 := by
    rw [cos_two_mul]
    nlinarith [sin_sq_add_cos_sq t]
  rw [hc'] at h₃ hcomp
  nlinarith

lemma mo361590_shape_lower (s : ShapeCost) {t : ℝ}
    (ht : 0 ≤ t) (hb : t^2+2*t ≤ 1) :
    t^3 ≤ shapeFactor s t (angle t) := by
  have ht' := mo361590_t_half ht hb
  have h3 : t^3 ≤ t := by
    have hh : t^2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hh)]
  have hl := (mo361590_angle_linear ht ht').1
  have hr := mo361590_angle_range ht hb
  have hs := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ angle t/2 by linarith [hr.1])
    (show angle t/2 ≤ π by linarith [hr.2.1])
  cases s <;> simp only [shapeFactor]
  · linarith
  · linarith
  · exact mo361590_area_factor ht ht'
  · linarith

-- The derivative of the truncated sum gives a nonnegative remainder bound.
noncomputable def mo361590_eval (k : ℕ) (t : ℝ) : ℝ :=
  (upperPolynomial k).eval₂ (algebraMap ℚ ℝ) t

lemma mo361590_eval_sum (k : ℕ) (t : ℝ) :
    mo361590_eval k t = ∑ i ∈ Finset.range (2*k+1),
      16*(-1:ℝ)^i/(2*(i:ℝ)+1)*t^(2*i+1) := by
  simp [mo361590_eval, upperPolynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]

lemma mo361590_eval_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (mo361590_eval k) (∑ i ∈ Finset.range (2*k+1), 16*(-t^2)^i) t := by
  simp only [funext (mo361590_eval_sum k)]
  apply HasDerivAt.fun_sum
  intro i _
  have h := (hasDerivAt_pow (2*i+1) t).const_mul (16*(-1:ℝ)^i/(2*(i:ℝ)+1))
  have he : 16*(-t^2)^i =
      16*(-1:ℝ)^i/(2*(i:ℝ)+1) * ((↑(2*i+1 : ℕ):ℝ)*t^(2*i+1-1)) := by
    push_cast
    rw [pow_mul, show -(t^2) = (-1)*(t^2) by ring, mul_pow]
    have hn : (2*(i:ℝ)+1) ≠ 0 := by positivity
    field_simp
  rw [he]
  exact h

lemma mo361590_geom (k : ℕ) (t : ℝ) :
    (∑ i ∈ Finset.range (2*k+1), 16*(-t^2)^i) = 16*(1+t^(4*k+2))/(1+t^2) := by
  apply (eq_div_iff (show (1+t^2) ≠ 0 by positivity)).2
  rw [← Finset.mul_sum]
  have h := geom_sum_mul (-t^2) (2*k+1)
  have hpow : (-t^2)^(2*k+1) = -t^(4*k+2) := by
    rw [show 4*k+2 = 2*(2*k+1) by omega, pow_mul, neg_pow, pow_succ (-1 : ℝ),
      pow_mul, neg_one_sq]
    simp
  rw [hpow] at h
  linear_combination -16 * h

lemma mo361590_eval_gap (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ mo361590_eval k t - angle t ∧
    mo361590_eval k t - angle t ≤ 16*t^(4*k+3) := by
  have hd (x : ℝ) : HasDerivAt (fun y => mo361590_eval k y - angle y)
      (16*x^(4*k+2)/(1+x^2)) x := by
    have he : (∑ i ∈ Finset.range (2*k+1), 16*(-x^2)^i) - 16*(1/(1+x^2)) =
        16*x^(4*k+2)/(1+x^2) := by
      rw [mo361590_geom]
      ring
    rw [← he]
    exact (mo361590_eval_deriv k x).sub ((hasDerivAt_arctan x).const_mul 16)
  have hlo := mo361590_mono (convex_Ici (0:ℝ)) hd (fun x hx => by
    change 0 ≤ x at hx
    positivity)
  have hhi := mo361590_mono (convex_Ici (0:ℝ))
    (fun x => ((hasDerivAt_pow (4*k+3) x).const_mul (16:ℝ)).sub (hd x))
    (by
      intro x hx
      change 0 ≤ x at hx
      simp only [show 4*k+3-1 = 4*k+2 by omega]
      have hden : 0 < 1+x^2 := by positivity
      have hq : 16*x^(4*k+2)/(1+x^2) ≤ 16*x^(4*k+2) :=
        (div_le_iff₀ hden).2 (by nlinarith [mul_nonneg (show 0 ≤ 16*x^(4*k+2) by positivity) (sq_nonneg x)])
      have hk : 1 ≤ ((4*k+3:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 4*k+3 by omega)
      have := mul_le_mul_of_nonneg_right hk (show 0 ≤ x^(4*k+2) by positivity)
      linarith)
  have hz : mo361590_eval k 0 - angle 0 = 0 := by
    rw [mo361590_eval_sum]
    simp [angle]
  have h₁ := hlo (show (0:ℝ) ∈ Ici 0 by norm_num) ht ht
  have h₂ := hhi (show (0:ℝ) ∈ Ici 0 by norm_num) ht ht
  change 16*(0:ℝ)^(4*k+3) - (mo361590_eval k 0 - angle 0) ≤
    16*t^(4*k+3) - (mo361590_eval k t - angle t) at h₂
  simp only [hz, zero_pow (show 4*k+3 ≠ 0 by omega), mul_zero, sub_zero] at h₁ h₂
  exact ⟨h₁, by linarith⟩

lemma mo361590_degree (k : ℕ) : (upperPolynomial k).natDegree ≤ 4*k+1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [upperPolynomial, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Polynomial.coeff_monomial]
  have hne : 2*i+1 ≠ n := by omega
  simp [hne]

-- Projection to the convex hull decreases the distance to every input point.
lemma mo361590_project {C : Set Plane} (hc : IsCompact C) (hv : Convex ℝ C)
    (hne : C.Nonempty) (c : Plane) :
    ∃ b ∈ C, ∀ x ∈ C, ⟪c-b,x-b⟫_ℝ ≤ 0 := by
  obtain ⟨b, hb, hmin⟩ := hc.exists_isMinOn hne
    ((continuous_const (y := c)).dist continuous_id).continuousOn
  have : Nonempty C := ⟨⟨b,hb⟩⟩
  apply Exists.intro b
  refine ⟨hb, (norm_eq_iInf_iff_real_inner_le_zero hv hb).1 ?_⟩
  apply le_antisymm
  · apply le_ciInf
    intro w
    have hh : dist c b ≤ dist c (w:Plane) := hmin w.property
    simpa only [dist_eq_norm] using hh
  · have hbdd : BddBelow (range (fun w : C => ‖c - (w:Plane)‖)) := by
      refine ⟨0, ?_⟩
      rintro r ⟨w, rfl⟩
      exact norm_nonneg _
    exact ciInf_le hbdd (⟨b,hb⟩ : C)

lemma mo361590_oriented_forward (S : Finset Plane) (c : Plane)
    (h : Oriented (S : Set Plane) c) : c ∉ interior (convexHull ℝ (S : Set Plane)) := by
  obtain ⟨u, hu, hs⟩ := h
  let f := (InnerProductSpace.toDual ℝ Plane) u
  have hf (x : Plane) : f x = ⟪u,x⟫_ℝ := InnerProductSpace.toDual_apply_apply
  have hconv : Convex ℝ {x | f x ≤ f c} :=
    convex_halfSpace_le f.toLinearMap.isLinear (f c)
  have hsub : convexHull ℝ (S : Set Plane) ⊆ {x | f x ≤ f c} := convexHull_min
    (fun x hx => by
      change f x ≤ f c
      rw [hf, hf]
      exact sub_nonpos.mp (by simpa only [inner_sub_right] using hs x hx)) hconv
  intro hi
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let t := ε/(2*‖u‖)
  have hn := norm_pos_iff.mpr hu
  have ht : 0 < t := by dsimp [t]; positivity
  let y := c + t • u
  have hd : y - c = t • u := by dsimp [y]; abel
  have hy : y ∈ ball c ε := by
    rw [mem_ball, dist_eq_norm, hd, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    have he : ε / (2 * ‖u‖) * ‖u‖ = ε/2 := by field_simp
    linarith
  have hy' := sub_nonpos.mpr (show f y ≤ f c from hsub (hball hy))
  rw [← map_sub, hd, map_smul, smul_eq_mul, hf] at hy'
  exact (not_le_of_gt (mul_pos ht (real_inner_self_pos.mpr hu))) hy'

lemma mo361590_oriented (S : Finset Plane) (hS : S.Nonempty) (c : Plane) :
    Oriented (S : Set Plane) c ↔ c ∉ interior (convexHull ℝ (S : Set Plane)) := by
  refine ⟨mo361590_oriented_forward S c, fun hi => ?_⟩
  let C := convexHull ℝ (S : Set Plane)
  have hC : IsCompact C := S.finite_toSet.isCompact_convexHull ℝ
  have hcv : Convex ℝ C := convex_convexHull ℝ _
  have hne : C.Nonempty := by
    obtain ⟨x,hx⟩ := hS
    exact ⟨x, subset_convexHull ℝ (S : Set Plane) hx⟩
  by_cases hc : c ∈ C
  · by_cases hI : (interior C).Nonempty
    · have hdis : Disjoint (interior C) ({c} : Set Plane) := disjoint_singleton_right.mpr hi
      obtain ⟨f, w, hf, h1, h2⟩ := geometric_hahn_banach_of_nonempty_interior
        hcv (convex_singleton c) hdis hI (singleton_nonempty c)
      let u := (InnerProductSpace.toDual ℝ Plane).symm f
      have hu : (InnerProductSpace.toDual ℝ Plane) u = f := by simp [u]
      refine ⟨u, fun h => hf ?_, fun x hx => ?_⟩
      · simpa [h] using hu.symm
      · have hh := (h1 x (subset_convexHull ℝ (S : Set Plane) hx)).trans
            (h2 c (mem_singleton c))
        rw [← hu, InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply] at hh
        simpa only [inner_sub_right, sub_nonpos] using hh
    · let A := affineSpan ℝ C
      have hA : A ≠ ⊤ := mt hcv.interior_nonempty_iff_affineSpan_eq_top.mpr hI
      have hcA : c ∈ A := subset_affineSpan ℝ C hc
      have hD : A.direction ≠ ⊤ := by
        intro he
        apply hA
        apply eq_top_iff.mpr
        intro x _
        have hh : x -ᵥ c ∈ A.direction := by rw [he]; trivial
        have := AffineSubspace.vadd_mem_of_mem_direction hh hcA
        rwa [vsub_vadd] at this
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (mt Submodule.orthogonal_eq_bot_iff.mp hD)
      refine ⟨u, hu0, fun x hx => le_of_eq ?_⟩
      have hxA : x ∈ A := subset_affineSpan ℝ C (subset_convexHull ℝ (S : Set Plane) hx)
      have hd := (Submodule.mem_orthogonal A.direction u).mp hu (x-c)
        (AffineSubspace.vsub_mem_direction hxA hcA)
      rwa [real_inner_comm] at hd
  · obtain ⟨b, hb, hpb⟩ := mo361590_project hC hcv hne c
    refine ⟨c-b, sub_ne_zero.mpr (fun he => hc (he ▸ hb)), fun x hx => ?_⟩
    have hh := hpb x (subset_convexHull ℝ (S : Set Plane) hx)
    rw [show x-c = (x-b)-(c-b) by abel, inner_sub_right]
    exact sub_nonpos.mpr (hh.trans (real_inner_self_nonneg (x := c-b)))

lemma mo361590_radius_cont (S : Finset Plane) (hS : S.Nonempty) :
    Continuous (radius S hS) := by
  have hk (p q : Plane) : radius S hS p ≤ radius S hS q + dist p q := by
    apply Finset.sup'_le
    intro x hx
    have hl : dist q x ≤ radius S hS q := Finset.le_sup' (f := dist q) hx
    exact (dist_triangle p q x).trans (by linarith)
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  constructor
  · linarith [hk q p, dist_comm q p]
  · linarith [hk p q]

lemma mo361590_semidisk (S : Finset Plane) (hS : S.Nonempty) :
    ∃ b ∈ frontier (convexHull ℝ (S : Set Plane)),
      Encloses (S : Set Plane) b (radius S hS b) ∧
      ∀ (c : Plane) (r : ℝ), Encloses (S : Set Plane) c r → radius S hS b ≤ r := by
  let C := convexHull ℝ (S : Set Plane)
  have hC : IsCompact C := S.finite_toSet.isCompact_convexHull ℝ
  have hcv : Convex ℝ C := convex_convexHull ℝ _
  have hne : C.Nonempty := by
    obtain ⟨x,hx⟩ := hS
    exact ⟨x, subset_convexHull ℝ (S : Set Plane) hx⟩
  have hfront (c : Plane) (hc : c ∉ interior C) :
      ∃ b ∈ frontier C, ∀ x ∈ C, dist b x ≤ dist c x := by
    by_cases h : c ∈ C
    · exact ⟨c, ⟨subset_closure h, hc⟩, fun _ _ => le_rfl⟩
    · obtain ⟨b, hb, hm⟩ := mo361590_project hC hcv hne c
      have ho : Oriented (S : Set Plane) b :=
        ⟨c-b, sub_ne_zero.mpr (fun he => h (he ▸ hb)),
          fun x hx => hm x (subset_convexHull ℝ (S : Set Plane) hx)⟩
      refine ⟨b, ⟨subset_closure hb, mo361590_oriented_forward S b ho⟩, fun x hx => ?_⟩
      rw [dist_comm b x, dist_eq_norm, dist_eq_norm]
      have he : c-x = (c-b)-(x-b) := by abel
      rw [he]
      have hh := norm_sub_sq_real (c-b) (x-b)
      nlinarith [hm x hx, sq_nonneg ‖c-b‖, norm_nonneg (x-b), norm_nonneg ((c-b)-(x-b))]
  have hfne : (frontier C).Nonempty := by
    have hnt : C ≠ univ := hC.ne_univ
    obtain ⟨x, hx⟩ := nonempty_compl.mpr hnt
    obtain ⟨b, hb, _⟩ := hfront x (fun hi => hx (interior_subset hi))
    exact ⟨b, hb⟩
  have hCf : IsCompact (frontier C) :=
    hC.closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨b, hb, hmin⟩ := hCf.exists_isMinOn hfne (mo361590_radius_cont S hS).continuousOn
  refine ⟨b, hb, ⟨(mo361590_oriented S hS b).2 hb.2,
    fun x hx => Finset.le_sup' (f := dist b) hx⟩, fun c r hc => ?_⟩
  obtain ⟨d, hd, hdist⟩ := hfront c (mo361590_oriented_forward S c hc.1)
  apply (hmin hd).trans
  apply Finset.sup'_le
  intro x hx
  exact (hdist x (subset_convexHull ℝ (S : Set Plane) hx)).trans (hc.2 x hx)

-- A noncollinear triple forces positive width in every direction.
lemma mo361590_components {p : Pose} (h : p.axis.1^2+p.axis.2^2 = 1) :
    |p.axis.1| ≤ 1 ∧ |p.axis.2| ≤ 1 := by
  constructor
  · have hh := sqrt_le_sqrt (show p.axis.1^2 ≤ 1 by nlinarith [sq_nonneg p.axis.2])
    simpa only [sqrt_sq_eq_abs, sqrt_one] using hh
  · have hh := sqrt_le_sqrt (show p.axis.2^2 ≤ 1 by nlinarith [sq_nonneg p.axis.1])
    simpa only [sqrt_sq_eq_abs, sqrt_one] using hh

lemma mo361590_normSq {p : Pose} (h : p.axis.1^2+p.axis.2^2=1) (x : Point) :
    normSq p x = (x.1-p.center.1)^2+(x.2-p.center.2)^2 := by
  unfold normSq axial transverse
  linear_combination ((x.1-p.center.1)^2+(x.2-p.center.2)^2)*h

lemma mo361590_width (S : Finset Point) (hn : noncollinear S) :
    ∃ d > (0:ℝ), ∀ (p : Pose) (L : ℝ), p.axis.1^2+p.axis.2^2=1 →
      (∀ x ∈ S, ∀ y ∈ S, |axial p x - axial p y| ≤ L) → d ≤ L := by
  obtain ⟨a, ha, b, hb, c, hc, hdet⟩ := hn
  let K := |b.1-a.1|+|b.2-a.2|+|c.1-a.1|+|c.2-a.2|+1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨|detAt a b c|/(2*K), div_pos (abs_pos.mpr hdet) (by positivity), ?_⟩
  intro p L hp hL
  have hT (x : Point) : |transverse p x - transverse p a| ≤ |x.1-a.1|+|x.2-a.2| := by
    obtain ⟨h₁, h₂⟩ := mo361590_components hp
    rw [show transverse p x - transverse p a =
      -p.axis.2*(x.1-a.1)+p.axis.1*(x.2-a.2) by unfold transverse; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_neg]
    have h₃ := mul_le_mul_of_nonneg_right h₂ (abs_nonneg (x.1-a.1))
    have h₄ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (x.2-a.2))
    linarith
  have hTb : |transverse p b - transverse p a| ≤ K :=
    (hT b).trans (by dsimp [K]; linarith [abs_nonneg (c.1-a.1), abs_nonneg (c.2-a.2)])
  have hTc : |transverse p c - transverse p a| ≤ K :=
    (hT c).trans (by dsimp [K]; linarith [abs_nonneg (b.1-a.1), abs_nonneg (b.2-a.2)])
  have he : detAt a b c =
      (axial p b - axial p a)*(transverse p c - transverse p a) -
      (axial p c - axial p a)*(transverse p b - transverse p a) := by
    unfold detAt axial transverse
    linear_combination -((b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1))*hp
  apply (div_le_iff₀ (by positivity : 0 < 2*K)).2
  rw [he, sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg, abs_mul, abs_mul]
  have e₁ := mul_le_mul (hL b hb a ha) hTc (abs_nonneg _) ((abs_nonneg _).trans (hL b hb a ha))
  have e₂ := mul_le_mul (hL c hc a ha) hTb (abs_nonneg _) ((abs_nonneg _).trans (hL c hc a ha))
  linarith

lemma mo361590_cos_gap {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    1 - cos (angle t/2) ≤ 32*t^2 := by
  have ⟨hl, hh⟩ := mo361590_angle_linear ht ht'
  have ha : 0 ≤ angle t/4 := by linarith
  have hs : |sin (angle t/4)| ≤ 4*t := by
    have := abs_sin_le_abs (x := angle t/4)
    rw [abs_of_nonneg ha] at this
    linarith
  have he := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at he
  rw [show angle t/2 = 2*(angle t/4) by ring, cos_two_mul]
  nlinarith [sin_sq_add_cos_sq (angle t/4)]

lemma mo361590_radial (p : Pose) (x : Point) (hr : 0 ≤ p.radius)
    (hx : normSq p x ≤ p.radius^2) :
    |axial p x| ≤ sqrt (normSq p x) ∧ |transverse p x| ≤ sqrt (normSq p x) ∧
    sqrt (normSq p x) ≤ p.radius := by
  have ha := sqrt_le_sqrt (show (axial p x)^2 ≤ normSq p x by
    unfold normSq
    linarith [sq_nonneg (transverse p x)])
  have hb := sqrt_le_sqrt (show (transverse p x)^2 ≤ normSq p x by
    unfold normSq
    linarith [sq_nonneg (axial p x)])
  rw [sqrt_sq_eq_abs] at ha hb
  exact ⟨ha, hb, (sqrt_le_left hr).mpr hx⟩

lemma mo361590_segment_strip (s : ShapeCost) (p : Pose) (x y : Point)
    (hs : isSegment s = true) (hp : regularPose p)
    (hx : contains s p x) (hy : contains s p y) :
    |axial p x - axial p y| ≤ 32*p.radius*p.t^2 := by
  obtain ⟨hr, _, ht, ht'⟩ := hp
  have h₁ := (abs_le.mp ((mo361590_radial p x hr hx.1).1.trans
    (mo361590_radial p x hr hx.1).2.2)).2
  have h₂ := (abs_le.mp ((mo361590_radial p y hr hy.1).1.trans
    (mo361590_radial p y hr hy.1).2.2)).2
  have h₃ := hx.2
  have h₄ := hy.2
  simp only [hs, if_true] at h₃ h₄
  have h₅ := mul_le_mul_of_nonneg_left (mo361590_cos_gap ht (mo361590_t_half ht ht')) hr
  apply abs_le.mpr
  constructor <;> linarith

lemma mo361590_sector_strip (s : ShapeCost) (p : Pose) (x : Point)
    (hs : isSegment s = false) (hp : regularPose p) (hx : contains s p x) :
    |transverse p x| ≤ 8*p.radius*p.t := by
  obtain ⟨hr, _, ht, ht'⟩ := hp
  obtain ⟨_, hxT, hxR⟩ := mo361590_radial p x hr hx.1
  set w := sqrt (normSq p x) with hw
  set d := cos (angle p.t/2) with hd
  have hgap : 1-d ≤ 32*p.t^2 := mo361590_cos_gap ht (mo361590_t_half ht ht')
  have hw0 : 0 ≤ w := sqrt_nonneg _
  by_cases hd0 : 0 ≤ d
  · have ha : w*d ≤ axial p x := by
      simpa only [hs, Bool.false_eq_true, if_false] using hx.2
    have hh := pow_le_pow_left₀ (mul_nonneg hw0 hd0) ha 2
    have hw2 : w^2 = (axial p x)^2+(transverse p x)^2 :=
      sq_sqrt (by unfold normSq; positivity)
    have h₁ : (transverse p x)^2 ≤ w^2*(1-d^2) := by nlinarith only [hw2, hh]
    have h₂ : (1-d^2) ≤ 64*p.t^2 := by nlinarith only [hgap, sq_nonneg (1-d)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg w)
    have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 hxR 2)
      (show 0 ≤ 64*p.t^2 by positivity)
    have h₅ : (transverse p x)^2 ≤ (8*p.radius*p.t)^2 := by nlinarith only [h₁, h₃, h₄]
    simpa only [abs_of_nonneg (show 0 ≤ 8*p.radius*p.t by positivity)] using sq_le_sq.mp h₅
  · have ht8 : 1 ≤ 8*p.t := by
      by_contra! h
      have hh := pow_le_pow_left₀ (show 0 ≤ 8*p.t by positivity) h.le 2
      nlinarith only [hgap, lt_of_not_ge hd0, hh]
    exact (hxT.trans hxR).trans (by
      have := mul_le_mul_of_nonneg_left ht8 hr
      linarith)

lemma mo361590_aperture_width (S : Finset Point) (hn : noncollinear S) :
    ∃ d > (0:ℝ), ∀ (s : ShapeCost) (p : Pose), feasible s S p →
      d ≤ p.radius * (if isSegment s then p.t^2 else p.t) := by
  obtain ⟨d, hd, h⟩ := mo361590_width S hn
  refine ⟨d/32, by positivity, fun s p hp => ?_⟩
  cases hs : isSegment s
  · simp only [Bool.false_eq_true, if_false]
    let q : Pose := ⟨p.center, (-p.axis.2, p.axis.1), p.radius, p.t⟩
    have hq : q.axis.1^2+q.axis.2^2=1 := by
      change (-p.axis.2)^2+p.axis.1^2=1
      nlinarith only [hp.1.2.1]
    have hax (x : Point) : axial q x = transverse p x := rfl
    have hle := h q (16*p.radius*p.t) hq (by
      intro x hx y hy
      rw [hax, hax, sub_eq_add_neg]
      apply (abs_add_le _ _).trans
      rw [abs_neg]
      have h₁ := mo361590_sector_strip s p x hs hp.1 (hp.2 x hx)
      have h₂ := mo361590_sector_strip s p y hs hp.1 (hp.2 y hy)
      linarith)
    linarith
  · simp only [if_true]
    have hle := h p (32*p.radius*p.t^2) hp.1.2.1
      (fun x hx y hy => mo361590_segment_strip s p x y hs hp.1 (hp.2 x hx) (hp.2 y hy))
    linarith

lemma mo361590_radius_bound (s : ShapeCost) (S : Finset Point) (hn : noncollinear S) (M : ℝ) :
    ∃ R : ℝ, ∀ p, feasible s S p → cost s p ≤ M → p.radius ≤ R := by
  obtain ⟨d, hd, hD⟩ := mo361590_aperture_width S hn
  cases s
  · refine ⟨2*M/d, fun p hp hM => (le_div_iff₀ hd).2 ?_⟩
    obtain ⟨hr, _, ht, hb⟩ := hp.1
    have hf := (mo361590_angle_linear ht (mo361590_t_half ht hb)).1
    have hw := hD .sectorArea p hp
    simp only [isSegment, Bool.false_eq_true, if_false] at hw
    have h₁ := mul_le_mul_of_nonneg_left hw hr
    have h₂ := mul_le_mul_of_nonneg_left (show p.t ≤ angle p.t by linarith) (sq_nonneg p.radius)
    simp only [cost, scale, shapeFactor, isArea, if_true] at hM
    nlinarith only [h₁,h₂,hM]
  · refine ⟨M/2, fun p hp hM => ?_⟩
    have h := mul_nonneg hp.1.1 (mo361590_angle_range hp.1.2.2.1 hp.1.2.2.2).1
    simp only [cost, scale, shapeFactor, isArea, Bool.false_eq_true, if_false] at hM
    linarith
  · refine ⟨(2*M)^2/d^3, fun p hp hM => (le_div_iff₀ (pow_pos hd 3)).2 ?_⟩
    obtain ⟨hr, _, ht, hb⟩ := hp.1
    have hf := mo361590_area_factor ht (mo361590_t_half ht hb)
    have hw := hD .segmentArea p hp
    simp only [isSegment, if_true] at hw
    simp only [cost, scale, shapeFactor, isArea, if_true] at hM
    have h₁ := mul_le_mul_of_nonneg_left hf (sq_nonneg p.radius)
    have h₂ := pow_le_pow_left₀ (show 0 ≤ p.radius^2*p.t^3 by positivity)
      (show p.radius^2*p.t^3 ≤ 2*M by linarith) 2
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hw 3) hr
    nlinarith only [h₂,h₃]
  · refine ⟨M^2/d, fun p hp hM => (le_div_iff₀ hd).2 ?_⟩
    obtain ⟨hr, _, ht, hb⟩ := hp.1
    obtain ⟨hlo, hhi, _⟩ := mo361590_angle_range ht hb
    have hf := (mo361590_angle_linear ht (mo361590_t_half ht hb)).1
    have hs := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ angle p.t/2 by linarith)
      (show angle p.t/2 ≤ π by linarith)
    have hw := hD .segmentPerimeter p hp
    simp only [isSegment, if_true] at hw
    simp only [cost, scale, shapeFactor, isArea, Bool.false_eq_true, if_false] at hM
    have h₁ := mul_le_mul_of_nonneg_left (show p.t ≤ angle p.t + 2*sin (angle p.t/2) by linarith) hr
    have h₂ := pow_le_pow_left₀ (mul_nonneg hr ht) (show p.radius*p.t ≤ M by linarith) 2
    have h₃ := mul_le_mul_of_nonneg_left hw hr
    nlinarith only [h₂,h₃]

-- Sublevel sets of feasible poses have bounded radius and center.
abbrev MO361590Coords := Point × Point × ℝ × ℝ

def mo361590_pose (v : MO361590Coords) : Pose := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩

def mo361590_coords (p : Pose) : MO361590Coords := (p.center, p.axis, p.radius, p.t)

lemma mo361590_round (p : Pose) : mo361590_pose (mo361590_coords p) = p := by
  cases p
  rfl

lemma mo361590_closed (s a : ShapeCost) (S : Finset Point) :
    IsClosed {v : MO361590Coords | allowed s a (mo361590_pose v) ∧ feasible a S (mo361590_pose v)} := by
  have ha : IsClosed {v : MO361590Coords | allowed s a (mo361590_pose v)} := by
    by_cases h : a=s
    · simp [allowed, h]
    by_cases h' : s = .sectorPerimeter ∧ a = .segmentPerimeter
    · have hcont : Continuous (fun v : MO361590Coords =>
          (mo361590_pose v).t^2+2*(mo361590_pose v).t) := by
        unfold mo361590_pose
        fun_prop
      simpa [allowed, h'.1, h'.2] using isClosed_eq hcont (continuous_const (y := (1:ℝ)))
    · simp only [allowed, h, false_or, ← and_assoc, h', false_and, Set.ofPred_false]
      exact isClosed_empty
  have hr : IsClosed {v : MO361590Coords | regularPose (mo361590_pose v)} := by
    change IsClosed ({v : MO361590Coords | 0 ≤ (mo361590_pose v).radius} ∩
      ({v | (mo361590_pose v).axis.1^2+(mo361590_pose v).axis.2^2=1} ∩
      ({v | 0 ≤ (mo361590_pose v).t} ∩ {v | (mo361590_pose v).t^2+2*(mo361590_pose v).t ≤ 1})))
    exact (isClosed_le continuous_const (by unfold mo361590_pose; fun_prop)).inter
      ((isClosed_eq (by unfold mo361590_pose; fun_prop) continuous_const).inter
        ((isClosed_le continuous_const (by unfold mo361590_pose; fun_prop)).inter
          (isClosed_le (by unfold mo361590_pose; fun_prop) continuous_const)))
  have ht (x : Point) : IsClosed {v : MO361590Coords | contains a (mo361590_pose v) x} := by
    have hnorm : Continuous (fun v : MO361590Coords => normSq (mo361590_pose v) x) := by
      unfold normSq axial transverse mo361590_pose
      fun_prop
    have hrad : Continuous (fun v : MO361590Coords => (mo361590_pose v).radius) := by
      unfold mo361590_pose
      fun_prop
    have hax : Continuous (fun v : MO361590Coords => axial (mo361590_pose v) x) := by
      unfold axial mo361590_pose
      fun_prop
    have hcos : Continuous (fun v : MO361590Coords => cos (angle (mo361590_pose v).t/2)) := by
      unfold angle mo361590_pose
      fun_prop
    have hleft : Continuous (fun v : MO361590Coords =>
        (if isSegment a then (mo361590_pose v).radius else sqrt (normSq (mo361590_pose v) x)) *
          cos (angle (mo361590_pose v).t/2)) := by
      cases isSegment a
      · exact (continuous_sqrt.comp hnorm).mul hcos
      · exact hrad.mul hcos
    exact (isClosed_le hnorm (hrad.pow 2)).inter (isClosed_le hleft hax)
  have he : {v : MO361590Coords | allowed s a (mo361590_pose v) ∧ feasible a S (mo361590_pose v)} =
      {v | allowed s a (mo361590_pose v)} ∩
      ({v | regularPose (mo361590_pose v)} ∩ ⋂ x ∈ (S : Set Point), {v | contains a (mo361590_pose v) x}) := by
    ext v
    simp [feasible]
  rw [he]
  exact ha.inter (hr.inter (isClosed_biInter (fun x _ => ht x)))

lemma mo361590_scale_cont (a : ShapeCost) :
    Continuous (fun v : MO361590Coords => scale a (mo361590_pose v)) := by
  unfold scale mo361590_pose
  cases a <;> simp only [isArea, Bool.false_eq_true, if_false, if_true] <;> fun_prop

lemma mo361590_cost_cont (a : ShapeCost) :
    Continuous (fun v : MO361590Coords => cost a (mo361590_pose v)) := by
  unfold cost
  apply (mo361590_scale_cont a).mul
  unfold shapeFactor angle mo361590_pose
  cases a <;> fun_prop

lemma mo361590_full (s : ShapeCost) (S : Finset Point) :
    ∃ p, feasible s S p ∧ p.t^2+2*p.t=1 := by
  let t := sqrt 2-1
  have ht : 0 ≤ t := by
    have := sqrt_le_sqrt (show (1:ℝ) ≤ 2 by norm_num)
    simpa only [t, sub_nonneg, sqrt_one] using this
  have he : t^2 + 2*t = 1 := by dsimp [t]; nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  let r := ∑ x ∈ S, (|x.1|+|x.2|)
  have hr : 0 ≤ r := Finset.sum_nonneg (fun _ _ => by positivity)
  let p : Pose := ⟨(0,0), (1,0), r, t⟩
  have hp : regularPose p := ⟨hr, by norm_num [p], ht, he.le⟩
  have hcos : cos (angle p.t/2) = -1 := by
    rw [show angle p.t = 2*π from (mo361590_angle_range ht he.le).2.2.mpr he,
      show 2*π/2 = π by ring, cos_pi]
  refine ⟨p, ⟨hp, fun x hx => ?_⟩, he⟩
  have hs : |x.1| + |x.2| ≤ r := Finset.single_le_sum
    (f := fun z : Point => |z.1|+|z.2|) (fun _ _ => by positivity) hx
  have hxx : normSq p x ≤ p.radius^2 := by
    rw [mo361590_normSq hp.2.1]
    simp only [p, sub_zero]
    have h₁ := pow_le_pow_left₀ (show 0 ≤ |x.1|+|x.2| by positivity) hs 2
    have h₂ : x.1^2+x.2^2 ≤ (|x.1|+|x.2|)^2 := by
      nlinarith only [sq_abs x.1, sq_abs x.2, mul_nonneg (abs_nonneg x.1) (abs_nonneg x.2)]
    exact h₂.trans h₁
  obtain ⟨hax, _, hsqrt⟩ := mo361590_radial p x hr hxx
  refine ⟨hxx, ?_⟩
  rw [hcos, mul_neg_one]
  cases h : isSegment s
  · simpa only [h, Bool.false_eq_true, if_false] using (abs_le.mp hax).1
  · simpa only [h, if_true] using (abs_le.mp (hax.trans hsqrt)).1

lemma mo361590_min_fixed (s a : ShapeCost) (S : Finset Point) (hn : noncollinear S)
    (F : Pose → ℝ) (hFc : Continuous (fun v => F (mo361590_pose v)))
    (hFlo : ∀ p, feasible a S p → cost a p ≤ F p)
    (p₀ : Pose) (hp₀ : allowed s a p₀ ∧ feasible a S p₀) :
    ∃ p, (allowed s a p ∧ feasible a S p) ∧
      ∀ q, allowed s a q → feasible a S q → F p ≤ F q := by
  let K := {v : MO361590Coords | (allowed s a (mo361590_pose v) ∧ feasible a S (mo361590_pose v)) ∧
    F (mo361590_pose v) ≤ F p₀}
  have hKc : IsClosed K := (mo361590_closed s a S).inter (isClosed_le hFc continuous_const)
  have h₀ : mo361590_coords p₀ ∈ K := by
    change (allowed s a (mo361590_pose (mo361590_coords p₀)) ∧
      feasible a S (mo361590_pose (mo361590_coords p₀))) ∧ _
    rw [mo361590_round]
    exact ⟨hp₀, le_rfl⟩
  obtain ⟨R, hR⟩ := mo361590_radius_bound a S hn (F p₀)
  obtain ⟨y, hy, _⟩ := hn
  let B := max 1 (max (|y.1|+R) (|y.2|+R))
  have hB : 1 ≤ B := le_max_left _ _
  have hKbdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨B, fun v hv => ?_⟩
    let p := mo361590_pose v
    have hv' : (allowed s a p ∧ feasible a S p) ∧ F p ≤ F p₀ := hv
    have hf := hv'.1.2
    obtain ⟨hr, ha, ht, htb⟩ := hf.1
    have hRp := hR p hf ((hFlo p hf).trans hv'.2)
    have hh := (hf.2 y hy).1
    rw [mo361590_normSq ha] at hh
    have hb (z c : ℝ) (h : (z-c)^2 ≤ p.radius^2) : |c| ≤ |z|+R := by
      have hh' : |z-c| ≤ p.radius := by
        simpa only [abs_of_nonneg hr] using sq_le_sq.mp h
      calc
        |c| = |z+ -(z-c)| := by congr 1; ring
        _ ≤ |z|+|-(z-c)| := abs_add_le _ _
        _ ≤ |z|+R := by rw [abs_neg]; linarith
    have hb1 := hb _ _ (show (y.1-p.center.1)^2 ≤ p.radius^2 by
      linarith [sq_nonneg (y.2-p.center.2)])
    have hb2 := hb _ _ (show (y.2-p.center.2)^2 ≤ p.radius^2 by
      linarith [sq_nonneg (y.1-p.center.1)])
    obtain ⟨ha1, ha2⟩ := mo361590_components ha
    have hB1 : |y.1|+R ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have hB2 : |y.2|+R ≤ B := (le_max_right _ _).trans (le_max_right _ _)
    rw [mem_closedBall, dist_zero_right]
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    exact ⟨⟨hb1.trans hB1, hb2.trans hB2⟩, ⟨ha1.trans hB, ha2.trans hB⟩,
      (by
        change |p.radius| ≤ B
        rw [abs_of_nonneg hr]
        linarith [abs_nonneg y.1]),
      (by
        change |p.t| ≤ B
        rw [abs_of_nonneg ht]
        linarith [mo361590_t_half ht htb])⟩
  have hK := Metric.isCompact_of_isClosed_isBounded hKc hKbdd
  obtain ⟨v, hv, hmin⟩ := hK.exists_isMinOn ⟨_, h₀⟩ hFc.continuousOn
  refine ⟨mo361590_pose v, hv.1, fun q hq hf => ?_⟩
  by_cases h : F q ≤ F p₀
  · have hq' : mo361590_coords q ∈ K := by
      change (allowed s a (mo361590_pose (mo361590_coords q)) ∧
        feasible a S (mo361590_pose (mo361590_coords q))) ∧ _
      rw [mo361590_round]
      exact ⟨⟨hq,hf⟩, h⟩
    have hm : F (mo361590_pose v) ≤ F (mo361590_pose (mo361590_coords q)) := hmin hq'
    rwa [mo361590_round] at hm
  · exact hv.2.trans (le_of_not_ge h)

lemma mo361590_min_any (s : ShapeCost) (S : Finset Point) (hn : noncollinear S)
    (F : ShapeCost → Pose → ℝ) (hFc : ∀ a, Continuous (fun v => F a (mo361590_pose v)))
    (hFlo : ∀ a p, feasible a S p → cost a p ≤ F a p) :
    ∃ a p, (allowed s a p ∧ feasible a S p) ∧
      ∀ a' q, allowed s a' q → feasible a' S q → F a p ≤ F a' q := by
  obtain ⟨p₀, hp₀, _⟩ := mo361590_full s S
  obtain ⟨p, hp, mp⟩ := mo361590_min_fixed s s S hn (F s) (hFc s) (hFlo s) p₀
    ⟨Or.inl rfl, hp₀⟩
  by_cases h : s = .sectorPerimeter
  · subst s
    obtain ⟨q₀, hq₀, eq₀⟩ := mo361590_full .segmentPerimeter S
    obtain ⟨q, hq, mq⟩ := mo361590_min_fixed .sectorPerimeter .segmentPerimeter S hn (F _)
      (hFc _) (hFlo _) q₀ ⟨Or.inr ⟨rfl,rfl,eq₀⟩, hq₀⟩
    by_cases e : F .sectorPerimeter p ≤ F .segmentPerimeter q
    · refine ⟨_, p, hp, fun a' w hw hf => ?_⟩
      rcases hw with rfl | ⟨_, rfl, he⟩
      · exact mp w (Or.inl rfl) hf
      · exact e.trans (mq w (Or.inr ⟨rfl,rfl,he⟩) hf)
    · refine ⟨_, q, hq, fun a' w hw hf => ?_⟩
      rcases hw with rfl | ⟨_, rfl, he⟩
      · exact (le_of_not_ge e).trans (mp w (Or.inl rfl) hf)
      · exact mq w (Or.inr ⟨rfl,rfl,he⟩) hf
  · refine ⟨s, p, hp, fun a' w hw hf => ?_⟩
    rcases hw with rfl | ⟨he, _, _⟩
    · exact mp w (Or.inl rfl) hf
    · exact (h he).elim

-- Compare the polynomial values with the geometric costs.
lemma mo361590_poly_contains (s : ShapeCost) (p : Pose) (x : Point) :
    polyContains s p x ↔ contains s p x := by
  unfold polyContains contains
  rw [mo361590_num_cos]
  apply and_congr_right'
  have hd := mo361590_den p.t 4
  cases h : isSegment s
  · simp only [Bool.false_eq_true, if_false]
    rw [mo361590_sectorTest _ _ _ (by unfold normSq; positivity)]
    rw [show (1+p.t^2)^4 * cos (angle p.t/2) * sqrt (normSq p x) =
      (sqrt (normSq p x)*cos (angle p.t/2))*(1+p.t^2)^4 by ring]
    exact mul_le_mul_iff_left₀ hd
  · simp only [if_true]
    rw [show p.radius*((1+p.t^2)^4*cos (angle p.t/2)) =
        (p.radius*cos (angle p.t/2))*(1+p.t^2)^4 by ring]
    exact mul_le_mul_iff_left₀ hd

lemma mo361590_poly_feasible (s a : ShapeCost) (S : Finset Point) (p : Pose) :
    polyFeasible s a S p ↔ allowed s a p ∧ feasible a S p := by
  simp only [polyFeasible, feasible, mo361590_poly_contains]

lemma mo361590_value_eq (k : ℕ) (s : ShapeCost) (p : Pose) :
    polyValue k s p = cost s p + scale s p * (mo361590_eval k p.t - angle p.t) := by
  obtain ⟨hs, hs'⟩ := mo361590_num_sin p.t
  cases s <;> simp only [polyValue, cost, shapeFactor, mo361590_eval, hs, hs'] <;> ring

lemma mo361590_value_cont (k : ℕ) (a : ShapeCost) :
    Continuous (fun v => polyValue k a (mo361590_pose v)) := by
  simp only [mo361590_value_eq]
  apply (mo361590_cost_cont a).add
  apply (mo361590_scale_cont a).mul
  apply Continuous.sub
  · simp only [mo361590_eval_sum, mo361590_pose]
    fun_prop
  · unfold angle mo361590_pose
    fun_prop

lemma mo361590_value_bounds (k : ℕ) (s : ShapeCost) (p : Pose) (hp : regularPose p) :
    0 ≤ cost s p ∧ cost s p ≤ polyValue k s p ∧ polyValue k s p ≤ (1+error k)*cost s p := by
  obtain ⟨hr, _, ht, hb⟩ := hp
  have hsc : 0 ≤ scale s p := by
    unfold scale
    cases s <;> simp only [isArea, Bool.false_eq_true, if_false, if_true] <;> positivity
  have hf := mo361590_shape_lower s ht hb
  have hfp : 0 ≤ shapeFactor s p.t (angle p.t) := (by positivity : 0 ≤ p.t^3).trans hf
  obtain ⟨hl, hh⟩ := mo361590_eval_gap k p.t ht
  have h₁ : 0 ≤ error k := by unfold error; positivity
  have h₂ : (p.t^4)^k ≤ (1/16:ℝ)^k := by
    apply pow_le_pow_left₀ (by positivity)
    have h := pow_le_pow_left₀ ht (mo361590_t_half ht hb) 4
    norm_num at h
    exact h
  have h₃ : 16*p.t^(4*k+3) ≤ error k*p.t^3 := by
    rw [pow_add, pow_mul, error]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 16))
      (show 0 ≤ p.t^3 by positivity)
  have he := (hh.trans h₃).trans (mul_le_mul_of_nonneg_left hf h₁)
  rw [mo361590_value_eq]
  refine ⟨mul_nonneg hsc hfp, le_add_of_nonneg_right (mul_nonneg hsc hl), ?_⟩
  have := mul_le_mul_of_nonneg_left he hsc
  unfold cost
  nlinarith only [this]

lemma mo361590_poly_min (k : ℕ) (s : ShapeCost) (S : Finset Point) (hn : noncollinear S) :
    ∃ a p, polyFeasible s a S p ∧ ∀ a' q, polyFeasible s a' S q →
      polyValue k a p ≤ polyValue k a' q := by
  obtain ⟨a,p,hp,hm⟩ := mo361590_min_any s S hn (polyValue k) (mo361590_value_cont k)
    (fun a p h => (mo361590_value_bounds k a p h.1).2.1)
  exact ⟨a,p,(mo361590_poly_feasible s a S p).2 hp, fun a' q h =>
    hm a' q ((mo361590_poly_feasible s a' S q).1 h).1 ((mo361590_poly_feasible s a' S q).1 h).2⟩

lemma mo361590_precision (bits : ℕ) :
    (1+error (bits+2))*(1+error (bits+2)) ≤ 1+(1/2:ℝ)^bits := by
  have h₀ : 0 ≤ error (bits+2) := by unfold error; positivity
  have hh : error (bits+2) ≤ (1/16:ℝ)*(1/2:ℝ)^bits := by
    rw [error, pow_add]
    norm_num
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/16)
      (by norm_num : (1/16:ℝ) ≤ 1/2) bits
    linarith
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) bits
  rw [one_pow] at hb
  have he : error (bits+2) ≤ 1 := by linarith
  have hm := mul_le_mul_of_nonneg_left he h₀
  nlinarith only [hm, hh]

lemma mo361590_certificate (s : ShapeCost) (S : Finset Point) (hn : noncollinear S) (bits : ℕ) :
    (∃ a p, certificate s S bits a p) ∧
    ∀ a p, certificate s S bits a p → allowed s a p ∧ feasible a S p ∧
      ∀ a' p', allowed s a' p' → feasible a' S p' →
        cost a p ≤ (1+(1/2:ℝ)^bits)*cost a' p' := by
  constructor
  · obtain ⟨a,p,hp,hm⟩ := mo361590_poly_min (bits+2) s S hn
    refine ⟨a,p,hp, fun a' q hq => (hm a' q hq).trans ?_⟩
    have hf := (mo361590_poly_feasible s a' S q).1 hq
    have ⟨h₁,h₂,_⟩ := mo361590_value_bounds (bits+2) a' q hf.2.1
    have h₃ : 0 ≤ error (bits+2) := by unfold error; positivity
    nlinarith only [mul_nonneg h₃ (h₁.trans h₂)]
  · intro a p hp
    have hf := (mo361590_poly_feasible s a S p).1 hp.1
    refine ⟨hf.1, hf.2, fun a' q h₁ h₂ => ?_⟩
    have h := hp.2 a' q ((mo361590_poly_feasible s a' S q).2 ⟨h₁,h₂⟩)
    have hE : 0 ≤ 1+error (bits+2) := by unfold error; positivity
    obtain ⟨hn', _, hb⟩ := mo361590_value_bounds (bits+2) a' q h₂.1
    calc
      cost a p ≤ polyValue (bits+2) a p := (mo361590_value_bounds (bits+2) a p hf.2.1).2.1
      _ ≤ (1+error (bits+2))*polyValue (bits+2) a' q := h
      _ ≤ (1+error (bits+2))*((1+error (bits+2))*cost a' q) :=
        mul_le_mul_of_nonneg_left hb hE
      _ ≤ (1+(1/2:ℝ)^bits)*cost a' q := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mo361590_precision bits) hn'

theorem OMA.solution : type_of% @OMA.S_mo_361590.main := by
  refine ⟨mo361590_semidisk, mo361590_oriented, ?_, ?_, mo361590_certificate, mo361590_degree⟩
  · intro s S hn
    exact mo361590_min_any s S hn cost mo361590_cost_cont (fun _ _ _ => le_rfl)
  · intro k s S hn
    exact mo361590_poly_min k s S hn
