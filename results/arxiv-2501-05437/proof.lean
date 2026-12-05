import OMAStatements.S_arxiv_2501_05437

open Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_05437.main := by
  intro f f' ν a hν hf ha
  have hνneg : 1 - ν < 0 := sub_neg.mpr hν
  have hexponent : 1 - ν = -(ν - 1) := by ring
  let g : ℝ → ℝ := fun x => x ^ (1 - ν)
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [g, hexponent] using tendsto_rpow_neg_atTop (sub_pos.mpr hν)
  have hgd (x : ℝ) (hx : 0 < x) :
      HasDerivAt g ((1 - ν) * x ^ (-ν)) x := by
    have hexponent : 1 - ν - 1 = -ν := by ring
    simpa [g, hexponent] using
      (hasDerivAt_id x).rpow_const (p := 1 - ν) (Or.inl hx.ne')
  have hcancel (x : ℝ) (hx : 0 < x) : x ^ ν * x ^ (-ν) = 1 := by
    rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  have hb : ∀ᶠ x in atTop, a - 1 < x ^ ν * f' x ∧ x ^ ν * f' x < a + 1 :=
    ha.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0 : ℝ)).and (hf.and hb))
  let F : ℝ → ℝ → ℝ := fun b x => f x - (b / (1 - ν)) * g x
  have hFd (b x : ℝ) (hx : T ≤ x) :
      HasDerivAt (F b) (f' x - b * x ^ (-ν)) x := by
    have hcoeff : b / (1 - ν) * ((1 - ν) * x ^ (-ν)) = b * x ^ (-ν) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hνneg.ne]
    simpa only [F, hcoeff, Pi.sub_def] using
      (hT x hx).2.1.sub ((hgd x (hT x hx).1).const_mul (b / (1 - ν)))
  have hnormalize (b x : ℝ) (hx : 0 < x) :
      x ^ ν * (f' x - b * x ^ (-ν)) = x ^ ν * f' x - b := by
    calc
      _ = x ^ ν * f' x - b * (x ^ ν * x ^ (-ν)) := by ring
      _ = _ := by rw [hcancel x hx, mul_one]
  have hmono : MonotoneOn (F (a - 1)) (Ici T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici T)
    · exact fun x hx => (hFd _ x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hFd _ x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxT : T ≤ x := interior_subset hx
      have hxpos := (hT x hxT).1
      rw [(hFd _ x hxT).deriv]
      by_contra! hneg
      have hprod := mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hxpos ν) hneg
      rw [hnormalize _ x hxpos] at hprod
      linarith [(hT x hxT).2.2.1]
  have hanti : AntitoneOn (F (a + 1)) (Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici T)
    · exact fun x hx => (hFd _ x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hFd _ x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxT : T ≤ x := interior_subset hx
      have hxpos := (hT x hxT).1
      rw [(hFd _ x hxT).deriv]
      by_contra! hpos
      have hprod := mul_pos (Real.rpow_pos_of_pos hxpos ν) hpos
      rw [hnormalize _ x hxpos] at hprod
      linarith [(hT x hxT).2.2.2]
  let G : ℝ → ℝ := fun x => F (a - 1) (max T x)
  have hGmono : Monotone G := by
    intro x y hxy
    exact hmono (le_max_left T x) (le_max_left T y) (max_le_max le_rfl hxy)
  have hGbdd : BddAbove (range G) := by
    refine ⟨F (a + 1) T, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx : T ≤ max T x := le_max_left T x
    have hgpos : 0 ≤ g (max T x) := Real.rpow_nonneg (hT _ hx).1.le _
    have hcoeff : (a + 1) / (1 - ν) ≤ (a - 1) / (1 - ν) := by
      exact (div_le_div_right_of_neg hνneg).2 (by linarith)
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hcoeff hgpos) _).trans
      (hanti (mem_Ici.mpr (le_refl T)) (mem_Ici.mpr hx) hx)
  let L : ℝ := ⨆ x, G x
  have hFL : Tendsto (F (a - 1)) atTop (𝓝 L) := by
    refine (tendsto_atTop_ciSup hGmono hGbdd).congr' ?_
    filter_upwards [eventually_ge_atTop T] with x hx
    simp [G, max_eq_right hx]
  have hL : Tendsto f atTop (𝓝 L) := by
    have hsum : (fun x => F (a - 1) x + ((a - 1) / (1 - ν)) * g x) = f := by
      funext x
      simp [F]
    simpa only [hsum, mul_zero, add_zero] using
      hFL.add (hg.const_mul ((a - 1) / (1 - ν)))
  refine ⟨L, hL, ?_⟩
  have hratio : Tendsto (fun x => f' x / ((1 - ν) * x ^ (-ν))) atTop
      (𝓝 (a / (1 - ν))) := by
    refine (ha.div_const (1 - ν)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change x ^ ν * f' x / (1 - ν) = f' x / ((1 - ν) * x ^ (-ν))
    rw [Real.rpow_neg hx.le]
    have hxpow := (Real.rpow_pos_of_pos hx ν).ne'
    field_simp [hνneg.ne, hxpow]
    <;> ring
  have hquot := HasDerivAt.lhopital_zero_atTop
    (hf.mono fun x hx => hx.sub_const L)
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => hgd x hx)
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx =>
      mul_ne_zero hνneg.ne (Real.rpow_pos_of_pos hx _).ne')
    (by simpa only [sub_self] using hL.sub_const L)
    hg hratio
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change (f x - L) / x ^ (1 - ν) = x ^ (ν - 1) * (f x - L)
  rw [hexponent, Real.rpow_neg hx.le, div_inv_eq_mul, mul_comm]
