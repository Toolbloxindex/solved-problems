import OMAStatements.S_arxiv_2602_14019

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_14019.main := by
  intro μ A B C D f hμ _ hA hB hC hD hf _ hineq t ht
  let k := μ + 1 / 2
  let w (x : ℝ) := (1 + x) ^ (1 / 2 - μ)
  let F (x : ℝ) := ∫ s in (0 : ℝ)..x, f s / w s
  let g := A + C * (1 + t) ^ D
  let M (x : ℝ) := g + B * F x
  let E (x : ℝ) := B / k * (1 + x) ^ k
  let ψ (x : ℝ) := M x * Real.exp (-E x)
  have hk : 0 < k := by dsimp [k]; linarith
  have hbase (x : ℝ) (hx : 0 ≤ x) : 0 < 1 + x := by linarith
  have hw (x : ℝ) (hx : 0 ≤ x) : 0 < w x :=
    Real.rpow_pos_of_pos (hbase x hx) _
  have hg : 0 ≤ g :=
    add_nonneg hA (mul_nonneg hC (Real.rpow_nonneg (hbase t ht).le _))
  have hle (x : ℝ) (hx : x ∈ Icc 0 t) : f x ≤ M x := by
    have hxt : 1 + x ≤ 1 + t := by linarith only [hx.2]
    have hp := Real.rpow_le_rpow (hbase x hx.1).le hxt hD
    have hc := mul_le_mul_of_nonneg_left hp hC
    have hi := hineq x hx.1
    change f x ≤ A + B * F x + C * (1 + x) ^ D at hi
    dsimp [M, g]
    linarith only [hi, hc]
  have hcontBase : Continuous (fun x : ℝ => 1 + x) := continuous_const.add continuous_id
  have hcontQuot : ContinuousOn (fun x => f x / w x) (Ici 0) := by
    apply hf.div (hcontBase.continuousOn.rpow_const _) (fun x hx => (hw x hx).ne')
    exact fun x hx => Or.inl (hbase x hx).ne'
  have hcontF : ContinuousOn F (Icc 0 t) := by
    rw [← uIcc_of_le ht]
    apply intervalIntegral.continuousOn_primitive_interval
    exact ContinuousOn.integrableOn_compact isCompact_uIcc
      (hcontQuot.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self))
  have hcontE : ContinuousOn E (Icc 0 t) :=
    (hcontBase.continuousOn.rpow_const fun x hx => Or.inl (hbase x hx.1).ne').const_mul _
  have hcontψ : ContinuousOn ψ (Icc 0 t) :=
    ((hcontF.const_mul B).const_add g).mul (Real.continuous_exp.comp_continuousOn hcontE.neg)
  have hderiv (x : ℝ) (hx : x ∈ interior (Icc 0 t)) :
      HasDerivAt ψ ((B * (f x / w x) - M x * (B / w x)) * Real.exp (-E x)) x := by
    rw [interior_Icc] at hx
    have hxpos : x ∈ Ioi (0 : ℝ) := hx.1
    have hcont := hcontQuot.mono Ioi_subset_Ici_self
    have hF : HasDerivAt F (f x / w x) x := by
      apply intervalIntegral.integral_hasDerivAt_right
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hx.1.le]
        exact hcontQuot.mono Icc_subset_Ici_self
      · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hcont x hxpos
      · exact hcont.continuousAt (isOpen_Ioi.mem_nhds hxpos)
    have hM : HasDerivAt M (B * (f x / w x)) x := (hF.const_mul B).const_add g
    have hpow : (1 + x) ^ (k - 1) = 1 / w x := by
      rw [show k - 1 = -(1 / 2 - μ) by dsimp [k]; ring, Real.rpow_neg (hbase x hx.1.le).le]
      exact (one_div (w x)).symm
    have hE : HasDerivAt E (B / w x) x := by
      have h := ((((hasDerivAt_id x).const_add 1).rpow_const (p := k)
        (Or.inl (hbase x hx.1.le).ne')).const_mul (B / k))
      change HasDerivAt E (B / k * (1 * k * (1 + x) ^ (k - 1))) x at h
      rwa [one_mul, hpow, ← mul_assoc, div_mul_cancel₀ _ hk.ne', mul_one_div] at h
    have hprod :
        HasDerivAt ψ (B * (f x / w x) * Real.exp (-E x) +
          M x * (Real.exp (-E x) * -(B / w x))) x :=
      hM.mul hE.neg.exp
    have hfactor : B * (f x / w x) * Real.exp (-E x) +
        M x * (Real.exp (-E x) * -(B / w x)) =
        (B * (f x / w x) - M x * (B / w x)) * Real.exp (-E x) := by ring
    rwa [hfactor] at hprod
  have hanti : AntitoneOn ψ (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcontψ
    · exact fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x hx).deriv]
      have hxt : x ∈ Icc 0 t := interior_subset hx
      have hcoef := div_nonneg hB.le (hw x hxt.1).le
      apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
      apply sub_nonpos.mpr
      calc
        B * (f x / w x) = f x * (B / w x) := by ring
        _ ≤ M x * (B / w x) := mul_le_mul_of_nonneg_right (hle x hxt) hcoef
  have hψ0 : ψ 0 ≤ g := by
    have hE0 : 0 ≤ E 0 := by
      exact mul_nonneg (div_nonneg hB.le hk.le) (Real.rpow_nonneg (hbase 0 le_rfl).le _)
    have hexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hE0)
    simpa [ψ, M, F] using mul_le_mul_of_nonneg_left hexp hg
  have hψt : ψ t ≤ g := (hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht).trans hψ0
  calc
    f t ≤ M t := hle t ⟨ht, le_rfl⟩
    _ = ψ t * Real.exp (E t) := by
      dsimp [ψ]
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ g * Real.exp (E t) := mul_le_mul_of_nonneg_right hψt (Real.exp_pos _).le
    _ = _ := mul_comm _ _
