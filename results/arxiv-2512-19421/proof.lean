import OMAStatements.S_arxiv_2512_19421

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_19421.main := by
  intro c₁ c₂ α β q hc₁ hc₁β hβα hαc₂
  rcases hβα.eq_or_lt with heq | hβα'
  · subst β
    simp
  have derivative (x : ℝ) (hx : β ≤ x) :
      HasDerivAt (fun t : ℝ => t ^ q) (q * x ^ (q - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl (hc₁.trans_le (hc₁β.trans hx)).ne')
  obtain ⟨x, ⟨hβx, hxα⟩, hslope⟩ :=
    exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ q) (fun t => q * t ^ (q - 1)) hβα'
      (fun t ht => (derivative t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => derivative t ht.1.le)
  have hc₁x := hc₁β.trans hβx.le
  have hxc₂ := hxα.le.trans hαc₂
  have hx : 0 < x := hc₁.trans_le hc₁x
  have hc₂ : 0 < c₂ := hx.trans_le hxc₂
  have hdiff : q * x ^ (q - 1) * (α - β) = α ^ q - β ^ q :=
    (eq_div_iff (sub_ne_zero.mpr hβα'.ne')).mp hslope
  have bounds {l u : ℝ} (hq : 0 ≤ q) (hl : l ≤ x ^ (q - 1)) (hu : x ^ (q - 1) ≤ u) :
      q * l * (α - β) ≤ α ^ q - β ^ q ∧ α ^ q - β ^ q ≤ q * u * (α - β) := by
    rw [← hdiff]
    exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hq) (sub_nonneg.mpr hβα),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hq) (sub_nonneg.mpr hβα)⟩
  constructor
  · intro hq
    have hq₀ : 0 ≤ q := zero_le_one.trans hq
    have hpower : x ^ (q - 1) = x ^ q / x := by
      rw [Real.rpow_sub hx, Real.rpow_one]
    apply bounds hq₀
    · rw [hpower]
      exact div_le_div₀ (Real.rpow_nonneg hx.le _) (Real.rpow_le_rpow hc₁.le hc₁x hq₀) hx hxc₂
    · rw [hpower]
      exact div_le_div₀ (Real.rpow_nonneg hc₂.le _) (Real.rpow_le_rpow hx.le hxc₂ hq₀) hc₁ hc₁x
  · intro hq hq₁
    have hp : 0 ≤ 2 - q := by linarith
    have hpower : x ^ (q - 1) = x / x ^ (2 - q) := by
      rw [show q - 1 = 1 - (2 - q) by ring, Real.rpow_sub hx, Real.rpow_one]
    apply bounds hq.le
    · rw [hpower]
      exact div_le_div₀ hx.le hc₁x (Real.rpow_pos_of_pos hx _)
        (Real.rpow_le_rpow hx.le hxc₂ hp)
    · rw [hpower]
      exact div_le_div₀ hc₂.le hxc₂ (Real.rpow_pos_of_pos hc₁ _)
        (Real.rpow_le_rpow hc₁.le hc₁x hp)
