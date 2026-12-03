import OMAStatements.S_mo_336907

open MeasureTheory

private theorem mo336907_threshold {l tr n : ℝ} (hl : 0 < l)
    (hn : 0 < n) (htrace : 4 * tr ≤ n * l) :
    Real.sqrt l / 4 ≤ Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) := by
  have hratio : tr / n ≤ l / 4 := by
    apply (div_le_iff₀ hn).2
    nlinarith only [htrace]
  have hsquare : l / 4 = (Real.sqrt l / 2) ^ 2 := by
    nlinarith only [Real.sq_sqrt hl.le]
  have hsqrt : Real.sqrt (tr / n) ≤ Real.sqrt l / 2 := by
    calc
      Real.sqrt (tr / n) ≤ Real.sqrt (l / 4) := Real.sqrt_le_sqrt hratio
      _ = Real.sqrt l / 2 := by rw [hsquare, Real.sqrt_sq (by positivity)]
  linarith only [hsqrt]

theorem OMA.solution : type_of% @OMA.S_mo_336907.main := by
  intro Ω _ μ s l tr n p hl _ hn htrace hprob
  have hthreshold := mo336907_threshold hl hn htrace
  have hpoint : ∀ ω, Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) ≤ s ω →
      l / 16 ≤ (s ω) ^ 2 := by
    intro ω hω
    have hquarter : Real.sqrt l / 4 ≤ s ω := hthreshold.trans hω
    have hnonneg : 0 ≤ Real.sqrt l / 4 := by positivity
    calc
      l / 16 = (Real.sqrt l / 4) ^ 2 := by nlinarith only [Real.sq_sqrt hl.le]
      _ ≤ (s ω) ^ 2 := (sq_le_sq₀ hnonneg (hnonneg.trans hquarter)).2 hquarter
  refine ⟨hpoint, (measure_mono ?_).trans hprob⟩
  intro ω hω
  change (s ω) ^ 2 < l / 16 at hω
  change s ω ≤ Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n)
  exact (lt_of_not_ge fun h => hω.not_ge (hpoint ω h)).le
