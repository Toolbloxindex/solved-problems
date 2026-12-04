import OMAStatements.S_mo_81728

-- Problem: Probability of overlapping of repetitive events
-- Upstream: formal-conjectures statements/mo-81728.lean:0 (declaration OMA.S_mo_81728.main)
-- Credit: @Toolbloxindex

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_81728.main := by
  intro p hp hp2
  have hdisj : Disjoint (Set.Icc (0 : ℝ) p) (Set.Icc (1 - p) 1) := by
    rw [Set.disjoint_left]
    intro x hx hy
    linarith [hx.2, hy.1]
  rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
    sub_zero, show (1 : ℝ) - (1 - p) = p by ring, ← ENNReal.ofReal_add hp hp, two_mul]
