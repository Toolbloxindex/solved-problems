import OMAStatements.S_mo_463338

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_463338.main := by
  intro n d hnd v
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Fintype.linearCombination ℝ v
  have hproper : LinearMap.range f ≠ ⊤ := by
    intro heq
    have hdim := LinearMap.finrank_le_finrank_of_surjective (LinearMap.range_eq_top.mp heq)
    simp only [Module.finrank_fin_fun] at hdim
    exact (Nat.not_le_of_lt hnd) hdim
  let s : Set (Fin d → ℝ) := {x | ‖x‖ ≤ 1 ∧
    ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i}
  change interior s = ∅ ∧ volume s = 0
  have hsub : s ⊆ (LinearMap.range f : Set (Fin d → ℝ)) := by
    rintro x ⟨_, c, _, hx⟩
    refine ⟨c, ?_⟩
    simpa only [f, Fintype.linearCombination_apply] using hx.symm
  have hzero : volume s = 0 :=
    measure_mono_null hsub (Measure.addHaar_submodule volume _ hproper)
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr ?_, hzero⟩
  intro x hx
  have hpos : 0 < volume (interior s) :=
    isOpen_interior.measure_pos volume ⟨x, hx⟩
  exact (ne_of_gt hpos) (measure_mono_null interior_subset hzero)
