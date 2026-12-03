import OMAStatements.S_mo_252607

open MeasureTheory
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_252607.main := by
  intro Ω _ μ _ d X t B h
  let A (i : Fin d) : Set Ω := {ω | t ≤ |X i ω|}
  have hUnion : {ω | ∃ i, t ≤ |X i ω|} = ⋃ i, A i := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, A]
  rw [hUnion]
  calc
    μ.real (⋃ i, A i) ≤ ∑ i, μ.real (A i) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum (fun i _ => h i)
    _ = (d : ℝ) * B := by simp [nsmul_eq_mul]
