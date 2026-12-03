import OMAStatements.S_mo_438833

-- Problem: What is the computational complexity of Arnoldi algorithm for diagonalization?
-- Upstream: formal-conjectures statements/mo-438833.lean:0 (declaration OMA.S_mo_438833.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_438833.main := by
  intro N k
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring
