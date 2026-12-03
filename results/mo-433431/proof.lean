import OMAStatements.S_mo_433431

-- Problem: Künneth theorem in a simple context
-- Upstream: formal-conjectures statements/mo-433431.lean:0 (declaration OMA.S_mo_433431.main)
-- Credit: @Toolbloxindex (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    change 2 * a = 2 * b at hab
    omega
  · intro x
    exact ZMod.intCast_zmod_eq_zero_iff_dvd x 2
  · intro h
    have collision : (2 : ZMod 2) * 0 = 2 * 1 := by decide
    exact zero_ne_one (h collision)
