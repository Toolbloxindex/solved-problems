import OMAStatements.S_mo_332122

-- Problem: Gagliardo-Nirenberg inequality for periodic functions?
-- Upstream: formal-conjectures statements/mo-332122.lean:0 (declaration OMA.S_mo_332122.main)
-- Credit: @Toolbloxindex

theorem OMA.solution : type_of% @OMA.S_mo_332122.main := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [show (x + 1) - (y + 1) - 1 = x - y - 1 by ring]
  · intro x y _ hx hy _
    have h : x - y - 1 ≤ 0 := by linarith
    rw [max_eq_right h]
    norm_num
  · norm_num
