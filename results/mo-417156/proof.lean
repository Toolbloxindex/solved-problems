import OMAStatements.S_mo_417156

theorem OMA.solution : type_of% @OMA.S_mo_417156.main := by
  intro x y t dx dy hx hy hpos
  dsimp only
  have hsum : HasDerivAt (fun s => (x s)^2 + (y s)^2)
      (2 * x t * dx + 2 * y t * dy) t := by
    simpa [Pi.pow_def, Pi.add_def] using! (hx.pow 2).add (hy.pow 2)
  have hradius := hsum.sqrt hpos.ne'
  have hradius_ne : Real.sqrt ((x t)^2 + (y t)^2) ≠ 0 :=
    (Real.sqrt_pos.2 hpos).ne'
  refine ⟨hx.div hradius hradius_ne, hy.div hradius hradius_ne, ?_⟩
  rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']
