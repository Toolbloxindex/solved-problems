import OMAStatements.S_mo_401631

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_401631.main := by
  intro v
  have h_zero : v 0 = 1 := by
    norm_num [v]
  have h_eq : (fun _ : ℝ => (1 / 2 : ℝ)) =ᶠ[𝓝[>] (0 : ℝ)] v := by
    filter_upwards [Ioo_mem_nhdsGT (b := (0 : ℝ)) Real.pi_pos] with x hx
    have h_sin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    norm_num [v, if_pos h_sin]
  have h_right : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) :=
    tendsto_const_nhds.congr' h_eq
  refine ⟨Real.lipschitzWith_sin, Real.abs_sin_le_one, h_zero, h_right, ?_⟩
  intro h_cont
  have h_right_one : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    rw [← h_zero]
    exact h_cont.tendsto.mono_left nhdsWithin_le_nhds
  have h_conflict := tendsto_nhds_unique h_right h_right_one
  norm_num at h_conflict
