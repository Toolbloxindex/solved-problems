import OMAStatements.S_mo_63949

open Filter Topology

lemma mo63949_deriv_distance {p x : ℝ} (h : p < x) :
    deriv (fun z : ℝ => |z - p|) x = 1 := by
  have hlocal : (fun z : ℝ => |z - p|) =ᶠ[𝓝 x] (fun z => z - p) := by
    filter_upwards [Ioi_mem_nhds h] with z hz
    exact abs_of_pos (sub_pos.mpr hz)
  exact (((hasDerivAt_id x).sub_const p).congr_of_eventuallyEq hlocal).deriv

theorem OMA.solution : type_of% @OMA.S_mo_63949.main := by
  intro p x h
  refine ⟨mo63949_deriv_distance h, ?_⟩
  have hlocal :
      deriv (fun z : ℝ => |z - p|) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds h] with z hz
    exact mo63949_deriv_distance hz
  exact hlocal.deriv_eq.trans (deriv_const x (1 : ℝ))
