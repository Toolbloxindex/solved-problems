import OMAStatements.S_arxiv_2502_02989

open Filter Set OMA.S_arxiv_2502_02989
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02989.main := by
  intro n Ω d z M _ _ _ _ _ hz _ hV
  let s : ℝ := (n : ℝ) - d
  have hr : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hmul : Tendsto (fun r : ℝ => z * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_const.mul continuous_id).tendsto' 0 0
        (mul_zero z)).mono_left nhdsWithin_le_nhds
    · filter_upwards [hr] with r hr'
      exact mul_pos hz hr'
  have hscaled :
      Tendsto (fun r => z ^ s * (sausageVolume Ω (z * r) / (z * r) ^ s))
        (𝓝[>] 0) (𝓝 (z ^ s * M)) :=
    (hV.comp hmul).const_mul (z ^ s)
  have hdiff := hscaled.sub (hV.const_mul (z ^ s))
  rw [sub_self] at hdiff
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 (hdiff.congr' ?_)
  · filter_upwards [hr] with r hr'
    exact fun h => ((Real.rpow_pos_of_pos hr' s).ne' h).elim
  · filter_upwards [hr] with r hr'
    change z ^ s * (sausageVolume Ω (z * r) / (z * r) ^ s) -
        z ^ s * (sausageVolume Ω r / r ^ s) =
      (sausageVolume Ω (z * r) - z ^ s * sausageVolume Ω r) / r ^ s
    rw [Real.mul_rpow hz.le hr'.le, sub_div]
    field_simp [(Real.rpow_pos_of_pos hz s).ne', (Real.rpow_pos_of_pos hr' s).ne'] <;> ring
