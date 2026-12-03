import OMAStatements.S_mo_249652

open MeasureTheory Set OMA.S_mo_249652

lemma mo249652_mapWeakDerivative {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (P : E →L[ℝ] F) {I : TopologicalSpace.Opens ℝ}
    [IsFiniteMeasure (volume.restrict (I : Set ℝ))]
    {u v : ℝ → E} (h : HasL2WeakDerivativeOn I u v) :
    HasL2WeakDerivativeOn I (fun t => P (u t)) (fun t => P (v t)) := by
  obtain ⟨hu, hv, hweak⟩ := h
  refine ⟨P.comp_memLp' hu, P.comp_memLp' hv, ?_⟩
  have int_smul {w : ℝ → E}
      (hw : MemLp w 2 (volume.restrict (I : Set ℝ))) {ψ : ℝ → ℝ}
      (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
      Integrable (fun t => ψ t • w t) (volume.restrict (I : Set ℝ)) := by
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hψ
    exact (hw.integrable (by norm_num)).bdd_smul C
      hψ.aestronglyMeasurable (ae_of_all _ hC)
  intro φ
  have hleft := int_smul hu (φ.contDiff.continuous_deriv (by simp))
    φ.hasCompactSupport.deriv
  have hright := int_smul hv φ.continuous φ.hasCompactSupport
  calc
    (∫ t in (I : Set ℝ), deriv (⇑φ) t • P (u t) ∂volume) =
        P (∫ t in (I : Set ℝ), deriv (⇑φ) t • u t ∂volume) := by
          simpa only [map_smul] using P.integral_comp_comm hleft
    _ = P (-(∫ t in (I : Set ℝ), φ t • v t ∂volume)) :=
      congrArg (fun x => P x) (hweak φ)
    _ = -(∫ t in (I : Set ℝ), φ t • P (v t) ∂volume) := by
      rw [map_neg]
      congr 1
      simpa only [map_smul] using (P.integral_comp_comm hright).symm

theorem OMA.solution : type_of% @OMA.S_mo_249652.main := by
  intro a b hab I strip g dg hg f fg dfg h
  haveI : IsFiniteMeasure (volume.restrict (I : Set ℝ)) := by
    change IsFiniteMeasure (volume.restrict (Ioo a b))
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  let P : SpaceH2Coordinates →L[ℝ] SpaceL2 :=
    (ContinuousLinearMap.snd ℝ SpaceL2 SpaceL2).comp
      (ContinuousLinearMap.snd ℝ SpaceL2 (SpaceL2 × SpaceL2))
  refine ⟨fun t => spatialLaplacian (dfg t), ?_, Filter.EventuallyEq.rfl⟩
  exact mo249652_mapWeakDerivative P h.2.1
