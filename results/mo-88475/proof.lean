import OMAStatements.S_mo_88475

theorem OMA.solution : type_of% @OMA.S_mo_88475.main := by
  intro x hx hx0 T hT
  let f : ℝ → ℝ := fun t => ‖x t‖
  have hf : Continuous f := hx.norm
  have hf0 : f 0 = 0 := by simp [f, hx0]
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  obtain ⟨m, hm, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (⟨0, h0⟩ : (Set.Icc 0 T).Nonempty) hf.continuousOn
  refine ⟨f m, ⟨m, hm, rfl⟩, ?_, ?_⟩
  · intro r
    constructor
    · intro hr
      exact hr m hm
    · intro hr t ht
      exact (hmax ht).trans hr
  · intro R hR
    constructor
    · intro hRm
      let S : Set ℝ := Set.Icc 0 T ∩ f ⁻¹' Set.Ici R
      have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage hf)
      obtain ⟨τ, hτ, hfirst⟩ :=
        hS.exists_isMinOn (⟨m, hm, hRm⟩ : S.Nonempty) continuous_id.continuousOn
      have hτI : τ ∈ Set.Icc 0 T := hτ.1
      have hRτ : R ≤ f τ := hτ.2
      have hbefore (s : ℝ) (hs : 0 ≤ s) (hsτ : s < τ) : f s < R := by
        by_contra! hRs
        have hsS : s ∈ S := ⟨⟨hs, hsτ.le.trans hτI.2⟩, hRs⟩
        have hτs : τ ≤ s := hfirst hsS
        exact (not_le_of_gt hsτ) hτs
      refine ⟨τ, hτI, ?_, hbefore⟩
      have hRmem : R ∈ Set.Icc (f 0) (f τ) := ⟨by simpa only [hf0] using hR.le, hRτ⟩
      obtain ⟨s, hs, hsR⟩ :=
        intermediate_value_Icc hτI.1 hf.continuousOn hRmem
      have hsS : s ∈ S := ⟨⟨hs.1, hs.2.trans hτI.2⟩, hsR.ge⟩
      have hτs : τ ≤ s := hfirst hsS
      change f τ = R
      rwa [← le_antisymm hs.2 hτs]
    · rintro ⟨τ, hτ, hτR, _⟩
      change f τ = R at hτR
      rw [← hτR]
      exact hmax hτ
