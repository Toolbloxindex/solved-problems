import OMAStatements.S_mo_485601

theorem OMA.solution : type_of% @OMA.S_mo_485601.main := by
  intro V _ _ _ d hdd
  let δ := d.adjoint
  let L := d.comp δ + δ.comp d
  change d.comp L = L.comp d ∧
    (∀ z, d z = 0 → L z = d (δ z)) ∧
    (∀ z, d z = 0 → ∃! h, L h = 0 ∧ ∃ y, z = h + d y)
  have apply_L (x : V) : L x = d (δ x) + δ (d x) := rfl
  have square_zero (x : V) : d (d x) = 0 := LinearMap.congr_fun hdd x
  have adjoint_right (x y : V) : inner ℝ (d x) y = inner ℝ x (δ y) :=
    (LinearMap.adjoint_inner_right d x y).symm
  have adjoint_left (x y : V) : inner ℝ (δ x) y = inner ℝ x (d y) :=
    LinearMap.adjoint_inner_left d y x
  have harmonic (x : V) : L x = 0 ↔ d x = 0 ∧ δ x = 0 := by
    constructor
    · intro hx
      have energy : ‖δ x‖ ^ 2 + ‖d x‖ ^ 2 = 0 := by
        calc
          _ = inner ℝ (L x) x := by
            rw [apply_L, inner_add_left, adjoint_right (δ x) x, adjoint_left (d x) x,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
          _ = 0 := by rw [hx, inner_zero_left]
      obtain ⟨hδ, hd⟩ :=
        (add_eq_zero_iff_of_nonneg (sq_nonneg ‖δ x‖) (sq_nonneg ‖d x‖)).mp energy
      constructor
      · exact (inner_self_eq_zero (𝕜 := ℝ)).mp ((real_inner_self_eq_norm_sq _).trans hd)
      · exact (inner_self_eq_zero (𝕜 := ℝ)).mp ((real_inner_self_eq_norm_sq _).trans hδ)
    · rintro ⟨hd, hδ⟩
      simp only [apply_L, hd, hδ, map_zero, add_zero]
  have orthogonal_iff (x : V) : x ∈ d.range.orthogonal ↔ δ x = 0 := by
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hx
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [← adjoint_right]
      exact hx (d (δ x)) ⟨δ x, rfl⟩
    · rintro hx _ ⟨y, rfl⟩
      rw [adjoint_right, hx, inner_zero_right]
  refine ⟨?_, ?_, ?_⟩
  · ext x
    change d (L x) = L (d x)
    simp only [apply_L, map_add, square_zero, map_zero, zero_add, add_zero]
  · intro z hz
    simp only [apply_L, hz, map_zero, add_zero]
  · intro z hz
    have complement := d.range.isCompl_orthogonal
    have hz_mem : z ∈ d.range ⊔ d.range.orthogonal := by
      rw [complement.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨_, ⟨y, rfl⟩, h, hh, hsum⟩ := Submodule.mem_sup.mp hz_mem
    have hz_eq : z = h + d y := hsum.symm.trans (add_comm _ _)
    have dh : d h = 0 := by
      have hsum_d := congrArg d hsum
      simpa only [map_add, square_zero, zero_add, hz] using hsum_d
    refine ⟨h, ⟨(harmonic h).mpr ⟨dh, (orthogonal_iff h).mp hh⟩, y, hz_eq⟩, ?_⟩
    rintro h' ⟨hL', y', hy'⟩
    have hh' : h' ∈ d.range.orthogonal :=
      (orthogonal_iff h').mpr ((harmonic h').mp hL').2
    have hdiff : h' - h = d (y - y') := by
      calc
        h' - h = (h' + d y') - (h + d y) + (d y - d y') := by abel
        _ = d y - d y' := by rw [← hy', ← hz_eq, sub_self, zero_add]
        _ = d (y - y') := (map_sub d _ _).symm
    have hmem : h' - h ∈ d.range ⊓ d.range.orthogonal :=
      Submodule.mem_inf.mpr ⟨⟨y - y', hdiff.symm⟩, d.range.orthogonal.sub_mem hh' hh⟩
    rw [complement.inf_eq_bot] at hmem
    exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hmem)
