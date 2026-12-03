import OMAStatements.S_mo_383213

open OMA.S_mo_383213

private lemma finite_normalizer_iff {M : Type*} [Group M]
    (K : Subgroup M) [Finite K] (g : M) :
    g ∈ Subgroup.normalizer (K : Set M) ↔
      ∀ h : K, g * (h : M) * g⁻¹ ∈ K := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro hg h
    exact (hg h).mp h.property
  · intro hg
    let f : K → K := fun h => ⟨g * (h : M) * g⁻¹, hg h⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      have he : g * (a : M) * g⁻¹ = g * (b : M) * g⁻¹ := congrArg Subtype.val hab
      exact mul_left_cancel (mul_right_cancel he)
    intro x
    constructor
    · intro hx
      exact hg ⟨x, hx⟩
    · intro hx
      obtain ⟨y, hy⟩ := Finite.surjective_of_injective hf ⟨_, hx⟩
      have he : g * (y : M) * g⁻¹ = g * x * g⁻¹ := congrArg Subtype.val hy
      exact (mul_left_cancel (mul_right_cancel he)) ▸ y.property

private abbrev RationalGL (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℚ

private lemma algebraic_finite_normalizer {n : ℕ} (K : Subgroup (RationalGL n)) [Finite K] :
    IsAlgebraicOverQ (Subgroup.normalizer (K : Set (RationalGL n))) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  -- The entries of gh - kg are polynomials in the entries of g.
  let entry (h k : K) (ij : Fin n × Fin n) : MvPolynomial (Fin n × Fin n) ℚ :=
    (∑ l : Fin n, MvPolynomial.X (ij.1, l) *
      MvPolynomial.C ((↑(h : RationalGL n) : Matrix (Fin n) (Fin n) ℚ) l ij.2)) -
    (∑ l : Fin n, MvPolynomial.C ((↑(k : RationalGL n) : Matrix (Fin n) (Fin n) ℚ) ij.1 l) *
      MvPolynomial.X (l, ij.2))
  -- A factor vanishes exactly when gh = kg for its corresponding k.
  let p (h : K) := ∏ k : K, ∑ ij : Fin n × Fin n, entry h k ij ^ 2
  refine ⟨Set.range p, fun g => ?_⟩
  let v (ij : Fin n × Fin n) := (g : Matrix (Fin n) (Fin n) ℚ) ij.1 ij.2
  change _ ↔ ∀ q ∈ Set.range p, MvPolynomial.eval v q = 0
  have heval (h k : K) (ij : Fin n × Fin n) :
      MvPolynomial.eval v (entry h k ij) =
        (↑(g * (h : RationalGL n)) : Matrix (Fin n) (Fin n) ℚ) ij.1 ij.2 -
        (↑((k : RationalGL n) * g) : Matrix (Fin n) (Fin n) ℚ) ij.1 ij.2 := by
    simp only [entry, map_sub, map_sum, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C, v, Units.val_mul, Matrix.mul_apply]
  have hsum (h k : K) :
      (∑ ij : Fin n × Fin n, (MvPolynomial.eval v (entry h k ij)) ^ 2) = 0 ↔
        g * (h : RationalGL n) = (k : RationalGL n) * g := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    constructor
    · intro hz
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      have hij := hz (i, j) (Finset.mem_univ _)
      rw [heval] at hij
      apply sub_eq_zero.mp
      simpa only [pow_two, mul_eq_zero, or_self] using hij
    · intro heq ij _
      simp [heval, heq]
  have hp (h : K) :
      MvPolynomial.eval v (p h) = 0 ↔
        ∃ k : K, g * (h : RationalGL n) = (k : RationalGL n) * g := by
    simp only [p, map_prod, map_sum, map_pow, Finset.prod_eq_zero_iff, Finset.mem_univ,
      true_and, hsum]
  rw [finite_normalizer_iff]
  constructor
  · intro hg q hq
    rcases hq with ⟨h, rfl⟩
    apply (hp h).mpr
    exact ⟨⟨_, hg h⟩, mul_inv_eq_iff_eq_mul.mp rfl⟩
  · intro hg h
    obtain ⟨k, hk⟩ := (hp h).mp (hg _ ⟨h, rfl⟩)
    rw [mul_inv_eq_iff_eq_mul.mpr hk]
    exact k.property

private lemma algebraic_inf {n : ℕ} {G N : Subgroup (RationalGL n)}
    (hG : IsAlgebraicOverQ G) (hN : IsAlgebraicOverQ N) : IsAlgebraicOverQ (G ⊓ N) := by
  obtain ⟨S, hS⟩ := hG
  obtain ⟨T, hT⟩ := hN
  refine ⟨S ∪ T, fun g => ?_⟩
  rw [Subgroup.mem_inf, hS, hT]
  constructor
  · rintro ⟨h₁, h₂⟩ p (hp | hp)
    · exact h₁ p hp
    · exact h₂ p hp
  · intro h
    exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩

theorem OMA.solution : type_of% @OMA.S_mo_383213.main := by
  intro Γ _ hΓ H hH
  obtain ⟨n, G, hG, ι, hι, hιG, hcomm⟩ := hΓ
  let K := H.map ι
  let N := Subgroup.normalizer (K : Set (RationalGL n))
  let L := Subgroup.normalizer (H : Set Γ)
  have : Finite K := Finite.of_surjective
    (fun h : H => (⟨ι h, Subgroup.mem_map.mpr ⟨h, h.property, rfl⟩⟩ : K)) (by
      intro k
      obtain ⟨x, hx, he⟩ := Subgroup.mem_map.mp k.property
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩)
  have hmem (x : Γ) : ι x ∈ K ↔ x ∈ H := hι.mem_set_image
  have hL : L = N.comap ι := by
    ext x
    change x ∈ Subgroup.normalizer (H : Set Γ) ↔ ι x ∈ Subgroup.normalizer (K : Set (RationalGL n))
    rw [finite_normalizer_iff, finite_normalizer_iff]
    constructor
    · intro hx k
      obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp k.property
      rw [← he, ← map_inv, ← map_mul, ← map_mul]
      exact (hmem _).mpr (hx ⟨y, hy⟩)
    · intro hx y
      apply (hmem _).mp
      simpa only [map_mul, map_inv] using hx ⟨ι y, (hmem _).mpr y.property⟩
  let j : L →* RationalGL n := ι.comp L.subtype
  have hj : j.range = ι.range ⊓ N := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, hL, Subgroup.map_comap_eq]
  refine ⟨n, G ⊓ N, algebraic_inf hG (algebraic_finite_normalizer K), j,
    hι.comp Subtype.val_injective, ?_, ?_⟩
  · rw [hj]
    exact inf_le_inf_right N hιG
  · rw [hj, show (G ⊓ N) ⊓ intPoints n = (G ⊓ intPoints n) ⊓ N by ac_rfl]
    exact ⟨Subgroup.relIndex_inter_ne_zero hcomm.1 N, Subgroup.relIndex_inter_ne_zero hcomm.2 N⟩
