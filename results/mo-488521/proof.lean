import OMAStatements.S_mo_488521

open AlgebraicGeometry CategoryTheory
open OMA.S_mo_488521

lemma mo488521_mem_basicOpen (U : Scheme) (t : Γ(U, ⊤)) (u : U) :
    u ∈ U.basicOpen t ↔ U.Γevaluation u t ≠ 0 :=
  (Scheme.evaluation_ne_zero_iff_mem_basicOpen U u (by trivial) t).symm

lemma mo488521_basicOpen_clopen (U : Scheme) (t : Γ(U, ⊤)) (ht : t ^ 2 = t) :
    IsClopen (U.basicOpen t : Set U) := by
  have hcompl : (U.basicOpen t : Set U)ᶜ = (U.basicOpen (1 - t) : Set U) := by
    ext u
    change (u ∉ U.basicOpen t) ↔ u ∈ U.basicOpen (1 - t)
    rw [mo488521_mem_basicOpen, mo488521_mem_basicOpen]
    have hu : (U.Γevaluation u t) ^ 2 = U.Γevaluation u t := by
      rw [← map_pow, ht]
    rcases eq_zero_or_one_of_sq_eq_self hu with h | h <;> simp [map_sub, h]
  refine ⟨?_, (U.basicOpen t).isOpen⟩
  rw [← isOpen_compl_iff, hcompl]
  exact (U.basicOpen (1 - t)).isOpen

lemma mo488521_point_closed (a : ℂ) : IsClosed ({point a} : Set line) := by
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal (point a)).mpr
  change (RingHom.ker (Polynomial.evalRingHom a)).IsMaximal
  apply RingHom.ker_isMaximal_of_surjective
  intro b
  exact ⟨Polynomial.C b, by simp⟩

lemma mo488521_points_distinct : point 0 ≠ point 1 := by
  intro h
  have hX : Polynomial.X ∈ (point 0).asIdeal := by
    change Polynomial.evalRingHom 0 Polynomial.X = 0
    simp
  rw [h] at hX
  change Polynomial.evalRingHom 1 Polynomial.X = 0 at hX
  simp at hX

theorem OMA.solution : type_of% @OMA.S_mo_488521.main := by
  refine ⟨inferInstance, mo488521_points_distinct, mo488521_point_closed 0,
    mo488521_point_closed 1, by simp, by simp, ?_⟩
  rintro ⟨U, p, _hetale, hconnected, u₀, u₁, _h₀, _h₁, t, ht, ht₀, ht₁⟩
  letI : ConnectedSpace U := hconnected
  have hnonempty : (U.basicOpen t : Set U).Nonempty :=
    ⟨u₁, (mo488521_mem_basicOpen U t u₁).mpr (by simp [ht₁])⟩
  have hfull := (mo488521_basicOpen_clopen U t ht).eq_univ hnonempty
  have hu₀ : u₀ ∈ (U.basicOpen t : Set U) := by
    rw [hfull]
    exact Set.mem_univ _
  exact (mo488521_mem_basicOpen U t u₀).mp hu₀ ht₀
