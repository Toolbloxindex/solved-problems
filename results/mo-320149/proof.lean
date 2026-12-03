-- sprint: S93
-- model: gpt-6.2-sol
import OMAStatements.S_mo_320149

/-!
Noether normalization and going down connect every point to a principal open.
On that open a finite extension has a monogenic model with a common conductor.
Label the points reachable from the first point. If both labels occur, each
affine line in the normalization splits its specialized polynomial into the
two labels. Interpolating the coefficients gives a nontrivial factorization
of the monogenic minimal polynomial. The quotient gluing argument then
handles the irreducible components of a connected algebra.
-/

open OMA.S_mo_320149

universe u v

private theorem mo320149_domain_idempotents (R : Type u) [CommRing R] [IsDomain R] :
    HasExactlyTwoIdempotents R := by
  refine ⟨zero_ne_one, fun e he ↦ ?_⟩
  have hh : e * (e - 1) = 0 := by
    rw [mul_sub, mul_one, he.eq, sub_self]
  rcases mul_eq_zero.mp hh with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

private theorem mo320149_polynomial_dimension : ringKrullDim (Polynomial ℂ) = 1 := by
  apply le_antisymm
  · exact Ring.krullDimLE_iff.mp inferInstance
  · let r : Polynomial ℂ →+* ℂ := (Polynomial.aeval (0 : ℂ)).toRingHom
    let P : PrimeSpectrum (Polynomial ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
    let Q : PrimeSpectrum (Polynomial ℂ) := ⟨RingHom.ker r, RingHom.ker_isPrime r⟩
    have hPQ : P < Q := by
      refine lt_of_le_of_ne (show P.asIdeal ≤ Q.asIdeal from bot_le) ?_
      intro h
      have hX : Polynomial.X ∈ Q.asIdeal := by
        change r Polynomial.X = 0
        simp [r]
      have hX0 : Polynomial.X ∈ P.asIdeal := h ▸ hX
      exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX0)
    change 1 ≤ Order.krullDim (PrimeSpectrum (Polynomial ℂ))
    exact Order.one_le_krullDim_iff.mpr ⟨P, Q, hPQ⟩

private theorem mo320149_same (A : Type u) [CommRing A] [Algebra ℂ A]
    (f : A →ₐ[ℂ] ℂ) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra ℂ C),
      Algebra.FiniteType ℂ C ∧ HasExactlyTwoIdempotents C ∧ ringKrullDim C = 1 ∧
        ∃ (c : A →ₐ[ℂ] C) (h : C →ₐ[ℂ] ℂ), h.comp c = f := by
  let C := ULift.{u} (Polynomial ℂ)
  let e : C ≃ₐ[ℂ] Polynomial ℂ := ULift.algEquiv
  have hC : HasExactlyTwoIdempotents C := by
    refine ⟨fun h ↦ (zero_ne_one : (0 : Polynomial ℂ) ≠ 1) (by simpa using congrArg e h), ?_⟩
    intro x hx
    have hex : IsIdempotentElem (e x) := by
      unfold IsIdempotentElem at hx ⊢
      rw [← map_mul, hx]
    rcases (mo320149_domain_idempotents (Polynomial ℂ)).2 _ hex with h | h
    · left
      exact e.injective (by simpa using h)
    · right
      exact e.injective (by simpa using h)
  let c : A →ₐ[ℂ] C := e.symm.toAlgHom.comp (Polynomial.CAlgHom.comp f)
  let h : C →ₐ[ℂ] ℂ := (Polynomial.aeval (0 : ℂ)).comp e.toAlgHom
  refine ⟨C, inferInstance, inferInstance, Algebra.FiniteType.equiv inferInstance e.symm,
    hC, e.toRingEquiv.ringKrullDim.trans mo320149_polynomial_dimension,
    c, h, ?_⟩
  ext x
  simp [h, c]

private theorem mo320149_quotient_idempotents (A : Type u) [CommRing A] [Algebra ℂ A]
    (I J : Ideal A) (h : A →ₐ[ℂ] ℂ)
    (hI : I ≤ RingHom.ker h.toRingHom) (hJ : J ≤ RingHom.ker h.toRingHom)
    (hIc : HasExactlyTwoIdempotents (A ⧸ I)) (hJc : HasExactlyTwoIdempotents (A ⧸ J)) :
    HasExactlyTwoIdempotents (A ⧸ (I ⊓ J)) := by
  let π : A →+* A ⧸ (I ⊓ J) := Ideal.Quotient.mk _
  let fI : A ⧸ (I ⊓ J) →+* A ⧸ I := Ideal.Quotient.factor inf_le_left
  let fJ : A ⧸ (I ⊓ J) →+* A ⧸ J := Ideal.Quotient.factor inf_le_right
  refine ⟨fun h01 ↦ hIc.1 (by simpa using congrArg fI h01), ?_⟩
  intro e he
  have heI : IsIdempotentElem (fI e) := by
    unfold IsIdempotentElem at he ⊢
    rw [← map_mul, he]
  have heJ : IsIdempotentElem (fJ e) := by
    unfold IsIdempotentElem at he ⊢
    rw [← map_mul, he]
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective e
  have h0 {K : Ideal A} (hK : K ≤ RingHom.ker h.toRingHom)
      (ha : Ideal.Quotient.mk K a = 0) : h a = 0 :=
    RingHom.mem_ker.mp (hK (Ideal.Quotient.eq_zero_iff_mem.mp ha))
  have h1 {K : Ideal A} (hK : K ≤ RingHom.ker h.toRingHom)
      (ha : Ideal.Quotient.mk K a = 1) : h a = 1 := by
    have hz : Ideal.Quotient.mk K (a - 1) = 0 := by simp [ha]
    have hs := RingHom.mem_ker.mp (hK (Ideal.Quotient.eq_zero_iff_mem.mp hz))
    change h (a - 1) = 0 at hs
    exact sub_eq_zero.mp (by simpa only [map_sub, map_one] using hs)
  rcases hIc.2 _ heI with hi | hi <;> rcases hJc.2 _ heJ with hj | hj
  · left
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ⟨Ideal.Quotient.eq_zero_iff_mem.mp hi, Ideal.Quotient.eq_zero_iff_mem.mp hj⟩
  · exact False.elim (zero_ne_one ((h0 hI hi).symm.trans (h1 hJ hj)))
  · exact False.elim (zero_ne_one ((h0 hJ hj).symm.trans (h1 hI hi)))
  · right
    have hi0 : Ideal.Quotient.mk I (a - 1) = 0 := by
      change Ideal.Quotient.mk I a = 1 at hi
      simp [hi]
    have hj0 : Ideal.Quotient.mk J (a - 1) = 0 := by
      change Ideal.Quotient.mk J a = 1 at hj
      simp [hj]
    have hzero : Ideal.Quotient.mk (I ⊓ J) (a - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        ⟨Ideal.Quotient.eq_zero_iff_mem.mp hi0, Ideal.Quotient.eq_zero_iff_mem.mp hj0⟩
    exact sub_eq_zero.mp (by simpa only [map_sub, map_one] using hzero)

private theorem mo320149_glue_dimension {A : Type u} [CommRing A] [Algebra ℂ A]
    (I J : Ideal A) (hI : ringKrullDim (A ⧸ I) = 1) (hJ : ringKrullDim (A ⧸ J) = 1) :
    ringKrullDim (A ⧸ (I ⊓ J)) = 1 := by
  let K := I ⊓ J
  apply le_antisymm
  · change Order.krullDim (PrimeSpectrum (A ⧸ K)) ≤ 1
    unfold Order.krullDim
    refine iSup_le fun (s : LTSeries (PrimeSpectrum (A ⧸ K))) ↦ ?_
    let q (i : Fin (s.length + 1)) := PrimeSpectrum.comap (Ideal.Quotient.mk K) (s.toFun i)
    have hstart : ∀ i : Fin (s.length + 1), s.toFun 0 ≤ s.toFun i := by
      intro i
      induction i using Fin.induction with
      | zero => exact le_rfl
      | succ i ih =>
        exact ih.trans (show s.toFun i.castSucc < s.toFun i.succ from s.step i).le
    have hz : q 0 ∈ PrimeSpectrum.zeroLocus (K : Set A) := by
      apply (PrimeSpectrum.mem_zeroLocus _ _).mpr
      intro a ha
      change Ideal.Quotient.mk K a ∈ (s.toFun 0).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact Ideal.zero_mem _
    have bound (L : Ideal A) (hL : L ≤ (q 0).asIdeal)
        (hd : ringKrullDim (A ⧸ L) = 1) : (s.length : WithBot ℕ∞) ≤ 1 := by
      let F := Ideal.Quotient.mk L
      have hF : Function.Surjective F := Ideal.Quotient.mk_surjective
      have hk : RingHom.ker F = L := by
        exact Ideal.Quotient.mkₐ_ker ℂ L
      have hLi (i) : RingHom.ker F ≤ (q i).asIdeal := by
        rw [hk]
        exact hL.trans (Ideal.comap_mono (hstart i))
      let p (i : Fin (s.length + 1)) : PrimeSpectrum (A ⧸ L) :=
        ⟨Ideal.map F (q i).asIdeal,
          Ideal.map_isPrime_of_surjective hF (hLi i)⟩
      have hp (i) : Ideal.comap F (p i).asIdeal = (q i).asIdeal := by
        change Ideal.comap F (Ideal.map F (q i).asIdeal) = _
        rw [Ideal.comap_map_of_surjective F hF]
        exact sup_eq_left.mpr (hLi i)
      let t : LTSeries (PrimeSpectrum (A ⧸ L)) := ⟨s.length, p, by
        intro i
        have hstep : s.toFun i.castSucc < s.toFun i.succ := s.step i
        change (p i.castSucc).asIdeal < (p i.succ).asIdeal
        refine lt_of_le_not_ge (Ideal.map_mono (Ideal.comap_mono hstep.le)) ?_
        intro h
        have hq := Ideal.comap_mono (f := F) h
        rw [hp, hp] at hq
        have hqa := Ideal.map_mono (f := Ideal.Quotient.mk K) hq
        change Ideal.map (Ideal.Quotient.mk K)
            (Ideal.comap (Ideal.Quotient.mk K) (s.toFun i.succ).asIdeal) ≤
          Ideal.map (Ideal.Quotient.mk K)
            (Ideal.comap (Ideal.Quotient.mk K) (s.toFun i.castSucc).asIdeal) at hqa
        rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
          Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hqa
        exact hstep.not_ge hqa⟩
      rw [← hd]
      change (t.length : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum (A ⧸ L))
      exact le_iSup_of_le t le_rfl
    change q 0 ∈ PrimeSpectrum.zeroLocus ((I ⊓ J : Ideal A) : Set A) at hz
    rw [PrimeSpectrum.zeroLocus_inf] at hz
    rcases hz with h | h
    · exact bound I ((PrimeSpectrum.mem_zeroLocus _ _).mp h) hI
    · exact bound J ((PrimeSpectrum.mem_zeroLocus _ _).mp h) hJ
  · rw [← hI]
    let F : A ⧸ K →+* A ⧸ I := Ideal.Quotient.factor inf_le_left
    apply ringKrullDim_le_of_surjective F
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk K a, rfl⟩

private def mo320149_link {A : Type u} [CommRing A] [Algebra ℂ A]
    (f g : A →ₐ[ℂ] ℂ) : Prop :=
  f = g ∨ ∃ I : Ideal A, I ≤ RingHom.ker f.toRingHom ∧ I ≤ RingHom.ker g.toRingHom ∧
    HasExactlyTwoIdempotents (A ⧸ I) ∧ ringKrullDim (A ⧸ I) = 1

private theorem mo320149_link_symm {A : Type u} [CommRing A] [Algebra ℂ A]
    {f g : A →ₐ[ℂ] ℂ} (h : mo320149_link f g) : mo320149_link g f := by
  rcases h with h | ⟨I, hf, hg, hc, hd⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨I, hg, hf, hc, hd⟩

private theorem mo320149_link_trans {A : Type u} [CommRing A] [Algebra ℂ A]
    {f g h : A →ₐ[ℂ] ℂ} (hfg : mo320149_link f g) (hgh : mo320149_link g h) :
    mo320149_link f h := by
  rcases hfg with rfl | ⟨I, hf, hg, hIc, hId⟩
  · exact hgh
  rcases hgh with rfl | ⟨J, hg', hh, hJc, hJd⟩
  · exact Or.inr ⟨I, hf, hg, hIc, hId⟩
  exact Or.inr ⟨I ⊓ J, inf_le_left.trans hf, inf_le_right.trans hh,
    mo320149_quotient_idempotents A I J g hg hg' hIc hJc,
    mo320149_glue_dimension I J hId hJd⟩

private theorem mo320149_components {A : Type u} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (hc : HasExactlyTwoIdempotents A)
    (point : ∀ P : PrimeSpectrum A, ∃ x : A →ₐ[ℂ] ℂ, P.asIdeal ≤ RingHom.ker x.toRingHom)
    (domain : ∀ (I : Ideal A), I.IsPrime → ∀ f g : A →ₐ[ℂ] ℂ,
      I ≤ RingHom.ker f.toRingHom → I ≤ RingHom.ker g.toRingHom → mo320149_link f g)
    (f g : A →ₐ[ℂ] ℂ) : mo320149_link f g := by
  classical
  have hpc : PreconnectedSpace (PrimeSpectrum A) := by
    apply preconnectedSpace_iff_clopen.mpr
    intro S hS
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hS
    rcases hc.2 e he with rfl | rfl
    · left
      simp [PrimeSpectrum.basicOpen_zero]
    · right
      simp [PrimeSpectrum.basicOpen_one]
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let M := (⊥ : Ideal A).minimalPrimes
  let S : Set (Ideal A) := {I ∈ M | ∃ x : A →ₐ[ℂ] ℂ,
    I ≤ RingHom.ker x.toRingHom ∧ mo320149_link f x}
  let T : Set (Ideal A) := M \ S
  let Z (I : Ideal A) := PrimeSpectrum.zeroLocus (I : Set A)
  let U := ⋃ I ∈ S, Z I
  let V := ⋃ I ∈ T, Z I
  have hM : M.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing A ⊥
  have hU : IsClosed U := (hM.subset (fun _ h ↦ h.1)).isClosed_biUnion
    (fun I _ ↦ PrimeSpectrum.isClosed_zeroLocus (I : Set A))
  have hV : IsClosed V := (hM.subset (fun _ h ↦ h.1)).isClosed_biUnion
    (fun I _ ↦ PrimeSpectrum.isClosed_zeroLocus (I : Set A))
  have under (p : PrimeSpectrum A) : ∃ I ∈ M, I ≤ p.asIdeal :=
    Ideal.exists_minimalPrimes_le (J := p.asIdeal) bot_le
  have hz (p : PrimeSpectrum A) (I : Ideal A) : p ∈ Z I ↔ I ≤ p.asIdeal :=
    PrimeSpectrum.mem_zeroLocus p (I : Set A)
  have hcover : (Set.univ : Set (PrimeSpectrum A)) ⊆ U ∪ V := by
    intro p _
    obtain ⟨I, hI, hp⟩ := under p
    by_cases h : I ∈ S
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨I, h, (hz p I).mpr hp⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨I, ⟨hI, h⟩, (hz p I).mpr hp⟩)
  have hd : (Set.univ : Set (PrimeSpectrum A)) ∩ (U ∩ V) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨I, hI, hpI⟩ := Set.mem_iUnion₂.mp hp.2.1
    obtain ⟨J, hJ, hpJ⟩ := Set.mem_iUnion₂.mp hp.2.2
    obtain ⟨x, hx, hfx⟩ := hI.2
    obtain ⟨y, hy⟩ := point p
    have hIy := ((hz p I).mp hpI).trans hy
    have hJy := ((hz p J).mp hpJ).trans hy
    exact hJ.2 ⟨hJ.1, y, hJy, mo320149_link_trans hfx (domain I hI.1.1.1 x y hx hIy)⟩
  let pf : PrimeSpectrum A := ⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime f⟩
  let pg : PrimeSpectrum A := ⟨RingHom.ker g.toRingHom, RingHom.ker_isPrime g⟩
  obtain ⟨I, hI, hpI⟩ := under pf
  have hpU : pf ∈ U :=
    Set.mem_iUnion₂.mpr ⟨I, ⟨hI, f, hpI, Or.inl rfl⟩, (hz pf I).mpr hpI⟩
  have huniv : (Set.univ : Set (PrimeSpectrum A)) ⊆ U := by
    have hu := isPreconnected_iff_subset_of_disjoint_closed.mp
      (preconnectedSpace_iff_univ.mp hpc) U V hU hV hcover hd
    rcases hu with hu | hv
    · exact hu
    · have h : pf ∈ (Set.univ : Set (PrimeSpectrum A)) ∩ (U ∩ V) :=
        ⟨Set.mem_univ _, hpU, hv (Set.mem_univ _)⟩
      rw [hd] at h
      exact False.elim h
  obtain ⟨J, hJ, hpJ⟩ := Set.mem_iUnion₂.mp (huniv (Set.mem_univ pg))
  obtain ⟨y, hy, hfy⟩ := hJ.2
  exact mo320149_link_trans hfy (domain J hJ.1.1.1 y g hy ((hz pg J).mp hpJ))

private theorem mo320149_point_over {A : Type u} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (P : PrimeSpectrum A) :
    ∃ x : A →ₐ[ℂ] ℂ, P.asIdeal ≤ RingHom.ker x.toRingHom := by
  obtain ⟨m, hm, hPm⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
  let : m.IsMaximal := hm
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite ℂ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ m)
  let : Algebra.IsIntegral ℂ (A ⧸ m) := Algebra.IsIntegral.of_finite ℂ (A ⧸ m)
  have h : Function.Bijective (algebraMap ℂ (A ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ m)) h
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m), fun a ha ↦ ?_⟩
  apply RingHom.mem_ker.mpr
  change e.symm (Ideal.Quotient.mk m a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hPm ha), map_zero]

private theorem mo320149_idempotents_of_equiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (hS : HasExactlyTwoIdempotents S) : HasExactlyTwoIdempotents R := by
  refine ⟨fun h ↦ hS.1 (by simpa using congrArg e h), ?_⟩
  intro x hx
  have he : IsIdempotentElem (e x) := by
    unfold IsIdempotentElem at hx ⊢
    rw [← map_mul, hx]
  rcases hS.2 _ he with h | h
  · exact Or.inl (e.injective (by simpa using h))
  · exact Or.inr (e.injective (by simpa using h))

private theorem mo320149_link_pullback {A B : Type u} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (q : A →ₐ[ℂ] B) (hq : Function.Surjective q)
    (f g : B →ₐ[ℂ] ℂ) (h : mo320149_link f g) : mo320149_link (f.comp q) (g.comp q) := by
  rcases h with rfl | ⟨J, hf, hg, hc, hd⟩
  · exact Or.inl rfl
  let I := Ideal.comap q.toRingHom J
  let q' := (Ideal.Quotient.mkₐ ℂ J).comp q
  let e' := Ideal.Quotient.liftₐ I q' (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  have hinj : Function.Injective e' := by
    intro x y he
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change q (a - b) ∈ J
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_sub, sub_eq_zero]
    exact he
  have hsurj : Function.Surjective e' := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, rfl⟩ := hq b
    exact ⟨Ideal.Quotient.mk I a, rfl⟩
  let e := (AlgEquiv.ofBijective e' ⟨hinj, hsurj⟩).toRingEquiv
  exact Or.inr ⟨I, fun _ ha ↦ hf ha, fun _ ha ↦ hg ha,
    mo320149_idempotents_of_equiv e hc, e.ringKrullDim.trans hd⟩


/- The preceding assembly and the affine line substitution were developed in the prior Lane B attempt. -/
noncomputable section

theorem mo320149_line {ι : Type*} (b z : ι → ℂ) (i : ι) (hi : z i ≠ b i) :
    ∃ r : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial ℂ, Function.Surjective r ∧
      (Polynomial.aeval (0 : ℂ)).comp r = MvPolynomial.aeval b ∧
      (Polynomial.aeval (1 : ℂ)).comp r = MvPolynomial.aeval z := by
  let r : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (fun j ↦ Polynomial.C (b j) +
      Polynomial.C (z j - b j) * Polynomial.X)
  let a : MvPolynomial ι ℂ :=
    MvPolynomial.C (z i - b i)⁻¹ * (MvPolynomial.X i - MvPolynomial.C (b i))
  have ha : r a = Polynomial.X := by
    simp only [r, a, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Polynomial.algebraMap_eq, add_sub_cancel_left]
    rw [← Polynomial.C_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hi), map_one, one_mul]
  have hcomp : r.comp (Polynomial.aeval a) = AlgHom.id ℂ (Polynomial ℂ) := by
    ext
    simp [ha]
  refine ⟨r, fun p ↦ ⟨Polynomial.aeval a p, DFunLike.congr_fun hcomp p⟩, ?_, ?_⟩
  · ext j
    simp [r]
  · ext j
    simp [r]


private theorem integral_extension_krullDim
    (R : Type*) (S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
      (fun a b h => by
        let : a.asIdeal.IsPrime := a.isPrime
        exact Ideal.IsIntegral.comap_lt_comap (R := R) (I := a.asIdeal) (J := b.asIdeal) h)
  · change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
    unfold Order.krullDim
    apply iSup_le
    intro L
    let P := L.head.asIdeal
    have hP : P.IsPrime := L.head.isPrime
    have hp : (⊥ : Ideal S).comap (algebraMap R S) ≤ P := by
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp
        (FaithfulSMul.algebraMap_injective R S)]
      exact bot_le
    obtain ⟨Q,_,hQ,hlo⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal S) hp
    have hQlo : Q.LiesOver L.head.asIdeal := ⟨hlo.symm⟩
    obtain ⟨T,hlen,_,_⟩ := Ideal.exists_ltSeries_of_hasGoingUp L Q
    rw [← hlen]
    exact le_iSup_of_le T le_rfl

private theorem nonzero_base_multiple
    (R : Type*) (S : Type*) [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    [Algebra.IsIntegral R S] (h : S) (hh : h ≠ 0) :
    ∃ b : R, b ≠ 0 ∧ h ∣ algebraMap R S b := by
  have H : (⊥ : Ideal S) < Ideal.span {h} := by
    refine lt_of_le_of_ne bot_le (fun he => ?_)
    exact hh (Ideal.mem_bot.mp (he ▸ Ideal.subset_span (Set.mem_singleton h)))
  obtain ⟨b,hb,hb'⟩ := SetLike.exists_of_lt (Ideal.IsIntegral.comap_lt_comap (R := R) H)
  exact ⟨b,fun he => hb' (by simp [he]),Ideal.mem_span_singleton.mp hb⟩

private theorem eval_coordinates {ι : Type*} (p : MvPolynomial ι ℂ →ₐ[ℂ] ℂ) :
    p = MvPolynomial.aeval (fun i => p (MvPolynomial.X i)) := by
  ext i
  simp

/-- In a finite type integral affine variety, every complex point lies on an
integral affine curve reaching a given nonempty principal open, unless it
already lies in that open. -/
theorem mo320149_link_into_basic_open {A : Type u} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (h : A) (hh : h ≠ 0) (f : A →ₐ[ℂ] ℂ) :
    ∃ g : A →ₐ[ℂ] ℂ, g h ≠ 0 ∧ mo320149_link f g := by
  by_cases hf : f h = 0
  swap
  · exact ⟨f,hf,Or.inl rfl⟩
  obtain ⟨n,j,hjinj,hji⟩ := exists_integral_inj_algHom_of_fg ℂ A
  let B := MvPolynomial (Fin n) ℂ
  let : Algebra B A := j.toRingHom.toAlgebra
  have hmap : algebraMap B A = j.toRingHom := rfl
  let : Algebra.IsIntegral B A := ⟨hji⟩
  let : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hjinj
  obtain ⟨b,hb,hs⟩ := nonzero_base_multiple B A h hh
  have hz : ∃ z : Fin n → ℂ, MvPolynomial.eval z b ≠ 0 := by
    by_contra! h
    exact hb (MvPolynomial.funext fun z => by simpa using h z)
  obtain ⟨z,hz⟩ := hz
  let x : Fin n → ℂ := fun i => f (j (MvPolynomial.X i))
  have hx : f.comp j = MvPolynomial.aeval x := eval_coordinates (f.comp j)
  have he (y : Fin n → ℂ) (b : B) : MvPolynomial.aeval y b = MvPolynomial.eval y b := rfl
  have hfx : MvPolynomial.eval x b = 0 := by
    rw [← he, ← hx]
    change f (algebraMap B A b) = 0
    obtain ⟨a,ha⟩ := hs
    rw [ha,map_mul,hf,zero_mul]
  have hne : z ≠ x := fun he => hz (he.symm ▸ hfx)
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ x i := by
    by_contra! hall
    exact hne (funext hall)
  obtain ⟨r,hr,r0,r1⟩ := mo320149_line x z i hi
  let p := RingHom.ker r.toRingHom
  let ez : B →ₐ[ℂ] ℂ := MvPolynomial.aeval z
  let pz := RingHom.ker ez.toRingHom
  let Mf := RingHom.ker f.toRingHom
  let q := Mf.under B
  let : p.IsPrime := RingHom.ker_isPrime r.toRingHom
  let : pz.IsPrime := RingHom.ker_isPrime ez.toRingHom
  let : Mf.IsPrime := RingHom.ker_isPrime f.toRingHom
  let : q.IsPrime := Ideal.IsPrime.under B Mf
  let : Mf.LiesOver q := ⟨rfl⟩
  have hpq : p ≤ q := by
    intro a ha
    change f (j a) = 0
    change r a = 0 at ha
    change (f.comp j) a = 0
    simp only [hx, ← r0, AlgHom.comp_apply, ha, map_zero]
  have hpz : p ≤ pz := by
    intro a ha
    change r a = 0 at ha
    change MvPolynomial.aeval z a = 0
    simp only [← r1, AlgHom.comp_apply, ha, map_zero]
  obtain ⟨I,hIf,hI,hIp⟩ := Ideal.exists_ideal_le_liesOver_of_le (R := B) (S := A) (p := p) (q := q) Mf hpq
  let : I.IsPrime := hI
  let : I.LiesOver p := hIp
  obtain ⟨J,hIJ,hJ,hJz⟩ := Ideal.exists_ideal_ge_liesOver_of_le (R := B) (S := A) (p := p) (q := pz) I hpz
  let : J.IsPrime := hJ
  let : J.LiesOver pz := hJz
  obtain ⟨g,hg⟩ := mo320149_point_over (⟨J,hJ⟩ : PrimeSpectrum A)
  have hgb : g (j b) = MvPolynomial.eval z b := by
    have hb' : b - MvPolynomial.C (MvPolynomial.eval z b) ∈ pz := by
      change MvPolynomial.eval z (_ - _) = 0
      rw [map_sub, MvPolynomial.eval_C, sub_self]
    have hbJ : j (b - MvPolynomial.C (MvPolynomial.eval z b)) ∈ J := by
      change b - MvPolynomial.C (MvPolynomial.eval z b) ∈ J.under B
      exact (J.over_def pz) ▸ hb'
    have hker := RingHom.mem_ker.mp (hg hbJ)
    change (g.comp j) (b - MvPolynomial.C (MvPolynomial.eval z b)) = 0 at hker
    rw [map_sub, MvPolynomial.C_eq_algebraMap, AlgHom.commutes, sub_eq_zero] at hker
    exact hker
  have hgh : g h ≠ 0 := by
    intro h0
    obtain ⟨a,ha⟩ := hs
    rw [hmap] at ha
    rw [← hgb, show j b = h * a from ha, map_mul, h0, zero_mul] at hz
    exact hz rfl
  have hd : ringKrullDim (A ⧸ I) = 1 := by
    let D := B ⧸ I.comap (algebraMap B A)
    let : FaithfulSMul D (A ⧸ I) := (faithfulSMul_iff_algebraMap_injective D (A ⧸ I)).mpr
      (Ideal.algebraMap_quotient_injective (R := B) (A := A) (I := I))
    have hD : ringKrullDim (A ⧸ I) = ringKrullDim D := integral_extension_krullDim D (A ⧸ I)
    rw [hD]
    change ringKrullDim (B ⧸ I.under B) = 1
    rw [← I.over_def p]
    exact (r.toRingHom.quotientKerEquivOfSurjective hr).ringKrullDim.trans
      mo320149_polynomial_dimension
  let : IsDomain (A ⧸ I) := Ideal.Quotient.isDomain I
  exact ⟨g,hgh,Or.inr ⟨I,hIf,hIJ.trans hg,mo320149_domain_idempotents _,hd⟩⟩

/-- The irreducible-domain core can be restricted to any nonempty principal
open, with the original maps recovered by two additional curves. -/
theorem mo320149_link_of_basic_open {A : Type u} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (h : A) (hh : h ≠ 0)
    (open_connected : ∀ f g : A →ₐ[ℂ] ℂ, f h ≠ 0 → g h ≠ 0 → mo320149_link f g)
    (f g : A →ₐ[ℂ] ℂ) : mo320149_link f g := by
  obtain ⟨f',hf',hf⟩ := mo320149_link_into_basic_open h hh f
  obtain ⟨g',hg',hg⟩ := mo320149_link_into_basic_open h hh g
  exact mo320149_link_trans hf
    (mo320149_link_trans (open_connected f' g' hf' hg') (mo320149_link_symm hg))

private theorem unique_prime_over_conductor
    (B : Type*) (A : Type*) [CommRing B] [CommRing A] [Algebra B A]
    (b : B) (hcon : ∀ a : A, ∃ d : B, algebraMap B A d = algebraMap B A b * a)
    (p : Ideal B) (hb : b ∉ p)
    (I J : Ideal A) [I.IsPrime] [J.IsPrime] [I.LiesOver p] [J.LiesOver p] :
    I = J := by
  have H (P Q : Ideal A) [Q.IsPrime] [P.LiesOver p] [Q.LiesOver p] : P ≤ Q := by
    intro a ha
    obtain ⟨d,hd⟩ := hcon a
    have dP : d ∈ P.under B := by
      change algebraMap B A d ∈ P
      exact hd.symm ▸ P.mul_mem_left _ ha
    have dQ : d ∈ Q.under B := by simpa [← P.over_def p, ← Q.over_def p] using dP
    have hbQ : algebraMap B A b ∉ Q := by
      intro h
      apply hb
      rw [Q.over_def p]
      exact h
    change algebraMap B A d ∈ Q at dQ
    rw [hd] at dQ
    exact (Ideal.IsPrime.mem_or_mem inferInstance dQ).resolve_left hbQ
  exact le_antisymm (H I J) (H J I)

/-- A prime curve in a subalgebra lifts through its two given endpoints
provided that both endpoints are in the open where the conductor is nonzero. -/
theorem mo320149_lift_prime_curve_on_conductor
    {B : Type v} {A : Type u} [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A]
    (j : B →ₐ[ℂ] A) (hj : Function.Injective j) (hint : j.IsIntegral)
    (b : B) (hcon : ∀ a : A, ∃ d : B, j d = (j b) * a)
    (f g : A →ₐ[ℂ] ℂ) (hf : f (j b) ≠ 0) (hg : g (j b) ≠ 0)
    (I : Ideal B) [I.IsPrime]
    (hIf : I ≤ RingHom.ker (f.comp j).toRingHom)
    (hIg : I ≤ RingHom.ker (g.comp j).toRingHom)
    (hId : ringKrullDim (B ⧸ I) = 1) :
    mo320149_link f g := by
  let : Algebra B A := j.toRingHom.toAlgebra
  let : Algebra.IsIntegral B A := ⟨hint⟩
  let : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hj
  have hbot : (⊥ : Ideal A).comap (algebraMap B A) ≤ I := by
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot (algebraMap B A)).mp
      (show Function.Injective (algebraMap B A) from hj)]
    exact bot_le
  obtain ⟨Q,_,hQ,hQI⟩ := Ideal.exists_ideal_over_prime_of_isIntegral I (⊥ : Ideal A) hbot
  let : Q.IsPrime := hQ
  let : Q.LiesOver I := ⟨hQI.symm⟩
  have Hl (e : A →ₐ[ℂ] ℂ) (he : e (j b) ≠ 0)
      (hIe : I ≤ RingHom.ker (e.comp j).toRingHom) :
      Q ≤ RingHom.ker e.toRingHom := by
    let m := RingHom.ker (e.comp j).toRingHom
    let M := RingHom.ker e.toRingHom
    let : m.IsPrime := RingHom.ker_isPrime (e.comp j).toRingHom
    let : M.IsPrime := RingHom.ker_isPrime e.toRingHom
    let : M.LiesOver m := ⟨rfl⟩
    obtain ⟨P,hPQ,hP,hPm⟩ := Ideal.exists_ideal_ge_liesOver_of_le (R := B) (S := A) (p := I) (q := m) Q hIe
    let : P.IsPrime := hP
    let : P.LiesOver m := hPm
    have hPM := unique_prime_over_conductor B A b hcon m he P M
    rwa [hPM] at hPQ
  have hd : ringKrullDim (A ⧸ Q) = 1 := by
    let D := B ⧸ Q.comap (algebraMap B A)
    let : FaithfulSMul D (A ⧸ Q) := (faithfulSMul_iff_algebraMap_injective D (A ⧸ Q)).mpr
      (Ideal.algebraMap_quotient_injective (R := B) (A := A) (I := Q))
    have hD := integral_extension_krullDim D (A ⧸ Q)
    rw [hD]
    change ringKrullDim (B ⧸ Q.under B) = 1
    rwa [← Q.over_def I]
  let : IsDomain (A ⧸ Q) := Ideal.Quotient.isDomain Q
  exact Or.inr ⟨Q,Hl f hf hIf,Hl g hg hIg,mo320149_domain_idempotents _,hd⟩


open scoped nonZeroDivisors

private theorem clear_polynomial_denominators {R : Type*} [CommRing R] [IsDomain R]
    (p : Polynomial (FractionRing R)) :
    ∃ (b : R⁰) (q : Polynomial R),
      q.map (algebraMap R (FractionRing R)) = Polynomial.C (algebraMap R (FractionRing R) b) * p := by
  classical
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples R⁰ p.support p.coeff
  let c (i : ℕ) : R := if hi : i ∈ p.support then (hb i hi).choose else 0
  let q := ∑ i ∈ p.support, Polynomial.monomial i (c i)
  refine ⟨b,q,?_⟩
  ext i
  simp only [q, Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Finset.sum_ite_eq']
  by_cases hi : i ∈ p.support
  · have H := (hb i hi).choose_spec
    simpa only [if_pos hi, c, dif_pos hi, Algebra.smul_def] using H
  · simp [hi, (Polynomial.notMem_support_iff.mp hi)]

/-- A finite extension of characteristic-zero domains has a monogenic
subalgebra containing a nonzero common multiple of the larger ring. -/
theorem mo320149_exists_conductor_of_monoGenerator
    (R : Type*) (S : Type*) [CommRing R] [IsDomain R] [CharZero R] [CommRing S] [IsDomain S]
    [Algebra R S] [FaithfulSMul R S] [Module.Finite R S] :
    ∃ (θ : S) (b : R), b ≠ 0 ∧
      ∀ a : S, (algebraMap R S b) * a ∈ Algebra.adjoin R ({θ} : Set S) := by
  classical
  let K := FractionRing R
  let L := FractionRing S
  let : Algebra R L := inferInstanceAs (Algebra R (FractionRing S))
  let : IsScalarTower R S L := inferInstanceAs (IsScalarTower R S (FractionRing S))
  let : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr
    ((IsFractionRing.injective S L).comp (FaithfulSMul.algebraMap_injective R S))
  let : Algebra K L := FractionRing.liftAlgebra R L
  let : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  let : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (FaithfulSMul.algebraMap_injective R S)
  let : FiniteDimensional K L := inferInstanceAs (FiniteDimensional (FractionRing R) (FractionRing S))
  obtain ⟨α,hα⟩ := Field.exists_primitive_element K L
  let f := (IsScalarTower.toAlgHom R S L).toLinearMap
  obtain ⟨⟨θ,d⟩,hd⟩ := IsLocalizedModule.surj R⁰ f α
  have hd' : algebraMap R L (d : R) * α = algebraMap S L θ := by
    change (d : R) • α = algebraMap S L θ at hd
    simpa only [Algebra.smul_def] using hd
  let c := algebraMap R K (d : R)
  have hc : c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2
    (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  have hc' : algebraMap K L c = algebraMap R L (d : R) := by
    rw [IsScalarTower.algebraMap_apply R K L]
  let η := algebraMap S L θ
  have hη : IntermediateField.adjoin K ({η} : Set L) = ⊤ := by
    apply top_le_iff.mp
    rw [← hα, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have H : α = algebraMap K L (c⁻¹) * η := by
      change α = algebraMap K L (c⁻¹) * algebraMap S L θ
      rw [← hd', ← hc', ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [H]
    exact (IntermediateField.adjoin K ({η} : Set L)).mul_mem
      (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp))
  have hS (a : S) : ∃ b : R⁰, (algebraMap R S b) * a ∈ Algebra.adjoin R ({θ} : Set S) := by
    have ha : algebraMap S L a ∈ Algebra.adjoin K ({η} : Set L) := by
      rw [← IntermediateField.adjoin_toSubalgebra, hη]
      trivial
    obtain ⟨p,hp⟩ := Algebra.adjoin_mem_exists_aeval K η ha
    obtain ⟨b,q,hq⟩ := clear_polynomial_denominators p
    have hq' := congrArg (Polynomial.aeval η) hq
    have hcomp : (algebraMap K L).comp (algebraMap R K) =
        (algebraMap S L).comp (algebraMap R S) := by
      rw [← IsScalarTower.algebraMap_eq R K L, ← IsScalarTower.algebraMap_eq R S L]
    rw [← Polynomial.map_aeval_eq_aeval_map hcomp, map_mul, Polynomial.aeval_C, hp,
        ← IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R S L, ← map_mul] at hq'
    have hEq := (IsFractionRing.injective S L) hq'
    have hm : Polynomial.aeval θ q ∈ Algebra.adjoin R ({θ} : Set S) := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨q,rfl⟩
    exact ⟨b, hEq ▸ hm⟩
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R := R) (M := S)
  choose b hb using fun i => hS (g i)
  let B : R⁰ := ∏ i : Fin n, b i
  refine ⟨θ,B,mem_nonZeroDivisors_iff_ne_zero.mp B.property,?_⟩
  let T := (Algebra.adjoin R ({θ} : Set S)).toSubmodule
  let m : S →ₗ[R] S := (B : R) • LinearMap.id
  have hin : Submodule.span R (Set.range g) ≤ T.comap m := by
    apply Submodule.span_le.mpr
    rintro a ⟨i,rfl⟩
    change (B : R) • g i ∈ T
    have hdvd : (b i : R) ∣ (B : R) := by
      simp only [B, Submonoid.coe_finsetProd]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨r,hr⟩ := hdvd
    rw [hr,mul_comm,mul_smul]
    exact T.smul_mem r (by simpa [T, Algebra.smul_def] using hb i)
  intro a
  rw [← Algebra.smul_def]
  change (B : R) • a ∈ T
  apply hin
  rw [hg]
  exact Submodule.mem_top


open Polynomial

/-- An irreducible monic factor of a specialized polynomial defines a
one-dimensional prime quotient, and it contains every point that
specializes to a root of that factor. -/
theorem mo320149_prime_curve_from_line_factor
    {B : Type u} [CommRing B] [Algebra ℂ B]
    (F : Polynomial B) (r : B →ₐ[ℂ] ℂ[X]) (hr : Function.Surjective r)
    (Q : ℂ[X][X]) (hQ : Q.Monic) (hir : Irreducible Q)
    (hdiv : Q ∣ F.map r.toRingHom)
    (f g : AdjoinRoot F →ₐ[ℂ] ℂ) (t s : ℂ)
    (hf : f.comp (AdjoinRoot.ofAlgHom ℂ F) = (Polynomial.aeval t).comp r)
    (hg : g.comp (AdjoinRoot.ofAlgHom ℂ F) = (Polynomial.aeval s).comp r)
    (hfroot : (Q.map (evalRingHom t)).eval (f (AdjoinRoot.root F)) = 0)
    (hgroot : (Q.map (evalRingHom s)).eval (g (AdjoinRoot.root F)) = 0) :
    ∃ I : Ideal (AdjoinRoot F), I.IsPrime ∧ ringKrullDim ((AdjoinRoot F) ⧸ I) = 1 ∧
      I ≤ RingHom.ker f.toRingHom ∧ I ≤ RingHom.ker g.toRingHom := by
  let C := AdjoinRoot Q
  let : IsDomain C := AdjoinRoot.isDomain_of_prime hir.prime
  let : Module.Finite ℂ[X] C := hQ.finite_adjoinRoot
  let : Algebra.IsIntegral ℂ[X] C := Algebra.IsIntegral.of_finite ℂ[X] C
  have hd : Q.degree ≠ 0 :=
    (natDegree_pos_iff_degree_pos.mp (hQ.natDegree_pos_of_not_isUnit hir.not_isUnit)).ne'
  let : FaithfulSMul ℂ[X] C := (faithfulSMul_iff_algebraMap_injective ℂ[X] C).mpr
    (AdjoinRoot.of.injective_of_degree_ne_zero hd)
  have hc : ringKrullDim C = 1 :=
    (integral_extension_krullDim ℂ[X] C).trans mo320149_polynomial_dimension
  let c : AdjoinRoot F →ₐ[ℂ] C := AdjoinRoot.mapAlgHom r F Q hdiv
  have hcm (p : Polynomial B) : c (AdjoinRoot.mk F p) = AdjoinRoot.mk Q (p.map r.toRingHom) := by
    change AdjoinRoot.map r.toRingHom F Q hdiv _ = _
    rw [AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
      ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]
  have hsurj : Function.Surjective c := by
    intro x
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨q,hq⟩ := Polynomial.map_surjective r.toRingHom hr p
    exact ⟨AdjoinRoot.mk F q,(hcm q).trans (congrArg (AdjoinRoot.mk Q) hq)⟩
  let I := RingHom.ker c.toRingHom
  have hI : I.IsPrime := RingHom.ker_isPrime c.toRingHom
  have hdim : ringKrullDim ((AdjoinRoot F) ⧸ I) = 1 :=
    (c.toRingHom.quotientKerEquivOfSurjective hsurj).ringKrullDim.trans hc
  have hl (e : AdjoinRoot F →ₐ[ℂ] ℂ) (z : ℂ)
      (he : e.comp (AdjoinRoot.ofAlgHom ℂ F) = (Polynomial.aeval z).comp r)
      (heRoot : (Q.map (evalRingHom z)).eval (e (AdjoinRoot.root F)) = 0) :
      I ≤ RingHom.ker e.toRingHom := by
    let ev : ℂ[X] →ₐ[ℂ] ℂ := Polynomial.aeval z
    have heR : Q.eval₂ (↑ev : ℂ[X] →+* ℂ) (e (AdjoinRoot.root F)) = 0 := by
      exact (eval_map (evalRingHom z) _).symm.trans heRoot
    let j := AdjoinRoot.liftAlgHom Q ev (e (AdjoinRoot.root F)) heR
    have hj : j.comp c = e := by
      apply AdjoinRoot.algHom_ext'
      · ext x
        have h := DFunLike.congr_fun he x
        change j (AdjoinRoot.map r.toRingHom F Q hdiv (AdjoinRoot.of F x)) = e (AdjoinRoot.of F x)
        rw [AdjoinRoot.map_of]
        change AdjoinRoot.liftAlgHom Q ev _ heR (AdjoinRoot.of Q (r x)) = _
        exact (AdjoinRoot.liftAlgHom_of Q ev _ heR (r x)).trans h.symm
      · change j (AdjoinRoot.map r.toRingHom F Q hdiv (AdjoinRoot.root F)) = _
        rw [AdjoinRoot.map_root]
        exact AdjoinRoot.liftAlgHom_root Q ev _ heR
    intro x hx
    change e x = 0
    rw [← hj, AlgHom.comp_apply, show c x = 0 from hx, map_zero]
  exact ⟨I,hI,hdim,hl f t hf hfroot,hl g s hg hgroot⟩


open Polynomial
open scoped Polynomial

/-- Interpolation at fixed first-coordinate nodes commutes with polynomial
continuation in a tail parameter. The row polynomials may be supplied on the
complement of any finite exceptional set. -/
theorem interpolate_cofinite_rows {ι : Type*} [DecidableEq ι] (nodes : Finset ι) (a : ι → ℂ)
    (ha : Set.InjOn a nodes) (x : ℂ) (samples : ι → ℂ[X]) (target : ℂ[X])
    (bad : Set ℂ) (hbad : bad.Finite)
    (hrows : ∀ t ∈ badᶜ, ∃ row : ℂ[X], row.degree < nodes.card ∧
      (∀ i ∈ nodes, row.eval (a i) = (samples i).eval t) ∧
      row.eval x = target.eval t) :
    target = ∑ i ∈ nodes, C ((Lagrange.basis nodes a i).eval x) * samples i := by
  apply eq_of_infinite_eval_eq
  apply hbad.infinite_compl.mono
  intro t ht
  obtain ⟨row, hdeg, hnodes, hx⟩ := hrows t ht
  have hr : row = Lagrange.interpolate nodes a (fun i => (samples i).eval t) :=
    Lagrange.eq_interpolate_of_eval_eq _ ha hdeg hnodes
  change target.eval t = eval t _
  rw [← hx, hr, Lagrange.interpolate_apply]
  simp only [eval_finsetSum, eval_mul, eval_C]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/- The preceding finite interpolation lemma is from S67. -/

namespace S93

open scoped BigOperators

/-- An affine line meeting the good set has only finitely many bad
parameters, and the prescribed values there are given by a polynomial. -/
def LineData {d : ℕ} (m : ℕ) (G : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ) : Prop :=
  ∀ u v : Fin d → ℂ, (∃ t : ℂ, u + t • v ∈ G) →
    ∃ B : Set ℂ, B.Finite ∧ (∀ t ∉ B, u + t • v ∈ G) ∧
      ∃ p : ℂ[X], p.natDegree ≤ m ∧ ∀ t, u + t • v ∈ G → p.eval t = f (u + t • v)

private lemma cons_line {d : ℕ} (a b : ℂ) (u v : Fin d → ℂ) (t : ℂ) :
    Fin.cons a u + t • Fin.cons b v = Fin.cons (a + t*b) (u + t • v) := by
  ext i
  exact Fin.cases (by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
    (fun j => by simp [Pi.add_apply, Pi.smul_apply]) i

private lemma lineData_cons {d m : ℕ} {G : Set (Fin (d+1) → ℂ)}
    {f : (Fin (d+1) → ℂ) → ℂ} (h : LineData m G f) (a : ℂ) :
    LineData m {v | Fin.cons a v ∈ G} (fun v => f (Fin.cons a v)) := by
  intro u v ht
  have he (t : ℂ) : Fin.cons a u + t • Fin.cons 0 v = Fin.cons a (u + t • v) := by
    simp [cons_line]
  obtain ⟨B,hB,hgood,p,hp,hval⟩ := h (Fin.cons a u) (Fin.cons 0 v) (by
    obtain ⟨t,ht⟩ := ht
    exact ⟨t, (he t).symm ▸ ht⟩)
  simp_rw [he] at hgood hval
  exact ⟨B,hB,hgood,p,hp,hval⟩

private lemma eval_head {d : ℕ} (p : ℂ[X]) (a : ℂ) (x : Fin d → ℂ) :
    MvPolynomial.eval (Fin.cons a x)
      (p.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin (d+1)))) = p.eval a := by
  rw [Polynomial.hom_eval₂]
  simp only [MvPolynomial.eval_X, Fin.cons_zero]
  have hc : (MvPolynomial.eval (Fin.cons a x)).comp MvPolynomial.C = RingHom.id ℂ :=
    RingHom.ext fun c => MvPolynomial.eval_C c
  rw [hc]
  rfl

theorem interpolation {d m : ℕ} (G : Set (Fin d → ℂ)) (hG : G.Nonempty)
    (f : (Fin d → ℂ) → ℂ) (h : LineData m G f) :
    ∃ P : MvPolynomial (Fin d) ℂ, ∀ x ∈ G, MvPolynomial.eval x P = f x := by
  classical
  induction d with
  | zero =>
    obtain ⟨x, hx⟩ := hG
    exact ⟨MvPolynomial.C (f x), fun y _ => by
      simp [Subsingleton.elim y x]⟩
  | succ d ih =>
    obtain ⟨x₀, hx₀⟩ := hG
    let b₀ := Fin.tail x₀
    have Hhead (b : Fin d → ℂ) (hb : ∃ a : ℂ, Fin.cons a b ∈ G) :
        ∃ B : Set ℂ, B.Finite ∧ (∀ z ∉ B, Fin.cons z b ∈ G) ∧
          ∃ p : ℂ[X], p.natDegree ≤ m ∧ ∀ z, Fin.cons z b ∈ G →
            p.eval z = f (Fin.cons z b) := by
      have he (z : ℂ) : Fin.cons 0 b + z • Fin.cons 1 (0 : Fin d → ℂ) = Fin.cons z b := by
        simp [cons_line]
      obtain ⟨B, hB, hgood, p, hp, hval⟩ :=
        h (Fin.cons 0 b) (Fin.cons 1 0) (by simpa only [he] using hb)
      simp_rw [he] at hgood hval
      exact ⟨B,hB,hgood,p,hp,hval⟩
    obtain ⟨B, hB, hgood, _, _, _⟩ := Hhead b₀ ⟨x₀ 0, by simpa [b₀, Fin.cons_self_tail] using hx₀⟩
    obtain ⟨nodes,hsub,hcard⟩ := hB.infinite_compl.exists_subset_card_eq (m+1)
    have hnode : ∀ a ∈ nodes, Fin.cons a b₀ ∈ G := fun a ha => hgood a (hsub ha)
    have hslices (a : ℂ) (ha : a ∈ nodes) :
        ∃ P : MvPolynomial (Fin d) ℂ, ∀ b, Fin.cons a b ∈ G →
          MvPolynomial.eval b P = f (Fin.cons a b) :=
      ih _ ⟨b₀, hnode a ha⟩ _ (lineData_cons h a)
    let slices (a : ℂ) : MvPolynomial (Fin d) ℂ :=
      if ha : a ∈ nodes then (hslices a ha).choose else 0
    have hslice (a : ℂ) (ha : a ∈ nodes) (b : Fin d → ℂ) (hb : Fin.cons a b ∈ G) :
        MvPolynomial.eval b (slices a) = f (Fin.cons a b) := by
      simpa only [slices, dif_pos ha] using (hslices a ha).choose_spec b hb
    let L (a : ℂ) := Lagrange.basis nodes id a
    refine ⟨∑ a ∈ nodes,
      (L a).eval₂ MvPolynomial.C (MvPolynomial.X 0) * MvPolynomial.rename Fin.succ (slices a), ?_⟩
    intro x hx
    let a := x 0
    let b := Fin.tail x
    have hxb : Fin.cons a b = x := Fin.cons_self_tail x
    have evalP :
        MvPolynomial.eval x (∑ i ∈ nodes, (L i).eval₂ MvPolynomial.C (MvPolynomial.X 0) *
          MvPolynomial.rename Fin.succ (slices i)) =
          ∑ i ∈ nodes, (L i).eval a * MvPolynomial.eval b (slices i) := by
      rw [← hxb]
      simp only [map_sum, map_mul, MvPolynomial.eval_rename, eval_head]
      rfl
    rw [evalP]
    let tail (t : ℂ) := b₀ + t • (b - b₀)
    have Htail (z t : ℂ) : Fin.cons z b₀ + t • Fin.cons 0 (b-b₀) = Fin.cons z (tail t) := by
      simp [tail, cons_line]
    have htail0 : tail 0 = b₀ := by simp [tail]
    have htail1 : tail 1 = b := by simp [tail]
    have htail (z : ℂ) (hz : ∃ t, Fin.cons z (tail t) ∈ G) :
        ∃ B : Set ℂ, B.Finite ∧ (∀ t ∉ B, Fin.cons z (tail t) ∈ G) ∧
          ∃ p : ℂ[X], ∀ t, Fin.cons z (tail t) ∈ G → p.eval t = f (Fin.cons z (tail t)) := by
      obtain ⟨B,hB,hgood,p,_,hp⟩ := h (Fin.cons z b₀) (Fin.cons 0 (b-b₀))
        (by simpa only [Htail] using hz)
      simp_rw [Htail] at hgood hp
      exact ⟨B,hB,hgood,p,hp⟩
    obtain ⟨bad,hbad,htgood,target,htarget⟩ := htail a ⟨1, by simpa [htail1,hxb] using hx⟩
    have hdata (i : nodes) : ∃ B : Set ℂ, B.Finite ∧
        (∀ t ∉ B, Fin.cons i.val (tail t) ∈ G) ∧
        ∃ p : ℂ[X], ∀ t, Fin.cons i.val (tail t) ∈ G → p.eval t = f (Fin.cons i.val (tail t)) :=
      htail i.val ⟨0, by simpa [htail0] using hnode i.val i.property⟩
    let badAll := bad ∪ ⋃ i : nodes, (hdata i).choose
    have hfinite : badAll.Finite := hbad.union (Set.finite_iUnion fun i => (hdata i).choose_spec.1)
    let samples (i : ℂ) : ℂ[X] := if hi : i ∈ nodes then
      (hdata ⟨i,hi⟩).choose_spec.2.2.choose else 0
    have hsamp (i : ℂ) (hi : i ∈ nodes) (t : ℂ) (ht : t ∉ badAll) :
        Fin.cons i (tail t) ∈ G ∧ (samples i).eval t = f (Fin.cons i (tail t)) := by
      have hbad₁ : t ∉ (hdata ⟨i,hi⟩).choose := fun ht' =>
        ht (Or.inr (Set.mem_iUnion.2 ⟨⟨i,hi⟩,ht'⟩))
      have hgood₁ := (hdata ⟨i,hi⟩).choose_spec.2.1 t hbad₁
      exact ⟨hgood₁, by simpa [samples, hi] using
        (hdata ⟨i,hi⟩).choose_spec.2.2.choose_spec t hgood₁⟩
    have hInterp := interpolate_cofinite_rows nodes id (fun _ _ _ _ h => h) a samples target
      badAll hfinite (by
        intro t ht
        have hgood₁ := htgood t (fun h => ht (Or.inl h))
        obtain ⟨_, _, _, p, hdeg, hp⟩ := Hhead (tail t) ⟨a,hgood₁⟩
        have hNat : p.natDegree < nodes.card := hdeg.trans_lt (by omega)
        have hd : (↑p.natDegree : WithBot ℕ) < (↑nodes.card : WithBot ℕ) :=
          WithBot.coe_lt_coe.2 hNat
        refine ⟨p, Polynomial.degree_le_natDegree.trans_lt hd, ?_, ?_⟩
        · intro i hi
          exact (hp _ (hsamp i hi t ht).1).trans (hsamp i hi t ht).2.symm
        · exact (hp _ hgood₁).trans (htarget _ hgood₁).symm)
    have hsamples1 (i : ℂ) (hi : i ∈ nodes) :
        (samples i).eval 1 = MvPolynomial.eval b (slices i) := by
      let q := MvPolynomial.eval₂ Polynomial.C
        (fun j => C (b₀ j) + X * C ((b-b₀) j)) (slices i)
      have hq (t : ℂ) : q.eval t = MvPolynomial.eval (tail t) (slices i) := by
        dsimp only [q]
        rw [MvPolynomial.polynomial_eval_eval₂]
        change MvPolynomial.eval₂ _ _ _ = MvPolynomial.eval₂ (RingHom.id _) _ _
        have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ :=
          RingHom.ext (fun c => Polynomial.eval_C)
        rw [hc]
        congr 1
        funext j
        simp [tail, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hpq : samples i = q := by
        apply Polynomial.eq_of_infinite_eval_eq
        apply hfinite.infinite_compl.mono
        intro t ht
        change (samples i).eval t = q.eval t
        rw [hq, hslice i hi _ (hsamp i hi t ht).1]
        exact (hsamp i hi t ht).2
      rw [hpq,hq,htail1]
    have he := congrArg (Polynomial.eval 1) hInterp
    rw [htarget 1 (by simpa [htail1,hxb] using hx)] at he
    simp only [htail1, hxb, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at he
    rw [he]
    exact Finset.sum_congr rfl fun i hi => by rw [hsamples1 i hi]


private lemma coeff_mul_of_le {p q : ℂ[X]} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p*q).coeff (a+b) = p.coeff a * q.coeff b := by
  rcases hp.eq_or_lt with he | hlt
  · rcases hq.eq_or_lt with hf | hlt
    · rw [← he, ← hf, coeff_mul_degree_add_degree, coeff_natDegree, coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero,
        coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt hp hlt))]
  · rw [coeff_eq_zero_of_natDegree_lt hlt, zero_mul,
      coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le hlt hq))]

private lemma coeff_prod_of_le {ι : Type} (s : Finset ι) (p : ι → ℂ[X]) (d : ι → ℕ)
    (h : ∀ i, (p i).natDegree ≤ d i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (p i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
      coeff_mul_of_le (h i) ((natDegree_prod_le s p).trans (Finset.sum_le_sum fun i _ => h i)), ih]

private lemma pow_linear_bound (a b : ℂ) (j : ℕ) :
    ((C a + X*C b)^j).natDegree ≤ j := by
  have H : (C a + X*C b).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le (by simp)
    exact natDegree_mul_le.trans (by simp)
  simpa only [mul_one] using natDegree_pow_le_of_le j H

private lemma coeff_pow_linear (a b : ℂ) (j : ℕ) :
    ((C a + X*C b)^j).coeff j = b^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,
      coeff_mul_of_le (pow_linear_bound a b j) (by simpa using pow_linear_bound a b 1), ih]
    simp [pow_succ, mul_comm X (C b)]

private noncomputable def along {d : ℕ} (u v : Fin d → ℂ) (P : MvPolynomial (Fin d) ℂ) : ℂ[X] :=
  MvPolynomial.eval₂ C (fun i => C (u i) + X * C (v i)) P

private lemma along_eval {d : ℕ} (u v : Fin d → ℂ) (P : MvPolynomial (Fin d) ℂ) (t : ℂ) :
    (along u v P).eval t = MvPolynomial.eval (u + t • v) P := by
  unfold along
  rw [MvPolynomial.polynomial_eval_eval₂]
  change MvPolynomial.eval₂ _ _ _ = MvPolynomial.eval₂ (RingHom.id _) _ _
  rw [show (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ from
    RingHom.ext fun c => Polynomial.eval_C]
  congr 1
  funext i
  simp only [eval_add, eval_C, eval_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma along_top_coeff {d : ℕ} (u v : Fin d → ℂ) (P : MvPolynomial (Fin d) ℂ) :
    (along u v P).coeff P.totalDegree =
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent P.totalDegree P) := by
  classical
  unfold along
  rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply,
    map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs => ?_
  let p (i : Fin d) : ℂ[X] := (C (u i) + X * C (v i))^(s i)
  have he : s.degree = ∑ i ∈ s.support, s i := Finsupp.degree_apply s
  have hb : (∏ i ∈ s.support, p i).natDegree ≤ s.degree := by
    rw [he]
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => pow_linear_bound _ _ _)
  have hC : (C (P.coeff s)).natDegree ≤ 0 := by simp
  have hd : s.degree ≤ P.totalDegree := by rw [he]; exact MvPolynomial.le_totalDegree hs
  rcases hd.eq_or_lt with h | h
  · rw [if_pos h, ← h, show s.degree = 0+s.degree by simp,
      coeff_mul_of_le hC hb, coeff_C_zero]
    rw [he, coeff_prod_of_le _ _ _ (fun i => pow_linear_bound _ _ _)]
    simp only [coeff_pow_linear, MvPolynomial.eval_monomial, Finsupp.prod]
  · rw [if_neg h.ne]
    apply coeff_eq_zero_of_natDegree_lt
    exact (natDegree_mul_le.trans (Nat.add_le_add hC hb)).trans_lt (by simpa using h)

theorem interpolation_totalDegree {d m : ℕ} (G : Set (Fin d → ℂ)) (hG : G.Nonempty)
    (f : (Fin d → ℂ) → ℂ) (h : LineData m G f) :
    ∃ P : MvPolynomial (Fin d) ℂ, P.totalDegree ≤ m ∧
      ∀ x ∈ G, MvPolynomial.eval x P = f x := by
  obtain ⟨P,hP⟩ := interpolation G hG f h
  refine ⟨P, ?_, hP⟩
  by_contra! hgt
  obtain ⟨u,hu⟩ := hG
  have htop : MvPolynomial.homogeneousComponent P.totalDegree P = 0 := by
    apply MvPolynomial.funext
    intro v
    obtain ⟨B,hB,hout,q,hq,hval⟩ := h u v ⟨0, by simpa using hu⟩
    have H : along u v P = q := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply hB.infinite_compl.mono
      intro t ht
      change (along u v P).eval t = q.eval t
      rw [along_eval, hP _ (hout t ht), hval t (hout t ht)]
    rw [← along_top_coeff u v P, H]
    exact coeff_eq_zero_of_natDegree_lt (hq.trans_lt hgt)
  have hex : ∃ s ∈ P.support, s.degree = P.totalDegree := by
    classical
    have hne : P.support.Nonempty := by
      by_contra H
      have hE := Finset.not_nonempty_iff_eq_empty.mp H
      have hz : P.totalDegree = 0 := by simp [MvPolynomial.totalDegree, hE]
      omega
    obtain ⟨s,hs,he⟩ := Finset.exists_mem_eq_sup P.support hne
      (fun a : Fin d →₀ ℕ => a.sum fun _ e => e)
    exact ⟨s,hs,he.symm⟩
  obtain ⟨s,hs,hd⟩ := hex
  have hzero := congrArg (MvPolynomial.coeff s) htop
  rw [MvPolynomial.coeff_homogeneousComponent, if_pos hd, MvPolynomial.coeff_zero] at hzero
  exact (MvPolynomial.mem_support_iff.mp hs) hzero

end S93

namespace S93

open Polynomial

private theorem gluing_monic_factor {d M s : ℕ} (G : Set (Fin d → ℂ)) (hG : G.Nonempty)
    (F : (Fin d → ℂ) → ℂ[X])
    (hm : ∀ x ∈ G, (F x).Monic ∧ (F x).natDegree = s)
    (hdata : ∀ i < s, LineData M G (fun x => (F x).coeff i)) :
    ∃ P : Polynomial (MvPolynomial (Fin d) ℂ), P.Monic ∧ P.natDegree = s ∧
      ∀ x ∈ G, P.map (MvPolynomial.eval x) = F x := by
  classical
  have hex (i : ℕ) (hi : i < s) : ∃ q : MvPolynomial (Fin d) ℂ,
      ∀ x ∈ G, MvPolynomial.eval x q = (F x).coeff i :=
    interpolation G hG _ (hdata i hi)
  let a (i : ℕ) : MvPolynomial (Fin d) ℂ :=
    if i = s then 1 else if hi : i < s then (hex i hi).choose else 0
  have ha (i : ℕ) (x : Fin d → ℂ) (hx : x ∈ G) :
      MvPolynomial.eval x (a i) = (F x).coeff i := by
    obtain ⟨hl,hd⟩ := hm x hx
    by_cases hie : i = s
    · subst i
      simpa [a, ← hd] using hl.coeff_natDegree.symm
    · by_cases hi : i < s
      · simpa [a, hie, hi] using (hex i hi).choose_spec x hx
      · have hir : s < i := by omega
        have hzero := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hir)
        simp [a, hie, hi, hzero]
  let P : Polynomial (MvPolynomial (Fin d) ℂ) := ∑ i ∈ Finset.range (s+1), monomial i (a i)
  have hc (i : ℕ) : P.coeff i = a i := by
    simp only [P, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · have h₁ : i ≠ s := by omega
      have h₂ : ¬ i < s := by omega
      simp [a,h₁,h₂]
  have hdeg : P.natDegree = s := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.2
      intro i hi
      rw [hc]
      simp [a, hi.ne', not_lt_of_ge hi.le]
    · apply le_natDegree_of_ne_zero
      simp [hc,a]
  have hmP : P.Monic := by
    rw [Monic, leadingCoeff, hdeg, hc]
    simp [a]
  refine ⟨P,hmP,hdeg,?_⟩
  intro x hx
  ext i
  rw [coeff_map,hc,ha i x hx]

private lemma equal_on_principal_open {d : ℕ} {D A B : MvPolynomial (Fin d) ℂ}
    (hD : D ≠ 0) (h : ∀ x : Fin d → ℂ, MvPolynomial.eval x D ≠ 0 →
      MvPolynomial.eval x A = MvPolynomial.eval x B) : A = B := by
  have hzero : D * (A-B) = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul,map_sub,map_zero]
    by_cases he : MvPolynomial.eval x D = 0
    · simp [he]
    · simp [h x he]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hD)

/-- A fiberwise factorization on a principal open, with bounded-degree
coefficient data on every affine line through the open, descends to a global
factorization. The input factor degrees are fixed across the open. -/
theorem factorization_from_line_coefficients {d M r s : ℕ}
    (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (D : MvPolynomial (Fin d) ℂ) (hD : D ≠ 0)
    (U V : (Fin d → ℂ) → ℂ[X])
    (hU : ∀ x, MvPolynomial.eval x D ≠ 0 → (U x).Monic ∧ (U x).natDegree = r)
    (hV : ∀ x, MvPolynomial.eval x D ≠ 0 → (V x).Monic ∧ (V x).natDegree = s)
    (hprod : ∀ x, MvPolynomial.eval x D ≠ 0 → U x * V x = F.map (MvPolynomial.eval x))
    (hUline : ∀ i < r, LineData M {x | MvPolynomial.eval x D ≠ 0} (fun x => (U x).coeff i))
    (hVline : ∀ i < s, LineData M {x | MvPolynomial.eval x D ≠ 0} (fun x => (V x).coeff i)) :
    ∃ P Q : Polynomial (MvPolynomial (Fin d) ℂ),
      P.Monic ∧ Q.Monic ∧ P.natDegree = r ∧ Q.natDegree = s ∧ P * Q = F := by
  let G : Set (Fin d → ℂ) := {x | MvPolynomial.eval x D ≠ 0}
  have hG : G.Nonempty := by
    by_contra hn
    apply hD
    apply MvPolynomial.funext
    intro x
    by_contra hne
    exact hn ⟨x,hne⟩
  obtain ⟨P,hP,hPr,hPx⟩ := gluing_monic_factor G hG U hU hUline
  obtain ⟨Q,hQ,hQs,hQx⟩ := gluing_monic_factor G hG V hV hVline
  refine ⟨P,Q,hP,hQ,hPr,hQs,?_⟩
  apply Polynomial.ext
  intro i
  apply equal_on_principal_open hD
  intro x hx
  have H := congrArg (fun p : ℂ[X] => p.coeff i) (hprod x hx)
  rwa [← hPx x hx, ← hQx x hx, ← Polynomial.map_mul, coeff_map, coeff_map] at H

end S93


open Polynomial UniqueFactorizationMonoid

namespace S93

private noncomputable def resultantDerivative {R : Type*} [CommRing R] (P : R[X]) : R :=
  resultant P P.derivative P.natDegree (P.natDegree-1)

private lemma resultant_derivative_map {R K : Type*} [CommRing R] [Field K] [CharZero K]
    (P : R[X]) (hP : P.Monic) (f : R →+* K) :
    resultant (P.map f) (P.map f).derivative = f (resultantDerivative P) := by
  change resultant _ _ (P.map f).natDegree (P.map f).derivative.natDegree = _
  rw [natDegree_derivative,hP.natDegree_map,derivative_map,resultant_map_map]
  rfl

theorem nonzero_resultant_of_separable_fraction {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] (P : R[X]) (hm : P.Monic)
    (hs : (P.map (algebraMap R (FractionRing R))).Separable) :
    resultantDerivative P ≠ 0 := by
  intro he
  have H := resultant_derivative_map P hm (algebraMap R (FractionRing R))
  rw [he,map_zero] at H
  exact resultant_ne_zero _ _ hs H

theorem separable_specialization_of_resultant {R K : Type*} [CommRing R] [Field K] [CharZero K]
    (P : R[X]) (hP : P.Monic) (f : R →+* K) (hn : f (resultantDerivative P) ≠ 0) :
    (P.map f).Separable := by
  apply (isUnit_resultant_iff_isCoprime (hP.map f)).mp
  rw [resultant_derivative_map P hP,isUnit_iff_ne_zero]
  exact hn

theorem separable_fraction_of_one_specialization {R K : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [Field K] [CharZero K] (P : R[X]) (hP : P.Monic) (f : R →+* K) (hf : (P.map f).Separable) :
    (P.map (algebraMap R (FractionRing R))).Separable := by
  apply separable_specialization_of_resultant P hP
  apply (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2
  intro h
  have H := resultant_derivative_map P hP f
  rw [h,map_zero] at H
  exact resultant_ne_zero _ _ hf H

/-- Descend the distinct irreducible factors of a generically separable
monic polynomial from the fraction field to the integrally closed base. -/
theorem monic_factor_decomposition {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (P : R[X]) (hm : P.Monic)
    (hs : (P.map (algebraMap R (FractionRing R))).Separable) :
    ∃ (I : Finset ((FractionRing R)[X])) (Q : (FractionRing R)[X] → R[X]),
      (∀ i ∈ I, (Q i).Monic ∧ Irreducible (Q i)) ∧ ∏ i ∈ I, Q i = P := by
  classical
  let f := algebraMap R (FractionRing R)
  let p := P.map f
  let I := (normalizedFactors p).toFinset
  have hpn : p ≠ 0 := (hm.map f).ne_zero
  have hi (i : (FractionRing R)[X]) (h : i ∈ I) : Irreducible i ∧ i.Monic ∧ i ∣ p :=
    (Polynomial.mem_normalizedFactors_iff hpn).mp (Multiset.mem_toFinset.mp h)
  have he (i : (FractionRing R)[X]) (h : i ∈ I) :
      ∃ q : R[X], q.map f = i := by
    obtain ⟨q,hq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (FractionRing R) hm (hi i h).2.2
    exact ⟨q, by simpa [(hi i h).2.1.leadingCoeff] using hq⟩
  let Q (i : (FractionRing R)[X]) : R[X] := if h : i ∈ I then (he i h).choose else 1
  have hmap (i : (FractionRing R)[X]) (h : i ∈ I) : (Q i).map f = i := by
    simpa only [Q,dif_pos h] using (he i h).choose_spec
  refine ⟨I,Q,?_,?_⟩
  · intro i h
    have H := hi i h
    have hQ : (Q i).Monic := (IsFractionRing.injective R (FractionRing R)).monic_map_iff.mpr
      ((hmap i h).symm ▸ H.2.1)
    exact ⟨hQ,hQ.irreducible_iff_irreducible_map_fraction_map.mpr ((hmap i h).symm ▸ H.1)⟩
  · apply Polynomial.map_injective f (IsFractionRing.injective R (FractionRing R))
    rw [Polynomial.map_prod]
    have nh : (normalizedFactors p).Nodup :=
      (squarefree_iff_nodup_normalizedFactors hpn).mp hs.squarefree
    calc
      _ = ∏ i ∈ I, i := Finset.prod_congr rfl fun i h => hmap i h
      _ = (normalizedFactors p).prod := by
        have H := Finset.prod_val ((normalizedFactors p).toFinset)
        rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr nh] at H
        exact H.symm
      _ = _ := by
        have hpm : p.Monic := hm.map f
        simpa only [hpm.leadingCoeff,C_1,one_mul] using Polynomial.leadingCoeff_mul_prod_normalizedFactors p

end S93


namespace S93

open Polynomial

private abbrev Biv := ℂ[X][X]

private noncomputable def bivEquiv : Biv ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm).trans
    (MvPolynomial.finSuccEquiv ℂ 1).symm

private lemma bipoly_coeff (P : Biv) (m : Fin 1 →₀ ℕ) (i : ℕ) :
    (bivEquiv P).coeff (m.cons i) = (P.coeff i).coeff (m 0) := by
  rw [← MvPolynomial.finSuccEquiv_coeff_coeff m (bivEquiv P) i]
  simp only [bivEquiv, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, Polynomial.coe_mapAlgEquiv,
    Polynomial.coeff_map]
  change ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm (P.coeff i)).coeff m = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv_symm]
  rfl

private lemma bivTerm_degree (i : ℕ) (m : Fin 1 →₀ ℕ) :
    (m.cons i).degree = i + m 0 := by
  change (m.cons i).sum (fun _ e => e) = _
  rw [Finsupp.sum_cons, Finsupp.sum_fintype]
  · simp
  · simp

private lemma bound_bivTerm (P : Biv) (i j : ℕ) (h : (P.coeff i).coeff j ≠ 0) :
    i+j ≤ (bivEquiv P).totalDegree := by
  let m : Fin 1 →₀ ℕ := Finsupp.single 0 j
  have hp : m.cons i ∈ (bivEquiv P).support := by
    apply MvPolynomial.mem_support_iff.mpr
    rw [bipoly_coeff]
    simpa [m] using h
  have hD := MvPolynomial.le_totalDegree hp
  change (m.cons i).degree ≤ _ at hD
  rw [bivTerm_degree] at hD
  simpa [m] using hD

private lemma linear_eval_bound {d : ℕ} (p : MvPolynomial (Fin d) ℂ)
    (f : Fin d → ℂ[X]) (hf : ∀ i, (f i).natDegree ≤ 1) :
    (MvPolynomial.eval₂ Polynomial.C f p).natDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro s hs
  calc
    _ ≤ (C (p.coeff s)).natDegree + (∏ i ∈ s.support, f i ^ s i).natDegree :=
      natDegree_mul_le
    _ ≤ ∑ i ∈ s.support, (f i ^ s i).natDegree := by
      simp only [natDegree_C, zero_add]
      exact natDegree_prod_le _ _
    _ ≤ ∑ i ∈ s.support, s i := Finset.sum_le_sum fun i _ =>
      by simpa using natDegree_pow_le_of_le (s i) (hf i)
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs


private noncomputable def lineAlg {d : ℕ} (u v : Fin d → ℂ) :
    MvPolynomial (Fin d) ℂ →ₐ[ℂ] ℂ[X] :=
  MvPolynomial.aeval (fun i => C (u i) + X * C (v i))

private lemma lineAlg_apply {d : ℕ} (u v : Fin d → ℂ) (p : MvPolynomial (Fin d) ℂ) :
    lineAlg u v p = along u v p := rfl

private lemma lineAlg_surjective {d : ℕ} (u v : Fin d → ℂ) (hv : v ≠ 0) :
    Function.Surjective (lineAlg u v) := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let a := MvPolynomial.C (v i)⁻¹ * (MvPolynomial.X i - MvPolynomial.C (u i))
  have ha : lineAlg u v a = X := by
    simp only [lineAlg, a, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Polynomial.algebraMap_eq, add_sub_cancel_left]
    rw [mul_comm X (C (v i)),← mul_assoc, ← map_mul, inv_mul_cancel₀ hi, map_one, one_mul]
  have he : (lineAlg u v).comp (Polynomial.aeval a) = AlgHom.id ℂ ℂ[X] := by
    apply Polynomial.algHom_ext
    simp [ha]
  intro p
  exact ⟨Polynomial.aeval a p, DFunLike.congr_fun he p⟩

private lemma lineMap_specialize {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (u v : Fin d → ℂ) (t : ℂ) :
    (F.map (lineAlg u v).toRingHom).map (evalRingHom t) = F.map (MvPolynomial.eval (u+t • v)) := by
  apply Polynomial.ext
  intro i
  rw [coeff_map,coeff_map,coeff_map]
  change ((lineAlg u v) (F.coeff i)).eval t = _
  rw [lineAlg_apply,along_eval]

private noncomputable def fiberDegreeBound {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) : ℕ :=
  (∑ i ∈ F.support, (F.coeff i).totalDegree) + F.natDegree

private lemma bounded_line_factor {d : ℕ} {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hm : F.Monic) (u v : Fin d → ℂ) (Q : ℂ[X][X]) (hQ : Q ∣ F.map (lineAlg u v).toRingHom) :
    ∀ i, (Q.coeff i).natDegree ≤ fiberDegreeBound F := by
  classical
  let P := F.map (lineAlg u v).toRingHom
  have hp : P.Monic := hm.map _
  have hb (i : ℕ) : (P.coeff i).natDegree ≤ ∑ j ∈ F.support, (F.coeff j).totalDegree := by
    have H : (P.coeff i).natDegree ≤ (F.coeff i).totalDegree := by
      change ((F.map (lineAlg u v).toRingHom).coeff i).natDegree ≤ _
      rw [coeff_map]
      change (lineAlg u v (F.coeff i)).natDegree ≤ _
      rw [lineAlg_apply]
      apply linear_eval_bound
      intro j
      apply natDegree_add_le_of_degree_le (by simp)
      exact natDegree_mul_le.trans (by simp)
    apply H.trans
    by_cases h : i ∈ F.support
    · exact Finset.single_le_sum (f := fun j => (F.coeff j).totalDegree) (fun _ _ => Nat.zero_le _) h
    · simp [Polynomial.notMem_support_iff.mp h]
  have hP : (bivEquiv P).totalDegree ≤ fiberDegreeBound F := by
    apply Finset.sup_le
    intro m hm
    rw [← Finsupp.cons_tail m] at hm ⊢
    change (m.tail.cons (m 0)).degree ≤ _
    rw [bivTerm_degree]
    have hn := MvPolynomial.mem_support_iff.mp hm
    rw [bipoly_coeff] at hn
    have hi : m 0 ≤ F.natDegree := by
      have ht : m 0 ≤ P.natDegree := le_natDegree_of_ne_zero (fun hz => hn (by simp [hz]))
      exact ht.trans natDegree_map_le
    have hj := (le_natDegree_of_ne_zero hn).trans (hb (m 0))
    simp only [fiberDegreeBound]
    omega
  have hdiv : bivEquiv Q ∣ bivEquiv P := map_dvd bivEquiv.toRingHom hQ
  have hQtotal := (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdiv
    (by simpa using hp.ne_zero)).trans hP
  intro i
  by_cases h : Q.coeff i = 0
  · simp [h]
  have hc : (Q.coeff i).coeff (Q.coeff i).natDegree ≠ 0 := by
    rwa [coeff_natDegree,leadingCoeff_ne_zero]
  have := (bound_bivTerm Q _ _ hc).trans hQtotal
  omega

private noncomputable def fiberProduct (P : ℂ[X]) (E : ℂ → Prop) : ℂ[X] :=
  haveI := Classical.decPred E
  haveI := Classical.decEq ℂ
  ∏ y ∈ P.roots.toFinset.filter E, (X-C y)

private lemma fiberProduct_monic (P : ℂ[X]) (E : ℂ → Prop) : (fiberProduct P E).Monic := by
  classical
  exact monic_prod_X_sub_C _ _

private lemma monic_separable_eq_root_product {P : ℂ[X]} (hm : P.Monic) (hs : P.Separable) :
    P = ∏ y ∈ P.roots.toFinset, (X-C y) := by
  classical
  change P = (P.roots.toFinset.val.map (fun y => X-C y)).prod
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hs)]
  have hc := (IsAlgClosed.splits P).natDegree_eq_card_roots
  have H := C_leadingCoeff_mul_prod_multiset_X_sub_C hc.symm
  simpa [hm.leadingCoeff] using H.symm

private lemma fiberProduct_pair {P : ℂ[X]} (hm : P.Monic) (hs : P.Separable) (E : ℂ → Prop) :
    fiberProduct P E * fiberProduct P (fun y => ¬ E y) = P := by
  classical
  unfold fiberProduct
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact (monic_separable_eq_root_product hm hs).symm

private lemma fiberProduct_pos {P : ℂ[X]} {E : ℂ → Prop} {y : ℂ}
    (hm : P.Monic) (hy : P.eval y = 0) (he : E y) :
    0 < (fiberProduct P E).natDegree := by
  classical
  unfold fiberProduct
  rw [natDegree_finsetProd_X_sub_C_eq_card]
  exact Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr hy),he⟩⟩

private lemma fiberProduct_eq_of_roots {P Q : ℂ[X]} {E : ℂ → Prop}
    (hp : P.Monic) (hq : Q.Monic) (hs : Q.Separable)
    (hr : ∀ y, Q.eval y = 0 ↔ P.eval y = 0 ∧ E y) :
    fiberProduct P E = Q := by
  classical
  unfold fiberProduct
  rw [monic_separable_eq_root_product hq hs]
  congr 1
  ext y
  simp only [Finset.mem_filter,Multiset.mem_toFinset,mem_roots hp.ne_zero,mem_roots hq.ne_zero,
    IsRoot.def]
  exact (hr y).symm

/-- Labels must be constant among the good points of each irreducible
curve cut out by a factor of a specialized line equation. -/
def LineCompatible {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (D : MvPolynomial (Fin d) ℂ) (E : (Fin d → ℂ) → ℂ → Prop) : Prop :=
  ∀ (u v : Fin d → ℂ), v ≠ 0 →
    ∀ (Q : ℂ[X][X]), Q.Monic → Irreducible Q → Q ∣ F.map (lineAlg u v).toRingHom →
      ∀ (t s y z : ℂ), D.eval (u+t • v) ≠ 0 → D.eval (u+s • v) ≠ 0 →
        (Q.map (evalRingHom t)).eval y = 0 → (Q.map (evalRingHom s)).eval z = 0 →
          (E (u+t • v) y ↔ E (u+s • v) z)

private lemma line_partition {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (hF : F.Monic) (D : MvPolynomial (Fin d) ℂ)
    (hsep : ∀ x, D.eval x ≠ 0 → (F.map (MvPolynomial.eval x)).Separable)
    (E : (Fin d → ℂ) → ℂ → Prop) (hcomp : LineCompatible F D E)
    (u v : Fin d → ℂ) (hv : v ≠ 0) (hgood : ∃ t : ℂ, D.eval (u+t • v) ≠ 0) :
    ∃ L N : ℂ[X][X], L.Monic ∧ N.Monic ∧
      (∀ i, (L.coeff i).natDegree ≤ fiberDegreeBound F) ∧
      (∀ i, (N.coeff i).natDegree ≤ fiberDegreeBound F) ∧
      ∀ t : ℂ, D.eval (u+t • v) ≠ 0 →
        L.map (evalRingHom t) = fiberProduct (F.map (MvPolynomial.eval (u+t • v))) (E (u+t • v)) ∧
        N.map (evalRingHom t) = fiberProduct (F.map (MvPolynomial.eval (u+t • v))) (fun y => ¬ E (u+t • v) y) := by
  classical
  let P := F.map (lineAlg u v).toRingHom
  have hm : P.Monic := hF.map _
  obtain ⟨t,ht⟩ := hgood
  have hp : (P.map (algebraMap ℂ[X] (FractionRing ℂ[X]))).Separable := by
    apply separable_fraction_of_one_specialization P hm (evalRingHom t)
    rw [lineMap_specialize]
    exact hsep _ ht
  obtain ⟨I,Q,hQ,hprod⟩ := monic_factor_decomposition P hm hp
  let sel (i : (FractionRing ℂ[X])[X]) := ∃ t y : ℂ,
    D.eval (u+t • v) ≠ 0 ∧ ((Q i).map (evalRingHom t)).eval y = 0 ∧ E (u+t • v) y
  let L := ∏ i ∈ I.filter sel, Q i
  let N := ∏ i ∈ I.filter (fun i => ¬ sel i), Q i
  have hLN : L * N = P := by
    change (∏ i ∈ I.filter sel,Q i) * (∏ i ∈ I.filter (fun i => ¬ sel i),Q i) = P
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact hprod
  have hL : L.Monic := monic_prod_of_monic _ _ fun i hi => (hQ i (Finset.mem_filter.mp hi).1).1
  have hN : N.Monic := monic_prod_of_monic _ _ fun i hi => (hQ i (Finset.mem_filter.mp hi).1).1
  have hdL : L ∣ P := ⟨N,hLN.symm⟩
  have hdN : N ∣ P := ⟨L,by rw [mul_comm,hLN]⟩
  refine ⟨L,N,hL,hN,bounded_line_factor hF u v L hdL,bounded_line_factor hF u v N hdN,?_⟩
  intro t ht
  let M := F.map (MvPolynomial.eval (u+t • v))
  have hEt : P.map (evalRingHom t) = M := lineMap_specialize F u v t
  have hSM : M.Separable := hsep _ ht
  have hRoot (J : Finset ((FractionRing ℂ[X])[X])) (y : ℂ) :
      ((∏ i ∈ J, Q i).map (evalRingHom t)).eval y = 0 ↔
        ∃ i ∈ J, ((Q i).map (evalRingHom t)).eval y = 0 := by
    change (evalRingHom y) ((∏ i ∈ J, Q i).map (evalRingHom t)) = 0 ↔ _
    rw [Polynomial.map_prod,map_prod,Finset.prod_eq_zero_iff]
    rfl
  have hpRoot (y : ℂ) : M.eval y = 0 ↔ ∃ i ∈ I, ((Q i).map (evalRingHom t)).eval y = 0 := by
    rw [← hEt, ← hprod]
    exact hRoot I y
  have hlabel (i : (FractionRing ℂ[X])[X]) (hi : i ∈ I) (y : ℂ)
      (hy : ((Q i).map (evalRingHom t)).eval y = 0) : sel i ↔ E (u+t • v) y := by
    constructor
    · rintro ⟨s,z,hs,hz,hE⟩
      exact (hcomp u v hv (Q i) (hQ i hi).1 (hQ i hi).2
        (show Q i ∣ P by rw [← hprod]; exact Finset.dvd_prod_of_mem _ hi) s t z y hs ht hz hy).mp hE
    · intro h
      exact ⟨t,y,ht,hy,h⟩
  have hLeft (y : ℂ) : (L.map (evalRingHom t)).eval y = 0 ↔ M.eval y = 0 ∧ E (u+t • v) y := by
    rw [hRoot (I.filter sel) y,hpRoot y]
    constructor
    · rintro ⟨i,hi,hy⟩
      obtain ⟨hI,hS⟩ := Finset.mem_filter.mp hi
      exact ⟨⟨i,hI,hy⟩,(hlabel i hI y hy).mp hS⟩
    · rintro ⟨⟨i,hi,hy⟩,hE⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨hi,(hlabel i hi y hy).mpr hE⟩,hy⟩
  have hRight (y : ℂ) : (N.map (evalRingHom t)).eval y = 0 ↔ M.eval y = 0 ∧ ¬ E (u+t • v) y := by
    rw [hRoot (I.filter (fun i => ¬ sel i)) y,hpRoot y]
    constructor
    · rintro ⟨i,hi,hy⟩
      obtain ⟨hI,hS⟩ := Finset.mem_filter.mp hi
      exact ⟨⟨i,hI,hy⟩,fun h => hS ((hlabel i hI y hy).mpr h)⟩
    · rintro ⟨⟨i,hi,hy⟩,hE⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨hi,fun h => hE ((hlabel i hi y hy).mp h)⟩,hy⟩
  have hsL := hSM.of_dvd (hEt ▸ Polynomial.map_dvd (evalRingHom t) hdL)
  have hsN := hSM.of_dvd (hEt ▸ Polynomial.map_dvd (evalRingHom t) hdN)
  exact ⟨(fiberProduct_eq_of_roots (hF.map _) (hL.map _) hsL hLeft).symm,
    (fiberProduct_eq_of_roots (hF.map _) (hN.map _) hsN hRight).symm⟩

end S93

namespace S93

open Polynomial

theorem label_constant_on_good_roots {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (hF : F.Monic) (hFir : Irreducible F)
    (D : MvPolynomial (Fin d) ℂ) (hD : D ≠ 0)
    (hsep : ∀ x, D.eval x ≠ 0 → (F.map (MvPolynomial.eval x)).Separable)
    (E : (Fin d → ℂ) → ℂ → Prop) (hcomp : LineCompatible F D E)
    {x₀ : Fin d → ℂ} {y₀ : ℂ} (hx₀ : D.eval x₀ ≠ 0)
    (hy₀ : (F.map (MvPolynomial.eval x₀)).eval y₀ = 0) (hE₀ : E x₀ y₀) :
    ∀ x y, D.eval x ≠ 0 → (F.map (MvPolynomial.eval x)).eval y = 0 → E x y := by
  classical
  intro x₁ y₁ hx₁ hy₁
  by_contra hE₁
  let G : Set (Fin d → ℂ) := {x | D.eval x ≠ 0}
  let U (x : Fin d → ℂ) := fiberProduct (F.map (MvPolynomial.eval x)) (E x)
  let V (x : Fin d → ℂ) := fiberProduct (F.map (MvPolynomial.eval x)) (fun y => ¬ E x y)
  let r := (U x₀).natDegree
  let s := (V x₁).natDegree
  have hr : 0 < r := fiberProduct_pos (hF.map _) hy₀ hE₀
  have hs : 0 < s := fiberProduct_pos (hF.map _) hy₁ hE₁
  have hdeg (x y : Fin d → ℂ) (hx : x ∈ G) (hy : y ∈ G) :
      (U x).natDegree = (U y).natDegree ∧ (V x).natDegree = (V y).natDegree := by
    by_cases hxy : x = y
    · simp [hxy]
    let v := y-x
    have hnv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    have h0 : x + (0:ℂ) • v = x := by simp
    have h1 : x + (1:ℂ) • v = y := by simp [v]
    obtain ⟨L,N,hL,hN,_,_,hP⟩ :=
      line_partition F hF D hsep E hcomp x v hnv ⟨0,h0.symm ▸ hx⟩
    obtain ⟨h0L,h0N⟩ := hP 0 (h0.symm ▸ hx)
    obtain ⟨h1L,h1N⟩ := hP 1 (h1.symm ▸ hy)
    rw [h0] at h0L h0N
    rw [h1] at h1L h1N
    change L.map (evalRingHom 0) = U x at h0L
    change N.map (evalRingHom 0) = V x at h0N
    change L.map (evalRingHom 1) = U y at h1L
    change N.map (evalRingHom 1) = V y at h1N
    constructor
    · rw [← h0L,← h1L,hL.natDegree_map,hL.natDegree_map]
    · rw [← h0N,← h1N,hN.natDegree_map,hN.natDegree_map]
  have hU (x : Fin d → ℂ) (hx : x ∈ G) : (U x).Monic ∧ (U x).natDegree = r :=
    ⟨fiberProduct_monic _ _,(hdeg x x₀ hx hx₀).1⟩
  have hV (x : Fin d → ℂ) (hx : x ∈ G) : (V x).Monic ∧ (V x).natDegree = s :=
    ⟨fiberProduct_monic _ _,(hdeg x x₁ hx hx₁).2⟩
  have hUV (x : Fin d → ℂ) (hx : x ∈ G) : U x * V x = F.map (MvPolynomial.eval x) :=
    fiberProduct_pair (hF.map _) (hsep x hx) (E x)
  have hc (u v : Fin d → ℂ) (h : ∃ t : ℂ, u+t • v ∈ G) :
      ∃ L N : ℂ[X][X],
        (∀ i, (L.coeff i).natDegree ≤ fiberDegreeBound F) ∧
        (∀ i, (N.coeff i).natDegree ≤ fiberDegreeBound F) ∧
        ∀ t : ℂ, u+t • v ∈ G →
          L.map (evalRingHom t) = U (u+t • v) ∧ N.map (evalRingHom t) = V (u+t • v) := by
    by_cases hv : v = 0
    · subst v
      refine ⟨(U u).map C,(V u).map C,?_,?_,?_⟩
      · intro i; simp [coeff_map]
      · intro i; simp [coeff_map]
      · intro t _
        have hh : (evalRingHom t).comp C = RingHom.id ℂ := RingHom.ext fun c => eval_C
        simp [Polynomial.map_map,hh]
    · obtain ⟨L,N,_,_,hL,hN,hP⟩ := line_partition F hF D hsep E hcomp u v hv h
      exact ⟨L,N,hL,hN,hP⟩
  have hbad (u v : Fin d → ℂ) (h : ∃ t : ℂ, u+t • v ∈ G) :
      ∃ B : Set ℂ, B.Finite ∧ ∀ t ∉ B, u+t • v ∈ G := by
    let P := along u v D
    have hn : P ≠ 0 := by
      obtain ⟨t,ht⟩ := h
      intro he
      apply ht
      rw [← along_eval]
      simp [P,he]
    refine ⟨{t | P.IsRoot t}, P.finite_setOfPred_isRoot hn, ?_⟩
    intro t ht
    simpa [G,P,IsRoot.def,along_eval] using ht
  have hUline (i : ℕ) : LineData (fiberDegreeBound F) G (fun x => (U x).coeff i) := by
    intro u v h
    obtain ⟨B,hB,hout⟩ := hbad u v h
    obtain ⟨L,_,hL,_,hP⟩ := hc u v h
    refine ⟨B,hB,hout,L.coeff i,hL i,?_⟩
    intro t ht
    have H := congrArg (fun p : ℂ[X] => p.coeff i) (hP t ht).1
    simpa only [coeff_map,coe_evalRingHom] using H
  have hVline (i : ℕ) : LineData (fiberDegreeBound F) G (fun x => (V x).coeff i) := by
    intro u v h
    obtain ⟨B,hB,hout⟩ := hbad u v h
    obtain ⟨_,N,_,hN,hP⟩ := hc u v h
    refine ⟨B,hB,hout,N.coeff i,hN i,?_⟩
    intro t ht
    have H := congrArg (fun p : ℂ[X] => p.coeff i) (hP t ht).2
    simpa only [coeff_map,coe_evalRingHom] using H
  obtain ⟨P,Q,_,_,hPr,hQs,hPQ⟩ := factorization_from_line_coefficients F D hD U V hU hV hUV
    (fun i _ => hUline i) (fun i _ => hVline i)
  rcases hFir.isUnit_or_isUnit hPQ.symm with h | h
  · exact not_isUnit_of_natDegree_pos P (hPr.symm ▸ hr) h
  · exact not_isUnit_of_natDegree_pos Q (hQs.symm ▸ hs) h

end S93



namespace S93

open Polynomial

private theorem extend_point_integral {B : Type v} {A : Type u} [CommRing B] [CommRing A]
    [Algebra ℂ B] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (j : B →ₐ[ℂ] A) (hinj : Function.Injective j) (hint : j.IsIntegral)
    (p : B →ₐ[ℂ] ℂ) : ∃ q : A →ₐ[ℂ] ℂ, q.comp j = p := by
  let : Algebra B A := j.toRingHom.toAlgebra
  let : Algebra.IsIntegral B A := ⟨hint⟩
  let P := RingHom.ker p.toRingHom
  let : P.IsPrime := RingHom.ker_isPrime p.toRingHom
  have H : (⊥ : Ideal A).comap (algebraMap B A) ≤ P := by
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot (algebraMap B A)).mp
      (show Function.Injective (algebraMap B A) from hinj)]
    exact bot_le
  obtain ⟨Q,_,hQ,hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal A) H
  obtain ⟨q,hq⟩ := mo320149_point_over (⟨Q,hQ⟩ : PrimeSpectrum A)
  refine ⟨q,?_⟩
  ext b
  have hb : b - algebraMap ℂ B (p b) ∈ P := by
    change p (b - algebraMap ℂ B (p b)) = 0
    rw [map_sub,p.commutes,Algebra.algebraMap_self_apply,sub_self]
  have hw : j (b - algebraMap ℂ B (p b)) ∈ Q := by
    change b - algebraMap ℂ B (p b) ∈ Q.comap (algebraMap B A)
    rwa [hc]
  have he := RingHom.mem_ker.mp (hq hw)
  change (q.comp j) (b - algebraMap ℂ B (p b)) = 0 at he
  rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_eq_zero] at he
  exact he

private theorem same_point_on_conductor {B : Type v} {A : Type u} [CommRing B] [CommRing A]
    [Algebra ℂ B] [Algebra ℂ A] (j : B →ₐ[ℂ] A)
    (b : B) (hcon : ∀ a : A, ∃ d : B, j d = (j b) * a)
    (e f : A →ₐ[ℂ] ℂ) (hb : e (j b) ≠ 0) (h : e.comp j = f.comp j) : e = f := by
  have hs (d : B) : e (j d) = f (j d) := DFunLike.congr_fun h d
  ext a
  obtain ⟨d,hd⟩ := hcon a
  have hEq := hs d
  rw [hd,map_mul,map_mul,← hs b] at hEq
  exact mul_left_cancel₀ hb hEq

private abbrev PolyBase (d : ℕ) := MvPolynomial (Fin d) ℂ

private noncomputable def rootPoint {d : ℕ} (F : Polynomial (PolyBase d))
    (x : Fin d → ℂ) (y : ℂ) (hy : (F.map (MvPolynomial.eval x)).eval y = 0) :
    AdjoinRoot F →ₐ[ℂ] ℂ :=
  AdjoinRoot.liftAlgHom F (MvPolynomial.aeval x) y ((eval_map _ _).symm.trans hy)

private lemma rootPoint_base {d : ℕ} (F : Polynomial (PolyBase d))
    (x : Fin d → ℂ) (y : ℂ) (hy : (F.map (MvPolynomial.eval x)).eval y = 0) :
    (rootPoint F x y hy).comp (AdjoinRoot.ofAlgHom ℂ F) = MvPolynomial.aeval x := by
  apply AlgHom.ext
  intro p
  change rootPoint F x y hy (AdjoinRoot.of F p) = _
  unfold rootPoint
  exact AdjoinRoot.liftAlgHom_of F (MvPolynomial.aeval x) y _ p

private lemma rootPoint_value {d : ℕ} (F : Polynomial (PolyBase d))
    (x : Fin d → ℂ) (y : ℂ) (hy : (F.map (MvPolynomial.eval x)).eval y = 0) :
    rootPoint F x y hy (AdjoinRoot.root F) = y :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private lemma every_point_from_root {d : ℕ} (F : Polynomial (PolyBase d))
    (e : AdjoinRoot F →ₐ[ℂ] ℂ) :
    ∃ (x : Fin d → ℂ) (y : ℂ) (hy : (F.map (MvPolynomial.eval x)).eval y = 0),
      e = rootPoint F x y hy := by
  let b := e.comp (AdjoinRoot.ofAlgHom ℂ F)
  let x := fun i => b (MvPolynomial.X i)
  let y := e (AdjoinRoot.root F)
  have he := eval_coordinates b
  have hz : (F.map (MvPolynomial.eval x)).eval y = 0 := by
    have H : e.toRingHom (F.eval₂ (AdjoinRoot.of F) (AdjoinRoot.root F)) = 0 := by
      rw [AdjoinRoot.eval₂_root,map_zero]
    rw [Polynomial.hom_eval₂] at H
    change F.eval₂ b.toRingHom y = 0 at H
    have hb : b.toRingHom = MvPolynomial.eval x := by rw [he]; rfl
    rw [hb] at H
    exact (eval_map (MvPolynomial.eval x) y).trans H
  refine ⟨x,y,hz,AdjoinRoot.algHom_ext' ?_ ?_⟩
  · rw [rootPoint_base]
    exact he
  · rw [rootPoint_value]

private lemma factor_root_gives_root {d : ℕ} {F : Polynomial (PolyBase d)}
    {u v : Fin d → ℂ} {Q : ℂ[X][X]} (hdiv : Q ∣ F.map (lineAlg u v).toRingHom)
    {t y : ℂ} (ht : (Q.map (evalRingHom t)).eval y = 0) :
    (F.map (MvPolynomial.eval (u+t • v))).eval y = 0 := by
  rw [← lineMap_specialize]
  rcases hdiv with ⟨W,hW⟩
  rw [hW,Polynomial.map_mul,eval_mul,ht,zero_mul]

private theorem monogenic_core {A : Type u} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] {d : ℕ} (F : Polynomial (PolyBase d))
    (hm : F.Monic) (hi : Irreducible F)
    (j : AdjoinRoot F →ₐ[ℂ] A) (hinj : Function.Injective j) (hint : j.IsIntegral)
    (b : PolyBase d) (hb : b ≠ 0)
    (hcon : ∀ a : A, ∃ z : AdjoinRoot F,
      j z = j (AdjoinRoot.of F b) * a)
    (f g : A →ₐ[ℂ] ℂ) : mo320149_link f g := by
  let res := resultantDerivative F
  have hnres : res ≠ 0 := nonzero_resultant_of_separable_fraction F hm
    (hm.irreducible_iff_irreducible_map_fraction_map.mp hi).separable
  let D := res * b
  have hnD : D ≠ 0 := mul_ne_zero hnres hb
  have hsep (x : Fin d → ℂ) (hx : D.eval x ≠ 0) :
      (F.map (MvPolynomial.eval x)).Separable :=
    separable_specialization_of_resultant F hm (MvPolynomial.eval x)
      (fun he => hx (by simp [D,res,he]))
  let h := j (AdjoinRoot.of F D)
  have hh : h ≠ 0 := by
    intro hz
    have hdeg : 0 < F.degree := natDegree_pos_iff_degree_pos.mp (hm.natDegree_pos_of_not_isUnit hi.not_isUnit)
    apply hnD
    apply AdjoinRoot.of.injective_of_degree_ne_zero hdeg.ne'
    apply hinj
    simpa [h] using hz
  apply mo320149_link_of_basic_open h hh _ f g
  intro f g hf hg
  let E (x : Fin d → ℂ) (y : ℂ) : Prop :=
    ∃ (hy : (F.map (MvPolynomial.eval x)).eval y = 0) (q : A →ₐ[ℂ] ℂ),
      q.comp j = rootPoint F x y hy ∧ mo320149_link f q
  have hbAt (x : Fin d → ℂ) (hD : D.eval x ≠ 0) (y : ℂ)
      (hy : (F.map (MvPolynomial.eval x)).eval y = 0)
      (q : A →ₐ[ℂ] ℂ) (hEq : q.comp j = rootPoint F x y hy) :
      q (j (AdjoinRoot.of F b)) ≠ 0 := by
    have H := DFunLike.congr_fun (congrArg (fun z => z.comp (AdjoinRoot.ofAlgHom ℂ F)) hEq) b
    change q (j (AdjoinRoot.of F b)) = _ at H
    rw [rootPoint_base] at H
    change q (j (AdjoinRoot.of F b)) = b.eval x at H
    rw [H]
    exact fun hb₀ => hD (by simp [D,hb₀])
  have hoAt (x : Fin d → ℂ) (y : ℂ)
      (hy : (F.map (MvPolynomial.eval x)).eval y = 0)
      (q : A →ₐ[ℂ] ℂ) (hEq : q.comp j = rootPoint F x y hy) :
      q h = D.eval x := by
    have H := DFunLike.congr_fun (congrArg (fun z => z.comp (AdjoinRoot.ofAlgHom ℂ F)) hEq) D
    change q h = _ at H
    rw [rootPoint_base] at H
    exact H
  have hCompare (u v : Fin d → ℂ) (hv : v ≠ 0) (Q : ℂ[X][X])
      (hQ : Q.Monic) (hiQ : Irreducible Q) (hdQ : Q ∣ F.map (lineAlg u v).toRingHom)
      (t s y z : ℂ) (ht : D.eval (u+t • v) ≠ 0) (hs : D.eval (u+s • v) ≠ 0)
      (hy : ((Q.map (evalRingHom t))).eval y = 0) (hz : ((Q.map (evalRingHom s))).eval z = 0)
      (hE : E (u+t • v) y) : E (u+s • v) z := by
    obtain ⟨hyF,p,hp,hfp⟩ := hE
    have hzF := factor_root_gives_root hdQ hz
    let x := u+t • v
    let w := u+s • v
    let Y := rootPoint F x y hyF
    let Z := rootPoint F w z hzF
    obtain ⟨q,hq⟩ := extend_point_integral j hinj hint Z
    have hB (a : ℂ) : (Polynomial.aeval a).comp (lineAlg u v) = MvPolynomial.aeval (u+a • v) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply,lineAlg,MvPolynomial.aeval_X,map_add,map_mul,Polynomial.aeval_C,
        Polynomial.aeval_X,Algebra.algebraMap_self_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have hY : Y.comp (AdjoinRoot.ofAlgHom ℂ F) = (Polynomial.aeval t).comp (lineAlg u v) :=
      (rootPoint_base F x y hyF).trans (hB t).symm
    have hZ : Z.comp (AdjoinRoot.ofAlgHom ℂ F) = (Polynomial.aeval s).comp (lineAlg u v) :=
      (rootPoint_base F w z hzF).trans (hB s).symm
    obtain ⟨I,hI,hdI,hIY,hIZ⟩ := mo320149_prime_curve_from_line_factor F (lineAlg u v)
      (lineAlg_surjective u v hv) Q hQ hiQ hdQ Y Z t s hY hZ
      (by rwa [rootPoint_value]) (by rwa [rootPoint_value])
    let : I.IsPrime := hI
    have hlink := mo320149_lift_prime_curve_on_conductor j hinj hint (AdjoinRoot.of F b) hcon
      p q (hbAt x ht y hyF p hp) (hbAt w hs z hzF q hq) I
      (hp.symm ▸ hIY) (hq.symm ▸ hIZ) hdI
    exact ⟨hzF,q,hq,mo320149_link_trans hfp hlink⟩
  have hcompatible : LineCompatible F D E := by
    intro u v hv Q hQ hiQ hdQ t s y z ht hs hy hz
    exact ⟨hCompare u v hv Q hQ hiQ hdQ t s y z ht hs hy hz,
      hCompare u v hv Q hQ hiQ hdQ s t z y hs ht hz hy⟩
  obtain ⟨x,y,hy,he⟩ := every_point_from_root F (f.comp j)
  obtain ⟨w,z,hz,he'⟩ := every_point_from_root F (g.comp j)
  have hfx := hoAt x y hy f he
  have hgw := hoAt w z hz g he'
  have hx : D.eval x ≠ 0 := hfx ▸ hf
  have hw : D.eval w ≠ 0 := hgw ▸ hg
  have hE : E x y := ⟨hy,f,he,Or.inl rfl⟩
  obtain ⟨_,q,hq,hfq⟩ :=
    label_constant_on_good_roots F hm hi D hnD hsep E hcompatible hx hy hE w z hw hz
  have heq : g = q := same_point_on_conductor j (AdjoinRoot.of F b) hcon g q
    (hbAt w hw z hz g he') (he'.trans hq.symm)
  exact heq.symm ▸ hfq

end S93

private theorem mo320149_domain_link {A : Type u} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (f g : A →ₐ[ℂ] ℂ) : mo320149_link f g := by
  obtain ⟨n,j,hjinj,hji⟩ := exists_finite_inj_algHom_of_fg ℂ A
  let B := MvPolynomial (Fin n) ℂ
  let : Algebra B A := j.toRingHom.toAlgebra
  let : IsScalarTower ℂ B A := IsScalarTower.of_algebraMap_eq fun t => (j.commutes t).symm
  let : Module.Finite B A := hji
  let : Algebra.IsIntegral B A := Algebra.IsIntegral.of_finite B A
  let : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hjinj
  let : Module.IsTorsionFree B A := Module.isTorsionFree_iff_algebraMap_injective.mpr hjinj
  obtain ⟨θ,b,hb,hcon⟩ := mo320149_exists_conductor_of_monoGenerator B A
  have hθ : IsIntegral B θ := Algebra.IsIntegral.isIntegral θ
  let F := minpoly B θ
  let B' := Algebra.adjoin B ({θ} : Set A)
  let e : AdjoinRoot F ≃ₐ[B] B' := minpoly.equivAdjoin hθ
  let cB : AdjoinRoot F →ₐ[B] A := B'.val.comp e.toAlgHom
  let c : AdjoinRoot F →ₐ[ℂ] A := cB.restrictScalars ℂ
  have hcinj : Function.Injective c := Subtype.val_injective.comp e.injective
  have hccomp : c.toRingHom.comp (AdjoinRoot.of F) = algebraMap B A := by
    apply RingHom.ext
    intro x
    exact cB.commutes x
  have hci : c.IsIntegral := by
    apply RingHom.IsIntegral.tower_top (AdjoinRoot.of F) c.toRingHom
    rw [hccomp,algebraMap_isIntegral_iff]
    infer_instance
  have hccon (a : A) : ∃ z : AdjoinRoot F, c z = c (AdjoinRoot.of F b) * a := by
    refine ⟨e.symm ⟨_,hcon a⟩,?_⟩
    change (↑(e (e.symm ⟨_,hcon a⟩)) : A) = _
    rw [e.apply_symm_apply, show c (AdjoinRoot.of F b) = algebraMap B A b from cB.commutes b]
  exact S93.monogenic_core F (minpoly.monic hθ) (minpoly.irreducible hθ) c hcinj hci b hb hccon f g

private theorem mo320149_prime_link {A : Type u} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (I : Ideal A) (hI : I.IsPrime) (f g : A →ₐ[ℂ] ℂ)
    (hf : I ≤ RingHom.ker f.toRingHom) (hg : I ≤ RingHom.ker g.toRingHom) :
    mo320149_link f g := by
  let : I.IsPrime := hI
  let : IsDomain (A ⧸ I) := Ideal.Quotient.isDomain I
  let f' := Ideal.Quotient.liftₐ I f (fun a ha ↦ RingHom.mem_ker.mp (hf ha))
  let g' := Ideal.Quotient.liftₐ I g (fun a ha ↦ RingHom.mem_ker.mp (hg ha))
  exact mo320149_link_pullback (Ideal.Quotient.mkₐ ℂ I)
    (Ideal.Quotient.mkₐ_surjective ℂ I) f' g' (mo320149_domain_link f' g')

theorem OMA.solution : type_of% @OMA.S_mo_320149.main := by
  intro A _ _ hfinite hconnected f g
  have hlink : mo320149_link f g :=
    mo320149_components hconnected mo320149_point_over mo320149_prime_link f g
  rcases hlink with rfl | ⟨I, hf, hg, hc, hd⟩
  · obtain ⟨C, hR, hA, ht, hc, hd, c, h, he⟩ := mo320149_same A f
    exact ⟨C, hR, hA, ht, hc, hd, c, h, h, he, he⟩
  · let c := Ideal.Quotient.mkₐ ℂ I
    let f' := Ideal.Quotient.liftₐ I f (fun a ha ↦ RingHom.mem_ker.mp (hf ha))
    let g' := Ideal.Quotient.liftₐ I g (fun a ha ↦ RingHom.mem_ker.mp (hg ha))
    exact ⟨A ⧸ I, inferInstance, inferInstance, Algebra.FiniteType.quotient ℂ I, hc, hd,
      c, f', g', rfl, rfl⟩
