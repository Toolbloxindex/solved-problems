import Claim

open OMA.S_mo_254047
open scoped BigOperators

theorem mo254047_common_translate {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} (basis : Module.Basis ι ℝ V)
    {σ τ : PointedCone ℝ V} (h : σ ≤ τ) (hs : τ.toConvexCone.Salient)
    (hp : IsRationalPolyhedral basis τ) (b b' : latticeDual basis σ) :
    ∃ a a' : latticeDual basis τ, dualInclusion basis h a + b = dualInclusion basis h a' + b' := by
  classical
  obtain ⟨normals, hlat, hτ⟩ := hp
  let W := Submodule.span ℝ (normals : Set (Module.Dual ℝ V))
  have hW : W.dualCoannihilator = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hzero (m : Module.Dual ℝ V) (hm : m ∈ normals) : m x = 0 :=
      (Submodule.mem_dualCoannihilator x).mp hx m (Submodule.subset_span hm)
    have hxτ : x ∈ τ := by
      rw [hτ, PointedCone.mem_dual]
      intro m hm
      change 0 ≤ m x
      rw [hzero m hm]
    have hnxτ : -x ∈ τ := by
      rw [hτ, PointedCone.mem_dual]
      intro m hm
      change 0 ≤ m (-x)
      rw [map_neg, hzero m hm, neg_zero]
    simp only [Submodule.mem_bot]
    by_contra hne
    exact hs x (PointedCone.mem_toConvexCone.mpr hxτ) hne
      (PointedCone.mem_toConvexCone.mpr hnxτ)
  have htop : W = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hW]
    exact Submodule.dualAnnihilator_bot
  let z : Module.Dual ℝ V := b - b'
  obtain ⟨k, _, hz⟩ := Submodule.mem_span_finset.mp (show z ∈ W by rw [htop]; trivial)
  let s : Module.Dual ℝ V := ∑ m ∈ normals, m
  obtain ⟨n, hn⟩ := exists_nat_ge (∑ m ∈ normals, max 0 (-k m))
  have hnormal (x : V) (hx : x ∈ τ) (m : Module.Dual ℝ V) (hm : m ∈ normals) : 0 ≤ m x :=
    PointedCone.mem_dual.mp (hτ ▸ hx) hm
  have hs_lat : s ∈ dualLattice basis := AddSubgroup.sum_mem _ fun m hm => hlat m hm
  have hb_lat : (b : Module.Dual ℝ V) ∈ dualLattice basis := b.property.2
  have hb'_lat : (b' : Module.Dual ℝ V) ∈ dualLattice basis := b'.property.2
  have hs_nonneg (x : V) (hx : x ∈ τ) : 0 ≤ s x := by
    simpa only [s, LinearMap.sum_apply] using Finset.sum_nonneg (hnormal x hx)
  have hbound (m : Module.Dual ℝ V) (hm : m ∈ normals) : 0 ≤ (n : ℝ) + k m := by
    have hle : max 0 (-k m) ≤ ∑ m ∈ normals, max 0 (-k m) :=
      Finset.single_le_sum (fun j _ => le_max_left 0 (-k j)) hm
    have := (le_max_right 0 (-k m)).trans (hle.trans hn)
    linarith
  have hq_nonneg (x : V) (hx : x ∈ τ) : 0 ≤ ((n • s) + z) x := by
    have hsum : 0 ≤ ∑ m ∈ normals, ((n : ℝ) + k m) * m x :=
      Finset.sum_nonneg fun m hm => mul_nonneg (hbound m hm) (hnormal x hx m hm)
    change 0 ≤ n • s x + z x
    rw [← hz]
    simpa only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, s, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul] using hsum
  let a : latticeDual basis τ := ⟨n • s, ⟨PointedCone.mem_dual.mpr (by
    intro x hx
    change 0 ≤ (n • s) x
    exact nsmul_nonneg (hs_nonneg x hx) n), AddSubgroup.nsmul_mem _ hs_lat n⟩⟩
  let a' : latticeDual basis τ := ⟨n • s + z, ⟨PointedCone.mem_dual.mpr hq_nonneg,
    AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ hs_lat n)
      (AddSubgroup.sub_mem _ hb_lat hb'_lat)⟩⟩
  refine ⟨a, a', Subtype.ext ?_⟩
  change n • s + (b : Module.Dual ℝ V) =
    n • s + ((b : Module.Dual ℝ V) - b') + (b' : Module.Dual ℝ V)
  abel
theorem mo254047_mul_coeff_witness {R A : Type*} [CommRing R] [AddCommMonoid A]
    {p q : AddMonoidAlgebra R A} {b : A} (h : (p * q).coeff b ≠ 0) :
    ∃ a c, p.coeff a ≠ 0 ∧ q.coeff c ≠ 0 ∧ a + c = b := by
  classical
  by_contra hw
  apply h
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro c hc
  by_cases he : a + c = b
  · exact (hw ⟨a, c, Finsupp.mem_support_iff.mp ha, Finsupp.mem_support_iff.mp hc, he⟩).elim
  · exact ite_eq_right he

theorem mo254047_shift_coeff {R A : Type*} [CommRing R] [AddCommMonoid A]
    (cancel : ∀ a : A, Function.Injective (fun t => a + t)) (a t : A) (p : AddMonoidAlgebra R A) :
    (AddMonoidAlgebra.single a (1 : R) * p).coeff (a + t) = p.coeff t := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  · simp only [one_mul]
    rw [Finsupp.sum_eq_single t]
    · rw [ite_eq_left rfl]
    · intro b _ hb
      exact ite_eq_right (fun he => hb (cancel a he))
    · simp
  · simp [Finsupp.sum]

theorem mo254047_common_predecessor {R A B : Type*} [CommRing R] [Nontrivial R]
    [AddCommMonoid A] [AddCommMonoid B] (u : A →+ B)
    (cancelA : ∀ a : A, Function.Injective (fun t => a + t))
    (cancelB : ∀ b : B, Function.Injective (fun t => b + t))
    (hu : Function.Injective u) (hf : RingHom.Flat (AddMonoidAlgebra.mapDomainRingHom R u))
    {a a' : A} {b b' : B} (he : u a + b = u a' + b') :
    ∃ c : B, ∃ d d' : A, u d + c = b ∧ u d' + c = b' := by
  classical
  let g := AddMonoidAlgebra.mapDomainRingHom R u
  let := g.toAlgebra
  have hf' : Module.Flat (AddMonoidAlgebra R A) (AddMonoidAlgebra R B) := hf
  let monA : A → AddMonoidAlgebra R A := fun a => AddMonoidAlgebra.single a 1
  let monB : B → AddMonoidAlgebra R B := fun b => AddMonoidAlgebra.single b 1
  have hg (a : A) : g (monA a) = monB (u a) :=
    AddMonoidAlgebra.mapDomain_single
  let f : Fin 2 → AddMonoidAlgebra R A := ![monA a, -monA a']
  let x : Fin 2 → AddMonoidAlgebra R B := ![monB b, monB b']
  have hr : ∑ i, f i • x i = 0 := by
    rw [Fin.sum_univ_two]
    change g (monA a) * monB b + g (-monA a') * monB b' = 0
    rw [map_neg, neg_mul, hg, hg, ← sub_eq_add_neg]
    apply sub_eq_zero.mpr
    change AddMonoidAlgebra.single (u a) (1 : R) * AddMonoidAlgebra.single b 1 =
      AddMonoidAlgebra.single (u a') (1 : R) * AddMonoidAlgebra.single b' 1
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, he]
  obtain ⟨k, p, q, hp, hrel⟩ :=
    (Module.Flat.iff_forall_isTrivialRelation.mp hf') hr
  have hb : monB b = ∑ j, g (p 0 j) * q j := hp 0
  have hbcoeff := congrArg (fun w : AddMonoidAlgebra R B => w.coeff b) hb
  change (AddMonoidAlgebra.single b (1 : R)).coeff b =
    (∑ j, g (p 0 j) * q j).coeff b at hbcoeff
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hbcoeff
  have hex : ∃ j, (g (p 0 j) * q j).coeff b ≠ 0 := by
    by_contra! hn
    exact one_ne_zero (hbcoeff.trans (Finset.sum_eq_zero fun j _ => hn j))
  obtain ⟨j, hj⟩ := hex
  obtain ⟨e, c, hec, _, hbc⟩ := mo254047_mul_coeff_witness hj
  have hmap : (g (p 0 j)).coeff = Finsupp.mapDomain u (p 0 j).coeff :=
    AddMonoidAlgebra.coeff_mapDomain u _
  rw [hmap] at hec
  have her : e ∈ Set.range u := by
    by_contra hn
    exact hec (Finsupp.mapDomain_of_notMem_range _ _ hn)
  obtain ⟨d, rfl⟩ := her
  rw [Finsupp.mapDomain_apply_of_injective hu] at hec
  have hjrel := hrel j
  rw [Fin.sum_univ_two] at hjrel
  change monA a * p 0 j + (-monA a') * p 1 j = 0 at hjrel
  rw [neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hjrel
  have hcoeff : (monA a * p 0 j).coeff (a + d) = (p 0 j).coeff d :=
    mo254047_shift_coeff cancelA a d (p 0 j)
  have hncoeff : (monA a' * p 1 j).coeff (a + d) ≠ 0 := by
    rw [← hjrel, hcoeff]
    exact hec
  obtain ⟨t, d', ht, _, hdd'⟩ := mo254047_mul_coeff_witness hncoeff
  have htt : t = a' := by
    by_contra hn
    exact ht (by
      change (AddMonoidAlgebra.single a' (1 : R)).coeff t = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (Ne.symm hn)])
  subst t
  refine ⟨c, d, d', hbc, ?_⟩
  apply cancelB (u a')
  calc
    u a' + (u d' + c) = u (a' + d') + c := by rw [map_add, add_assoc]
    _ = u (a + d) + c := by rw [hdd']
    _ = u a + b := by rw [map_add, add_assoc, hbc]
    _ = u a' + b' := he

theorem mo254047_submonoid_cancel {G : Type*} [AddCancelCommMonoid G]
    (M : AddSubmonoid G) (a : M) : Function.Injective (fun t : M => a + t) := by
  intro b c he
  apply Subtype.ext
  exact add_left_cancel (congrArg (fun t : M => (t : G)) he)

theorem OMA.solution : OMA.S_mo_254047.claim := by
  intro V _ _ _ basis σ τ _ _ hs hp h hflat
  obtain ⟨R, ringR, nontrivialR, hf⟩ := hflat
  let := ringR
  let := nontrivialR
  have hu : Function.Injective (dualInclusion basis h) := by
    intro a a' he
    apply Subtype.ext
    exact congrArg (fun b : latticeDual basis σ => (b : Module.Dual ℝ V)) he
  constructor
  · intro b b'
    obtain ⟨a, a', he⟩ := mo254047_common_translate basis h hs hp b b'
    exact mo254047_common_predecessor (R := R) (dualInclusion basis h)
      (mo254047_submonoid_cancel (latticeDual basis τ))
      (mo254047_submonoid_cancel (latticeDual basis σ)) hu hf he
  · intro b a a' he
    have hsame : a = a' := hu (mo254047_submonoid_cancel (latticeDual basis σ) b
      (show b + dualInclusion basis h a = b + dualInclusion basis h a' by
        simpa only [add_comm b] using he))
    subst a'
    exact ⟨b, 0, by simp only [map_zero, zero_add], rfl⟩
