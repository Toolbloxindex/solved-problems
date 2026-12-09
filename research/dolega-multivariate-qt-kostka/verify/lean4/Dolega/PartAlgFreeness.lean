import Dolega.PartAlgFreenessCore

/-!
# Global Freeness and Frobenius Character of Collision Algebras (Lemma 4, Part 2)

Frobenius characteristic calculation, `t`-degree bound, and `lemma_4_global_freeness`,
building on the global freeness isomorphism `partAlgFreeIso` and bigrading equivalence
proved in `Dolega.PartAlgFreenessCore`.
-/

open scoped BigOperators TensorProduct
open scoped Classical

namespace Dolega

/-- `frobRep` of a finite direct product (`Pi`) of `S_n`-representations equals the sum of `frobRep`s. -/
lemma frobRep_pi {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (V : J → Type*) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)] [∀ j, Module.Finite ℂ (V j)]
    (ρ : ∀ j, Representation ℂ (Equiv.Perm (Fin n)) (V j)) :
    frobRep (show Representation ℂ (Equiv.Perm (Fin n)) (∀ j, V j) from
      { toFun := fun g =>
          { toFun := fun f j => ρ j g (f j)
            map_add' := fun f₁ f₂ => funext fun j => map_add (ρ j g) (f₁ j) (f₂ j)
            map_smul' := fun c f => funext fun j => map_smul (ρ j g) c (f j) }
        map_one' := LinearMap.ext fun f => funext fun j => by simp
        map_mul' := fun g₁ g₂ => LinearMap.ext fun f => funext fun j => by
          change ρ j (g₁ * g₂) (f j) = ρ j g₁ (ρ j g₂ (f j))
          rw [map_mul]; rfl }) =
      ∑ j : J, frobRep (ρ j) := by
  let ρPi : Representation ℂ (Equiv.Perm (Fin n)) (∀ j, V j) :=
    { toFun := fun g =>
        { toFun := fun f j => ρ j g (f j)
          map_add' := fun f₁ f₂ => funext fun j => map_add (ρ j g) (f₁ j) (f₂ j)
          map_smul' := fun c f => funext fun j => map_smul (ρ j g) c (f j) }
      map_one' := LinearMap.ext fun f => funext fun j => by simp
      map_mul' := fun g₁ g₂ => LinearMap.ext fun f => funext fun j => by
        change ρ j (g₁ * g₂) (f j) = ρ j g₁ (ρ j g₂ (f j))
        rw [map_mul]; rfl }
  have htr : ∀ g : Equiv.Perm (Fin n),
      ρPi.character g = ∑ j : J, (ρ j).character g := fun g => by
    let b : ∀ j, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V j)) ℂ (V j) :=
      fun j => Module.Basis.ofVectorSpace ℂ (V j)
    have : ∀ j, Finite (Module.Basis.ofVectorSpaceIndex ℂ (V j)) :=
      fun j => Module.Finite.finite_basis (b j)
    let _ : ∀ j, Fintype (Module.Basis.ofVectorSpaceIndex ℂ (V j)) :=
      fun j => Fintype.ofFinite _
    change LinearMap.trace ℂ (∀ j, V j) (ρPi g) = ∑ j : J, LinearMap.trace ℂ (V j) (ρ j g)
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basis b), Matrix.trace, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.trace_eq_matrix_trace ℂ (b j), Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp only [Pi.basis_repr, Pi.basis_apply]
    change (b j).repr (ρ j g (Pi.single j (b j i) j)) i = _
    rw [Pi.single_eq_same]
  unfold frobRep frobChar
  change ((n.factorial : ℂ)⁻¹) • ∑ g : Equiv.Perm (Fin n), ρPi.character g • pPerm (K := ℂ) g = _
  simp_rw [htr, Finset.sum_smul]
  rw [Finset.sum_comm, Finset.smul_sum]

/-- `frobRep` of `U ⊗[ℂ] V` with trivial `S_n`-action on `U` equals `dim(U) • frobRep V`. -/
lemma frobRep_tensor_trivial {n : ℕ} {U V : Type*}
    [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) :
    frobRep (show Representation ℂ (Equiv.Perm (Fin n)) (U ⊗[ℂ] V) from
      { toFun := fun g => TensorProduct.map LinearMap.id (ρ g)
        map_one' := by ext u v; simp
        map_mul' := fun g₁ g₂ => by
          ext u v; simp [TensorProduct.map_tmul] }) =
      (Module.finrank ℂ U : ℂ) • frobRep ρ := by
  let ρT : Representation ℂ (Equiv.Perm (Fin n)) (U ⊗[ℂ] V) :=
    { toFun := fun g => TensorProduct.map LinearMap.id (ρ g)
      map_one' := by ext u v; simp
      map_mul' := fun g₁ g₂ => by ext u v; simp [TensorProduct.map_tmul] }
  have htr : ∀ g : Equiv.Perm (Fin n),
      ρT.character g = (Module.finrank ℂ U : ℂ) * ρ.character g := fun g => by
    change LinearMap.trace ℂ (U ⊗[ℂ] V) (TensorProduct.map LinearMap.id (ρ g)) =
      (Module.finrank ℂ U : ℂ) * LinearMap.trace ℂ V (ρ g)
    have ht := LinearMap.congr_fun (LinearMap.congr_fun
      (LinearMap.trace_tensorProduct ℂ U V) LinearMap.id) (ρ g)
    simpa [LinearMap.trace_id] using ht
  unfold frobRep frobChar
  change ((n.factorial : ℂ)⁻¹) • ∑ g : Equiv.Perm (Fin n), ρT.character g • pPerm (K := ℂ) g = _
  simp_rw [htr, mul_smul]
  rw [← Finset.smul_sum, smul_comm]

/-- Direct-sum decomposition of `(baseRingTensorBigrading hr gv).piece q t` into
`∀ k : Fin (q + 1), baseRingDeg hr k.1 ⊗[ℂ] gv.piece (q - k.1) t`. -/
noncomputable def baseRingTensorPieceEquiv {r : ℕ} (hr : 1 ≤ r) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (gv : FinBigradedVec V) (q t : ℕ) :
    ((baseRingTensorBigrading hr gv).piece q t) ≃ₗ[ℂ]
      (∀ k : Fin (q + 1), baseRingDeg hr k.1 ⊗[ℂ] gv.piece (q - k.1) t) := by
  let toF : ((baseRingTensorBigrading hr gv).piece q t) →ₗ[ℂ]
      (∀ k : Fin (q + 1), baseRingDeg hr k.1 ⊗[ℂ] gv.piece (q - k.1) t) :=
    LinearMap.pi fun k =>
      (TensorProduct.map
        ((baseRingComp hr k.1).codRestrict (baseRingDeg hr k.1) (baseRingComp_mem hr k.1))
        ((gv.comp (q - k.1) t).codRestrict (gv.piece (q - k.1) t) (gv.comp_mem (q - k.1) t))).comp
        ((baseRingTensorBigrading hr gv).piece q t).subtype
  let fromF : (∀ k : Fin (q + 1), baseRingDeg hr k.1 ⊗[ℂ] gv.piece (q - k.1) t) →ₗ[ℂ]
      ((baseRingTensorBigrading hr gv).piece q t) :=
    { toFun := fun f =>
        ⟨∑ k : Fin (q + 1), TensorProduct.map (baseRingDeg hr k.1).subtype (gv.piece (q - k.1) t).subtype (f k),
         Submodule.sum_mem _ fun k _ => by
           induction (f k) using TensorProduct.induction_on with
           | zero => rw [map_zero]; exact Submodule.zero_mem _
           | tmul a v =>
             rw [TensorProduct.map_tmul]
             exact Submodule.subset_span ⟨k.1, Nat.lt_succ_iff.mp k.2, a.1, a.2, v.1, v.2, rfl⟩
           | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy⟩
      map_add' := fun f₁ f₂ => Subtype.ext (by simp [Finset.sum_add_distrib])
      map_smul' := fun c f => Subtype.ext (by simp [Finset.smul_sum]) }
  refine LinearEquiv.ofLinearMap toF fromF ?_ ?_
  · apply LinearMap.ext; intro f; funext k
    change TensorProduct.map _ _ (∑ j : Fin (q + 1),
      TensorProduct.map (baseRingDeg hr j.1).subtype (gv.piece (q - j.1) t).subtype (f j)) = f k
    rw [map_sum, Finset.sum_eq_single k]
    · induction (f k) using TensorProduct.induction_on with
      | zero => simp
      | tmul a v =>
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
        congr 1
        · apply Subtype.ext; exact (baseRingComp_of_mem hr a.2).trans (if_pos rfl)
        · apply Subtype.ext; exact (gv.comp_of_mem v.2).trans (if_pos ⟨rfl, rfl⟩)
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    · intro j _ hne
      induction (f j) using TensorProduct.induction_on with
      | zero => simp
      | tmul a v =>
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
        have h0 : (⟨baseRingComp hr k.1 a.1, baseRingComp_mem hr k.1 a.1⟩ : baseRingDeg hr k.1) = 0 :=
          Subtype.ext ((baseRingComp_of_mem hr a.2).trans (if_neg (fun h => hne (Fin.ext h))))
        change (⟨baseRingComp hr k.1 a.1, baseRingComp_mem hr k.1 a.1⟩ : baseRingDeg hr k.1) ⊗ₜ[ℂ] _ = 0
        rw [h0, TensorProduct.zero_tmul]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  · have hcomp : ∀ (k : Fin (q + 1)) (z : BaseRing r ⊗[ℂ] V),
        TensorProduct.map (baseRingDeg hr k.1).subtype (gv.piece (q - k.1) t).subtype
          (TensorProduct.map
            ((baseRingComp hr k.1).codRestrict (baseRingDeg hr k.1) (baseRingComp_mem hr k.1))
            ((gv.comp (q - k.1) t).codRestrict (gv.piece (q - k.1) t) (gv.comp_mem (q - k.1) t)) z) =
        TensorProduct.map (baseRingComp hr k.1) (gv.comp (q - k.1) t) z := fun k z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a v => simp [TensorProduct.map_tmul]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    apply LinearMap.ext; intro ⟨z, hz⟩; apply Subtype.ext
    change ∑ k : Fin (q + 1), TensorProduct.map (baseRingDeg hr k.1).subtype (gv.piece (q - k.1) t).subtype
      (TensorProduct.map _ _ z) = z
    simp_rw [hcomp _ z]
    rw [Fin.sum_univ_eq_sum_range (fun k => TensorProduct.map (baseRingComp hr k) (gv.comp (q - k) t) z)]
    have hself := (baseRingTensorBigrading hr gv).comp_of_mem (q₂ := q) (t₂ := t) hz
    rw [if_pos ⟨rfl, rfl⟩] at hself
    simpa [baseRingTensorBigrading, LinearMap.coe_sum, Finset.sum_apply] using hself

/-- Bounded multi-index of `(q, t)`-degrees summing to `(q, t)`. -/
def PiTensorDegIdx {I : Type*} [Fintype I] [DecidableEq I]
    {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (gv : ∀ i, FinBigradedVec (V i)) (q t : ℕ) : Type _ :=
  {p : (I → ℕ) × (I → ℕ) //
    (∀ i, p.1 i ≤ (gv i).qBound) ∧ (∀ i, p.2 i ≤ (gv i).tBound) ∧
    (∑ i, p.1 i) = q ∧ (∑ i, p.2 i) = t}

noncomputable instance {I : Type*} [Fintype I] [DecidableEq I]
    {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (gv : ∀ i, FinBigradedVec (V i)) (q t : ℕ) :
    Fintype (PiTensorDegIdx gv q t) :=
  let qBox : Finset (I → ℕ) := Fintype.piFinset (fun i => Finset.range ((gv i).qBound + 1))
  let tBox : Finset (I → ℕ) := Fintype.piFinset (fun i => Finset.range ((gv i).tBound + 1))
  Fintype.subtype
    ((qBox.filter (fun qi => ∑ i, qi i = q)) ×ˢ (tBox.filter (fun ti => ∑ i, ti i = t)))
    (fun p => by
      simp only [qBox, tBox, Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range, Nat.lt_succ_iff]
      tauto)

noncomputable instance {I : Type*} [Fintype I] [DecidableEq I]
    {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (gv : ∀ i, FinBigradedVec (V i)) (q t : ℕ) :
    DecidableEq (PiTensorDegIdx gv q t) :=
  Classical.decEq _

/-- Direct-sum decomposition of `(piTensorFinBigradedVec V gv).piece q t` into
`∀ p : PiTensorDegIdx gv q t, ⨂[ℂ] i, (gv i).piece (p.1.1 i) (p.1.2 i)`. -/
noncomputable def piTensorPieceEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (gv : ∀ i, FinBigradedVec (V i)) (q t : ℕ) :
    ((piTensorFinBigradedVec V gv).piece q t) ≃ₗ[ℂ]
      (∀ p : PiTensorDegIdx gv q t,
        ⨂[ℂ] i : I, (gv i).piece (p.1.1 i) (p.1.2 i)) := by
  let qBox : Finset (I → ℕ) := Fintype.piFinset (fun i => Finset.range ((gv i).qBound + 1))
  let tBox : Finset (I → ℕ) := Fintype.piFinset (fun i => Finset.range ((gv i).tBound + 1))
  let toF : ((piTensorFinBigradedVec V gv).piece q t) →ₗ[ℂ]
      (∀ p : PiTensorDegIdx gv q t, ⨂[ℂ] i : I, (gv i).piece (p.1.1 i) (p.1.2 i)) :=
    LinearMap.pi fun p =>
      (PiTensorProduct.map (fun i =>
        ((gv i).comp (p.1.1 i) (p.1.2 i)).codRestrict ((gv i).piece (p.1.1 i) (p.1.2 i))
          ((gv i).comp_mem (p.1.1 i) (p.1.2 i)))).comp
        ((piTensorFinBigradedVec V gv).piece q t).subtype
  let fromF : (∀ p : PiTensorDegIdx gv q t, ⨂[ℂ] i : I, (gv i).piece (p.1.1 i) (p.1.2 i)) →ₗ[ℂ]
      ((piTensorFinBigradedVec V gv).piece q t) :=
    { toFun := fun f =>
        ⟨∑ p : PiTensorDegIdx gv q t, PiTensorProduct.map (fun i => ((gv i).piece (p.1.1 i) (p.1.2 i)).subtype) (f p),
         Submodule.sum_mem _ fun p _ => by
           induction (f p) using PiTensorProduct.induction_on with
           | smul_tprod c v =>
             rw [map_smul, PiTensorProduct.map_tprod]
             refine Submodule.smul_mem _ c (Submodule.subset_span ?_)
             exact ⟨p.1.1, p.1.2, p.2.2.2.1, p.2.2.2.2, fun i => (v i).1, fun i => (v i).2, rfl⟩
           | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy⟩
      map_add' := fun f₁ f₂ => Subtype.ext (by simp [Finset.sum_add_distrib])
      map_smul' := fun c f => Subtype.ext (by simp [Finset.smul_sum]) }
  refine LinearEquiv.ofLinearMap toF fromF ?_ ?_
  · apply LinearMap.ext; intro f; funext p
    change PiTensorProduct.map _ (∑ p' : PiTensorDegIdx gv q t,
      PiTensorProduct.map (fun i => ((gv i).piece (p'.1.1 i) (p'.1.2 i)).subtype) (f p')) = f p
    rw [map_sum, Finset.sum_eq_single p]
    · induction (f p) using PiTensorProduct.induction_on with
      | smul_tprod c v =>
        rw [map_smul, map_smul, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
        congr 1; congr 1; funext i
        apply Subtype.ext
        exact ((gv i).comp_of_mem (v i).2).trans (if_pos ⟨rfl, rfl⟩)
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    · intro p' _ hne
      have hex : ∃ i : I, ¬(p'.1.1 i = p.1.1 i ∧ p'.1.2 i = p.1.2 i) := by
        by_contra hall; push Not at hall
        exact hne (Subtype.ext (Prod.ext (funext fun i => (hall i).1) (funext fun i => (hall i).2)))
      obtain ⟨i₀, hi₀⟩ := hex
      induction (f p') using PiTensorProduct.induction_on with
      | smul_tprod c v =>
        rw [map_smul, map_smul, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
        have h0 : (⟨(gv i₀).comp (p.1.1 i₀) (p.1.2 i₀) (v i₀).1, (gv i₀).comp_mem _ _ _⟩ :
            (gv i₀).piece (p.1.1 i₀) (p.1.2 i₀)) = 0 :=
          Subtype.ext (((gv i₀).comp_of_mem (v i₀).2).trans (if_neg hi₀))
        rw [MultilinearMap.map_coord_zero (PiTensorProduct.tprod ℂ) i₀ h0, smul_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    · intro hnot; exact absurd (Finset.mem_univ p) hnot
  · apply LinearMap.ext; intro ⟨z, hz⟩; apply Subtype.ext
    change ∑ p : PiTensorDegIdx gv q t, PiTensorProduct.map (fun i => ((gv i).piece (p.1.1 i) (p.1.2 i)).subtype)
      (PiTensorProduct.map _ z) = z
    have hcomp : ∀ p : PiTensorDegIdx gv q t,
        PiTensorProduct.map (fun i => ((gv i).piece (p.1.1 i) (p.1.2 i)).subtype)
          (PiTensorProduct.map (fun i =>
            ((gv i).comp (p.1.1 i) (p.1.2 i)).codRestrict ((gv i).piece (p.1.1 i) (p.1.2 i))
              ((gv i).comp_mem (p.1.1 i) (p.1.2 i))) z) =
        PiTensorProduct.map (fun i => (gv i).comp (p.1.1 i) (p.1.2 i)) z := fun p => by
      rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
      rfl
    simp_rw [hcomp]
    have hsum : ∑ p : PiTensorDegIdx gv q t, PiTensorProduct.map (fun i => (gv i).comp (p.1.1 i) (p.1.2 i)) z =
        (piTensorFinBigradedVec V gv).comp q t z := by
      dsimp only [piTensorFinBigradedVec]
      simp only [LinearMap.coe_sum, Finset.sum_apply]
      rw [← Finset.sum_product']
      exact (Finset.sum_subtype
        ((qBox.filter (fun qi => ∑ i, qi i = q)) ×ˢ (tBox.filter (fun ti => ∑ i, ti i = t)))
        (p := fun p : (I → ℕ) × (I → ℕ) =>
          (∀ i, p.1 i ≤ (gv i).qBound) ∧ (∀ i, p.2 i ≤ (gv i).tBound) ∧
          (∑ i, p.1 i) = q ∧ (∑ i, p.2 i) = t)
        (fun p => by
          simp only [qBox, tBox, Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset,
            Finset.mem_range, Nat.lt_succ_iff]
          tauto)
        (fun p => PiTensorProduct.map (fun i => (gv i).comp (p.1 i) (p.2 i)) z)).symm
    rw [hsum, (piTensorFinBigradedVec V gv).comp_of_mem hz, if_pos ⟨rfl, rfl⟩]

/-- Polymorphic `ℂ`-linear equivalence `(G.transfer e).piece q t ≃ₗ[ℂ] G.piece q t`. -/
noncomputable def Bigrading.transferPieceEquiv {r : ℕ} {hr : 1 ≤ r} {M N : Type*}
    [AddCommGroup M] [Module (BaseRing r) M] [Module ℂ M] [IsScalarTower ℂ (BaseRing r) M]
    [AddCommGroup N] [Module (BaseRing r) N] [Module ℂ N] [IsScalarTower ℂ (BaseRing r) N]
    (G : Bigrading hr M) (e : M ≃ₗ[BaseRing r] N) (q t : ℕ) :
    (G.transfer e).piece q t ≃ₗ[ℂ] G.piece q t where
  toFun y := ⟨e.symm y.1, (G.transfer_mem_piece_iff e q t y.1).mp y.2⟩
  invFun x := ⟨e x.1, (G.transfer_mem_piece_iff e q t (e x.1)).mpr (by rw [e.symm_apply_apply]; exact x.2)⟩
  left_inv y := Subtype.ext (e.apply_symm_apply y.1)
  right_inv x := Subtype.ext (e.symm_apply_apply x.1)
  map_add' y₁ y₂ := Subtype.ext (e.symm.map_add y₁.1 y₂.1)
  map_smul' c y := Subtype.ext (by
    change e.symm (c • y.1) = c • e.symm y.1
    rw [← algebraMap_smul (BaseRing r) c y.1, e.symm.map_smul, algebraMap_smul])

/-- Polymorphic `ℂ`-linear equivalence `(Bigrading.pi M G).piece q t ≃ₗ[ℂ] ∀ i, (G i).piece q t`. -/
noncomputable def Bigrading.piPieceEquiv {r : ℕ} {hr : 1 ≤ r} {I : Type*} [Fintype I] [DecidableEq I]
    (M : I → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module (BaseRing r) (M i)]
    [∀ i, Module ℂ (M i)] [∀ i, IsScalarTower ℂ (BaseRing r) (M i)]
    (G : ∀ i, Bigrading hr (M i)) (q t : ℕ) :
    (Bigrading.pi M G).piece q t ≃ₗ[ℂ] (∀ i, (G i).piece q t) where
  toFun f i := ⟨f.1 i, f.2 i⟩
  invFun g := ⟨fun i => (g i).1, fun i => (g i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Polymorphic `ℂ`-linear equivalence swapping two `Pi` binders `(I → J → X j) ≃ₗ[ℂ] (J → I → X j)`. -/
def linearEquivPiComm {I J : Type*} (X : J → Type*)
    [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)] :
    (I → ∀ j, X j) ≃ₗ[ℂ] (∀ j, I → X j) where
  toFun f j i := f i j
  invFun g i j := g j i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Direct `ℂ`-linear equivalence unpacking `(partAlgBigrading H hr lam π).piece q t`
coordinatewise via `partAlgCompIso` without `Pi.addCommMonoid` diamond overhead. -/
noncomputable def partAlgPieceEquivBase {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ) :
    (partAlgBigrading H hr lam π).piece q t ≃ₗ[ℂ]
      (LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
        (baseRingTensorBigrading hr
          (piTensorFinBigradedVec (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
            (fun B => ghFinBigradedVec (blockSum lam B.1)))).piece q t) where
  toFun f L := ⟨(partAlgCompIso H hr lam π L).symm (f.1 L),
    (partAlgBigrading_mem_piece_iff_symm H hr lam π q t f.1).mp f.2 L⟩
  invFun g := ⟨fun L => partAlgCompIso H hr lam π L (g L).1,
    (partAlgBigrading_mem_piece_iff_symm H hr lam π q t _).mpr fun L => by
      rw [(partAlgCompIso H hr lam π L).symm_apply_apply]; exact (g L).2⟩
  left_inv f := Subtype.ext (funext fun L => (partAlgCompIso H hr lam π L).apply_symm_apply (f.1 L))
  right_inv g := funext fun L => Subtype.ext ((partAlgCompIso H hr lam π L).symm_apply_apply (g L).1)
  map_add' x y := funext fun L => Subtype.ext ((partAlgCompIso H hr lam π L).symm.map_add (x.1 L) (y.1 L))
  map_smul' c x := funext fun L =>
    Subtype.ext (LinearMap.map_smul_of_tower (partAlgCompIso H hr lam π L).symm.toLinearMap c (x.1 L))

/-- `ℂ`-linear equivalence unpacking `(partAlgBigrading H hr lam π).piece q t` into
`∀ k : Fin (q + 1), LabelAlloc → baseRingDeg hr k.1 ⊗[ℂ] gvPi.piece (q - k.1) t`. -/
noncomputable def partAlgPieceEquivBaseRingTensor {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ) :
    (partAlgBigrading H hr lam π).piece q t ≃ₗ[ℂ]
      (∀ k : Fin (q + 1), LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
        baseRingDeg hr k.1 ⊗[ℂ]
          (piTensorFinBigradedVec (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
            (fun B => ghFinBigradedVec (blockSum lam B.1))).piece (q - k.1) t) :=
  let e1 := partAlgPieceEquivBase H hr lam π q t
  let e3 := LinearEquiv.piCongrRight (fun _ : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) =>
    baseRingTensorPieceEquiv hr
      (piTensorFinBigradedVec (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
        (fun B => ghFinBigradedVec (blockSum lam B.1))) q t)
  let e4 := linearEquivPiComm
    (I := LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (fun k : Fin (q + 1) => baseRingDeg hr k.1 ⊗[ℂ]
      (piTensorFinBigradedVec (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
        (fun B => ghFinBigradedVec (blockSum lam B.1))).piece (q - k.1) t)
  (e1.trans e3).trans e4

/-- Bigraded `S_n`-representation structure on `PartAlg hr lam π`. -/
noncomputable def partAlgBigradedRep {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) :
    BigradedRep (∑ i : Fin r, (lam i).size) where
  space q t := (partAlgBigrading H hr lam π).piece q t
  finite q t := by
    let gvPi := piTensorFinBigradedVec (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
      (fun B => ghFinBigradedVec (blockSum lam B.1))
    have _ : ∀ k : Fin (q + 1), Module.Finite ℂ (baseRingDeg hr k.1) :=
      fun k => finite_baseRingDeg hr k.1
    have _ : ∀ B : π.parts, ∀ q' t',
        Module.Finite ℂ ((ghFinBigradedVec (blockSum lam B.1)).piece q' t') :=
      fun B q' t' => ghTensorPiece_finite (blockSum lam B.1) q' t'
    have _ : ∀ k : Fin (q + 1), Module.Finite ℂ (gvPi.piece (q - k.1) t) := fun k => by
      let ePi := piTensorPieceEquiv (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
        (fun B => ghFinBigradedVec (blockSum lam B.1)) (q - k.1) t
      have _ : ∀ p : PiTensorDegIdx (fun B : π.parts => ghFinBigradedVec (blockSum lam B.1)) (q - k.1) t,
          Module.Finite ℂ (⨂[ℂ] i : π.parts,
            (ghFinBigradedVec (blockSum lam i.1)).piece (p.1.1 i) (p.1.2 i)) :=
        fun _ => inferInstance
      exact Module.Finite.equiv ePi.symm
    exact Module.Finite.equiv (partAlgPieceEquivBaseRingTensor H hr lam π q t).symm
  rep q t :=
    { toFun := fun g =>
        { toFun := fun f => ⟨partAlgPerm hr lam π g f.1, partAlgPerm_mem_piece H hr lam π g f.2⟩
          map_add' := fun f₁ f₂ => Subtype.ext ((partAlgPerm hr lam π g).map_add f₁.1 f₂.1)
          map_smul' := fun c f => Subtype.ext (partAlgPerm_smul_C hr lam π g c f.1) }
      map_one' := LinearMap.ext fun f => Subtype.ext (partAlgPermHom_one hr lam π f.1)
      map_mul' := fun g₁ g₂ => LinearMap.ext fun f => Subtype.ext (partAlgPermHom_mul hr lam π g₁ g₂ f.1) }

/-- Polymorphic subsingleton helper for `⨂[ℂ] i, W i` when one factor is `Subsingleton`. -/
lemma piTensor_subsingleton_of_exists {I : Type*} [Fintype I] [DecidableEq I]
    (W : I → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (h : ∃ i₀ : I, Subsingleton (W i₀)) :
    Subsingleton (⨂[ℂ] i : I, W i) := by
  obtain ⟨i₀, _⟩ := h
  refine subsingleton_iff.mpr fun x y => ?_
  have h0 : ∀ z : ⨂[ℂ] i : I, W i, z = 0 := fun z => by
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      rw [MultilinearMap.map_coord_zero (PiTensorProduct.tprod ℂ) i₀ (Subsingleton.elim (v i₀) 0), smul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [h0 x, h0 y]

/-- Polymorphic direct-product (`Pi`) representation. -/
noncomputable def piRep {G : Type*} [Group G] {J : Type*}
    (V : J → Type*) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (ρ : ∀ j, Representation ℂ G (V j)) :
    Representation ℂ G (∀ j, V j) where
  toFun g :=
    { toFun := fun f j => ρ j g (f j)
      map_add' := fun f₁ f₂ => funext fun j => map_add (ρ j g) (f₁ j) (f₂ j)
      map_smul' := fun c f => funext fun j => map_smul (ρ j g) c (f j) }
  map_one' := LinearMap.ext fun f => funext fun j => by simp
  map_mul' g₁ g₂ := LinearMap.ext fun f => funext fun j => by
    change ρ j (g₁ * g₂) (f j) = ρ j g₁ (ρ j g₂ (f j))
    rw [map_mul]; rfl

/-- Polymorphic tensor product with a trivial representation on the left factor. -/
noncomputable def tensorTrivialRep {G : Type*} [Group G]
    (U : Type*) [AddCommGroup U] [Module ℂ U]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) :
    Representation ℂ G (U ⊗[ℂ] V) where
  toFun g := TensorProduct.map LinearMap.id (ρ g)
  map_one' := by ext u v; simp
  map_mul' g₁ g₂ := by ext u v; simp [TensorProduct.map_tmul]

/-- Polymorphic subsingleton helper for `A ⊗[ℂ] B` when `B` is `Subsingleton`. -/
lemma tensor_subsingleton_right (A B : Type*) [AddCommMonoid A] [Module ℂ A]
    [AddCommMonoid B] [Module ℂ B] (hB : Subsingleton B) :
    Subsingleton (A ⊗[ℂ] B) := by
  refine subsingleton_iff.mpr fun x y => ?_
  have h0 : ∀ z : A ⊗[ℂ] B, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a v => rw [hB.elim v 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [h0 x, h0 y]

/-- Polymorphic swap `(L → A ⊗[ℂ] B) ≃ₗ[ℂ] (A ⊗[ℂ] (L → B))` given a finite basis of `A`. -/
private noncomputable def piTensorSwapEquiv {L ι : Type*} [Fintype ι]
    {A B : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid B] [Module ℂ B]
    (bA : Module.Basis ι ℂ A) :
    (L → A ⊗[ℂ] B) ≃ₗ[ℂ] (A ⊗[ℂ] (L → B)) where
  toFun f := ∑ idx : ι, bA idx ⊗ₜ[ℂ] (fun l =>
    (TensorProduct.lid ℂ B) (TensorProduct.map (bA.coord idx) LinearMap.id (f l)))
  invFun z l := TensorProduct.map LinearMap.id (LinearMap.proj l) z
  left_inv f := funext fun l => by
    dsimp only
    rw [map_sum]
    have hstep : ∀ w : A ⊗[ℂ] B,
        (∑ idx : ι, bA idx ⊗ₜ[ℂ] (TensorProduct.lid ℂ B)
          (TensorProduct.map (bA.coord idx) LinearMap.id w)) = w := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a v =>
        conv_rhs => rw [← bA.sum_repr a, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
          Module.Basis.coord_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      | add x y hx hy =>
        conv_rhs => rw [← hx, ← hy]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [map_add, map_add, TensorProduct.tmul_add]
    have hsum : (∑ idx : ι, (TensorProduct.map LinearMap.id (LinearMap.proj l))
        (bA idx ⊗ₜ[ℂ] fun l' => (TensorProduct.lid ℂ B)
          (TensorProduct.map (bA.coord idx) LinearMap.id (f l')))) =
        ∑ idx : ι, bA idx ⊗ₜ[ℂ] (TensorProduct.lid ℂ B)
          (TensorProduct.map (bA.coord idx) LinearMap.id (f l)) :=
      Finset.sum_congr rfl fun idx _ => by
        rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.proj_apply]
    rw [hsum, hstep (f l)]
  right_inv z := by
    induction z using TensorProduct.induction_on with
    | zero =>
      refine Finset.sum_eq_zero fun idx _ => ?_
      have h0 : (fun l : L => (TensorProduct.lid ℂ B)
          (TensorProduct.map (bA.coord idx) LinearMap.id
            (TensorProduct.map LinearMap.id (LinearMap.proj l) (0 : A ⊗[ℂ] (L → B))))) = 0 :=
        funext fun l => by simp
      rw [h0, TensorProduct.tmul_zero]
    | tmul a u =>
      conv_rhs => rw [← bA.sum_repr a, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hfun : (fun l : L => (TensorProduct.lid ℂ B)
          (TensorProduct.map (bA.coord idx) LinearMap.id
            (TensorProduct.map LinearMap.id (LinearMap.proj l) (a ⊗ₜ[ℂ] u)))) =
          bA.repr a idx • u := funext fun l => by
        simp [TensorProduct.map_tmul]
      rw [hfun, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add x y hx hy =>
      conv_rhs => rw [← hx, ← hy]
      dsimp only
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [← TensorProduct.tmul_add]
      congr 1; funext l; simp only [map_add, Pi.add_apply]
  map_add' f₁ f₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [← TensorProduct.tmul_add]
    congr 1; funext l; simp only [Pi.add_apply, map_add]
  map_smul' c f := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [← TensorProduct.tmul_smul]
    congr 1; funext l; simp only [Pi.smul_apply, map_smul]

/-- Polymorphic swap `(L → V) ≃ₗ[ℂ] (∀ p : J, L → W p)` given `e : V ≃ₗ[ℂ] (∀ p : J, W p)`. -/
private noncomputable def piPiEquivSwap {L J : Type*} {V : Type*} {W : J → Type*}
    [AddCommMonoid V] [Module ℂ V] [∀ p, AddCommMonoid (W p)] [∀ p, Module ℂ (W p)]
    (e : V ≃ₗ[ℂ] (∀ p : J, W p)) :
    (L → V) ≃ₗ[ℂ] (∀ p : J, L → W p) where
  toFun u p l := e (u l) p
  invFun v l := e.symm (fun p => v p l)
  left_inv u := funext fun l => by simp
  right_inv v := funext fun p => funext fun l => by simp
  map_add' u₁ u₂ := funext fun p => funext fun l => by simp
  map_smul' c u := funext fun p => funext fun l => by simp

/-- Thin wrapper around `ghPiece α q t` preventing `Ideal.Quotient` unfolding during
`PiTensorProduct` typeclass synthesis (definitionally equivalent to `ghPiece α q t`). -/
private structure GhPieceWrap (α : IntPartition) (q t : ℕ) where
  val : ghPiece α q t

private noncomputable instance instAddCommGroupGhPieceWrap (α : IntPartition) (q t : ℕ) :
    AddCommGroup (GhPieceWrap α q t) :=
  Equiv.addCommGroup
    { toFun := GhPieceWrap.val, invFun := GhPieceWrap.mk,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

private noncomputable instance instModuleCGhPieceWrap (α : IntPartition) (q t : ℕ) :
    Module ℂ (GhPieceWrap α q t) :=
  Equiv.module ℂ
    { toFun := GhPieceWrap.val, invFun := GhPieceWrap.mk,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

private noncomputable def ghPieceWrapEquiv (α : IntPartition) (q t : ℕ) :
    ghPiece α q t ≃ₗ[ℂ] GhPieceWrap α q t where
  toFun := GhPieceWrap.mk
  invFun := GhPieceWrap.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable instance instFiniteCGhPieceWrap (α : IntPartition) (q t : ℕ) :
    Module.Finite ℂ (GhPieceWrap α q t) := by
  have _ : Module.Finite ℂ (ghPiece α q t) := ghTensorPiece_finite α q t
  exact Module.Finite.equiv (ghPieceWrapEquiv α q t)

private noncomputable def ghPieceWrapVal (α : IntPartition) (q t : ℕ) :
    GhPieceWrap α q t →ₗ[ℂ] GarsiaHaimanMod α where
  toFun x := x.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def ghPieceWrapRep (α : IntPartition) (q t : ℕ) :
    Representation ℂ (Equiv.Perm (Fin α.size)) (GhPieceWrap α q t) where
  toFun σ :=
    { toFun := fun x => ⟨ghPieceRep α q t σ x.val⟩
      map_add' := fun x y => congrArg GhPieceWrap.mk (map_add (ghPieceRep α q t σ) x.val y.val)
      map_smul' := fun c x => congrArg GhPieceWrap.mk (map_smul (ghPieceRep α q t σ) c x.val) }
  map_one' := LinearMap.ext fun x => congrArg GhPieceWrap.mk (by simp)
  map_mul' σ₁ σ₂ := LinearMap.ext fun x => congrArg GhPieceWrap.mk (by rw [map_mul]; rfl)

private lemma frobRep_ghPieceWrapRep (α : IntPartition) (q t : ℕ) :
    frobRep (ghPieceWrapRep α q t) = frobRep (ghPieceRep α q t) := by
  have _ : Module.Finite ℂ (ghPiece α q t) := ghTensorPiece_finite α q t
  exact frobRep_iso
    { toLinearEquiv := (ghPieceWrapEquiv α q t).symm
      isIntertwining' := fun _ => LinearMap.ext fun _ => rfl }

private structure BaseRingDegWrap {r : ℕ} (hr : 1 ≤ r) (k : ℕ) where
  val : baseRingDeg hr k

private noncomputable instance instAddCommGroupBaseRingDegWrap {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    AddCommGroup (BaseRingDegWrap hr k) :=
  Equiv.addCommGroup
    { toFun := BaseRingDegWrap.val, invFun := BaseRingDegWrap.mk,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

private noncomputable instance instModuleCBaseRingDegWrap {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    Module ℂ (BaseRingDegWrap hr k) :=
  Equiv.module ℂ
    { toFun := BaseRingDegWrap.val, invFun := BaseRingDegWrap.mk,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

private noncomputable def baseRingDegWrapEquiv {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    baseRingDeg hr k ≃ₗ[ℂ] BaseRingDegWrap hr k where
  toFun := BaseRingDegWrap.mk
  invFun := BaseRingDegWrap.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable instance instFiniteCBaseRingDegWrap {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    Module.Finite ℂ (BaseRingDegWrap hr k) := by
  have _ : Module.Finite ℂ (baseRingDeg hr k) := finite_baseRingDeg hr k
  exact Module.Finite.equiv (baseRingDegWrapEquiv hr k)

private abbrev PartAlgDegIdx {r : ℕ} (lam : Fin r → IntPartition) (π : SetPart r) (q' t : ℕ) : Type :=
  PiTensorDegIdx (fun B : π.parts => ghFinBigradedVec (blockSum lam B.1)) q' t

private noncomputable def partAlgIndRep {r : ℕ} (lam : Fin r → IntPartition) (π : SetPart r)
    (q' t : ℕ) (p : PartAlgDegIdx lam π q' t) :
    Representation ℂ (Equiv.Perm (Fin (∑ i : Fin r, (lam i).size)))
      (LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
        ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B)) :=
  indBoxProdRep π (blockSize lam)
    (fun B : π.parts => GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
    (fun B => ghPieceWrapRep (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
    (allocBlockEquiv lam π)

private noncomputable def partAlgRhsRep {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ) :
    Representation ℂ (Equiv.Perm (Fin (∑ i : Fin r, (lam i).size)))
      (∀ k : Fin (q + 1), BaseRingDegWrap hr k.1 ⊗[ℂ]
        (∀ p : PartAlgDegIdx lam π (q - k.1) t,
          LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
            ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))) :=
  piRep
    (fun k : Fin (q + 1) => BaseRingDegWrap hr k.1 ⊗[ℂ]
      (∀ p : PartAlgDegIdx lam π (q - k.1) t,
        LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
          ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B)))
    (fun k => tensorTrivialRep (BaseRingDegWrap hr k.1)
      (piRep
        (fun p : PartAlgDegIdx lam π (q - k.1) t =>
          LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
            ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
        (fun p => partAlgIndRep lam π (q - k.1) t p)))

private noncomputable def partAlgPieceEquivFactor {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ) (k : Fin (q + 1)) :
    (LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
      baseRingDeg hr k.1 ⊗[ℂ]
        (piTensorFinBigradedVec (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
          (fun B => ghFinBigradedVec (blockSum lam B.1))).piece (q - k.1) t) ≃ₗ[ℂ]
    (BaseRingDegWrap hr k.1 ⊗[ℂ]
      (∀ p : PartAlgDegIdx lam π (q - k.1) t,
        LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
          ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))) :=
  (piTensorSwapEquiv (baseRingDegBasis hr k.1)).trans
    (TensorProduct.congr (baseRingDegWrapEquiv hr k.1)
      (piPiEquivSwap
        ((piTensorPieceEquiv
          (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
          (fun B => ghFinBigradedVec (blockSum lam B.1)) (q - k.1) t).trans
          (LinearEquiv.piCongrRight fun p =>
            PiTensorProduct.congr fun B =>
              ghPieceWrapEquiv (blockSum lam B.1) (p.1.1 B) (p.1.2 B)))))

private noncomputable def partAlgPieceEquivRhs {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ) :
    (partAlgBigrading H hr lam π).piece q t ≃ₗ[ℂ]
      (∀ k : Fin (q + 1), BaseRingDegWrap hr k.1 ⊗[ℂ]
        (∀ p : PartAlgDegIdx lam π (q - k.1) t,
          LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
            ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))) :=
  (partAlgPieceEquivBaseRingTensor H hr lam π q t).trans
    (LinearEquiv.piCongrRight (partAlgPieceEquivFactor hr lam π q t))

/-- Polymorphic tensor map of submodule inclusions, avoiding concrete `Ideal.Quotient` `isDefEq`. -/
private noncomputable def piTensorSubtypeMap {I : Type*} [DecidableEq I]
    {V : I → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)]
    (S : ∀ i, Submodule ℂ (V i)) :
    (⨂[ℂ] i : I, S i) →ₗ[ℂ] (⨂[ℂ] i : I, V i) :=
  PiTensorProduct.map (fun i => (S i).subtype)

/-- Polymorphic evaluation of `piRep` of `tensorTrivialRep` of `piRep` on a single generator. -/
private lemma piRep_tensorTrivial_piRep_single {G : Type*} [Group G]
    {K : Type*} [DecidableEq K] (A : K → Type*) [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    (J : K → Type*) [∀ k, DecidableEq (J k)]
    (W : ∀ k, J k → Type*) [∀ k j, AddCommGroup (W k j)] [∀ k j, Module ℂ (W k j)]
    (ρ : ∀ k j, Representation ℂ G (W k j))
    (g : G) (k : K) (a : A k) (j : J k) (w : W k j) :
    piRep (fun k => A k ⊗[ℂ] (∀ j : J k, W k j))
      (fun k => tensorTrivialRep (A k) (piRep (W k) (ρ k))) g
      (Pi.single k (a ⊗ₜ[ℂ] Pi.single j w)) =
    Pi.single k (a ⊗ₜ[ℂ] Pi.single j (ρ k j g w)) := by
  funext k'
  dsimp only [piRep, tensorTrivialRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  by_cases hk' : k = k'
  · rcases hk' with rfl
    rw [Pi.single_eq_same, Pi.single_eq_same, TensorProduct.map_tmul, LinearMap.id_apply]
    congr 1; funext j'
    by_cases hj' : j = j'
    · rcases hj' with rfl; simp
    · simp [Ne.symm hj']
  · rw [Pi.single_eq_of_ne (Ne.symm hk'), Pi.single_eq_of_ne (Ne.symm hk'), map_zero]

private lemma pi_single_sum {α ι : Type*} [DecidableEq α] {β : α → Type*}
    [∀ a, AddCommMonoid (β a)] (s : Finset ι) (a : α) (f : ι → β a) :
    Pi.single a (∑ i ∈ s, f i) = ∑ i ∈ s, Pi.single a (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Pi.single_add, ih]

/-- Polymorphic intertwining reduction to single pure-tensor generators for `piRep`/`tensorTrivialRep`. -/
private lemma piRep_tensorTrivial_piRep_intertwine_of_basis {G : Type*} [Group G]
    {K : Type*} [Fintype K] [DecidableEq K]
    (A : K → Type*) [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    (J : K → Type*) [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {L : Type*} [Fintype L] [DecidableEq L]
    {I : Type*} [Fintype I] [DecidableEq I]
    (W : ∀ k, J k → I → Type*) [∀ k j i, AddCommGroup (W k j i)] [∀ k j i, Module ℂ (W k j i)]
    (ρ : ∀ k j, Representation ℂ G (L → ⨂[ℂ] i : I, W k j i))
    {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (e : (∀ k, A k ⊗[ℂ] (∀ j : J k, L → ⨂[ℂ] i : I, W k j i)) →ₗ[ℂ] M)
    (ψ : M →ₗ[ℂ] M) (g : G)
    (hbasis : ∀ (k : K) (a : A k) (j : J k) (l₀ : L) (v : ∀ i : I, W k j i),
      e (piRep (fun k => A k ⊗[ℂ] (∀ j : J k, L → ⨂[ℂ] i : I, W k j i))
          (fun k => tensorTrivialRep (A k) (piRep _ (ρ k))) g
          (Pi.single k (a ⊗ₜ[ℂ] Pi.single j (Pi.single l₀ (PiTensorProduct.tprod ℂ v))))) =
        ψ (e (Pi.single k (a ⊗ₜ[ℂ] Pi.single j (Pi.single l₀ (PiTensorProduct.tprod ℂ v))))))
    (h : ∀ k, A k ⊗[ℂ] (∀ j : J k, L → ⨂[ℂ] i : I, W k j i)) :
    e (piRep (fun k => A k ⊗[ℂ] (∀ j : J k, L → ⨂[ℂ] i : I, W k j i))
        (fun k => tensorTrivialRep (A k) (piRep _ (ρ k))) g h) =
      ψ (e h) := by
  have hsingle_k : ∀ (k : K) (z : A k ⊗[ℂ] (∀ j : J k, L → ⨂[ℂ] i : I, W k j i)),
      e (piRep (fun k => A k ⊗[ℂ] (∀ j : J k, L → ⨂[ℂ] i : I, W k j i))
          (fun k => tensorTrivialRep (A k) (piRep _ (ρ k))) g (Pi.single k z)) =
        ψ (e (Pi.single k z)) := by
    intro k z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a u =>
      have hu_eq : u = ∑ j : J k, Pi.single j (u j) := (Finset.univ_sum_single u).symm
      rw [hu_eq, TensorProduct.tmul_sum, pi_single_sum, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have huj_eq : u j = ∑ l₀ : L, Pi.single l₀ (u j l₀) := (Finset.univ_sum_single (u j)).symm
      rw [huj_eq, pi_single_sum, TensorProduct.tmul_sum, pi_single_sum, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun l₀ _ => ?_
      induction (u j l₀) using PiTensorProduct.induction_on with
      | smul_tprod c v =>
        rw [Pi.single_smul, Pi.single_smul, TensorProduct.tmul_smul, Pi.single_smul,
          map_smul, map_smul, map_smul, map_smul, hbasis]
      | add x y hx hy =>
        rw [Pi.single_add, Pi.single_add, TensorProduct.tmul_add, Pi.single_add,
          map_add, map_add, map_add, map_add, hx, hy]
    | add x y hx hy =>
      rw [Pi.single_add, map_add, map_add, map_add, map_add, hx, hy]
  have hdecomp : h = ∑ k : K, Pi.single k (h k) := (Finset.univ_sum_single h).symm
  conv_lhs => rw [hdecomp, map_sum, map_sum]
  conv_rhs => rw [hdecomp, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => hsingle_k k (h k)

private lemma baseRingTensorPieceEquiv_symm_val {r : ℕ} (hr : 1 ≤ r) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (gv : FinBigradedVec V) (q t : ℕ)
    (f : ∀ k : Fin (q + 1), baseRingDeg hr k.1 ⊗[ℂ] gv.piece (q - k.1) t) :
    ((baseRingTensorPieceEquiv hr gv q t).symm f).1 =
      ∑ k : Fin (q + 1), TensorProduct.map (baseRingDeg hr k.1).subtype (gv.piece (q - k.1) t).subtype (f k) :=
  rfl

private lemma piTensorPieceEquiv_symm_val {I : Type*} [Fintype I] [DecidableEq I]
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (gv : ∀ i, FinBigradedVec (V i)) (q t : ℕ)
    (f : ∀ p : PiTensorDegIdx gv q t, ⨂[ℂ] i : I, (gv i).piece (p.1.1 i) (p.1.2 i)) :
    ((piTensorPieceEquiv V gv q t).symm f).1 =
      ∑ p : PiTensorDegIdx gv q t, piTensorSubtypeMap (fun i => (gv i).piece (p.1.1 i) (p.1.2 i)) (f p) :=
  rfl

private lemma piTensorSwap_congr_symm_apply {L ι J : Type*} [Fintype ι]
    {A A' V : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid A'] [Module ℂ A']
    [AddCommMonoid V] [Module ℂ V]
    {W : J → Type*} [∀ p, AddCommMonoid (W p)] [∀ p, Module ℂ (W p)]
    (bA : Module.Basis ι ℂ A) (eA : A ≃ₗ[ℂ] A') (e : V ≃ₗ[ℂ] (∀ p : J, W p))
    (a : A') (u : ∀ p : J, L → W p) (l : L) :
    ((piTensorSwapEquiv bA).trans
      (TensorProduct.congr eA (piPiEquivSwap e))).symm (a ⊗ₜ[ℂ] u) l =
    eA.symm a ⊗ₜ[ℂ] e.symm (fun p => u p l) := by
  rw [LinearEquiv.symm_trans_apply, TensorProduct.congr_symm, TensorProduct.congr_tmul]
  change TensorProduct.map LinearMap.id (LinearMap.proj (R := ℂ) (φ := fun _ : L => V) l)
    (eA.symm a ⊗ₜ[ℂ] (piPiEquivSwap e).symm u) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.proj_apply]
  rfl

private lemma partAlgPieceEquivBaseRingTensor_symm_val {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ)
    (f : ∀ k : Fin (q + 1), LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
      baseRingDeg hr k.1 ⊗[ℂ]
        (piTensorFinBigradedVec (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
          (fun B => ghFinBigradedVec (blockSum lam B.1))).piece (q - k.1) t)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    ((partAlgPieceEquivBaseRingTensor H hr lam π q t).symm f).1 L =
      partAlgCompIso H hr lam π L
        (∑ k : Fin (q + 1), TensorProduct.map (baseRingDeg hr k.1).subtype
          ((piTensorFinBigradedVec (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
            (fun B => ghFinBigradedVec (blockSum lam B.1))).piece (q - k.1) t).subtype (f k L)) :=
  rfl

/-- Polymorphic evaluation of the composed RHS equivalence on a single generator. -/
private lemma piTensorBaseRingPiece_rhs_symm_eval {r : ℕ} (hr : 1 ≤ r)
    {I L : Type*} [Fintype I] [DecidableEq I]
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (gv : ∀ i, FinBigradedVec (V i))
    (A' : ℕ → Type*) [∀ k, AddCommGroup (A' k)] [∀ k, Module ℂ (A' k)]
    (eA : ∀ k, baseRingDeg hr k ≃ₗ[ℂ] A' k)
    (W : I → ℕ → ℕ → Type*) [∀ i q' t', AddCommGroup (W i q' t')] [∀ i q' t', Module ℂ (W i q' t')]
    (eW : ∀ i q' t', (gv i).piece q' t' ≃ₗ[ℂ] W i q' t')
    (q t : ℕ) (k : Fin (q + 1)) (a : A' k.1) (p : PiTensorDegIdx gv (q - k.1) t)
    (w : L → ⨂[ℂ] i : I, W i (p.1.1 i) (p.1.2 i)) (l : L) :
    (∑ k' : Fin (q + 1), TensorProduct.map (baseRingDeg hr k'.1).subtype
      ((piTensorFinBigradedVec V gv).piece (q - k'.1) t).subtype
      (((piTensorSwapEquiv (baseRingDegBasis hr k'.1)).trans
        (TensorProduct.congr (eA k'.1)
          (piPiEquivSwap ((piTensorPieceEquiv V gv (q - k'.1) t).trans
            (LinearEquiv.piCongrRight fun p' =>
              PiTensorProduct.congr fun i => eW i (p'.1.1 i) (p'.1.2 i)))))).symm
        ((Pi.single k (a ⊗ₜ[ℂ] Pi.single p w) :
          ∀ k'' : Fin (q + 1), A' k''.1 ⊗[ℂ]
            (∀ p' : PiTensorDegIdx gv (q - k''.1) t,
              L → ⨂[ℂ] i : I, W i (p'.1.1 i) (p'.1.2 i))) k') l)) =
    ((eA k.1).symm a).1 ⊗ₜ[ℂ] PiTensorProduct.map
      (fun i => ((gv i).piece (p.1.1 i) (p.1.2 i)).subtype.comp (eW i (p.1.1 i) (p.1.2 i)).symm.toLinearMap)
      (w l) := by
  rw [Finset.sum_eq_single k]
  · rw [Pi.single_eq_same, piTensorSwap_congr_symm_apply, TensorProduct.map_tmul]
    congr 1
    let u0 : ∀ p' : PiTensorDegIdx gv (q - k.1) t,
        L → ⨂[ℂ] i : I, W i (p'.1.1 i) (p'.1.2 i) := Pi.single p w
    change ((piTensorPieceEquiv V gv (q - k.1) t).symm
      (fun p' => (PiTensorProduct.congr fun i => eW i (p'.1.1 i) (p'.1.2 i)).symm (u0 p' l))).1 = _
    rw [piTensorPieceEquiv_symm_val, Finset.sum_eq_single p]
    · dsimp only [u0]
      rw [Pi.single_eq_same]
      induction (w l) using PiTensorProduct.induction_on with
      | smul_tprod c v =>
        rw [map_smul, map_smul, map_smul]
        congr 1
        have hcongr : (PiTensorProduct.congr fun i => eW i (p.1.1 i) (p.1.2 i)).symm
            (PiTensorProduct.tprod ℂ v) =
            PiTensorProduct.tprod ℂ (fun i => (eW i (p.1.1 i) (p.1.2 i)).symm (v i)) := by
          rw [LinearEquiv.symm_apply_eq, PiTensorProduct.congr_tprod]
          congr 1; funext i; exact ((eW i (p.1.1 i) (p.1.2 i)).apply_symm_apply (v i)).symm
        rw [hcongr, piTensorSubtypeMap, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
        rfl
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    · intro p' _ hne
      dsimp only [u0]
      rw [Pi.single_eq_of_ne hne, Pi.zero_apply, map_zero, map_zero]
    · intro hnot; exact absurd (Finset.mem_univ p) hnot
  · intro k' _ hne
    rw [Pi.single_eq_of_ne hne, map_zero, Pi.zero_apply, map_zero]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

/-- Polymorphic evaluation of `indBoxProdRep` on `Pi.single L₀ (tprod v)` at the matching allocation. -/
private lemma indBoxProdRep_single_tprod_eq {r n : ℕ} (π : SetPart r) (s : Finset (Fin r) → ℕ)
    (W : π.parts → Type) [∀ B, AddCommGroup (W B)] [∀ B, Module ℂ (W B)] [∀ B, Module.Finite ℂ (W B)]
    (ρ : ∀ B, Representation ℂ (Equiv.Perm (Fin (s B.1))) (W B))
    (e : ∀ L : LabelAlloc π s n, ∀ B : π.parts, Fin (s B.1) ≃ L.1 B)
    (g : Equiv.Perm (Fin n)) (L₀ L : LabelAlloc π s n) (v : ∀ B : π.parts, W B)
    (hL : actLabelAlloc g⁻¹ L = L₀) :
    indBoxProdRep π s W ρ e g (Pi.single L₀ (PiTensorProduct.tprod ℂ v)) L =
      PiTensorProduct.tprod ℂ (fun B : π.parts =>
        ρ B (((e L₀ B).trans
          ({ toFun := fun x => ⟨g x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
             invFun := fun y => ⟨g⁻¹ y.1, by
               obtain ⟨z, hz, hgz⟩ := Finset.mem_map.mp y.2
               have : g⁻¹ y.1 = z := by rw [← hgz]; simp
               rwa [this]⟩
             left_inv := fun x => Subtype.ext (by simp)
             right_inv := fun y => Subtype.ext (by simp) } : L₀.1 B ≃ (actLabelAlloc g L₀).1 B)).trans
          (e (actLabelAlloc g L₀) B).symm) (v B)) := by
  dsimp only [indBoxProdRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  have htr : ∀ (M : LabelAlloc π s n) (hM : M = L₀),
      PiTensorProduct.map (fun B => ρ B
        (((e M B).trans
          ({ toFun := fun x => ⟨g x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
             invFun := fun y => ⟨g⁻¹ y.1, by
               obtain ⟨z, hz, hgz⟩ := Finset.mem_map.mp y.2
               have : g⁻¹ y.1 = z := by rw [← hgz]; simp
               rwa [this]⟩
             left_inv := fun x => Subtype.ext (by simp)
             right_inv := fun y => Subtype.ext (by simp) } : M.1 B ≃ (actLabelAlloc g M).1 B)).trans
          (e (actLabelAlloc g M) B).symm))
        ((Pi.single L₀ (PiTensorProduct.tprod ℂ v) : LabelAlloc π s n → ⨂[ℂ] B : π.parts, W B) M) =
      PiTensorProduct.tprod ℂ (fun B => ρ B
        (((e L₀ B).trans
          ({ toFun := fun x => ⟨g x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
             invFun := fun y => ⟨g⁻¹ y.1, by
               obtain ⟨z, hz, hgz⟩ := Finset.mem_map.mp y.2
               have : g⁻¹ y.1 = z := by rw [← hgz]; simp
               rwa [this]⟩
             left_inv := fun x => Subtype.ext (by simp)
             right_inv := fun y => Subtype.ext (by simp) } : L₀.1 B ≃ (actLabelAlloc g L₀).1 B)).trans
          (e (actLabelAlloc g L₀) B).symm) (v B)) := by
    rintro _ rfl
    rw [Pi.single_eq_same, PiTensorProduct.map_tprod]
  exact htr _ hL

/-- Polymorphic evaluation of `indBoxProdRep` on `Pi.single L₀ u` off support. -/
private lemma indBoxProdRep_single_eq_zero {r n : ℕ} (π : SetPart r) (s : Finset (Fin r) → ℕ)
    (W : π.parts → Type) [∀ B, AddCommGroup (W B)] [∀ B, Module ℂ (W B)] [∀ B, Module.Finite ℂ (W B)]
    (ρ : ∀ B, Representation ℂ (Equiv.Perm (Fin (s B.1))) (W B))
    (e : ∀ L : LabelAlloc π s n, ∀ B : π.parts, Fin (s B.1) ≃ L.1 B)
    (g : Equiv.Perm (Fin n)) (L₀ L : LabelAlloc π s n) (u : ⨂[ℂ] B : π.parts, W B)
    (hL : actLabelAlloc g⁻¹ L ≠ L₀) :
    indBoxProdRep π s W ρ e g (Pi.single L₀ u) L = 0 := by
  dsimp only [indBoxProdRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Pi.single_eq_of_ne hL, map_zero]

private lemma partAlgPerm_apply {r : ℕ} (hr : 1 ≤ r) (lam : Fin r → IntPartition) (π : SetPart r)
    (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size))) (f : PartAlg hr lam π)
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    partAlgPerm hr lam π g f L =
      piTensorProductMapAlgHom (fun B : π.parts =>
        (procesiRelabel (blockTautAlgBasis hr lam B.1)
          ((allocBlockEquiv lam π (actLabelAlloc g⁻¹ L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          (genLabelEquiv g L B)).toAlgHom)
        (f (actLabelAlloc g⁻¹ L)) :=
  rfl

private lemma ghPieceRep_val (α : IntPartition) (q t : ℕ)
    (σ : Equiv.Perm (Fin α.size)) (x : ghPiece α q t) :
    (ghPieceRep α q t σ x).1 =
      procesiRelabel (monomialTautAlgBasis α) (cellsEquivFin α) (cellsEquivFin α) σ x.1 :=
  rfl

private lemma linearEquiv_trans_piCongrRight_symm {K : Type*} {A : Type*} {B C : K → Type*}
    [AddCommMonoid A] [Module ℂ A] [∀ k, AddCommMonoid (B k)] [∀ k, Module ℂ (B k)]
    [∀ k, AddCommMonoid (C k)] [∀ k, Module ℂ (C k)]
    (e₁ : A ≃ₗ[ℂ] (∀ k, B k)) (e₂ : ∀ k, B k ≃ₗ[ℂ] C k) (x : ∀ k, C k) :
    (e₁.trans (LinearEquiv.piCongrRight e₂)).symm x = e₁.symm (fun k => (e₂ k).symm (x k)) :=
  rfl

private lemma linearEquiv_map_zero_fast {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    (e : M ≃ₗ[R] N) : e 0 = 0 :=
  map_zero e

private lemma algHom_map_zero_fast {R A B : Type*} [CommSemiring R]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) : φ 0 = 0 :=
  map_zero φ

private lemma algHom_map_smul_fast {R A B : Type*} [CommSemiring R]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) (c : R) (x : A) : φ (c • x) = c • φ x :=
  map_smul φ c x

private lemma partAlgPieceEquivRhs_symm_eq {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ)
    (x : ∀ k : Fin (q + 1), BaseRingDegWrap hr k.1 ⊗[ℂ]
      (∀ p : PartAlgDegIdx lam π (q - k.1) t,
        LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
          ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))) :
    (partAlgPieceEquivRhs H hr lam π q t).symm x =
      (partAlgPieceEquivBaseRingTensor H hr lam π q t).symm
        (fun k => (partAlgPieceEquivFactor hr lam π q t k).symm (x k)) :=
  linearEquiv_trans_piCongrRight_symm (partAlgPieceEquivBaseRingTensor H hr lam π q t)
    (partAlgPieceEquivFactor hr lam π q t) x

private lemma partAlgPieceEquivRhs_symm_eval {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ)
    (k : Fin (q + 1)) (a : BaseRingDegWrap hr k.1) (p : PartAlgDegIdx lam π (q - k.1) t)
    (w : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
      ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
    (L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size)) :
    ((partAlgPieceEquivRhs H hr lam π q t).symm (Pi.single k (a ⊗ₜ[ℂ] Pi.single p w))).1 L =
      partAlgCompIso H hr lam π L
        (a.val.1 ⊗ₜ[ℂ] PiTensorProduct.map
          (fun B : π.parts => ghPieceWrapVal (blockSum lam B.1) (p.1.1 B) (p.1.2 B)) (w L)) :=
  (congrArg (fun z => z.1 L) (partAlgPieceEquivRhs_symm_eq H hr lam π q t _)).trans
    ((partAlgPieceEquivBaseRingTensor_symm_val H hr lam π q t _ L).trans
      (congrArg (partAlgCompIso H hr lam π L)
        (piTensorBaseRingPiece_rhs_symm_eval hr
          (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
          (fun B => ghFinBigradedVec (blockSum lam B.1))
          (fun k' => BaseRingDegWrap hr k')
          (fun k' => baseRingDegWrapEquiv hr k')
          (fun B q' t' => GhPieceWrap (blockSum lam B.1) q' t')
          (fun B q' t' => ghPieceWrapEquiv (blockSum lam B.1) q' t')
          q t k a p w L)))

private lemma partAlgPieceEquivRhs_intertwine_block {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ)
    (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size)))
    (k : Fin (q + 1)) (p : PartAlgDegIdx lam π (q - k.1) t)
    (L₀ L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (v : ∀ B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
    (hL : actLabelAlloc g⁻¹ L = L₀) (hL_act : actLabelAlloc g L₀ = L) (B : π.parts) :
    procesiRelabel (blockTautAlgBasis hr lam B.1) (cellsEquivFin (blockSum lam B.1))
        ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
        (allocBlockEquiv lam π L B)
        (blockProcesiSec H hr lam B.1
          (ghPieceRep (blockSum lam B.1) (p.1.1 B) (p.1.2 B)
            (((allocBlockEquiv lam π L₀ B).trans
              ({ toFun := fun x => ⟨g x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
                 invFun := fun y => ⟨g⁻¹ y.1, by
                   obtain ⟨z, hz, hgz⟩ := Finset.mem_map.mp y.2
                   have : g⁻¹ y.1 = z := by rw [← hgz]; simp
                   rwa [this]⟩
                 left_inv := fun x => Subtype.ext (by simp)
                 right_inv := fun y => Subtype.ext (by simp) } : L₀.1 B ≃ (actLabelAlloc g L₀).1 B)).trans
              (allocBlockEquiv lam π (actLabelAlloc g L₀) B).symm) (v B).val).1) =
      (procesiRelabel (blockTautAlgBasis hr lam B.1)
          ((allocBlockEquiv lam π (actLabelAlloc g⁻¹ L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          (genLabelEquiv g L B)).toAlgHom
        (procesiRelabel (blockTautAlgBasis hr lam B.1) (cellsEquivFin (blockSum lam B.1))
          ((allocBlockEquiv lam π (actLabelAlloc g⁻¹ L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          (allocBlockEquiv lam π (actLabelAlloc g⁻¹ L) B)
          (blockProcesiSec H hr lam B.1 (v B).val.1)) := by
  rw [AlgEquiv.coe_toAlgHom, procesiRelabel_trans, ghPieceRep_val,
    blockProcesiSec_procesiRelabel, procesiRelabel_trans]
  have heq_perm : (((allocBlockEquiv lam π L₀ B).trans
      ({ toFun := fun x => ⟨g x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
         invFun := fun y => ⟨g⁻¹ y.1, by
           obtain ⟨z, hz, hgz⟩ := Finset.mem_map.mp y.2
           have : g⁻¹ y.1 = z := by rw [← hgz]; simp
           rwa [this]⟩
         left_inv := fun x => Subtype.ext (by simp)
         right_inv := fun y => Subtype.ext (by simp) } : L₀.1 B ≃ (actLabelAlloc g L₀).1 B)).trans
      (allocBlockEquiv lam π (actLabelAlloc g L₀) B).symm).trans (allocBlockEquiv lam π L B) =
      (allocBlockEquiv lam π (actLabelAlloc g⁻¹ L) B).trans (genLabelEquiv g L B) := by
    ext i
    have hsub : ∀ (M₁ M₂ : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
        (hM : M₁ = M₂) (j : Fin (blockSize lam B.1)),
        (allocBlockEquiv lam π M₁ B j).1 = (allocBlockEquiv lam π M₂ B j).1 := by
      rintro M₁ _ rfl _; rfl
    have hsub_inv : ∀ (M₁ M₂ : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
        (hM : M₁ = M₂) (y : Fin (∑ i : Fin r, (lam i).size))
        (h₁ : y ∈ M₁.1 B) (h₂ : y ∈ M₂.1 B),
        (allocBlockEquiv lam π M₁ B).symm ⟨y, h₁⟩ =
          (allocBlockEquiv lam π M₂ B).symm ⟨y, h₂⟩ := by
      rintro M₁ _ rfl _ _ _; rfl
    simp only [Equiv.trans_apply, Equiv.coe_fn_mk, genLabelEquiv]
    rw [hsub_inv (actLabelAlloc g L₀) L hL_act _ _
      (by rw [← hL_act]; exact Finset.mem_map.mpr ⟨_, (allocBlockEquiv lam π L₀ B i).2, rfl⟩)]
    simp only [Equiv.apply_symm_apply]
    exact congrArg (fun x => (g x).1) (hsub L₀ (actLabelAlloc g⁻¹ L) hL.symm i)
  rw [heq_perm]

private lemma partAlgPieceEquivRhs_intertwine_on {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ)
    (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size)))
    (k : Fin (q + 1)) (a : BaseRingDegWrap hr k.1) (p : PartAlgDegIdx lam π (q - k.1) t)
    (L₀ L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (v : ∀ B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
    (hL : actLabelAlloc g⁻¹ L = L₀) :
    partAlgCompIso H hr lam π L
      (a.val.1 ⊗ₜ[ℂ] PiTensorProduct.map
        (fun B : π.parts => ghPieceWrapVal (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
        (partAlgIndRep lam π (q - k.1) t p g (Pi.single L₀ (PiTensorProduct.tprod ℂ v)) L)) =
    piTensorProductMapAlgHom (fun B : π.parts =>
        (procesiRelabel (blockTautAlgBasis hr lam B.1)
          ((allocBlockEquiv lam π (actLabelAlloc g⁻¹ L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          (genLabelEquiv g L B)).toAlgHom)
      (partAlgCompIso H hr lam π (actLabelAlloc g⁻¹ L)
        (a.val.1 ⊗ₜ[ℂ] PiTensorProduct.map
          (fun B : π.parts => ghPieceWrapVal (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
          ((Pi.single L₀ (PiTensorProduct.tprod ℂ v) :
            LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
              ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
            (actLabelAlloc g⁻¹ L)))) := by
  have hlhs_w : partAlgIndRep lam π (q - k.1) t p g (Pi.single L₀ (PiTensorProduct.tprod ℂ v)) L =
      PiTensorProduct.tprod ℂ (fun B : π.parts =>
        ghPieceWrapRep (blockSum lam B.1) (p.1.1 B) (p.1.2 B)
          (((allocBlockEquiv lam π L₀ B).trans
            ({ toFun := fun x => ⟨g x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
               invFun := fun y => ⟨g⁻¹ y.1, by
                 obtain ⟨z, hz, hgz⟩ := Finset.mem_map.mp y.2
                 have : g⁻¹ y.1 = z := by rw [← hgz]; simp
                 rwa [this]⟩
               left_inv := fun x => Subtype.ext (by simp)
               right_inv := fun y => Subtype.ext (by simp) } : L₀.1 B ≃ (actLabelAlloc g L₀).1 B)).trans
            (allocBlockEquiv lam π (actLabelAlloc g L₀) B).symm) (v B)) :=
    indBoxProdRep_single_tprod_eq π (blockSize lam)
      (fun B : π.parts => GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
      (fun B => ghPieceWrapRep (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
      (allocBlockEquiv lam π) g L₀ L v hL
  have hL_act : actLabelAlloc g L₀ = L := by
    rw [← hL]; apply Subtype.ext; funext B; ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
    · intro hx; exact ⟨g⁻¹ x, ⟨x, hx, rfl⟩, by simp⟩
  have hlhs_arg : PiTensorProduct.map
        (fun B : π.parts => ghPieceWrapVal (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
        (partAlgIndRep lam π (q - k.1) t p g (Pi.single L₀ (PiTensorProduct.tprod ℂ v)) L) =
      PiTensorProduct.tprod ℂ (fun B : π.parts =>
        (ghPieceRep (blockSum lam B.1) (p.1.1 B) (p.1.2 B)
          (((allocBlockEquiv lam π L₀ B).trans
            ({ toFun := fun x => ⟨g x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
               invFun := fun y => ⟨g⁻¹ y.1, by
                 obtain ⟨z, hz, hgz⟩ := Finset.mem_map.mp y.2
                 have : g⁻¹ y.1 = z := by rw [← hgz]; simp
                 rwa [this]⟩
               left_inv := fun x => Subtype.ext (by simp)
               right_inv := fun y => Subtype.ext (by simp) } : L₀.1 B ≃ (actLabelAlloc g L₀).1 B)).trans
            (allocBlockEquiv lam π (actLabelAlloc g L₀) B).symm) (v B).val).1) := by
    rw [hlhs_w, PiTensorProduct.map_tprod]; rfl
  have hrhs_arg : PiTensorProduct.map
        (fun B : π.parts => ghPieceWrapVal (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
        ((Pi.single L₀ (PiTensorProduct.tprod ℂ v) :
          LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
            ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
          (actLabelAlloc g⁻¹ L)) =
      PiTensorProduct.tprod ℂ (fun B : π.parts => (v B).val.1) := by
    rw [hL, Pi.single_eq_same, PiTensorProduct.map_tprod]; rfl
  have hL_eq := (congrArg (fun x => partAlgCompIso H hr lam π L (a.val.1 ⊗ₜ[ℂ] x)) hlhs_arg).trans
    (partAlgCompIso_tmul_tprod H hr lam π L a.val.1 _)
  have hR_eq := (congrArg (fun x => partAlgCompIso H hr lam π (actLabelAlloc g⁻¹ L) (a.val.1 ⊗ₜ[ℂ] x)) hrhs_arg).trans
    (partAlgCompIso_tmul_tprod H hr lam π (actLabelAlloc g⁻¹ L) a.val.1 _)
  let φ := piTensorProductMapAlgHom (fun B : π.parts =>
    (procesiRelabel (blockTautAlgBasis hr lam B.1)
      ((allocBlockEquiv lam π (actLabelAlloc g⁻¹ L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))
      ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
      (genLabelEquiv g L B)).toAlgHom)
  have hR_full := (congrArg φ hR_eq).trans
    ((algHom_map_smul_fast φ a.val.1 _).trans
      (congrArg (a.val.1 • ·) (piTensorProductMapAlgHom_tprod _ _)))
  exact hL_eq.trans ((congrArg (a.val.1 • ·)
    (congrArg (PiTensorProduct.tprod (BaseRing r))
      (funext fun B => partAlgPieceEquivRhs_intertwine_block H hr lam π q t g k p L₀ L v hL hL_act B))).trans hR_full.symm)

private lemma partAlgPieceEquivRhs_intertwine_off {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ)
    (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size)))
    (k : Fin (q + 1)) (a : BaseRingDegWrap hr k.1) (p : PartAlgDegIdx lam π (q - k.1) t)
    (L₀ L : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (v : ∀ B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
    (hL : actLabelAlloc g⁻¹ L ≠ L₀) :
    partAlgCompIso H hr lam π L
      (a.val.1 ⊗ₜ[ℂ] PiTensorProduct.map
        (fun B : π.parts => ghPieceWrapVal (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
        (partAlgIndRep lam π (q - k.1) t p g (Pi.single L₀ (PiTensorProduct.tprod ℂ v)) L)) =
    piTensorProductMapAlgHom (fun B : π.parts =>
        (procesiRelabel (blockTautAlgBasis hr lam B.1)
          ((allocBlockEquiv lam π (actLabelAlloc g⁻¹ L) B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          ((allocBlockEquiv lam π L B).symm.trans (cellsEquivFin (blockSum lam B.1)))
          (genLabelEquiv g L B)).toAlgHom)
      (partAlgCompIso H hr lam π (actLabelAlloc g⁻¹ L)
        (a.val.1 ⊗ₜ[ℂ] PiTensorProduct.map
          (fun B : π.parts => ghPieceWrapVal (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
          ((Pi.single L₀ (PiTensorProduct.tprod ℂ v) :
            LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
              ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
            (actLabelAlloc g⁻¹ L)))) := by
  have hlhs0 : partAlgIndRep lam π (q - k.1) t p g (Pi.single L₀ (PiTensorProduct.tprod ℂ v)) L = 0 :=
    indBoxProdRep_single_eq_zero π (blockSize lam)
      (fun B : π.parts => GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
      (fun B => ghPieceWrapRep (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
      (allocBlockEquiv lam π) g L₀ L (PiTensorProduct.tprod ℂ v) hL
  have hrhs0 : (Pi.single L₀ (PiTensorProduct.tprod ℂ v) :
      LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
        ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
      (actLabelAlloc g⁻¹ L) = 0 :=
    Pi.single_eq_of_ne hL _
  have h1 : a.val.1 ⊗ₜ[ℂ] PiTensorProduct.map
      (fun B : π.parts => ghPieceWrapVal (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
      (partAlgIndRep lam π (q - k.1) t p g (Pi.single L₀ (PiTensorProduct.tprod ℂ v)) L) = 0 := by
    rw [hlhs0, map_zero, TensorProduct.tmul_zero]
  have h2 : a.val.1 ⊗ₜ[ℂ] PiTensorProduct.map
      (fun B : π.parts => ghPieceWrapVal (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
      ((Pi.single L₀ (PiTensorProduct.tprod ℂ v) :
        LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
          ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
        (actLabelAlloc g⁻¹ L)) = 0 := by
    rw [hrhs0, map_zero, TensorProduct.tmul_zero]
  have hL0 := (congrArg (partAlgCompIso H hr lam π L) h1).trans
    (linearEquiv_map_zero_fast (partAlgCompIso H hr lam π L))
  have hR0 := (congrArg (partAlgCompIso H hr lam π (actLabelAlloc g⁻¹ L)) h2).trans
    (linearEquiv_map_zero_fast (partAlgCompIso H hr lam π (actLabelAlloc g⁻¹ L)))
  exact hL0.trans ((congrArg (piTensorProductMapAlgHom _) hR0).trans (algHom_map_zero_fast _)).symm

private lemma partAlgPieceEquivRhs_intertwine_basis {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ)
    (g : Equiv.Perm (Fin (∑ i : Fin r, (lam i).size)))
    (k : Fin (q + 1)) (a : BaseRingDegWrap hr k.1) (p : PartAlgDegIdx lam π (q - k.1) t)
    (L₀ : LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size))
    (v : ∀ B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B)) :
    ((partAlgPieceEquivRhs H hr lam π q t).symm
        (partAlgRhsRep hr lam π q t g
          (Pi.single k (a ⊗ₜ[ℂ] Pi.single p (Pi.single L₀ (PiTensorProduct.tprod ℂ v)))))).1 =
      partAlgPerm hr lam π g
        ((partAlgPieceEquivRhs H hr lam π q t).symm
          (Pi.single k (a ⊗ₜ[ℂ] Pi.single p (Pi.single L₀ (PiTensorProduct.tprod ℂ v))))).1 := by
  funext L
  have hrhs_single : partAlgRhsRep hr lam π q t g
        (Pi.single k (a ⊗ₜ[ℂ] Pi.single p (Pi.single L₀ (PiTensorProduct.tprod ℂ v)))) =
      Pi.single k (a ⊗ₜ[ℂ] Pi.single p
        (partAlgIndRep lam π (q - k.1) t p g (Pi.single L₀ (PiTensorProduct.tprod ℂ v)))) :=
    piRep_tensorTrivial_piRep_single
      (fun k : Fin (q + 1) => BaseRingDegWrap hr k.1)
      (fun k : Fin (q + 1) => PartAlgDegIdx lam π (q - k.1) t)
      (fun k p => LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
        ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
      (fun k p => partAlgIndRep lam π (q - k.1) t p)
      g k a p (Pi.single L₀ (PiTensorProduct.tprod ℂ v))
  have h1 := (congrArg (fun x => ((partAlgPieceEquivRhs H hr lam π q t).symm x).1 L) hrhs_single).trans
    (partAlgPieceEquivRhs_symm_eval H hr lam π q t k a p
      (partAlgIndRep lam π (q - k.1) t p g (Pi.single L₀ (PiTensorProduct.tprod ℂ v))) L)
  have h2 := (partAlgPerm_apply hr lam π g _ L).trans
    (congrArg (piTensorProductMapAlgHom _)
      (partAlgPieceEquivRhs_symm_eval H hr lam π q t k a p
        (Pi.single L₀ (PiTensorProduct.tprod ℂ v)) (actLabelAlloc g⁻¹ L)))
  refine h1.trans (Eq.trans ?_ h2.symm)
  by_cases hL : actLabelAlloc g⁻¹ L = L₀
  · exact partAlgPieceEquivRhs_intertwine_on H hr lam π q t g k a p L₀ L v hL
  · exact partAlgPieceEquivRhs_intertwine_off H hr lam π q t g k a p L₀ L v hL

private noncomputable def partAlgPieceEquivRhs_repEquiv {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ) :
    Representation.Equiv (partAlgRhsRep hr lam π q t) ((partAlgBigradedRep H hr lam π).rep q t) where
  toLinearEquiv := (partAlgPieceEquivRhs H hr lam π q t).symm
  isIntertwining' g := by
    apply LinearMap.ext; intro h; apply Subtype.ext
    let eC : (∀ k : Fin (q + 1), BaseRingDegWrap hr k.1 ⊗[ℂ]
        (∀ p : PartAlgDegIdx lam π (q - k.1) t,
          LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
            ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))) →ₗ[ℂ]
        PartAlg hr lam π :=
      ((partAlgBigrading H hr lam π).piece q t).subtype.comp
        (partAlgPieceEquivRhs H hr lam π q t).symm.toLinearMap
    let ψg : PartAlg hr lam π →ₗ[ℂ] PartAlg hr lam π :=
      { toFun := partAlgPerm hr lam π g
        map_add' := (partAlgPerm hr lam π g).map_add
        map_smul' := fun c f => partAlgPerm_smul_C hr lam π g c f }
    exact piRep_tensorTrivial_piRep_intertwine_of_basis
      (fun k : Fin (q + 1) => BaseRingDegWrap hr k.1)
      (fun k : Fin (q + 1) => PartAlgDegIdx lam π (q - k.1) t)
      (fun k p B => GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
      (fun k p => partAlgIndRep lam π (q - k.1) t p)
      eC ψg g
      (fun k a p L₀ v => partAlgPieceEquivRhs_intertwine_basis H hr lam π q t g k a p L₀ v) h

private lemma partAlgBigradedRep_hasTDegreeBound {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) :
    (partAlgBigradedRep H hr lam π).HasTDegreeBound (∑ i : Fin r, (lam i).nStat) := by
  intro q t ht
  let gvPi := piTensorFinBigradedVec (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
    (fun B => ghFinBigradedVec (blockSum lam B.1))
  have hsub_gv : ∀ q' : ℕ, Subsingleton (gvPi.piece q' t) := fun q' => by
    let ePi := piTensorPieceEquiv (fun B : π.parts => GarsiaHaimanMod (blockSum lam B.1))
      (fun B => ghFinBigradedVec (blockSum lam B.1)) q' t
    have _ : ∀ p : PiTensorDegIdx (fun B : π.parts => ghFinBigradedVec (blockSum lam B.1)) q' t,
        Subsingleton (⨂[ℂ] B : π.parts,
          (ghFinBigradedVec (blockSum lam B.1)).piece (p.1.1 B) (p.1.2 B)) := fun p => by
      have hsum_n : ∑ B : π.parts, (blockSum lam B.1).nStat = ∑ i : Fin r, (lam i).nStat := by
        rw [Finset.sum_coe_sort π.parts (fun B => (blockSum lam B).nStat)]
        exact sum_nStat_blockSum lam π
      have hex : ∃ B : π.parts, (blockSum lam B.1).nStat < p.1.2 B := by
        by_contra hall; push Not at hall
        have hle : ∑ B : π.parts, p.1.2 B ≤ ∑ B : π.parts, (blockSum lam B.1).nStat :=
          Finset.sum_le_sum fun B _ => hall B
        have htB := p.2.2.2.2
        omega
      obtain ⟨B₀, hB₀⟩ := hex
      exact piTensor_subsingleton_of_exists
        (fun B : π.parts => (ghFinBigradedVec (blockSum lam B.1)).piece (p.1.1 B) (p.1.2 B))
        ⟨B₀, garsiaHaimanBigradedRep_hasTDegreeBound (blockSum lam B₀.1) (p.1.1 B₀) (p.1.2 B₀) hB₀⟩
    exact ePi.toEquiv.subsingleton
  have hsub_all : Subsingleton (∀ k : Fin (q + 1),
      LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
        baseRingDeg hr k.1 ⊗[ℂ] gvPi.piece (q - k.1) t) :=
    @Pi.instSubsingleton _ _ fun k =>
      @Pi.instSubsingleton _ _ fun _ =>
        tensor_subsingleton_right (baseRingDeg hr k.1) (gvPi.piece (q - k.1) t) (hsub_gv (q - k.1))
  exact @Equiv.subsingleton _ _ (partAlgPieceEquivBaseRingTensor H hr lam π q t).toEquiv hsub_all

private lemma partAlgRhsRep_frobRep_eq {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) (q t : ℕ) :
    frobRep (partAlgRhsRep hr lam π q t) =
      ∑ k : Fin (q + 1),
        (Module.finrank ℂ (baseRingDeg hr k.1) : ℂ) •
          ∑ p : PartAlgDegIdx lam π (q - k.1) t,
            ∏ B : π.parts, frobRep (ghPieceRep (blockSum lam B.1) (p.1.1 B) (p.1.2 B)) := by
  have _ : ∀ k : Fin (q + 1), Module.Finite ℂ (baseRingDeg hr k.1) :=
    fun k => finite_baseRingDeg hr k.1
  have _ : ∀ B : π.parts, ∀ a b : ℕ, Module.Finite ℂ (ghPiece (blockSum lam B.1) a b) :=
    fun B a b => ghTensorPiece_finite (blockSum lam B.1) a b
  have hpi : frobRep (partAlgRhsRep hr lam π q t) =
      ∑ k : Fin (q + 1), frobRep (tensorTrivialRep (BaseRingDegWrap hr k.1)
        (piRep
          (fun p : PartAlgDegIdx lam π (q - k.1) t =>
            LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
              ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
          (fun p => partAlgIndRep lam π (q - k.1) t p))) :=
    frobRep_pi
      (fun k : Fin (q + 1) => BaseRingDegWrap hr k.1 ⊗[ℂ]
        (∀ p : PartAlgDegIdx lam π (q - k.1) t,
          LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
            ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B)))
      (fun k => tensorTrivialRep (BaseRingDegWrap hr k.1)
        (piRep
          (fun p : PartAlgDegIdx lam π (q - k.1) t =>
            LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
              ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
          (fun p => partAlgIndRep lam π (q - k.1) t p)))
  rw [hpi]
  refine Finset.sum_congr rfl fun k _ => ?_
  have htriv : frobRep (tensorTrivialRep (BaseRingDegWrap hr k.1)
      (piRep
        (fun p : PartAlgDegIdx lam π (q - k.1) t =>
          LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
            ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
        (fun p => partAlgIndRep lam π (q - k.1) t p))) =
      (Module.finrank ℂ (BaseRingDegWrap hr k.1) : ℂ) •
        frobRep (piRep
          (fun p : PartAlgDegIdx lam π (q - k.1) t =>
            LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
              ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
          (fun p => partAlgIndRep lam π (q - k.1) t p)) :=
    frobRep_tensor_trivial _
  have hpi2 : frobRep (piRep
        (fun p : PartAlgDegIdx lam π (q - k.1) t =>
          LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) →
            ⨂[ℂ] B : π.parts, GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
        (fun p => partAlgIndRep lam π (q - k.1) t p)) =
      ∑ p : PartAlgDegIdx lam π (q - k.1) t, frobRep (partAlgIndRep lam π (q - k.1) t p) :=
    frobRep_pi _ _
  have hdim : Module.finrank ℂ (BaseRingDegWrap hr k.1) = Module.finrank ℂ (baseRingDeg hr k.1) :=
    LinearEquiv.finrank_eq (baseRingDegWrapEquiv hr k.1).symm
  rw [htriv, hpi2, hdim]
  refine congrArg ((Module.finrank ℂ (baseRingDeg hr k.1) : ℂ) • ·) (Finset.sum_congr rfl fun p _ => ?_)
  have hind := frobRep_indBoxProdRep π (blockSize lam) (sum_blockSize lam π)
    (fun B : π.parts => GhPieceWrap (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
    (fun B => ghPieceWrapRep (blockSum lam B.1) (p.1.1 B) (p.1.2 B))
    (allocBlockEquiv lam π)
  exact hind.trans (Finset.prod_congr rfl fun B _ => frobRep_ghPieceWrapRep (blockSum lam B.1) (p.1.1 B) (p.1.2 B))

private noncomputable def biExpBox (m : Fin 2 →₀ ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (Finset.range (m 0 + 1) ×ˢ Finset.range (m 1 + 1)).image (fun p => biExp p.1 p.2)

private lemma mem_biExpBox {m d : Fin 2 →₀ ℕ} : d ∈ biExpBox m ↔ d 0 ≤ m 0 ∧ d 1 ≤ m 1 := by
  simp only [biExpBox, Finset.mem_image, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨by simpa using ha, by simpa using hb⟩
  · rintro ⟨h0, h1⟩
    exact ⟨(d 0, d 1), ⟨h0, h1⟩, biExp_eta d⟩

private lemma mvPowerSeries_coeff_finset_prod {r : ℕ}
    (s : Finset (Finset (Fin r))) (F : Finset (Fin r) → MvPowerSeries (Fin 2) (SymmFunc ℂ))
    (m : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff m (∏ B ∈ s, F B) =
      ∑ d ∈ (Fintype.piFinset (fun _ : s => biExpBox m)).filter (fun d => ∑ B : s, d B = m),
        ∏ B : s, MvPowerSeries.coeff (d B) (F B.1) := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty, MvPowerSeries.coeff_one]
    by_cases hm : m = 0
    · subst hm
      rw [if_pos rfl]
      rw [Finset.sum_eq_single (fun B : (∅ : Finset (Finset (Fin r))) => (Finset.notMem_empty B.1 B.2).elim)]
      · simp
      · intro d _ hne; exfalso; apply hne; funext B; exact (Finset.notMem_empty B.1 B.2).elim
      · intro hnot; exfalso; apply hnot
        rw [Finset.mem_filter]
        exact ⟨Fintype.mem_piFinset.mpr fun B => (Finset.notMem_empty B.1 B.2).elim, by simp⟩
    · rw [if_neg hm]
      symm
      refine Finset.sum_eq_zero fun d hd => ?_
      exfalso
      have h0 := (Finset.mem_filter.mp hd).2
      have hemp : (∑ B : (∅ : Finset (Finset (Fin r))), d B) = 0 := by simp
      rw [hemp] at h0
      exact hm h0.symm
  | insert B₀ s hB₀ ih =>
    rw [Finset.prod_insert hB₀, MvPowerSeries.coeff_mul]
    simp_rw [ih]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun x _ => fun B : (insert B₀ s : Finset _) =>
        if h : B.1 = B₀ then x.1.1 else x.2 ⟨B.1, (Finset.mem_insert.mp B.2).resolve_left h⟩)
      (fun x hx => by
        rcases Finset.mem_sigma.mp hx with ⟨hanti, hd'⟩
        rcases Finset.mem_filter.mp hd' with ⟨hd'box, hd'sum⟩
        have hsum_ab := Finset.mem_antidiagonal.mp hanti
        have hsum0 : x.1.1 0 + x.1.2 0 = m 0 := by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hsum_ab; simpa using this
        have hsum1 : x.1.1 1 + x.1.2 1 = m 1 := by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hsum_ab; simpa using this
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun B => ?_, ?_⟩
        · rw [mem_biExpBox]
          split_ifs with h
          · exact ⟨by omega, by omega⟩
          · have hle := mem_biExpBox.mp (Fintype.mem_piFinset.mp hd'box ⟨B.1, (Finset.mem_insert.mp B.2).resolve_left h⟩)
            exact ⟨by omega, by omega⟩
        · have hsplit : ∑ B : (insert B₀ s : Finset _),
              (if h : B.1 = B₀ then x.1.1 else x.2 ⟨B.1, (Finset.mem_insert.mp B.2).resolve_left h⟩) =
              x.1.1 + ∑ B : s, x.2 B := by
            have hcongr : ∑ B : (insert B₀ s : Finset _),
                (if h : B.1 = B₀ then x.1.1 else x.2 ⟨B.1, (Finset.mem_insert.mp B.2).resolve_left h⟩) =
                ∑ B ∈ insert B₀ s, if h : B = B₀ then x.1.1 else if hs : B ∈ s then x.2 ⟨B, hs⟩ else 0 := by
              rw [← Finset.sum_coe_sort (insert B₀ s)]
              refine Finset.sum_congr rfl fun B _ => ?_
              split_ifs with h1 h2
              · rfl
              · rfl
              · exfalso; exact h2 ((Finset.mem_insert.mp B.2).resolve_left h1)
            rw [hcongr, Finset.sum_insert hB₀, dif_pos rfl]
            congr 1
            rw [← Finset.sum_coe_sort s]
            refine Finset.sum_congr rfl fun B _ => ?_
            have hne : B.1 ≠ B₀ := fun h => hB₀ (h ▸ B.2)
            rw [dif_neg hne, dif_pos B.2]
          rw [hsplit, hd'sum, hsum_ab])
      (fun x₁ hx₁ x₂ hx₂ heq => by
        have hB0_eq := congrFun heq ⟨B₀, Finset.mem_insert_self B₀ s⟩
        simp only [↓reduceDIte] at hB0_eq
        have hd'_eq : x₁.2 = x₂.2 := funext fun B => by
          have hB_eq := congrFun heq ⟨B.1, Finset.mem_insert_of_mem B.2⟩
          have hne : B.1 ≠ B₀ := fun h => hB₀ (h ▸ B.2)
          simp only [hne, ↓reduceDIte] at hB_eq
          exact hB_eq
        rcases Finset.mem_sigma.mp hx₁ with ⟨_, hd1⟩
        rcases Finset.mem_sigma.mp hx₂ with ⟨_, hd2⟩
        have hb_eq : x₁.1.2 = x₂.1.2 := by
          rw [← (Finset.mem_filter.mp hd1).2, ← (Finset.mem_filter.mp hd2).2, hd'_eq]
        exact Sigma.ext (Prod.ext hB0_eq hb_eq) (heq_of_eq hd'_eq))
      (fun d hd => by
        rcases Finset.mem_filter.mp hd with ⟨_, hdsum⟩
        let d0 := d ⟨B₀, Finset.mem_insert_self B₀ s⟩
        let d' : s → (Fin 2 →₀ ℕ) := fun B => d ⟨B.1, Finset.mem_insert_of_mem B.2⟩
        have hsum_d : d0 + ∑ B : s, d' B = m := by
          rw [← hdsum]
          have hcongr : ∑ B : (insert B₀ s : Finset _), d B =
              ∑ B ∈ insert B₀ s, if h : B ∈ insert B₀ s then d ⟨B, h⟩ else 0 := by
            rw [← Finset.sum_coe_sort (insert B₀ s)]
            refine Finset.sum_congr rfl fun B _ => by rw [dif_pos B.2]
          rw [hcongr, Finset.sum_insert hB₀, dif_pos (Finset.mem_insert_self B₀ s)]
          congr 1
          rw [← Finset.sum_coe_sort s]
          refine Finset.sum_congr rfl fun B _ => by rw [dif_pos (Finset.mem_insert_of_mem B.2)]
        refine ⟨⟨(d0, ∑ B : s, d' B), d'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr hsum_d,
          Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun B => mem_biExpBox.mpr ⟨?_, ?_⟩, rfl⟩⟩, ?_⟩
        · simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
          exact Finset.single_le_sum (f := fun B : s => d' B 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ B)
        · simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
          exact Finset.single_le_sum (f := fun B : s => d' B 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ B)
        · funext B
          split_ifs with h
          · rcases B with ⟨B, hB⟩; dsimp only at h; subst h; rfl
          · rfl)
      (fun x _ => by
        have hcongr : ∏ B : (insert B₀ s : Finset _),
            MvPowerSeries.coeff
              (if h : B.1 = B₀ then x.1.1 else x.2 ⟨B.1, (Finset.mem_insert.mp B.2).resolve_left h⟩)
              (F B.1) =
            ∏ B ∈ insert B₀ s,
              if h : B = B₀ then MvPowerSeries.coeff x.1.1 (F B₀)
              else if hs : B ∈ s then MvPowerSeries.coeff (x.2 ⟨B, hs⟩) (F B) else 1 := by
          rw [← Finset.prod_coe_sort (insert B₀ s)]
          refine Finset.prod_congr rfl fun B _ => ?_
          split_ifs with h1 h2
          · rw [h1]
          · rfl
          · exfalso; exact h2 ((Finset.mem_insert.mp B.2).resolve_left h1)
        rw [hcongr, Finset.prod_insert hB₀, dif_pos rfl]
        congr 1
        rw [← Finset.prod_coe_sort s]
        refine Finset.prod_congr rfl fun B _ => ?_
        have hne : B.1 ≠ B₀ := fun h => hB₀ (h ▸ B.2)
        rw [dif_neg hne, dif_pos B.2])

private lemma partAlg_prod_frobSeries_coeff {r : ℕ} (lam : Fin r → IntPartition) (π : SetPart r)
    (q' t : ℕ) :
    (∑ p : PartAlgDegIdx lam π q' t,
        ∏ B : π.parts, frobRep (ghPieceRep (blockSum lam B.1) (p.1.1 B) (p.1.2 B))) =
      MvPowerSeries.coeff (biExp q' t)
        (∏ B ∈ π.parts, (garsiaHaimanBigradedRep (blockSum lam B)).frobSeries) := by
  have _ : ∀ B : π.parts, ∀ a b : ℕ, Module.Finite ℂ (ghPiece (blockSum lam B.1) a b) :=
    fun B a b => ghTensorPiece_finite (blockSum lam B.1) a b
  rw [mvPowerSeries_coeff_finset_prod]
  have hvanish : ∀ (B : π.parts) (a b : ℕ),
      (ghQBound (blockSum lam B.1) < a ∨ ghTBound (blockSum lam B.1) < b) →
      frobRep (ghPieceRep (blockSum lam B.1) a b) = 0 := by
    intro B a b hgt
    have _ : Subsingleton (ghPiece (blockSum lam B.1) a b) := by
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩
      have hz : ∀ z, z ∈ ghPiece (blockSum lam B.1) a b → z = 0 := fun z hz => by
        rw [gh_sum_comp (blockSum lam B.1) z]
        refine Finset.sum_eq_zero fun q'' hq'' => Finset.sum_eq_zero fun t'' ht'' => ?_
        rw [ghComp_of_mem _ hz, if_neg]
        rw [Finset.mem_range] at hq'' ht''
        rintro ⟨rfl, rfl⟩; omega
      change x = y; rw [hz x hx, hz y hy]
    exact frobRep_subsingleton (ghPieceRep (blockSum lam B.1) a b)
  symm
  let Sfull := (Fintype.piFinset (fun _ : π.parts => biExpBox (biExp q' t))).filter
    (fun d => ∑ B : π.parts, d B = biExp q' t)
  let toD : PartAlgDegIdx lam π q' t → (π.parts → (Fin 2 →₀ ℕ)) := fun p B => biExp (p.1.1 B) (p.1.2 B)
  let Ssub := Finset.univ.image toD
  have hsub : Ssub ⊆ Sfull := by
    intro d hd
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hd
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun B => mem_biExpBox.mpr ⟨?_, ?_⟩, ?_⟩
    · dsimp only [toD]; rw [biExp_apply_zero, biExp_apply_zero]
      exact (Finset.single_le_sum (f := fun B : π.parts => p.1.1 B) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ B)).trans_eq p.2.2.2.1
    · dsimp only [toD]; rw [biExp_apply_one, biExp_apply_one]
      exact (Finset.single_le_sum (f := fun B : π.parts => p.1.2 B) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ B)).trans_eq p.2.2.2.2
    · ext j; fin_cases j
      · change (∑ B : π.parts, toD p B) 0 = biExp q' t 0
        simp only [toD, Finsupp.coe_finsetSum, Finset.sum_apply, biExp_apply_zero]; exact p.2.2.2.1
      · change (∑ B : π.parts, toD p B) 1 = biExp q' t 1
        simp only [toD, Finsupp.coe_finsetSum, Finset.sum_apply, biExp_apply_one]; exact p.2.2.2.2
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun p₁ _ p₂ _ heq => by
      apply Subtype.ext; apply Prod.ext
      · funext B
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) (congrFun heq B)
        simpa [toD] using this
      · funext B
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) (congrFun heq B)
        simpa [toD] using this)]
    refine Finset.sum_congr rfl fun p _ => Finset.prod_congr rfl fun B _ => ?_
    rw [BigradedRep.coeff_frobSeries]
    dsimp only [toD, garsiaHaimanBigradedRep]
    generalize ha : biExp (p.1.1 B) (p.1.2 B) 0 = a
    generalize hb : biExp (p.1.1 B) (p.1.2 B) 1 = b
    rw [biExp_apply_zero] at ha; rw [biExp_apply_one] at hb
    subst ha; subst hb; rfl
  · intro d hd hnot
    have hsum_d := (Finset.mem_filter.mp hd).2
    have h0 : ∑ B : π.parts, d B 0 = q' := by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hsum_d
      simpa [Finsupp.coe_finsetSum] using this
    have h1 : ∑ B : π.parts, d B 1 = t := by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hsum_d
      simpa [Finsupp.coe_finsetSum] using this
    have hex : ∃ B : π.parts, ghQBound (blockSum lam B.1) < d B 0 ∨ ghTBound (blockSum lam B.1) < d B 1 := by
      by_contra hall; push Not at hall
      apply hnot
      refine Finset.mem_image.mpr ⟨⟨(fun B => d B 0, fun B => d B 1),
        fun B => (hall B).1, fun B => (hall B).2, h0, h1⟩, Finset.mem_univ _, ?_⟩
      funext B; exact biExp_eta (d B)
    obtain ⟨B₀, hB₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ B₀) ?_
    rw [BigradedRep.coeff_frobSeries]
    exact hvanish B₀ (d B₀ 0) (d B₀ 1) hB₀

/-- **Lemma 4 (`lem:free`, Global bigraded freeness, Frobenius character, and `t`-degree bound)**:
for every `r ≥ 1`, every tuple `lam : Fin r → IntPartition`, and every `π : SetPart r`:
1. `PartAlg hr lam π` is a finitely generated free `BaseRing r`-module.
2. `partAlgBigradedRep H hr lam π` is concentrated in `t`-degrees `0 ≤ deg_t ≤ ∑ i, (lam i).nStat`.
3. Its bigraded Frobenius series equals `(1 - q)^{-(r - 1)} ∏_{B ∈ π} Frob_{q,t}(R_{λ_B})`. -/
theorem lemma_4_global_freeness {H_tilde : IntPartition → SymmFunc QT}
    (H : HaimanProcesiBundle H_tilde) {r : ℕ} (hr : 1 ≤ r)
    (lam : Fin r → IntPartition) (π : SetPart r) :
    Module.Free (BaseRing r) (PartAlg hr lam π) ∧
    Module.Finite (BaseRing r) (PartAlg hr lam π) ∧
    (partAlgBigradedRep H hr lam π).HasTDegreeBound (∑ i : Fin r, (lam i).nStat) ∧
    (partAlgBigradedRep H hr lam π).frobSeries =
      geomQSymm ^ (r - 1) *
        ∏ B ∈ π.parts, (garsiaHaimanBigradedRep (blockSum lam B)).frobSeries := by
  have _ : ∀ B : π.parts, Module.Finite ℂ (GarsiaHaimanMod (blockSum lam B.1)) := fun B => by
    have : Module.Finite ℂ (TensorPow ℂ (MonomialTautAlg (blockSum lam B.1)) (Fin (blockSum lam B.1).size)) :=
      Module.Finite.of_basis (_root_.Basis.piTensorProduct (fun _ => monomialTautAlgBasis _))
    exact Module.Finite.of_surjective (procesiMk _ _).toLinearMap (procesiMk_surjective _ _)
  let W := ⨂[ℂ] B : π.parts, GarsiaHaimanMod (blockSum lam B.1)
  have hfinW : Module.Finite ℂ W := inferInstance
  let bW := Module.Basis.ofVectorSpace ℂ W
  have hfinIdx : Finite (Module.Basis.ofVectorSpaceIndex ℂ W) := Module.Finite.finite_basis bW
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex ℂ W) := Fintype.ofFinite _
  let bDom : Module.Basis
      (LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) × Module.Basis.ofVectorSpaceIndex ℂ W)
      (BaseRing r)
      (LabelAlloc π (blockSize lam) (∑ i : Fin r, (lam i).size) → BaseRing r ⊗[ℂ] W) :=
    (Pi.basis (fun _ => bW.baseChange (BaseRing r))).reindex (Equiv.sigmaEquivProd _ _)
  let bPart := bDom.map (partAlgFreeIso H hr lam π)
  refine ⟨Module.Free.of_basis bPart, Module.Finite.of_basis bPart,
    partAlgBigradedRep_hasTDegreeBound H hr lam π, ?_⟩
  · -- **(3) Exact Frobenius series formula:**
    refine MvPowerSeries.ext fun e => ?_
    rw [BigradedRep.coeff_frobSeries]
    set q := e 0
    set t := e 1
    have _ : ∀ B : π.parts, ∀ a b : ℕ, Module.Finite ℂ (ghPiece (blockSum lam B.1) a b) :=
      fun B a b => ghTensorPiece_finite (blockSum lam B.1) a b
    have _ : Module.Finite ℂ ((partAlgBigradedRep H hr lam π).space q t) :=
      (partAlgBigradedRep H hr lam π).finite q t
    have hfeq : frobRep (partAlgRhsRep hr lam π q t) =
        frobRep ((partAlgBigradedRep H hr lam π).rep q t) :=
      frobRep_iso (partAlgPieceEquivRhs_repEquiv H hr lam π q t)
    rw [← hfeq, partAlgRhsRep_frobRep_eq hr lam π q t]
    -- Match with `MvPowerSeries.coeff e (geomQSymm ^ (r - 1) * ∏ B ∈ π.parts, (garsiaHaimanBigradedRep (blockSum lam B)).frobSeries)`!
    rw [MvPowerSeries.coeff_mul]
    -- In `geomQSymm ^ (r - 1)`, only `e₁ = biExp k 0` (`k ≤ q`) is nonzero!
    have hfilter_e : ∀ p ∈ Finset.antidiagonal e,
        MvPowerSeries.coeff p.1 (geomQSymm ^ (r - 1)) *
          MvPowerSeries.coeff p.2 (∏ B ∈ π.parts, (garsiaHaimanBigradedRep (blockSum lam B)).frobSeries) =
        if p.1 1 = 0 then
          (Module.finrank ℂ (baseRingDeg hr (p.1 0)) : ℂ) •
            MvPowerSeries.coeff p.2 (∏ B ∈ π.parts, (garsiaHaimanBigradedRep (blockSum lam B)).frobSeries)
        else 0 := fun p _ => by
      rw [coeff_geomQSymm_pow, coeff_geomQ_pow]
      split_ifs with h1
      · rw [← finrank_baseRingDeg hr (p.1 0), Algebra.smul_def]; rfl
      · rw [map_zero, zero_mul]
    rw [Finset.sum_congr rfl hfilter_e]
    -- Biject `{p ∈ antidiagonal e | p.1 1 = 0}` with `k : Fin (q + 1)` via `p.1 = biExp k.1 0, p.2 = biExp (q - k.1) t`!
    have hsum_k : ∑ p ∈ Finset.antidiagonal e,
        (if p.1 1 = 0 then
          (Module.finrank ℂ (baseRingDeg hr (p.1 0)) : ℂ) •
            MvPowerSeries.coeff p.2 (∏ B ∈ π.parts, (garsiaHaimanBigradedRep (blockSum lam B)).frobSeries)
        else 0) =
        ∑ k : Fin (q + 1),
          (Module.finrank ℂ (baseRingDeg hr k.1) : ℂ) •
            MvPowerSeries.coeff (biExp (q - k.1) t)
              (∏ B ∈ π.parts, (garsiaHaimanBigradedRep (blockSum lam B)).frobSeries) := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun k : Fin (q + 1) => fun _ => (biExp k.1 0, biExp (q - k.1) t))
        (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by
          ext j; fin_cases j <;> simp [biExp, q, t, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp k.2)]),
          by simp [biExp]⟩)
        (fun k₁ _ k₂ _ heq => by
          have h1 := congrArg (fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => p.1 0) heq
          simp only [biExp_apply_zero] at h1
          exact Fin.ext h1)
        (fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨hanti, hp1⟩
          have hsum := Finset.mem_antidiagonal.mp hanti
          have h0 : p.1 0 + p.2 0 = q := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hsum; simpa [q] using this
          have h1 : p.1 1 + p.2 1 = t := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hsum; simpa [t] using this
          refine ⟨⟨p.1 0, by omega⟩, Finset.mem_univ _, Prod.ext ?_ ?_⟩
          · ext j; fin_cases j
            · exact biExp_apply_zero (p.1 0) 0
            · exact (biExp_apply_one (p.1 0) 0).trans hp1.symm
          · ext j; fin_cases j
            · change biExp (q - p.1 0) t 0 = p.2 0; rw [biExp_apply_zero]; omega
            · change biExp (q - p.1 0) t 1 = p.2 1; rw [biExp_apply_one]; omega)
        (fun k _ => by dsimp only; rw [biExp_apply_zero])
    rw [hsum_k]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact congrArg ((Module.finrank ℂ (baseRingDeg hr k.1) : ℂ) • ·)
      (partAlg_prod_frobSeries_coeff lam π (q - k.1) t)

end Dolega

