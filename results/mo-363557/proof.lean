import OMAStatements.S_mo_363557

open AlgebraicGeometry CategoryTheory OMA.S_mo_363557

namespace OMA.Mo363557

universe u

private noncomputable def affinePoint {A R : Type u} [CommRing A] [CommRing R]
    (f : A →+* R) : point R (Spec (CommRingCat.of A)) :=
  Spec.map (CommRingCat.ofHom f)

private theorem affinePoint_specialize {A R S : Type u}
    [CommRing A] [CommRing R] [CommRing S] (f : A →+* R) (g : R →+* S) :
    specialize g (affinePoint f) = affinePoint (g.comp f) := by
  change Scheme.Spec.map (CommRingCat.ofHom g).op ≫
    Scheme.Spec.map (CommRingCat.ofHom f).op =
    Scheme.Spec.map ((CommRingCat.ofHom f) ≫ (CommRingCat.ofHom g)).op
  exact (Scheme.Spec.map_comp (CommRingCat.ofHom g).op (CommRingCat.ofHom f).op).symm

private theorem affinePoint_injective {A R : Type u} [CommRing A] [CommRing R] :
    Function.Injective (affinePoint (A := A) (R := R)) := by
  intro f g h
  change Scheme.Spec.map (CommRingCat.ofHom f).op =
    Scheme.Spec.map (CommRingCat.ofHom g).op at h
  exact congrArg CommRingCat.Hom.hom (Quiver.Hom.op_inj (Scheme.Spec.map_injective h))

private theorem affinePoint_surjective {A R : Type u} [CommRing A] [CommRing R] :
    Function.Surjective (affinePoint (A := A) (R := R)) := by
  intro D
  let d : Opposite.op (CommRingCat.of R) ⟶ Opposite.op (CommRingCat.of A) :=
    Scheme.Spec.preimage D
  refine ⟨d.unop.hom, ?_⟩
  change Scheme.Spec.map d = D
  exact Scheme.Spec.map_preimage D

end OMA.Mo363557

open OMA.Mo363557

theorem OMA.solution : type_of% @OMA.S_mo_363557.main := by
  intro p hp k hk hchar halg liftPoints
  let W := WittVector p k
  let A := (PowerSeries.constantCoeff.comp (RingHom.fst (PowerSeries k) W)).eqLocus
    (WittVector.constantCoeff.comp (RingHom.snd (PowerSeries k) W))
  let b : A →+* PowerSeries k := (RingHom.fst _ _).comp A.subtype
  let c : A →+* W := (RingHom.snd _ _).comp A.subtype
  have compatible : PowerSeries.constantCoeff.comp b = WittVector.constantCoeff.comp c := by
    ext z
    exact z.property
  have hspecial : specialize PowerSeries.constantCoeff (affinePoint b) =
      specialize WittVector.constantCoeff (affinePoint c) := by
    simpa only [affinePoint_specialize] using congrArg affinePoint compatible
  obtain ⟨D, hDb, hDc⟩ := liftPoints _ (affinePoint b) (affinePoint c) hspecial
  obtain ⟨d, rfl⟩ := affinePoint_surjective D
  have db := affinePoint_injective ((affinePoint_specialize d _).symm.trans hDb)
  have dc := affinePoint_injective ((affinePoint_specialize d _).symm.trans hDc)
  let v : W := WittVector.verschiebung 1
  have hv : v ≠ 0 := by
    intro h
    have hc := congrArg (fun w : W => w.coeff 1) h
    simp [v, WittVector.verschiebung_coeff_succ] at hc
  let x : A := ⟨(PowerSeries.X, 0), by
    change PowerSeries.constantCoeff (PowerSeries.X : PowerSeries k) =
      WittVector.constantCoeff (0 : W)
    simp⟩
  let y : A := ⟨(0, v), by
    change PowerSeries.constantCoeff (0 : PowerSeries k) = WittVector.constantCoeff v
    rw [map_zero]
    exact (WittVector.verschiebung_coeff_zero (1 : W)).symm⟩
  have hxy : x * y = 0 := by
    apply Subtype.ext
    change (PowerSeries.X * 0, (0 : W) * v) = (0, 0)
    rw [mul_zero, zero_mul]
  have hx : d x ≠ 0 := by
    intro hx
    have h : PowerSeries.map (WittVector.constantCoeff (p := p)) (d x) =
        (PowerSeries.X : PowerSeries k) := DFunLike.congr_fun db x
    rw [hx, map_zero] at h
    exact PowerSeries.X_ne_zero h.symm
  have hy : d y ≠ 0 := by
    intro hy
    have h : PowerSeries.constantCoeff (d y) = v := DFunLike.congr_fun dc y
    rw [hy, map_zero] at h
    exact hv h.symm
  have hz : d x * d y = 0 := by rw [← map_mul, hxy, map_zero]
  exact (mul_ne_zero hx hy) hz
