module

public import PFRLogM.Ambient
public import Mathlib.LinearAlgebra.Pi
public import PFRLogM.Inverse.LinearBias

@[expose] public section

namespace PFRLogM.Inverse
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open Finset
variable {p n : ℕ} [Fact p.Prime]

def Cover (p : ℕ) [Fact p.Prime] (C : ℝ) : Prop :=
  ∀ {d : ℕ} {T : Finset (V p d)}, T.Nonempty → ∀ {K : ℝ}, ((T-T).card:ℝ) ≤ K*T.card →
    ∃ (H : AddSubgroup (V p d)) (X : Finset (V p d)), Nat.card H ≤ T.card ∧
      (X.card:ℝ) ≤ p*K^C ∧ ∀ a ∈ T, ∃ x ∈ X, a-x ∈ H

def join (p n : ℕ) [Fact p.Prime] : Pair p n ≃+ V p (n+n) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) (ZMod p) (ZMod p)).symm.toAddEquiv.trans
    { toEquiv := Equiv.arrowCongr finSumFinEquiv (Equiv.refl _)
      map_add' := by intro a b; rfl }

theorem pair_cover {C : ℝ} (hc : Cover p C) : PairCover p C := by
  intro d T ht K hd
  let e := join p d
  have he : T.image e - T.image e ⊆ (T-T).image e := by
    intro x hx
    obtain ⟨_,ha,_,hb,rfl⟩ := Finset.mem_sub.mp hx
    obtain ⟨a,ha0,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb0,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨a-b,Finset.mem_sub.mpr ⟨a,ha0,b,hb0,rfl⟩,map_sub _ _ _⟩
  have h : ((T.image e - T.image e).card:ℝ) ≤ K*(T.image e).card := by
    rw [Finset.card_image_of_injective _ e.injective]
    exact (Nat.cast_le.mpr ((card_le_card he).trans card_image_le)).trans hd
  obtain ⟨H,X,hH,hX,hx⟩ := hc (ht.image e) h
  rw [card_image_of_injective _ e.injective] at hH
  refine ⟨H.map e.symm.toAddMonoidHom,X.image e.symm,?_,?_,?_⟩
  · rw [AddSubgroup.card_map_of_injective e.symm.injective]
    exact hH
  · rwa [card_image_of_injective _ e.symm.injective]
  · intro a ha
    obtain ⟨x,hx',h⟩ := hx (e a) (mem_image_of_mem e ha)
    refine ⟨e.symm x,mem_image_of_mem _ hx',AddSubgroup.mem_map.mpr ⟨_,h,?_⟩⟩
    change e.symm (e a - x) = _
    rw [map_sub,e.symm_apply_apply]

theorem vector_torsion : HasTorsion p (V p n) := by
  apply hasTorsion_pi
  intro g
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem cover_log (hp : 3 ≤ p) : Cover p (188*(Nat.clog 2 p:ℝ)-72) := by
  intro d T ht K hd
  obtain ⟨H,X,_,hh,hx,h⟩ := log_cover_ambient (by omega : 2 ≤ p) vector_torsion ht (Or.inr hd)
  have he : maxPrimeFactor p = p := by
    simpa using maxPrimeFactor_prime_pow (a := 1) (Fact.out : p.Prime) le_rfl
  rw [he] at hx
  exact ⟨H,X,hh,hx,h⟩

theorem cover_three : Cover 3 (797/50) := by
  intro d T ht K hd
  obtain ⟨H,X,_,hh,hx,h⟩ := ternary_cover_ambient vector_torsion ht (Or.inr hd)
  exact ⟨H,X,hh,by simpa using hx,h⟩

end
end PFRLogM.Inverse
