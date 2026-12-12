module

public import PFRLogM.Logarithmic
public import PFRLogM.Constants
public import Mathlib.GroupTheory.FiniteAbelian.Basic

@[expose] public section

namespace PFRLogM
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G] {m : ℕ}

theorem ValidDiagBound.mono.{u} {m : ℕ} {B B' : ℝ} (hB : ValidDiagBound.{u} m B) (hle : B ≤ B') :
    ValidDiagBound.{u} m B' := by
  refine ⟨hB.1.trans hle, fun G _ _ htor τ hτ X => ?_⟩
  obtain ⟨H, hH⟩ := hB.2 G htor τ hτ X
  refine ⟨H, hH.trans ?_⟩
  have hd := ruzsaDist_nonneg X X
  nlinarith

theorem ValidSumBound.mono.{u} {m : ℕ} {B B' : ℝ} (hB : ValidSumBound.{u} m B) (hle : B ≤ B') :
    ValidSumBound.{u} m B' := by
  refine ⟨hB.1.trans hle, fun G _ _ htor τ hτ X => ?_⟩
  obtain ⟨H, hH⟩ := hB.2 G htor τ hτ X
  refine ⟨H, hH.trans ?_⟩
  have hd := ruzsaDist_nonneg X X.neg
  nlinarith

theorem cover_at_coefficient (hm : 2 ≤ m) (ht : HasTorsion m G) {b : ℝ}
    {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hd : (Bplus m ≤ b ∧ ((A+A).card : ℝ) ≤ K * A.card) ∨
      (B m ≤ b ∧ ((A-A).card : ℝ) ≤ K * A.card)) :
    ∃ (S : AddSubgroup G) (X : Finset G), Finite S ∧ Nat.card S ≤ A.card ∧
      (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K ^ (1+b) ∧ ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  classical
  let U := AddSubgroup.closure (A : Set G)
  have htU := hasTorsion_subgroup ht U
  have hf : Finite U := AddCommGroup.finite_of_fg_isAddTorsion U (fun x =>
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,by omega,htU x⟩)
  let _ := Fintype.ofFinite U
  let B : Finset U := Finset.univ.filter (fun x => x.val ∈ A)
  have he : B.image U.subtype = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp ha).2
    · intro hx
      exact Finset.mem_image.mpr ⟨⟨x,AddSubgroup.subset_closure hx⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
  have hi : Function.Injective U.subtype := fun _ _ h => Subtype.ext h
  have hc : B.card = A.card := by rw [← he, Finset.card_image_of_injective B hi]
  have hB : B.Nonempty := Finset.card_pos.mp (hc.trans_gt (Finset.card_pos.mpr hA))
  have hdB : (ValidSumBound.{0} m b ∧ ((B+B).card : ℝ) ≤ K * B.card) ∨
      (ValidDiagBound.{0} m b ∧ ((B-B).card : ℝ) ≤ K * B.card) := by
    rw [hc]
    rcases hd with ⟨hb,hd⟩|⟨hb,hd⟩
    · left
      refine ⟨ValidSumBound.mono (least_Bplus hm).1 hb,?_⟩
      rwa [← Finset.card_image_of_injective (B+B) hi,Finset.image_add,he]
    · right
      refine ⟨ValidDiagBound.mono (least_B hm).1 hb,?_⟩
      have hh : (B-B).image U.subtype = A-A := by
        ext t
        rw [← he]
        simp only [Finset.mem_sub,Finset.mem_image]
        constructor
        · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
          exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,(map_sub U.subtype a b).symm⟩
        · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
          exact ⟨_,⟨a,ha,b,hb,rfl⟩,map_sub U.subtype a b⟩
      rwa [← Finset.card_image_of_injective (B-B) hi,hh]
  obtain ⟨S,X,hS,hX,hcov⟩ := cover_from_sign hm htU hB hdB
  refine ⟨S.map U.subtype,X.image U.subtype,
    Finite.of_equiv S (S.equivMapOfInjective U.subtype hi).toEquiv,?_,?_,?_⟩
  · rw [AddSubgroup.card_map_of_injective hi,Nat.card_eq_fintype_card,← Dist.subgroupFinset_card,← hc]
    exact hS
  · rwa [Finset.card_image_of_injective _ hi]
  · intro a ha
    rw [← he] at ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x,hx,hvx⟩ := hcov v hv
    exact ⟨_,Finset.mem_image_of_mem _ hx,AddSubgroup.mem_map.mpr ⟨_,hvx,map_sub U.subtype v x⟩⟩

theorem finite_cover (hm : 2 ≤ m) (ht : HasTorsion m G) {b : ℝ}
    (h : ValidDiagBound.{0} m b ∧ ValidSumBound.{0} m b)
    {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hd : ((A+A).card : ℝ) ≤ K * A.card ∨ ((A-A).card : ℝ) ≤ K * A.card) :
    ∃ (S : AddSubgroup G) (X : Finset G), Finite S ∧ Nat.card S ≤ A.card ∧
      (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K ^ (1+b) ∧ ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  exact cover_at_coefficient hm ht hA (hd.imp (And.intro ((least_Bplus hm).2 h.2))
    (And.intro ((least_B hm).2 h.1)))

theorem log_cover_ambient (hm : 2 ≤ m) (ht : HasTorsion m G)
    {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hd : ((A+A).card : ℝ) ≤ K * A.card ∨ ((A-A).card : ℝ) ≤ K * A.card) :
    ∃ (S : AddSubgroup G) (X : Finset G), Finite S ∧ Nat.card S ≤ A.card ∧
      (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K ^ (188*(Nat.clog 2 m:ℝ)-72) ∧
      ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  rw [show 188*(Nat.clog 2 m:ℝ)-72 = 1 + logCoeff m by unfold logCoeff; ring]
  exact finite_cover hm ht (log_upper hm) hA hd

theorem ternary_cover_ambient (ht : HasTorsion 3 G)
    {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hd : ((A+A).card : ℝ) ≤ K * A.card ∨ ((A-A).card : ℝ) ≤ K * A.card) :
    ∃ (S : AddSubgroup G) (X : Finset G), Finite S ∧ Nat.card S ≤ A.card ∧
      (X.card : ℝ) ≤ 3 * K ^ (797/50 : ℝ) ∧ ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  have h := finite_cover (by decide : 2 ≤ 3) ht ternary_upper hA hd
  have he : maxPrimeFactor 3 = 3 := by simpa using maxPrimeFactor_prime_pow (a := 1) Nat.prime_three le_rfl
  rw [he,show (1+747/50 : ℝ) = 797/50 by norm_num] at h
  exact_mod_cast h

end PFRLogM
