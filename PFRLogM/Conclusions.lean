module

public import PFRLogM.Extremum

@[expose] public section

namespace PFRLogM
noncomputable section
open scoped Pointwise
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G] {b : ℝ} {m : ℕ}

def BinaryBound (G : Type u) [AddCommGroup G] [Fintype G] (b : ℝ) : Prop :=
  ∀ (τ : Dist G → ℝ), TwoSidedAdmissible τ → ∀ X Y : Dist G,
    ∃ S : AddSubgroup G, 2 * τ (Dist.uniformSubgroup S) ≤
      (cost τ X + cost τ Y)/2 + b * D X Y

theorem binary_of_extremal (hb : 0 < b)
    (hz : ∀ (τ : Dist G → ℝ) (X Y : Dist G), Extremal τ b⁻¹ X Y → D X Y = 0) :
    BinaryBound G b := by
  intro τ ht U V
  obtain ⟨X,Y,a⟩ := exists_extremal ht (inv_pos.mpr hb)
  have he := hz τ X Y a
  have hc := a.test U V
  rw [he,zero_add,inv_mul_le_iff₀ hb] at hc
  rw [D_eq] at he
  obtain ⟨S,x,y,hx,hy⟩ := zero_ruzsaDist_eq_uniform_coset he
  refine ⟨S,?_⟩
  rw [hx,hy] at hc
  simp only [cost,Dist.neg_translate,Dist.uniformSubgroup_neg,ht.trans_inv,min_self] at hc
  unfold cost
  linarith

theorem cost_le (τ : Dist G → ℝ) (X : Dist G) : cost τ X ≤ 2*τ X :=
  mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)

theorem BinaryBound.both (hb : 0 ≤ b)
    (h : ∀ (G : Type u) [AddCommGroup G] [Fintype G], HasTorsion m G → BinaryBound G b) :
    ValidDiagBound.{u} m b ∧ ValidSumBound.{u} m b := by
  constructor <;> refine ⟨hb,?_⟩ <;> intro G _ _ ht τ hτ X
  · obtain ⟨S,hS⟩ := h G ht τ hτ X X.neg
    rw [D_eq,Dist.neg_neg,cost_neg] at hS
    exact ⟨S,by linarith [cost_le τ X]⟩
  · obtain ⟨S,hS⟩ := h G ht τ hτ X X
    rw [D_eq] at hS
    exact ⟨S,by linarith [cost_le τ X]⟩

theorem BinaryBound.distance (h : BinaryBound G b) (hb : 3 ≤ b) (X Y : Dist G) :
    ∃ S : AddSubgroup G, ruzsaDist X (Dist.uniformSubgroup S) ≤ b * ruzsaDist X Y := by
  let τ := fun Z : Dist G => ruzsaDist X Z
  obtain ⟨S,hS⟩ := h τ (reference_twoSidedAdmissible X) X Y.neg
  rw [cost_neg,D_eq,Dist.neg_neg] at hS
  have h₁ := cost_le τ X
  have h₂ := cost_le τ Y
  have h₃ := ruzsaDist_triangle X X Y
  rw [ruzsaDist_comm Y X] at h₃
  unfold τ at hS h₁ h₂
  exact ⟨S,by linarith [mul_le_mul_of_nonneg_right hb (ruzsaDist_nonneg X Y)]⟩

theorem cover_from_sign {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hm : 2 ≤ m) (ht : HasTorsion m G)
    {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hd : (ValidSumBound.{0} m b ∧ ((A+A).card : ℝ) ≤ K * A.card) ∨
      (ValidDiagBound.{0} m b ∧ ((A-A).card : ℝ) ≤ K * A.card)) :
    ∃ (S : AddSubgroup G) (X : Finset G), (Dist.subgroupFinset S).card ≤ A.card ∧
      (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K ^ (1+b) ∧ ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  obtain ⟨y,hy⟩ := hA
  have hA : A.Nonempty := ⟨y,hy⟩
  have ha : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  rcases hd with ⟨h,hd⟩|⟨h,hd⟩
  · have hh : A.card ≤ (A+A).card := Finset.card_le_card_of_injOn (· + y)
      (fun _ hx => Finset.add_mem_add hx hy) (fun _ _ _ _ e => add_right_cancel e)
    have hK : 1 ≤ K := le_of_mul_le_mul_right (by rw [one_mul]; exact (Nat.cast_le.mpr hh).trans hd) ha
    exact covering_of_validSumBound_add hm ht h hA hK hd
  · have hh : A.card ≤ (A-A).card := Finset.card_le_card_of_injOn (· - y)
      (fun _ hx => Finset.sub_mem_sub hx hy) (fun _ _ _ _ e => sub_left_injective e)
    have hK : 1 ≤ K := le_of_mul_le_mul_right (by rw [one_mul]; exact (Nat.cast_le.mpr hh).trans hd) ha
    exact covering_of_validDiagBound_diff hm ht h hA hK hd

theorem cover_both {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hm : 2 ≤ m) (ht : HasTorsion m G)
    (h : ValidDiagBound.{0} m b ∧ ValidSumBound.{0} m b)
    {A : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hd : ((A+A).card : ℝ) ≤ K * A.card ∨ ((A-A).card : ℝ) ≤ K * A.card) :
    ∃ (S : AddSubgroup G) (X : Finset G), (Dist.subgroupFinset S).card ≤ A.card ∧
      (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K ^ (1+b) ∧ ∀ a ∈ A, ∃ x ∈ X, a-x ∈ S := by
  exact cover_from_sign hm ht hA (hd.imp (And.intro h.2) (And.intro h.1))

end
end PFRLogM
