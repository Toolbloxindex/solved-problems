module

public import PFRLogM.Six

@[expose] public section

namespace PFRLogM.Ternary
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]
variable {τ : Dist G → ℝ} {X Y : Dist G}

theorem rotation_invariance (ht : HasTorsion 3 G) (ha : TwoSidedAdmissible τ) (X Y : Dist G) :
    let μ := law X Y
    C μ (l A + Z) W = C μ Z W ∧ P τ μ (l A + Z) W = P τ μ Z W ∧
    C μ (l B + T) (Z ⊚ L) = C μ T (Z ⊚ L) ∧
    P τ μ (l B + T) (Z ⊚ L) = P τ μ T (Z ⊚ L) := by
  intro μ
  let f : Six G → Six G := fun v => (rot v.1,v.2)
  have he : μ.map f = μ := (Dist.prod_map (row X X) (row Y Y) rot id).trans
    (by rw [row_rot, Dist.map_id]; rfl)
  have hZ (v : Six G) : Z (f v) = (l A + Z : Six G → G) v := by
    simp only [Z,l,r,f,Pi.add_apply,(rotation ht v.1).2.1]
    abel
  have hT (v : Six G) : T (f v) = (l B + T - l A : Six G → G) v := by
    simp only [T,l,r,f,Pi.add_apply,Pi.sub_apply,(rotation ht v.1).2.2]
    abel
  have hL (v : Six G) : L (f v) = L v := Prod.ext (rotation ht v.1).1 rfl
  have e₁ : μ.map ((l A + Z) ⊚ W) = μ.map (Z ⊚ W) := by
    conv_rhs => lhs; rw [← he]
    rw [Dist.map_comp]
    congr 1
    funext v
    exact Prod.ext (hZ v).symm (congrArg (· + A v.2) (rotation ht v.1).1.symm)
  let R := (l A + Z : Six G → G) ⊚ L
  have e₂ : μ.map ((l B + T - l A) ⊚ R) = μ.map (T ⊚ Z ⊚ L) := by
    conv_rhs => lhs; rw [← he]
    rw [Dist.map_comp]
    congr 1
    funext v
    exact Prod.ext (hT v).symm (Prod.ext (hZ v).symm (hL v).symm)
  have hl : (Z ⊚ L : Six G → _) ⪰ R := by
    intro i j h
    simp only [pair,L,Prod.mk.injEq] at h
    simp [pair,R,L,h.1,h.2.1,h.2.2]
  have hr : R ⪰ (Z ⊚ L) := by
    intro i j h
    simp only [R,pair,L,Prod.mk.injEq,Pi.add_apply] at h
    obtain ⟨h₁,h₂,h₃⟩ := h
    rw [h₂,add_right_inj] at h₁
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  have hs : R ⪰ ((l B + T : Six G → G) - (l B + T - l A)) := by
    rw [sub_sub_cancel]
    exact fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1
  refine ⟨C_map e₁,P_map τ e₁,?_,?_⟩
  · have hh : C μ (l B + T) (Z ⊚ L) = C μ (l B + T) R :=
      le_antisymm (C_mono _ _ hl) (C_mono _ _ hr)
    exact hh.trans ((C_shift μ hs).trans (C_map e₂))
  · exact (P_eq ha μ (l B + T) hl hr).trans ((P_shift ha μ hs).trans (P_map τ e₂))

def tailLabel (v : Six G) := (T v,v.1.2,v.2.2)

theorem tail_entropy (X Y : Dist G) :
    E (law X Y) tailLabel = H (X.conv Y) + 2*(H X + H Y) := by
  have he : (law X Y).map tailLabel =
      (X.conv Y).prod ((X.prod X).prod (Y.prod Y)) := by
    unfold Dist.conv
    conv_rhs => rhs; rw [← Dist.map_id ((X.prod X).prod (Y.prod Y))]
    rw [← Dist.prod_map,← map_swap_middle X (X.prod X) Y (Y.prod Y),Dist.map_comp]
    rfl
  unfold E
  rw [he,H_prod,H_prod,H_prod,H_prod]
  ring

theorem first_increment (ha : TwoSidedAdmissible τ) (X Y : Dist G) :
    let μ := law X Y
    P τ μ (l A) (Z ⊚ W) ≤ base τ X Y + C μ (l A) (Z ⊚ W) -
      meanH X Y + 2*D X Y := by
  intro μ
  have he : (tailLabel : Six G → _) ⪰ (Z ⊚ W) := by
    intro i j h
    obtain ⟨ht,hu,hv⟩ : T i = T j ∧ i.1.2 = j.1.2 ∧ i.2.2 = j.2.2 := by simpa [tailLabel] using h
    have hw (v : Six G) : W v = T v + (v.1.2.1+v.1.2.2) + (v.2.2.1+v.2.2.2) := by
      simp only [W,T,l,r,A,x,Pi.add_apply]; abel
    simp [pair,Z,l,r,B,hw,ht,hu,hv]
  have hi : Function.Injective (l A ⊚ tailLabel : Six G → _) := by
    intro i j h
    simp only [pair,l,A,tailLabel,T,r,x,Pi.add_apply,Prod.mk.injEq] at h
    obtain ⟨ha',ht,hu,hv⟩ := h
    rw [hu,add_left_inj] at ha'
    rw [ha',add_right_inj] at ht
    exact Prod.ext (Prod.ext ha' hu) (Prod.ext ht hv)
  have hc : C μ (l A) tailLabel = H X + H Y - H (X.conv Y) := by
    rw [C_eq,E_inj μ hi,tail_entropy]
    unfold μ law row
    rw [H_prod,H_prod,H_prod,H_prod,H_prod]
    ring
  have h₁ : (tailLabel : Six G → _) ⪰ (l A - l x) := by
    intro i j h
    simp [tailLabel] at h
    simp [l,A,x,h.2.1]
  have h₂ : (tailLabel : Six G → _) ⪰ (l A - (-r x)) := by
    intro i j h
    have heq (v : Six G) : (l A - (-r x) : Six G → G) v = T v + (v.1.2.1+v.1.2.2) := by
      simp only [T,l,r,A,x,Pi.sub_apply,Pi.neg_apply,Pi.add_apply]; abel
    simp [tailLabel] at h
    rw [heq,heq,h.1,h.2.1]
  have hX : μ.map (l x) = X := (map_left _ _ x).trans (row_x X X)
  have hY : μ.map (r x) = Y := (map_right _ _ x).trans (row_x Y Y)
  have hx := (abs_le.mp (P_cond ha μ (l x) tailLabel)).2
  have hy := (abs_le.mp (P_cond ha μ (r x) tailLabel)).2
  unfold E at hx hy
  rw [hX,← P_shift ha μ h₁,← C_shift μ h₁,hc] at hx
  rw [hY,← P_neg τ μ (r x),← C_neg μ (r x),← P_shift ha μ h₂,← C_shift μ h₂,hc] at hy
  have h := (abs_le.mp (P_refine ha μ (l A) he)).1
  rw [hc] at h
  unfold base meanH D
  linarith only [h,hx,hy]

end
end PFRLogM.Ternary
