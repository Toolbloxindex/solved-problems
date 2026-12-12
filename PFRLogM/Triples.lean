module

public import PFRLogM.ShearBounds

@[expose] public section

/-!
The six entries form two independent triples. Each triple is observed through
three successive coordinates. In characteristic three, cycling the three entries
preserves the first coordinate and changes the second by the first.
-/

namespace PFRLogM.Ternary
noncomputable section
universe u

abbrev Tri (G : Type u) := G × G × G
abbrev Six (G : Type u) := Tri G × Tri G
variable {G : Type u} [AddCommGroup G] [Fintype G]
variable {τ : Dist G → ℝ} {X Y : Dist G}

def row (X Y : Dist G) := Y.prod (X.prod X)
def law (X Y : Dist G) := (row X X).prod (row Y Y)
def x (v : Tri G) := v.1
def y (v : Tri G) := v.2.1
def z (v : Tri G) := v.2.2
def A (v : Tri G) := v.1 + (v.2.1+v.2.2)
def B (v : Tri G) := v.2.1-v.2.2
def rot (v : Tri G) : Tri G := (v.2.2,v.1,v.2.1)
def l {α : Type*} (f : Tri G → α) (t : Six G) := f t.1
def r {α : Type*} (f : Tri G → α) (t : Six G) := f t.2
def W : Six G → G := l A + r A
def Z : Six G → G := l B + r B
def T : Six G → G := l x + r x
def L : Six G → G × G := l A ⊚ r A
def F : Six G → (G × G) × G × G := l (B ⊚ A) ⊚ r (B ⊚ A)
def Q : Six G → Tri G := T ⊚ (l y + r y) ⊚ (l z + r z)

def H2 (X Y : Dist G) := meanH (X.conv X) (Y.conv Y)
def Hd (X Y : Dist G) := meanH (X.sub X) (Y.sub Y)
def H3 (X Y : Dist G) := (E (row X X) A + E (row Y Y) A)/2
def Ho (X Y : Dist G) := (E (row X X) (B ⊚ A) + E (row Y Y) (B ⊚ A))/2

omit [Fintype G] in
theorem three (ht : HasTorsion 3 G) (a : G) : a+a = -a := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [show 3 = 2+1 from rfl,add_smul,two_smul,one_smul] using ht a

omit [Fintype G] in
theorem rotation (ht : HasTorsion 3 G) (v : Tri G) :
    A (rot v) = A v ∧ B (rot v) = B v + A v ∧ x (rot v) = x v + B v - A v := by
  unfold A B x rot
  dsimp only
  constructor
  · abel
  constructor
  · rw [sub_eq_add_neg,← three ht v.2.1]
    abel
  · calc v.2.2 = -(v.2.2+v.2.2) := by rw [three ht, neg_neg]
         _ = _ := by abel

omit [Fintype G] in
theorem rec_z (ht : HasTorsion 3 G) (v : Tri G) : z v = x v + B v - A v :=
  (rotation ht v).2.2

omit [Fintype G] in
theorem rec_y (ht : HasTorsion 3 G) (v : Tri G) : y v = x v - A v - B v := by
  calc y v = -(v.2.1+v.2.1) := by rw [three ht, neg_neg]; rfl
       _ = _ := by unfold x A B; abel

omit [Fintype G] in
theorem tri_inj (ht : HasTorsion 3 G) :
    Function.Injective (x ⊚ B ⊚ A : Tri G → _) := by
  intro i j h
  obtain ⟨hx,hb,ha⟩ : x i = x j ∧ B i = B j ∧ A i = A j := by simpa [pair] using h
  have hy : y i = y j := by rw [rec_y ht i,rec_y ht j,hx,hb,ha]
  have hz : z i = z j := by rw [rec_z ht i,rec_z ht j,hx,hb,ha]
  exact Prod.ext hx (Prod.ext hy hz)

omit [AddCommGroup G] in
theorem row_rot (X : Dist G) : (row X X).map rot = row X X := by
  let e : Tri G ≃ Tri G :=
    ⟨rot,fun t => (t.2.1,t.2.2,t.1),fun _ => rfl,fun _ => rfl⟩
  ext ⟨a,b,c⟩
  erw [Dist.map_p_equiv _ e]
  change X.p b * (X.p c * X.p a) = X.p a * (X.p b * X.p c)
  ring

omit [AddCommGroup G] in
theorem row_x (X Y : Dist G) : (row X Y).map x = Y :=
  (Dist.map_fst_eq_fst _).trans (Dist.prod_fst _ _)
omit [AddCommGroup G] in
theorem row_y (X Y : Dist G) : (row X Y).map y = X :=
  (map_right Y (X.prod X) Prod.fst).trans ((Dist.map_fst_eq_fst _).trans (Dist.prod_fst _ _))
theorem row_A (X Y : Dist G) : (row X Y).map A = Y.conv (X.conv X) := by
  unfold row A
  calc _ = ((Y.prod (X.prod X)).map (fun p => (id p.1,p.2.1+p.2.2))).map (fun p => p.1+p.2) := by
            rw [Dist.map_comp]; rfl
       _ = _ := by rw [Dist.prod_map Y (X.prod X) id (fun p => p.1+p.2),Dist.map_id]; rfl

theorem row_B (X Y : Dist G) : (row X Y).map B = X.sub X :=
  map_right Y (X.prod X) (fun p => p.1-p.2)

theorem C_last (ht : HasTorsion 3 G) (X : Dist G) :
    C (row X X) x (B ⊚ A) = 3*H X - E (row X X) (B ⊚ A) := by
  rw [C_eq, E_inj _ (tri_inj ht)]
  unfold row
  rw [H_prod,H_prod]
  ring

theorem P_middle (ha : TwoSidedAdmissible τ) (X : Dist G) :
    P τ (row X X) B A ≤ cost τ X + H (X.conv X) + H (X.sub X) - 2*H X := by
  let μ := row X X
  have h₁ := (abs_le.mp (P_cond ha μ B A)).2
  have h₂ := (abs_le.mp (cost_conv ha X X.neg)).2
  have h₃ := (abs_le.mp (P_cond ha μ y (z ⊚ A))).2
  have hh : (z ⊚ A : Tri G → _) ⪰ (B-y) := by
    intro i j h
    simp [pair,z] at h
    simp [B,y,h.1]
  have hf : (z ⊚ A : Tri G → _) ⪰ A := fun _ _ h => (Prod.mk.inj h).2
  have h₄ := (abs_le.mp (P_refine ha μ B hf)).1
  rw [P_shift ha μ hh, C_shift μ hh] at h₄
  have he : C μ y (z ⊚ A) = 2*H X - H (X.conv X) := by
    have hi : Function.Injective (y ⊚ z ⊚ A : Tri G → _) := by
      intro i j h
      simp only [pair,y,z,A,Prod.mk.injEq] at h
      obtain ⟨hu,hv,hw⟩ := h
      rw [hu,hv,add_left_inj] at hw
      exact Prod.ext hw (Prod.ext hu hv)
    have hZ : E μ (z ⊚ A) = E μ (x ⊚ fun p => y p + z p) := by
      have hp : E μ (z ⊚ A) = E μ (x ⊚ A) := by
        unfold E
        conv_rhs => arg 1; lhs; rw [show μ = μ.map rot from (row_rot X).symm]
        rw [Dist.map_comp]
        congr 2
        funext t
        exact Prod.ext rfl (by simp [pair,rot,A]; abel)
      rw [hp]
      apply E_eq <;> intro i j h <;> simp only [pair,x,y,z,A,Prod.mk.injEq] at h ⊢
      · obtain ⟨h,g⟩ := h
        rw [h,add_right_inj] at g
        exact ⟨h,g⟩
      · rw [h.1,h.2]; simp
    rw [C_eq,E_inj μ hi,hZ]
    change H (X.prod (X.prod X)) - E (X.prod (X.prod X)) (fun p => (id p.1,p.2.1+p.2.2)) = _
    rw [H_prod,H_prod,E_prod X (X.prod X) id (fun p => p.1+p.2)]
    unfold E
    rw [Dist.map_id]
    unfold Dist.conv
    ring
  unfold E at h₁ h₃
  rw [row_B] at h₁
  rw [row_y,he] at h₃
  rw [he] at h₄
  rw [← Dist.sub_eq_conv_neg] at h₂
  change P τ μ B A ≤ _
  linarith only [h₁,h₂,h₃,h₄]

theorem P_last (ht : HasTorsion 3 G) (ha : TwoSidedAdmissible τ) (X : Dist G) :
    P τ (row X X) x (B ⊚ A) ≤ cost τ X + E (row X X) (B ⊚ A) - 2*H X := by
  have h := (abs_le.mp (P_cond ha (row X X) x (B ⊚ A))).2
  unfold E at h
  rw [row_x,C_last ht] at h
  linarith

end
end PFRLogM.Ternary
