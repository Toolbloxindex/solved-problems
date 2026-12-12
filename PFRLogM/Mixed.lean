module

public import PFRLogM.Four

@[expose] public section

/-!
Exchanging one entry of the two triples gives a second partition of the six
independent variables. Comparing the two partitions controls both signs of the
four-entry and six-entry entropy expressions.
-/

namespace PFRLogM.Ternary
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]
variable {τ : Dist G → ℝ} {X Y : Dist G}

def exchange (v : Six G) : Six G := ((v.2.1,v.1.2),(v.1.1,v.2.2))
def mixed (X Y : Dist G) := (row X Y).prod (row Y X)
def J : Six G → (G × G) × G × G := l M ⊚ r M

omit [AddCommGroup G] in
theorem map_exchange (X Y : Dist G) : (law X Y).map exchange = mixed X Y := by
  let e : Six G ≃ Six G := ⟨exchange,exchange,fun _ => rfl,fun _ => rfl⟩
  ext ⟨⟨a,b,c⟩,⟨d,f,g⟩⟩
  erw [Dist.map_p_equiv _ e]
  change (X.p d * (X.p b * X.p c)) * (Y.p a * (Y.p f * Y.p g)) = (Y.p a * (X.p b * X.p c)) * (X.p d * (Y.p f * Y.p g))
  ring

omit [Fintype G] in
theorem observations (ht : HasTorsion 3 G) :
    let I := (T ⊚ J : Six G → _) ∘ exchange
    (T ⊚ F) ⪰ I ∧ I ⪰ (T ⊚ F) := by
  intro I
  have he (v : Six G) : I v = (T v,(B v.1,T v - A v.1 - B v.1),(B v.2,T v - A v.2 - B v.2)) := by
    change (x v.2 + x v.1,(B v.1,y v.1+x v.2),(B v.2,y v.2+x v.1)) = _
    rw [rec_y ht v.1, rec_y ht v.2]
    simp only [T,l,r,Pi.add_apply,Prod.mk.injEq]
    exact ⟨by abel,⟨trivial,by abel⟩,trivial,by abel⟩
  constructor
  · intro i j h
    simp only [pair,F,l,r,Prod.mk.injEq] at h
    rw [he,he,h.1,h.2.1.1,h.2.1.2,h.2.2.1,h.2.2.2]
  · intro i j h
    rw [he,he] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨ht',⟨hb,ha⟩,hc,hd⟩ := h
    rw [ht',hb,sub_left_inj,sub_right_inj] at ha
    rw [ht',hc,sub_left_inj,sub_right_inj] at hd
    exact Prod.ext ht' (Prod.ext (Prod.ext hb ha) (Prod.ext hc hd))

theorem mixed_C (ht : HasTorsion 3 G) (X Y : Dist G) :
    C (mixed X Y) T J = C (law X Y) T F + 2*Ho X Y - 2*Mm X Y - 4*meanH X Y := by
  have he : E (mixed X Y) (T ⊚ J) = E (law X Y) (T ⊚ F) := by
    unfold E
    rw [← map_exchange,Dist.map_comp]
    exact E_eq _ (observations ht).2 (observations ht).1
  have h₁ : E (mixed X Y) J = E (row X Y) M + E (row Y X) M := E_prod _ _ M M
  have h₂ : E (law X Y) F = E (row X X) (B ⊚ A) + E (row Y Y) (B ⊚ A) :=
    E_prod _ _ (B ⊚ A) (B ⊚ A)
  rw [C_eq,C_eq,he,h₁,h₂]
  unfold Ho Mm
  ring

theorem mix_row_C (X Y : Dist G) :
    C (row X Y) x M = H Y + 2*H X - E (row X Y) M := by
  have hi : Function.Injective (x ⊚ M : Tri G → _) := by
    intro i j h
    simp only [pair,x,M,B,y,Pi.add_apply,Prod.mk.injEq] at h
    obtain ⟨hx,hb,hy⟩ := h
    rw [hx,add_left_inj] at hy
    rw [hy,sub_right_inj] at hb
    exact Prod.ext hx (Prod.ext hy hb)
  rw [C_eq,E_inj _ hi]
  unfold row
  rw [H_prod,H_prod,two_mul]

theorem mixed_minus (ht : HasTorsion 3 G) (a : Extremal τ rate X Y) :
    D X Y + (1-rate)*Mm X Y ≤ C (law X Y) T F + 2*Ho X Y - 5*meanH X Y := by
  let μ := mixed X Y
  have h₁ : C μ (l x) (l M) = C (row X Y) x M := C_left _ _ x M
  have h₂ : C μ (r x) (r M) = C (row Y X) x M := C_right _ _ x M
  have hi : C μ (l x ⊚ r x) (l M ⊚ r M) = C μ (l x) (l M) + C μ (r x) (r M) := by
    rw [h₁,h₂]
    exact C_prod _ _ x x M M
  have h := a.split μ (l x) (r x) (l M) (r M) hi
  have h₃ : C μ (l x + r x) (l M ⊚ r M) =
      C (law X Y) T F + 2*Ho X Y - 2*Mm X Y - 4*meanH X Y := mixed_C ht X Y
  have hp := (abs_le.mp (P_cond a.adm μ (l x) (l M))).2
  have hq := (abs_le.mp (P_cond a.adm μ (r x) (r M))).2
  have hx : μ.map (l x) = Y := (map_left _ _ x).trans (row_x X Y)
  have hy : μ.map (r x) = X := (map_right _ _ x).trans (row_x Y X)
  unfold E at hp hq
  rw [hx,h₁,mix_row_C] at hp
  rw [hy,h₂,mix_row_C] at hq
  rw [h₃,h₁,h₂,mix_row_C,mix_row_C] at h
  unfold Mm meanH rate at h ⊢
  linarith only [h,hp,hq]

theorem mixed_plus (a : Extremal τ rate X Y) :
    D X Y + (1-rate)*Mp X Y ≤ E (law X Y) W - meanH X Y := by
  have h := a.test (Y.conv (X.conv X)) (X.conv (Y.conv Y))
  rw [(row_sums X Y).1,row_A,row_A,conv_swap X (X.conv X) Y]
  unfold D at h
  rw [conv_swap Y (X.conv X) X,Dist.conv_comm Y X] at h
  unfold D rate Mp meanH
  unfold rate at h
  linarith only [h,(abs_le.mp (cost_conv a.adm Y (X.conv X))).2,
    (abs_le.mp (cost_conv a.adm X (Y.conv Y))).2]

end
end PFRLogM.Ternary
