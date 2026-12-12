module

public import PFRLogM.Independent

@[expose] public section

/-!
Adding a column to the projected pair can only increase the score. The width
retains information about the entire sum, including coordinates discarded by
the projection. The grid proof uses this for both the identity and first projection.
-/

namespace PFRLogM
noncomputable section

variable {G S T : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup S] [Fintype S]
  [AddCommGroup T] [Fintype T]
variable {τ : Dist G → ℝ} {q : ℝ} {X Y : Dist G}

def meanH (X Y : Dist G) := (H X + H Y)/2
def width (π : S →+ T) (R R' : Dist S) :=
  C (R.prod R') (fun p => π p.1) (fun p => p.1+p.2)
def score (q : ℝ) (π : S →+ T) (R R' : Dist S) :=
  width π R R' - (1-q)*meanH (R.map π) (R'.map π)
def push (R : Dist S) (X : Dist G) (f : G →+ S) := R.conv (X.map f)

theorem width_id (R R' : Dist S) :
    width (AddMonoidHom.id S) R R' = H R + H R' - H (R.conv R') := by
  have he := C_sum (R.prod R') Prod.fst Prod.snd
  change _ = H ((R.prod R').map id) - H (R.conv R') at he
  rw [Dist.map_id,H_prod] at he
  exact he

omit [AddCommGroup G] in
theorem map_id_hom_aux {β : Type*} [Fintype β] (μ : Dist β) :
    μ.map (fun x => x) = μ := μ.map_id

theorem score_id (q : ℝ) (R R' : Dist S) :
    score q (AddMonoidHom.id S) R R' = q * meanH R R' - D R R' := by
  unfold score
  rw [width_id]
  change _ - (1-q)*meanH (R.map id) (R'.map id) = _
  rw [Dist.map_id,Dist.map_id]
  unfold meanH D
  ring

theorem push_map (R : Dist S) (X : Dist G) (f : G →+ S) :
    (R.prod X).map (fun t => t.1 + f t.2) = push R X f := by
  unfold push Dist.conv
  calc _ = ((R.prod X).map (fun t => (id t.1,f t.2))).map (fun t => t.1+t.2) := by
            rw [Dist.map_comp]; rfl
       _ = _ := by rw [Dist.prod_map,Dist.map_id]

theorem push_C (R : Dist S) (X : Dist G) (π : S →+ T) (f : G →+ S) :
    C (R.prod X) Prod.snd (fun t => π (t.1 + f t.2)) =
      H X + H (R.map π) - H ((push R X f).map π) := by
  rw [C_eq]
  have he : E (R.prod X) (Prod.snd ⊚ fun t => π (t.1 + f t.2)) =
      E (R.prod X) (fun t => (π t.1,id t.2)) := by
    apply E_eq <;> intro i j h <;> simp only [pair,Prod.mk.injEq,map_add,id] at h ⊢
    · have h1 := h.1
      rw [h.1,add_left_inj] at h
      exact ⟨h.2,h1⟩
    · simp [h.1,h.2]
  rw [he,E_prod,add_comm]
  unfold E
  rw [Dist.map_id,← push_map,Dist.map_comp]
  rfl

theorem C_left {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (μ : Dist α) (ν : Dist β) (X : α → γ) (L : α → δ) :
    C (μ.prod ν) (fun t => X t.1) (fun t => L t.1) = C μ X L :=
  congrArg H_cond (map_left μ ν (X ⊚ L))

theorem C_right {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (μ : Dist α) (ν : Dist β) (X : β → γ) (L : β → δ) :
    C (μ.prod ν) (fun t => X t.2) (fun t => L t.2) = C ν X L :=
  congrArg H_cond (map_right μ ν (X ⊚ L))

set_option maxHeartbeats 1200000 in
theorem score_push (a : Extremal τ q X Y) (π : S →+ T) (R R' : Dist S) (f : G →+ S) :
    score q π R R' ≤ score q π (push R X f) (push R' Y f) := by
  let Ω := (S × G) × S × G
  let μ : Dist Ω := (R.prod X).prod (R'.prod Y)
  let U : Ω → G := fun t => t.1.2
  let V : Ω → G := fun t => t.2.2
  let F : S × G → S := fun t => t.1+f t.2
  let A : Ω → T := fun t => π (F t.1)
  let B : Ω → T := fun t => π (F t.2)
  let Z : Ω → S := fun t => t.1.1 + t.2.1
  let W : Ω → S := fun t => F t.1 + F t.2
  let I : Ω → T := fun t => π t.1.1
  have hU : μ.map U = X := by
    unfold μ U
    rw [map_left _ _ Prod.snd,Dist.map_snd_eq_snd,Dist.prod_snd]
  have hV : μ.map V = Y := by
    unfold μ V
    rw [map_right _ _ Prod.snd,Dist.map_snd_eq_snd,Dist.prod_snd]
  have hA : C μ U A = H X + H (R.map π) - H ((push R X f).map π) :=
    (C_left (R.prod X) (R'.prod Y) Prod.snd (fun t => π (F t))).trans (push_C R X π f)
  have hB : C μ V B = H Y + H (R'.map π) - H ((push R' Y f).map π) :=
    (C_right (R.prod X) (R'.prod Y) Prod.snd (fun t => π (F t))).trans (push_C R' Y π f)
  have hi : C μ (U ⊚ V) (A ⊚ B) = C μ U A + C μ V B := by
    rw [hA,hB,← push_C,← push_C]
    exact C_prod (R.prod X) (R'.prod Y) Prod.snd Prod.snd (π ∘ F) (π ∘ F)
  have hcx := (abs_le.mp (P_cond a.adm μ U A)).2
  have hcy := (abs_le.mp (P_cond a.adm μ V B)).2
  unfold E at hcx hcy
  rw [hU] at hcx
  rw [hV] at hcy
  have hl := a.split μ U V A B hi
  have htop : C μ A W = width π (push R X f) (push R' Y f) := by
    unfold width
    rw [← push_map,← push_map,← Dist.prod_map]
    unfold C
    rw [Dist.map_comp]
    rfl
  have hbase : C μ (I ⊚ U) (Z ⊚ (U+V)) =
      width π R R' + (H X + H Y - H (X.conv Y)) := by
    rw [← width_id]
    have h := C_prod (R.prod R') (X.prod Y) (fun t => π t.1) Prod.fst
      (fun t => t.1+t.2) (fun t => t.1+t.2)
    unfold C at h
    rw [← map_swap_middle, Dist.map_comp] at h
    exact h
  have hcoord : C μ (I ⊚ U) (Z ⊚ (U+V)) = C μ (U ⊚ A) (Z ⊚ (U+V)) := by
    rw [C_eq,C_eq]; congr 1
    apply E_eq <;> intro i j h <;> simp only [pair,Prod.mk.injEq,A,I,F,map_add,U] at h ⊢
    · exact ⟨⟨h.1.2,by rw [h.1.1,h.1.2]⟩,h.2⟩
    · have h' := h.1.2
      rw [h.1.1,add_left_inj] at h'
      exact ⟨⟨h',h.1.1⟩,h.2⟩
  have hw : (Z ⊚ (U+V)) ⪰ W := by
    have he (t : Ω) : W t = Z t + f ((U+V) t) := by simp [W,F,Z,U,V,add_add_add_comm]
    intro i j h
    rw [he,he,(Prod.mk.inj h).1,(Prod.mk.inj h).2]
  have hf : (A ⊚ Z ⊚ (U+V)) ⪰ ((U+V) ⊚ A ⊚ B) := by
    have he (t : Ω) : B t = π (W t) - A t := by simp [B,A,W]
    intro i j h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext (Prod.mk.inj h₂).2 (Prod.ext h₁ (by change B i = B j; rw [he,he,hw i j h₂,h₁]))
  have h₁ := C_mono μ A hw
  have h₂ := C_mono μ U hf
  rw [C_complement,hi] at h₂
  rw [hcoord,C_chain] at hbase
  rw [htop] at h₁
  have hp := a.pos.le
  unfold score meanH
  unfold D at hl
  linarith only [h₁,h₂,hbase,hl,hA,hB,congrArg (q * ·) hA,congrArg (q * ·) hB,
    mul_le_mul_of_nonneg_left hcx hp,mul_le_mul_of_nonneg_left hcy hp]

end
end PFRLogM
