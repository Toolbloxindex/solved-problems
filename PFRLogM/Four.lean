module

public import PFRLogM.Transitions

@[expose] public section

namespace PFRLogM.Ternary
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]
variable {τ : Dist G → ℝ} {X Y : Dist G}

abbrev Four (G : Type u) := (G × G) × G × G
def four (X Y : Dist G) := (X.prod X).prod (Y.prod Y)
def fst4 (v : Four G) := v.1.1
def snd4 (v : Four G) := v.2.1
def b (v : Four G) := v.1.1-v.1.2
def c (v : Four G) := v.2.1-v.2.2
def s (v : Four G) := v.1.1+v.2.1
def t (v : Four G) := v.1.2+v.2.2
def j (v : Four G) := v.1.1+v.2.2
def o (v : Four G) := v.1.2+v.2.1
def M : Tri G → G × G := B ⊚ (y+x)

def Kp (X Y : Dist G) := H ((X.conv X).conv (Y.conv Y)) - meanH X Y
def Km (X Y : Dist G) := E (four X Y) (s ⊚ b ⊚ c) - 3*meanH X Y
def Mp (X Y : Dist G) := meanH (Y.conv (X.conv X)) (X.conv (Y.conv Y)) - meanH X Y
def Mm (X Y : Dist G) := (E (row X Y) M + E (row Y X) M)/2 - 2*meanH X Y

theorem pair_C (X : Dist G) :
    C (X.prod X) Prod.fst (fun v => v.1-v.2) = 2*H X - H (X.sub X) := by
  rw [C_eq,E_inj]
  · rw [H_prod,two_mul]; rfl
  · intro i j h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    change i.1-i.2 = j.1-j.2 at h₂
    rw [h₁,sub_right_inj] at h₂
    exact Prod.ext h₁ h₂

theorem Km_lower (a : Extremal τ rate X Y) :
    D X Y + (1-rate)*(Hd X Y-meanH X Y) ≤ Km X Y := by
  let μ := four X Y
  have hc : C μ (fst4 ⊚ snd4) (b ⊚ c) = C μ fst4 b + C μ snd4 c := by
    have hh := C_prod (X.prod X) (Y.prod Y) Prod.fst Prod.fst
      (fun p => p.1-p.2) (fun p => p.1-p.2)
    exact hh.trans (congrArg₂ (· + ·) (C_left _ _ _ _).symm (C_right _ _ _ _).symm)
  have hu : C μ fst4 b = 2*H X - H (X.sub X) :=
    (C_left (X.prod X) (Y.prod Y) Prod.fst (fun p => p.1-p.2)).trans (pair_C X)
  have hv : C μ snd4 c = 2*H Y - H (Y.sub Y) :=
    (C_right (X.prod X) (Y.prod Y) Prod.fst (fun p => p.1-p.2)).trans (pair_C Y)
  have he : E μ (b ⊚ c) = H (X.sub X) + H (Y.sub Y) :=
    E_prod (X.prod X) (Y.prod Y) (fun p => p.1-p.2) (fun p => p.1-p.2)
  have hx : μ.map fst4 = X := (map_left _ _ Prod.fst).trans
    ((Dist.map_fst_eq_fst _).trans (Dist.prod_fst _ _))
  have hy : μ.map snd4 = Y := (map_right _ _ Prod.fst).trans
    ((Dist.map_fst_eq_fst _).trans (Dist.prod_fst _ _))
  have hp := (abs_le.mp (P_cond a.adm μ fst4 b)).2
  have hq := (abs_le.mp (P_cond a.adm μ snd4 c)).2
  unfold E at hp hq
  rw [hx,hu] at hp
  rw [hy,hv] at hq
  have hl := a.split μ fst4 snd4 b c hc
  rw [hu,hv,show (fst4 + snd4 : Four G → G) = s from rfl,C_eq,he] at hl
  change _ ≤ E μ (s ⊚ b ⊚ c) - 3*meanH X Y
  unfold Hd meanH rate
  unfold rate at hl
  linarith only [hp,hq,hl]

theorem Km_symm (X Y : Dist G) : Km X Y = Km Y X := by
  have he : (four X Y).map Prod.swap = four Y X := by
    unfold four; rw [Dist.map_swap_eq_swap,Dist.prod_swap]
  unfold Km E meanH
  rw [← he,Dist.map_comp,add_comm (H X)]
  apply congrArg (· - 3*((H Y+H X)/2))
  apply E_eq <;> simp [Determines,pair,s,b,c,add_comm,and_comm]

theorem Mm_sub (X Y : Dist G) :
    Km X Y + (Hd X Y-meanH X Y) ≤ 2*Mm X Y := by
  have aux (U V : Dist G) :
      Km U V + 3*meanH U V + H (U.sub U) ≤ 2*E (row U V) M := by
    let μ := four U V
    have h₁ : E μ (s ⊚ b) = E (row U V) M := by
      rw [E_comm]
      have hv : μ.map (fun v => (v.2.1,v.1)) = row U V := by
        have h := Dist.prod_map (U.prod U) (V.prod V) id Prod.fst
        rw [Dist.map_id,Dist.map_fst_eq_fst,Dist.prod_fst] at h
        rw [show row U V = ((U.prod U).prod V).swap from (Dist.prod_swap _ _).symm,
          ← Dist.map_swap_eq_swap,← h,Dist.map_comp]
        rfl
      unfold E
      rw [← hv,Dist.map_comp]
      rfl
    have h₂ : E μ (j ⊚ b) = E (row U V) M := by
      rw [E_comm]
      have hv : μ.map (fun v => (v.2.2,v.1)) = row U V := by
        have h := Dist.prod_map (U.prod U) (V.prod V) id Prod.snd
        rw [Dist.map_id,Dist.map_snd_eq_snd,Dist.prod_snd] at h
        rw [show row U V = ((U.prod U).prod V).swap from (Dist.prod_swap _ _).symm,
          ← Dist.map_swap_eq_swap,← h,Dist.map_comp]
        rfl
      unfold E
      rw [← hv,Dist.map_comp]
      rfl
    have h₃ : E μ b = H (U.sub U) :=
      congrArg H (map_left (U.prod U) (V.prod V) (fun v => v.1-v.2))
    have h₄ : E μ ((s ⊚ j) ⊚ b) = E μ (s ⊚ b ⊚ c) := by
      have hh (v : Four G) : c v = s v - j v := by simp [c,s,j]
      apply E_eq
      · intro i k h
        simp only [pair,Prod.mk.injEq] at h
        simp [pair,hh,h.1.1,h.1.2,h.2]
      · intro i k h
        simp only [pair,Prod.mk.injEq] at h
        obtain ⟨ha,hb,hc⟩ := h
        rw [hh,hh,ha,sub_right_inj] at hc
        exact Prod.ext (Prod.ext ha hc) hb
    have hs := C_sub μ s j b
    rw [C_eq,C_eq,C_eq,h₁,h₂,h₃,h₄] at hs
    unfold Km
    unfold μ at hs
    linarith only [hs]
  have h := aux Y X
  rw [Km_symm Y X] at h
  have g := aux X Y
  unfold Mm Hd meanH at *
  linarith only [h,g]

theorem K_joint (X Y : Dist G) : Kp X Y + Km X Y ≤ 4*D X Y := by
  let μ := four X Y
  have hmap : μ.map (s ⊚ t) = (X.conv Y).prod (X.conv Y) := by
    unfold Dist.conv
    rw [← Dist.prod_map,← map_swap_middle X X Y Y,Dist.map_comp]
    rfl
  have hmap' : μ.map (j ⊚ o) = (X.conv Y).prod (X.conv Y) := by
    have he := Dist.prod_map (X.prod X) (Y.prod Y) id Prod.swap
    rw [Dist.map_id,Dist.map_swap_eq_swap,Dist.prod_swap] at he
    rw [← hmap]
    conv_rhs => lhs; rw [show μ = μ.map (fun p => (id p.1,Prod.swap p.2)) from he.symm]
    rw [Dist.map_comp]; rfl
  have he (v : Four G) : b v = j v - t v := by simp [b,j,t]
  have hf (v : Four G) : c v = s v - j v := by simp [c,s,j]
  have hdet : E μ (s ⊚ b ⊚ c) = E μ (j ⊚ s ⊚ t) := by
    apply E_eq <;> intro i k h <;> simp only [pair,Prod.mk.injEq] at h ⊢
    · obtain ⟨ha,hb,hc⟩ := h
      rw [hf,hf,ha,sub_right_inj] at hc
      rw [he,he,hc,sub_right_inj] at hb
      exact ⟨hc,ha,hb⟩
    · simp [he,hf,h.1,h.2.1,h.2.2]
  have hsum : (j + o : Four G → G) = s + t := by funext v; simp [j,o,s,t]; abel
  have hbound := C_mono μ j (L := s ⊚ t) (R := j+o) (by
    rw [hsum]; exact fun _ _ h => congrArg₂ (· + ·) (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  rw [C_sum,C_eq,← hdet,hsum] at hbound
  have hs : μ.map (s+t) = (X.conv X).conv (Y.conv Y) := by
    unfold Dist.conv
    rw [← Dist.prod_map,Dist.map_comp]
    congr 1
    funext v
    simp [s,t]; abel
  unfold E at hbound
  rw [hmap,hmap',H_prod,hs] at hbound
  unfold Kp Km D E meanH
  unfold μ at hbound
  linarith only [hbound]

theorem Kp_lower (a : Extremal τ rate X Y) :
    D X Y + (1-rate)*(H2 X Y-meanH X Y) ≤ Kp X Y := by
  have h := a.test (X.conv X) (Y.conv Y)
  unfold rate D at h
  unfold rate Kp D H2 meanH
  linarith only [h,(abs_le.mp (cost_conv a.adm X X)).2,(abs_le.mp (cost_conv a.adm Y Y)).2]

theorem Mp_sub (X Y : Dist G) : Kp X Y + (H2 X Y-meanH X Y) ≤ 2*Mp X Y := by
  have h := kvm_three (X.conv X) Y Y
  have g := kvm_three (Y.conv Y) X X
  rw [Dist.conv_assoc,Dist.conv_comm (X.conv X) Y] at h
  rw [Dist.conv_assoc,Dist.conv_comm (Y.conv Y) X,Dist.conv_comm (Y.conv Y) (X.conv X)] at g
  unfold Kp Mp H2 meanH
  linarith only [h,g]

theorem d_lower (a : Extremal τ rate X Y) : D X Y ≤ Hd X Y - meanH X Y := by
  have h := a.test X X.neg
  have g := a.test Y Y.neg
  rw [cost_neg] at h g
  unfold D at h g
  rw [H_neg,← Dist.sub_eq_conv_neg] at h g
  unfold D Hd meanH
  linarith only [h,g]

end
end PFRLogM.Ternary
