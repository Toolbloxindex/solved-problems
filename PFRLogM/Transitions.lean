module

public import PFRLogM.Rotation

@[expose] public section

namespace PFRLogM.Ternary
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]
variable {τ : Dist G → ℝ} {X Y : Dist G}

def rate : ℝ := 50/747

def transition (k m h e z r : ℝ) :=
  (1+rate)*(k-rate*z-2*e) + k-rate*r-4*e ≤ (1+rate)*(m-h)

theorem anchored {α : Type u} [Fintype α] {p k : ℝ} (a : Comparison τ rate p k)
    (μ : Dist (Six G)) (U V : Six G → G) (J : Six G → α)
    (he : C μ (V+U) J = C μ U J) (hp : P τ μ (V+U) J = P τ μ U J)
    {z r : ℝ} (hz : P τ μ V (U ⊚ J) ≤ p + z) (hr : P τ μ U J ≤ p + r) :
    transition k (C μ U J) (C μ V (U ⊚ J)) (C μ V J - C μ V (U ⊚ J)) z r := by
  have hh := (shear_step a.adm μ U V J he).twice a
  rw [hp] at hh
  unfold transition rate
  unfold rate at hh
  linarith only [hh,hz,hr]

omit [AddCommGroup G] in
theorem info_swap {Ω α : Type*} [Fintype Ω] [Fintype α] (μ : Dist Ω)
    (U V : Ω → G) (J : Ω → α) :
    C μ U J - C μ U (V ⊚ J) = C μ V J - C μ V (U ⊚ J) := by
  have h := C_comm μ U V J
  rw [C_chain,C_chain] at h
  linarith

theorem middle_cost (ht : HasTorsion 3 G) (ha : TwoSidedAdmissible τ) (X Y : Dist G) :
    let μ := law X Y
    let v := Ho X Y-H3 X Y
    P τ μ Z W ≤ base τ X Y + (middle X Y + C μ Z W - v) ∧
    P τ μ (l B) (T ⊚ Z ⊚ L) ≤ base τ X Y + (middle X Y + v - C μ (l B) (T ⊚ Z ⊚ L)) := by
  intro μ v
  obtain ⟨hc,hi,hp,_⟩ := coords ht ha X Y
  have h : (L : Six G → _) ⪰ W := fun _ _ e =>
    congrArg₂ (· + ·) (Prod.mk.inj e).1 (Prod.mk.inj e).2
  have hg : (T ⊚ Z ⊚ L : Six G → _) ⪰ L := fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).2
  have hu : (T ⊚ Z ⊚ L : Six G → _) ⪰ Z := fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1
  constructor
  · have h₁ := P_add ha (law X Y) (l B) (r B) L hi
    have h₂ := P_add ha (law X Y) (r B) (l B) L (by rw [C_comm,hi,add_comm])
    rw [add_comm (r B) (l B)] at h₂
    have h₃ := (abs_le.mp (P_refine ha μ Z h)).1
    unfold μ Z v at *
    linarith only [h₁,h₂,h₃,hp,hc,hi]
  · have h₁ := (abs_le.mp (P_refine ha μ (l B) hg)).2
    have h₂ := (abs_le.mp (P_refine ha μ (r B) hg)).2
    have h₃ := P_complement ha μ (l B) (r B) (T ⊚ Z ⊚ L) hu
    have h₄ : C μ (l B) (T ⊚ Z ⊚ L) = C μ (r B) (T ⊚ Z ⊚ L) := by
      rw [← C_neg μ (r B)]
      apply C_shift
      rw [sub_neg_eq_add]
      exact hu
    unfold μ v at *
    linarith only [h₁,h₂,h₃,h₄,hp,hc,hi]

theorem last_cost (ha : TwoSidedAdmissible τ) (X Y : Dist G) :
    let μ := law X Y
    P τ μ T (Z ⊚ L) ≤ base τ X Y + (meanH X Y + 2*D X Y - C μ T (Z ⊚ L)) := by
  intro μ
  have h := (abs_le.mp (P_cond ha μ T (Z ⊚ L))).2
  unfold E at h
  rw [map_T] at h
  have h₁ := (abs_le.mp (cost_conv ha X Y)).2
  have h₂ := (abs_le.mp (cost_conv ha Y X)).2
  rw [Dist.conv_comm] at h₂
  unfold base meanH D
  linarith only [h,h₁,h₂]

theorem ternary_transitions (ht : HasTorsion 3 G) (a : Extremal τ rate X Y) :
    let μ := law X Y
    let k := D X Y
    let h := meanH X Y
    let v := Ho X Y - H3 X Y
    let e := C μ Z W - C μ Z L
    let f := C μ T (Z ⊚ L) - C μ T F
    let h₁ := 2*H3 X Y - E μ W - e
    let h₂ := 2*v - C μ Z L - f
    0 ≤ e ∧ 0 ≤ f ∧
    transition k (C μ Z W) h₁ e (h₁-h+2*k) (middle X Y+C μ Z W-v) ∧
    transition k (C μ T (Z ⊚ L)) h₂ f (middle X Y+v-h₂) (h+2*k-C μ T (Z ⊚ L)) := by
  intro μ k h v e f h₁ h₂
  have hL : C μ Z (l A ⊚ W) = C μ Z L := by
    apply le_antisymm <;> apply C_mono
    · intro i j hh
      simp only [pair,W,Pi.add_apply,Prod.mk.injEq] at hh
      obtain ⟨hu,hv⟩ := hh
      rw [hu,add_right_inj] at hv
      exact Prod.ext hu hv
    · intro i j hh
      obtain ⟨hu,hv⟩ := Prod.mk.inj hh
      exact Prod.ext hu (congrArg₂ (· + ·) hu hv)
  have hF : C μ T (l B ⊚ Z ⊚ L) = C μ T F := by
    apply le_antisymm <;> apply C_mono <;> intro i j hh <;>
      simp only [pair,F,Z,L,l,r,Pi.add_apply,Prod.mk.injEq] at hh ⊢
    · obtain ⟨hu,hv,hw⟩ := hh
      rw [hu,add_right_inj] at hv
      exact ⟨⟨hu,hw.1⟩,hv,hw.2⟩
    · simp [hh.1.1,hh.1.2,hh.2.1,hh.2.2]
  have he : C μ (l A) W - C μ (l A) (Z ⊚ W) = e := by
    rw [info_swap,hL]
  have hf : C μ (l B) (Z ⊚ L) - C μ (l B) (T ⊚ Z ⊚ L) = f := by
    rw [info_swap,hF]
  have hh₁ : C μ (l A) (Z ⊚ W) = h₁ := by
    unfold h₁
    rw [← he,(row_sums X Y).2]
    ring
  have hh₂ : C μ (l B) (T ⊚ Z ⊚ L) = h₂ := by
    have hh : C μ (l B) (Z ⊚ L) = 2*v - C μ Z L := by
      unfold Z
      rw [C_complement,(coords ht a.adm X Y).1]
    unfold h₂
    rw [← hf,hh]
    ring
  obtain ⟨hZ,pZ,hT,pT⟩ := rotation_invariance ht a.adm X Y
  obtain ⟨hc,hd⟩ := middle_cost ht a.adm X Y
  refine ⟨?_,?_,?_,?_⟩
  · rw [← he]
    exact sub_nonneg.mpr (C_mono _ _ (fun _ _ h => (Prod.mk.inj h).2))
  · rw [← hf]
    exact sub_nonneg.mpr (C_mono _ _ (fun _ _ h => (Prod.mk.inj h).2))
  · have hz := first_increment a.adm X Y
    have g := anchored a μ Z (l A) W hZ pZ (z := h₁-h+2*k) (by
      change P τ μ (l A) (Z ⊚ W) ≤ base τ X Y + _
      rw [← hh₁]
      unfold μ h k
      linarith only [hz]) hc
    rw [he,hh₁] at g
    exact g
  · have g := anchored a μ T (l B) (Z ⊚ L) hT pT hd (last_cost a.adm X Y)
    rw [hf,hh₂] at g
    exact g

end
end PFRLogM.Ternary
