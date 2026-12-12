module

public import PFRLogM.Shear

@[expose] public section

namespace PFRLogM
noncomputable section

universe u
variable {G : Type u} [AddCommGroup G] [Fintype G]
variable {m : ℕ} [NeZero m] {τ : Dist G → ℝ} {q p k : ℝ} {X Y : Dist G}

theorem C_trivial {Ω α : Type*} [Fintype Ω] [Fintype α] (μ : Dist Ω) (U : Ω → α)
    (L : Ω → PUnit.{u+1}) : C μ U L = E μ U := by
  rw [C_eq, E_eq μ (X := U ⊚ L) (Y := U) (fun _ _ h => (Prod.mk.inj h).1)
    (fun _ _ h => Prod.ext h (Subsingleton.elim _ _))]
  have hh : E μ L = 0 := by
    have hu := H_le_log_card (μ.map L)
    simp only [Fintype.card_unique,Nat.cast_one,logb2_one] at hu
    exact le_antisymm hu (H_nonneg _)
  rw [hh,sub_zero]

theorem first_shear (a : Comparison τ q p k) (R : Dist (G × G))
    (hs : R.map shear = R) (he : R.snd = R.fst) :
    k + q * (p-cost τ R.fst) ≤ (3+q)*(2*H R.fst - H R) := by
  let L : G × G → PUnit.{u+1} := fun _ => PUnit.unit
  let A : G × G → G := Prod.fst
  let B : G × G → G := Prod.snd
  have ha : E R A = H R.fst := congrArg H R.map_fst_eq_fst
  have hb : E R B = H R.fst := congrArg H (R.map_snd_eq_snd.trans he)
  have heq : C R (A+B) L = C R B L := by
    rw [C_trivial,C_trivial]
    have h := congrArg (fun Z : Dist (G × G) => Z.map B) hs
    rw [Dist.map_comp] at h
    exact congrArg H h
  have ht := (shear_step a.adm R B A L heq).once a
  have hc : C R A (B ⊚ L) = H R - H R.fst := by
    have h₁ : E R (A ⊚ B ⊚ L) = H R := E_inj R (fun i j h =>
      Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
    rw [C_eq,h₁,E_eq R (X := B ⊚ L) (Y := B) (fun _ _ h => (Prod.mk.inj h).1)
      (fun _ _ h => Prod.ext h (Subsingleton.elim _ _)),hb]
  have hp := (abs_le.mp (P_cond a.adm R A (B ⊚ L))).2
  rw [hc,ha,show R.map A = R.fst from R.map_fst_eq_fst] at hp
  rw [hc,C_trivial,C_trivial,ha,hb] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hp a.pos.le]

theorem grid_cost (hm : 2 ≤ m) (ht : TwoSidedAdmissible τ) (X : Dist G) :
    H X ≤ H (grid m X).fst ∧
    cost τ (grid m X).fst ≤ cost τ X + H (grid m X).fst - H X := by
  obtain ⟨Z,hZ⟩ := grid_pivot hm X
  rw [hZ]
  exact ⟨H_le_H_conv_left X Z,by linarith [(abs_le.mp (cost_conv ht X Z)).2]⟩

theorem grid_information (hm : 2 ≤ m) (ht : HasTorsion m G) (a : Extremal τ q X Y) :
    let R := grid m X
    let T := grid m Y
    let M := meanH R.fst T.fst
    let t := M - meanH X Y
    let j := 2*M - meanH R T
    0 ≤ t ∧ (D X Y - q*t) ≤ (3+q)*j ∧ D X Y - q*t ≤ D R.fst T.fst ∧
    (cost τ R.fst + cost τ T.fst)/2 ≤ (cost τ X + cost τ Y)/2 + t := by
  intro R T M t j
  have h₁ : R.snd = R.fst := R.swap_fst.symm.trans (congrArg Dist.fst (grid_swap X))
  have h₂ : T.snd = T.fst := T.swap_fst.symm.trans (congrArg Dist.fst (grid_swap Y))
  have hx := first_shear a R (shear_symmetry ht X) h₁
  have hy := first_shear a T (shear_symmetry ht Y) h₂
  have hc := grid_cost hm a.adm X
  have hd := grid_cost hm a.adm Y
  have hgap : (cost τ R.fst + cost τ T.fst)/2 ≤ (cost τ X + cost τ Y)/2 + t := by
    unfold t M meanH R T
    linarith [hc.2,hd.2]
  refine ⟨?_,?_,?_,hgap⟩
  · unfold t M meanH R T
    linarith [hc.1,hd.1]
  · have hh := mul_le_mul_of_nonneg_left hgap a.pos.le
    unfold j M meanH
    linarith only [hx,hy,hh]
  · linarith only [a.test R.fst T.fst,mul_le_mul_of_nonneg_left hgap a.pos.le]

theorem P_complement {Ω α : Type*} [Fintype Ω] [Fintype α] (ht : TwoSidedAdmissible τ)
    (μ : Dist Ω) (U V : Ω → G) (L : Ω → α) (h : L ⪰ (U+V)) :
    P τ μ U L = P τ μ V L := by
  rw [← P_neg τ μ V L]
  exact P_shift ht μ (by rwa [sub_neg_eq_add])

set_option maxHeartbeats 1500000 in
theorem second_shear (a : Comparison τ q p k) (hq : q ≤ 1) (hk : 0 ≤ k)
    (R T : Dist (G × G)) (hs : R.map shear = R) {t : ℝ} (ht : 0 ≤ t)
    (hc : (cost τ R.fst + cost τ T.fst)/2 ≤ p + t)
    (hd : k - q*t ≤ D R.fst T.fst)
    (hw : meanH R.fst T.fst - width (AddMonoidHom.fst G G) R T ≤ k + q*t) :
    (3-3*q)*k - 3*q*(t+k+q*t) - 28*q*t ≤
      H (R.conv T) - 2*meanH R.fst T.fst + 2*q*t := by
  let Ω := (G × G) × G × G
  let μ := R.prod T
  let A : Ω → G := fun t => t.1.1
  let B : Ω → G := fun t => t.2.1
  let W := A+B
  let Z : Ω → G := fun t => t.1.2 + t.2.2
  have ha : μ.map A = R.fst := (map_left R T Prod.fst).trans R.map_fst_eq_fst
  have hb : μ.map B = T.fst := (map_right R T Prod.fst).trans T.map_fst_eq_fst
  have hAB : μ.map (A ⊚ B) = R.fst.prod T.fst := by
    exact (Dist.prod_map R T Prod.fst Prod.fst).trans (by rw [Dist.map_fst_eq_fst,Dist.map_fst_eq_fst])
  have he : C μ (A+Z) W = C μ Z W := by
    have hmap := Dist.prod_map R T shear id
    rw [hs,Dist.map_id] at hmap
    have h := congrArg (fun ν : Dist Ω => ν.map (Z ⊚ W)) hmap
    rw [Dist.map_comp] at h
    apply C_map
    refine Eq.trans (congrArg μ.map ?_) h
    funext t
    exact Prod.ext (by simp [pair,A,Z,shear,add_assoc]) rfl
  have hW : E μ W = H (R.fst.conv T.fst) := by
    unfold E Dist.conv
    rw [← hAB,Dist.map_comp]
    rfl
  have hZ : C μ Z W = H (R.conv T) - H (R.fst.conv T.fst) := by
    rw [C_eq,hW,E_comm]
    rfl
  let w := width (AddMonoidHom.fst G G) R T
  have heq : C μ A (Z ⊚ W) = w := by
    change C μ A (Z ⊚ W) = C μ A (W ⊚ Z)
    apply le_antisymm <;> apply C_mono <;> simp [Determines,pair,and_comm]
  have heq' : C μ B (Z ⊚ W) = w := by
    rw [← heq,← C_neg μ A]
    apply C_shift
    rw [sub_neg_eq_add, add_comm]
    exact fun _ _ h => (Prod.mk.inj h).2
  have hA : C μ A W = H R.fst + H T.fst - H (R.fst.conv T.fst) := by
    rw [show W = A+B from rfl, C_sum,hW]
    unfold E
    rw [hAB,H_prod]
  have hp := (abs_le.mp (P_cond a.adm μ A (Z ⊚ W))).2
  have hp' := (abs_le.mp (P_cond a.adm μ B (Z ⊚ W))).2
  rw [heq] at hp
  rw [heq',← P_complement a.adm μ A B (Z ⊚ W) (fun _ _ h => (Prod.mk.inj h).2)] at hp'
  unfold E at hp hp'
  rw [ha] at hp
  rw [hb] at hp'
  change meanH _ _ - w ≤ _ at hw
  unfold meanH at hw
  have hz : P τ μ A (Z ⊚ W) ≤ p + (t+k+q*t) := by linarith only [hw,hc,hp,hp']
  have hstep := (shear_step a.adm μ Z A W he).thrice a hq hk
    (by have := a.pos; positivity) hz
  rw [hZ,hA,heq] at hstep
  unfold D at hd
  unfold meanH
  linarith only [hstep,hw,hd]

end
end PFRLogM
