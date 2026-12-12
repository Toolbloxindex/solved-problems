module

public import PFRLogM.Extremum

@[expose] public section

/-!
A Step records the conditional entropies of two endpoints and the cost of the
increment. Composing a step samples the second endpoint twice, independently
conditional on the first endpoint and the external label. The two samples have
the same conditional entropy, even when their conditional laws vary with the label.
-/

namespace PFRLogM
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G] {τ : Dist G → ℝ}
variable {Ω α : Type u} [Fintype Ω] [Fintype α]
variable {q k p m h e z r : ℝ}

theorem P_map {β : Type*} [Fintype β] (τ : Dist G → ℝ)
    {μ : Dist Ω} {ν : Dist α} {U : Ω → G} {V : α → G} {L : Ω → β} {R : α → β}
    (a : μ.map (U ⊚ L) = ν.map (V ⊚ R)) :
    P τ μ U L = P τ ν V R := by
  have hn := congrArg (fun M : Dist (G × β) => M.map (fun x => (-x.1,x.2))) a
  rw [Dist.map_comp, Dist.map_comp] at hn
  change μ.map ((-U) ⊚ L) = ν.map ((-V) ⊚ R) at hn
  unfold P J
  rw [a,hn]

omit [AddCommGroup G] in
theorem C_map {β : Type*} [Fintype β] {μ : Dist Ω} {ν : Dist α}
    {U : Ω → G} {V : α → G} {L : Ω → β} {R : α → β}
    (a : μ.map (U ⊚ L) = ν.map (V ⊚ R)) :
    C μ U L = C ν V R := congrArg H_cond a

/-- A transition with equal mean endpoint entropies, parameterized by actual costs.
Only the second endpoint's penalty is recorded. -/
def Step (τ : Dist G → ℝ) (m h e z r : ℝ) : Prop :=
  ∃ (Ω α : Type u) (_ : Fintype Ω) (_ : Fintype α) (μ : Dist Ω)
    (U V : Ω → G) (L : Ω → α),
    C μ U L = m ∧ C μ V L = m ∧ C μ V (U ⊚ L) = h ∧ C μ (V-U) L = h+e ∧
    P τ μ V (U ⊚ L) = z ∧ P τ μ V L = r

theorem Step.bounds (a : TwoSidedAdmissible τ) (s : Step τ m h e z r) :
    h ≤ m ∧ 0 ≤ e ∧ z ≤ r + m - h := by
  obtain ⟨_,_,_,_,μ,U,V,L,_,hV,hH,hD,hZ,hR⟩ := s
  have hf : (U ⊚ L) ⪰ L := fun _ _ h => (Prod.mk.inj h).2
  have hx := C_shift μ (X := V-U) (Y := V) (L := U ⊚ L) (by
    intro i j hij
    simp [pair] at hij
    simp [sub_sub_cancel_left,hij.1])
  have ht := C_mono μ (V-U) hf
  have hg := (abs_le.mp (P_refine a μ V hf)).2
  constructor
  · exact hH ▸ hV ▸ C_mono μ V hf
  constructor <;> linarith

set_option maxHeartbeats 1500000 in
theorem Step.compose (a : Comparison τ q p k) (s : Step τ m h e z r) :
    ∃ h' e' z', Step τ m h' e' z' r ∧ e' ≤ 2*e ∧
      h' ≥ h + k + q*(p-z) - 2*e ∧ z' ≤ z + h' - h := by
  obtain ⟨Ω,α,_,_,μ,U,V,L,hU,hV,hH,hD,hZ,hR⟩ := s
  let ξ := μ.map (V ⊚ U ⊚ L)
  let T := (G × G) × G × α
  let ν : Dist T := ξ.condIndepCopy
  let X : T → G := fun t => t.1.1
  let Y : T → G := fun t => t.1.2
  let A : T → G := fun t => t.2.1
  let B : T → α := fun t => t.2.2
  have hx : ν.map (X ⊚ A ⊚ B) = μ.map (V ⊚ U ⊚ L) := ξ.condIndepCopy_map_fst
  have hy : ν.map (Y ⊚ A ⊚ B) = μ.map (V ⊚ U ⊚ L) := ξ.condIndepCopy_map_snd
  have proj (Z : T → G) (hz : ν.map (Z ⊚ A ⊚ B) = μ.map (V ⊚ U ⊚ L)) :
      C ν Z B = m ∧ C ν (Z-A) B = h+e ∧ P τ ν Z B = r := by
    have h₁ := congrArg (fun M : Dist (G × G × α) => M.map (fun t => (t.1,t.2.2))) hz
    have h₂ := congrArg (fun M : Dist (G × G × α) => M.map (fun t => (t.1-t.2.1,t.2.2))) hz
    rw [Dist.map_comp,Dist.map_comp] at h₁ h₂
    change ν.map (Z ⊚ B) = μ.map (V ⊚ L) at h₁
    change ν.map ((Z-A) ⊚ B) = μ.map ((V-U) ⊚ L) at h₂
    exact ⟨(C_map h₁).trans hV, (C_map h₂).trans hD, (P_map τ h₁).trans hR⟩
  obtain ⟨hXm,hXd,_⟩ := proj X hx
  obtain ⟨hYm,hYd,hYr⟩ := proj Y hy
  have hAm : C ν A B = m := by
    have hh := congrArg (fun M : Dist (G × G × α) => M.snd) hx
    rw [← Dist.map_snd_eq_snd,Dist.map_comp,← Dist.map_snd_eq_snd,Dist.map_comp] at hh
    exact (congrArg H_cond hh).trans hU
  have hX := (C_map hx).trans hH
  have hY := (C_map hy).trans hH
  have pX := (P_map τ hx).trans hZ
  have pY := (P_map τ hy).trans hZ
  have hXY : C ν (Y ⊚ X) (A ⊚ B) = 2*h := by
    have hm : C ν (X ⊚ Y) (A ⊚ B) = 2*h := by
      change H_cond (ν.map id) = _
      rw [Dist.map_id,H_cond_eq_sub, H_condIndepCopy,Dist.condIndepCopy_snd]
      change H_cond ξ = h at hH
      rw [H_cond_eq_sub] at hH
      linarith
    rw [← hm, C_eq,C_eq]; congr 1
    apply E_eq <;> simp [Determines,pair,and_comm]
  have hi : C ν (Y ⊚ (-X)) (A ⊚ B) = C ν Y (A ⊚ B) + C ν (-X) (A ⊚ B) := by
    rw [C_neg,hX,hY,← two_mul,← hXY,C_eq,C_eq]; congr 1
    apply E_eq <;> simp [Determines,pair]
  have hinc := a.conditional ν Y (-X) (A ⊚ B) hi
  rw [P_neg,pX,pY,C_neg,hX,hY,← sub_eq_add_neg] at hinc
  let H' := C ν Y (X ⊚ B)
  let D' := C ν (Y-X) B
  refine ⟨H',D'-H',P τ ν Y (X ⊚ B),⟨T,α,_,_,ν,X,Y,B,hXm,hYm,rfl,by dsimp [D',H']; ring,rfl,hYr⟩,?_⟩
  have hfull : C ν (X ⊚ (X-A) ⊚ (Y-A)) B = 2*h + m := by
    have heq : C ν (X ⊚ (X-A) ⊚ (Y-A)) B = C ν ((Y ⊚ X) ⊚ A) B := by
      rw [C_eq,C_eq]; congr 1
      apply E_eq
      · intro i j hij
        simp only [pair,Prod.mk.injEq,Pi.sub_apply] at hij ⊢
        obtain ⟨⟨hx',ha',hy'⟩,hb'⟩ := hij
        rw [hx',sub_right_inj] at ha'
        rw [ha',sub_left_inj] at hy'
        exact ⟨⟨⟨hy',hx'⟩,ha'⟩,hb'⟩
      · intro i j hij
        simp only [pair,Prod.mk.injEq] at hij
        simp [pair,hij.1.1.1,hij.1.1.2,hij.1.2,hij.2]
    rw [heq,C_chain,hXY,hAm]
  have he' : D'-H' ≤ 2*e := by
    have hb := C_mono ν X (L := (X-A) ⊚ (Y-A) ⊚ B) (R := (Y-X) ⊚ B) (by
      intro i j hij
      simp only [pair,Prod.mk.injEq,Pi.sub_apply] at hij ⊢
      refine ⟨?_,hij.2.2⟩
      simpa only [sub_sub_sub_cancel_right] using congrArg₂ (· - ·) hij.2.1 hij.1)
    have hs := C_sub ν (X-A) (Y-A) B
    rw [hXd,hYd] at hs
    rw [C_chain] at hfull
    have heq : C ν (X ⊚ (Y-X)) B = C ν (Y ⊚ X) B := by
      rw [C_eq,C_eq]; congr 1
      apply E_eq <;> intro i j hij <;> simp only [pair,Prod.mk.injEq,Pi.sub_apply] at hij ⊢
      · have hh := hij.1.1
        rw [hij.1.1,sub_left_inj] at hij
        exact ⟨⟨hij.1.2,hh⟩,hij.2⟩
      · simp [hij.1.1,hij.1.2,hij.2]
    rw [C_chain,C_chain ν Y X B,hXm] at heq
    have hlabel : C ν X (((X-A) ⊚ (Y-A)) ⊚ B) = C ν X ((X-A) ⊚ (Y-A) ⊚ B) := by
      apply le_antisymm <;> apply C_mono <;> simp [Determines,pair] <;> aesop
    unfold D' H'
    linarith only [hs,hb,hfull,heq,hlabel]
  refine ⟨he',?_,?_⟩
  · have hless : C ν (Y-X) (A ⊚ B) ≤ D' := C_mono _ _ (fun _ _ h => (Prod.mk.inj h).2)
    linarith only [hless,hinc,he']
  · have hmore : (X ⊚ A ⊚ B) ⪰ (X ⊚ B) := fun i j h =>
      Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2
    have hmore' : (X ⊚ A ⊚ B) ⪰ (A ⊚ B) := fun i j h => (Prod.mk.inj h).2
    have ha := (abs_le.mp (P_refine a.adm ν Y hmore)).1
    have hb := (abs_le.mp (P_refine a.adm ν Y hmore')).2
    rw [C_chain,hX] at hXY
    unfold H'
    linarith only [ha,hb,pY,hY,hXY]

theorem Step.once (a : Comparison τ q p k) (s : Step τ m h e z r) :
    k + q * (p-z) - 2*e ≤ m-h := by
  obtain ⟨_,_,_,s',_,h',_⟩ := s.compose a
  linarith [(s'.bounds a.adm).1]

theorem Step.twice (a : Comparison τ q p k) (s : Step τ m h e z r) :
    (1+q)*(k + q*(p-z) - 2*e) + k + q*(p-r) - 4*e ≤ (1+q)*(m-h) := by
  obtain ⟨h',e',z',s',he',hh',_⟩ := s.compose a
  have ha := mul_le_mul_of_nonneg_left (s'.bounds a.adm).2.2 a.pos.le
  have hb := mul_le_mul_of_nonneg_left hh' a.pos.le
  linarith only [ha,hb,hh',he',s'.once a]

theorem Step.thrice_exact (a : Comparison τ q p k) (s : Step τ m h e z r) (hq : q ≤ 1) :
    let w := 1-q
    (1+w+w^2)*(k+q*(p-z)) - (2*w^2+4*w+8)*e ≤ m-h := by
  intro w
  have hw : 0 ≤ w := sub_nonneg.mpr hq
  obtain ⟨h₁,e₁,z₁,s₁,he₁,hh₁,hz₁⟩ := s.compose a
  obtain ⟨h₂,e₂,z₂,s₂,he₂,hh₂,hz₂⟩ := s₁.compose a
  have h₃ := s₂.once a
  have hb : w*(h₁-h) + k + q*(p-z) - 4*e ≤ h₂-h := by
    unfold w
    linarith only [hh₂,he₁,mul_le_mul_of_nonneg_left hz₁ a.pos.le]
  have hc : w*(h₂-h) + k + q*(p-z) - 8*e ≤ m-h := by
    unfold w
    linarith only [h₃,he₁,he₂,mul_le_mul_of_nonneg_left hz₁ a.pos.le,
      mul_le_mul_of_nonneg_left hz₂ a.pos.le]
  linarith only [hc,mul_le_mul_of_nonneg_left hb hw,
    mul_le_mul_of_nonneg_left hh₁ (sq_nonneg w)]

theorem Step.thrice (a : Comparison τ q p k) (s : Step τ m h e z r)
    (hq : q ≤ 1) (hk : 0 ≤ k) {c : ℝ} (hc : 0 ≤ c) (hz : z ≤ p+c) :
    (3-3*q)*k - 3*q*c - 14*e ≤ m-h := by
  obtain ⟨h₁,e₁,z₁,s₁,he₁,hh₁,hz₁⟩ := s.compose a
  obtain ⟨h₂,e₂,z₂,s₂,he₂,hh₂,hz₂⟩ := s₁.compose a
  have h₃ := s₂.once a
  have hp := a.pos.le
  have hw : 0 ≤ 1-q := by linarith
  have he := (s.bounds a.adm).2.1
  have h₁' : h + k - q*c - 2*e ≤ h₁ := by
    linarith only [hh₁,mul_le_mul_of_nonneg_left hz hp]
  have h₂' : h + (2-q)*k - 2*q*c - 6*e ≤ h₂ := by
    linarith only [hh₂,he₁,mul_le_mul_of_nonneg_left hz₁ hp,mul_le_mul_of_nonneg_left hz hp,
      mul_le_mul_of_nonneg_left h₁' hw,mul_nonneg hp he,mul_nonneg (sq_nonneg q) hc]
  linarith only [h₃,he₁,he₂,mul_le_mul_of_nonneg_left h₂' hw,mul_le_mul_of_nonneg_left hz₂ hp,
    mul_le_mul_of_nonneg_left hz₁ hp,mul_le_mul_of_nonneg_left hz hp,
    mul_nonneg hp he,mul_nonneg (sq_nonneg q) hc,mul_nonneg (sq_nonneg q) hk]

theorem shear_step (ht : TwoSidedAdmissible τ) (μ : Dist Ω) (U A : Ω → G) (L : Ω → α)
    (he : C μ (A+U) L = C μ U L) :
    Step τ (C μ U L) (C μ A (U ⊚ L)) (C μ A L - C μ A (U ⊚ L))
      (P τ μ A (U ⊚ L)) (P τ μ (A+U) L) := by
  have hf : (U ⊚ L) ⪰ ((A+U) - A) := by
    intro i j hij
    simp [pair] at hij
    simp [hij.1]
  exact ⟨Ω,α,_,_,μ,U,A+U,L,rfl,he,C_shift μ hf,by rw [add_sub_cancel_right]; ring,P_shift ht μ hf,rfl⟩

end
end PFRLogM
