module

public import PFRLogM.Extremum

@[expose] public section

namespace PFRLogM
noncomputable section

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {τ : Dist G → ℝ} {q p k : ℝ}

theorem E_pair (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) :
    E μ (X ⊚ Y) = C μ X Y + E μ Y := by rw [C_eq]; ring

theorem E_comm (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) :
    E μ (X ⊚ Y) = E μ (Y ⊚ X) :=
  E_eq _ (by simp [Determines,pair,and_comm]) (by simp [Determines,pair,and_comm])

theorem C_comm (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) (L : Ω → γ) :
    C μ (X ⊚ Y) L = C μ (Y ⊚ X) L := by
  rw [C_eq,C_eq]; congr 1
  apply E_eq <;> simp [Determines,pair,and_comm]

theorem C_complement (μ : Dist Ω) (X Y : Ω → G) (L : Ω → α) :
    C μ X ((X+Y) ⊚ L) = C μ (X ⊚ Y) L - C μ (X+Y) L := by
  rw [eq_sub_iff_add_eq,← C_chain,C_eq,C_eq]; congr 1
  apply E_eq <;> intro i j hij <;> simp only [pair,Prod.mk.injEq,Pi.add_apply] at hij ⊢
  · have hh := hij.1.2
    rw [hij.1.1,add_right_inj] at hh
    exact ⟨⟨hij.1.1,hh⟩,hij.2⟩
  · simp [hij.1.1,hij.1.2,hij.2]

theorem C_sum (μ : Dist Ω) (X Y : Ω → G) :
    C μ X (X+Y) = E μ (X ⊚ Y) - E μ (X+Y) := by
  rw [C_eq]; congr 1
  apply E_eq <;> intro i j hij <;> simp only [pair,Prod.mk.injEq,Pi.add_apply] at hij ⊢
  · have hh := hij.2
    rw [hij.1,add_right_inj] at hh
    exact ⟨hij.1,hh⟩
  · simp [hij.1,hij.2]

theorem E_prod (μ : Dist α) (ν : Dist β) (X : α → γ) (Y : β → δ) :
    E (μ.prod ν) (fun x => (X x.1,Y x.2)) = E μ X + E ν Y := by
  unfold E
  rw [Dist.prod_map,H_prod]

theorem map_left (μ : Dist α) (ν : Dist β) (X : α → γ) :
    (μ.prod ν).map (fun x => X x.1) = μ.map X := by
  calc _ = ((μ.prod ν).map Prod.fst).map X := by rw [Dist.map_comp]; rfl
       _ = _ := by rw [Dist.map_fst_eq_fst,Dist.prod_fst]

theorem map_right (μ : Dist α) (ν : Dist β) (X : β → γ) :
    (μ.prod ν).map (fun x => X x.2) = ν.map X := by
  calc _ = ((μ.prod ν).map Prod.snd).map X := by rw [Dist.map_comp]; rfl
       _ = _ := by rw [Dist.map_snd_eq_snd,Dist.prod_snd]

theorem map_swap_middle (μ : Dist α) (ν : Dist β) (ρ : Dist γ) (σ : Dist δ) :
    ((μ.prod ν).prod (ρ.prod σ)).map (fun t => ((t.1.1,t.2.1),(t.1.2,t.2.2))) =
    (μ.prod ρ).prod (ν.prod σ) := by
  let e : (α × β) × (γ × δ) ≃ (α × γ) × (β × δ) :=
    ⟨fun t => ((t.1.1,t.2.1),(t.1.2,t.2.2)),fun t => ((t.1.1,t.2.1),(t.1.2,t.2.2)),
      fun _ => rfl,fun _ => rfl⟩
  ext ⟨⟨a,c⟩,⟨b,d⟩⟩
  erw [Dist.map_p_equiv _ e]
  simp only [e,Equiv.coe_fn_symm_mk,Dist.prod_p]
  ring

theorem C_split (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) (L : Ω → γ) (R : Ω → δ)
    (hi : E μ ((X ⊚ L) ⊚ (Y ⊚ R)) = E μ (X ⊚ L) + E μ (Y ⊚ R))
    (hl : E μ (L ⊚ R) = E μ L + E μ R) :
    C μ (X ⊚ Y) (L ⊚ R) = C μ X L + C μ Y R := by
  rw [C_eq,C_eq,C_eq,hl,← E_eq μ (X := (X ⊚ L) ⊚ Y ⊚ R) (Y := (X ⊚ Y) ⊚ L ⊚ R)
    (by simp [Determines,pair]; aesop) (by simp [Determines,pair]; aesop), hi]
  ring

theorem C_prod {ε ζ : Type*} [Fintype ε] [Fintype ζ]
    (μ : Dist α) (ν : Dist β) (X : α → γ) (Y : β → δ) (L : α → ε) (R : β → ζ) :
    C (μ.prod ν) (fun t => (X t.1,Y t.2)) (fun t => (L t.1,R t.2)) =
      C μ X L + C ν Y R := by
  have hc := C_split (μ.prod ν) (fun t => X t.1) (fun t => Y t.2)
    (fun t => L t.1) (fun t => R t.2)
    (by
      change _ = H ((μ.prod ν).map (fun t => (X t.1,L t.1))) +
        H ((μ.prod ν).map (fun t => (Y t.2,R t.2)))
      erw [map_left μ ν (X ⊚ L),map_right μ ν (Y ⊚ R)]
      exact E_prod μ ν (X ⊚ L) (Y ⊚ R))
    (by
      unfold E
      rw [map_left,map_right]
      exact E_prod μ ν L R)
  unfold C at hc
  erw [map_left μ ν (X ⊚ L),map_right μ ν (Y ⊚ R)] at hc
  exact hc

omit [AddCommGroup G] in
theorem split_info (μ : Dist Ω) (U V : Ω → G) (L : Ω → α) (R : Ω → β)
    (hi : C μ (U ⊚ V) (L ⊚ R) = C μ U L + C μ V R) :
    C μ U (L ⊚ R) = C μ U L ∧ C μ V (L ⊚ R) = C μ V R := by
  have h₁ := C_mono μ U (L := L ⊚ R) (R := L) (fun _ _ h => (Prod.mk.inj h).1)
  have h₂ := C_mono μ V (L := L ⊚ R) (R := R) (fun _ _ h => (Prod.mk.inj h).2)
  constructor <;> linarith [C_sub μ U V (L ⊚ R)]

theorem P_same (ht : TwoSidedAdmissible τ) (μ : Dist Ω) (U : Ω → G)
    {L : Ω → α} {R : Ω → β} (hf : L ⪰ R) (he : C μ U L = C μ U R) :
    P τ μ U L = P τ μ U R := by
  have h := P_refine ht μ U hf
  rw [he,sub_self] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

theorem Comparison.split (a : Comparison τ q p k) (μ : Dist Ω)
    (U V : Ω → G) (L : Ω → α) (R : Ω → β)
    (hi : C μ (U ⊚ V) (L ⊚ R) = C μ U L + C μ V R) :
    k + q * (p - (P τ μ U L + P τ μ V R)/2) ≤
      C μ (U+V) (L ⊚ R) - (C μ U L + C μ V R)/2 := by
  obtain ⟨u,v⟩ := split_info μ U V L R hi
  have hc := a.conditional μ U V (L ⊚ R) (by rw [u,v,hi])
  rw [P_same (L := L ⊚ R) (R := L) a.adm μ U (fun _ _ h => (Prod.mk.inj h).1) u,
    P_same (L := L ⊚ R) (R := R) a.adm μ V (fun _ _ h => (Prod.mk.inj h).2) v,u,v] at hc
  exact hc

theorem P_add (ht : TwoSidedAdmissible τ) (μ : Dist Ω) (U V : Ω → G) (L : Ω → α)
    (hi : C μ (U ⊚ V) L = C μ U L + C μ V L) :
    P τ μ (U+V) L ≤ P τ μ U L + C μ (U+V) L - C μ U L := by
  rw [C_chain] at hi
  have hf : (V ⊚ L) ⪰ L := fun _ _ h => (Prod.mk.inj h).2
  have hg : (V ⊚ L) ⪰ ((U+V)-U) := by
    intro i j h
    simpa using (show V i = V j from (Prod.mk.inj h).1)
  have h₁ := (abs_le.mp (P_refine ht μ (U+V) hf)).1
  rw [P_shift ht μ hg, P_same ht μ U hf (add_right_cancel hi), C_shift μ hg,
    add_right_cancel hi] at h₁
  linarith

end
end PFRLogM
