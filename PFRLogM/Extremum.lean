module

public import PFRLogM.Observations

@[expose] public section

/-!
The comparison uses independent addition and a positive reciprocal coefficient q.
The scale k is the actual distance of the extremal pair. Retaining k throughout
also covers the case of distance zero.
-/

namespace PFRLogM
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {τ : Dist G → ℝ} {q p k : ℝ} {X Y : Dist G}

def D (X Y : Dist G) := H (X.conv Y) - (H X + H Y)/2

theorem D_eq (X Y : Dist G) : D X Y = ruzsaDist X Y.neg := by
  unfold D ruzsaDist
  rw [Dist.sub_eq_conv_neg, Dist.neg_neg, H_neg]
  ring

structure Comparison (τ : Dist G → ℝ) (q p k : ℝ) : Prop where
  adm : TwoSidedAdmissible τ
  pos : 0 < q
  test : ∀ U V : Dist G, k + q * (p - (cost τ U + cost τ V)/2) ≤ D U V

def Extremal (τ : Dist G → ℝ) (q : ℝ) (X Y : Dist G) :=
  Comparison τ q ((cost τ X + cost τ Y)/2) (D X Y)

theorem symm_admissible (ht : TwoSidedAdmissible τ) :
    OneSidedAdmissible (fun X => min (τ X) (τ X.neg)) where
  trans_inv := fun X g => by rw [Dist.neg_translate,ht.trans_inv,ht.trans_inv]
  conv_bound := fun X Y => by
    have h := (abs_le.mp (cost_conv ht X Y)).2
    unfold cost at h
    linarith
  cond_bound := fun μ => by
    let ν := μ.map (fun p => (-p.1,p.2))
    have h₁ : ν.fst = μ.fst.neg := by
      unfold ν Dist.neg
      rw [← Dist.map_fst_eq_fst, Dist.map_comp, ← Dist.map_fst_eq_fst, Dist.map_comp]
      rfl
    have h₂ : I_mut ν = I_mut μ := I_mut_map_equiv μ (Equiv.neg _) (Equiv.refl _)
    have h₃ := (abs_le.mp (ht.cond_bound ν)).2
    rw [h₁,h₂,cond_map μ Neg.neg] at h₃
    rw [min_def]
    split
    · apply le_trans _ (ht.toOneSidedAdmissible.cond_bound μ)
      exact Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (min_le_left _ _) (μ.snd.nonneg l)
    · apply le_trans _ (sub_le_iff_le_add'.mp h₃)
      exact Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (min_le_right _ _) (μ.snd.nonneg l)

theorem exists_extremal (ht : TwoSidedAdmissible τ) (hq : 0 < q) :
    ∃ X Y, Extremal τ q X Y := by
  obtain ⟨Z,hZ⟩ := exists_min_phi (p := 2) q hq.le (symm_admissible ht)
  refine ⟨Z 0,Z 1,ht,hq,fun U V => ?_⟩
  let W : Fin 2 → Dist G := fun i => if i = 0 then U else V
  have h := hZ W
  simp only [multiDist,Dist.sumPi_fin_two,Fin.sum_univ_two,Nat.cast_ofNat,
    show W 0 = U by simp [W], show W 1 = V by simp [W]] at h
  unfold D cost
  linarith

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]

theorem avg_cost (τ : Dist G → ℝ) (μ : Dist Ω) (X : Ω → G) (L : Ω → α) :
    condPenalty (cost τ) (μ.map (X ⊚ L)) ≤ P τ μ X L := by
  let ν := μ.map (X ⊚ L)
  have he : μ.map ((-X) ⊚ L) = ν.map (fun p => (-p.1,p.2)) := by
    unfold ν
    rw [Dist.map_comp]
    rfl
  unfold P J
  rw [he,cond_map ν Neg.neg,min_def]
  unfold condPenalty
  split <;> rw [Finset.mul_sum] <;> apply Finset.sum_le_sum <;> intro l hl <;>
    unfold cost <;> rw [mul_left_comm (2:ℝ)] <;>
    apply mul_le_mul_of_nonneg_left _ (ν.snd.nonneg l) <;>
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem Comparison.conditional (a : Comparison τ q p k)
    (μ : Dist Ω) (U V : Ω → G) (L : Ω → α)
    (hi : C μ (U ⊚ V) L = C μ U L + C μ V L) :
    k + q * (p - (P τ μ U L + P τ μ V L)/2) ≤
      C μ (U + V) L - (C μ U L + C μ V L)/2 := by
  let ν := μ.map ((U ⊚ V) ⊚ L)
  have conv (f : G × G → G) (F : Dist G → ℝ) :
      condPenalty F (μ.map ((f ∘ (U ⊚ V)) ⊚ L)) =
      ∑ l, ν.snd.p l * F ((ν.condFst l).map f) := by
    rw [← cond_map]
    unfold ν
    rw [Dist.map_comp]
    rfl
  have hU (F : Dist G → ℝ) : condPenalty F (μ.map (U ⊚ L)) =
      ∑ l, ν.snd.p l * F (ν.condFst l).fst := by
    have hh := conv Prod.fst F; simp only [Dist.map_fst_eq_fst] at hh; exact hh
  have hV (F : Dist G → ℝ) : condPenalty F (μ.map (V ⊚ L)) =
      ∑ l, ν.snd.p l * F (ν.condFst l).snd := by
    have hh := conv Prod.snd F; simp only [Dist.map_snd_eq_snd] at hh; exact hh
  have hS : C μ (U+V) L = ∑ l, ν.snd.p l * H ((ν.condFst l).map (fun p => p.1 + p.2)) :=
    conv (fun p => p.1 + p.2) H
  have hz : I_cmut ν = 0 := by
    rw [I_cmut_eq_H_cond]
    unfold ν
    rw [Dist.map_comp, Dist.map_comp]
    exact sub_eq_zero.mpr hi.symm
  have hpoint (l : α) (hl : 0 < ν.snd.p l) :
      ν.condFst l = (ν.condFst l).fst.prod (ν.condFst l).snd := by
    apply (I_mut_eq_zero_iff _).mp
    have h := Finset.single_le_sum (f := fun i => ν.snd.p i * I_mut (ν.condFst i))
      (fun i _ => mul_nonneg (ν.snd.nonneg i) (I_mut_nonneg _)) (Finset.mem_univ l)
    unfold I_cmut at hz
    rw [hz] at h
    exact le_antisymm (nonpos_of_mul_nonpos_right h hl) (I_mut_nonneg _)
  have hsum : ∑ l, ν.snd.p l * (k + q * (p -
      (cost τ (ν.condFst l).fst + cost τ (ν.condFst l).snd)/2)) ≤
      ∑ l, ν.snd.p l * (H ((ν.condFst l).map (fun p => p.1+p.2)) -
        (H (ν.condFst l).fst + H (ν.condFst l).snd)/2) := by
    refine Finset.sum_le_sum fun l _ => ?_
    rcases (ν.snd.nonneg l).eq_or_lt with hl|hl
    · simp [← hl]
    apply mul_le_mul_of_nonneg_left _ hl.le
    have e := congrArg (fun Z : Dist (G × G) => H (Z.map (fun p => p.1 + p.2))) (hpoint l hl)
    exact (a.test _ _).trans_eq (congrArg (· - (H (ν.condFst l).fst + H (ν.condFst l).snd)/2) e.symm)
  have hu := avg_cost τ μ U L
  have hv := avg_cost τ μ V L
  rw [hU] at hu
  rw [hV] at hv
  rw [hS, show C μ U L = _ from hU H, show C μ V L = _ from hV H]
  simp only [mul_add,mul_sub,← mul_div_assoc, mul_left_comm (ν.snd.p _) q,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum] at hsum
  rw [← Finset.sum_mul, ν.snd.sum_eq_one, ← Finset.sum_mul, ν.snd.sum_eq_one] at hsum
  linarith [mul_le_mul_of_nonneg_left hu a.pos.le, mul_le_mul_of_nonneg_left hv a.pos.le]

end
end PFRLogM
