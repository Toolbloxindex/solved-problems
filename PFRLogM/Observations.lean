module

public import PFRLogM.Penalties

@[expose] public section

/-!
All observations here are maps out of one finite probability space. Refinement of a
label means that its value determines the coarser label. The sign in the cost P
is selected after averaging over the fibres. This choice permits both directions
of the comparison under refinement.
-/

namespace PFRLogM
noncomputable section
open Classical

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
variable {G : Type*} [AddCommGroup G] [Fintype G]

def pair (X : Ω → α) (Y : Ω → β) (ω : Ω) := (X ω, Y ω)
infixr:67 " ⊚ " => PFRLogM.pair

def E (μ : Dist Ω) (X : Ω → α) := H (μ.map X)
def C (μ : Dist Ω) (X : Ω → α) (L : Ω → β) := H_cond (μ.map (X ⊚ L))
def Determines (X : Ω → α) (Y : Ω → β) := ∀ i j, X i = X j → Y i = Y j
infix:50 " ⪰ " => PFRLogM.Determines

omit [Fintype α] [Fintype β] in
theorem Determines.factor {X : Ω → α} {Y : Ω → β} (h : X ⪰ Y) (μ : Dist Ω) :
    ∃ f : α → β, ∀ i, f (X i) = Y i := by
  let : Nonempty Ω := μ.nonempty
  refine ⟨fun a => Y (Function.invFun X a), fun i => h _ _ ?_⟩
  exact Function.invFun_eq ⟨i,rfl⟩

theorem E_eq (μ : Dist Ω) {X : Ω → α} {Y : Ω → β} (h : X ⪰ Y) (g : Y ⪰ X) :
    E μ X = E μ Y := by
  obtain ⟨f,hf⟩ := h.factor μ
  obtain ⟨k,hk⟩ := g.factor μ
  exact H_map_eq_of_determine_on_supp ⟨f, fun i _ => hf i⟩ ⟨k, fun i _ => hk i⟩

theorem E_inj (μ : Dist Ω) {X : Ω → α} (h : Function.Injective X) :
    E μ X = H μ := H_map_injective μ h

theorem E_ind (μ : Dist Ω) {X : Ω → α} {Y : Ω → β}
    (h : μ.map (X ⊚ Y) = (μ.map X).prod (μ.map Y)) :
    E μ (X ⊚ Y) = E μ X + E μ Y := by
  unfold E
  rw [h, H_prod]

theorem E_sub (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) :
    E μ (X ⊚ Y) ≤ E μ X + E μ Y := by
  have h := H_le_fst_add_snd (μ.map (X ⊚ Y))
  rw [← Dist.map_fst_eq_fst, ← Dist.map_snd_eq_snd, Dist.map_comp, Dist.map_comp] at h
  exact h

theorem C_eq (μ : Dist Ω) (X : Ω → α) (L : Ω → β) :
    C μ X L = E μ (X ⊚ L) - E μ L := by
  unfold C
  rw [H_cond_eq_sub, ← Dist.map_snd_eq_snd, Dist.map_comp]
  rfl

theorem C_le (μ : Dist Ω) (X : Ω → α) (L : Ω → β) : C μ X L ≤ E μ X := by
  rw [C_eq]
  exact sub_le_iff_le_add.mpr (E_sub μ X L)

theorem C_mono (μ : Dist Ω) (X : Ω → α) {L : Ω → β} {R : Ω → γ} (h : L ⪰ R) :
    C μ X L ≤ C μ X R := by
  obtain ⟨f,hf⟩ := h.factor μ
  exact H_cond_le_of_factor_on_supp ⟨f, fun i _ => hf i⟩

theorem C_sub (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) (L : Ω → γ) :
    C μ (X ⊚ Y) L ≤ C μ X L + C μ Y L := by
  rw [C_eq, C_eq, C_eq]
  have h : E μ ((X ⊚ Y) ⊚ L) + E μ L ≤ E μ (X ⊚ L) + E μ (Y ⊚ L) :=
    H_submodularity_map μ X Y L
  linarith

theorem C_chain (μ : Dist Ω) (X : Ω → α) (Y : Ω → β) (L : Ω → γ) :
    C μ (X ⊚ Y) L = C μ X (Y ⊚ L) + C μ Y L := by
  rw [C_eq, C_eq, C_eq, E_eq μ (X := (X ⊚ Y) ⊚ L) (Y := X ⊚ Y ⊚ L)
    (by simp [Determines,pair]; aesop) (by simp [Determines,pair]; aesop)]
  ring

theorem C_det (μ : Dist Ω) {X : Ω → α} {Y : Ω → β} {L : Ω → γ} {R : Ω → δ}
    (h : (X ⊚ L) ⪰ (Y ⊚ R)) (g : (Y ⊚ R) ⪰ (X ⊚ L)) (hl : L ⪰ R) (hr : R ⪰ L) :
    C μ X L = C μ Y R := by rw [C_eq, C_eq, E_eq μ h g, E_eq μ hl hr]

theorem C_shift (μ : Dist Ω) {X Y : Ω → G} {L : Ω → α} (h : L ⪰ (X - Y)) :
    C μ X L = C μ Y L := by
  rw [C_eq,C_eq]; congr 1
  apply E_eq <;> intro i j hij <;> obtain ⟨h₁,h₂⟩ := Prod.mk.inj hij <;>
    have h₃ := h i j h₂ <;> simp only [Pi.sub_apply,h₁] at h₃ <;>
    exact Prod.ext (by simpa [pair] using h₃) h₂

theorem cond_map (μ : Dist (α × β)) (f : α → γ) (F : Dist γ → ℝ) :
    condPenalty F (μ.map (fun p => (f p.1, p.2))) = ∑ l, μ.snd.p l * F ((μ.condFst l).map f) := by
  have he : (μ.map (fun p => (f p.1,p.2))).snd = μ.snd := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]
    exact μ.map_snd_eq_snd
  unfold condPenalty
  simp_rw [he, Dist.condFst_map_left]

theorem cond_joint (w : Dist β) (Z : β → Dist α) (F : Dist α → ℝ) :
    condPenalty F (Dist.jointOfCond w Z) = ∑ l, w.p l * F (Z l) := by
  unfold condPenalty
  rw [Dist.jointOfCond_snd]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases (w.nonneg l).eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul]
  rw [Dist.jointOfCond_condFst_of_pos w Z h]

def J (τ : Dist G → ℝ) (μ : Dist Ω) (X : Ω → G) (L : Ω → α) :=
  condPenalty τ (μ.map (X ⊚ L))

/-- The sign is selected after averaging over every conditioning label. -/
def P (τ : Dist G → ℝ) (μ : Dist Ω) (X : Ω → G) (L : Ω → α) :=
  2 * min (J τ μ X L) (J τ μ (-X) L)

def cost (τ : Dist G → ℝ) (X : Dist G) := 2 * min (τ X) (τ X.neg)

variable {τ : Dist G → ℝ}

theorem J_shift (ht : TwoSidedAdmissible τ) (μ : Dist Ω)
    {X Y : Ω → G} {L : Ω → α} (h : L ⪰ (X - Y)) :
    J τ μ X L = J τ μ Y L := by
  obtain ⟨g,hg⟩ := h.factor μ
  let e : G × α ≃ G × α :=
    ⟨fun p => (p.1 + g p.2,p.2),fun p => (p.1 - g p.2,p.2),
      fun p => by simp, fun p => by simp⟩
  let ν := μ.map (Y ⊚ L)
  have he : μ.map (X ⊚ L) = ν.map e := by
    unfold ν
    rw [Dist.map_comp]
    congr 1
    funext i
    exact Prod.ext (by simp [e,pair,hg]) rfl
  have hs : (ν.map e).snd = ν.snd := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]
    exact ν.map_snd_eq_snd
  unfold J condPenalty
  rw [he, hs]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases (ν.snd.nonneg l).eq_or_lt with hz|hz
  · change ν.snd.p l * _ = ν.snd.p l * _
    rw [← hz, zero_mul, zero_mul]
  have hc : (ν.map e).condFst l = (ν.condFst l).translate (g l) := by
    ext x
    rw [Dist.condFst_p_of_pos (show 0 < (ν.map e).snd.p l by rwa [hs]), hs,
      Dist.map_p_equiv, Dist.translate_p, Dist.condFst_p_of_pos hz]
    rfl
  rw [hc, ht.trans_inv]

theorem P_shift (ht : TwoSidedAdmissible τ) (μ : Dist Ω)
    {X Y : Ω → G} {L : Ω → α} (h : L ⪰ (X - Y)) :
    P τ μ X L = P τ μ Y L := by
  unfold P
  rw [J_shift ht μ h, J_shift ht μ (X := -X) (Y := -Y) (L := L)]
  intro i j hij
  simpa only [Pi.sub_apply,Pi.neg_apply,neg_sub_neg, neg_sub] using congrArg Neg.neg (h i j hij)

theorem P_neg (τ : Dist G → ℝ) (μ : Dist Ω) (X : Ω → G) (L : Ω → α) :
    P τ μ (-X) L = P τ μ X L := by unfold P; rw [neg_neg,min_comm]

theorem J_cond (ht : TwoSidedAdmissible τ) (μ : Dist Ω) (X : Ω → G) (L : Ω → α) :
    |J τ μ X L - τ (μ.map X)| ≤ 1/2 * (E μ X - C μ X L) := by
  have h := ht.cond_bound_any (μ.map (X ⊚ L))
  rw [I_mut_eq_sub_cond, ← Dist.map_fst_eq_fst, Dist.map_comp] at h
  exact h

theorem J_refine (ht : TwoSidedAdmissible τ) (μ : Dist Ω) (X : Ω → G)
    {L : Ω → α} {R : Ω → β} (h : L ⪰ R) :
    |J τ μ X L - J τ μ X R| ≤ 1/2 * (C μ X R - C μ X L) := by
  obtain ⟨f,hf⟩ := h.factor μ
  let ν := μ.map (X ⊚ L)
  let ξ := μ.map (X ⊚ R)
  let ρ := ν.snd.map (id ⊚ f)
  have hs : ρ.snd = ξ.snd := by
    unfold ρ ν ξ
    rw [← Dist.map_snd_eq_snd, Dist.map_comp, ← Dist.map_snd_eq_snd, Dist.map_comp,
      ← Dist.map_snd_eq_snd, Dist.map_comp, Dist.map_comp]
    congr 1
    funext i
    exact hf i
  have hw (l : α) (r : β) : ρ.p (l,r) = if f l = r then ν.snd.p l else 0 := by
    simp [ρ, Dist.map_p, Finset.sum_filter, pair, ite_and]
  have he (r : β) (hr : 0 < ρ.snd.p r) :
      Dist.mix (ρ.condFst r) ν.condFst = ξ.condFst r := by
    ext x
    apply mul_left_cancel₀ hr.ne'
    rw [Dist.mix_p, Finset.mul_sum]
    simp_rw [← mul_assoc, Dist.mul_condFst_p, hw, ite_mul, zero_mul, Dist.mul_condFst_p]
    rw [hs, Dist.mul_condFst_p]
    have hmap : ξ = ν.map (fun p => (p.1,f p.2)) := by
      unfold ν ξ
      rw [Dist.map_comp]
      congr 1
      funext i
      exact Prod.ext rfl (hf i).symm
    rw [hmap]
    simp [Dist.map_p, Finset.sum_filter, Fintype.sum_prod_type, ite_and]
  have tower (F : Dist G → ℝ) : condPenalty F ν =
      ∑ r, ρ.snd.p r * ∑ l, (ρ.condFst r).p l * F (ν.condFst l) := by
    simp_rw [Finset.mul_sum, ← mul_assoc, Dist.mul_condFst_p]
    rw [Finset.sum_comm]
    unfold condPenalty
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [hw]
  change |condPenalty τ ν - condPenalty τ ξ| ≤ 1/2 * (condPenalty H ξ - condPenalty H ν)
  rw [tower τ, tower H]
  unfold condPenalty
  rw [← hs, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun r _ => ?_
  rcases (ρ.snd.nonneg r).eq_or_lt with hr|hr
  · simp [← hr]
  have hc := ht.cond_bound_any (Dist.jointOfCond (ρ.condFst r) ν.condFst)
  rw [I_mut_eq_sub_cond, Dist.jointOfCond_fst, he r hr, cond_joint] at hc
  change |_ - _| ≤ 1/2 * (_ - condPenalty H _) at hc
  rw [cond_joint] at hc
  rw [← mul_sub, abs_mul, abs_of_nonneg hr.le, ← mul_sub, mul_left_comm (1/2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hc hr.le

theorem min_lip {a b c d t : ℝ} (h : |a-b| ≤ 1/2 * t) (k : |c-d| ≤ 1/2 * t) :
    |2 * min a c - 2 * min b d| ≤ t := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨k₁,k₂⟩ := abs_le.mp k
  rw [abs_le]
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

theorem E_neg (μ : Dist Ω) (X : Ω → G) : E μ (-X) = E μ X :=
  E_eq μ (by simp [Determines]) (by simp [Determines])

theorem C_neg (μ : Dist Ω) (X : Ω → G) (L : Ω → α) : C μ (-X) L = C μ X L := by
  rw [C_eq,C_eq]; congr 1
  apply E_eq <;> simp [Determines,pair]

theorem P_refine (ht : TwoSidedAdmissible τ) (μ : Dist Ω) (X : Ω → G)
    {L : Ω → α} {R : Ω → β} (h : L ⪰ R) :
    |P τ μ X L - P τ μ X R| ≤ C μ X R - C μ X L := by
  have hn := J_refine ht μ (-X) h
  rw [C_neg,C_neg] at hn
  exact min_lip (J_refine ht μ X h) hn

theorem P_cond (ht : TwoSidedAdmissible τ) (μ : Dist Ω) (X : Ω → G) (L : Ω → α) :
    |P τ μ X L - cost τ (μ.map X)| ≤ E μ X - C μ X L := by
  have hn := J_cond ht μ (-X) L
  rw [C_neg,E_neg] at hn
  unfold cost Dist.neg
  rw [Dist.map_comp]
  exact min_lip (J_cond ht μ X L) hn

theorem cost_neg (τ : Dist G → ℝ) (X : Dist G) : cost τ X.neg = cost τ X := by
  unfold cost
  rw [Dist.neg_neg, min_comm]

theorem cost_conv (ht : TwoSidedAdmissible τ) (X Y : Dist G) :
    |cost τ (X.conv Y) - cost τ X| ≤ H (X.conv Y) - H X := by
  have hn := ht.conv_bound_abs X.neg Y.neg
  rw [← Dist.conv_neg, H_neg, H_neg] at hn
  exact min_lip (ht.conv_bound_abs X Y) hn

theorem P_eq (ht : TwoSidedAdmissible τ) (μ : Dist Ω) (X : Ω → G)
    {L : Ω → α} {R : Ω → β} (h : L ⪰ R) (k : R ⪰ L) :
    P τ μ X L = P τ μ X R := by
  have g := P_refine ht μ X h
  have f := C_mono μ X k
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith : |P τ μ X L - P τ μ X R| ≤ 0))

end
end PFRLogM
