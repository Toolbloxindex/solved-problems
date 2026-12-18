module

public import PFRShear.Defs
public import PFRShear.ChainLift

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Extremal Principle, Iterated Endpoint Composition, and Projection Estimate

This module formalizes Sections 2 and 4.1 of *Polarizing the Shear in
Bounded-Torsion PFR*:

- Signed and symmetric penalty gaps `gapSign`, `gapSym`, `condGapSign`, `condGapSym`,
  together with conditioning stability under adding or removing data.
- `ExtremalCtx`: the extremal pair `(X, Y)` assuming `v > 0` for `b > 1`, with
  `D := ruzsaSum X Y > 0` and trial-pair lower bounds.
- **Lemma 2.1 (`endpoint_step`, `endpoint_two_step`, `endpoint_fixed_sign_iter`)**:
  iterated endpoint composition, both the two-step bound (`s ∈ {0, b/(b+1)}`) and
  the `k`-step fixed-sign iteration (`A_k(b)`, `Z_k(b)`).
- **Lemma 4.1 (`projection_estimate`)**: the `r`-row integer pivot matrix
  projection estimate `H(P + P') - (H(P) + H(P'))/2 + I(P, P' : Q | P + P') ≤ r D + z / b`.
-/

@[expose] public section

namespace PFRShear

open Finset BigOperators

/-! ## Signed and Symmetric Penalty Gaps -/

section Gaps

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Fixed-sign penalty gap `g_ε(X) = m_0 - F(ε X)` (`eps = true` is `+1`, `false` is `-1`). -/
noncomputable def gapSign (F : AdmissiblePenalty G) (eps : Bool) (X : FinLaw G) : ℝ :=
  penMinSubgroup F - F.val (if eps then X else X.neg)

/-- Even symmetric penalty gap `g(X) = max(g_+(X), g_-(X))`. -/
noncomputable def gapSym (F : AdmissiblePenalty G) (X : FinLaw G) : ℝ :=
  max (penMinSubgroup F - F.val X) (penMinSubgroup F - F.val X.neg)

lemma gapSign_le_gapSym (F : AdmissiblePenalty G) (eps : Bool) (X : FinLaw G) :
    gapSign F eps X ≤ gapSym F X := by
  cases eps
  · exact le_max_right _ _
  · exact le_max_left _ _

lemma gapSym_neg (F : AdmissiblePenalty G) (X : FinLaw G) :
    gapSym F X.neg = gapSym F X := by
  unfold gapSym
  rw [FinLaw.neg_neg, max_comm]

lemma gapSign_translate (F : AdmissiblePenalty G) (eps : Bool) (X : FinLaw G) (a : G) :
    gapSign F eps (X.translate a) = gapSign F eps X := by
  unfold gapSign
  cases eps
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have htr : (X.translate a).neg = X.neg.translate (-a) := by
      ext x; rw [FinLaw.neg_p, FinLaw.translate_p, FinLaw.translate_p, FinLaw.neg_p]
      congr 1; abel
    rw [htr, F.translate_inv]
  · simp only [↓reduceIte, F.translate_inv]

lemma gapSym_translate (F : AdmissiblePenalty G) (X : FinLaw G) (a : G) :
    gapSym F (X.translate a) = gapSym F X := by
  unfold gapSym
  have htr : (X.translate a).neg = X.neg.translate (-a) := by
    ext x; rw [FinLaw.neg_p, FinLaw.translate_p, FinLaw.translate_p, FinLaw.neg_p]
    congr 1; abel
  rw [htr, F.translate_inv, F.translate_inv]

lemma gapSym_uniformSubgroup_translate_le_zero (F : AdmissiblePenalty G)
    (H : AddSubgroup G) (a : G) :
    gapSym F ((FinLaw.uniformSubgroup H).translate a) ≤ 0 := by
  rw [gapSym_translate]
  unfold gapSym
  have hneg : (FinLaw.uniformSubgroup H).neg = FinLaw.uniformSubgroup H := by
    classical
    ext x
    rw [FinLaw.neg_p]
    change (FinLaw.uniform (subgroupFinset H) (subgroupFinset_nonempty H)).p (-x) =
      (FinLaw.uniform (subgroupFinset H) (subgroupFinset_nonempty H)).p x
    rw [FinLaw.uniform_p, FinLaw.uniform_p]
    have hiff : -x ∈ subgroupFinset H ↔ x ∈ subgroupFinset H := by
      rw [mem_subgroupFinset, mem_subgroupFinset]; exact H.neg_mem_iff
    simp [hiff]
  rw [hneg, max_self]
  linarith [penMinSubgroup_le F H]

/-- Averaged conditional fixed-sign gap `E_c [g_{ε(c)}(X | C = c)]`. -/
noncomputable def condGapSign {γ : Type*} [Fintype γ] (F : AdmissiblePenalty G)
    (eps : γ → Bool) (J : FinLaw (G × γ)) : ℝ :=
  ∑ c : γ, J.snd.p c * gapSign F (eps c) (J.condSnd c)

/-- Averaged conditional symmetric gap `E_c [g(X | C = c)]`. -/
noncomputable def condGapSym {γ : Type*} [Fintype γ] (F : AdmissiblePenalty G)
    (J : FinLaw (G × γ)) : ℝ :=
  ∑ c : γ, J.snd.p c * gapSym F (J.condSnd c)

lemma condGapSign_le_condGapSym {γ : Type*} [Fintype γ] (F : AdmissiblePenalty G)
    (eps : γ → Bool) (J : FinLaw (G × γ)) :
    condGapSign F eps J ≤ condGapSym F J :=
  Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (gapSign_le_gapSym F (eps c) _) (J.snd.nonneg c))

lemma condGapSign_const_true {γ : Type*} [Fintype γ] (F : AdmissiblePenalty G)
    (J : FinLaw (G × γ)) :
    condGapSign F (fun _ => true) J = penMinSubgroup F - F.condVal J := by
  unfold condGapSign gapSign AdmissiblePenalty.condVal
  simp only [↓reduceIte, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, J.snd.sum_eq_one, one_mul]

lemma condGapSign_translate_cond {γ : Type*} [Fintype γ] (F : AdmissiblePenalty G)
    (eps : γ → Bool) (J : FinLaw (G × γ)) (t : γ → G) :
    condGapSign F eps (J.map (fun xc => (xc.1 + t xc.2, xc.2))) = condGapSign F eps J := by
  let eProd : G × γ ≃ G × γ :=
    { toFun := fun xc => (xc.1 + t xc.2, xc.2)
      invFun := fun xc => (xc.1 - t xc.2, xc.2)
      left_inv := fun ⟨x, c⟩ => by simp
      right_inv := fun ⟨x, c⟩ => by simp }
  have hsnd : (J.map eProd).snd = J.snd := by
    change (J.map eProd).map Prod.snd = J.map Prod.snd
    rw [FinLaw.map_comp]; rfl
  unfold condGapSign
  change ∑ c : γ, (J.map eProd).snd.p c * gapSign F (eps c) ((J.map eProd).condSnd c) = _
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [hsnd]
  rcases eq_or_lt_of_le (J.snd.nonneg c) with h0 | hpos
  · simp [← h0]
  · congr 1
    have hpos' : 0 < (J.map eProd).snd.p c := by rwa [hsnd]
    have htr : (J.map eProd).condSnd c = (J.condSnd c).translate (t c) := by
      ext x
      rw [(J.map eProd).condSnd_p_of_pos hpos', hsnd, FinLaw.translate_p,
        J.condSnd_p_of_pos hpos, FinLaw.map_p_of_equiv]
      rfl
    rw [htr, gapSign_translate]

lemma condGapSym_translate_cond {γ : Type*} [Fintype γ] (F : AdmissiblePenalty G)
    (J : FinLaw (G × γ)) (t : γ → G) :
    condGapSym F (J.map (fun xc => (xc.1 + t xc.2, xc.2))) = condGapSym F J := by
  let eProd : G × γ ≃ G × γ :=
    { toFun := fun xc => (xc.1 + t xc.2, xc.2)
      invFun := fun xc => (xc.1 - t xc.2, xc.2)
      left_inv := fun ⟨x, c⟩ => by simp
      right_inv := fun ⟨x, c⟩ => by simp }
  have hsnd : (J.map eProd).snd = J.snd := by
    change (J.map eProd).map Prod.snd = J.map Prod.snd
    rw [FinLaw.map_comp]; rfl
  unfold condGapSym
  change ∑ c : γ, (J.map eProd).snd.p c * gapSym F ((J.map eProd).condSnd c) = _
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [hsnd]
  rcases eq_or_lt_of_le (J.snd.nonneg c) with h0 | hpos
  · simp [← h0]
  · congr 1
    have hpos' : 0 < (J.map eProd).snd.p c := by rwa [hsnd]
    have htr : (J.map eProd).condSnd c = (J.condSnd c).translate (t c) := by
      ext x
      rw [(J.map eProd).condSnd_p_of_pos hpos', hsnd, FinLaw.translate_p,
        J.condSnd_p_of_pos hpos, FinLaw.map_p_of_equiv]
      rfl
    rw [htr, gapSym_translate]

lemma condGapSign_map_snd_equiv {β γ : Type*} [Fintype β] [Fintype γ]
    (F : AdmissiblePenalty G) (eps : γ → Bool) (J : FinLaw (G × β)) (e : β ≃ γ) :
    condGapSign F eps (J.map (fun xb => (xb.1, e xb.2))) =
      condGapSign F (eps ∘ e) J := by
  let eProd : G × β ≃ G × γ := Equiv.prodCongr (Equiv.refl G) e
  have hsnd : (J.map eProd).snd = J.snd.map e := by
    change (J.map eProd).map Prod.snd = (J.map Prod.snd).map e
    rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
  unfold condGapSign
  change ∑ c : γ, (J.map eProd).snd.p c * gapSign F (eps c) ((J.map eProd).condSnd c) = _
  refine Fintype.sum_equiv e.symm _ _ (fun c => ?_)
  have hpc : (J.map eProd).snd.p c = J.snd.p (e.symm c) := by
    rw [hsnd, FinLaw.map_p_of_equiv]
  rw [hpc]
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rcases eq_or_lt_of_le (J.snd.nonneg (e.symm c)) with h0 | hpos
  · simp [← h0]
  · congr 2
    have hpos' : 0 < (J.map eProd).snd.p c := by rwa [hpc]
    ext x
    rw [(J.map eProd).condSnd_p_of_pos hpos', J.condSnd_p_of_pos hpos, hpc,
      FinLaw.map_p_of_equiv]
    rfl

lemma condGapSym_map_snd_equiv {β γ : Type*} [Fintype β] [Fintype γ]
    (F : AdmissiblePenalty G) (J : FinLaw (G × β)) (e : β ≃ γ) :
    condGapSym F (J.map (fun xb => (xb.1, e xb.2))) = condGapSym F J := by
  let eProd : G × β ≃ G × γ := Equiv.prodCongr (Equiv.refl G) e
  have hsnd : (J.map eProd).snd = J.snd.map e := by
    change (J.map eProd).map Prod.snd = (J.map Prod.snd).map e
    rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
  unfold condGapSym
  change ∑ c : γ, (J.map eProd).snd.p c * gapSym F ((J.map eProd).condSnd c) = _
  refine Fintype.sum_equiv e.symm _ _ (fun c => ?_)
  have hpc : (J.map eProd).snd.p c = J.snd.p (e.symm c) := by
    rw [hsnd, FinLaw.map_p_of_equiv]
  rw [hpc]
  rcases eq_or_lt_of_le (J.snd.nonneg (e.symm c)) with h0 | hpos
  · simp [← h0]
  · congr 2
    have hpos' : 0 < (J.map eProd).snd.p c := by rwa [hpc]
    ext x
    rw [(J.map eProd).condSnd_p_of_pos hpos', J.condSnd_p_of_pos hpos, hpc,
      FinLaw.map_p_of_equiv]
    rfl

/-- Helper connecting fiberwise conditioning of `J : FinLaw ((G × β) × γ)` to `J.condSnd c`. -/
lemma condSnd_pair_eq_fiber {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (J : FinLaw ((α × β) × γ)) :
    let J1 : FinLaw (α × γ) := J.map (fun t => (t.1.1, t.2))
    let J2 : FinLaw (α × (β × γ)) := J.map (fun t => (t.1.1, (t.1.2, t.2)))
    J1.snd = J.snd ∧
    (∀ b c, J2.snd.p (b, c) = J.snd.p c * (J.condSnd c).snd.p b) ∧
    (∀ c, 0 < J.snd.p c → J1.condSnd c = (J.condSnd c).fst) ∧
    (∀ b c, 0 < J.snd.p c → 0 < (J.condSnd c).snd.p b →
      J2.condSnd (b, c) = (J.condSnd c).condSnd b) := by
  intro J1 J2
  have h1snd : J1.snd = J.snd := by unfold J1 FinLaw.snd; rw [FinLaw.map_comp]; rfl
  have hJ2p : ∀ x b c, J2.p (x, (b, c)) = J.p ((x, b), c) := fun x b c =>
    FinLaw.map_p_of_equiv J
      { toFun := fun t : (α × β) × γ => (t.1.1, (t.1.2, t.2))
        invFun := fun t : α × (β × γ) => ((t.1, t.2.1), t.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (x, (b, c))
  have h2snd : ∀ b c, J2.snd.p (b, c) = J.snd.p c * (J.condSnd c).snd.p b := by
    intro b c
    rw [FinLaw.snd_p J2, FinLaw.snd_p (J.condSnd c), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hJ2p, J.snd_mul_condSnd_p]
  have h1cond : ∀ c, 0 < J.snd.p c → J1.condSnd c = (J.condSnd c).fst := by
    intro c hc
    have hc1 : 0 < J1.snd.p c := by rwa [h1snd]
    ext x
    rw [J1.condSnd_p_of_pos hc1, h1snd, FinLaw.fst_p]
    have hJ1p : J1.p (x, c) = ∑ b : β, J.p ((x, b), c) := by
      classical
      unfold J1; rw [FinLaw.map_p]
      have hfilt : Finset.univ.filter (fun t : (α × β) × γ => (t.1.1, t.2) = (x, c)) =
          Finset.univ.image (fun b : β => ((x, b), c)) := by
        ext ⟨⟨x', b'⟩, c'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
        exact ⟨fun ⟨hx, hc'⟩ => ⟨b', ⟨hx.symm, rfl⟩, hc'.symm⟩,
          fun ⟨b, ⟨hx, _⟩, hc'⟩ => ⟨hx.symm, hc'.symm⟩⟩
      rw [hfilt, Finset.sum_image (fun b₁ _ b₂ _ h => by
        simp only [Prod.mk.injEq] at h; exact h.1.2)]
    rw [hJ1p, Finset.sum_div]
    refine Finset.sum_congr rfl (fun b _ => (J.condSnd_p_of_pos hc (x, b)).symm)
  have h2cond : ∀ b c, 0 < J.snd.p c → 0 < (J.condSnd c).snd.p b →
      J2.condSnd (b, c) = (J.condSnd c).condSnd b := by
    intro b c hc hb
    have hpos : 0 < J2.snd.p (b, c) := by rw [h2snd]; exact mul_pos hc hb
    ext x
    rw [J2.condSnd_p_of_pos hpos, (J.condSnd c).condSnd_p_of_pos hb, h2snd, hJ2p,
      ← J.snd_mul_condSnd_p (x, b) c, mul_div_mul_left _ _ (ne_of_gt hc)]
  exact ⟨h1snd, h2snd, h1cond, h2cond⟩

/-- Fixed-sign conditional gap stability:
    `|condGapSign F (eps ∘ snd) (X | B, C) - condGapSign F eps (X | C)| ≤ I(X : B | C)`. -/
theorem condGapSign_admissible_cond {β γ : Type*} [Fintype β] [Fintype γ]
    (F : AdmissiblePenalty G) (eps : γ → Bool) (J : FinLaw ((G × β) × γ)) :
    |condGapSign F (fun bc => eps bc.2) (J.map (fun t => (t.1.1, (t.1.2, t.2)))) -
     condGapSign F eps (J.map (fun t => (t.1.1, t.2)))| ≤ condMutInfo J := by
  let J1 : FinLaw (G × γ) := J.map (fun t => (t.1.1, t.2))
  let J2 : FinLaw (G × (β × γ)) := J.map (fun t => (t.1.1, (t.1.2, t.2)))
  obtain ⟨h1snd, h2snd, h1cond, h2cond⟩ := condSnd_pair_eq_fiber J
  have hdiff : condGapSign F (fun bc => eps bc.2) J2 - condGapSign F eps J1 =
      ∑ c : γ, J.snd.p c *
        (∑ b : β, (J.condSnd c).snd.p b * gapSign F (eps c) ((J.condSnd c).condSnd b) -
         gapSign F (eps c) (J.condSnd c).fst) := by
    unfold condGapSign
    rw [Fintype.sum_prod_type_right, h1snd, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rcases eq_or_lt_of_le (J.snd.nonneg c) with hc0 | hcpos
    · have hz : ∀ b : β, J2.snd.p (b, c) = 0 := fun b => by rw [h2snd, ← hc0, zero_mul]
      simp [← hc0, hz]
    · rw [h1cond c hcpos, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [h2snd b c, mul_assoc]
      rcases eq_or_lt_of_le ((J.condSnd c).snd.nonneg b) with hb0 | hbpos
      · simp [← hb0]
      · rw [h2cond b c hcpos hbpos]
  rw [hdiff, condMutInfo_eq_sum J]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun c _ => ?_))
  rw [abs_mul, abs_of_nonneg (J.snd.nonneg c)]
  refine mul_le_mul_of_nonneg_left ?_ (J.snd.nonneg c)
  -- For fixed c, apply F.admissible_any (or F.negInput.admissible_any) to J.condSnd c!
  cases h : eps c
  · have hadm := F.negInput.admissible_any (J.condSnd c)
    have heq : ∑ b : β, (J.condSnd c).snd.p b * gapSign F false ((J.condSnd c).condSnd b) -
        gapSign F false (J.condSnd c).fst =
        -(F.negInput.condVal (J.condSnd c) - F.negInput.val (J.condSnd c).fst) := by
      unfold gapSign AdmissiblePenalty.condVal AdmissiblePenalty.negInput
      simp only [Bool.false_eq_true, ↓reduceIte, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        (J.condSnd c).snd.sum_eq_one, one_mul]
      ring
    rw [heq, abs_neg]
    exact hadm
  · have hadm := F.admissible_any (J.condSnd c)
    have heq : ∑ b : β, (J.condSnd c).snd.p b * gapSign F true ((J.condSnd c).condSnd b) -
        gapSign F true (J.condSnd c).fst =
        -(F.condVal (J.condSnd c) - F.val (J.condSnd c).fst) := by
      unfold gapSign AdmissiblePenalty.condVal
      simp only [↓reduceIte, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        (J.condSnd c).snd.sum_eq_one, one_mul]
      ring
    rw [heq, abs_neg]
    exact hadm

/-- Adding conditioning `B` lowers `condGapSym` by at most `I(X : B | C)`:
    `condGapSym F (X | B, C) ≥ condGapSym F (X | C) - I(X : B | C)`. -/
theorem condGapSym_ge_sub_condMutInfo {β γ : Type*} [Fintype β] [Fintype γ]
    (F : AdmissiblePenalty G) (J : FinLaw ((G × β) × γ)) :
    condGapSym F (J.map (fun t => (t.1.1, t.2))) - condMutInfo J ≤
      condGapSym F (J.map (fun t => (t.1.1, (t.1.2, t.2)))) := by
  classical
  let J1 : FinLaw (G × γ) := J.map (fun t => (t.1.1, t.2))
  let J2 : FinLaw (G × (β × γ)) := J.map (fun t => (t.1.1, (t.1.2, t.2)))
  let eps : γ → Bool := fun c =>
    decide (penMinSubgroup F - F.val (J1.condSnd c).neg ≤ penMinSubgroup F - F.val (J1.condSnd c))
  have heq : condGapSign F eps J1 = condGapSym F J1 := by
    unfold condGapSign condGapSym gapSign gapSym
    refine Finset.sum_congr rfl (fun c _ => ?_)
    congr 1
    dsimp only [eps]
    by_cases h : penMinSubgroup F - F.val (J1.condSnd c).neg ≤ penMinSubgroup F - F.val (J1.condSnd c)
    · simp [h]
    · push Not at h
      simp [not_le.mpr h, max_eq_right (le_of_lt h)]
  have hadm := (abs_le.mp (condGapSign_admissible_cond F eps J)).1
  have hle := condGapSign_le_condGapSym F (fun bc => eps bc.2) J2
  change -(condMutInfo J) ≤ condGapSign F (fun bc => eps bc.2) J2 - condGapSign F eps J1 at hadm
  linarith

/-- Unconditional version: conditioning `X` on `C` drops `gapSym` by at most `I(X : C)`. -/
theorem condGapSym_ge_gapSym_sub_mutInfo {γ : Type*} [Fintype γ]
    (F : AdmissiblePenalty G) (J : FinLaw (G × γ)) :
    gapSym F J.fst - mutInfo J ≤ condGapSym F J := by
  let J' : FinLaw ((G × γ) × Unit) := J.map (fun xc => (xc, ()))
  have h1 := condGapSym_ge_sub_condMutInfo F J'
  have hA : condGapSym F (J'.map (fun t => (t.1.1, t.2))) = gapSym F J.fst := by
    unfold condGapSym
    have hsnd : (J'.map (fun t => (t.1.1, t.2))).snd.p () = 1 := by
      have h := (J'.map (fun t => (t.1.1, t.2))).snd.sum_eq_one
      simpa using h
    have hcond : (J'.map (fun t => (t.1.1, t.2))).condSnd () = J.fst := by
      have hpos : 0 < (J'.map (fun t => (t.1.1, t.2))).snd.p () := by rw [hsnd]; norm_num
      ext x
      rw [(J'.map (fun t => (t.1.1, t.2))).condSnd_p_of_pos hpos, hsnd, div_one]
      have hrew : (J'.map (fun t => (t.1.1, t.2))) = J.fst.map (fun a => (a, ())) := by
        unfold J' FinLaw.fst; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
      rw [hrew]
      exact FinLaw.map_p_of_equiv J.fst (Equiv.prodPUnit G).symm (x, ())
    simp [hsnd, hcond]
  have hB : condGapSym F (J'.map (fun t => (t.1.1, (t.1.2, t.2)))) = condGapSym F J := by
    have hrew : J'.map (fun t => (t.1.1, (t.1.2, t.2))) =
        J.map (fun xc => (xc.1, (Equiv.prodPUnit γ).symm xc.2)) := by
      unfold J'; rw [FinLaw.map_comp]; rfl
    rw [hrew]
    exact condGapSym_map_snd_equiv F J (Equiv.prodPUnit γ).symm
  have hI : condMutInfo J' = mutInfo J := by
    rw [condMutInfo_eq_sum J']
    have hsnd : J'.snd.p () = 1 := by simpa using J'.snd.sum_eq_one
    have hcond : J'.condSnd () = J := by
      have hpos : 0 < J'.snd.p () := by rw [hsnd]; norm_num
      ext xc
      rw [J'.condSnd_p_of_pos hpos, hsnd, div_one]
      exact FinLaw.map_p_of_equiv J (Equiv.prodPUnit (G × γ)).symm (xc, ())
    simp [hsnd, hcond]
  rw [hA, hB, hI] at h1
  exact h1

end Gaps

/-! ## Extremal Pair Context (`v > 0`) -/

section ExtremalContext

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Extremal pair witnessing a counterexample (`v > 0`) to pair cap `b > 1` on `(G, F)`. -/
structure ExtremalCtx (F : AdmissiblePenalty G) (b : ℝ) where
  hb : 1 < b
  X : FinLaw G
  Y : FinLaw G
  hmax : ∀ X' Y' : FinLaw G,
    (gapSym F X' + gapSym F Y') / 2 - b * ruzsaSum X' Y' ≤
    (gapSym F X + gapSym F Y) / 2 - b * ruzsaSum X Y
  hv : 0 < (gapSym F X + gapSym F Y) / 2 - b * ruzsaSum X Y

namespace ExtremalCtx

variable {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)

noncomputable def D : ℝ := ruzsaSum ctx.X ctx.Y
noncomputable def h : ℝ := (shannonH ctx.X + shannonH ctx.Y) / 2
noncomputable def gStar : ℝ := (gapSym F ctx.X + gapSym F ctx.Y) / 2
noncomputable def v : ℝ := ctx.gStar - b * ctx.D

include ctx in
lemma b_pos : 0 < b := lt_trans zero_lt_one ctx.hb

lemma D_pos : 0 < ctx.D := by
  rcases eq_or_lt_of_le (ruzsaSum_nonneg ctx.X ctx.Y) with h0 | hpos
  · exfalso
    obtain ⟨H, a, c, hX, hY⟩ := (ruzsaSum_eq_zero_iff ctx.X ctx.Y).mp h0.symm
    have hgX := gapSym_uniformSubgroup_translate_le_zero F H a
    have hgY := gapSym_uniformSubgroup_translate_le_zero F H c
    rw [← hX] at hgX
    rw [← hY] at hgY
    have hv := ctx.hv
    rw [← h0, mul_zero, sub_zero] at hv
    linarith
  · exact hpos

/-- Fundamental trial-pair lower bound for sum distance. -/
lemma trial_pair (U V : FinLaw G) :
    ctx.D - (ctx.gStar - (gapSym F U + gapSym F V) / 2) / b ≤ ruzsaSum U V := by
  have h1 := ctx.hmax U V
  change (gapSym F U + gapSym F V) / 2 - b * ruzsaSum U V ≤ ctx.gStar - b * ctx.D at h1
  have hbpos := ctx.b_pos
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  rw [le_div_iff₀ hbpos]
  linarith

/-- Fundamental trial-pair lower bound for difference distance. -/
lemma trial_pair_diff (U V : FinLaw G) :
    ctx.D - (ctx.gStar - (gapSym F U + gapSym F V) / 2) / b ≤ ruzsaDiff U V := by
  have h := ctx.trial_pair U V.neg
  rwa [gapSym_neg, ← ruzsaDiff_eq_ruzsaSum_neg] at h

/-- Same-conditioning trial-pair lower bound for `ruzsaSum`. -/
lemma trial_cond_pair_sum {γ : Type*} [Fintype γ]
    (J₁ J₂ : FinLaw (G × γ)) (hsnd : J₁.snd = J₂.snd) {q : ℝ}
    (hq : ctx.gStar - q ≤ (condGapSym F J₁ + condGapSym F J₂) / 2) :
    ctx.D - q / b ≤ ∑ c : γ, J₁.snd.p c * ruzsaSum (J₁.condSnd c) (J₂.condSnd c) := by
  have hpt : ∀ c : γ,
      J₁.snd.p c * (ctx.D - (ctx.gStar - (gapSym F (J₁.condSnd c) + gapSym F (J₂.condSnd c)) / 2) / b) ≤
      J₁.snd.p c * ruzsaSum (J₁.condSnd c) (J₂.condSnd c) := fun c =>
    mul_le_mul_of_nonneg_left (ctx.trial_pair (J₁.condSnd c) (J₂.condSnd c)) (J₁.snd.nonneg c)
  have hsum : ∑ c : γ, J₁.snd.p c *
        (ctx.D - (ctx.gStar - (gapSym F (J₁.condSnd c) + gapSym F (J₂.condSnd c)) / 2) / b) ≤
      ∑ c : γ, J₁.snd.p c * ruzsaSum (J₁.condSnd c) (J₂.condSnd c) :=
    Finset.sum_le_sum (fun c _ => hpt c)
  have hlhs : ∑ c : γ, J₁.snd.p c *
        (ctx.D - (ctx.gStar - (gapSym F (J₁.condSnd c) + gapSym F (J₂.condSnd c)) / 2) / b) =
      ctx.D - (ctx.gStar - (condGapSym F J₁ + condGapSym F J₂) / 2) / b := by
    have hsplit : ∀ c : γ,
        J₁.snd.p c * (ctx.D - (ctx.gStar - (gapSym F (J₁.condSnd c) + gapSym F (J₂.condSnd c)) / 2) / b) =
        J₁.snd.p c * (ctx.D - ctx.gStar / b) +
        (1 / (2 * b)) * (J₁.snd.p c * gapSym F (J₁.condSnd c)) +
        (1 / (2 * b)) * (J₁.snd.p c * gapSym F (J₂.condSnd c)) := by
      intro c; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      J₁.snd.sum_eq_one, one_mul]
    have h2 : ∑ c : γ, J₁.snd.p c * gapSym F (J₂.condSnd c) = condGapSym F J₂ := by
      unfold condGapSym; rw [hsnd]
    change ctx.D - ctx.gStar / b + 1 / (2 * b) * condGapSym F J₁ +
      1 / (2 * b) * (∑ c : γ, J₁.snd.p c * gapSym F (J₂.condSnd c)) = _
    rw [h2]; ring
  rw [hlhs] at hsum
  have hdiv : (ctx.gStar - (condGapSym F J₁ + condGapSym F J₂) / 2) / b ≤ q / b :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt ctx.b_pos)
  linarith

/-- Same-conditioning trial-pair lower bound for `ruzsaDiff` (self-difference case). -/
lemma trial_cond_self_diff {γ : Type*} [Fintype γ]
    (J : FinLaw (G × γ)) {q : ℝ} (hq : ctx.gStar - q ≤ condGapSym F J) :
    ctx.D - q / b ≤ ∑ c : γ, J.snd.p c * ruzsaDiff (J.condSnd c) (J.condSnd c) := by
  have hpt : ∀ c : γ,
      J.snd.p c * (ctx.D - (ctx.gStar - gapSym F (J.condSnd c)) / b) ≤
      J.snd.p c * ruzsaDiff (J.condSnd c) (J.condSnd c) := fun c => by
    have h := ctx.trial_pair_diff (J.condSnd c) (J.condSnd c)
    rw [add_self_div_two] at h
    exact mul_le_mul_of_nonneg_left h (J.snd.nonneg c)
  have hsum : ∑ c : γ, J.snd.p c * (ctx.D - (ctx.gStar - gapSym F (J.condSnd c)) / b) ≤
      ∑ c : γ, J.snd.p c * ruzsaDiff (J.condSnd c) (J.condSnd c) :=
    Finset.sum_le_sum (fun c _ => hpt c)
  have hlhs : ∑ c : γ, J.snd.p c * (ctx.D - (ctx.gStar - gapSym F (J.condSnd c)) / b) =
      ctx.D - (ctx.gStar - condGapSym F J) / b := by
    have hsplit : ∀ c : γ,
        J.snd.p c * (ctx.D - (ctx.gStar - gapSym F (J.condSnd c)) / b) =
        J.snd.p c * (ctx.D - ctx.gStar / b) + (1 / b) * (J.snd.p c * gapSym F (J.condSnd c)) := by
      intro c; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      J.snd.sum_eq_one, one_mul]
    change ctx.D - ctx.gStar / b + 1 / b * condGapSym F J = _
    ring
  rw [hlhs] at hsum
  have hdiv : (ctx.gStar - condGapSym F J) / b ≤ q / b :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt ctx.b_pos)
  linarith

/-- Independent-conditioning trial-pair lower bound for `ruzsaSum`. -/
lemma trial_indep_cond_pair_sum {γ₁ γ₂ : Type*} [Fintype γ₁] [Fintype γ₂]
    (J₁ : FinLaw (G × γ₁)) (J₂ : FinLaw (G × γ₂)) {q₁ q₂ : ℝ}
    (hq₁ : ctx.gStar - q₁ ≤ condGapSym F J₁) (hq₂ : ctx.gStar - q₂ ≤ condGapSym F J₂) :
    ctx.D - (q₁ + q₂) / (2 * b) ≤
      ∑ c₁ : γ₁, ∑ c₂ : γ₂, J₁.snd.p c₁ * J₂.snd.p c₂ * ruzsaSum (J₁.condSnd c₁) (J₂.condSnd c₂) := by
  have hsum : ∑ c₁ : γ₁, ∑ c₂ : γ₂, J₁.snd.p c₁ * J₂.snd.p c₂ *
        (ctx.D - (ctx.gStar - (gapSym F (J₁.condSnd c₁) + gapSym F (J₂.condSnd c₂)) / 2) / b) ≤
      ∑ c₁ : γ₁, ∑ c₂ : γ₂, J₁.snd.p c₁ * J₂.snd.p c₂ * ruzsaSum (J₁.condSnd c₁) (J₂.condSnd c₂) :=
    Finset.sum_le_sum (fun c₁ _ => Finset.sum_le_sum (fun c₂ _ =>
      mul_le_mul_of_nonneg_left (ctx.trial_pair (J₁.condSnd c₁) (J₂.condSnd c₂))
        (mul_nonneg (J₁.snd.nonneg c₁) (J₂.snd.nonneg c₂))))
  have hlhs : ∑ c₁ : γ₁, ∑ c₂ : γ₂, J₁.snd.p c₁ * J₂.snd.p c₂ *
        (ctx.D - (ctx.gStar - (gapSym F (J₁.condSnd c₁) + gapSym F (J₂.condSnd c₂)) / 2) / b) =
      ctx.D - (ctx.gStar - (condGapSym F J₁ + condGapSym F J₂) / 2) / b := by
    have hsplit : ∀ c₁ c₂,
        J₁.snd.p c₁ * J₂.snd.p c₂ *
          (ctx.D - (ctx.gStar - (gapSym F (J₁.condSnd c₁) + gapSym F (J₂.condSnd c₂)) / 2) / b) =
        J₁.snd.p c₁ * (J₂.snd.p c₂ * (ctx.D - ctx.gStar / b)) +
        (1 / (2 * b)) * (J₂.snd.p c₂ * (J₁.snd.p c₁ * gapSym F (J₁.condSnd c₁))) +
        (1 / (2 * b)) * (J₁.snd.p c₁ * (J₂.snd.p c₂ * gapSym F (J₂.condSnd c₂))) := by
      intro c₁ c₂; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ c₁ : γ₁, J₁.snd.p c₁ * ∑ c₂ : γ₂, J₂.snd.p c₂ * (ctx.D - ctx.gStar / b) =
        ctx.D - ctx.gStar / b := by
      simp_rw [← Finset.sum_mul, J₂.snd.sum_eq_one, one_mul, J₁.snd.sum_eq_one, one_mul]
    have h2 : ∑ c₁ : γ₁, ∑ c₂ : γ₂, J₂.snd.p c₂ * (J₁.snd.p c₁ * gapSym F (J₁.condSnd c₁)) =
        condGapSym F J₁ := by
      simp_rw [← Finset.sum_mul, J₂.snd.sum_eq_one, one_mul]; rfl
    have h3 : ∑ c₁ : γ₁, J₁.snd.p c₁ * ∑ c₂ : γ₂, J₂.snd.p c₂ * gapSym F (J₂.condSnd c₂) =
        condGapSym F J₂ := by
      rw [← Finset.sum_mul, J₁.snd.sum_eq_one, one_mul]; rfl
    rw [h1, h2, h3]; ring
  rw [hlhs] at hsum
  have hdiv : (ctx.gStar - (condGapSym F J₁ + condGapSym F J₂) / 2) / b ≤ (q₁ + q₂) / (2 * b) := by
    have hnum : ctx.gStar - (condGapSym F J₁ + condGapSym F J₂) / 2 ≤ (q₁ + q₂) / 2 := by linarith
    have := div_le_div_of_nonneg_right hnum (le_of_lt ctx.b_pos)
    linarith [show (q₁ + q₂) / 2 / b = (q₁ + q₂) / (2 * b) by ring]
  linarith

end ExtremalCtx

/-- If pair cap `b > 1` fails on `(G, F)`, then an `ExtremalCtx F b` exists. -/
theorem exists_extremalCtx_of_not_pairCap {F : AdmissiblePenalty G} {b : ℝ} (hb : 1 < b)
    (hfail : ¬ ∀ X Y : FinLaw G, (gapSym F X + gapSym F Y) / 2 ≤ b * ruzsaSum X Y) :
    Nonempty (ExtremalCtx F b) := by
  push Not at hfail
  obtain ⟨X₀, Y₀, hgt⟩ := hfail
  obtain ⟨X, Y, hmax⟩ := exists_maximizer_pair F b
  have hv : 0 < (gapSym F X + gapSym F Y) / 2 - b * ruzsaSum X Y := by
    have hle := hmax X₀ Y₀
    change (gapSym F X₀ + gapSym F Y₀) / 2 - b * ruzsaSum X₀ Y₀ ≤
      (gapSym F X + gapSym F Y) / 2 - b * ruzsaSum X Y at hle
    linarith
  exact ⟨⟨hb, X, Y, hmax, hv⟩⟩

/-- Contradiction principle: if no `ExtremalCtx F b` can exist on any `m`-torsion group,
    then `IsPairCap m b` holds! -/
theorem isPairCap_of_no_extremalCtx {m : ℕ} {b : ℝ} (hb : 1 < b)
    (hno : ∀ (G : Type) [AddCommGroup G] [Fintype G], IsTorsion m G →
      ∀ (F : AdmissiblePenalty G), ExtremalCtx F b → False) :
    IsPairCap m b := by
  intro G _ _ ht F
  by_contra hfail
  obtain ⟨ctx⟩ := exists_extremalCtx_of_not_pairCap hb hfail
  exact hno G ht F ctx

end ExtremalContext

/-! ## Lemma 2.1: Iterated Endpoint Composition -/

section EndpointComposition

/-- Coefficient `A_k(b) = ∑_{i=0}^{k-1} (1 - 1/b)^i` from Lemma 2.1(ii). -/
noncomputable def A_coeff (b : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (1 - 1 / b) ^ i

/-- Coefficient `Z_k(b) = ∑_{i=1}^{k} 2^i (1 - 1/b)^{k-i}` from Lemma 2.1(ii). -/
noncomputable def Z_coeff (b : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (2 : ℝ) ^ (i + 1) * (1 - 1 / b) ^ (k - 1 - i)

lemma A_coeff_zero (b : ℝ) : A_coeff b 0 = 0 := by simp [A_coeff]

lemma A_coeff_one (b : ℝ) : A_coeff b 1 = 1 := by simp [A_coeff]

lemma A_coeff_succ (b : ℝ) (k : ℕ) :
    A_coeff b (k + 1) = (1 - 1 / b) * A_coeff b k + 1 := by
  unfold A_coeff
  rw [Finset.sum_range_succ']
  simp only [pow_zero]
  have h1 : ∑ i ∈ Finset.range k, (1 - 1 / b) ^ (i + 1) =
      (1 - 1 / b) * ∑ i ∈ Finset.range k, (1 - 1 / b) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by rw [pow_succ, mul_comm])
  rw [h1]

lemma Z_coeff_zero (b : ℝ) : Z_coeff b 0 = 0 := by simp [Z_coeff]

lemma Z_coeff_succ (b : ℝ) (k : ℕ) :
    Z_coeff b (k + 1) = (1 - 1 / b) * Z_coeff b k + (2 : ℝ) ^ (k + 1) := by
  unfold Z_coeff
  rw [Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hik : i < k := Finset.mem_range.mp hi
  have hexp : k - i = (k - 1 - i) + 1 := by omega
  rw [hexp, pow_succ]
  ring

lemma Z_coeff_le {b : ℝ} (hb : 1 < b) (k : ℕ) :
    Z_coeff b k ≤ (2 : ℝ) ^ (k + 1) - 2 := by
  have hw0 : 0 ≤ 1 - 1 / b := by
    have : 1 / b ≤ 1 := by rw [div_le_one (lt_trans zero_lt_one hb)]; exact le_of_lt hb
    linarith
  have hw1 : 1 - 1 / b ≤ 1 := by
    have : 0 ≤ 1 / b := div_nonneg zero_le_one (le_of_lt (lt_trans zero_lt_one hb))
    linarith
  induction k with
  | zero => simp [Z_coeff]
  | succ k ih =>
    rw [Z_coeff_succ]
    have hZ0 : 0 ≤ Z_coeff b k :=
      Finset.sum_nonneg (fun _ _ => mul_nonneg (by positivity) (pow_nonneg hw0 _))
    have hstep : (1 - 1 / b) * Z_coeff b k ≤ Z_coeff b k := by nlinarith
    have hpow : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    linarith

lemma A_coeff_nonneg {b : ℝ} (hb : 1 < b) (k : ℕ) : 0 ≤ A_coeff b k := by
  have hw0 : 0 ≤ 1 - 1 / b := by
    have : 1 / b ≤ 1 := by rw [div_le_one (lt_trans zero_lt_one hb)]; exact le_of_lt hb
    linarith
  exact Finset.sum_nonneg (fun _ _ => pow_nonneg hw0 _)

lemma A_coeff_le {b : ℝ} (hb : 1 < b) (k : ℕ) : A_coeff b k ≤ (k : ℝ) := by
  have hw0 : 0 ≤ 1 - 1 / b := by
    have : 1 / b ≤ 1 := by rw [div_le_one (lt_trans zero_lt_one hb)]; exact le_of_lt hb
    linarith
  have hw1 : 1 - 1 / b ≤ 1 := by
    have : 0 ≤ 1 / b := div_nonneg zero_le_one (le_of_lt (lt_trans zero_lt_one hb))
    linarith
  calc A_coeff b k ≤ ∑ _i ∈ Finset.range k, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => pow_le_one₀ hw0 hw1)
    _ = (k : ℝ) := by simp

lemma A_coeff_ge {b : ℝ} (hb : 1 < b) (k : ℕ) :
    (k : ℝ) - ((k * (k - 1) : ℕ) : ℝ) / (2 * b) ≤ A_coeff b k := by
  have hbpos : 0 < b := lt_trans zero_lt_one hb
  -- By Bernoulli: (1 - 1/b)^i ≥ 1 - i / b for every i : ℕ
  have hbern : ∀ i : ℕ, 1 - (i : ℝ) / b ≤ (1 - 1 / b) ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      have hw0 : 0 ≤ 1 - 1 / b := by
        have : 1 / b ≤ 1 := by rw [div_le_one hbpos]; exact le_of_lt hb
        linarith
      have h1 : (1 - (i : ℝ) / b) * (1 - 1 / b) ≤ (1 - 1 / b) ^ i * (1 - 1 / b) :=
        mul_le_mul_of_nonneg_right ih hw0
      have h2 : 1 - ((i + 1 : ℕ) : ℝ) / b ≤ (1 - (i : ℝ) / b) * (1 - 1 / b) := by
        push_cast
        have hsq : 0 ≤ (i : ℝ) / b ^ 2 := by positivity
        have heq : (1 - (i : ℝ) / b) * (1 - 1 / b) - (1 - ((i : ℝ) + 1) / b) = (i : ℝ) / b ^ 2 := by
          field_simp [ne_of_gt hbpos]; ring
        linarith
      exact h2.trans h1
  calc (k : ℝ) - ((k * (k - 1) : ℕ) : ℝ) / (2 * b)
      = ∑ i ∈ Finset.range k, (1 - (i : ℝ) / b) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          ← Finset.sum_div]
        congr 1
        have hsum_nat : 2 * ∑ i ∈ Finset.range k, i = k * (k - 1) := by
          simpa [mul_comm] using Finset.sum_range_id_mul_two k
        have hsum_r : (∑ i ∈ Finset.range k, (i : ℝ)) = ((k * (k - 1) : ℕ) : ℝ) / 2 := by
          have hc : (2 : ℝ) * ∑ i ∈ Finset.range k, (i : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
            have hcast : ((2 * ∑ i ∈ Finset.range k, i : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) :=
              congrArg Nat.cast hsum_nat
            simpa [Nat.cast_mul, Nat.cast_sum] using hcast
          linarith
        rw [hsum_r, div_div, mul_comm 2 b]
    _ ≤ ∑ i ∈ Finset.range k, (1 - 1 / b) ^ i := Finset.sum_le_sum (fun i _ => hbern i)

/-- Conditioning reduces `condH`: `H(X | Y, Z) ≤ H(X | Z)`. -/
lemma condH_pair_le {ω α β γ : Type*} [Fintype ω] [Fintype α] [Fintype β] [Fintype γ]
    (Ω : FinLaw ω) (X : ω → α) (Y : ω → β) (Z : ω → γ) :
    condH (Ω.map (fun w => (X w, (Y w, Z w)))) ≤ condH (Ω.map (fun w => (X w, Z w))) := by
  rw [condH_eq_sub, condH_eq_sub]
  have h1 : shannonH (Ω.map (fun w => (X w, (Y w, Z w)))) =
      shannonH (Ω.map (fun w => ((X w, Y w), Z w))) :=
    shannonH_map_eq_of_bij Ω _ _
      (fun p => ((p.1, p.2.1), p.2.2)) (fun q => (q.1.1, (q.1.2, q.2)))
      (fun _ => rfl) (fun _ => rfl)
  have h2 : (Ω.map (fun w => (X w, (Y w, Z w)))).snd = Ω.map (fun w => (Y w, Z w)) := by
    unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
  have h3 : (Ω.map (fun w => (X w, Z w))).snd = Ω.map Z := by
    unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
  rw [h1, h2, h3]
  exact condH_le_of_more_cond Ω X Y Z

/-- Entropy of a conditional coupling `J.condCouple`: `H(A, B₁, B₂) = H(A) + 2 H(B | A)`. -/
lemma shannonH_condCouple_eq {α β : Type*} [Fintype α] [Fintype β] (J : FinLaw (α × β)) :
    shannonH J.condCouple = shannonH J.fst + 2 * condH J.swap := by
  have hΩfst : J.condCouple.fst = J.fst := by
    have h12 := FinLaw.condCouple_map_12 J
    have : J.condCouple.map Prod.fst = (J.condCouple.map (fun w => (w.1, w.2.1))).fst := by
      unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
    exact this.trans (by rw [h12])
  rw [← shannonH_swap J.condCouple, chain_rule J.condCouple.swap, FinLaw.swap_snd, hΩfst]
  congr 1
  unfold condH
  rw [FinLaw.swap_snd, hΩfst, FinLaw.swap_snd, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rcases eq_or_lt_of_le (J.fst.nonneg a) with h0 | hpos
  · simp [← h0]
  · have hcond : J.condCouple.swap.condSnd a = (J.condFst a).prod (J.condFst a) := by
      have hpos' : 0 < J.condCouple.swap.snd.p a := by rwa [FinLaw.swap_snd, hΩfst]
      ext ⟨b₁, b₂⟩
      rw [J.condCouple.swap.condSnd_p_of_pos hpos', FinLaw.swap_snd, hΩfst, FinLaw.swap_p,
        FinLaw.condCouple_p, mul_assoc]
      exact mul_div_cancel_left₀ _ (ne_of_gt hpos)
    have hsw : J.swap.condSnd a = J.condFst a := rfl
    rw [hcond, shannonH_prod, hsw]
    ring

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- One step of endpoint composition (Lemma 2.1, eq. (2.2)):
    Given `(U, V, C)` with `H(U | C) = H(V | C) = H_*`, `D_0 = V - U`, `h_0 = H(V | U, C)`,
    `e = I(D_0 : U | C)`, and `condGapSym F (D_0 | U, C) ≥ g_* - q`, drawing `V_1, V_2`
    conditionally i.i.d. given `(U, C)` yields a new triple `(V_1, V_2, C)` with:
    - `H(V_1 | C) = H(V_2 | C) = H_*`,
    - `e_1 = I(V_2 - V_1 : V_1 | C) ≤ 2 e`,
    - `h_1 = H(V_2 | V_1, C) ≥ h_0 + D - q / b - 2 e`,
    - `condGapSym F (V_2 | C) = condGapSym F (V | C)`,
    - and if `condGapSign F (eps ∘ snd) (D_0 | U, C) ≥ g_* - q`, then
      `condGapSign F (eps ∘ snd) (V_2 - V_1 | V_1, C) ≥ g_* - (q + (h_1 - h_0))`! -/
theorem endpoint_step_full {γ : Type*} [Fintype γ]
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (J : FinLaw ((G × G) × γ))
    (heqH : condH (J.map (fun t => (t.1.1, t.2))) = condH (J.map (fun t => (t.1.2, t.2))))
    {q : ℝ}
    (hq : ctx.gStar - q ≤ condGapSym F (J.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2))))) :
    let Ω : FinLaw ((G × γ) × G × G) := (J.map (fun t => ((t.1.1, t.2), t.1.2))).condCouple
    let J1 : FinLaw ((G × G) × γ) := Ω.map (fun w => ((w.2.1, w.2.2), w.1.2))
    let h₀ := condH (J.map (fun t => (t.1.2, (t.1.1, t.2))))
    let e₀ := condMutInfo (J.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2)))
    let h₁ := condH (J1.map (fun t => (t.1.2, (t.1.1, t.2))))
    let e₁ := condMutInfo (J1.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2)))
    condH (J1.map (fun t => (t.1.1, t.2))) = condH (J.map (fun t => (t.1.2, t.2))) ∧
    condH (J1.map (fun t => (t.1.2, t.2))) = condH (J.map (fun t => (t.1.2, t.2))) ∧
    condGapSym F (J1.map (fun t => (t.1.2, t.2))) = condGapSym F (J.map (fun t => (t.1.2, t.2))) ∧
    e₁ ≤ 2 * e₀ ∧
    h₁ - h₀ ≥ ctx.D - q / b - 2 * e₀ ∧
    (∀ (eps : γ → Bool) (q' : ℝ),
      ctx.gStar - q' ≤ condGapSign F (fun uc => eps uc.2)
        (J.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))) →
      ctx.gStar - (q' + (h₁ - h₀)) ≤ condGapSign F (fun vc => eps vc.2)
        (J1.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2))))) := by
  intro Ω J1 h₀ e₀ h₁ e₁
  -- Base joint law `Jucv = ((U, C), V)`
  let Jucv : FinLaw ((G × γ) × G) := J.map (fun t => ((t.1.1, t.2), t.1.2))
  have h12 : Ω.map (fun w => (w.1, w.2.1)) = Jucv := FinLaw.condCouple_map_12 Jucv
  have h13 : Ω.map (fun w => (w.1, w.2.2)) = Jucv := FinLaw.condCouple_map_13 Jucv
  -- Helper: (V₁, C) and (V₂, C) both have the same law as (V, C)
  have hV1C : J1.map (fun t => (t.1.1, t.2)) = J.map (fun t => (t.1.2, t.2)) := by
    unfold J1
    have h1 : Ω.map (fun w => (w.2.1, w.1.2)) = (Ω.map (fun w => (w.1, w.2.1))).map (fun p => (p.2, p.1.2)) := by
      rw [FinLaw.map_comp]; rfl
    rw [FinLaw.map_comp]
    change Ω.map (fun w => (w.2.1, w.1.2)) = _
    rw [h1, h12]; unfold Jucv; rw [FinLaw.map_comp]; rfl
  have hV2C : J1.map (fun t => (t.1.2, t.2)) = J.map (fun t => (t.1.2, t.2)) := by
    unfold J1
    have h1 : Ω.map (fun w => (w.2.2, w.1.2)) = (Ω.map (fun w => (w.1, w.2.2))).map (fun p => (p.2, p.1.2)) := by
      rw [FinLaw.map_comp]; rfl
    rw [FinLaw.map_comp]
    change Ω.map (fun w => (w.2.2, w.1.2)) = _
    rw [h1, h13]; unfold Jucv; rw [FinLaw.map_comp]; rfl
  have hUC : Ω.map (fun w => (w.1.1, w.1.2)) = J.map (fun t => (t.1.1, t.2)) := by
    have h1 : Ω.map (fun w => (w.1.1, w.1.2)) = (Ω.map (fun w => (w.1, w.2.1))).map Prod.fst := by
      rw [FinLaw.map_comp]; rfl
    rw [h1, h12]; unfold Jucv; rw [FinLaw.map_comp]; rfl
  have hC : Ω.map (fun w => w.1.2) = J.snd := by
    have h1 : Ω.map (fun w => w.1.2) = (Ω.map (fun w => (w.1.1, w.1.2))).snd := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [h1, hUC]; unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
  -- Part 1: e₁ ≤ 2 e₀
  -- Define D₁* = V₁ - U, D₂* = V₂ - U, so V₂ - V₁ = D₂* - D₁*
  have he1_le : e₁ ≤ 2 * e₀ := by
    -- Data processing: e₁ = I(V₂ - V₁ : V₁ | C) ≤ I((D₁*, D₂*) : V₁ | C)
    have hdp : e₁ ≤ condMutInfo (Ω.map (fun w => (((w.2.1 - w.1.1, w.2.2 - w.1.1), w.2.1), w.1.2))) := by
      have h := condMutInfo_map_fst_le Ω (fun w => (w.2.1 - w.1.1, w.2.2 - w.1.1))
        (fun w => w.2.1) (fun w => w.1.2) (fun d => d.2 - d.1)
      have heq1 : Ω.map (fun w => ((w.2.2 - w.1.1 - (w.2.1 - w.1.1), w.2.1), w.1.2)) =
          J1.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2)) := by
        unfold J1; rw [FinLaw.map_comp]
        congr 1; funext w
        exact Prod.ext (Prod.ext (by dsimp only [Function.comp_apply]; abel) rfl) rfl
      rw [heq1] at h
      exact h
    -- Next, I((D₁*, D₂*) : V₁ | C) = I((D₁*, D₂*) : U | C) because H(V₁ | C) = H(U | C)
    -- and (D₁*, D₂*, V₁, C) is bijective with (D₁*, D₂*, U, C) (since U = V₁ - D₁*!)
    have heq_I : condMutInfo (Ω.map (fun w => (((w.2.1 - w.1.1, w.2.2 - w.1.1), w.2.1), w.1.2))) =
        condMutInfo (Ω.map (fun w => (((w.2.1 - w.1.1, w.2.2 - w.1.1), w.1.1), w.1.2))) := by
      unfold condMutInfo
      have hH1 : shannonH ((Ω.map (fun w => (((w.2.1 - w.1.1, w.2.2 - w.1.1), w.2.1), w.1.2))).map
            (fun t => (t.1.2, t.2))) =
          shannonH ((Ω.map (fun w => (((w.2.1 - w.1.1, w.2.2 - w.1.1), w.1.1), w.1.2))).map
            (fun t => (t.1.2, t.2))) := by
        rw [FinLaw.map_comp, FinLaw.map_comp]
        change shannonH (Ω.map (fun w => (w.2.1, w.1.2))) = shannonH (Ω.map (fun w => (w.1.1, w.1.2)))
        have hV1 : Ω.map (fun w => (w.2.1, w.1.2)) = J.map (fun t => (t.1.2, t.2)) := by
          have := hV1C; unfold J1 at this; rw [FinLaw.map_comp] at this; exact this
        rw [hV1, hUC, chain_rule (J.map (fun t => (t.1.2, t.2))),
          chain_rule (J.map (fun t => (t.1.1, t.2))), heqH]
        have hs1 : (J.map (fun t => (t.1.2, t.2))).snd = J.snd := by
          unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
        have hs2 : (J.map (fun t => (t.1.1, t.2))).snd = J.snd := by
          unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
        rw [hs1, hs2]
      have hH2 : shannonH (Ω.map (fun w => (((w.2.1 - w.1.1, w.2.2 - w.1.1), w.2.1), w.1.2))) =
          shannonH (Ω.map (fun w => (((w.2.1 - w.1.1, w.2.2 - w.1.1), w.1.1), w.1.2))) := by
        refine shannonH_map_eq_of_bij Ω _ _
          (fun p => ((p.1.1, p.1.2 - p.1.1.1), p.2))
          (fun q => ((q.1.1, q.1.2 + q.1.1.1), q.2))
          (fun w => Prod.ext (Prod.ext rfl (by dsimp only; abel)) rfl)
          (fun w => Prod.ext (Prod.ext rfl (by dsimp only; abel)) rfl)
      have hH3 : (Ω.map (fun w => (((w.2.1 - w.1.1, w.2.2 - w.1.1), w.2.1), w.1.2))).map
            (fun t => (t.1.1, t.2)) =
          (Ω.map (fun w => (((w.2.1 - w.1.1, w.2.2 - w.1.1), w.1.1), w.1.2))).map
            (fun t => (t.1.1, t.2)) := by
        rw [FinLaw.map_comp, FinLaw.map_comp]; congr 1
      have hH4 : (Ω.map (fun w => (((w.2.1 - w.1.1, w.2.2 - w.1.1), w.2.1), w.1.2))).map Prod.snd =
          (Ω.map (fun w => (((w.2.1 - w.1.1, w.2.2 - w.1.1), w.1.1), w.1.2))).map Prod.snd := by
        rw [FinLaw.map_comp, FinLaw.map_comp]; congr 1
      rw [hH1, hH2, hH3, hH4]
    -- Finally, I((D₁*, D₂*) : U | C) ≤ 2 I(D₀ : U | C) = 2 e₀!
    -- Because H(D₁*, D₂* | U, C) = 2 H(D₀ | U, C) (conditionally i.i.d.!)
    -- and H(D₁*, D₂* | C) ≤ H(D₁* | C) + H(D₂* | C) = 2 H(D₀ | C)!
    have hΩ_H : shannonH Ω = shannonH Jucv.fst + 2 * h₀ := by
      have h := shannonH_condCouple_eq Jucv
      have hsw : Jucv.swap = J.map (fun t => (t.1.2, (t.1.1, t.2))) := by
        unfold Jucv FinLaw.swap; rw [FinLaw.map_comp]; rfl
      rw [hsw] at h
      exact h
    have hI_le : condMutInfo (Ω.map (fun w => (((w.2.1 - w.1.1, w.2.2 - w.1.1), w.1.1), w.1.2))) ≤ 2 * e₀ := by
      -- Compute H(D₁*, D₂*, U, C) = H(U, C) + 2 H(V | U, C) = H(U, C) + 2 h₀
      have hH_all : shannonH (Ω.map (fun w => (((w.2.1 - w.1.1, w.2.2 - w.1.1), w.1.1), w.1.2))) =
          shannonH Jucv.fst + 2 * h₀ := by
        have hbij : shannonH (Ω.map (fun w => (((w.2.1 - w.1.1, w.2.2 - w.1.1), w.1.1), w.1.2))) =
            shannonH Ω := by
          refine shannonH_map_eq_self_of_bij Ω _
            (fun p => ((p.1.2, p.2), (p.1.1.1 + p.1.2, p.1.1.2 + p.1.2)))
            (fun w => Prod.ext rfl (Prod.ext (by dsimp only; abel) (by dsimp only; abel)))
        rw [hbij, hΩ_H]
      -- Subadditivity given C: H(D₁*, D₂*, C) + H(C) ≤ H(D₁*, C) + H(D₂*, C)
      have hsub := shannonH_submod Ω (fun w => w.2.1 - w.1.1) (fun w => w.2.2 - w.1.1) (fun w => w.1.2)
      -- Identify H(D₁*, C) = H(D₂*, C) = H(D₀, C)
      have hD1C : Ω.map (fun w => (w.2.1 - w.1.1, w.1.2)) = J.map (fun t => (t.1.2 - t.1.1, t.2)) := by
        have h1 : Ω.map (fun w => (w.2.1 - w.1.1, w.1.2)) =
            (Ω.map (fun w => (w.1, w.2.1))).map (fun p => (p.2 - p.1.1, p.1.2)) := by
          rw [FinLaw.map_comp]; rfl
        rw [h1, h12]; unfold Jucv; rw [FinLaw.map_comp]; rfl
      have hD2C : Ω.map (fun w => (w.2.2 - w.1.1, w.1.2)) = J.map (fun t => (t.1.2 - t.1.1, t.2)) := by
        have h1 : Ω.map (fun w => (w.2.2 - w.1.1, w.1.2)) =
            (Ω.map (fun w => (w.1, w.2.2))).map (fun p => (p.2 - p.1.1, p.1.2)) := by
          rw [FinLaw.map_comp]; rfl
        rw [h1, h13]; unfold Jucv; rw [FinLaw.map_comp]; rfl
      -- Compute e₀ = H(D₀, C) - H(C) - h₀
      have he0_eq : e₀ = shannonH (J.map (fun t => (t.1.2 - t.1.1, t.2))) - shannonH J.snd - h₀ := by
        unfold e₀ condMutInfo
        have h1 : (J.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2))).map (fun t => (t.1.1, t.2)) =
            J.map (fun t => (t.1.2 - t.1.1, t.2)) := by rw [FinLaw.map_comp]; rfl
        have h2 : (J.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2))).map (fun t => (t.1.2, t.2)) =
            Jucv.fst := by
          unfold Jucv FinLaw.fst; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
        have h3 : (J.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2))).map Prod.snd = J.snd := by
          unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
        have h4 : shannonH (J.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2))) = shannonH Jucv.fst + h₀ := by
          have hbij : shannonH (J.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2))) =
              shannonH (J.map (fun t => (t.1.2, (t.1.1, t.2)))) := by
            refine shannonH_map_eq_of_bij J _ _
              (fun p => (p.1.1 + p.1.2, (p.1.2, p.2)))
              (fun q => ((q.1 - q.2.1, q.2.1), q.2.2))
              (fun t => Prod.ext (by dsimp only; abel) rfl)
              (fun _ => rfl)
          rw [hbij, chain_rule (J.map (fun t => (t.1.2, (t.1.1, t.2))))]
          have hsnd : (J.map (fun t => (t.1.2, (t.1.1, t.2)))).snd = Jucv.fst := by
            unfold Jucv FinLaw.fst FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
          rw [hsnd]
        rw [h1, h2, h3, h4]; ring
      -- Unfold condMutInfo on LHS and substitute!
      unfold condMutInfo
      have ha1 : (Ω.map (fun w => (((w.2.1 - w.1.1, w.2.2 - w.1.1), w.1.1), w.1.2))).map
            (fun t => (t.1.1, t.2)) =
          Ω.map (fun w => ((w.2.1 - w.1.1, w.2.2 - w.1.1), w.1.2)) := by
        rw [FinLaw.map_comp]; rfl
      have ha2 : (Ω.map (fun w => (((w.2.1 - w.1.1, w.2.2 - w.1.1), w.1.1), w.1.2))).map
            (fun t => (t.1.2, t.2)) = Jucv.fst := by
        rw [FinLaw.map_comp]
        have h : Ω.map (fun w => (w.1.1, w.1.2)) = (Ω.map (fun w => (w.1, w.2.1))).fst := by
          unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
        exact h.trans (by rw [h12])
      have ha3 : (Ω.map (fun w => (((w.2.1 - w.1.1, w.2.2 - w.1.1), w.1.1), w.1.2))).map Prod.snd = J.snd := by
        rw [FinLaw.map_comp]; exact hC
      rw [ha1, ha2, ha3, hH_all]
      have hsub_eq : shannonH (Ω.map (fun w => ((w.2.1 - w.1.1, w.2.2 - w.1.1), w.1.2))) +
          shannonH J.snd ≤ 2 * shannonH (J.map (fun t => (t.1.2 - t.1.1, t.2))) := by
        rw [hD1C, hD2C, hC] at hsub
        linarith
      linarith
    linarith
  -- Part 2: h₁ - h₀ ≥ ctx.D - q / b - 2 e₀
  -- Extremality on (V₂ | U, C) vs (V₁ | U, C) gives H(V₂ - V₁ | U, C) ≥ h₀ + D - q/b!
  have hh1_ge : h₁ - h₀ ≥ ctx.D - q / b - 2 * e₀ := by
    let JD0 : FinLaw (G × (G × γ)) := J.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))
    have htrial := ctx.trial_cond_self_diff JD0 hq
    -- Express ∑_{u,c} p(u,c) ruzsaDiff(D₀|u,c, D₀|u,c) = H(V₂ - V₁ | U, C) - h₀!
    have hdiff_cond : ∑ uc : G × γ, JD0.snd.p uc * ruzsaDiff (JD0.condSnd uc) (JD0.condSnd uc) =
        condH (Ω.map (fun w => (w.2.2 - w.2.1, w.1))) - h₀ := by
      have hJD0_snd : JD0.snd = Jucv.fst := by
        unfold JD0 Jucv FinLaw.fst FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
      have hJV_snd : (J.map (fun t => (t.1.2, (t.1.1, t.2)))).snd = Jucv.fst := by
        unfold Jucv FinLaw.fst FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
      have hdiff_law : ∀ uc : G × γ, 0 < Jucv.fst.p uc →
          JD0.condSnd uc = (Jucv.condFst uc).translate (-uc.1) := by
        intro uc huc
        have hpos : 0 < JD0.snd.p uc := by rwa [hJD0_snd]
        ext d
        rw [JD0.condSnd_p_of_pos hpos, hJD0_snd, FinLaw.translate_p, Jucv.condFst_p_of_pos huc]
        congr 1
        have hJD0p : JD0.p (d, uc) = Jucv.p (uc, d + uc.1) := by
          classical
          unfold JD0 Jucv
          rw [FinLaw.map_p, FinLaw.map_p]
          have hfeq : Finset.univ.filter (fun t : (G × G) × γ => (t.1.2 - t.1.1, (t.1.1, t.2)) = (d, uc)) =
              Finset.univ.filter (fun t : (G × G) × γ => ((t.1.1, t.2), t.1.2) = (uc, d + uc.1)) := by
            ext ⟨⟨u, v⟩, c⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
            constructor
            · rintro ⟨hd, huc'⟩
              have hu : u = uc.1 := congrArg Prod.fst huc'
              refine ⟨huc', ?_⟩; rw [← hu, ← hd]; abel
            · rintro ⟨huc', hv⟩
              have hu : u = uc.1 := congrArg Prod.fst huc'
              refine ⟨?_, huc'⟩; rw [hv, hu]; abel
          rw [hfeq]
        rw [hJD0p, sub_neg_eq_add]
      -- Identify conditional law of V₂ - V₁ given (U, C) = uc with (V | uc).convSub (V | uc)
      let Wdiff : FinLaw (G × (G × γ)) := Ω.map (fun w => (w.2.2 - w.2.1, w.1))
      have hWsnd : Wdiff.snd = Jucv.fst := by
        unfold Wdiff FinLaw.snd; rw [FinLaw.map_comp]
        have : Ω.map Prod.fst = (Ω.map (fun w => (w.1, w.2.1))).fst := by
          unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
        exact this.trans (by rw [h12])
      have hWcond : ∀ uc : G × γ, 0 < Jucv.fst.p uc →
          Wdiff.condSnd uc = (Jucv.condFst uc).convSub (Jucv.condFst uc) := by
        intro uc huc
        have hpos : 0 < Wdiff.snd.p uc := by rwa [hWsnd]
        ext z
        rw [Wdiff.condSnd_p_of_pos hpos, hWsnd]
        have hWp : Wdiff.p (z, uc) = Jucv.fst.p uc * ((Jucv.condFst uc).convSub (Jucv.condFst uc)).p z := by
          classical
          unfold Wdiff FinLaw.convSub
          rw [FinLaw.map_p, FinLaw.map_p, Finset.mul_sum]
          have hfilt : Finset.univ.filter (fun w : (G × γ) × G × G => (w.2.2 - w.2.1, w.1) = (z, uc)) =
              (Finset.univ.filter (fun p : G × G => p.1 - p.2 = z)).image (fun p => (uc, p.2, p.1)) := by
            ext ⟨uc', v₁, v₂⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
            constructor
            · rintro ⟨hz, rfl⟩; exact ⟨(v₂, v₁), hz, rfl, rfl, rfl⟩
            · rintro ⟨⟨a, b⟩, hz, rfl, rfl, rfl⟩; exact ⟨hz, rfl⟩
          rw [hfilt, Finset.sum_image (fun a _ b _ h => by
            simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.2 h.2.1)]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [FinLaw.condCouple_p]
          change Jucv.fst.p uc * (Jucv.condFst uc).p p.2 * (Jucv.condFst uc).p p.1 =
            Jucv.fst.p uc * ((Jucv.condFst uc).p p.1 * (Jucv.condFst uc).p p.2)
          ring
        rw [hWp, mul_div_cancel_left₀ _ (ne_of_gt huc)]
      -- Now evaluate ∑ uc, p(uc) ruzsaDiff(D₀|uc, D₀|uc)
      have hterm : ∀ uc : G × γ,
          JD0.snd.p uc * ruzsaDiff (JD0.condSnd uc) (JD0.condSnd uc) =
          Jucv.fst.p uc * shannonH (Wdiff.condSnd uc) - Jucv.fst.p uc * shannonH (Jucv.condFst uc) := by
        intro uc
        rw [hJD0_snd]
        rcases eq_or_lt_of_le (Jucv.fst.nonneg uc) with h0 | hpos
        · simp [← h0]
        · rw [hdiff_law uc hpos, hWcond uc hpos, ruzsaDiff_translate_left, ruzsaDiff_comm,
            ruzsaDiff_translate_left, ruzsaDiff_self]
          ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hsum1 : ∑ uc : G × γ, Jucv.fst.p uc * shannonH (Wdiff.condSnd uc) = condH Wdiff := by
        unfold condH; rw [hWsnd]
      have hsum2 : ∑ uc : G × γ, Jucv.fst.p uc * shannonH (Jucv.condFst uc) = h₀ := by
        have hJswap : Jucv.swap = J.map (fun t => (t.1.2, (t.1.1, t.2))) := by
          unfold Jucv FinLaw.swap; rw [FinLaw.map_comp]; rfl
        have hsw : condH Jucv.swap = h₀ := by rw [hJswap]
        rw [← hsw]; unfold condH; rw [FinLaw.swap_snd]; rfl
      rw [hsum1, hsum2]
    -- Compare H(V₂ - V₁ | U, C) with H(V₂ - V₁ | C) and H(V₂ - V₁ | V₁, C) = h₁:
    -- H(V₂ - V₁ | U, C) ≤ H(V₂ - V₁ | C) = H(V₂ - V₁ | V₁, C) + I(V₂ - V₁ : V₁ | C) = h₁ + e₁!
    have hW_le : condH (Ω.map (fun w => (w.2.2 - w.2.1, w.1))) ≤
        condH (Ω.map (fun w => (w.2.2 - w.2.1, w.1.2))) :=
      condH_pair_le Ω (fun w => w.2.2 - w.2.1) (fun w => w.1.1) (fun w => w.1.2)
    have hV21_eq : condH (Ω.map (fun w => (w.2.2 - w.2.1, w.1.2))) = h₁ + e₁ := by
      have h1 : e₁ = condH (J1.map (fun t => (t.1.2 - t.1.1, t.2))) -
          condH (J1.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))) := by
        unfold e₁ condMutInfo
        have hA : (J1.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2))).map (fun t => (t.1.1, t.2)) =
            J1.map (fun t => (t.1.2 - t.1.1, t.2)) := by rw [FinLaw.map_comp]; rfl
        have hB : (J1.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2))).map (fun t => (t.1.2, t.2)) =
            J1.map (fun t => (t.1.1, t.2)) := by rw [FinLaw.map_comp]; rfl
        have hC' : (J1.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2))).map Prod.snd =
            (J1.map (fun t => (t.1.2 - t.1.1, t.2))).snd := by
          simp only [FinLaw.snd, FinLaw.map_comp]; rfl
        have hD : shannonH (J1.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2))) =
            shannonH (J1.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))) :=
          shannonH_map_eq_of_bij J1 _ _
            (fun p => (p.1.1, (p.1.2, p.2))) (fun q => ((q.1, q.2.1), q.2.2))
            (fun _ => rfl) (fun _ => rfl)
        rw [hA, hB, hC', hD, chain_rule (J1.map (fun t => (t.1.2 - t.1.1, t.2))),
          chain_rule (J1.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2))))]
        have hsnd : (J1.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))).snd =
            J1.map (fun t => (t.1.1, t.2)) := by
          unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
        rw [hsnd]; ring
      have h2 : condH (J1.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))) = h₁ := by
        unfold h₁
        rw [condH_eq_sub, condH_eq_sub]
        have hs : (J1.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))).snd =
            (J1.map (fun t => (t.1.2, (t.1.1, t.2)))).snd := by
          simp only [FinLaw.snd, FinLaw.map_comp]; rfl
        have hbij : shannonH (J1.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))) =
            shannonH (J1.map (fun t => (t.1.2, (t.1.1, t.2)))) :=
          shannonH_map_eq_of_bij J1 _ _
            (fun p => (p.1 + p.2.1, p.2)) (fun q => (q.1 - q.2.1, q.2))
            (fun t => Prod.ext (by dsimp only; abel) rfl)
            (fun _ => rfl)
        rw [hs, hbij]
      have h3 : J1.map (fun t => (t.1.2 - t.1.1, t.2)) = Ω.map (fun w => (w.2.2 - w.2.1, w.1.2)) := by
        unfold J1; rw [FinLaw.map_comp]; rfl
      rw [h3] at h1
      linarith
    linarith
  -- Part 3: Fixed-sign gap propagation when removing U from conditioning on (V₂ - V₁ | U, V₁, C)
  have hfixed : ∀ (eps : γ → Bool) (q' : ℝ),
      ctx.gStar - q' ≤ condGapSign F (fun uc => eps uc.2)
        (J.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))) →
      ctx.gStar - (q' + (h₁ - h₀)) ≤ condGapSign F (fun vc => eps vc.2)
        (J1.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))) := by
    intro eps q' hq'
    let Big : FinLaw ((G × G) × (G × γ)) :=
      Ω.map (fun w => ((w.2.2 - w.2.1, w.1.1), (w.2.1, w.1.2)))
    have hadm := (abs_le.mp (condGapSign_admissible_cond F (fun vc => eps vc.2) Big)).2
    -- Identify Big2 = (V₂ - V₁ | (U, V₁, C)) and Big1 = (V₂ - V₁ | (V₁, C))
    have hBig1 : Big.map (fun t => (t.1.1, t.2)) =
        J1.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2))) := by
      unfold Big J1; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
    -- By translating V₂ - V₁ = (V₂ - U) - (V₁ - U) by (V₁ - U), condGapSign(V₂ - V₁ | U, V₁, C) = condGapSign(V₂ - U | U, V₁, C)
    -- And since V₂ ⊥ V₁ | (U, C), condGapSign(V₂ - U | U, V₁, C) = condGapSign(V₂ - U | U, C) = condGapSign(D₀ | U, C)!
    have hBig2_eq : condGapSign F (fun p => eps p.2.2)
          (Big.map (fun t => (t.1.1, (t.1.2, t.2)))) =
        condGapSign F (fun uc => eps uc.2)
          (J.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))) := by
      have hrew : Big.map (fun t => (t.1.1, (t.1.2, t.2))) =
          Ω.map (fun w => (w.2.2 - w.2.1, (w.1.1, (w.2.1, w.1.2)))) := by
        unfold Big; rw [FinLaw.map_comp]; rfl
      rw [hrew]
      -- Translate by (V₁ - U): (V₂ - V₁) + (V₁ - U) = V₂ - U!
      have htr := condGapSign_translate_cond F (fun p : G × (G × γ) => eps p.2.2)
        (Ω.map (fun w => (w.2.2 - w.2.1, (w.1.1, (w.2.1, w.1.2)))))
        (fun p => p.2.1 - p.1)
      rw [← htr, FinLaw.map_comp]
      have hsimp : Ω.map ((fun xc : G × (G × (G × γ)) => (xc.1 + (xc.2.2.1 - xc.2.1), xc.2)) ∘
            (fun w : (G × γ) × G × G => (w.2.2 - w.2.1, (w.1.1, (w.2.1, w.1.2))))) =
          Ω.map (fun w => (w.2.2 - w.1.1, (w.1.1, (w.2.1, w.1.2)))) := by
        congr 1; funext w; exact Prod.ext (by dsimp only [Function.comp_apply]; abel) rfl
      rw [hsimp]
      -- Reorder conditioning (U, (V₁, C)) ≃ (V₁, (U, C))
      let eOrd : G × (G × γ) ≃ G × (G × γ) :=
        { toFun := fun p => (p.2.1, (p.1, p.2.2))
          invFun := fun p => (p.2.1, (p.1, p.2.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hord := condGapSign_map_snd_equiv F (fun p : G × (G × γ) => eps p.2.2)
        (Ω.map (fun w => (w.2.2 - w.1.1, (w.1.1, (w.2.1, w.1.2))))) eOrd
      have hcomp_ord : (Ω.map (fun w => (w.2.2 - w.1.1, (w.1.1, (w.2.1, w.1.2))))).map
            (fun xb => (xb.1, eOrd xb.2)) =
          Ω.map (fun w => (w.2.2 - w.1.1, (w.2.1, (w.1.1, w.1.2)))) := by
        rw [FinLaw.map_comp]; rfl
      rw [hcomp_ord] at hord
      have heps_eq : (fun p : G × (G × γ) => eps p.2.2) ∘ eOrd = fun p => eps p.2.2 := rfl
      rw [heps_eq] at hord
      rw [← hord]
      -- Now (V₂ - U) is conditionally independent of V₁ given (U, C)!
      -- Use condGapSign_admissible_cond with condMutInfo = 0!
      let Ind : FinLaw ((G × G) × (G × γ)) :=
        Ω.map (fun w => ((w.2.2 - w.1.1, w.2.1), (w.1.1, w.1.2)))
      have hΩ_H : shannonH Ω = shannonH Jucv.fst + 2 * h₀ := by
        have h := shannonH_condCouple_eq Jucv
        have hsw : Jucv.swap = J.map (fun t => (t.1.2, (t.1.1, t.2))) := by
          unfold Jucv FinLaw.swap; rw [FinLaw.map_comp]; rfl
        rw [hsw] at h
        exact h
      have hInd_zero : condMutInfo Ind = 0 := by
        unfold condMutInfo
        have h1 : shannonH (Ind.map (fun t => (t.1.1, t.2))) = shannonH Jucv.fst + h₀ := by
          have hrew1 : Ind.map (fun t => (t.1.1, t.2)) =
              J.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2))) := by
            unfold Ind; rw [FinLaw.map_comp]
            have : Ω.map (fun w => (w.2.2 - w.1.1, w.1)) =
                (Ω.map (fun w => (w.1, w.2.2))).map (fun p => (p.2 - p.1.1, p.1)) := by
              rw [FinLaw.map_comp]; rfl
            change Ω.map (fun w => (w.2.2 - w.1.1, w.1)) = _
            rw [this, h13]; unfold Jucv; rw [FinLaw.map_comp]; rfl
          rw [hrew1]
          have hbij : shannonH (J.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))) =
              shannonH (J.map (fun t => (t.1.2, (t.1.1, t.2)))) :=
            shannonH_map_eq_of_bij J _ _
              (fun p => (p.1 + p.2.1, p.2)) (fun q => (q.1 - q.2.1, q.2))
              (fun t => Prod.ext (by dsimp only; abel) rfl)
              (fun _ => rfl)
          rw [hbij, chain_rule (J.map (fun t => (t.1.2, (t.1.1, t.2))))]
          have hsnd : (J.map (fun t => (t.1.2, (t.1.1, t.2)))).snd = Jucv.fst := by
            unfold Jucv FinLaw.fst FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
          rw [hsnd]
        have h2 : shannonH (Ind.map (fun t => (t.1.2, t.2))) = shannonH Jucv.fst + h₀ := by
          have hrew2 : Ind.map (fun t => (t.1.2, t.2)) =
              J.map (fun t => (t.1.2, (t.1.1, t.2))) := by
            unfold Ind; rw [FinLaw.map_comp]
            have : Ω.map (fun w => (w.2.1, w.1)) =
                (Ω.map (fun w => (w.1, w.2.1))).map Prod.swap := by
              rw [FinLaw.map_comp]; rfl
            change Ω.map (fun w => (w.2.1, w.1)) = _
            rw [this, h12]; unfold Jucv; rw [FinLaw.map_comp]; rfl
          rw [hrew2, chain_rule (J.map (fun t => (t.1.2, (t.1.1, t.2))))]
          have hsnd : (J.map (fun t => (t.1.2, (t.1.1, t.2)))).snd = Jucv.fst := by
            unfold Jucv FinLaw.fst FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
          rw [hsnd]
        have h3 : Ind.map Prod.snd = Jucv.fst := by
          unfold Ind; rw [FinLaw.map_comp]
          have : Ω.map Prod.fst = (Ω.map (fun w => (w.1, w.2.1))).fst := by
            unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
          exact this.trans (by rw [h12])
        have h4 : shannonH Ind = shannonH Jucv.fst + 2 * h₀ := by
          have hbij : shannonH Ind = shannonH Ω := by
            unfold Ind
            refine shannonH_map_eq_self_of_bij Ω _
              (fun p => (p.2, (p.1.2, p.1.1 + p.2.1)))
              (fun w => Prod.ext rfl (Prod.ext rfl (by dsimp only; abel)))
          rw [hbij, hΩ_H]
        rw [h1, h2, h3, h4]; ring
      have hadm_ind := condGapSign_admissible_cond F (fun uc => eps uc.2) Ind
      rw [hInd_zero, abs_nonpos_iff, sub_eq_zero] at hadm_ind
      have hI1 : Ind.map (fun t => (t.1.1, (t.1.2, t.2))) =
          Ω.map (fun w => (w.2.2 - w.1.1, (w.2.1, (w.1.1, w.1.2)))) := by
        unfold Ind; rw [FinLaw.map_comp]; rfl
      have hI2 : Ind.map (fun t => (t.1.1, t.2)) =
          J.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2))) := by
        unfold Ind; rw [FinLaw.map_comp]
        have : Ω.map (fun w => (w.2.2 - w.1.1, w.1)) =
            (Ω.map (fun w => (w.1, w.2.2))).map (fun p => (p.2 - p.1.1, p.1)) := by
          rw [FinLaw.map_comp]; rfl
        change Ω.map (fun w => (w.2.2 - w.1.1, w.1)) = _
        rw [this, h13]; unfold Jucv; rw [FinLaw.map_comp]; rfl
      rw [hI1, hI2] at hadm_ind
      exact hadm_ind
    -- Compute condMutInfo Big = h₁ - h₀!
    have hBig_I : condMutInfo Big = h₁ - h₀ := by
      unfold condMutInfo
      have hΩ_H : shannonH Ω = shannonH Jucv.fst + 2 * h₀ := by
        have h := shannonH_condCouple_eq Jucv
        have hsw : Jucv.swap = J.map (fun t => (t.1.2, (t.1.1, t.2))) := by
          unfold Jucv FinLaw.swap; rw [FinLaw.map_comp]; rfl
        rw [hsw] at h
        exact h
      have h1 : shannonH (Big.map (fun t => (t.1.1, t.2))) =
          shannonH (J1.map (fun t => (t.1.1, t.2))) + h₁ := by
        have hrew : Big.map (fun t => (t.1.1, t.2)) =
            J1.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2))) := hBig1
        rw [hrew]
        have hbij : shannonH (J1.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))) =
            shannonH (J1.map (fun t => (t.1.2, (t.1.1, t.2)))) :=
          shannonH_map_eq_of_bij J1 _ _
            (fun p => (p.1 + p.2.1, p.2)) (fun q => (q.1 - q.2.1, q.2))
            (fun t => Prod.ext (by dsimp only; abel) rfl)
            (fun _ => rfl)
        rw [hbij, chain_rule (J1.map (fun t => (t.1.2, (t.1.1, t.2))))]
        have hsnd : (J1.map (fun t => (t.1.2, (t.1.1, t.2)))).snd =
            J1.map (fun t => (t.1.1, t.2)) := by
          unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
        rw [hsnd]
      have h2 : shannonH (Big.map (fun t => (t.1.2, t.2))) = shannonH Jucv.fst + h₀ := by
        have hrew : Big.map (fun t => (t.1.2, t.2)) =
            Ω.map (fun w => (w.1.1, (w.2.1, w.1.2))) := by
          unfold Big; rw [FinLaw.map_comp]; rfl
        rw [hrew]
        have hbij : shannonH (Ω.map (fun w => (w.1.1, (w.2.1, w.1.2)))) =
            shannonH (Ω.map (fun w => (w.1, w.2.1))) :=
          shannonH_map_eq_of_bij Ω _ _
            (fun p => ((p.1, p.2.2), p.2.1)) (fun q => (q.1.1, (q.2, q.1.2)))
            (fun _ => rfl) (fun _ => rfl)
        rw [hbij, h12, ← shannonH_swap Jucv, chain_rule Jucv.swap, FinLaw.swap_snd]
        have hJswap : Jucv.swap = J.map (fun t => (t.1.2, (t.1.1, t.2))) := by
          unfold Jucv FinLaw.swap; rw [FinLaw.map_comp]; rfl
        rw [hJswap]
      have h3 : Big.map Prod.snd = J1.map (fun t => (t.1.1, t.2)) := by
        unfold Big J1; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
      have h4 : shannonH Big = shannonH Jucv.fst + 2 * h₀ := by
        have hbij : shannonH Big = shannonH Ω := by
          unfold Big
          refine shannonH_map_eq_self_of_bij Ω _
            (fun p => ((p.1.2, p.2.2), (p.2.1, p.1.1 + p.2.1)))
            (fun w => Prod.ext rfl (Prod.ext rfl (by dsimp only; abel)))
        rw [hbij, hΩ_H]
      rw [h1, h2, h3, h4]; ring
    rw [hBig1, hBig2_eq, hBig_I] at hadm
    linarith
  exact ⟨by rw [hV1C], by rw [hV2C], by rw [hV2C], he1_le, hh1_ge, hfixed⟩

/-- **Lemma 2.1(i)**: Two-step endpoint composition bound for `s = 0` and `s = b / (b + 1)`:
    `r + (2 + 4 s) e + (q + s P) / b ≥ (1 + s) D`. -/
theorem endpoint_two_step {γ : Type*} [Fintype γ]
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (J : FinLaw ((G × G) × γ))
    (heqH : condH (J.map (fun t => (t.1.1, t.2))) = condH (J.map (fun t => (t.1.2, t.2))))
    {q P : ℝ}
    (hq : ctx.gStar - q ≤ condGapSym F (J.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))))
    (hP : ctx.gStar - P ≤ condGapSym F (J.map (fun t => (t.1.2, t.2))))
    {s : ℝ} (hs : s = 0 ∨ s = b / (b + 1)) :
    let Hstar := condH (J.map (fun t => (t.1.2, t.2)))
    let h₀ := condH (J.map (fun t => (t.1.2, (t.1.1, t.2))))
    let e := condMutInfo (J.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2)))
    let r := Hstar - h₀
    (1 + s) * ctx.D ≤ r + (2 + 4 * s) * e + (q + s * P) / b := by
  intro Hstar h₀ e r
  obtain ⟨hH1, hH2, hgV, he1, hh1, _⟩ := endpoint_step_full ctx J heqH hq
  let Ω : FinLaw ((G × γ) × G × G) := (J.map (fun t => ((t.1.1, t.2), t.1.2))).condCouple
  let J1 : FinLaw ((G × G) × γ) := Ω.map (fun w => ((w.2.1, w.2.2), w.1.2))
  let h₁ := condH (J1.map (fun t => (t.1.2, (t.1.1, t.2))))
  let e₁ := condMutInfo (J1.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2)))
  have hh1_le : h₁ ≤ Hstar := by
    have h := condH_pair_le J1 (fun t => t.1.2) (fun t => t.1.1) (fun t => t.2)
    rwa [hH2] at h
  change h₁ - h₀ ≥ ctx.D - q / b - 2 * e at hh1
  change e₁ ≤ 2 * e at he1
  rcases hs with rfl | rfl
  · -- s = 0: directly from h₁ - h₀ ≥ D - q/b - 2e and h₁ ≤ Hstar
    have hr : r = Hstar - h₀ := rfl
    rw [hr]
    simp only [zero_mul, mul_zero, add_zero, one_mul]
    linarith
  · -- s = b / (b + 1): apply step 1 again to J1!
    have hgap1 : ctx.gStar - (P + (Hstar - h₁)) ≤
        condGapSym F (J1.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))) := by
      have htr := condGapSym_translate_cond F (J1.map (fun t => (t.1.2, (t.1.1, t.2))))
        (fun vc => -vc.1)
      have hrew : (J1.map (fun t => (t.1.2, (t.1.1, t.2)))).map (fun xc => (xc.1 + (-xc.2.1), xc.2)) =
          J1.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2))) := by
        rw [FinLaw.map_comp]; congr 1; funext t; exact Prod.ext (by simp [sub_eq_add_neg]) rfl
      rw [hrew] at htr
      rw [htr]
      let Big1 : FinLaw ((G × G) × γ) := J1.map (fun t => ((t.1.2, t.1.1), t.2))
      have hadm := condGapSym_ge_sub_condMutInfo F Big1
      have hBig_1 : Big1.map (fun t => (t.1.1, t.2)) = J1.map (fun t => (t.1.2, t.2)) := by
        unfold Big1; rw [FinLaw.map_comp]; rfl
      have hBig_2 : Big1.map (fun t => (t.1.1, (t.1.2, t.2))) =
          J1.map (fun t => (t.1.2, (t.1.1, t.2))) := by
        unfold Big1; rw [FinLaw.map_comp]; rfl
      have hBig_I : condMutInfo Big1 = Hstar - h₁ := by
        unfold condMutInfo
        have hA : Big1.map (fun t => (t.1.1, t.2)) = J1.map (fun t => (t.1.2, t.2)) := hBig_1
        have hB : Big1.map (fun t => (t.1.2, t.2)) = J1.map (fun t => (t.1.1, t.2)) := by
          unfold Big1; rw [FinLaw.map_comp]; rfl
        have hC : Big1.map Prod.snd = (J1.map (fun t => (t.1.2, t.2))).snd := by
          unfold Big1; simp only [FinLaw.snd, FinLaw.map_comp]; rfl
        have hD : shannonH Big1 = shannonH (J1.map (fun t => (t.1.2, (t.1.1, t.2)))) := by
          unfold Big1
          exact shannonH_map_eq_of_bij J1 _ _
            (fun p => (p.1.1, (p.1.2, p.2))) (fun q => ((q.1, q.2.1), q.2.2))
            (fun _ => rfl) (fun _ => rfl)
        rw [hA, hB, hC, hD, chain_rule (J1.map (fun t => (t.1.2, t.2))),
          chain_rule (J1.map (fun t => (t.1.2, (t.1.1, t.2))))]
        have hsnd : (J1.map (fun t => (t.1.2, (t.1.1, t.2)))).snd = J1.map (fun t => (t.1.1, t.2)) := by
          unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
        rw [hsnd, hH2]; ring
      rw [hBig_1, hBig_2, hBig_I, hgV] at hadm
      linarith
    obtain ⟨_, hH2', _, _, hh2, _⟩ := endpoint_step_full ctx J1 (by rw [hH1, hH2]) hgap1
    let Ω2 : FinLaw ((G × γ) × G × G) := (J1.map (fun t => ((t.1.1, t.2), t.1.2))).condCouple
    let J2 : FinLaw ((G × G) × γ) := Ω2.map (fun w => ((w.2.1, w.2.2), w.1.2))
    let h₂ := condH (J2.map (fun t => (t.1.2, (t.1.1, t.2))))
    have hh2_le : h₂ ≤ Hstar := by
      have h := condH_pair_le J2 (fun t => t.1.2) (fun t => t.1.1) (fun t => t.2)
      rwa [hH2', hH2] at h
    have hbpos : 0 < b := ctx.b_pos
    have hb1pos : 0 < b + 1 := by linarith
    have hstep2 : (1 + 1 / b) * (Hstar - h₁) ≥ ctx.D - P / b - 4 * e := by
      have h1 : Hstar - h₁ ≥ ctx.D - (P + (Hstar - h₁)) / b - 2 * e₁ := by linarith
      have h2 : (P + (Hstar - h₁)) / b = P / b + (Hstar - h₁) / b := add_div _ _ _
      have h3 : (1 + 1 / b) * (Hstar - h₁) = (Hstar - h₁) + (Hstar - h₁) / b := by ring
      linarith
    have hmul : (b / (b + 1)) * (ctx.D - P / b - 4 * e) ≤ Hstar - h₁ := by
      have hprod : (b / (b + 1)) * (1 + 1 / b) = 1 := by
        field_simp [ne_of_gt hbpos, ne_of_gt hb1pos]
      have hle := mul_le_mul_of_nonneg_left hstep2 (div_nonneg (le_of_lt hbpos) (le_of_lt hb1pos))
      rw [← mul_assoc, hprod, one_mul] at hle
      exact hle
    have hcombine : (1 + b / (b + 1)) * ctx.D ≤
        r + (2 + 4 * (b / (b + 1))) * e + (q + (b / (b + 1)) * P) / b := by
      have hrew : (q + b / (b + 1) * P) / b = q / b + (b / (b + 1)) * (P / b) := by
        field_simp [ne_of_gt hbpos, ne_of_gt hb1pos]
      rw [hrew]
      have hr : r = Hstar - h₀ := rfl
      rw [hr]
      linarith
    exact hcombine

/-- **Lemma 2.1(ii)**: Fixed-sign `k`-step iterated endpoint composition:
    `r ≥ A_k(b) * (D - q / b) - Z_k(b) * e` for every `k : ℕ`. -/
theorem endpoint_fixed_sign_iter {γ : Type*} [Fintype γ]
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (J : FinLaw ((G × G) × γ))
    (heqH : condH (J.map (fun t => (t.1.1, t.2))) = condH (J.map (fun t => (t.1.2, t.2))))
    (eps : γ → Bool) {q : ℝ}
    (hq : ctx.gStar - q ≤ condGapSign F (fun uc => eps uc.2)
      (J.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))))
    (k : ℕ) :
    let Hstar := condH (J.map (fun t => (t.1.2, t.2)))
    let h₀ := condH (J.map (fun t => (t.1.2, (t.1.1, t.2))))
    let e := condMutInfo (J.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2)))
    A_coeff b k * (ctx.D - q / b) - Z_coeff b k * e ≤ Hstar - h₀ := by
  intro Hstar h₀ e
  -- Build the sequence of iterates by induction on k, proving existence of J_k with:
  -- H(U_k|C) = H(V_k|C) = Hstar, e_k ≤ 2^k e, h_k - h₀ ≥ A_k(b)(D - q/b) - Z_k(b) e,
  -- and fixed-sign gap of (V_k - U_k | U_k, C) ≥ g_* - (q + (h_k - h₀))!
  suffices hseq : ∀ n : ℕ, ∃ Jn : FinLaw ((G × G) × γ),
      condH (Jn.map (fun t => (t.1.1, t.2))) = Hstar ∧
      condH (Jn.map (fun t => (t.1.2, t.2))) = Hstar ∧
      condMutInfo (Jn.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2))) ≤ (2 : ℝ) ^ n * e ∧
      A_coeff b n * (ctx.D - q / b) - Z_coeff b n * e ≤
        condH (Jn.map (fun t => (t.1.2, (t.1.1, t.2)))) - h₀ ∧
      ctx.gStar - (q + (condH (Jn.map (fun t => (t.1.2, (t.1.1, t.2)))) - h₀)) ≤
        condGapSign F (fun uc => eps uc.2)
          (Jn.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))) by
    obtain ⟨Jk, _, hHk2, _, hlow, _⟩ := hseq k
    have hle : condH (Jk.map (fun t => (t.1.2, (t.1.1, t.2)))) ≤ Hstar := by
      have h := condH_pair_le Jk (fun t => t.1.2) (fun t => t.1.1) (fun t => t.2)
      rwa [hHk2] at h
    linarith
  intro n
  induction n with
  | zero =>
    refine ⟨J, heqH, rfl, by simp [e], ?_, ?_⟩
    · simp [A_coeff_zero, Z_coeff_zero, h₀]
    · simp only [h₀, sub_self, add_zero]; exact hq
  | succ n ih =>
    obtain ⟨Jn, hU, hV, hen, hhn, hgn⟩ := ih
    set hn := condH (Jn.map (fun t => (t.1.2, (t.1.1, t.2))))
    set en := condMutInfo (Jn.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2)))
    have hgsym : ctx.gStar - (q + (hn - h₀)) ≤
        condGapSym F (Jn.map (fun t => (t.1.2 - t.1.1, (t.1.1, t.2)))) :=
      hgn.trans (condGapSign_le_condGapSym F _ _)
    obtain ⟨hU1, hV1, _, he1, hh1, hfix1⟩ :=
      endpoint_step_full ctx Jn (by rw [hU, hV]) hgsym
    let Ωn : FinLaw ((G × γ) × G × G) := (Jn.map (fun t => ((t.1.1, t.2), t.1.2))).condCouple
    let Jn1 : FinLaw ((G × G) × γ) := Ωn.map (fun w => ((w.2.1, w.2.2), w.1.2))
    set hn1 := condH (Jn1.map (fun t => (t.1.2, (t.1.1, t.2))))
    refine ⟨Jn1, by rw [hU1, hV], by rw [hV1, hV], ?_, ?_, ?_⟩
    · calc condMutInfo (Jn1.map (fun t => ((t.1.2 - t.1.1, t.1.1), t.2)))
          ≤ 2 * en := he1
        _ ≤ 2 * ((2 : ℝ) ^ n * e) := by linarith
        _ = (2 : ℝ) ^ (n + 1) * e := by rw [pow_succ]; ring
    · -- hn1 - h₀ = (hn1 - hn) + (hn - h₀) ≥ (D - (q + hn - h₀)/b - 2 en) + (hn - h₀)
      -- = (1 - 1/b)(hn - h₀) + (D - q/b) - 2 en
      -- ≥ (1 - 1/b)(A_n(D - q/b) - Z_n e) + (D - q/b) - 2^{n+1} e
      -- = A_{n+1}(D - q/b) - Z_{n+1} e!
      have hw0 : 0 ≤ 1 - 1 / b := by
        have : 1 / b ≤ 1 := by rw [div_le_one ctx.b_pos]; exact le_of_lt ctx.hb
        linarith
      have hmul := mul_le_mul_of_nonneg_left hhn hw0
      have hstep : (1 - 1 / b) * (hn - h₀) + (ctx.D - q / b) - (2 : ℝ) ^ (n + 1) * e ≤ hn1 - h₀ := by
        have hdiv : (q + (hn - h₀)) / b = q / b + (hn - h₀) / b := add_div _ _ _
        have h2e : 2 * en ≤ (2 : ℝ) ^ (n + 1) * e := by rw [pow_succ]; linarith
        have hrew : (1 - 1 / b) * (hn - h₀) = (hn - h₀) - (hn - h₀) / b := by ring
        linarith
      rw [A_coeff_succ, Z_coeff_succ]
      linarith
    · have hfx := hfix1 eps (q + (hn - h₀)) hgn
      have heq : q + (hn - h₀) + (hn1 - hn) = q + (hn1 - h₀) := by ring
      rwa [heq] at hfx

end EndpointComposition

/-! ## Lemma 4.1: Matrix Projection Estimate -/

section ProjectionEstimate

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Helper: integer linear combination of coordinates of `v : Fin n → G`. -/
def linComb {n : ℕ} (row : Fin n → ℤ) (v : Fin n → G) : G :=
  ∑ i : Fin n, row i • v i

omit [Fintype G] in
lemma linComb_add {n : ℕ} (row : Fin n → ℤ) (u v : Fin n → G) :
    linComb row (fun i => u i + v i) = linComb row u + linComb row v := by
  unfold linComb
  simp_rw [smul_add, Finset.sum_add_distrib]

/-- **Lemma 4.1 (Projection estimate)**:
    Let `(X_i, Y_i)_{i : Fin n}` be independent pairs with column `i` drawn from `(X, Y)` or `(Y, X)`,
    `Q_i = X_i + Y_i`, and let `M : Fin r → Fin n → ℤ` contain an `r × r` identity pivot block on
    `piv : Fin r ↪ Fin n`. Setting `P = M X`, `P' = M Y`, `z = (H(P) + H(P'))/2 - r h`:
    `H(P + P') - (H(P) + H(P'))/2 + I((P, P') : Q | P + P') ≤ r D + z / b`. -/
theorem projection_estimate {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    {n r : ℕ} (assign : Fin n → Bool) (M : Fin r → Fin n → ℤ) (piv : Fin r ↪ Fin n)
    (hpiv : ∀ j k : Fin r, M j (piv k) = if j = k then 1 else 0) :
    let colX : Fin n → FinLaw G := fun i => if assign i then ctx.X else ctx.Y
    let colY : Fin n → FinLaw G := fun i => if assign i then ctx.Y else ctx.X
    let Ω : FinLaw ((Fin n → G) × (Fin n → G)) := (FinLaw.pi colX).prod (FinLaw.pi colY)
    let P : ((Fin n → G) × (Fin n → G)) → (Fin r → G) := fun xy j => linComb (M j) xy.1
    let P' : ((Fin n → G) × (Fin n → G)) → (Fin r → G) := fun xy j => linComb (M j) xy.2
    let Q : ((Fin n → G) × (Fin n → G)) → (Fin n → G) := fun xy i => xy.1 i + xy.2 i
    let z : ℝ := (shannonH (Ω.map P) + shannonH (Ω.map P')) / 2 - (r : ℝ) * ctx.h
    shannonH (Ω.map (fun xy => P xy + P' xy)) -
      (shannonH (Ω.map P) + shannonH (Ω.map P')) / 2 +
      condMutInfo (Ω.map (fun xy => (((P xy, P' xy), Q xy), P xy + P' xy))) ≤
    (r : ℝ) * ctx.D + z / b := by
  classical
  intro colX colY Ω P P' Q z
  -- Enumerate the m = n - r nonpivot indices as `nonpiv : Fin m ↪ Fin n`
  let pivSet : Finset (Fin n) := Finset.univ.image piv
  let nonpivSet : Finset (Fin n) := Finset.univ \ pivSet
  have hpiv_card : pivSet.card = r := by
    rw [Finset.card_image_of_injective _ piv.injective, Finset.card_univ, Fintype.card_fin]
  have hr_le_n : r ≤ n := by
    have := Finset.card_le_univ pivSet
    rwa [hpiv_card, Fintype.card_fin] at this
  have hnonpiv_card : nonpivSet.card = n - r := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hpiv_card]
  set m := n - r
  let eNonpiv : Fin m ≃ nonpivSet :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hnonpiv_card])).symm
  let np : Fin m → Fin n := fun t => (eNonpiv t).1
  have hnp_inj : Function.Injective np := fun t₁ t₂ h => eNonpiv.injective (Subtype.ext h)
  have hnp_not_piv : ∀ (t : Fin m) (j : Fin r), np t ≠ piv j := by
    intro t j heq
    have hmem : np t ∈ nonpivSet := (eNonpiv t).2
    rw [Finset.mem_sdiff] at hmem
    exact hmem.2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)
  have hmem_piv_of_not : ∀ i : Fin n, i ∉ nonpivSet → i ∈ pivSet := fun i h => by
    by_contra hnot; exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩)
  -- Key algebraic fact: for any v : Fin n → G, (M v, (v (np t))_t) determines v completely!
  let recoverVec : (Fin r → G) × (Fin m → G) → (Fin n → G) := fun ps i =>
    if h : i ∈ nonpivSet then ps.2 (eNonpiv.symm ⟨i, h⟩)
    else
      let j : Fin r := (Finset.mem_image.mp (hmem_piv_of_not i h)).choose
      ps.1 j - ∑ t : Fin m, M j (np t) • ps.2 t
  have hrecover : ∀ v : Fin n → G,
      recoverVec (fun j => linComb (M j) v, fun t => v (np t)) = v := by
    intro v
    funext i
    dsimp only [recoverVec]
    split_ifs with h
    · simp only [np]
      exact congrArg (fun x : nonpivSet => v x.1) (eNonpiv.apply_symm_apply ⟨i, h⟩)
    · set j := (Finset.mem_image.mp (hmem_piv_of_not i h)).choose
      have hj : piv j = i := (Finset.mem_image.mp (hmem_piv_of_not i h)).choose_spec.2
      -- Split ∑ k : Fin n, M j k • v k over pivSet and nonpivSet
      unfold linComb
      have hpart : (Finset.univ : Finset (Fin n)) = pivSet ∪ nonpivSet := by
        ext k; simp only [Finset.mem_univ, Finset.mem_union, nonpivSet, Finset.mem_sdiff, true_and,
          true_iff]; exact em _
      have hdisj : Disjoint pivSet nonpivSet := Finset.disjoint_sdiff
      rw [hpart, Finset.sum_union hdisj]
      have hpiv_sum : ∑ k ∈ pivSet, M j k • v k = v i := by
        rw [Finset.sum_image (fun a _ b _ h => piv.injective h)]
        simp_rw [hpiv]
        simp [hj]
      have hnonpiv_sum : ∑ k ∈ nonpivSet, M j k • v k = ∑ t : Fin m, M j (np t) • v (np t) := by
        refine Finset.sum_bij (fun k hk => eNonpiv.symm ⟨k, hk⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ hk₁ k₂ hk₂ heq
          have := eNonpiv.symm.injective heq
          exact congrArg Subtype.val this
        · intro t _
          exact ⟨np t, (eNonpiv t).2, by simp [np]⟩
        · intro k hk
          have : np (eNonpiv.symm ⟨k, hk⟩) = k := by
            simp only [np]; exact congrArg Subtype.val (eNonpiv.apply_symm_apply ⟨k, hk⟩)
          rw [this]
      rw [hpiv_sum, hnonpiv_sum, add_sub_cancel_right]
  -- Independent coordinate laws and entropies
  let PX : FinLaw (Fin n → G) := FinLaw.pi colX
  let PY : FinLaw (Fin n → G) := FinLaw.pi colY
  have hcol_H : ∀ i : Fin n, shannonH (colX i) + shannonH (colY i) = 2 * ctx.h := by
    intro i; dsimp only [colX, colY, ExtremalCtx.h]
    cases assign i <;> simp <;> ring
  have hcol_gap : ∀ i : Fin n, (gapSym F (colX i) + gapSym F (colY i)) / 2 = ctx.gStar := by
    intro i; dsimp only [colX, colY, ExtremalCtx.gStar]
    cases assign i
    · simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [↓reduceIte]
  have hcol_sum : ∀ i : Fin n, shannonH ((colX i).convAdd (colY i)) = ctx.h + ctx.D := by
    intro i; dsimp only [colX, colY, ExtremalCtx.h, ExtremalCtx.D, ruzsaSum]
    cases assign i
    · simp only [Bool.false_eq_true, ↓reduceIte, FinLaw.convAdd_comm ctx.Y ctx.X]; ring
    · simp only [↓reduceIte]; ring
  have hHPX_add_PY : shannonH PX + shannonH PY = 2 * (n : ℝ) * ctx.h := by
    rw [shannonH_pi, shannonH_pi, ← Finset.sum_add_distrib]
    simp_rw [hcol_H, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Prefix revealing on X and Y separately!
  let prefX : (t : ℕ) → t ≤ m → (Fin n → G) → (Fin r → G) × (Fin t → G) :=
    fun t ht x => (fun j => linComb (M j) x, fun s => x (np ⟨s.1, Nat.lt_of_lt_of_le s.2 ht⟩))
  -- For each t : Fin m, let cX t = H(X_{np t}) - H(X_{np t} | P, X_{np < t})
  -- and cY t = H(Y_{np t}) - H(Y_{np t} | P', Y_{np < t})
  let JXt : (t : Fin m) → FinLaw (G × ((Fin r → G) × (Fin t.1 → G))) :=
    fun t => PX.map (fun x => (x (np t), prefX t.1 (Nat.le_of_lt t.2) x))
  let JYt : (t : Fin m) → FinLaw (G × ((Fin r → G) × (Fin t.1 → G))) :=
    fun t => PY.map (fun y => (y (np t), prefX t.1 (Nat.le_of_lt t.2) y))
  -- Chain rule for revealing nonpivot coordinates of X after P:
  have hchain_X : ∀ (Z : FinLaw (Fin n → G)),
      shannonH Z = shannonH (Z.map (fun v j => linComb (M j) v)) +
        ∑ t : Fin m, condH (Z.map (fun v => (v (np t), prefX t.1 (Nat.le_of_lt t.2) v))) := by
    intro Z
    suffices h : ∀ (k : ℕ) (hk : k ≤ m),
        shannonH (Z.map (prefX k hk)) = shannonH (Z.map (fun v j => linComb (M j) v)) +
          ∑ t : Fin k, condH (Z.map (fun v =>
            (v (np ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩),
             prefX t.1 (Nat.le_of_lt (Nat.lt_of_lt_of_le t.2 hk)) v))) by
      have hm_eq := h m (le_refl m)
      have hbij : shannonH (Z.map (prefX m (le_refl m))) = shannonH Z :=
        shannonH_map_eq_self_of_bij Z (prefX m (le_refl m)) recoverVec hrecover
      rwa [hbij] at hm_eq
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact shannonH_map_eq_of_bij Z _ _ Prod.fst (fun f => (f, Fin.elim0))
        (fun _ => rfl) (fun v => Prod.ext rfl (funext (fun s => Fin.elim0 s)))
    | succ k ih =>
      intro hk
      have hk' : k ≤ m := Nat.le_of_succ_le hk
      let Jk := Z.map (fun v => (v (np ⟨k, hk⟩), prefX k hk' v))
      have hbij : shannonH (Z.map (prefX (k + 1) hk)) = shannonH Jk := by
        let e : (Fin r → G) × (Fin (k + 1) → G) ≃ G × ((Fin r → G) × (Fin k → G)) :=
          (Equiv.prodCongr (Equiv.refl _) (prefixSuccEquiv k)).trans
            { toFun := fun p => (p.2.1, (p.1, p.2.2))
              invFun := fun q => (q.2.1, (q.1, q.2.2))
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [← shannonH_map_equiv (Z.map (prefX (k + 1) hk)) e, FinLaw.map_comp]
        congr 1
      have hsnd : Jk.snd = Z.map (prefX k hk') := by
        unfold Jk FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hbij, chain_rule Jk, hsnd, ih hk', Fin.sum_univ_castSucc]
      change shannonH (Z.map (fun v j => linComb (M j) v)) +
            (∑ t : Fin k, condH (Z.map (fun v =>
              (v (np ⟨t.1, Nat.lt_of_lt_of_le t.2 hk'⟩),
               prefX t.1 (Nat.le_of_lt (Nat.lt_of_lt_of_le t.2 hk')) v)))) + condH Jk =
          shannonH (Z.map (fun v j => linComb (M j) v)) +
            ((∑ t : Fin k, condH (Z.map (fun v =>
              (v (np ⟨t.1, Nat.lt_of_lt_of_le t.2 hk'⟩),
               prefX t.1 (Nat.le_of_lt (Nat.lt_of_lt_of_le t.2 hk')) v)))) + condH Jk)
      exact add_assoc _ _ _
  -- Coordinate marginal of FinLaw.pi is colX i / colY i
  have hpi_coord : ∀ (col : Fin n → FinLaw G) (i : Fin n),
      (FinLaw.pi col).map (fun v => v i) = col i := by
    intro col i
    ext x
    rw [FinLaw.map_p]
    change ∑ v ∈ Finset.univ.filter (fun v : Fin n → G => v i = x), ∏ k : Fin n, (col k).p (v k) =
      (col i).p x
    let rest : Finset (Fin n) := Finset.univ.erase i
    let extend : (rest → G) → (Fin n → G) := fun u k =>
      if h : k = i then x else u ⟨k, Finset.mem_erase.mpr ⟨h, Finset.mem_univ k⟩⟩
    have hfilt : Finset.univ.filter (fun v : Fin n → G => v i = x) =
        (Finset.univ : Finset (rest → G)).image extend := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hvi
        refine ⟨fun k => v k.1, ?_⟩
        funext k; dsimp only [extend]; split_ifs with h
        · subst h; exact hvi.symm
        · rfl
      · rintro ⟨u, rfl⟩; simp [extend]
    have hinj : Function.Injective extend := by
      intro u₁ u₂ heq
      funext ⟨k, hk⟩
      have hne : k ≠ i := (Finset.mem_erase.mp hk).1
      have hval := congrFun heq k
      simpa [extend, hne] using hval
    rw [hfilt, Finset.sum_image (fun a _ b _ h => hinj h)]
    have hprod : ∀ u : rest → G,
        ∏ k : Fin n, (col k).p (extend u k) = (col i).p x * ∏ k : rest, (col k.1).p (u k) := by
      intro u
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi : extend u i = x := by simp [extend]
      rw [hi]
      congr 1
      rw [← Finset.prod_attach rest]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      have hne : k.1 ≠ i := (Finset.mem_erase.mp k.2).1
      simp [extend, hne]
    simp_rw [hprod, ← Finset.mul_sum]
    have hsum1 : ∑ u : rest → G, ∏ k : rest, (col k.1).p (u k) = 1 := by
      rw [← Fintype.prod_sum (fun k : rest => fun y : G => (col k.1).p y)]
      exact Finset.prod_eq_one (fun k _ => (col k.1).sum_eq_one)
    rw [hsum1, mul_one]
  -- Mutual information costs cX t = I(X_{np t} : prefX t), cY t = I(Y_{np t} : prefY t)
  -- Sum of (cX t + cY t)/2 = z!
  have hsum_costs : ∑ t : Fin m, (mutInfo (JXt t) + mutInfo (JYt t)) / 2 = z := by
    have hXfst : ∀ t : Fin m, (JXt t).fst = colX (np t) := fun t => by
      unfold JXt FinLaw.fst; rw [FinLaw.map_comp]; exact hpi_coord colX (np t)
    have hYfst : ∀ t : Fin m, (JYt t).fst = colY (np t) := fun t => by
      unfold JYt FinLaw.fst; rw [FinLaw.map_comp]; exact hpi_coord colY (np t)
    have hI_X : ∀ t : Fin m, mutInfo (JXt t) = shannonH (colX (np t)) - condH (JXt t) := fun t => by
      unfold mutInfo; rw [condH_eq_sub, hXfst t]; ring
    have hI_Y : ∀ t : Fin m, mutInfo (JYt t) = shannonH (colY (np t)) - condH (JYt t) := fun t => by
      unfold mutInfo; rw [condH_eq_sub, hYfst t]; ring
    simp_rw [hI_X, hI_Y]
    have hrew : ∑ t : Fin m, (shannonH (colX (np t)) - condH (JXt t) +
          (shannonH (colY (np t)) - condH (JYt t))) / 2 =
        ((∑ t : Fin m, (shannonH (colX (np t)) + shannonH (colY (np t)))) -
         (∑ t : Fin m, condH (JXt t) + ∑ t : Fin m, condH (JYt t))) / 2 := by
      rw [← Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl (fun t _ => by ring)
    rw [hrew]
    have hsum_col : ∑ t : Fin m, (shannonH (colX (np t)) + shannonH (colY (np t))) =
        2 * (m : ℝ) * ctx.h := by
      simp_rw [hcol_H, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hPX_map : PX.map (fun v j => linComb (M j) v) = Ω.map P := by
      unfold Ω P; rw [← FinLaw.prod_fst PX PY]; unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
    have hPY_map : PY.map (fun v j => linComb (M j) v) = Ω.map P' := by
      unfold Ω P'; rw [← FinLaw.prod_snd PX PY]; unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    have hchX := hchain_X PX
    have hchY := hchain_X PY
    rw [hPX_map] at hchX
    rw [hPY_map] at hchY
    have hm_cast : (m : ℝ) = (n : ℝ) - (r : ℝ) := by
      dsimp only [m]; exact Nat.cast_sub hr_le_n
    rw [hsum_col, hm_cast]
    dsimp only [z]
    linarith
  -- For each nonpivot t : Fin m, apply trial_indep_cond_pair_sum to (JXt t, JYt t)!
  -- Because X and Y are independent, given C_t = (prefX t X, prefX t Y), X_{np t} and Y_{np t}
  -- are conditionally independent!
  have hQ_step : ∀ t : Fin m,
      ctx.h + ctx.D - (mutInfo (JXt t) + mutInfo (JYt t)) / 2 -
        (mutInfo (JXt t) + mutInfo (JYt t)) / (2 * b) ≤
      condH (Ω.map (fun xy => (Q xy (np t), (prefX t.1 (Nat.le_of_lt t.2) xy.1,
                                            prefX t.1 (Nat.le_of_lt t.2) xy.2)))) := by
    intro t
    have hXfst : (JXt t).fst = colX (np t) := by
      unfold JXt FinLaw.fst; rw [FinLaw.map_comp]; exact hpi_coord colX (np t)
    have hYfst : (JYt t).fst = colY (np t) := by
      unfold JYt FinLaw.fst; rw [FinLaw.map_comp]; exact hpi_coord colY (np t)
    have hgX : gapSym F (colX (np t)) - mutInfo (JXt t) ≤ condGapSym F (JXt t) := by
      rw [← hXfst]; exact condGapSym_ge_gapSym_sub_mutInfo F (JXt t)
    have hgY : gapSym F (colY (np t)) - mutInfo (JYt t) ≤ condGapSym F (JYt t) := by
      rw [← hYfst]; exact condGapSym_ge_gapSym_sub_mutInfo F (JYt t)
    -- Average trial_pair over independent conditionings (c₁, c₂) of JXt t and JYt t!
    let γt := (Fin r → G) × (Fin t.1 → G)
    have hsum_trial :
        ctx.D - (mutInfo (JXt t) + mutInfo (JYt t)) / (2 * b) ≤
        ∑ c₁ : γt, ∑ c₂ : γt,
          (JXt t).snd.p c₁ * (JYt t).snd.p c₂ * ruzsaSum ((JXt t).condSnd c₁) ((JYt t).condSnd c₂) := by
      have hpt : ∑ c₁ : γt, ∑ c₂ : γt, (JXt t).snd.p c₁ * (JYt t).snd.p c₂ *
            (ctx.D - (ctx.gStar - (gapSym F ((JXt t).condSnd c₁) + gapSym F ((JYt t).condSnd c₂)) / 2) / b) ≤
          ∑ c₁ : γt, ∑ c₂ : γt, (JXt t).snd.p c₁ * (JYt t).snd.p c₂ *
            ruzsaSum ((JXt t).condSnd c₁) ((JYt t).condSnd c₂) :=
        Finset.sum_le_sum (fun c₁ _ => Finset.sum_le_sum (fun c₂ _ =>
          mul_le_mul_of_nonneg_left (ctx.trial_pair ((JXt t).condSnd c₁) ((JYt t).condSnd c₂))
            (mul_nonneg ((JXt t).snd.nonneg c₁) ((JYt t).snd.nonneg c₂))))
      have hlhs : ∑ c₁ : γt, ∑ c₂ : γt, (JXt t).snd.p c₁ * (JYt t).snd.p c₂ *
            (ctx.D - (ctx.gStar - (gapSym F ((JXt t).condSnd c₁) + gapSym F ((JYt t).condSnd c₂)) / 2) / b) =
          ctx.D - (ctx.gStar - (condGapSym F (JXt t) + condGapSym F (JYt t)) / 2) / b := by
        have hsplit : ∀ c₁ c₂ : γt,
            (JXt t).snd.p c₁ * (JYt t).snd.p c₂ *
              (ctx.D - (ctx.gStar - (gapSym F ((JXt t).condSnd c₁) + gapSym F ((JYt t).condSnd c₂)) / 2) / b) =
            (JXt t).snd.p c₁ * ((JYt t).snd.p c₂ * (ctx.D - ctx.gStar / b)) +
            (1 / (2 * b)) * ((JYt t).snd.p c₂ * ((JXt t).snd.p c₁ * gapSym F ((JXt t).condSnd c₁))) +
            (1 / (2 * b)) * ((JXt t).snd.p c₁ * ((JYt t).snd.p c₂ * gapSym F ((JYt t).condSnd c₂))) := by
          intro _ _; ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 : ∑ c₁ : γt, (JXt t).snd.p c₁ * ∑ c₂ : γt, (JYt t).snd.p c₂ * (ctx.D - ctx.gStar / b) =
            ctx.D - ctx.gStar / b := by
          have hin : ∀ c₁ : γt, (JXt t).snd.p c₁ * ∑ c₂ : γt, (JYt t).snd.p c₂ * (ctx.D - ctx.gStar / b) =
              (JXt t).snd.p c₁ * (ctx.D - ctx.gStar / b) := fun c₁ => by
            rw [← Finset.sum_mul, (JYt t).snd.sum_eq_one, one_mul]
          simp_rw [hin]
          rw [← Finset.sum_mul, (JXt t).snd.sum_eq_one, one_mul]
        have h2 : ∑ c₁ : γt, ∑ c₂ : γt, (JYt t).snd.p c₂ * ((JXt t).snd.p c₁ * gapSym F ((JXt t).condSnd c₁)) =
            condGapSym F (JXt t) := by
          have hin : ∀ c₁ : γt, ∑ c₂ : γt, (JYt t).snd.p c₂ * ((JXt t).snd.p c₁ * gapSym F ((JXt t).condSnd c₁)) =
              (JXt t).snd.p c₁ * gapSym F ((JXt t).condSnd c₁) := fun c₁ => by
            rw [← Finset.sum_mul, (JYt t).snd.sum_eq_one, one_mul]
          simp_rw [hin]; rfl
        have h3 : ∑ c₁ : γt, (JXt t).snd.p c₁ * ∑ c₂ : γt, (JYt t).snd.p c₂ * gapSym F ((JYt t).condSnd c₂) =
            condGapSym F (JYt t) := by
          rw [← Finset.sum_mul, (JXt t).snd.sum_eq_one, one_mul]; rfl
        rw [h1, h2, h3]; ring
      rw [hlhs] at hpt
      have hg_avg : ctx.gStar - (mutInfo (JXt t) + mutInfo (JYt t)) / 2 ≤
          (condGapSym F (JXt t) + condGapSym F (JYt t)) / 2 := by
        have hcol := hcol_gap (np t)
        linarith
      have hdiv : (ctx.gStar - (condGapSym F (JXt t) + condGapSym F (JYt t)) / 2) / b ≤
          (mutInfo (JXt t) + mutInfo (JYt t)) / (2 * b) := by
        have h1 : ctx.gStar - (condGapSym F (JXt t) + condGapSym F (JYt t)) / 2 ≤
            (mutInfo (JXt t) + mutInfo (JYt t)) / 2 := by linarith
        have := div_le_div_of_nonneg_right h1 (le_of_lt ctx.b_pos)
        linarith [show (mutInfo (JXt t) + mutInfo (JYt t)) / 2 / b =
          (mutInfo (JXt t) + mutInfo (JYt t)) / (2 * b) by ring]
      linarith
    -- Identify the conditional sum law with ((JXt t).condSnd c₁).convAdd ((JYt t).condSnd c₂)!
    let Qt : FinLaw (G × (γt × γt)) :=
      Ω.map (fun xy => (Q xy (np t), (prefX t.1 (Nat.le_of_lt t.2) xy.1,
                                      prefX t.1 (Nat.le_of_lt t.2) xy.2)))
    have hQt_snd : Qt.snd = (JXt t).snd.prod (JYt t).snd := by
      unfold Qt FinLaw.snd Ω
      rw [FinLaw.map_comp]
      have h := FinLaw.map_prod_map PX PY (prefX t.1 (Nat.le_of_lt t.2)) (prefX t.1 (Nat.le_of_lt t.2))
      have hx : PX.map (prefX t.1 (Nat.le_of_lt t.2)) = (JXt t).snd := by
        unfold JXt FinLaw.snd; rw [FinLaw.map_comp]; rfl
      have hy : PY.map (prefX t.1 (Nat.le_of_lt t.2)) = (JYt t).snd := by
        unfold JYt FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hx, hy] at h; exact h
    have hQt_cond : ∀ c₁ c₂ : γt, 0 < (JXt t).snd.p c₁ → 0 < (JYt t).snd.p c₂ →
        Qt.condSnd (c₁, c₂) = ((JXt t).condSnd c₁).convAdd ((JYt t).condSnd c₂) := by
      intro c₁ c₂ hc₁ hc₂
      have hpos : 0 < Qt.snd.p (c₁, c₂) := by rw [hQt_snd]; exact mul_pos hc₁ hc₂
      ext qval
      rw [Qt.condSnd_p_of_pos hpos, hQt_snd, FinLaw.convAdd_p]
      change Qt.p (qval, (c₁, c₂)) / ((JXt t).snd.p c₁ * (JYt t).snd.p c₂) = _
      have hQtp : Qt.p (qval, (c₁, c₂)) =
          ∑ y : G, (JXt t).p (qval - y, c₁) * (JYt t).p (y, c₂) := by
        -- Qt is image of (JXt t).prod (JYt t) under ((a, c₁), (b, c₂)) ↦ (a + b, (c₁, c₂))!
        have hmap : Qt = ((JXt t).prod (JYt t)).map (fun p => (p.1.1 + p.2.1, (p.1.2, p.2.2))) := by
          unfold Qt JXt JYt Ω
          rw [← FinLaw.map_prod_map, FinLaw.map_comp]; rfl
        rw [hmap, FinLaw.map_p]
        have hfilt : Finset.univ.filter (fun p : (G × γt) × (G × γt) =>
              (p.1.1 + p.2.1, (p.1.2, p.2.2)) = (qval, (c₁, c₂))) =
            Finset.univ.image (fun y : G => ((qval - y, c₁), (y, c₂))) := by
          ext ⟨⟨a, d₁⟩, ⟨b, d₂⟩⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_image]
          constructor
          · rintro ⟨hab, rfl, rfl⟩
            exact ⟨b, ⟨by rw [← hab]; abel, rfl⟩, rfl, rfl⟩
          · rintro ⟨y, ⟨rfl, rfl⟩, rfl, rfl⟩
            exact ⟨sub_add_cancel qval y, rfl, rfl⟩
        rw [hfilt, Finset.sum_image (fun y₁ _ y₂ _ h => by
          simp only [Prod.mk.injEq] at h; exact h.2.1)]
        rfl
      rw [hQtp, Finset.sum_div]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [(JXt t).condSnd_p_of_pos hc₁, (JYt t).condSnd_p_of_pos hc₂]
      ring
    have hsum_ruzsa : ∑ c₁ : γt, ∑ c₂ : γt,
          (JXt t).snd.p c₁ * (JYt t).snd.p c₂ * ruzsaSum ((JXt t).condSnd c₁) ((JYt t).condSnd c₂) =
        condH Qt - (condH (JXt t) + condH (JYt t)) / 2 := by
      unfold ruzsaSum
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ c₁ : γt, ∑ c₂ : γt,
            (JXt t).snd.p c₁ * (JYt t).snd.p c₂ *
              shannonH (((JXt t).condSnd c₁).convAdd ((JYt t).condSnd c₂)) = condH Qt := by
        unfold condH
        rw [hQt_snd]
        rw [show ∑ p : γt × γt, ((JXt t).snd.prod (JYt t).snd).p p * shannonH (Qt.condSnd p) =
            ∑ c₁ : γt, ∑ c₂ : γt, ((JXt t).snd.prod (JYt t).snd).p (c₁, c₂) * shannonH (Qt.condSnd (c₁, c₂))
            from Fintype.sum_prod_type _]
        refine Finset.sum_congr rfl (fun c₁ _ => Finset.sum_congr rfl (fun c₂ _ => ?_))
        change (JXt t).snd.p c₁ * (JYt t).snd.p c₂ * _ = (JXt t).snd.p c₁ * (JYt t).snd.p c₂ * _
        rcases eq_or_lt_of_le ((JXt t).snd.nonneg c₁) with h10 | h1pos
        · simp [← h10]
        · rcases eq_or_lt_of_le ((JYt t).snd.nonneg c₂) with h20 | h2pos
          · simp [← h20]
          · rw [hQt_cond c₁ c₂ h1pos h2pos]
      have h2 : ∑ c₁ : γt, ∑ c₂ : γt,
            (JXt t).snd.p c₁ * (JYt t).snd.p c₂ *
              ((shannonH ((JXt t).condSnd c₁) + shannonH ((JYt t).condSnd c₂)) / 2) =
          (condH (JXt t) + condH (JYt t)) / 2 := by
        have hsp : ∀ c₁ c₂ : γt,
            (JXt t).snd.p c₁ * (JYt t).snd.p c₂ *
              ((shannonH ((JXt t).condSnd c₁) + shannonH ((JYt t).condSnd c₂)) / 2) =
            (1 / 2) * ((JYt t).snd.p c₂ * ((JXt t).snd.p c₁ * shannonH ((JXt t).condSnd c₁))) +
            (1 / 2) * ((JXt t).snd.p c₁ * ((JYt t).snd.p c₂ * shannonH ((JYt t).condSnd c₂))) := by
          intro _ _; ring
        simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
        have ha : ∑ c₁ : γt, ∑ c₂ : γt,
              (JYt t).snd.p c₂ * ((JXt t).snd.p c₁ * shannonH ((JXt t).condSnd c₁)) =
            condH (JXt t) := by
          have hin : ∀ c₁ : γt, ∑ c₂ : γt,
              (JYt t).snd.p c₂ * ((JXt t).snd.p c₁ * shannonH ((JXt t).condSnd c₁)) =
              (JXt t).snd.p c₁ * shannonH ((JXt t).condSnd c₁) := fun c₁ => by
            rw [← Finset.sum_mul, (JYt t).snd.sum_eq_one, one_mul]
          simp_rw [hin]; rfl
        have hb' : ∑ c₁ : γt, (JXt t).snd.p c₁ * ∑ c₂ : γt,
              (JYt t).snd.p c₂ * shannonH ((JYt t).condSnd c₂) =
            condH (JYt t) := by
          rw [← Finset.sum_mul, (JXt t).snd.sum_eq_one, one_mul]; rfl
        rw [ha, hb']; ring
      rw [h1, h2]
    have hcond_sum : (condH (JXt t) + condH (JYt t)) / 2 =
        ctx.h - (mutInfo (JXt t) + mutInfo (JYt t)) / 2 := by
      have hI_X : mutInfo (JXt t) = shannonH (colX (np t)) - condH (JXt t) := by
        unfold mutInfo; rw [condH_eq_sub, hXfst]; ring
      have hI_Y : mutInfo (JYt t) = shannonH (colY (np t)) - condH (JYt t) := by
        unfold mutInfo; rw [condH_eq_sub, hYfst]; ring
      have hcol := hcol_H (np t)
      linarith
    linarith
  -- Upper bound ∑_t H(Q_{np t} | prefX t X, prefX t Y) ≤ H(Q | P, P')!
  have hQ_upper :
      ∑ t : Fin m, condH (Ω.map (fun xy => (Q xy (np t), (prefX t.1 (Nat.le_of_lt t.2) xy.1,
                                                           prefX t.1 (Nat.le_of_lt t.2) xy.2)))) ≤
      condH (Ω.map (fun xy => (Q xy, (P xy, P' xy)))) := by
    -- Each term is ≤ H(Q_{np t} | (P, P'), (Q_{np s})_{s<t}) because (prefX t X, prefX t Y)
    -- determines ((P, P'), (Q_{np s})_{s<t})!
    have hstep_le : ∀ t : Fin m,
        condH (Ω.map (fun xy => (Q xy (np t), (prefX t.1 (Nat.le_of_lt t.2) xy.1,
                                               prefX t.1 (Nat.le_of_lt t.2) xy.2)))) ≤
        condH (Ω.map (fun xy => (Q xy (np t),
          ((P xy, P' xy), fun s : Fin t.1 => Q xy (np ⟨s.1, Nat.lt_trans s.2 t.2⟩))))) := by
      intro t
      let f : (((Fin r → G) × (Fin t.1 → G)) × ((Fin r → G) × (Fin t.1 → G))) →
          ((Fin r → G) × (Fin r → G)) × (Fin t.1 → G) :=
        fun p => ((p.1.1, p.2.1), fun s => p.1.2 s + p.2.2 s)
      have hmore := condH_pair_le Ω
        (fun xy => Q xy (np t))
        (fun xy => (prefX t.1 (Nat.le_of_lt t.2) xy.1, prefX t.1 (Nat.le_of_lt t.2) xy.2))
        (fun xy => ((P xy, P' xy), fun s : Fin t.1 => Q xy (np ⟨s.1, Nat.lt_trans s.2 t.2⟩)))
      have hbij : condH (Ω.map (fun xy => (Q xy (np t),
            ((prefX t.1 (Nat.le_of_lt t.2) xy.1, prefX t.1 (Nat.le_of_lt t.2) xy.2),
             ((P xy, P' xy), fun s : Fin t.1 => Q xy (np ⟨s.1, Nat.lt_trans s.2 t.2⟩)))))) =
          condH (Ω.map (fun xy => (Q xy (np t),
            (prefX t.1 (Nat.le_of_lt t.2) xy.1, prefX t.1 (Nat.le_of_lt t.2) xy.2)))) := by
        rw [condH_eq_sub, condH_eq_sub]
        have h1 : shannonH (Ω.map (fun xy => (Q xy (np t),
              ((prefX t.1 (Nat.le_of_lt t.2) xy.1, prefX t.1 (Nat.le_of_lt t.2) xy.2),
               ((P xy, P' xy), fun s : Fin t.1 => Q xy (np ⟨s.1, Nat.lt_trans s.2 t.2⟩)))))) =
            shannonH (Ω.map (fun xy => (Q xy (np t),
              (prefX t.1 (Nat.le_of_lt t.2) xy.1, prefX t.1 (Nat.le_of_lt t.2) xy.2)))) :=
          shannonH_map_eq_of_bij Ω _ _
            (fun a => (a.1, a.2.1)) (fun b => (b.1, (b.2, f b.2)))
            (fun _ => rfl) (fun _ => rfl)
        have h2 : shannonH ((Ω.map (fun xy => (Q xy (np t),
              ((prefX t.1 (Nat.le_of_lt t.2) xy.1, prefX t.1 (Nat.le_of_lt t.2) xy.2),
               ((P xy, P' xy), fun s : Fin t.1 => Q xy (np ⟨s.1, Nat.lt_trans s.2 t.2⟩)))))).snd) =
            shannonH ((Ω.map (fun xy => (Q xy (np t),
              (prefX t.1 (Nat.le_of_lt t.2) xy.1, prefX t.1 (Nat.le_of_lt t.2) xy.2)))).snd) := by
          unfold FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]
          exact shannonH_map_eq_of_bij Ω _ _
            Prod.fst (fun b => (b, f b)) (fun _ => rfl) (fun _ => rfl)
        rw [h1, h2]
      linarith
    -- Chain rule on (Q_{np 0}, ..., Q_{np (m-1)}) conditioned on (P, P')!
    have hchain_Q : ∑ t : Fin m, condH (Ω.map (fun xy => (Q xy (np t),
          ((P xy, P' xy), fun s : Fin t.1 => Q xy (np ⟨s.1, Nat.lt_trans s.2 t.2⟩))))) =
        condH (Ω.map (fun xy => (Q xy, (P xy, P' xy)))) := by
      suffices h : ∀ (k : ℕ) (hk : k ≤ m),
          shannonH (Ω.map (fun xy => ((P xy, P' xy), fun s : Fin k =>
              Q xy (np ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩)))) -
            shannonH (Ω.map (fun xy => (P xy, P' xy))) =
          ∑ t : Fin k, condH (Ω.map (fun xy => (Q xy (np ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩),
            ((P xy, P' xy), fun s : Fin t.1 =>
              Q xy (np ⟨s.1, Nat.lt_trans s.2 (Nat.lt_of_lt_of_le t.2 hk)⟩))))) by
        have hm_eq := h m (le_refl m)
        rw [condH_eq_sub]
        have hsnd : (Ω.map (fun xy => (Q xy, (P xy, P' xy)))).snd = Ω.map (fun xy => (P xy, P' xy)) := by
          unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
        rw [hsnd]
        have hlhs : ∑ t : Fin m, condH (Ω.map (fun xy => (Q xy (np t),
              ((P xy, P' xy), fun s : Fin t.1 => Q xy (np ⟨s.1, Nat.lt_trans s.2 t.2⟩))))) =
            shannonH (Ω.map (fun xy => ((P xy, P' xy), fun s : Fin m => Q xy (np s)))) -
              shannonH (Ω.map (fun xy => (P xy, P' xy))) := hm_eq.symm
        rw [hlhs]
        congr 1
        refine shannonH_map_eq_of_bij Ω _ _
          (fun a => (recoverVec (a.1.1 + a.1.2, a.2), a.1))
          (fun b => (b.2, fun s => b.1 (np s)))
          (fun xy => by
            refine Prod.ext ?_ rfl
            have hlin : (fun j => linComb (M j) (Q xy)) = P xy + P' xy := by
              funext j; exact linComb_add (M j) xy.1 xy.2
            rw [← hlin]; exact hrecover (Q xy))
          (fun _ => rfl)
      intro k
      induction k with
      | zero =>
        intro hk
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        have hbij : shannonH (Ω.map (fun xy => ((P xy, P' xy), fun s : Fin 0 =>
              Q xy (np ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩)))) =
            shannonH (Ω.map (fun xy => (P xy, P' xy))) :=
          shannonH_map_eq_of_bij Ω _ _ Prod.fst (fun a => (a, Fin.elim0))
            (fun _ => rfl) (fun _ => Prod.ext rfl (funext (fun s => Fin.elim0 s)))
        rw [hbij, sub_self]
      | succ k ih =>
        intro hk
        have hk' : k ≤ m := Nat.le_of_succ_le hk
        let Jk := Ω.map (fun xy => (Q xy (np ⟨k, hk⟩),
          ((P xy, P' xy), fun s : Fin k => Q xy (np ⟨s.1, Nat.lt_of_lt_of_le s.2 hk'⟩))))
        have hbij : shannonH (Ω.map (fun xy => ((P xy, P' xy), fun s : Fin (k + 1) =>
              Q xy (np ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩)))) = shannonH Jk := by
          let e : ((Fin r → G) × (Fin r → G)) × (Fin (k + 1) → G) ≃
              G × (((Fin r → G) × (Fin r → G)) × (Fin k → G)) :=
            (Equiv.prodCongr (Equiv.refl _) (prefixSuccEquiv k)).trans
              { toFun := fun p => (p.2.1, (p.1, p.2.2))
                invFun := fun q => (q.2.1, (q.1, q.2.2))
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [← shannonH_map_equiv _ e, FinLaw.map_comp]; congr 1
        have hsnd : Jk.snd = Ω.map (fun xy => ((P xy, P' xy), fun s : Fin k =>
            Q xy (np ⟨s.1, Nat.lt_of_lt_of_le s.2 hk'⟩))) := by
          unfold Jk FinLaw.snd; rw [FinLaw.map_comp]; rfl
        rw [hbij, chain_rule Jk, hsnd, Fin.sum_univ_castSucc]
        change (shannonH (Ω.map (fun xy => ((P xy, P' xy), fun s : Fin k =>
              Q xy (np ⟨s.1, Nat.lt_of_lt_of_le s.2 hk'⟩)))) + condH Jk) -
            shannonH (Ω.map (fun xy => (P xy, P' xy))) =
          (∑ t : Fin k, condH (Ω.map (fun xy => (Q xy (np ⟨t.1, Nat.lt_of_lt_of_le t.2 hk'⟩),
            ((P xy, P' xy), fun s : Fin t.1 =>
              Q xy (np ⟨s.1, Nat.lt_trans s.2 (Nat.lt_of_lt_of_le t.2 hk')⟩)))))) + condH Jk
        rw [← ih hk']
        ring
    exact (Finset.sum_le_sum (fun t _ => hstep_le t)).trans (le_of_eq hchain_Q)
  -- Express H(Q | P, P') = n(h + D) - H(P + P') - I((P, P') : Q | P + P')!
  have hQ_entropy : shannonH (Ω.map Q) = (n : ℝ) * (ctx.h + ctx.D) := by
    have hQlaw : Ω.map Q = FinLaw.pi (fun i : Fin n => (colX i).convAdd (colY i)) := by
      ext qvec
      unfold Ω Q
      rw [FinLaw.map_p]
      change ∑ xy ∈ Finset.univ.filter (fun xy : (Fin n → G) × (Fin n → G) =>
            (fun i => xy.1 i + xy.2 i) = qvec),
          ((∏ i : Fin n, (colX i).p (xy.1 i)) * (∏ i : Fin n, (colY i).p (xy.2 i))) =
        ∏ i : Fin n, ((colX i).convAdd (colY i)).p (qvec i)
      have hfilt : Finset.univ.filter (fun xy : (Fin n → G) × (Fin n → G) =>
            (fun i => xy.1 i + xy.2 i) = qvec) =
          Finset.univ.image (fun y : Fin n → G => (fun i => qvec i - y i, y)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h; refine ⟨y, Prod.ext (funext fun i => ?_) rfl⟩
          have hi := congrFun h i
          change qvec i - y i = x i
          rw [← hi]; abel
        · rintro ⟨y', h⟩
          have hx := congrArg Prod.fst h
          have hy := congrArg Prod.snd h
          subst hy; subst hx
          funext i; exact sub_add_cancel (qvec i) (y' i)
      rw [hfilt, Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
      simp_rw [← Finset.prod_mul_distrib, FinLaw.convAdd_p]
      exact (Fintype.prod_sum (fun i : Fin n => fun y : G =>
        (colX i).p (qvec i - y) * (colY i).p y)).symm
    rw [hQlaw, shannonH_pi]
    simp_rw [hcol_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hQ_cond_id : condH (Ω.map (fun xy => (Q xy, (P xy, P' xy)))) =
      (n : ℝ) * (ctx.h + ctx.D) - shannonH (Ω.map (fun xy => P xy + P' xy)) -
      condMutInfo (Ω.map (fun xy => (((P xy, P' xy), Q xy), P xy + P' xy))) := by
    rw [condH_eq_sub]
    unfold condMutInfo
    have h1 : shannonH ((Ω.map (fun xy => (((P xy, P' xy), Q xy), P xy + P' xy))).map
          (fun t => (t.1.1, t.2))) =
        shannonH (Ω.map (fun xy => (P xy, P' xy))) := by
      rw [FinLaw.map_comp]
      exact shannonH_map_eq_of_bij Ω _ _ Prod.fst (fun a => (a, a.1 + a.2))
        (fun _ => rfl) (fun _ => rfl)
    have h2 : shannonH ((Ω.map (fun xy => (((P xy, P' xy), Q xy), P xy + P' xy))).map
          (fun t => (t.1.2, t.2))) = shannonH (Ω.map Q) := by
      rw [FinLaw.map_comp]
      exact shannonH_map_eq_of_bij Ω _ _ Prod.fst
        (fun q => (q, fun j => linComb (M j) q))
        (fun _ => rfl) (fun xy => Prod.ext rfl (funext (fun j => linComb_add (M j) xy.1 xy.2)))
    have h3 : (Ω.map (fun xy => (((P xy, P' xy), Q xy), P xy + P' xy))).map Prod.snd =
        Ω.map (fun xy => P xy + P' xy) := by
      rw [FinLaw.map_comp]; rfl
    have h4 : shannonH (Ω.map (fun xy => (((P xy, P' xy), Q xy), P xy + P' xy))) =
        shannonH (Ω.map (fun xy => (Q xy, (P xy, P' xy)))) :=
      shannonH_map_eq_of_bij Ω _ _
        (fun a => (a.1.2, a.1.1)) (fun b => ((b.2, b.1), b.2.1 + b.2.2))
        (fun _ => rfl) (fun _ => rfl)
    have hsnd : (Ω.map (fun xy => (Q xy, (P xy, P' xy)))).snd = Ω.map (fun xy => (P xy, P' xy)) := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [h1, h2, h3, h4, hsnd, hQ_entropy]
    ring
  -- Sum hQ_step over all m = n - r nonpivot columns and combine!
  have hsum_low : ∑ t : Fin m, (ctx.h + ctx.D - (mutInfo (JXt t) + mutInfo (JYt t)) / 2 -
        (mutInfo (JXt t) + mutInfo (JYt t)) / (2 * b)) ≤
      ∑ t : Fin m, condH (Ω.map (fun xy => (Q xy (np t), (prefX t.1 (Nat.le_of_lt t.2) xy.1,
                                                           prefX t.1 (Nat.le_of_lt t.2) xy.2)))) :=
    Finset.sum_le_sum (fun t _ => hQ_step t)
  have hlhs_sum : ∑ t : Fin m, (ctx.h + ctx.D - (mutInfo (JXt t) + mutInfo (JYt t)) / 2 -
        (mutInfo (JXt t) + mutInfo (JYt t)) / (2 * b)) =
      (m : ℝ) * (ctx.h + ctx.D) - z - z / b := by
    have hsp : ∀ t : Fin m,
        ctx.h + ctx.D - (mutInfo (JXt t) + mutInfo (JYt t)) / 2 -
          (mutInfo (JXt t) + mutInfo (JYt t)) / (2 * b) =
        (ctx.h + ctx.D) - ((mutInfo (JXt t) + mutInfo (JYt t)) / 2) -
          (1 / b) * ((mutInfo (JXt t) + mutInfo (JYt t)) / 2) := by
      intro _; ring
    simp_rw [hsp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_costs]
    ring
  have hm_cast : (m : ℝ) = (n : ℝ) - (r : ℝ) := by
    dsimp only [m]; exact Nat.cast_sub hr_le_n
  rw [hlhs_sum, hm_cast] at hsum_low
  have hcomb := hsum_low.trans hQ_upper
  rw [hQ_cond_id] at hcomb
  dsimp only [z] at hcomb ⊢
  linarith

end ProjectionEstimate

end PFRShear
