module

public import PFRShear.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.QuotientGroup.Finite

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Subgroup KL Admissible Penalty and Covering Bound

This module formalizes the KL admissible penalty `F(Z) = 2 r_P(Z) + H(Z) - c`
for any positive-mass subprobability `P : SubLaw G` from Section 6 of
*Polarizing the Shear in Bounded-Torsion PFR*:

- `klInf P Z := inf_T D_KL(Z || P * T)` (`r_P(Z)`), its nonnegativity,
  translation invariance, convexity `r_P(X) ≤ r_P(X | C)`, and conditioning
  bound `r_P(X | C) ≤ r_P(X) + I(X : C)`.
- Evaluation on uniform subgroup laws `r_P(U_H) = -log_2 M_P(H)`.
- Construction of `klPenalty P c : AdmissiblePenalty G` and deduction of
  `IsDiffCap m b → IsKLDiffCap m b`, `IsSumCap m b → IsKLSumCap m b`,
  and `c_KL(m) ≤ max(B(m), B_+(m))`.
- The subgroup covering bound `|T| ≤ p_max(m) K^{1 + b}` with `|H| ≤ |A|`
  for every nonempty `A ⊆ G` with `|A ± A| ≤ K |A|`.
-/

@[expose] public section

namespace PFRShear

open Finset BigOperators

/-! ## Smoothed KL Functional `r_P(Z)` -/

section SmoothedKL

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Admissible smoothings `T` for which `P * T` dominates `Z`. -/
def DomSmoothings (P : SubLaw G) (Z : FinLaw G) : Set (FinLaw G) :=
  {T : FinLaw G | ∀ x : G, (P.conv T).p x = 0 → Z.p x = 0}

/-- Uniform smoothing on the full group always puts strictly positive mass everywhere. -/
lemma conv_uniform_top_pos (P : SubLaw G) (x : G) :
    0 < (P.conv (FinLaw.uniformSubgroup (⊤ : AddSubgroup G))).p x := by
  classical
  change 0 < ∑ y : G, P.p (x - y) * (FinLaw.uniformSubgroup (⊤ : AddSubgroup G)).p y
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have htop : ∀ y : G, (FinLaw.uniformSubgroup (⊤ : AddSubgroup G)).p y = 1 / (Fintype.card G : ℝ) := by
    intro y
    unfold FinLaw.uniformSubgroup
    rw [FinLaw.uniform_p]
    have hmem : y ∈ subgroupFinset (⊤ : AddSubgroup G) := (mem_subgroupFinset ⊤ y).mpr trivial
    have hcard : (subgroupFinset (⊤ : AddSubgroup G)).card = Fintype.card G := by
      have hsub : subgroupFinset (⊤ : AddSubgroup G) = Finset.univ := by
        ext z; simp [mem_subgroupFinset]
      rw [hsub, Finset.card_univ]
    simp [hmem, hcard]
  have hsum : ∑ y : G, P.p (x - y) * (FinLaw.uniformSubgroup (⊤ : AddSubgroup G)).p y =
      P.mass / (Fintype.card G : ℝ) := by
    simp_rw [htop]
    rw [← Finset.sum_mul]
    have hbij : ∑ y : G, P.p (x - y) = ∑ z : G, P.p z :=
      Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)
    rw [hbij]
    unfold SubLaw.mass
    ring
  rw [hsum]
  exact div_pos P.mass_pos hcard_pos

lemma domSmoothings_nonempty (P : SubLaw G) (Z : FinLaw G) :
    (DomSmoothings P Z).Nonempty :=
  ⟨FinLaw.uniformSubgroup ⊤, fun x h0 => absurd h0 (ne_of_gt (conv_uniform_top_pos P x))⟩

/-- `klDiv Z (P * T) ≥ 0` for every dominating smoothing `T`. -/
lemma klDiv_conv_nonneg (P : SubLaw G) (Z T : FinLaw G) (hT : T ∈ DomSmoothings P Z) :
    0 ≤ klDiv Z.p (P.conv T).p := by
  refine klDiv_nonneg_of_sum_le Z.p (P.conv T).p Z.nonneg (P.conv T).nonneg hT ?_
  rw [Z.sum_eq_one]
  change (P.conv T).mass ≤ 1
  rw [P.conv_mass T]
  exact P.mass_le_one

/-- The infimal smoothed KL divergence `r_P(Z) := inf_T D_KL(Z || P * T)`. -/
noncomputable def klInf (P : SubLaw G) (Z : FinLaw G) : ℝ :=
  sInf ((fun T => klDiv Z.p (P.conv T).p) '' DomSmoothings P Z)

lemma klInf_bddBelow (P : SubLaw G) (Z : FinLaw G) :
    BddBelow ((fun T => klDiv Z.p (P.conv T).p) '' DomSmoothings P Z) :=
  ⟨0, by rintro _ ⟨T, hT, rfl⟩; exact klDiv_conv_nonneg P Z T hT⟩

lemma klInf_nonneg (P : SubLaw G) (Z : FinLaw G) : 0 ≤ klInf P Z :=
  le_csInf ((domSmoothings_nonempty P Z).image _)
    (by rintro _ ⟨T, hT, rfl⟩; exact klDiv_conv_nonneg P Z T hT)

lemma klInf_le (P : SubLaw G) (Z T : FinLaw G) (hT : T ∈ DomSmoothings P Z) :
    klInf P Z ≤ klDiv Z.p (P.conv T).p :=
  csInf_le (klInf_bddBelow P Z) ⟨T, hT, rfl⟩

lemma klInf_le_unsmoothed (P : SubLaw G) (Z : FinLaw G)
    (hdom : ∀ x : G, P.p x = 0 → Z.p x = 0) :
    klInf P Z ≤ klDiv Z.p P.p := by
  have hconv : (P.conv (FinLaw.dirac (0 : G))).p = P.p := by
    classical
    funext x
    change ∑ y : G, P.p (x - y) * (FinLaw.dirac (0 : G)).p y = P.p x
    have h0 : ∀ y : G, P.p (x - y) * (FinLaw.dirac (0 : G)).p y =
        if y = 0 then P.p x else 0 := by
      intro y
      unfold FinLaw.dirac
      by_cases hy : y = 0
      · subst hy; simp
      · simp [hy]
    simp_rw [h0]
    simp
  have hmem : FinLaw.dirac (0 : G) ∈ DomSmoothings P Z := by
    intro x hx; rw [hconv] at hx; exact hdom x hx
  have hle := klInf_le P Z (FinLaw.dirac (0 : G)) hmem
  rwa [hconv] at hle

lemma exists_klDiv_lt (P : SubLaw G) (Z : FinLaw G) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ∈ DomSmoothings P Z, klDiv Z.p (P.conv T).p < klInf P Z + ε := by
  have hlt : klInf P Z < klInf P Z + ε := by linarith
  obtain ⟨_, ⟨T, hT, rfl⟩, hTlt⟩ :=
    exists_lt_of_csInf_lt ((domSmoothings_nonempty P Z).image _) hlt
  exact ⟨T, hT, hTlt⟩

lemma conv_translate_p (P : SubLaw G) (T : FinLaw G) (a x : G) :
    (P.conv (T.translate a)).p x = (P.conv T).p (x - a) := by
  change ∑ y : G, P.p (x - y) * (T.translate a).p y = ∑ z : G, P.p (x - a - z) * T.p z
  simp_rw [FinLaw.translate_p]
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ (fun y => ?_)
  have h1 : x - y = x - a - (y - a) := by abel
  simp only [Equiv.subRight_apply, h1]

/-- Translation invariance of `r_P`. -/
lemma klInf_translate (P : SubLaw G) (Z : FinLaw G) (a : G) :
    klInf P (Z.translate a) = klInf P Z := by
  have hstep : ∀ (W : FinLaw G) (b : G), klInf P (W.translate b) ≤ klInf P W := by
    intro W b
    refine le_csInf ((domSmoothings_nonempty P W).image _) ?_
    rintro _ ⟨T, hT, rfl⟩
    have hTb : T.translate b ∈ DomSmoothings P (W.translate b) := by
      intro x hx
      rw [conv_translate_p] at hx
      rw [FinLaw.translate_p]
      exact hT (x - b) hx
    have hkl : klDiv (W.translate b).p (P.conv (T.translate b)).p = klDiv W.p (P.conv T).p := by
      unfold klDiv
      refine Fintype.sum_equiv (Equiv.subRight b) _ _ (fun x => ?_)
      simp only [Equiv.subRight_apply, FinLaw.translate_p, conv_translate_p]
    dsimp only
    rw [← hkl]
    exact klInf_le P (W.translate b) (T.translate b) hTb
  refine le_antisymm (hstep Z a) ?_
  have hback : (Z.translate a).translate (-a) = Z := by
    ext x; rw [FinLaw.translate_p, FinLaw.translate_p]; simp
  calc klInf P Z = klInf P ((Z.translate a).translate (-a)) := by rw [hback]
    _ ≤ klInf P (Z.translate a) := hstep (Z.translate a) (-a)

/-- Conditioning increases `r_P` by at most `I(X : C)`. -/
lemma klInf_cond_le_add_mutInfo {γ : Type*} [Fintype γ] (P : SubLaw G) (J : FinLaw (G × γ)) :
    ∑ c : γ, J.snd.p c * klInf P (J.condSnd c) ≤ klInf P J.fst + mutInfo J := by
  have hTbound : ∀ T ∈ DomSmoothings P J.fst,
      ∑ c : γ, J.snd.p c * klInf P (J.condSnd c) ≤ klDiv J.fst.p (P.conv T).p + mutInfo J := by
    intro T hT
    have hTcond : ∀ c : γ, 0 < J.snd.p c → T ∈ DomSmoothings P (J.condSnd c) := by
      intro c hc x hx
      have h0 : J.fst.p x = 0 := hT x hx
      have hle : J.p (x, c) ≤ J.fst.p x := J.p_le_fst x c
      have hp0 : J.p (x, c) = 0 := le_antisymm (hle.trans (le_of_eq h0)) (J.nonneg _)
      rw [J.condSnd_p_of_pos hc, hp0, zero_div]
    have h1 : ∑ c : γ, J.snd.p c * klInf P (J.condSnd c) ≤
        ∑ c : γ, J.snd.p c * klDiv (J.condSnd c).p (P.conv T).p := by
      refine Finset.sum_le_sum (fun c _ => ?_)
      rcases eq_or_lt_of_le (J.snd.nonneg c) with h0 | hpos
      · rw [← h0]; simp
      · exact mul_le_mul_of_nonneg_left (klInf_le P (J.condSnd c) T (hTcond c hpos)) (le_of_lt hpos)
    have hterm : ∀ (p q : ℝ), 0 ≤ p → (q = 0 → p = 0) →
        p * Real.logb 2 (p / q) = -eta p - p * Real.logb 2 q := by
      intro p q hp hq
      rcases eq_or_lt_of_le hp with rfl | hp_pos
      · simp [eta]
      · have hq_ne : q ≠ 0 := fun h => ne_of_gt hp_pos (hq h)
        unfold eta
        rw [logb_two_div (ne_of_gt hp_pos) hq_ne]
        ring
    have hkl_fst : klDiv J.fst.p (P.conv T).p =
        -shannonH J.fst - ∑ x : G, J.fst.p x * Real.logb 2 ((P.conv T).p x) := by
      unfold klDiv shannonH
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      exact hterm (J.fst.p x) ((P.conv T).p x) (J.fst.nonneg x) (hT x)
    have hkl_cond : ∑ c : γ, J.snd.p c * klDiv (J.condSnd c).p (P.conv T).p =
        -condH J - ∑ x : G, J.fst.p x * Real.logb 2 ((P.conv T).p x) := by
      have hinner : ∀ c : γ, J.snd.p c * klDiv (J.condSnd c).p (P.conv T).p =
          -(J.snd.p c * shannonH (J.condSnd c)) -
            ∑ x : G, J.p (x, c) * Real.logb 2 ((P.conv T).p x) := by
        intro c
        rcases eq_or_lt_of_le (J.snd.nonneg c) with hc0 | hcpos
        · have hpz : ∀ x : G, J.p (x, c) = 0 := fun x => J.eq_zero_of_snd_eq_zero hc0.symm x
          simp [← hc0, hpz]
        · have hkc : klDiv (J.condSnd c).p (P.conv T).p =
              -shannonH (J.condSnd c) -
                ∑ x : G, (J.condSnd c).p x * Real.logb 2 ((P.conv T).p x) := by
            unfold klDiv shannonH
            rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            exact hterm ((J.condSnd c).p x) ((P.conv T).p x) ((J.condSnd c).nonneg x)
              (hTcond c hcpos x)
          rw [hkc, mul_sub, mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← mul_assoc, J.snd_mul_condSnd_p]
      simp_rw [hinner]
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_comm]
      have hcondH : ∑ c : γ, J.snd.p c * shannonH (J.condSnd c) = condH J := rfl
      rw [hcondH]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_mul, ← J.fst_p x]
    have hmut : mutInfo J = shannonH J.fst - condH J := by
      unfold mutInfo
      rw [condH_eq_sub]
      ring
    calc ∑ c : γ, J.snd.p c * klInf P (J.condSnd c)
        ≤ ∑ c : γ, J.snd.p c * klDiv (J.condSnd c).p (P.conv T).p := h1
      _ = klDiv J.fst.p (P.conv T).p + mutInfo J := by rw [hkl_cond, hkl_fst, hmut]; ring
  have hle : ∑ c : γ, J.snd.p c * klInf P (J.condSnd c) - mutInfo J ≤ klInf P J.fst := by
    refine le_csInf ((domSmoothings_nonempty P J.fst).image _) ?_
    rintro _ ⟨T, hT, rfl⟩
    linarith [hTbound T hT]
  linarith

/-- Convexity of `r_P`: `r_P(X) ≤ r_P(X | C)`. -/
lemma klInf_le_cond {γ : Type*} [Fintype γ] (P : SubLaw G) (J : FinLaw (G × γ)) :
    klInf P J.fst ≤ ∑ c : γ, J.snd.p c * klInf P (J.condSnd c) := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hchoose : ∀ c : γ, ∃ T : FinLaw G, T ∈ DomSmoothings P (J.condSnd c) ∧
      klDiv (J.condSnd c).p (P.conv T).p < klInf P (J.condSnd c) + ε :=
    fun c => exists_klDiv_lt P (J.condSnd c) hε
  choose K hKdom hKlt using hchoose
  let T : FinLaw G := J.snd.mix K
  have hconv_mix : ∀ x : G, (P.conv T).p x = ∑ c : γ, J.snd.p c * (P.conv (K c)).p x := by
    intro x
    change ∑ y : G, P.p (x - y) * (J.snd.mix K).p y =
      ∑ c : γ, J.snd.p c * ∑ y : G, P.p (x - y) * (K c).p y
    simp_rw [FinLaw.mix_p, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun y _ => by ring))
  have hfst_mix : ∀ x : G, J.fst.p x = ∑ c : γ, J.snd.p c * (J.condSnd c).p x := by
    intro x
    rw [J.fst_p x]
    refine Finset.sum_congr rfl (fun c _ => (J.snd_mul_condSnd_p x c).symm)
  have hTdom : T ∈ DomSmoothings P J.fst := by
    intro x hx
    rw [hconv_mix x] at hx
    have hall : ∀ c ∈ (Finset.univ : Finset γ), J.snd.p c * (P.conv (K c)).p x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
        mul_nonneg (J.snd.nonneg c) ((P.conv (K c)).nonneg x))).mp hx
    rw [hfst_mix x]
    refine Finset.sum_eq_zero (fun c _ => ?_)
    have hc := hall c (Finset.mem_univ c)
    rcases mul_eq_zero.mp hc with h1 | h2
    · rw [h1, zero_mul]
    · rw [hKdom c x h2, mul_zero]
  have hls : klDiv J.fst.p (P.conv T).p ≤ ∑ c : γ, J.snd.p c * klDiv (J.condSnd c).p (P.conv (K c)).p := by
    unfold klDiv
    calc ∑ x : G, J.fst.p x * Real.logb 2 (J.fst.p x / (P.conv T).p x)
        ≤ ∑ x : G, ∑ c : γ, (J.snd.p c * (J.condSnd c).p x) *
            Real.logb 2 ((J.snd.p c * (J.condSnd c).p x) / (J.snd.p c * (P.conv (K c)).p x)) := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          rw [hfst_mix x, hconv_mix x]
          exact log_sum_ineq Finset.univ
            (fun c => J.snd.p c * (J.condSnd c).p x)
            (fun c => J.snd.p c * (P.conv (K c)).p x)
            (fun c _ => mul_nonneg (J.snd.nonneg c) ((J.condSnd c).nonneg x))
            (fun c _ => mul_nonneg (J.snd.nonneg c) ((P.conv (K c)).nonneg x))
            (fun c _ hc0 => by
              rcases mul_eq_zero.mp hc0 with h1 | h2
              · rw [h1, zero_mul]
              · rw [hKdom c x h2, mul_zero])
      _ = ∑ c : γ, J.snd.p c * ∑ x : G, (J.condSnd c).p x *
            Real.logb 2 ((J.condSnd c).p x / (P.conv (K c)).p x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rcases eq_or_lt_of_le (J.snd.nonneg c) with h0 | hcpos
          · rw [← h0]; simp
          · rw [mul_div_mul_left _ _ (ne_of_gt hcpos), mul_assoc]
  have hsum_lt : ∑ c : γ, J.snd.p c * klDiv (J.condSnd c).p (P.conv (K c)).p ≤
      ∑ c : γ, J.snd.p c * klInf P (J.condSnd c) + ε := by
    have h1 : ∑ c : γ, J.snd.p c * klDiv (J.condSnd c).p (P.conv (K c)).p ≤
        ∑ c : γ, J.snd.p c * (klInf P (J.condSnd c) + ε) :=
      Finset.sum_le_sum (fun c _ =>
        mul_le_mul_of_nonneg_left (le_of_lt (hKlt c)) (J.snd.nonneg c))
    calc ∑ c : γ, J.snd.p c * klDiv (J.condSnd c).p (P.conv (K c)).p
        ≤ ∑ c : γ, J.snd.p c * (klInf P (J.condSnd c) + ε) := h1
      _ = ∑ c : γ, J.snd.p c * klInf P (J.condSnd c) + (∑ c : γ, J.snd.p c) * ε := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ = ∑ c : γ, J.snd.p c * klInf P (J.condSnd c) + ε := by rw [J.snd.sum_eq_one, one_mul]
  exact (klInf_le P J.fst T hTdom).trans (hls.trans hsum_lt)

/-- Exact evaluation on uniform subgroup laws: `r_P(U_H) = -log_2 M_P(H)`. -/
theorem klInf_uniformSubgroup (P : SubLaw G) (H : AddSubgroup G) :
    klInf P (FinLaw.uniformSubgroup H) = -Real.logb 2 (maxCosetMass P H) := by
  classical
  set U := FinLaw.uniformSubgroup H
  set S := subgroupFinset H
  have hS_ne : S.Nonempty := subgroupFinset_nonempty H
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hU_p : ∀ x : G, U.p x = if x ∈ S then 1 / (S.card : ℝ) else 0 := by
    intro x
    change (FinLaw.uniform S hS_ne).p x = _
    simpa [one_div] using FinLaw.uniform_p S hS_ne x
  apply le_antisymm
  · obtain ⟨x₀, hx₀⟩ := exists_maxCosetMass P H
    let T : FinLaw G := U.translate (-x₀)
    have hconv_val : ∀ h ∈ S, (P.conv T).p h = maxCosetMass P H / (S.card : ℝ) := by
      intro h hh
      have hhH : h ∈ H := (mem_subgroupFinset H h).mp hh
      change ∑ y : G, P.p (h - y) * (U.translate (-x₀)).p y = maxCosetMass P H / (S.card : ℝ)
      simp_rw [FinLaw.translate_p, hU_p]
      have hterm : ∀ y : G, P.p (h - y) * (if y - -x₀ ∈ S then 1 / (S.card : ℝ) else 0) =
          if y + x₀ ∈ S then P.p (h - y) * (1 / (S.card : ℝ)) else 0 := by
        intro y; simp only [sub_neg_eq_add]; split_ifs <;> ring
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      have hsum_eq : ∑ y ∈ Finset.univ.filter (fun y : G => y + x₀ ∈ S),
            P.p (h - y) * (1 / (S.card : ℝ)) =
          ∑ u ∈ S, P.p (x₀ + u) * (1 / (S.card : ℝ)) := by
        refine Finset.sum_bij (fun y _ => h - y - x₀) ?_ ?_ ?_ ?_
        · intro y hy
          rw [Finset.mem_filter] at hy
          have hyH : y + x₀ ∈ H := (mem_subgroupFinset H _).mp hy.2
          have hmem : h - (y + x₀) ∈ H := H.sub_mem hhH hyH
          have heq : h - y - x₀ = h - (y + x₀) := by abel
          rw [heq]
          exact (mem_subgroupFinset H _).mpr hmem
        · intro y₁ _ y₂ _ heq
          have hsub : y₁ = y₂ := by
            have h' := congrArg (fun t => h - x₀ - t) heq
            simpa [sub_sub, add_comm, add_left_comm, sub_eq_add_neg] using h'
          exact hsub
        · intro u hu
          refine ⟨h - x₀ - u, ?_, by abel⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have huH : u ∈ H := (mem_subgroupFinset H u).mp hu
          have heq : h - x₀ - u + x₀ = h - u := by abel
          rw [heq]
          exact (mem_subgroupFinset H _).mpr (H.sub_mem hhH huH)
        · intro y _
          have heq : x₀ + (h - y - x₀) = h - y := by abel
          rw [heq]
      rw [hsum_eq, ← Finset.sum_mul]
      change cosetMass P H x₀ * (1 / (S.card : ℝ)) = maxCosetMass P H / (S.card : ℝ)
      rw [hx₀]
      ring
    have hMpos : 0 < maxCosetMass P H := maxCosetMass_pos P H
    have hTdom : T ∈ DomSmoothings P U := by
      intro x hx
      rw [hU_p x]
      split_ifs with hxS
      · exfalso
        rw [hconv_val x hxS] at hx
        exact ne_of_gt (div_pos hMpos hcard_pos) hx
      · rfl
    have hkl : klDiv U.p (P.conv T).p = -Real.logb 2 (maxCosetMass P H) := by
      unfold klDiv
      have hsplit : ∑ x : G, U.p x * Real.logb 2 (U.p x / (P.conv T).p x) =
          ∑ x ∈ S, U.p x * Real.logb 2 (U.p x / (P.conv T).p x) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => ?_)
        rw [hU_p x]; simp [hx]
      rw [hsplit]
      have hconst : ∀ x ∈ S, U.p x * Real.logb 2 (U.p x / (P.conv T).p x) =
          (1 / (S.card : ℝ)) * (-Real.logb 2 (maxCosetMass P H)) := by
        intro x hx
        rw [hU_p x, hconv_val x hx]
        simp only [hx, ↓reduceIte]
        have hdiv : (1 / (S.card : ℝ)) / (maxCosetMass P H / (S.card : ℝ)) =
            (maxCosetMass P H)⁻¹ := by
          field_simp [ne_of_gt hcard_pos, ne_of_gt hMpos]
        rw [hdiv, logb_two_inv]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      field_simp [ne_of_gt hcard_pos]
    rw [← hkl]
    exact klInf_le P U T hTdom
  · refine le_csInf ((domSmoothings_nonempty P U).image _) ?_
    rintro _ ⟨T, hT, rfl⟩
    have hsum_U : ∑ h ∈ S, U.p h = 1 := by
      have hconst : ∀ h ∈ S, U.p h = 1 / (S.card : ℝ) := fun h hh => by rw [hU_p h]; simp [hh]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      field_simp [ne_of_gt hcard_pos]
    have hsum_conv_le : ∑ h ∈ S, (P.conv T).p h ≤ maxCosetMass P H := by
      have hcalc : ∑ h ∈ S, (P.conv T).p h = ∑ y : G, T.p y * cosetMass P H (-y) := by
        change ∑ h ∈ S, ∑ y : G, P.p (h - y) * T.p y = _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        unfold cosetMass
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        have heq : h - y = -y + h := by abel
        rw [heq, mul_comm]
      rw [hcalc]
      calc ∑ y : G, T.p y * cosetMass P H (-y)
          ≤ ∑ y : G, T.p y * maxCosetMass P H :=
            Finset.sum_le_sum (fun y _ =>
              mul_le_mul_of_nonneg_left (cosetMass_le_maxCosetMass P H (-y)) (T.nonneg y))
        _ = (∑ y : G, T.p y) * maxCosetMass P H := (Finset.sum_mul _ _ _).symm
        _ = maxCosetMass P H := by rw [T.sum_eq_one, one_mul]
    have hsum_conv_pos : 0 < ∑ h ∈ S, (P.conv T).p h := by
      obtain ⟨h₀, hh₀⟩ := hS_ne
      have hpos_h0 : 0 < (P.conv T).p h₀ := by
        rcases eq_or_lt_of_le ((P.conv T).nonneg h₀) with h0 | hpos
        · exfalso
          have hU0 := hT h₀ h0.symm
          rw [hU_p h₀] at hU0
          simp only [hh₀, ↓reduceIte] at hU0
          exact ne_of_gt (div_pos one_pos hcard_pos) hU0
        · exact hpos
      exact lt_of_lt_of_le hpos_h0
        (Finset.single_le_sum (fun h _ => (P.conv T).nonneg h) hh₀)
    have hkl_S : klDiv U.p (P.conv T).p =
        ∑ h ∈ S, U.p h * Real.logb 2 (U.p h / (P.conv T).p h) := by
      unfold klDiv
      symm
      refine Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => ?_)
      rw [hU_p x]; simp [hx]
    have hls := log_sum_ineq S U.p (P.conv T).p
      (fun h _ => U.nonneg h) (fun h _ => (P.conv T).nonneg h) (fun h _ hh0 => hT h hh0)
    rw [hsum_U, one_mul, one_div, logb_two_inv] at hls
    have hlog_le : Real.logb 2 (∑ h ∈ S, (P.conv T).p h) ≤ Real.logb 2 (maxCosetMass P H) :=
      logb_two_le_logb_two hsum_conv_pos hsum_conv_le
    dsimp only
    rw [hkl_S]
    linarith

/-- The two-sided-admissible KL penalty `F(Z) = 2 r_P(Z) + H(Z) - c`. -/
noncomputable def klPenalty (P : SubLaw G) (c : ℝ) : AdmissiblePenalty G where
  val := fun Z => 2 * klInf P Z + shannonH Z - c
  translate_inv := fun Z a => by
    rw [klInf_translate, shannonH_translate]
  admissible := by
    intro γ _ J
    have hcondVal : (∑ i : γ, J.snd.p i * (2 * klInf P (J.condSnd i) + shannonH (J.condSnd i) - c)) =
        2 * (∑ i : γ, J.snd.p i * klInf P (J.condSnd i)) + condH J - c := by
      have hsplit : ∀ i : γ,
          J.snd.p i * (2 * klInf P (J.condSnd i) + shannonH (J.condSnd i) - c) =
          2 * (J.snd.p i * klInf P (J.condSnd i)) + J.snd.p i * shannonH (J.condSnd i) - J.snd.p i * c := by
        intro i; ring
      simp_rw [hsplit]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        J.snd.sum_eq_one, one_mul]
      rfl
    change |∑ i : γ, J.snd.p i * (2 * klInf P (J.condSnd i) + shannonH (J.condSnd i) - c) -
        (2 * klInf P J.fst + shannonH J.fst - c)| ≤ mutInfo J
    rw [hcondVal]
    have hmut : mutInfo J = shannonH J.fst - condH J := by
      unfold mutInfo; rw [condH_eq_sub]; ring
    have hup := klInf_cond_le_add_mutInfo P J
    have hlo := klInf_le_cond P J
    rw [abs_le]
    constructor <;> linarith

lemma klPenalty_val (P : SubLaw G) (c : ℝ) (Z : FinLaw G) :
    (klPenalty P c).val Z = 2 * klInf P Z + shannonH Z - c := rfl

lemma klPenalty_uniformSubgroup (P : SubLaw G) (c : ℝ) (H : AddSubgroup G) :
    (klPenalty P c).val (FinLaw.uniformSubgroup H) =
      Real.logb 2 (Nat.card ↥H : ℝ) - c - 2 * Real.logb 2 (maxCosetMass P H) := by
  rw [klPenalty_val, klInf_uniformSubgroup, shannonH_uniformSubgroup]
  ring

lemma penMinSubgroup_klPenalty (P : FinLaw G) :
    penMinSubgroup (klPenalty P.toSubLaw (shannonH P)) = subgroupKL P := by
  apply le_antisymm
  · obtain ⟨H, hH⟩ := exists_subgroupKL P
    rw [← hH]
    have hle := penMinSubgroup_le (klPenalty P.toSubLaw (shannonH P)) H
    rwa [klPenalty_uniformSubgroup] at hle
  · refine le_penMinSubgroup (fun H => ?_)
    rw [klPenalty_uniformSubgroup]
    exact subgroupKL_le P H

lemma klPenalty_self_le_zero (P : FinLaw G) :
    (klPenalty P.toSubLaw (shannonH P)).val P ≤ 0 := by
  rw [klPenalty_val]
  have hkl0 : klInf P.toSubLaw P ≤ 0 := by
    have h := klInf_le_unsmoothed P.toSubLaw P (fun _ hx => hx)
    have hz : klDiv P.p P.toSubLaw.p = 0 := by
      unfold klDiv FinLaw.toSubLaw
      refine Finset.sum_eq_zero (fun x _ => ?_)
      rcases eq_or_lt_of_le (P.nonneg x) with h0 | hpos
      · rw [← h0, zero_mul]
      · rw [div_self (ne_of_gt hpos), logb_two_one, mul_zero]
    linarith
  linarith

end SmoothedKL

/-! ## Diagonal Penalty Caps Imply KL Caps -/

section CapImplications

lemma IsDiffCap.to_klDiffCap {m : ℕ} {b : ℝ} (hb : IsDiffCap m b) : IsKLDiffCap m b := by
  intro G _ _ ht P
  let F := klPenalty P.toSubLaw (shannonH P)
  have h := hb G ht F P
  rw [penMinSubgroup_klPenalty, ruzsaDiff_self] at h
  have h0 := klPenalty_self_le_zero P
  linarith

lemma IsSumCap.to_klSumCap {m : ℕ} {b : ℝ} (hb : IsSumCap m b) : IsKLSumCap m b := by
  intro G _ _ ht P
  let F := klPenalty P.toSubLaw (shannonH P)
  have h := hb G ht F P
  rw [penMinSubgroup_klPenalty, ruzsaSum_self] at h
  have h0 := klPenalty_self_le_zero P
  linarith

lemma constCKLDiff_le_constB {m : ℕ} (hm : 2 ≤ m) (hne : {b : ℝ | IsDiffCap m b}.Nonempty) :
    constCKLDiff m ≤ constB m :=
  le_csInf hne (fun _ hb => constCKLDiff_le hm hb.to_klDiffCap)

lemma constCKLSum_le_constBPlus {m : ℕ} (hm : 2 ≤ m) (hne : {b : ℝ | IsSumCap m b}.Nonempty) :
    constCKLSum m ≤ constBPlus m :=
  le_csInf hne (fun _ hb => constCKLSum_le hm hb.to_klSumCap)

lemma constCKL_le_max_constB {m : ℕ} (hm : 2 ≤ m)
    (h1 : {b : ℝ | IsDiffCap m b}.Nonempty) (h2 : {b : ℝ | IsSumCap m b}.Nonempty) :
    constCKL m ≤ max (constB m) (constBPlus m) := by
  have hk1 : {b : ℝ | IsKLDiffCap m b}.Nonempty := h1.imp (fun _ hb => hb.to_klDiffCap)
  have hk2 : {b : ℝ | IsKLSumCap m b}.Nonempty := h2.imp (fun _ hb => hb.to_klSumCap)
  rw [constCKL_eq_max m hm hk1 hk2]
  exact max_le_max (constCKLDiff_le_constB hm h1) (constCKLSum_le_constBPlus hm h2)

end CapImplications

/-! ## Subgroup Covering Bound `p_max(m) K^{1 + b}` -/

section Covering

/-- Largest prime divisor of `m` (returns `1` for `m < 2`). -/
def maxPrimeDivisor (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ p ∣ m)).sup id

lemma prime_dvd_le_maxPrimeDivisor {m p : ℕ} (hm : m ≠ 0) (hp : Nat.Prime p) (hdvd : p ∣ m) :
    p ≤ maxPrimeDivisor m := by
  have hle : p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd
  have hmem : p ∈ (Finset.range (m + 1)).filter (fun q => Nat.Prime q ∧ q ∣ m) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hle, hp, hdvd⟩
  exact Finset.le_sup (f := id) hmem

lemma maxPrimeDivisor_pos {m : ℕ} (hm : 2 ≤ m) : 1 ≤ maxPrimeDivisor m := by
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  exact le_trans hp.one_lt.le (prime_dvd_le_maxPrimeDivisor (by omega) hp hdvd)

lemma maxPrimeDivisor_two : maxPrimeDivisor 2 = 2 := by decide
lemma maxPrimeDivisor_three : maxPrimeDivisor 3 = 3 := by decide
lemma maxPrimeDivisor_four : maxPrimeDivisor 4 = 2 := by decide

/-- Every nontrivial finite abelian `m`-torsion group `H₀` contains a proper subgroup
    whose index is a prime dividing `m`. -/
lemma exists_prime_index_subgroup {m : ℕ} (_hm : 2 ≤ m)
    {G : Type*} [AddCommGroup G] [Fintype G] (ht : IsTorsion m G)
    (H₀ : AddSubgroup G) (hgt : 1 < Nat.card ↥H₀) :
    ∃ (H₁ : AddSubgroup G) (p : ℕ),
      H₁ < H₀ ∧ Nat.Prime p ∧ p ∣ m ∧ Nat.card ↥H₀ = p * Nat.card ↥H₁ := by
  classical
  -- Take a proper subgroup of H₀ of maximum cardinality.
  let S : Finset (AddSubgroup G) :=
    (Finset.univ : Finset (AddSubgroup G)).filter (fun K => K < H₀)
  have hS_ne : S.Nonempty := by
    refine ⟨⊥, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [lt_iff_le_and_ne]
    refine ⟨bot_le, ?_⟩
    intro heq
    rw [← heq] at hgt
    have h1 : Nat.card ↥(⊥ : AddSubgroup G) = 1 := by simp
    omega
  obtain ⟨H₁, hH₁S, hH₁max⟩ := Finset.exists_max_image S (fun K => Nat.card ↥K) hS_ne
  have hH₁lt : H₁ < H₀ := (Finset.mem_filter.mp hH₁S).2
  -- Consider the quotient H₀ / H₁'.
  let H₁' : AddSubgroup ↥H₀ := H₁.comap H₀.subtype
  let Q := ↥H₀ ⧸ H₁'
  have hcard_H₁' : Nat.card ↥H₁' = Nat.card ↥H₁ := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hH₁lt.le y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hlag' : Nat.card ↥H₀ = Nat.card Q * Nat.card ↥H₁ := by
    have hmul := AddSubgroup.index_mul_card H₁'
    rw [AddSubgroup.index_eq_card] at hmul
    rw [← hmul, hcard_H₁']
  have hH₁pos : 0 < Nat.card ↥H₁ := Nat.card_pos
  have hQgt1 : 1 < Nat.card Q := by
    by_contra hle
    have hQpos : 0 < Nat.card Q := Nat.card_pos
    have hQ1 : Nat.card Q = 1 := by omega
    rw [hQ1, one_mul] at hlag'
    -- H₁ ≤ H₀ and equal cards implies H₁ = H₀
    have hsub : subgroupFinset H₁ ⊆ subgroupFinset H₀ := by
      intro x hx
      exact (mem_subgroupFinset H₀ x).mpr (hH₁lt.le ((mem_subgroupFinset H₁ x).mp hx))
    have hcard_eq : (subgroupFinset H₁).card = (subgroupFinset H₀).card := by
      rw [card_subgroupFinset, card_subgroupFinset, hlag']
    have hfs_eq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    have hEq : H₁ = H₀ := by
      ext x
      rw [← mem_subgroupFinset H₁, ← mem_subgroupFinset H₀, hfs_eq]
    exact hH₁lt.ne hEq
  -- Q has no nontrivial proper subgroups by maximality of H₁.
  have hQsimple : ∀ (L : AddSubgroup Q), L = ⊥ ∨ L = ⊤ := by
    intro L
    let K : AddSubgroup G := (L.comap (QuotientAddGroup.mk' H₁')).map H₀.subtype
    have hH₁_le_K : H₁ ≤ K := by
      intro x hx
      exact ⟨⟨x, hH₁lt.le hx⟩, by
        change QuotientAddGroup.mk' H₁' ⟨x, hH₁lt.le hx⟩ ∈ L
        have h0 : QuotientAddGroup.mk' H₁' ⟨x, hH₁lt.le hx⟩ = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr hx
        rw [h0]; exact L.zero_mem, rfl⟩
    have hK_le_H₀ : K ≤ H₀ := by
      rintro x ⟨y, _, rfl⟩; exact y.2
    by_cases hKH₀ : K = H₀
    · right
      ext q
      simp only [AddSubgroup.mem_top, iff_true]
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective H₁' q
      have hyK : (y : G) ∈ K := by rw [hKH₀]; exact y.2
      rcases hyK with ⟨z, hzL, hzy⟩
      have hzeq : z = y := Subtype.ext hzy
      rwa [← hzeq]
    · left
      have hKlt : K < H₀ := lt_of_le_of_ne hK_le_H₀ hKH₀
      have hKS : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKlt⟩
      have hcard_le : Nat.card ↥K ≤ Nat.card ↥H₁ := hH₁max K hKS
      have hsub : subgroupFinset H₁ ⊆ subgroupFinset K := fun x hx =>
        (mem_subgroupFinset K x).mpr (hH₁_le_K ((mem_subgroupFinset H₁ x).mp hx))
      have hfs_eq : subgroupFinset H₁ = subgroupFinset K :=
        Finset.eq_of_subset_of_card_le hsub (by rw [card_subgroupFinset, card_subgroupFinset]; exact hcard_le)
      have hKH₁ : K = H₁ := by
        ext x; rw [← mem_subgroupFinset K, ← mem_subgroupFinset H₁, hfs_eq]
      ext q
      simp only [AddSubgroup.mem_bot]
      constructor
      · intro hqL
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective H₁' q
        have hyK : (y : G) ∈ K := ⟨y, hqL, rfl⟩
        rw [hKH₁] at hyK
        exact (QuotientAddGroup.eq_zero_iff _).mpr hyK
      · rintro rfl; exact L.zero_mem
  -- Therefore |Q| is prime and divides m.
  obtain ⟨p, hp, hdvdQ⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card Q ≠ 1)
  have hQcard_eq : Nat.card Q = p := by
    have _ : Fintype Q := Fintype.ofFinite Q
    have _ : Fact (Nat.Prime p) := ⟨hp⟩
    have hpmul : p ∣ Fintype.card Q := by rwa [Nat.card_eq_fintype_card] at hdvdQ
    obtain ⟨q, hord⟩ := exists_prime_addOrderOf_dvd_card p (G := Q) hpmul
    let L : AddSubgroup Q := AddSubgroup.zmultiples q
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0, addOrderOf_zero] at hord
      exact hp.ne_one hord.symm
    have hL_ne_bot : L ≠ ⊥ := by
      intro hbot
      have hmem : q ∈ L := AddSubgroup.mem_zmultiples q
      rw [hbot, AddSubgroup.mem_bot] at hmem
      exact hq_ne hmem
    have hL_top : L = ⊤ := (hQsimple L).resolve_left hL_ne_bot
    have hcardL : Nat.card ↥L = addOrderOf q := by
      rw [Nat.card_zmultiples]
    have htopcard : Nat.card ↥(⊤ : AddSubgroup Q) = Nat.card Q :=
      Nat.card_congr (AddSubgroup.topEquiv.toEquiv)
    rw [← htopcard, ← hL_top, hcardL, hord]
  have hp_dvd_m : p ∣ m := by
    have _ : Fintype Q := Fintype.ofFinite Q
    obtain ⟨q, hq_ne⟩ : ∃ q : Q, q ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 : Fintype.card Q ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b; rw [hall a, hall b]
      rw [Nat.card_eq_fintype_card] at hQgt1
      omega
    have hm_q : m • q = 0 := by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective H₁' q
      rw [← map_nsmul]
      have hy0 : m • y = 0 := Subtype.ext (ht y.1)
      rw [hy0, map_zero]
    have hord_dvd_m : addOrderOf q ∣ m := addOrderOf_dvd_of_nsmul_eq_zero hm_q
    have hord_dvd_p : addOrderOf q ∣ p := by
      rw [← hQcard_eq, Nat.card_eq_fintype_card]
      exact addOrderOf_dvd_card (x := q)
    have hord_ne1 : addOrderOf q ≠ 1 := by
      intro h1
      have h0 : addOrderOf q • q = 0 := addOrderOf_nsmul_eq_zero q
      rw [h1, one_nsmul] at h0
      exact hq_ne h0
    have hord_eq_p : addOrderOf q = p := (hp.eq_one_or_self_of_dvd _ hord_dvd_p).resolve_left hord_ne1
    rwa [← hord_eq_p]
  exact ⟨H₁, p, hH₁lt, hp, hp_dvd_m, by rw [hlag', hQcard_eq]⟩

/-- Descending to a subgroup `H ≤ H₀` with `|H| ≤ N` and `[H₀ : H] ≤ p_max(m) * |H₀| / N`
    whenever `N ≥ 1` and `|H₀| > N`. -/
lemma exists_descended_subgroup {m : ℕ} (hm : 2 ≤ m)
    {G : Type*} [AddCommGroup G] [Fintype G] (ht : IsTorsion m G)
    (H₀ : AddSubgroup G) (N : ℕ) (hN : 1 ≤ N) :
    ∃ H : AddSubgroup G, H ≤ H₀ ∧ Nat.card ↥H ≤ N ∧
      Nat.card ↥H ∣ Nat.card ↥H₀ ∧
      (Nat.card ↥H₀ : ℝ) / (Nat.card ↥H : ℝ) ≤
        max 1 ((maxPrimeDivisor m : ℝ) * (Nat.card ↥H₀ : ℝ) / (N : ℝ)) := by
  classical
  -- Strong induction on |H₀|
  suffices h : ∀ (k : ℕ) (K : AddSubgroup G), Nat.card ↥K = k →
      ∃ H : AddSubgroup G, H ≤ K ∧ Nat.card ↥H ≤ N ∧
        Nat.card ↥H ∣ Nat.card ↥K ∧
        (Nat.card ↥K : ℝ) / (Nat.card ↥H : ℝ) ≤
          max 1 ((maxPrimeDivisor m : ℝ) * (Nat.card ↥K : ℝ) / (N : ℝ)) from
    h (Nat.card ↥H₀) H₀ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro K hKk
    by_cases hle : Nat.card ↥K ≤ N
    · refine ⟨K, le_refl K, hle, dvd_refl _, ?_⟩
      have hpos : (0 : ℝ) < (Nat.card ↥K : ℝ) := Nat.cast_pos.mpr Nat.card_pos
      rw [div_self (ne_of_gt hpos)]
      exact le_max_left _ _
    · have hgt1 : 1 < Nat.card ↥K := by omega
      obtain ⟨K₁, p, hK₁lt, hp, hp_dvd, hcard_eq⟩ := exists_prime_index_subgroup hm ht K hgt1
      have hK₁pos : 0 < Nat.card ↥K₁ := Nat.card_pos
      have hK₁lt_k : Nat.card ↥K₁ < k := by
        rw [← hKk, hcard_eq]
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      by_cases hK₁le : Nat.card ↥K₁ ≤ N
      · refine ⟨K₁, hK₁lt.le, hK₁le, ⟨p, by rw [hcard_eq, mul_comm]⟩, ?_⟩
        have hpos1 : (0 : ℝ) < (Nat.card ↥K₁ : ℝ) := Nat.cast_pos.mpr hK₁pos
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hp_le : (p : ℝ) ≤ (maxPrimeDivisor m : ℝ) :=
          Nat.cast_le.mpr (prime_dvd_le_maxPrimeDivisor (by omega) hp hp_dvd)
        have hNK : (N : ℝ) < (Nat.card ↥K : ℝ) := Nat.cast_lt.mpr (by omega)
        have hdiv : (Nat.card ↥K : ℝ) / (Nat.card ↥K₁ : ℝ) = (p : ℝ) := by
          rw [hcard_eq, Nat.cast_mul]
          field_simp [ne_of_gt hpos1]
        rw [hdiv]
        refine le_trans ?_ (le_max_right _ _)
        rw [le_div_iff₀ hNpos]
        have h1 : (p : ℝ) * (N : ℝ) ≤ (maxPrimeDivisor m : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hp_le (le_of_lt hNpos)
        have h2 : (maxPrimeDivisor m : ℝ) * (N : ℝ) ≤
            (maxPrimeDivisor m : ℝ) * (Nat.card ↥K : ℝ) :=
          mul_le_mul_of_nonneg_left (le_of_lt hNK) (Nat.cast_nonneg _)
        linarith
      · obtain ⟨H, hHK₁, hHN, hHdvd, hratio⟩ := ih (Nat.card ↥K₁) hK₁lt_k K₁ rfl
        have hK₁gtN : (N : ℝ) < (Nat.card ↥K₁ : ℝ) := Nat.cast_lt.mpr (by omega)
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpmax1 : (1 : ℝ) ≤ (maxPrimeDivisor m : ℝ) :=
          Nat.one_le_cast.mpr (maxPrimeDivisor_pos hm)
        have hmax_eq : max 1 ((maxPrimeDivisor m : ℝ) * (Nat.card ↥K₁ : ℝ) / (N : ℝ)) =
            (maxPrimeDivisor m : ℝ) * (Nat.card ↥K₁ : ℝ) / (N : ℝ) := by
          apply max_eq_right
          rw [one_le_div hNpos]
          nlinarith
        rw [hmax_eq] at hratio
        refine ⟨H, hHK₁.trans hK₁lt.le, hHN, hHdvd.trans ⟨p, by rw [hcard_eq, mul_comm]⟩, ?_⟩
        refine le_trans ?_ (le_max_right _ _)
        have hHpos : (0 : ℝ) < (Nat.card ↥H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
        rw [hcard_eq, Nat.cast_mul, mul_div_assoc]
        calc (p : ℝ) * ((Nat.card ↥K₁ : ℝ) / (Nat.card ↥H : ℝ))
            ≤ (p : ℝ) * ((maxPrimeDivisor m : ℝ) * (Nat.card ↥K₁ : ℝ) / (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
          _ = (maxPrimeDivisor m : ℝ) * ((p : ℝ) * (Nat.card ↥K₁ : ℝ)) / (N : ℝ) := by ring

/-- Pointwise sumset `A + A` as a `Finset G`. -/
def sumsetFinset {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Finset G :=
  (A ×ˢ A).image (fun xy => xy.1 + xy.2)

/-- Pointwise difference set `A - A` as a `Finset G`. -/
def diffsetFinset {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Finset G :=
  (A ×ˢ A).image (fun xy => xy.1 - xy.2)

/-- Covering bound from a KL cap: if `A ⊆ G` is nonempty with `|A - A| ≤ K |A|` (or `|A + A| ≤ K |A|`),
    then `A` is covered by at most `p_max(m) * K^{1 + b}` cosets of a subgroup `H ≤ G` with `|H| ≤ |A|`. -/
theorem covering_of_kl_bound {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb0 : 0 ≤ b)
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (ht : IsTorsion m G)
    (A : Finset G) (hA : A.Nonempty) (K : ℝ) (hsign : Bool)
    (hdouble : ((if hsign then sumsetFinset A else diffsetFinset A).card : ℝ) ≤ K * (A.card : ℝ))
    (hkl : subgroupKL (FinLaw.uniform A hA) ≤
      b * (shannonH (if hsign then (FinLaw.uniform A hA).convAdd (FinLaw.uniform A hA)
                     else (FinLaw.uniform A hA).convSub (FinLaw.uniform A hA)) -
           shannonH (FinLaw.uniform A hA))) :
    ∃ (H : AddSubgroup G) (T : Finset G),
      Nat.card ↥H ≤ A.card ∧
      A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
      (T.card : ℝ) ≤ (maxPrimeDivisor m : ℝ) * K ^ (1 + b) := by
  classical
  set P := FinLaw.uniform A hA
  set S_op := if hsign then sumsetFinset A else diffsetFinset A
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hS_ne : S_op.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    by_cases hs : hsign
    · subst hs
      exact ⟨a + a, Finset.mem_image.mpr ⟨(a, a), Finset.mk_mem_product ha ha, rfl⟩⟩
    · simp only [S_op, hs, Bool.false_eq_true, ↓reduceIte]
      exact ⟨a - a, Finset.mem_image.mpr ⟨(a, a), Finset.mk_mem_product ha ha, rfl⟩⟩
  have hA_le_S : A.card ≤ S_op.card := by
    obtain ⟨a₀, ha₀⟩ := hA
    by_cases hs : hsign
    · subst hs
      have hsub : A.image (fun a => a + a₀) ⊆ sumsetFinset A := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        exact Finset.mem_image.mpr ⟨(a, a₀), Finset.mk_mem_product ha ha₀, rfl⟩
      have hinj : (A.image (fun a => a + a₀)).card = A.card :=
        Finset.card_image_of_injective A (fun x y h => add_right_cancel h)
      have hcard := Finset.card_le_card hsub
      rw [hinj] at hcard
      exact hcard
    · have hsub : A.image (fun a => a - a₀) ⊆ diffsetFinset A := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        exact Finset.mem_image.mpr ⟨(a, a₀), Finset.mk_mem_product ha ha₀, rfl⟩
      have hinj : (A.image (fun a => a - a₀)).card = A.card :=
        Finset.card_image_of_injective A (fun x y h => sub_left_inj.mp h)
      have hcard := Finset.card_le_card hsub
      rw [hinj] at hcard
      simpa [S_op, hs] using hcard
  have hK1 : 1 ≤ K := by
    have h1 : (A.card : ℝ) ≤ (S_op.card : ℝ) := Nat.cast_le.mpr hA_le_S
    nlinarith
  have hKpos : 0 < K := lt_of_lt_of_le one_pos hK1
  -- Support of P ± P' lies inside S_op, so H(P ± P') ≤ log_2 |S_op|.
  set Q := if hsign then P.convAdd P else P.convSub P
  have hQ_supp : ∀ x : G, x ∉ S_op → Q.p x = 0 := by
    intro x hx
    by_cases hs : hsign
    · subst hs
      change (P.convAdd P).p x = 0
      rw [FinLaw.convAdd_p]
      refine Finset.sum_eq_zero (fun y _ => ?_)
      rw [FinLaw.uniform_p, FinLaw.uniform_p]
      split_ifs with h1 h2
      · exfalso
        exact hx (Finset.mem_image.mpr ⟨(x - y, y), Finset.mk_mem_product h1 h2, sub_add_cancel x y⟩)
      · ring
      · ring
      · ring
    · have hQdef : Q = P.convSub P := by simp [Q, hs]
      rw [hQdef, FinLaw.convSub_eq_convAdd_neg, FinLaw.convAdd_p]
      refine Finset.sum_eq_zero (fun y _ => ?_)
      rw [FinLaw.neg_p, FinLaw.uniform_p, FinLaw.uniform_p]
      split_ifs with h1 h2
      · exfalso
        have hmem : x ∈ diffsetFinset A :=
          Finset.mem_image.mpr ⟨(x - y, -y), Finset.mk_mem_product h1 h2, by
            simp only [sub_neg_eq_add, sub_add_cancel]⟩
        have hSdef : S_op = diffsetFinset A := by simp [S_op, hs]
        rw [hSdef] at hx
        exact hx hmem
      · ring
      · ring
      · ring
  have hHQ_le : shannonH Q ≤ Real.logb 2 (S_op.card : ℝ) := by
    have hSpos : (0 : ℝ) < (S_op.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
    have hsumQ : ∑ x ∈ S_op, Q.p x = 1 := by
      rw [← Q.sum_eq_one]
      exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hQ_supp x hx)
    let hU := FinLaw.uniform S_op hS_ne
    have hkl_ge : 0 ≤ klDiv Q.p hU.p :=
      klDiv_nonneg Q hU (fun x hx => by
        by_contra hQne
        have hxS : x ∈ S_op := by
          by_contra hnot; exact hQne (hQ_supp x hnot)
        change (FinLaw.uniform S_op hS_ne).p x = 0 at hx
        rw [FinLaw.uniform_p] at hx
        simp only [hxS, ↓reduceIte] at hx
        exact ne_of_gt (inv_pos.mpr hSpos) hx)
    have hkl_eq : klDiv Q.p hU.p = Real.logb 2 (S_op.card : ℝ) - shannonH Q := by
      have h1 : klDiv Q.p hU.p = ∑ x ∈ S_op, Q.p x * Real.logb 2 (Q.p x / hU.p x) := by
        unfold klDiv
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => by rw [hQ_supp x hx, zero_mul])
      have h2 : shannonH Q = ∑ x ∈ S_op, eta (Q.p x) := by
        unfold shannonH
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => by rw [hQ_supp x hx, eta_zero])
      rw [h1, h2]
      have hterm : ∀ x ∈ S_op, Q.p x * Real.logb 2 (Q.p x / hU.p x) =
          Q.p x * Real.logb 2 (S_op.card : ℝ) - eta (Q.p x) := by
        intro x hx
        rcases eq_or_lt_of_le (Q.nonneg x) with h0 | hpos
        · rw [← h0]; simp [eta]
        · have hUx : hU.p x = (S_op.card : ℝ)⁻¹ := by
            change (FinLaw.uniform S_op hS_ne).p x = _
            rw [FinLaw.uniform_p]; simp [hx]
          rw [hUx, div_inv_eq_mul, logb_two_mul (ne_of_gt hpos) (ne_of_gt hSpos)]
          unfold eta
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumQ, one_mul]
    linarith
  have hHP : shannonH P = Real.logb 2 (A.card : ℝ) := shannonH_uniform A hA
  have hdist_le : shannonH Q - shannonH P ≤ Real.logb 2 K := by
    have hlogS : Real.logb 2 (S_op.card : ℝ) ≤ Real.logb 2 (K * (A.card : ℝ)) :=
      logb_two_le_logb_two (Nat.cast_pos.mpr hS_ne.card_pos) hdouble
    rw [logb_two_mul (ne_of_gt hKpos) (ne_of_gt hApos)] at hlogS
    linarith
  -- Extract minimizing subgroup H₀ for subgroupKL P
  obtain ⟨H₀, hH₀⟩ := exists_subgroupKL P
  have hkl_H₀ : klObjective P H₀ ≤ b * Real.logb 2 K := by
    rw [hH₀]
    exact hkl.trans (mul_le_mul_of_nonneg_left hdist_le hb0)
  -- Express M = max_x |A ∩ (x + H₀)|
  obtain ⟨x₀, hx₀⟩ := exists_maxCosetMass P.toSubLaw H₀
  set M_set : Finset G := A.filter (fun a => a - x₀ ∈ H₀)
  have hcoset_card : ∀ x : G, cosetMass P.toSubLaw H₀ x =
      ((A.filter (fun a => a - x ∈ H₀)).card : ℝ) / (A.card : ℝ) := by
    intro x
    unfold cosetMass FinLaw.toSubLaw
    have hrew : ∑ h ∈ subgroupFinset H₀, P.p (x + h) =
        ∑ a ∈ A.filter (fun a => a - x ∈ H₀), (1 / (A.card : ℝ)) := by
      have h1 : ∑ h ∈ subgroupFinset H₀, P.p (x + h) =
          ∑ h ∈ (subgroupFinset H₀).filter (fun h => x + h ∈ A), (1 / (A.card : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        simpa [one_div] using FinLaw.uniform_p A hA (x + h)
      rw [h1]
      refine Finset.sum_bij (fun h _ => x + h) ?_ ?_ ?_ ?_
      · intro h hh
        rw [Finset.mem_filter] at hh ⊢
        refine ⟨hh.2, ?_⟩
        have hH : h ∈ H₀ := (mem_subgroupFinset H₀ h).mp hh.1
        simpa [add_sub_cancel_left] using hH
      · intro h₁ _ h₂ _ heq; exact add_left_cancel heq
      · intro a ha
        rw [Finset.mem_filter] at ha
        refine ⟨a - x, ?_, by abel⟩
        rw [Finset.mem_filter]
        refine ⟨(mem_subgroupFinset H₀ _).mpr ha.2, by simpa using ha.1⟩
      · intro _ _; rfl
    rw [hrew, Finset.sum_const, nsmul_eq_mul]
    ring
  have hM_eq : maxCosetMass P.toSubLaw H₀ = (M_set.card : ℝ) / (A.card : ℝ) := by
    rw [← hx₀, hcoset_card x₀]
  have hM_pos : 0 < (M_set.card : ℝ) := by
    have hmp := maxCosetMass_pos P.toSubLaw H₀
    rw [hM_eq] at hmp
    exact (div_pos_iff_of_pos_right hApos).mp hmp
  have hM_le_A : (M_set.card : ℝ) ≤ (A.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ A))
  have hM_le_H₀ : (M_set.card : ℝ) ≤ (Nat.card ↥H₀ : ℝ) := by
    rw [← card_subgroupFinset]
    have hsub : M_set.image (fun a => a - x₀) ⊆ subgroupFinset H₀ := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
      exact (mem_subgroupFinset H₀ _).mpr (Finset.mem_filter.mp ha).2
    have hinj : (M_set.image (fun a => a - x₀)).card = M_set.card :=
      Finset.card_image_of_injective M_set (fun a b h => sub_left_inj.mp h)
    exact Nat.cast_le.mpr (by rw [← hinj]; exact Finset.card_le_card hsub)
  -- Key exponentiated inequality: |A| * |H₀| ≤ K^b * M^2
  have hAH₀_le : (A.card : ℝ) * (Nat.card ↥H₀ : ℝ) ≤ K ^ b * (M_set.card : ℝ) ^ 2 := by
    have hH₀pos : (0 : ℝ) < (Nat.card ↥H₀ : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hlog_lhs : Real.logb 2 ((A.card : ℝ) * (Nat.card ↥H₀ : ℝ) / (M_set.card : ℝ) ^ 2) =
        klObjective P H₀ := by
      unfold klObjective
      rw [hHP, hM_eq, logb_two_div (ne_of_gt (mul_pos hApos hH₀pos)) (ne_of_gt (sq_pos_of_pos hM_pos)),
        logb_two_mul (ne_of_gt hApos) (ne_of_gt hH₀pos),
        logb_two_pow, logb_two_div (ne_of_gt hM_pos) (ne_of_gt hApos)]
      push_cast
      ring
    have hlog_rhs : Real.logb 2 (K ^ b) = b * Real.logb 2 K := by
      rw [Real.logb_rpow_eq_mul_logb_of_pos hKpos]
    have hle_log : Real.logb 2 ((A.card : ℝ) * (Nat.card ↥H₀ : ℝ) / (M_set.card : ℝ) ^ 2) ≤
        Real.logb 2 (K ^ b) := by
      rw [hlog_lhs, hlog_rhs]; exact hkl_H₀
    have hdiv_le : (A.card : ℝ) * (Nat.card ↥H₀ : ℝ) / (M_set.card : ℝ) ^ 2 ≤ K ^ b := by
      by_contra hgt
      push Not at hgt
      have hpos_r : 0 < K ^ b := Real.rpow_pos_of_pos hKpos b
      have hlt : Real.logb 2 (K ^ b) <
          Real.logb 2 ((A.card : ℝ) * (Nat.card ↥H₀ : ℝ) / (M_set.card : ℝ) ^ 2) := by
        rw [logb_two_eq, logb_two_eq]
        exact div_lt_div_of_pos_right (Real.log_lt_log hpos_r hgt) log2_pos
      linarith
    exact (div_le_iff₀ (sq_pos_of_pos hM_pos)).mp hdiv_le
  -- Pick one representative from A for each occupied coset of H₀.
  let Q₀ := G ⧸ H₀
  let occupied : Finset Q₀ := A.image (QuotientAddGroup.mk' H₀)
  have hrep : ∀ q ∈ occupied, ∃ a ∈ A, QuotientAddGroup.mk' H₀ a = q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  choose rep hrepA hrepEq using hrep
  let T₀ : Finset G := occupied.attach.image (fun q => rep q.1 q.2)
  have hT₀_card : T₀.card = occupied.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro q₁ q₂ heq
      dsimp only at heq
      apply Subtype.ext
      rw [← hrepEq q₁.1 q₁.2, ← hrepEq q₂.1 q₂.2, heq]
  have hT₀_cover : A ⊆ T₀.biUnion (fun t => (subgroupFinset H₀).image (fun h => t + h)) := by
    intro a ha
    let q : Q₀ := QuotientAddGroup.mk' H₀ a
    have hq : q ∈ occupied := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    rw [Finset.mem_biUnion]
    refine ⟨rep q hq, Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    rw [Finset.mem_image]
    have hdiff : a - rep q hq ∈ H₀ := by
      have heq : QuotientAddGroup.mk' H₀ (a - rep q hq) = 0 := by
        rw [map_sub, hrepEq q hq]; exact sub_self q
      exact (QuotientAddGroup.eq_zero_iff _).mp heq
    exact ⟨a - rep q hq, (mem_subgroupFinset H₀ _).mpr hdiff, by abel⟩
  -- Bound |T₀| * |M_set| ≤ |S_op| ≤ K * |A|
  have hT₀M_le : (T₀.card : ℝ) * (M_set.card : ℝ) ≤ K * (A.card : ℝ) := by
    let φ : {q // q ∈ occupied} × G → G :=
      fun p => if hsign then rep p.1.1 p.1.2 + p.2 else rep p.1.1 p.1.2 - p.2
    have hsub : (occupied.attach ×ˢ M_set).image φ ⊆ S_op := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨⟨q, hq⟩, a⟩, hmem, rfl⟩
      rw [Finset.mem_product] at hmem
      have haA : a ∈ A := (Finset.mem_filter.mp hmem.2).1
      by_cases hs : hsign
      · subst hs
        exact Finset.mem_image.mpr ⟨(rep q hq, a), Finset.mk_mem_product (hrepA q hq) haA, rfl⟩
      · have hSdef : S_op = diffsetFinset A := by simp [S_op, hs]
        have hφdef : φ (⟨q, hq⟩, a) = rep q hq - a := by simp [φ, hs]
        rw [hSdef, hφdef]
        exact Finset.mem_image.mpr ⟨(rep q hq, a), Finset.mk_mem_product (hrepA q hq) haA, rfl⟩
    have hinj : Set.InjOn φ ↑(occupied.attach ×ˢ M_set) := by
      rintro ⟨⟨q₁, hq₁⟩, a₁⟩ h1 ⟨⟨q₂, hq₂⟩, a₂⟩ h2 heq
      rw [Finset.mem_coe, Finset.mem_product] at h1 h2
      have ha₁H : a₁ - x₀ ∈ H₀ := (Finset.mem_filter.mp h1.2).2
      have ha₂H : a₂ - x₀ ∈ H₀ := (Finset.mem_filter.mp h2.2).2
      have hmk_a : QuotientAddGroup.mk' H₀ a₁ = QuotientAddGroup.mk' H₀ a₂ := by
        have hdiff : a₁ - a₂ ∈ H₀ := by
          have : a₁ - a₂ = (a₁ - x₀) - (a₂ - x₀) := by abel
          rw [this]; exact H₀.sub_mem ha₁H ha₂H
        exact sub_eq_zero.mp (by rw [← map_sub]; exact (QuotientAddGroup.eq_zero_iff _).mpr hdiff)
      have hqeq : q₁ = q₂ := by
        have hmk_eq := congrArg (QuotientAddGroup.mk' H₀) heq
        by_cases hs : hsign
        · simp only [φ, hs, ↓reduceIte, map_add, hrepEq q₁ hq₁, hrepEq q₂ hq₂, hmk_a] at hmk_eq
          exact add_right_cancel hmk_eq
        · simp only [φ, hs, Bool.false_eq_true, ↓reduceIte, map_sub, hrepEq q₁ hq₁, hrepEq q₂ hq₂, hmk_a] at hmk_eq
          exact sub_left_inj.mp hmk_eq
      subst hqeq
      have haeq : a₁ = a₂ := by
        by_cases hs : hsign
        · simp only [φ, hs, ↓reduceIte] at heq; exact add_left_cancel heq
        · simp only [φ, hs, Bool.false_eq_true, ↓reduceIte] at heq
          rw [sub_eq_add_neg, sub_eq_add_neg] at heq
          exact neg_inj.mp (add_left_cancel heq)
      subst haeq
      rfl
    have hcard_le : occupied.card * M_set.card ≤ S_op.card := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_attach] at h1
      exact h1
    rw [hT₀_card]
    have hcast : (occupied.card : ℝ) * (M_set.card : ℝ) ≤ (S_op.card : ℝ) := by
      exact_mod_cast hcard_le
    exact hcast.trans hdouble
  -- Descend from H₀ to H ≤ H₀ with |H| ≤ |A|
  obtain ⟨H, hHH₀, hHA, hHdvd, hratio⟩ := exists_descended_subgroup hm ht H₀ A.card hA.card_pos
  -- Split each coset of H₀ into [H₀ : H] cosets of H.
  let H' : AddSubgroup ↥H₀ := H.comap H₀.subtype
  let Q₁ := ↥H₀ ⧸ H'
  have hQ₁card : Nat.card Q₁ * Nat.card ↥H = Nat.card ↥H₀ := by
    have hcard_H' : Nat.card ↥H' = Nat.card ↥H := by
      refine Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hHH₀ y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hmul := AddSubgroup.index_mul_card H'
    rw [AddSubgroup.index_eq_card] at hmul
    rw [← hcard_H']
    exact hmul
  have _ : Fintype Q₁ := Fintype.ofFinite Q₁
  choose liftQ hliftQ using QuotientAddGroup.mk'_surjective H'
  let R : Finset G := (Finset.univ : Finset Q₁).image (fun q => (liftQ q : G))
  have hR_card : R.card ≤ Nat.card Q₁ := by
    calc R.card ≤ (Finset.univ : Finset Q₁).card := Finset.card_image_le
      _ = Nat.card Q₁ := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hH₀_split : ∀ h ∈ subgroupFinset H₀, ∃ r ∈ R, ∃ h' ∈ subgroupFinset H, h = r + h' := by
    intro h hh
    have hhH₀ : h ∈ H₀ := (mem_subgroupFinset H₀ h).mp hh
    let q : Q₁ := QuotientAddGroup.mk' H' ⟨h, hhH₀⟩
    refine ⟨(liftQ q : G), Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩, h - (liftQ q : G), ?_, by abel⟩
    have hmk : QuotientAddGroup.mk' H' (⟨h, hhH₀⟩ - liftQ q) = 0 := by
      rw [map_sub, hliftQ q]; exact sub_self q
    have hmemH' : ⟨h, hhH₀⟩ - liftQ q ∈ H' := (QuotientAddGroup.eq_zero_iff _).mp hmk
    exact (mem_subgroupFinset H _).mpr hmemH'
  let T : Finset G := (T₀ ×ˢ R).image (fun p => p.1 + p.2)
  refine ⟨H, T, hHA, ?_, ?_⟩
  · intro a ha
    have ha0 := hT₀_cover ha
    rw [Finset.mem_biUnion] at ha0 ⊢
    rcases ha0 with ⟨t, ht0, ha_img⟩
    rcases Finset.mem_image.mp ha_img with ⟨h, hh, rfl⟩
    rcases hH₀_split h hh with ⟨r, hr, h', hh', rfl⟩
    refine ⟨t + r, Finset.mem_image.mpr ⟨(t, r), Finset.mk_mem_product ht0 hr, rfl⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨h', hh', by abel⟩
  · have hT_card_le : (T.card : ℝ) ≤ (T₀.card : ℝ) * (Nat.card Q₁ : ℝ) := by
      have h1 : T.card ≤ T₀.card * R.card := by
        calc T.card ≤ (T₀ ×ˢ R).card := Finset.card_image_le
          _ = T₀.card * R.card := Finset.card_product T₀ R
      have h2 : T.card ≤ T₀.card * Nat.card Q₁ := h1.trans (Nat.mul_le_mul_left _ hR_card)
      exact_mod_cast h2
    have hHpos : (0 : ℝ) < (Nat.card ↥H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hQ₁_eq : (Nat.card Q₁ : ℝ) = (Nat.card ↥H₀ : ℝ) / (Nat.card ↥H : ℝ) := by
      have hcast : (Nat.card Q₁ : ℝ) * (Nat.card ↥H : ℝ) = (Nat.card ↥H₀ : ℝ) := by
        exact_mod_cast hQ₁card
      exact eq_div_of_mul_eq (ne_of_gt hHpos) hcast
    have hT₀_le : (T₀.card : ℝ) ≤ K * (A.card : ℝ) / (M_set.card : ℝ) :=
      (le_div_iff₀ hM_pos).mpr hT₀M_le
    have hKrpow : K ^ (1 + b) = K * K ^ b := by
      rw [Real.rpow_add hKpos, Real.rpow_one]
    rw [hKrpow]
    have hpmax_ge1 : (1 : ℝ) ≤ (maxPrimeDivisor m : ℝ) :=
      Nat.one_le_cast.mpr (maxPrimeDivisor_pos hm)
    rcases le_total ((maxPrimeDivisor m : ℝ) * (Nat.card ↥H₀ : ℝ) / (A.card : ℝ)) 1 with hcase | hcase
    · rw [max_eq_left hcase] at hratio
      have hQ₁_le1 : (Nat.card Q₁ : ℝ) ≤ 1 := by rwa [hQ₁_eq]
      have hAM_le : (A.card : ℝ) / (M_set.card : ℝ) ≤ K ^ b := by
        -- |A|/M = (|A| * |H₀| / M^2) * (M / |H₀|) ≤ K^b * 1
        have hH₀pos : (0 : ℝ) < (Nat.card ↥H₀ : ℝ) := Nat.cast_pos.mpr Nat.card_pos
        rw [div_le_iff₀ hM_pos]
        have h1 : (A.card : ℝ) * (M_set.card : ℝ) ≤ (A.card : ℝ) * (Nat.card ↥H₀ : ℝ) :=
          mul_le_mul_of_nonneg_left hM_le_H₀ (le_of_lt hApos)
        have h2 : (A.card : ℝ) * (M_set.card : ℝ) ≤ K ^ b * (M_set.card : ℝ) ^ 2 := h1.trans hAH₀_le
        have h3 : (A.card : ℝ) * (M_set.card : ℝ) ≤ (K ^ b * (M_set.card : ℝ)) * (M_set.card : ℝ) := by
          linarith [show (K ^ b * (M_set.card : ℝ)) * (M_set.card : ℝ) = K ^ b * (M_set.card : ℝ) ^ 2 by ring]
        exact le_of_mul_le_mul_right h3 hM_pos
      calc (T.card : ℝ) ≤ (T₀.card : ℝ) * (Nat.card Q₁ : ℝ) := hT_card_le
        _ ≤ (T₀.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hQ₁_le1 (Nat.cast_nonneg _)
        _ = (T₀.card : ℝ) := mul_one _
        _ ≤ K * ((A.card : ℝ) / (M_set.card : ℝ)) := by
            rw [← mul_div_assoc]; exact hT₀_le
        _ ≤ K * K ^ b := mul_le_mul_of_nonneg_left hAM_le (le_of_lt hKpos)
        _ = 1 * (K * K ^ b) := (one_mul _).symm
        _ ≤ (maxPrimeDivisor m : ℝ) * (K * K ^ b) :=
            mul_le_mul_of_nonneg_right hpmax_ge1 (mul_nonneg (le_of_lt hKpos) (Real.rpow_nonneg (le_of_lt hKpos) b))
    · rw [max_eq_right hcase] at hratio
      have hH₀M_le : (Nat.card ↥H₀ : ℝ) / (M_set.card : ℝ) ≤ K ^ b := by
        rw [div_le_iff₀ hM_pos]
        have h1 : (M_set.card : ℝ) * (Nat.card ↥H₀ : ℝ) ≤ (A.card : ℝ) * (Nat.card ↥H₀ : ℝ) :=
          mul_le_mul_of_nonneg_right hM_le_A (Nat.cast_nonneg _)
        have h2 : (Nat.card ↥H₀ : ℝ) * (M_set.card : ℝ) ≤ (K ^ b * (M_set.card : ℝ)) * (M_set.card : ℝ) := by
          linarith [show (K ^ b * (M_set.card : ℝ)) * (M_set.card : ℝ) = K ^ b * (M_set.card : ℝ) ^ 2 by ring,
            h1.trans hAH₀_le]
        exact le_of_mul_le_mul_right h2 hM_pos
      calc (T.card : ℝ) ≤ (T₀.card : ℝ) * (Nat.card Q₁ : ℝ) := hT_card_le
        _ = (T₀.card : ℝ) * ((Nat.card ↥H₀ : ℝ) / (Nat.card ↥H : ℝ)) := by rw [hQ₁_eq]
        _ ≤ (K * (A.card : ℝ) / (M_set.card : ℝ)) *
              ((maxPrimeDivisor m : ℝ) * (Nat.card ↥H₀ : ℝ) / (A.card : ℝ)) :=
            mul_le_mul hT₀_le hratio (div_nonneg (Nat.cast_nonneg _) (le_of_lt hHpos))
              (div_nonneg (mul_nonneg (le_of_lt hKpos) (le_of_lt hApos)) (le_of_lt hM_pos))
        _ = (maxPrimeDivisor m : ℝ) * (K * ((Nat.card ↥H₀ : ℝ) / (M_set.card : ℝ))) := by
            have hAne : (A.card : ℝ) ≠ 0 := ne_of_gt hApos
            rw [div_mul_div_comm]
            have hcancel : (K * (A.card : ℝ)) * ((maxPrimeDivisor m : ℝ) * (Nat.card ↥H₀ : ℝ)) /
                ((M_set.card : ℝ) * (A.card : ℝ)) =
                (K * ((maxPrimeDivisor m : ℝ) * (Nat.card ↥H₀ : ℝ))) / (M_set.card : ℝ) := by
              rw [show (K * (A.card : ℝ)) * ((maxPrimeDivisor m : ℝ) * (Nat.card ↥H₀ : ℝ)) =
                  (K * ((maxPrimeDivisor m : ℝ) * (Nat.card ↥H₀ : ℝ))) * (A.card : ℝ) by ring]
              exact mul_div_mul_right _ _ hAne
            rw [hcancel]
            ring
        _ ≤ (maxPrimeDivisor m : ℝ) * (K * K ^ b) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH₀M_le (le_of_lt hKpos))
              (Nat.cast_nonneg _)

/-- Covering theorem for difference doubling `|A - A| ≤ K |A|`. -/
theorem covering_of_klDiffCap {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : IsKLDiffCap m b)
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (ht : IsTorsion m G)
    (A : Finset G) (hA : A.Nonempty) (K : ℝ)
    (hdouble : ((diffsetFinset A).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ (H : AddSubgroup G) (T : Finset G),
      Nat.card ↥H ≤ A.card ∧
      A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
      (T.card : ℝ) ≤ (maxPrimeDivisor m : ℝ) * K ^ (1 + b) :=
  covering_of_kl_bound hm (isKLDiffCap_nonneg hm hb) ht A hA K false hdouble
    (hb.apply ht (FinLaw.uniform A hA))

/-- Covering theorem for sum doubling `|A + A| ≤ K |A|`. -/
theorem covering_of_klSumCap {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : IsKLSumCap m b)
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (ht : IsTorsion m G)
    (A : Finset G) (hA : A.Nonempty) (K : ℝ)
    (hdouble : ((sumsetFinset A).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ (H : AddSubgroup G) (T : Finset G),
      Nat.card ↥H ≤ A.card ∧
      A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
      (T.card : ℝ) ≤ (maxPrimeDivisor m : ℝ) * K ^ (1 + b) :=
  covering_of_kl_bound hm (isKLSumCap_nonneg hm hb) ht A hA K true hdouble
    (hb.apply ht (FinLaw.uniform A hA))

end Covering

end PFRShear
