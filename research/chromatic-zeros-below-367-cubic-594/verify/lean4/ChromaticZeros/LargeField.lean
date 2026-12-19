module

public import ChromaticZeros.GraphPotts
public import ChromaticZeros.TrigBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace ChromaticZeros

open Finset BigOperators
open scoped Classical

/-! ## Elementary 1D norm-integral bound via real MVT (no Bochner integrals needed) -/

lemma hasDerivAt_projDir {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (φ : ℝ)
    (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t => projDir φ (f t)) (projDir φ f') s := by
  simp_rw [projDir_eq]
  have hre : HasDerivAt (fun t => (f t).re) f'.re s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf
  have him : HasDerivAt (fun t => (f t).im) f'.im s := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf
  exact (hre.const_mul (Real.cos φ)).add (him.const_mul (Real.sin φ))

/-- If `‖f'(s)‖ ≤ g'(s)` on `[a, b]`, then `‖f(b) - f(a)‖ ≤ g(b) - g(a)`. -/
lemma norm_sub_le_of_hasDerivAt_le {f f' : ℝ → ℂ} {g g' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hf : ∀ s ∈ Set.Icc a b, HasDerivAt f (f' s) s)
    (hg : ∀ s ∈ Set.Icc a b, HasDerivAt g (g' s) s)
    (hle : ∀ s ∈ Set.Icc a b, ‖f' s‖ ≤ g' s) :
    ‖f b - f a‖ ≤ g b - g a := by
  obtain ⟨φ, hφ⟩ := exists_projDir_eq_norm (f b - f a)
  let h : ℝ → ℝ := fun s => g s - projDir φ (f s)
  have hcont : ContinuousOn h (Set.Icc a b) := fun s hs =>
    ((hg s hs).continuousAt.sub ((hasDerivAt_projDir φ (hf s hs)).continuousAt)).continuousWithinAt
  have hderiv : ∀ s ∈ interior (Set.Icc a b),
      HasDerivWithinAt h (g' s - projDir φ (f' s)) (interior (Set.Icc a b)) s := fun s hs =>
    ((hg s (interior_subset hs)).sub (hasDerivAt_projDir φ (hf s (interior_subset hs)))).hasDerivWithinAt
  have hnonneg : ∀ s ∈ interior (Set.Icc a b), 0 ≤ deriv h s := by
    intro s hs
    have hd : HasDerivAt h (g' s - projDir φ (f' s)) s :=
      (hg s (interior_subset hs)).sub (hasDerivAt_projDir φ (hf s (interior_subset hs)))
    rw [hd.deriv]
    have h1 : projDir φ (f' s) ≤ ‖f' s‖ := projDir_le_norm φ (f' s)
    have h2 : ‖f' s‖ ≤ g' s := hle s (interior_subset hs)
    linarith
  have hmono : MonotoneOn h (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
      (fun s hs => ((hg s (interior_subset hs)).sub
        (hasDerivAt_projDir φ (hf s (interior_subset hs)))).differentiableAt.differentiableWithinAt)
      hnonneg
  have hle_ab : h a ≤ h b := hmono ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩ hab
  dsimp [h] at hle_ab
  rw [← hφ, projDir_sub]
  linarith

/-! ## Section 3A: Continuous normalization and Lemma 3.1 (continuous case) -/

section ContinuousLargeField

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex `v ∈ S` is continuously eligible if its incident weight sum in `S` is `≤ B`. -/
def ContEligible (p : V → V → ℝ) (B : ℝ) (S : Finset V) (v : V) : Prop :=
  v ∈ S ∧ ∑ u ∈ S, p v u ≤ B

/-- A field `A` on `S` is continuously eligible if `A v ∈ [0, 1]` and `A v > 0` only on eligible sites. -/
def ContEligibleField (p : V → V → ℝ) (B : ℝ) (S : Finset V) (A : V → ℝ) : Prop :=
  ∀ v ∈ S, 0 ≤ A v ∧ A v ≤ 1 ∧ (0 < A v → ContEligible p B S v)

/-- Normalized field size `t = B⁻¹ ∑_{i ∈ S} A_i`. -/
noncomputable def contFieldSize (B : ℝ) (S : Finset V) (A : V → ℝ) : ℝ :=
  B⁻¹ * ∑ v ∈ S, A v

/-- Continuous pairwise interaction average `λ_v = B⁻² ∑_{i ≠ j} p_{vi} p_{vj} β_{ij}`. -/
noncomputable def contLambda (p : V → V → ℝ) (B : ℝ) (S : Finset V) (v : V) : ℝ :=
  B⁻¹ * B⁻¹ * ∑ i ∈ S.erase v, ∑ j ∈ (S.erase v).erase i, p v i * p v j * beta p i j

/-- Continuous global modulus cap `M(t) = L exp((t - T)_+)`. -/
noncomputable def contM (L T t : ℝ) : ℝ :=
  L * Real.exp (max 0 (t - T))

/-- Continuous normalized derivative `K_S(v, A) = Q_{S \ {v}}(A + N_v) / R(S, v)`. -/
noncomputable def contK (G : SimpleGraph V) (p : V → V → ℝ) (q : ℂ)
    (S : Finset V) (v : V) (A : V → ℝ) : ℂ :=
  fieldQ G p q (S.erase v) (fun u => A u + p v u) / delRatio G p q S v

omit [Fintype V] in
lemma contEligible_erase {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    {B : ℝ} {S : Finset V} {v w : V}
    (hv : ContEligible p B S v) (hvw : v ≠ w) :
    ContEligible p B (S.erase w) v := by
  refine ⟨Finset.mem_erase.mpr ⟨hvw, hv.1⟩, ?_⟩
  calc ∑ u ∈ S.erase w, p v u
      ≤ ∑ u ∈ S, p v u :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset w S) (fun u _ _ => hp.nonneg v u)
    _ ≤ B := hv.2

lemma contEligible_of_pos_weight {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    {B : ℝ} (hBD : weightedRemDeg G p ≤ B) {S : Finset V} {v w : V}
    (hv : v ∈ S.erase w) (hpos : 0 < p w v) :
    ContEligible p B (S.erase w) v := by
  have hadj : G.Adj v w := by
    by_contra hna
    have h0 : p w v = 0 := by rw [hp.symm]; exact hp.zero_of_not_adj v w hna
    linarith
  exact ⟨hv, (sum_erase_le_weightedRemDeg hp S hadj).trans hBD⟩

lemma contEligibleField_nbhd {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    {B : ℝ} (hBD : weightedRemDeg G p ≤ B) (S : Finset V) (v : V) :
    ContEligibleField p B (S.erase v) (nbhdField p v) := by
  intro u hu
  exact ⟨hp.nonneg v u, hp.le_one v u, fun hpos => contEligible_of_pos_weight hp hBD hu hpos⟩

lemma contM_le_mul_exp (L T t s : ℝ) (hL : 0 ≤ L) (hs : 0 ≤ s) :
    contM L T (t + s) ≤ contM L T t * Real.exp s := by
  unfold contM
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hL
  rw [Real.exp_le_exp]
  rcases le_max_iff.mp (le_refl (max 0 (t - T))) with _ | _ <;>
  · apply max_le
    · linarith [le_max_left (0 : ℝ) (t - T)]
    · linarith [le_max_right (0 : ℝ) (t - T)]

lemma contM_mono (L T : ℝ) (hL : 0 ≤ L) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    contM L T t₁ ≤ contM L T t₂ := by
  unfold contM
  apply mul_le_mul_of_nonneg_left _ hL
  rw [Real.exp_le_exp]
  exact max_le_max_left 0 (by linarith)

lemma contM_eq_L_of_le (L T t : ℝ) (ht : t ≤ T) : contM L T t = L := by
  unfold contM
  have : max 0 (t - T) = 0 := max_eq_left (by linarith)
  rw [this, Real.exp_zero, mul_one]

omit [Fintype V] in
lemma contLambda_nonneg {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    {B : ℝ} (hB : 0 < B) (S : Finset V) (v : V) :
    0 ≤ contLambda p B S v := by
  unfold contLambda
  apply mul_nonneg (mul_nonneg (inv_nonneg.mpr hB.le) (inv_nonneg.mpr hB.le))
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hp.nonneg v i) (hp.nonneg v j)) (hp.beta_nonneg i j)

omit [Fintype V] in
lemma contLambda_le_one {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    {B : ℝ} (hB : 0 < B) {S : Finset V} {v : V} (hv : ContEligible p B S v) :
    contLambda p B S v ≤ 1 := by
  unfold contLambda
  have hsum : ∑ i ∈ S.erase v, ∑ j ∈ (S.erase v).erase i, p v i * p v j * beta p i j ≤
      (∑ i ∈ S.erase v, p v i) * (∑ j ∈ S.erase v, p v j) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    calc ∑ j ∈ (S.erase v).erase i, p v i * p v j * beta p i j
        ≤ ∑ j ∈ (S.erase v).erase i, p v i * p v j := by
          apply Finset.sum_le_sum; intro j _
          exact mul_le_of_le_one_right (mul_nonneg (hp.nonneg v i) (hp.nonneg v j)) (hp.beta_le_one i j)
      _ ≤ ∑ j ∈ S.erase v, p v i * p v j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _)
            (fun j _ _ => mul_nonneg (hp.nonneg v i) (hp.nonneg v j))
  have hτ : ∑ i ∈ S.erase v, p v i ≤ B :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset v S)
      (fun u _ _ => hp.nonneg v u)).trans hv.2
  have hτ0 : 0 ≤ ∑ i ∈ S.erase v, p v i := Finset.sum_nonneg fun i _ => hp.nonneg v i
  have hB2 : 0 ≤ B⁻¹ * B⁻¹ := mul_nonneg (inv_nonneg.mpr hB.le) (inv_nonneg.mpr hB.le)
  calc B⁻¹ * B⁻¹ * ∑ i ∈ S.erase v, ∑ j ∈ (S.erase v).erase i, p v i * p v j * beta p i j
      ≤ B⁻¹ * B⁻¹ * ((∑ i ∈ S.erase v, p v i) * (∑ j ∈ S.erase v, p v j)) :=
        mul_le_mul_of_nonneg_left hsum hB2
    _ ≤ B⁻¹ * B⁻¹ * (B * B) := mul_le_mul_of_nonneg_left (mul_le_mul hτ hτ hτ0 hB.le) hB2
    _ = 1 := by field_simp [hB.ne']

/-- Triangle-free lower bound `λ_v ≥ τ² - τ / 6` when `B ≥ 6 p_*` (Section 5). -/
lemma contLambda_triangle_free_ge {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (htf : IsTriangleFree G)
    {B : ℝ} (hB : 0 < B) (hB6 : 6 * maxEdgeWeight G p ≤ B)
    (S : Finset V) (v : V) :
    let τ := B⁻¹ * ∑ i ∈ S.erase v, p v i
    τ ^ 2 - τ / 6 ≤ contLambda p B S v := by
  intro τ
  have hbeta : ∀ i ∈ S.erase v, ∀ j ∈ (S.erase v).erase i,
      p v i * p v j * beta p i j = p v i * p v j := by
    intro i _ j _
    by_cases h1 : G.Adj v i
    · by_cases h2 : G.Adj v j
      · have hna : ¬ G.Adj i j := htf i v j h1.symm h2
        rw [hp.beta_of_not_adj hna, mul_one]
      · rw [hp.zero_of_not_adj v j h2, mul_zero, zero_mul]
    · rw [hp.zero_of_not_adj v i h1, zero_mul, zero_mul]
  have hsum_eq : ∑ i ∈ S.erase v, ∑ j ∈ (S.erase v).erase i, p v i * p v j * beta p i j =
      (∑ i ∈ S.erase v, p v i) ^ 2 - ∑ i ∈ S.erase v, (p v i) ^ 2 := by
    have hrew : ∀ i ∈ S.erase v,
        ∑ j ∈ (S.erase v).erase i, p v i * p v j * beta p i j =
          p v i * (∑ j ∈ S.erase v, p v j) - (p v i) ^ 2 := by
      intro i hi
      rw [Finset.sum_congr rfl (hbeta i hi), ← Finset.mul_sum,
        ← Finset.add_sum_erase (S.erase v) (fun j => p v j) hi]
      ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  have hdiag : ∑ i ∈ S.erase v, (p v i) ^ 2 ≤ (B / 6) * ∑ i ∈ S.erase v, p v i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hp_le : p v i ≤ B / 6 := by linarith [le_maxEdgeWeight hp v i]
    rw [sq]
    exact mul_le_mul_of_nonneg_right hp_le (hp.nonneg v i)
  unfold contLambda
  rw [hsum_eq, mul_sub]
  have hsq : B⁻¹ * B⁻¹ * (∑ i ∈ S.erase v, p v i) ^ 2 = τ ^ 2 := by dsimp [τ]; ring
  have hB2 : 0 ≤ B⁻¹ * B⁻¹ := mul_nonneg (inv_nonneg.mpr hB.le) (inv_nonneg.mpr hB.le)
  have h2 : B⁻¹ * B⁻¹ * ∑ i ∈ S.erase v, (p v i) ^ 2 ≤ τ / 6 := by
    calc B⁻¹ * B⁻¹ * ∑ i ∈ S.erase v, (p v i) ^ 2
        ≤ B⁻¹ * B⁻¹ * ((B / 6) * ∑ i ∈ S.erase v, p v i) := mul_le_mul_of_nonneg_left hdiag hB2
      _ = τ / 6 := by dsimp [τ]; field_simp [hB.ne']
  linarith

/-- Lemma 3.1 (Continuous large-field extension): extends `contK` and `contM` from `t ≤ T`
    to all `t ≥ 0` on `S`. -/
theorem large_field_continuous {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {q : ℂ} (hq : q ≠ 0)
    {B L T : ℝ} (hB : 0 < B) (hBD : weightedRemDeg G p ≤ B)
    (hL : 1 ≤ L) (hT : 0 ≤ T)
    (S : Finset V)
    (hZ : fieldZ G p q S 0 ≠ 0)
    (hZsub : ∀ v ∈ S, fieldZ G p q (S.erase v) 0 ≠ 0)
    (hZsub2 : ∀ v ∈ S, ∀ i ∈ S.erase v, fieldZ G p q ((S.erase v).erase i) 0 ≠ 0)
    (hR : ∀ v, ContEligible p B S v →
      (B / ‖q‖) * (2 + (Real.exp 1 - 2) * contLambda p B S v) ≤ ‖delRatio G p q S v‖)
    (hMsub : ∀ v ∈ S, ∀ A, ContEligibleField p B (S.erase v) A →
      ‖fieldQ G p q (S.erase v) A‖ ≤ contM L T (contFieldSize B (S.erase v) A))
    (hKsub : ∀ v ∈ S, ∀ i, ContEligible p B (S.erase v) i → ∀ A,
      ContEligibleField p B ((S.erase v).erase i) A →
      (∀ u ∈ (S.erase v).erase i, A u ≤ beta p i u) →
      ‖contK G p q (S.erase v) i A‖ ≤
        contM L T (contFieldSize B ((S.erase v).erase i) A) / (B / ‖q‖))
    (hMsmall : ∀ A, ContEligibleField p B S A → contFieldSize B S A ≤ T →
      ‖fieldQ G p q S A‖ ≤ L) :
    (∀ v, ContEligible p B S v → ∀ A,
      ContEligibleField p B (S.erase v) A →
      (∀ u ∈ S.erase v, A u ≤ beta p v u) →
      ‖contK G p q S v A‖ ≤ contM L T (contFieldSize B (S.erase v) A) / (B / ‖q‖)) ∧
    (∀ A, ContEligibleField p B S A →
      ‖fieldQ G p q S A‖ ≤ contM L T (contFieldSize B S A)) := by
  set x : ℝ := B / ‖q‖
  have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hx : 0 < x := div_pos hB hqnorm
  -- Part 1: prove `contK` bound on `S`
  have hKS : ∀ v, ContEligible p B S v → ∀ A,
      ContEligibleField p B (S.erase v) A →
      (∀ u ∈ S.erase v, A u ≤ beta p v u) →
      ‖contK G p q S v A‖ ≤ contM L T (contFieldSize B (S.erase v) A) / x := by
    intro v hv A hA hAbeta
    set t := contFieldSize B (S.erase v) A
    let c : V → ℝ := fun i => B⁻¹ * ∑ j ∈ (S.erase v).erase i, p v j * beta p i j
    have hc_bounds : ∀ i ∈ S.erase v, 0 ≤ c i ∧ c i ≤ 1 := by
      intro i _
      constructor
      · apply mul_nonneg (inv_nonneg.mpr hB.le)
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hp.nonneg v j) (hp.beta_nonneg i j)
      · dsimp [c]
        rw [inv_mul_le_iff₀ hB, mul_one]
        calc ∑ j ∈ (S.erase v).erase i, p v j * beta p i j
            ≤ ∑ j ∈ (S.erase v).erase i, p v j :=
              Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hp.nonneg v j) (hp.beta_le_one i j)
          _ ≤ ∑ j ∈ S, p v j :=
              Finset.sum_le_sum_of_subset_of_nonneg
                ((Finset.erase_subset i _).trans (Finset.erase_subset v S))
                (fun j _ _ => hp.nonneg v j)
          _ ≤ B := hv.2
    let f : ℝ → ℂ := fun u => fieldQ G p q (S.erase v) (fun j => A j + u * p v j)
    let f' : ℝ → ℂ := fun u =>
      - ∑ i ∈ S.erase v, ((p v i : ℝ) : ℂ) *
        (fieldZ G p q ((S.erase v).erase i)
          (fieldOr (fun j => A j + u * p v j) (nbhdField p i)) / fieldZ G p q (S.erase v) 0)
    let g : ℝ → ℝ := fun u =>
      contM L T t * ∑ i ∈ S.erase v, (p v i / B) * (u + c i * (Real.exp u - 1 - u))
    let g' : ℝ → ℝ := fun u =>
      contM L T t * ∑ i ∈ S.erase v, (p v i / B) * (1 + c i * (Real.exp u - 1))
    have hf_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' u) u := by
      intro u _
      have hd := (hasDerivAt_fieldZ_line hp q (S.erase v) A (nbhdField p v) u).div_const
        (fieldZ G p q (S.erase v) 0)
      have hfeq : (fun x => fieldZ G p q (S.erase v) (fun w => A w + x * nbhdField p v w) /
          fieldZ G p q (S.erase v) 0) = f := rfl
      rw [hfeq] at hd
      convert hd using 1
      dsimp [f', nbhdField]
      rw [neg_div, div_eq_mul_inv, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← div_eq_mul_inv, mul_div_assoc]
    have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' u) u := by
      intro u _
      have hsum : HasDerivAt
          (fun u => ∑ i ∈ S.erase v, (p v i / B) * (u + c i * (Real.exp u - 1 - u)))
          (∑ i ∈ S.erase v, (p v i / B) * (1 + c i * (Real.exp u - 1))) u := by
        apply HasDerivAt.fun_sum
        intro i _
        have hinner : HasDerivAt (fun u => u + c i * (Real.exp u - 1 - u))
            (1 + c i * (Real.exp u - 1)) u := by
          have he : HasDerivAt (fun u => Real.exp u - 1 - u) (Real.exp u - 1) u := by
            have := ((Real.hasDerivAt_exp u).fun_sub (hasDerivAt_const u (1 : ℝ))).fun_sub (hasDerivAt_id u)
            simpa using this
          simpa using (hasDerivAt_id u).fun_add (he.const_mul (c i))
        exact hinner.const_mul (p v i / B)
      exact hsum.const_mul (contM L T t)
    have hnorm_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖f' u‖ ≤ g' u := by
      intro u hu
      dsimp [f', g']
      rw [norm_neg, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      by_cases hpvi : p v i = 0
      · simp [hpvi]
      · have hpvi_pos : 0 < p v i := lt_of_le_of_ne (hp.nonneg v i) (Ne.symm hpvi)
        have hi_elig : ContEligible p B (S.erase v) i :=
          contEligible_of_pos_weight hp hBD hi hpvi_pos
        let A' : V → ℝ := fun j => beta p i j * (A j + u * p v j)
        have hA'_elig : ContEligibleField p B ((S.erase v).erase i) A' := by
          intro j hj
          have hj_ev : j ∈ S.erase v := (Finset.mem_erase.mp hj).2
          have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
          have hAj := hA j hj_ev
          have hAj_beta : A j ≤ 1 - p v j := hAbeta j hj_ev
          have hsum_le1 : A j + u * p v j ≤ 1 := by nlinarith [hu.1, hu.2, hp.nonneg v j]
          have hsum_nn : 0 ≤ A j + u * p v j := by nlinarith [hu.1, hp.nonneg v j]
          refine ⟨mul_nonneg (hp.beta_nonneg i j) hsum_nn,
            (mul_le_of_le_one_left hsum_nn (hp.beta_le_one i j)).trans hsum_le1, fun hpos => ?_⟩
          have hsum_pos : 0 < A j + u * p v j := by
            by_contra hle; push Not at hle
            have : A' j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp.beta_nonneg i j) hle
            linarith
          by_cases hAj0 : 0 < A j
          · exact contEligible_erase hp (hAj.2.2 hAj0) hj_ne
          · have hpvj_pos : 0 < p v j := by
              by_contra hle; push Not at hle
              have : A j + u * p v j ≤ 0 := by nlinarith [hu.1, hAj.1, hle]
              linarith
            exact contEligible_erase hp (contEligible_of_pos_weight hp hBD hj_ev hpvj_pos) hj_ne
        have hA'_beta : ∀ j ∈ (S.erase v).erase i, A' j ≤ beta p i j := by
          intro j hj
          have hj_ev : j ∈ S.erase v := (Finset.mem_erase.mp hj).2
          have hAj_beta : A j ≤ 1 - p v j := hAbeta j hj_ev
          have hsum_le1 : A j + u * p v j ≤ 1 := by nlinarith [hu.1, hu.2, hp.nonneg v j]
          exact mul_le_of_le_one_right (hp.beta_nonneg i j) hsum_le1
        have hA'_size : contFieldSize B ((S.erase v).erase i) A' ≤ t + u * c i := by
          dsimp [contFieldSize, t, c, A']
          have hsplit : ∑ j ∈ (S.erase v).erase i, beta p i j * (A j + u * p v j) =
              (∑ j ∈ (S.erase v).erase i, beta p i j * A j) +
              u * (∑ j ∈ (S.erase v).erase i, p v j * beta p i j) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hsplit, mul_add]
          have h1 : B⁻¹ * ∑ j ∈ (S.erase v).erase i, beta p i j * A j ≤
              B⁻¹ * ∑ j ∈ S.erase v, A j := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hB.le)
            calc ∑ j ∈ (S.erase v).erase i, beta p i j * A j
                ≤ ∑ j ∈ (S.erase v).erase i, A j := by
                  apply Finset.sum_le_sum; intro j hj
                  have hAj := hA j (Finset.mem_erase.mp hj).2
                  exact mul_le_of_le_one_left hAj.1 (hp.beta_le_one i j)
              _ ≤ ∑ j ∈ S.erase v, A j :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _)
                    (fun j hj _ => (hA j hj).1)
          linarith
        have hfield_eq : fieldOr (fun j => A j + u * p v j) (nbhdField p i) =
            fun j => A' j + p i j := by
          funext j; dsimp [fieldOr, nbhdField, A', beta]; ring
        have hquot_eq : fieldZ G p q ((S.erase v).erase i)
              (fieldOr (fun j => A j + u * p v j) (nbhdField p i)) /
              fieldZ G p q (S.erase v) 0 =
            contK G p q (S.erase v) i A' / q := by
          rw [hfield_eq]
          unfold contK fieldQ delRatio
          have hZv := hZsub v hv.1
          have hZvi := hZsub2 v hv.1 i hi
          field_simp [hZv, hZvi, hq]
        rw [hquot_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg v i),
          norm_div]
        have hKbd := hKsub v hv.1 i hi_elig A' hA'_elig hA'_beta
        have hMbd : contM L T (contFieldSize B ((S.erase v).erase i) A') ≤
            contM L T t * Real.exp (u * c i) :=
          (contM_mono L T (by linarith) hA'_size).trans
            (contM_le_mul_exp L T t (u * c i) (by linarith) (mul_nonneg hu.1 (hc_bounds i hi).1))
        have hexp_chord : Real.exp (u * c i) ≤ 1 + c i * (Real.exp u - 1) := by
          have hc0 := (hc_bounds i hi).1
          have hc1 := (hc_bounds i hi).2
          have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ u)
            (sub_nonneg.mpr hc1) hc0 (by ring)
          simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
          rw [mul_comm u (c i)]; linarith
        have hpx : p v i / ‖q‖ = (p v i / B) * x := by dsimp [x]; field_simp [hB.ne', hqnorm.ne']
        calc p v i * (‖contK G p q (S.erase v) i A'‖ / ‖q‖)
            = (p v i / ‖q‖) * ‖contK G p q (S.erase v) i A'‖ := by ring
          _ ≤ (p v i / ‖q‖) * (contM L T (contFieldSize B ((S.erase v).erase i) A') / x) :=
              mul_le_mul_of_nonneg_left hKbd (div_nonneg (hp.nonneg v i) hqnorm.le)
          _ = (p v i / B) * contM L T (contFieldSize B ((S.erase v).erase i) A') := by
              rw [hpx]; field_simp [hx.ne']
          _ ≤ (p v i / B) * (contM L T t * Real.exp (u * c i)) :=
              mul_le_mul_of_nonneg_left hMbd (div_nonneg (hp.nonneg v i) hB.le)
          _ ≤ (p v i / B) * (contM L T t * (1 + c i * (Real.exp u - 1))) := by
              apply mul_le_mul_of_nonneg_left _ (div_nonneg (hp.nonneg v i) hB.le)
              exact mul_le_mul_of_nonneg_left hexp_chord (by unfold contM; positivity)
          _ = contM L T t * ((p v i / B) * (1 + c i * (Real.exp u - 1))) := by ring
    have hmvt := norm_sub_le_of_hasDerivAt_le (zero_le_one : (0 : ℝ) ≤ 1) hf_deriv hg_deriv hnorm_le
    have hg0 : g 0 = 0 := by simp [g]
    have hf0 : ‖f 0‖ ≤ contM L T t := by
      have h1 : f 0 = fieldQ G p q (S.erase v) A := by simp [f]
      rw [h1]; exact hMsub v hv.1 A hA
    have hf1_eq : f 1 = fieldQ G p q (S.erase v) (fun j => A j + p v j) := by simp [f]
    have hsum_c : ∑ i ∈ S.erase v, (p v i / B) * c i = contLambda p B S v := by
      dsimp [c, contLambda]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp only [div_eq_mul_inv]; ring
    have hsum_tau : ∑ i ∈ S.erase v, p v i / B ≤ 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_one hB]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset v S)
        (fun j _ _ => hp.nonneg v j)).trans hv.2
    have hg1 : g 1 ≤ contM L T t * (1 + (Real.exp 1 - 2) * contLambda p B S v) := by
      dsimp [g]
      have hrew : ∑ i ∈ S.erase v, (p v i / B) * (1 + c i * (Real.exp 1 - 1 - 1)) =
          (∑ i ∈ S.erase v, p v i / B) + (Real.exp 1 - 2) * ∑ i ∈ S.erase v, (p v i / B) * c i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, hsum_c]
      apply mul_le_mul_of_nonneg_left _ (by unfold contM; positivity)
      linarith
    have hnum_le : ‖fieldQ G p q (S.erase v) (fun j => A j + p v j)‖ ≤
        contM L T t * (2 + (Real.exp 1 - 2) * contLambda p B S v) := by
      have htri : ‖f 1‖ ≤ ‖f 0‖ + ‖f 1 - f 0‖ := by
        calc ‖f 1‖ = ‖f 0 + (f 1 - f 0)‖ := by ring_nf
          _ ≤ ‖f 0‖ + ‖f 1 - f 0‖ := norm_add_le _ _
      rw [← hf1_eq]
      rw [hg0, sub_zero] at hmvt
      linarith
    have hfac_pos : 0 < 2 + (Real.exp 1 - 2) * contLambda p B S v := by
      have he2 : 2 < Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      have hlam0 := contLambda_nonneg hp hB S v
      nlinarith
    have hR_pos : 0 < ‖delRatio G p q S v‖ := lt_of_lt_of_le (mul_pos hx hfac_pos) (hR v hv)
    unfold contK
    rw [norm_div, div_le_div_iff₀ hR_pos hx]
    calc ‖fieldQ G p q (S.erase v) (fun j => A j + p v j)‖ * x
        ≤ contM L T t * (2 + (Real.exp 1 - 2) * contLambda p B S v) * x :=
          mul_le_mul_of_nonneg_right hnum_le hx.le
      _ = contM L T t * (x * (2 + (Real.exp 1 - 2) * contLambda p B S v)) := by ring
      _ ≤ contM L T t * ‖delRatio G p q S v‖ :=
          mul_le_mul_of_nonneg_left (hR v hv) (by unfold contM; positivity)
  -- Part 2: extend `contM` to all sizes `t ≥ 0` on `S`
  refine ⟨hKS, fun A hA => ?_⟩
  set t := contFieldSize B S A
  by_cases htT : t ≤ T
  · rw [contM_eq_L_of_le L T t htT]
    exact hMsmall A hA htT
  · push Not at htT
    have ht_pos : 0 < t := lt_of_le_of_lt hT htT
    let u_dir : V → ℝ := fun i => A i / t
    let f : ℝ → ℂ := fun s => fieldQ G p q S (fun i => s * u_dir i)
    let f' : ℝ → ℂ := fun s =>
      - ∑ i ∈ S, ((u_dir i : ℝ) : ℂ) *
        (fieldZ G p q (S.erase i) (fieldOr (fun j => s * u_dir j) (nbhdField p i)) / fieldZ G p q S 0)
    let g : ℝ → ℝ := fun s => L * Real.exp (s - T)
    have hf_deriv : ∀ s ∈ Set.Icc T t, HasDerivAt f (f' s) s := by
      intro s _
      have hd := (hasDerivAt_fieldZ_line hp q S 0 u_dir s).div_const (fieldZ G p q S 0)
      have hfn : (fun s => fieldZ G p q S (fun v => (0 : V → ℝ) v + s * u_dir v) / fieldZ G p q S 0) = f := by
        funext s; simp [f, fieldQ]
      rw [hfn] at hd
      convert hd using 1
      dsimp [f']
      rw [neg_div, div_eq_mul_inv, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hor : (fun v => (0 : ℝ) + s * u_dir v) = (fun v => s * u_dir v) := by
        funext v; simp
      rw [hor, ← div_eq_mul_inv, mul_div_assoc]
    have hg_deriv : ∀ s ∈ Set.Icc T t, HasDerivAt g (g s) s := by
      intro s _
      have hsub : HasDerivAt (fun s : ℝ => s - T) 1 s := by
        simpa using (hasDerivAt_id s).fun_sub (hasDerivAt_const s T)
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (s - T)) (Real.exp (s - T)) s := by
        simpa using hsub.exp
      exact hexp.const_mul L
    have hnorm_le : ∀ s ∈ Set.Icc T t, ‖f' s‖ ≤ g s := by
      intro s hs
      have hs0 : 0 ≤ s := le_trans hT hs.1
      have hst : s / t ≤ 1 := (div_le_one ht_pos).mpr hs.2
      dsimp [f']
      rw [norm_neg]
      have hterm_le : ∀ i ∈ S,
          ‖((u_dir i : ℝ) : ℂ) *
            (fieldZ G p q (S.erase i) (fieldOr (fun j => s * u_dir j) (nbhdField p i)) /
              fieldZ G p q S 0)‖ ≤ (u_dir i / B) * g s := by
        intro i hi
        by_cases hAi : A i = 0
        · simp [u_dir, hAi]
        · have hAi_pos : 0 < A i := lt_of_le_of_ne (hA i hi).1 (Ne.symm hAi)
          have hi_elig : ContEligible p B S i := (hA i hi).2.2 hAi_pos
          let A' : V → ℝ := fun j => beta p i j * (s * u_dir j)
          have hA'_elig : ContEligibleField p B (S.erase i) A' := by
            intro j hj
            have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
            have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
            have hAj := hA j hjS
            have hsAj0 : 0 ≤ s * u_dir j := mul_nonneg hs0 (div_nonneg hAj.1 ht_pos.le)
            have hsAj1 : s * u_dir j ≤ 1 := by
              have : s * u_dir j = (s / t) * A j := by dsimp [u_dir]; ring
              rw [this]; nlinarith [div_nonneg hs0 ht_pos.le]
            refine ⟨mul_nonneg (hp.beta_nonneg i j) hsAj0,
              (mul_le_of_le_one_left hsAj0 (hp.beta_le_one i j)).trans hsAj1, fun hpos => ?_⟩
            have hAj_pos : 0 < A j := by
              by_contra hle; push Not at hle
              have : A j = 0 := le_antisymm hle hAj.1
              simp [A', u_dir, this] at hpos
            exact contEligible_erase hp (hAj.2.2 hAj_pos) hj_ne
          have hA'_beta : ∀ j ∈ S.erase i, A' j ≤ beta p i j := by
            intro j hj
            have hAj := hA j (Finset.mem_erase.mp hj).2
            have hsAj1 : s * u_dir j ≤ 1 := by
              have : s * u_dir j = (s / t) * A j := by dsimp [u_dir]; ring
              rw [this]; nlinarith [div_nonneg hs0 ht_pos.le]
            exact mul_le_of_le_one_right (hp.beta_nonneg i j) hsAj1
          have hA'_size : contFieldSize B (S.erase i) A' ≤ s := by
            dsimp [contFieldSize, A', u_dir]
            calc B⁻¹ * ∑ j ∈ S.erase i, beta p i j * (s * (A j / t))
                ≤ B⁻¹ * ∑ j ∈ S.erase i, s * (A j / t) := by
                  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hB.le)
                  apply Finset.sum_le_sum; intro j hj
                  have hAj := hA j (Finset.mem_erase.mp hj).2
                  exact mul_le_of_le_one_left (mul_nonneg hs0 (div_nonneg hAj.1 ht_pos.le))
                    (hp.beta_le_one i j)
              _ ≤ B⁻¹ * ∑ j ∈ S, s * (A j / t) := by
                  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hB.le)
                  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i S)
                    (fun j hj _ => mul_nonneg hs0 (div_nonneg (hA j hj).1 ht_pos.le))
              _ = (s / t) * (B⁻¹ * ∑ j ∈ S, A j) := by
                  simp_rw [div_eq_mul_inv]
                  rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
              _ = s := by
                  change (s / t) * t = s
                  field_simp [ht_pos.ne']
          have hfield_eq : fieldOr (fun j => s * u_dir j) (nbhdField p i) =
              fun j => A' j + p i j := by
            funext j; dsimp [fieldOr, nbhdField, A', beta]; ring
          have hquot : fieldZ G p q (S.erase i) (fieldOr (fun j => s * u_dir j) (nbhdField p i)) /
              fieldZ G p q S 0 = contK G p q S i A' / q := by
            rw [hfield_eq]
            unfold contK fieldQ delRatio
            have hZi := hZsub i hi
            field_simp [hZ, hZi, hq]
          rw [hquot, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg hAi_pos.le ht_pos.le), norm_div]
          have hKbd := hKS i hi_elig A' hA'_elig hA'_beta
          have hMbd : contM L T (contFieldSize B (S.erase i) A') ≤ g s := by
            refine (contM_mono L T (by linarith) hA'_size).trans (le_of_eq ?_)
            dsimp [contM, g]
            rw [max_eq_right (sub_nonneg.mpr hs.1)]
          calc u_dir i * (‖contK G p q S i A'‖ / ‖q‖)
              ≤ u_dir i * ((contM L T (contFieldSize B (S.erase i) A') / x) / ‖q‖) := by
                apply mul_le_mul_of_nonneg_left _ (div_nonneg hAi_pos.le ht_pos.le)
                exact div_le_div_of_nonneg_right hKbd hqnorm.le
            _ ≤ u_dir i * ((g s / x) / ‖q‖) := by
                apply mul_le_mul_of_nonneg_left _ (div_nonneg hAi_pos.le ht_pos.le)
                exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hMbd hx.le) hqnorm.le
            _ = (u_dir i / B) * g s := by
                dsimp [x]; field_simp [hB.ne', hqnorm.ne']
      calc ‖∑ i ∈ S, ((u_dir i : ℝ) : ℂ) *
              (fieldZ G p q (S.erase i) (fieldOr (fun j => s * u_dir j) (nbhdField p i)) /
                fieldZ G p q S 0)‖
          ≤ ∑ i ∈ S, ‖((u_dir i : ℝ) : ℂ) *
              (fieldZ G p q (S.erase i) (fieldOr (fun j => s * u_dir j) (nbhdField p i)) /
                fieldZ G p q S 0)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ S, (u_dir i / B) * g s := Finset.sum_le_sum hterm_le
        _ = (B⁻¹ * ∑ i ∈ S, A i) / t * g s := by
            rw [← Finset.sum_mul]
            dsimp [u_dir]
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
        _ = g s := by
            change t / t * g s = g s
            rw [div_self ht_pos.ne', one_mul]
    have hmvt := norm_sub_le_of_hasDerivAt_le htT.le hf_deriv hg_deriv hnorm_le
    have hfT : ‖f T‖ ≤ L := by
      apply hMsmall (fun i => T * u_dir i)
      · intro i hi
        have hAi := hA i hi
        have hT_le : T * u_dir i ≤ A i := by
          have : T * u_dir i = (T / t) * A i := by dsimp [u_dir]; ring
          rw [this]
          exact mul_le_of_le_one_left hAi.1 ((div_le_one ht_pos).mpr htT.le)
        refine ⟨mul_nonneg hT (div_nonneg hAi.1 ht_pos.le), hT_le.trans hAi.2.1, fun hpos => ?_⟩
        have hAi_pos : 0 < A i := by
          by_contra hle; push Not at hle
          have : A i = 0 := le_antisymm hle hAi.1
          simp [u_dir, this] at hpos
        exact hAi.2.2 hAi_pos
      · dsimp [contFieldSize, u_dir]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        have : B⁻¹ * (T * ((∑ i ∈ S, A i) * t⁻¹)) = T * ((B⁻¹ * ∑ i ∈ S, A i) / t) := by
          rw [div_eq_mul_inv]; ring
        rw [this]
        change T * (t / t) ≤ T
        rw [div_self ht_pos.ne', mul_one]
    have hft_eq : f t = fieldQ G p q S A := by
      dsimp [f, u_dir]; unfold fieldQ
      congr 1; apply fieldZ_depends_on_S; intro v _; field_simp [ht_pos.ne']
    have hgT : g T = L := by simp [g]
    have hgt : g t = contM L T t := by
      dsimp [g, contM]; rw [max_eq_right (sub_nonneg.mpr htT.le)]
    have htri : ‖f t‖ ≤ ‖f T‖ + ‖f t - f T‖ := by
      calc ‖f t‖ = ‖f T + (f t - f T)‖ := by ring_nf
        _ ≤ ‖f T‖ + ‖f t - f T‖ := norm_add_le _ _
    rw [hft_eq] at htri hmvt
    rw [hgT, hgt] at hmvt
    linarith

end ContinuousLargeField

/-! ## Universal permutation pair-averaging lemma -/

section PermAvg

/-- Uniform averaging of a pair function over all permutations of a finite type `α` of size `≥ 2`. -/
lemma perm_pair_avg {α : Type*} [Fintype α] [DecidableEq α]
    (F : α → α → ℝ) {j t : α} (hjt : j ≠ t) :
    ((Fintype.card (Equiv.Perm α) : ℝ))⁻¹ * ∑ π : Equiv.Perm α, F (π j) (π t) =
      (((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ))⁻¹ *
        ∑ a : α, ∑ c ∈ Finset.univ.erase a, F a c := by
  let fiber (a c : α) : Finset (Equiv.Perm α) :=
    Finset.univ.filter (fun π : Equiv.Perm α => π j = a ∧ π t = c)
  -- For any two distinct ordered pairs `(a₁, c₁)` and `(a₂, c₂)`, their fibers have equal cardinality
  have hfiber_eq : ∀ a₁ c₁ a₂ c₂ : α, a₁ ≠ c₁ → a₂ ≠ c₂ →
      (fiber a₁ c₁).card = (fiber a₂ c₂).card := by
    intro a₁ c₁ a₂ c₂ h1 h2
    let σ₁ : Equiv.Perm α := Equiv.swap a₁ a₂
    let σ₂ : Equiv.Perm α := Equiv.swap (σ₁ c₁) c₂
    let σ : Equiv.Perm α := σ₁.trans σ₂
    have hσa : σ a₁ = a₂ := by
      have hne1 : σ₁ c₁ ≠ a₂ := by
        intro heq; apply h1
        have : σ₁ c₁ = σ₁ a₁ := by simpa [σ₁] using heq
        exact (σ₁.injective this).symm
      dsimp [σ, σ₂, σ₁]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne1.symm h2]
    have hσc : σ c₁ = c₂ := by
      dsimp [σ, σ₂]; rw [Equiv.swap_apply_left]
    refine Finset.card_nbij (fun π : Equiv.Perm α => π.trans σ) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_coe, Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp [hπ.2.1, hσa]
      · simp [hπ.2.2, hσc]
    · intro π₁ _ π₂ _ heq
      ext x
      have := congrArg (fun τ : Equiv.Perm α => σ.symm (τ x)) heq
      simpa using this
    · intro π hπ
      rw [Finset.mem_coe, Finset.mem_filter] at hπ
      refine ⟨π.trans σ.symm, ?_, by ext x; simp⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp [hπ.2.1, ← hσa]
      · simp [hπ.2.2, ← hσc]
  set K : ℕ := (fiber j t).card
  have hcard_all : ∀ a : α, ∀ c ∈ Finset.univ.erase a, (fiber a c).card = K := fun a c hc =>
    hfiber_eq a c j t (Finset.mem_erase.mp hc).1.symm hjt
  -- Partition `Equiv.Perm α` by `(π j, π t)`
  let pairs : Finset (α × α) := (Finset.univ ×ˢ Finset.univ).filter (fun p : α × α => p.1 ≠ p.2)
  have hmap : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm α)), (π j, π t) ∈ pairs := by
    intro π _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun h => hjt (π.injective h)⟩
  have hsum_split : ∑ π : Equiv.Perm α, F (π j) (π t) =
      (K : ℝ) * ∑ a : α, ∑ c ∈ Finset.univ.erase a, F a c := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm α => (π j, π t)) hmap]
    have hinner : ∀ ac ∈ pairs,
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm α => (π j, π t) = ac), F (π j) (π t) =
          (K : ℝ) * F ac.1 ac.2 := by
      intro ac hac
      have hne : ac.1 ≠ ac.2 := (Finset.mem_filter.mp hac).2
      have hfilt_eq : Finset.univ.filter (fun π : Equiv.Perm α => (π j, π t) = ac) = fiber ac.1 ac.2 := by
        ext π; simp [fiber, Prod.ext_iff]
      rw [hfilt_eq]
      have hconst : ∀ π ∈ fiber ac.1 ac.2, F (π j) (π t) = F ac.1 ac.2 := by
        intro π hπ
        rw [Finset.mem_filter] at hπ
        rw [hπ.2.1, hπ.2.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        hfiber_eq ac.1 ac.2 j t hne hjt]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    congr 1
    -- Rewrite `∑ ac ∈ pairs, F ac.1 ac.2` as `∑ a, ∑ c ∈ univ.erase a, F a c`
    have hpairs_eq : ∑ ac ∈ pairs, F ac.1 ac.2 =
        ∑ a : α, ∑ c ∈ Finset.univ.erase a, F a c := by
      have h1 : ∑ ac ∈ pairs, F ac.1 ac.2 =
          ∑ ac ∈ (Finset.univ ×ˢ Finset.univ : Finset (α × α)),
            if ac.1 ≠ ac.2 then F ac.1 ac.2 else 0 := by
        rw [Finset.sum_filter]
      rw [h1, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext c; simp [ne_comm]
    exact hpairs_eq
  -- Compute `card (Equiv.Perm α) = K * (card α * (card α - 1))` by taking `F = 1`
  have hcard_total : (Fintype.card (Equiv.Perm α) : ℝ) =
      (K : ℝ) * ((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ) := by
    have h1 := Finset.sum_fiberwise_of_maps_to (f := fun _ : Equiv.Perm α => (1 : ℝ))
      (g := fun π : Equiv.Perm α => (π j, π t)) hmap
    have hL : ∑ π : Equiv.Perm α, (1 : ℝ) = (Fintype.card (Equiv.Perm α) : ℝ) := by simp
    rw [hL] at h1
    rw [← h1]
    have hinner : ∀ ac ∈ pairs,
        ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm α => (π j, π t) = ac), (1 : ℝ) = (K : ℝ) := by
      intro ac hac
      have hne : ac.1 ≠ ac.2 := (Finset.mem_filter.mp hac).2
      have hfilt_eq : Finset.univ.filter (fun π : Equiv.Perm α => (π j, π t) = ac) = fiber ac.1 ac.2 := by
        ext π; simp [fiber, Prod.ext_iff]
      rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul, mul_one, hfiber_eq ac.1 ac.2 j t hne hjt]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hpairs_card : pairs.card = Fintype.card α * (Fintype.card α - 1) := by
      have hsum : (pairs.card : ℕ) = ∑ a : α, (Finset.univ.erase a).card := by
        have h1 : pairs.card = ∑ ac ∈ (Finset.univ ×ˢ Finset.univ : Finset (α × α)),
            if ac.1 ≠ ac.2 then 1 else 0 := by
          simp [pairs, Finset.card_filter]
        rw [h1, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.card_filter]
        congr 1; ext c; simp [ne_comm]
      rw [hsum]
      have hconst : ∀ a : α, (Finset.univ.erase a).card = Fintype.card α - 1 := fun a => by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
      rw [Finset.sum_congr rfl (fun a _ => hconst a), Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact_mod_cast hpairs_card
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have hperm_pos : 0 < Fintype.card (Equiv.Perm α) := Fintype.card_pos_iff.mpr ⟨Equiv.refl α⟩
    have hK_ne : K ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, zero_mul] at hcard_total
      have : (0 : ℝ) < (Fintype.card (Equiv.Perm α) : ℝ) := by exact_mod_cast hperm_pos
      linarith
    exact_mod_cast Nat.pos_of_ne_zero hK_ne
  rw [hsum_split, hcard_total, mul_inv]
  have hre : (K : ℝ)⁻¹ * ((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ)⁻¹ *
      ((K : ℝ) * ∑ a : α, ∑ c ∈ Finset.univ.erase a, F a c) =
      ((K : ℝ)⁻¹ * (K : ℝ)) * (((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ)⁻¹ *
        ∑ a : α, ∑ c ∈ Finset.univ.erase a, F a c) := by ring
  rw [hre, inv_mul_cancel₀ hK_pos.ne', one_mul]

end PermAvg

/-! ## Section 3B: Discrete normalization and Lemma 3.1 (discrete overlap-saving case) -/

section DiscreteLargeField

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex `v ∈ S` is discretely eligible if its ambient degree in `S` is `≤ d`. -/
def DiscEligible (G : SimpleGraph V) (d : ℕ) (S : Finset V) (v : V) : Prop :=
  v ∈ S ∧ (S.filter (G.Adj v)).card ≤ d

/-- Indicator field `1_U` of a binary site subset `U : Finset V`. -/
def indField (U : Finset V) : V → ℝ := fun v => if v ∈ U then 1 else 0

/-- A subset `U ⊆ S` is a discretely eligible binary support in `S`. -/
def DiscEligibleSet (G : SimpleGraph V) (d : ℕ) (S U : Finset V) : Prop :=
  U ⊆ S ∧ ∀ v ∈ U, DiscEligible G d S v

/-- Discrete global modulus cap `M_k = L (1 + b)^{(k - K_T)_+}`. -/
noncomputable def discM (L b : ℝ) (KT k : ℕ) : ℝ :=
  L * (1 + b) ^ (k - KT)

/-- Discrete pairwise interaction average `λ_v = [d(d - 1)]⁻¹ ∑_{i ≠ j} p_{vi} p_{vj} β_{ij}`. -/
noncomputable def discLambda (p : V → V → ℝ) (d : ℕ) (S : Finset V) (v : V) : ℝ :=
  ((d * (d - 1) : ℕ) : ℝ)⁻¹ *
    ∑ i ∈ S.erase v, ∑ j ∈ (S.erase v).erase i, p v i * p v j * beta p i j

/-- Discrete normalized derivative `K_S(v, U) = Q_{S \ {v}}(1_U ∨ N_v) / R(S, v)`. -/
noncomputable def discK (G : SimpleGraph V) (p : V → V → ℝ) (q : ℂ)
    (S : Finset V) (v : V) (U : Finset V) : ℂ :=
  fieldQ G p q (S.erase v) (fieldOr (indField U) (nbhdField p v)) / delRatio G p q S v

omit [Fintype V] in
lemma discEligible_erase {G : SimpleGraph V} {d : ℕ} {S : Finset V} {v w : V}
    (hv : DiscEligible G d S v) (hvw : v ≠ w) :
    DiscEligible G d (S.erase w) v := by
  refine ⟨Finset.mem_erase.mpr ⟨hvw, hv.1⟩, ?_⟩
  exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset w S))).trans hv.2

lemma discEligible_of_adj_erase {G : SimpleGraph V} {d : ℕ} (hdeg : HasMaxDegLe G (d + 1))
    {S : Finset V} {v w : V} (hv : v ∈ S.erase w) (hadj : G.Adj w v) :
    DiscEligible G d (S.erase w) v := by
  refine ⟨hv, ?_⟩
  have hsub : (S.erase w).filter (G.Adj v) ⊆ (G.neighborFinset v).erase w := by
    intro u hu
    rw [Finset.mem_filter, Finset.mem_erase] at hu
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨hu.1.1, hu.2⟩
  have hwmem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hadj.symm
  have hcard : ((G.neighborFinset v).erase w).card ≤ d := by
    rw [Finset.card_erase_of_mem hwmem]
    have := hdeg v
    omega
  exact (Finset.card_le_card hsub).trans hcard

lemma discM_mono {L b : ℝ} {KT : ℕ} (hL : 0 ≤ L) (hb : 0 ≤ b) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    discM L b KT k₁ ≤ discM L b KT k₂ := by
  unfold discM
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.sub_le_sub_right h KT)) hL

lemma discM_add_le {L b : ℝ} {KT : ℕ} (hL : 0 ≤ L) (hb : 0 ≤ b) (k j : ℕ) :
    discM L b KT (k + j) ≤ discM L b KT k * (1 + b) ^ j := by
  unfold discM
  rw [mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) hL

lemma discM_eq_L_of_le {L b : ℝ} {KT k : ℕ} (hk : k ≤ KT) : discM L b KT k = L := by
  unfold discM
  rw [Nat.sub_eq_zero_of_le hk, pow_zero, mul_one]

lemma discM_succ_of_ge {L b : ℝ} {KT k : ℕ} (hk : KT ≤ k) :
    discM L b KT (k + 1) = (1 + b) * discM L b KT k := by
  unfold discM
  have h1 : k + 1 - KT = (k - KT) + 1 := by omega
  rw [h1, pow_succ]; ring

omit [Fintype V] in
lemma discLambda_nonneg {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    (d : ℕ) (S : Finset V) (v : V) :
    0 ≤ discLambda p d S v := by
  unfold discLambda
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hp.nonneg v i) (hp.nonneg v j)) (hp.beta_nonneg i j)

omit [Fintype V] in
lemma discLambda_le_one {G : SimpleGraph V} {p : V → V → ℝ} (hp : IsAFWeight G p)
    {d : ℕ} (hd : 2 ≤ d) {S : Finset V} {v : V} (hv : DiscEligible G d S v) :
    discLambda p d S v ≤ 1 := by
  unfold discLambda
  have hdd : (0 : ℝ) < ((d * (d - 1) : ℕ) : ℝ) := by
    have : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  rw [inv_mul_le_iff₀ hdd, mul_one]
  set nbrs := (S.erase v).filter (G.Adj v)
  have hnbrs_le : nbrs.card ≤ d :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v S))).trans hv.2
  have hinner : ∀ i ∈ S.erase v,
      ∑ j ∈ (S.erase v).erase i, p v i * p v j * beta p i j =
      ∑ j ∈ nbrs.erase i, p v i * p v j * beta p i j := by
    intro i _
    symm
    apply Finset.sum_subset (Finset.erase_subset_erase i (Finset.filter_subset _ _))
    intro j hj hnot
    rw [Finset.mem_erase] at hj hnot
    have hna : ¬ G.Adj v j := fun hadj => hnot ⟨hj.1, Finset.mem_filter.mpr ⟨hj.2, hadj⟩⟩
    rw [hp.zero_of_not_adj v j hna, mul_zero, zero_mul]
  have houter : ∑ i ∈ S.erase v, ∑ j ∈ nbrs.erase i, p v i * p v j * beta p i j =
      ∑ i ∈ nbrs, ∑ j ∈ nbrs.erase i, p v i * p v j * beta p i j := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hnot
    simp only [Finset.mem_filter, hi, true_and] at hnot
    exact Finset.sum_eq_zero fun j _ => by rw [hp.zero_of_not_adj v i hnot, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl hinner, houter]
  calc ∑ i ∈ nbrs, ∑ j ∈ nbrs.erase i, p v i * p v j * beta p i j
      ≤ ∑ i ∈ nbrs, ∑ _j ∈ nbrs.erase i, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        have h12 : p v i * p v j ≤ 1 := (mul_le_of_le_one_left (hp.nonneg v j) (hp.le_one v i)).trans (hp.le_one v j)
        exact (mul_le_of_le_one_left (hp.beta_nonneg i j) h12).trans (hp.beta_le_one i j)
    _ = ((nbrs.card * (nbrs.card - 1) : ℕ) : ℝ) := by
        have h1 : ∀ i ∈ nbrs, ∑ _j ∈ nbrs.erase i, (1 : ℝ) = ((nbrs.card - 1 : ℕ) : ℝ) := by
          intro i hi; simp [Finset.card_erase_of_mem hi]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
    _ ≤ ((d * (d - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul hnbrs_le (Nat.sub_le_sub_right hnbrs_le 1)

omit [Fintype V] [DecidableEq V] in
/-- Embed any finset `N` of cardinality `≤ d` into `Fin d → Option V` padded with `none`. -/
lemma exists_padded_slots {d : ℕ} (N : Finset V) (hN : N.card ≤ d) :
    ∃ slot : Fin d → Option V,
      (∀ t₁ t₂ : Fin d, ∀ x : V, slot t₁ = some x → slot t₂ = some x → t₁ = t₂) ∧
      (∀ t : Fin d, ∀ x : V, slot t = some x → x ∈ N) ∧
      (∀ x ∈ N, ∃ t : Fin d, slot t = some x) := by
  let e : N ≃ Fin N.card := (Fintype.equivFin N).trans (finCongr (Fintype.card_coe N))
  let slot : Fin d → Option V := fun t =>
    if ht : t.val < N.card then some (e.symm ⟨t.val, ht⟩).1 else none
  refine ⟨slot, ?_, ?_, ?_⟩
  · intro t₁ t₂ x h1 h2
    dsimp [slot] at h1 h2
    split_ifs at h1 with ht1
    split_ifs at h2 with ht2
    have heq : e.symm ⟨t₁.val, ht1⟩ = e.symm ⟨t₂.val, ht2⟩ :=
      Subtype.ext (Option.some.inj (h1.trans h2.symm))
    have hfin := e.symm.injective heq
    exact Fin.ext (Fin.mk.inj hfin)
  · intro t x ht
    dsimp [slot] at ht
    split_ifs at ht with hlt
    have := Option.some.inj ht
    rw [← this]; exact (e.symm ⟨t.val, hlt⟩).2
  · intro x hx
    let idx := e ⟨x, hx⟩
    refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hN⟩, ?_⟩
    simp [slot, idx, idx.isLt]

/-- Geometric sum identity `1 + b * ∑_{j < d} (1 + b)^j = (1 + b)^d`. -/
lemma one_add_mul_geom_sum (b : ℝ) (d : ℕ) :
    1 + b * ∑ j ∈ Finset.range d, (1 + b) ^ j = (1 + b) ^ d := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, pow_succ]
    ring

/-- Bernoulli averaging bound for a fractional field `A` supported on an eligible set `T ⊆ S`. -/
lemma norm_fieldQ_le_of_support {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {q : ℂ} {d KT : ℕ} {L b : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b)
    {S T : Finset V} (hT : DiscEligibleSet G d S T)
    {A : V → ℝ} (hA01 : ∀ v ∈ T, 0 ≤ A v ∧ A v ≤ 1)
    (hAsupp : ∀ v ∈ S, v ∉ T → A v = 0)
    (hM : ∀ U : Finset V, DiscEligibleSet G d S U →
      ‖fieldQ G p q S (indField U)‖ ≤ discM L b KT U.card) :
    ‖fieldQ G p q S A‖ ≤ discM L b KT T.card := by
  rw [fieldQ_bernoulli_subset hp q S T hT.1 A]
  calc ‖∑ B ∈ T.powerset, ((∏ v ∈ T, if v ∈ B then A v else 1 - A v : ℝ) : ℂ) *
          fieldQ G p q S (fun v => if v ∈ T then (if v ∈ B then 1 else 0) else A v)‖
      ≤ ∑ B ∈ T.powerset,
          ‖((∏ v ∈ T, if v ∈ B then A v else 1 - A v : ℝ) : ℂ) *
            fieldQ G p q S (fun v => if v ∈ T then (if v ∈ B then 1 else 0) else A v)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ B ∈ T.powerset,
          (∏ v ∈ T, if v ∈ B then A v else 1 - A v) * discM L b KT T.card := by
        apply Finset.sum_le_sum
        intro B hB
        have hBT : B ⊆ T := Finset.mem_powerset.mp hB
        have hwnn : 0 ≤ ∏ v ∈ T, if v ∈ B then A v else 1 - A v := bernoulli_weights_nonneg hA01
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwnn]
        apply mul_le_mul_of_nonneg_left _ hwnn
        have hfeq : fieldQ G p q S (fun v => if v ∈ T then (if v ∈ B then 1 else 0) else A v) =
            fieldQ G p q S (indField B) := by
          unfold fieldQ; congr 1
          apply fieldZ_depends_on_S
          intro v hv
          by_cases hvT : v ∈ T
          · simp [indField, hvT]
          · have hvB : v ∉ B := fun h => hvT (hBT h)
            simp [indField, hvT, hvB, hAsupp v hv hvT]
        rw [hfeq]
        have hBelig : DiscEligibleSet G d S B :=
          ⟨hBT.trans hT.1, fun v hv => hT.2 v (hBT hv)⟩
        exact (hM B hBelig).trans (discM_mono hL hb (Finset.card_le_card hBT))
    _ = discM L b KT T.card := by
        rw [← Finset.sum_mul, bernoulli_weights_sum, one_mul]

set_option maxHeartbeats 800000 in
/-- Lemma 3.1 (Discrete overlap-saving large-field extension): extends `discK` and `discM`
    from `k ≤ K_T` to all `k : ℕ` on `S`. -/
theorem large_field_discrete {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {q : ℂ} (hq : q ≠ 0)
    {d KT : ℕ} (hd : 2 ≤ d) (hdeg : HasMaxDegLe G (d + 1))
    {a L : ℝ} (ha0 : 0 < a) (hL : 1 ≤ L)
    (S : Finset V)
    (hZ : fieldZ G p q S 0 ≠ 0)
    (hZsub : ∀ v ∈ S, fieldZ G p q (S.erase v) 0 ≠ 0)
    (hZsub2 : ∀ v ∈ S, ∀ i ∈ S.erase v, fieldZ G p q ((S.erase v).erase i) 0 ≠ 0)
    (hδ_pos : 0 < min ((1 / ((d : ℝ) - 1)) / (1 + 1 / ((d : ℝ) - 1)))
      (1 - ((1 / ‖q‖) / (1 / ((d : ℝ) - 1)) * (1 + 1 / ((d : ℝ) - 1)) ^ d) /
        (a * (1 + 1 / ((d : ℝ) - 1)))))
    (hR_a_sub : ∀ v ∈ S, ∀ i, DiscEligible G d (S.erase v) i → a ≤ ‖delRatio G p q (S.erase v) i‖)
    (hR_tail : ∀ v, DiscEligible G d S v →
      let r := 1 / ‖q‖
      let b := 1 / ((d : ℝ) - 1)
      let b1 := (r / b) * (1 + b) ^ d
      let δ := min (b / (1 + b)) (1 - b1 / (a * (1 + b)))
      let b0 := b1 - δ * r * ∑ j ∈ Finset.Ico 1 d, (1 + b) ^ j
      b0 + (b1 - b0) * discLambda p d S v ≤ ‖delRatio G p q S v‖)
    (hMsub : ∀ v ∈ S, ∀ U : Finset V, DiscEligibleSet G d (S.erase v) U →
      ‖fieldQ G p q (S.erase v) (indField U)‖ ≤ discM L (1 / ((d : ℝ) - 1)) KT U.card)
    (hMsub2 : ∀ v ∈ S, ∀ i ∈ S.erase v, ∀ U : Finset V,
      DiscEligibleSet G d ((S.erase v).erase i) U →
      ‖fieldQ G p q ((S.erase v).erase i) (indField U)‖ ≤ discM L (1 / ((d : ℝ) - 1)) KT U.card)
    (hKsub : ∀ v ∈ S, ∀ i, DiscEligible G d (S.erase v) i → ∀ U : Finset V,
      DiscEligibleSet G d ((S.erase v).erase i) U →
      ‖discK G p q (S.erase v) i U‖ ≤
        ((1 / ((d : ℝ) - 1)) / (1 / ‖q‖)) * discM L (1 / ((d : ℝ) - 1)) KT U.card)
    (hMsmall : ∀ U : Finset V, DiscEligibleSet G d S U → U.card ≤ KT →
      ‖fieldQ G p q S (indField U)‖ ≤ L) :
    (∀ v, DiscEligible G d S v → ∀ U : Finset V, DiscEligibleSet G d (S.erase v) U →
      ‖discK G p q S v U‖ ≤
        ((1 / ((d : ℝ) - 1)) / (1 / ‖q‖)) * discM L (1 / ((d : ℝ) - 1)) KT U.card) ∧
    (∀ U : Finset V, DiscEligibleSet G d S U →
      ‖fieldQ G p q S (indField U)‖ ≤ discM L (1 / ((d : ℝ) - 1)) KT U.card) := by
  set r : ℝ := 1 / ‖q‖
  set b : ℝ := 1 / ((d : ℝ) - 1)
  set b1 : ℝ := (r / b) * (1 + b) ^ d
  set δ : ℝ := min (b / (1 + b)) (1 - b1 / (a * (1 + b)))
  set b0 : ℝ := b1 - δ * r * ∑ j ∈ Finset.Ico 1 d, (1 + b) ^ j
  have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hr : 0 < r := div_pos one_pos hqnorm
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hb : 0 < b := div_pos one_pos (by linarith)
  have h1b : 0 < 1 + b := by linarith
  have hδ0 : 0 < δ := hδ_pos
  have hδ1 : δ ≤ b / (1 + b) := min_le_left _ _
  have hδ2 : δ ≤ 1 - b1 / (a * (1 + b)) := min_le_right _ _
  have hL0 : 0 ≤ L := by linarith
  -- Part 1: prove `discK` bound on `S` via random slot order + overlap saving
  have hKS : ∀ v, DiscEligible G d S v → ∀ U : Finset V, DiscEligibleSet G d (S.erase v) U →
      ‖discK G p q S v U‖ ≤ (b / r) * discM L b KT U.card := by
    intro v hv U hU
    set k := U.card
    set Mk := discM L b KT k
    have hMk0 : 0 ≤ Mk := by unfold Mk discM; positivity
    set nbrs := (S.erase v).filter (G.Adj v)
    have hnbrs_card : nbrs.card ≤ d :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v S))).trans hv.2
    obtain ⟨slot, hslot_inj, hslot_mem, hslot_surj⟩ := exists_padded_slots nbrs hnbrs_card
    -- Slot weight and pairwise interaction on `Fin d`
    let sw (idx : Fin d) : ℝ := match slot idx with | none => 0 | some x => p v x
    let pairWt (idx₁ idx₂ : Fin d) : ℝ :=
      match slot idx₁, slot idx₂ with
      | some x, some y => p v x * p v y * beta p x y
      | _, _ => 0
    -- For any permutation `π : Equiv.Perm (Fin d)`, telescope `Q_{S-v}(1_U ∨ N_v) - Q_{S-v}(1_U)`
    have hperm_bound : ∀ π : Equiv.Perm (Fin d),
        ‖fieldQ G p q (S.erase v) (fieldOr (indField U) (nbhdField p v))‖ ≤
          Mk + b * Mk + ∑ j ∈ Finset.Ico 1 d,
            b * Mk * (1 + b) ^ j *
              ((j : ℝ)⁻¹ * ∑ t : Fin j,
                if hj : j < d then
                  1 - δ * (1 - pairWt (π ⟨j, hj⟩) (π ⟨t.val, lt_trans t.isLt hj⟩))
                else 0) := by
      intro π
      let prefSet (j : ℕ) : Finset V :=
        (Finset.univ.filter (fun idx : Fin d => idx.val < j)).biUnion
          (fun idx => match slot (π idx) with | none => ∅ | some x => {x})
      let fieldAt (j : ℕ) : V → ℝ := fun x =>
        if x ∈ U then 1 else if x ∈ prefSet j then p v x else 0
      have hfield0 : fieldQ G p q (S.erase v) (fieldAt 0) = fieldQ G p q (S.erase v) (indField U) := by
        refine congrArg (· / fieldZ G p q (S.erase v) 0) (fieldZ_depends_on_S G p q _ ?_)
        intro x _; simp [fieldAt, prefSet, indField]
      have hfieldd : fieldQ G p q (S.erase v) (fieldAt d) =
          fieldQ G p q (S.erase v) (fieldOr (indField U) (nbhdField p v)) := by
        refine congrArg (· / fieldZ G p q (S.erase v) 0) (fieldZ_depends_on_S G p q _ ?_)
        intro x hx
        by_cases hxU : x ∈ U
        · simp [fieldAt, fieldOr, indField, hxU]
        · by_cases hadj : G.Adj v x
          · have hxN : x ∈ nbrs := Finset.mem_filter.mpr ⟨hx, hadj⟩
            obtain ⟨t, ht⟩ := hslot_surj x hxN
            have hxP : x ∈ prefSet d := by
              rw [Finset.mem_biUnion]
              refine ⟨π.symm t, ?_, ?_⟩
              · simp
              · simp [ht]
            simp [fieldAt, fieldOr, indField, nbhdField, hxU, hxP]
          · have hxP : x ∉ prefSet d := by
              intro hmem
              rw [Finset.mem_biUnion] at hmem
              obtain ⟨idx, _, hmem'⟩ := hmem
              cases hslot : slot (π idx) with
              | none => simp [hslot] at hmem'
              | some y =>
                simp [hslot] at hmem'
                subst hmem'
                exact hadj (Finset.mem_filter.mp (hslot_mem (π idx) x hslot)).2
            simp [fieldAt, fieldOr, indField, nbhdField, hxU, hxP, hp.zero_of_not_adj v x hadj]
      have hcard_lt : ∀ (j : ℕ), j ≤ d →
          (Finset.univ.filter (fun idx : Fin d => idx.val < j)).card = j := by
        intro j hj
        have hbij : (Finset.univ : Finset (Fin j)).card =
            (Finset.univ.filter (fun idx : Fin d => idx.val < j)).card := by
          refine Finset.card_nbij (fun t : Fin j => (⟨t.val, lt_of_lt_of_le t.isLt hj⟩ : Fin d)) ?_ ?_ ?_
          · intro t _; simp [t.isLt]
          · intro t₁ _ t₂ _ heq; dsimp at heq; exact Fin.ext (Fin.mk.inj heq)
          · intro idx hidx
            rw [Finset.mem_coe, Finset.mem_filter] at hidx
            exact ⟨⟨idx.val, hidx.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
        simpa using hbij.symm
      have hstep_pref : ∀ (j : ℕ) (hj : j ≤ d),
          (prefSet j).card ≤ j ∧
          (∀ x ∈ prefSet j, DiscEligible G d (S.erase v) x) ∧
          (∀ x ∈ prefSet j, x ∈ S.erase v) := by
        intro j hj
        refine ⟨?_, ?_, ?_⟩
        · calc (prefSet j).card
              ≤ ∑ idx ∈ Finset.univ.filter (fun idx : Fin d => idx.val < j),
                  (match slot (π idx) with | none => (∅ : Finset V) | some x => {x}).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _idx ∈ Finset.univ.filter (fun idx : Fin d => idx.val < j), 1 := by
                apply Finset.sum_le_sum; intro idx _
                cases slot (π idx) <;> simp
            _ = (Finset.univ.filter (fun idx : Fin d => idx.val < j)).card := by simp
            _ = j := hcard_lt j hj
        · intro x hx
          rw [Finset.mem_biUnion] at hx
          obtain ⟨idx, _, hx'⟩ := hx
          cases hs : slot (π idx) with
          | none => simp [hs] at hx'
          | some y =>
            simp [hs] at hx'; subst hx'
            have hyN := hslot_mem (π idx) x hs
            rw [Finset.mem_filter] at hyN
            exact discEligible_of_adj_erase hdeg hyN.1 hyN.2
        · intro x hx
          rw [Finset.mem_biUnion] at hx
          obtain ⟨idx, _, hx'⟩ := hx
          cases hs : slot (π idx) with
          | none => simp [hs] at hx'
          | some y =>
            simp [hs] at hx'; subst hx'
            exact (Finset.mem_filter.mp (hslot_mem (π idx) x hs)).1
      -- Helper: if slot `t < j` is `none`, then `(prefSet j).card ≤ j - 1`
      have hpref_card_none : ∀ (j : ℕ) (hj : j ≤ d) (t : Fin j),
          slot (π ⟨t.val, lt_of_lt_of_le t.isLt hj⟩) = none →
          (prefSet j).card ≤ j - 1 := by
        intro j hj t hnone
        let idx0 : Fin d := ⟨t.val, lt_of_lt_of_le t.isLt hj⟩
        have hidx0_mem : idx0 ∈ Finset.univ.filter (fun idx : Fin d => idx.val < j) := by
          simp [idx0, t.isLt]
        have hsub : prefSet j =
            ((Finset.univ.filter (fun idx : Fin d => idx.val < j)).erase idx0).biUnion
              (fun idx => match slot (π idx) with | none => ∅ | some x => {x}) := by
          ext x
          simp only [prefSet, Finset.mem_biUnion, Finset.mem_erase]
          constructor
          · rintro ⟨idx, hidx, hx⟩
            by_cases heq : idx = idx0
            · subst heq; simp only [idx0, hnone] at hx; exact absurd hx (Finset.notMem_empty x)
            · exact ⟨idx, ⟨heq, hidx⟩, hx⟩
          · rintro ⟨idx, ⟨_, hidx⟩, hx⟩
            exact ⟨idx, hidx, hx⟩
        rw [hsub]
        calc (((Finset.univ.filter (fun idx : Fin d => idx.val < j)).erase idx0).biUnion
                (fun idx => match slot (π idx) with | none => ∅ | some x => {x})).card
            ≤ ∑ idx ∈ (Finset.univ.filter (fun idx : Fin d => idx.val < j)).erase idx0,
                (match slot (π idx) with | none => (∅ : Finset V) | some x => {x}).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _idx ∈ (Finset.univ.filter (fun idx : Fin d => idx.val < j)).erase idx0, 1 := by
              apply Finset.sum_le_sum; intro idx _; cases slot (π idx) <;> simp
          _ = ((Finset.univ.filter (fun idx : Fin d => idx.val < j)).erase idx0).card := by simp
          _ = j - 1 := by rw [Finset.card_erase_of_mem hidx0_mem, hcard_lt j hj]
      -- Step increment formula
      let inc (j : ℕ) : ℂ :=
        fieldQ G p q (S.erase v) (fieldAt (j + 1)) - fieldQ G p q (S.erase v) (fieldAt j)
      have hinc_eq_zero_of_none : ∀ (j : ℕ) (hj : j < d),
          slot (π ⟨j, hj⟩) = none → inc j = 0 := by
        intro j hj hnone
        have hp_eq : prefSet (j + 1) = prefSet j := by
          ext x
          simp only [prefSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨idx, hlt, hx⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact ⟨idx, hlt', hx⟩
            · have hidx : idx = ⟨j, hj⟩ := Fin.ext heq
              subst hidx; simp [hnone] at hx
          · rintro ⟨idx, hlt, hx⟩
            exact ⟨idx, Nat.lt_succ_of_lt hlt, hx⟩
        dsimp [inc]; unfold fieldQ
        have hfeq : fieldAt (j + 1) = fieldAt j := by funext x; simp [fieldAt, hp_eq]
        rw [hfeq, sub_self]
      have hinc_some : ∀ (j : ℕ) (hj : j < d) (i : V),
          slot (π ⟨j, hj⟩) = some i →
          i ∈ S.erase v ∧ DiscEligible G d (S.erase v) i ∧ i ∉ prefSet j ∧
          (i ∈ U → inc j = 0) ∧
          (i ∉ U → inc j = -((p v i : ℝ) : ℂ) *
            (fieldQ G p q ((S.erase v).erase i) (fieldOr (fieldAt j) (nbhdField p i)) /
              (q * delRatio G p q (S.erase v) i))) := by
        intro j hj i hsi
        have hiN := hslot_mem (π ⟨j, hj⟩) i hsi
        rw [Finset.mem_filter] at hiN
        have hi_elig : DiscEligible G d (S.erase v) i := discEligible_of_adj_erase hdeg hiN.1 hiN.2
        have hi_not_pref : i ∉ prefSet j := by
          intro hmem
          rw [Finset.mem_biUnion] at hmem
          obtain ⟨idx, hidx, hmem'⟩ := hmem
          rw [Finset.mem_filter] at hidx
          cases hs : slot (π idx) with
          | none => simp [hs] at hmem'
          | some y =>
            simp [hs] at hmem'; subst hmem'
            have heq := π.injective (hslot_inj (π idx) (π ⟨j, hj⟩) i hs hsi)
            have hlt : idx.val < j := hidx.2
            have hval : idx.val = j := congrArg Fin.val heq
            omega
        have hpref_succ : prefSet (j + 1) = insert i (prefSet j) := by
          ext x
          simp only [prefSet, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨idx, hlt, hx⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact Or.inr ⟨idx, hlt', hx⟩
            · have hidx : idx = ⟨j, hj⟩ := Fin.ext heq
              subst hidx; simp [hsi] at hx; exact Or.inl hx
          · rintro (rfl | ⟨idx, hlt, hx⟩)
            · exact ⟨⟨j, hj⟩, Nat.lt_succ_self j, by simp [hsi]⟩
            · exact ⟨idx, Nat.lt_succ_of_lt hlt, hx⟩
        refine ⟨hiN.1, hi_elig, hi_not_pref, ?_, ?_⟩
        · intro hiU
          dsimp [inc]; unfold fieldQ
          have hfeq : fieldAt (j + 1) = fieldAt j := by
            funext x
            by_cases hxi : x = i
            · subst hxi; simp [fieldAt, hiU]
            · simp [fieldAt, hpref_succ, hxi]
          rw [hfeq, sub_self]
        · intro hiU
          have hf1 : fieldAt (j + 1) = Function.update (fieldAt j) i (p v i) := by
            funext x
            by_cases hxi : x = i
            · subst hxi; simp [fieldAt, hiU, hpref_succ]
            · simp [fieldAt, hpref_succ, hxi]
          have hf0 : fieldAt j = Function.update (fieldAt j) i 0 := by
            funext x
            by_cases hxi : x = i
            · subst hxi; simp [fieldAt, hiU, hi_not_pref]
            · simp [Function.update_of_ne hxi]
          dsimp [inc]
          have hsub_upd : fieldQ G p q (S.erase v) (fieldAt (j + 1)) - fieldQ G p q (S.erase v) (fieldAt j) =
              fieldQ G p q (S.erase v) (Function.update (fieldAt j) i (p v i)) -
              fieldQ G p q (S.erase v) (Function.update (fieldAt j) i 0) := by
            rw [← hf1, ← hf0]
          rw [hsub_upd, fieldQ_update_sub hp hq (fieldAt j) hiN.1 (hZsub v hv.1) (hZsub2 v hv.1 i hiN.1) 0 (p v i)]
          simp
      -- Bound for `j = 0`: `‖inc 0‖ ≤ b * Mk`
      have hinc0 : ‖inc 0‖ ≤ b * Mk := by
        have h0lt : 0 < d := by omega
        cases hslot0 : slot (π ⟨0, h0lt⟩) with
        | none =>
          rw [hinc_eq_zero_of_none 0 h0lt hslot0, norm_zero]
          exact mul_nonneg hb.le hMk0
        | some i =>
          obtain ⟨hi_ev, hi_elig, _, hmemU, hnotU⟩ := hinc_some 0 h0lt i hslot0
          by_cases hiU : i ∈ U
          · rw [hmemU hiU, norm_zero]; exact mul_nonneg hb.le hMk0
          · rw [hnotU hiU, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (hp.nonneg v i)]
            have hU_erase : DiscEligibleSet G d ((S.erase v).erase i) U :=
              ⟨fun u hu => Finset.mem_erase.mpr ⟨fun h => hiU (h ▸ hu), hU.1 hu⟩,
               fun u hu => discEligible_erase (hU.2 u hu) (fun h => hiU (h ▸ hu))⟩
            have hfeq : fieldQ G p q ((S.erase v).erase i) (fieldOr (fieldAt 0) (nbhdField p i)) =
                fieldQ G p q ((S.erase v).erase i) (fieldOr (indField U) (nbhdField p i)) := by
              refine congrArg (· / fieldZ G p q ((S.erase v).erase i) 0) (fieldZ_depends_on_S G p q _ ?_)
              intro x _; simp [fieldAt, prefSet, indField, fieldOr]
            rw [hfeq, div_mul_eq_div_div_swap, norm_div]
            change p v i * (‖discK G p q (S.erase v) i U‖ / ‖q‖) ≤ b * Mk
            have hKbd := hKsub v hv.1 i hi_elig U hU_erase
            calc p v i * (‖discK G p q (S.erase v) i U‖ / ‖q‖)
                ≤ 1 * (((b / r) * Mk) / ‖q‖) := by
                  apply mul_le_mul (hp.le_one v i) (div_le_div_of_nonneg_right hKbd hqnorm.le)
                    (div_nonneg (norm_nonneg _) hqnorm.le) zero_le_one
              _ = b * Mk := by dsimp [r]; field_simp [hqnorm.ne']
      -- Bound for `1 ≤ j < d` and any predecessor `t : Fin j`
      have hinc_step : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj : j < d) (t : Fin j),
          ‖inc j‖ ≤ b * Mk * (1 + b) ^ j *
            (1 - δ * (1 - pairWt (π ⟨j, hj⟩) (π ⟨t.val, lt_trans t.isLt hj⟩))) := by
        intro j hj1 hj t
        have hpwt_nn : 0 ≤ pairWt (π ⟨j, hj⟩) (π ⟨t.val, lt_trans t.isLt hj⟩) := by
          dsimp [pairWt]
          cases slot (π ⟨j, hj⟩) with
          | none => rfl
          | some x =>
            cases slot (π ⟨t.val, lt_trans t.isLt hj⟩) with
            | none => rfl
            | some y => exact mul_nonneg (mul_nonneg (hp.nonneg v x) (hp.nonneg v y)) (hp.beta_nonneg x y)
        have hpwt_le1 : pairWt (π ⟨j, hj⟩) (π ⟨t.val, lt_trans t.isLt hj⟩) ≤ 1 := by
          dsimp [pairWt]
          cases slot (π ⟨j, hj⟩) with
          | none => exact zero_le_one
          | some x =>
            cases slot (π ⟨t.val, lt_trans t.isLt hj⟩) with
            | none => exact zero_le_one
            | some y =>
              have h12 : p v x * p v y ≤ 1 :=
                (mul_le_of_le_one_left (hp.nonneg v y) (hp.le_one v x)).trans (hp.le_one v y)
              exact (mul_le_of_le_one_left (hp.beta_nonneg x y) h12).trans (hp.beta_le_one x y)
        have hδ_lt1 : δ < 1 := lt_of_le_of_lt hδ1 (by rw [div_lt_one h1b]; linarith)
        have hfac_nn : 0 ≤ 1 - δ * (1 - pairWt (π ⟨j, hj⟩) (π ⟨t.val, lt_trans t.isLt hj⟩)) := by
          nlinarith
        cases hsi : slot (π ⟨j, hj⟩) with
        | none =>
          rw [hinc_eq_zero_of_none j hj hsi, norm_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg hb.le hMk0) (pow_nonneg h1b.le j)) hfac_nn
        | some i =>
          obtain ⟨hi_ev, hi_elig, hi_not_pref, hmemU, hnotU⟩ := hinc_some j hj i hsi
          by_cases hiU : i ∈ U
          · rw [hmemU hiU, norm_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg hb.le hMk0) (pow_nonneg h1b.le j)) hfac_nn
          · rw [hnotU hiU, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (hp.nonneg v i)]
            -- Check whether predecessor `t` is a real neighbor of `i` (`p i s > 0`, hence `G.Adj i s`)
            by_cases hover : ∃ s : V, slot (π ⟨t.val, lt_trans t.isLt hj⟩) = some s ∧ G.Adj i s
            · -- Case 1: Overlap! `s ∈ prefSet j ∩ nbrs_i`, so support has size `≤ k + j + d - 1`
              obtain ⟨s, hss, hadj_is⟩ := hover
              have hs_pref : s ∈ prefSet j := by
                rw [Finset.mem_biUnion]
                exact ⟨⟨t.val, lt_trans t.isLt hj⟩, by simp [t.isLt], by simp [hss]⟩
              have hs_ne_i : s ≠ i := fun h => hi_not_pref (h ▸ hs_pref)
              have hs_ev : s ∈ S.erase v := (hstep_pref j hj.le).2.2 s hs_pref
              set nbrs_i := ((S.erase v).erase i).filter (G.Adj i)
              have hs_ni : s ∈ nbrs_i := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hs_ne_i, hs_ev⟩, hadj_is⟩
              have hni_card : nbrs_i.card ≤ d :=
                (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset i _))).trans hi_elig.2
              set T := U ∪ (prefSet j ∪ nbrs_i)
              have hT_sub : T ⊆ (S.erase v).erase i := by
                intro x hx
                simp only [T, Finset.mem_union] at hx
                rcases hx with hxU | hxP | hxN
                · exact Finset.mem_erase.mpr ⟨fun h => hiU (h ▸ hxU), hU.1 hxU⟩
                · exact Finset.mem_erase.mpr ⟨fun h => hi_not_pref (h ▸ hxP), (hstep_pref j hj.le).2.2 x hxP⟩
                · exact (Finset.mem_filter.mp hxN).1
              have hT_elig : DiscEligibleSet G d ((S.erase v).erase i) T := by
                refine ⟨hT_sub, fun x hx => ?_⟩
                simp only [T, Finset.mem_union] at hx
                rcases hx with hxU | hxP | hxN
                · exact discEligible_erase (hU.2 x hxU) (fun h => hiU (h ▸ hxU))
                · exact discEligible_erase ((hstep_pref j hj.le).2.1 x hxP) (fun h => hi_not_pref (h ▸ hxP))
                · exact discEligible_of_adj_erase hdeg (Finset.mem_filter.mp hxN).1 (Finset.mem_filter.mp hxN).2
              have hT_card : T.card ≤ k + (j + d - 1) := by
                have hinter : 1 ≤ (prefSet j ∩ nbrs_i).card :=
                  Finset.card_pos.mpr ⟨s, Finset.mem_inter.mpr ⟨hs_pref, hs_ni⟩⟩
                have hunion : (prefSet j ∪ nbrs_i).card + (prefSet j ∩ nbrs_i).card =
                    (prefSet j).card + nbrs_i.card := Finset.card_union_add_card_inter _ _
                have hpc := (hstep_pref j hj.le).1
                have h1 : T.card ≤ U.card + (prefSet j ∪ nbrs_i).card := Finset.card_union_le _ _
                omega
              have hQbd : ‖fieldQ G p q ((S.erase v).erase i) (fieldOr (fieldAt j) (nbhdField p i))‖ ≤
                  Mk * (1 + b) ^ (j + d - 1) := by
                refine (norm_fieldQ_le_of_support hp hL0 hb.le hT_elig ?_ ?_ (hMsub2 v hv.1 i hi_ev)).trans ?_
                · intro x _
                  have hfj01 : 0 ≤ fieldAt j x ∧ fieldAt j x ≤ 1 := by
                    dsimp [fieldAt]; split_ifs
                    · exact ⟨zero_le_one, le_refl 1⟩
                    · exact ⟨hp.nonneg v x, hp.le_one v x⟩
                    · exact ⟨le_refl 0, zero_le_one⟩
                  exact fieldOr_mem_Icc hfj01.1 hfj01.2 (hp.nonneg i x) (hp.le_one i x)
                · intro x hx hxT
                  have hxU : x ∉ U := fun h => hxT (Finset.mem_union_left _ h)
                  have hxP : x ∉ prefSet j := fun h => hxT (Finset.mem_union_right _ (Finset.mem_union_left _ h))
                  have hxN : x ∉ nbrs_i := fun h => hxT (Finset.mem_union_right _ (Finset.mem_union_right _ h))
                  have hna : ¬ G.Adj i x := fun hadj => hxN (Finset.mem_filter.mpr ⟨hx, hadj⟩)
                  simp [fieldOr, fieldAt, nbhdField, hxU, hxP, hp.zero_of_not_adj i x hna]
                · exact (discM_mono hL0 hb.le hT_card).trans (discM_add_le hL0 hb.le k (j + d - 1))
              have hR_ge : a ≤ ‖delRatio G p q (S.erase v) i‖ := hR_a_sub v hv.1 i hi_elig
              have hden_pos : 0 < ‖q * delRatio G p q (S.erase v) i‖ := by
                rw [norm_mul]; exact mul_pos hqnorm (lt_of_lt_of_le ha0 hR_ge)
              have hden_ge : ‖q‖ * a ≤ ‖q * delRatio G p q (S.erase v) i‖ := by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_left hR_ge hqnorm.le
              rw [norm_div]
              have hpow_eq : (1 + b) ^ (j + d - 1) = (1 + b) ^ j * (1 + b) ^ d / (1 + b) := by
                have h1 : j + d = (j + d - 1) + 1 := by omega
                have h2 : (1 + b) ^ (j + d - 1) * (1 + b) = (1 + b) ^ j * (1 + b) ^ d := by
                  rw [← pow_succ, ← h1, pow_add]
                field_simp [h1b.ne']; linarith
              calc p v i * (‖fieldQ G p q ((S.erase v).erase i) (fieldOr (fieldAt j) (nbhdField p i))‖ /
                      ‖q * delRatio G p q (S.erase v) i‖)
                  ≤ 1 * ((Mk * (1 + b) ^ (j + d - 1)) / (‖q‖ * a)) := by
                    apply mul_le_mul (hp.le_one v i)
                      (div_le_div₀ (by positivity) hQbd (mul_pos hqnorm ha0) hden_ge)
                      (div_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
                _ = b * Mk * (1 + b) ^ j * (b1 / (a * (1 + b))) := by
                    rw [one_mul, hpow_eq]; dsimp [b1, r]; field_simp [hb.ne', hqnorm.ne', ha0.ne', h1b.ne']
                _ ≤ b * Mk * (1 + b) ^ j * (1 - δ) := by
                    apply mul_le_mul_of_nonneg_left _ (by positivity)
                    linarith
                _ ≤ b * Mk * (1 + b) ^ j *
                      (1 - δ * (1 - pairWt (π ⟨j, hj⟩) (π ⟨t.val, lt_trans t.isLt hj⟩))) := by
                    apply mul_le_mul_of_nonneg_left _ (by positivity)
                    nlinarith
            · -- Case 2: No overlap (`slot = none` or `¬ G.Adj i s`, so `beta p i s = 1`)
              push Not at hover
              have hpwt_eq : pairWt (π ⟨j, hj⟩) (π ⟨t.val, lt_trans t.isLt hj⟩) =
                  p v i * sw (π ⟨t.val, lt_trans t.isLt hj⟩) := by
                dsimp [pairWt, sw]; rw [hsi]
                cases hst : slot (π ⟨t.val, lt_trans t.isLt hj⟩) with
                | none => simp
                | some s =>
                  dsimp only
                  rw [hp.beta_of_not_adj (hover s hst), mul_one]
              rw [hpwt_eq]
              set ws := sw (π ⟨t.val, lt_trans t.isLt hj⟩)
              -- Average `fieldAt j` over `TP := prefSet j \ U` via Bernoulli expansion
              set TP := prefSet j \ U
              have hTP_sub : TP ⊆ (S.erase v).erase i := fun x hx =>
                Finset.mem_erase.mpr ⟨fun h => hi_not_pref (h ▸ (Finset.mem_sdiff.mp hx).1),
                  (hstep_pref j hj.le).2.2 x (Finset.mem_sdiff.mp hx).1⟩
              have hTP_01 : ∀ x ∈ TP, 0 ≤ p v x ∧ p v x ≤ 1 := fun x _ => ⟨hp.nonneg v x, hp.le_one v x⟩
              have hQ_bern : fieldQ G p q ((S.erase v).erase i) (fieldOr (fieldAt j) (nbhdField p i)) /
                    delRatio G p q (S.erase v) i =
                  ∑ B ∈ TP.powerset, ((∏ x ∈ TP, if x ∈ B then p v x else 1 - p v x : ℝ) : ℂ) *
                    discK G p q (S.erase v) i (U ∪ B) := by
                -- First apply `fieldZ_bernoulli_subset` to `fieldOr (fieldAt j) (nbhdField p i)`?
                -- Even simpler: apply `fieldQ_bernoulli_subset` directly to `fieldQ (S.erase v - i) (fieldOr (fieldAt j) N_i)`
                --? Careful: at `x ∈ TP`, `(fieldOr (fieldAt j) N_i) x = p i x + beta p i x * p v x` (NOT `p v x`!).
                -- Instead apply `fieldZ_affine_coord` inductively on `TP` to the map `A ↦ fieldQ (S-v-i) (fieldOr A N_i)`!
                --Wait: `fieldZ_update_sub` ALREADY shows `A ↦ fieldZ (S-v-i) (fieldOr A N_i)` is affine in each `x ∈ TP`:
                -- `fieldOr (update A x t) N_i = update (fieldOr A N_i) x (p i x + beta p i x * t)`, so
                -- `f(update A x t) = (1 - t) * f(update A x 0) + t * f(update A x 1)`!
                have hbern_gen : ∀ (R : Finset V), R ⊆ TP → ∀ (A : V → ℝ),
                    fieldQ G p q ((S.erase v).erase i) (fieldOr A (nbhdField p i)) =
                    ∑ B ∈ R.powerset, ((∏ x ∈ R, if x ∈ B then A x else 1 - A x : ℝ) : ℂ) *
                      fieldQ G p q ((S.erase v).erase i)
                        (fieldOr (fun x => if x ∈ R then (if x ∈ B then 1 else 0) else A x) (nbhdField p i)) := by
                  intro R hR
                  induction R using Finset.induction_on with
                  | empty => intro A; simp
                  | insert x R' hxR' ih =>
                    intro A
                    have hx_ei : x ∈ (S.erase v).erase i := hTP_sub (hR (Finset.mem_insert_self x R'))
                    have hR'_sub : R' ⊆ TP := (Finset.subset_insert x R').trans hR
                    have haff : fieldQ G p q ((S.erase v).erase i) (fieldOr A (nbhdField p i)) =
                        ((1 - A x : ℝ) : ℂ) * fieldQ G p q ((S.erase v).erase i)
                          (fieldOr (Function.update A x 0) (nbhdField p i)) +
                        ((A x : ℝ) : ℂ) * fieldQ G p q ((S.erase v).erase i)
                          (fieldOr (Function.update A x 1) (nbhdField p i)) := by
                      unfold fieldQ
                      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
                      congr 1
                      have h1 := fieldZ_second_diff hp q (S.erase v) A hi_ev hx_ei 0 (A x)
                      have h2 := fieldZ_second_diff hp q (S.erase v) A hi_ev hx_ei 0 1
                      rw [Function.update_eq_self] at h1
                      push_cast at h1 h2 ⊢
                      linear_combination h1 - ((A x : ℝ) : ℂ) * h2
                    rw [haff, ih hR'_sub (Function.update A x 0), ih hR'_sub (Function.update A x 1),
                      Finset.mul_sum, Finset.mul_sum, Finset.powerset_insert, Finset.sum_union]
                    · rw [Finset.sum_image (by
                        intro B₁ hB₁ B₂ hB₂ heq
                        have h1 : x ∉ B₁ := fun h => hxR' (Finset.mem_powerset.mp hB₁ h)
                        have h2 : x ∉ B₂ := fun h => hxR' (Finset.mem_powerset.mp hB₂ h)
                        exact Finset.erase_insert h1 ▸ Finset.erase_insert h2 ▸ congrArg (Finset.erase · x) heq)]
                      refine congrArg₂ (· + ·) ?_ ?_
                      · refine Finset.sum_congr rfl fun B hB => ?_
                        have hxB : x ∉ B := fun h => hxR' (Finset.mem_powerset.mp hB h)
                        rw [Finset.prod_insert hxR']
                        simp only [hxB, ↓reduceIte]
                        rw [← mul_assoc]
                        refine congrArg₂ (· * ·) ?_ ?_
                        · have hpeq : (∏ y ∈ R', if y ∈ B then Function.update A x 0 y else 1 - Function.update A x 0 y) =
                              ∏ y ∈ R', if y ∈ B then A y else 1 - A y :=
                            Finset.prod_congr rfl fun y hy => by
                              have hyx : y ≠ x := fun h => hxR' (h ▸ hy)
                              simp [Function.update_of_ne hyx]
                          rw [hpeq]; push_cast; rfl
                        · refine congrArg (· / fieldZ G p q ((S.erase v).erase i) 0) (fieldZ_depends_on_S G p q _ ?_)
                          intro y _
                          by_cases hyx : y = x
                          · subst hyx; simp [fieldOr, hxR', hxB]
                          · simp [fieldOr, hyx]
                      · refine Finset.sum_congr rfl fun B hB => ?_
                        rw [Finset.prod_insert hxR']
                        simp only [Finset.mem_insert_self, ↓reduceIte]
                        rw [← mul_assoc]
                        refine congrArg₂ (· * ·) ?_ ?_
                        · have hpeq : (∏ y ∈ R', if y ∈ B then Function.update A x 1 y else 1 - Function.update A x 1 y) =
                              ∏ y ∈ R', if y ∈ insert x B then A y else 1 - A y :=
                            Finset.prod_congr rfl fun y hy => by
                              have hyx : y ≠ x := fun h => hxR' (h ▸ hy)
                              simp [hyx]
                          rw [hpeq]; push_cast; rfl
                        · refine congrArg (· / fieldZ G p q ((S.erase v).erase i) 0) (fieldZ_depends_on_S G p q _ ?_)
                          intro y _
                          by_cases hyx : y = x
                          · subst hyx; simp [fieldOr, hxR']
                          · simp [fieldOr, hyx]
                    · rw [Finset.disjoint_left]
                      intro B hB hB'
                      rw [Finset.mem_image] at hB'
                      obtain ⟨C, _, rfl⟩ := hB'
                      exact hxR' (Finset.mem_powerset.mp hB (Finset.mem_insert_self x C))
                rw [hbern_gen TP (Finset.Subset.refl TP) (fieldAt j), div_eq_mul_inv, Finset.sum_mul]
                refine Finset.sum_congr rfl fun B hB => ?_
                rw [← div_eq_mul_inv, mul_div_assoc]
                refine congrArg₂ (· * ·) ?_ ?_
                · refine congrArg (Complex.ofReal) (Finset.prod_congr rfl fun x hx => ?_)
                  have hxP : x ∈ prefSet j := (Finset.mem_sdiff.mp hx).1
                  have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2
                  simp [fieldAt, hxP, hxU]
                · unfold discK
                  refine congrArg (· / delRatio G p q (S.erase v) i)
                    (congrArg (· / fieldZ G p q ((S.erase v).erase i) 0) (fieldZ_depends_on_S G p q _ ?_))
                  intro x _
                  by_cases hxU : x ∈ U
                  · have hxTP : x ∉ TP := fun h => (Finset.mem_sdiff.mp h).2 hxU
                    simp [fieldOr, fieldAt, indField, hxU, hxTP]
                  · by_cases hxP : x ∈ prefSet j
                    · have hxTP : x ∈ TP := Finset.mem_sdiff.mpr ⟨hxP, hxU⟩
                      simp [fieldOr, indField, hxU, hxTP]
                    · have hxTP : x ∉ TP := fun h => hxP (Finset.mem_sdiff.mp h).1
                      have hxB : x ∉ B := fun h => hxTP (Finset.mem_powerset.mp hB h)
                      simp [fieldOr, fieldAt, indField, hxU, hxP, hxTP, hxB]
              have hK_each : ∀ B ∈ TP.powerset,
                  ‖discK G p q (S.erase v) i (U ∪ B)‖ ≤ (b / r) * Mk * (1 + b) ^ B.card := by
                intro B hB
                have hBsub : B ⊆ TP := Finset.mem_powerset.mp hB
                have hUB_elig : DiscEligibleSet G d ((S.erase v).erase i) (U ∪ B) := by
                  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
                  · rcases Finset.mem_union.mp hx with hxU | hxB
                    · exact Finset.mem_erase.mpr ⟨fun h => hiU (h ▸ hxU), hU.1 hxU⟩
                    · exact hTP_sub (hBsub hxB)
                  · rcases Finset.mem_union.mp hx with hxU | hxB
                    · exact discEligible_erase (hU.2 x hxU) (fun h => hiU (h ▸ hxU))
                    · have hxP := (Finset.mem_sdiff.mp (hBsub hxB)).1
                      exact discEligible_erase ((hstep_pref j hj.le).2.1 x hxP)
                        (fun h => hi_not_pref (h ▸ hxP))
                have hcard_le : (U ∪ B).card ≤ k + B.card := Finset.card_union_le U B
                calc ‖discK G p q (S.erase v) i (U ∪ B)‖
                    ≤ (b / r) * discM L b KT (U ∪ B).card := hKsub v hv.1 i hi_elig (U ∪ B) hUB_elig
                  _ ≤ (b / r) * discM L b KT (k + B.card) :=
                      mul_le_mul_of_nonneg_left (discM_mono hL0 hb.le hcard_le) (div_nonneg hb.le hr.le)
                  _ ≤ (b / r) * (Mk * (1 + b) ^ B.card) :=
                      mul_le_mul_of_nonneg_left (discM_add_le hL0 hb.le k B.card) (div_nonneg hb.le hr.le)
                  _ = (b / r) * Mk * (1 + b) ^ B.card := by ring
              have havg_bound : ‖fieldQ G p q ((S.erase v).erase i) (fieldOr (fieldAt j) (nbhdField p i)) /
                    delRatio G p q (S.erase v) i‖ ≤
                  (b / r) * Mk * (1 + b) ^ (j - 1) * (1 + b * ws) := by
                rw [hQ_bern]
                -- Split on whether predecessor `t` gives a site `s ∈ TP`
                by_cases hsTP : ∃ s : V, slot (π ⟨t.val, lt_trans t.isLt hj⟩) = some s ∧ s ∈ TP
                · obtain ⟨s, hss, hs_mem⟩ := hsTP
                  have hws_eq : ws = p v s := by dsimp [ws, sw]; rw [hss]
                  rw [hws_eq]
                  have hTP_er : (TP.erase s).card ≤ j - 1 := by
                    have h1 : TP.card ≤ (prefSet j).card := Finset.card_le_card Finset.sdiff_subset
                    have h2 := (hstep_pref j hj.le).1
                    rw [Finset.card_erase_of_mem hs_mem]; omega
                  -- Split `TP.powerset` into `s ∉ B` and `s ∈ B` using `TP = insert s (TP.erase s)`
                  have hTP_ins : TP = insert s (TP.erase s) := (Finset.insert_erase hs_mem).symm
                  have hs_not : s ∉ TP.erase s := Finset.notMem_erase s TP
                  calc ‖∑ B ∈ TP.powerset, ((∏ x ∈ TP, if x ∈ B then p v x else 1 - p v x : ℝ) : ℂ) *
                          discK G p q (S.erase v) i (U ∪ B)‖
                      ≤ ∑ B ∈ TP.powerset, (∏ x ∈ TP, if x ∈ B then p v x else 1 - p v x) *
                          ((b / r) * Mk * (1 + b) ^ B.card) := by
                        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B hB => ?_)
                        have hwnn := bernoulli_weights_nonneg (B := B) hTP_01
                        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwnn]
                        exact mul_le_mul_of_nonneg_left (hK_each B hB) hwnn
                    _ ≤ ∑ B ∈ TP.powerset, (∏ x ∈ TP, if x ∈ B then p v x else 1 - p v x) *
                          ((b / r) * Mk * (1 + b) ^ (j - 1) * (if s ∈ B then 1 + b else 1)) := by
                        apply Finset.sum_le_sum; intro B hB
                        have hwnn := bernoulli_weights_nonneg (B := B) hTP_01
                        apply mul_le_mul_of_nonneg_left _ hwnn
                        have hBsub : B ⊆ TP := Finset.mem_powerset.mp hB
                        split_ifs with hsB
                        · have hBcard : B.card ≤ j := (Finset.card_le_card hBsub).trans
                            ((Finset.card_le_card Finset.sdiff_subset).trans (hstep_pref j hj.le).1)
                          have hjpow : (1 + b) ^ (j - 1) * (1 + b) = (1 + b) ^ j := by
                            rw [← pow_succ, Nat.sub_add_cancel hj1]
                          rw [mul_assoc (b / r * Mk), hjpow]
                          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hBcard) (by positivity)
                        · have hBsub' : B ⊆ TP.erase s := fun x hx =>
                            Finset.mem_erase.mpr ⟨fun h => hsB (h ▸ hx), hBsub hx⟩
                          have hBcard : B.card ≤ j - 1 := (Finset.card_le_card hBsub').trans hTP_er
                          rw [mul_one]
                          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hBcard) (by positivity)
                    _ = (b / r) * Mk * (1 + b) ^ (j - 1) * (1 + b * p v s) := by
                        have hfactor : ∑ B ∈ TP.powerset, (∏ x ∈ TP, if x ∈ B then p v x else 1 - p v x) *
                            ((b / r) * Mk * (1 + b) ^ (j - 1) * (if s ∈ B then 1 + b else 1)) =
                          ((b / r) * Mk * (1 + b) ^ (j - 1)) *
                            ∑ B ∈ (insert s (TP.erase s)).powerset,
                              (∏ x ∈ insert s (TP.erase s), if x ∈ B then p v x else 1 - p v x) *
                                (if s ∈ B then 1 + b else 1) := by
                          conv_lhs => rw [hTP_ins]
                          rw [Finset.mul_sum]
                          refine Finset.sum_congr rfl fun B _ => by ring
                        rw [hfactor]
                        congr 1
                        rw [Finset.powerset_insert, Finset.sum_union]
                        · rw [Finset.sum_image (by
                            intro B₁ hB₁ B₂ hB₂ heq
                            have h1 : s ∉ B₁ := fun h => hs_not (Finset.mem_powerset.mp hB₁ h)
                            have h2 : s ∉ B₂ := fun h => hs_not (Finset.mem_powerset.mp hB₂ h)
                            exact Finset.erase_insert h1 ▸ Finset.erase_insert h2 ▸ congrArg (Finset.erase · s) heq)]
                          have hs1 : ∑ B ∈ (TP.erase s).powerset,
                              (∏ x ∈ insert s (TP.erase s), if x ∈ B then p v x else 1 - p v x) *
                                (if s ∈ B then 1 + b else 1) =
                              (1 - p v s) * ∑ B ∈ (TP.erase s).powerset,
                                ∏ x ∈ TP.erase s, if x ∈ B then p v x else 1 - p v x := by
                            rw [Finset.mul_sum]
                            refine Finset.sum_congr rfl fun B hB => ?_
                            have hsB : s ∉ B := fun h => hs_not (Finset.mem_powerset.mp hB h)
                            rw [Finset.prod_insert hs_not]
                            simp only [hsB, ↓reduceIte, mul_one]
                          have hs2 : ∑ B ∈ (TP.erase s).powerset,
                              (∏ x ∈ insert s (TP.erase s), if x ∈ insert s B then p v x else 1 - p v x) *
                                (if s ∈ insert s B then 1 + b else 1) =
                              p v s * (1 + b) * ∑ B ∈ (TP.erase s).powerset,
                                ∏ x ∈ TP.erase s, if x ∈ B then p v x else 1 - p v x := by
                            rw [Finset.mul_sum]
                            refine Finset.sum_congr rfl fun B hB => ?_
                            rw [Finset.prod_insert hs_not]
                            simp only [Finset.mem_insert_self, ↓reduceIte]
                            have hpeq : ∏ x ∈ TP.erase s, (if x ∈ insert s B then p v x else 1 - p v x) =
                                ∏ x ∈ TP.erase s, (if x ∈ B then p v x else 1 - p v x) := by
                              refine Finset.prod_congr rfl fun x hx => ?_
                              have hne : x ≠ s := (Finset.mem_erase.mp hx).1
                              simp [hne]
                            rw [hpeq]; ring
                          rw [hs1, hs2, bernoulli_weights_sum]; ring
                        · rw [Finset.disjoint_left]
                          intro B hB hB'
                          rw [Finset.mem_image] at hB'
                          obtain ⟨C, _, rfl⟩ := hB'
                          exact hs_not (Finset.mem_powerset.mp hB (Finset.mem_insert_self s C))
                · -- Otherwise `TP.card ≤ j - 1` directly!
                  push Not at hsTP
                  have hTP_card : TP.card ≤ j - 1 := by
                    cases hst : slot (π ⟨t.val, lt_trans t.isLt hj⟩) with
                    | none =>
                      exact (Finset.card_le_card Finset.sdiff_subset).trans (hpref_card_none j hj.le t hst)
                    | some s =>
                      have hs_not_TP : s ∉ TP := hsTP s hst
                      have hs_pref : s ∈ prefSet j := by
                        rw [Finset.mem_biUnion]
                        exact ⟨⟨t.val, lt_trans t.isLt hj⟩, by simp [t.isLt], by simp [hst]⟩
                      have hsub : TP ⊆ (prefSet j).erase s := fun x hx =>
                        Finset.mem_erase.mpr ⟨fun h => hs_not_TP (h ▸ hx), (Finset.mem_sdiff.mp hx).1⟩
                      have h1 := (hstep_pref j hj.le).1
                      calc TP.card ≤ ((prefSet j).erase s).card := Finset.card_le_card hsub
                        _ = (prefSet j).card - 1 := Finset.card_erase_of_mem hs_pref
                        _ ≤ j - 1 := Nat.sub_le_sub_right h1 1
                  have hws0 : 0 ≤ ws := by
                    dsimp [ws, sw]; cases slot (π ⟨t.val, lt_trans t.isLt hj⟩) with
                    | none => rfl | some s => exact hp.nonneg v s
                  calc ‖∑ B ∈ TP.powerset, ((∏ x ∈ TP, if x ∈ B then p v x else 1 - p v x : ℝ) : ℂ) *
                          discK G p q (S.erase v) i (U ∪ B)‖
                      ≤ ∑ B ∈ TP.powerset, (∏ x ∈ TP, if x ∈ B then p v x else 1 - p v x) *
                          ((b / r) * Mk * (1 + b) ^ (j - 1)) := by
                        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B hB => ?_)
                        have hwnn := bernoulli_weights_nonneg (B := B) hTP_01
                        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwnn]
                        apply mul_le_mul_of_nonneg_left _ hwnn
                        exact (hK_each B hB).trans
                          (mul_le_mul_of_nonneg_left
                            (pow_le_pow_right₀ (by linarith) ((Finset.card_le_card (Finset.mem_powerset.mp hB)).trans hTP_card))
                            (by positivity))
                    _ = (b / r) * Mk * (1 + b) ^ (j - 1) := by
                        rw [← Finset.sum_mul, bernoulli_weights_sum, one_mul]
                    _ ≤ (b / r) * Mk * (1 + b) ^ (j - 1) * (1 + b * ws) := by
                        have : 1 ≤ 1 + b * ws := by nlinarith
                        nlinarith [show 0 ≤ (b / r) * Mk * (1 + b) ^ (j - 1) by positivity]
              -- Combine `havg_bound` with the `1 - δ * (1 - p v i * ws)` inequality!
              have hws01 : 0 ≤ ws ∧ ws ≤ 1 := by
                dsimp [ws, sw]; cases slot (π ⟨t.val, lt_trans t.isLt hj⟩) with
                | none => exact ⟨le_refl 0, zero_le_one⟩ | some s => exact ⟨hp.nonneg v s, hp.le_one v s⟩
              have hkey : p v i * ((1 + b * ws) / (1 + b)) ≤ 1 - δ * (1 - p v i * ws) := by
                have hprod_le : p v i * ws ≤ 1 :=
                  (mul_le_of_le_one_left hws01.1 (hp.le_one v i)).trans hws01.2
                have h1 : 1 - (b / (1 + b)) * (1 - p v i * ws) ≤ 1 - δ * (1 - p v i * ws) := by
                  nlinarith
                have h2 : p v i * ((1 + b * ws) / (1 + b)) ≤ 1 - (b / (1 + b)) * (1 - p v i * ws) := by
                  have hdiff : (1 - (b / (1 + b)) * (1 - p v i * ws)) -
                      p v i * ((1 + b * ws) / (1 + b)) = (1 - p v i) / (1 + b) := by
                    field_simp [h1b.ne']; ring
                  have hnn : 0 ≤ (1 - p v i) / (1 + b) := div_nonneg (by linarith [hp.le_one v i]) h1b.le
                  linarith
                exact h2.trans h1
              have hjpow : (1 + b) ^ (j - 1) = (1 + b) ^ j / (1 + b) := by
                have : (1 + b) ^ (j - 1) * (1 + b) = (1 + b) ^ j := by
                  rw [← pow_succ, Nat.sub_add_cancel hj1]
                field_simp [h1b.ne']; linarith
              rw [div_mul_eq_div_div_swap, norm_div]
              calc p v i * (‖fieldQ G p q ((S.erase v).erase i) (fieldOr (fieldAt j) (nbhdField p i)) /
                      delRatio G p q (S.erase v) i‖ / ‖q‖)
                  ≤ p v i * (((b / r) * Mk * (1 + b) ^ (j - 1) * (1 + b * ws)) / ‖q‖) := by
                    apply mul_le_mul_of_nonneg_left _ (hp.nonneg v i)
                    exact div_le_div_of_nonneg_right havg_bound hqnorm.le
                _ = b * Mk * (1 + b) ^ j * (p v i * ((1 + b * ws) / (1 + b))) := by
                    rw [hjpow]; dsimp [r]; field_simp [hqnorm.ne', h1b.ne']
                _ ≤ b * Mk * (1 + b) ^ j * (1 - δ * (1 - p v i * ws)) :=
                    mul_le_mul_of_nonneg_left hkey (by positivity)
      -- Telescope `fieldAt d = fieldAt 0 + ∑ j < d, inc j`
      have htelesc : fieldQ G p q (S.erase v) (fieldAt d) - fieldQ G p q (S.erase v) (fieldAt 0) =
          ∑ j ∈ Finset.range d, inc j := by
        symm; exact Finset.sum_range_sub (fun j => fieldQ G p q (S.erase v) (fieldAt j)) d
      have hsplit_sum : ∑ j ∈ Finset.range d, ‖inc j‖ =
          ‖inc 0‖ + ∑ j ∈ Finset.Ico 1 d, ‖inc j‖ := by
        have h1 : Finset.range d = insert 0 (Finset.Ico 1 d) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [h1, Finset.sum_insert (by simp)]
      have htri : ‖fieldQ G p q (S.erase v) (fieldAt d)‖ ≤
          ‖fieldQ G p q (S.erase v) (fieldAt 0)‖ + ∑ j ∈ Finset.range d, ‖inc j‖ := by
        calc ‖fieldQ G p q (S.erase v) (fieldAt d)‖
            = ‖fieldQ G p q (S.erase v) (fieldAt 0) +
                (fieldQ G p q (S.erase v) (fieldAt d) - fieldQ G p q (S.erase v) (fieldAt 0))‖ := by ring_nf
          _ ≤ ‖fieldQ G p q (S.erase v) (fieldAt 0)‖ +
                ‖fieldQ G p q (S.erase v) (fieldAt d) - fieldQ G p q (S.erase v) (fieldAt 0)‖ := norm_add_le _ _
          _ ≤ ‖fieldQ G p q (S.erase v) (fieldAt 0)‖ + ∑ j ∈ Finset.range d, ‖inc j‖ := by
                rw [htelesc]; linarith [norm_sum_le (Finset.range d) inc]
      rw [← hfieldd]
      refine htri.trans ?_
      rw [hfield0, hsplit_sum]
      have hf0 : ‖fieldQ G p q (S.erase v) (indField U)‖ ≤ Mk := hMsub v hv.1 U hU
      have hsum_Ico : ∑ j ∈ Finset.Ico 1 d, ‖inc j‖ ≤
          ∑ j ∈ Finset.Ico 1 d, b * Mk * (1 + b) ^ j *
            ((j : ℝ)⁻¹ * ∑ t : Fin j,
              if hj : j < d then
                1 - δ * (1 - pairWt (π ⟨j, hj⟩) (π ⟨t.val, lt_trans t.isLt hj⟩))
              else 0) := by
        apply Finset.sum_le_sum
        intro j hjmem
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hjmem).1
        have hjlt : j < d := (Finset.mem_Ico.mp hjmem).2
        have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
        have havg : ‖inc j‖ = (j : ℝ)⁻¹ * ∑ _t : Fin j, ‖inc j‖ := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hjpos.ne']
        rw [havg, ← mul_assoc, mul_comm (b * Mk * (1 + b) ^ j), mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hjpos.le)
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro t _
        simp only [hjlt, ↓reduceDIte]
        exact hinc_step j hj1 hjlt t
      linarith
    -- Average `hperm_bound` over all `π : Equiv.Perm (Fin d)` using `perm_pair_avg`!
    have hpair_sum : ∑ a : Fin d, ∑ c ∈ Finset.univ.erase a, pairWt a c =
        ∑ i ∈ S.erase v, ∑ j ∈ (S.erase v).erase i, p v i * p v j * beta p i j := by
      -- Both sides equal `∑ i ∈ nbrs, ∑ j ∈ nbrs.erase i, p v i * p v j * beta p i j`
      have hR_nbrs : ∑ i ∈ S.erase v, ∑ j ∈ (S.erase v).erase i, p v i * p v j * beta p i j =
          ∑ i ∈ nbrs, ∑ j ∈ nbrs.erase i, p v i * p v j * beta p i j := by
        have hin : ∀ i ∈ S.erase v,
            ∑ j ∈ (S.erase v).erase i, p v i * p v j * beta p i j =
            ∑ j ∈ nbrs.erase i, p v i * p v j * beta p i j := by
          intro i _; symm
          apply Finset.sum_subset (Finset.erase_subset_erase i (Finset.filter_subset _ _))
          intro j hj hnot
          rw [Finset.mem_erase] at hj hnot
          have hna : ¬ G.Adj v j := fun hadj => hnot ⟨hj.1, Finset.mem_filter.mpr ⟨hj.2, hadj⟩⟩
          rw [hp.zero_of_not_adj v j hna, mul_zero, zero_mul]
        rw [Finset.sum_congr rfl hin]; symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hi hnot
        simp only [Finset.mem_filter, hi, true_and] at hnot
        exact Finset.sum_eq_zero fun j _ => by rw [hp.zero_of_not_adj v i hnot, zero_mul, zero_mul]
      rw [hR_nbrs]
      let active : Finset (Fin d) := Finset.univ.filter (fun a : Fin d => (slot a).isSome)
      have hL_act : ∑ a : Fin d, ∑ c ∈ Finset.univ.erase a, pairWt a c =
          ∑ a ∈ active, ∑ c ∈ active.erase a, pairWt a c := by
        have hin : ∀ a : Fin d, ∑ c ∈ Finset.univ.erase a, pairWt a c =
            ∑ c ∈ active.erase a, pairWt a c := by
          intro a; symm
          apply Finset.sum_subset (Finset.erase_subset_erase a (Finset.filter_subset _ _))
          intro c hc hnot
          rw [Finset.mem_erase] at hc hnot
          have hnone : slot c = none := by
            cases hsc : slot c with
            | none => rfl
            | some y => exact absurd ⟨hc.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hsc]⟩⟩ hnot
          dsimp [pairWt]; rw [hnone]; cases slot a <;> rfl
        rw [Finset.sum_congr rfl (fun a _ => hin a)]; symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro a _ hnot
        have hnone : slot a = none := by
          cases hsa : slot a with
          | none => rfl
          | some y => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hsa]⟩) hnot
        exact Finset.sum_eq_zero fun c _ => by dsimp [pairWt]; rw [hnone]
      rw [hL_act]
      -- Bijection `active ≃ nbrs` via `slot`
      refine Finset.sum_nbij (fun a => (slot a).getD v) ?_ ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_filter] at ha
        cases hsa : slot a with
        | none => simp [hsa] at ha
        | some x => simpa [hsa] using hslot_mem a x hsa
      · intro a₁ ha₁ a₂ ha₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
        cases hs1 : slot a₁ with
        | none => simp [hs1] at ha₁
        | some x₁ =>
          cases hs2 : slot a₂ with
          | none => simp [hs2] at ha₂
          | some x₂ =>
            simp [hs1, hs2] at heq; subst heq
            exact hslot_inj a₁ a₂ x₁ hs1 hs2
      · intro x hx
        obtain ⟨a, ha⟩ := hslot_surj x hx
        exact ⟨a, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha]⟩), by simp [ha]⟩
      · intro a ha
        rw [Finset.mem_filter] at ha
        cases hsa : slot a with
        | none => simp [hsa] at ha
        | some x =>
          simp only [Option.getD_some]
          refine Finset.sum_nbij (fun c => (slot c).getD v) ?_ ?_ ?_ ?_
          · intro c hc
            rw [Finset.mem_erase, Finset.mem_filter] at hc
            cases hsc : slot c with
            | none => simp [hsc] at hc
            | some y =>
              simp only [Option.getD_some]
              exact Finset.mem_erase.mpr ⟨fun h => hc.1 (hslot_inj c a y hsc (h ▸ hsa)), hslot_mem c y hsc⟩
          · intro c₁ hc₁ c₂ hc₂ heq
            rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter] at hc₁ hc₂
            cases hs1 : slot c₁ with
            | none => simp [hs1] at hc₁
            | some y₁ =>
              cases hs2 : slot c₂ with
              | none => simp [hs2] at hc₂
              | some y₂ =>
                simp [hs1, hs2] at heq; subst heq
                exact hslot_inj c₁ c₂ y₁ hs1 hs2
          · intro y hy
            rw [Finset.mem_coe, Finset.mem_erase] at hy
            obtain ⟨c, hc⟩ := hslot_surj y hy.2
            refine ⟨c, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => hy.1 (Option.some.inj (hc.symm.trans (h ▸ hsa))),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hc]⟩⟩), by simp [hc]⟩
          · intro c hc
            rw [Finset.mem_erase, Finset.mem_filter] at hc
            cases hsc : slot c with
            | none => simp [hsc] at hc
            | some y => simp [pairWt, hsa, hsc]
    have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin d)) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin d)⟩
    have hnum_le : ‖fieldQ G p q (S.erase v) (fieldOr (indField U) (nbhdField p v))‖ ≤
        Mk + b * Mk + ∑ j ∈ Finset.Ico 1 d, b * Mk * (1 + b) ^ j * (1 - δ * (1 - discLambda p d S v)) := by
      have havg_lhs : ‖fieldQ G p q (S.erase v) (fieldOr (indField U) (nbhdField p v))‖ =
          (Fintype.card (Equiv.Perm (Fin d)) : ℝ)⁻¹ *
            ∑ _π : Equiv.Perm (Fin d), ‖fieldQ G p q (S.erase v) (fieldOr (indField U) (nbhdField p v))‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [havg_lhs]
      calc (Fintype.card (Equiv.Perm (Fin d)) : ℝ)⁻¹ *
            ∑ _π : Equiv.Perm (Fin d), ‖fieldQ G p q (S.erase v) (fieldOr (indField U) (nbhdField p v))‖
          ≤ (Fintype.card (Equiv.Perm (Fin d)) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin d), (Mk + b * Mk + ∑ j ∈ Finset.Ico 1 d,
              b * Mk * (1 + b) ^ j *
                ((j : ℝ)⁻¹ * ∑ t : Fin j,
                  if hj : j < d then
                    1 - δ * (1 - pairWt (π ⟨j, hj⟩) (π ⟨t.val, lt_trans t.isLt hj⟩))
                  else 0)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => hperm_bound π) (inv_nonneg.mpr hperm_pos.le)
        _ = Mk + b * Mk + ∑ j ∈ Finset.Ico 1 d,
              b * Mk * (1 + b) ^ j * (1 - δ * (1 - discLambda p d S v)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_add, inv_mul_cancel_left₀ hperm_pos.ne']
            congr 1
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hjmem => ?_
            have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hjmem).1
            have hjlt : j < d := (Finset.mem_Ico.mp hjmem).2
            have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
            simp only [hjlt, ↓reduceDIte]
            rw [← Finset.mul_sum, ← mul_assoc, mul_comm (Fintype.card (Equiv.Perm (Fin d)) : ℝ)⁻¹, mul_assoc]
            congr 1
            rw [← Finset.mul_sum, ← mul_assoc, mul_comm (Fintype.card (Equiv.Perm (Fin d)) : ℝ)⁻¹, mul_assoc,
              Finset.sum_comm, Finset.mul_sum]
            have heach : ∀ t : Fin j,
                (Fintype.card (Equiv.Perm (Fin d)) : ℝ)⁻¹ *
                  ∑ π : Equiv.Perm (Fin d),
                    (1 - δ * (1 - pairWt (π ⟨j, hjlt⟩) (π ⟨t.val, lt_trans t.isLt hjlt⟩))) =
                1 - δ * (1 - discLambda p d S v) := by
              intro t
              have hne : (⟨j, hjlt⟩ : Fin d) ≠ ⟨t.val, lt_trans t.isLt hjlt⟩ := by
                intro h; have := congrArg Fin.val h; exact absurd this (ne_of_gt t.isLt)
              have havg_p := perm_pair_avg pairWt hne
              rw [Fintype.card_fin, hpair_sum] at havg_p
              have hrew : ∀ π : Equiv.Perm (Fin d),
                  1 - δ * (1 - pairWt (π ⟨j, hjlt⟩) (π ⟨t.val, lt_trans t.isLt hjlt⟩)) =
                  (1 - δ) + δ * pairWt (π ⟨j, hjlt⟩) (π ⟨t.val, lt_trans t.isLt hjlt⟩) :=
                fun _ => by ring
              simp_rw [hrew]
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Finset.mul_sum, mul_add, inv_mul_cancel_left₀ hperm_pos.ne',
                ← mul_assoc, mul_comm (Fintype.card (Equiv.Perm (Fin d)) : ℝ)⁻¹, mul_assoc, havg_p]
              unfold discLambda; ring
            rw [Finset.sum_congr rfl (fun t _ => heach t), Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hjpos.ne']
    -- Match RHS with `(b / r) * Mk * (b0 + (b1 - b0) * discLambda p d S v)`
    have hrhs_eq : Mk + b * Mk + ∑ j ∈ Finset.Ico 1 d, b * Mk * (1 + b) ^ j *
          (1 - δ * (1 - discLambda p d S v)) =
        (b / r) * Mk * (b0 + (b1 - b0) * discLambda p d S v) := by
      have hgeom : 1 + b + ∑ j ∈ Finset.Ico 1 d, b * (1 + b) ^ j = (1 + b) ^ d := by
        have h1 := one_add_mul_geom_sum b d
        have h2 : Finset.range d = insert 0 (Finset.Ico 1 d) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [h2, Finset.sum_insert (by simp), pow_zero, mul_add, mul_one, Finset.mul_sum] at h1
        linarith
      have hsplit : ∑ j ∈ Finset.Ico 1 d, b * Mk * (1 + b) ^ j * (1 - δ * (1 - discLambda p d S v)) =
          Mk * (∑ j ∈ Finset.Ico 1 d, b * (1 + b) ^ j) -
          Mk * (b * δ * (1 - discLambda p d S v) * ∑ j ∈ Finset.Ico 1 d, (1 + b) ^ j) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]
      have hcomb : Mk + b * Mk + Mk * (∑ j ∈ Finset.Ico 1 d, b * (1 + b) ^ j) = Mk * (1 + b) ^ d := by
        linarith [show Mk * (1 + b + ∑ j ∈ Finset.Ico 1 d, b * (1 + b) ^ j) = Mk * (1 + b) ^ d by rw [hgeom]]
      rw [show Mk + b * Mk + (Mk * ∑ j ∈ Finset.Ico 1 d, b * (1 + b) ^ j -
          Mk * (b * δ * (1 - discLambda p d S v) * ∑ j ∈ Finset.Ico 1 d, (1 + b) ^ j)) =
          (Mk + b * Mk + Mk * ∑ j ∈ Finset.Ico 1 d, b * (1 + b) ^ j) -
          Mk * (b * δ * (1 - discLambda p d S v) * ∑ j ∈ Finset.Ico 1 d, (1 + b) ^ j) by ring, hcomb]
      dsimp [b0, b1]
      field_simp [hb.ne', hr.ne']
      ring
    have htail_pos : 0 < b0 + (b1 - b0) * discLambda p d S v := by
      have hlam0 := discLambda_nonneg hp d S v
      have hlam1 := discLambda_le_one hp hd hv
      have hgeom_le : b * ∑ j ∈ Finset.Ico 1 d, (1 + b) ^ j < (1 + b) ^ d := by
        have h1 := one_add_mul_geom_sum b d
        have h2 : Finset.range d = insert 0 (Finset.Ico 1 d) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [h2, Finset.sum_insert (by simp), pow_zero, mul_add, mul_one] at h1
        linarith
      have hδ_lt1 : δ < 1 := lt_of_le_of_lt hδ1 (by rw [div_lt_one h1b]; linarith)
      have hb0_pos : 0 < b0 := by
        dsimp [b0, b1]
        have h1 : δ * r * ∑ j ∈ Finset.Ico 1 d, (1 + b) ^ j < r / b * (1 + b) ^ d := by
          have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico 1 d, (1 + b) ^ j :=
            Finset.sum_nonneg fun _ _ => pow_nonneg h1b.le _
          have h2 : δ * (b * ∑ j ∈ Finset.Ico 1 d, (1 + b) ^ j) < (1 + b) ^ d := by
            calc δ * (b * ∑ j ∈ Finset.Ico 1 d, (1 + b) ^ j)
                ≤ 1 * (b * ∑ j ∈ Finset.Ico 1 d, (1 + b) ^ j) := by
                  nlinarith [mul_nonneg hb.le hsum_nn]
              _ < (1 + b) ^ d := by linarith
          have h3 : (r / b) * (δ * (b * ∑ j ∈ Finset.Ico 1 d, (1 + b) ^ j)) < (r / b) * (1 + b) ^ d :=
            mul_lt_mul_of_pos_left h2 (div_pos hr hb)
          have h4 : (r / b) * (δ * (b * ∑ j ∈ Finset.Ico 1 d, (1 + b) ^ j)) =
              δ * r * ∑ j ∈ Finset.Ico 1 d, (1 + b) ^ j := by
            rw [div_eq_mul_inv]
            have hre : r * b⁻¹ * (δ * (b * ∑ j ∈ Finset.Ico 1 d, (1 + b) ^ j)) =
                (b⁻¹ * b) * (δ * r * ∑ j ∈ Finset.Ico 1 d, (1 + b) ^ j) := by ring
            rw [hre, inv_mul_cancel₀ hb.ne', one_mul]
          linarith
        linarith
      have hb0_le_b1 : b0 ≤ b1 := by
        dsimp [b0]
        have : 0 ≤ δ * r * ∑ j ∈ Finset.Ico 1 d, (1 + b) ^ j :=
          mul_nonneg (mul_nonneg hδ0.le hr.le) (Finset.sum_nonneg fun _ _ => pow_nonneg h1b.le _)
        linarith
      nlinarith
    have hRbd := hR_tail v hv
    have hRpos : 0 < ‖delRatio G p q S v‖ := lt_of_lt_of_le htail_pos hRbd
    unfold discK
    rw [norm_div, div_le_iff₀ hRpos]
    calc ‖fieldQ G p q (S.erase v) (fieldOr (indField U) (nbhdField p v))‖
        ≤ (b / r) * Mk * (b0 + (b1 - b0) * discLambda p d S v) := hrhs_eq ▸ hnum_le
      _ ≤ (b / r) * Mk * ‖delRatio G p q S v‖ :=
          mul_le_mul_of_nonneg_left hRbd (by positivity)
  -- Part 2: extend `discM` to all binary eligible subsets `U ⊆ S` by induction on `U.card`
  refine ⟨hKS, fun U hU => ?_⟩
  suffices ∀ n : ℕ, ∀ U : Finset V, U.card = n → DiscEligibleSet G d S U →
      ‖fieldQ G p q S (indField U)‖ ≤ discM L b KT U.card from this U.card U rfl hU
  intro n
  induction n with
  | zero =>
    intro U hcard hUelig
    have hle : U.card ≤ KT := by omega
    rw [discM_eq_L_of_le hle]
    exact hMsmall U hUelig hle
  | succ m ih =>
    intro U hcard hUelig
    by_cases hle : U.card ≤ KT
    · rw [discM_eq_L_of_le hle]
      exact hMsmall U hUelig hle
    · push Not at hle
      have hne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvU⟩ := hne
      set U' := U.erase v
      have hv_elig : DiscEligible G d S v := hUelig.2 v hvU
      have hU'_card : U'.card = m := by rw [Finset.card_erase_of_mem hvU]; omega
      have hU'_eligS : DiscEligibleSet G d S U' :=
        ⟨(Finset.erase_subset v U).trans hUelig.1, fun u hu => hUelig.2 u (Finset.mem_erase.mp hu).2⟩
      have hU'_elig_ev : DiscEligibleSet G d (S.erase v) U' :=
        ⟨fun u hu => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, hUelig.1 (Finset.mem_erase.mp hu).2⟩,
         fun u hu => discEligible_erase (hUelig.2 u (Finset.mem_erase.mp hu).2) (Finset.mem_erase.mp hu).1⟩
      have hind_U : indField U = Function.update (indField U') v 1 := by
        funext x
        by_cases hxv : x = v
        · subst hxv; simp [indField, hvU]
        · simp [indField, U', hxv]
      have hind_U' : indField U' = Function.update (indField U') v 0 := by
        funext x
        by_cases hxv : x = v
        · subst hxv; simp [indField, U']
        · simp [Function.update_of_ne hxv]
      have hdiff : fieldQ G p q S (indField U) - fieldQ G p q S (indField U') =
          -(discK G p q S v U' / q) := by
        have hsub_u : fieldQ G p q S (indField U) - fieldQ G p q S (indField U') =
            fieldQ G p q S (Function.update (indField U') v 1) -
            fieldQ G p q S (Function.update (indField U') v 0) := by
          rw [← hind_U, ← hind_U']
        rw [hsub_u, fieldQ_update_sub hp hq (indField U') hv_elig.1 hZ (hZsub v hv_elig.1) 0 1]
        unfold discK
        simp only [sub_zero, Complex.ofReal_one, neg_mul, one_mul]
        rw [div_mul_eq_div_div_swap]
      have htri : ‖fieldQ G p q S (indField U)‖ ≤
          ‖fieldQ G p q S (indField U')‖ + ‖discK G p q S v U'‖ / ‖q‖ := by
        calc ‖fieldQ G p q S (indField U)‖
            = ‖fieldQ G p q S (indField U') + (fieldQ G p q S (indField U) - fieldQ G p q S (indField U'))‖ := by ring_nf
          _ ≤ ‖fieldQ G p q S (indField U')‖ + ‖fieldQ G p q S (indField U) - fieldQ G p q S (indField U')‖ :=
              norm_add_le _ _
          _ = ‖fieldQ G p q S (indField U')‖ + ‖discK G p q S v U'‖ / ‖q‖ := by
              rw [hdiff, norm_neg, norm_div]
      have hM' := ih U' hU'_card hU'_eligS
      have hK' := hKS v hv_elig U' hU'_elig_ev
      have hU_eq : U.card = U'.card + 1 := by omega
      rw [hU_eq, discM_succ_of_ge (by omega : KT ≤ U'.card)]
      calc ‖fieldQ G p q S (indField U)‖
          ≤ discM L b KT U'.card + ((b / r) * discM L b KT U'.card) / ‖q‖ := by
            linarith [div_le_div_of_nonneg_right hK' hqnorm.le]
        _ = (1 + b) * discM L b KT U'.card := by dsimp [r]; field_simp [hqnorm.ne']

end DiscreteLargeField

end ChromaticZeros
