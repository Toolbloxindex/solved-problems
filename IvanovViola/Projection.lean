module

public import IvanovViola.FifthRoots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 2: Supporting Projection and Single-Flip Parity Reduction

This module formalizes Section 2 of `PAPER.md`:
1. Every global maximizer `p` of `|Q(p)|` over even truth tables has `Q(p) ≠ 0`, and its
   central direction `eta0 = Q(p) / |Q(p)|` strictly separates `Q(p)` from every distinct sum.
2. Perturbing `eta0` along a small arc `eta(t) = eta0 * exp(i t)` preserves all strict
   separations while avoiding the five orthogonal directions `Re(star(eta) * z^j) = 0`.
3. By the linear identities `sum_j c_j = 0` and `c_k + c_{k+2} = h * c_{k+1}` (`h > 0`),
   the negative-projection residue set is either an adjacent pair `{k, k + 1}` or its complement.
4. Every maximizer of `|Q(p)|` over even truth tables comes from an adjacent residue pair
   with either no flip (if even) or a single bit flip (if odd), up to adding the constant `1`.
-/

@[expose] public section


namespace IvanovViola

open scoped BigOperators

/-- Boolean function taking value `1` on Hamming weights whose residue mod 5 lies in `S`. -/
def baseSet {n : ℕ} (S : Finset (ZMod 5)) (x : Fin n → Bool) : ZMod 2 :=
  if ((weight x : ℕ) : ZMod 5) ∈ S then 1 else 0

/-- Boolean function taking value `1` on the adjacent residue pair `{k, k + 1}` mod 5. -/
def basePair {n : ℕ} (k : ZMod 5) : (Fin n → Bool) → ZMod 2 :=
  baseSet ({k, k + 1} : Finset (ZMod 5))

/-- Flipping a single entry `a` of a Boolean function over `ZMod 2`. -/
def singleFlip {n : ℕ} (p : (Fin n → Bool) → ZMod 2) (a : Fin n → Bool) :
    (Fin n → Bool) → ZMod 2 :=
  fun x => p x + if x = a then 1 else 0

lemma isSymmetric_baseSet {n : ℕ} (S : Finset (ZMod 5)) : IsSymmetric (baseSet (n := n) S) :=
  isSymmetric_of_weight (fun w => if ((w : ℕ) : ZMod 5) ∈ S then 1 else 0) (fun _ => rfl)

lemma isSymmetric_basePair {n : ℕ} (k : ZMod 5) : IsSymmetric (basePair (n := n) k) :=
  isSymmetric_baseSet _

lemma baseSet_compl {n : ℕ} (S : Finset (ZMod 5)) (x : Fin n → Bool) :
    baseSet Sᶜ x = baseSet S x + 1 := by
  unfold baseSet
  by_cases h : ((weight x : ℕ) : ZMod 5) ∈ S
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h, h11]
  · simp [h]

section SupportingProjection

lemma exists_even_Qsum_ne_zero (n : ℕ) :
    ∃ q : (Fin n → Bool) → ZMod 2, IsEvenTable q ∧ Qsum q ≠ 0 := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · rw [isEvenTable_iff_sum_eq_zero]
    simp
  · rw [Qsum_zero_eq_pow]
    exact pow_ne_zero n one_add_zeta5_ne_zero

lemma norm_Qsum_pos_of_maximizer {n : ℕ} {p : (Fin n → Bool) → ZMod 2}
    (hmax : ∀ q : (Fin n → Bool) → ZMod 2, IsEvenTable q → ‖Qsum q‖ ≤ ‖Qsum p‖) :
    0 < ‖Qsum p‖ := by
  rcases exists_even_Qsum_ne_zero n with ⟨q0, hq0_even, hq0_ne⟩
  exact lt_of_lt_of_le (norm_pos_iff.mpr hq0_ne) (hmax q0 hq0_even)

/-- At the central direction `eta0 = Q(p) / ‖Q(p)‖`, every complex number `w ≠ Q(p)` with
`‖w‖ ≤ ‖Q(p)‖` has strictly smaller real projection onto `eta0`. -/
lemma central_projection_strict_lt {z w : ℂ} (hz : 0 < ‖z‖) (hw : ‖w‖ ≤ ‖z‖) (hne : w ≠ z) :
    (starRingEnd ℂ (z / (‖z‖ : ℂ)) * w).re < (starRingEnd ℂ (z / (‖z‖ : ℂ)) * z).re := by
  set η₀ : ℂ := z / (‖z‖ : ℂ)
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hz)
  have hnorm_η₀ : ‖η₀‖ = 1 := by
    simp [η₀, Complex.norm_real, ne_of_gt hz]
  have hη₀_mul_conj : η₀ * starRingEnd ℂ η₀ = 1 := by
    rw [Complex.mul_conj', hnorm_η₀]
    norm_num
  have hself : starRingEnd ℂ η₀ * z = (‖z‖ : ℂ) := by
    dsimp only [η₀]
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm, Complex.mul_conj']
    rw [sq, mul_div_cancel_right₀ _ hnorm_ne]
  have hself_re : (starRingEnd ℂ η₀ * z).re = ‖z‖ := by
    rw [hself, Complex.ofReal_re]
  rw [hself_re]
  set u : ℂ := starRingEnd ℂ η₀ * w
  have hu_norm : ‖u‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_conj, hnorm_η₀, one_mul]
    exact hw
  have hu_re_le : u.re ≤ ‖z‖ := (Complex.re_le_norm u).trans hu_norm
  refine lt_of_le_of_ne hu_re_le ?_
  intro hu_eq
  have hnormSq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have him : u.im = 0 := by
    have hsq_le : ‖u‖ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg u]
    nlinarith
  have hu_eq_real : u = (‖z‖ : ℂ) := by
    apply Complex.ext
    · simp [hu_eq]
    · simp [him]
  have hw_eq : w = z := by
    calc
      w = 1 * w := (one_mul w).symm
      _ = (η₀ * starRingEnd ℂ η₀) * w := by rw [hη₀_mul_conj]
      _ = η₀ * u := by ring
      _ = η₀ * (‖z‖ : ℂ) := by rw [hu_eq_real]
      _ = z := by
            dsimp only [η₀]
            exact div_mul_cancel₀ z hnorm_ne
  exact hne hw_eq

lemma one_sub_cos_le_of_nonneg_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - Real.cos t ≤ t := by
  have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    nlinarith
  have hsin_nonneg : 0 ≤ Real.sin (t / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.two_le_pi])
  have hsin_le : Real.sin (t / 2) ≤ t / 2 := Real.sin_le (by linarith)
  rw [hcos]
  nlinarith

lemma proj_rot_re (η₀ w : ℂ) (t : ℝ) :
    (starRingEnd ℂ (η₀ * Complex.exp ((t : ℂ) * Complex.I)) * w).re =
      (starRingEnd ℂ η₀ * w).re * Real.cos t + (starRingEnd ℂ η₀ * w).im * Real.sin t := by
  have hexp : starRingEnd ℂ (Complex.exp ((t : ℂ) * Complex.I)) =
      Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj]
    congr 1
    simp
  rw [map_mul, hexp]
  have hrew :
      starRingEnd ℂ η₀ * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) * w =
        (starRingEnd ℂ η₀ * w) * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
    ring
  rw [hrew, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg]
  ring

lemma exists_arc_pos_single {η₀ w : ℂ} (hw : 0 < (starRingEnd ℂ η₀ * w).re) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      0 < (starRingEnd ℂ (η₀ * Complex.exp ((t : ℂ) * Complex.I)) * w).re := by
  set a : ℝ := (starRingEnd ℂ η₀ * w).re
  set b : ℝ := (starRingEnd ℂ η₀ * w).im
  set δ : ℝ := min 1 (a / (2 * (a + |b| + 1)))
  have hden : 0 < 2 * (a + |b| + 1) := by
    have hab : 0 ≤ |b| := abs_nonneg b
    linarith
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hw hden)
  refine ⟨δ, hδ, fun t ht0 htδ => ?_⟩
  rw [proj_rot_re]
  have ht1 : t ≤ 1 := le_of_lt (lt_of_lt_of_le htδ (min_le_left _ _))
  have ht2 : t < a / (2 * (a + |b| + 1)) := lt_of_lt_of_le htδ (min_le_right _ _)
  have hcos : 1 - Real.cos t ≤ t := one_sub_cos_le_of_nonneg_le_one (le_of_lt ht0) ht1
  have hsin_nonneg : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt ht0) (by linarith [Real.two_le_pi])
  have hsin_le : Real.sin t ≤ t := Real.sin_le (le_of_lt ht0)
  have hbt : -(|b| * t) ≤ b * Real.sin t := by
    have h1 : -|b| ≤ b := neg_abs_le b
    have h2 : -|b| * Real.sin t ≤ b * Real.sin t := mul_le_mul_of_nonneg_right h1 hsin_nonneg
    have h3 : |b| * Real.sin t ≤ |b| * t := mul_le_mul_of_nonneg_left hsin_le (abs_nonneg b)
    linarith
  have hmul : (a + |b| + 1) * t < a / 2 := by
    have hmul' : t * (2 * (a + |b| + 1)) < a := (lt_div_iff₀ hden).mp ht2
    linarith
  have hcos_term : a * Real.cos t ≥ a - a * t := by nlinarith
  nlinarith

lemma exists_common_arc {ι : Type*} (S : Finset ι) (P : ι → ℝ → Prop)
    (hS : ∀ i ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → P i t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → ∀ i ∈ S, P i t := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨1, zero_lt_one, fun _ _ _ _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert a s ha ih =>
    rcases hS a (Finset.mem_insert_self a s) with ⟨δ₁, hδ₁, hP₁⟩
    rcases ih (fun i hi => hS i (Finset.mem_insert_of_mem hi)) with ⟨δ₂, hδ₂, hP₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht0 ht i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hP₁ t ht0 (lt_of_lt_of_le ht (min_le_left _ _))
    · exact hP₂ t ht0 (lt_of_lt_of_le ht (min_le_right _ _)) i his

/-- On `(0, pi / 2)`, a nonzero vector has at most one rotation orthogonal to the real axis. -/
lemma proj_rot_re_zero_unique {η₀ w : ℂ} (hη₀ : ‖η₀‖ = 1) (hw : ‖w‖ = 1)
    {t₁ t₂ : ℝ} (ht₁0 : 0 < t₁) (ht₁pi : t₁ < Real.pi / 2)
    (ht₂0 : 0 < t₂) (ht₂pi : t₂ < Real.pi / 2)
    (h1 : (starRingEnd ℂ (η₀ * Complex.exp ((t₁ : ℂ) * Complex.I)) * w).re = 0)
    (h2 : (starRingEnd ℂ (η₀ * Complex.exp ((t₂ : ℂ) * Complex.I)) * w).re = 0) :
    t₁ = t₂ := by
  rw [proj_rot_re] at h1 h2
  set z := starRingEnd ℂ η₀ * w
  have hz_norm : ‖z‖ = 1 := by
    simp [z, hη₀, hw]
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz_norm
    norm_num at hz_norm
  by_contra hne
  have hsin_ne : Real.sin (t₁ - t₂) ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < Real.sin (t₂ - t₁) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hneg : Real.sin (t₁ - t₂) = -Real.sin (t₂ - t₁) := by
        rw [← Real.sin_neg]
        congr 1
        ring
      linarith
    · have hpos : 0 < Real.sin (t₁ - t₂) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
  have hsub : Real.sin (t₁ - t₂) =
      Real.sin t₁ * Real.cos t₂ - Real.cos t₁ * Real.sin t₂ := Real.sin_sub t₁ t₂
  have him : z.im * Real.sin (t₁ - t₂) = 0 := by
    rw [hsub]
    linear_combination Real.cos t₂ * h1 - Real.cos t₁ * h2
  have hre : z.re * Real.sin (t₁ - t₂) = 0 := by
    rw [hsub]
    linear_combination Real.sin t₁ * h2 - Real.sin t₂ * h1
  have hz_im : z.im = 0 := (mul_eq_zero.mp him).resolve_right hsin_ne
  have hz_re : z.re = 0 := (mul_eq_zero.mp hre).resolve_right hsin_ne
  apply hz_ne
  apply Complex.ext <;> simp [hz_re, hz_im]

/-- Existence of a generic supporting unit direction `eta` for any norm maximizer `p`. -/
lemma exists_generic_supporting_direction {n : ℕ} {p : (Fin n → Bool) → ZMod 2}
    (hmax : ∀ q : (Fin n → Bool) → ZMod 2, IsEvenTable q → ‖Qsum q‖ ≤ ‖Qsum p‖) :
    ∃ η : ℂ, ‖η‖ = 1 ∧
      (∀ q : (Fin n → Bool) → ZMod 2, IsEvenTable q →
        (starRingEnd ℂ η * Qsum q).re ≤ (starRingEnd ℂ η * Qsum p).re) ∧
      (∀ j : ZMod 5, (starRingEnd ℂ η * zeta5 ^ j.val).re ≠ 0) := by
  classical
  have hpos : 0 < ‖Qsum p‖ := norm_Qsum_pos_of_maximizer hmax
  set η₀ : ℂ := Qsum p / (‖Qsum p‖ : ℂ)
  have hnorm_η₀ : ‖η₀‖ = 1 := by
    simp [η₀, Complex.norm_real, ne_of_gt hpos]
  let Bad : Finset ((Fin n → Bool) → ZMod 2) :=
    Finset.univ.filter (fun q => IsEvenTable q ∧ Qsum q ≠ Qsum p)
  have hBad : ∀ q ∈ Bad, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      0 < (starRingEnd ℂ (η₀ * Complex.exp ((t : ℂ) * Complex.I)) * (Qsum p - Qsum q)).re := by
    intro q hq
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hlt := central_projection_strict_lt hpos (hmax q hq.1) hq.2
    have hdiff : 0 < (starRingEnd ℂ η₀ * (Qsum p - Qsum q)).re := by
      rw [mul_sub, Complex.sub_re]
      linarith
    exact exists_arc_pos_single hdiff
  rcases exists_common_arc Bad _ hBad with ⟨δ, hδ, hδ_arc⟩
  set δ' : ℝ := min δ (Real.pi / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by linarith [Real.pi_pos])
  let tVal : Fin 6 → ℝ := fun m => δ' / ((m.val : ℝ) + 2)
  have htVal_pos : ∀ m : Fin 6, 0 < tVal m := by
    intro m
    dsimp [tVal]
    positivity
  have htVal_lt_δ' : ∀ m : Fin 6, tVal m < δ' := by
    intro m
    dsimp [tVal]
    rw [div_lt_iff₀ (by positivity)]
    have hm : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg m.val
    nlinarith
  have htVal_inj : Function.Injective tVal := by
    intro m₁ m₂ hEq
    dsimp [tVal] at hEq
    have h1 : ((m₁.val : ℝ) + 2) ≠ 0 := by positivity
    have h2 : ((m₂.val : ℝ) + 2) ≠ 0 := by positivity
    have hne0 : δ' ≠ 0 := ne_of_gt hδ'_pos
    field_simp [h1, h2, hne0] at hEq
    have hcast : (m₁.val : ℝ) = (m₂.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective hcast)
  let kill : Fin 5 → Finset (Fin 6) :=
    fun j => Finset.univ.filter (fun m =>
      (starRingEnd ℂ (η₀ * Complex.exp ((tVal m : ℂ) * Complex.I)) * zeta5 ^ j.val).re = 0)
  have hkill_card : ∀ j : Fin 5, (kill j).card ≤ 1 := by
    intro j
    refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ => ?_
    simp only [kill, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
    have hw : ‖zeta5 ^ j.val‖ = 1 := by rw [norm_pow, norm_zeta5, one_pow]
    have htEq := proj_rot_re_zero_unique hnorm_η₀ hw
      (htVal_pos m₁) (lt_of_lt_of_le (htVal_lt_δ' m₁) (min_le_right _ _))
      (htVal_pos m₂) (lt_of_lt_of_le (htVal_lt_δ' m₂) (min_le_right _ _))
      hm₁ hm₂
    exact htVal_inj htEq
  have hunion_card : (Finset.univ.biUnion kill).card ≤ 5 := by
    calc
      (Finset.univ.biUnion kill).card ≤ ∑ j : Fin 5, (kill j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin 5, 1 := Finset.sum_le_sum fun j _ => hkill_card j
      _ = 5 := by simp
  have hne_univ : Finset.univ.biUnion kill ≠ Finset.univ := by
    intro hEq
    have hcard := congrArg Finset.card hEq
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hex : ∃ m : Fin 6, m ∉ Finset.univ.biUnion kill := by
    by_contra hall
    push Not at hall
    apply hne_univ
    ext m
    simp [hall m]
  rcases hex with ⟨m, hm⟩
  set η : ℂ := η₀ * Complex.exp ((tVal m : ℂ) * Complex.I)
  refine ⟨η, ?_, ?_, ?_⟩
  · rw [norm_mul, hnorm_η₀, one_mul, Complex.norm_exp_ofReal_mul_I]
  · intro q hq
    by_cases hEq : Qsum q = Qsum p
    · rw [hEq]
    · have hqBad : q ∈ Bad := by simp [Bad, hq, hEq]
      have hpos_diff := hδ_arc (tVal m) (htVal_pos m)
        (lt_of_lt_of_le (htVal_lt_δ' m) (min_le_left _ _)) q hqBad
      have hsub : (starRingEnd ℂ η * (Qsum p - Qsum q)).re =
          (starRingEnd ℂ η * Qsum p).re - (starRingEnd ℂ η * Qsum q).re := by
        rw [mul_sub, Complex.sub_re]
      linarith
  · intro j
    have hj_not : m ∉ kill ⟨j.val, j.val_lt⟩ := by
      intro hmem
      exact hm (Finset.mem_biUnion.mpr ⟨⟨j.val, j.val_lt⟩, Finset.mem_univ _, hmem⟩)
    simp only [kill, Finset.mem_filter, Finset.mem_univ, true_and] at hj_not
    exact hj_not

end SupportingProjection

section HalfCircle

lemma zmod5_exhaust (k x : ZMod 5) :
    x = k ∨ x = k + 1 ∨ x = k + 2 ∨ x = k + 3 ∨ x = k + 4 := by
  have hd : ∀ d : ZMod 5, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by decide
  rcases hd (x - k) with h | h | h | h | h
  · left; exact eq_of_sub_eq_zero h
  · right; left; exact eq_add_of_sub_eq' h
  · right; right; left; exact eq_add_of_sub_eq' h
  · right; right; right; left; exact eq_add_of_sub_eq' h
  · right; right; right; right; exact eq_add_of_sub_eq' h

/-- Half-circle geometry on the 5 fifth roots of unity: if `c j = Re(star eta * z^j) ≠ 0`
for all `j : ZMod 5`, then `{j | c j < 0}` is an adjacent pair `{k, k + 1}` or its complement. -/
lemma negSet_is_adjacent_pair_or_compl {η : ℂ}
    (hc : ∀ j : ZMod 5, (starRingEnd ℂ η * zeta5 ^ j.val).re ≠ 0) :
    ∃ k : ZMod 5,
      Finset.univ.filter (fun j : ZMod 5 => (starRingEnd ℂ η * zeta5 ^ j.val).re < 0) =
        ({k, k + 1} : Finset (ZMod 5)) ∨
      Finset.univ.filter (fun j : ZMod 5 => (starRingEnd ℂ η * zeta5 ^ j.val).re < 0) =
        ({k, k + 1} : Finset (ZMod 5))ᶜ := by
  let c : ZMod 5 → ℝ := fun j => (starRingEnd ℂ η * zeta5 ^ j.val).re
  let S : Finset (ZMod 5) := Finset.univ.filter (fun j => c j < 0)
  have hsum : c 0 + c 1 + c 2 + c 3 + c 4 = 0 := by
    have h0 : starRingEnd ℂ η * (1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4) = 0 := by
      rw [zeta5_geom_sum, mul_zero]
    have hre := congrArg Complex.re h0
    have hv0 : (0 : ZMod 5).val = 0 := rfl
    have hv1 : (1 : ZMod 5).val = 1 := rfl
    have hv2 : (2 : ZMod 5).val = 2 := rfl
    have hv3 : (3 : ZMod 5).val = 3 := rfl
    have hv4 : (4 : ZMod 5).val = 4 := rfl
    dsimp only [c]
    rw [hv0, hv1, hv2, hv3, hv4]
    simpa [mul_add, add_assoc] using hre
  have hstep : ∀ k : ZMod 5, c k + c (k + 2) = goldenH * c (k + 1) := by
    intro k
    have hz1 : zeta5 ^ (k + 1).val = zeta5 ^ (k.val + 1) := by
      rw [zeta5_pow_mod (k.val + 1)]
      have hv : (k + 1).val = (k.val + 1) % 5 := by
        rw [ZMod.val_add]
        rfl
      rw [hv]
    have hz2 : zeta5 ^ (k + 2).val = zeta5 ^ (k.val + 2) := by
      rw [zeta5_pow_mod (k.val + 2)]
      have hv : (k + 2).val = (k.val + 2) % 5 := by
        rw [ZMod.val_add]
        rfl
      rw [hv]
    have hmul : starRingEnd ℂ η * zeta5 ^ k.val + starRingEnd ℂ η * zeta5 ^ (k + 2).val =
        (goldenH : ℂ) * (starRingEnd ℂ η * zeta5 ^ (k + 1).val) := by
      rw [hz1, hz2, ← mul_add, zeta5_step_two k.val]
      ring
    have hre := congrArg Complex.re hmul
    simpa [c, Complex.mul_re] using hre
  have hclosed_in : ∀ k : ZMod 5, k ∈ S → k + 2 ∈ S → k + 1 ∈ S := by
    intro k hk1 hk2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2 ⊢
    have h := hstep k
    nlinarith [goldenH_pos]
  have hclosed_out : ∀ k : ZMod 5, k ∉ S → k + 2 ∉ S → k + 1 ∉ S := by
    intro k hk1 hk2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk1 hk2 ⊢
    have hp1 : 0 < c k := lt_of_le_of_ne hk1 (hc k).symm
    have hp2 : 0 < c (k + 2) := lt_of_le_of_ne hk2 (hc (k + 2)).symm
    have h := hstep k
    nlinarith [goldenH_pos]
  have hS_ne_empty : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall : ∀ j : ZMod 5, 0 < c j := by
      intro j
      have hnot : j ∉ S := by rw [hempty]; exact Finset.notMem_empty j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact lt_of_le_of_ne hnot (hc j).symm
    linarith [hall 0, hall 1, hall 2, hall 3, hall 4]
  have hS_ne_univ : ∃ j : ZMod 5, j ∉ S := by
    by_contra hall
    push Not at hall
    have hneg : ∀ j : ZMod 5, c j < 0 := fun j => by
      have hj := hall j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hj
    linarith [hneg 0, hneg 1, hneg 2, hneg 3, hneg 4]
  have htrans : ∃ k : ZMod 5, k ∈ S ∧ k + 1 ∉ S := by
    rcases hS_ne_empty with ⟨a, ha⟩
    rcases hS_ne_univ with ⟨b, hb⟩
    by_contra hno
    push Not at hno
    have ha1 : a + 1 ∈ S := hno a ha
    have ha2 : a + 2 ∈ S := by
      have := hno (a + 1) ha1
      rwa [add_assoc] at this
    have ha3 : a + 3 ∈ S := by
      have := hno (a + 2) ha2
      rwa [add_assoc] at this
    have ha4 : a + 4 ∈ S := by
      have := hno (a + 3) ha3
      rwa [add_assoc] at this
    rcases zmod5_exhaust a b with rfl | rfl | rfl | rfl | rfl <;> exact hb (by assumption)
  rcases htrans with ⟨k, hk, hk1⟩
  have hk2 : k + 2 ∉ S := fun h2 => hk1 (hclosed_in k hk h2)
  have h41_eq : (k + 4) + 1 = k := by
    rw [add_assoc]
    have h5 : (4 + 1 : ZMod 5) = 0 := by decide
    rw [h5, add_zero]
  have h42_eq : (k + 4) + 2 = k + 1 := by
    rw [add_assoc]
    have h6 : (4 + 2 : ZMod 5) = 1 := by decide
    rw [h6]
  have hk4 : k + 4 ∈ S := by
    by_contra h4
    have hnot : (k + 4) + 1 ∉ S := hclosed_out (k + 4) h4 (by rwa [h42_eq])
    rw [h41_eq] at hnot
    exact hnot hk
  by_cases hk3 : k + 3 ∈ S
  · refine ⟨k + 1, Or.inr ?_⟩
    ext x
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
    have h11 : (k + 1) + 1 = k + 2 := by ring
    rw [h11]
    rcases zmod5_exhaust k x with hx | hx | hx | hx | hx <;> rw [hx]
    · have hne1 : k ≠ k + 1 := by
        intro h; exact (by decide : (0 : ZMod 5) ≠ 1) (add_left_cancel (by rw [add_zero]; exact h))
      have hne2 : k ≠ k + 2 := by
        intro h; exact (by decide : (0 : ZMod 5) ≠ 2) (add_left_cancel (by rw [add_zero]; exact h))
      exact ⟨fun _ => ⟨hne1, hne2⟩, fun _ => hk⟩
    · exact ⟨fun h => False.elim (hk1 h), fun h => False.elim (h.1 rfl)⟩
    · exact ⟨fun h => False.elim (hk2 h), fun h => False.elim (h.2 rfl)⟩
    · have hne1 : k + 3 ≠ k + 1 := by
        intro h; exact (by decide : (3 : ZMod 5) ≠ 1) (add_left_cancel h)
      have hne2 : k + 3 ≠ k + 2 := by
        intro h; exact (by decide : (3 : ZMod 5) ≠ 2) (add_left_cancel h)
      exact ⟨fun _ => ⟨hne1, hne2⟩, fun _ => hk3⟩
    · have hne1 : k + 4 ≠ k + 1 := by
        intro h; exact (by decide : (4 : ZMod 5) ≠ 1) (add_left_cancel h)
      have hne2 : k + 4 ≠ k + 2 := by
        intro h; exact (by decide : (4 : ZMod 5) ≠ 2) (add_left_cancel h)
      exact ⟨fun _ => ⟨hne1, hne2⟩, fun _ => hk4⟩
  · refine ⟨k + 4, Or.inl ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [h41_eq]
    rcases zmod5_exhaust k x with hx | hx | hx | hx | hx <;> rw [hx]
    · exact ⟨fun _ => Or.inr rfl, fun _ => hk⟩
    · have hne4 : k + 1 ≠ k + 4 := by
        intro h; exact (by decide : (1 : ZMod 5) ≠ 4) (add_left_cancel h)
      have hne0 : k + 1 ≠ k := by
        intro h; exact (by decide : (1 : ZMod 5) ≠ 0) (add_left_cancel (by rw [add_zero]; exact h))
      exact ⟨fun h => False.elim (hk1 h), fun h => False.elim (h.elim hne4 hne0)⟩
    · have hne4 : k + 2 ≠ k + 4 := by
        intro h; exact (by decide : (2 : ZMod 5) ≠ 4) (add_left_cancel h)
      have hne0 : k + 2 ≠ k := by
        intro h; exact (by decide : (2 : ZMod 5) ≠ 0) (add_left_cancel (by rw [add_zero]; exact h))
      exact ⟨fun h => False.elim (hk2 h), fun h => False.elim (h.elim hne4 hne0)⟩
    · have hne4 : k + 3 ≠ k + 4 := by
        intro h; exact (by decide : (3 : ZMod 5) ≠ 4) (add_left_cancel h)
      have hne0 : k + 3 ≠ k := by
        intro h; exact (by decide : (3 : ZMod 5) ≠ 0) (add_left_cancel (by rw [add_zero]; exact h))
      exact ⟨fun h => False.elim (hk3 h), fun h => False.elim (h.elim hne4 hne0)⟩
    · exact ⟨fun _ => Or.inl rfl, fun _ => hk4⟩

end HalfCircle

section ParityReduction

lemma proj_drop_eq_sum_diff {n : ℕ} (η : ℂ)
    (c : ZMod 5 → ℝ) (hc : ∀ j : ZMod 5, c j = (starRingEnd ℂ η * zeta5 ^ j.val).re)
    (q : (Fin n → Bool) → ZMod 2) :
    let pref : (Fin n → Bool) → ZMod 2 := fun x => if c ((weight x : ℕ) : ZMod 5) < 0 then 1 else 0
    (starRingEnd ℂ η * Qsum pref).re - (starRingEnd ℂ η * Qsum q).re =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => q x ≠ pref x),
        2 * |c ((weight x : ℕ) : ZMod 5)| := by
  intro pref
  have hlin : ∀ f : (Fin n → Bool) → ZMod 2,
      (starRingEnd ℂ η * Qsum f).re =
        ∑ x : Fin n → Bool, (if f x = 0 then (1 : ℝ) else -1) * c ((weight x : ℕ) : ZMod 5) := by
    intro f
    unfold Qsum
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [zeta5_pow_zmod5 (weight x), hc ((weight x : ℕ) : ZMod 5)]
    have hmul : starRingEnd ℂ η * (signZ2 (f x) * zeta5 ^ ((weight x : ℕ) : ZMod 5).val) =
        signZ2 (f x) * (starRingEnd ℂ η * zeta5 ^ ((weight x : ℕ) : ZMod 5).val) := by
      ring
    rw [hmul]
    rcases zmod2_eq_zero_or_one (f x) with hf | hf <;> simp [hf]
  rw [hlin pref, hlin q, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hEq : q x = pref x
  · simp [hEq]
  · rw [ite_eq_left hEq]
    dsimp only [pref] at hEq ⊢
    by_cases hneg : c ((weight x : ℕ) : ZMod 5) < 0
    · rw [ite_eq_left hneg] at hEq
      have hq0 : q x = 0 := by
        rcases zmod2_eq_zero_or_one (q x) with h | h
        · exact h
        · exact False.elim (hEq h)
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [hneg, ↓reduceIte, h10, hq0, abs_of_neg hneg]
      ring
    · rw [ite_eq_right hneg] at hEq
      have hq1 : q x = 1 := by
        rcases zmod2_eq_zero_or_one (q x) with h | h
        · exact False.elim (hEq h)
        · exact h
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [hneg, ↓reduceIte, hq1, h10, abs_of_nonneg (not_lt.mp hneg)]
      ring

lemma sum_eq_sum_add_diff_card {n : ℕ} (p q : (Fin n → Bool) → ZMod 2) :
    (∑ x : Fin n → Bool, q x) =
      (∑ x : Fin n → Bool, p x) +
        ((Finset.univ.filter (fun x : Fin n → Bool => q x ≠ p x)).card : ZMod 2) := by
  have hpoint : ∀ x : Fin n → Bool, q x = p x + (if q x ≠ p x then 1 else 0) := by
    intro x
    rcases zmod2_eq_zero_or_one (q x) with hq | hq <;>
      rcases zmod2_eq_zero_or_one (p x) with hp | hp
    · simp [hq, hp]
    · simp [hq, hp]; decide
    · simp [hq, hp]
    · simp [hq, hp]
  calc
    ∑ x : Fin n → Bool, q x
        = ∑ x : Fin n → Bool, (p x + if q x ≠ p x then 1 else 0) :=
          Finset.sum_congr rfl fun x _ => hpoint x
    _ = (∑ x : Fin n → Bool, p x) + ∑ x : Fin n → Bool, (if q x ≠ p x then (1 : ZMod 2) else 0) :=
          Finset.sum_add_distrib
    _ = (∑ x : Fin n → Bool, p x) +
          ((Finset.univ.filter (fun x : Fin n → Bool => q x ≠ p x)).card : ZMod 2) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Section 2 main reduction: every maximizer of `|Q(p)|` over even truth tables comes from
an adjacent residue pair `{k, k + 1}` with either zero flips (if even) or one flip (if odd),
up to adding the constant `1`. -/
theorem maximizer_eq_basePair_or_singleFlip {n : ℕ} (hn : 1 ≤ n)
    {p : (Fin n → Bool) → ZMod 2} (hp_even : IsEvenTable p)
    (hmax : ∀ q : (Fin n → Bool) → ZMod 2, IsEvenTable q → ‖Qsum q‖ ≤ ‖Qsum p‖) :
    ∃ (k : ZMod 5) (b : ZMod 2),
      (IsEvenTable (basePair (n := n) k) ∧ p = fun x => basePair k x + b) ∨
      (¬IsEvenTable (basePair (n := n) k) ∧
        ∃ a : Fin n → Bool, p = fun x => singleFlip (basePair k) a x + b) := by
  rcases exists_generic_supporting_direction hmax with ⟨η, _hη, hproj_max, hc_ne⟩
  let c : ZMod 5 → ℝ := fun j => (starRingEnd ℂ η * zeta5 ^ j.val).re
  let pref : (Fin n → Bool) → ZMod 2 := fun x => if c ((weight x : ℕ) : ZMod 5) < 0 then 1 else 0
  have hcost_min : ∀ q : (Fin n → Bool) → ZMod 2, IsEvenTable q →
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => p x ≠ pref x),
          2 * |c ((weight x : ℕ) : ZMod 5)|) ≤
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => q x ≠ pref x),
          2 * |c ((weight x : ℕ) : ZMod 5)|) := by
    intro q hq
    have hdp := proj_drop_eq_sum_diff η c (fun _ => rfl) p
    have hdq := proj_drop_eq_sum_diff η c (fun _ => rfl) q
    have hle := hproj_max q hq
    dsimp only at hdp hdq
    linarith
  have hterm_pos : ∀ x : Fin n → Bool, 0 < 2 * |c ((weight x : ℕ) : ZMod 5)| := by
    intro x
    have hne : c ((weight x : ℕ) : ZMod 5) ≠ 0 := hc_ne _
    have habs : 0 < |c ((weight x : ℕ) : ZMod 5)| := abs_pos.mpr hne
    linarith
  have hform_pref :
      (IsEvenTable pref ∧ p = pref) ∨
      (¬IsEvenTable pref ∧ ∃ a : Fin n → Bool, p = singleFlip pref a) := by
    by_cases hpref_even : IsEvenTable pref
    · left
      refine ⟨hpref_even, ?_⟩
      have hle := hcost_min pref hpref_even
      have hzero : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => pref x ≠ pref x),
          2 * |c ((weight x : ℕ) : ZMod 5)|) = 0 := by simp
      rw [hzero] at hle
      have hempty : Finset.univ.filter (fun x : Fin n → Bool => p x ≠ pref x) = ∅ := by
        by_contra hne
        rcases Finset.ne_empty_iff_nonempty.mp hne with ⟨a, ha⟩
        have hpos_sum : 0 < ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => p x ≠ pref x),
            2 * |c ((weight x : ℕ) : ZMod 5)| := by
          refine Finset.sum_pos' (fun x _ => le_of_lt (hterm_pos x)) ⟨a, ha, hterm_pos a⟩
        linarith
      funext x
      by_contra hne
      have hmem : x ∈ Finset.univ.filter (fun x : Fin n → Bool => p x ≠ pref x) := by
        simp [hne]
      rw [hempty] at hmem
      exact Finset.notMem_empty x hmem
    · right
      refine ⟨hpref_even, ?_⟩
      set D : Finset (Fin n → Bool) := Finset.univ.filter (fun x => p x ≠ pref x)
      have hD_nonempty : D.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hp_eq : p = pref := by
          funext x
          by_contra hne
          have hmem : x ∈ D := by simp [D, hne]
          rw [hempty] at hmem
          exact Finset.notMem_empty x hmem
        exact hpref_even (hp_eq ▸ hp_even)
      rcases hD_nonempty with ⟨a, ha⟩
      have hD_eq : D = {a} := by
        by_contra hne
        have hsub : {a} ⊂ D := by
          rw [Finset.ssubset_iff_subset_ne]
          exact ⟨Finset.singleton_subset_iff.mpr ha, Ne.symm hne⟩
        rcases Finset.exists_of_ssubset hsub with ⟨b, hbD, hba⟩
        have hba' : b ≠ a := by simpa using hba
        let qa : (Fin n → Bool) → ZMod 2 := singleFlip pref a
        have hqa_even : IsEvenTable qa := by
          rw [isEvenTable_iff_sum_eq_zero]
          have hsum_pref : ∑ x : Fin n → Bool, pref x = 1 := by
            rcases zmod2_eq_zero_or_one (∑ x : Fin n → Bool, pref x) with h0 | h1
            · exact False.elim (hpref_even ((isEvenTable_iff_sum_eq_zero pref).mpr h0))
            · exact h1
          have hsum_qa : ∑ x : Fin n → Bool, qa x = (∑ x : Fin n → Bool, pref x) + 1 := by
            unfold qa singleFlip
            rw [Finset.sum_add_distrib]
            simp
          rw [hsum_qa, hsum_pref]
          decide
        have hqa_diff : Finset.univ.filter (fun x : Fin n → Bool => qa x ≠ pref x) = {a} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            qa, singleFlip]
          by_cases hxa : x = a
          · subst hxa
            have hne1 : pref x + 1 ≠ pref x := by
              intro h
              have h10 : (1 : ZMod 2) = 0 := by
                have := congrArg (fun t => t - pref x) h
                simp at this
              exact (by decide : (1 : ZMod 2) ≠ 0) h10
            simp [hne1]
          · simp [hxa]
        have hle := hcost_min qa hqa_even
        rw [hqa_diff, Finset.sum_singleton] at hle
        have hlt : 2 * |c ((weight a : ℕ) : ZMod 5)| <
            ∑ x ∈ D, 2 * |c ((weight x : ℕ) : ZMod 5)| := by
          have hsplit : ∑ x ∈ D, 2 * |c ((weight x : ℕ) : ZMod 5)| =
              2 * |c ((weight a : ℕ) : ZMod 5)| +
                ∑ x ∈ D.erase a, 2 * |c ((weight x : ℕ) : ZMod 5)| := by
            rw [← Finset.add_sum_erase _ _ ha]
          have hrem_pos : 0 < ∑ x ∈ D.erase a, 2 * |c ((weight x : ℕ) : ZMod 5)| := by
            refine Finset.sum_pos' (fun x _ => le_of_lt (hterm_pos x))
              ⟨b, Finset.mem_erase.mpr ⟨hba', hbD⟩, hterm_pos b⟩
          linarith
        linarith
      refine ⟨a, ?_⟩
      funext x
      unfold singleFlip
      by_cases hxa : x = a
      · subst hxa
        have hmem : x ∈ D := by rw [hD_eq]; simp
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases zmod2_eq_zero_or_one (p x) with hp | hp <;>
          rcases zmod2_eq_zero_or_one (pref x) with hpr | hpr
        · exact False.elim (hmem (hp.trans hpr.symm))
        · simp [hp, hpr]; decide
        · simp [hp, hpr]
        · exact False.elim (hmem (hp.trans hpr.symm))
      · have hnot : x ∉ D := by rw [hD_eq]; simp [hxa]
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        simp [hxa, hnot]
  rcases negSet_is_adjacent_pair_or_compl hc_ne with ⟨k, hpair | hcompl⟩
  · have hpref_eq : pref = basePair (n := n) k := by
      funext x
      unfold pref basePair baseSet
      have hmem : ((weight x : ℕ) : ZMod 5) ∈ ({k, k + 1} : Finset (ZMod 5)) ↔
          c ((weight x : ℕ) : ZMod 5) < 0 := by
        rw [← hpair]
        simp [c]
      simp [hmem]
    rw [hpref_eq] at hform_pref
    refine ⟨k, 0, ?_⟩
    rcases hform_pref with ⟨heven, rfl⟩ | ⟨hodd, a, rfl⟩
    · left
      exact ⟨heven, by funext x; simp⟩
    · right
      exact ⟨hodd, a, by funext x; simp⟩
  · have hpref_eq : pref = fun x => basePair (n := n) k x + 1 := by
      funext x
      unfold basePair
      rw [← baseSet_compl]
      unfold pref baseSet
      have hmem : ((weight x : ℕ) : ZMod 5) ∈ ({k, k + 1} : Finset (ZMod 5))ᶜ ↔
          c ((weight x : ℕ) : ZMod 5) < 0 := by
        rw [← hcompl]
        simp [c]
      simp only [hmem]
    rw [hpref_eq, isEvenTable_add_const hn] at hform_pref
    refine ⟨k, 1, ?_⟩
    rcases hform_pref with ⟨heven, rfl⟩ | ⟨hodd, a, rfl⟩
    · left
      exact ⟨heven, rfl⟩
    · right
      refine ⟨hodd, a, ?_⟩
      funext x
      unfold singleFlip
      ring

end ParityReduction

end IvanovViola
