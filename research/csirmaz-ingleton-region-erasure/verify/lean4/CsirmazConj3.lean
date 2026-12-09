import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Formal Proof of Csirmaz–Csirmaz Conjecture 3 (`arXiv:2612.04559v2`)

This standalone Lean 4 file formalizes Theorem 1 of the fair-bit Ingleton region proof
(`csirmaz-ingleton-region-erasure/RESULT.md`), settling Conjecture 3 of
László Csirmaz and Előd P. Csirmaz, *On the Structure and Geometry of the Ingleton Region
for Pairs of Random Variables*, arXiv:2612.04559v2 (§7, Claim 8 & Conjecture 3, pp. 24–25):

* **Primary variables (`n` independent fair-bit erasure copies at `p = 1/2`):**
  `A^n : Fin n → Bool` is uniform (`2⁻ⁿ` on each bitstring), and `B^n = fun k => !(A^n k)`
  is the coordinatewise complement.
* **Auxiliary variables:** Arbitrary finite alphabets `(C D : Type)` with `[Fintype C] [Fintype D]`,
  and arbitrary joint probability distributions `P : (Fin n → Bool) → (Fin n → Bool) → C → D → ℝ`
  with the exact `(A^n, B^n)` marginal (covering all jointly randomized finite auxiliaries).
* **Coordinates (in bits, `log₂`):**
  `(I(A^n; B^n | C), I(A^n; B^n | D), I(C; D))`, defined verbatim from Shannon entropy
  `H(X) = (ln 2)⁻¹ ∑ x, negMulLog (p X x)` via the standard identities.
* **Regions:**
  - Ordinary closed region `W_half := closure W_half_raw` (`n = 1`).
  - Stabilized closed region `W_half_stab := closure (⋃ n ≥ 1, (1/n) • W_half_n n)`.
* **Main Theorems (zero `sorry`, standard axioms only):**
  1. `csirmaz_conj3_ineq`: Every `(x, y, z) ∈ W_half` satisfies
     `(1 - x)^2 * (1 - y)^2 ≤ 4 * Real.log 2 * (x + y + 2 * z - 1)`.
  2. `csirmaz_midpoint_lower_bound`: `(1/2, 1/2, z) ∈ W_half → 1 / (128 * Real.log 2) ≤ z`.
  3. `midpoint_mem_W_half_stab`: `(1/2, 1/2, 0) ∈ W_half_stab` (explicit two-copy witness).
  4. `csirmaz_conj3`: `W_half ⊂ W_half_stab` (strict enlargement under stabilization).
-/

open scoped BigOperators
open Real Finset

namespace CsirmazConj3

/-! ## Section 1: Self-Contained Finite Pinsker Inequality (Nats) -/

/-- Natural-log relative entropy `D(P ‖ Q) = ∑ i, P i * log (P i / Q i)` with `0 * log 0 = 0`. -/
noncomputable def klDiv {ι : Type*} [Fintype ι] (P Q : ι → ℝ) : ℝ :=
  ∑ i : ι, P i * Real.log (P i / Q i)

/-- Half-L1 total variation distance `TV(P, Q) = (1/2) * ∑ i, |P i - Q i|`. -/
noncomputable def tvDist {ι : Type*} [Fintype ι] (P Q : ι → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ i : ι, |P i - Q i|

/-- Scalar binary Pinsker inequality on `(0, 1)`:
`2 * (p - q)^2 ≤ p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))` for `p ∈ [0, 1]`, `q ∈ (0, 1)`. -/
lemma binary_pinsker_open {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  let g : ℝ → ℝ := fun t =>
    t * Real.log (t / q) + (1 - t) * Real.log ((1 - t) / (1 - q)) - 2 * (t - q) ^ 2
  let g' : ℝ → ℝ := fun t =>
    Real.log (t / q) - Real.log ((1 - t) / (1 - q)) - 4 * (t - q)
  have hderiv_g : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hq0' : q ≠ 0 := ne_of_gt hq0
    have hq1' : 1 - q ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x => x * Real.log (x / q)) (Real.log (t / q) + 1) t := by
      have hl : HasDerivAt (fun x => Real.log (x / q)) ((1 / q) / (t / q)) t :=
        ((hasDerivAt_id' t).div_const q).log (div_ne_zero ht0 hq0')
      have hm := (hasDerivAt_id' t).mul hl
      have heq : 1 * Real.log (t / q) + t * (1 / q / (t / q)) = Real.log (t / q) + 1 := by
        field_simp [ht0, hq0']
      exact heq ▸ hm
    have h2 : HasDerivAt (fun x => (1 - x) * Real.log ((1 - x) / (1 - q)))
        (-Real.log ((1 - t) / (1 - q)) - 1) t := by
      have hsub : HasDerivAt (fun x => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hl : HasDerivAt (fun x => Real.log ((1 - x) / (1 - q)))
          ((-1 / (1 - q)) / ((1 - t) / (1 - q))) t :=
        (hsub.div_const (1 - q)).log (div_ne_zero ht1 hq1')
      have hm := hsub.mul hl
      have heq : -1 * Real.log ((1 - t) / (1 - q)) + (1 - t) * (-1 / (1 - q) / ((1 - t) / (1 - q))) =
          -Real.log ((1 - t) / (1 - q)) - 1 := by
        field_simp [ht1, hq1']; ring
      exact heq ▸ hm
    have h3 : HasDerivAt (fun x => 2 * (x - q) ^ 2) (4 * (t - q)) t := by
      have hp := ((hasDerivAt_id' t).sub_const q).pow 2
      have hm := hp.const_mul 2
      have heq : 2 * (2 * (t - q) ^ (2 - 1) * 1) = 4 * (t - q) := by ring
      exact heq ▸ hm
    have hcomb := (h1.add h2).sub h3
    have heq : Real.log (t / q) + 1 + (-Real.log ((1 - t) / (1 - q)) - 1) - 4 * (t - q) = g' t := by
      simp only [g']; ring
    exact heq ▸ hcomb
  have hderiv_g' : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g' (t⁻¹ + (1 - t)⁻¹ - 4) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hq0' : q ≠ 0 := ne_of_gt hq0
    have hq1' : 1 - q ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x => Real.log (x / q)) t⁻¹ t := by
      have hl := ((hasDerivAt_id' t).div_const q).log (div_ne_zero ht0 hq0')
      have heq : 1 / q / (t / q) = t⁻¹ := by field_simp [ht0, hq0']
      exact heq ▸ hl
    have h2 : HasDerivAt (fun x => Real.log ((1 - x) / (1 - q))) (-(1 - t)⁻¹) t := by
      have hsub : HasDerivAt (fun x => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hl := (hsub.div_const (1 - q)).log (div_ne_zero ht1 hq1')
      have heq : -1 / (1 - q) / ((1 - t) / (1 - q)) = -(1 - t)⁻¹ := by field_simp [ht1, hq1']
      exact heq ▸ hl
    have h3 : HasDerivAt (fun x => 4 * (x - q)) 4 t := by
      simpa using ((hasDerivAt_id' t).sub_const q).const_mul (4 : ℝ)
    have hcomb := (h1.sub h2).sub h3
    have heq : t⁻¹ - -(1 - t)⁻¹ - 4 = t⁻¹ + (1 - t)⁻¹ - 4 := by ring
    exact heq ▸ hcomb
  have hmono_g' : MonotoneOn g' (Set.Ioo (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · exact fun t ht => (hderiv_g' t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv_g' t (by simpa [interior_Ioo] using ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hderiv_g' t ht).deriv]
      have ht0 : 0 < t := ht.1
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      have hsq : 0 ≤ (1 - 2 * t) ^ 2 := sq_nonneg _
      have hden : 0 < t * (1 - t) := mul_pos ht0 ht1
      have hrew : t⁻¹ + (1 - t)⁻¹ - 4 = (1 - 2 * t) ^ 2 / (t * (1 - t)) := by
        field_simp [ne_of_gt ht0, ne_of_gt ht1]
        ring
      rw [hrew]
      exact div_nonneg hsq hden.le
  have hg'_q : g' q = 0 := by
    simp [g', div_self (ne_of_gt hq0), div_self (by linarith : 1 - q ≠ 0)]
  have hg_q : g q = 0 := by
    simp [g, div_self (ne_of_gt hq0), div_self (by linarith : 1 - q ≠ 0)]
  have hcont_g : ContinuousOn g (Set.Icc 0 1) := by
    have hq0' : q ≠ 0 := ne_of_gt hq0
    have hq1' : 1 - q ≠ 0 := by linarith
    have heq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        g t = -Real.negMulLog t - t * Real.log q
              - Real.negMulLog (1 - t) - (1 - t) * Real.log (1 - q) - 2 * (t - q) ^ 2 := by
      intro t _
      simp only [g, Real.negMulLog]
      by_cases ht0 : t = 0
      · subst ht0; simp
      · by_cases ht1 : t = 1
        · subst ht1; simp
        · have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
          rw [Real.log_div ht0 hq0', Real.log_div h1t hq1']
          ring
    refine ContinuousOn.congr ?_ heq
    fun_prop
  have hge : 0 ≤ g p := by
    rcases le_total p q with hpq | hqp
    · -- `g` is antitone on `[0, q]` since `g' ≤ 0` on `(0, q)`
      have hanti : AntitoneOn g (Set.Icc 0 q) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 q)
        · exact hcont_g.mono (Set.Icc_subset_Icc_right hq1.le)
        · intro t ht
          rw [interior_Icc] at ht
          exact (hderiv_g t ⟨ht.1, lt_trans ht.2 hq1⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_trans ht.2 hq1⟩
          rw [(hderiv_g t ht_oo).deriv, ← hg'_q]
          exact hmono_g' ht_oo ⟨hq0, hq1⟩ ht.2.le
      rw [← hg_q]
      exact hanti ⟨hp0, hpq⟩ ⟨hq0.le, le_refl q⟩ hpq
    · -- `g` is monotone on `[q, 1]` since `g' ≥ 0` on `(q, 1)`
      have hmono : MonotoneOn g (Set.Icc q 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc q 1)
        · exact hcont_g.mono (Set.Icc_subset_Icc_left hq0.le)
        · intro t ht
          rw [interior_Icc] at ht
          exact (hderiv_g t ⟨lt_trans hq0 ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hq0 ht.1, ht.2⟩
          rw [(hderiv_g t ht_oo).deriv, ← hg'_q]
          exact hmono_g' ⟨hq0, hq1⟩ ht_oo ht.1.le
      rw [← hg_q]
      exact hmono ⟨le_refl q, hq1.le⟩ ⟨hqp, hp1⟩ hqp
  simpa [g] using sub_nonneg.mp hge

/-- Log-sum inequality on a finite set `s`:
`(∑ i ∈ s, P i) * log ((∑ i ∈ s, P i) / (∑ i ∈ s, Q i)) ≤ ∑ i ∈ s, P i * log (P i / Q i)`
for nonnegative `P, Q` with `Q i = 0 → P i = 0`. -/
lemma log_sum_ineq {ι : Type*} (s : Finset ι) (P Q : ι → ℝ)
    (hP : ∀ i ∈ s, 0 ≤ P i) (hQ : ∀ i ∈ s, 0 ≤ Q i)
    (habs : ∀ i ∈ s, Q i = 0 → P i = 0) :
    (∑ i ∈ s, P i) * Real.log ((∑ i ∈ s, P i) / (∑ i ∈ s, Q i)) ≤
      ∑ i ∈ s, P i * Real.log (P i / Q i) := by
  set S_P := ∑ i ∈ s, P i
  set S_Q := ∑ i ∈ s, Q i
  have hSQ_nonneg : 0 ≤ S_Q := sum_nonneg hQ
  by_cases hSQ0 : S_Q = 0
  · have hQ0 : ∀ i ∈ s, Q i = 0 := (sum_eq_zero_iff_of_nonneg hQ).mp hSQ0
    have hP0 : ∀ i ∈ s, P i = 0 := fun i hi => habs i hi (hQ0 i hi)
    have hSP0 : S_P = 0 := sum_eq_zero hP0
    have hrhs : ∑ i ∈ s, P i * Real.log (P i / Q i) = 0 :=
      sum_eq_zero fun i hi => by simp [hP0 i hi]
    simp [hSP0, hrhs]
  · have hSQ_pos : 0 < S_Q := lt_of_le_of_ne hSQ_nonneg (Ne.symm hSQ0)
    have hconv := Real.convexOn_mul_log.map_sum_le
      (t := s) (w := fun i => Q i / S_Q) (p := fun i => P i / Q i)
      (fun i hi => div_nonneg (hQ i hi) hSQ_pos.le)
      (by rw [← sum_div, div_self hSQ0])
      (fun i hi => div_nonneg (hP i hi) (hQ i hi))
    have hLHS_arg : ∑ i ∈ s, (Q i / S_Q) * (P i / Q i) = S_P / S_Q := by
      have hterm : ∀ i ∈ s, (Q i / S_Q) * (P i / Q i) = P i / S_Q := by
        intro i hi
        by_cases hqi : Q i = 0
        · simp [hqi, habs i hi hqi]
        · field_simp [hqi, hSQ0]
      rw [sum_congr rfl hterm, ← sum_div]
    have hRHS_eq : ∑ i ∈ s, (Q i / S_Q) * ((P i / Q i) * Real.log (P i / Q i)) =
        (∑ i ∈ s, P i * Real.log (P i / Q i)) / S_Q := by
      have hterm : ∀ i ∈ s, (Q i / S_Q) * ((P i / Q i) * Real.log (P i / Q i)) =
          (P i * Real.log (P i / Q i)) / S_Q := by
        intro i hi
        by_cases hqi : Q i = 0
        · simp [hqi, habs i hi hqi]
        · field_simp [hqi, hSQ0]
      rw [sum_congr rfl hterm, ← sum_div]
    simp only [smul_eq_mul] at hconv
    rw [hLHS_arg, hRHS_eq] at hconv
    have hmul := mul_le_mul_of_nonneg_right hconv hSQ_pos.le
    rw [div_mul_cancel₀ _ hSQ0] at hmul
    have hmul_lhs : S_P / S_Q * Real.log (S_P / S_Q) * S_Q = S_P * Real.log (S_P / S_Q) := by
      rw [mul_right_comm, div_mul_cancel₀ _ hSQ0]
    rwa [hmul_lhs] at hmul

/-- Finite Pinsker inequality in nats (squared form, no square roots needed):
`2 * tvDist P Q ^ 2 ≤ klDiv P Q`. -/
theorem two_mul_tvDist_sq_le_klDiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : ι → ℝ) (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i)
    (hsumP : ∑ i, P i = 1) (hsumQ : ∑ i, Q i = 1)
    (habs : ∀ i, Q i = 0 → P i = 0) :
    2 * tvDist P Q ^ 2 ≤ klDiv P Q := by
  classical
  let E : Finset ι := Finset.univ.filter (fun i => Q i ≤ P i)
  let Ec : Finset ι := Finset.univ.filter (fun i => ¬ Q i ≤ P i)
  have hdisj : Disjoint E Ec := disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : E ∪ Ec = Finset.univ := by
    ext i; simp only [E, Ec, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
  set p := ∑ i ∈ E, P i
  set q := ∑ i ∈ E, Q i
  have hp_c : ∑ i ∈ Ec, P i = 1 - p := by
    have := sum_union hdisj (f := P)
    rw [hunion, hsumP] at this
    linarith
  have hq_c : ∑ i ∈ Ec, Q i = 1 - q := by
    have := sum_union hdisj (f := Q)
    rw [hunion, hsumQ] at this
    linarith
  have htv_eq : tvDist P Q = p - q := by
    have hsum_abs : ∑ i : ι, |P i - Q i| = 2 * (p - q) := by
      rw [← hunion, sum_union hdisj]
      have h1 : ∑ i ∈ E, |P i - Q i| = p - q := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i hi => ?_
        have hle : Q i ≤ P i := (mem_filter.mp hi).2
        exact abs_of_nonneg (sub_nonneg.mpr hle)
      have h2 : ∑ i ∈ Ec, |P i - Q i| = (1 - q) - (1 - p) := by
        rw [← hq_c, ← hp_c, ← sum_sub_distrib]
        refine sum_congr rfl fun i hi => ?_
        have hlt : P i < Q i := not_le.mp (mem_filter.mp hi).2
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      rw [h1, h2]; ring
    simp only [tvDist, hsum_abs]; ring
  have hkl_split : klDiv P Q =
      (∑ i ∈ E, P i * Real.log (P i / Q i)) + (∑ i ∈ Ec, P i * Real.log (P i / Q i)) := by
    simp only [klDiv]
    rw [← hunion, sum_union hdisj]
  have h1 := log_sum_ineq E P Q (fun i _ => hP i) (fun i _ => hQ i) (fun i _ => habs i)
  have h2 := log_sum_ineq Ec P Q (fun i _ => hP i) (fun i _ => hQ i) (fun i _ => habs i)
  rw [hp_c, hq_c] at h2
  have hp0 : 0 ≤ p := sum_nonneg fun i _ => hP i
  have hp1 : p ≤ 1 := by linarith [sum_nonneg (s := Ec) (f := P) fun i _ => hP i]
  have hq0 : 0 ≤ q := sum_nonneg fun i _ => hQ i
  have hq1 : q ≤ 1 := by linarith [sum_nonneg (s := Ec) (f := Q) fun i _ => hQ i]
  rw [htv_eq, hkl_split]
  by_cases hq_eq0 : q = 0
  · have hQ0 : ∀ i ∈ E, Q i = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => hQ i).mp hq_eq0
    have hP0 : ∀ i ∈ E, P i = 0 := fun i hi => habs i (hQ0 i hi)
    have hp_eq0 : p = 0 := sum_eq_zero hP0
    have hkl_nonneg : 0 ≤ (∑ i ∈ E, P i * Real.log (P i / Q i)) +
        (∑ i ∈ Ec, P i * Real.log (P i / Q i)) := by
      have : p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) = 0 := by
        simp [hp_eq0, hq_eq0]
      linarith
    simpa [hp_eq0, hq_eq0] using hkl_nonneg
  · by_cases hq_eq1 : q = 1
    · have hQc0 : ∑ i ∈ Ec, Q i = 0 := by linarith
      have hQ0 : ∀ i ∈ Ec, Q i = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => hQ i).mp hQc0
      have hP0 : ∀ i ∈ Ec, P i = 0 := fun i hi => habs i (hQ0 i hi)
      have hp_eq1 : p = 1 := by linarith [sum_eq_zero hP0]
      have hkl_nonneg : 0 ≤ (∑ i ∈ E, P i * Real.log (P i / Q i)) +
          (∑ i ∈ Ec, P i * Real.log (P i / Q i)) := by
        have : p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) = 0 := by
          simp [hp_eq1, hq_eq1]
        linarith
      simpa [hp_eq1, hq_eq1] using hkl_nonneg
    · have hbin := binary_pinsker_open hp0 hp1
        (lt_of_le_of_ne hq0 (Ne.symm hq_eq0)) (lt_of_le_of_ne hq1 hq_eq1)
      linarith

/-! ## Section 2: Binary Entropy Chord Bound -/

/-- Chord upper bound on binary entropy deficit (in nats):
`0 ≤ log 2 - binEntropy s ≤ log 2 * |2 * s - 1|` for all `s ∈ [0, 1]`. -/
lemma log_two_sub_binEntropy_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.log 2 - Real.binEntropy s ≤ Real.log 2 * |2 * s - 1| := by
  have hconc := Real.strictConcave_binEntropy.concaveOn
  rcases le_total s (2⁻¹ : ℝ) with hs | hs
  · have h1 : 0 ≤ 1 - 2 * s := by linarith
    have h2 : 0 ≤ 2 * s := by linarith
    have hsum : (1 - 2 * s) + 2 * s = 1 := by ring
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
    have hhalf : (2⁻¹ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hle := hconc.2 h0mem hhalf h1 h2 hsum
    have harg : (1 - 2 * s) • (0 : ℝ) + (2 * s) • (2⁻¹ : ℝ) = s := by
      simp only [smul_eq_mul]; ring
    rw [harg, Real.binEntropy_zero, Real.binEntropy_two_inv] at hle
    simp only [smul_eq_mul, mul_zero, zero_add] at hle
    rw [abs_of_nonpos (by linarith : 2 * s - 1 ≤ 0)]
    linarith
  · have h1 : 0 ≤ 2 - 2 * s := by linarith
    have h2 : 0 ≤ 2 * s - 1 := by linarith
    have hsum : (2 - 2 * s) + (2 * s - 1) = 1 := by ring
    have hhalf : (2⁻¹ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
    have hle := hconc.2 hhalf h1mem h1 h2 hsum
    have harg : (2 - 2 * s) • (2⁻¹ : ℝ) + (2 * s - 1) • (1 : ℝ) = s := by
      simp only [smul_eq_mul]; ring
    rw [harg, Real.binEntropy_one, Real.binEntropy_two_inv] at hle
    simp only [smul_eq_mul, mul_zero, add_zero] at hle
    rw [abs_of_nonneg h2]
    linarith

/-! ## Section 3: Exact Shannon Entropy, Fair-Bit Laws, and Ingleton Regions -/

/-- Natural-log Shannon entropy of a discrete distribution `p : α → ℝ`. -/
noncomputable def Hnat {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a : α, Real.negMulLog (p a)

/-- Shannon entropy in bits (`log₂`). -/
noncomputable def Hbits {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  Hnat p / Real.log 2

/-- Coordinatewise complement on `n` bits (`B^n = 1 - A^n`). -/
def bitCompl {n : ℕ} (a : Fin n → Bool) : Fin n → Bool :=
  fun k => !(a k)

lemma bitCompl_involutive {n : ℕ} (a : Fin n → Bool) : bitCompl (bitCompl a) = a := by
  ext k; simp [bitCompl]

/-- An admissible finite joint probability distribution for `n` independent fair-bit
erasure copies `(A^n, B^n)` (`p = 1/2`, so `A^n` is uniform on `{0,1}^n` and `B^n = bitCompl A^n`)
jointly distributed with arbitrary finite auxiliary random variables `(C, D)`. -/
structure FairBitLaw (n : ℕ) (C D : Type) [Fintype C] [Fintype D] where
  P : (Fin n → Bool) → (Fin n → Bool) → C → D → ℝ
  nonneg : ∀ a b c d, 0 ≤ P a b c d
  ab_marginal : ∀ a b, ∑ c : C, ∑ d : D, P a b c d =
    if b = bitCompl a then ((2 : ℝ)⁻¹) ^ n else 0

namespace FairBitLaw

variable {n : ℕ} {C D : Type} [Fintype C] [Fintype D] (L : FairBitLaw n C D)

lemma eq_zero_of_ne_compl {a b : Fin n → Bool} (h : b ≠ bitCompl a) (c : C) (d : D) :
    L.P a b c d = 0 := by
  have hsum : ∑ c' : C, ∑ d' : D, L.P a b c' d' = 0 := by
    rw [L.ab_marginal, if_neg h]
  have hc : ∑ d' : D, L.P a b c d' = 0 :=
    (sum_eq_zero_iff_of_nonneg fun c' _ => sum_nonneg fun d' _ => L.nonneg a b c' d').mp hsum c (mem_univ c)
  exact (sum_eq_zero_iff_of_nonneg fun d' _ => L.nonneg a b c d').mp hc d (mem_univ d)

/-- Marginal probability distributions of `(A,B,C,D)`. -/
def pA (a : Fin n → Bool) : ℝ := ∑ b, ∑ c, ∑ d, L.P a b c d
def pC (c : C) : ℝ := ∑ a, ∑ b, ∑ d, L.P a b c d
def pD (d : D) : ℝ := ∑ a, ∑ b, ∑ c, L.P a b c d
def pCD (cd : C × D) : ℝ := ∑ a, ∑ b, L.P a b cd.1 cd.2
def pAC (ac : (Fin n → Bool) × C) : ℝ := ∑ b, ∑ d, L.P ac.1 b ac.2 d
def pBC (bc : (Fin n → Bool) × C) : ℝ := ∑ a, ∑ d, L.P a bc.1 bc.2 d
def pABC (abc : (Fin n → Bool) × (Fin n → Bool) × C) : ℝ := ∑ d, L.P abc.1 abc.2.1 abc.2.2 d
def pAD (ad : (Fin n → Bool) × D) : ℝ := ∑ b, ∑ c, L.P ad.1 b c ad.2
def pBD (bd : (Fin n → Bool) × D) : ℝ := ∑ a, ∑ c, L.P a bd.1 c bd.2
def pABD (abd : (Fin n → Bool) × (Fin n → Bool) × D) : ℝ := ∑ c, L.P abd.1 abd.2.1 c abd.2.2
def pACD (acd : (Fin n → Bool) × C × D) : ℝ := ∑ b, L.P acd.1 b acd.2.1 acd.2.2

/-- Exact Ingleton coordinates `(I(A^n; B^n | C), I(A^n; B^n | D), I(C; D))` in bits,
matching Definition 1 of Csirmaz & Csirmaz (`arXiv:2612.04559v2`) verbatim. -/
noncomputable def condMI_AB_given_C : ℝ :=
  Hbits L.pAC + Hbits L.pBC - Hbits L.pABC - Hbits L.pC

noncomputable def condMI_AB_given_D : ℝ :=
  Hbits L.pAD + Hbits L.pBD - Hbits L.pABD - Hbits L.pD

noncomputable def mutualInfo_CD : ℝ :=
  Hbits L.pC + Hbits L.pD - Hbits L.pCD

noncomputable def coords : ℝ × ℝ × ℝ :=
  (L.condMI_AB_given_C, L.condMI_AB_given_D, L.mutualInfo_CD)

/-! ### Exact Equivalence `I(A^n; B^n | C) = H(A^n | C)` and `I(A^n; B^n | D) = H(A^n | D)` -/

lemma pBC_eq_pAC (b : Fin n → Bool) (c : C) : L.pBC (b, c) = L.pAC (bitCompl b, c) := by
  simp only [pBC, pAC]
  have h1 : ∑ a : Fin n → Bool, ∑ d : D, L.P a b c d =
      ∑ d : D, L.P (bitCompl b) b c d := by
    rw [Finset.sum_eq_single (bitCompl b)]
    · intro a _ ha
      refine sum_eq_zero fun d _ => L.eq_zero_of_ne_compl ?_ c d
      intro hb
      apply ha
      rw [hb, bitCompl_involutive]
    · intro h; exact absurd (mem_univ _) h
  have h2 : ∑ b' : Fin n → Bool, ∑ d : D, L.P (bitCompl b) b' c d =
      ∑ d : D, L.P (bitCompl b) b c d := by
    rw [Finset.sum_eq_single b]
    · intro b' _ hb'
      refine sum_eq_zero fun d _ => L.eq_zero_of_ne_compl ?_ c d
      rwa [bitCompl_involutive]
    · intro h; exact absurd (mem_univ _) h
  rw [h1, h2]

lemma Hnat_pBC_eq_Hnat_pAC : Hnat L.pBC = Hnat L.pAC := by
  simp only [Hnat]
  let e : ((Fin n → Bool) × C) ≃ ((Fin n → Bool) × C) :=
    Equiv.prodCongr ⟨bitCompl, bitCompl, bitCompl_involutive, bitCompl_involutive⟩ (Equiv.refl C)
  rw [← Equiv.sum_comp e.symm]
  refine sum_congr rfl fun ac _ => ?_
  show Real.negMulLog (L.pBC (bitCompl ac.1, ac.2)) = Real.negMulLog (L.pAC ac)
  rw [L.pBC_eq_pAC, bitCompl_involutive]

lemma Hnat_pABC_eq_Hnat_pAC : Hnat L.pABC = Hnat L.pAC := by
  simp only [Hnat]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (bitCompl a)]
  · refine sum_congr rfl fun c _ => ?_
    congr 1
    simp only [pABC, pAC]
    symm
    rw [Finset.sum_eq_single (bitCompl a)]
    · intro b _ hb
      exact sum_eq_zero fun d _ => L.eq_zero_of_ne_compl hb c d
    · intro h; exact absurd (mem_univ _) h
  · intro b _ hb
    refine sum_eq_zero fun c _ => ?_
    have h0 : L.pABC (a, b, c) = 0 := sum_eq_zero fun d _ => L.eq_zero_of_ne_compl hb c d
    simp [h0]
  · intro h; exact absurd (mem_univ _) h

lemma condMI_AB_given_C_eq : L.condMI_AB_given_C = Hbits L.pAC - Hbits L.pC := by
  simp only [condMI_AB_given_C, Hbits, L.Hnat_pBC_eq_Hnat_pAC, L.Hnat_pABC_eq_Hnat_pAC]
  ring

lemma pBD_eq_pAD (b : Fin n → Bool) (d : D) : L.pBD (b, d) = L.pAD (bitCompl b, d) := by
  simp only [pBD, pAD]
  have h1 : ∑ a : Fin n → Bool, ∑ c : C, L.P a b c d =
      ∑ c : C, L.P (bitCompl b) b c d := by
    rw [Finset.sum_eq_single (bitCompl b)]
    · intro a _ ha
      refine sum_eq_zero fun c _ => L.eq_zero_of_ne_compl ?_ c d
      intro hb; apply ha; rw [hb, bitCompl_involutive]
    · intro h; exact absurd (mem_univ _) h
  have h2 : ∑ b' : Fin n → Bool, ∑ c : C, L.P (bitCompl b) b' c d =
      ∑ c : C, L.P (bitCompl b) b c d := by
    rw [Finset.sum_eq_single b]
    · intro b' _ hb'
      refine sum_eq_zero fun c _ => L.eq_zero_of_ne_compl ?_ c d
      rwa [bitCompl_involutive]
    · intro h; exact absurd (mem_univ _) h
  rw [h1, h2]

lemma Hnat_pBD_eq_Hnat_pAD : Hnat L.pBD = Hnat L.pAD := by
  simp only [Hnat]
  let e : ((Fin n → Bool) × D) ≃ ((Fin n → Bool) × D) :=
    Equiv.prodCongr ⟨bitCompl, bitCompl, bitCompl_involutive, bitCompl_involutive⟩ (Equiv.refl D)
  rw [← Equiv.sum_comp e.symm]
  refine sum_congr rfl fun ad _ => ?_
  show Real.negMulLog (L.pBD (bitCompl ad.1, ad.2)) = Real.negMulLog (L.pAD ad)
  rw [L.pBD_eq_pAD, bitCompl_involutive]

lemma Hnat_pABD_eq_Hnat_pAD : Hnat L.pABD = Hnat L.pAD := by
  simp only [Hnat]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (bitCompl a)]
  · refine sum_congr rfl fun d _ => ?_
    congr 1
    simp only [pABD, pAD]
    symm
    rw [Finset.sum_eq_single (bitCompl a)]
    · intro b _ hb
      exact sum_eq_zero fun c _ => L.eq_zero_of_ne_compl hb c d
    · intro h; exact absurd (mem_univ _) h
  · intro b _ hb
    refine sum_eq_zero fun d _ => ?_
    have h0 : L.pABD (a, b, d) = 0 := sum_eq_zero fun c _ => L.eq_zero_of_ne_compl hb c d
    simp [h0]
  · intro h; exact absurd (mem_univ _) h

lemma condMI_AB_given_D_eq : L.condMI_AB_given_D = Hbits L.pAD - Hbits L.pD := by
  simp only [condMI_AB_given_D, Hbits, L.Hnat_pBD_eq_Hnat_pAD, L.Hnat_pABD_eq_Hnat_pAD]
  ring

end FairBitLaw

/-- Raw finite-alphabet Ingleton image for `n` independent fair-bit erasure copies (`p = 1/2`). -/
def W_half_n (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {v | ∃ (C D : Type) (_ : Fintype C) (_ : Fintype D) (L : FairBitLaw n C D), L.coords = v}

/-- Ordinary closed Ingleton region `W_{1/2}` (`n = 1`). -/
def W_half : Set (ℝ × ℝ × ℝ) :=
  closure (W_half_n 1)

/-- Stabilized closed Ingleton region `W_{1/2}^* = closure (⋃_{n ≥ 1} (1/n) W_{1/2}^{(n)})`. -/
def W_half_stab : Set (ℝ × ℝ × ℝ) :=
  closure (⋃ (n : ℕ) (_ : 0 < n),
    (fun p : ℝ × ℝ × ℝ => ((n : ℝ)⁻¹ * p.1, (n : ℝ)⁻¹ * p.2.1, (n : ℝ)⁻¹ * p.2.2)) '' W_half_n n)

lemma W_half_subset_W_half_stab : W_half ⊆ W_half_stab := by
  apply closure_mono
  intro v hv
  refine Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨Nat.one_pos, ?_⟩⟩
  refine ⟨v, hv, ?_⟩
  simp

/-! ## Section 4: Proof of Theorem 1 (Core Analytical Inequality on `W_{1/2}`) -/

section SingleCopyProof

variable {C D : Type} [Fintype C] [Fintype D]
variable (L : FairBitLaw 1 C D)

private def b0 : Fin 1 → Bool := fun _ => false
private def b1 : Fin 1 → Bool := fun _ => true

private lemma fin1_bool_cases (a : Fin 1 → Bool) : a = b0 ∨ a = b1 := by
  cases h : a 0
  · left; ext i; fin_cases i; exact h
  · right; ext i; fin_cases i; exact h

private lemma b0_ne_b1 : b0 ≠ b1 := by
  intro h
  have := congr_fun h 0
  simp [b0, b1] at this

private lemma sum_fin1_bool (f : (Fin 1 → Bool) → ℝ) :
    ∑ a : Fin 1 → Bool, f a = f b0 + f b1 := by
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {b0, b1} := by
    ext a
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact fin1_bool_cases a
  rw [huniv, sum_pair b0_ne_b1]

/-- Joint mass `p0(c, d) = P(A=0, C=c, D=d)` and `p1(c, d) = P(A=1, C=c, D=d)`. -/
private def m0 (cd : C × D) : ℝ := L.pACD (b0, cd)
private def m1 (cd : C × D) : ℝ := L.pACD (b1, cd)

private lemma m0_nonneg (cd : C × D) : 0 ≤ m0 L cd := by
  simp only [m0, FairBitLaw.pACD]
  exact sum_nonneg fun b _ => L.nonneg b0 b cd.1 cd.2

private lemma m1_nonneg (cd : C × D) : 0 ≤ m1 L cd := by
  simp only [m1, FairBitLaw.pACD]
  exact sum_nonneg fun b _ => L.nonneg b1 b cd.1 cd.2

private lemma sum_m0 : ∑ cd : C × D, m0 L cd = (2 : ℝ)⁻¹ := by
  simp only [m0, FairBitLaw.pACD]
  rw [Fintype.sum_prod_type]
  have hswap : ∑ c : C, ∑ d : D, ∑ b : Fin 1 → Bool, L.P b0 b c d =
      ∑ b : Fin 1 → Bool, ∑ c : C, ∑ d : D, L.P b0 b c d := by
    have h1 : ∀ c : C, ∑ d : D, ∑ b : Fin 1 → Bool, L.P b0 b c d =
        ∑ b : Fin 1 → Bool, ∑ d : D, L.P b0 b c d := fun c => Finset.sum_comm
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hswap]
  have h1 : ∀ b : Fin 1 → Bool, ∑ c : C, ∑ d : D, L.P b0 b c d =
      if b = bitCompl b0 then (2 : ℝ)⁻¹ else 0 := fun b => by
    simpa using L.ab_marginal b0 b
  simp [h1]

private lemma sum_m1 : ∑ cd : C × D, m1 L cd = (2 : ℝ)⁻¹ := by
  simp only [m1, FairBitLaw.pACD]
  rw [Fintype.sum_prod_type]
  have hswap : ∑ c : C, ∑ d : D, ∑ b : Fin 1 → Bool, L.P b1 b c d =
      ∑ b : Fin 1 → Bool, ∑ c : C, ∑ d : D, L.P b1 b c d := by
    have h1 : ∀ c : C, ∑ d : D, ∑ b : Fin 1 → Bool, L.P b1 b c d =
        ∑ b : Fin 1 → Bool, ∑ d : D, L.P b1 b c d := fun c => Finset.sum_comm
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hswap]
  have h1 : ∀ b : Fin 1 → Bool, ∑ c : C, ∑ d : D, L.P b1 b c d =
      if b = bitCompl b1 then (2 : ℝ)⁻¹ else 0 := fun b => by
    simpa using L.ab_marginal b1 b
  simp [h1]

private lemma pCD_eq_m0_add_m1 (cd : C × D) : L.pCD cd = m0 L cd + m1 L cd := by
  simp only [FairBitLaw.pCD, m0, m1, FairBitLaw.pACD]
  exact sum_fin1_bool _

private lemma pAC_b0_eq (c : C) : L.pAC (b0, c) = ∑ d : D, m0 L (c, d) := by
  simp only [FairBitLaw.pAC, m0, FairBitLaw.pACD]
  exact Finset.sum_comm

private lemma pAC_b1_eq (c : C) : L.pAC (b1, c) = ∑ d : D, m1 L (c, d) := by
  simp only [FairBitLaw.pAC, m1, FairBitLaw.pACD]
  exact Finset.sum_comm

private lemma pAD_b0_eq (d : D) : L.pAD (b0, d) = ∑ c : C, m0 L (c, d) := by
  simp only [FairBitLaw.pAD, m0, FairBitLaw.pACD]
  exact Finset.sum_comm

private lemma pAD_b1_eq (d : D) : L.pAD (b1, d) = ∑ c : C, m1 L (c, d) := by
  simp only [FairBitLaw.pAD, m1, FairBitLaw.pACD]
  exact Finset.sum_comm

private lemma pC_eq (c : C) : L.pC c = L.pAC (b0, c) + L.pAC (b1, c) := by
  simp only [FairBitLaw.pC, FairBitLaw.pAC]
  exact sum_fin1_bool _

private lemma pD_eq (d : D) : L.pD d = L.pAD (b0, d) + L.pAD (b1, d) := by
  simp only [FairBitLaw.pD, FairBitLaw.pAD]
  exact sum_fin1_bool _

private lemma sum_pC : ∑ c : C, L.pC c = 1 := by
  have h : ∑ c : C, L.pC c = (∑ cd : C × D, m0 L cd) + (∑ cd : C × D, m1 L cd) := by
    simp only [pC_eq, pAC_b0_eq, pAC_b1_eq, sum_add_distrib, Fintype.sum_prod_type]
  rw [h, sum_m0, sum_m1]; norm_num

private lemma sum_pD : ∑ d : D, L.pD d = 1 := by
  have h : ∑ d : D, L.pD d = (∑ cd : C × D, m0 L cd) + (∑ cd : C × D, m1 L cd) := by
    simp only [pD_eq, pAD_b0_eq, pAD_b1_eq, sum_add_distrib, Fintype.sum_prod_type]
    rw [Finset.sum_comm (f := fun c d => m0 L (c, d)), Finset.sum_comm (f := fun c d => m1 L (c, d))]
  rw [h, sum_m0, sum_m1]; norm_num

private lemma sum_pCD : ∑ cd : C × D, L.pCD cd = 1 := by
  simp only [pCD_eq_m0_add_m1, sum_add_distrib, sum_m0, sum_m1]; norm_num

/-- Conditional distributions given `A = 0` and `A = 1` (doubling the half-masses). -/
private def P0 (cd : C × D) : ℝ := 2 * m0 L cd
private def P1 (cd : C × D) : ℝ := 2 * m1 L cd
private def u0 (c : C) : ℝ := 2 * L.pAC (b0, c)
private def u1 (c : C) : ℝ := 2 * L.pAC (b1, c)
private def v0 (d : D) : ℝ := 2 * L.pAD (b0, d)
private def v1 (d : D) : ℝ := 2 * L.pAD (b1, d)
private def S_prod (cd : C × D) : ℝ := L.pC cd.1 * L.pD cd.2
private noncomputable def Q_mix (cd : C × D) : ℝ :=
  (2 : ℝ)⁻¹ * (u0 L cd.1 * v0 L cd.2 + u1 L cd.1 * v1 L cd.2)

private lemma u0_add_u1 (c : C) : (2 : ℝ)⁻¹ * (u0 L c + u1 L c) = L.pC c := by
  simp only [u0, u1, pC_eq]; ring

private lemma v0_add_v1 (d : D) : (2 : ℝ)⁻¹ * (v0 L d + v1 L d) = L.pD d := by
  simp only [v0, v1, pD_eq]; ring

/-- Key fair-bit mixture identity: `Q - S = (1/4) * (u0 - u1) ⊗ (v0 - v1)`. -/
private lemma Q_sub_S (cd : C × D) :
    Q_mix L cd - S_prod L cd = (4 : ℝ)⁻¹ * (u0 L cd.1 - u1 L cd.1) * (v0 L cd.2 - v1 L cd.2) := by
  simp only [Q_mix, S_prod, ← u0_add_u1, ← v0_add_v1]
  ring

/-- Factorization of `TV(Q, S) = (1/2) * δ_C * δ_D`. -/
private lemma tvDist_Q_S :
    tvDist (Q_mix L) (S_prod L) = (2 : ℝ)⁻¹ * tvDist (u0 L) (u1 L) * tvDist (v0 L) (v1 L) := by
  simp only [tvDist, Q_sub_S]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ c : C, ∑ d : D, |(4 : ℝ)⁻¹ * (u0 L c - u1 L c) * (v0 L d - v1 L d)| =
      (4 : ℝ)⁻¹ * |u0 L c - u1 L c| * ∑ d : D, |v0 L d - v1 L d| := by
    intro c
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
  simp_rw [h1, ← sum_mul, ← mul_sum]
  ring

/-- Conditional entropy in nats equals `∑ c, pC c * binEntropy (pAC (b1, c) / pC c)`. -/
private lemma condEntropy_C_nat_eq :
    Hnat L.pAC - Hnat L.pC = ∑ c : C, L.pC c * Real.binEntropy (L.pAC (b1, c) / L.pC c) := by
  simp only [Hnat]
  rw [Fintype.sum_prod_type, sum_fin1_bool, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  have hp0_nn : 0 ≤ L.pAC (b0, c) := by
    rw [pAC_b0_eq]; exact sum_nonneg fun d _ => m0_nonneg L (c, d)
  have hp1_nn : 0 ≤ L.pAC (b1, c) := by
    rw [pAC_b1_eq]; exact sum_nonneg fun d _ => m1_nonneg L (c, d)
  have hpc_eq : L.pC c = L.pAC (b0, c) + L.pAC (b1, c) := pC_eq L c
  by_cases hpc0 : L.pC c = 0
  · have h0 : L.pAC (b0, c) = 0 := by linarith
    have h1 : L.pAC (b1, c) = 0 := by linarith
    simp [hpc0, h0, h1]
  · have hpc_pos : 0 < L.pC c := lt_of_le_of_ne (by linarith) (Ne.symm hpc0)
    have h1sub : 1 - L.pAC (b1, c) / L.pC c = L.pAC (b0, c) / L.pC c := by
      field_simp [hpc0]; linarith
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1sub]
    simp only [Real.negMulLog]
    by_cases ha0 : L.pAC (b0, c) = 0
    · by_cases ha1 : L.pAC (b1, c) = 0
      · exact absurd (by linarith : L.pC c = 0) hpc0
      · have h1eq : L.pAC (b1, c) = L.pC c := by linarith
        simp [ha0, h1eq, div_self hpc0]
    · by_cases ha1 : L.pAC (b1, c) = 0
      · have h0eq : L.pAC (b0, c) = L.pC c := by linarith
        simp [ha1, h0eq, div_self hpc0]
      · rw [Real.log_div ha1 hpc0, Real.log_div ha0 hpc0]
        field_simp [hpc0]
        rw [hpc_eq]
        ring

/-- Conditional entropy in nats for `D`: `H(A | D) = ∑ d, pD d * binEntropy (pAD (b1, d) / pD d)`. -/
private lemma condEntropy_D_nat_eq :
    Hnat L.pAD - Hnat L.pD = ∑ d : D, L.pD d * Real.binEntropy (L.pAD (b1, d) / L.pD d) := by
  simp only [Hnat]
  rw [Fintype.sum_prod_type, sum_fin1_bool, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  have hp0_nn : 0 ≤ L.pAD (b0, d) := by
    rw [pAD_b0_eq]; exact sum_nonneg fun c _ => m0_nonneg L (c, d)
  have hp1_nn : 0 ≤ L.pAD (b1, d) := by
    rw [pAD_b1_eq]; exact sum_nonneg fun c _ => m1_nonneg L (c, d)
  have hpd_eq : L.pD d = L.pAD (b0, d) + L.pAD (b1, d) := pD_eq L d
  by_cases hpd0 : L.pD d = 0
  · have h0 : L.pAD (b0, d) = 0 := by linarith
    have h1 : L.pAD (b1, d) = 0 := by linarith
    simp [hpd0, h0, h1]
  · have h1sub : 1 - L.pAD (b1, d) / L.pD d = L.pAD (b0, d) / L.pD d := by
      field_simp [hpd0]; linarith
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1sub]
    simp only [Real.negMulLog]
    by_cases ha0 : L.pAD (b0, d) = 0
    · by_cases ha1 : L.pAD (b1, d) = 0
      · exact absurd (by linarith : L.pD d = 0) hpd0
      · have h1eq : L.pAD (b1, d) = L.pD d := by linarith
        simp [ha0, h1eq, div_self hpd0]
    · by_cases ha1 : L.pAD (b1, d) = 0
      · have h0eq : L.pAD (b0, d) = L.pD d := by linarith
        simp [ha1, h0eq, div_self hpd0]
      · rw [Real.log_div ha1 hpd0, Real.log_div ha0 hpd0]
        field_simp [hpd0]
        rw [hpd_eq]
        ring

/-- `0 ≤ 1 - H_bits(A | C) ≤ TV(u0, u1)`. -/
private lemma one_sub_x_le_deltaC :
    0 ≤ 1 - L.condMI_AB_given_C ∧ 1 - L.condMI_AB_given_C ≤ tvDist (u0 L) (u1 L) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [L.condMI_AB_given_C_eq]
  simp only [Hbits]
  rw [← sub_div, condEntropy_C_nat_eq]
  have h1 : Real.log 2 - ∑ c : C, L.pC c * Real.binEntropy (L.pAC (b1, c) / L.pC c) =
      ∑ c : C, L.pC c * (Real.log 2 - Real.binEntropy (L.pAC (b1, c) / L.pC c)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_pC, one_mul]
  have hnn : 0 ≤ ∑ c : C, L.pC c * (Real.log 2 - Real.binEntropy (L.pAC (b1, c) / L.pC c)) := by
    refine sum_nonneg fun c _ => mul_nonneg ?_ (sub_nonneg.mpr Real.binEntropy_le_log_two)
    rw [pC_eq, pAC_b0_eq, pAC_b1_eq]
    exact add_nonneg (sum_nonneg fun d _ => m0_nonneg L (c, d)) (sum_nonneg fun d _ => m1_nonneg L (c, d))
  have hub : ∑ c : C, L.pC c * (Real.log 2 - Real.binEntropy (L.pAC (b1, c) / L.pC c)) ≤
      Real.log 2 * tvDist (u0 L) (u1 L) := by
    calc ∑ c : C, L.pC c * (Real.log 2 - Real.binEntropy (L.pAC (b1, c) / L.pC c))
        ≤ ∑ c : C, L.pC c * (Real.log 2 * |2 * (L.pAC (b1, c) / L.pC c) - 1|) := by
          refine sum_le_sum fun c _ => ?_
          have hp0_nn : 0 ≤ L.pAC (b0, c) := by rw [pAC_b0_eq]; exact sum_nonneg fun d _ => m0_nonneg L (c, d)
          have hp1_nn : 0 ≤ L.pAC (b1, c) := by rw [pAC_b1_eq]; exact sum_nonneg fun d _ => m1_nonneg L (c, d)
          have hpc_eq : L.pC c = L.pAC (b0, c) + L.pAC (b1, c) := pC_eq L c
          by_cases hpc0 : L.pC c = 0
          · simp [hpc0]
          · have hpc_pos : 0 < L.pC c := lt_of_le_of_ne (by linarith) (Ne.symm hpc0)
            exact mul_le_mul_of_nonneg_left
              (log_two_sub_binEntropy_le (div_nonneg hp1_nn hpc_pos.le)
                ((div_le_one hpc_pos).mpr (by linarith))) hpc_pos.le
      _ = Real.log 2 * tvDist (u0 L) (u1 L) := by
          simp only [tvDist, mul_sum]
          refine sum_congr rfl fun c _ => ?_
          have hp0_nn : 0 ≤ L.pAC (b0, c) := by rw [pAC_b0_eq]; exact sum_nonneg fun d _ => m0_nonneg L (c, d)
          have hp1_nn : 0 ≤ L.pAC (b1, c) := by rw [pAC_b1_eq]; exact sum_nonneg fun d _ => m1_nonneg L (c, d)
          have hpc_eq : L.pC c = L.pAC (b0, c) + L.pAC (b1, c) := pC_eq L c
          by_cases hpc0 : L.pC c = 0
          · have h0 : L.pAC (b0, c) = 0 := by linarith
            have h1' : L.pAC (b1, c) = 0 := by linarith
            simp [hpc0, u0, u1, h0, h1']
          · have hpc_pos : 0 < L.pC c := lt_of_le_of_ne (by linarith) (Ne.symm hpc0)
            have habs_eq : L.pC c * |2 * (L.pAC (b1, c) / L.pC c) - 1| =
                (2 : ℝ)⁻¹ * |u0 L c - u1 L c| := by
              have hinner : L.pC c * (2 * (L.pAC (b1, c) / L.pC c) - 1) =
                  -(2 : ℝ)⁻¹ * (u0 L c - u1 L c) := by
                simp only [u0, u1]
                field_simp [hpc0]
                linarith
              calc L.pC c * |2 * (L.pAC (b1, c) / L.pC c) - 1|
                  = |L.pC c| * |2 * (L.pAC (b1, c) / L.pC c) - 1| := by rw [abs_of_pos hpc_pos]
                _ = |L.pC c * (2 * (L.pAC (b1, c) / L.pC c) - 1)| := (abs_mul _ _).symm
                _ = |-(2 : ℝ)⁻¹ * (u0 L c - u1 L c)| := by rw [hinner]
                _ = (2 : ℝ)⁻¹ * |u0 L c - u1 L c| := by
                    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
            calc L.pC c * (Real.log 2 * |2 * (L.pAC (b1, c) / L.pC c) - 1|)
                = Real.log 2 * (L.pC c * |2 * (L.pAC (b1, c) / L.pC c) - 1|) := by ring
              _ = Real.log 2 * ((2 : ℝ)⁻¹ * |u0 L c - u1 L c|) := by rw [habs_eq]
              _ = Real.log 2 * ((2 : ℝ)⁻¹ * |u0 L c - u1 L c|) := rfl
  constructor
  · rw [sub_nonneg, div_le_one hlog2]; linarith
  · have hdiv : 1 - (∑ c : C, L.pC c * Real.binEntropy (L.pAC (b1, c) / L.pC c)) / Real.log 2 =
        (Real.log 2 - ∑ c : C, L.pC c * Real.binEntropy (L.pAC (b1, c) / L.pC c)) / Real.log 2 := by
      field_simp [ne_of_gt hlog2]
    rw [hdiv, div_le_iff₀ hlog2]
    linarith

/-- Symmetric bound for `D`: `0 ≤ 1 - H_bits(A | D) ≤ TV(v0, v1)`. -/
private lemma one_sub_y_le_deltaD :
    0 ≤ 1 - L.condMI_AB_given_D ∧ 1 - L.condMI_AB_given_D ≤ tvDist (v0 L) (v1 L) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [L.condMI_AB_given_D_eq]
  simp only [Hbits]
  rw [← sub_div, condEntropy_D_nat_eq]
  have h1 : Real.log 2 - ∑ d : D, L.pD d * Real.binEntropy (L.pAD (b1, d) / L.pD d) =
      ∑ d : D, L.pD d * (Real.log 2 - Real.binEntropy (L.pAD (b1, d) / L.pD d)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_pD, one_mul]
  have hnn : 0 ≤ ∑ d : D, L.pD d * (Real.log 2 - Real.binEntropy (L.pAD (b1, d) / L.pD d)) := by
    refine sum_nonneg fun d _ => mul_nonneg ?_ (sub_nonneg.mpr Real.binEntropy_le_log_two)
    rw [pD_eq, pAD_b0_eq, pAD_b1_eq]
    exact add_nonneg (sum_nonneg fun c _ => m0_nonneg L (c, d)) (sum_nonneg fun c _ => m1_nonneg L (c, d))
  have hub : ∑ d : D, L.pD d * (Real.log 2 - Real.binEntropy (L.pAD (b1, d) / L.pD d)) ≤
      Real.log 2 * tvDist (v0 L) (v1 L) := by
    calc ∑ d : D, L.pD d * (Real.log 2 - Real.binEntropy (L.pAD (b1, d) / L.pD d))
        ≤ ∑ d : D, L.pD d * (Real.log 2 * |2 * (L.pAD (b1, d) / L.pD d) - 1|) := by
          refine sum_le_sum fun d _ => ?_
          have hp0_nn : 0 ≤ L.pAD (b0, d) := by rw [pAD_b0_eq]; exact sum_nonneg fun c _ => m0_nonneg L (c, d)
          have hp1_nn : 0 ≤ L.pAD (b1, d) := by rw [pAD_b1_eq]; exact sum_nonneg fun c _ => m1_nonneg L (c, d)
          have hpd_eq : L.pD d = L.pAD (b0, d) + L.pAD (b1, d) := pD_eq L d
          by_cases hpd0 : L.pD d = 0
          · simp [hpd0]
          · have hpd_pos : 0 < L.pD d := lt_of_le_of_ne (by linarith) (Ne.symm hpd0)
            exact mul_le_mul_of_nonneg_left
              (log_two_sub_binEntropy_le (div_nonneg hp1_nn hpd_pos.le)
                ((div_le_one hpd_pos).mpr (by linarith))) hpd_pos.le
      _ = Real.log 2 * tvDist (v0 L) (v1 L) := by
          simp only [tvDist, mul_sum]
          refine sum_congr rfl fun d _ => ?_
          have hp0_nn : 0 ≤ L.pAD (b0, d) := by rw [pAD_b0_eq]; exact sum_nonneg fun c _ => m0_nonneg L (c, d)
          have hp1_nn : 0 ≤ L.pAD (b1, d) := by rw [pAD_b1_eq]; exact sum_nonneg fun c _ => m1_nonneg L (c, d)
          have hpd_eq : L.pD d = L.pAD (b0, d) + L.pAD (b1, d) := pD_eq L d
          by_cases hpd0 : L.pD d = 0
          · have h0 : L.pAD (b0, d) = 0 := by linarith
            have h1' : L.pAD (b1, d) = 0 := by linarith
            simp [hpd0, v0, v1, h0, h1']
          · have hpd_pos : 0 < L.pD d := lt_of_le_of_ne (by linarith) (Ne.symm hpd0)
            have habs_eq : L.pD d * |2 * (L.pAD (b1, d) / L.pD d) - 1| =
                (2 : ℝ)⁻¹ * |v0 L d - v1 L d| := by
              have hinner : L.pD d * (2 * (L.pAD (b1, d) / L.pD d) - 1) =
                  -(2 : ℝ)⁻¹ * (v0 L d - v1 L d) := by
                simp only [v0, v1]
                field_simp [hpd0]
                linarith
              calc L.pD d * |2 * (L.pAD (b1, d) / L.pD d) - 1|
                  = |L.pD d| * |2 * (L.pAD (b1, d) / L.pD d) - 1| := by rw [abs_of_pos hpd_pos]
                _ = |L.pD d * (2 * (L.pAD (b1, d) / L.pD d) - 1)| := (abs_mul _ _).symm
                _ = |-(2 : ℝ)⁻¹ * (v0 L d - v1 L d)| := by rw [hinner]
                _ = (2 : ℝ)⁻¹ * |v0 L d - v1 L d| := by
                    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
            calc L.pD d * (Real.log 2 * |2 * (L.pAD (b1, d) / L.pD d) - 1|)
                = Real.log 2 * (L.pD d * |2 * (L.pAD (b1, d) / L.pD d) - 1|) := by ring
              _ = Real.log 2 * ((2 : ℝ)⁻¹ * |v0 L d - v1 L d|) := by rw [habs_eq]
              _ = Real.log 2 * ((2 : ℝ)⁻¹ * |v0 L d - v1 L d|) := rfl
  constructor
  · rw [sub_nonneg, div_le_one hlog2]; linarith
  · have hdiv : 1 - (∑ d : D, L.pD d * Real.binEntropy (L.pAD (b1, d) / L.pD d)) / Real.log 2 =
        (Real.log 2 - ∑ d : D, L.pD d * Real.binEntropy (L.pAD (b1, d) / L.pD d)) / Real.log 2 := by
      field_simp [ne_of_gt hlog2]
    rw [hdiv, div_le_iff₀ hlog2]
    linarith

/-- Express mutual information `I_nat(C; D) = klDiv pCD (pC ⊗ pD)` for any joint distribution. -/
private lemma klDiv_pCD_S_eq :
    klDiv L.pCD (S_prod L) = Hnat L.pC + Hnat L.pD - Hnat L.pCD := by
  have hlog_expand : ∀ cd : C × D,
      L.pCD cd * Real.log (L.pCD cd / (L.pC cd.1 * L.pD cd.2)) =
      -Real.negMulLog (L.pCD cd) - L.pCD cd * Real.log (L.pC cd.1) - L.pCD cd * Real.log (L.pD cd.2) := by
    intro cd
    by_cases hcd : L.pCD cd = 0
    · simp [hcd]
    · have hcd_pos : 0 < L.pCD cd := by
        refine lt_of_le_of_ne ?_ (Ne.symm hcd)
        rw [pCD_eq_m0_add_m1]; exact add_nonneg (m0_nonneg L cd) (m1_nonneg L cd)
      have hpc_pos : 0 < L.pC cd.1 := by
        have hle : L.pCD cd ≤ L.pC cd.1 := by
          rw [pCD_eq_m0_add_m1, pC_eq, pAC_b0_eq, pAC_b1_eq, ← sum_add_distrib]
          exact single_le_sum (fun d _ => add_nonneg (m0_nonneg L (cd.1, d)) (m1_nonneg L (cd.1, d))) (mem_univ cd.2)
        linarith
      have hpd_pos : 0 < L.pD cd.2 := by
        have hle : L.pCD cd ≤ L.pD cd.2 := by
          rw [pCD_eq_m0_add_m1, pD_eq, pAD_b0_eq, pAD_b1_eq, ← sum_add_distrib]
          exact single_le_sum (fun c _ => add_nonneg (m0_nonneg L (c, cd.2)) (m1_nonneg L (c, cd.2))) (mem_univ cd.1)
        linarith
      simp only [Real.negMulLog]
      rw [Real.log_div hcd (mul_ne_zero (ne_of_gt hpc_pos) (ne_of_gt hpd_pos)),
          Real.log_mul (ne_of_gt hpc_pos) (ne_of_gt hpd_pos)]
      ring
  simp only [klDiv, S_prod, hlog_expand, sum_sub_distrib, sum_neg_distrib]
  have hC : ∑ cd : C × D, L.pCD cd * Real.log (L.pC cd.1) = -Hnat L.pC := by
    rw [Fintype.sum_prod_type]
    simp only [Hnat, Real.negMulLog, neg_mul, sum_neg_distrib, neg_neg]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_mul]
    congr 1
    simp only [pCD_eq_m0_add_m1, sum_add_distrib, pC_eq, pAC_b0_eq, pAC_b1_eq]
  have hD : ∑ cd : C × D, L.pCD cd * Real.log (L.pD cd.2) = -Hnat L.pD := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Hnat, Real.negMulLog, neg_mul, sum_neg_distrib, neg_neg]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_mul]
    congr 1
    simp only [pCD_eq_m0_add_m1, sum_add_distrib, pD_eq, pAD_b0_eq, pAD_b1_eq]
  rw [hC, hD]
  simp only [Hnat]
  ring

/-- Conditional mutual information given `A` expressed via conditional KLs and entropies. -/
private lemma condKL_avg_eq :
    (2 : ℝ)⁻¹ * (klDiv (P0 L) (fun cd => u0 L cd.1 * v0 L cd.2) +
                 klDiv (P1 L) (fun cd => u1 L cd.1 * v1 L cd.2)) =
    Hnat L.pAC + Hnat L.pAD - Hnat L.pACD - Real.log 2 := by
  have helper : ∀ (m : C × D → ℝ) (a : Fin 1 → Bool),
      (∀ cd, 0 ≤ m cd) → (∑ cd, m cd = (2 : ℝ)⁻¹) →
      (∀ c, L.pAC (a, c) = ∑ d, m (c, d)) → (∀ d, L.pAD (a, d) = ∑ c, m (c, d)) →
      (2 : ℝ)⁻¹ * klDiv (fun cd => 2 * m cd) (fun cd => (2 * L.pAC (a, cd.1)) * (2 * L.pAD (a, cd.2))) =
      (∑ c, Real.negMulLog (L.pAC (a, c))) + (∑ d, Real.negMulLog (L.pAD (a, d)))
      - (∑ cd, Real.negMulLog (m cd)) - (2 : ℝ)⁻¹ * Real.log 2 := by
    intro m a hm_nn hm_sum hpAC hpAD
    simp only [klDiv, mul_sum]
    have hterm : ∀ cd : C × D,
        (2 : ℝ)⁻¹ * ((2 * m cd) * Real.log ((2 * m cd) / ((2 * L.pAC (a, cd.1)) * (2 * L.pAD (a, cd.2))))) =
        -Real.negMulLog (m cd) - m cd * Real.log (L.pAC (a, cd.1)) - m cd * Real.log (L.pAD (a, cd.2)) -
        m cd * Real.log 2 := by
      intro cd
      by_cases h0 : m cd = 0
      · simp [h0]
      · have hpos : 0 < m cd := lt_of_le_of_ne (hm_nn cd) (Ne.symm h0)
        have hpc_pos : 0 < L.pAC (a, cd.1) := by
          rw [hpAC]; exact lt_of_lt_of_le hpos (single_le_sum (fun d _ => hm_nn (cd.1, d)) (mem_univ cd.2))
        have hpd_pos : 0 < L.pAD (a, cd.2) := by
          rw [hpAD]; exact lt_of_lt_of_le hpos (single_le_sum (fun c _ => hm_nn (c, cd.2)) (mem_univ cd.1))
        have harg : (2 * m cd) / ((2 * L.pAC (a, cd.1)) * (2 * L.pAD (a, cd.2))) =
            m cd / (2 * L.pAC (a, cd.1) * L.pAD (a, cd.2)) := by ring
        rw [harg, Real.log_div h0 (by positivity), Real.log_mul (by positivity) (ne_of_gt hpd_pos),
            Real.log_mul two_ne_zero (ne_of_gt hpc_pos)]
        simp only [Real.negMulLog]
        ring
    simp_rw [hterm, sum_sub_distrib, sum_neg_distrib]
    have hC : ∑ cd : C × D, m cd * Real.log (L.pAC (a, cd.1)) = -∑ c, Real.negMulLog (L.pAC (a, c)) := by
      rw [Fintype.sum_prod_type]
      simp only [Real.negMulLog, neg_mul, sum_neg_distrib, neg_neg]
      refine sum_congr rfl fun c _ => by rw [← sum_mul, ← hpAC]
    have hD : ∑ cd : C × D, m cd * Real.log (L.pAD (a, cd.2)) = -∑ d, Real.negMulLog (L.pAD (a, d)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Real.negMulLog, neg_mul, sum_neg_distrib, neg_neg]
      refine sum_congr rfl fun d _ => by rw [← sum_mul, ← hpAD]
    have h2 : ∑ cd : C × D, m cd * Real.log 2 = (2 : ℝ)⁻¹ * Real.log 2 := by
      rw [← sum_mul, hm_sum]
    rw [hC, hD, h2]
    ring
  have h0 := helper (m0 L) b0 (m0_nonneg L) (sum_m0 L) (pAC_b0_eq L) (pAD_b0_eq L)
  have h1 := helper (m1 L) b1 (m1_nonneg L) (sum_m1 L) (pAC_b1_eq L) (pAD_b1_eq L)
  have hsum : (2 : ℝ)⁻¹ * (klDiv (P0 L) (fun cd => u0 L cd.1 * v0 L cd.2) +
      klDiv (P1 L) (fun cd => u1 L cd.1 * v1 L cd.2)) =
      (2 : ℝ)⁻¹ * klDiv (P0 L) (fun cd => u0 L cd.1 * v0 L cd.2) +
      (2 : ℝ)⁻¹ * klDiv (P1 L) (fun cd => u1 L cd.1 * v1 L cd.2) := by ring
  rw [hsum]
  change (2 : ℝ)⁻¹ * klDiv (fun cd => 2 * m0 L cd) (fun cd => (2 * L.pAC (b0, cd.1)) * (2 * L.pAD (b0, cd.2))) +
    (2 : ℝ)⁻¹ * klDiv (fun cd => 2 * m1 L cd) (fun cd => (2 * L.pAC (b1, cd.1)) * (2 * L.pAD (b1, cd.2))) = _
  rw [h0, h1]
  have hpAC_H : Hnat L.pAC = (∑ c, Real.negMulLog (L.pAC (b0, c))) + ∑ c, Real.negMulLog (L.pAC (b1, c)) := by
    simp only [Hnat]; rw [Fintype.sum_prod_type, sum_fin1_bool]
  have hpAD_H : Hnat L.pAD = (∑ d, Real.negMulLog (L.pAD (b0, d))) + ∑ d, Real.negMulLog (L.pAD (b1, d)) := by
    simp only [Hnat]; rw [Fintype.sum_prod_type, sum_fin1_bool]
  have hpACD_H : Hnat L.pACD = (∑ cd, Real.negMulLog (m0 L cd)) + ∑ cd, Real.negMulLog (m1 L cd) := by
    simp only [Hnat, m0, m1]; rw [Fintype.sum_prod_type, sum_fin1_bool]
  rw [hpAC_H, hpAD_H, hpACD_H]
  ring

/-- Nonnegativity of `H_nat(A | C, D) = Hnat pACD - Hnat pCD ≥ 0`. -/
private lemma condEntropy_A_given_CD_nonneg : 0 ≤ Hnat L.pACD - Hnat L.pCD := by
  have hpACD_H : Hnat L.pACD = (∑ cd, Real.negMulLog (m0 L cd)) + ∑ cd, Real.negMulLog (m1 L cd) := by
    simp only [Hnat, m0, m1]; rw [Fintype.sum_prod_type, sum_fin1_bool]
  rw [hpACD_H]
  simp only [Hnat]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_nonneg fun cd _ => ?_
  have h0 := m0_nonneg L cd
  have h1 := m1_nonneg L cd
  have hcd := pCD_eq_m0_add_m1 L cd
  rw [hcd]
  by_cases hs : m0 L cd + m1 L cd = 0
  · have hm0 : m0 L cd = 0 := by linarith
    have hm1 : m1 L cd = 0 := by linarith
    simp [hm0, hm1]
  · have hpos : 0 < m0 L cd + m1 L cd := lt_of_le_of_ne (by linarith) (Ne.symm hs)
    have hlog0 : m0 L cd * Real.log (m0 L cd) ≤ m0 L cd * Real.log (m0 L cd + m1 L cd) := by
      by_cases hm0 : m0 L cd = 0
      · simp [hm0]
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log (lt_of_le_of_ne h0 (Ne.symm hm0)) (by linarith)) h0
    have hlog1 : m1 L cd * Real.log (m1 L cd) ≤ m1 L cd * Real.log (m0 L cd + m1 L cd) := by
      by_cases hm1 : m1 L cd = 0
      · simp [hm1]
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log (lt_of_le_of_ne h1 (Ne.symm hm1)) (by linarith)) h1
    simp only [Real.negMulLog]
    linarith

/-- Triangle inequality for `tvDist`. -/
private lemma tvDist_triangle {ι : Type*} [Fintype ι] (A B C_ : ι → ℝ) :
    tvDist A C_ ≤ tvDist A B + tvDist B C_ := by
  simp only [tvDist]
  rw [← mul_add, ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num)
  have := abs_add_le (A i - B i) (B i - C_ i)
  simpa [sub_add_sub_cancel] using this

/-- Convexity of `tvDist` on the fair mixture: `TV(P, Q) ≤ (1/2) * (TV(P0, u0⊗v0) + TV(P1, u1⊗v1))`. -/
private lemma tvDist_P_Q_le :
    tvDist L.pCD (Q_mix L) ≤
      (2 : ℝ)⁻¹ * (tvDist (P0 L) (fun cd => u0 L cd.1 * v0 L cd.2) +
                   tvDist (P1 L) (fun cd => u1 L cd.1 * v1 L cd.2)) := by
  simp only [tvDist]
  have hrhs : (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * ∑ cd : C × D, |P0 L cd - u0 L cd.1 * v0 L cd.2| +
      (2 : ℝ)⁻¹ * ∑ cd : C × D, |P1 L cd - u1 L cd.1 * v1 L cd.2|) =
      (2 : ℝ)⁻¹ * ∑ cd : C × D,
        ((2 : ℝ)⁻¹ * (|P0 L cd - u0 L cd.1 * v0 L cd.2| + |P1 L cd - u1 L cd.1 * v1 L cd.2|)) := by
    rw [← mul_sum, ← mul_add, ← sum_add_distrib]
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun cd _ => ?_) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  have hrew : L.pCD cd - Q_mix L cd =
      (2 : ℝ)⁻¹ * (P0 L cd - u0 L cd.1 * v0 L cd.2) +
      (2 : ℝ)⁻¹ * (P1 L cd - u1 L cd.1 * v1 L cd.2) := by
    simp only [pCD_eq_m0_add_m1, Q_mix, P0, P1]; ring
  rw [hrew]
  calc |(2 : ℝ)⁻¹ * (P0 L cd - u0 L cd.1 * v0 L cd.2) +
        (2 : ℝ)⁻¹ * (P1 L cd - u1 L cd.1 * v1 L cd.2)|
      ≤ |(2 : ℝ)⁻¹ * (P0 L cd - u0 L cd.1 * v0 L cd.2)| +
        |(2 : ℝ)⁻¹ * (P1 L cd - u1 L cd.1 * v1 L cd.2)| := abs_add_le _ _
    _ = (2 : ℝ)⁻¹ * (|P0 L cd - u0 L cd.1 * v0 L cd.2| + |P1 L cd - u1 L cd.1 * v1 L cd.2|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]; ring

/-- Main Theorem 1 for every finite single-copy fair-bit law `L`. -/
theorem finite_law_ineq :
    (1 - L.coords.1) ^ 2 * (1 - L.coords.2.1) ^ 2 ≤
      4 * Real.log 2 * (L.coords.1 + L.coords.2.1 + 2 * L.coords.2.2 - 1) := by
  classical
  set x := L.coords.1
  set y := L.coords.2.1
  set z := L.coords.2.2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Step 1: Chord bounds `0 ≤ 1 - x ≤ δ_C`, `0 ≤ 1 - y ≤ δ_D`
  obtain ⟨hx0, hx_le⟩ := one_sub_x_le_deltaC L
  obtain ⟨hy0, hy_le⟩ := one_sub_y_le_deltaD L
  -- Step 2: Pinsker on (P, S), (P0, u0⊗v0), (P1, u1⊗v1)
  have hP_S : 2 * tvDist L.pCD (S_prod L) ^ 2 ≤ klDiv L.pCD (S_prod L) := by
    apply two_mul_tvDist_sq_le_klDiv L.pCD (S_prod L)
    · intro cd; rw [pCD_eq_m0_add_m1]; exact add_nonneg (m0_nonneg L cd) (m1_nonneg L cd)
    · intro cd
      refine mul_nonneg ?_ ?_
      · rw [pC_eq, pAC_b0_eq, pAC_b1_eq]
        exact add_nonneg (sum_nonneg fun d _ => m0_nonneg L (cd.1, d)) (sum_nonneg fun d _ => m1_nonneg L (cd.1, d))
      · rw [pD_eq, pAD_b0_eq, pAD_b1_eq]
        exact add_nonneg (sum_nonneg fun c _ => m0_nonneg L (c, cd.2)) (sum_nonneg fun c _ => m1_nonneg L (c, cd.2))
    · exact sum_pCD L
    · simp only [S_prod]; rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum, sum_pD, mul_one]; exact sum_pC L
    · intro cd h0
      rcases mul_eq_zero.mp h0 with hpc | hpd
      · have hle : L.pCD cd ≤ L.pC cd.1 := by
          rw [pCD_eq_m0_add_m1, pC_eq, pAC_b0_eq, pAC_b1_eq, ← sum_add_distrib]
          exact single_le_sum (fun d _ => add_nonneg (m0_nonneg L (cd.1, d)) (m1_nonneg L (cd.1, d))) (mem_univ cd.2)
        have hnn : 0 ≤ L.pCD cd := by rw [pCD_eq_m0_add_m1]; exact add_nonneg (m0_nonneg L cd) (m1_nonneg L cd)
        linarith
      · have hle : L.pCD cd ≤ L.pD cd.2 := by
          rw [pCD_eq_m0_add_m1, pD_eq, pAD_b0_eq, pAD_b1_eq, ← sum_add_distrib]
          exact single_le_sum (fun c _ => add_nonneg (m0_nonneg L (c, cd.2)) (m1_nonneg L (c, cd.2))) (mem_univ cd.1)
        have hnn : 0 ≤ L.pCD cd := by rw [pCD_eq_m0_add_m1]; exact add_nonneg (m0_nonneg L cd) (m1_nonneg L cd)
        linarith
  have hP0 : 2 * tvDist (P0 L) (fun cd => u0 L cd.1 * v0 L cd.2) ^ 2 ≤
      klDiv (P0 L) (fun cd => u0 L cd.1 * v0 L cd.2) := by
    apply two_mul_tvDist_sq_le_klDiv
    · intro cd; exact mul_nonneg (by norm_num) (m0_nonneg L cd)
    · intro cd
      refine mul_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_)
      · rw [pAC_b0_eq]; exact sum_nonneg fun d _ => m0_nonneg L (cd.1, d)
      · rw [pAD_b0_eq]; exact sum_nonneg fun c _ => m0_nonneg L (c, cd.2)
    · simp only [P0, ← mul_sum, sum_m0]; norm_num
    · rw [Fintype.sum_prod_type]
      have hv0 : ∑ d : D, v0 L d = 1 := by
        simp only [v0, pAD_b0_eq, ← mul_sum]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type, sum_m0]; norm_num
      have hu0 : ∑ c : C, u0 L c = 1 := by
        simp only [u0, pAC_b0_eq, ← mul_sum, ← Fintype.sum_prod_type, sum_m0]; norm_num
      simp_rw [← mul_sum, hv0, mul_one]; exact hu0
    · intro cd h0
      rcases mul_eq_zero.mp h0 with hu | hv
      · have hle : m0 L cd ≤ L.pAC (b0, cd.1) := by
          rw [pAC_b0_eq]; exact single_le_sum (fun d _ => m0_nonneg L (cd.1, d)) (mem_univ cd.2)
        have hnn := m0_nonneg L cd
        simp only [u0] at hu
        simp only [P0]; linarith
      · have hle : m0 L cd ≤ L.pAD (b0, cd.2) := by
          rw [pAD_b0_eq]; exact single_le_sum (fun c _ => m0_nonneg L (c, cd.2)) (mem_univ cd.1)
        have hnn := m0_nonneg L cd
        simp only [v0] at hv
        simp only [P0]; linarith
  have hP1 : 2 * tvDist (P1 L) (fun cd => u1 L cd.1 * v1 L cd.2) ^ 2 ≤
      klDiv (P1 L) (fun cd => u1 L cd.1 * v1 L cd.2) := by
    apply two_mul_tvDist_sq_le_klDiv
    · intro cd; exact mul_nonneg (by norm_num) (m1_nonneg L cd)
    · intro cd
      refine mul_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_)
      · rw [pAC_b1_eq]; exact sum_nonneg fun d _ => m1_nonneg L (cd.1, d)
      · rw [pAD_b1_eq]; exact sum_nonneg fun c _ => m1_nonneg L (c, cd.2)
    · simp only [P1, ← mul_sum, sum_m1]; norm_num
    · rw [Fintype.sum_prod_type]
      have hv1 : ∑ d : D, v1 L d = 1 := by
        simp only [v1, pAD_b1_eq, ← mul_sum]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type, sum_m1]; norm_num
      have hu1 : ∑ c : C, u1 L c = 1 := by
        simp only [u1, pAC_b1_eq, ← mul_sum, ← Fintype.sum_prod_type, sum_m1]; norm_num
      simp_rw [← mul_sum, hv1, mul_one]; exact hu1
    · intro cd h0
      rcases mul_eq_zero.mp h0 with hu | hv
      · have hle : m1 L cd ≤ L.pAC (b1, cd.1) := by
          rw [pAC_b1_eq]; exact single_le_sum (fun d _ => m1_nonneg L (cd.1, d)) (mem_univ cd.2)
        have hnn := m1_nonneg L cd
        simp only [u1] at hu
        simp only [P1]; linarith
      · have hle : m1 L cd ≤ L.pAD (b1, cd.2) := by
          rw [pAD_b1_eq]; exact single_le_sum (fun c _ => m1_nonneg L (c, cd.2)) (mem_univ cd.1)
        have hnn := m1_nonneg L cd
        simp only [v1] at hv
        simp only [P1]; linarith
  -- Step 3: No-sqrt squared triangle + AM-QM chaining (squared reduction)
  set a0 := tvDist (P0 L) (fun cd => u0 L cd.1 * v0 L cd.2)
  set a1 := tvDist (P1 L) (fun cd => u1 L cd.1 * v1 L cd.2)
  set d_tv := tvDist L.pCD (Q_mix L)
  set e_tv := tvDist L.pCD (S_prod L)
  set t_nat := (2 : ℝ)⁻¹ * (klDiv (P0 L) (fun cd => u0 L cd.1 * v0 L cd.2) +
                            klDiv (P1 L) (fun cd => u1 L cd.1 * v1 L cd.2))
  set z_nat := klDiv L.pCD (S_prod L)
  have hd_nn : 0 ≤ d_tv := mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)
  have he_nn : 0 ≤ e_tv := mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)
  have hQ_S_symm : tvDist (Q_mix L) (S_prod L) ≤ d_tv + e_tv := by
    have h1 := tvDist_triangle (Q_mix L) L.pCD (S_prod L)
    have hsym : tvDist (Q_mix L) L.pCD = d_tv := by
      simp only [tvDist, d_tv]
      congr 1; refine sum_congr rfl fun cd _ => abs_sub_comm _ _
    linarith
  have hd_le : d_tv ≤ (2 : ℝ)⁻¹ * (a0 + a1) := tvDist_P_Q_le L
  have h2d2 : 2 * d_tv ^ 2 ≤ t_nat := by
    have h1 : 2 * d_tv ^ 2 ≤ a0 ^ 2 + a1 ^ 2 := by nlinarith [sq_nonneg (a0 - a1)]
    have h2 : a0 ^ 2 + a1 ^ 2 ≤ t_nat := by
      simp only [t_nat]
      linarith [hP0, hP1]
    linarith
  have htvQS_nn : 0 ≤ tvDist (Q_mix L) (S_prod L) :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)
  have hQS_sq : tvDist (Q_mix L) (S_prod L) ^ 2 ≤ t_nat + z_nat := by
    have h1 : tvDist (Q_mix L) (S_prod L) ^ 2 ≤ (d_tv + e_tv) ^ 2 := by nlinarith
    have h2 : (d_tv + e_tv) ^ 2 ≤ 2 * d_tv ^ 2 + 2 * e_tv ^ 2 := by nlinarith [sq_nonneg (d_tv - e_tv)]
    linarith
  -- Step 4: Combine with `TV(Q, S) = (1/2) * δ_C * δ_D` and `(1 - x)(1 - y) ≤ δ_C * δ_D`
  have hprod : (1 - x) * (1 - y) ≤ 2 * tvDist (Q_mix L) (S_prod L) := by
    rw [tvDist_Q_S]
    have hmul : (1 - x) * (1 - y) ≤ tvDist (u0 L) (u1 L) * tvDist (v0 L) (v1 L) :=
      mul_le_mul hx_le hy_le hy0 (le_trans hx0 hx_le)
    linarith
  have hsq_prod : (1 - x) ^ 2 * (1 - y) ^ 2 ≤ 4 * (t_nat + z_nat) := by
    have h0 : 0 ≤ (1 - x) * (1 - y) := mul_nonneg hx0 hy0
    nlinarith [hprod, hQS_sq]
  -- Step 5: Exact chain-rule identity `t_nat + z_nat ≤ log 2 * (x + y + 2*z - 1)`
  have hchain : t_nat + z_nat ≤ Real.log 2 * (x + y + 2 * z - 1) := by
    have ht_eq : t_nat = Hnat L.pAC + Hnat L.pAD - Hnat L.pACD - Real.log 2 := condKL_avg_eq L
    have hz_eq : z_nat = Hnat L.pC + Hnat L.pD - Hnat L.pCD := klDiv_pCD_S_eq L
    have hx_eq : Real.log 2 * x = Hnat L.pAC - Hnat L.pC := by
      show Real.log 2 * L.condMI_AB_given_C = _
      rw [L.condMI_AB_given_C_eq]; simp only [Hbits]; field_simp [ne_of_gt hlog2]
    have hy_eq : Real.log 2 * y = Hnat L.pAD - Hnat L.pD := by
      show Real.log 2 * L.condMI_AB_given_D = _
      rw [L.condMI_AB_given_D_eq]; simp only [Hbits]; field_simp [ne_of_gt hlog2]
    have hzz_eq : Real.log 2 * z = Hnat L.pC + Hnat L.pD - Hnat L.pCD := by
      show Real.log 2 * L.mutualInfo_CD = _
      simp only [FairBitLaw.mutualInfo_CD, Hbits]; field_simp [ne_of_gt hlog2]
    have hACD := condEntropy_A_given_CD_nonneg L
    linarith
  linarith

end SingleCopyProof

/-- **Theorem 1 (Core Analytical Inequality on the Closed Ordinary Region `W_{1/2}`):**
Every `(x, y, z) ∈ W_half` satisfies
`(1 - x)^2 * (1 - y)^2 ≤ 4 * Real.log 2 * (x + y + 2 * z - 1)`. -/
theorem csirmaz_conj3_ineq :
    ∀ p ∈ W_half, (1 - p.1) ^ 2 * (1 - p.2.1) ^ 2 ≤
      4 * Real.log 2 * (p.1 + p.2.1 + 2 * p.2.2 - 1) := by
  let S : Set (ℝ × ℝ × ℝ) :=
    {p | (1 - p.1) ^ 2 * (1 - p.2.1) ^ 2 ≤ 4 * Real.log 2 * (p.1 + p.2.1 + 2 * p.2.2 - 1)}
  have hclosed : IsClosed S := by
    refine isClosed_le ?_ ?_ <;> fun_prop
  have hsub : W_half_n 1 ⊆ S := by
    rintro v ⟨C, D, hFC, hFD, L, rfl⟩
    exact @finite_law_ineq C D hFC hFD L
  exact closure_minimal hsub hclosed

/-- **Corollary (Midpoint Lower Bound):** Any `(1/2, 1/2, z) ∈ W_{1/2}` has `z ≥ 1 / (128 * log 2)`. -/
theorem csirmaz_midpoint_lower_bound {z : ℝ} (hz : ((2 : ℝ)⁻¹, (2 : ℝ)⁻¹, z) ∈ W_half) :
    1 / (128 * Real.log 2) ≤ z := by
  have h := csirmaz_conj3_ineq _ hz
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 128 * Real.log 2)]
  linarith

/-! ## Section 5: Explicit Two-Copy Witness `(1/2, 1/2, 0) ∈ W_{1/2}^*` and Strict Separation -/

/-- Two-copy fair-bit witness (`n = 2`, `C = A_1`, `D = A_2`). -/
noncomputable def twoCopyWitness : FairBitLaw 2 Bool Bool where
  P a b c d := if b = bitCompl a ∧ c = a 0 ∧ d = a 1 then (4 : ℝ)⁻¹ else 0
  nonneg a b c d := by split_ifs <;> norm_num
  ab_marginal a b := by
    by_cases hb : b = bitCompl a
    · subst hb
      simp only [true_and, ↓reduceIte]
      have h1 : ∀ c : Bool, (∑ d : Bool, if c = a 0 ∧ d = a 1 then (4 : ℝ)⁻¹ else (0 : ℝ)) =
          if c = a 0 then (4 : ℝ)⁻¹ else 0 := by
        intro c
        by_cases hc : c = a 0
        · simp [hc]
        · simp [hc]
      simp_rw [h1]
      rw [Fintype.sum_bool]
      cases a 0 <;> norm_num
    · simp [hb]

private lemma sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ a : Fin 2 → Bool, f a =
      f (fun i => if i = 0 then false else false) +
      f (fun i => if i = 0 then false else true) +
      f (fun i => if i = 0 then true else false) +
      f (fun i => if i = 0 then true else true) := by
  let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun a => (a 0, a 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun a => by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change f (fun i => if i = 0 then true else true) + f (fun i => if i = 0 then true else false) +
      (f (fun i => if i = 0 then false else true) + f (fun i => if i = 0 then false else false)) = _
  ring

lemma twoCopyWitness_coords :
    twoCopyWitness.coords = (1, 1, 0) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  -- Compute exact marginals of `twoCopyWitness`
  have hpC : ∀ c : Bool, twoCopyWitness.pC c = (2 : ℝ)⁻¹ := by
    intro c
    simp only [FairBitLaw.pC, twoCopyWitness]
    have hinner : ∀ a : Fin 2 → Bool,
        ∑ b : Fin 2 → Bool, ∑ d : Bool, (if b = bitCompl a ∧ c = a 0 ∧ d = a 1 then (4 : ℝ)⁻¹ else (0 : ℝ)) =
        if c = a 0 then (4 : ℝ)⁻¹ else 0 := by
      intro a
      rw [Finset.sum_eq_single (bitCompl a)]
      · simp only [true_and]
        by_cases hc : c = a 0
        · simp [hc]
        · simp [hc]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hinner]
    rw [sum_fin2_bool]
    cases c <;> norm_num
  have hpD : ∀ d : Bool, twoCopyWitness.pD d = (2 : ℝ)⁻¹ := by
    intro d
    simp only [FairBitLaw.pD, twoCopyWitness]
    have hinner : ∀ a : Fin 2 → Bool,
        ∑ b : Fin 2 → Bool, ∑ c : Bool, (if b = bitCompl a ∧ c = a 0 ∧ d = a 1 then (4 : ℝ)⁻¹ else (0 : ℝ)) =
        if d = a 1 then (4 : ℝ)⁻¹ else 0 := by
      intro a
      rw [Finset.sum_eq_single (bitCompl a)]
      · simp only [true_and]
        by_cases hd : d = a 1
        · simp [hd]
        · simp [hd]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hinner]
    rw [sum_fin2_bool]
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [h10, ↓reduceIte]
    cases d <;> norm_num
  have hpCD : ∀ cd : Bool × Bool, twoCopyWitness.pCD cd = (4 : ℝ)⁻¹ := by
    rintro ⟨c, d⟩
    simp only [FairBitLaw.pCD, twoCopyWitness]
    have hinner : ∀ a : Fin 2 → Bool,
        ∑ b : Fin 2 → Bool, (if b = bitCompl a ∧ c = a 0 ∧ d = a 1 then (4 : ℝ)⁻¹ else (0 : ℝ)) =
        if c = a 0 ∧ d = a 1 then (4 : ℝ)⁻¹ else 0 := by
      intro a
      rw [Finset.sum_eq_single (bitCompl a)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hinner]
    rw [sum_fin2_bool]
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [h10, ↓reduceIte]
    cases c <;> cases d <;> norm_num
  have hpAC : ∀ ac : (Fin 2 → Bool) × Bool,
      twoCopyWitness.pAC ac = if ac.2 = ac.1 0 then (4 : ℝ)⁻¹ else 0 := by
    rintro ⟨a, c⟩
    simp only [FairBitLaw.pAC, twoCopyWitness]
    rw [Finset.sum_eq_single (bitCompl a)]
    · simp only [true_and]
      by_cases hc : c = a 0
      · simp [hc]
      · simp [hc]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_univ _) h
  have hpAD : ∀ ad : (Fin 2 → Bool) × Bool,
      twoCopyWitness.pAD ad = if ad.2 = ad.1 1 then (4 : ℝ)⁻¹ else 0 := by
    rintro ⟨a, d⟩
    simp only [FairBitLaw.pAD, twoCopyWitness]
    rw [Finset.sum_eq_single (bitCompl a)]
    · simp only [true_and]
      by_cases hd : d = a 1
      · simp [hd]
      · simp [hd]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_univ _) h
  -- Compute exact entropies
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num
  have hHC : Hnat twoCopyWitness.pC = Real.log 2 := by
    simp only [Hnat, hpC, Fintype.sum_bool, Real.negMulLog, Real.log_inv]; ring
  have hHD : Hnat twoCopyWitness.pD = Real.log 2 := by
    simp only [Hnat, hpD, Fintype.sum_bool, Real.negMulLog, Real.log_inv]; ring
  have hHCD : Hnat twoCopyWitness.pCD = 2 * Real.log 2 := by
    simp only [Hnat, hpCD, Fintype.sum_prod_type, Fintype.sum_bool, Real.negMulLog, Real.log_inv, hlog4]
    ring
  have hHAC : Hnat twoCopyWitness.pAC = 2 * Real.log 2 := by
    simp only [Hnat, Fintype.sum_prod_type, hpAC]
    rw [sum_fin2_bool]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      Real.negMulLog_zero, add_zero, zero_add]
    simp only [Real.negMulLog, Real.log_inv, hlog4]; ring
  have hHAD : Hnat twoCopyWitness.pAD = 2 * Real.log 2 := by
    simp only [Hnat, Fintype.sum_prod_type, hpAD]
    rw [sum_fin2_bool]
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [h10, ↓reduceIte, Fintype.sum_bool, Bool.true_eq_false, Bool.false_eq_true,
      Real.negMulLog_zero, add_zero, zero_add]
    simp only [Real.negMulLog, Real.log_inv, hlog4]; ring
  -- Assemble coordinates
  simp only [FairBitLaw.coords, FairBitLaw.condMI_AB_given_C_eq, FairBitLaw.condMI_AB_given_D_eq,
    FairBitLaw.mutualInfo_CD, Hbits, hHC, hHD, hHCD, hHAC, hHAD]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> field_simp [hlog2] <;> ring

/-- The midpoint `(1/2, 1/2, 0)` belongs to the stabilized Ingleton region `W_{1/2}^*`. -/
theorem midpoint_mem_W_half_stab : ((2 : ℝ)⁻¹, (2 : ℝ)⁻¹, (0 : ℝ)) ∈ W_half_stab := by
  apply subset_closure
  refine Set.mem_iUnion.mpr ⟨2, Set.mem_iUnion.mpr ⟨by norm_num, ?_⟩⟩
  refine ⟨(1, 1, 0), ⟨Bool, Bool, inferInstance, inferInstance, twoCopyWitness, twoCopyWitness_coords⟩, ?_⟩
  norm_num

/-- **Csirmaz–Csirmaz Conjecture 3 (`arXiv:2612.04559v2`, §7):**
Stabilization strictly enlarges the Ingleton region of the fair bit (`p = 1/2`), i.e.
`W_{1/2} ⊂ W_{1/2}^*`. -/
theorem csirmaz_conj3 : W_half ⊂ W_half_stab := by
  refine ⟨W_half_subset_W_half_stab, ?_⟩
  intro hsub
  have hmem : ((2 : ℝ)⁻¹, (2 : ℝ)⁻¹, (0 : ℝ)) ∈ W_half := hsub midpoint_mem_W_half_stab
  have hlb := csirmaz_midpoint_lower_bound hmem
  have hpos : (0 : ℝ) < 1 / (128 * Real.log 2) :=
    div_pos one_pos (mul_pos (by norm_num) (Real.log_pos one_lt_two))
  linarith

end CsirmazConj3

-- Axiom audit (verifies strictly standard axioms only: propext, Classical.choice, Quot.sound)
#print axioms CsirmazConj3.csirmaz_conj3_ineq
#print axioms CsirmazConj3.csirmaz_midpoint_lower_bound
#print axioms CsirmazConj3.midpoint_mem_W_half_stab
#print axioms CsirmazConj3.csirmaz_conj3
