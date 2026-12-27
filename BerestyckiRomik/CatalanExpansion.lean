module

public import BerestyckiRomik.Defs
public import BerestyckiRomik.PoleEvaluations
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open Finset Polynomial

namespace BerestyckiRomik

/-!
# Integral Catalan Expansion, Theorem 1 (Conjecture 6.1), and Sharpness (Section 5)

This module proves:
1. Descending unit-triangular inversion `invertResidues` producing integer Catalan-shift
   coefficients `alpha b k` (`1 ≤ k ≤ b`) and `beta b k` (`1 ≤ k ≤ b / 2`).
2. Top-two-coefficient asymptotics for `D_poly b`, `F_tilde b k`, `G_tilde b k`, and `P_poly b`,
   proving integrality of the affine part `(slope b, intercept b)` via `catalan_even_of_even_pos`.
3. Polynomial identity `H_diff b = 0` by vanishing at all `2b + 1` distinct roots of `D_poly b`
   and degree `< 2b + 1`, yielding the **Integral Catalan Expansion** (`K_integral_expansion`).
4. **Theorem 1 (Akyazi-Zavadski–Berestycki–Chhita Conjecture 6.1)**:
   `∀ a b : ℕ, 1 ≤ b → b < a → ∃ m : ℤ, (2 : ℚ) ^ (2 * a + 2 * b - 2) * H_inf a b = m`.
5. **Sharpness at `(20, 12)`**:
   - Conceptual parity proof `K_20_12_odd` via `odd_catalan_iff` and `alpha 12 12 = 1`
   - Exact certified evaluation `K_20_12_eq : (2 : ℚ) ^ 62 * H_inf 20 12 = 146600678376026875`
   - Non-integrality `conjecture_6_1_sharp : ¬ ∃ m : ℤ, (2 : ℚ) ^ 61 * H_inf 20 12 = m`.
-/

/-! ### Descending unit-triangular Catalan inversion -/

/-- Recursive descending step for inverting the unit-triangular system
`∑_{k=s}^N c_k u_{k-s} = d_s` with `u_0 = 1`, `u_{m+1} = -2 C_m`. -/
def invertStep (d : ℕ → ℤ) (N : ℕ) : ℕ → ℤ
  | 0 => d N
  | m + 1 =>
      d (N - (m + 1)) +
        ∑ r : Fin (m + 1), 2 * (catalan (m - r.val) : ℤ) * invertStep d N r.val

/-- Inverted integer coefficient `c_k` for `1 ≤ k ≤ N`. -/
def invertResidues (d : ℕ → ℤ) (N k : ℕ) : ℤ :=
  invertStep d N (N - k)

lemma invertResidues_top (d : ℕ → ℤ) (N : ℕ) :
    invertResidues d N N = d N := by
  unfold invertResidues
  rw [Nat.sub_self, invertStep]

lemma invertResidues_sum (d : ℕ → ℤ) (N s : ℕ) (hs : s ≤ N) :
    ∑ k ∈ Finset.Icc s N, invertResidues d N k * u_seq (k - s) = d s := by
  have hsplit : Finset.Icc s N = insert s (Finset.Icc (s + 1) N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : s ∉ Finset.Icc (s + 1) N := by simp
  rw [hsplit, Finset.sum_insert hnot, Nat.sub_self, show u_seq 0 = 1 from rfl, mul_one]
  by_cases hEq : s = N
  · subst hEq
    have hempty : Finset.Icc (s + 1) s = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, add_zero, invertResidues_top]
  · set m : ℕ := N - s - 1
    have hNs : N - s = m + 1 := by omega
    have hinv_s : invertResidues d N s =
        d s + ∑ r ∈ Finset.range (m + 1), 2 * (catalan (m - r) : ℤ) * invertStep d N r := by
      unfold invertResidues
      rw [hNs, invertStep, show N - (m + 1) = s by omega,
        Fin.sum_univ_eq_sum_range (fun r => 2 * (catalan (m - r) : ℤ) * invertStep d N r)]
    have htail : ∑ k ∈ Finset.Icc (s + 1) N, invertResidues d N k * u_seq (k - s) =
        -(∑ r ∈ Finset.range (m + 1), 2 * (catalan (m - r) : ℤ) * invertStep d N r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun k _ => N - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
      · intro r hr
        simp only [Finset.mem_range] at hr
        exact ⟨N - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        unfold invertResidues
        have hks : k - s = (m - (N - k)) + 1 := by omega
        rw [hks]
        simp only [u_seq]
        ring
    rw [hinv_s, htail]; ring

/-- Forward-shift integer coefficients `α_k(b)` for `1 ≤ k ≤ b`. -/
def alpha (b k : ℕ) : ℤ := invertResidues (d_res b) b k

/-- Backward-shift integer coefficients `β_k(b)` for `1 ≤ k ≤ b / 2`. -/
def beta (b k : ℕ) : ℤ := invertResidues (e_res b) (b / 2) k

/-! ### Top-two polynomial coefficient machinery -/

private lemma coeff_eq_zero_of_mul_bound {p q : Polynomial ℚ} {dp dq : ℕ}
    (hp : ∀ k, dp < k → p.coeff k = 0) (hq : ∀ k, dq < k → q.coeff k = 0) :
    ∀ k, dp + dq < k → (p * q).coeff k = 0 := by
  intro k hk
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : dp < x.1
  · rw [hp x.1 h1, zero_mul]
  · rw [hq x.2 (by omega), mul_zero]

private lemma coeff_mul_top {p q : Polynomial ℚ} {dp dq : ℕ}
    (hp : ∀ k, dp < k → p.coeff k = 0) (hq : ∀ k, dq < k → q.coeff k = 0) :
    (p * q).coeff (dp + dq) = p.coeff dp * q.coeff dq := by
  rw [Polynomial.coeff_mul]
  have hmem : (dp, dq) ∈ Finset.antidiagonal (dp + dq) := Finset.mem_antidiagonal.mpr rfl
  rw [Finset.sum_eq_single (dp, dq)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : dp < x.1
    · rw [hp x.1 h1, zero_mul]
    · have h2 : dq < x.2 := by
        by_contra hle
        apply hne
        ext <;> omega
      rw [hq x.2 h2, mul_zero]
  · intro h; exact absurd hmem h

private lemma coeff_mul_sub_one {p q : Polynomial ℚ} {dp dq : ℕ}
    (hp : ∀ k, dp < k → p.coeff k = 0) (hq : ∀ k, dq < k → q.coeff k = 0)
    (hdp : 1 ≤ dp) (hdq : 1 ≤ dq) :
    (p * q).coeff (dp + dq - 1) =
      p.coeff dp * q.coeff (dq - 1) + p.coeff (dp - 1) * q.coeff dq := by
  rw [Polynomial.coeff_mul]
  have hmem1 : (dp, dq - 1) ∈ Finset.antidiagonal (dp + dq - 1) :=
    Finset.mem_antidiagonal.mpr (by omega)
  have hmem2 : (dp - 1, dq) ∈ Finset.antidiagonal (dp + dq - 1) :=
    Finset.mem_antidiagonal.mpr (by omega)
  have hne12 : (dp, dq - 1) ≠ (dp - 1, dq) := by
    intro h; have := congrArg Prod.fst h; omega
  have hsub : ({(dp, dq - 1), (dp - 1, dq)} : Finset (ℕ × ℕ)) ⊆
      Finset.antidiagonal (dp + dq - 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne12]
  · intro x hx hnot
    rw [Finset.mem_antidiagonal] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    by_cases h1 : dp < x.1
    · rw [hp x.1 h1, zero_mul]
    · have h2 : dq < x.2 := by
        by_contra hle
        have hx1 : x.1 = dp ∨ x.1 = dp - 1 := by omega
        rcases hx1 with h' | h'
        · apply hnot.1; ext <;> omega
        · apply hnot.2; ext <;> omega
      rw [hq x.2 h2, mul_zero]

private lemma coeff_prod_monic_linear {ι : Type*} [DecidableEq ι] (S : Finset ι) (d : ι → ℚ) :
    (∀ k, S.card < k → (∏ i ∈ S, (X + C (d i))).coeff k = 0) ∧
    (∏ i ∈ S, (X + C (d i))).coeff S.card = 1 ∧
    (1 ≤ S.card → (∏ i ∈ S, (X + C (d i))).coeff (S.card - 1) = ∑ i ∈ S, d i) := by
  induction S using Finset.induction with
  | empty =>
    refine ⟨?_, ?_, ?_⟩
    · intro k hk; simp only [Finset.card_empty] at hk; simp [Polynomial.coeff_one, show k ≠ 0 by omega]
    · simp
    · intro h; simp at h
  | @insert a s ha ih =>
    rcases ih with ⟨ih_hi, ih_top, ih_sub⟩
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have ha_hi : ∀ k, 1 < k → (X + C (d a)).coeff k = 0 := by
      intro k hk
      rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C,
        ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    have ha_top : (X + C (d a)).coeff 1 = 1 := by simp
    have ha_0 : (X + C (d a)).coeff 0 = d a := by simp
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      exact coeff_eq_zero_of_mul_bound ha_hi ih_hi k (by omega)
    · have htop := coeff_mul_top ha_hi ih_hi
      rw [show 1 + s.card = s.card + 1 by omega] at htop
      rw [htop, ha_top, ih_top, one_mul]
    · intro _
      rw [Finset.sum_insert ha]
      by_cases hs0 : s.card = 0
      · have hse : s = ∅ := Finset.card_eq_zero.mp hs0
        subst hse; simp
      · have hs1 : 1 ≤ s.card := by omega
        have hsub := coeff_mul_sub_one ha_hi ih_hi le_rfl hs1
        rw [show 1 + s.card - 1 = s.card + 1 - 1 by omega] at hsub
        rw [hsub, ha_top, Nat.sub_self, ha_0, ih_top, ih_sub hs1]
        ring

private lemma coeff_prod_twoX_sub {ι : Type*} [DecidableEq ι] (S : Finset ι) (d : ι → ℚ) :
    (∀ k, S.card < k → (∏ i ∈ S, (C 2 * X + C (d i))).coeff k = 0) ∧
    (∏ i ∈ S, (C 2 * X + C (d i))).coeff S.card = (2 : ℚ) ^ S.card ∧
    (1 ≤ S.card →
      (∏ i ∈ S, (C 2 * X + C (d i))).coeff (S.card - 1) =
        (2 : ℚ) ^ (S.card - 1) * ∑ i ∈ S, d i) := by
  induction S using Finset.induction with
  | empty =>
    refine ⟨?_, ?_, ?_⟩
    · intro k hk; simp only [Finset.card_empty] at hk; simp [Polynomial.coeff_one, show k ≠ 0 by omega]
    · simp
    · intro h; simp at h
  | @insert a s ha ih =>
    rcases ih with ⟨ih_hi, ih_top, ih_sub⟩
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have ha_hi : ∀ k, 1 < k → (C 2 * X + C (d a)).coeff k = 0 := by
      intro k hk
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
        ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, add_zero]
    have ha_top : (C 2 * X + C (d a)).coeff 1 = 2 := by simp
    have ha_0 : (C 2 * X + C (d a)).coeff 0 = d a := by simp
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      exact coeff_eq_zero_of_mul_bound ha_hi ih_hi k (by omega)
    · have htop := coeff_mul_top ha_hi ih_hi
      rw [show 1 + s.card = s.card + 1 by omega] at htop
      rw [htop, ha_top, ih_top, pow_succ']
    · intro _
      rw [Finset.sum_insert ha, Nat.add_sub_cancel]
      by_cases hs0 : s.card = 0
      · have hse : s = ∅ := Finset.card_eq_zero.mp hs0
        subst hse; simp
      · have hs1 : 1 ≤ s.card := by omega
        have hsub := coeff_mul_sub_one ha_hi ih_hi le_rfl hs1
        rw [show 1 + s.card - 1 = s.card by omega] at hsub
        rw [hsub, ha_top, Nat.sub_self, ha_0, ih_top, ih_sub hs1]
        have hpow : (2 : ℚ) ^ s.card = 2 * (2 : ℚ) ^ (s.card - 1) := by
          conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega, pow_succ]
          ring
        rw [hpow]; ring

/-! ### Top coefficients of `D_poly`, `F_tilde`, `G_tilde`, `P_poly`, and integer affine part -/

private lemma D_poly_top_coeffs (b : ℕ) (hb : 2 ≤ b) :
    (∀ k, 2 * b + 1 < k → (D_poly b).coeff k = 0) ∧
    (D_poly b).coeff (2 * b + 1) = (2 : ℚ) ^ b ∧
    (D_poly b).coeff (2 * b) =
      (2 : ℚ) ^ b *
        ((∑ s ∈ Finset.range (b + 1), (s : ℚ)) - (1 / 2 : ℚ) * ∑ m ∈ Finset.Icc 2 (b + 1), (m : ℚ)) := by
  unfold D_poly
  have h1 := coeff_prod_monic_linear (Finset.range (b + 1)) (fun s : ℕ => (s : ℚ))
  have h2 := coeff_prod_twoX_sub (Finset.Icc 2 (b + 1)) (fun m : ℕ => -(m : ℚ))
  have heq2 : ∏ m ∈ Finset.Icc 2 (b + 1), (C 2 * X - C (m : ℚ)) =
      ∏ m ∈ Finset.Icc 2 (b + 1), (C 2 * X + C (-(m : ℚ))) :=
    Finset.prod_congr rfl fun m _ => by rw [map_neg, sub_eq_add_neg]
  rw [heq2]
  have hc1 : (Finset.range (b + 1)).card = b + 1 := Finset.card_range _
  have hc2 : (Finset.Icc 2 (b + 1)).card = b := by rw [Nat.card_Icc]; omega
  rw [hc1] at h1
  rw [hc2] at h2
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    exact coeff_eq_zero_of_mul_bound h1.1 h2.1 k (by omega)
  · rw [show 2 * b + 1 = (b + 1) + b by omega, coeff_mul_top h1.1 h2.1, h1.2.1, h2.2.1, one_mul]
  · rw [show 2 * b = (b + 1) + b - 1 by omega,
      coeff_mul_sub_one h1.1 h2.1 (by omega) (by omega), h1.2.1, h2.2.1,
      h1.2.2 (by omega), h2.2.2 (by omega), Finset.sum_neg_distrib]
    have hp : (2 : ℚ) ^ b = 2 * (2 : ℚ) ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
      ring
    rw [hp]; ring

private lemma F_tilde_top_coeffs (b k : ℕ) (hk1 : 1 ≤ k) (hkb : k ≤ b) :
    (∀ n, 2 * b + 1 < n → (F_tilde b k).coeff n = 0) ∧
    (F_tilde b k).coeff (2 * b + 1) = (4 : ℚ) ^ k * (2 : ℚ) ^ b := by
  unfold F_tilde
  have hC : ∀ n, 0 < n → (C ((2 : ℚ) ^ k)).coeff n = 0 := by
    intro n hn; rw [Polynomial.coeff_C, ite_eq_right (by omega)]
  have h1 := coeff_prod_twoX_sub (Finset.Icc 1 k) (fun i : ℕ => 2 * (i : ℚ) - 3)
  have hc1 : (Finset.Icc 1 k).card = k := by rw [Nat.card_Icc]; omega
  rw [hc1] at h1
  have hX : ∀ n, 1 < n → (X : Polynomial ℚ).coeff n = 0 := by
    intro n hn; rw [Polynomial.coeff_X, ite_eq_right (by omega)]
  have h2 := coeff_prod_monic_linear (Finset.Icc (k + 1) b) (fun v : ℕ => (v : ℚ))
  have hc2 : (Finset.Icc (k + 1) b).card = b - k := by rw [Nat.card_Icc]; omega
  rw [hc2] at h2
  have h3 := coeff_prod_twoX_sub (Finset.Icc 2 (b + 1)) (fun m : ℕ => -(m : ℚ))
  have hc3 : (Finset.Icc 2 (b + 1)).card = b := by rw [Nat.card_Icc]; omega
  rw [hc3] at h3
  have heq3 : ∏ m ∈ Finset.Icc 2 (b + 1), (C 2 * X - C (m : ℚ)) =
      ∏ m ∈ Finset.Icc 2 (b + 1), (C 2 * X + C (-(m : ℚ))) :=
    Finset.prod_congr rfl fun m _ => by rw [map_neg, sub_eq_add_neg]
  rw [heq3]
  have hb1 := coeff_eq_zero_of_mul_bound hC h1.1
  simp only [zero_add] at hb1
  have hb2 := coeff_eq_zero_of_mul_bound hb1 hX
  have hb3 := coeff_eq_zero_of_mul_bound hb2 h2.1
  have hb4 := coeff_eq_zero_of_mul_bound hb3 h3.1
  refine ⟨fun n hn => hb4 n (by omega), ?_⟩
  have h0k := coeff_mul_top hC h1.1
  simp only [zero_add] at h0k
  have htot := coeff_mul_top hb3 h3.1
  rw [show k + 1 + (b - k) + b = 2 * b + 1 by omega] at htot
  rw [htot, coeff_mul_top hb2 h2.1, coeff_mul_top hb1 hX, h0k]
  simp only [Polynomial.coeff_C_zero, Polynomial.coeff_X_one, h1.2.1, h2.2.1, h3.2.1]
  have h4 : (2 : ℚ) ^ k * (2 : ℚ) ^ k = (4 : ℚ) ^ k := by rw [← mul_pow]; norm_num
  calc
    (2 : ℚ) ^ k * (2 : ℚ) ^ k * 1 * 1 * (2 : ℚ) ^ b = ((2 : ℚ) ^ k * (2 : ℚ) ^ k) * (2 : ℚ) ^ b := by ring
    _ = (4 : ℚ) ^ k * (2 : ℚ) ^ b := by rw [h4]

private lemma G_tilde_top_coeffs (b k : ℕ) (hkb : k ≤ b / 2) :
    (∀ n, 2 * b + 1 < n → (G_tilde b k).coeff n = 0) ∧
    (G_tilde b k).coeff (2 * b + 1) = (4 : ℚ) ^ k * (2 : ℚ) ^ b := by
  unfold G_tilde
  have hC : ∀ n, 0 < n → (C ((8 : ℚ) ^ k)).coeff n = 0 := by
    intro n hn; rw [Polynomial.coeff_C, ite_eq_right (by omega)]
  have h1 := coeff_prod_monic_linear (Finset.Icc 1 k) (fun i : ℕ => 1 - (i : ℚ))
  have hc1 : (Finset.Icc 1 k).card = k := by rw [Nat.card_Icc]; omega
  rw [hc1] at h1
  have h2 := coeff_prod_monic_linear (Finset.range (b + 1)) (fun s : ℕ => (s : ℚ))
  have hc2 : (Finset.range (b + 1)).card = b + 1 := Finset.card_range _
  rw [hc2] at h2
  have h3 := coeff_prod_twoX_sub (Finset.Icc 1 ((b + 1) / 2)) (fun r : ℕ => -(2 * (r : ℚ)))
  have hc3 : (Finset.Icc 1 ((b + 1) / 2)).card = (b + 1) / 2 := by rw [Nat.card_Icc]; omega
  rw [hc3] at h3
  have heq3 : ∏ r ∈ Finset.Icc 1 ((b + 1) / 2), (C 2 * X - C (2 * (r : ℚ))) =
      ∏ r ∈ Finset.Icc 1 ((b + 1) / 2), (C 2 * X + C (-(2 * (r : ℚ)))) :=
    Finset.prod_congr rfl fun r _ => by rw [map_neg, sub_eq_add_neg]
  have h4 := coeff_prod_twoX_sub (Finset.Icc (k + 1) (b / 2)) (fun u : ℕ => -(2 * (u : ℚ) + 1))
  have hc4 : (Finset.Icc (k + 1) (b / 2)).card = b / 2 - k := by rw [Nat.card_Icc]; omega
  rw [hc4] at h4
  have heq4 : ∏ u ∈ Finset.Icc (k + 1) (b / 2), (C 2 * X - C (2 * (u : ℚ) + 1)) =
      ∏ u ∈ Finset.Icc (k + 1) (b / 2), (C 2 * X + C (-(2 * (u : ℚ) + 1))) :=
    Finset.prod_congr rfl fun u _ => by rw [map_neg, sub_eq_add_neg]
  rw [heq3, heq4]
  have hb1 := coeff_eq_zero_of_mul_bound hC h1.1
  simp only [zero_add] at hb1
  have hb2 := coeff_eq_zero_of_mul_bound hb1 h2.1
  have hb3 := coeff_eq_zero_of_mul_bound hb2 h3.1
  have hb4 := coeff_eq_zero_of_mul_bound hb3 h4.1
  refine ⟨fun n hn => hb4 n (by omega), ?_⟩
  have h0k := coeff_mul_top hC h1.1
  simp only [zero_add] at h0k
  have htot := coeff_mul_top hb3 h4.1
  rw [show k + (b + 1) + (b + 1) / 2 + (b / 2 - k) = 2 * b + 1 by omega] at htot
  rw [htot, coeff_mul_top hb2 h3.1, coeff_mul_top hb1 h2.1, h0k]
  simp only [Polynomial.coeff_C_zero, h1.2.1, h2.2.1, h3.2.1, h4.2.1, mul_one]
  have hpow : (8 : ℚ) ^ k * (2 : ℚ) ^ ((b + 1) / 2) * (2 : ℚ) ^ (b / 2 - k) =
      (4 : ℚ) ^ k * (2 : ℚ) ^ b := by
    rw [show (8 : ℚ) = 2 ^ 3 by norm_num, show (4 : ℚ) = 2 ^ 2 by norm_num,
      ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  exact hpow

/-- Integer leading bracket coefficient `lead b` (matching `stage4.py` lines 156–161). -/
def leadBracket (b : ℕ) : ℤ :=
  (2 : ℤ) ^ (b - 1) +
    ∑ j ∈ Finset.Icc 1 (b - 1),
      (-1 : ℤ) ^ j * (2 : ℤ) ^ (b - j - 1) * ((catalan j : ℤ) + 2 * (catalan (j - 1) : ℤ))

/-- Twice the integer correction `2 * corr b` (proved even for `b ≥ 2`). -/
def doubleCorr (b : ℕ) : ℤ :=
  (2 : ℤ) ^ (b - 1) *
      (2 - 2 * (∑ m ∈ Finset.Icc 1 (2 * b - 2), (m : ℤ)) -
        2 * (∑ s ∈ Finset.range (b + 1), (s : ℤ)) +
        ∑ m ∈ Finset.Icc 2 (b + 1), (m : ℤ)) +
    ∑ j ∈ Finset.Icc 1 (b - 1),
      (-1 : ℤ) ^ j * (2 : ℤ) ^ (b - j - 1) * ((catalan j : ℤ) + 2 * (catalan (j - 1) : ℤ)) *
        (4 * (j : ℤ) - 3 - 2 * (∑ m ∈ Finset.Icc (2 * j + 1) (2 * b - 2), (m : ℤ)) +
          2 * (∑ s ∈ Finset.range (j - 1), (s : ℤ)) -
          2 * (∑ s ∈ Finset.range (b + 1), (s : ℤ)) -
          (∑ m ∈ Finset.Icc 2 (j + 1), (m : ℤ)) +
          ∑ m ∈ Finset.Icc 2 (b + 1), (m : ℤ))

/-- Integer subleading bracket correction `corr b = doubleCorr b / 2`. -/
def corrBracket (b : ℕ) : ℤ := doubleCorr b / 2

lemma two_dvd_doubleCorr (b : ℕ) (hb : 2 ≤ b) : (2 : ℤ) ∣ doubleCorr b := by
  unfold doubleCorr
  apply dvd_add
  · apply dvd_mul_of_dvd_left
    have hpow : (2 : ℤ) ^ (b - 1) = 2 * (2 : ℤ) ^ (b - 2) := by
      conv_lhs => rw [show b - 1 = (b - 2) + 1 by omega, pow_succ]
      ring
    rw [hpow]; exact dvd_mul_right 2 _
  · refine Finset.dvd_sum fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    by_cases hjb : j < b - 1
    · apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right
      have hpow : (2 : ℤ) ^ (b - j - 1) = 2 * (2 : ℤ) ^ (b - j - 2) := by
        conv_lhs => rw [show b - j - 1 = (b - j - 2) + 1 by omega, pow_succ]
        ring
      rw [hpow]; exact dvd_mul_right 2 _
    · have hj_eq : j = b - 1 := by omega
      subst hj_eq
      have hsum_diff :
          (∑ m ∈ Finset.Icc 2 (b + 1), (m : ℤ)) - (∑ m ∈ Finset.Icc 2 (b - 1 + 1), (m : ℤ)) =
            (b : ℤ) + 1 := by
        have hIcc : Finset.Icc 2 (b + 1) = insert (b + 1) (Finset.Icc 2 (b - 1 + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : (b + 1) ∉ Finset.Icc 2 (b - 1 + 1) := by simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnot]; push_cast; ring
      rcases Nat.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
      · apply dvd_mul_of_dvd_right
        have hval :
            4 * ((b - 1 : ℕ) : ℤ) - 3 - 2 * (∑ k ∈ Finset.Icc (2 * (b - 1) + 1) (2 * b - 2), (k : ℤ)) +
              2 * (∑ s ∈ Finset.range (b - 1 - 1), (s : ℤ)) -
              2 * (∑ s ∈ Finset.range (b + 1), (s : ℤ)) -
              (∑ k ∈ Finset.Icc 2 (b - 1 + 1), (k : ℤ)) +
              (∑ k ∈ Finset.Icc 2 (b + 1), (k : ℤ)) =
            2 * (2 * ((b - 1 : ℕ) : ℤ) - 1 + (m : ℤ) -
              (∑ k ∈ Finset.Icc (2 * (b - 1) + 1) (2 * b - 2), (k : ℤ)) +
              (∑ s ∈ Finset.range (b - 1 - 1), (s : ℤ)) -
              (∑ s ∈ Finset.range (b + 1), (s : ℤ))) := by
          have hb_int : (b : ℤ) = 2 * (m : ℤ) := by omega
          linarith
        rw [hval]; exact dvd_mul_right 2 _
      · apply dvd_mul_of_dvd_left
        apply dvd_mul_of_dvd_right
        have hmpos : 1 ≤ m := by omega
        have hbm : b - 1 = 2 * m := by omega
        rw [hbm]
        obtain ⟨c, hc⟩ := catalan_even_of_even_pos m hmpos
        have hc_int : (catalan (2 * m) : ℤ) = 2 * (c : ℤ) := by omega
        rw [hc_int]
        refine ⟨(c : ℤ) + (catalan (2 * m - 1) : ℤ), by ring⟩

lemma corrBracket_cast (b : ℕ) (hb : 2 ≤ b) :
    (corrBracket b : ℚ) = (doubleCorr b : ℚ) / 2 := by
  obtain ⟨k, hk⟩ := two_dvd_doubleCorr b hb
  unfold corrBracket
  rw [hk, Int.mul_ediv_cancel_left k (by norm_num : (2 : ℤ) ≠ 0)]
  push_cast; ring

private lemma P_poly_top_coeffs (b : ℕ) (hb : 2 ≤ b) :
    (∀ k, 2 * b < k → (P_poly b).coeff k = 0) ∧
    (P_poly b).coeff (2 * b) = 3 * (2 : ℚ) ^ b * (leadBracket b : ℚ) ∧
    (P_poly b).coeff (2 * b - 1) =
      3 * (2 : ℚ) ^ b * (corrBracket b : ℚ) +
        3 * (leadBracket b : ℚ) * (D_poly b).coeff (2 * b) := by
  have hD := D_poly_top_coeffs b hb
  -- Leading term of `P_poly b`:
  set Lpoly : Polynomial ℚ :=
    C (3 * (2 : ℚ) ^ (2 * b - 1)) * X * (X + 1) * descFact (X - 1) (2 * b - 2)
  have hL_desc : descFact (X - 1 : Polynomial ℚ) (2 * b - 2) =
      ∏ i ∈ Finset.range (2 * b - 2), (X + C (-((i : ℚ) + 1))) := by
    unfold descFact
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [map_neg, map_add, map_one, map_natCast]; ring
  have hL_mon := coeff_prod_monic_linear (Finset.range (2 * b - 2)) (fun i : ℕ => -((i : ℚ) + 1))
  rw [Finset.card_range] at hL_mon
  have hL_sum_eq : ∑ i ∈ Finset.range (2 * b - 2), ((i : ℚ) + 1) =
      ∑ m ∈ Finset.Icc 1 (2 * b - 2), (m : ℚ) := by
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
    · intro i1 _ i2 _ h; omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; push_cast; ring
  have hL_top : (∀ k, 2 * b < k → Lpoly.coeff k = 0) ∧
      Lpoly.coeff (2 * b) = 3 * (2 : ℚ) ^ (2 * b - 1) ∧
      Lpoly.coeff (2 * b - 1) =
        3 * (2 : ℚ) ^ (2 * b - 1) * (1 - ∑ m ∈ Finset.Icc 1 (2 * b - 2), (m : ℚ)) := by
    dsimp only [Lpoly]
    rw [hL_desc]
    have hpre_eq : C (3 * (2 : ℚ) ^ (2 * b - 1)) * X * (X + 1) =
        C (3 * (2 : ℚ) ^ (2 * b - 1)) * (X ^ 2 + X) := by ring
    rw [hpre_eq]
    have hq_hi : ∀ k, 2 < k → (C (3 * (2 : ℚ) ^ (2 * b - 1)) * (X ^ 2 + X)).coeff k = 0 := by
      intro k hk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        ite_eq_right (by omega), ite_eq_right (by omega), add_zero, mul_zero]
    have hq_2 : (C (3 * (2 : ℚ) ^ (2 * b - 1)) * (X ^ 2 + X)).coeff 2 =
        3 * (2 : ℚ) ^ (2 * b - 1) := by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
      simp
    have hq_1 : (C (3 * (2 : ℚ) ^ (2 * b - 1)) * (X ^ 2 + X)).coeff 1 =
        3 * (2 : ℚ) ^ (2 * b - 1) := by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
      simp
    refine ⟨?_, ?_, ?_⟩
    · intro k hk; exact coeff_eq_zero_of_mul_bound hq_hi hL_mon.1 k (by omega)
    · have htop := coeff_mul_top hq_hi hL_mon.1
      rw [show 2 + (2 * b - 2) = 2 * b by omega] at htop
      rw [htop, hq_2, hL_mon.2.1, mul_one]
    · have hsub := coeff_mul_sub_one hq_hi hL_mon.1 (by omega) (by omega)
      rw [show 2 + (2 * b - 2) - 1 = 2 * b - 1 by omega] at hsub
      rw [hsub, hq_2, hq_1, hL_mon.2.1, hL_mon.2.2 (by omega), Finset.sum_neg_distrib, hL_sum_eq]
      ring
  -- `j`-term of `P_poly b`:
  set Jpoly : ℕ → Polynomial ℚ := fun j =>
    C ((-1 : ℚ) ^ (j + 1) * (4 : ℚ) ^ (b - j - 1) *
        ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 2) *
      X1_poly j *
      descFact (X - C (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) *
      (∏ s ∈ Finset.range (j - 1), (X + C (s : ℚ))) *
      (∏ m ∈ Finset.Icc 2 (j + 1), (C 2 * X - C (m : ℚ)))
  have hJ_top : ∀ j ∈ Finset.Icc 1 (b - 1),
      (∀ k, 2 * b < k → (Jpoly j).coeff k = 0) ∧
      (Jpoly j).coeff (2 * b) =
        3 * (2 : ℚ) ^ b *
          ((-1 : ℚ) ^ j * (2 : ℚ) ^ (b - j - 1) * ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ))) ∧
      (Jpoly j).coeff (2 * b - 1) =
        3 * (2 : ℚ) ^ b *
          ((-1 : ℚ) ^ j * (2 : ℚ) ^ (b - j - 1) * ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ))) *
          (2 * (j : ℚ) - 3 / 2 - (∑ m ∈ Finset.Icc (2 * j + 1) (2 * b - 2), (m : ℚ)) +
            (∑ s ∈ Finset.range (j - 1), (s : ℚ)) -
            (1 / 2 : ℚ) * ∑ m ∈ Finset.Icc 2 (j + 1), (m : ℚ)) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    set c0 : ℚ := (-1 : ℚ) ^ (j + 1) * (4 : ℚ) ^ (b - j - 1) *
      ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 2
    have hX1_hi : ∀ k, 3 < k → (C c0 * X1_poly j).coeff k = 0 := by
      intro k hk
      rw [Polynomial.coeff_C_mul]
      simp only [X1_poly, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
    have hX1_3 : (C c0 * X1_poly j).coeff 3 = c0 * (-12) := by
      rw [Polynomial.coeff_C_mul]
      simp only [X1_poly, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hX1_2 : (C c0 * X1_poly j).coeff 2 = c0 * (-6 * (4 * (j : ℚ) - 3)) := by
      rw [Polynomial.coeff_C_mul]
      simp only [X1_poly, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    -- Combine the two monic factors `descFact * ∏ range(j-1)`
    have hdesc_eq : descFact (X - C (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2) =
        ∏ i ∈ Finset.range (2 * b - 2 * j - 2), (X + C (-(2 * (j : ℚ) + 1 + (i : ℚ)))) := by
      unfold descFact
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [map_neg, map_add, map_one, map_natCast]; ring
    have hd1 := coeff_prod_monic_linear (Finset.range (2 * b - 2 * j - 2))
      (fun i : ℕ => -(2 * (j : ℚ) + 1 + (i : ℚ)))
    rw [Finset.card_range] at hd1
    have hd1_sum : ∑ i ∈ Finset.range (2 * b - 2 * j - 2), (2 * (j : ℚ) + 1 + (i : ℚ)) =
        ∑ m ∈ Finset.Icc (2 * j + 1) (2 * b - 2), (m : ℚ) := by
      refine Finset.sum_bij (fun i _ => 2 * j + 1 + i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
      · intro i1 _ i2 _ h; omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        exact ⟨m - (2 * j + 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _; push_cast; ring
    have hd2 := coeff_prod_monic_linear (Finset.range (j - 1)) (fun s : ℕ => (s : ℚ))
    rw [Finset.card_range] at hd2
    have hd3 := coeff_prod_twoX_sub (Finset.Icc 2 (j + 1)) (fun m : ℕ => -(m : ℚ))
    have hc3 : (Finset.Icc 2 (j + 1)).card = j := by rw [Nat.card_Icc]; omega
    rw [hc3] at hd3
    have heq3 : ∏ m ∈ Finset.Icc 2 (j + 1), (C 2 * X - C (m : ℚ)) =
        ∏ m ∈ Finset.Icc 2 (j + 1), (C 2 * X + C (-(m : ℚ))) :=
      Finset.prod_congr rfl fun m _ => by rw [map_neg, sub_eq_add_neg]
    -- Product P1 = (C c0 * X1_poly j) * descFact
    set F1 := descFact (X - C (2 * (j : ℚ) + 1)) (2 * b - 2 * j - 2)
    set F2 := ∏ s ∈ Finset.range (j - 1), (X + C (s : ℚ))
    set F3 := ∏ m ∈ Finset.Icc 2 (j + 1), (C 2 * X - C (m : ℚ))
    have hF1_hi : ∀ k, 2 * b - 2 * j - 2 < k → F1.coeff k = 0 := by rw [hdesc_eq]; exact hd1.1
    have hF1_top : F1.coeff (2 * b - 2 * j - 2) = 1 := by rw [hdesc_eq]; exact hd1.2.1
    have hF3_hi : ∀ k, j < k → F3.coeff k = 0 := by rw [heq3]; exact hd3.1
    have hF3_top : F3.coeff j = (2 : ℚ) ^ j := by rw [heq3]; exact hd3.2.1
    have hF3_sub : F3.coeff (j - 1) = (2 : ℚ) ^ (j - 1) * (-(∑ m ∈ Finset.Icc 2 (j + 1), (m : ℚ))) := by
      rw [heq3, hd3.2.2 hj.1, Finset.sum_neg_distrib]
    have hP1_hi := coeff_eq_zero_of_mul_bound hX1_hi hF1_hi
    have hP1_top : (C c0 * X1_poly j * F1).coeff (3 + (2 * b - 2 * j - 2)) = c0 * (-12) := by
      rw [coeff_mul_top hX1_hi hF1_hi, hX1_3, hF1_top, mul_one]
    have hP1_sub : (C c0 * X1_poly j * F1).coeff (3 + (2 * b - 2 * j - 2) - 1) =
        c0 * (-12) * (2 * (j : ℚ) - 3 / 2 - ∑ m ∈ Finset.Icc (2 * j + 1) (2 * b - 2), (m : ℚ)) := by
      by_cases h0 : 2 * b - 2 * j - 2 = 0
      · have hF1_one : F1 = 1 := by dsimp only [F1]; rw [h0, descFact_zero]
        have hempty : Finset.Icc (2 * j + 1) (2 * b - 2) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [h0, hF1_one, mul_one, hempty, Finset.sum_empty, add_zero, show 3 - 1 = 2 by rfl, hX1_2]
        ring
      · rw [coeff_mul_sub_one hX1_hi hF1_hi (by omega) (by omega), hX1_3, hX1_2, hF1_top]
        have hF1_s : F1.coeff (2 * b - 2 * j - 2 - 1) =
            -(∑ m ∈ Finset.Icc (2 * j + 1) (2 * b - 2), (m : ℚ)) := by
          rw [hdesc_eq, hd1.2.2 (by omega), Finset.sum_neg_distrib, hd1_sum]
        rw [hF1_s]; ring
    -- Product P2 = P1 * F2
    have hP2_hi := coeff_eq_zero_of_mul_bound hP1_hi hd2.1
    have hP2_top : (C c0 * X1_poly j * F1 * F2).coeff (3 + (2 * b - 2 * j - 2) + (j - 1)) =
        c0 * (-12) := by
      rw [coeff_mul_top hP1_hi hd2.1, hP1_top, hd2.2.1, mul_one]
    have hP2_sub : (C c0 * X1_poly j * F1 * F2).coeff (3 + (2 * b - 2 * j - 2) + (j - 1) - 1) =
        c0 * (-12) * (2 * (j : ℚ) - 3 / 2 - (∑ m ∈ Finset.Icc (2 * j + 1) (2 * b - 2), (m : ℚ)) +
          ∑ s ∈ Finset.range (j - 1), (s : ℚ)) := by
      by_cases hj1 : j = 1
      · subst hj1
        have hF2_one : F2 = 1 := by simp [F2]
        rw [Nat.sub_self, hF2_one, mul_one, add_zero, hP1_sub]
        simp
      · rw [coeff_mul_sub_one hP1_hi hd2.1 (by omega) (by omega), hP1_top, hP1_sub, hd2.2.1,
          hd2.2.2 (by omega)]
        ring
    -- Product P3 = P2 * F3 = Jpoly j
    have hP3_hi := coeff_eq_zero_of_mul_bound hP2_hi hF3_hi
    have hdeg_eq : 3 + (2 * b - 2 * j - 2) + (j - 1) + j = 2 * b := by omega
    have hcoef_eq : c0 * (-12) * (2 : ℚ) ^ j =
        3 * (2 : ℚ) ^ b *
          ((-1 : ℚ) ^ j * (2 : ℚ) ^ (b - j - 1) * ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ))) := by
      dsimp only [c0]
      rw [pow_succ (-1 : ℚ) j]
      have hpow : (4 : ℚ) ^ (b - j - 1) * (2 : ℚ) ^ j * 2 = (2 : ℚ) ^ b * (2 : ℚ) ^ (b - j - 1) := by
        rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_succ, ← pow_add]
        congr 1; omega
      calc
        (-1 : ℚ) ^ j * -1 * (4 : ℚ) ^ (b - j - 1) *
            ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) / 2 * -12 * (2 : ℚ) ^ j
            = 3 * ((4 : ℚ) ^ (b - j - 1) * (2 : ℚ) ^ j * 2) *
              ((-1 : ℚ) ^ j * ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ))) := by ring
        _ = 3 * ((2 : ℚ) ^ b * (2 : ℚ) ^ (b - j - 1)) *
              ((-1 : ℚ) ^ j * ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ))) := by rw [hpow]
        _ = _ := by ring
    refine ⟨?_, ?_, ?_⟩
    · intro k hk; exact hP3_hi k (by omega)
    · change (C c0 * X1_poly j * F1 * F2 * F3).coeff (2 * b) = _
      have htop := coeff_mul_top hP2_hi hF3_hi
      rw [hdeg_eq] at htop
      rw [htop, hP2_top, hF3_top, hcoef_eq]
    · change (C c0 * X1_poly j * F1 * F2 * F3).coeff (2 * b - 1) = _
      have hsub := coeff_mul_sub_one hP2_hi hF3_hi (by omega) hj.1
      rw [hdeg_eq] at hsub
      rw [hsub, hP2_top, hP2_sub, hF3_top, hF3_sub]
      have hpj : (2 : ℚ) ^ j = 2 * (2 : ℚ) ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
        ring
      have hsub_eq :
          c0 * (-12) * ((2 : ℚ) ^ (j - 1) * -∑ m ∈ Finset.Icc 2 (j + 1), (m : ℚ)) +
            c0 * (-12) * (2 * (j : ℚ) - 3 / 2 - ∑ m ∈ Finset.Icc (2 * j + 1) (2 * b - 2), (m : ℚ) +
              ∑ s ∈ Finset.range (j - 1), (s : ℚ)) * (2 : ℚ) ^ j =
          (c0 * (-12) * (2 : ℚ) ^ j) *
            (2 * (j : ℚ) - 3 / 2 - ∑ m ∈ Finset.Icc (2 * j + 1) (2 * b - 2), (m : ℚ) +
              ∑ s ∈ Finset.range (j - 1), (s : ℚ) -
              (1 / 2 : ℚ) * ∑ m ∈ Finset.Icc 2 (j + 1), (m : ℚ)) := by
        rw [hpj]; ring
      rw [hsub_eq, hcoef_eq]
  have hP_eq : P_poly b = Lpoly + ∑ j ∈ Finset.Icc 1 (b - 1), Jpoly j := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [hP_eq, Polynomial.coeff_add, Polynomial.finsetSum_coeff, hL_top.1 k hk, zero_add]
    exact Finset.sum_eq_zero fun j hj => (hJ_top j hj).1 k hk
  · rw [hP_eq, Polynomial.coeff_add, Polynomial.finsetSum_coeff, hL_top.2.1,
      Finset.sum_congr rfl fun j hj => (hJ_top j hj).2.1, ← Finset.mul_sum]
    have h2b : (2 : ℚ) ^ (2 * b - 1) = (2 : ℚ) ^ b * (2 : ℚ) ^ (b - 1) := by
      rw [← pow_add, show b + (b - 1) = 2 * b - 1 by omega]
    rw [h2b]
    unfold leadBracket; push_cast; ring
  · rw [hP_eq, Polynomial.coeff_add, Polynomial.finsetSum_coeff, hL_top.2.2,
      Finset.sum_congr rfl fun j hj => (hJ_top j hj).2.2, corrBracket_cast b hb, hD.2.2]
    have h2b : (2 : ℚ) ^ (2 * b - 1) = (2 : ℚ) ^ b * (2 : ℚ) ^ (b - 1) := by
      rw [← pow_add, show b + (b - 1) = 2 * b - 1 by omega]
    rw [h2b]
    unfold doubleCorr leadBracket
    push_cast
    set S1 : ℚ := ∑ s ∈ Finset.range (b + 1), (s : ℚ)
    set S2 : ℚ := ∑ m ∈ Finset.Icc 2 (b + 1), (m : ℚ)
    have hlead_match :
        3 * ((2 : ℚ) ^ b * (2 : ℚ) ^ (b - 1)) * (1 - ∑ m ∈ Finset.Icc 1 (2 * b - 2), (m : ℚ)) =
        3 * (2 : ℚ) ^ b *
          ((2 : ℚ) ^ (b - 1) * (2 - 2 * (∑ m ∈ Finset.Icc 1 (2 * b - 2), (m : ℚ)) - 2 * S1 + S2) / 2) +
        3 * (2 : ℚ) ^ (b - 1) * ((2 : ℚ) ^ b * (S1 - 1 / 2 * S2)) := by ring
    have hsum_match :
        ∑ j ∈ Finset.Icc 1 (b - 1),
            3 * (2 : ℚ) ^ b *
              ((-1 : ℚ) ^ j * (2 : ℚ) ^ (b - j - 1) * ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ))) *
              (2 * (j : ℚ) - 3 / 2 - (∑ m ∈ Finset.Icc (2 * j + 1) (2 * b - 2), (m : ℚ)) +
                (∑ s ∈ Finset.range (j - 1), (s : ℚ)) -
                (1 / 2 : ℚ) * ∑ m ∈ Finset.Icc 2 (j + 1), (m : ℚ)) =
        3 * (2 : ℚ) ^ b *
          ((∑ j ∈ Finset.Icc 1 (b - 1),
              (-1 : ℚ) ^ j * (2 : ℚ) ^ (b - j - 1) * ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) *
                (4 * (j : ℚ) - 3 - 2 * (∑ m ∈ Finset.Icc (2 * j + 1) (2 * b - 2), (m : ℚ)) +
                  2 * (∑ s ∈ Finset.range (j - 1), (s : ℚ)) - 2 * S1 -
                  (∑ m ∈ Finset.Icc 2 (j + 1), (m : ℚ)) + S2)) / 2) +
        3 * (∑ j ∈ Finset.Icc 1 (b - 1),
              (-1 : ℚ) ^ j * (2 : ℚ) ^ (b - j - 1) * ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ))) *
          ((2 : ℚ) ^ b * (S1 - 1 / 2 * S2)) := by
      have hA :
          3 * (2 : ℚ) ^ b *
            ((∑ j ∈ Finset.Icc 1 (b - 1),
                (-1 : ℚ) ^ j * (2 : ℚ) ^ (b - j - 1) * ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) *
                  (4 * (j : ℚ) - 3 - 2 * (∑ m ∈ Finset.Icc (2 * j + 1) (2 * b - 2), (m : ℚ)) +
                    2 * (∑ s ∈ Finset.range (j - 1), (s : ℚ)) - 2 * S1 -
                    (∑ m ∈ Finset.Icc 2 (j + 1), (m : ℚ)) + S2)) / 2) =
          ∑ j ∈ Finset.Icc 1 (b - 1),
            3 * (2 : ℚ) ^ b *
              ((-1 : ℚ) ^ j * (2 : ℚ) ^ (b - j - 1) * ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ)) *
                (4 * (j : ℚ) - 3 - 2 * (∑ m ∈ Finset.Icc (2 * j + 1) (2 * b - 2), (m : ℚ)) +
                  2 * (∑ s ∈ Finset.range (j - 1), (s : ℚ)) - 2 * S1 -
                  (∑ m ∈ Finset.Icc 2 (j + 1), (m : ℚ)) + S2) / 2) := by
        rw [Finset.sum_div, Finset.mul_sum]
      have hB :
          3 * (∑ j ∈ Finset.Icc 1 (b - 1),
                (-1 : ℚ) ^ j * (2 : ℚ) ^ (b - j - 1) * ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ))) *
            ((2 : ℚ) ^ b * (S1 - 1 / 2 * S2)) =
          ∑ j ∈ Finset.Icc 1 (b - 1),
            3 * ((-1 : ℚ) ^ j * (2 : ℚ) ^ (b - j - 1) * ((catalan j : ℚ) + 2 * (catalan (j - 1) : ℚ))) *
              ((2 : ℚ) ^ b * (S1 - 1 / 2 * S2)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hA, hB, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlead_match, hsum_match]
    ring

/-- Integer slope `p_b` of the affine polynomial part of `R_b(a)`. -/
def slope (b : ℕ) : ℤ :=
  (3 * (b : ℤ) - 1) * 3 * leadBracket b

/-- Integer constant term `q_b` of the affine polynomial part of `R_b(a)`. -/
def intercept (b : ℕ) : ℤ :=
  (3 * (b : ℤ) - 1) * (3 * corrBracket b - (3 * (b : ℤ) + 1) * leadBracket b) -
    (∑ k ∈ Finset.Icc 1 b, (4 : ℤ) ^ k * alpha b k) -
    (∑ k ∈ Finset.Icc 1 (b / 2), (4 : ℤ) ^ k * beta b k)

/-! ### Difference polynomial `H_diff b = 0` via `2b + 1` distinct roots -/

noncomputable section DiffPoly

/-- Denominator-cleared difference polynomial `H_diff b`:
`(3X - 1)(3b - 1)(X - b) P_b(X) - 3 D_b(X) (p_b X + q_b)
  - 3 ∑_{k=1}^b α_k(b) F_tilde(b, k) - 3 ∑_{k=1}^{⌊b/2⌋} β_k(b) G_tilde(b, k)`. -/
def H_diff (b : ℕ) : Polynomial ℚ :=
  (C 3 * X - 1) * C (3 * (b : ℚ) - 1) * (X - C (b : ℚ)) * P_poly b -
    C 3 * D_poly b * (C (slope b : ℚ) * X + C (intercept b : ℚ)) -
    C 3 * (∑ k ∈ Finset.Icc 1 b, C (alpha b k : ℚ) * F_tilde b k) -
    C 3 * (∑ k ∈ Finset.Icc 1 (b / 2), C (beta b k : ℚ) * G_tilde b k)

private lemma H_diff_natDegree_le (b : ℕ) (hb : 2 ≤ b) : (H_diff b).natDegree ≤ 2 * b := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  have hP := P_poly_top_coeffs b hb
  have hD := D_poly_top_coeffs b hb
  set Q2 : Polynomial ℚ := (C 3 * X - 1) * C (3 * (b : ℚ) - 1) * (X - C (b : ℚ))
  have hQ2_eq : Q2 =
      C (3 * (3 * (b : ℚ) - 1)) * X ^ 2 -
        C ((3 * (b : ℚ) - 1) * (3 * (b : ℚ) + 1)) * X +
        C ((3 * (b : ℚ) - 1) * (b : ℚ)) := by
    dsimp only [Q2]
    apply Polynomial.funext; intro x
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    ring
  have hQ2_hi : ∀ k, 2 < k → Q2.coeff k = 0 := by
    intro k hk
    rw [hQ2_eq, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    ring
  have hQ2_2 : Q2.coeff 2 = 3 * (3 * (b : ℚ) - 1) := by
    rw [hQ2_eq, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hQ2_1 : Q2.coeff 1 = -((3 * (b : ℚ) - 1) * (3 * (b : ℚ) + 1)) := by
    rw [hQ2_eq, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hAff_hi : ∀ k, 1 < k → (C (slope b : ℚ) * X + C (intercept b : ℚ)).coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    ring
  have hAff_1 : (C (slope b : ℚ) * X + C (intercept b : ℚ)).coeff 1 = (slope b : ℚ) := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hAff_0 : (C (slope b : ℚ) * X + C (intercept b : ℚ)).coeff 0 = (intercept b : ℚ) := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hD3_hi : ∀ k, 2 * b + 1 < k → (C 3 * D_poly b).coeff k = 0 := by
    intro k hk; rw [Polynomial.coeff_C_mul, hD.1 k hk, mul_zero]
  have hF_hi : ∀ n, 2 * b + 1 < n →
      (C 3 * ∑ k ∈ Finset.Icc 1 b, C (alpha b k : ℚ) * F_tilde b k).coeff n = 0 := by
    intro n hn
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_zero, mul_zero]
    intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [Polynomial.coeff_C_mul, (F_tilde_top_coeffs b k hk.1 hk.2).1 n hn, mul_zero]
  have hG_hi : ∀ n, 2 * b + 1 < n →
      (C 3 * ∑ k ∈ Finset.Icc 1 (b / 2), C (beta b k : ℚ) * G_tilde b k).coeff n = 0 := by
    intro n hn
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_zero, mul_zero]
    intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [Polynomial.coeff_C_mul, (G_tilde_top_coeffs b k hk.2).1 n hn, mul_zero]
  intro N hN
  unfold H_diff
  simp only [Polynomial.coeff_sub]
  change (Q2 * P_poly b).coeff N -
      (C 3 * D_poly b * (C (slope b : ℚ) * X + C (intercept b : ℚ))).coeff N -
      (C 3 * ∑ k ∈ Finset.Icc 1 b, C (alpha b k : ℚ) * F_tilde b k).coeff N -
      (C 3 * ∑ k ∈ Finset.Icc 1 (b / 2), C (beta b k : ℚ) * G_tilde b k).coeff N = 0
  by_cases hgt : 2 * b + 2 < N
  · rw [coeff_eq_zero_of_mul_bound hQ2_hi hP.1 N (by omega),
      coeff_eq_zero_of_mul_bound hD3_hi hAff_hi N (by omega),
      hF_hi N (by omega), hG_hi N (by omega)]
    ring
  · by_cases heq2 : N = 2 * b + 2
    · subst heq2
      rw [show 2 * b + 2 = 2 + 2 * b by omega, coeff_mul_top hQ2_hi hP.1,
        show 2 + 2 * b = (2 * b + 1) + 1 by omega, coeff_mul_top hD3_hi hAff_hi,
        hF_hi (2 * b + 1 + 1) (by omega), hG_hi (2 * b + 1 + 1) (by omega),
        hQ2_2, hP.2.1, Polynomial.coeff_C_mul, hD.2.1, hAff_1]
      unfold slope; push_cast; ring
    · have heq1 : N = 2 * b + 1 := by omega
      subst heq1
      have hQ_sub := coeff_mul_sub_one hQ2_hi hP.1 (by omega) (by omega)
      rw [show 2 + 2 * b - 1 = 2 * b + 1 by omega, show 2 - 1 = 1 by rfl] at hQ_sub
      have hD_sub := coeff_mul_sub_one hD3_hi hAff_hi (by omega) le_rfl
      rw [show 2 * b + 1 + 1 - 1 = 2 * b + 1 by omega, Nat.sub_self,
        show 2 * b + 1 - 1 = 2 * b by omega] at hD_sub
      rw [hQ_sub, hD_sub, hQ2_2, hQ2_1, hP.2.1, hP.2.2, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, hD.2.1, hAff_1, hAff_0]
      have hF_val : (C 3 * ∑ k ∈ Finset.Icc 1 b, C (alpha b k : ℚ) * F_tilde b k).coeff (2 * b + 1) =
          3 * (2 : ℚ) ^ b * ∑ k ∈ Finset.Icc 1 b, (4 : ℚ) ^ k * (alpha b k : ℚ) := by
        rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        rw [Polynomial.coeff_C_mul, (F_tilde_top_coeffs b k hk.1 hk.2).2]; ring
      have hG_val : (C 3 * ∑ k ∈ Finset.Icc 1 (b / 2), C (beta b k : ℚ) * G_tilde b k).coeff (2 * b + 1) =
          3 * (2 : ℚ) ^ b * ∑ k ∈ Finset.Icc 1 (b / 2), (4 : ℚ) ^ k * (beta b k : ℚ) := by
        rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        rw [Polynomial.coeff_C_mul, (G_tilde_top_coeffs b k hk.2).2]; ring
      rw [hF_val, hG_val]
      unfold slope intercept; push_cast; ring

/-- The `2b + 1` distinct rational roots of `D_poly b`. -/
def rootsDb (b : ℕ) : Finset ℚ :=
  {0} ∪
    (Finset.Icc 1 ((b + 1) / 2)).image (fun r : ℕ => (r : ℚ)) ∪
    (Finset.Icc 1 b).image (fun s : ℕ => -(s : ℚ)) ∪
    (Finset.Icc 1 (b / 2)).image (fun t : ℕ => (t : ℚ) + 1 / 2)

private lemma rootsDb_card (b : ℕ) : (rootsDb b).card = 2 * b + 1 := by
  set S0 : Finset ℚ := {0}
  set S1 : Finset ℚ := (Finset.Icc 1 ((b + 1) / 2)).image (fun r : ℕ => (r : ℚ))
  set S2 : Finset ℚ := (Finset.Icc 1 b).image (fun s : ℕ => -(s : ℚ))
  set S3 : Finset ℚ := (Finset.Icc 1 (b / 2)).image (fun t : ℕ => (t : ℚ) + 1 / 2)
  have hnot_half_int : ∀ (t : ℕ) (z : ℤ), (t : ℚ) + 1 / 2 ≠ (z : ℚ) := by
    intro t z h
    have h2 : (2 * (t : ℤ) + 1 : ℚ) = (2 * z : ℚ) := by push_cast; linarith
    have h2z : 2 * (t : ℤ) + 1 = 2 * z := by exact_mod_cast h2
    omega
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    simp only [S0, S1, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc] at hx0 hx1
    rcases hx1 with ⟨r, hr, rfl⟩
    have : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr.1
    linarith
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro x hx hx2
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_Icc] at hx hx2
    rcases hx2 with ⟨s, hs, rfl⟩
    have hsq : (1 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs.1
    rcases hx with h0 | ⟨r, _, hr⟩
    · linarith
    · have hrq : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
      linarith
  have hd0123 : Disjoint (S0 ∪ S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro x hx hx3
    simp only [S0, S1, S2, S3, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_Icc] at hx hx3
    rcases hx3 with ⟨t, _, rfl⟩
    rcases hx with (h0 | ⟨r, _, hr⟩) | ⟨s, _, hs⟩
    · exact hnot_half_int t 0 (by simpa using h0)
    · exact hnot_half_int t (r : ℤ) (by simpa using hr.symm)
    · exact hnot_half_int t (-(s : ℤ)) (by push_cast; linarith)
  have hc0 : S0.card = 1 := Finset.card_singleton 0
  have hc1 : S1.card = (b + 1) / 2 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
  have hc2 : S2.card = b := by
    have hinj : Function.Injective (fun s : ℕ => -(s : ℚ)) := fun a1 a2 h => by
      have : (a1 : ℚ) = (a2 : ℚ) := by linarith
      exact_mod_cast this
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]; omega
  have hc3 : S3.card = b / 2 := by
    have hinj : Function.Injective (fun t : ℕ => (t : ℚ) + 1 / 2) := fun a1 a2 h => by
      have : (a1 : ℚ) = (a2 : ℚ) := by linarith
      exact_mod_cast this
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]; omega
  change (S0 ∪ S1 ∪ S2 ∪ S3).card = 2 * b + 1
  rw [Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
    Finset.card_union_of_disjoint hd01, hc0, hc1, hc2, hc3]
  omega

private lemma D_poly_eval_eq_zero_on_rootsDb (b : ℕ) :
    ∀ x ∈ rootsDb b, (D_poly b).eval x = 0 := by
  intro x hx
  simp only [rootsDb, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_Icc] at hx
  simp only [D_poly, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  rcases hx with ((rfl | ⟨r, hr, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨t, ht, rfl⟩
  · have h0 : ∏ s ∈ Finset.range (b + 1), ((0 : ℚ) + (s : ℚ)) = 0 :=
      Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (by omega)) (by simp)
    rw [h0, zero_mul]
  · have h0 : ∏ m ∈ Finset.Icc 2 (b + 1), (2 * (r : ℚ) - (m : ℚ)) = 0 :=
      Finset.prod_eq_zero (i := 2 * r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by push_cast; ring)
    rw [h0, mul_zero]
  · have h0 : ∏ v ∈ Finset.range (b + 1), (-(s : ℚ) + (v : ℚ)) = 0 :=
      Finset.prod_eq_zero (i := s) (Finset.mem_range.mpr (by omega)) (by ring)
    rw [h0, zero_mul]
  · have h0 : ∏ m ∈ Finset.Icc 2 (b + 1), (2 * ((t : ℚ) + 1 / 2) - (m : ℚ)) = 0 :=
      Finset.prod_eq_zero (i := 2 * t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (by push_cast; ring)
    rw [h0, mul_zero]

private lemma H_diff_eq_zero (b : ℕ) (hb : 2 ≤ b) : H_diff b = 0 := by
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (H_diff b) (rootsDb b)
  · intro x hx
    have hDx : (D_poly b).eval x = 0 := D_poly_eval_eq_zero_on_rootsDb b x hx
    simp only [H_diff, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_finsetSum,
      hDx, mul_zero, zero_mul, sub_zero]
    simp only [rootsDb, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_Icc] at hx
    rcases hx with ((rfl | ⟨r, hr, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨t, ht, rfl⟩
    · rw [P_poly_eval_zero b hb, mul_zero]
      rw [Finset.sum_eq_zero fun k _ => by rw [F_tilde_eval_zero, mul_zero],
        Finset.sum_eq_zero fun k _ => by rw [G_tilde_eval_zero, mul_zero]]
      ring
    · rw [P_poly_eval_pos_int b r hb hr.1 (by omega), mul_zero]
      rw [Finset.sum_eq_zero fun k _ => by rw [F_tilde_eval_pos_int b k r hr.1 (by omega), mul_zero],
        Finset.sum_eq_zero fun k _ => by rw [G_tilde_eval_pos_int b k r hr.1 (by omega), mul_zero]]
      ring
    · rw [P_poly_eval_neg_int b s hb hs.1 hs.2]
      have hG0 : ∑ k ∈ Finset.Icc 1 (b / 2), (beta b k : ℚ) * (G_tilde b k).eval (-(s : ℚ)) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [G_tilde_eval_neg_int b k s hs.2, mul_zero]
      rw [hG0, mul_zero, sub_zero]
      have hsplit : Finset.Icc 1 b = Finset.Icc 1 (s - 1) ∪ Finset.Icc s b := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (s - 1)) (Finset.Icc s b) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hlow : ∑ k ∈ Finset.Icc 1 (s - 1), (alpha b k : ℚ) * (F_tilde b k).eval (-(s : ℚ)) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          simp only [Finset.mem_Icc] at hk
          rw [F_tilde_eval_neg_int_of_lt b k s (by omega) hs.2, mul_zero]
      have hhigh : ∑ k ∈ Finset.Icc s b, (alpha b k : ℚ) * (F_tilde b k).eval (-(s : ℚ)) =
          (d_res b s : ℚ) * (F_tilde b s).eval (-(s : ℚ)) := by
        have hterm : ∀ k ∈ Finset.Icc s b,
            (alpha b k : ℚ) * (F_tilde b k).eval (-(s : ℚ)) =
            ((alpha b k * u_seq (k - s) : ℤ) : ℚ) * (F_tilde b s).eval (-(s : ℚ)) := by
          intro k hk
          simp only [Finset.mem_Icc] at hk
          have hrat := F_tilde_ratio_neg_int b s (k - s) (by omega)
          rw [Nat.add_sub_cancel' hk.1] at hrat
          rw [hrat]; push_cast; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
        congr 1
        have hsum_int := invertResidues_sum (d_res b) b s hs.2
        exact_mod_cast hsum_int
      rw [hlow, zero_add, hhigh]; ring
    · rw [P_poly_eval_half_int b t ht.1 (by omega)]
      rw [Finset.sum_eq_zero fun k _ => by rw [F_tilde_eval_half_int b k t ht.1 (by omega), mul_zero],
        mul_zero, sub_zero]
      have hsplit : Finset.Icc 1 (b / 2) = Finset.Icc 1 (t - 1) ∪ Finset.Icc t (b / 2) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (t - 1)) (Finset.Icc t (b / 2)) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hlow : ∑ k ∈ Finset.Icc 1 (t - 1),
          (beta b k : ℚ) * (G_tilde b k).eval ((t : ℚ) + 1 / 2) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          simp only [Finset.mem_Icc] at hk
          rw [G_tilde_eval_half_int_of_lt b k t (by omega) (by omega), mul_zero]
      have hhigh : ∑ k ∈ Finset.Icc t (b / 2),
          (beta b k : ℚ) * (G_tilde b k).eval ((t : ℚ) + 1 / 2) =
          (e_res b t : ℚ) * (G_tilde b t).eval ((t : ℚ) + 1 / 2) := by
        have hterm : ∀ k ∈ Finset.Icc t (b / 2),
            (beta b k : ℚ) * (G_tilde b k).eval ((t : ℚ) + 1 / 2) =
            ((beta b k * u_seq (k - t) : ℤ) : ℚ) * (G_tilde b t).eval ((t : ℚ) + 1 / 2) := by
          intro k hk
          simp only [Finset.mem_Icc] at hk
          have hrat := G_tilde_ratio_half_int b t (k - t) (by omega)
          rw [Nat.add_sub_cancel' hk.1] at hrat
          rw [hrat]; push_cast; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
        congr 1
        have hsum_int := invertResidues_sum (e_res b) (b / 2) t ht.2
        exact_mod_cast hsum_int
      rw [hlow, zero_add, hhigh]; ring
  · rw [rootsDb_card]
    have hdeg := H_diff_natDegree_le b hb
    omega

end DiffPoly

/-! ### Integral Catalan Expansion and Theorem 1 (Conjecture 6.1) -/

/-- Explicit integer Catalan-shift expansion `K_int a b` for `2 ≤ b < a`. -/
def K_int (a b : ℕ) : ℤ :=
  (-1 : ℤ) ^ (a - 1) *
    ((slope b * (a : ℤ) + intercept b) * (catalan (a - 1) : ℤ) +
      (∑ k ∈ Finset.Icc 1 b, alpha b k * (catalan (a + k - 1) : ℤ)) +
      (∑ k ∈ Finset.Icc 1 (b / 2), (16 : ℤ) ^ k * beta b k * (catalan (a - k - 1) : ℤ)))

/-- **Integral Catalan Expansion (Section 5 of `DYADIC-KERNEL.md`)**:
For all `2 ≤ b < a`, `K(a, b) = 2^{2a + 2b - 2} H_∞(a, b)` equals the explicit integer
Catalan-shift linear combination `K_int a b`. -/
theorem K_integral_expansion (a b : ℕ) (hb : 2 ≤ b) (hab : b < a) :
    K a b = (K_int a b : ℚ) := by
  rw [K_eq_catalan_mul_R a b hb hab]
  have hH0 := congrArg (Polynomial.eval (a : ℚ)) (H_diff_eq_zero b hb)
  simp only [H_diff, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_finsetSum,
    Polynomial.eval_zero] at hH0
  have hDne : (D_poly b).eval (a : ℚ) ≠ 0 := D_poly_eval_nat_ne_zero a b hab
  have hR_eq : R_func b a =
      ((slope b : ℚ) * (a : ℚ) + (intercept b : ℚ)) +
        (∑ k ∈ Finset.Icc 1 b, (alpha b k : ℚ) * F_basis k a) +
        (∑ k ∈ Finset.Icc 1 (b / 2), (beta b k : ℚ) * G_basis k a) := by
    unfold R_func
    rw [div_eq_iff (mul_ne_zero (by norm_num : (3 : ℚ) ≠ 0) hDne)]
    have hF_sum : ∑ k ∈ Finset.Icc 1 b, (alpha b k : ℚ) * (F_tilde b k).eval (a : ℚ) =
        (D_poly b).eval (a : ℚ) * ∑ k ∈ Finset.Icc 1 b, (alpha b k : ℚ) * F_basis k a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have hden : ∏ i ∈ Finset.Icc 1 k, ((a : ℚ) + (i : ℚ)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        simp only [Finset.mem_Icc] at hi
        have ha0 : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
        have hi1 : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi.1
        linarith
      rw [F_tilde_eval_eq b k hk.2 (a : ℚ) hden]; ring
    have hG_sum : ∑ k ∈ Finset.Icc 1 (b / 2), (beta b k : ℚ) * (G_tilde b k).eval (a : ℚ) =
        (D_poly b).eval (a : ℚ) * ∑ k ∈ Finset.Icc 1 (b / 2), (beta b k : ℚ) * G_basis k a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have hden : ∏ i ∈ Finset.Icc 1 k, (2 * (a : ℚ) - 2 * (i : ℚ) - 1) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        simp only [Finset.mem_Icc] at hi
        have hlt : ((i + 1 : ℕ) : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : i + 1 ≤ a)
        push_cast at hlt ⊢; linarith
      rw [G_tilde_eval_eq b k hk.2 (a : ℚ) hden]; ring
    rw [hF_sum, hG_sum] at hH0
    linarith
  rw [hR_eq]
  have hmulF : (catalan (a - 1) : ℚ) * ∑ k ∈ Finset.Icc 1 b, (alpha b k : ℚ) * F_basis k a =
      ∑ k ∈ Finset.Icc 1 b, (alpha b k : ℚ) * (catalan (a + k - 1) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← catalan_mul_F_basis a k (by omega)]; ring
  have hmulG : (catalan (a - 1) : ℚ) * ∑ k ∈ Finset.Icc 1 (b / 2), (beta b k : ℚ) * G_basis k a =
      ∑ k ∈ Finset.Icc 1 (b / 2), (16 : ℚ) ^ k * (beta b k : ℚ) * (catalan (a - k - 1) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    calc
      (catalan (a - 1) : ℚ) * ((beta b k : ℚ) * G_basis k a)
          = (beta b k : ℚ) * ((catalan (a - 1) : ℚ) * G_basis k a) := by ring
      _ = (beta b k : ℚ) * ((16 : ℚ) ^ k * (catalan (a - k - 1) : ℚ)) := by
            rw [catalan_mul_G_basis a k (by omega)]
      _ = (16 : ℚ) ^ k * (beta b k : ℚ) * (catalan (a - k - 1) : ℚ) := by ring
  unfold K_int
  push_cast
  calc
    (-1 : ℚ) ^ (a - 1) * (catalan (a - 1) : ℚ) *
        (((slope b : ℚ) * (a : ℚ) + (intercept b : ℚ)) +
          (∑ k ∈ Finset.Icc 1 b, (alpha b k : ℚ) * F_basis k a) +
          (∑ k ∈ Finset.Icc 1 (b / 2), (beta b k : ℚ) * G_basis k a))
        = (-1 : ℚ) ^ (a - 1) *
          (((slope b : ℚ) * (a : ℚ) + (intercept b : ℚ)) * (catalan (a - 1) : ℚ) +
            (catalan (a - 1) : ℚ) * (∑ k ∈ Finset.Icc 1 b, (alpha b k : ℚ) * F_basis k a) +
            (catalan (a - 1) : ℚ) * (∑ k ∈ Finset.Icc 1 (b / 2), (beta b k : ℚ) * G_basis k a)) := by
          ring
    _ = _ := by rw [hmulF, hmulG]

/-- **Theorem 1 (Akyazi-Zavadski–Berestycki–Chhita Conjecture 6.1, `arXiv:2611.26570v1`)**:
For all integers `1 ≤ c₂ < c₁`, the half-plane inverse-Kasteleyn kernel satisfies
`2^{2c₁ + 2c₂ - 2} H_∞(c₁, c₂) ∈ ℤ`. -/
theorem conjecture_6_1 (c₁ c₂ : ℕ) (hc₂ : 1 ≤ c₂) (hlt : c₂ < c₁) :
    ∃ m : ℤ, (2 : ℚ) ^ (2 * c₁ + 2 * c₂ - 2) * H_inf c₁ c₂ = (m : ℚ) := by
  by_cases hb1 : c₂ = 1
  · subst hb1
    refine ⟨(-1 : ℤ) ^ (c₁ - 1) * (catalan (c₁ - 1) : ℤ) * (2 * (3 * (c₁ : ℤ) - 1)), ?_⟩
    have h := K_col_one c₁ (by omega)
    unfold K at h
    rw [h]; push_cast; ring
  · refine ⟨K_int c₁ c₂, ?_⟩
    exact K_integral_expansion c₁ c₂ (by omega) hlt

/-! ### Sharpness at `(20, 12)` (conceptual parity proof + exact value `146600678376026875`) -/

/-- Conceptual proof (Section 5 of `DYADIC-KERNEL.md`) that `K_int 20 12` is odd:
`C_19` is even, every backward shift is divisible by `16`, and among forward shifts
`C_20, ..., C_31` only `C_31` is odd, with coefficient `α_12(12) = d_12(12) = 1`. -/
theorem K_20_12_odd : Odd (K_int 20 12) := by
  unfold K_int
  have hsign : (-1 : ℤ) ^ (20 - 1) = -1 := by norm_num
  rw [hsign, neg_one_mul, odd_neg]
  have h19_even : Even (catalan 19 : ℤ) := by
    rw [Int.even_natCast]
    rw [← Nat.not_odd_iff_even, odd_catalan_iff]
    rintro ⟨d, hd⟩
    have hlt : d ≤ 5 := by
      by_contra h
      have hge : 2 ^ 6 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    interval_cases d <;> omega
  have hterm1 : Even ((slope 12 * (20 : ℤ) + intercept 12) * (catalan (20 - 1) : ℤ)) :=
    h19_even.mul_left _
  have hterm3 : Even (∑ k ∈ Finset.Icc 1 (12 / 2), (16 : ℤ) ^ k * beta 12 k * (catalan (20 - k - 1) : ℤ)) := by
    have hdvd : (2 : ℤ) ∣ ∑ k ∈ Finset.Icc 1 (12 / 2),
        (16 : ℤ) ^ k * beta 12 k * (catalan (20 - k - 1) : ℤ) := by
      refine Finset.dvd_sum fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      have hp : (16 : ℤ) ^ k = 2 * (8 * (16 : ℤ) ^ (k - 1)) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      rw [hp]; exact dvd_mul_right 2 _
    exact even_iff_two_dvd.mpr hdvd
  have hsplit : Finset.Icc 1 12 = insert 12 (Finset.Icc 1 11) := by decide
  have hnot12 : (12 : ℕ) ∉ Finset.Icc 1 11 := by decide
  rw [hsplit, Finset.sum_insert hnot12]
  have halpha12 : alpha 12 12 = 1 := by
    unfold alpha
    rw [invertResidues_top]
    dsimp only [d_res]
    have hev : Even (12 : ℕ) := ⟨6, rfl⟩
    rw [ite_eq_left (by rfl), ite_eq_left hev]
  have hcat31_odd : Odd (catalan 31 : ℤ) := by
    rw [Int.odd_natCast, odd_catalan_iff]
    exact ⟨5, by norm_num⟩
  have hlow_even : Even (∑ k ∈ Finset.Icc 1 11, alpha 12 k * (catalan (20 + k - 1) : ℤ)) := by
    have hdvd : (2 : ℤ) ∣ ∑ k ∈ Finset.Icc 1 11, alpha 12 k * (catalan (20 + k - 1) : ℤ) := by
      refine Finset.dvd_sum fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      apply dvd_mul_of_dvd_right
      rw [← even_iff_two_dvd, Int.even_natCast, ← Nat.not_odd_iff_even, odd_catalan_iff]
      rintro ⟨d, hd⟩
      have hlt : d ≤ 5 := by
        by_contra h
        have hge : 2 ^ 6 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      interval_cases d <;> omega
    exact even_iff_two_dvd.mpr hdvd
  rw [halpha12, one_mul]
  have hodd_sum : Odd ((catalan (20 + 12 - 1) : ℤ) +
      ∑ k ∈ Finset.Icc 1 11, alpha 12 k * (catalan (20 + k - 1) : ℤ)) :=
    hcat31_odd.add_even hlow_even
  exact (hterm1.add_odd hodd_sum).add_even hterm3

private lemma catalan_step_eq (n c c' : ℕ) (h : catalan n = c)
    (heq : (n + 2) * c' = 2 * (2 * n + 1) * c) : catalan (n + 1) = c' := by
  have hr := catalan_succ_ratio n
  rw [h] at hr
  have hq : ((n + 2 : ℕ) : ℚ) * (catalan (n + 1) : ℚ) = ((n + 2 : ℕ) : ℚ) * (c' : ℚ) := by
    have heq_q : ((n + 2 : ℕ) : ℚ) * (c' : ℚ) = 2 * (2 * (n : ℚ) + 1) * (c : ℚ) := by
      exact_mod_cast heq
    linarith
  exact_mod_cast mul_left_cancel₀ (by positivity : ((n + 2 : ℕ) : ℚ) ≠ 0) hq

private lemma catalan_19_eq : catalan 19 = 1767263190 := by
  have hc1 := catalan_step_eq 0 1 1 catalan_zero (by norm_num)
  have hc2 := catalan_step_eq 1 1 2 hc1 (by norm_num)
  have hc3 := catalan_step_eq 2 2 5 hc2 (by norm_num)
  have hc4 := catalan_step_eq 3 5 14 hc3 (by norm_num)
  have hc5 := catalan_step_eq 4 14 42 hc4 (by norm_num)
  have hc6 := catalan_step_eq 5 42 132 hc5 (by norm_num)
  have hc7 := catalan_step_eq 6 132 429 hc6 (by norm_num)
  have hc8 := catalan_step_eq 7 429 1430 hc7 (by norm_num)
  have hc9 := catalan_step_eq 8 1430 4862 hc8 (by norm_num)
  have hc10 := catalan_step_eq 9 4862 16796 hc9 (by norm_num)
  have hc11 := catalan_step_eq 10 16796 58786 hc10 (by norm_num)
  have hc12 := catalan_step_eq 11 58786 208012 hc11 (by norm_num)
  have hc13 := catalan_step_eq 12 208012 742900 hc12 (by norm_num)
  have hc14 := catalan_step_eq 13 742900 2674440 hc13 (by norm_num)
  have hc15 := catalan_step_eq 14 2674440 9694845 hc14 (by norm_num)
  have hc16 := catalan_step_eq 15 9694845 35357670 hc15 (by norm_num)
  have hc17 := catalan_step_eq 16 35357670 129644790 hc16 (by norm_num)
  have hc18 := catalan_step_eq 17 129644790 477638700 hc17 (by norm_num)
  exact catalan_step_eq 18 477638700 1767263190 hc18 (by norm_num)

private lemma intProd_zero_of_neg_nonneg (lo hi : ℤ) (hlo : lo ≤ 0) (hhi : 0 ≤ hi) :
    intProd lo hi = 0 := by
  rw [intProd_eq_Icc]
  exact Finset.prod_eq_zero (i := (0 : ℤ)) (Finset.mem_Icc.mpr ⟨hlo, hhi⟩) (by simp)

/-- **Exact certified sharpness control**:
`2^{2·20 + 2·12 - 2} H_∞(20, 12) = 146600678376026875` (odd, matching `DYADIC-KERNEL.md`). -/
theorem K_20_12_eq :
    (2 : ℚ) ^ (2 * 20 + 2 * 12 - 2) * H_inf 20 12 = 146600678376026875 := by
  unfold H_inf
  rw [ite_eq_left (by omega : 12 < 20)]
  unfold H_inf_gt
  dsimp only
  simp only [Nat.cast_ofNat]
  have hlead0 : intProd ((20 : ℤ) - 2 * 12 + 2) (2 * 20 - 12 - 2) = 0 :=
    intProd_zero_of_neg_nonneg _ _ (by omega) (by omega)
  have hsplit : Finset.Icc 1 (12 - 1) = Finset.Icc 1 9 ∪ {10, 11} := by decide
  have hdisj : Disjoint (Finset.Icc 1 9) ({10, 11} : Finset ℕ) := by decide
  rw [hlead0, mul_zero, zero_add, hsplit, Finset.sum_union hdisj]
  have hlow0 :
      ∑ j ∈ Finset.Icc (1 : ℕ) 9,
        (-1 : ℚ) ^ (j + 1) * (catalan (20 - 1) : ℚ) * (j : ℚ) *
          ((2 * 20 - 12 - 2).factorial : ℚ) * ((20 + j - 2).factorial : ℚ) * ((2 * j).factorial : ℚ) /
          (4 * ((j + 1).factorial : ℚ) * ((2 * 20 - j - 2).factorial : ℚ) * (j.factorial : ℚ) *
            (2 * (j : ℚ) - 1)) *
          (X1 20 j / 4) * ((4 : ℚ) ^ (j - 1))⁻¹ *
          intProd ((20 : ℤ) - 2 * 12 + 2) ((20 : ℤ) - 2 * (j : ℤ) - 1) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    rw [intProd_zero_of_neg_nonneg _ _ (by omega) (by omega), mul_zero]
  rw [hlow0, zero_add, Finset.sum_pair (by decide : (10 : ℕ) ≠ 11)]
  simp only [Nat.cast_ofNat]
  have hip10 : intProd ((20 : ℤ) - 2 * 12 + 2) ((20 : ℤ) - 2 * 10 - 1) = 2 := by
    rw [show (20 : ℤ) - 2 * 12 + 2 = -2 by norm_num,
      show (20 : ℤ) - 2 * 10 - 1 = -1 by norm_num]
    unfold intProd
    rw [show (-1 - -2 + 1 : ℤ).toNat = 2 from rfl]
    norm_num [Finset.prod_range_succ]
  have hip11 : intProd ((20 : ℤ) - 2 * 12 + 2) ((20 : ℤ) - 2 * 11 - 1) = 1 := by
    rw [show (20 : ℤ) - 2 * 12 + 2 = -2 by norm_num,
      show (20 : ℤ) - 2 * 11 - 1 = -3 by norm_num]
    unfold intProd
    rw [show (-3 - -2 + 1 : ℤ).toNat = 0 from rfl]
    norm_num
  rw [hip10, hip11]
  have hc19 : catalan (20 - 1) = 1767263190 := catalan_19_eq
  rw [hc19]
  norm_num [X1, Nat.factorial]

/-- **Sharpness of Theorem 1**: the exponent `2c₁ + 2c₂ - 2` cannot be reduced at `(20, 12)`,
i.e., `2^{2·20 + 2·12 - 3} H_∞(20, 12) ∉ ℤ`. -/
theorem conjecture_6_1_sharp :
    ¬ ∃ m : ℤ, (2 : ℚ) ^ (2 * 20 + 2 * 12 - 3) * H_inf 20 12 = (m : ℚ) := by
  rintro ⟨m, hm⟩
  have h2 : (2 : ℚ) ^ (2 * 20 + 2 * 12 - 2) * H_inf 20 12 = 2 * (m : ℚ) := by
    calc
      (2 : ℚ) ^ (2 * 20 + 2 * 12 - 2) * H_inf 20 12
          = 2 * ((2 : ℚ) ^ (2 * 20 + 2 * 12 - 3) * H_inf 20 12) := by
            rw [show 2 * 20 + 2 * 12 - 2 = (2 * 20 + 2 * 12 - 3) + 1 by omega, pow_succ]; ring
      _ = 2 * (m : ℚ) := by rw [hm]
  rw [K_20_12_eq] at h2
  have h2z : (146600678376026875 : ℤ) = 2 * m := by exact_mod_cast h2
  omega

/-- Uniform sharpness statement: no constant `δ ≥ 1` reduces the exponent `2c₁ + 2c₂ - 2`
for all `1 ≤ c₂ < c₁`. -/
theorem conjecture_6_1_exponent_optimal :
    ¬ ∃ δ : ℕ, 1 ≤ δ ∧
      ∀ c₁ c₂ : ℕ, 1 ≤ c₂ → c₂ < c₁ →
        ∃ m : ℤ, (2 : ℚ) ^ (2 * c₁ + 2 * c₂ - 2 - δ) * H_inf c₁ c₂ = (m : ℚ) := by
  rintro ⟨δ, hδ, hall⟩
  obtain ⟨m, hm⟩ := hall 20 12 (by omega) (by omega)
  apply conjecture_6_1_sharp
  refine ⟨(2 : ℤ) ^ (δ - 1) * m, ?_⟩
  by_cases hle : δ ≤ 62
  · have hexp : 2 * 20 + 2 * 12 - 3 = (2 * 20 + 2 * 12 - 2 - δ) + (δ - 1) := by omega
    rw [hexp, pow_add]
    calc
      (2 : ℚ) ^ (2 * 20 + 2 * 12 - 2 - δ) * (2 : ℚ) ^ (δ - 1) * H_inf 20 12
          = (2 : ℚ) ^ (δ - 1) * ((2 : ℚ) ^ (2 * 20 + 2 * 12 - 2 - δ) * H_inf 20 12) := by ring
      _ = (2 : ℚ) ^ (δ - 1) * (m : ℚ) := by rw [hm]
      _ = ((2 : ℤ) ^ (δ - 1) * m : ℤ) := by push_cast; ring
  · have hzero : 2 * 20 + 2 * 12 - 2 - δ = 0 := by omega
    rw [hzero, pow_zero, one_mul] at hm
    have h62 : (2 : ℚ) ^ 62 * (m : ℚ) = 146600678376026875 := by
      rw [← hm]; exact K_20_12_eq
    have h62z : (2 : ℤ) ^ 62 * m = 146600678376026875 := by exact_mod_cast h62
    omega

end BerestyckiRomik
