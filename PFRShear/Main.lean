module

public import PFRShear.BinomialLower
public import PFRShear.Mod4AndTypeClass
public import PFRShear.U3Inverse
public import PFRShear.Polarization
public import PFRShear.UniformHadamard
public import PFRShear.FiniteCert

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Main Theorems and Master Umbrella Statement

This module assembles the complete quantitative results of
*Polarizing the Shear in Bounded-Torsion PFR: Sharp Logarithmic Exponents,
Ternary Bounds, and a Weighted-Triangle U^3 Inverse Theorem*:

- `bBound m`: the piecewise upper bound function `b(m)` of eq. (1.3).
- `mod4_bound_17`: modulus-four bound `B(4), B_+(4) ≤ 17` from `b(2) ≤ 11/2`.
- `asymptotic_27_5_pairCap`: asymptotic `(27/5) L` pair cap for `(27/5) L ≥ 2^2060`
  via Walsh-Hadamard matrix telescoping and shear polarization.
- `theorem_1_bounded_torsion_pfr`: Theorem 1 (eq. 1.3, uniform `44 L`, eventual `6 L`,
  asymptotic `(27/5) L`, and two-sided subgroup covering bounds including `3 K^{14.3}`
  for `m = 3` and `2 K^{18}` for `m = 4`).
- `theorem_2_lower_and_type_class`: Theorem 2 (eq. 1.4 binomial lower bound
  `log_2 m - 8 - o(1)`, asymptotic ratio sandwich `1 ≤ liminf ≤ limsup ≤ 27/5`,
  exact type-class equality `c_KL,-(m) = B(m)`, `c_KL,+(m) = B_+(m)`,
  `c_KL(m) = max(B(m), B_+(m))`, and explicit binary lower witnesses).
- `theorem_3_u3_inverse_and_energy`: Theorem 3 (eq. 1.5 weighted-triangle `U^3(F_p^n)`
  inverse theorem for general prime `p`, ternary `1676/5`, odd-prime uniform
  `16 + 1056 L` and asymptotic `16 + (648/5) L`, sharpened binary fourth-root
  `632/5` and classical `1269/10`, plus energy-to-subgroup bounds `γ = 9` for
  `m = 2` and `γ = 2 b` for any difference cap `b ≥ 1`).
- `pfr_shear_master`: master umbrella theorem combining all main theorems,
  propositions, lemmas, finite certificates, and four-copy obstructions.
-/

@[expose] public section

namespace PFRShear

open Finset BigOperators Filter

/-! ## Section 1: Piecewise Upper Bound `b(m)` and Basic Caps -/

/-- The explicit universal diagonal and KL upper bound `b(m)` from Theorem 1, eq. (1.3). -/
noncomputable def bBound (m : ℕ) : ℝ :=
  if m = 2 then (11 : ℝ) / 2
  else if m = 3 then (133 : ℝ) / 10
  else if m = 4 then 17
  else min (44 * (logCeil m : ℝ))
         (min (16 * (logCeil m : ℝ) + 120)
           (min (12 * (logCeil m : ℝ) + 300) (10 * (logCeil m : ℝ) + 1500)))

lemma bBound_two : bBound 2 = 11 / 2 := by
  unfold bBound; simp

lemma bBound_three : bBound 3 = 133 / 10 := by
  unfold bBound; simp

lemma bBound_four : bBound 4 = 17 := by
  unfold bBound; simp

lemma bBound_ge_five {m : ℕ} (hm : 5 ≤ m) :
    bBound m = min (44 * (logCeil m : ℝ))
      (min (16 * (logCeil m : ℝ) + 120)
        (min (12 * (logCeil m : ℝ) + 300) (10 * (logCeil m : ℝ) + 1500))) := by
  unfold bBound
  have h2 : m ≠ 2 := by omega
  have h3 : m ≠ 3 := by omega
  have h4 : m ≠ 4 := by omega
  simp [h2, h3, h4]

lemma bBound_le_44L {m : ℕ} (hm : 2 ≤ m) : bBound m ≤ 44 * (logCeil m : ℝ) := by
  by_cases h2 : m = 2
  · subst h2; rw [bBound_two, logCeil_two]; norm_num
  · by_cases h3 : m = 3
    · subst h3; rw [bBound_three, logCeil_three]; norm_num
    · by_cases h4 : m = 4
      · subst h4; rw [bBound_four, logCeil_four]; norm_num
      · rw [bBound_ge_five (by omega)]
        exact min_le_left _ _

/-- In any 2-torsion group `x + x = 0`, so `ruzsaSum X X = ruzsaDiff X X` and
    `IsDiffCap 2 b → IsSumCap 2 b`. -/
lemma isSumCap_two_of_isDiffCap_two {b : ℝ} (hb : IsDiffCap 2 b) : IsSumCap 2 b := by
  intro G _ _ ht F X
  have hneg : X.neg = X := by
    ext g
    rw [FinLaw.neg_p]
    have hng : -g = g := by
      have h2 := ht g
      rw [two_nsmul] at h2
      exact neg_eq_iff_add_eq_zero.mpr h2
    rw [hng]
  rw [ruzsaSum_eq_ruzsaDiff_neg, hneg]
  exact hb G ht F X

/-- Binary diagonal sum cap `B_+(2) ≤ 11 / 2`. -/
theorem binary_sumCap_11_2 : IsSumCap 2 (11 / 2) :=
  isSumCap_two_of_isDiffCap_two binary_diffCap_11_2

/-- Modulus-four bound `B(4), B_+(4) ≤ 17` from `mod4_factorization` and `b(2) ≤ 11 / 2`. -/
theorem mod4_bound_17 : IsDiffCap 4 17 ∧ IsSumCap 4 17 := by
  have h := mod4_factorization binary_diffCap_11_2
  have heq : (2 : ℝ) * (11 / 2) + 6 = 17 := by norm_num
  rwa [heq] at h

/-- Universal diagonal difference, sum, and KL caps at `bBound m` for every `m ≥ 2`. -/
theorem caps_at_bBound {m : ℕ} (hm : 2 ≤ m) :
    IsDiffCap m (bBound m) ∧ IsSumCap m (bBound m) ∧ IsKLCap m (bBound m) := by
  have hds : IsDiffCap m (bBound m) ∧ IsSumCap m (bBound m) := by
    by_cases h2 : m = 2
    · subst h2; rw [bBound_two]; exact ⟨binary_diffCap_11_2, binary_sumCap_11_2⟩
    · by_cases h3 : m = 3
      · subst h3; rw [bBound_three]; exact cert3_diff_and_sumCap
      · by_cases h4 : m = 4
        · subst h4; rw [bBound_four]; exact mod4_bound_17
        · have hm5 : 5 ≤ m := by omega
          rw [bBound_ge_five hm5]
          have h44 := (uniform_44L_pairCap m hm).to_diff_and_sum
          have h16 := (pairCap_16L_120 hm5).to_diff_and_sum
          have h12 := (pairCap_12L_300 hm5).to_diff_and_sum
          have h10 := (pairCap_10L_1500 hm5).to_diff_and_sum
          have hmin2 : ∀ {a c : ℝ},
              (IsDiffCap m a ∧ IsSumCap m a) → (IsDiffCap m c ∧ IsSumCap m c) →
              IsDiffCap m (min a c) ∧ IsSumCap m (min a c) := by
            intro a c ha hc
            rcases le_total a c with hle | hle
            · rwa [min_eq_left hle]
            · rwa [min_eq_right hle]
          exact hmin2 h44 (hmin2 h16 (hmin2 h12 h10))
  exact ⟨hds.1, hds.2, hds.1.to_klDiffCap, hds.2.to_klSumCap⟩

/-- Nonemptiness of the sets of difference, sum, and KL caps for every `m ≥ 2`. -/
lemma caps_nonempty {m : ℕ} (hm : 2 ≤ m) :
    {b : ℝ | IsDiffCap m b}.Nonempty ∧
    {b : ℝ | IsSumCap m b}.Nonempty ∧
    {b : ℝ | IsKLDiffCap m b}.Nonempty ∧
    {b : ℝ | IsKLSumCap m b}.Nonempty ∧
    {b : ℝ | IsKLCap m b}.Nonempty := by
  obtain ⟨hd, hs, hkl⟩ := caps_at_bBound hm
  exact ⟨⟨bBound m, hd⟩, ⟨bBound m, hs⟩, ⟨bBound m, hkl.1⟩, ⟨bBound m, hkl.2⟩, ⟨bBound m, hkl⟩⟩

/-! ## Section 2: Asymptotic `(27 / 5) L` Bound via Walsh-Hadamard Masks -/

/-- **Section 5.2 (Asymptotic `(27/5) L` pair cap)**:
    Whenever `m ≥ 2` and `(27/5) L ≥ 2^2060`, we have `IsPairCap m ((27/5) L)`. -/
theorem asymptotic_27_5_pairCap {m : ℕ} (hm : 2 ≤ m)
    (hlarge : (2 : ℝ) ^ 2060 ≤ (27 : ℝ) / 5 * (logCeil m : ℝ)) :
    IsPairCap m ((27 : ℝ) / 5 * (logCeil m : ℝ)) := by
  refine isPairCap_of_no_extremalCtx (by
    have hpow : (1 : ℝ) < (2 : ℝ) ^ 2060 := by
      calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ 2060 := pow_le_pow_right₀ (by norm_num) (by omega)
    exact lt_of_lt_of_le hpow hlarge) (fun G _ _ hG F ctx => ?_)
  have ht_le : shannonH (initialShearA ctx m) - ctx.h ≤
      (99 : ℝ) / 100 * ((27 : ℝ) / 5 * (logCeil m : ℝ)) * ctx.D := by
    rw [initialShearA_eq_map]
    exact walsh_hadamard_initial_bound hm hG ctx rfl hlarge
  have harith := walsh_hadamard_polar_arith hlarge
  have hsub_cast : ((2 ^ (2048 + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (2048 + 1) - 1 := by
    rw [Nat.cast_sub (one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2)),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [hsub_cast] at harith
  have hT_ge : (1 : ℕ) ≤ 2 ^ 2048 := one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2)
  generalize (2 ^ 2048 : ℕ) = T at hT_ge harith
  exact shear_polarization_large_step_contradiction ctx hm hG (t₀ := 99 / 100) (by norm_num)
    ht_le hT_ge (Nat.succ_le_succ (Nat.zero_le _)) harith

/-! ## Section 3: Theorem 1 (Bounded-Torsion PFR, Shear Polarization, Ternary & Mod-4 Bounds) -/

/-- **Theorem 1 (Bounded-torsion PFR, shear polarization, and characteristic-three record)**:
    1. Simultaneous difference, sum, and KL caps at `b(m)` (`eq. 1.3`) for every `m ≥ 2`.
    2. `B(m), B_+(m), c_KL(m) ≤ b(m)` for every `m ≥ 2`.
    3. Uniform `44 L` pair, diagonal, and KL bound for every `m ≥ 2`.
    4. Eventual `6 L` pair, diagonal, and KL bound for all sufficiently large `m`.
    5. Asymptotic `(27/5) L` pair, diagonal, and KL bound whenever `(27/5) L ≥ 2^2060`.
    6. Two-sided subgroup covering `p_max(m) K^{1 + b(m)}` for every `m ≥ 2` and both signs.
    7. Explicit ternary covering `3 K^{143/10}` (`m = 3`) and modulus-4 covering `2 K^{18}` (`m = 4`). -/
theorem theorem_1_bounded_torsion_pfr :
    (∀ m : ℕ, 2 ≤ m →
      IsDiffCap m (bBound m) ∧ IsSumCap m (bBound m) ∧ IsKLCap m (bBound m)) ∧
    (∀ m : ℕ, 2 ≤ m →
      constB m ≤ bBound m ∧ constBPlus m ≤ bBound m ∧ constCKL m ≤ bBound m) ∧
    (∀ m : ℕ, 2 ≤ m →
      IsPairCap m (44 * (logCeil m : ℝ)) ∧
      constB m ≤ 44 * (logCeil m : ℝ) ∧
      constBPlus m ≤ 44 * (logCeil m : ℝ) ∧
      constCKL m ≤ 44 * (logCeil m : ℝ)) ∧
    (∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      2 ≤ m ∧
      IsPairCap m (6 * (logCeil m : ℝ)) ∧
      constB m ≤ 6 * (logCeil m : ℝ) ∧
      constBPlus m ≤ 6 * (logCeil m : ℝ) ∧
      constCKL m ≤ 6 * (logCeil m : ℝ)) ∧
    (∀ m : ℕ, 2 ≤ m → (2 : ℝ) ^ 2060 ≤ (27 : ℝ) / 5 * (logCeil m : ℝ) →
      IsPairCap m ((27 : ℝ) / 5 * (logCeil m : ℝ)) ∧
      constB m ≤ (27 : ℝ) / 5 * (logCeil m : ℝ) ∧
      constBPlus m ≤ (27 : ℝ) / 5 * (logCeil m : ℝ) ∧
      constCKL m ≤ (27 : ℝ) / 5 * (logCeil m : ℝ)) ∧
    (∀ {m : ℕ} (_hm : 2 ≤ m) {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
        (_ht : IsTorsion m G) (A : Finset G) (_hA : A.Nonempty) (K : ℝ),
      (((diffsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ (maxPrimeDivisor m : ℝ) * K ^ (1 + bBound m)) ∧
      (((sumsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ (maxPrimeDivisor m : ℝ) * K ^ (1 + bBound m))) ∧
    (∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
        (_ht : IsTorsion 3 G) (A : Finset G) (_hA : A.Nonempty) (K : ℝ),
      (((diffsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ 3 * K ^ ((143 : ℝ) / 10)) ∧
      (((sumsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ 3 * K ^ ((143 : ℝ) / 10))) ∧
    (∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
        (_ht : IsTorsion 4 G) (A : Finset G) (_hA : A.Nonempty) (K : ℝ),
      (((diffsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ 2 * K ^ (18 : ℝ)) ∧
      (((sumsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ 2 * K ^ (18 : ℝ))) := by
  refine ⟨fun m hm => caps_at_bBound hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨hd, hs, hkl⟩ := caps_at_bBound hm
    exact ⟨constB_le hm hd, constBPlus_le hm hs, constCKL_le hm hkl⟩
  · intro m hm
    have hp := uniform_44L_pairCap m hm
    obtain ⟨hd, hs⟩ := hp.to_diff_and_sum
    exact ⟨hp, constB_le hm hd, constBPlus_le hm hs, constCKL_le hm ⟨hd.to_klDiffCap, hs.to_klSumCap⟩⟩
  · obtain ⟨M₀, hM₀⟩ := eventual_six_L
    refine ⟨max M₀ 2, fun m hm => ?_⟩
    have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
    have hp := hM₀ m (le_trans (le_max_left _ _) hm)
    obtain ⟨hd, hs⟩ := hp.to_diff_and_sum
    exact ⟨hm2, hp, constB_le hm2 hd, constBPlus_le hm2 hs,
      constCKL_le hm2 ⟨hd.to_klDiffCap, hs.to_klSumCap⟩⟩
  · intro m hm hlarge
    have hp := asymptotic_27_5_pairCap hm hlarge
    obtain ⟨hd, hs⟩ := hp.to_diff_and_sum
    exact ⟨hp, constB_le hm hd, constBPlus_le hm hs,
      constCKL_le hm ⟨hd.to_klDiffCap, hs.to_klSumCap⟩⟩
  · intro m hm G _ _ _ ht A hA K
    obtain ⟨_, _, hkl⟩ := caps_at_bBound hm
    exact ⟨fun hd => covering_of_klDiffCap hm hkl.1 ht A hA K hd,
           fun hs => covering_of_klSumCap hm hkl.2 ht A hA K hs⟩
  · intro G _ _ _ ht A hA K
    have hkl : IsKLCap 3 (133 / 10) :=
      ⟨cert3_diff_and_sumCap.1.to_klDiffCap, cert3_diff_and_sumCap.2.to_klSumCap⟩
    have hexp : (1 : ℝ) + (133 : ℝ) / 10 = 143 / 10 := by norm_num
    constructor
    · intro hd
      obtain ⟨H, T, h1, h2, h3⟩ := covering_of_klDiffCap (by omega) hkl.1 ht A hA K hd
      rw [maxPrimeDivisor_three, hexp] at h3
      exact ⟨H, T, h1, h2, by simpa using h3⟩
    · intro hs
      obtain ⟨H, T, h1, h2, h3⟩ := covering_of_klSumCap (by omega) hkl.2 ht A hA K hs
      rw [maxPrimeDivisor_three, hexp] at h3
      exact ⟨H, T, h1, h2, by simpa using h3⟩
  · intro G _ _ _ ht A hA K
    have hkl : IsKLCap 4 17 :=
      ⟨mod4_bound_17.1.to_klDiffCap, mod4_bound_17.2.to_klSumCap⟩
    have hexp : (1 : ℝ) + 17 = 18 := by norm_num
    constructor
    · intro hd
      obtain ⟨H, T, h1, h2, h3⟩ := covering_of_klDiffCap (by omega) hkl.1 ht A hA K hd
      rw [maxPrimeDivisor_four, hexp] at h3
      exact ⟨H, T, h1, h2, by simpa using h3⟩
    · intro hs
      obtain ⟨H, T, h1, h2, h3⟩ := covering_of_klSumCap (by omega) hkl.2 ht A hA K hs
      rw [maxPrimeDivisor_four, hexp] at h3
      exact ⟨H, T, h1, h2, by simpa using h3⟩

/-! ## Section 4: Asymptotic Ratio Sandwich and Theorem 2 -/

lemma logb_two_le_logCeil {m : ℕ} (hm : 2 ≤ m) :
    Real.logb 2 (m : ℝ) ≤ (logCeil m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (m : ℝ) ≤ (2 : ℝ) ^ logCeil m := by
    exact_mod_cast (le_two_pow_logCeil (m := m))
  have hlog : Real.log (m : ℝ) ≤ Real.log ((2 : ℝ) ^ logCeil m) :=
    Real.log_le_log hm_pos hpow
  rw [Real.log_pow] at hlog
  rw [logb_two_eq]
  exact (div_le_iff₀ log2_pos).mpr hlog

lemma logCeil_lt_logb_two_add_one {m : ℕ} (hm : 2 ≤ m) :
    (logCeil m : ℝ) < Real.logb 2 (m : ℝ) + 1 := by
  have hpos : 1 ≤ logCeil m := logCeil_pos hm
  have hpow : (2 : ℝ) ^ (logCeil m - 1) < (m : ℝ) := by
    exact_mod_cast two_pow_logCeil_sub_one_lt hm
  have hlog : Real.log ((2 : ℝ) ^ (logCeil m - 1)) < Real.log (m : ℝ) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hsub : ((logCeil m - 1 : ℕ) : ℝ) = (logCeil m : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [hsub] at hlog
  rw [logb_two_eq]
  have hdiv : (logCeil m : ℝ) - 1 < Real.log (m : ℝ) / Real.log 2 :=
    (lt_div_iff₀ log2_pos).mpr hlog
  linarith

lemma logCeil_div_logb_tendsto_one :
    Tendsto (fun m : ℕ => (logCeil m : ℝ) / Real.logb 2 (m : ℝ)) atTop (nhds 1) := by
  have hlogb_atTop : Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ)) atTop atTop := by
    have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hdiv : Tendsto (fun m : ℕ => Real.log (m : ℝ) * (Real.log 2)⁻¹) atTop atTop :=
      Tendsto.atTop_mul_const (inv_pos.mpr log2_pos) hlog
    simpa [logb_two_eq, div_eq_mul_inv] using hdiv
  have hinv : Tendsto (fun m : ℕ => (Real.logb 2 (m : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlogb_atTop
  have hupper : Tendsto (fun m : ℕ => (1 : ℝ) + (Real.logb 2 (m : ℝ))⁻¹) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · rw [eventually_atTop]
    refine ⟨2, fun m hm => ?_⟩
    have hlog_pos : 0 < Real.logb 2 (m : ℝ) := by
      rw [logb_two_eq]
      exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < m))) log2_pos
    exact (one_le_div hlog_pos).mpr (logb_two_le_logCeil hm)
  · rw [eventually_atTop]
    refine ⟨2, fun m hm => ?_⟩
    have hlog_pos : 0 < Real.logb 2 (m : ℝ) := by
      rw [logb_two_eq]
      exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < m))) log2_pos
    have hlt := logCeil_lt_logb_two_add_one hm
    calc (logCeil m : ℝ) / Real.logb 2 (m : ℝ)
        ≤ (Real.logb 2 (m : ℝ) + 1) / Real.logb 2 (m : ℝ) :=
          div_le_div_of_nonneg_right (le_of_lt hlt) (le_of_lt hlog_pos)
      _ = 1 + (Real.logb 2 (m : ℝ))⁻¹ := by
          rw [add_div, div_self (ne_of_gt hlog_pos), one_div]

/-- Generic asymptotic ratio sandwich helper for any sequence `f : ℕ → ℝ` squeezed
    between `binomialLowerBound m` and `(27/5) * logCeil m` eventually. -/
lemma asymptotic_ratio_sandwich {f : ℕ → ℝ}
    (hlo : ∀ m : ℕ, 2 ≤ m → binomialLowerBound m ≤ f m)
    (hhi : ∀ m : ℕ, 2 ≤ m → (2 : ℝ) ^ 2060 ≤ (27 : ℝ) / 5 * (logCeil m : ℝ) →
      f m ≤ (27 : ℝ) / 5 * (logCeil m : ℝ)) :
    (1 : ℝ) ≤ liminf (fun m : ℕ => f m / Real.logb 2 (m : ℝ)) atTop ∧
    liminf (fun m : ℕ => f m / Real.logb 2 (m : ℝ)) atTop ≤
      limsup (fun m : ℕ => f m / Real.logb 2 (m : ℝ)) atTop ∧
    limsup (fun m : ℕ => f m / Real.logb 2 (m : ℝ)) atTop ≤ (27 : ℝ) / 5 := by
  let r : ℕ → ℝ := fun m => f m / Real.logb 2 (m : ℝ)
  let lo : ℕ → ℝ := fun m => binomialLowerBound m / Real.logb 2 (m : ℝ)
  let hi : ℕ → ℝ := fun m => ((27 : ℝ) / 5) * ((logCeil m : ℝ) / Real.logb 2 (m : ℝ))
  have hlo_lim : Tendsto lo atTop (nhds 1) := by
    simpa [lo, binomialLowerBound] using binomialLowerBound_div_logb_tendsto_one
  have hhi_lim : Tendsto hi atTop (nhds ((27 : ℝ) / 5)) := by
    simpa [hi] using logCeil_div_logb_tendsto_one.const_mul ((27 : ℝ) / 5)
  obtain ⟨M₁, hM₁⟩ := exists_logCeil_ge (2 ^ 2060)
  have hev_le_hi : ∀ᶠ m in atTop, r m ≤ hi m := by
    rw [eventually_atTop]
    refine ⟨max M₁ 2, fun m hm => ?_⟩
    have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
    have hL : 2 ^ 2060 ≤ logCeil m := hM₁ m (le_trans (le_max_left _ _) hm)
    have hlarge : (2 : ℝ) ^ 2060 ≤ (27 : ℝ) / 5 * (logCeil m : ℝ) := by
      have hcast : (2 : ℝ) ^ 2060 ≤ (logCeil m : ℝ) := by exact_mod_cast hL
      have hpos : (0 : ℝ) ≤ (logCeil m : ℝ) := Nat.cast_nonneg _
      exact hcast.trans (by linarith only [hpos])
    have hlog_pos : 0 < Real.logb 2 (m : ℝ) := by
      rw [logb_two_eq]
      exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < m))) log2_pos
    have hfm := hhi m hm2 hlarge
    dsimp only [r, hi]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hfm (le_of_lt hlog_pos)
  have hev_lo_le : ∀ᶠ m in atTop, lo m ≤ r m := by
    rw [eventually_atTop]
    refine ⟨2, fun m hm => ?_⟩
    have hlog_pos : 0 < Real.logb 2 (m : ℝ) := by
      rw [logb_two_eq]
      exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < m))) log2_pos
    exact div_le_div_of_nonneg_right (hlo m hm) (le_of_lt hlog_pos)
  have hev_ge0 : ∀ᶠ m in atTop, (0 : ℝ) ≤ r m := by
    have hlo_gt0 : ∀ᶠ m in atTop, (0 : ℝ) < lo m :=
      hlo_lim.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hlo_gt0, hev_lo_le] with m h1 h2
    linarith
  have hev_le6 : ∀ᶠ m in atTop, r m ≤ 6 := by
    have hhi_lt6 : ∀ᶠ m in atTop, hi m < 6 :=
      hhi_lim.eventually (Iio_mem_nhds (by norm_num : (27 : ℝ) / 5 < 6))
    filter_upwards [hhi_lt6, hev_le_hi] with m h1 h2
    linarith
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop r := ⟨6, by simpa using hev_le6⟩
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop r := ⟨0, by simpa using hev_ge0⟩
  have h1 : (1 : ℝ) ≤ liminf r atTop := by
    have hlo_bdd : IsBoundedUnder (· ≥ ·) atTop lo := hlo_lim.isBoundedUnder_ge
    have hlim_lo : liminf lo atTop = 1 := hlo_lim.liminf_eq
    rw [← hlim_lo]
    exact liminf_le_liminf hev_lo_le hlo_bdd hbdd_above.isCoboundedUnder_ge
  have h2 : liminf r atTop ≤ limsup r atTop :=
    liminf_le_limsup hbdd_above hbdd_below
  have h3 : limsup r atTop ≤ (27 : ℝ) / 5 := by
    have hhi_bdd : IsBoundedUnder (· ≤ ·) atTop hi := hhi_lim.isBoundedUnder_le
    have hlim_hi : limsup hi atTop = (27 : ℝ) / 5 := hhi_lim.limsup_eq
    rw [← hlim_hi]
    exact limsup_le_limsup hev_le_hi hbdd_below.isCoboundedUnder_le hhi_bdd
  exact ⟨h1, h2, h3⟩

/-- **Theorem 2 (Doubled universal lower bound, exact type-class equality, and binary witnesses)**:
    1. For every `m ≥ 2`: `binomialLowerBound m ≤ B(m), B_+(m), c_KL(m)` (eq. 1.4).
    2. `binomialLowerBound m - (log_2 m - 8) → 0` and `binomialLowerBound m / log_2 m → 1`.
    3. Asymptotic ratio sandwich `1 ≤ liminf ≤ limsup ≤ 27/5` for `B(m)/log_2 m`,
       `B_+(m)/log_2 m`, and `c_KL(m)/log_2 m`.
    4. Exact type-class equality for every `m ≥ 2`:
       `c_KL,-(m) = B(m)`, `c_KL,+(m) = B_+(m)`, and `c_KL(m) = max (B(m), B_+(m))`.
    5. Binary finite-law lower witnesses: `6/5 < B(2)`, `6/5 < B_+(2)`, `6/5 < c_KL(2)`,
       plus `Ber(11/100)` certifying one-law constant `> 117/100` and two-law `> 117/50`. -/
theorem theorem_2_lower_and_type_class :
    (∀ m : ℕ, 2 ≤ m →
      binomialLowerBound m ≤ constB m ∧
      binomialLowerBound m ≤ constBPlus m ∧
      binomialLowerBound m ≤ constCKL m) ∧
    Tendsto (fun m : ℕ => binomialLowerBound m - (Real.logb 2 (m : ℝ) - 8)) atTop (nhds 0) ∧
    Tendsto (fun m : ℕ => binomialLowerBound m / Real.logb 2 (m : ℝ)) atTop (nhds 1) ∧
    ((1 : ℝ) ≤ liminf (fun m : ℕ => constB m / Real.logb 2 (m : ℝ)) atTop ∧
     liminf (fun m : ℕ => constB m / Real.logb 2 (m : ℝ)) atTop ≤
       limsup (fun m : ℕ => constB m / Real.logb 2 (m : ℝ)) atTop ∧
     limsup (fun m : ℕ => constB m / Real.logb 2 (m : ℝ)) atTop ≤ (27 : ℝ) / 5) ∧
    ((1 : ℝ) ≤ liminf (fun m : ℕ => constBPlus m / Real.logb 2 (m : ℝ)) atTop ∧
     liminf (fun m : ℕ => constBPlus m / Real.logb 2 (m : ℝ)) atTop ≤
       limsup (fun m : ℕ => constBPlus m / Real.logb 2 (m : ℝ)) atTop ∧
     limsup (fun m : ℕ => constBPlus m / Real.logb 2 (m : ℝ)) atTop ≤ (27 : ℝ) / 5) ∧
    ((1 : ℝ) ≤ liminf (fun m : ℕ => constCKL m / Real.logb 2 (m : ℝ)) atTop ∧
     liminf (fun m : ℕ => constCKL m / Real.logb 2 (m : ℝ)) atTop ≤
       limsup (fun m : ℕ => constCKL m / Real.logb 2 (m : ℝ)) atTop ∧
     limsup (fun m : ℕ => constCKL m / Real.logb 2 (m : ℝ)) atTop ≤ (27 : ℝ) / 5) ∧
    (∀ m : ℕ, 2 ≤ m →
      constCKLDiff m = constB m ∧
      constCKLSum m = constBPlus m ∧
      constCKL m = max (constB m) (constBPlus m)) ∧
    ((6 / 5 : ℝ) < constB 2 ∧ (6 / 5 : ℝ) < constBPlus 2 ∧ (6 / 5 : ℝ) < constCKL 2 ∧
     (∀ H : AddSubgroup (ZMod 2),
       (117 / 100 : ℝ) * ruzsaDiff binaryOneLawWitness binaryOneLawWitness <
         ruzsaDiff binaryOneLawWitness (FinLaw.uniformSubgroup H)) ∧
     (∀ H : AddSubgroup (ZMod 2),
       (117 / 50 : ℝ) * ruzsaDiff binaryOneLawWitness binaryOneLawWitness <
         2 * ruzsaDiff binaryOneLawWitness (FinLaw.uniformSubgroup H))) := by
  have hlower : ∀ m : ℕ, 2 ≤ m →
      binomialLowerBound m ≤ constB m ∧
      binomialLowerBound m ≤ constBPlus m ∧
      binomialLowerBound m ≤ constCKL m := by
    intro m hm
    obtain ⟨_, _, hneKLD, hneKLS, hneKL⟩ := caps_nonempty hm
    refine ⟨?_, ?_, ?_⟩
    · rw [← constCKLDiff_eq_constB hm]
      exact constCKLDiff_ge_binomial hm hneKLD
    · rw [← constCKLSum_eq_constBPlus hm]
      exact constCKLSum_ge_binomial hm hneKLS
    · exact constCKL_ge_binomial hm hneKL
  have hupper := theorem_1_bounded_torsion_pfr.2.2.2.2.1
  refine ⟨hlower, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [binomialLowerBound] using binomialLowerBound_sub_tendsto_zero
  · simpa [binomialLowerBound] using binomialLowerBound_div_logb_tendsto_one
  · exact asymptotic_ratio_sandwich (fun m hm => (hlower m hm).1)
      (fun m hm hl => (hupper m hm hl).2.1)
  · exact asymptotic_ratio_sandwich (fun m hm => (hlower m hm).2.1)
      (fun m hm hl => (hupper m hm hl).2.2.1)
  · exact asymptotic_ratio_sandwich (fun m hm => (hlower m hm).2.2)
      (fun m hm hl => (hupper m hm hl).2.2.2)
  · intro m hm
    obtain ⟨hneD, hneS, _, _, _⟩ := caps_nonempty hm
    exact ⟨constCKLDiff_eq_constB hm, constCKLSum_eq_constBPlus hm,
      constCKL_eq_max_constB hm hneD hneS⟩
  · obtain ⟨_, _, hneKLD, hneKLS, hneKL⟩ := caps_nonempty (by omega : 2 ≤ 2)
    refine ⟨?_, ?_, ?_, binary_one_law_gt_117_100, binary_two_law_gt_117_50⟩
    · rw [← constCKLDiff_eq_constB (by omega)]; exact constCKLDiff_two_gt_six_fifths hneKLD
    · rw [← constCKLSum_eq_constBPlus (by omega)]; exact constCKLSum_two_gt_six_fifths hneKLS
    · exact constCKL_two_gt_six_fifths hneKL

/-! ## Section 5: Theorem 3 (Weighted-Triangle `U^3(F_p^n)` Inverse Theorem and Energy Bound) -/

/-- **Theorem 3 (Weighted-triangle `U^3(F_p^n)` inverse theorem and energy-to-subgroup bound)**:
    1. General prime `p` (eq. 1.5): correlation `≥ 2^{-1_{p=2}/2} η^{16 + 24 b(p)}`.
    2. Ternary `p = 3`: correlation `≥ η^{1676/5}`.
    3. Odd prime uniform: correlation `≥ η^{16 + 1056 L}`.
    4. Odd prime asymptotic (`(27/5) L ≥ 2^2060`): correlation `≥ η^{16 + (648/5) L}`.
    5. Binary `p = 2` fourth-root quadratic phase: correlation `≥ η^{632/5}`.
    6. Binary `p = 2` classical quadratic phase: correlation `≥ 2^{-1/2} η^{632/5}`.
    7. Binary `p = 2` classical quadratic phase (`η ≤ 1/2`): correlation `≥ η^{1269/10}`.
    8. Energy-to-subgroup in `2`-torsion groups: `γ = 9`.
    9. Energy-to-subgroup for any difference cap `IsDiffCap m b` (`1 ≤ b`): `γ = 2 b`. -/
theorem theorem_3_u3_inverse_and_energy :
    (∀ {p n : ℕ} [Fact (Nat.Prime p)] (f : (Fin n → ZMod p) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod p) → ℂ,
        IsClassicalQuadPhase p n ψ ∧
        (if p = 2 then (Real.sqrt 2)⁻¹ else 1) * η ^ (16 + 24 * bBound p) ≤
          ‖(Fintype.card (Fin n → ZMod p) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod p, f x * star (ψ x)‖) ∧
    (∀ {n : ℕ} (f : (Fin n → ZMod 3) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod 3) → ℂ,
        IsClassicalQuadPhase 3 n ψ ∧
        η ^ ((1676 : ℝ) / 5) ≤
          ‖(Fintype.card (Fin n → ZMod 3) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod 3, f x * star (ψ x)‖) ∧
    (∀ {p n : ℕ} [Fact (Nat.Prime p)] (_hp : p ≠ 2) (f : (Fin n → ZMod p) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod p) → ℂ,
        IsClassicalQuadPhase p n ψ ∧
        η ^ (16 + 1056 * (logCeil p : ℝ)) ≤
          ‖(Fintype.card (Fin n → ZMod p) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod p, f x * star (ψ x)‖) ∧
    (∀ {p n : ℕ} [Fact (Nat.Prime p)] (_hp : p ≠ 2)
        (_hlarge : (2 : ℝ) ^ 2060 ≤ (27 : ℝ) / 5 * (logCeil p : ℝ))
        (f : (Fin n → ZMod p) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod p) → ℂ,
        IsClassicalQuadPhase p n ψ ∧
        η ^ (16 + (648 : ℝ) / 5 * (logCeil p : ℝ)) ≤
          ‖(Fintype.card (Fin n → ZMod p) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod p, f x * star (ψ x)‖) ∧
    (∀ {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod 2) → ℂ,
        IsFourthRootQuadPhase n ψ ∧
        η ^ ((632 : ℝ) / 5) ≤
          ‖(Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod 2, f x * star (ψ x)‖) ∧
    (∀ {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod 2) → ℂ,
        IsClassicalQuadPhase 2 n ψ ∧
        (Real.sqrt 2)⁻¹ * η ^ ((632 : ℝ) / 5) ≤
          ‖(Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod 2, f x * star (ψ x)‖) ∧
    (∀ {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη_half : η ≤ 1 / 2)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod 2) → ℂ,
        IsClassicalQuadPhase 2 n ψ ∧
        η ^ ((1269 : ℝ) / 10) ≤
          ‖(Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod 2, f x * star (ψ x)‖) ∧
    (∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (_ht : IsTorsion 2 G)
        (A : Finset G) (_hA : A.Nonempty) {K : ℝ} (_hK : 0 < K)
        (_hE : (A.card : ℝ) ^ 3 / K ≤ (additiveEnergy A : ℝ)),
      ∃ (V : AddSubgroup G) (x : G),
        0 < (A.filter (fun g => g - x ∈ subgroupFinset V)).card ∧
        (A.card : ℝ) * (Nat.card ↥V : ℝ) /
            ((A.filter (fun g => g - x ∈ subgroupFinset V)).card : ℝ) ^ 2 ≤
          K ^ (9 : ℝ)) ∧
    (∀ {m : ℕ} {b : ℝ} (_hb : IsDiffCap m b) (_hb1 : 1 ≤ b)
        {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (_ht : IsTorsion m G)
        (A : Finset G) (_hA : A.Nonempty) {K : ℝ} (_hK : 0 < K)
        (_hE : (A.card : ℝ) ^ 3 / K ≤ (additiveEnergy A : ℝ)),
      ∃ (V : AddSubgroup G) (x : G),
        0 < (A.filter (fun g => g - x ∈ subgroupFinset V)).card ∧
        (A.card : ℝ) * (Nat.card ↥V : ℝ) /
            ((A.filter (fun g => g - x ∈ subgroupFinset V)).card : ℝ) ^ 2 ≤
          K ^ (2 * b)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p n _ f hf η hη0 hη1 hu3
    have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    exact u3_inverse_of_diffCap (caps_at_bBound hp2).1 f hf hη0 hη1 hu3
  · intro n f hf η hη0 hη1 hu3
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨ψ, hψ, hcorr⟩ := u3_inverse_of_diffCap cert3_diff_and_sumCap.1 f hf hη0 hη1 hu3
    have hexp : (16 : ℝ) + 24 * ((133 : ℝ) / 10) = 1676 / 5 := by norm_num
    simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, one_mul, hexp] at hcorr
    exact ⟨ψ, hψ, hcorr⟩
  · intro p n _ hp f hf η hη0 hη1 hu3
    have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    obtain ⟨ψ, hψ, hcorr⟩ :=
      u3_inverse_of_diffCap (uniform_44L_pairCap p hp2).to_diff_and_sum.1 f hf hη0 hη1 hu3
    have hexp : (16 : ℝ) + 24 * (44 * (logCeil p : ℝ)) = 16 + 1056 * (logCeil p : ℝ) := by ring
    simp only [hp, ↓reduceIte, one_mul, hexp] at hcorr
    exact ⟨ψ, hψ, hcorr⟩
  · intro p n _ hp hlarge f hf η hη0 hη1 hu3
    have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    obtain ⟨ψ, hψ, hcorr⟩ :=
      u3_inverse_of_diffCap (asymptotic_27_5_pairCap hp2 hlarge).to_diff_and_sum.1 f hf hη0 hη1 hu3
    have hexp : (16 : ℝ) + 24 * ((27 : ℝ) / 5 * (logCeil p : ℝ)) =
        16 + (648 : ℝ) / 5 * (logCeil p : ℝ) := by ring
    simp only [hp, ↓reduceIte, one_mul, hexp] at hcorr
    exact ⟨ψ, hψ, hcorr⟩
  · intro n f hf η hη0 hη1 hu3
    exact u3_inverse_binary_fourthRoot binary_cyclicCap_23_5 f hf hη0 hη1 hu3
  · intro n f hf η hη0 hη1 hu3
    exact u3_inverse_binary_classical binary_cyclicCap_23_5 f hf hη0 hη1 hu3
  · intro n f hf η hη0 hη_half hu3
    exact u3_inverse_binary_classical_small binary_cyclicCap_23_5 f hf hη0 hη_half hu3
  · intro G _ _ _ ht A hA K hK hE
    exact energy_to_subgroup_binary binary_cyclicCap_3_6 ht A hA hK hE
  · intro m b hb hb1 G _ _ _ ht A hA K hK hE
    exact energy_to_subgroup_of_diffCap hb hb1 ht A hA hK hE

/-! ## Section 6: Master Umbrella Theorem -/

/-- **Master umbrella theorem (`PFRShear.pfr_shear_master`)**:
    Simultaneously packages every main theorem, proposition, concrete finite
    certificate, and four-copy relaxation obstruction of the paper:
    - Theorem 1 (`theorem_1_bounded_torsion_pfr`),
    - Theorem 2 (`theorem_2_lower_and_type_class`),
    - Theorem 3 (`theorem_3_u3_inverse_and_energy`),
    - Proposition 3.1 (`CERT3` ternary pair/one-law/two-law bounds, `CERT2` binary
      pair bound `131/20`, and the `F_2^4` four-variable obstruction `FOUR` for all
      `1 < b ≤ 15/2`),
    - Six-copy binary cyclic diagonal system (`b = 11/2`, cyclic caps `(3, 6)`,
      `(23/5, 23/5)`, `(99/16, 33/8)`, pair cap `13/2`, one-law `15/4`, two-law `19/2`,
      and the four-copy diagonal obstruction `four_diagonal` at `b = 7`),
    - Modulus-4 factorization bound `b(4) ≤ 17`,
    - Proposition 4.2 affine polarization bounds (`48 L`, `16 L + 120`, `12 L + 300`,
      `10 L + 1500`) and eventual `6 L`. -/
theorem pfr_shear_master :
    -- Theorem 1
    (∀ m : ℕ, 2 ≤ m →
      IsDiffCap m (bBound m) ∧ IsSumCap m (bBound m) ∧ IsKLCap m (bBound m) ∧
      constB m ≤ bBound m ∧ constBPlus m ≤ bBound m ∧ constCKL m ≤ bBound m) ∧
    (∀ m : ℕ, 2 ≤ m → IsPairCap m (44 * (logCeil m : ℝ))) ∧
    (∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → IsPairCap m (6 * (logCeil m : ℝ))) ∧
    (∀ m : ℕ, 2 ≤ m → (2 : ℝ) ^ 2060 ≤ (27 : ℝ) / 5 * (logCeil m : ℝ) →
      IsPairCap m ((27 : ℝ) / 5 * (logCeil m : ℝ))) ∧
    -- Theorem 2
    (∀ m : ℕ, 2 ≤ m →
      binomialLowerBound m ≤ constB m ∧
      binomialLowerBound m ≤ constBPlus m ∧
      binomialLowerBound m ≤ constCKL m ∧
      constCKLDiff m = constB m ∧
      constCKLSum m = constBPlus m ∧
      constCKL m = max (constB m) (constBPlus m)) ∧
    Tendsto (fun m : ℕ => binomialLowerBound m - (Real.logb 2 (m : ℝ) - 8)) atTop (nhds 0) ∧
    ((1 : ℝ) ≤ liminf (fun m : ℕ => constB m / Real.logb 2 (m : ℝ)) atTop ∧
     limsup (fun m : ℕ => constB m / Real.logb 2 (m : ℝ)) atTop ≤ (27 : ℝ) / 5 ∧
     (1 : ℝ) ≤ liminf (fun m : ℕ => constBPlus m / Real.logb 2 (m : ℝ)) atTop ∧
     limsup (fun m : ℕ => constBPlus m / Real.logb 2 (m : ℝ)) atTop ≤ (27 : ℝ) / 5 ∧
     (1 : ℝ) ≤ liminf (fun m : ℕ => constCKL m / Real.logb 2 (m : ℝ)) atTop ∧
     limsup (fun m : ℕ => constCKL m / Real.logb 2 (m : ℝ)) atTop ≤ (27 : ℝ) / 5) ∧
    ((6 / 5 : ℝ) < constB 2 ∧ (6 / 5 : ℝ) < constBPlus 2 ∧ (6 / 5 : ℝ) < constCKL 2) ∧
    -- Proposition 3.1, binary six-copy cyclic system, modulus 4, and Proposition 4.2
    (IsPairCap 3 (133 / 10) ∧ IsPairCap 2 (131 / 20) ∧
     IsDiffCap 2 (11 / 2) ∧ IsSumCap 2 (11 / 2) ∧
     IsCyclicCap 2 3 6 ∧ IsCyclicCap 2 (23 / 5) (23 / 5) ∧ IsCyclicCap 2 (99 / 16) (33 / 8) ∧
     IsPairCap 2 (13 / 2) ∧
     IsDiffCap 4 17 ∧ IsSumCap 4 17 ∧
     (∀ m : ℕ, 5 ≤ m →
       IsPairCap m (48 * (logCeil m : ℝ)) ∧
       IsPairCap m (16 * (logCeil m : ℝ) + 120) ∧
       IsPairCap m (12 * (logCeil m : ℝ) + 300) ∧
       IsPairCap m (10 * (logCeil m : ℝ) + 1500))) ∧
    -- Theorem 3 (U^3 inverse theorem and energy-to-subgroup)
    (∀ {p n : ℕ} [Fact (Nat.Prime p)] (f : (Fin n → ZMod p) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod p) → ℂ,
        IsClassicalQuadPhase p n ψ ∧
        (if p = 2 then (Real.sqrt 2)⁻¹ else 1) * η ^ (16 + 24 * bBound p) ≤
          ‖(Fintype.card (Fin n → ZMod p) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod p, f x * star (ψ x)‖) ∧
    (∀ {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη_half : η ≤ 1 / 2)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod 2) → ℂ,
        IsClassicalQuadPhase 2 n ψ ∧
        η ^ ((1269 : ℝ) / 10) ≤
          ‖(Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod 2, f x * star (ψ x)‖) ∧
    (∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (_ht : IsTorsion 2 G)
        (A : Finset G) (_hA : A.Nonempty) {K : ℝ} (_hK : 0 < K)
        (_hE : (A.card : ℝ) ^ 3 / K ≤ (additiveEnergy A : ℝ)),
      ∃ (V : AddSubgroup G) (x : G),
        0 < (A.filter (fun g => g - x ∈ subgroupFinset V)).card ∧
        (A.card : ℝ) * (Nat.card ↥V : ℝ) /
            ((A.filter (fun g => g - x ∈ subgroupFinset V)).card : ℝ) ^ 2 ≤
          K ^ (9 : ℝ)) := by
  rcases theorem_1_bounded_torsion_pfr with
    ⟨ht1_caps, ht1_consts, ht1_44L, _, _, _, _, _⟩
  rcases theorem_2_lower_and_type_class with
    ⟨ht2_lo, ht2_sub, _, ht2_B, ht2_BPlus, ht2_KL, ht2_tc, ht2_bin⟩
  rcases theorem_3_u3_inverse_and_energy with
    ⟨ht3_gen, _, _, _, _, _, ht3_bin_small, ht3_energy2, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨hd, hs, hkl⟩ := ht1_caps m hm
    obtain ⟨hb1, hb2, hb3⟩ := ht1_consts m hm
    exact ⟨hd, hs, hkl, hb1, hb2, hb3⟩
  · exact fun m hm => (ht1_44L m hm).1
  · exact eventual_six_L
  · exact fun m hm hl => asymptotic_27_5_pairCap hm hl
  · intro m hm
    obtain ⟨l1, l2, l3⟩ := ht2_lo m hm
    obtain ⟨e1, e2, e3⟩ := ht2_tc m hm
    exact ⟨l1, l2, l3, e1, e2, e3⟩
  · exact ht2_sub
  · exact ⟨ht2_B.1, ht2_B.2.2, ht2_BPlus.1, ht2_BPlus.2.2, ht2_KL.1, ht2_KL.2.2⟩
  · exact ⟨ht2_bin.1, ht2_bin.2.1, ht2_bin.2.2.1⟩
  · exact ⟨cert3_pairCap, cert2_pairCap,
           binary_diffCap_11_2, binary_sumCap_11_2,
           binary_cyclicCap_3_6, binary_cyclicCap_23_5, binary_cyclicCap_99_16,
           binary_pairCap_13_2,
           mod4_bound_17.1, mod4_bound_17.2,
           fun m hm => ⟨pairCap_48L hm, pairCap_16L_120 hm, pairCap_12L_300 hm, pairCap_10L_1500 hm⟩⟩
  · exact ht3_gen
  · exact ht3_bin_small
  · exact ht3_energy2

end PFRShear
