-- sprint: S128
-- model: gpt-6.2-sol
-- Adapted from factory jobs f192b223ba434f31abfca8281bab4cdb and
-- da0b7a3b07a94d009d1b4252675807f5, including the cyclicity and sieve reductions.
import OMAStatements.S_mo_86237
open Filter Set Topology ArithmeticFunction
open scoped Classical

private noncomputable def primeTerm {m : ℕ} (χ : DirichletCharacter ℂ m) (s : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then (χ n).re * (n : ℝ) ^ (-s) else 0

private noncomputable def primeSum {m : ℕ} (χ : DirichletCharacter ℂ m) (s : ℝ) : ℝ :=
  ∑' n, primeTerm χ s n

private noncomputable def logTerm {m : ℕ} (χ : DirichletCharacter ℂ m) (s : ℝ) (n : ℕ) : ℝ :=
  (χ n).re * (vonMangoldt n / Real.log n * (n : ℝ) ^ (-s))

private theorem abs_re_character_le {m : ℕ} (χ : DirichletCharacter ℂ m) (n : ℕ) :
    |(χ n).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)

private theorem summable_primeTerm {m : ℕ} (χ : DirichletCharacter ℂ m) {s : ℝ} (hs : 1 < s) :
    Summable (primeTerm χ s) := by
  apply Summable.of_abs
  apply ((Real.summable_nat_rpow.mpr (by linarith : -s < -1))).of_nonneg_of_le
  · intro n
    exact abs_nonneg _
  · intro n
    by_cases hn : n.Prime
    · simp only [primeTerm, hn, if_true, abs_mul, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg n.cast_nonneg _) (abs_re_character_le χ n)
    · simp [primeTerm, hn, Real.rpow_nonneg n.cast_nonneg]

private theorem logarithm_coefficient_nonneg (n : ℕ) : 0 ≤ vonMangoldt n / Real.log n :=
  div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg n)

private noncomputable def logErrorBound (n : ℕ) : ℝ :=
  (if n.Prime then 0 else vonMangoldt n) / n / Real.log 2

private theorem summable_logErrorBound : Summable logErrorBound := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (1 : ZMod 1)
  apply (h.div_const (Real.log 2)).congr
  intro n
  simp [logErrorBound, ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 1]

private theorem abs_logTerm_sub_primeTerm_le {m : ℕ} (χ : DirichletCharacter ℂ m)
    {s : ℝ} (hs : 1 < s) (n : ℕ) :
    |logTerm χ s n - primeTerm χ s n| ≤ logErrorBound n := by
  by_cases hp : n.Prime
  · simp [logTerm, primeTerm, logErrorBound, hp, vonMangoldt_apply_prime hp, hp.log_ne_zero]
  · have hs' : -s ≤ (-1 : ℝ) := by linarith
    rcases n with _ | _ | n
    · simp [logTerm, primeTerm, logErrorBound, Nat.not_prime_zero]
    · simp [logTerm, primeTerm, logErrorBound, Nat.not_prime_one]
    have hn : (2 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 n
    have hn1 : (1 : ℝ) ≤ (n + 2 : ℕ) := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : Real.log 2 ≤ Real.log (n + 2 : ℕ) :=
      Real.log_le_log (by norm_num) hn
    simp only [logTerm, primeTerm, logErrorBound, hp, if_false, sub_zero, abs_mul,
      abs_of_nonneg (logarithm_coefficient_nonneg (n + 2)),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (n + 2)) _)]
    calc
      _ ≤ (vonMangoldt (n + 2) / Real.log (n + 2 : ℕ)) * ((n + 2 : ℕ) : ℝ) ^ (-s) :=
        mul_le_of_le_one_left (mul_nonneg (logarithm_coefficient_nonneg (n + 2))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (abs_re_character_le χ _)
      _ ≤ (vonMangoldt (n + 2) / Real.log 2) * ((n + 2 : ℕ) : ℝ) ^ (-1 : ℝ) := by
        gcongr
      _ = _ := by
        rw [Real.rpow_neg_one]
        ring

private theorem summable_logTerm {m : ℕ} (χ : DirichletCharacter ℂ m) {s : ℝ} (hs : 1 < s) :
    Summable (logTerm χ s) := by
  have h : Summable (fun n => logTerm χ s n - primeTerm χ s n) := by
    exact (summable_logErrorBound.of_nonneg_of_le (fun _ => abs_nonneg _)
      (abs_logTerm_sub_primeTerm_le χ hs)).of_abs
  simpa only [sub_add_cancel] using h.add (summable_primeTerm χ hs)

private theorem abs_log_sum_sub_primeSum {m : ℕ} (χ : DirichletCharacter ℂ m) {s : ℝ}
    (hs : 1 < s) :
    |(∑' n, logTerm χ s n) - primeSum χ s| ≤ ∑' n, logErrorBound n := by
  have habs : Summable (fun n => |logTerm χ s n - primeTerm χ s n|) :=
    summable_logErrorBound.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_logTerm_sub_primeTerm_le χ hs)
  rw [primeSum, ← (summable_logTerm χ hs).tsum_sub (summable_primeTerm χ hs)]
  calc
    _ ≤ ∑' n, |logTerm χ s n - primeTerm χ s n| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (f := fun n => logTerm χ s n - primeTerm χ s n)
          (by simpa only [Real.norm_eq_abs] using habs))
    _ ≤ _ := habs.tsum_le_tsum (abs_logTerm_sub_primeTerm_le χ hs) summable_logErrorBound


private theorem logTerm_tsum_eq {m : ℕ} (χ : DirichletCharacter ℂ m) {s : ℝ} (hs : 1 < s) :
    (∑' n, logTerm χ s n) =
      (LSeries (fun n => χ n * (vonMangoldt n : ℂ) / (Real.log n : ℂ)) (s : ℂ)).re := by
  let f (n : ℕ) := χ n * (vonMangoldt n : ℂ) / (Real.log n : ℂ) * (n : ℂ) ^ (-(s : ℂ))
  have hf : Summable f := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun n => (n : ℝ) ^ (-s))
      (Real.summable_nat_rpow.mpr (by linarith)) ?_
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hnorm : ‖(n : ℂ) ^ (-(s : ℂ))‖ = (n : ℝ) ^ (-s) := by
      rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast Nat.zero_lt_of_lt hn)]
      simp
    unfold f
    simp only [norm_mul, norm_div, hnorm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (vonMangoldt_nonneg : 0 ≤ vonMangoldt n), abs_of_pos hlog]
    apply mul_le_of_le_one_left (Real.rpow_nonneg n.cast_nonneg _)
    apply (div_le_iff₀ hlog).mpr
    rw [one_mul]
    exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans vonMangoldt_le_log
  have hre : ∀ n : ℕ, (f n).re = logTerm χ s n := by
    intro n
    unfold f
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow n.cast_nonneg]
    rw [show χ n * (vonMangoldt n : ℂ) / (Real.log n : ℂ) *
        (((n : ℝ) ^ (-s) : ℝ) : ℂ) =
        χ n * ((vonMangoldt n / Real.log n * (n : ℝ) ^ (-s) : ℝ) : ℂ) by push_cast; ring]
    simp only [logTerm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hL : LSeries (fun n => χ n * (vonMangoldt n : ℂ) / (Real.log n : ℂ)) (s : ℂ) = ∑' n, f n := by
    rw [LSeries_def₀ (by simp)]
    apply tsum_congr
    intro n
    simp [f, Complex.cpow_neg, div_eq_mul_inv]
  rw [hL, Complex.re_tsum hf]
  exact tsum_congr fun n => (hre n).symm

private theorem nonprincipalPrimeSumBounded {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) :
    ∃ B, ∀ᶠ s in nhdsWithin (1 : ℝ) (Ioi 1), |primeSum χ s| ≤ B := by
  let a := Real.log ‖DirichletCharacter.LFunction χ 1‖
  have hn : DirichletCharacter.LFunction χ 1 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
  have hc : ContinuousAt (DirichletCharacter.LFunction χ) (1 : ℂ) :=
    (DirichletCharacter.differentiableAt_LFunction χ 1 (Or.inr hχ)).continuousAt
  have hcomp : ContinuousAt (fun s : ℝ => DirichletCharacter.LFunction χ (s : ℂ)) 1 :=
    hc.comp_of_eq Complex.continuous_ofReal.continuousAt (by simp)
  have hlog : ContinuousAt (fun s : ℝ => Real.log ‖DirichletCharacter.LFunction χ (s : ℂ)‖) 1 :=
    hcomp.norm.log (norm_ne_zero_iff.mpr hn)
  have ht := hlog.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
  have ht' : Tendsto (fun s : ℝ => |Real.log ‖DirichletCharacter.LFunction χ (s : ℂ)‖|)
      (nhdsWithin 1 (Ioi 1)) (𝓝 |a|) := continuous_abs.continuousAt.tendsto.comp ht
  refine ⟨(|a| + 1) + ∑' n, logErrorBound n, ?_⟩
  filter_upwards [(tendsto_order.mp ht').2 (|a| + 1) (by linarith), self_mem_nhdsWithin] with s hnear hs
  have hs' : 1 < (s : ℂ).re := by exact hs
  have h := abs_log_sum_sub_primeSum χ hs
  have he : (∑' n, logTerm χ s n) = Real.log ‖DirichletCharacter.LFunction χ (s : ℂ)‖ := by
    rw [logTerm_tsum_eq χ hs, DirichletCharacter.LFunction_eq_LSeries χ hs',
      ← DirichletCharacter.LSeries_eq_exp_LSeries χ hs', Complex.norm_exp, Real.log_exp]
  calc
    |primeSum χ s| ≤ |(∑' n, logTerm χ s n)| + |(∑' n, logTerm χ s n) - primeSum χ s| := by
      simpa only [zero_sub, abs_neg, abs_sub_comm (primeSum χ s)] using
        abs_sub_le (0 : ℝ) (∑' n, logTerm χ s n) (primeSum χ s)
    _ ≤ _ := add_le_add (he ▸ hnear.le) h


private theorem normalized_bounded {f g : ℝ → ℝ} {F : Filter ℝ}
    (hg : Tendsto g F atTop) {B : ℝ} (hb : ∀ᶠ s in F, |f s| ≤ B) :
    Tendsto (fun s => f s / g s) F (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    (by simpa using (tendsto_inv_atTop_zero.comp hg).const_mul B)
  filter_upwards [hb, tendsto_atTop.mp hg 1] with s h hpos
  rw [abs_div, abs_of_nonneg (zero_le_one.trans hpos), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right h (zero_le_one.trans hpos)

private theorem character_sum_progression {m : ℕ} [NeZero m] {s : ℝ} (hs : 1 < s) :
    ∑ χ : DirichletCharacter ℂ m, primeSum χ s =
      (m.totient : ℝ) * ∑' n : ℕ, if n.Prime ∧ (n : ZMod m) = 1 then (n : ℝ) ^ (-s) else 0 := by
  unfold primeSum
  rw [← Summable.tsum_finsetSum (fun χ _ => summable_primeTerm χ hs)]
  have he (n : ℕ) :
      ∑ χ : DirichletCharacter ℂ m, primeTerm χ s n =
      (m.totient : ℝ) * (if n.Prime ∧ (n : ZMod m) = 1 then (n : ℝ) ^ (-s) else 0) := by
    by_cases hn : n.Prime
    · simp only [primeTerm, hn, if_true, true_and, ← Finset.sum_mul]
      have h := congrArg Complex.re
        (DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod m)) (n : ZMod m))
      simp only [Complex.re_sum, ZMod.inv_one, map_one, one_mul] at h
      rw [h]
      by_cases he : (n : ZMod m) = 1 <;> simp [he, eq_comm]
    · simp [primeTerm, hn]
  simp_rw [he, tsum_mul_left]

private theorem principalPrimeSumBounded {m : ℕ} [NeZero m] :
    ∀ᶠ s in nhdsWithin (1 : ℝ) (Ioi 1),
      |primeSum (1 : DirichletCharacter ℂ m) s - primeSum (1 : DirichletCharacter ℂ 1) s|
        ≤ (m : ℝ) + 1 := by
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with s hs
  rw [primeSum, primeSum, ← (summable_primeTerm (1 : DirichletCharacter ℂ m) hs).tsum_sub
    (summable_primeTerm (1 : DirichletCharacter ℂ 1) hs)]
  let f (n : ℕ) := primeTerm (1 : DirichletCharacter ℂ m) s n -
    primeTerm (1 : DirichletCharacter ℂ 1) s n
  have h (n : ℕ) : |f n| ≤ if n ∈ Finset.range (m + 1) then 1 else 0 := by
    have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
    by_cases hp : n.Prime
    · by_cases hd : n ∣ m
      · have hn := Nat.le_of_dvd (NeZero.pos m) hd
        have hNu := fun e => (ZMod.isUnit_prime_iff_not_dvd hp).mp e hd
        simp only [f, primeTerm, hp, if_true, MulChar.one_apply hu,
          MulChar.map_nonunit _ hNu, Complex.zero_re, Complex.one_re, one_mul, zero_mul,
          zero_sub, abs_neg, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _),
          Finset.mem_range, show n < m + 1 by omega]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le)
          (by have : 1 < s := hs; linarith)
      · have hu' := (ZMod.isUnit_prime_iff_not_dvd hp).mpr hd
        simp [f, primeTerm, hp, MulChar.one_apply hu, MulChar.one_apply hu'] <;> positivity
    · simp [f, primeTerm, hp] <;> positivity
  have hB : Summable (fun n : ℕ => if n ∈ Finset.range (m + 1) then (1 : ℝ) else 0) :=
    summable_of_hasFiniteSupport ((Finset.range (m + 1)).finite_toSet.subset (by
      intro n hn
      by_contra h
      exact hn (if_neg h)))
  have ha := hB.of_nonneg_of_le (fun n => abs_nonneg (f n)) h
  change |∑' n, f n| ≤ _
  calc
    _ ≤ ∑' n, |f n| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using ha))
    _ ≤ ∑' n, if n ∈ Finset.range (m + 1) then (1 : ℝ) else 0 := ha.tsum_le_tsum h hB
    _ = _ := by
      rw [tsum_eq_sum (s := Finset.range (m + 1))]
      · calc
          _ = ∑ n ∈ Finset.range (m + 1), (1 : ℝ) := Finset.sum_congr rfl fun n hn => if_pos hn
          _ = _ := by simp
      · intro n hn
        simp [hn]

private theorem weighted_progression_tendsto {m : ℕ} [NeZero m]
    (hd : Tendsto (primeSum (1 : DirichletCharacter ℂ 1)) (nhdsWithin 1 (Ioi 1)) atTop) :
    Tendsto (fun s : ℝ =>
      (∑' n : ℕ, if n.Prime ∧ (n : ZMod m) = 1 then (n : ℝ) ^ (-s) else 0) /
        primeSum (1 : DirichletCharacter ℂ 1) s)
      (nhdsWithin 1 (Ioi 1)) (𝓝 (1 / (m.totient : ℝ))) := by
  classical
  let g := primeSum (1 : DirichletCharacter ℂ 1)
  have he : Tendsto (fun s => primeSum (1 : DirichletCharacter ℂ m) s / g s)
      (nhdsWithin 1 (Ioi 1)) (𝓝 1) := by
    have ht := normalized_bounded hd (principalPrimeSumBounded (m := m))
    have ht' : Tendsto (fun s => 1 + (primeSum (1 : DirichletCharacter ℂ m) s - g s) / g s)
        (nhdsWithin 1 (Ioi 1)) (𝓝 1) := by simpa only [add_zero] using ht.const_add 1
    apply ht'.congr'
    filter_upwards [tendsto_atTop.mp hd 1] with s hs
    have hne : g s ≠ 0 := by linarith [show 1 ≤ g s from hs]
    field_simp
    <;> ring
  have hn : ∀ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ m)),
      Tendsto (fun s => primeSum χ s / g s) (nhdsWithin 1 (Ioi 1)) (𝓝 0) := by
    intro χ hχ
    obtain ⟨B, hB⟩ := nonprincipalPrimeSumBounded χ (by simpa using hχ)
    exact normalized_bounded hd hB
  have ht := he.add (tendsto_finsetSum _ hn)
  have ht' : Tendsto (fun s => (∑ χ : DirichletCharacter ℂ m, primeSum χ s) / g s)
      (nhdsWithin 1 (Ioi 1)) (𝓝 1) := by
    have ht'' : Tendsto (fun s => primeSum (1 : DirichletCharacter ℂ m) s / g s +
          (∑ i ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ m)), primeSum i s) / g s)
        (nhdsWithin 1 (Ioi 1)) (𝓝 1) := by
      simpa only [← Finset.sum_div, Finset.sum_const_zero, add_zero] using ht
    convert ht'' using 1
    ext s
    rw [Fintype.sum_eq_add_sum_compl (1 : DirichletCharacter ℂ m), add_div]
  have hm : (m.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  apply (ht'.div_const (m.totient : ℝ)).congr'
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with s hs
  rw [character_sum_progression hs, mul_div_assoc, mul_div_cancel_left₀ _ hm]


private theorem totalPrimeSumApproximation :
    ∃ B, ∀ᶠ s in nhdsWithin (1 : ℝ) (Ioi 1),
      |primeSum (1 : DirichletCharacter ℂ 1) s + Real.log (s - 1)| ≤ B := by
  let ζR (s : ℝ) := (riemannZeta (s : ℂ)).re
  let f (s : ℝ) := (s - 1) * ζR s
  have hf : Tendsto f (nhdsWithin 1 (Ioi 1)) (𝓝 1) := by
    refine tendsto_sub_mul_tsum_nat_rpow.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with s hs
    have hs' : 1 < (s : ℂ).re := by exact hs
    have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (s : ℂ)) := by
      exact Complex.summable_one_div_nat_cpow.mpr hs'
    unfold f ζR
    rw [zeta_eq_tsum_one_div_nat_cpow hs', Complex.re_tsum hsum]
    congr 1
    apply tsum_congr
    intro n
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow n.cast_nonneg, ← Complex.ofReal_one,
      ← Complex.ofReal_div, Complex.ofReal_re]
  have hfl : Tendsto (Real.log ∘ f) (nhdsWithin 1 (Ioi 1)) (𝓝 0) := by
    simpa only [Function.comp_apply, Real.log_one] using
      (Real.continuousAt_log (x := (1 : ℝ)) one_ne_zero).tendsto.comp hf
  have hlogNear := (tendsto_zero_iff_abs_tendsto_zero _).mp hfl
  refine ⟨1 + ∑' n, logErrorBound n, ?_⟩
  filter_upwards [(tendsto_order.mp hlogNear).2 1 zero_lt_one,
    (tendsto_order.mp hf).1 0 zero_lt_one,
    self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with s hlog hpos hs
  change |Real.log (f s)| < 1 at hlog
  have hs' : 0 < s - 1 := sub_pos.mpr hs
  have hp : 0 < ζR s := pos_of_mul_pos_right hpos hs'.le
  have h1 : (∑' n, logTerm (1 : DirichletCharacter ℂ 1) s n) = Real.log (ζR s) := by
    unfold ζR
    rw [log_riemannZeta_eq hs]
    apply tsum_congr
    intro n
    have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
    simp only [logTerm, MulChar.one_apply hu, Complex.one_re, one_mul, Real.rpow_neg n.cast_nonneg]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have he : Real.log (f s) = Real.log (s - 1) + Real.log (ζR s) :=
    Real.log_mul hs'.ne' hp.ne'
  have hb := abs_log_sum_sub_primeSum (1 : DirichletCharacter ℂ 1) hs
  rw [h1] at hb
  calc
    _ ≤ |Real.log (ζR s) - primeSum (1 : DirichletCharacter ℂ 1) s| +
        |Real.log (f s)| := by
      rw [he, ← abs_neg (Real.log (ζR s) - primeSum (1 : DirichletCharacter ℂ 1) s)]
      rw [show primeSum (1 : DirichletCharacter ℂ 1) s + Real.log (s - 1) =
          -(Real.log (ζR s) - primeSum (1 : DirichletCharacter ℂ 1) s) +
          (Real.log (s - 1) + Real.log (ζR s)) by ring]
      exact abs_add_le _ _
    _ ≤ _ := by linarith [hlog.le, hb]

open scoped BigOperators
private theorem mo86237_order_denominators {K : Type*} [Field K] [NumberField K]
    (A : Subalgebra ℤ (NumberField.RingOfIntegers K))
    (hA : Algebra.adjoin ℚ
      (Set.range fun a : A => algebraMap (NumberField.RingOfIntegers K) K a.val) = ⊤) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x : NumberField.RingOfIntegers K, (n : NumberField.RingOfIntegers K) * x ∈ A := by
  classical
  let R := NumberField.RingOfIntegers K
  let f : R →+* K := algebraMap R K
  let B : Subalgebra ℚ K :=
    { carrier := {x | ∃ n : ℕ, n ≠ 0 ∧ ∃ a : A, (n : K) * x = f a.val}
      mul_mem' := by
        rintro x y ⟨n, hn, a, ha⟩ ⟨m, hm, b, hb⟩
        refine ⟨n * m, mul_ne_zero hn hm, a * b, ?_⟩
        rw [show (a * b : A).val = a.val * b.val from rfl, map_mul, ← ha, ← hb, Nat.cast_mul]
        ring
      add_mem' := by
        rintro x y ⟨n, hn, a, ha⟩ ⟨m, hm, b, hb⟩
        let l (k : ℕ) : A := algebraMap ℤ A k
        have hcast (k : ℕ) : f (l k).val = k := by
          change f (algebraMap ℤ R (k : ℤ)) = k
          rw [map_natCast, map_natCast]
        refine ⟨n * m, mul_ne_zero hn hm, l m * a + l n * b, ?_⟩
        change ((n * m : ℕ) : K) * (x + y) =
          f ((l m).val * a.val + (l n).val * b.val)
        rw [map_add, map_mul, map_mul, hcast, hcast, ← ha, ← hb, Nat.cast_mul]
        ring
      algebraMap_mem' := by
        intro q
        refine ⟨q.den, q.den_ne_zero, algebraMap ℤ A q.num, ?_⟩
        change (q.den : K) * algebraMap ℚ K q = f (q.num : R)
        rw [show f (q.num : R) = (q.num : K) from map_intCast f _]
        have hq : algebraMap ℚ K q = (q.num : K) / (q.den : K) := by
          conv_lhs => rw [← Rat.num_div_den q, map_div₀, map_intCast, map_natCast]
        rw [hq]
        have hden : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
        rw [mul_comm, div_mul_cancel₀ _ hden] }
  have hB : B = ⊤ := by
    apply top_unique
    rw [← hA]
    apply Algebra.adjoin_le
    rintro z ⟨a, rfl⟩
    exact ⟨1, Nat.one_ne_zero, a, by
      change ((1 : ℕ) : K) * f a.val = f a.val
      simp⟩
  have hclear (x : R) : ∃ n : ℕ, n ≠ 0 ∧ (n : R) * x ∈ A := by
    have hx : f x ∈ B := by rw [hB]; trivial
    obtain ⟨n, hn, a, ha⟩ := hx
    refine ⟨n, hn, ?_⟩
    have he : (n : R) * x = a.val := by
      apply IsFractionRing.injective R K
      change f ((n : R) * x) = f a.val
      rw [map_mul, show f (n : R) = (n : K) from map_natCast f n]
      exact ha
    rw [he]
    exact a.property
  let b := Module.Free.chooseBasis ℤ R
  letI : Fintype (Module.Free.ChooseBasisIndex ℤ R) := Fintype.ofFinite _
  choose d hd0 hd using fun i => hclear (b i)
  let N := ∏ i, d i
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd0 i
  let S : Submodule ℤ R := A.toSubmodule.comap
    ((LinearMap.mul ℤ R) (N : R))
  have hb (i : Module.Free.ChooseBasisIndex ℤ R) : b i ∈ S := by
    change (N : R) * b i ∈ A
    have hdiv : d i ∣ N := Finset.dvd_prod_of_mem d (Finset.mem_univ _)
    obtain ⟨k, hk⟩ := hdiv
    rw [hk, mul_comm (d i) k, Nat.cast_mul, mul_assoc]
    exact A.mul_mem (A.natCast_mem k) (hd i)
  have hS : S = ⊤ := top_unique <| by
    rw [← b.span_eq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hb)
  refine ⟨N, hN0, fun x => ?_⟩
  have hx : x ∈ S := by rw [hS]; trivial
  exact hx

private theorem mo86237_order_residue_surjective {K : Type*} [Field K] [NumberField K]
    (S : Set (NumberField.RingOfIntegers K))
    (hS : Algebra.adjoin ℚ (algebraMap (NumberField.RingOfIntegers K) K '' S) = ⊤) :
    ∃ n : ℕ, n ≠ 0 ∧
      ∀ {p : ℕ} [Fact p.Prime] {F : Type _} [Field F]
        (f : NumberField.RingOfIntegers K →+* F) (g : ZMod p →+* F),
        Function.Surjective f → (n : ZMod p) ≠ 0 →
        (∀ x ∈ S, f x ∈ g.range) → Function.Surjective g := by
  let R := NumberField.RingOfIntegers K
  let A := Algebra.adjoin ℤ S
  have hA : Algebra.adjoin ℚ (Set.range fun a : A => algebraMap R K a.val) = ⊤ := by
    apply top_unique
    rw [← hS]
    apply Algebra.adjoin_le
    rintro z ⟨x, hx, rfl⟩
    exact Algebra.subset_adjoin ⟨⟨x, Algebra.subset_adjoin hx⟩, rfl⟩
  obtain ⟨n, hn, hclear⟩ := mo86237_order_denominators A hA
  refine ⟨n, hn, fun {p} _ {F} _ f g hf hnp hgen y => ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  let U : Subalgebra ℤ R :=
    { (g.range.comap f) with
      algebraMap_mem' := fun k => by
        refine ⟨(k : ZMod p), ?_⟩
        simp }
  have hAU : A ≤ U := Algebra.adjoin_le fun z hz => hgen z hz
  obtain ⟨a, ha⟩ : f ((n : R) * x) ∈ g.range := hAU (hclear x)
  rw [map_mul, map_natCast] at ha
  have hg0 : (n : F) ≠ 0 := by
    rw [← map_natCast g]
    exact (map_ne_zero g).mpr hnp
  refine ⟨a / (n : ZMod p), ?_⟩
  rw [map_div₀, map_natCast, ha, mul_comm, mul_div_cancel_right₀ _ hg0]

private theorem mo86237_prime_field_range {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    (g : ZMod p →+* F) (z : F) (hz : z ^ p = z) : z ∈ g.range := by
  classical
  let f : Polynomial F := Polynomial.X ^ p - Polynomial.X
  have hp := (Fact.out : p.Prime).one_lt
  have hd : f.natDegree = p := by
    unfold f
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simpa using hp
  have hf : f ≠ 0 := by
    intro he
    rw [he, Polynomial.natDegree_zero] at hd
    omega
  have hroot (x : F) (hx : x ^ p = x) : x ∈ f.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hf).mpr
    simp [f, hx]
  let B : Finset F := (Finset.univ : Finset (ZMod p)).image g
  have hsub : B ⊆ f.roots.toFinset := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    apply hroot
    rw [← map_pow, ZMod.pow_card]
  have hcard : B.card = p := by
    rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, ZMod.card]
  have hcard' : f.roots.toFinset.card ≤ B.card := by
    rw [hcard, ← hd]
    exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
  have he := Finset.eq_of_subset_of_card_le hsub hcard'
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (he ▸ hroot z hz : z ∈ B)
  exact ⟨a, ha⟩

private theorem mo86237_radical_prime_field {F : Type*} [Field F] {p ℓ : ℕ}
    [Fact p.Prime] (hℓ : ℓ ≠ 0) (hd : ℓ ∣ p - 1) (g : ZMod p →+* F)
    (z : F) (a : ZMod p) (h : z ^ ℓ = g a ^ ℓ) :
    z ∈ g.range := by
  apply mo86237_prime_field_range g
  by_cases ha : a = 0
  · have hz : z = 0 := by
      apply eq_zero_of_pow_eq_zero
      simpa [ha, zero_pow hℓ] using h
    simp [hz, zero_pow (Fact.out : p.Prime).ne_zero]
  · obtain ⟨k, hk⟩ := hd
    have hp : p = ℓ * k + 1 := by have := (Fact.out : p.Prime).one_lt; omega
    calc
      z ^ p = (z ^ ℓ) ^ k * z := by conv_lhs => rw [hp, pow_succ, pow_mul]
      _ = g (a ^ (p - 1)) * z := by rw [h, ← pow_mul, ← hk, map_pow]
      _ = z := by rw [ZMod.pow_card_sub_one_eq_one ha, map_one, one_mul]


open Ideal NumberField
open scoped NumberField

private theorem residueSplitting {K : Type*} [Field K] [NumberField K]
    (l : ℕ) (hl : l ≠ 0) (a : (𝓞 K) → ℤ)
    (S : Set (𝓞 K))
    (hS : Algebra.adjoin ℚ (algebraMap (𝓞 K) K '' S) = ⊤)
    (hgen : ∀ x ∈ S, x ^ l = (a x : 𝓞 K)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ {p : ℕ}, p.Prime → ¬p ∣ n → l ∣ p - 1 →
      (∀ x ∈ S, ∃ y : ZMod p, y ^ l = (a x : ZMod p)) →
      ∀ P : Ideal (𝓞 K), P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) →
        Ideal.absNorm P = p := by
  obtain ⟨n, hn, horder⟩ := mo86237_order_residue_surjective S hS
  refine ⟨n, hn, fun {p} hp hnp hdiv hroots P hP => ?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  let q : Ideal ℤ := Ideal.span {(p : ℤ)}
  letI : q.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  letI : P.IsPrime := hP.1
  letI : P.LiesOver q := hP.2
  letI : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P q
  letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  letI : CharP (ℤ ⧸ q) p := ringChar.of_eq (Int.ringChar_idealQuot p)
  let f : 𝓞 K →+* (𝓞 K ⧸ P) := Ideal.Quotient.mk P
  let g : ZMod p →+* (𝓞 K ⧸ P) :=
    (algebraMap (ℤ ⧸ q) (𝓞 K ⧸ P)).comp (ZMod.castHom (dvd_refl p) (ℤ ⧸ q))
  have hg : Function.Surjective g := by
    refine horder f g Ideal.Quotient.mk_surjective ?_ ?_
    · exact (ZMod.natCast_eq_zero_iff n p).not.mpr hnp
    · intro x hx
      obtain ⟨y, hy⟩ := hroots x hx
      apply mo86237_radical_prime_field hl hdiv g (f x) y
      rw [← map_pow, hgen x hx, map_intCast, ← map_intCast g, ← hy, map_pow]
  rw [Ideal.absNorm_apply]
  change Nat.card (𝓞 K ⧸ P) = p
  rw [← Nat.card_congr (Equiv.ofBijective g ⟨g.injective, hg⟩), Nat.card_eq_fintype_card, ZMod.card]

private theorem splitPrimesOfFullResidueDegree {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] {p : ℕ} (hp : p.Prime) (hd : ¬(p : ℤ) ∣ discr K)
    (h : ∀ P : Ideal (𝓞 K), P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) →
      Ideal.absNorm P = p) :
    ∃ V : Finset (Ideal (𝓞 K)), V.card = Module.finrank ℚ K ∧
      ∀ P ∈ V, P ≠ ⊥ ∧ P.IsPrime ∧ Ideal.absNorm P = p := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let q : Ideal ℤ := Ideal.span {(p : ℤ)}
  letI : q.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hq : q ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hp.ne_zero)
  let G := Gal(K/ℚ)
  letI : Finite G := inferInstanceAs (Finite Gal(K/ℚ))
  letI : Group G := inferInstanceAs (Group Gal(K/ℚ))
  obtain ⟨⟨P, hP⟩⟩ := (inferInstance : Nonempty (q.primesOver (𝓞 K)))
  letI : P.IsPrime := hP.1
  letI : P.LiesOver q := hP.2
  have hs : P.inertiaDeg ℤ = 1 := by
    have hh := Ideal.pow_inertiaDeg p P
    rw [h P hP] at hh
    exact Nat.pow_right_injective hp.one_lt (hh.trans (pow_one p).symm)
  have hunr := (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp hp)).mp hd
  have he := hunr.ramificationIdx_eq_one (inferInstance : P.LiesOver q)
  have hc := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn q (𝓞 K) Gal(K/ℚ)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx q P Gal(K/ℚ),
    Ideal.inertiaDegIn_eq_inertiaDeg q P Gal(K/ℚ), he, hs, mul_one, mul_one,
    IsGalois.card_aut_eq_finrank] at hc
  let V := (Algebra.QuasiFinite.finite_primesOver q (S := 𝓞 K)).toFinset
  refine ⟨V, ?_, ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ (Algebra.QuasiFinite.finite_primesOver q (S := 𝓞 K))] at hc
    exact hc
  · intro J hJ
    have hJ' : J ∈ q.primesOver (𝓞 K) := by simpa [V] using hJ
    letI : J.IsPrime := hJ'.1
    letI : J.LiesOver q := hJ'.2
    exact ⟨fun hz => hq (by simpa [hz] using (Ideal.over_def J q)), hJ'.1, h J hJ'⟩


private theorem mo86237_cyclic_determinant {G R : Type*} [Group G] [CommRing R]
    (H : Subgroup G) [IsCyclic H] (f : G →* Multiplicative (R × R))
    {x y : G} (hx : x ∈ H) (hy : y ∈ H) :
    (f x).toAdd.1 * (f y).toAdd.2 - (f x).toAdd.2 * (f y).toAdd.1 = 0 := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic H)
  have hz (u : H) : u ∈ Subgroup.zpowers g := by rw [hg]; trivial
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hz ⟨x, hx⟩)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hz ⟨y, hy⟩)
  have ex : (g : G) ^ m = x := congrArg Subtype.val hm
  have ey : (g : G) ^ n = y := congrArg Subtype.val hn
  rw [← ex, ← ey]
  simp only [map_zpow]
  change (m • (f g).toAdd.1) * (n • (f g).toAdd.2) -
    (m • (f g).toAdd.2) * (n • (f g).toAdd.1) = 0
  simp only [zsmul_eq_mul]
  ring

open OMA.S_mo_86237 Filter

private def mo86237_character {K : Type*} [CommMonoid K] (a b : ℤ) :
    TorusPoints K →* Kˣ :=
  ((zpowGroupHom a).comp (MonoidHom.fst Kˣ Kˣ)) *
    ((zpowGroupHom b).comp (MonoidHom.snd Kˣ Kˣ))

private theorem mo86237_character_eq {K : Type*} [CommMonoid K] (a b : ℤ)
    (x : TorusPoints K) :
    mo86237_character a b x = x.1 ^ a * x.2 ^ b := rfl

private theorem mo86237_character_subgroup (Γ : Subgroup (TorusPoints ℚ))
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hΓ : ∀ x : Γ, x.val.1 ^ a * x.val.2 ^ b = 1) :
    ∃ H : Subgroup (TorusPoints (AlgebraicClosure ℚ)),
      H ≠ ⊤ ∧ IsAlgebraicSubgroup H ∧ ∀ x : Γ, geometricPoint x.val ∈ H := by
  let f : TorusPoints (AlgebraicClosure ℚ) →* (AlgebraicClosure ℚ)ˣ :=
    mo86237_character a b
  let H := f.ker
  have hUnit (z : ℤ) (hz : z ≠ 0) :
      (Units.mk0 (2 : AlgebraicClosure ℚ) (by norm_num)) ^ z ≠ 1 := by
    intro he
    have hu := congrArg Units.val he
    rw [Units.val_zpow_eq_zpow_val] at hu
    change (2 : AlgebraicClosure ℚ) ^ z = 1 at hu
    have hq : (2 : ℚ) ^ z = 1 := by
      apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
      simpa only [map_zpow₀, map_ofNat, map_one] using hu
    exact hz <| zpow_right_injective₀ (show (0 : ℚ) < 2 by norm_num) (by norm_num)
      (hq.trans (zpow_zero _).symm)
  refine ⟨H, ?_, ?_, ?_⟩
  · intro ht
    let u := Units.mk0 (2 : AlgebraicClosure ℚ) (by norm_num)
    rcases hab with ha | hb
    · have h : (u, 1) ∈ H := ht.symm ▸ Subgroup.mem_top _
      exact hUnit a ha (by simpa [H, f, mo86237_character_eq] using h)
    · have h : (1, u) ∈ H := ht.symm ▸ Subgroup.mem_top _
      exact hUnit b hb (by simpa [H, f, mo86237_character_eq] using h)
  · let P : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.X 0 ^ a.toNat * MvPolynomial.X 1 ^ b.toNat -
        MvPolynomial.X 0 ^ (-a).toNat * MvPolynomial.X 1 ^ (-b).toNat
    refine ⟨Ideal.span {P}, fun x => ?_⟩
    change _ ↔ ∀ p ∈ Ideal.span {P}, MvPolynomial.aeval ![x.1.val, x.2.val] p = 0
    have hzero :
        (∀ p ∈ Ideal.span {P}, MvPolynomial.aeval ![x.1.val, x.2.val] p = 0) ↔
          MvPolynomial.aeval ![x.1.val, x.2.val] P = 0 := by
      constructor
      · exact fun h => h P (Ideal.subset_span (by simp))
      · intro h p hp
        have hspan : Ideal.span {P} ≤
            RingHom.ker (MvPolynomial.aeval ![x.1.val, x.2.val]).toRingHom :=
          (Ideal.span_singleton_le_iff_mem _).mpr h
        exact hspan hp
    rw [hzero]
    change f x = 1 ↔ _
    rw [show f x = x.1 ^ a * x.2 ^ b from mo86237_character_eq a b x]
    have hsplit (z : ℤ) (u : (AlgebraicClosure ℚ)ˣ) :
        u ^ z = u ^ z.toNat / u ^ (-z).toNat := by
      conv_lhs => rw [← Int.toNat_sub_toNat_neg z, zpow_sub, zpow_natCast, zpow_natCast]
      rw [div_eq_mul_inv]
    rw [hsplit a, hsplit b, div_mul_div_comm, div_eq_one]
    simp only [P, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_zero]
    constructor
    · intro h
      simpa using congrArg Units.val h
    · intro h
      apply Units.ext
      simpa using h
  · intro x
    change f (geometricPoint x.val) = 1
    rw [show f (geometricPoint x.val) =
      (geometricPoint x.val).1 ^ a * (geometricPoint x.val).2 ^ b from
        mo86237_character_eq a b _]
    let m := Units.map (algebraMap ℚ (AlgebraicClosure ℚ)).toMonoidHom
    change m x.val.1 ^ a * m x.val.2 ^ b = 1
    rw [← map_zpow, ← map_zpow, ← map_mul, hΓ x, map_one]

private abbrev Mo86237Prime := {p : ℕ // p.Prime}

private def mo86237_val (p : Mo86237Prime) : ℚˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (padicValRat p.val u.val)
  map_one' := by
    change padicValRat p.val 1 = 0
    exact padicValRat.one
  map_mul' u v := by
    let hPrime : Fact p.val.Prime := ⟨p.property⟩
    change padicValRat p.val (u.val * v.val) = padicValRat p.val u.val + padicValRat p.val v.val
    exact padicValRat.mul (Units.ne_zero u) (Units.ne_zero v)

private theorem mo86237_valuation_detect (u : ℚˣ)
    (hu : ∀ p : Mo86237Prime, (mo86237_val p u).toAdd = 0) : u ^ (2 : ℤ) = 1 := by
  let q : ℚ := u.val
  let n : ℕ := q.num.natAbs
  have hql : q ≠ 0 := Units.ne_zero u
  have hn : n ≠ 0 := by
    intro hz
    exact hql (Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp hz))
  have hd : q.den ≠ 0 := Rat.den_ne_zero q
  have hqabs : |q| = (n : ℚ) / q.den := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (q.den : ℚ))]
    congr 1
    rw [show (n : ℚ) = ((n : ℤ) : ℚ) by norm_cast]
    simp only [n, Int.natCast_natAbs, Int.cast_abs]
  have hfac : n.factorization = q.den.factorization := by
    ext p
    by_cases hp : p.Prime
    · let hPrime : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      have hv : padicValRat p q = 0 := hu ⟨p, hp⟩
      have ha : padicValRat p |q| = 0 := by
        rcases le_or_gt 0 q with hq | hq
        · rwa [abs_of_nonneg hq]
        · rwa [abs_of_neg hq, padicValRat.neg]
      rw [hqabs, padicValRat.div (by exact_mod_cast hn) (by exact_mod_cast hd),
        padicValRat.of_nat, padicValRat.of_nat] at ha
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have heq : n = q.den := Nat.factorization_inj hn hd hfac
  have habs : |q| = 1 := by
    rw [hqabs, heq, div_self (by exact_mod_cast hd)]
  apply Units.ext
  change (↑(u ^ (2 : ℤ)) : ℚ) = 1
  rw [Units.val_zpow_eq_zpow_val]
  change q ^ (2 : ℤ) = 1
  rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, ← sq_abs, habs, one_pow]

private theorem mo86237_pencil_pivot {I : Type*} (a b c d : I → ℤ)
    (hdet : ∀ i, a i * d i - b i * c i = 0)
    (hpolar : ∀ i j, a i * d j + d i * a j - b i * c j - c i * b j = 0)
    (i : I) (hai : a i ≠ 0) :
    (∀ j, a i * b j = b i * a j ∧ a i * d j = b i * c j) ∨
    (∀ j, a i * c j = c i * a j ∧ a i * d j = c i * b j) := by
  let B (j : I) := a i * b j - b i * a j
  let C (j : I) := a i * c j - c i * a j
  have hBC (j : I) : B j * C j = 0 := by
    dsimp [B, C]
    linear_combination -(a i)^2 * hdet j + a i * a j * hpolar i j - (a j)^2 * hdet i
  have hmix (j k : I) : B j * C k + C j * B k = 0 := by
    dsimp [B, C]
    linear_combination -(a i)^2 * hpolar j k + a i * a j * hpolar i k +
      a i * a k * hpolar i j - 2 * a j * a k * hdet i
  by_cases hb : ∀ j, B j = 0
  · left
    intro j
    have h₁ : a i * b j - b i * a j = 0 := hb j
    refine ⟨sub_eq_zero.mp h₁, ?_⟩
    apply mul_left_cancel₀ hai
    linear_combination a i * hpolar i j - a j * hdet i + c i * h₁
  · right
    push Not at hb
    obtain ⟨k, hk⟩ := hb
    have hck : C k = 0 := (mul_eq_zero.mp (hBC k)).resolve_left hk
    intro j
    have hcj : C j = 0 := by
      have hh := hmix k j
      rw [hck, zero_mul, add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left hk
    have h₁ : a i * c j - c i * a j = 0 := hcj
    refine ⟨sub_eq_zero.mp h₁, ?_⟩
    apply mul_left_cancel₀ hai
    linear_combination a i * hpolar i j - a j * hdet i + b i * h₁

private def mo86237_valPoint (p : Mo86237Prime) :
    TorusPoints ℚ →* Multiplicative (ℤ × ℤ) where
  toFun x := Multiplicative.ofAdd
    ((mo86237_val p x.1).toAdd, (mo86237_val p x.2).toAdd)
  map_one' := by
    change ((mo86237_val p 1).toAdd, (mo86237_val p 1).toAdd) = (0, 0)
    simp
  map_mul' x y := by
    change ((mo86237_val p (x.1 * y.1)).toAdd, (mo86237_val p (x.2 * y.2)).toAdd) =
      ((mo86237_val p x.1).toAdd, (mo86237_val p x.2).toAdd) +
      ((mo86237_val p y.1).toAdd, (mo86237_val p y.2).toAdd)
    simp only [map_mul]
    rfl

private def mo86237_det (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

private def mo86237_singular (x y : TorusPoints ℚ) : Prop :=
  (∀ p : Mo86237Prime, mo86237_det (mo86237_valPoint p x).toAdd
    (mo86237_valPoint p y).toAdd = 0) ∧
  (∀ p q : Mo86237Prime,
    mo86237_det ((mo86237_valPoint p x).toAdd + (mo86237_valPoint q x).toAdd)
      ((mo86237_valPoint p y).toAdd + (mo86237_valPoint q y).toAdd) = 0)

private theorem mo86237_square_relation (u v : ℚˣ) (m n : ℤ)
    (h : ∀ p : Mo86237Prime,
      m * (mo86237_val p u).toAdd + n * (mo86237_val p v).toAdd = 0) :
    ((u ^ m * v ^ n) : ℚˣ) ^ (2 : ℤ) = 1 := by
  apply mo86237_valuation_detect
  intro p
  rw [map_mul, map_zpow, map_zpow]
  change m • (mo86237_val p u).toAdd + n • (mo86237_val p v).toAdd = 0
  simpa [zsmul_eq_mul] using h p

private theorem mo86237_of_singular (Γ : Subgroup (TorusPoints ℚ))
    (e : Multiplicative (ℤ × ℤ) ≃* Γ)
    (h : mo86237_singular (e (Multiplicative.ofAdd (1, 0))).val
      (e (Multiplicative.ofAdd (0, 1))).val) :
    ∃ H : Subgroup (TorusPoints (AlgebraicClosure ℚ)),
      H ≠ ⊤ ∧ IsAlgebraicSubgroup H ∧ ∀ x : Γ, geometricPoint x.val ∈ H := by
  let X : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (1, 0)
  let Y : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (0, 1)
  let x := e X
  let y := e Y
  have hgen (u : Γ) : ∃ m n : ℤ, u = x ^ m * y ^ n := by
    let w := (e.symm u).toAdd
    refine ⟨w.1, w.2, e.symm.injective ?_⟩
    simp only [map_mul, map_zpow, x, y, MulEquiv.symm_apply_apply]
    change w = w.1 • ((1, 0) : ℤ × ℤ) + w.2 • ((0, 1) : ℤ × ℤ)
    ext <;> simp [Prod.smul_mk]
  have hindep (m n : ℤ) (he : (x ^ m * y ^ n) ^ (2 : ℤ) = 1) : m = 0 ∧ n = 0 := by
    have hh := congrArg e.symm he
    simp only [map_zpow, map_mul, map_one, x, y, MulEquiv.symm_apply_apply] at hh
    change (2 : ℤ) • (m • ((1, 0) : ℤ × ℤ) + n • ((0, 1) : ℤ × ℤ)) = (0, 0) at hh
    have h₁ := congrArg Prod.fst hh
    have h₂ := congrArg Prod.snd hh
    simp [Prod.smul_mk] at h₁ h₂
    omega
  have hker (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0)
      (hx : x.val.1 ^ m * x.val.2 ^ n = 1) (hy : y.val.1 ^ m * y.val.2 ^ n = 1) :
      ∃ H : Subgroup (TorusPoints (AlgebraicClosure ℚ)),
        H ≠ ⊤ ∧ IsAlgebraicSubgroup H ∧ ∀ t : Γ, geometricPoint t.val ∈ H := by
    apply mo86237_character_subgroup Γ m n hmn
    intro u
    obtain ⟨s, t, rfl⟩ := hgen u
    let f := (mo86237_character m n).comp Γ.subtype
    change f (x ^ s * y ^ t) = 1
    rw [map_mul, map_zpow, map_zpow, show f x = 1 from hx, show f y = 1 from hy]
    simp
  let a (p : Mo86237Prime) := (mo86237_val p x.val.1).toAdd
  let b (p : Mo86237Prime) := (mo86237_val p y.val.1).toAdd
  let c (p : Mo86237Prime) := (mo86237_val p x.val.2).toAdd
  let d (p : Mo86237Prime) := (mo86237_val p y.val.2).toAdd
  have hdet (i : Mo86237Prime) : a i * d i - b i * c i = 0 := by
    have hi := h.1 i
    change a i * d i - c i * b i = 0 at hi
    simpa only [mul_comm (c i) (b i)] using hi
  have hpolar (i j : Mo86237Prime) : a i * d j + d i * a j - b i * c j - c i * b j = 0 := by
    have hij := h.2 i j
    change (a i + a j) * (d i + d j) - (c i + c j) * (b i + b j) = 0 at hij
    linear_combination hij - hdet i - hdet j
  by_cases ha : ∃ i : Mo86237Prime, a i ≠ 0
  · obtain ⟨i, hi⟩ := ha
    rcases mo86237_pencil_pivot a b c d hdet hpolar i hi with hcol | hrow
    · have h₁ : (x.val.1 ^ (-b i) * y.val.1 ^ a i) ^ (2 : ℤ) = 1 := by
        apply mo86237_square_relation
        intro j
        linear_combination (hcol j).1
      have h₂ : (x.val.2 ^ (-b i) * y.val.2 ^ a i) ^ (2 : ℤ) = 1 := by
        apply mo86237_square_relation
        intro j
        linear_combination (hcol j).2
      have hs : (x ^ (-b i) * y ^ a i) ^ (2 : ℤ) = 1 := by
        apply Subtype.ext
        exact Prod.ext h₁ h₂
      exact False.elim (hi (hindep _ _ hs).2)
    · apply hker (2 * (-c i)) (2 * a i) (Or.inr (mul_ne_zero (by norm_num) hi))
      · have he : (x.val.1 ^ (-c i) * x.val.2 ^ a i) ^ (2 : ℤ) = 1 := by
          apply mo86237_square_relation
          intro j
          linear_combination (hrow j).1
        simpa only [mul_zpow, ← zpow_mul, mul_comm (2 : ℤ)] using he
      · have he : (y.val.1 ^ (-c i) * y.val.2 ^ a i) ^ (2 : ℤ) = 1 := by
          apply mo86237_square_relation
          intro j
          linear_combination (hrow j).2
        simpa only [mul_zpow, ← zpow_mul, mul_comm (2 : ℤ)] using he
  · have ha' (i : Mo86237Prime) : a i = 0 := by
      by_contra hn
      exact ha ⟨i, hn⟩
    have hx : x.val.1 ^ (2 : ℤ) = 1 := mo86237_valuation_detect _ ha'
    have hc : ∃ i : Mo86237Prime, c i ≠ 0 := by
      by_contra hall
      have hc' (i : Mo86237Prime) : c i = 0 := by
        by_contra hn
        exact hall ⟨i, hn⟩
      have hs : (x ^ (1 : ℤ) * y ^ (0 : ℤ)) ^ (2 : ℤ) = 1 := by
        rw [zpow_one, zpow_zero, mul_one]
        apply Subtype.ext
        exact Prod.ext hx (mo86237_valuation_detect _ hc')
      exact one_ne_zero (hindep _ _ hs).1
    obtain ⟨i, hi⟩ := hc
    have hbi : b i = 0 := by
      have hh := hdet i
      rw [ha', zero_mul, zero_sub, neg_eq_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_right hi
    have hb' (j : Mo86237Prime) : b j = 0 := by
      have hh := hpolar i j
      rw [ha', ha', zero_mul, mul_zero, hbi, zero_mul,
        add_zero, sub_zero, zero_sub, neg_eq_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left hi
    apply hker 2 0 (Or.inl (by norm_num))
    · simpa only [zpow_zero, mul_one] using hx
    · simpa only [zpow_zero, mul_one] using mo86237_valuation_detect y.val.1 hb'

private def mo86237_product_hom {U R : Type*} [Group U] [AddGroup R]
    (χ : U →* Multiplicative R) : U × U →* Multiplicative (R × R) where
  toFun x := Multiplicative.ofAdd ((χ x.1).toAdd, (χ x.2).toAdd)
  map_one' := by
    change ((χ 1).toAdd, (χ 1).toAdd) = (0, 0)
    simp
  map_mul' x y := by
    change ((χ (x.1 * y.1)).toAdd, (χ (x.2 * y.2)).toAdd) =
      ((χ x.1).toAdd, (χ x.2).toAdd) + ((χ y.1).toAdd, (χ y.2).toAdd)
    simp only [map_mul]
    rfl

private theorem mo86237_exists_log {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hd : ℓ ∣ p - 1) :
    ∃ χ : (ZMod p)ˣ →* Multiplicative (ZMod ℓ),
      ∀ a : (ZMod p)ˣ, χ a = 1 ↔ ∃ b : (ZMod p)ˣ, b ^ ℓ = a := by
  let hPrime : Fact p.Prime := ⟨hp⟩
  let hPrime' : Fact ℓ.Prime := ⟨hℓ⟩
  have hc : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hfull : Subgroup.zpowers g = ⊤ := top_unique fun a _ => hg a
  have hgo : orderOf g = Nat.card (ZMod p)ˣ := by
    rw [← Nat.card_zpowers, hfull]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  let t : Multiplicative (ZMod ℓ) := Multiplicative.ofAdd 1
  have hroot : t ^ Nat.card (ZMod p)ˣ = 1 := by
    change (Nat.card (ZMod p)ˣ) • (1 : ZMod ℓ) = 0
    rw [nsmul_eq_mul, mul_one, hc]
    obtain ⟨k, hk⟩ := hd
    rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have ht : orderOf t ∣ orderOf g := by
    rw [hgo]
    exact orderOf_dvd_of_pow_eq_one hroot
  let χ : (ZMod p)ˣ →* Multiplicative (ZMod ℓ) := monoidHomOfForallMemZpowers hg ht
  have hgen : χ g = t := monoidHomOfForallMemZpowers_apply_gen hg ht
  have log_pow (m : ℤ) : (χ (g ^ m)).toAdd = (m : ZMod ℓ) := by
    rw [map_zpow, hgen]
    change m • (1 : ZMod ℓ) = (m : ZMod ℓ)
    simp
  refine ⟨χ, fun a => ?_⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
  subst a
  constructor
  · intro hm
    have hz : (m : ZMod ℓ) = 0 := (log_pow m).symm.trans (congrArg Multiplicative.toAdd hm)
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m ℓ).mp hz
    refine ⟨g ^ k, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, hk, mul_comm k]
  · rintro ⟨b, hb⟩
    rw [← hb, map_pow]
    change ℓ • (χ b).toAdd = (0 : ZMod ℓ)
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem mo86237_det_kernel {F : Type*} [Field F] {a b c d : F}
    (h : a * d - c * b = 0) :
    ∃ i j : F, (i ≠ 0 ∨ j ≠ 0) ∧ i * a + j * b = 0 ∧ i * c + j * d = 0 := by
  by_cases ha : a = 0
  · by_cases hc : c = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha], by simp [hc]⟩
    · exact ⟨-d, c, Or.inr hc, by linear_combination -h, by ring⟩
  · exact ⟨-b, a, Or.inr ha, by ring, by linear_combination h⟩

private theorem mo86237_weighted_lower {f w : ℕ → ℝ} {C : ℝ}
    (h : ∀ n : ℕ, -C ≤ ∑ i ∈ Finset.range n, f i)
    (hw : Antitone w) (hpos : ∀ n, 0 ≤ w n) (n : ℕ) :
    -C * w 0 ≤ ∑ i ∈ Finset.range n, f i * w i := by
  let F (k : ℕ) := ∑ i ∈ Finset.range k, f i
  let G (k : ℕ) := ∑ i ∈ Finset.range k, f i * w i
  have step (k : ℕ) : -C * (w 0 - w k) ≤ G k - F k * w k := by
    induction k with
    | zero => simp [F, G]
    | succ k ih =>
      have hnext := mul_le_mul_of_nonneg_right (h (k + 1))
        (sub_nonneg.mpr (hw (Nat.le_succ k)))
      change -C * (w k - w (k + 1)) ≤ F (k + 1) * (w k - w (k + 1)) at hnext
      have hF : F (k + 1) = F k + f k := Finset.sum_range_succ ..
      have hG : G (k + 1) = G k + f k * w k := Finset.sum_range_succ ..
      rw [hF] at hnext
      rw [hF, hG]
      nlinarith only [ih, hnext]
  have hlast := mul_le_mul_of_nonneg_right (h n) (hpos n)
  change -C * w n ≤ F n * w n at hlast
  change -C * w 0 ≤ G n
  nlinarith only [step n, hlast]

private noncomputable def mo86237_initial_count (S : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact (((Finset.range n).filter (fun p => p.Prime ∧ p ∈ S)).card : ℝ)

private theorem mo86237_count_all (n : ℕ) :
    mo86237_initial_count Set.univ n = Nat.primeCounting' n := by
  classical
  unfold mo86237_initial_count
  simp only [Set.mem_univ, and_true]
  rw [← Nat.primesBelow_card_eq_primeCounting']
  rfl

private theorem mo86237_positive_density_lower {S : Set ℕ} (h : HasPositivePrimeDensity S) :
    ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ,
      c * mo86237_initial_count Set.univ n - C ≤ mo86237_initial_count S n := by
  obtain ⟨d, hd, ht⟩ := h
  let c := d / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hcd : c < d := by dsimp [c]; linarith
  have hr : ∀ᶠ n in atTop,
      c < mo86237_initial_count S (n + 3) / (Nat.primeCounting (n + 2) : ℝ) :=
    (tendsto_order.mp ht).1 c hcd
  obtain ⟨N, hN⟩ := eventually_atTop.mp hr
  refine ⟨c, c * ((N + 3 : ℕ) : ℝ), hc, ?_⟩
  intro n
  by_cases hn : N + 3 ≤ n
  · have hh := hN (n - 3) (by omega)
    rw [show n - 3 + 3 = n by omega] at hh
    have hPos : 0 < (Nat.primeCounting (n - 3 + 2) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (fun hz => by
        have hlt := Nat.primeCounting_eq_zero_iff.mp hz
        omega)
    have hle := (lt_div_iff₀ hPos).mp hh
    have hall : mo86237_initial_count Set.univ n = Nat.primeCounting (n - 3 + 2) := by
      rw [mo86237_count_all, Nat.primeCounting_eq_primeCounting'_succ]
      congr 2
      omega
    rw [hall]
    have hC : 0 ≤ c * ((N + 3 : ℕ) : ℝ) := by positivity
    linarith
  · have hn' : mo86237_initial_count Set.univ n ≤ ((N + 3 : ℕ) : ℝ) := by
      rw [mo86237_count_all, ← Nat.primesBelow_card_eq_primeCounting']
      have hb : n.primesBelow ⊆ Finset.range n := by
        intro p hp
        exact Finset.mem_range.mpr (Nat.lt_of_mem_primesBelow hp)
      have hcard := Finset.card_le_card hb
      rw [Finset.card_range] at hcard
      exact_mod_cast hcard.trans (show n ≤ N + 3 by omega)
    have hh := mul_le_mul_of_nonneg_left hn' hc.le
    have hS : 0 ≤ mo86237_initial_count S n := by unfold mo86237_initial_count; positivity
    linarith

private noncomputable def mo86237_prime_indicator (S : Set ℕ) (p : ℕ) : ℝ := by
  classical
  exact if p.Prime ∧ p ∈ S then 1 else 0

private theorem mo86237_count_eq_sum (S : Set ℕ) (n : ℕ) :
    mo86237_initial_count S n = ∑ i ∈ Finset.range n, mo86237_prime_indicator S i := by
  classical
  unfold mo86237_initial_count mo86237_prime_indicator
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
    (Finset.sum_filter (s := Finset.range n) (p := fun p => p.Prime ∧ p ∈ S)
      (f := fun _ => (1 : ℝ)))

private theorem mo86237_weighted_positive_density {S : Set ℕ} (h : HasPositivePrimeDensity S) :
    ∃ c C : ℝ, 0 < c ∧ ∀ w : ℕ → ℝ, Antitone w → (∀ n, 0 ≤ w n) → ∀ n : ℕ,
      c * (∑ i ∈ Finset.range n, mo86237_prime_indicator Set.univ i * w i) - C * w 0 ≤
        ∑ i ∈ Finset.range n, mo86237_prime_indicator S i * w i := by
  obtain ⟨c, C, hc, hcount⟩ := mo86237_positive_density_lower h
  refine ⟨c, C, hc, fun w hw hp n => ?_⟩
  let f (i : ℕ) := mo86237_prime_indicator S i - c * mo86237_prime_indicator Set.univ i
  have hf (k : ℕ) : -C ≤ ∑ i ∈ Finset.range k, f i := by
    have hh := hcount k
    simp only [mo86237_count_eq_sum] at hh
    simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hh := mo86237_weighted_lower hf hw hp n
  simp only [f, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hh
  linarith
private noncomputable def mo86237_weight (s : ℝ) (n : ℕ) : ℝ :=
  ((max n 1 : ℕ) : ℝ) ^ (-s)

private noncomputable def mo86237_prime_sum (S : Set ℕ) (s : ℝ) : ℝ :=
  ∑' n : ℕ, mo86237_prime_indicator S n * mo86237_weight s n

private theorem mo86237_summable_prime_sum (S : Set ℕ) {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ => mo86237_prime_indicator S n * mo86237_weight s n := by
  classical
  have hterm (n : ℕ) :
      mo86237_prime_indicator S n * mo86237_weight s n =
        mo86237_prime_indicator S n * (n : ℝ) ^ (-s) := by
    by_cases h : n.Prime ∧ n ∈ S
    · simp [mo86237_weight, max_eq_left h.1.one_lt.le]
    · simp [mo86237_prime_indicator, h]
  simp only [hterm]
  refine Summable.of_nonneg_of_le (f := fun n : ℕ => (n : ℝ) ^ (-s)) ?_ ?_
    (Real.summable_nat_rpow.mpr (by linarith))
  · intro n
    unfold mo86237_prime_indicator
    split <;> positivity
  · intro n
    unfold mo86237_prime_indicator
    (split <;> simp; positivity)

private theorem mo86237_weight_antitone {s : ℝ} (hs : 0 ≤ s) :
    Antitone (mo86237_weight s) := by
  intro i j hij
  unfold mo86237_weight
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  apply inv_anti₀ (by positivity)
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast max_le_max_right 1 hij) hs

private theorem mo86237_prime_sum_atTop :
    Tendsto (mo86237_prime_sum Set.univ) (nhdsWithin 1 (Set.Ioi 1)) atTop := by
  classical
  have hterms (n : ℕ) : mo86237_prime_indicator Set.univ n * mo86237_weight 1 n =
      ({p | Nat.Prime p} : Set ℕ).indicator (fun k : ℕ => 1 / (k : ℝ)) n := by
    by_cases hn : n.Prime
    · simp [mo86237_prime_indicator, hn, mo86237_weight, max_eq_left hn.one_lt.le,
        Real.rpow_neg_one, one_div, Set.indicator_of_mem]
    · simp [mo86237_prime_indicator, hn, Set.indicator_of_notMem]
  have hdiv :
      Tendsto (fun n => ∑ i ∈ Finset.range n, mo86237_prime_indicator Set.univ i *
        mo86237_weight 1 i) atTop atTop := by
    simp only [hterms]
    apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => ?_)).mp
      not_summable_one_div_on_primes
    exact Set.indicator_nonneg (fun i _ => by positivity) n
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨n, hn⟩ := eventually_atTop.mp (tendsto_atTop.mp hdiv (b + 1))
  have hbase : b < ∑ i ∈ Finset.range n, mo86237_prime_indicator Set.univ i *
      mo86237_weight 1 i := by
    have := hn n le_rfl
    linarith
  have hcont : Continuous (fun s : ℝ => ∑ i ∈ Finset.range n,
      mo86237_prime_indicator Set.univ i * mo86237_weight s i) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul ((Real.continuous_const_rpow (by positivity)).comp continuous_neg)
  have he := (tendsto_order.mp (hcont.continuousAt (x := (1 : ℝ)))).1 b hbase
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)] with s hnear hs
  exact hnear.le.trans <| (mo86237_summable_prime_sum Set.univ hs).sum_le_tsum _
    (fun i _ => mul_nonneg (by unfold mo86237_prime_indicator; split <;> positivity)
      (by unfold mo86237_weight; positivity))

private theorem mo86237_positive_density_weighted {S : Set ℕ}
    (h : HasPositivePrimeDensity S) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1),
        c ≤ mo86237_prime_sum S s / mo86237_prime_sum Set.univ s := by
  obtain ⟨c, C, hc, hcmp⟩ := mo86237_weighted_positive_density h
  refine ⟨c / 2, by positivity, ?_⟩
  have hlarge := tendsto_atTop.mp mo86237_prime_sum_atTop (max 1 (2 * C / c))
  filter_upwards [hlarge, self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)] with s hs h₁
  have hw (n : ℕ) : 0 ≤ mo86237_weight s n := by unfold mo86237_weight; positivity
  have hlimit₁ := (mo86237_summable_prime_sum Set.univ h₁).hasSum.tendsto_sum_nat
  have hlimit₂ := (mo86237_summable_prime_sum S h₁).hasSum.tendsto_sum_nat
  have hbound := le_of_tendsto_of_tendsto' ((hlimit₁.const_mul c).sub_const
    (C * mo86237_weight s 0)) hlimit₂
    (hcmp _ (mo86237_weight_antitone (lt_trans zero_lt_one (show 1 < s from h₁)).le) hw)
  change c * mo86237_prime_sum Set.univ s - C * mo86237_weight s 0 ≤
    mo86237_prime_sum S s at hbound
  have hd0 : 0 < mo86237_prime_sum Set.univ s := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hs)
  have hC := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hs)
  apply (le_div_iff₀ hd0).mpr
  simp [mo86237_weight] at hbound
  nlinarith only [hC, hbound]

private theorem mo86237_prime_sum_mono {S T : Set ℕ} (h : S ⊆ T) {s : ℝ} (hs : 1 < s) :
    mo86237_prime_sum S s ≤ mo86237_prime_sum T s := by
  apply Summable.tsum_mono (mo86237_summable_prime_sum S hs)
    (mo86237_summable_prime_sum T hs)
  intro n
  apply mul_le_mul_of_nonneg_right _ (by unfold mo86237_weight; positivity)
  classical
  unfold mo86237_prime_indicator
  by_cases hn : n.Prime ∧ n ∈ S
  · have hn' : n.Prime ∧ n ∈ T := ⟨hn.1, h hn.2⟩
    simp [hn, hn']
  · rw [if_neg hn]
    split <;> positivity

private theorem total_prime_sum_eq (s : ℝ) :
    mo86237_prime_sum Set.univ s = primeSum (1 : DirichletCharacter ℂ 1) s := by
  unfold mo86237_prime_sum primeSum
  apply tsum_congr
  intro n
  by_cases hn : n.Prime
  · have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
    simp [mo86237_prime_indicator, mo86237_weight, primeTerm, hn, MulChar.one_apply hu,
      max_eq_left hn.one_lt.le]
  · simp [mo86237_prime_indicator, primeTerm, hn]

private def mo86237_progression (m : ℕ) : Set ℕ := {p | m ∣ p - 1}

private theorem progression_prime_sum_eq (s : ℝ) (m : ℕ) :
    mo86237_prime_sum (mo86237_progression m) s =
      ∑' n : ℕ, if n.Prime ∧ (n : ZMod m) = 1 then (n : ℝ) ^ (-s) else 0 := by
  unfold mo86237_prime_sum
  apply tsum_congr
  intro n
  by_cases hn : n.Prime
  · have h : (n : ZMod m) = 1 ↔ m ∣ n - 1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
        Nat.modEq_iff_dvd' hn.one_lt.le]
    simp only [mo86237_prime_indicator, mo86237_weight, mo86237_progression, mem_setOf_eq, hn,
      true_and, h, max_eq_left hn.one_lt.le]
    split <;> simp
  · simp [mo86237_prime_indicator, hn]

private theorem progression_limit {m : ℕ} (hm : 0 < m) :
    Tendsto (fun s => mo86237_prime_sum (mo86237_progression m) s / mo86237_prime_sum Set.univ s)
      (nhdsWithin 1 (Ioi 1)) (𝓝 (1 / (m.totient : ℝ))) := by
  letI : NeZero m := ⟨hm.ne'⟩
  have hd : Tendsto (primeSum (1 : DirichletCharacter ℂ 1)) (nhdsWithin 1 (Ioi 1)) atTop := by
    rw [← funext total_prime_sum_eq]
    exact mo86237_prime_sum_atTop
  simpa only [← progression_prime_sum_eq, ← total_prime_sum_eq] using weighted_progression_tendsto hd


private theorem total_prime_sum_log_bound :
    ∃ B, ∀ᶠ s in nhdsWithin (1 : ℝ) (Ioi 1),
      |mo86237_prime_sum Set.univ s + Real.log (s - 1)| ≤ B := by
  simpa only [total_prime_sum_eq] using totalPrimeSumApproximation

private theorem mo86237_squarefree_product_injOn {I : Type*}
    [CommMonoidWithZero I] [IsCancelMulZero I]
    (T : Finset I) (hPrime : ∀ i ∈ T, Prime i)
    (hSep : ∀ i ∈ T, ∀ j ∈ T, Associated i j → i = j) :
    Set.InjOn (fun F : Finset I => F.prod id) (T.powerset : Set (Finset I)) := by
  intro F hF G hG hEq
  have hFT : F ⊆ T := Finset.mem_powerset.mp hF
  have hGT : G ⊆ T := Finset.mem_powerset.mp hG
  have aux (A B : Finset I) (hAT : A ⊆ T) (hBT : B ⊆ T)
      (h : A.prod id = B.prod id) :
      A ⊆ B := by
    intro i hi
    have d : i ∣ B.prod id := h ▸ Finset.dvd_prod_of_mem id hi
    obtain ⟨j, hj, hd⟩ := ((hPrime i (hAT hi)).dvd_finset_prod_iff id).mp d
    have hij := hSep i (hAT hi) j (hBT hj)
      ((hPrime i (hAT hi)).associated_of_dvd (hPrime j (hBT hj)) hd)
    exact hij.symm ▸ hj
  exact Finset.Subset.antisymm (aux F G hFT hGT hEq) (aux G F hGT hFT hEq.symm)

private theorem mo86237_log_one_add_lower (x : ℝ) (hx : 0 ≤ x) (h₁ : x ≤ 1) :
    x ≤ 2 * Real.log (1 + x) := by
  have hp : 0 < 1 + x := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have he : x / (1 + x) = 1 - (1 + x)⁻¹ := by
    field_simp
    <;> ring
  have ht : x / 2 ≤ x / (1 + x) := by
    apply div_le_div_of_nonneg_left hx hp
    linarith
  linarith

private theorem mo86237_finite_euler_bound {I : Type*} [CommMonoidWithZero I] [IsCancelMulZero I]
    (w : I →* ℝ) (Z : ℝ) (hZ : ∀ F : Finset I, (∑ i ∈ F, w i) ≤ Z)
    (T : Finset I) (hPrime : ∀ i ∈ T, Prime i)
    (hSep : ∀ i ∈ T, ∀ j ∈ T, Associated i j → i = j)
    (hw : ∀ i ∈ T, 0 ≤ w i ∧ w i ≤ 1) :
    (∑ i ∈ T, w i) ≤ 2 * Real.log Z := by
  classical
  have hProd : (∏ i ∈ T, (1 + w i)) ≤ Z := by
    rw [Finset.prod_one_add]
    let m (F : Finset I) := F.prod id
    have hm : Set.InjOn m ↑T.powerset := mo86237_squarefree_product_injOn T hPrime hSep
    have hmap (F : Finset I) : (∏ i ∈ F, w i) = w (m F) := by simp [m]
    simp only [hmap]
    rw [← Finset.sum_image hm]
    exact hZ (T.powerset.image m)
  have hp : 0 < ∏ i ∈ T, (1 + w i) := Finset.prod_pos (fun i hi => by linarith [(hw i hi).1])
  have hl := Real.log_le_log hp hProd
  rw [Real.log_prod (fun i hi => ne_of_gt (by linarith [(hw i hi).1]))] at hl
  calc
    _ ≤ ∑ i ∈ T, 2 * Real.log (1 + w i) := Finset.sum_le_sum
      (fun i hi => mo86237_log_one_add_lower _ (hw i hi).1 (hw i hi).2)
    _ = 2 * (∑ i ∈ T, Real.log (1 + w i)) := by rw [Finset.mul_sum]
    _ ≤ _ := by linarith
open Filter NumberField

private noncomputable def mo86237_ideal_weight (K : Type*) [Field K] [NumberField K]
    (s : ℝ) : Ideal (RingOfIntegers K) →* ℝ where
  toFun I := (Ideal.absNorm I : ℝ) ^ (-s)
  map_one' := by simp
  map_mul' I J := by
    rw [map_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]

private theorem mo86237_ideal_sum_le_zeta (K : Type*) [Field K] [NumberField K]
    {s : ℝ} (hs : 1 < s) (hζ : dedekindZeta K (s : ℂ) ≠ 0)
    (F : Finset (Ideal (RingOfIntegers K))) :
    (∑ I ∈ F, mo86237_ideal_weight K s I) ≤ (dedekindZeta K (s : ℂ)).re := by
  classical
  let c (n : ℕ) := Nat.card {I : Ideal (RingOfIntegers K) // Ideal.absNorm I = n}
  let a (n : ℕ) : ℝ := (c n : ℝ) * (n : ℝ) ^ (-s)
  have heq (n : ℕ) : LSeries.term (fun n => (c n : ℂ)) (s : ℂ) n = (a n : ℂ) := by
    by_cases hn : n = 0
    · subst n
      simp [a, LSeries.term_zero, Real.zero_rpow (show -s ≠ 0 by linarith)]
    · rw [LSeries.term_of_ne_zero hn]
      simp only [a, Complex.ofReal_mul, Complex.ofReal_natCast,
        Real.rpow_neg (by positivity : 0 ≤ (n : ℝ)), Complex.ofReal_inv, div_eq_mul_inv,
        Complex.ofReal_cpow (by positivity : 0 ≤ (n : ℝ))]
  have hζeq : dedekindZeta K (s : ℂ) = (∑' n : ℕ, a n : ℝ) := by
    unfold dedekindZeta LSeries
    rw [Complex.ofReal_tsum]
    change (∑' n, LSeries.term (fun n => (c n : ℂ)) (s : ℂ) n) = _
    simp only [heq]
  have hsum : Summable a := by
    by_contra hns
    exact hζ (by rw [hζeq, tsum_eq_zero_of_not_summable hns, Complex.ofReal_zero])
  rw [hζeq, Complex.ofReal_re]
  let M := F.image Ideal.absNorm
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := M) (g := fun I => Ideal.absNorm I) (fun I hi => Finset.mem_image_of_mem _ hi)]
  apply le_trans _ (hsum.sum_le_tsum M (fun n _ => by dsimp [a]; positivity))
  apply Finset.sum_le_sum
  intro n hn
  let F' := F.filter fun I => Ideal.absNorm I = n
  let fibre := {I : Ideal (RingOfIntegers K) // Ideal.absNorm I = n}
  let inst₁ : Fintype fibre := (Ideal.finite_setOfPred_absNorm_eq n).fintype
  let f (I : Ideal (RingOfIntegers K)) : fibre :=
    if h : Ideal.absNorm I = n then ⟨I, h⟩ else Classical.choice
      (show Nonempty fibre from by
        obtain ⟨J, _, hJ⟩ := Finset.mem_image.mp hn
        exact ⟨⟨J, hJ⟩⟩)
  have hcard : F'.card ≤ c n := by
    rw [show c n = Fintype.card fibre from Nat.card_eq_fintype_card]
    rw [← Finset.card_univ (α := fibre)]
    apply Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _)
    intro I hI J hJ he
    have h₁ := (Finset.mem_filter.mp hI).2
    have h₂ := (Finset.mem_filter.mp hJ).2
    simpa [f, h₁, h₂] using congrArg Subtype.val he
  change (∑ I ∈ F', mo86237_ideal_weight K s I) ≤ a n
  calc
    _ = ∑ _ ∈ F', (n : ℝ) ^ (-s) := by
      apply Finset.sum_congr rfl
      intro I hi
      change (Ideal.absNorm I : ℝ) ^ (-s) = _
      rw [(Finset.mem_filter.mp hi).2]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

private theorem mo86237_prime_ideal_sum_le_log_zeta (K : Type*) [Field K] [NumberField K]
    {s : ℝ} (hs : 1 < s) (hζ : dedekindZeta K (s : ℂ) ≠ 0)
    (F : Finset (Ideal (RingOfIntegers K))) (hPrime : ∀ I ∈ F, I ≠ ⊥ ∧ I.IsPrime) :
    (∑ I ∈ F, mo86237_ideal_weight K s I) ≤ 2 * Real.log (dedekindZeta K (s : ℂ)).re := by
  apply mo86237_finite_euler_bound _ _ (mo86237_ideal_sum_le_zeta K hs hζ)
  · intro I hi
    exact Ideal.prime_of_isPrime (hPrime I hi).1 (hPrime I hi).2
  · intro I _ J _ h
    exact associated_iff_eq.mp h
  · intro I hi
    change 0 ≤ (Ideal.absNorm I : ℝ) ^ (-s) ∧ (Ideal.absNorm I : ℝ) ^ (-s) ≤ 1
    have hNorm : 1 ≤ Ideal.absNorm I :=
      Nat.pos_of_ne_zero (fun he => (hPrime I hi).1 (Ideal.absNorm_eq_zero_iff.mp he))
    exact ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hNorm) (by linarith)⟩

private theorem mo86237_eventual_split_prime_bound (K : Type*) [Field K] [NumberField K]
    (T : Set ℕ) (d : ℕ) (P : ℕ → Finset (Ideal (RingOfIntegers K)))
    (hP : ∀ p ∈ T, (P p).card = d ∧
      ∀ I ∈ P p, I ≠ ⊥ ∧ I.IsPrime ∧ Ideal.absNorm I = p) :
    ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Ioi 1),
      ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ T →
        (d : ℝ) * (∑ p ∈ F, (p : ℝ) ^ (-s)) ≤
          2 * (Real.log (2 * dedekindZeta_residue K) - Real.log (s - 1)) := by
  classical
  let r := dedekindZeta_residue K
  have hr : 0 < r := dedekindZeta_residue_pos K
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  change Tendsto (fun s : ℝ => (((s : ℂ) - 1) * dedekindZeta K (s : ℂ)).re)
    (nhdsWithin 1 (Set.Ioi 1)) (nhds r) at ht
  have hLow := (tendsto_order.mp ht).1 0 hr
  have hHigh := (tendsto_order.mp ht).2 (2 * r) (by linarith)
  filter_upwards [hLow, hHigh, self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)]
    with s hLow hHigh hs
  have hs' : 0 < s - 1 := sub_pos.mpr hs
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, sub_self, zero_mul, sub_zero] at hLow hHigh
  have hRe : 0 < (dedekindZeta K (s : ℂ)).re :=
    pos_of_mul_pos_right hLow hs'.le
  have hNZ : dedekindZeta K (s : ℂ) ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at hRe
    exact (lt_irrefl 0 hRe)
  have hk : (dedekindZeta K (s : ℂ)).re ≤ (2 * r) / (s - 1) := by
    apply (le_div_iff₀ hs').mpr
    simpa [mul_comm] using hHigh.le
  have hlog := Real.log_le_log hRe hk
  rw [Real.log_div (by positivity) (ne_of_gt hs')] at hlog
  intro F hFT
  have hprime (I) (hI : I ∈ F.biUnion P) : I ≠ ⊥ ∧ I.IsPrime := by
    obtain ⟨p, hp, hmem⟩ := Finset.mem_biUnion.mp hI
    exact ⟨(hP p (hFT hp)).2 I hmem |>.1, (hP p (hFT hp)).2 I hmem |>.2.1⟩
  have he := mo86237_prime_ideal_sum_le_log_zeta K hs hNZ (F.biUnion P) hprime
  have hdis : (↑F : Set ℕ).PairwiseDisjoint P := by
    intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro I hIp hIq
    exact hne (((hP p (hFT hp)).2 I hIp).2.2.symm.trans ((hP q (hFT hq)).2 I hIq).2.2)
  rw [Finset.sum_biUnion hdis] at he
  have hEach (p : ℕ) (hp : p ∈ F) :
      ∑ I ∈ P p, mo86237_ideal_weight K s I = (d : ℝ) * (p : ℝ) ^ (-s) := by
    have hW (I) (hI : I ∈ P p) :
        mo86237_ideal_weight K s I = (p : ℝ) ^ (-s) := by
      change (Ideal.absNorm I : ℝ) ^ (-s) = _
      rw [((hP p (hFT hp)).2 I hI).2.2]
    rw [Finset.sum_congr rfl hW, Finset.sum_const, nsmul_eq_mul, (hP p (hFT hp)).1]
  rw [Finset.mul_sum]
  have heq := Finset.sum_congr rfl hEach
  rw [← heq]
  linarith

private theorem prime_sum_le_of_agree_after (T U : Set ℕ) {N : ℕ}
    (h : ∀ p ∈ T, N ≤ p → p ∈ U) {s : ℝ} (hs : 1 < s) :
    mo86237_prime_sum T s ≤ mo86237_prime_sum U s + (N : ℝ) := by
  let B (p : ℕ) : ℝ := if p ∈ Finset.range N then 1 else 0
  have hb : ∀ p, 0 ≤ B p := fun p => by unfold B; positivity
  have hB : Summable B := summable_of_hasFiniteSupport
    ((Finset.range N).finite_toSet.subset (by intro n hn; by_contra h; exact hn (if_neg h)))
  have ht := mo86237_summable_prime_sum T hs
  have hu := mo86237_summable_prime_sum U hs
  have hle (p : ℕ) : mo86237_prime_indicator T p * mo86237_weight s p ≤
       mo86237_prime_indicator U p * mo86237_weight s p + B p := by
    by_cases hm : p.Prime ∧ p ∈ T
    · by_cases hp : N ≤ p
      · have hU := h p hm.2 hp
        simp [mo86237_prime_indicator, hm, hm.1, hU, B, Nat.not_lt_of_ge hp]
      · have he : mo86237_weight s p ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast le_max_right p 1) (by linarith)
        rw [show B p = 1 by simp [B, Nat.lt_of_not_ge hp]]
        have hu : 0 ≤ mo86237_prime_indicator U p * mo86237_weight s p := by
          unfold mo86237_prime_indicator mo86237_weight
          split <;> positivity
        rw [show mo86237_prime_indicator T p = 1 from if_pos hm, one_mul]
        exact he.trans (le_add_of_nonneg_left hu)
    · have hp : 0 ≤ mo86237_prime_indicator U p := by unfold mo86237_prime_indicator; split <;> norm_num
      simpa only [mo86237_prime_indicator, hm, if_false, zero_mul] using
        add_nonneg (mul_nonneg hp (by unfold mo86237_weight; positivity)) (hb p)
  have he := ht.tsum_le_tsum hle (hu.add hB)
  rw [hu.tsum_add hB] at he
  have heB : ∑' p, B p = (N : ℝ) := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · calc
        _ = ∑ n ∈ Finset.range N, (1 : ℝ) := Finset.sum_congr rfl fun n hn => if_pos hn
        _ = _ := by simp
    · intro p hp
      exact if_neg hp
  exact heB ▸ he

private theorem split_primes_weight_upper {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] {T : Set ℕ} (hT : ∀ p ∈ T, p.Prime)
    {n : ℕ} (hn : n ≠ 0)
    (hres : ∀ p ∈ T, ¬p ∣ n →
      ∀ P : Ideal (𝓞 K), P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) →
        Ideal.absNorm P = p) :
    ∀ᶠ s in nhdsWithin (1 : ℝ) (Ioi 1),
      mo86237_prime_sum T s / mo86237_prime_sum Set.univ s ≤
        3 / (Module.finrank ℚ K : ℝ) := by
  classical
  let N := max n (discr K).natAbs + 1
  let U := T ∩ {p | N ≤ p}
  let d := Module.finrank ℚ K
  have hd : 0 < (d : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  have hex (p : ℕ) (hp : p ∈ U) :
      ∃ V : Finset (Ideal (𝓞 K)), V.card = d ∧
        ∀ P ∈ V, P ≠ ⊥ ∧ P.IsPrime ∧ Ideal.absNorm P = p := by
    have hn' : ¬p ∣ n := fun h => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h
      have hN := hp.2
      have hle := le_max_left n (discr K).natAbs
      change max n (discr K).natAbs + 1 ≤ p at hN
      omega
    have hd' : ¬(p : ℤ) ∣ discr K := fun h => by
      have h' : p ∣ (discr K).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) h'
      have hN := hp.2
      have hle := le_max_right n (discr K).natAbs
      change max n (discr K).natAbs + 1 ≤ p at hN
      omega
    exact splitPrimesOfFullResidueDegree (hT p hp.1) hd' (hres p hp.1 hn')
  let P (p : ℕ) : Finset (Ideal (𝓞 K)) :=
    if hp : p ∈ U then (hex p hp).choose else ∅
  have hP (p : ℕ) (hp : p ∈ U) :
      (P p).card = d ∧ ∀ I ∈ P p, I ≠ ⊥ ∧ I.IsPrime ∧ Ideal.absNorm I = p := by
    simpa only [P, dif_pos hp] using (hex p hp).choose_spec
  obtain ⟨B, hB⟩ := total_prime_sum_log_bound
  let C := (d : ℝ) * N + 2 * B + 2 * Real.log (2 * dedekindZeta_residue K)
  filter_upwards [hB, mo86237_eventual_split_prime_bound K U d P hP,
    tendsto_atTop.mp mo86237_prime_sum_atTop (max 1 C), self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)]
    with s hclose hbound hlarge hs
  have hs' : 1 < s := hs
  have hsu (F : ℕ) :
      (d : ℝ) * (∑ p ∈ Finset.range F, mo86237_prime_indicator U p * mo86237_weight s p) ≤
        2 * (Real.log (2 * dedekindZeta_residue K) - Real.log (s - 1)) := by
    let V := (Finset.range F).filter (· ∈ U)
    have hV : (↑V : Set ℕ) ⊆ U := fun p hp => (Finset.mem_filter.mp hp).2
    have hsum : (∑ p ∈ Finset.range F, mo86237_prime_indicator U p * mo86237_weight s p) =
        ∑ p ∈ V, (p : ℝ) ^ (-s) := by
      rw [show (∑ p ∈ V, (p : ℝ) ^ (-s)) =
          ∑ p ∈ Finset.range F, if p ∈ U then (p : ℝ) ^ (-s) else 0 from Finset.sum_filter ..]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h : p ∈ U
      · have hpr := hT p h.1
        simp [mo86237_prime_indicator, h, hpr, mo86237_weight, max_eq_left hpr.one_lt.le]
      · simp [mo86237_prime_indicator, h]
    rw [hsum]
    exact hbound V hV
  have hut := ((mo86237_summable_prime_sum U hs').hasSum.tendsto_sum_nat).const_mul (d : ℝ)
  have hU := le_of_tendsto' hut hsu
  change (d : ℝ) * mo86237_prime_sum U s ≤ _ at hU
  have hT' := prime_sum_le_of_agree_after (T := T) (U := U) (N := N) (fun p hp h => ⟨hp, h⟩) hs'
  have hg : 0 < mo86237_prime_sum Set.univ s := zero_lt_one.trans_le ((le_max_left _ _).trans hlarge)
  have hlarge' : C ≤ mo86237_prime_sum Set.univ s := (le_max_right _ _).trans hlarge
  have hlog : -Real.log (s - 1) ≤ mo86237_prime_sum Set.univ s + B := by
    linarith [(abs_le.mp hclose).1]
  apply (div_le_div_iff₀ hg hd).mpr
  change _ ≤ _
  dsimp only [C] at hlarge'
  nlinarith only [hlarge', hlog, hU, mul_le_mul_of_nonneg_left hT' hd.le]


open Polynomial

private noncomputable def radBinomial (l : ℕ) (a : ℤ) : ℚ[X] :=
  X ^ l - C (a : ℚ)

private theorem monic_radBinomial {l : ℕ} (hl : 0 < l) (a : ℤ) :
    (radBinomial l a).Monic := monic_X_pow_sub_C _ hl.ne'

private noncomputable def radPolynomial (l : ℕ) (a b : ℤ) : ℚ[X] :=
  radBinomial l 1 * (radBinomial l a * radBinomial l b)

private abbrev RadicalField (l : ℕ) (a b : ℤ) :=
  (radPolynomial l a b).SplittingField

local instance (l : ℕ) (a b : ℤ) : NumberField (RadicalField l a b) :=
  NumberField.of_module_finite ℚ (radPolynomial l a b).SplittingField

private theorem radPolynomial_root {l : ℕ} (hl : 0 < l) (a b : ℤ)
    (x : RadicalField l a b) (hx : x ∈ (radPolynomial l a b).rootSet (RadicalField l a b)) :
    x ^ l = 1 ∨ x ^ l = (a : RadicalField l a b) ∨ x ^ l = (b : RadicalField l a b) := by
  have hh := (mem_rootSet.mp hx).2
  simp only [radPolynomial, radBinomial, map_mul, map_sub, map_pow, aeval_X, aeval_C,
    map_intCast, Int.cast_one, mul_eq_zero, sub_eq_zero] at hh
  exact hh

private theorem radResidueSplitting {l : ℕ} (hl : 0 < l) (a b : ℤ) :
    let K := RadicalField l a b
    ∃ n : ℕ, n ≠ 0 ∧ ∀ {p : ℕ}, p.Prime → ¬p ∣ n → l ∣ p - 1 →
      (∃ x : ZMod p, x ^ l = (a : ZMod p)) →
      (∃ x : ZMod p, x ^ l = (b : ZMod p)) →
      ∀ P : Ideal (𝓞 K), P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) →
        Ideal.absNorm P = p := by
  classical
  dsimp only
  let K := RadicalField l a b
  let S : Set (𝓞 K) := {x | algebraMap (𝓞 K) K x ∈ (radPolynomial l a b).rootSet K}
  have hS : Algebra.adjoin ℚ (algebraMap (𝓞 K) K '' S) = ⊤ := by
    refine top_unique ?_
    have had : Algebra.adjoin ℚ ((radPolynomial l a b).rootSet K) = ⊤ :=
      Polynomial.SplittingField.adjoin_rootSet (radPolynomial l a b)
    rw [← had]
    apply Algebra.adjoin_mono
    intro x hx
    have hpow : IsIntegral ℤ (x ^ l) := by
      rcases radPolynomial_root hl a b x hx with h | h | h
      · rw [h]; exact isIntegral_one
      · rw [h]; exact isIntegral_intCast _
      · rw [h]; exact isIntegral_intCast _
    obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp (IsIntegral.of_pow hl hpow)
    exact ⟨y, by change algebraMap (𝓞 K) K y ∈ (radPolynomial l a b).rootSet K; rwa [hy], hy⟩
  let c (x : 𝓞 K) : ℤ :=
    if (algebraMap (𝓞 K) K x) ^ l = 1 then 1
    else if (algebraMap (𝓞 K) K x) ^ l = (a : K) then a else b
  have hcast (x : 𝓞 K) (hx : x ∈ S) : x ^ l = (c x : 𝓞 K) := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_pow, map_intCast]
    have h := radPolynomial_root hl a b (algebraMap (𝓞 K) K x) hx
    unfold c
    split_ifs with h1 ha
    · simpa using h1
    · exact ha
    · exact h.resolve_left h1 |>.resolve_left ha
  obtain ⟨n, hn, h⟩ := residueSplitting l hl.ne' c S hS hcast
  refine ⟨n, hn, fun {p} hp hnp hdiv ha hb => h hp hnp hdiv ?_⟩
  intro x hx
  unfold c
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ha
  · exact hb

private theorem radBinomial_splits {l : ℕ} (hl : 0 < l) (a b c : ℤ)
    (hc : c = 1 ∨ c = a ∨ c = b) :
    ((radBinomial l c).map (algebraMap ℚ (RadicalField l a b))).Splits := by
  let K := RadicalField l a b
  have hP : ((radPolynomial l a b).map (algebraMap ℚ K)).Splits :=
    Polynomial.SplittingField.splits (radPolynomial l a b)
  have hmonic : (radPolynomial l a b).Monic :=
    (monic_radBinomial hl 1).mul ((monic_radBinomial hl a).mul (monic_radBinomial hl b))
  apply hP.of_dvd (hmonic.map _).ne_zero
  apply Polynomial.map_dvd
  rcases hc with rfl | rfl | rfl
  · exact dvd_mul_right _ _
  · exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)
  · exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)

private theorem radical_field_has_root {l : ℕ} (hl : 0 < l) (a b c : ℤ)
    (hc : c = 1 ∨ c = a ∨ c = b) :
    ∃ x : RadicalField l a b, x ^ l = (c : RadicalField l a b) := by
  have hs := radBinomial_splits hl a b c hc
  have hnd : ((radBinomial l c).map (algebraMap ℚ (RadicalField l a b))).natDegree = l := by
    rw [natDegree_map, radBinomial, natDegree_X_pow_sub_C]
  have hne := ((monic_radBinomial hl c).map (algebraMap ℚ (RadicalField l a b))).ne_zero
  obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (by rw [degree_eq_natDegree hne, hnd]; exact_mod_cast hl.ne')
  refine ⟨x, ?_⟩
  simpa [radBinomial, sub_eq_zero] using hx


private noncomputable def cyclotomicEmbed {l : ℕ} (hl : 0 < l) (a b : ℤ) :
    CyclotomicField l ℚ →ₐ[ℚ] RadicalField l a b := by
  letI : NeZero l := ⟨hl.ne'⟩
  letI : NeZero (l : ℚ) := ⟨by exact_mod_cast hl.ne'⟩
  letI : IsCyclotomicExtension ({l} : Set ℕ) ℚ (CyclotomicField l ℚ) :=
    CyclotomicField.isCyclotomicExtension l ℚ
  letI : IsSplittingField ℚ (CyclotomicField l ℚ) (X ^ l - 1) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one l ℚ (CyclotomicField l ℚ)
  exact Polynomial.IsSplittingField.lift (CyclotomicField l ℚ) (X ^ l - 1)
    (by simpa only [radBinomial, Int.cast_one, map_one] using radBinomial_splits hl a b 1 (Or.inl rfl))

private theorem cyclotomic_finrank {l : ℕ} (hl : l.Prime) :
    Module.finrank ℚ (CyclotomicField l ℚ) = l - 1 := by
  letI : NeZero l := ⟨hl.ne_zero⟩
  letI : NeZero (l : ℚ) := ⟨by exact_mod_cast hl.ne_zero⟩
  letI : IsCyclotomicExtension ({l} : Set ℕ) ℚ (CyclotomicField l ℚ) :=
    CyclotomicField.isCyclotomicExtension l ℚ
  rw [IsCyclotomicExtension.finrank (CyclotomicField l ℚ) (cyclotomic.irreducible_rat hl.pos),
    Nat.totient_prime hl]

private theorem radAdjoin_degree {K : Type*} [Field K] {l : ℕ} (hl : 0 < l) (a : K) :
    Module.finrank K (AdjoinRoot (X ^ l - C a)) = l := by
  rw [show Module.finrank K (AdjoinRoot (X ^ l - C a)) =
    Module.finrank K (K[X] ⧸ Ideal.span {X ^ l - C a}) from rfl,
    finrank_quotient_span_eq_natDegree, natDegree_X_pow_sub_C]

private theorem radDegreeOne {l : ℕ} (hl : l.Prime) (a b : ℤ)
    (hi : Irreducible (X ^ l - C (a : CyclotomicField l ℚ))) :
    (l - 1) * l ≤ Module.finrank ℚ (RadicalField l a b) := by
  let K := RadicalField l a b
  let F := CyclotomicField l ℚ
  letI : NumberField F := inferInstanceAs (NumberField (CyclotomicField l ℚ))
  let e : F →ₐ[ℚ] K := cyclotomicEmbed hl.pos a b
  letI : Algebra F K := e.toRingHom.toAlgebra
  letI : IsScalarTower ℚ F K := IsScalarTower.of_algebraMap_eq fun q => (e.commutes q).symm
  obtain ⟨x, hx⟩ := radical_field_has_root hl.pos a b a (Or.inr (Or.inl rfl))
  let p : F[X] := X ^ l - C (a : F)
  letI : Fact (Irreducible p) := ⟨hi⟩
  let g : AdjoinRoot p →ₐ[F] K :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId F K) x (by
      simp only [p, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
      change x ^ l = e (a : F)
      rw [map_intCast]
      exact hx)
  have hg := LinearMap.finrank_le_finrank_of_injective (f := g.toLinearMap) g.injective
  change Module.finrank F (AdjoinRoot p) ≤ Module.finrank F K at hg
  rw [radAdjoin_degree hl.pos] at hg
  change (l - 1) * l ≤ Module.finrank ℚ K
  rw [← Module.finrank_mul_finrank ℚ F K, cyclotomic_finrank hl]
  exact Nat.mul_le_mul_left _ hg

private theorem radDegreeTwo {l : ℕ} (hl : l.Prime) (a b : ℤ)
    (hi : Irreducible (X ^ l - C (a : CyclotomicField l ℚ)))
    (hj : let F := CyclotomicField l ℚ
          let p : F[X] := X ^ l - C (a : F)
          Irreducible (X ^ l - C (algebraMap F (AdjoinRoot p) (b : F)))) :
    (l - 1) * (l * l) ≤ Module.finrank ℚ (RadicalField l a b) := by
  let K := RadicalField l a b
  let F := CyclotomicField l ℚ
  letI : NumberField F := inferInstanceAs (NumberField (CyclotomicField l ℚ))
  let e : F →ₐ[ℚ] K := cyclotomicEmbed hl.pos a b
  letI : Algebra F K := e.toRingHom.toAlgebra
  letI : IsScalarTower ℚ F K := IsScalarTower.of_algebraMap_eq fun q => (e.commutes q).symm
  obtain ⟨x, hx⟩ := radical_field_has_root hl.pos a b a (Or.inr (Or.inl rfl))
  obtain ⟨y, hy⟩ := radical_field_has_root hl.pos a b b (Or.inr (Or.inr rfl))
  let p : F[X] := X ^ l - C (a : F)
  let L := AdjoinRoot p
  letI : Fact (Irreducible p) := ⟨hi⟩
  let g : L →ₐ[F] K :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId F K) x (by
      simp only [p, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
      change x ^ l = e (a : F)
      rw [map_intCast]
      exact hx)
  letI : Algebra L K := g.toRingHom.toAlgebra
  letI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun z => (g.commutes z).symm
  letI : Module.Finite F L := (AdjoinRoot.powerBasis hi.ne_zero).finite
  letI : NumberField L := NumberField.of_module_finite F L
  let q : L[X] := X ^ l - C (algebraMap F L (b : F))
  letI : Fact (Irreducible q) := ⟨hj⟩
  let v : AdjoinRoot q →ₐ[L] K :=
    AdjoinRoot.liftAlgHom q (Algebra.ofId L K) y (by
      simp only [q, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
      change y ^ l = g (algebraMap F L (b : F))
      rw [map_intCast, map_intCast]
      exact hy)
  have hv := LinearMap.finrank_le_finrank_of_injective (f := v.toLinearMap) v.injective
  change Module.finrank L (AdjoinRoot q) ≤ Module.finrank L K at hv
  rw [radAdjoin_degree hl.pos] at hv
  change (l - 1) * (l * l) ≤ Module.finrank ℚ K
  rw [← Module.finrank_mul_finrank ℚ F K, ← Module.finrank_mul_finrank F L K,
    cyclotomic_finrank hl, show Module.finrank F L = l from radAdjoin_degree hl.pos _]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv)

private theorem mo86237_power_in_radical_extension {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    {ℓ : ℕ} [NeZero ℓ] {ζ a b : K} (hζ : IsPrimitiveRoot ζ ℓ)
    {α β : L} (hα : α ^ ℓ = algebraMap K L a) (hαnz : α ≠ 0)
    (hgen : Algebra.adjoin K ({α} : Set L) = ⊤)
    (σ : L ≃ₐ[K] L) (hσ : σ α = algebraMap K L ζ * α)
    (hβ : β ^ ℓ = algebraMap K L b) :
    ∃ (i : ℕ) (c : K), i < ℓ ∧ b = c ^ ℓ * a ^ i := by
  let z := algebraMap K L ζ
  have hz : IsPrimitiveRoot z ℓ := hζ.map_of_injective (algebraMap K L).injective
  by_cases hb0 : β = 0
  · have hb : b = 0 := by
      apply (algebraMap K L).injective
      rw [← hβ, hb0, zero_pow (NeZero.ne ℓ), _root_.map_zero]
    exact ⟨0, 0, Nat.pos_of_ne_zero (NeZero.ne ℓ), by simp [hb, zero_pow (NeZero.ne ℓ)]⟩
  have hratio {γ δ : L} (hd : δ ≠ 0) (hEq : γ ^ ℓ = δ ^ ℓ) :
      ∃ i < ℓ, γ = z ^ i * δ := by
    have hOne : (γ / δ) ^ ℓ = 1 := by rw [div_pow, hEq, div_self (pow_ne_zero _ hd)]
    obtain ⟨i, hi, he⟩ := hz.eq_pow_of_pow_eq_one hOne
    exact ⟨i, hi, (div_eq_iff hd).mp he.symm⟩
  have hp (n : ℕ) : (σ ^ n) α = z ^ n * α := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow,
        show σ z = z from σ.commutes ζ, hσ, pow_succ]
      change z ^ n * (z * α) = (z ^ n * z) * α
      rw [mul_assoc]
  have hαpow (τ : L ≃ₐ[K] L) : (τ α) ^ ℓ = α ^ ℓ := by
    rw [← map_pow, hα, τ.commutes]
  have horder (τ : L ≃ₐ[K] L) : ∃ n : ℕ, τ = σ ^ n := by
    obtain ⟨n, -, hn⟩ := hratio hαnz (hαpow τ)
    refine ⟨n, ?_⟩
    have he : τ.toAlgHom = (σ ^ n).toAlgHom := by
      apply AlgHom.ext_of_adjoin_eq_top hgen
      intro x hx
      have hxa : x = α := hx
      subst x
      exact hn.trans (hp n).symm
    ext x
    exact DFunLike.congr_fun he x
  have hβpow : (σ β) ^ ℓ = β ^ ℓ := by rw [← map_pow, hβ, σ.commutes]
  obtain ⟨i, hi, hβeig⟩ := hratio hb0 hβpow
  let γ := β / α ^ i
  have hγ : σ γ = γ := by
    change σ (β / α ^ i) = β / α ^ i
    rw [map_div₀, map_pow, hβeig, hσ, mul_pow]
    change z ^ i * β / (z ^ i * α ^ i) = β / α ^ i
    rw [mul_div_mul_left _ _ (pow_ne_zero _ (hz.ne_zero (NeZero.ne ℓ)))]
  have hfix : γ ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro τ htop
    clear htop
    obtain ⟨n, rfl⟩ := horder τ
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hγ]
  rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hfix
  obtain ⟨c, hc⟩ := hfix
  have hprod : β = algebraMap K L c * α ^ i := (div_eq_iff (pow_ne_zero _ hαnz)).mp hc.symm
  refine ⟨i, c, hi, (algebraMap K L).injective ?_⟩
  calc
    algebraMap K L b = β ^ ℓ := hβ.symm
    _ = (algebraMap K L c) ^ ℓ * (α ^ ℓ) ^ i := by
      rw [hprod, mul_pow, ← pow_mul, Nat.mul_comm i ℓ, pow_mul]
    _ = algebraMap K L (c ^ ℓ * a ^ i) := by simp [hα]
open Polynomial in
private theorem mo86237_second_radical_irreducible {K : Type*} [Field K]
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ζ a b : K} (hζ : IsPrimitiveRoot ζ ℓ)
    (ha : a ≠ 0) [hIrr : Fact (Irreducible (X ^ ℓ - C a))]
    (hrel : ∀ i < ℓ, ∀ c : K, b ≠ c ^ ℓ * a ^ i) :
    Irreducible (X ^ ℓ - C (algebraMap K (AdjoinRoot (X ^ ℓ - C a)) b)) := by
  let f : K[X] := X ^ ℓ - C a
  let L := AdjoinRoot f
  let α : L := AdjoinRoot.root f
  let hNZ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let pb := AdjoinRoot.powerBasis hIrr.out.ne_zero
  let hFinite : FiniteDimensional K L := Module.Finite.of_basis pb.basis
  have hα : α ^ ℓ = algebraMap K L a := by
    have hh := AdjoinRoot.aeval_eq (f := f) f
    rw [AdjoinRoot.mk_self] at hh
    change aeval α (X ^ ℓ - C a) = 0 at hh
    simpa using sub_eq_zero.mp (show α ^ ℓ - algebraMap K L a = 0 by simpa using hh)
  have hαnz : α ≠ 0 := by
    intro he
    rw [he, zero_pow hℓ.ne_zero] at hα
    exact ha ((algebraMap K L).injective (hα.symm.trans (_root_.map_zero _).symm))
  have hgen : Algebra.adjoin K ({α} : Set L) = ⊤ := AdjoinRoot.adjoinRoot_eq_top
  have hroot : α ∈ f.rootSet L := by
    rw [mem_rootSet]
    exact ⟨hIrr.out.ne_zero, by simpa [f, sub_eq_zero] using hα⟩
  have hsplit : IsSplittingField K L f := by
    constructor
    · change (map (algebraMap K L) (X ^ ℓ - C a)).Splits
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot
        (hζ.map_of_injective (algebraMap K L).injective) hα
    · apply top_unique
      rw [← hgen]
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hroot)
  have hprim : (primitiveRoots ℓ K).Nonempty :=
    ⟨ζ, (mem_primitiveRoots hℓ.pos).mpr hζ⟩
  let hSF : IsSplittingField K L (X ^ ℓ - C a) := hsplit
  let hGal : IsGalois K L := isGalois_of_isSplittingField_X_pow_sub_C hprim hIrr.out L
  let z : L := algebraMap K L ζ
  have hEval : eval₂ (algebraMap K L) (z * α) f = 0 := by
    simp [f, mul_pow, z, ← map_pow, hζ.pow_eq_one, hα]
  let g : L →ₐ[K] L := AdjoinRoot.liftAlgHom f (Algebra.ofId K L) (z * α) hEval
  let σ : L ≃ₐ[K] L := AlgEquiv.ofBijective g g.bijective
  have hσ : σ α = z * α := AdjoinRoot.liftAlgHom_root f (Algebra.ofId K L) (z * α) hEval
  apply X_pow_sub_C_irreducible_of_prime hℓ
  intro β hβ
  obtain ⟨i, c, hi, he⟩ := mo86237_power_in_radical_extension hζ hα hαnz hgen σ hσ hβ
  exact hrel i hi c he

private def weightMod (l : ℕ) (v : ℚˣ →* Multiplicative ℤ) (x : ℚˣ) : ZMod l :=
  ((v x).toAdd : ZMod l)

private theorem norm_weights_relation {K : Type*} [Field K] [NumberField K]
    {l : ℕ} [Fact l.Prime] (hdeg : (Module.finrank ℚ K : ZMod l) ≠ 0)
    (a b : ℚˣ) (c : K) (i : ℕ)
    (h : algebraMap ℚ K b.val = c ^ l * algebraMap ℚ K a.val ^ i)
    (v : ℚˣ →* Multiplicative ℤ) :
    weightMod l v b = (i : ZMod l) * weightMod l v a := by
  have hc : c ≠ 0 := by
    intro he
    rw [he, zero_pow (Fact.out : l.Prime).ne_zero, zero_mul] at h
    exact ((_root_.map_ne_zero (algebraMap ℚ K)).mpr b.ne_zero) h
  let f : ℚˣ →* Kˣ := Units.map (algebraMap ℚ K).toMonoidHom
  let g : Kˣ →* ℚˣ := Units.map (Algebra.norm ℚ)
  let u := Units.mk0 c hc
  have hunit : f b = u ^ l * (f a) ^ i := by
    apply Units.ext
    exact h
  have hn (x : ℚˣ) : g (f x) = x ^ Module.finrank ℚ K := by
    apply Units.ext
    exact Algebra.norm_algebraMap (R := ℚ) (S := K) x.val
  have he := congrArg g hunit
  simp only [map_mul, map_pow, hn] at he
  have he' := congrArg (fun x => weightMod l v x) he
  unfold weightMod at he'
  simp only [map_mul, map_pow] at he'
  change (((Module.finrank ℚ K • (v b).toAdd : ℤ)) : ZMod l) =
    (((l • (v (g u)).toAdd + i • (Module.finrank ℚ K • (v a).toAdd) : ℤ)) : ZMod l) at he'
  simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, zero_add] at he'
  apply mul_left_cancel₀ hdeg
  unfold weightMod
  linear_combination he'

private theorem cyclotomic_degree_ne_zero {l : ℕ} (hl : l.Prime) :
    (Module.finrank ℚ (CyclotomicField l ℚ) : ZMod l) ≠ 0 := by
  rw [cyclotomic_finrank hl]
  exact (ZMod.natCast_eq_zero_iff _ _).not.mpr fun h =>
    (not_lt_of_ge (Nat.le_of_dvd (Nat.sub_pos_of_lt hl.one_lt) h))
      (Nat.sub_lt hl.pos Nat.one_pos)

private theorem radicalIrreducible {l : ℕ} (hl : l.Prime) (a : ℚˣ)
    (v : ℚˣ →* Multiplicative ℤ) (ha : weightMod l v a ≠ 0) :
    Irreducible (X ^ l - C (algebraMap ℚ (CyclotomicField l ℚ) a.val)) := by
  letI : Fact l.Prime := ⟨hl⟩
  apply X_pow_sub_C_irreducible_of_prime hl
  intro c hc
  have h := norm_weights_relation (cyclotomic_degree_ne_zero hl) 1 a c 0
    (by simpa using hc.symm) v
  exact ha (by simpa using h)

private theorem radicalIrreducibleTwo {l : ℕ} (hl : l.Prime) (a b : ℚˣ)
    (v w : ℚˣ →* Multiplicative ℤ)
    (hdet : weightMod l v a * weightMod l w b - weightMod l w a * weightMod l v b ≠ 0) :
    let F := CyclotomicField l ℚ
    let a' := algebraMap ℚ F a.val
    let b' := algebraMap ℚ F b.val
    let p : F[X] := X ^ l - C a'
    Irreducible p ∧ Irreducible (X ^ l - C (algebraMap F (AdjoinRoot p) b')) := by
  letI : Fact l.Prime := ⟨hl⟩
  letI : NeZero l := ⟨hl.ne_zero⟩
  let F := CyclotomicField l ℚ
  let a' := algebraMap ℚ F a.val
  let b' := algebraMap ℚ F b.val
  let p : F[X] := X ^ l - C a'
  have hi : Irreducible p := by
    by_cases h : weightMod l v a = 0
    · have h' : weightMod l w a ≠ 0 := fun hw => hdet (by simp [h, hw])
      exact radicalIrreducible hl a w h'
    · exact radicalIrreducible hl a v h
  refine ⟨hi, ?_⟩
  letI : Fact (Irreducible p) := ⟨hi⟩
  letI : NeZero (l : ℚ) := ⟨by exact_mod_cast hl.ne_zero⟩
  letI : IsCyclotomicExtension ({l} : Set ℕ) ℚ F := CyclotomicField.isCyclotomicExtension l ℚ
  have hzeta := IsCyclotomicExtension.zeta_spec l ℚ F
  have ha : a' ≠ 0 := (_root_.map_ne_zero (algebraMap ℚ F)).mpr a.ne_zero
  apply mo86237_second_radical_irreducible hl hzeta ha
  intro i hi c hc
  have hx := norm_weights_relation (cyclotomic_degree_ne_zero hl) a b c i hc v
  have hy := norm_weights_relation (cyclotomic_degree_ne_zero hl) a b c i hc w
  exact hdet (by rw [hx, hy]; ring)

private theorem mo86237_fraction_reduces {p : ℕ} [Fact p.Prime] {q : ℚ} {z : ZMod p}
    (a b : ℤ) (hq : q = Rat.divInt a b)
    (hb : (b : ZMod p) ≠ 0) (hz : z * (b : ZMod p) = (a : ZMod p)) :
    ReducesCoordinateTo p q z := by
  have hb₀ : b ≠ 0 := by
    intro he
    exact hb (by rw [he, Int.cast_zero])
  obtain ⟨c, ha, hbd⟩ := Rat.num_den_mk hb₀ hq
  have hca : (a : ZMod p) = (c : ZMod p) * (q.num : ZMod p) := by
    simpa using congrArg (fun n : ℤ => (n : ZMod p)) ha
  have hcb : (b : ZMod p) = (c : ZMod p) * (q.den : ZMod p) := by
    simpa using congrArg (fun n : ℤ => (n : ZMod p)) hbd
  rw [hcb] at hb
  obtain ⟨hc, hden⟩ := mul_ne_zero_iff.mp hb
  refine ⟨hden, mul_left_cancel₀ hc ?_⟩
  rw [hcb, hca] at hz
  simpa only [mul_left_comm z] using hz

private theorem mo86237_reduction_mul {p : ℕ} [Fact p.Prime] {q r : ℚ} {x y : ZMod p}
    (hx : ReducesCoordinateTo p q x) (hy : ReducesCoordinateTo p r y) :
    ReducesCoordinateTo p (q * r) (x * y) := by
  refine mo86237_fraction_reduces (q.num * r.num) (↑q.den * ↑r.den) ?_ ?_ ?_
  · rw [← Rat.divInt_mul_divInt, Rat.num_divInt_den, Rat.num_divInt_den]
  · simpa only [Int.cast_mul, Int.cast_natCast] using mul_ne_zero hx.1 hy.1
  · simp only [Int.cast_mul, Int.cast_natCast]
    calc
      x * y * ((q.den : ZMod p) * (r.den : ZMod p)) =
          (x * (q.den : ZMod p)) * (y * (r.den : ZMod p)) := mul_mul_mul_comm _ _ _ _
      _ = _ := by rw [hx.2, hy.2]

private theorem mo86237_reduction_inv {p : ℕ} [Fact p.Prime] {q : ℚ} {x : (ZMod p)ˣ}
    (hx : ReducesCoordinateTo p q x.val) : ReducesCoordinateTo p q⁻¹ (x⁻¹).val := by
  refine mo86237_fraction_reduces (↑q.den) q.num ?_ ?_ ?_
  · rw [← Rat.inv_divInt, Rat.num_divInt_den]
  · rw [← hx.2]
    exact mul_ne_zero (Units.ne_zero x) hx.1
  · rw [← hx.2, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
      Int.cast_natCast]

private theorem mo86237_reduction_unique {p : ℕ} [Fact p.Prime] {q : ℚ} {x y : ZMod p}
    (hx : ReducesCoordinateTo p q x) (hy : ReducesCoordinateTo p q y) : x = y := by
  exact mul_right_cancel₀ hx.1 (hx.2.trans hy.2.symm)

private theorem reduction_unit_pow {p : ℕ} [Fact p.Prime] {a : ℚˣ} {b : (ZMod p)ˣ}
    (h : ReducesCoordinateTo p a.val b.val) (i : ℕ) :
    ReducesCoordinateTo p (a ^ i).val (b ^ i).val := by
  induction i with
  | zero => norm_num [ReducesCoordinateTo]
  | succ i ih =>
    rw [pow_succ, pow_succ, Units.val_mul, Units.val_mul]
    exact mo86237_reduction_mul ih h

private theorem reduction_unit_zpow {p : ℕ} [Fact p.Prime] {a : ℚˣ} {b : (ZMod p)ˣ}
    (h : ReducesCoordinateTo p a.val b.val) (i : ℤ) :
    ReducesCoordinateTo p (a ^ i).val (b ^ i).val := by
  cases i with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using reduction_unit_pow h n
  | negSucc n =>
    simpa only [zpow_negSucc, Units.val_inv_eq_inv_val] using
      mo86237_reduction_inv (reduction_unit_pow h (n + 1))

open Matrix

private def unitMatrix (x y : TorusPoints ℚ) : Matrix (Fin 2) (Fin 2) ℚˣ :=
  !![x.1, y.1; x.2, y.2]

private def residueMatrix (p : ℕ) (x y : TorusPoints (ZMod p)) :
    Matrix (Fin 2) (Fin 2) (ZMod p)ˣ :=
  !![x.1, y.1; x.2, y.2]

private theorem matrix_reduces {p : ℕ} {x y : TorusPoints ℚ} {u v : TorusPoints (ZMod p)}
    (hx : ReducesTo x u) (hy : ReducesTo y v) (i j : Fin 2) :
    ReducesCoordinateTo p (unitMatrix x y i j).val (residueMatrix p u v i j).val := by
  fin_cases i <;> fin_cases j
  · exact hx.1
  · exact hy.1
  · exact hx.2
  · exact hy.2

private theorem related_powers_of_proportional_values (a b : ℚˣ) (m n : ℤ)
    (h : ∀ q : Mo86237Prime, m * (mo86237_val q a).toAdd = n * (mo86237_val q b).toAdd) :
    a ^ (m * 2) = b ^ (n * 2) := by
  have he : (a ^ m * (b ^ n)⁻¹) ^ (2 : ℤ) = 1 := by
    apply mo86237_valuation_detect
    intro q
    rw [map_mul, map_inv, map_zpow, map_zpow]
    change m • (mo86237_val q a).toAdd + -(n • (mo86237_val q b).toAdd) = 0
    simpa only [zsmul_eq_mul, Int.cast_id, ← sub_eq_add_neg, sub_eq_zero] using h q
  rw [_root_.zpow_mul, _root_.zpow_mul]
  apply eq_of_mul_inv_eq_one
  simpa only [mul_zpow, _root_.inv_zpow] using he

private theorem rankOne_power_residue {l p : ℕ} (hl : l.Prime) (hl2 : 2 < l) (hp : p.Prime)
    (hdiv : l ∣ p - 1) (A : Matrix (Fin 2) (Fin 2) ℚˣ) (B : Matrix (Fin 2) (Fin 2) (ZMod p)ˣ)
    (hred : ∀ i j, ReducesCoordinateTo p (A i j).val (B i j).val)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (i₀ j₀ : Fin 2)
    (hm : (M i₀ j₀ : ZMod l) ≠ 0) (hdet : (M.map fun n : ℤ => (n : ZMod l)).det ≠ 0)
    (hval : ∀ (q : Mo86237Prime) i j,
      M i₀ j₀ * (mo86237_val q (A i j)).toAdd = M i j * (mo86237_val q (A i₀ j₀)).toAdd)
    (hlog : ∀ χ : (ZMod p)ˣ →* Multiplicative (ZMod l),
      (B.map fun y => (χ y).toAdd).det = 0) :
    ∃ b : (ZMod p)ˣ, b ^ l = B i₀ j₀ := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact l.Prime := ⟨hl⟩
  obtain ⟨χ, hχ⟩ := mo86237_exists_log hp hl hdiv
  let L : Matrix (Fin 2) (Fin 2) (ZMod l) := B.map fun y => (χ y).toAdd
  have hL : L.det = 0 := hlog χ
  have h2 : (2 : ZMod l) ≠ 0 := by
    change ((2 : ℕ) : ZMod l) ≠ 0
    exact (ZMod.natCast_eq_zero_iff 2 l).not.mpr fun h =>
      (not_le_of_gt hl2) (Nat.le_of_dvd (by decide) h)
  have he (i j : Fin 2) : (M i₀ j₀ : ZMod l) * L i j = (M i j : ZMod l) * L i₀ j₀ := by
    have hq := related_powers_of_proportional_values (A i j) (A i₀ j₀)
      (M i₀ j₀) (M i j) (fun q => hval q i j)
    have h₁ := reduction_unit_zpow (hred i j) (M i₀ j₀ * 2)
    have h₂ := reduction_unit_zpow (hred i₀ j₀) (M i j * 2)
    rw [hq] at h₁
    have hB := Units.ext (mo86237_reduction_unique h₁ h₂)
    have hmul := congrArg (fun z => (χ z).toAdd) hB
    simp only [map_zpow] at hmul
    change (M i₀ j₀ * 2) • (χ (B i j)).toAdd =
      (M i j * 2) • (χ (B i₀ j₀)).toAdd at hmul
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat] at hmul
    apply mul_left_cancel₀ h2
    change (2 : ZMod l) * ((M i₀ j₀ : ZMod l) * (χ (B i j)).toAdd) =
      (2 : ZMod l) * ((M i j : ZMod l) * (χ (B i₀ j₀)).toAdd)
    linear_combination hmul
  apply (hχ _).mp
  by_contra hn
  let r : ZMod l := L i₀ j₀ / (M i₀ j₀ : ZMod l)
  have hr : r ≠ 0 := div_ne_zero hn hm
  have hEq : L = r • M.map (fun n : ℤ => (n : ZMod l)) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    apply (mul_left_cancel₀ hm)
    rw [he, mul_comm r, ← mul_assoc, mul_comm (M i₀ j₀ : ZMod l) (M i j : ZMod l),
      mul_assoc, show (M i₀ j₀ : ZMod l) * r = L i₀ j₀ by rw [mul_comm, div_mul_cancel₀ _ hm]]
  rw [hEq, Matrix.det_smul, Fintype.card_fin] at hL
  exact (mul_ne_zero (pow_ne_zero _ hr) hdet) hL


private def radicandInt (l : ℕ) (u : ℚˣ) : ℤ :=
  u.val.num * (u.val.den : ℤ) ^ (l - 1)

private theorem radicandInt_eq {l : ℕ} (hl : 0 < l) (u : ℚˣ) :
    (radicandInt l u : ℚ) = u.val * (u.val.den : ℚ) ^ l := by
  let q := u.val
  have hn : (q.num : ℚ) = q * (q.den : ℚ) := by
    symm
    calc
      q * (q.den : ℚ) = ((q.num : ℚ) / q.den) * q.den :=
        congrArg (fun z : ℚ => z * (q.den : ℚ)) (Rat.num_div_den q).symm
      _ = _ := div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero)
  change ((q.num * (q.den : ℤ) ^ (l - 1) : ℤ) : ℚ) = q * (q.den : ℚ) ^ l
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, hn, mul_assoc, mul_comm (q.den : ℚ),
    ← pow_succ, Nat.sub_add_cancel hl]

private theorem radicandInt_nonzero {l : ℕ} (hl : 0 < l) (u : ℚˣ) :
    (radicandInt l u : ℚ) ≠ 0 := by
  rw [radicandInt_eq hl]
  exact mul_ne_zero u.ne_zero (pow_ne_zero _ (by exact_mod_cast u.val.den_ne_zero))

private def radicandUnit {l : ℕ} (hl : 0 < l) (u : ℚˣ) : ℚˣ :=
  Units.mk0 (radicandInt l u : ℚ) (radicandInt_nonzero hl u)

private theorem radicandUnit_weight {l : ℕ} (hl : 0 < l) (u : ℚˣ)
    (v : ℚˣ →* Multiplicative ℤ) :
    weightMod l v (radicandUnit hl u) = weightMod l v u := by
  let d : ℚˣ := Units.mk0 (u.val.den : ℚ) (by exact_mod_cast u.val.den_ne_zero)
  have he : radicandUnit hl u = u * d ^ l := by
    apply Units.ext
    exact radicandInt_eq hl u
  rw [he]
  unfold weightMod
  rw [map_mul, map_pow]
  change (((v u).toAdd + l • (v d).toAdd : ℤ) : ZMod l) = _
  simp only [nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]

private theorem cast_radicand_has_root {l p : ℕ} (hl : 0 < l)
    {u : ℚˣ} {v : (ZMod p)ˣ} (hr : ReducesCoordinateTo p u.val v.val)
    (h : ∃ w : (ZMod p)ˣ, w ^ l = v) :
    ∃ x : ZMod p, x ^ l = (radicandInt l u : ZMod p) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w.val * (u.val.den : ZMod p), ?_⟩
  have he := congrArg Units.val hw
  change w.val ^ l = v.val at he
  rw [mul_pow, he]
  simp only [radicandInt, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [← hr.2, mul_assoc, mul_comm (u.val.den : ZMod p), ← pow_succ, Nat.sub_add_cancel hl]

private def binomialGoodPrimes (l : ℕ) (a b : ℤ) : Set ℕ :=
  {p | p.Prime ∧ l ∣ p - 1 ∧ (∃ x : ZMod p, x ^ l = (a : ZMod p)) ∧
    (∃ x : ZMod p, x ^ l = (b : ZMod p))}

private theorem binomialGoodPrimes_bound {l : ℕ} (hl : 0 < l) (a b : ℤ) {d : ℕ}
    (hd : 0 < d) (hle : d ≤ Module.finrank ℚ (RadicalField l a b)) :
    ∀ᶠ s in nhdsWithin (1 : ℝ) (Ioi 1),
      mo86237_prime_sum (binomialGoodPrimes l a b) s / mo86237_prime_sum Set.univ s ≤ 3 / (d : ℝ) := by
  let K := RadicalField l a b
  letI : NumberField K := inferInstanceAs (NumberField (RadicalField l a b))
  letI : IsGalois ℚ K := isGalois_iff.mpr
    ⟨inferInstance, Polynomial.SplittingField.instNormal (radPolynomial l a b)⟩
  obtain ⟨n, hn, h⟩ := radResidueSplitting hl a b
  have hb := split_primes_weight_upper (K := K) (T := binomialGoodPrimes l a b)
    (fun p hp => hp.1) hn (fun p hp hnp => h hp.1 hnp hp.2.1 hp.2.2.1 hp.2.2.2)
  filter_upwards [hb] with s h
  apply h.trans
  exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hd) (by exact_mod_cast hle)

private theorem radical_density_one {l : ℕ} (hl : l.Prime) (u : ℚˣ)
    (v : ℚˣ →* Multiplicative ℤ) (hv : weightMod l v u ≠ 0) :
    ∀ᶠ s in nhdsWithin (1 : ℝ) (Ioi 1),
      mo86237_prime_sum (binomialGoodPrimes l (radicandInt l u) 1) s /
        mo86237_prime_sum Set.univ s ≤ 3 / (((l - 1) * l : ℕ) : ℝ) := by
  have hi := radicalIrreducible hl (radicandUnit hl.pos u) v (radicandUnit_weight hl.pos u v ▸ hv)
  have hI : Irreducible (X ^ l - C (radicandInt l u : CyclotomicField l ℚ)) := by
    simpa [radicandUnit, map_intCast] using hi
  exact binomialGoodPrimes_bound hl.pos _ _ (Nat.mul_pos (Nat.sub_pos_of_lt hl.one_lt) hl.pos)
    (radDegreeOne hl _ _ hI)

private theorem radical_density_two {l : ℕ} (hl : l.Prime) (u v : ℚˣ)
    (L M : ℚˣ →* Multiplicative ℤ)
    (h : weightMod l L u * weightMod l M v - weightMod l M u * weightMod l L v ≠ 0) :
    ∀ᶠ s in nhdsWithin (1 : ℝ) (Ioi 1),
      mo86237_prime_sum (binomialGoodPrimes l (radicandInt l u) (radicandInt l v)) s /
        mo86237_prime_sum Set.univ s ≤ 3 / (((l - 1) * (l * l) : ℕ) : ℝ) := by
  have he (u : ℚˣ) : algebraMap ℚ (CyclotomicField l ℚ) (radicandUnit hl.pos u).val =
      (radicandInt l u : CyclotomicField l ℚ) := by
    change algebraMap ℚ (CyclotomicField l ℚ) (radicandInt l u : ℚ) = _
    rw [map_intCast]
  have hi := radicalIrreducibleTwo hl (radicandUnit hl.pos u) (radicandUnit hl.pos v) L M
    (by simpa only [radicandUnit_weight] using h)
  dsimp only at hi
  rw [he u, he v] at hi
  exact binomialGoodPrimes_bound hl.pos _ _
    (Nat.mul_pos (Nat.sub_pos_of_lt hl.one_lt) (Nat.mul_pos hl.pos hl.pos))
    (radDegreeTwo hl _ _ hi.1 hi.2)


private def valuationMatrix (v : ℚˣ →* Multiplicative ℤ) (A : Matrix (Fin 2) (Fin 2) ℚˣ) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  A.map fun u => (v u).toAdd

private theorem cast_ne_zero_of_natAbs_lt {a : ℤ} (ha : a ≠ 0) {l : ℕ} (h : a.natAbs < l) :
    (a : ZMod l) ≠ 0 := by
  intro he
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd a l).mp he
  have hd' : l ∣ a.natAbs := Int.natCast_dvd.mp hd
  exact (not_le_of_gt h) (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd')

private theorem weight_matrix_det {l : ℕ} (v : ℚˣ →* Multiplicative ℤ)
    (A : Matrix (Fin 2) (Fin 2) ℚˣ) :
    (A.map (weightMod l v)).det = ((valuationMatrix v A).det : ZMod l) := by
  simp only [Matrix.det_fin_two, Matrix.map_apply, weightMod, valuationMatrix, Int.cast_sub, Int.cast_mul]

private theorem matrix_log_det_of_cyclic (Γ : Subgroup (TorusPoints ℚ)) {p l : ℕ}
    (hp : p ∈ cyclicReductionPrimes Γ) (x y : Γ) (u v : TorusPoints (ZMod p))
    (hu : ReducesTo x.val u) (hv : ReducesTo y.val v) :
    ∀ χ : (ZMod p)ˣ →* Multiplicative (ZMod l), ((residueMatrix p u v).map fun w => (χ w).toAdd).det = 0 := by
  intro χ
  let S : Set (TorusPoints (ZMod p)) := {z | ∃ w : Γ, ReducesTo w.val z}
  have hCyclic : IsCyclic (Subgroup.closure S) := hp.2.2
  have he := @mo86237_cyclic_determinant _ _ _ _ (Subgroup.closure S) hCyclic
    (mo86237_product_hom χ) u v
    (Subgroup.subset_closure (show u ∈ S from ⟨x, hu⟩))
    (Subgroup.subset_closure (show v ∈ S from ⟨y, hv⟩))
  rw [Matrix.det_fin_two]
  change (χ u.1).toAdd * (χ v.2).toAdd - (χ v.1).toAdd * (χ u.2).toAdd = 0
  rw [mul_comm (χ v.1).toAdd]
  exact he

private theorem rankOne_pencil_density (Γ : Subgroup (TorusPoints ℚ)) (x y : Γ)
    (L : ℚˣ →* Multiplicative ℤ)
    (A : Matrix (Fin 2) (Fin 2) ℚˣ) (hA : A = unitMatrix x.val y.val)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M = valuationMatrix L A)
    (i j : Fin 2) (hij : M i j ≠ 0) (hD : M.det ≠ 0)
    (hval : ∀ (r : Mo86237Prime) a b,
      M i j * (mo86237_val r (A a b)).toAdd = M a b * (mo86237_val r (A i j)).toAdd) :
    ∃ B, ∀ l : ℕ, l.Prime → B ≤ l → ∀ᶠ s in nhdsWithin (1 : ℝ) (Ioi 1),
      mo86237_prime_sum (cyclicReductionPrimes Γ ∩ mo86237_progression l) s /
        mo86237_prime_sum Set.univ s ≤ 6 * (l : ℝ) ^ (-(2 : ℝ)) := by
  refine ⟨max 3 (max (M i j).natAbs M.det.natAbs + 1), fun l hl hlarge => ?_⟩
  have htwo : 2 < l := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hlarge)
  have hgt : max (M i j).natAbs M.det.natAbs < l :=
    ((le_max_right _ _).trans hlarge)
  have hj : (M i j : ZMod l) ≠ 0 := cast_ne_zero_of_natAbs_lt hij ((le_max_left _ _).trans_lt hgt)
  have hd : (M.det : ZMod l) ≠ 0 := cast_ne_zero_of_natAbs_lt hD ((le_max_right _ _).trans_lt hgt)
  have hv : weightMod l L (A i j) ≠ 0 := by
    simpa only [hM, valuationMatrix, Matrix.map_apply, weightMod] using hj
  have hdet : (M.map fun a : ℤ => (a : ZMod l)).det ≠ 0 := by
    simpa only [Matrix.det_fin_two, Matrix.map_apply, Int.cast_sub, Int.cast_mul] using hd
  have hsub : cyclicReductionPrimes Γ ∩ mo86237_progression l ⊆
      binomialGoodPrimes l (radicandInt l (A i j)) 1 := by
    intro p hp
    obtain ⟨u, hu⟩ := hp.1.2.1 x
    obtain ⟨v, hvr⟩ := hp.1.2.1 y
    have hRed : ∀ a b, ReducesCoordinateTo p (A a b).val (residueMatrix p u v a b).val := by
      rw [hA]
      exact matrix_reduces hu hvr
    have hroot := rankOne_power_residue hl htwo hp.1.1 hp.2 A (residueMatrix p u v) hRed M i j
      hj hdet hval (matrix_log_det_of_cyclic Γ hp.1 x y u v hu hvr)
    exact ⟨hp.1.1, hp.2, cast_radicand_has_root hl.pos (hRed i j) hroot, 1, by simp⟩
  filter_upwards [radical_density_one hl (A i j) L hv, tendsto_atTop.mp mo86237_prime_sum_atTop 1,
    self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with s hupper hpos hs
  have hle := div_le_div_of_nonneg_right (mo86237_prime_sum_mono hsub hs) (zero_le_one.trans hpos)
  refine hle.trans (hupper.trans ?_)
  rw [Nat.cast_mul, Nat.cast_sub hl.one_lt.le, Nat.cast_one, Real.rpow_neg (Nat.cast_nonneg l), Real.rpow_two]
  have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl.two_le
  have hh : (l : ℝ) ^ 2 ≤ 2 * (((l : ℝ) - 1) * l) := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ (l : ℝ)) (sub_nonneg.mpr hlr)]
  have hp₁ : 0 < ((l : ℝ) - 1) * l := mul_pos (by linarith) (by linarith)
  have hp₂ : 0 < (l : ℝ) ^ 2 := by positivity
  rw [← div_eq_mul_inv]
  exact (div_le_div_iff₀ hp₁ hp₂).mpr (by linarith)

private theorem mo86237_nonzero_valuation_det (x y : TorusPoints ℚ)
    (h : ¬ mo86237_singular x y) :
    ∃ L : ℚˣ →* Multiplicative ℤ,
      (L x.1).toAdd * (L y.2).toAdd - (L x.2).toAdd * (L y.1).toAdd ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  apply h
  constructor
  · intro p
    exact hn (mo86237_val p)
  · intro p q
    exact hn (mo86237_val p * mo86237_val q)

private def mo86237_slope {ℓ : ℕ} (t : Option (ZMod ℓ)) : ℤ × ℤ :=
  match t with
  | none => (0, 1)
  | some a => (1, a.val)

private theorem mo86237_slope_kernel {ℓ : ℕ} [Fact ℓ.Prime]
    {a b c d : ZMod ℓ} (h : a * d - c * b = 0) :
    ∃ t : Option (ZMod ℓ),
      ((mo86237_slope t).1 : ZMod ℓ) * a + ((mo86237_slope t).2 : ZMod ℓ) * b = 0 ∧
      ((mo86237_slope t).1 : ZMod ℓ) * c + ((mo86237_slope t).2 : ZMod ℓ) * d = 0 := by
  obtain ⟨i, j, hij, h₁, h₂⟩ := mo86237_det_kernel h
  by_cases hi : i = 0
  · have hj : j ≠ 0 := hij.resolve_left (fun hn => hn hi)
    rw [hi, zero_mul, zero_add] at h₁ h₂
    exact ⟨none, by simpa [mo86237_slope] using (mul_eq_zero.mp h₁).resolve_left hj,
      by simpa [mo86237_slope] using (mul_eq_zero.mp h₂).resolve_left hj⟩
  · refine ⟨some (j / i), ?_, ?_⟩
    · simp [mo86237_slope]
      apply (mul_left_cancel₀ hi)
      rw [mul_zero]
      calc
        i * (a + j / i * b) = i * a + j * b := by field_simp
        _ = 0 := h₁
    · simp [mo86237_slope]
      apply (mul_left_cancel₀ hi)
      rw [mul_zero]
      calc
        i * (c + j / i * d) = i * c + j * d := by field_simp
        _ = 0 := h₂

private theorem mo86237_power_relation_fixed_slope {p ℓ : ℕ}
    (hp : p.Prime) (hℓ : ℓ.Prime) (hd : ℓ ∣ p - 1)
    (u v : TorusPoints (ZMod p))
    (h : ∀ χ : (ZMod p)ˣ →* Multiplicative (ZMod ℓ),
      (χ u.1).toAdd * (χ v.2).toAdd - (χ u.2).toAdd * (χ v.1).toAdd = 0) :
    ∃ t : Option (ZMod ℓ),
      (∃ w : (ZMod p)ˣ, w ^ ℓ = u.1 ^ (mo86237_slope t).1 * v.1 ^ (mo86237_slope t).2) ∧
      (∃ w : (ZMod p)ˣ, w ^ ℓ = u.2 ^ (mo86237_slope t).1 * v.2 ^ (mo86237_slope t).2) := by
  let hPrime : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨χ, hχ⟩ := mo86237_exists_log hp hℓ hd
  obtain ⟨t, h₁, h₂⟩ := mo86237_slope_kernel (h χ)
  refine ⟨t, (hχ _).mp ?_, (hχ _).mp ?_⟩
  · simp only [map_mul, map_zpow]
    change (mo86237_slope t).1 • (χ u.1).toAdd +
      (mo86237_slope t).2 • (χ v.1).toAdd = 0
    simpa only [zsmul_eq_mul] using h₁
  · simp only [map_mul, map_zpow]
    change (mo86237_slope t).1 • (χ u.2).toAdd +
      (mo86237_slope t).2 • (χ v.2).toAdd = 0
    simpa only [zsmul_eq_mul] using h₂

private noncomputable def mo86237_ratio (S : Set ℕ) (s : ℝ) : ℝ :=
  mo86237_prime_sum S s / mo86237_prime_sum Set.univ s

private theorem mo86237_sieve_variance {ι : Type*} (T : Finset ι)
    (A : ι → Set ℕ) (S : Set ℕ) (m s : ℝ) (hs : 1 < s)
    (hpos : 0 < mo86237_prime_sum Set.univ s) :
    m ^ 2 * mo86237_ratio S s ≤
      m ^ 2 - 2 * m * (∑ i ∈ T, mo86237_ratio (A i) s)
      + (∑ i ∈ T, ∑ j ∈ T, mo86237_ratio (A i ∩ A j) s)
      + m ^ 2 * (∑ i ∈ T, mo86237_ratio (S ∩ A i) s) := by
  classical
  let I := mo86237_prime_indicator
  let w := mo86237_weight s
  have hw (p : ℕ) : 0 ≤ w p := by unfold w mo86237_weight; positivity
  have hI0 (U : Set ℕ) (p : ℕ) : 0 ≤ I U p := by unfold I mo86237_prime_indicator; split <;> norm_num
  have hprod (U V : Set ℕ) (p : ℕ) : I (U ∩ V) p = I U p * I V p := by
    by_cases hp : p.Prime <;> by_cases hu : p ∈ U <;> by_cases hv : p ∈ V <;>
      simp [I, mo86237_prime_indicator, hp, hu, hv]
  have hpoint (p : ℕ) : m ^ 2 * I S p ≤ m ^ 2 * I Set.univ p
      - 2 * m * (∑ i ∈ T, I (A i) p)
      + (∑ i ∈ T, ∑ j ∈ T, I (A i ∩ A j) p)
      + m ^ 2 * (∑ i ∈ T, I (S ∩ A i) p) := by
    by_cases hp : p.Prime
    · have htop : I Set.univ p = 1 := by simp [I, mo86237_prime_indicator, hp]
      have hsq : (∑ i ∈ T, ∑ j ∈ T, I (A i ∩ A j) p) =
          (∑ i ∈ T, I (A i) p)^2 := by
        rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => hprod (A i) (A j) p)
      rw [htop, mul_one, hsq]
      have hrewrite : m ^ 2 - 2 * m * (∑ i ∈ T, I (A i) p) +
          (∑ i ∈ T, I (A i) p)^2 = ((∑ i ∈ T, I (A i) p) - m)^2 := by ring
      rw [hrewrite]
      by_cases hmem : p ∈ S
      · have hS : I S p = 1 := by simp [I, mo86237_prime_indicator, hp, hmem]
        rw [hS, mul_one]
        by_cases he : ∃ i ∈ T, p ∈ A i
        · obtain ⟨i, hi, hpi⟩ := he
          have hSi : I (S ∩ A i) p = 1 := by simp [I, mo86237_prime_indicator, hp, hmem, hpi]
          have h1 := Finset.single_le_sum (f := fun i => I (S ∩ A i) p)
            (fun j _ => hI0 _ _) hi
          rw [hSi] at h1
          have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg m)
          rw [mul_one] at hm
          exact hm.trans (le_add_of_nonneg_left (sq_nonneg _))
        · have hz : ∑ i ∈ T, I (A i) p = 0 := Finset.sum_eq_zero fun i hi => by
            have hpi : p ∉ A i := fun hpi => he ⟨i, hi, hpi⟩
            simp [I, mo86237_prime_indicator, hp, hpi]
          rw [hz, zero_sub, neg_sq]
          exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg m) (Finset.sum_nonneg fun i _ => hI0 _ _))
      · have hS : I S p = 0 := by simp [I, mo86237_prime_indicator, hp, hmem]
        rw [hS, mul_zero]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg m) (Finset.sum_nonneg fun i _ => hI0 _ _))
    · simp [I, mo86237_prime_indicator, hp]
  let g (U : Set ℕ) (p : ℕ) := I U p * w p
  have hsum (U : Set ℕ) : HasSum (g U) (mo86237_prime_sum U s) :=
    (mo86237_summable_prime_sum U hs).hasSum
  have hg (p : ℕ) : m ^ 2 * g S p ≤ m ^ 2 * g Set.univ p
      - (2 * m) * (∑ i ∈ T, g (A i) p)
      + (∑ i ∈ T, ∑ j ∈ T, g (A i ∩ A j) p)
      + m ^ 2 * (∑ i ∈ T, g (S ∩ A i) p) := by
    have h := mul_le_mul_of_nonneg_right (hpoint p) (hw p)
    simpa only [g, add_mul, sub_mul, mul_assoc, Finset.sum_mul] using h
  have hsumfin (B : ι → Set ℕ) :
      Tendsto (fun n : ℕ => ∑ p ∈ Finset.range n, ∑ i ∈ T, g (B i) p) atTop
        (nhds (∑ i ∈ T, mo86237_prime_sum (B i) s)) := by
    have h := tendsto_finsetSum T fun i _ => (hsum (B i)).tendsto_sum_nat
    convert h using 1
    funext n
    exact Finset.sum_comm
  have hsumdouble :
      Tendsto (fun n : ℕ => ∑ p ∈ Finset.range n, ∑ i ∈ T, ∑ j ∈ T, g (A i ∩ A j) p) atTop
        (nhds (∑ i ∈ T, ∑ j ∈ T, mo86237_prime_sum (A i ∩ A j) s)) := by
    have h := tendsto_finsetSum T fun i _ => hsumfin (fun j => A i ∩ A j)
    convert h using 1
    funext n
    exact Finset.sum_comm
  have hsumr := (((((hsum Set.univ).tendsto_sum_nat).const_mul (m ^ 2)).sub
        ((hsumfin A).const_mul (2 * m))).add hsumdouble).add
      ((hsumfin (fun i => S ∩ A i)).const_mul (m ^ 2))
  have hl := le_of_tendsto_of_tendsto' (((hsum S).tendsto_sum_nat).const_mul (m ^ 2))
      hsumr (fun n => by
        have hn := Finset.sum_le_sum (s := Finset.range n) fun p _ => hg p
        simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] using hn)
  have h := div_le_div_of_nonneg_right hl hpos.le
  simpa only [mo86237_ratio, add_div, sub_div, mul_div_assoc, Finset.sum_div,
    div_self hpos.ne', mul_one] using h

private theorem mo86237_eventually_finite_sieve {ι : Type*} (T : Finset ι)
    (A : ι → Set ℕ) (S : Set ℕ) (a b : ι → ℝ)
    (hme : 0 < ∑ i ∈ T, a i)
    (hsingle : ∀ i ∈ T, Tendsto (mo86237_ratio (A i))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (a i)))
    (hpair : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Tendsto (mo86237_ratio (A i ∩ A j))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (a i * a j)))
    (hbad : ∀ i ∈ T, ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1),
      mo86237_ratio (S ∩ A i) s ≤ b i) :
    ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1),
      mo86237_ratio S s ≤ 2 / (∑ i ∈ T, a i) + ∑ i ∈ T, b i := by
  classical
  let m := ∑ i ∈ T, a i
  have ht1 : Tendsto (fun s => ∑ i ∈ T, mo86237_ratio (A i) s)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds m) := tendsto_finsetSum _ hsingle
  let c (i j : ι) := if i = j then a i else a i * a j
  have ht2 : Tendsto (fun s => ∑ i ∈ T, ∑ j ∈ T, mo86237_ratio (A i ∩ A j) s)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (∑ i ∈ T, ∑ j ∈ T, c i j)) := by
    apply tendsto_finsetSum
    intro i hi
    apply tendsto_finsetSum
    intro j hj
    by_cases h : i = j
    · subst j
      simpa [c] using hsingle i hi
    · simpa only [c, if_neg h] using hpair i hi j hj h
  have hc : ∑ i ∈ T, ∑ j ∈ T, c i j ≤ m + m ^ 2 := by
    have hc' (i : ι) (hi : i ∈ T) :
        ∑ j ∈ T, c i j ≤ a i + a i * m := by
      have hsum : ∑ j ∈ T, c i j =
          ∑ j ∈ T, ((if j = i then a i - a i * a i else 0) + a i * a j) := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases he : j = i
        · subst j
          simp [c]
        · simp [c, he, Ne.symm he]
      rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hi, ← Finset.mul_sum]
      nlinarith only [sq_nonneg (a i)]
    calc
      _ ≤ ∑ i ∈ T, (a i + a i * m) := Finset.sum_le_sum hc'
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]; change m + m * m = _; ring
  have ht := ((tendsto_const_nhds.sub (ht1.const_mul (2 * m))).add ht2 :
    Tendsto (fun s => m ^ 2 - 2 * m * (∑ i ∈ T, mo86237_ratio (A i) s) +
        (∑ i ∈ T, ∑ j ∈ T, mo86237_ratio (A i ∩ A j) s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (m ^ 2 - 2 * m * m + ∑ i ∈ T, ∑ j ∈ T, c i j)))
  have ht' := (tendsto_order.mp ht).2 (2 * m) (by nlinarith only [hc, hme])
  have hb : ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1),
      ∀ i ∈ T, mo86237_ratio (S ∩ A i) s ≤ b i := by
    exact (Filter.eventually_all_finset T).mpr hbad
  filter_upwards [ht', hb, tendsto_atTop.mp mo86237_prime_sum_atTop 1,
    self_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Ioi 1)] with s hvar hsum hden hs
  have hineq := mo86237_sieve_variance T A S m s hs (lt_of_lt_of_le zero_lt_one hden)
  have hle : (∑ i ∈ T, mo86237_ratio (S ∩ A i) s) ≤ ∑ i ∈ T, b i :=
    Finset.sum_le_sum hsum
  change mo86237_ratio S s ≤ 2 / m + ∑ i ∈ T, b i
  have hm0 : 0 < m := hme
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hm0)).mp
  have he : m ^ 2 * (2 / m + ∑ i ∈ T, b i) = 2 * m + m ^ 2 * (∑ i ∈ T, b i) := by
    field_simp
    <;> ring
  rw [he]
  linarith only [hineq, hvar, mul_le_mul_of_nonneg_left hle (sq_nonneg m)]

private theorem mo86237_large_prime_family (M : ℕ) (u : ℝ) :
    ∃ T : Finset ℕ, (∀ i ∈ T, i.Prime ∧ M ≤ i) ∧
      u ≤ ∑ i ∈ T, (1 / ((i - 1 : ℕ) : ℝ)) := by
  classical
  let f (n : ℕ) := ({p | Nat.Prime p} : Set ℕ).indicator (fun k : ℕ => 1 / (k : ℝ)) n
  have hn : ¬ Summable f := not_summable_one_div_on_primes
  have hf (n : ℕ) : 0 ≤ f n := Set.indicator_nonneg (fun i _ => by positivity) n
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf).mp hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hdiv
    (u + ∑ i ∈ Finset.range M, f i))
  let T := (Finset.range N).filter (fun i => i.Prime ∧ M ≤ i)
  refine ⟨T, fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
  let V := (Finset.range N).filter (fun i => i.Prime ∧ i < M)
  have hdis : Disjoint T V := Finset.disjoint_left.mpr fun i hi hv =>
    (not_lt_of_ge ((Finset.mem_filter.mp hi).2.2)) ((Finset.mem_filter.mp hv).2.2)
  have he : T ∪ V = (Finset.range N).filter Nat.Prime := by
    ext i
    simp only [T, V, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, hp, _⟩ | ⟨hi, hp, _⟩) <;> exact ⟨hi, hp⟩
    · rintro ⟨hi, hp⟩
      rcases lt_or_ge i M with h | h
      · exact Or.inr ⟨hi, hp, h⟩
      · exact Or.inl ⟨hi, hp, h⟩
  have hsum : (∑ i ∈ Finset.range N, f i) = (∑ i ∈ T, f i) + ∑ i ∈ V, f i := by
    rw [← Finset.sum_union hdis, he, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i.Prime <;> simp [h, f, Set.indicator]
  have hV : V ⊆ Finset.range M := fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.2
  have hv := Finset.sum_le_sum_of_subset_of_nonneg hV fun i _ _ => hf i
  have hbound : ∑ i ∈ T, f i ≤ ∑ i ∈ T, (1 / ((i - 1 : ℕ) : ℝ)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hp := (Finset.mem_filter.mp hi).2.1
    have hpos : (0 : ℝ) < ((i - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
    rw [show f i = 1 / (i : ℝ) by simp [f, Set.indicator, hp]]
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.sub_le i 1)
  have hx := hN N le_rfl
  rw [hsum] at hx
  linarith

private theorem mo86237_sieve_no_positive_density (S : Set ℕ) (M : ℕ)
    (b : ℕ → ℝ) (hb : Summable b) (hbn : ∀ i, 0 ≤ b i)
    (hap : ∀ {m : ℕ}, 0 < m →
      Tendsto (mo86237_ratio (mo86237_progression m))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 / (Nat.totient m : ℝ))))
    (hbad : ∀ i, i.Prime → M ≤ i →
      ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1),
        mo86237_ratio (S ∩ mo86237_progression i) s ≤ b i) :
    ¬ HasPositivePrimeDensity S := by
  classical
  intro hd
  obtain ⟨c, hc, hlower⟩ := mo86237_positive_density_weighted hd
  have htail := (tendsto_order.mp hb.hasSum).1 ((∑' i, b i) - c / 3) (by linarith)
  obtain ⟨U, hU⟩ := eventually_atTop.mp htail
  obtain ⟨T, hT, hlarge⟩ := mo86237_large_prime_family (max M (U.sup id + 1)) (6 / c)
  let a (i : ℕ) := 1 / ((i - 1 : ℕ) : ℝ)
  let m := ∑ i ∈ T, a i
  have hm : 0 < m := lt_of_lt_of_le (by positivity : 0 < 6 / c) hlarge
  have hdis : Disjoint U T := Finset.disjoint_left.mpr fun i hi ht => by
    have hh := Finset.le_sup (f := id) hi
    change i ≤ U.sup id at hh
    have hlt : U.sup id + 1 ≤ i := le_trans (le_max_right _ _) (hT i ht).2
    exact (by omega : False)
  have hsmall : (∑ i ∈ T, b i) < c / 3 := by
    have hu := hU U le_rfl
    have ht := hb.sum_le_tsum (U ∪ T) (fun i _ => hbn i)
    rw [Finset.sum_union hdis] at ht
    linarith
  have hsingle (i : ℕ) (hi : i ∈ T) :
      Tendsto (mo86237_ratio (mo86237_progression i))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (a i)) := by
    have hp := (hT i hi).1
    simpa [a, Nat.totient_prime hp] using hap hp.pos
  have hpair (i : ℕ) (hi : i ∈ T) (j : ℕ) (hj : j ∈ T) (hij : i ≠ j) :
      Tendsto (mo86237_ratio (mo86237_progression i ∩ mo86237_progression j))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (a i * a j)) := by
    have hi' := (hT i hi).1
    have hj' := (hT j hj).1
    have hcop := (Nat.coprime_primes hi' hj').mpr hij
    have he : mo86237_progression i ∩ mo86237_progression j = mo86237_progression (i * j) := by
      ext k
      exact ⟨fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2, fun h =>
        ⟨dvd_trans (dvd_mul_right i j) h, dvd_trans (dvd_mul_left j i) h⟩⟩
    simp only [a]
    rw [he, one_div_mul_one_div, ← Nat.cast_mul, ← Nat.totient_prime hi',
      ← Nat.totient_prime hj', ← Nat.totient_mul hcop]
    exact hap (Nat.mul_pos hi'.pos hj'.pos)
  have hu := mo86237_eventually_finite_sieve T mo86237_progression S a b hm hsingle hpair
    (fun i hi => hbad i (hT i hi).1 ((le_max_left _ _).trans (hT i hi).2))
  have hr : 2 / m ≤ c / 3 := by
    apply (div_le_iff₀ hm).mpr
    have hh := (div_le_iff₀ hc).mp (show 6 / c ≤ m from hlarge)
    nlinarith
  have hfalse : ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Ioi 1), False := by
    filter_upwards [hu, hlower] with s hupper hlow
    change c ≤ mo86237_ratio S s at hlow
    linarith
  obtain ⟨_, hf⟩ := hfalse.exists
  exact hf

private def mo86237_det₂ {F : Type*} [CommRing F] (u v : F × F) : F :=
  u.1 * v.2 - u.2 * v.1

private theorem mo86237_det₂_proportional {F : Type*} [Field F] {u v : F × F}
    (hu : u ≠ 0) (hd : mo86237_det₂ u v = 0) : ∃ c : F, v = c • u := by
  by_cases h : u.1 = 0
  · have h₂ : u.2 ≠ 0 := fun h₂ => hu (Prod.ext h h₂)
    have h₁ : v.1 = 0 := by
      unfold mo86237_det₂ at hd
      rw [h, zero_mul, zero_sub, neg_eq_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_left h₂
    refine ⟨v.2 / u.2, Prod.ext ?_ ?_⟩
    · change v.1 = (v.2 / u.2) * u.1
      simp [h, h₁]
    · change v.2 = (v.2 / u.2) * u.2
      rw [div_mul_cancel₀ _ h₂]
  · refine ⟨v.1 / u.1, Prod.ext ?_ ?_⟩
    · change v.1 = (v.1 / u.1) * u.1
      rw [div_mul_cancel₀ _ h]
    · change v.2 = (v.1 / u.1) * u.2
      apply mul_left_cancel₀ h
      unfold mo86237_det₂ at hd
      calc
        u.1 * v.2 = u.2 * v.1 := sub_eq_zero.mp hd
        _ = u.1 * (v.1 / u.1 * u.2) := by field_simp

private theorem mo86237_proportional_pencils {F : Type*} [Field F] {a b c d : F × F}
    (hab : mo86237_det₂ a b ≠ 0)
    (h₀ : mo86237_det₂ a c = 0)
    (h₁ : mo86237_det₂ a d + mo86237_det₂ b c = 0)
    (h₂ : mo86237_det₂ b d = 0) : ∃ r : F, c = r • a ∧ d = r • b := by
  have ha : a ≠ 0 := by
    intro he
    apply hab
    subst a
    simp [mo86237_det₂]
  have hb : b ≠ 0 := by
    intro he
    apply hab
    subst b
    simp [mo86237_det₂]
  obtain ⟨r, hr⟩ := mo86237_det₂_proportional ha h₀
  obtain ⟨s, hs⟩ := mo86237_det₂_proportional hb h₂
  have hsr : (s - r) * mo86237_det₂ a b = 0 := by
    rw [hr, hs] at h₁
    simp only [mo86237_det₂, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ ⊢
    linear_combination h₁
  have he : s = r := sub_eq_zero.mp ((mul_eq_zero.mp hsr).resolve_right hab)
  exact ⟨r, hr, he ▸ hs⟩

private theorem mo86237_slope_polynomial {F : Type*} [Field F] {a b c d : F × F}
    (h : mo86237_det₂ a c ≠ 0 ∨
      mo86237_det₂ a d + mo86237_det₂ b c ≠ 0 ∨ mo86237_det₂ b d ≠ 0) :
    ∃ f : Polynomial F, f ≠ 0 ∧ f.natDegree ≤ 2 ∧
      ∀ q : F, f.eval q = mo86237_det₂ (a + q • b) (c + q • d) := by
  let A := mo86237_det₂ a c
  let B := mo86237_det₂ a d + mo86237_det₂ b c
  let C := mo86237_det₂ b d
  let f : Polynomial F := Polynomial.C A + Polynomial.monomial 1 B + Polynomial.monomial 2 C
  have h₀ : f.coeff 0 = A := by simp [f, Polynomial.coeff_monomial]
  have h₁ : f.coeff 1 = B := by simp [f, Polynomial.coeff_monomial]
  have h₂ : f.coeff 2 = C := by simp [f, Polynomial.coeff_monomial]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro hf
    rw [hf, Polynomial.coeff_zero] at h₀ h₁ h₂
    exact h.elim (fun h => h h₀.symm) fun h =>
      h.elim (fun h => h h₁.symm) (fun h => h h₂.symm)
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hn1 : 1 ≠ n := by omega
    have hn2 : 2 ≠ n := by omega
    simp [f, Polynomial.coeff_C, Polynomial.coeff_monomial, hn0, hn1, hn2]
  · intro q
    simp [f, A, B, C, mo86237_det₂, Polynomial.eval_monomial, smul_eq_mul]
    ring

private theorem mo86237_finite_field_roots {F : Type*} [Field F] [Fintype F]
    (f : Polynomial F) (hf : f ≠ 0) :
    (Finset.univ.filter fun q : F => f.eval q = 0).card ≤ f.natDegree := by
  classical
  calc
    _ ≤ f.roots.toFinset.card := Finset.card_le_card (by
      intro q hq
      have he := (Finset.mem_filter.mp hq).2
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr he))
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' _


private def slopeUnit {l : ℕ} (A : Matrix (Fin 2) (Fin 2) ℚˣ) (i : Fin 2)
    (t : Option (ZMod l)) : ℚˣ :=
  A i 0 ^ (mo86237_slope t).1 * A i 1 ^ (mo86237_slope t).2

private theorem slopeUnit_reduces {l p : ℕ} [Fact p.Prime] {A : Matrix (Fin 2) (Fin 2) ℚˣ}
    {B : Matrix (Fin 2) (Fin 2) (ZMod p)ˣ}
    (h : ∀ i j, ReducesCoordinateTo p (A i j).val (B i j).val)
    (t : Option (ZMod l)) (i : Fin 2) :
    ReducesCoordinateTo p (slopeUnit A i t).val
      (B i 0 ^ (mo86237_slope t).1 * B i 1 ^ (mo86237_slope t).2).val :=
  mo86237_reduction_mul (reduction_unit_zpow (h i 0) _) (reduction_unit_zpow (h i 1) _)

private theorem slope_weight {l : ℕ} (A : Matrix (Fin 2) (Fin 2) ℚˣ)
    (L : ℚˣ →* Multiplicative ℤ) (i : Fin 2) (t : Option (ZMod l)) :
    weightMod l L (slopeUnit A i t) =
      ((mo86237_slope t).1 : ZMod l) * weightMod l L (A i 0) +
      ((mo86237_slope t).2 : ZMod l) * weightMod l L (A i 1) := by
  unfold weightMod slopeUnit
  rw [map_mul, map_zpow, map_zpow]
  change ((((mo86237_slope t).1 • (L (A i 0)).toAdd +
    (mo86237_slope t).2 • (L (A i 1)).toAdd : ℤ)) : ZMod l) = _
  simp only [zsmul_eq_mul, Int.cast_id, Int.cast_add, Int.cast_mul]

private theorem slope_weight_cases {l : ℕ} [NeZero l] (A : Matrix (Fin 2) (Fin 2) ℚˣ)
    (L : ℚˣ →* Multiplicative ℤ) (i : Fin 2) (t : Option (ZMod l)) :
    weightMod l L (slopeUnit A i t) =
      match t with
      | none => weightMod l L (A i 1)
      | some q => weightMod l L (A i 0) + q * weightMod l L (A i 1) := by
  rw [slope_weight]
  cases t with
  | none => simp [mo86237_slope]
  | some q =>
    have hq : ((q.val : ℤ) : ZMod l) = q := by
      simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val q
    simp only [mo86237_slope, Int.cast_one, hq, one_mul]

private theorem some_slope_weight_ne {l : ℕ} [Fact l.Prime] (A : Matrix (Fin 2) (Fin 2) ℚˣ)
    (L : ℚˣ →* Multiplicative ℤ) (hD : (A.map (weightMod l L)).det ≠ 0)
    (t : Option (ZMod l)) :
    weightMod l L (slopeUnit A 0 t) ≠ 0 ∨ weightMod l L (slopeUnit A 1 t) ≠ 0 := by
  rw [slope_weight_cases, slope_weight_cases]
  by_contra h
  push Not at h
  apply hD
  simp only [Matrix.det_fin_two, Matrix.map_apply]
  cases t with
  | none => simp [h.1, h.2]
  | some q =>
    have h₀ : weightMod l L (A 0 0) = -q * weightMod l L (A 0 1) := by
      linear_combination h.1
    have h₁ : weightMod l L (A 1 0) = -q * weightMod l L (A 1 1) := by
      linear_combination h.2
    rw [h₀, h₁]
    ring

private theorem prime_sum_le_finset_cover {ι : Type*} (F : Finset ι) (T : Set ℕ)
    (U : ι → Set ℕ) (hc : ∀ p ∈ T, ∃ i ∈ F, p ∈ U i) {s : ℝ} (hs : 1 < s) :
    mo86237_prime_sum T s ≤ ∑ i ∈ F, mo86237_prime_sum (U i) s := by
  classical
  have hw (p : ℕ) : 0 ≤ mo86237_weight s p := by unfold mo86237_weight; positivity
  have hn (p : ℕ) (i : ι) : 0 ≤ mo86237_prime_indicator (U i) p * mo86237_weight s p := by
    have hp : 0 ≤ mo86237_prime_indicator (U i) p := by
      unfold mo86237_prime_indicator
      split <;> norm_num
    exact mul_nonneg hp (hw p)
  have hterm (p : ℕ) :
      mo86237_prime_indicator T p * mo86237_weight s p ≤
        ∑ i ∈ F, mo86237_prime_indicator (U i) p * mo86237_weight s p := by
    by_cases hp : p.Prime ∧ p ∈ T
    · obtain ⟨i, hi, hUi⟩ := hc p hp.2
      have ht := Finset.single_le_sum (f := fun i =>
        mo86237_prime_indicator (U i) p * mo86237_weight s p) (fun j _ => hn p j) hi
      simpa only [mo86237_prime_indicator, if_pos hp, if_pos (show p.Prime ∧ p ∈ U i from ⟨hp.1, hUi⟩),
        one_mul] using ht
    · rw [show mo86237_prime_indicator T p = 0 from if_neg hp, zero_mul]
      exact Finset.sum_nonneg fun i _ => hn p i
  have hSum (V : Finset ι) :
      Summable (fun p : ℕ => ∑ i ∈ V, mo86237_prime_indicator (U i) p * mo86237_weight s p) := by
    induction V using Finset.induction_on with
    | empty => simp
    | insert i V hi ih =>
      simp only [Finset.sum_insert hi]
      exact (mo86237_summable_prime_sum (U i) hs).add ih
  have h := (mo86237_summable_prime_sum T hs).tsum_le_tsum hterm (hSum F)
  rw [Summable.tsum_finsetSum (fun i _ => mo86237_summable_prime_sum (U i) hs)] at h
  exact h

private theorem slope_cover (Γ : Subgroup (TorusPoints ℚ)) (x y : Γ) {l : ℕ} (hl : l.Prime)
    (p : ℕ) (hp : p ∈ cyclicReductionPrimes Γ ∩ mo86237_progression l) :
    ∃ t : Option (ZMod l),
      p ∈ binomialGoodPrimes l (radicandInt l (slopeUnit (unitMatrix x.val y.val) 0 t))
        (radicandInt l (slopeUnit (unitMatrix x.val y.val) 1 t)) := by
  letI : Fact p.Prime := ⟨hp.1.1⟩
  obtain ⟨u, hu⟩ := hp.1.2.1 x
  obtain ⟨v, hv⟩ := hp.1.2.1 y
  obtain ⟨t, h₀, h₁⟩ := mo86237_power_relation_fixed_slope hp.1.1 hl hp.2 u v (by
    intro χ
    have hh := matrix_log_det_of_cyclic Γ hp.1 x y u v hu hv χ
    rw [Matrix.det_fin_two] at hh
    change (χ u.1).toAdd * (χ v.2).toAdd - (χ v.1).toAdd * (χ u.2).toAdd = 0 at hh
    simpa only [mul_comm (χ v.1).toAdd] using hh)
  have he (i : Fin 2) := slopeUnit_reduces (matrix_reduces hu hv) t i
  exact ⟨t, hp.1.1, hp.2, cast_radicand_has_root hl.pos (he 0) h₀,
    cast_radicand_has_root hl.pos (he 1) h₁⟩

private def slopeDet {l : ℕ} (A : Matrix (Fin 2) (Fin 2) ℚˣ)
    (L M : ℚˣ →* Multiplicative ℤ) (t : Option (ZMod l)) : ZMod l :=
  weightMod l L (slopeUnit A 0 t) * weightMod l M (slopeUnit A 1 t) -
    weightMod l L (slopeUnit A 1 t) * weightMod l M (slopeUnit A 0 t)

private theorem few_bad_slopes {l : ℕ} [Fact l.Prime] (A : Matrix (Fin 2) (Fin 2) ℚˣ)
    (L M : ℚˣ →* Multiplicative ℤ) (hD : (A.map (weightMod l L)).det ≠ 0)
    (i j k v : Fin 2)
    (hC : weightMod l L (A i j) * weightMod l M (A k v) ≠
      weightMod l M (A i j) * weightMod l L (A k v)) :
    (Finset.univ.filter (fun t : Option (ZMod l) => slopeDet A L M t = 0)).card ≤ 3 := by
  classical
  let X := A.map (weightMod l L)
  let Y := A.map (weightMod l M)
  let a := (X 0 0, X 1 0)
  let b := (X 0 1, X 1 1)
  let c := (Y 0 0, Y 1 0)
  let d := (Y 0 1, Y 1 1)
  have hdet : mo86237_det₂ a b ≠ 0 := by
    change X.det ≠ 0 at hD
    rw [Matrix.det_fin_two] at hD
    simpa only [a, b, mo86237_det₂, mul_comm (X 1 0)] using hD
  have hc : mo86237_det₂ a c ≠ 0 ∨
      mo86237_det₂ a d + mo86237_det₂ b c ≠ 0 ∨ mo86237_det₂ b d ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨r, hr, hs⟩ := mo86237_proportional_pencils hdet h.1 h.2.1 h.2.2
    have he : Y = r • X := by
      ext k v
      fin_cases k <;> fin_cases v
      · exact congrArg Prod.fst hr
      · exact congrArg Prod.fst hs
      · exact congrArg Prod.snd hr
      · exact congrArg Prod.snd hs
    apply hC
    change X i j * Y k v = Y i j * X k v
    rw [he]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  obtain ⟨f, hf, hf₂, he⟩ := mo86237_slope_polynomial hc
  let B := Finset.univ.filter (fun q : ZMod l => f.eval q = 0)
  have hB : B.card ≤ 2 := by
    have hB' := (mo86237_finite_field_roots f hf).trans hf₂
    convert hB' using 1
    congr 1
    apply congrArg Finset.card
    ext q
    simp [B]
  let T := insert none (B.image some)
  have hsub : (Finset.univ.filter (fun t : Option (ZMod l) => slopeDet A L M t = 0)) ⊆ T := by
    intro t ht
    cases t with
    | none => exact Finset.mem_insert_self _ _
    | some q =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image_of_mem
      have hh := (Finset.mem_filter.mp ht).2
      simp only [slopeDet, slope_weight_cases] at hh
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [he]
      exact hh
  have hT : T.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans hB))
  exact (Finset.card_le_card hsub).trans hT

private theorem rankTwo_pencil_density (Γ : Subgroup (TorusPoints ℚ)) (x y : Γ)
    (L M : ℚˣ →* Multiplicative ℤ)
    (A : Matrix (Fin 2) (Fin 2) ℚˣ) (hA : A = unitMatrix x.val y.val)
    (hD : (valuationMatrix L A).det ≠ 0)
    (i j k v : Fin 2)
    (hC : (valuationMatrix L A) i j * (valuationMatrix M A) k v ≠
      (valuationMatrix M A) i j * (valuationMatrix L A) k v) :
    ∃ B, ∀ l : ℕ, l.Prime → B ≤ l → ∀ᶠ s in nhdsWithin (1 : ℝ) (Ioi 1),
      mo86237_ratio (cyclicReductionPrimes Γ ∩ mo86237_progression l) s ≤
        36 * (l : ℝ) ^ (-(2 : ℝ)) := by
  classical
  let D := (valuationMatrix L A).det
  let C := (valuationMatrix L A) i j * (valuationMatrix M A) k v -
    (valuationMatrix M A) i j * (valuationMatrix L A) k v
  refine ⟨max D.natAbs C.natAbs + 1, fun l hl hlarge => ?_⟩
  letI : Fact l.Prime := ⟨hl⟩
  have hDn : (D : ZMod l) ≠ 0 :=
    cast_ne_zero_of_natAbs_lt hD ((le_max_left _ _).trans_lt hlarge)
  have hCn : (C : ZMod l) ≠ 0 :=
    cast_ne_zero_of_natAbs_lt (sub_ne_zero.mpr hC) ((le_max_right _ _).trans_lt hlarge)
  have hd : (A.map (weightMod l L)).det ≠ 0 := (weight_matrix_det L A) ▸ hDn
  have hc : weightMod l L (A i j) * weightMod l M (A k v) ≠
      weightMod l M (A i j) * weightMod l L (A k v) := by
    apply sub_ne_zero.mp
    simpa only [C, Int.cast_sub, Int.cast_mul, valuationMatrix, Matrix.map_apply, weightMod] using hCn
  let B := Finset.univ.filter (fun t : Option (ZMod l) => slopeDet A L M t = 0)
  have hB : B.card ≤ 3 := few_bad_slopes A L M hd i j k v hc
  let U (t : Option (ZMod l)) :=
    binomialGoodPrimes l (radicandInt l (slopeUnit A 0 t)) (radicandInt l (slopeUnit A 1 t))
  let a : ℝ := 3 / (((l - 1) * l : ℕ) : ℝ)
  let b : ℝ := 3 / (((l - 1) * (l * l) : ℕ) : ℝ)
  let bound (t : Option (ZMod l)) : ℝ := (if t ∈ B then a else 0) + b
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbound (t : Option (ZMod l)) :
      ∀ᶠ s in nhdsWithin (1 : ℝ) (Ioi 1), mo86237_ratio (U t) s ≤ bound t := by
    by_cases h : t ∈ B
    · obtain ⟨i, hi⟩ : ∃ i : Fin 2, weightMod l L (slopeUnit A i t) ≠ 0 := by
        rcases some_slope_weight_ne A L hd t with h0 | h1
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
      have hsub : U t ⊆ binomialGoodPrimes l (radicandInt l (slopeUnit A i t)) 1 := by
        intro p hp
        refine ⟨hp.1, hp.2.1, ?_, 1, by simp⟩
        fin_cases i
        · exact hp.2.2.1
        · exact hp.2.2.2
      filter_upwards [radical_density_one hl (slopeUnit A i t) L hi,
          tendsto_atTop.mp mo86237_prime_sum_atTop 1,
          self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with s hrad hspos hs
      have hh := div_le_div_of_nonneg_right (mo86237_prime_sum_mono hsub hs) (zero_le_one.trans hspos)
      have hR : a ≤ bound t := by
        rw [show bound t = a + b by simp only [bound, if_pos h]]
        exact le_add_of_nonneg_right hb
      exact hh.trans (hrad.trans hR)
    · have h' : slopeDet A L M t ≠ 0 := fun h' => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
      filter_upwards [radical_density_two hl (slopeUnit A 0 t) (slopeUnit A 1 t) L M (by simpa only [slopeDet, mul_comm (weightMod l M (slopeUnit A 0 t))] using h')] with s hs
      simpa only [mo86237_ratio, U, bound, if_neg h, zero_add] using hs
  have hh : ∀ᶠ s in nhdsWithin (1 : ℝ) (Ioi 1),
      ∀ t : Option (ZMod l), mo86237_ratio (U t) s ≤ bound t :=
    Filter.eventually_all.mpr hbound
  filter_upwards [hh, tendsto_atTop.mp mo86237_prime_sum_atTop 1,
    self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1)] with s hh hpos hs
  have hcover := prime_sum_le_finset_cover (Finset.univ : Finset (Option (ZMod l)))
    (cyclicReductionPrimes Γ ∩ mo86237_progression l) U
    (fun p hp => by
      obtain ⟨t, ht⟩ := slope_cover Γ x y hl p hp
      exact ⟨t, Finset.mem_univ _, by simpa only [U, hA] using ht⟩) hs
  have hsum : (∑ t : Option (ZMod l), bound t) ≤ 3 * a + ((l : ℝ) + 1) * b := by
    have hfilter : (Finset.univ.filter fun t => t ∈ B) = B := by ext t; simp
    simp only [bound, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_option, ZMod.card, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul]
    have hb' : (B.card : ℝ) ≤ 3 := by exact_mod_cast hB
    exact add_le_add (mul_le_mul_of_nonneg_right hb' ha) le_rfl
  have hnumeric : 3 * a + ((l : ℝ) + 1) * b ≤ 36 * (l : ℝ) ^ (-(2 : ℝ)) := by
    have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl.two_le
    have hl0 : 0 < (l : ℝ) := by linarith
    have hl1 : 0 < (l : ℝ) - 1 := by linarith
    unfold a b
    rw [Real.rpow_neg (Nat.cast_nonneg l)]
    norm_num
    simp only [Nat.cast_mul, Nat.cast_sub hl.one_lt.le, Nat.cast_one]
    field_simp
    nlinarith [sq_nonneg ((l : ℝ) - 2)]
  calc
    _ ≤ (∑ t : Option (ZMod l), mo86237_ratio (U t) s) := by
      simpa only [mo86237_ratio, Finset.sum_div] using
        div_le_div_of_nonneg_right hcover (zero_le_one.trans hpos)
    _ ≤ ∑ t : Option (ZMod l), bound t := Finset.sum_le_sum (fun t _ => hh t)
    _ ≤ _ := hsum.trans hnumeric


theorem OMA.solution : type_of% @OMA.S_mo_86237.main := by
  intro Γ hRank hDensity
  obtain ⟨e⟩ := hRank
  let x := e (Multiplicative.ofAdd (1, 0))
  let y := e (Multiplicative.ofAdd (0, 1))
  apply mo86237_of_singular Γ e
  change mo86237_singular x.val y.val
  by_contra hn
  obtain ⟨L, hL⟩ := mo86237_nonzero_valuation_det x.val y.val hn
  let A := unitMatrix x.val y.val
  let M := valuationMatrix L A
  have hd : M.det ≠ 0 := by
    simpa [M, A, valuationMatrix, unitMatrix, Matrix.det_fin_two,
      mul_comm (L x.val.2).toAdd (L y.val.1).toAdd] using hL
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hd
    simp [Matrix.det_fin_two, h]
  let b (l : ℕ) : ℝ := 36 * (l : ℝ) ^ (-(2 : ℝ))
  have hs : Summable b := (Real.summable_nat_rpow.mpr (by norm_num : -(2 : ℝ) < -1)).mul_left _
  have hb (l : ℕ) : 0 ≤ b l := by dsimp [b]; positivity
  suffices hh : ∃ B, ∀ l : ℕ, l.Prime → B ≤ l →
      ∀ᶠ s in nhdsWithin (1 : ℝ) (Ioi 1),
        mo86237_ratio (cyclicReductionPrimes Γ ∩ mo86237_progression l) s ≤ b l by
    obtain ⟨B, hB⟩ := hh
    exact mo86237_sieve_no_positive_density (cyclicReductionPrimes Γ) B b hs hb
      (fun {_} hm => progression_limit hm) hB hDensity
  by_cases hv : ∀ (r : Mo86237Prime) a c,
      M i j * (mo86237_val r (A a c)).toAdd =
        M a c * (mo86237_val r (A i j)).toAdd
  · obtain ⟨B, hB⟩ := rankOne_pencil_density Γ x y L A rfl M rfl i j hij hd hv
    refine ⟨B, fun l hpr hlarge => ?_⟩
    filter_upwards [hB l hpr hlarge] with s h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · push Not at hv
    obtain ⟨r, a, c, h⟩ := hv
    apply rankTwo_pencil_density Γ x y L (mo86237_val r) A rfl hd i j a c
    change M i j * (mo86237_val r (A a c)).toAdd ≠
      (mo86237_val r (A i j)).toAdd * M a c
    rwa [mul_comm (mo86237_val r (A i j)).toAdd]

