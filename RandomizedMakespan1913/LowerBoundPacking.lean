module

public import RandomizedMakespan1913.Defs

@[expose] public section

namespace RandomizedMakespan1913

open scoped Classical

/-!
# Section 6 (Part 1): Lin's Adversary Packing, Online Collision, and Yao Bound

Formalizes Lin's branching adversary family with tuned parameters `U = 38228 / 10^6`
and `V = 60663 / 10^6`:
- Exact integer scaling by `N = m^m * h!`
- Exact prefix volumes and offline optima `OPT(I_i) = p_i`, `OPT(J_r) = U_r`, `OPT(J'_r) = 2 U_r`
  via backward greedy packing (`pack_backward_greedy`) and sand filling (`pack_sand_units`)
- Online collision bound `C(J_r) + C(J'_r) ≥ 4 U_r + ℓ_r + ℓ_{h+r}` for any `D : DetAlg m`
- Yao's minimax bound `(1 + 4 H_m) / (Q_m + 3 H_m) ≤ R_m m`.
-/

noncomputable section

def lb_h (m : ℕ) : ℕ := m / 2
def lb_K (m : ℕ) : ℕ := (38228 * m) / 1000000
def lb_D0 (m : ℕ) : ℕ := (60663 * m) / 1000000
def lb_N (m : ℕ) : ℕ := m ^ m * (lb_h m).factorial

lemma lb_N_pos {m : ℕ} (hm : 10000 ≤ m) : 0 < lb_N m := by
  unfold lb_N
  exact Nat.mul_pos (pow_pos (by omega) m) (Nat.factorial_pos _)

lemma lb_param_ineqs {m : ℕ} (hm : 10000 ≤ m) :
    1 ≤ lb_K m ∧ lb_K m ≤ lb_D0 m ∧ lb_D0 m < lb_h m ∧
    lb_h m + lb_D0 m < m ∧ lb_h m ≤ m - lb_h m ∧ 2 ≤ lb_h m - lb_K m := by
  unfold lb_h lb_K lb_D0
  omega

def lb_pNat (m i : ℕ) : ℕ :=
  let h := lb_h m
  let d := lb_D0 m
  if i ≤ h then
    (m - d) * (m - 1) ^ (m - d - i) * m ^ (d + i - 1) * h.factorial
  else if i ≤ h + d then
    (m - 1) ^ (m - h - d) * m ^ (h + d) * h.factorial
  else
    (m - 1) ^ (m - i) * m ^ i * h.factorial

def lb_sandCnt (m : ℕ) : ℕ :=
  let h := lb_h m
  let d := lb_D0 m
  (m - d) * (m - 1) ^ (m - d) * m ^ d * h.factorial

def lb_UrNat (m r : ℕ) : ℕ :=
  m * m ^ m * ((lb_h m).factorial / (lb_h m - r))

def lb_q (m : ℕ) : ℝ := ((m - 1 : ℕ) : ℝ) / (m : ℝ)
def lb_pReal (m i : ℕ) : ℝ := (lb_pNat m i : ℝ) / (lb_N m : ℝ)
def lb_UrReal (m r : ℕ) : ℝ := (m : ℝ) / ((lb_h m - r : ℕ) : ℝ)

def lb_Hm (m : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (lb_K m), (1 : ℝ) / ((lb_h m - (r + 1) : ℕ) : ℝ)

def lb_Qm (m : ℕ) : ℝ :=
  1 - (lb_K m : ℝ) / (m : ℝ) * (lb_q m) ^ (m - lb_h m - lb_D0 m) -
    (1 - (lb_D0 m : ℝ) / (m : ℝ)) * (lb_q m) ^ (m - lb_D0 m - lb_K m)

lemma lb_pReal_eq {m : ℕ} (hm : 10000 ≤ m) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    let h := lb_h m
    let d := lb_D0 m
    let q := lb_q m
    let A0 := q ^ (m - h - d)
    let a0 := (1 - (d : ℝ) / (m : ℝ)) * A0
    lb_pReal m i =
      if i ≤ h then a0 * q ^ (h - i)
      else if i ≤ h + d then A0
      else q ^ (m - i) := by
  intro h d q A0 a0
  have hp := lb_param_ineqs hm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hfac_pos : (0 : ℝ) < (h.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold lb_pReal lb_pNat lb_N
  dsimp only [h, d, a0, A0, q, lb_q]
  by_cases h1 : i ≤ lb_h m
  · simp only [h1, ↓reduceIte]
    have hsub1 : ((m - lb_D0 m : ℕ) : ℝ) = (m : ℝ) - (lb_D0 m : ℝ) := Nat.cast_sub (by omega)
    have hexp : (m - lb_h m - lb_D0 m) + (lb_h m - i) = m - lb_D0 m - i := by omega
    have hpow_m : (m : ℝ) ^ m = (m : ℝ) ^ (m - lb_D0 m - i) * (m : ℝ) ^ (lb_D0 m + i - 1) * (m : ℝ) := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    have hq_add : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - lb_h m - lb_D0 m) *
        (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (lb_h m - i) =
        (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - lb_D0 m - i) := by
      rw [← pow_add, hexp]
    rw [mul_assoc (1 - (lb_D0 m : ℝ) / (m : ℝ)), hq_add, div_pow]
    push_cast
    rw [hsub1, hpow_m]
    have hmp1 : (m : ℝ) ^ (m - lb_D0 m - i) ≠ 0 := pow_ne_zero _ (ne_of_gt hm_pos)
    have hmp2 : (m : ℝ) ^ (lb_D0 m + i - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hm_pos)
    field_simp [ne_of_gt hm_pos, ne_of_gt hfac_pos, hmp1, hmp2]
  · by_cases h2 : i ≤ lb_h m + lb_D0 m
    · simp only [h1, h2, ↓reduceIte]
      have hpow_m : (m : ℝ) ^ m = (m : ℝ) ^ (m - lb_h m - lb_D0 m) * (m : ℝ) ^ (lb_h m + lb_D0 m) := by
        rw [← pow_add]; congr 1; omega
      rw [div_pow]
      push_cast
      rw [hpow_m]
      have hmp1 : (m : ℝ) ^ (m - lb_h m - lb_D0 m) ≠ 0 := pow_ne_zero _ (ne_of_gt hm_pos)
      have hmp2 : (m : ℝ) ^ (lb_h m + lb_D0 m) ≠ 0 := pow_ne_zero _ (ne_of_gt hm_pos)
      field_simp [ne_of_gt hm_pos, ne_of_gt hfac_pos, hmp1, hmp2]
    · simp only [h1, h2, ↓reduceIte]
      have hpow_m : (m : ℝ) ^ m = (m : ℝ) ^ (m - i) * (m : ℝ) ^ i := by
        rw [← pow_add]; congr 1; omega
      rw [div_pow]
      push_cast
      rw [hpow_m]
      have hmp1 : (m : ℝ) ^ (m - i) ≠ 0 := pow_ne_zero _ (ne_of_gt hm_pos)
      have hmp2 : (m : ℝ) ^ i ≠ 0 := pow_ne_zero _ (ne_of_gt hm_pos)
      field_simp [ne_of_gt hm_pos, ne_of_gt hfac_pos, hmp1, hmp2]

lemma lb_sandCnt_div_N {m : ℕ} (hm : 10000 ≤ m) :
    (lb_sandCnt m : ℝ) / (lb_N m : ℝ) =
      (m : ℝ) * (1 - (lb_D0 m : ℝ) / (m : ℝ)) * (lb_q m) ^ (m - lb_D0 m) := by
  have hp := lb_param_ineqs hm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hfac_pos : (0 : ℝ) < ((lb_h m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold lb_sandCnt lb_N lb_q
  have hsub : ((m - lb_D0 m : ℕ) : ℝ) = (m : ℝ) - (lb_D0 m : ℝ) := Nat.cast_sub (by omega)
  have hpow_m : (m : ℝ) ^ m = (m : ℝ) ^ (m - lb_D0 m) * (m : ℝ) ^ (lb_D0 m) := by
    rw [← pow_add]; congr 1; omega
  rw [div_pow]
  push_cast
  rw [hsub, hpow_m]
  have hmp1 : (m : ℝ) ^ (m - lb_D0 m) ≠ 0 := pow_ne_zero _ (ne_of_gt hm_pos)
  have hmp2 : (m : ℝ) ^ (lb_D0 m) ≠ 0 := pow_ne_zero _ (ne_of_gt hm_pos)
  field_simp [ne_of_gt hm_pos, ne_of_gt hfac_pos, hmp1, hmp2]

lemma lb_UrNat_div_N {m : ℕ} (hm : 10000 ≤ m) {r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ lb_K m) :
    (lb_UrNat m r : ℝ) / (lb_N m : ℝ) = lb_UrReal m r := by
  have hp := lb_param_ineqs hm
  have hhr_pos : 0 < lb_h m - r := by omega
  have hdvd : (lb_h m - r) ∣ (lb_h m).factorial := Nat.dvd_factorial hhr_pos (by omega)
  have hmul : (lb_h m).factorial / (lb_h m - r) * (lb_h m - r) = (lb_h m).factorial :=
    Nat.div_mul_cancel hdvd
  have hmul_r : (((lb_h m).factorial / (lb_h m - r) : ℕ) : ℝ) * ((lb_h m - r : ℕ) : ℝ) =
      ((lb_h m).factorial : ℝ) := by exact_mod_cast hmul
  have hm_pos : (0 : ℝ) < m := by positivity
  have hmp_pos : (0 : ℝ) < (m : ℝ) ^ m := pow_pos hm_pos m
  have hfac_pos : (0 : ℝ) < ((lb_h m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hhr_rpos : (0 : ℝ) < ((lb_h m - r : ℕ) : ℝ) := Nat.cast_pos.mpr hhr_pos
  unfold lb_UrNat lb_N lb_UrReal
  push_cast
  rw [div_eq_div_iff (ne_of_gt (mul_pos hmp_pos hfac_pos)) (ne_of_gt hhr_rpos)]
  calc (m : ℝ) * (m : ℝ) ^ m * (((lb_h m).factorial / (lb_h m - r) : ℕ) : ℝ) * ((lb_h m - r : ℕ) : ℝ)
      = (m : ℝ) * (m : ℝ) ^ m * ((((lb_h m).factorial / (lb_h m - r) : ℕ) : ℝ) * ((lb_h m - r : ℕ) : ℝ)) := by ring
    _ = (m : ℝ) * ((m : ℝ) ^ m * ((lb_h m).factorial : ℝ)) := by rw [hmul_r]; ring

lemma lb_UrNat_mul_hr {m : ℕ} (hm : 10000 ≤ m) {r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ lb_K m) :
    (lb_h m - r) * lb_UrNat m r = m * lb_N m := by
  have hp := lb_param_ineqs hm
  have hdvd : (lb_h m - r) ∣ (lb_h m).factorial := Nat.dvd_factorial (by omega) (by omega)
  have hmul : (lb_h m - r) * ((lb_h m).factorial / (lb_h m - r)) = (lb_h m).factorial :=
    Nat.mul_div_cancel' hdvd
  unfold lb_UrNat lb_N
  calc (lb_h m - r) * (m * m ^ m * ((lb_h m).factorial / (lb_h m - r)))
      = m * m ^ m * ((lb_h m - r) * ((lb_h m).factorial / (lb_h m - r))) := by ring
    _ = m * (m ^ m * (lb_h m).factorial) := by rw [hmul]; ring

lemma lb_pNat_pos {m : ℕ} (hm : 10000 ≤ m) {i : ℕ} (_hi1 : 1 ≤ i) (_him : i ≤ m) :
    0 < lb_pNat m i := by
  have hp := lb_param_ineqs hm
  unfold lb_pNat
  dsimp only
  split_ifs
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos (by omega) _)) (pow_pos (by omega) _))
      (Nat.factorial_pos _)
  · exact Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)) (Nat.factorial_pos _)
  · exact Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)) (Nat.factorial_pos _)

lemma lb_pReal_pos {m : ℕ} (hm : 10000 ≤ m) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    0 < lb_pReal m i :=
  div_pos (Nat.cast_pos.mpr (lb_pNat_pos hm hi1 him)) (Nat.cast_pos.mpr (lb_N_pos hm))

lemma lb_pReal_mono {m : ℕ} (hm : 10000 ≤ m) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjm : j ≤ m) :
    lb_pReal m i ≤ lb_pReal m j := by
  have hp := lb_param_ineqs hm
  have hq0 : 0 < lb_q m := by unfold lb_q; exact div_pos (Nat.cast_pos.mpr (by omega)) (by positivity)
  have hq1 : lb_q m ≤ 1 := by
    unfold lb_q
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.sub_le m 1
  have hd_le : 1 - (lb_D0 m : ℝ) / (m : ℝ) ≤ 1 := by
    have : 0 ≤ (lb_D0 m : ℝ) / (m : ℝ) := by positivity
    linarith
  have hd_nn : 0 ≤ 1 - (lb_D0 m : ℝ) / (m : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast (show lb_D0 m ≤ m by omega)
  rw [lb_pReal_eq hm hi1 (by omega), lb_pReal_eq hm (by omega) hjm]
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (le_of_lt hq0) hq1 (by omega))
      (mul_nonneg hd_nn (pow_nonneg (le_of_lt hq0) _))
  · have hq_le : (lb_q m) ^ (lb_h m - i) ≤ 1 := pow_le_one₀ (le_of_lt hq0) hq1
    have hA_nn : 0 ≤ (lb_q m) ^ (m - lb_h m - lb_D0 m) := pow_nonneg (le_of_lt hq0) _
    calc (1 - (lb_D0 m : ℝ) / (m : ℝ)) * (lb_q m) ^ (m - lb_h m - lb_D0 m) * (lb_q m) ^ (lb_h m - i)
        ≤ 1 * (lb_q m) ^ (m - lb_h m - lb_D0 m) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hd_le hA_nn) hq_le (pow_nonneg (le_of_lt hq0) _) (by linarith)
      _ = (lb_q m) ^ (m - lb_h m - lb_D0 m) := by ring
  · have h1' : (1 - (lb_D0 m : ℝ) / (m : ℝ)) * (lb_q m) ^ (m - lb_h m - lb_D0 m) * (lb_q m) ^ (lb_h m - i) ≤
        (lb_q m) ^ (m - lb_h m - lb_D0 m) := by
      have hq_le : (lb_q m) ^ (lb_h m - i) ≤ 1 := pow_le_one₀ (le_of_lt hq0) hq1
      have hA_nn : 0 ≤ (lb_q m) ^ (m - lb_h m - lb_D0 m) := pow_nonneg (le_of_lt hq0) _
      calc (1 - (lb_D0 m : ℝ) / (m : ℝ)) * (lb_q m) ^ (m - lb_h m - lb_D0 m) * (lb_q m) ^ (lb_h m - i)
          ≤ 1 * (lb_q m) ^ (m - lb_h m - lb_D0 m) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hd_le hA_nn) hq_le (pow_nonneg (le_of_lt hq0) _) (by linarith)
        _ = (lb_q m) ^ (m - lb_h m - lb_D0 m) := by ring
    exact h1'.trans (pow_le_pow_of_le_one (le_of_lt hq0) hq1 (by omega))
  · omega
  · exact le_rfl
  · exact pow_le_pow_of_le_one (le_of_lt hq0) hq1 (by omega)
  · omega
  · omega
  · exact pow_le_pow_of_le_one (le_of_lt hq0) hq1 (by omega)

lemma lb_prefix_vol {m : ℕ} (hm : 10000 ≤ m) (i : ℕ) (him : i ≤ m) :
    let h := lb_h m
    let d := lb_D0 m
    let q := lb_q m
    let A0 := q ^ (m - h - d)
    let a0 := (1 - (d : ℝ) / (m : ℝ)) * A0
    (lb_sandCnt m : ℝ) / (lb_N m : ℝ) + ∑ j ∈ Finset.range i, lb_pReal m (j + 1) =
      if i ≤ h then (m : ℝ) * a0 * q ^ (h - i)
      else if i ≤ h + d then ((m - d + i - h : ℕ) : ℝ) * A0
      else (m : ℝ) * q ^ (m - i) := by
  intro h d q A0 a0
  have hp := lb_param_ineqs hm
  have hm_pos : (0 : ℝ) < m := by positivity
  have h1q : 1 - q = 1 / (m : ℝ) := by
    dsimp only [q, lb_q]
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    field_simp [ne_of_gt hm_pos]; ring
  have hmq_step : ∀ k : ℕ, (m : ℝ) * q ^ (k + 1) + q ^ k = (m : ℝ) * q ^ k := by
    intro k
    have hmq1 : (m : ℝ) * q + 1 = (m : ℝ) := by
      have : (m : ℝ) * (1 - q) = 1 := by rw [h1q]; field_simp [ne_of_gt hm_pos]
      linarith
    rw [pow_succ]
    calc (m : ℝ) * (q ^ k * q) + q ^ k = q ^ k * ((m : ℝ) * q + 1) := by ring
      _ = q ^ k * (m : ℝ) := by rw [hmq1]
      _ = (m : ℝ) * q ^ k := by ring
  induction i with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    rw [lb_sandCnt_div_N hm]
    have hq_add : (lb_q m) ^ (m - h - d) * (lb_q m) ^ h = (lb_q m) ^ (m - d) := by
      rw [← pow_add]; congr 1; omega
    dsimp only [a0, A0, q]
    calc (m : ℝ) * (1 - (lb_D0 m : ℝ) / (m : ℝ)) * lb_q m ^ (m - lb_D0 m)
        = (m : ℝ) * (1 - (d : ℝ) / (m : ℝ)) * (lb_q m ^ (m - h - d) * lb_q m ^ h) := by rw [hq_add]
      _ = (m : ℝ) * ((1 - (d : ℝ) / (m : ℝ)) * lb_q m ^ (m - h - d)) * lb_q m ^ h := by ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih (by omega)]
    rw [lb_pReal_eq hm (by omega) him]
    dsimp only [h, d]
    by_cases hk1 : k + 1 ≤ lb_h m
    · have hk0 : k ≤ lb_h m := by omega
      simp only [hk1, hk0, ↓reduceIte]
      have heq : lb_h m - k = (lb_h m - (k + 1)) + 1 := by omega
      rw [heq]
      have hstep := hmq_step (lb_h m - (k + 1))
      have hcomb : (m : ℝ) * a0 * q ^ (lb_h m - (k + 1) + 1) + a0 * q ^ (lb_h m - (k + 1)) =
          a0 * ((m : ℝ) * q ^ (lb_h m - (k + 1) + 1) + q ^ (lb_h m - (k + 1))) := by ring
      dsimp only [a0, A0, q] at hcomb hstep ⊢
      rw [hcomb, hstep]; ring
    · by_cases hk2 : k + 1 ≤ lb_h m + lb_D0 m
      · by_cases hk0 : k ≤ lb_h m
        · have hk_eq : k = lb_h m := by omega
          subst hk_eq
          simp only [hk1, hk2, le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
          have hsub1 : ((m - lb_D0 m + (lb_h m + 1) - lb_h m : ℕ) : ℝ) = (m : ℝ) - (lb_D0 m : ℝ) + 1 := by
            have hnat : m - lb_D0 m + (lb_h m + 1) - lb_h m = m - lb_D0 m + 1 := by omega
            rw [hnat, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
          rw [hsub1]
          dsimp only [a0, A0, q, h, d]
          field_simp [ne_of_gt hm_pos]
        · have hk0' : k ≤ lb_h m + lb_D0 m := by omega
          simp only [hk1, hk2, hk0, hk0', ↓reduceIte]
          have hsub1 : ((m - lb_D0 m + (k + 1) - lb_h m : ℕ) : ℝ) = ((m - lb_D0 m + k - lb_h m : ℕ) : ℝ) + 1 := by
            have hnat : m - lb_D0 m + (k + 1) - lb_h m = (m - lb_D0 m + k - lb_h m) + 1 := by omega
            rw [hnat, Nat.cast_add, Nat.cast_one]
          rw [hsub1]
          dsimp only [A0, q, h, d]; ring
      · have hk0 : ¬ k ≤ lb_h m := by omega
        by_cases hk0' : k ≤ lb_h m + lb_D0 m
        · have hk_eq : k = lb_h m + lb_D0 m := by omega
          subst hk_eq
          simp only [hk1, hk2, hk0, le_rfl, ↓reduceIte]
          have hnat : m - lb_D0 m + (lb_h m + lb_D0 m) - lb_h m = m := by omega
          rw [hnat]
          have heq : m - lb_h m - lb_D0 m = (m - (lb_h m + lb_D0 m + 1)) + 1 := by omega
          dsimp only [A0, q, h, d]
          rw [heq]
          exact hmq_step (m - (lb_h m + lb_D0 m + 1))
        · simp only [hk1, hk2, hk0, hk0', ↓reduceIte]
          have heq : m - k = (m - (k + 1)) + 1 := by omega
          rw [heq]
          exact hmq_step (m - (k + 1))

lemma lb_total_vol {m : ℕ} (hm : 10000 ≤ m) :
    (lb_sandCnt m : ℝ) / (lb_N m : ℝ) + ∑ j ∈ Finset.range m, lb_pReal m (j + 1) = (m : ℝ) := by
  have hp := lb_param_ineqs hm
  have h := lb_prefix_vol hm m le_rfl
  have h1 : ¬ m ≤ lb_h m := by omega
  have h2 : ¬ m ≤ lb_h m + lb_D0 m := by omega
  simp only [h1, h2, ↓reduceIte, Nat.sub_self, pow_zero, mul_one] at h
  exact h

lemma lb_total_vol_nat {m : ℕ} (hm : 10000 ≤ m) :
    lb_sandCnt m + ∑ j ∈ Finset.range m, lb_pNat m (j + 1) = m * lb_N m := by
  have h := lb_total_vol hm
  have hN_rpos : (0 : ℝ) < lb_N m := Nat.cast_pos.mpr (lb_N_pos hm)
  unfold lb_pReal at h
  rw [← Finset.sum_div, ← add_div, div_eq_iff (ne_of_gt hN_rpos)] at h
  exact_mod_cast h

lemma lb_prefix_vol_bounds_nat {m : ℕ} (hm : 10000 ≤ m) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    (m - lb_D0 m) * lb_pNat m i ≤ lb_sandCnt m + ∑ j ∈ Finset.range i, lb_pNat m (j + 1) ∧
    lb_sandCnt m + ∑ j ∈ Finset.range i, lb_pNat m (j + 1) ≤ m * lb_pNat m i := by
  have hp := lb_param_ineqs hm
  have hN_rpos : (0 : ℝ) < lb_N m := Nat.cast_pos.mpr (lb_N_pos hm)
  have hvol := lb_prefix_vol hm i him
  have hp_pos := lb_pReal_pos hm hi1 him
  rw [lb_pReal_eq hm hi1 him] at hp_pos
  have hreal : ((m - lb_D0 m : ℕ) : ℝ) * lb_pReal m i ≤
      (lb_sandCnt m : ℝ) / (lb_N m : ℝ) + ∑ j ∈ Finset.range i, lb_pReal m (j + 1) ∧
      (lb_sandCnt m : ℝ) / (lb_N m : ℝ) + ∑ j ∈ Finset.range i, lb_pReal m (j + 1) ≤
      (m : ℝ) * lb_pReal m i := by
    rw [hvol, lb_pReal_eq hm hi1 him]
    split_ifs at hp_pos ⊢ with h1 h2
    · have hle : ((m - lb_D0 m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m (lb_D0 m)
      have hnn : 0 ≤ (1 - (lb_D0 m : ℝ) / (m : ℝ)) * lb_q m ^ (m - lb_h m - lb_D0 m) * lb_q m ^ (lb_h m - i) :=
        le_of_lt hp_pos
      have heq_mul : (m : ℝ) * ((1 - (lb_D0 m : ℝ) / (m : ℝ)) * lb_q m ^ (m - lb_h m - lb_D0 m)) * lb_q m ^ (lb_h m - i) =
          (m : ℝ) * ((1 - (lb_D0 m : ℝ) / (m : ℝ)) * lb_q m ^ (m - lb_h m - lb_D0 m) * lb_q m ^ (lb_h m - i)) := by ring
      rw [heq_mul]
      exact ⟨by nlinarith, le_rfl⟩
    · have hA_nn : 0 ≤ lb_q m ^ (m - lb_h m - lb_D0 m) := le_of_lt hp_pos
      have hlo : ((m - lb_D0 m : ℕ) : ℝ) ≤ ((m - lb_D0 m + i - lb_h m : ℕ) : ℝ) := by
        exact_mod_cast (show m - lb_D0 m ≤ m - lb_D0 m + i - lb_h m by omega)
      have hhi : ((m - lb_D0 m + i - lb_h m : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (show m - lb_D0 m + i - lb_h m ≤ m by omega)
      exact ⟨by nlinarith, by nlinarith⟩
    · have hle : ((m - lb_D0 m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m (lb_D0 m)
      have hnn : 0 ≤ lb_q m ^ (m - i) := le_of_lt hp_pos
      exact ⟨by nlinarith, le_rfl⟩
  unfold lb_pReal at hreal
  rw [← Finset.sum_div, ← add_div, ← mul_div_assoc, ← mul_div_assoc] at hreal
  have h1 := (div_le_div_iff_of_pos_right hN_rpos).mp hreal.1
  have h2 := (div_le_div_iff_of_pos_right hN_rpos).mp hreal.2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-! ## Generic Integer Packing Combinators -/

def natLoad {m : ℕ} (L : List ℕ) (f : Fin L.length → Fin m) (j : Fin m) : ℕ :=
  ∑ i : Fin L.length, if f i = j then L.get i else 0

def appendAssign {m : ℕ} {L₁ L₂ : List ℕ} (f₁ : Fin L₁.length → Fin m) (f₂ : Fin L₂.length → Fin m) :
    Fin (L₁ ++ L₂).length → Fin m := fun i =>
  if h : i.1 < L₁.length then f₁ ⟨i.1, h⟩
  else f₂ ⟨i.1 - L₁.length, by have hi := i.2; have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append; omega⟩

lemma natLoad_append {m : ℕ} {L₁ L₂ : List ℕ}
    (f₁ : Fin L₁.length → Fin m) (f₂ : Fin L₂.length → Fin m) (j : Fin m) :
    natLoad (L₁ ++ L₂) (appendAssign f₁ f₂) j = natLoad L₁ f₁ j + natLoad L₂ f₂ j := by
  unfold natLoad
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (L₁ ++ L₂).length))
    (fun i : Fin (L₁ ++ L₂).length => i.1 < L₁.length)
    (fun i => if appendAssign f₁ f₂ i = j then (L₁ ++ L₂).get i else 0)).symm
  rw [hsplit]
  congr 1
  · symm
    refine Finset.sum_nbij (fun i : Fin L₁.length => (⟨i.1, by simp [Nat.lt_add_right _ i.2]⟩ : Fin (L₁ ++ L₂).length))
      (fun i _ => by simp [i.2])
      (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun k hk => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ => by
        simp only [appendAssign, i.2, ↓reduceDIte, List.get_eq_getElem, List.getElem_append_left i.2])
  · symm
    refine Finset.sum_nbij (fun i : Fin L₂.length => (⟨L₁.length + i.1, by simp [i.2]⟩ : Fin (L₁ ++ L₂).length))
      (fun i _ => by simp)
      (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      (fun k hk => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
        have hk2 := k.2
        have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
        exact ⟨⟨k.1 - L₁.length, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
      (fun i _ => by
        have hnot : ¬ L₁.length + i.1 < L₁.length := by omega
        simp only [appendAssign, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, List.get_eq_getElem,
          List.getElem_append_right (Nat.le_add_right _ _)])

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma list_sum_map_range_real (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

lemma pack_sand_units {m : ℕ} (cap : Fin m → ℕ) (S : ℕ) (hS : S ≤ ∑ j : Fin m, cap j) :
    ∃ f : Fin (List.replicate S 1).length → Fin m,
      ∀ j : Fin m, natLoad (List.replicate S 1) f j ≤ cap j := by
  suffices h : ∀ (S : ℕ) (cap : Fin m → ℕ), S ≤ ∑ j : Fin m, cap j →
      ∃ f : Fin S → Fin m, ∀ j : Fin m, (∑ i : Fin S, if f i = j then 1 else 0) ≤ cap j by
    obtain ⟨f, hf⟩ := h S cap hS
    let f' : Fin (List.replicate S 1).length → Fin m := fun i => f (Fin.cast (List.length_replicate) i)
    refine ⟨f', fun j => ?_⟩
    unfold natLoad
    have heq : (∑ i : Fin (List.replicate S 1).length, if f' i = j then (List.replicate S 1).get i else 0) =
        ∑ i : Fin S, if f i = j then 1 else 0 := by
      refine Finset.sum_equiv (Fin.castOrderIso List.length_replicate).toEquiv (by simp) ?_
      intro i _
      simp [f', List.get_eq_getElem]
    rw [heq]; exact hf j
  intro S
  induction S with
  | zero => intro cap _; exact ⟨fun i => Fin.elim0 i, fun j => by simp⟩
  | succ S ih =>
    intro cap hS
    have hex : ∃ j0 : Fin m, 0 < cap j0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j : Fin m, cap j = 0 := Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hall j))
      omega
    obtain ⟨j0, hj0⟩ := hex
    let cap' : Fin m → ℕ := Function.update cap j0 (cap j0 - 1)
    have hsum' : ∑ j : Fin m, cap' j + 1 = ∑ j : Fin m, cap j := by
      dsimp only [cap']
      rw [Finset.sum_update_of_mem (Finset.mem_univ j0), Finset.sdiff_singleton_eq_erase]
      have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin m)) cap (Finset.mem_univ j0)
      omega
    obtain ⟨f', hf'⟩ := ih cap' (by omega)
    let f : Fin (S + 1) → Fin m := Fin.snoc f' j0
    refine ⟨f, fun j => ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
    have hfj := hf' j
    dsimp only [cap'] at hfj
    by_cases hj : j = j0
    · subst hj; simp only [Function.update_self, ↓reduceIte] at hfj ⊢; omega
    · simp only [Function.update_of_ne hj, Ne.symm hj, ↓reduceIte, add_zero] at hfj ⊢; exact hfj

lemma pack_backward_greedy {m : ℕ} (jobs : List ℕ) (openSlots : Finset (Fin m))
    (hne : openSlots.Nonempty) (cap : Fin m → ℕ)
    (hstep : ∀ k : Fin jobs.length,
      openSlots.card * jobs.get k ≤ (∑ j ∈ openSlots, cap j) - (jobs.take k.1).sum) :
    ∃ g : Fin jobs.length → Fin m,
      (∀ i : Fin jobs.length, g i ∈ openSlots) ∧
      (∀ j : Fin m, natLoad jobs g j ≤ cap j) := by
  induction jobs generalizing cap with
  | nil =>
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun j => by simp [natLoad]⟩
  | cons p rest ih =>
    have h0 := hstep ⟨0, by simp⟩
    simp only [List.get_eq_getElem, List.getElem_cons_zero, List.take_zero, List.sum_nil, Nat.sub_zero] at h0
    have hex : ∃ j0 ∈ openSlots, p ≤ cap j0 := by
      by_contra hall
      push Not at hall
      have hlt : ∑ j ∈ openSlots, cap j < ∑ _j ∈ openSlots, p := by
        obtain ⟨j1, hj1⟩ := hne
        exact Finset.sum_lt_sum (fun j hj => le_of_lt (hall j hj)) ⟨j1, hj1, hall j1 hj1⟩
      simp only [Finset.sum_const, smul_eq_mul] at hlt
      omega
    obtain ⟨j0, hj0_mem, hp_le⟩ := hex
    let cap' : Fin m → ℕ := Function.update cap j0 (cap j0 - p)
    have hsum' : ∑ j ∈ openSlots, cap' j + p = ∑ j ∈ openSlots, cap j := by
      dsimp only [cap']
      rw [Finset.sum_update_of_mem hj0_mem, Finset.sdiff_singleton_eq_erase]
      have h1 := Finset.sum_erase_add openSlots cap hj0_mem
      omega
    have hrest_step : ∀ k : Fin rest.length,
        openSlots.card * rest.get k ≤ (∑ j ∈ openSlots, cap' j) - (rest.take k.1).sum := by
      intro k
      have hk := hstep ⟨k.1 + 1, by simp [k.2]⟩
      simp only [List.get_eq_getElem, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons] at hk
      have hge : p ≤ ∑ j ∈ openSlots, cap j := by
        have := Finset.single_le_sum (f := cap) (fun _ _ => Nat.zero_le _) hj0_mem
        omega
      rw [List.get_eq_getElem]
      omega
    obtain ⟨g', hg'_mem, hg'_cap⟩ := ih cap' hrest_step
    let g : Fin (p :: rest).length → Fin m := Fin.cons j0 g'
    refine ⟨g, fun i => ?_, fun j => ?_⟩
    · refine Fin.cases hj0_mem (fun k => hg'_mem k) i
    · unfold natLoad
      change (∑ i : Fin (rest.length + 1), if g i = j then (p :: rest).get i else 0) ≤ cap j
      rw [Fin.sum_univ_succ]
      simp only [g, Fin.cons_zero, Fin.cons_succ, List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]
      have hcapj := hg'_cap j
      unfold natLoad at hcapj
      simp only [List.get_eq_getElem] at hcapj
      dsimp only [cap'] at hcapj
      by_cases hj : j = j0
      · subst hj; simp only [Function.update_self, ↓reduceIte] at hcapj ⊢; omega
      · simp only [Function.update_of_ne hj, Ne.symm hj, ↓reduceIte, zero_add] at hcapj ⊢; exact hcapj

private lemma list_take_rev_sum (n k : ℕ) (hk : k ≤ n) (f : ℕ → ℕ) :
    (((List.range n).map f).reverse.take k).sum + ∑ j ∈ Finset.range (n - k), f j =
      ∑ j ∈ Finset.range n, f j := by
  have h1 : (((List.range n).map f).reverse.take k).sum +
      (((List.range n).map f).reverse.drop k).sum = (((List.range n).map f).reverse).sum := by
    rw [← List.sum_append, List.take_append_drop]
  have h2 : (((List.range n).map f).reverse).sum = ∑ j ∈ Finset.range n, f j := by
    rw [List.sum_reverse, list_sum_map_range]
  have hdrop : ((List.range n).map f).reverse.drop k = ((List.range (n - k)).map f).reverse := by
    have hlen : ((List.range n).map f).length = n := by simp
    have htake : ((List.range n).map f).take (n - k) = (List.range (n - k)).map f := by
      rw [← List.map_take]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i h1' h2'; simp
    have hrev_drop : ∀ (L : List ℕ) (t : ℕ), t ≤ L.length → L.reverse.drop t = (L.take (L.length - t)).reverse := by
      intro L t ht
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_drop, List.getElem_reverse, List.getElem_take, List.length_take]
        congr 1
        have : min (L.length - t) L.length = L.length - t := Nat.min_eq_left (Nat.sub_le _ _)
        omega
    rw [hrev_drop _ k (by omega), hlen, htake]
  rw [hdrop, List.sum_reverse, list_sum_map_range] at h1
  omega

lemma pack_prefix_Im {m : ℕ} (hm : 10000 ≤ m) (openSlots : Finset (Fin m))
    (hne : openSlots.Nonempty) (hcard : openSlots.card ≤ m - lb_D0 m)
    (cap : Fin m → ℕ) (hcap_sum : m * lb_N m ≤ ∑ j ∈ openSlots, cap j) :
    let jobsNat := List.replicate (lb_sandCnt m) 1 ++ (List.range m).map (fun k => lb_pNat m (k + 1))
    ∃ f : Fin jobsNat.length → Fin m, ∀ j : Fin m, natLoad jobsNat f j ≤ cap j := by
  intro jobsNat
  let mainRev : List ℕ := ((List.range m).map (fun k => lb_pNat m (k + 1))).reverse
  have hrev_len : mainRev.length = m := by simp [mainRev]
  have hrev_get : ∀ k : Fin mainRev.length, mainRev.get k = lb_pNat m (m - k.1) := by
    intro k
    have hk : k.1 < m := by omega
    simp only [mainRev, List.get_eq_getElem, List.getElem_reverse, List.length_map, List.length_range,
      List.getElem_map, List.getElem_range]
    congr 1; omega
  have hstep : ∀ k : Fin mainRev.length,
      openSlots.card * mainRev.get k ≤ (∑ j ∈ openSlots, cap j) - (mainRev.take k.1).sum := by
    intro k
    have hk : k.1 < m := by omega
    rw [hrev_get k]
    have htake_sum := list_take_rev_sum m k.1 (le_of_lt hk) (fun j => lb_pNat m (j + 1))
    have htot_vol := lb_total_vol_nat hm
    have hlo := (lb_prefix_vol_bounds_nat hm (i := m - k.1) (by omega) (by omega)).1
    have h1 : openSlots.card * lb_pNat m (m - k.1) ≤ (m - lb_D0 m) * lb_pNat m (m - k.1) :=
      Nat.mul_le_mul_right _ hcard
    dsimp only [mainRev]
    omega
  obtain ⟨gRev, hgRev_mem, hgRev_cap⟩ := pack_backward_greedy mainRev openSlots hne cap hstep
  let mainFwd : List ℕ := (List.range m).map (fun k => lb_pNat m (k + 1))
  have hfwd_len : mainFwd.length = m := by simp [mainFwd]
  let gMain : Fin mainFwd.length → Fin m := fun i =>
    gRev ⟨mainFwd.length - 1 - i.1, by have := i.2; omega⟩
  have hgMain_load : ∀ j : Fin m, natLoad mainFwd gMain j = natLoad mainRev gRev j := by
    intro j
    unfold natLoad
    refine Finset.sum_nbij (fun i : Fin mainFwd.length =>
        (⟨mainFwd.length - 1 - i.1, by have := i.2; omega⟩ : Fin mainRev.length))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      (fun k _ => ⟨⟨mainFwd.length - 1 - k.1, by have := k.2; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := k.2; simp; omega)⟩)
      (fun i _ => by
        have hi : i.1 < m := by rw [← hfwd_len]; exact i.2
        simp only [gMain, mainRev, mainFwd, List.get_eq_getElem, List.getElem_reverse, List.length_map,
          List.length_range, List.getElem_map, List.getElem_range]
        congr 2; omega)
  let resCap : Fin m → ℕ := fun j => cap j - natLoad mainFwd gMain j
  have hsum_res : lb_sandCnt m ≤ ∑ j : Fin m, resCap j := by
    have hopen_sub : ∑ j ∈ openSlots, resCap j ≤ ∑ j : Fin m, resCap j :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hopen_eq : (∑ j ∈ openSlots, resCap j) + (∑ j ∈ openSlots, natLoad mainFwd gMain j) =
        ∑ j ∈ openSlots, cap j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [resCap]
      rw [hgMain_load j]
      exact Nat.sub_add_cancel (hgRev_cap j)
    have hload_tot : ∑ j ∈ openSlots, natLoad mainFwd gMain j = ∑ j ∈ Finset.range m, lb_pNat m (j + 1) := by
      have hall_load : ∑ j : Fin m, natLoad mainRev gRev j = mainRev.sum := by
        unfold natLoad
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have hsum_get : ∀ L : List ℕ, ∑ i : Fin L.length, L.get i = L.sum := by
          intro L
          induction L with
          | nil => simp
          | cons x xs ih =>
            rw [List.sum_cons, ← ih]
            exact Fin.sum_univ_succ (f := fun i : Fin (xs.length + 1) => (x :: xs).get i)
        exact hsum_get mainRev
      have hout_zero : ∀ j : Fin m, j ∉ openSlots → natLoad mainRev gRev j = 0 := by
        intro j hj
        unfold natLoad
        exact Finset.sum_eq_zero (fun i _ => by
          have hne' : gRev i ≠ j := fun h => hj (h ▸ hgRev_mem i)
          simp [hne'])
      have hopen_tot : ∑ j ∈ openSlots, natLoad mainRev gRev j = ∑ j : Fin m, natLoad mainRev gRev j :=
        Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hout_zero j hj)
      simp_rw [hgMain_load]
      rw [hopen_tot, hall_load]
      dsimp only [mainRev]
      rw [List.sum_reverse, list_sum_map_range]
    have htot_vol := lb_total_vol_nat hm
    omega
  obtain ⟨fSand, hfSand⟩ := pack_sand_units resCap (lb_sandCnt m) hsum_res
  refine ⟨appendAssign fSand gMain, fun j => ?_⟩
  rw [natLoad_append]
  have h1 := hfSand j
  have h2 := hgRev_cap j
  rw [← hgMain_load j] at h2
  dsimp only [resCap, mainFwd] at h1 h2
  omega

/-! ## Adversary Job Sequences `I_i`, `J_r`, `J'_r` and Exact `OPT` -/

def lb_sandList (m : ℕ) : List ℝ :=
  List.replicate (lb_sandCnt m) ((1 : ℝ) / (lb_N m : ℝ))

def lb_seqI (m i : ℕ) : List ℝ :=
  lb_sandList m ++ (List.range i).map (fun k => lb_pReal m (k + 1))

def lb_seqJ (m r : ℕ) : List ℝ :=
  lb_seqI m m ++ List.replicate (m - lb_h m + r) (lb_UrReal m r)

def lb_seqJ' (m r : ℕ) : List ℝ :=
  lb_seqJ m r ++ List.replicate (lb_h m) (2 * lb_UrReal m r)

lemma lb_UrReal_pos {m : ℕ} (hm : 10000 ≤ m) {r : ℕ} (hrK : r ≤ lb_K m) :
    0 < lb_UrReal m r := by
  have hp := lb_param_ineqs hm
  unfold lb_UrReal
  exact div_pos (by positivity) (Nat.cast_pos.mpr (by omega))

lemma lb_seqI_valid {m : ℕ} (hm : 10000 ≤ m) {i : ℕ} (him : i ≤ m) :
    ValidJobs (lb_seqI m i) := by
  intro x hx
  unfold lb_seqI lb_sandList at hx
  rw [List.mem_append] at hx
  rcases hx with h1 | h2
  · rw [List.mem_replicate] at h1
    rw [h1.2]; exact div_pos one_pos (Nat.cast_pos.mpr (lb_N_pos hm))
  · rw [List.mem_map] at h2
    rcases h2 with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    exact lb_pReal_pos hm (by omega) (by omega)

lemma lb_seqJ_valid {m : ℕ} (hm : 10000 ≤ m) {r : ℕ} (hrK : r ≤ lb_K m) :
    ValidJobs (lb_seqJ m r) := by
  intro x hx
  unfold lb_seqJ at hx
  rw [List.mem_append] at hx
  rcases hx with h1 | h2
  · exact lb_seqI_valid hm le_rfl x h1
  · rw [List.mem_replicate] at h2
    rw [h2.2]; exact lb_UrReal_pos hm hrK

lemma lb_seqJ'_valid {m : ℕ} (hm : 10000 ≤ m) {r : ℕ} (hrK : r ≤ lb_K m) :
    ValidJobs (lb_seqJ' m r) := by
  intro x hx
  unfold lb_seqJ' at hx
  rw [List.mem_append] at hx
  rcases hx with h1 | h2
  · exact lb_seqJ_valid hm hrK x h1
  · rw [List.mem_replicate] at h2
    rw [h2.2]; linarith [lb_UrReal_pos hm hrK]

lemma OPT_le_of_nat_packing {m : ℕ} (hm : 0 < m) {N B : ℕ} (_hN : 0 < N)
    (jobsNat : List ℕ)
    (f : Fin jobsNat.length → Fin m)
    (hcap : ∀ j : Fin m, natLoad jobsNat f j ≤ B) :
    OPT hm (jobsNat.map (fun k : ℕ => (k : ℝ) / (N : ℝ))) ≤ (B : ℝ) / (N : ℝ) := by
  let σ := jobsNat.map (fun k : ℕ => (k : ℝ) / (N : ℝ))
  let f' : Fin σ.length → Fin m := fun i => f (Fin.cast (List.length_map (f := fun k : ℕ => (k : ℝ) / (N : ℝ))) i)
  refine (OPT_le_offlineMakespan hm σ f').trans (vecMakespan_le hm _ (fun j => ?_))
  unfold offlineLoad
  have hsum_eq : (∑ i : Fin σ.length, if f' i = j then σ.get i else 0) =
      (natLoad jobsNat f j : ℝ) / (N : ℝ) := by
    unfold natLoad
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_equiv (Fin.castOrderIso (List.length_map (f := fun k : ℕ => (k : ℝ) / (N : ℝ)))).toEquiv (by simp) ?_
    intro i _
    simp only [f', σ, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, List.get_eq_getElem,
      List.getElem_map, Fin.val_cast]
    split_ifs <;> simp
  rw [hsum_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcap j)) (Nat.cast_nonneg N)

/-- Exact offline optimum `OPT(I_i) = p_i` for `1 ≤ i ≤ m`. -/
theorem lb_OPT_seqI {m : ℕ} (hm : 10000 ≤ m) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    OPT (m := m) (by omega) (lb_seqI m i) = lb_pReal m i := by
  have hm0 : 0 < m := by omega
  have hNpos := lb_N_pos hm
  have hN_rpos : (0 : ℝ) < lb_N m := Nat.cast_pos.mpr hNpos
  apply le_antisymm
  · let mainNat : List ℕ := (List.range i).map (fun k => lb_pNat m (k + 1))
    let jobsNat : List ℕ := List.replicate (lb_sandCnt m) 1 ++ mainNat
    have hmap : jobsNat.map (fun k : ℕ => (k : ℝ) / (lb_N m : ℝ)) = lb_seqI m i := by
      simp [jobsNat, mainNat, lb_seqI, lb_sandList, lb_pReal, List.map_replicate, List.map_map, Function.comp_def]
    rw [← hmap]
    let gMain : Fin mainNat.length → Fin m := fun k =>
      ⟨k.1, by have := k.2; simp only [mainNat, List.length_map, List.length_range] at this; omega⟩
    have hgMain_load : ∀ j : Fin m, natLoad mainNat gMain j =
        if j.1 < i then lb_pNat m (j.1 + 1) else 0 := by
      intro j
      unfold natLoad
      by_cases hj : j.1 < i
      · simp only [hj, ↓reduceIte]
        let kj : Fin mainNat.length := ⟨j.1, by simp [mainNat, hj]⟩
        rw [Finset.sum_eq_single kj]
        · simp [gMain, kj, mainNat]
        · intro k _ hne
          have : gMain k ≠ j := fun h => hne (Fin.ext (by simpa [gMain, kj] using congrArg Fin.val h))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ kj) h
      · simp only [hj, ↓reduceIte]
        exact Finset.sum_eq_zero (fun k _ => by
          have hk : k.1 < i := by have := k.2; simp [mainNat] at this; exact this
          have : gMain k ≠ j := fun h => hj (by have := congrArg Fin.val h; simp [gMain] at this; omega)
          simp [this])
    have hple : ∀ k : ℕ, k < i → lb_pNat m (k + 1) ≤ lb_pNat m i := by
      intro k hk
      have hreal := lb_pReal_mono hm (by omega) (by omega : k + 1 ≤ i) him
      unfold lb_pReal at hreal
      exact_mod_cast (div_le_div_iff_of_pos_right hN_rpos).mp hreal
    let cap : Fin m → ℕ := fun j => lb_pNat m i - natLoad mainNat gMain j
    have hsum_cap : lb_sandCnt m ≤ ∑ j : Fin m, cap j := by
      have hvol := (lb_prefix_vol_bounds_nat hm hi1 him).2
      have hsum_add : (∑ j : Fin m, cap j) + (∑ j : Fin m, natLoad mainNat gMain j) = m * lb_pNat m i := by
        rw [← Finset.sum_add_distrib]
        calc ∑ j : Fin m, (cap j + natLoad mainNat gMain j)
            = ∑ _j : Fin m, lb_pNat m i := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                dsimp only [cap]
                have hle : natLoad mainNat gMain j ≤ lb_pNat m i := by
                  rw [hgMain_load j]; split_ifs with hj; exacts [hple j.1 hj, Nat.zero_le _]
                exact Nat.sub_add_cancel hle
          _ = m * lb_pNat m i := by simp
      have hmain_sum : ∑ j : Fin m, natLoad mainNat gMain j = ∑ k ∈ Finset.range i, lb_pNat m (k + 1) := by
        simp_rw [hgMain_load]
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij (fun j : Fin m => j.1)
          (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact Finset.mem_range.mpr hj)
          (fun a _ b _ h => Fin.ext h)
          (fun k hk => by
            rw [Finset.mem_coe, Finset.mem_range] at hk
            exact ⟨⟨k, lt_of_lt_of_le hk him⟩, by simp [hk], rfl⟩)
          (fun _ _ => rfl)
      omega
    obtain ⟨fSand, hfSand⟩ := pack_sand_units cap (lb_sandCnt m) hsum_cap
    refine OPT_le_of_nat_packing hm0 hNpos jobsNat (appendAssign fSand gMain) (fun j => ?_)
    rw [natLoad_append]
    have h1 := hfSand j
    have h2 : natLoad mainNat gMain j ≤ lb_pNat m i := by
      rw [hgMain_load j]; split_ifs with hj; exacts [hple j.1 hj, Nat.zero_le _]
    dsimp only [cap] at h1
    omega
  · refine mem_le_OPT hm0 (fun q hq => le_of_lt (lb_seqI_valid hm him q hq)) ?_
    unfold lb_seqI
    rw [List.mem_append]
    right
    rw [List.mem_map]
    exact ⟨i - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩

/-- Exact offline optimum `OPT(J_r) = U_r` for `1 ≤ r ≤ K`. -/
theorem lb_OPT_seqJ {m : ℕ} (hm : 10000 ≤ m) {r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ lb_K m) :
    OPT (m := m) (by omega) (lb_seqJ m r) = lb_UrReal m r := by
  have hm0 : 0 < m := by omega
  have hp := lb_param_ineqs hm
  have hNpos := lb_N_pos hm
  apply le_antisymm
  · set nr := m - lb_h m + r
    set preNat := List.replicate (lb_sandCnt m) 1 ++ (List.range m).map (fun k => lb_pNat m (k + 1))
    set uNat := List.replicate nr (lb_UrNat m r)
    set jobsNat := preNat ++ uNat
    have hmap : jobsNat.map (fun k : ℕ => (k : ℝ) / (lb_N m : ℝ)) = lb_seqJ m r := by
      simp [jobsNat, preNat, uNat, nr, lb_seqJ, lb_seqI, lb_sandList, lb_pReal,
        lb_UrNat_div_N hm hr1 hrK, List.map_replicate, List.map_map, Function.comp_def]
    rw [← hmap, ← lb_UrNat_div_N hm hr1 hrK]
    -- Put the nr jobs of size Ur on machines 0..nr-1; pack I_m on open slots nr..m-1 (count h - r)
    let openSlots : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => nr ≤ j.1)
    have hopen_card : openSlots.card = lb_h m - r := by
      have hdisj := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun j : Fin m => j.1 < nr)
      have hlt : (Finset.univ.filter (fun j : Fin m => j.1 < nr)).card = nr := by
        have : Finset.univ.filter (fun j : Fin m => j.1 < nr) =
            (Finset.range nr).attach.map ⟨fun ⟨n, hn⟩ => ⟨n, by have := Finset.mem_range.mp hn; omega⟩,
              fun ⟨x, _⟩ ⟨y, _⟩ h => by simp at h; exact Subtype.ext h⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hj => ⟨j.1, hj, Fin.ext rfl⟩, fun ⟨n, hn, hEq⟩ => by rw [← hEq]; exact hn⟩
        rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
      have heq : Finset.univ.filter (fun j : Fin m => ¬ j.1 < nr) = openSlots := by
        ext j; simp [openSlots]
      rw [heq, hlt, Finset.card_univ, Fintype.card_fin] at hdisj
      omega
    let capPre : Fin m → ℕ := fun j => if nr ≤ j.1 then lb_UrNat m r else 0
    have hcap_sum : m * lb_N m ≤ ∑ j ∈ openSlots, capPre j := by
      have hsum : ∑ j ∈ openSlots, capPre j = openSlots.card * lb_UrNat m r := by
        calc ∑ j ∈ openSlots, capPre j = ∑ _j ∈ openSlots, lb_UrNat m r :=
              Finset.sum_congr rfl (fun j hj => by
                simp only [openSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                simp [capPre, hj])
          _ = openSlots.card * lb_UrNat m r := by simp
      rw [hsum, hopen_card, lb_UrNat_mul_hr hm hr1 hrK]
    have hne : openSlots.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨fPre, hfPre⟩ := pack_prefix_Im hm openSlots hne (by omega) capPre hcap_sum
    let fU : Fin uNat.length → Fin m := fun k => ⟨k.1, by have := k.2; simp only [uNat, List.length_replicate] at this; omega⟩
    have hfU : ∀ j : Fin m, natLoad uNat fU j = if j.1 < nr then lb_UrNat m r else 0 := by
      intro j
      unfold natLoad
      by_cases hj : j.1 < nr
      · simp only [hj, ↓reduceIte]
        let kj : Fin uNat.length := ⟨j.1, by simp [uNat, hj]⟩
        rw [Finset.sum_eq_single kj]
        · simp [fU, kj, uNat]
        · intro k _ hne'
          have : fU k ≠ j := fun h => hne' (Fin.ext (by simpa [fU, kj] using congrArg Fin.val h))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ kj) h
      · simp only [hj, ↓reduceIte]
        exact Finset.sum_eq_zero (fun k _ => by
          have hk : k.1 < nr := by have := k.2; simp [uNat] at this; exact this
          have : fU k ≠ j := fun h => hj (by have := congrArg Fin.val h; simp [fU] at this; omega)
          simp [this])
    refine OPT_le_of_nat_packing hm0 hNpos jobsNat (appendAssign fPre fU) (fun j => ?_)
    rw [natLoad_append, hfU j]
    have h1 := hfPre j
    change natLoad preNat fPre j ≤ capPre j at h1
    dsimp only [capPre] at h1
    by_cases hj : j.1 < nr
    · have hnot : ¬ nr ≤ j.1 := by omega
      simp only [hj, hnot, ↓reduceIte] at h1 ⊢; omega
    · have hge : nr ≤ j.1 := by omega
      simp only [hj, hge, ↓reduceIte] at h1 ⊢; omega
  · refine mem_le_OPT hm0 (fun q hq => le_of_lt (lb_seqJ_valid hm hrK q hq)) ?_
    unfold lb_seqJ
    rw [List.mem_append]
    right
    rw [List.mem_replicate]
    exact ⟨by omega, rfl⟩

/-- Exact offline optimum `OPT(J'_r) = 2 * U_r` for `1 ≤ r ≤ K`. -/
theorem lb_OPT_seqJ' {m : ℕ} (hm : 10000 ≤ m) {r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ lb_K m) :
    OPT (m := m) (by omega) (lb_seqJ' m r) = 2 * lb_UrReal m r := by
  have hm0 : 0 < m := by omega
  have hp := lb_param_ineqs hm
  have hNpos := lb_N_pos hm
  apply le_antisymm
  · set h := lb_h m
    set nr := m - h + r
    set Ur := lb_UrNat m r
    set preNat := List.replicate (lb_sandCnt m) 1 ++ (List.range m).map (fun k => lb_pNat m (k + 1))
    set uNat := List.replicate nr Ur
    set u2Nat := List.replicate h (2 * Ur)
    set jobsNat := (preNat ++ uNat) ++ u2Nat
    have hmap : jobsNat.map (fun k : ℕ => (k : ℝ) / (lb_N m : ℝ)) = lb_seqJ' m r := by
      have h2u : ((2 * lb_UrNat m r : ℕ) : ℝ) / (lb_N m : ℝ) = 2 * lb_UrReal m r := by
        push_cast; rw [mul_div_assoc, lb_UrNat_div_N hm hr1 hrK]
      simp only [jobsNat, preNat, uNat, u2Nat, nr, h, Ur, lb_seqJ', lb_seqJ, lb_seqI, lb_sandList, lb_pReal,
        List.map_append, List.map_replicate, List.map_map, Function.comp_def, Nat.cast_one,
        lb_UrNat_div_N hm hr1 hrK, h2u]
    have h2u_eq : ((2 * Ur : ℕ) : ℝ) / (lb_N m : ℝ) = 2 * lb_UrReal m r := by
      push_cast; rw [mul_div_assoc, lb_UrNat_div_N hm hr1 hrK]
    rw [← hmap, ← h2u_eq]
    -- Assign 2U jobs to machines 0..h-1; assign U jobs in pairs on machines h..h+nr/2-1 (and single on h+nr/2 if nr odd)
    let f2U : Fin u2Nat.length → Fin m := fun k => ⟨k.1, by have := k.2; simp [u2Nat] at this; omega⟩
    let fU : Fin uNat.length → Fin m := fun k => ⟨h + k.1 / 2, by have := k.2; simp [uNat] at this; omega⟩
    have hf2U : ∀ j : Fin m, natLoad u2Nat f2U j = if j.1 < h then 2 * Ur else 0 := by
      intro j
      unfold natLoad
      by_cases hj : j.1 < h
      · simp only [hj, ↓reduceIte]
        let kj : Fin u2Nat.length := ⟨j.1, by simp [u2Nat, hj]⟩
        rw [Finset.sum_eq_single kj]
        · simp [f2U, kj, u2Nat]
        · intro k _ hne'
          have : f2U k ≠ j := fun h' => hne' (Fin.ext (by simpa [f2U, kj] using congrArg Fin.val h'))
          simp [this]
        · intro h'; exact absurd (Finset.mem_univ kj) h'
      · simp only [hj, ↓reduceIte]
        exact Finset.sum_eq_zero (fun k _ => by
          have hk : k.1 < h := by have := k.2; simp [u2Nat] at this; exact this
          have : f2U k ≠ j := fun h' => hj (by have := congrArg Fin.val h'; simp [f2U] at this; omega)
          simp [this])
    have hfU : ∀ j : Fin m, natLoad uNat fU j ≤ 2 * Ur ∧
        (j.1 < h → natLoad uNat fU j = 0) ∧
        (h + nr / 2 < j.1 → natLoad uNat fU j = 0) ∧
        (j.1 = h + nr / 2 → natLoad uNat fU j = (nr % 2) * Ur) := by
      intro j
      -- Compute exact count of k < nr with h + k/2 = j.1
      have hcnt : natLoad uNat fU j = (Finset.univ.filter (fun k : Fin uNat.length => fU k = j)).card * Ur := by
        unfold natLoad
        rw [← Finset.sum_filter]
        calc ∑ k ∈ Finset.univ.filter (fun k : Fin uNat.length => fU k = j), uNat.get k
            = ∑ _k ∈ Finset.univ.filter (fun k : Fin uNat.length => fU k = j), Ur :=
              Finset.sum_congr rfl (fun k _ => by simp [uNat, List.get_eq_getElem])
          _ = (Finset.univ.filter (fun k : Fin uNat.length => fU k = j)).card * Ur := by simp
      rw [hcnt]
      have hcard_le2 : (Finset.univ.filter (fun k : Fin uNat.length => fU k = j)).card ≤ 2 := by
        by_cases hj : j.1 < h
        · have hemp : Finset.univ.filter (fun k : Fin uNat.length => fU k = j) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro k _ heq
            have := congrArg Fin.val heq; simp [fU] at this; omega
          rw [hemp]; simp
        · let S2 : Finset (Fin uNat.length) := Finset.univ.filter (fun k : Fin uNat.length => k.1 / 2 = j.1 - h)
          have hsub : Finset.univ.filter (fun k : Fin uNat.length => fU k = j) ⊆ S2 := by
            intro k hk; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            have := congrArg Fin.val hk; simp [fU] at this; omega
          have hS2_le : S2.card ≤ 2 := by
            have hsub2 : S2.image Fin.val ⊆ {2 * (j.1 - h), 2 * (j.1 - h) + 1} := by
              intro n hn
              simp only [Finset.mem_image, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hn
              rcases hn with ⟨k, hk, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]
              omega
            have h1 := Finset.card_le_card hsub2
            rw [Finset.card_image_of_injective _ Fin.val_injective] at h1
            exact h1.trans Finset.card_le_two
          exact (Finset.card_le_card hsub).trans hS2_le
      refine ⟨Nat.mul_le_mul_right Ur hcard_le2, ?_, ?_, ?_⟩
      · intro hj
        have hemp : Finset.univ.filter (fun k : Fin uNat.length => fU k = j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro k _ heq
          have := congrArg Fin.val heq; simp [fU] at this; omega
        rw [hemp]; simp
      · intro hj
        have hemp : Finset.univ.filter (fun k : Fin uNat.length => fU k = j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro k _ heq
          have hk : k.1 < nr := by have := k.2; simp [uNat] at this; exact this
          have := congrArg Fin.val heq; simp [fU] at this; omega
        rw [hemp]; simp
      · intro hj
        have hlen : uNat.length = nr := List.length_replicate
        by_cases hodd : nr % 2 = 0
        · have hemp : Finset.univ.filter (fun k : Fin uNat.length => fU k = j) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro k _ heq
            have hk : k.1 < nr := by omega
            have := congrArg Fin.val heq; simp [fU] at this; omega
          rw [hemp, hodd]; simp
        · have hmod1 : nr % 2 = 1 := by omega
          let k0 : Fin uNat.length := ⟨nr - 1, by omega⟩
          have hsing : Finset.univ.filter (fun k : Fin uNat.length => fU k = j) = {k0} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, k0]
            constructor
            · intro heq
              have hk : k.1 < nr := by omega
              have := congrArg Fin.val heq; simp [fU] at this
              exact Fin.ext (by dsimp; omega)
            · rintro rfl; exact Fin.ext (by simp [fU]; omega)
          rw [hsing, hmod1]; simp
    -- Open slots: machines j with h + nr/2 ≤ j.1
    let openSlots : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => h + nr / 2 ≤ j.1)
    let capPre : Fin m → ℕ := fun j => 2 * Ur - (natLoad uNat fU j + natLoad u2Nat f2U j)
    have hopen_card : openSlots.card = m - (h + nr / 2) := by
      have hdisj := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun j : Fin m => j.1 < h + nr / 2)
      have hlt : (Finset.univ.filter (fun j : Fin m => j.1 < h + nr / 2)).card = h + nr / 2 := by
        have hbound : h + nr / 2 ≤ m := by omega
        have : Finset.univ.filter (fun j : Fin m => j.1 < h + nr / 2) =
            (Finset.range (h + nr / 2)).attach.map ⟨fun ⟨n, hn⟩ => ⟨n, by have := Finset.mem_range.mp hn; omega⟩,
              fun ⟨x, _⟩ ⟨y, _⟩ h' => by simp at h'; exact Subtype.ext h'⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hj => ⟨j.1, hj, Fin.ext rfl⟩, fun ⟨n, hn, hEq⟩ => by rw [← hEq]; exact hn⟩
        rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
      have heq : Finset.univ.filter (fun j : Fin m => ¬ j.1 < h + nr / 2) = openSlots := by
        ext j; simp [openSlots]
      rw [heq, hlt, Finset.card_univ, Fintype.card_fin] at hdisj
      omega
    have hcap_sum : m * lb_N m ≤ ∑ j ∈ openSlots, capPre j := by
      -- On openSlots, f2U = 0; only j = h + nr/2 may have load (nr % 2) * Ur; rest have 0!
      have htot_eq : (∑ j ∈ openSlots, capPre j) + (nr % 2) * Ur = openSlots.card * (2 * Ur) := by
        have hmem_mid : (⟨h + nr / 2, by omega⟩ : Fin m) ∈ openSlots := by simp [openSlots]
        have hsum_u : ∑ j ∈ openSlots, (natLoad uNat fU j + natLoad u2Nat f2U j) = (nr % 2) * Ur := by
          rw [Finset.sum_eq_single ⟨h + nr / 2, by omega⟩]
          · have h1 := (hfU ⟨h + nr / 2, by omega⟩).2.2.2 rfl
            have h2 := hf2U ⟨h + nr / 2, by omega⟩
            have hnot : ¬ h + nr / 2 < h := by omega
            simp only [hnot, ↓reduceIte] at h2
            omega
          · intro j hj hne'
            simp only [openSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hgt : h + nr / 2 < j.1 := by
              have : j.1 ≠ h + nr / 2 := fun heq => hne' (Fin.ext heq)
              omega
            have h1 := (hfU j).2.2.1 hgt
            have h2 := hf2U j
            have hnot : ¬ j.1 < h := by omega
            simp only [hnot, ↓reduceIte] at h2
            omega
          · intro h'; exact absurd hmem_mid h'
        rw [← hsum_u, ← Finset.sum_add_distrib]
        calc ∑ j ∈ openSlots, (capPre j + (natLoad uNat fU j + natLoad u2Nat f2U j))
            = ∑ _j ∈ openSlots, 2 * Ur := by
              refine Finset.sum_congr rfl (fun j hj => ?_)
              simp only [openSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have h1 := (hfU j).1
              have h2 := hf2U j
              have hnot : ¬ j.1 < h := by omega
              simp only [hnot, ↓reduceIte] at h2
              dsimp only [capPre]; omega
          _ = openSlots.card * (2 * Ur) := by simp
      have hmul_ur : (h - r) * Ur = m * lb_N m := lb_UrNat_mul_hr hm hr1 hrK
      -- Note: 2 * openSlots.card - (nr % 2) = 2 * (m - h - nr/2) - nr%2 = 2m - 2h - nr = m - h - r ≥ h - r!
      have hcoef : h - r ≤ 2 * openSlots.card - nr % 2 := by rw [hopen_card]; omega
      have hge : (h - r) * Ur ≤ (2 * openSlots.card - nr % 2) * Ur := Nat.mul_le_mul_right Ur hcoef
      have hsub_mul : (2 * openSlots.card - nr % 2) * Ur + (nr % 2) * Ur = openSlots.card * (2 * Ur) := by
        have hle_mod : nr % 2 ≤ 2 * openSlots.card := by rw [hopen_card]; omega
        rw [← Nat.add_mul, Nat.sub_add_cancel hle_mod]; ring
      omega
    have hne : openSlots.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨fPre, hfPre⟩ := pack_prefix_Im hm openSlots hne (by omega) capPre hcap_sum
    refine OPT_le_of_nat_packing hm0 hNpos jobsNat (appendAssign (appendAssign fPre fU) f2U) (fun j => ?_)
    rw [natLoad_append, natLoad_append]
    have h1 := hfPre j
    change natLoad preNat fPre j ≤ capPre j at h1
    have h2 := (hfU j).1
    have h3 := hf2U j
    have h4 := (hfU j).2.1
    dsimp only [capPre] at h1
    by_cases hj : j.1 < h
    · have h0 := h4 hj; simp only [hj, ↓reduceIte] at h3 h1 ⊢; omega
    · simp only [hj, ↓reduceIte] at h3 h1 ⊢; omega
  · refine mem_le_OPT hm0 (fun q hq => le_of_lt (lb_seqJ'_valid hm hrK q hq)) ?_
    unfold lb_seqJ'
    rw [List.mem_append]
    right
    rw [List.mem_replicate]
    exact ⟨by omega, rfl⟩

/-! ## Online Collision Lemma and Yao Minimax Bound -/

/-- Appending `k` jobs to a sequence modifies at most `k` machines. -/
lemma loadsOf_append_unchanged_card {m : ℕ} (D : DetAlg m) (τ suf : List ℝ) :
    m - suf.length ≤ (Finset.univ.filter (fun j : Fin m => loadsOf D (τ ++ suf) j = loadsOf D τ j)).card := by
  induction suf using List.reverseRecOn with
  | nil =>
    simp
  | append_singleton suf' p ih =>
    rw [← List.append_assoc, loadsOf_append_singleton, List.length_append, List.length_singleton]
    let S := Finset.univ.filter (fun j : Fin m => loadsOf D (τ ++ suf') j = loadsOf D τ j)
    let j0 := D.assign (τ ++ suf') p
    have hsub : S.erase j0 ⊆ Finset.univ.filter
        (fun j : Fin m => Function.update (loadsOf D (τ ++ suf')) j0 (loadsOf D (τ ++ suf') j0 + p) j = loadsOf D τ j) := by
      intro j hj
      rw [Finset.mem_erase] at hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [Function.update_of_ne hj.1]
      exact hj.2
    have h1 := Finset.pred_card_le_card_erase (s := S) (a := j0)
    have h2 := Finset.card_le_card hsub
    dsimp only [S, j0] at h1 h2
    omega

/-- Retained stop bound: `ℓ_i ≤ C(I_i)` for every `1 ≤ i ≤ m`. -/
lemma lb_online_retained {m : ℕ} (hm : 10000 ≤ m) (D : DetAlg m) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    sortedLoads (loadsOf D (lb_seqI m m)) ⟨i - 1, by omega⟩ ≤ makespan (by omega) D (lb_seqI m i) := by
  let suf : List ℝ := (List.range (m - i)).map (fun k => lb_pReal m (i + k + 1))
  have hIm_eq : lb_seqI m m = lb_seqI m i ++ suf := by
    unfold lb_seqI suf
    rw [List.append_assoc]
    congr 1
    have hsplit : List.range m = List.range i ++ (List.range (m - i)).map (i + ·) := by
      apply List.ext_getElem
      · simp; omega
      · intro k h1 h2
        by_cases hk : k < i
        · simp [List.getElem_append_left, hk]
        · simp only [List.getElem_range]
          rw [List.getElem_append_right (by simp; omega)]
          simp; omega
    rw [hsplit, List.map_append, List.map_map]
    congr 1
  have hcard := loadsOf_append_unchanged_card D (lb_seqI m i) suf
  rw [← hIm_eq] at hcard
  have hsuf_len : suf.length = m - i := by simp [suf]
  rw [hsuf_len] at hcard
  apply sortedLoads_le_of_card_le (loadsOf D (lb_seqI m m)) ⟨i - 1, by omega⟩ (makespan (by omega) D (lb_seqI m i))
  have hsub : Finset.univ.filter (fun j : Fin m => loadsOf D (lb_seqI m m) j = loadsOf D (lb_seqI m i) j) ⊆
      Finset.univ.filter (fun j : Fin m => loadsOf D (lb_seqI m m) j ≤ makespan (by omega) D (lb_seqI m i)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [hj]
    exact le_vecMakespan (by omega) _ j
  have hle := Finset.card_le_card hsub
  dsimp; omega

/-- Counting multiplicity of jobs of fixed size `u` appended to a prefix. -/
lemma loadsOf_append_replicate_counts {m : ℕ} (D : DetAlg m) (τ : List ℝ) (k : ℕ) (u : ℝ) :
    ∃ cnt : Fin m → ℕ,
      (∑ j : Fin m, cnt j = k) ∧
      (∀ j : Fin m, loadsOf D (τ ++ List.replicate k u) j = loadsOf D τ j + (cnt j : ℝ) * u) := by
  induction k with
  | zero =>
    exact ⟨fun _ => 0, by simp, fun j => by simp⟩
  | succ k ih =>
    obtain ⟨cnt, hsum, hloads⟩ := ih
    have hrep : List.replicate (k + 1) u = List.replicate k u ++ [u] := by
      rw [List.replicate_succ']
    rw [hrep, ← List.append_assoc, loadsOf_append_singleton]
    let j0 := D.assign (τ ++ List.replicate k u) u
    let cnt' : Fin m → ℕ := Function.update cnt j0 (cnt j0 + 1)
    refine ⟨cnt', ?_, fun j => ?_⟩
    · dsimp only [cnt']
      rw [Finset.sum_update_of_mem (Finset.mem_univ j0), Finset.sdiff_singleton_eq_erase]
      have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin m)) cnt (Finset.mem_univ j0)
      omega
    · change Function.update (loadsOf D (τ ++ List.replicate k u)) j0
          (loadsOf D (τ ++ List.replicate k u) j0 + u) j =
        loadsOf D τ j + (Function.update cnt j0 (cnt j0 + 1) j : ℝ) * u
      by_cases hj : j = j0
      · subst hj; simp only [Function.update_self, Nat.cast_add, Nat.cast_one]; rw [hloads j0]; ring
      · simp only [Function.update_of_ne hj]; exact hloads j

/-- Replaced branch collision bound: `C(J_r) + C(J'_r) ≥ 4 U_r + ℓ_r + ℓ_{h+r}`. -/
lemma lb_online_branch {m : ℕ} (hm : 10000 ≤ m) (D : DetAlg m) {r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ lb_K m) :
    let h := lb_h m
    let L := loadsOf D (lb_seqI m m)
    4 * lb_UrReal m r + sortedLoads L ⟨r - 1, by have := lb_param_ineqs hm; omega⟩ +
      sortedLoads L ⟨h + r - 1, by have := lb_param_ineqs hm; omega⟩ ≤
      makespan (by omega) D (lb_seqJ m r) + makespan (by omega) D (lb_seqJ' m r) := by
  intro h L
  have hm0 : 0 < m := by omega
  have hp := lb_param_ineqs hm
  set nr := m - h + r
  set u := lb_UrReal m r
  have hu_pos : 0 < u := lb_UrReal_pos hm hrK
  set C0 := makespan hm0 D (lb_seqJ m r)
  set C1 := makespan hm0 D (lb_seqJ' m r)
  have hL_nn : ∀ j : Fin m, 0 ≤ L j := fun j =>
    loadsOf_nonneg D (fun q hq => le_of_lt (lb_seqI_valid hm le_rfl q hq)) j
  have hL_sum : ∑ j : Fin m, L j = (m : ℝ) := by
    dsimp only [L]
    rw [loadsOf_sum]
    unfold lb_seqI lb_sandList
    rw [List.sum_append, List.sum_replicate, nsmul_eq_mul, mul_one_div, list_sum_map_range_real]
    exact lb_total_vol hm
  -- Counts of u-jobs in J_r \ I_m and 2u-jobs in J'_r \ J_r
  obtain ⟨cu, hcu_sum, hcu_loads⟩ := loadsOf_append_replicate_counts D (lb_seqI m m) nr u
  obtain ⟨c2u, hc2u_sum, hc2u_loads⟩ := loadsOf_append_replicate_counts D (lb_seqJ m r) h (2 * u)
  have hC0_ge : ∀ j : Fin m, L j + (cu j : ℝ) * u ≤ C0 := fun j => by
    have := le_vecMakespan hm0 (loadsOf D (lb_seqJ m r)) j
    rw [lb_seqJ, hcu_loads j] at this
    exact this
  have hC1_ge : ∀ j : Fin m, L j + ((cu j : ℝ) + 2 * (c2u j : ℝ)) * u ≤ C1 := fun j => by
    have := le_vecMakespan hm0 (loadsOf D (lb_seqJ' m r)) j
    change loadsOf D (lb_seqJ' m r) j ≤ C1 at this
    rw [lb_seqJ', hc2u_loads j, lb_seqJ, hcu_loads j] at this
    change L j + (cu j : ℝ) * u + (c2u j : ℝ) * (2 * u) ≤ C1 at this
    linarith
  -- Key initial load bounds: ℓ_{r-1} ≤ ℓ_{h+r-1} ≤ ℓ_{nr-1} < u
  have hlr_le_lhr : sortedLoads L ⟨r - 1, by omega⟩ ≤ sortedLoads L ⟨h + r - 1, by omega⟩ :=
    sortedLoads_monotone L (by change r - 1 ≤ h + r - 1; omega)
  have hlhr_le_lnr : sortedLoads L ⟨h + r - 1, by omega⟩ ≤ sortedLoads L ⟨nr - 1, by omega⟩ :=
    sortedLoads_monotone L (by change h + r - 1 ≤ nr - 1; omega)
  have hlnr_lt_u : sortedLoads L ⟨nr - 1, by omega⟩ < u := by
    -- Sum of largest (m - (nr - 1)) = h - r + 1 loads is ≤ m
    have htop_sum : ((m - (nr - 1) : ℕ) : ℝ) * sortedLoads L ⟨nr - 1, by omega⟩ ≤ (m : ℝ) := by
      have h1 : ((m - (nr - 1) : ℕ) : ℝ) * sortedLoads L ⟨nr - 1, by omega⟩ =
          ∑ _i : Fin (m - (nr - 1)), sortedLoads L ⟨nr - 1, by omega⟩ := by simp
      rw [h1, ← hL_sum, ← sortedLoads_sum L]
      have h2 : ∑ i : Fin (m - (nr - 1)), sortedLoads L ⟨nr - 1, by omega⟩ ≤
          ∑ i : Fin (m - (nr - 1)), sortedLoads L ⟨nr - 1 + i.1, by omega⟩ :=
        Finset.sum_le_sum (fun i _ => sortedLoads_monotone L (by change nr - 1 ≤ nr - 1 + i.1; omega))
      have h3 : ∑ i : Fin (m - (nr - 1)), sortedLoads L ⟨nr - 1 + i.1, by omega⟩ ≤ ∑ i : Fin m, sortedLoads L i := by
        have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
          (fun i : Fin m => nr - 1 ≤ i.1) (sortedLoads L)).symm
        have hnn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ nr - 1 ≤ i.1), sortedLoads L i :=
          Finset.sum_nonneg (fun i _ => hL_nn _)
        have hbij : ∑ i : Fin (m - (nr - 1)), sortedLoads L ⟨nr - 1 + i.1, by omega⟩ =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => nr - 1 ≤ i.1), sortedLoads L i := by
          refine Finset.sum_nbij (fun i : Fin (m - (nr - 1)) => (⟨nr - 1 + i.1, by omega⟩ : Fin m))
            (fun i _ => by simp; omega)
            (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
            (fun k hk => by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact ⟨⟨k.1 - (nr - 1), by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
            (fun _ _ => rfl)
        linarith
      exact h2.trans h3
    have hcnt_eq : m - (nr - 1) = h - r + 1 := by omega
    rw [hcnt_eq] at htop_sum
    have hpos1 : (0 : ℝ) < ((h - r + 1 : ℕ) : ℝ) := by positivity
    have hpos0 : (0 : ℝ) < ((h - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle_div : sortedLoads L ⟨nr - 1, by omega⟩ ≤ (m : ℝ) / ((h - r + 1 : ℕ) : ℝ) := by
      rwa [le_div_iff₀ hpos1, mul_comm]
    have hstrict : (m : ℝ) / ((h - r + 1 : ℕ) : ℝ) < (m : ℝ) / ((h - r : ℕ) : ℝ) :=
      div_lt_div_of_pos_left (by positivity) hpos0 (by exact_mod_cast Nat.lt_succ_self (h - r))
    exact lt_of_le_of_lt hle_div hstrict
  -- Always: C0 ≥ u + ℓ_{nr-1}
  have hC0_base : u + sortedLoads L ⟨nr - 1, by omega⟩ ≤ C0 := by
    by_cases hcol : ∃ j : Fin m, 2 ≤ cu j
    · obtain ⟨j, hj⟩ := hcol
      have h1 := hC0_ge j
      have h2 : (2 : ℝ) ≤ (cu j : ℝ) := by exact_mod_cast hj
      have h3 := hL_nn j
      nlinarith
    · push Not at hcol
      let S := Finset.univ.filter (fun j : Fin m => 1 ≤ cu j)
      have hScard : nr ≤ S.card := by
        have hsum_le : ∑ j : Fin m, cu j ≤ S.card := by
          calc ∑ j : Fin m, cu j
              = ∑ j ∈ S, cu j + ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ 1 ≤ cu j), cu j :=
                  (Finset.sum_filter_add_sum_filter_not _ _ _).symm
            _ ≤ ∑ _j ∈ S, 1 + 0 := by
                  have h1 : ∑ j ∈ S, cu j ≤ ∑ _j ∈ S, 1 := Finset.sum_le_sum (fun j _ => by have := hcol j; omega)
                  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ 1 ≤ cu j), cu j = 0 :=
                    Finset.sum_eq_zero (fun j hj => by simp at hj; omega)
                  omega
            _ = S.card := by simp
        omega
      obtain ⟨j, hjS, hLj⟩ := exists_mem_ge_sortedLoads L ⟨nr - 1, by omega⟩ S (by dsimp; omega)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjS
      have h1 := hC0_ge j
      have h2 : (1 : ℝ) ≤ (cu j : ℝ) := by exact_mod_cast hjS
      nlinarith
  -- Check collision cases
  by_cases h3u : ∃ j : Fin m, 3 ≤ cu j
  · obtain ⟨j, hj⟩ := h3u
    have h1 := hC0_ge j
    have h2 := hC1_ge j
    have h3 : (3 : ℝ) ≤ (cu j : ℝ) := by exact_mod_cast hj
    have h4 : (0 : ℝ) ≤ (c2u j : ℝ) := Nat.cast_nonneg _
    have h5 := hL_nn j
    nlinarith
  by_cases h22u : ∃ j : Fin m, 2 ≤ c2u j
  · obtain ⟨j, hj⟩ := h22u
    have h2 := hC1_ge j
    have h3 : (2 : ℝ) ≤ (c2u j : ℝ) := by exact_mod_cast hj
    have h4 : (0 : ℝ) ≤ (cu j : ℝ) := Nat.cast_nonneg _
    have h5 := hL_nn j
    nlinarith
  by_cases h12u : ∃ j : Fin m, 1 ≤ c2u j ∧ 2 ≤ cu j
  · obtain ⟨j, hj1, hj2⟩ := h12u
    have h2 := hC1_ge j
    have h3 : (1 : ℝ) ≤ (c2u j : ℝ) := by exact_mod_cast hj1
    have h4 : (2 : ℝ) ≤ (cu j : ℝ) := by exact_mod_cast hj2
    have h5 := hL_nn j
    nlinarith
  -- Otherwise: cu ≤ 2, c2u ≤ 1, and (c2u = 1 → cu ≤ 1)
  push Not at h3u h22u h12u
  let Dset := Finset.univ.filter (fun j : Fin m => cu j = 2)
  let Oset := Finset.univ.filter (fun j : Fin m => cu j = 1 ∧ c2u j = 1)
  let S1 := Finset.univ.filter (fun j : Fin m => cu j = 1 ∧ c2u j = 0)
  let S2 := Finset.univ.filter (fun j : Fin m => cu j = 0 ∧ c2u j = 1)
  have hsum_cu_eq : 2 * Dset.card + Oset.card + S1.card = nr := by
    have htot : ∑ j : Fin m, cu j = 2 * Dset.card + Oset.card + S1.card := by
      have h1 : ∀ j : Fin m, cu j = (if cu j = 2 then 2 else 0) +
          (if cu j = 1 ∧ c2u j = 1 then 1 else 0) + (if cu j = 1 ∧ c2u j = 0 then 1 else 0) := by
        intro j; have := h3u j; have := h22u j; split_ifs <;> omega
      calc ∑ j : Fin m, cu j
          = ∑ j : Fin m, ((if cu j = 2 then 2 else 0) +
              (if cu j = 1 ∧ c2u j = 1 then 1 else 0) + (if cu j = 1 ∧ c2u j = 0 then 1 else 0)) :=
              Finset.sum_congr rfl (fun j _ => h1 j)
        _ = (∑ j : Fin m, if cu j = 2 then 2 else 0) +
            (∑ j : Fin m, if cu j = 1 ∧ c2u j = 1 then 1 else 0) +
            (∑ j : Fin m, if cu j = 1 ∧ c2u j = 0 then 1 else 0) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = 2 * Dset.card + Oset.card + S1.card := by
              simp [Dset, Oset, S1, Finset.sum_ite, mul_comm]
    omega
  have hsum_c2u_eq : Oset.card + S2.card = h := by
    have htot : ∑ j : Fin m, c2u j = Oset.card + S2.card := by
      have h1 : ∀ j : Fin m, c2u j =
          (if cu j = 1 ∧ c2u j = 1 then 1 else 0) + (if cu j = 0 ∧ c2u j = 1 then 1 else 0) := by
        intro j; have := h3u j; have := h22u j; have := h12u j; split_ifs <;> omega
      calc ∑ j : Fin m, c2u j
          = ∑ j : Fin m, ((if cu j = 1 ∧ c2u j = 1 then 1 else 0) + (if cu j = 0 ∧ c2u j = 1 then 1 else 0)) :=
              Finset.sum_congr rfl (fun j _ => h1 j)
        _ = (∑ j : Fin m, if cu j = 1 ∧ c2u j = 1 then 1 else 0) +
            (∑ j : Fin m, if cu j = 0 ∧ c2u j = 1 then 1 else 0) := Finset.sum_add_distrib
        _ = Oset.card + S2.card := by simp [Oset, S2]
    omega
  have hdisj_all : Dset.card + Oset.card + S1.card + S2.card ≤ m := by
    have h1 : Disjoint Dset Oset := Finset.disjoint_filter.mpr (fun j _ h1 h2 => by omega)
    have h2 : Disjoint (Dset ∪ Oset) S1 := Finset.disjoint_left.mpr (fun j hj1 hj2 => by
      simp only [Dset, Oset, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega)
    have h3 : Disjoint ((Dset ∪ Oset) ∪ S1) S2 := Finset.disjoint_left.mpr (fun j hj1 hj2 => by
      simp only [Dset, Oset, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega)
    have hle := Finset.card_le_card (Finset.subset_univ (((Dset ∪ Oset) ∪ S1) ∪ S2))
    rw [Finset.card_union_of_disjoint h3, Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1,
      Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hdo_ge : r ≤ Dset.card + Oset.card := by omega
  by_cases hd0 : Dset.card = 0
  · -- Case d = 0: o ≥ r -> C1 ≥ 3 u + ℓ_{r-1}
    obtain ⟨j, hjO, hLj⟩ := exists_mem_ge_sortedLoads L ⟨r - 1, by omega⟩ Oset (by dsimp; omega)
    simp only [Oset, Finset.mem_filter, Finset.mem_univ, true_and] at hjO
    have h1 := hC1_ge j
    rw [hjO.1, hjO.2] at h1; push_cast at h1
    linarith
  · by_cases ho0 : Oset.card = 0
    · -- Case o = 0: d ≥ r, S2.card = h ≥ r, disjoint, #(Dset ∪ S2) = d + h ≥ h + r
      have hdisj_DS2 : Disjoint Dset S2 := Finset.disjoint_filter.mpr (fun j _ h1 h2 => by omega)
      have hunion_card : h + r ≤ (Dset ∪ S2).card := by
        rw [Finset.card_union_of_disjoint hdisj_DS2]; omega
      obtain ⟨j1, hj1U, hLj1⟩ := exists_mem_ge_sortedLoads L ⟨h + r - 1, by omega⟩ (Dset ∪ S2) (by dsimp; omega)
      rcases Finset.mem_union.mp hj1U with hj1D | hj1S2
      · simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and] at hj1D
        obtain ⟨j2, hj2S2, hLj2⟩ := exists_mem_ge_sortedLoads L ⟨r - 1, by omega⟩ S2 (by dsimp; omega)
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hj2S2
        have h1 := hC0_ge j1; rw [hj1D] at h1; push_cast at h1
        have h2 := hC1_ge j2; rw [hj2S2.1, hj2S2.2] at h2; push_cast at h2
        linarith
      · simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hj1S2
        obtain ⟨j2, hj2D, hLj2⟩ := exists_mem_ge_sortedLoads L ⟨r - 1, by omega⟩ Dset (by dsimp; omega)
        simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and] at hj2D
        have h1 := hC1_ge j1; rw [hj1S2.1, hj1S2.2] at h1; push_cast at h1
        have h2 := hC0_ge j2; rw [hj2D] at h2; push_cast at h2
        linarith
    · -- Case d ≥ 1 and o ≥ 1: #(Dset ∪ Oset) = d + o ≥ r -> 5 u + ℓ_{r-1} > 4 u + ℓ_{r-1} + ℓ_{h+r-1}
      have hdisj_DO : Disjoint Dset Oset := Finset.disjoint_filter.mpr (fun j _ h1 h2 => by omega)
      have hunion_card : r ≤ (Dset ∪ Oset).card := by
        rw [Finset.card_union_of_disjoint hdisj_DO]; omega
      obtain ⟨j1, hj1U, hLj1⟩ := exists_mem_ge_sortedLoads L ⟨r - 1, by omega⟩ (Dset ∪ Oset) (by dsimp; omega)
      rcases Finset.mem_union.mp hj1U with hj1D | hj1O
      · simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and] at hj1D
        obtain ⟨j2, hj2O⟩ := Finset.card_pos.mp (show 0 < Oset.card by omega)
        simp only [Oset, Finset.mem_filter, Finset.mem_univ, true_and] at hj2O
        have h1 := hC0_ge j1; rw [hj1D] at h1; push_cast at h1
        have h2 := hC1_ge j2; rw [hj2O.1, hj2O.2] at h2; push_cast at h2
        have h3 := hL_nn j2
        linarith
      · simp only [Oset, Finset.mem_filter, Finset.mem_univ, true_and] at hj1O
        obtain ⟨j2, hj2D⟩ := Finset.card_pos.mp (show 0 < Dset.card by omega)
        simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and] at hj2D
        have h1 := hC1_ge j1; rw [hj1O.1, hj1O.2] at h1; push_cast at h1
        have h2 := hC0_ge j2; rw [hj2D] at h2; push_cast at h2
        have h3 := hL_nn j2
        linarith

/-- Yao's minimax theorem applied to Lin's `m`-instance family yields
`R_m ≥ (1 + 4 H_m) / (Q_m + 3 H_m)`. -/
theorem lb_yao_ratio_bound {m : ℕ} (hm : 10000 ≤ m) (hden_pos : 0 < lb_Qm m + 3 * lb_Hm m) :
    (1 + 4 * lb_Hm m) / (lb_Qm m + 3 * lb_Hm m) ≤ R_m m := by
  have hm0 : 0 < m := by omega
  have hp := lb_param_ineqs hm
  have hm_rpos : (0 : ℝ) < m := by positivity
  set h := lb_h m
  set K := lb_K m
  -- Build the `m`-element adversary family indexed by `Fin m`:
  -- For `k < K` (r = k + 1): `J_r`
  -- For `h ≤ k < h + K` (r = k - h + 1): `J'_r`
  -- Otherwise (retained stop `i = k + 1`): `I_{k+1}`
  let seqs : Fin m → List ℝ := fun k =>
    if k.1 < K then lb_seqJ m (k.1 + 1)
    else if h ≤ k.1 ∧ k.1 < h + K then lb_seqJ' m (k.1 - h + 1)
    else lb_seqI m (k.1 + 1)
  have hvalid : ∀ k : Fin m, ValidJobs (seqs k) := by
    intro k
    dsimp only [seqs]
    split_ifs with h1 h2
    · exact lb_seqJ_valid hm (by omega)
    · exact lb_seqJ'_valid hm (by omega)
    · exact lb_seqI_valid hm (by omega)
  -- Compute exact sum of OPT(seqs k) = m * (Qm + 3 * Hm)
  have hopt_sum : ∑ k : Fin m, OPT hm0 (seqs k) = (m : ℝ) * (lb_Qm m + 3 * lb_Hm m) := by
    have hterm : ∀ k : Fin m, OPT hm0 (seqs k) =
        lb_pReal m (k.1 + 1) +
        (if k.1 < K then lb_UrReal m (k.1 + 1) - lb_pReal m (k.1 + 1) else 0) +
        (if h ≤ k.1 ∧ k.1 < h + K then 2 * lb_UrReal m (k.1 - h + 1) - lb_pReal m (k.1 + 1) else 0) := by
      intro k
      dsimp only [seqs]
      split_ifs with h1 h2 h3
      · omega
      · rw [lb_OPT_seqJ hm (r := k.1 + 1) (by omega) (by omega)]; ring
      · rw [lb_OPT_seqJ' hm (r := k.1 - h + 1) (by omega) (by omega)]; ring
      · rw [lb_OPT_seqI hm (i := k.1 + 1) (by omega) (by omega)]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    -- Sum 1: ∑_{k < m} p_{k+1} = m - m * b_0
    have hS1 : ∑ k : Fin m, lb_pReal m (k.1 + 1) = (m : ℝ) - (lb_sandCnt m : ℝ) / (lb_N m : ℝ) := by
      have htot := lb_total_vol hm
      have hEq : ∑ k : Fin m, lb_pReal m (k.1 + 1) = ∑ j ∈ Finset.range m, lb_pReal m (j + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun j => lb_pReal m (j + 1)) m]
      linarith
    -- Sum 2: ∑_{r=1}^K (U_r - p_r) = m * H_m - (m * a_0 * q^{h-K} - m * b_0)
    have hS2 : ∑ k : Fin m, (if k.1 < K then lb_UrReal m (k.1 + 1) - lb_pReal m (k.1 + 1) else 0) =
        (m : ℝ) * lb_Hm m - ((m : ℝ) * (1 - (lb_D0 m : ℝ) / (m : ℝ)) * (lb_q m) ^ (m - lb_D0 m - K) -
          (lb_sandCnt m : ℝ) / (lb_N m : ℝ)) := by
      rw [← Finset.sum_filter]
      have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.1 < K),
            (lb_UrReal m (k.1 + 1) - lb_pReal m (k.1 + 1)) =
          ∑ r ∈ Finset.range K, (lb_UrReal m (r + 1) - lb_pReal m (r + 1)) := by
        refine Finset.sum_nbij (fun k : Fin m => k.1)
          (fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; exact Finset.mem_range.mpr hk)
          (fun a _ b _ heq => Fin.ext heq)
          (fun r hr => by
            rw [Finset.mem_coe, Finset.mem_range] at hr
            exact ⟨⟨r, by omega⟩, by simp [hr], rfl⟩)
          (fun _ _ => rfl)
      rw [hbij, Finset.sum_sub_distrib]
      have hU : ∑ r ∈ Finset.range K, lb_UrReal m (r + 1) = (m : ℝ) * lb_Hm m := by
        unfold lb_UrReal lb_Hm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => by ring)
      have hP : ∑ r ∈ Finset.range K, lb_pReal m (r + 1) =
          (m : ℝ) * (1 - (lb_D0 m : ℝ) / (m : ℝ)) * (lb_q m) ^ (m - lb_D0 m - K) -
          (lb_sandCnt m : ℝ) / (lb_N m : ℝ) := by
        have hv := lb_prefix_vol hm K (by omega)
        have hKle : K ≤ lb_h m := by omega
        simp only [hKle, ↓reduceIte] at hv
        have hexp : (m - lb_h m - lb_D0 m) + (lb_h m - K) = m - lb_D0 m - K := by omega
        have hrhs : (m : ℝ) * ((1 - (lb_D0 m : ℝ) / (m : ℝ)) * lb_q m ^ (m - lb_h m - lb_D0 m)) * lb_q m ^ (lb_h m - K) =
            (m : ℝ) * (1 - (lb_D0 m : ℝ) / (m : ℝ)) * lb_q m ^ (m - lb_D0 m - K) := by
          rw [mul_assoc, mul_assoc, ← pow_add, hexp]; ring
        linarith
      rw [hU, hP]
    -- Sum 3: ∑_{r=1}^K (2 U_r - p_{h+r}) = 2 m H_m - K * A_0
    have hS3 : ∑ k : Fin m, (if h ≤ k.1 ∧ k.1 < h + K then 2 * lb_UrReal m (k.1 - h + 1) - lb_pReal m (k.1 + 1) else 0) =
        2 * ((m : ℝ) * lb_Hm m) - (K : ℝ) * (lb_q m) ^ (m - h - lb_D0 m) := by
      rw [← Finset.sum_filter]
      have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin m => h ≤ k.1 ∧ k.1 < h + K),
            (2 * lb_UrReal m (k.1 - h + 1) - lb_pReal m (k.1 + 1)) =
          ∑ r ∈ Finset.range K, (2 * lb_UrReal m (r + 1) - lb_pReal m (h + r + 1)) := by
        refine Finset.sum_nbij (fun k : Fin m => k.1 - h)
          (fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; exact Finset.mem_range.mpr (by omega))
          (fun a ha b hb heq => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            dsimp at heq
            exact Fin.ext (by omega))
          (fun r hr => by
            rw [Finset.mem_coe, Finset.mem_range] at hr
            refine ⟨⟨h + r, by omega⟩, by simp; omega, by simp⟩)
          (fun k hk => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            congr 2; omega)
      rw [hbij, Finset.sum_sub_distrib]
      have h2U : ∑ r ∈ Finset.range K, 2 * lb_UrReal m (r + 1) = 2 * ((m : ℝ) * lb_Hm m) := by
        rw [← Finset.mul_sum]
        congr 1
        unfold lb_UrReal lb_Hm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => by ring)
      have hP2 : ∑ r ∈ Finset.range K, lb_pReal m (h + r + 1) = (K : ℝ) * (lb_q m) ^ (m - h - lb_D0 m) := by
        calc ∑ r ∈ Finset.range K, lb_pReal m (h + r + 1)
            = ∑ _r ∈ Finset.range K, (lb_q m) ^ (m - h - lb_D0 m) := by
              refine Finset.sum_congr rfl (fun r hr => ?_)
              rw [Finset.mem_range] at hr
              rw [lb_pReal_eq hm (by omega) (by omega)]
              have hnot1 : ¬ h + r + 1 ≤ lb_h m := by omega
              have hle2 : h + r + 1 ≤ lb_h m + lb_D0 m := by omega
              simp only [hnot1, hle2, ↓reduceIte]; rfl
          _ = (K : ℝ) * (lb_q m) ^ (m - h - lb_D0 m) := by simp
      rw [h2U, hP2]
    rw [hS1, hS2, hS3]
    unfold lb_Qm
    field_simp [ne_of_gt hm_rpos]
    ring
  -- Apply Yao's minimax principle!
  refine yao_minimax hm0 seqs hvalid (by rw [hopt_sum]; exact mul_pos hm_rpos hden_pos) (fun D => ?_)
  rw [hopt_sum]
  have htarget : (1 + 4 * lb_Hm m) / (lb_Qm m + 3 * lb_Hm m) * ((m : ℝ) * (lb_Qm m + 3 * lb_Hm m)) =
      (m : ℝ) * (1 + 4 * lb_Hm m) := by
    calc (1 + 4 * lb_Hm m) / (lb_Qm m + 3 * lb_Hm m) * ((m : ℝ) * (lb_Qm m + 3 * lb_Hm m))
        = (m : ℝ) * ((1 + 4 * lb_Hm m) / (lb_Qm m + 3 * lb_Hm m) * (lb_Qm m + 3 * lb_Hm m)) := by ring
      _ = (m : ℝ) * (1 + 4 * lb_Hm m) := by rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)]
  rw [htarget]
  -- Partition Fin m into: k < K (paired with h + k), h ≤ k < h + K, and the rest (retained stops)
  set L := loadsOf D (lb_seqI m m)
  have hL_sum : ∑ k : Fin m, sortedLoads L k = (m : ℝ) := by
    rw [sortedLoads_sum L]
    dsimp only [L]
    rw [loadsOf_sum]
    unfold lb_seqI lb_sandList
    rw [List.sum_append, List.sum_replicate, nsmul_eq_mul, mul_one_div, list_sum_map_range_real]
    exact lb_total_vol hm
  let A_set : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => k.1 < K)
  let B_set : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => h ≤ k.1 ∧ k.1 < h + K)
  let R_set : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => ¬ k.1 < K ∧ ¬ (h ≤ k.1 ∧ k.1 < h + K))
  have hpart : ∀ f : Fin m → ℝ, ∑ k : Fin m, f k =
      (∑ k ∈ A_set, f k) + (∑ k ∈ B_set, f k) + (∑ k ∈ R_set, f k) := by
    intro f
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun k : Fin m => k.1 < K) f).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun k : Fin m => ¬ k.1 < K))
      (fun k : Fin m => h ≤ k.1 ∧ k.1 < h + K) f).symm
    have hB_eq : (Finset.univ.filter (fun k : Fin m => ¬ k.1 < K)).filter (fun k : Fin m => h ≤ k.1 ∧ k.1 < h + K) = B_set := by
      ext k; simp only [B_set, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
      · rintro ⟨_, h2'⟩; exact h2'
      · intro h2'; exact ⟨by omega, h2'⟩
    have hR_eq : (Finset.univ.filter (fun k : Fin m => ¬ k.1 < K)).filter (fun k : Fin m => ¬ (h ≤ k.1 ∧ k.1 < h + K)) = R_set := by
      ext k; simp only [R_set, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1, h2, hB_eq, hR_eq, add_assoc]
  rw [hpart (fun k => makespan hm0 D (seqs k))]
  -- Bound retained set R_set
  have hR_ge : ∑ k ∈ R_set, sortedLoads L k ≤ ∑ k ∈ R_set, makespan hm0 D (seqs k) := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    simp only [R_set, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    dsimp only [seqs]
    simp only [hk.1, hk.2, ↓reduceIte]
    have := lb_online_retained hm D (i := k.1 + 1) (by omega) (by omega)
    simpa using this
  -- Reindex A_set and B_set by `r : Fin K`
  have hA_reindex : ∀ f : Fin m → ℝ, ∑ k ∈ A_set, f k = ∑ r : Fin K, f ⟨r.1, by omega⟩ := by
    intro f
    symm
    refine Finset.sum_nbij (fun r : Fin K => (⟨r.1, by omega⟩ : Fin m))
      (fun r _ => by simp [A_set, r.2])
      (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
      (fun k hk => by
        simp only [A_set, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  have hB_reindex : ∀ f : Fin m → ℝ, ∑ k ∈ B_set, f k = ∑ r : Fin K, f ⟨h + r.1, by omega⟩ := by
    intro f
    symm
    refine Finset.sum_nbij (fun r : Fin K => (⟨h + r.1, by omega⟩ : Fin m))
      (fun r _ => by simp only [B_set, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
      (fun k hk => by
        simp only [B_set, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨⟨k.1 - h, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
      (fun _ _ => rfl)
  -- Pair A_set and B_set via Fin K
  have hAB_ge : ∑ r : Fin K, (4 * lb_UrReal m (r.1 + 1) + sortedLoads L ⟨r.1, by omega⟩ + sortedLoads L ⟨h + r.1, by omega⟩) ≤
      (∑ k ∈ A_set, makespan hm0 D (seqs k)) + (∑ k ∈ B_set, makespan hm0 D (seqs k)) := by
    rw [hA_reindex, hB_reindex, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun r _ => ?_)
    have hs1 : seqs ⟨r.1, by omega⟩ = lb_seqJ m (r.1 + 1) := by dsimp only [seqs]; simp [r.2]
    have hs2 : seqs ⟨h + r.1, by omega⟩ = lb_seqJ' m (r.1 + 1) := by
      dsimp only [seqs]
      have hnot : ¬ h + r.1 < K := by omega
      have hin : h ≤ h + r.1 ∧ h + r.1 < h + K := by omega
      simp only [hnot, hin, and_self, ↓reduceIte]
      congr 1; omega
    rw [hs1, hs2]
    have hbr := lb_online_branch hm D (r := r.1 + 1) (by omega) (by omega)
    simpa [L, h] using hbr
  have h4U : ∑ r : Fin K, 4 * lb_UrReal m (r.1 + 1) = 4 * ((m : ℝ) * lb_Hm m) := by
    rw [Fin.sum_univ_eq_sum_range (fun r => 4 * lb_UrReal m (r + 1)) K, ← Finset.mul_sum]
    congr 1
    unfold lb_UrReal lb_Hm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => by ring)
  have hAB_split : ∑ r : Fin K, (4 * lb_UrReal m (r.1 + 1) + sortedLoads L ⟨r.1, by omega⟩ + sortedLoads L ⟨h + r.1, by omega⟩) =
      4 * ((m : ℝ) * lb_Hm m) + (∑ k ∈ A_set, sortedLoads L k) + (∑ k ∈ B_set, sortedLoads L k) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h4U, hA_reindex, hB_reindex]
  rw [hAB_split] at hAB_ge
  have hL_part := hpart (sortedLoads L)
  rw [hL_sum] at hL_part
  linarith

end

end RandomizedMakespan1913
