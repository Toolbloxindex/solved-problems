import OMAStatements.S_mo_315078

namespace OMA.Mandelbrot315078

open OMA.S_mo_315078 Function

def orbit (c : ℂ) (n : ℕ) : ℂ :=
  (fun z : ℂ => z ^ 2 + c)^[n] 0

@[simp] theorem orbit_zero (c : ℂ) : orbit c 0 = 0 := rfl

theorem orbit_succ (c : ℂ) (n : ℕ) : orbit c (n + 1) = orbit c n ^ 2 + c := by
  simp only [orbit, Function.iterate_succ_apply']

theorem orbit_one (c : ℂ) : orbit c 1 = c := by
  rw [orbit_succ, orbit_zero]
  simp

theorem orbit_two (c : ℂ) : orbit c 2 = c ^ 2 + c := by
  rw [orbit_succ, orbit_one]

theorem continuous_orbit (n : ℕ) : Continuous (fun c : ℂ => orbit c n) := by
  induction n with
  | zero => simp [orbit_zero, continuous_const]
  | succ n ih =>
    simp only [orbit_succ]
    exact (ih.pow 2).add continuous_id

theorem neg_two_mem : (-2 : ℂ) ∈ mandelbrotSet := by
  change Bornology.IsBounded (Set.range (orbit (-2)))
  have ht (n : ℕ) : orbit (-2) (n + 2) = 2 := by
    induction n with
    | zero => rw [Nat.zero_add, orbit_two]; norm_num
    | succ n ih =>
      rw [show n.succ + 2 = (n + 2) + 1 by omega, orbit_succ, ih]
      norm_num
  apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp [orbit_one]
    | succ n => simpa [ht n]

theorem orbit_bound (c : ℂ) :
    c ∈ mandelbrotSet ↔ ∀ n : ℕ, ‖orbit c n‖ ≤ 2 := by
  change Bornology.IsBounded (Set.range (orbit c)) ↔ _
  constructor
  · intro hb n
    by_contra! hn
    obtain ⟨m, hm, hc⟩ : ∃ m : ℕ, 2 < ‖orbit c m‖ ∧ ‖c‖ ≤ ‖orbit c m‖ := by
      by_cases h : 2 < ‖c‖
      · exact ⟨1, by simpa [orbit_one], by simp [orbit_one]⟩
      · exact ⟨n, hn, by linarith⟩
    let a : ℝ := ‖orbit c m‖
    let d : ℝ := a * (a - 2)
    have hd : 0 < d := mul_pos (by dsimp [a]; linarith) (by dsimp [a]; linarith)
    have hg (k : ℕ) : a + (k : ℝ) * d ≤ ‖orbit c (m + k)‖ := by
      induction k with
      | zero => simp [a]
      | succ k ih =>
        rw [Nat.cast_succ, Nat.add_succ, orbit_succ]
        have hka : a ≤ ‖orbit c (m + k)‖ :=
          le_trans (le_add_of_nonneg_right (by positivity)) ih
        have hdiff : 0 ≤ (‖orbit c (m + k)‖ - a) *
            (‖orbit c (m + k)‖ + a - 1) :=
          mul_nonneg (sub_nonneg.mpr hka) (by dsimp [a] at *; linarith)
        have htri := norm_sub_norm_le (orbit c (m + k) ^ 2) (-c)
        rw [norm_neg, norm_pow, sub_neg_eq_add] at htri
        change ‖c‖ ≤ a at hc
        dsimp [d] at *
        nlinarith
    obtain ⟨B, hB⟩ := hb.exists_norm_le
    obtain ⟨k, hk⟩ := exists_nat_gt ((B - a) / d)
    have hk' := (div_lt_iff₀ hd).mp hk
    have := hB _ (Set.mem_range_self (m + k))
    linarith [hg k]
  · intro h
    apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset
    rintro _ ⟨n, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using h n

theorem compact_mandelbrot : IsCompact mandelbrotSet := by
  have heq : mandelbrotSet =
      ⋂ n : ℕ, (fun c : ℂ => orbit c n) ⁻¹' Metric.closedBall 0 2 := by
    ext c
    simp [orbit_bound, Metric.mem_closedBall, dist_zero_right]
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 2)
  · rw [heq]
    exact isClosed_iInter fun n => Metric.isClosed_closedBall.preimage (continuous_orbit n)
  · intro c hc
    simpa [Metric.mem_closedBall, dist_zero_right, orbit_one] using (orbit_bound c).mp hc 1

def ev (p : ℂ × ℂ) (n : ℕ) : ℂ :=
  (fun z : ℂ => z ^ 2 + p.1)^[n] p.2

theorem ev_succ (p : ℂ × ℂ) (n : ℕ) : ev p (n + 1) = ev p n ^ 2 + p.1 := by
  simp only [ev, Function.iterate_succ_apply']

theorem continuous_ev (n : ℕ) : Continuous (fun p : ℂ × ℂ => ev p n) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    simp only [ev_succ]
    exact (ih.pow 2).add continuous_fst

def factor (p : ℂ × ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => factor p n * (ev p (n + 1) + orbit p.1 (n + 1))

theorem continuous_factor (n : ℕ) : Continuous (fun p : ℂ × ℂ => factor p n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact ih.mul ((continuous_ev (n + 1)).add ((continuous_orbit (n + 1)).comp
      continuous_fst))

theorem ev_factor (p : ℂ × ℂ) (n : ℕ) :
    ev p (n + 1) = orbit p.1 (n + 1) + p.2 ^ 2 * factor p n := by
  induction n with
  | zero => simp [ev_succ, ev, orbit_one, factor, add_comm]
  | succ n ih =>
    rw [ev_succ, orbit_succ, factor]
    linear_combination (ev p (n + 1) + orbit p.1 (n + 1)) * ih

theorem interior_of_orbit_eq_zero {c : ℂ} {n : ℕ} (hn : 0 < n)
    (hc : orbit c n = 0) : c ∈ interior mandelbrotSet := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hc' : orbit c (m + 1) = 0 := hc
  let B : ℝ := ‖factor (c, 0) m‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hfcont := (continuous_factor m).continuousAt (x := (c, (0 : ℂ)))
  obtain ⟨η, hη, hηball⟩ := Metric.continuousAt_iff.mp hfcont 1 zero_lt_one
  let r : ℝ := min (min (η / 2) 1) (1 / (2 * B))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrη : r ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hrB := (le_div_iff₀ (show 0 < 2 * B by positivity)).mp (min_le_right
    (min (η / 2) 1) (1 / (2 * B)))
  rw [mem_interior_iff_mem_nhds]
  apply Filter.mem_of_superset (Filter.inter_mem (Metric.ball_mem_nhds c hη) ((continuous_orbit (m + 1)).continuousAt.preimage_mem_nhds
    (show Metric.ball (orbit c (m + 1)) (r / 2) ∈ nhds (orbit c (m + 1)) from
      Metric.ball_mem_nhds _ (by positivity))))
  intro u ⟨huη, hu⟩
  have hu' : ‖orbit u (m + 1)‖ < r / 2 := by
    simpa [Metric.mem_ball, hc', dist_zero_right] using hu
  have hmap (z : ℂ) (hz : ‖z‖ ≤ r) : ‖ev (u, z) (m + 1)‖ ≤ r := by
    have hh := hηball (x := (u, z)) (by
      rw [Prod.dist_eq, max_lt_iff, dist_zero_right]
      exact ⟨huη, by linarith⟩)
    have hfactor : ‖factor (u, z) m‖ ≤ B := by
      have ht := norm_sub_norm_le (factor (u, z) m) (factor (c, 0) m)
      rw [dist_eq_norm] at hh
      dsimp [B]
      linarith
    rw [ev_factor]
    have h := norm_add_le (orbit u (m + 1)) (z ^ 2 * factor (u, z) m)
    rw [norm_mul, norm_pow] at h
    have hzr : ‖z‖ ^ 2 ≤ r ^ 2 := by gcongr
    have hprod := mul_le_mul hzr hfactor (norm_nonneg _) (sq_nonneg r)
    have hb := mul_le_mul_of_nonneg_left hrB hr.le
    nlinarith
  have hiter (k : ℕ) : ‖orbit u (k * (m + 1))‖ ≤ r := by
    induction k with
    | zero => simp [hr.le]
    | succ k ih =>
      rw [Nat.succ_mul, Nat.add_comm (k * (m + 1)), orbit, Function.iterate_add_apply]
      exact hmap _ ih
  rw [orbit_bound]
  intro j
  by_contra! hj
  obtain ⟨i, hi, hci⟩ : ∃ i : ℕ, 2 < ‖orbit u i‖ ∧ ‖u‖ ≤ ‖orbit u i‖ := by
    by_cases h : 2 < ‖u‖
    · exact ⟨1, by simpa [orbit_one], by simp [orbit_one]⟩
    · exact ⟨j, hj, by linarith⟩
  have hge (k : ℕ) : ‖orbit u i‖ ≤ ‖orbit u (i + k)‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, orbit_succ]
      have ht := norm_sub_norm_le (orbit u (i + k) ^ 2) (-u)
      rw [norm_neg, norm_pow, sub_neg_eq_add] at ht
      have hh := mul_nonneg (norm_nonneg (orbit u (i + k)))
        (show 0 ≤ ‖orbit u (i + k)‖ - 2 by linarith)
      nlinarith
  have hindex : i ≤ i * (m + 1) := by nlinarith
  have hbad := hge (i * (m + 1) - i)
  rw [Nat.add_sub_of_le hindex] at hbad
  linarith [hiter i]

noncomputable def shape (z : ℂ) : ℂ := Complex.exp z + Complex.exp (-z)

theorem shape_double (z : ℂ) : shape (2 * z) = shape z ^ 2 - 2 := by
  have hh : Complex.exp z * Complex.exp (-z) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  unfold shape
  rw [two_mul, neg_add, Complex.exp_add z z, Complex.exp_add (-z) (-z)]
  linear_combination -2 * hh

theorem exp_quad (z : ℂ) (h : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 / 3 := by
  have hh : ‖z‖ / ((↑(Nat.succ 3) : ℝ)) ≤ 1 / 2 := by norm_num; linarith
  have ht := Complex.exp_bound' (n := 3) hh
  norm_num [Finset.sum_range_succ] at ht
  convert ht using 1 <;> ring

theorem shape_near (z : ℂ) (h : ‖z‖ ≤ 1) : ‖shape z - 2‖ ≤ 2 * ‖z‖ ^ 2 := by
  have hp := Complex.norm_exp_sub_one_sub_id_le h
  have hm := Complex.norm_exp_sub_one_sub_id_le (x := -z) (by simpa)
  rw [norm_neg] at hm
  have hh := norm_add_le (Complex.exp z - 1 - z) (Complex.exp (-z) - 1 - (-z))
  rw [show (Complex.exp z - 1 - z) + (Complex.exp (-z) - 1 - (-z)) =
    shape z - 2 by unfold shape; ring] at hh
  linarith

theorem shape_quad (z : ℂ) (h : ‖z‖ ≤ 1) :
    ‖shape z - 2 - z ^ 2‖ ≤ ‖z‖ ^ 3 := by
  have hp := exp_quad z h
  have hm := exp_quad (-z) (by simpa)
  rw [norm_neg] at hm
  have hh := norm_add_le (Complex.exp z - (1 + z + z ^ 2 / 2))
    (Complex.exp (-z) - (1 + (-z) + (-z) ^ 2 / 2))
  rw [show Complex.exp z - (1 + z + z ^ 2 / 2) +
      (Complex.exp (-z) - (1 + (-z) + (-z) ^ 2 / 2)) =
    shape z - 2 - z ^ 2 by unfold shape; ring] at hh
  linarith [pow_nonneg (norm_nonneg z) 3]

noncomputable def radius (n : ℕ) : ℝ := (3 / 8) * ((1 / 2 : ℝ) ^ n) ^ 2

noncomputable def param (n : ℕ) (z : ℂ) : ℂ := -2 - (radius n : ℂ) * z ^ 2

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_zero : Filter.Tendsto radius Filter.atTop (nhds 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  change Filter.Tendsto (fun n => (3 / 8 : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2) _ _
  simpa using ((h.pow 2).const_mul (3 / 8 : ℝ))

theorem param_add (n k : ℕ) (z : ℂ) :
    param (n + k) z = param n (z * (1 / 2 : ℂ) ^ k) := by
  simp only [param, radius, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_one, pow_add]
  ring

set_option maxHeartbeats 800000 in
theorem scaling_estimate (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1 / 16) :
    ‖orbit (param n z) (n + 2) - shape z‖ ≤ 5 * (3 / 4 : ℝ) ^ n := by
  let t : ℂ := z * (1 / 2 : ℂ) ^ n
  let d : ℂ := -(3 / 8) * t ^ 2
  let a : ℂ := 2 - d / 3
  let c : ℂ := param n z
  have hcd : c = -2 + d := by
    change param n z = _
    rw [← Nat.zero_add n, param_add]
    simp only [param, radius, pow_zero, one_pow, mul_one, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    change -2 - (3 / 8) * (z * (1 / 2 : ℂ) ^ n) ^ 2 = -2 + d
    unfold d t
    ring
  have htn : ‖t‖ = ‖z‖ * (1 / 2 : ℝ) ^ n := by
    norm_num [t, norm_mul, norm_pow, norm_div]
  have hdn : ‖d‖ = (3 / 8 : ℝ) * ‖t‖ ^ 2 := by
    norm_num [d, norm_mul, norm_pow, norm_div]
  have hscale (k : ℕ) (hk : k ≤ n) : (2 : ℝ) ^ k * ‖t‖ ≤ ‖z‖ := by
    rw [htn, ← Nat.sub_add_cancel hk, pow_add]
    have hpow : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    calc
      2 ^ k * (‖z‖ * ((1 / 2) ^ (n - k) * (1 / 2) ^ k)) =
          ‖z‖ * ((1 / 2) ^ (n - k) * (2 ^ k * (1 / 2) ^ k)) := by ring
      _ ≤ ‖z‖ := by
        rw [hpow, mul_one]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have ht : ‖t‖ ≤ (1 / 16 : ℝ) := by simpa using (hscale 0 (Nat.zero_le n)).trans hz
  have hd : ‖d‖ ≤ 1 / 16 := by
    have hb := pow_le_pow_left₀ (norm_nonneg t) ht 2
    rw [hdn]
    norm_num at hb ⊢
    linarith
  let u (k : ℕ) := orbit c (k + 2) - a
  let v (k : ℕ) := shape ((2 : ℂ) ^ k * t) - 2
  have huv (k : ℕ) : u (k + 1) - v (k + 1) =
      (4 + u k + v k - 2 * d / 3) * (u k - v k) - 2 * d / 3 * v k + d ^ 2 / 9 := by
    have hu : u (k + 1) = 4 * u k + u k ^ 2 - 2 * d / 3 * u k + d ^ 2 / 9 := by
      unfold u
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, orbit_succ]
      simp only [hcd, a]
      ring
    have hv : v (k + 1) = 4 * v k + v k ^ 2 := by
      unfold v
      rw [pow_succ, show (2 : ℂ) ^ k * 2 * t = 2 * (2 ^ k * t) by ring, shape_double]
      ring
    rw [hu, hv]
    ring
  have hvb (k : ℕ) (hk : k ≤ n) : ‖v k‖ ≤ 2 * ((2 : ℝ) ^ k * ‖t‖) ^ 2 := by
    have he : ‖(2 : ℂ) ^ k * t‖ = (2 : ℝ) ^ k * ‖t‖ := by
      rw [norm_mul, norm_pow]; norm_num
    simpa only [v, he] using shape_near ((2 : ℂ) ^ k * t)
      (by rw [he]; linarith [(hscale k hk).trans hz])
  have herr (k : ℕ) (hk : k ≤ n) : ‖u k - v k‖ ≤ 4 * (6 : ℝ) ^ k * ‖t‖ ^ 3 := by
    induction k with
    | zero =>
      have he : u 0 - v 0 = d ^ 2 - (shape t - 2 - t ^ 2) := by
        simp only [u, v, Nat.zero_add, orbit_two, hcd, a, pow_zero, one_mul]
        dsimp [d]
        ring
      rw [he]
      have h := norm_sub_le (d ^ 2) (shape t - 2 - t ^ 2)
      rw [norm_pow, hdn] at h
      have hq := shape_quad t (by linarith)
      have ht4 : ‖t‖ ^ 4 ≤ ‖t‖ ^ 3 := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (by positivity) (by linarith)
      simp only [pow_zero, mul_one]
      nlinarith [pow_nonneg (norm_nonneg t) 3]
    | succ k ih =>
      have hk' : k ≤ n := by omega
      have hb := ih hk'
      have hg : (6 : ℝ) ^ k * ‖t‖ ^ 3 ≤ ‖z‖ ^ 3 := by
        have h6 : (6 : ℝ) ^ k ≤ (2 ^ k) ^ 3 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul]
          norm_num
          gcongr <;> norm_num
        calc
          _ ≤ (2 ^ k) ^ 3 * ‖t‖ ^ 3 := by gcongr
          _ = (2 ^ k * ‖t‖) ^ 3 := (mul_pow _ _ _).symm
          _ ≤ ‖z‖ ^ 3 := by gcongr; exact hscale k hk'
      have hv1 : ‖v k‖ ≤ 1 / 4 := by
        have htmp : ((2 : ℝ) ^ k * ‖t‖) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
          gcongr
          exact (hscale k hk').trans hz
        linarith [hvb k hk']
      have hu1 : ‖u k‖ ≤ 1 / 2 := by
        have htemp : ‖z‖ ^ 3 ≤ (1 / 16 : ℝ) ^ 3 := by gcongr
        linarith [norm_sub_norm_le (u k) (v k)]
      have hc1 : ‖4 + u k + v k - 2 * d / 3‖ ≤ 5 := by
        have h1 := norm_sub_le (4 + u k + v k) (2 * d / 3)
        have h2 := norm_add_le (4 + u k) (v k)
        have h3 := norm_add_le 4 (u k)
        norm_num [norm_mul, norm_div] at h1 h3
        linarith
      have hvp : ‖v k‖ ≤ 2 * (4 : ℝ) ^ k * ‖t‖ ^ 2 := by
        convert hvb k hk' using 1
        rw [mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]
        norm_num
        ring
      have h4 : (4 : ℝ) ^ k ≤ (6 : ℝ) ^ k := by gcongr <;> norm_num
      have h6 : (1 : ℝ) ≤ (6 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have ht4 : ‖t‖ ^ 4 ≤ ‖t‖ ^ 3 := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (by positivity) (by linarith)
      have hforce : (2 / 3 : ℝ) * ‖d‖ * ‖v k‖ + ‖d‖ ^ 2 / 9 ≤ (6 : ℝ) ^ k * ‖t‖ ^ 3 := by
        rw [hdn]
        calc
          _ ≤ (2 / 3 : ℝ) * ((3 / 8) * ‖t‖ ^ 2) *
                (2 * 4 ^ k * ‖t‖ ^ 2) + ((3 / 8) * ‖t‖ ^ 2) ^ 2 / 9 := by gcongr
          _ = ((1 / 2 : ℝ) * 4 ^ k + 1 / 64) * ‖t‖ ^ 4 := by ring
          _ ≤ 6 ^ k * ‖t‖ ^ 3 := by
            gcongr
            linarith
      rw [huv, show (6 : ℝ) ^ (k + 1) = 6 ^ k * 6 from pow_succ _ _]
      have h1 := norm_add_le ((4 + u k + v k - 2 * d / 3) * (u k - v k) -
        2 * d / 3 * v k) (d ^ 2 / 9)
      have h2 := norm_sub_le ((4 + u k + v k - 2 * d / 3) * (u k - v k))
        (2 * d / 3 * v k)
      norm_num [norm_mul, norm_div, norm_pow] at h1 h2
      have h3 := mul_le_mul hc1 hb (norm_nonneg _) (by norm_num)
      linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 6) k)
        (pow_nonneg (norm_nonneg t) 3)]
  have he := herr n le_rfl
  have hz' : (2 : ℂ) ^ n * t = z := by
    unfold t
    rw [mul_comm z, ← mul_assoc, ← mul_pow]
    norm_num
  have heq : orbit c (n + 2) - shape z = u n - v n - d / 3 := by
    simp only [u, v, hz', a]
    ring
  have hh := norm_sub_le (u n - v n) (d / 3)
  rw [norm_div, hdn, htn] at hh
  norm_num at hh
  have he' : (6 : ℝ) ^ n * ‖t‖ ^ 3 = (3 / 4 : ℝ) ^ n * ‖z‖ ^ 3 := by
    rw [htn, mul_pow, mul_comm (‖z‖ ^ 3), ← mul_assoc, ← pow_mul,
      Nat.mul_comm n 3, pow_mul, ← mul_pow]
    norm_num
  rw [mul_assoc, he'] at he
  rw [show param n z = c by rfl, heq]
  calc
    _ ≤ 4 * (3 / 4 : ℝ) ^ n * ‖z‖ ^ 3 +
        (3 / 8 : ℝ) * (‖z‖ * (1 / 2) ^ n) ^ 2 / 3 := hh.trans (by linarith)
    _ ≤ 5 * (3 / 4 : ℝ) ^ n := by
      have hz1 : ‖z‖ ≤ 1 := by linarith
      have hz3 : ‖z‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1
      have hza : (‖z‖ * (1 / 2 : ℝ) ^ n) ^ 2 ≤ (3 / 4 : ℝ) ^ n := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
        norm_num
        exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hz1)).trans
          (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
      have := mul_le_mul_of_nonneg_left hz3 (show 0 ≤ 4 * (3 / 4 : ℝ) ^ n by positivity)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) n]

open Filter Topology

theorem continuous_shape : Continuous shape :=
  Complex.continuous_exp.add (Complex.continuous_exp.comp continuous_neg)

theorem param_limit {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {u : ℕ → ℂ} {a : ℂ} (hu : Tendsto u atTop (nhds a)) :
    Tendsto (fun n => param (m n) (u n)) atTop (nhds (-2 : ℂ)) := by
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp (radius_zero.comp hm)
  simpa [param, Function.comp_def] using
    (tendsto_const_nhds (x := (-2 : ℂ))).sub (hr.mul (hu.pow 2))

theorem scaling_small {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {u : ℕ → ℂ} {a : ℂ} (hu : Tendsto u atTop (nhds a)) (ha : ‖a‖ < 1 / 16) :
    Tendsto (fun n => orbit (param (m n) (u n)) (m n + 2)) atTop (nhds (shape a)) := by
  have hsmall : ∀ᶠ n in atTop, ‖u n‖ < 1 / 16 :=
    hu.norm.eventually (gt_mem_nhds ha)
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).comp hm
  have he' : Tendsto (fun n => 5 * (3 / 4 : ℝ) ^ m n) atTop (nhds 0) := by
    simpa [Function.comp_def] using he.const_mul 5
  let d (n : ℕ) := orbit (param (m n) (u n)) (m n + 2) - shape (u n)
  have hd : Tendsto (fun n => ‖d n‖) atTop (nhds 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hsmall.mono fun n h => scaling_estimate (m n) (u n) h.le) he'
  have hd' : Tendsto d atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hd ⊢
    intro ε hε
    simpa [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hd ε hε
  have hshape := continuous_shape.continuousAt.tendsto.comp hu
  simpa [d, Function.comp_def] using hd'.add hshape

theorem scaling_forward {m : ℕ → ℕ} {p : ℕ → ℂ} {z : ℂ}
    (hp : Tendsto p atTop (nhds (-2 : ℂ)))
    (h : Tendsto (fun n => orbit (p n) (m n + 2)) atTop (nhds (shape z)))
    (k : ℕ) :
    Tendsto (fun n => orbit (p n) (m n + 2 + k)) atTop (nhds (shape ((2 : ℂ) ^ k * z))) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ, show (2 : ℂ) ^ k * 2 * z = 2 * (2 ^ k * z) by ring, shape_double]
    simpa only [Nat.add_succ, orbit_succ, sub_eq_add_neg] using (ih.pow 2).add hp

theorem scaling_limit {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {u : ℕ → ℂ} {z : ℂ} (hu : Tendsto u atTop (nhds z)) (j : ℕ) :
    Tendsto (fun n => orbit (param (m n) (u n)) (m n + 2 + j)) atTop
      (nhds (shape ((2 : ℂ) ^ j * z))) := by
  have h0 : Tendsto (fun n => (1 / 2 : ℝ) ^ n * ‖z‖) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖z‖
  obtain ⟨k, hk⟩ := eventually_atTop.mp (h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)))
  have hz : ‖z * (1 / 2 : ℂ) ^ k‖ < 1 / 16 := by
    have hh := hk k le_rfl
    norm_num [norm_mul, norm_pow, norm_div]
    simpa [mul_comm] using hh
  have hm' : Tendsto (fun n => m n - k) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact (tendsto_atTop.1 hm (b + k)).mono fun n hn => by omega
  have hp := param_limit hm hu
  have hsmall := scaling_small hm' (hu.mul_const ((1 / 2 : ℂ) ^ k)) hz
  have heq : ∀ᶠ n in atTop, k ≤ m n := tendsto_atTop.1 hm k
  have hsmall' : Tendsto (fun n => orbit (param (m n) (u n)) (m n - k + 2))
      atTop (nhds (shape (z * (1 / 2 : ℂ) ^ k))) :=
    hsmall.congr' (heq.mono fun n hn => by
      change orbit (param (m n - k) (u n * (1 / 2 : ℂ) ^ k)) (m n - k + 2) = _
      rw [← param_add, Nat.sub_add_cancel hn])
  have hbase := scaling_forward hp hsmall' k
  have hcancel : (2 : ℂ) ^ k * (z * (1 / 2 : ℂ) ^ k) = z := by
    rw [mul_comm z, ← mul_assoc, ← mul_pow]
    norm_num
  rw [hcancel] at hbase
  have hb : Tendsto (fun n => orbit (param (m n) (u n)) (m n + 2)) atTop
      (nhds (shape z)) :=
    hbase.congr' (heq.mono fun n hn => by
      change orbit (param (m n) (u n)) (m n - k + 2 + k) = _
      rw [show m n - k + 2 + k = m n + 2 by omega])
  exact scaling_forward hp hb j

theorem shape_bounded_imaginary {w : ℂ}
    (h : ∀ j : ℕ, ‖shape ((2 : ℂ) ^ j * w)‖ ≤ 2) : w.re = 0 := by
  have hshape (z : ℂ) (hz : 2 < z.re) : 2 < ‖shape z‖ := by
    have hh := norm_sub_norm_le (Complex.exp z) (-Complex.exp (-z))
    rw [norm_neg, Complex.norm_exp, Complex.norm_exp, Complex.neg_re, sub_neg_eq_add] at hh
    have hlo := Real.add_one_le_exp z.re
    have hhi : Real.exp (-z.re) ≤ 1 := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      linarith
    unfold shape
    linarith
  by_contra hw
  have hpow (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      have h := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n)
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / |w.re|)
  have hp : 0 < |w.re| := abs_pos.mpr hw
  have hnp := (div_lt_iff₀ hp).mp hn
  have hab : 2 < (2 : ℝ) ^ n * |w.re| := hnp.trans_le (mul_le_mul_of_nonneg_right (hpow n) hp.le)
  let v : ℂ := (2 : ℂ) ^ n * w
  have hv : v.re = (2 : ℝ) ^ n * w.re := by
    change ((((2 : ℝ) : ℂ) ^ n) * w).re = _
    rw [← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  by_cases hw' : 0 ≤ w.re
  · rw [abs_of_nonneg hw', ← hv] at hab
    exact (hshape v hab).not_ge (h n)
  · rw [abs_of_neg (lt_of_not_ge hw')] at hab
    have hneg : 2 < (-v).re := by rw [Complex.neg_re, hv]; linarith
    have hsym : shape (-v) = shape v := by simp [shape, add_comm]
    exact (hshape (-v) hneg).not_ge (hsym ▸ h n)

noncomputable def normalized (n : ℕ) (c : ℂ) : ℂ := (c + 2) / (radius n : ℂ)

theorem normalized_norm (n : ℕ) (c : ℂ) :
    ‖normalized n c‖ = dist c (-2) / radius n := by
  rw [normalized, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (radius_pos n), dist_eq_norm,
    sub_neg_eq_add]

theorem normalized_dist (n : ℕ) (c d : ℂ) :
    dist (normalized n c) (normalized n d) = dist c d / radius n := by
  simp only [dist_eq_norm, normalized, ← sub_div, add_sub_add_right_eq_sub,
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (radius_pos n)]

theorem normalized_param (n : ℕ) (z : ℂ) : normalized n (param n z) = -(z ^ 2) := by
  have hn : (radius n : ℂ) ≠ 0 := by exact_mod_cast (radius_pos n).ne'
  unfold normalized param
  apply (div_eq_iff hn).2
  ring

theorem from_normalized (n : ℕ) (c : ℂ) :
    c = -2 + (radius n : ℂ) * normalized n c := by
  have hn : (radius n : ℂ) ≠ 0 := by exact_mod_cast (radius_pos n).ne'
  unfold normalized
  field_simp
  ring

theorem normalized_limit {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {c : ℕ → ℂ} (hc : ∀ n, c n ∈ mandelbrotSet)
    {a : ℂ} (ha : Tendsto (fun n => normalized (m n) (c n)) atTop (nhds a))
    (hball : ∀ n, ‖normalized (m n) (c n)‖ ≤ 1) :
    a.im = 0 ∧ 0 ≤ a.re ∧ a.re ≤ 1 := by
  choose w hw using fun n =>
    IsAlgClosed.exists_pow_nat_eq (-(normalized (m n) (c n))) (n := 2) (by decide)
  have hwball (n : ℕ) : w n ∈ Metric.closedBall (0 : ℂ) 1 := by
    have hh := congrArg (fun z : ℂ => ‖z‖) (hw n)
    rw [norm_pow, norm_neg] at hh
    have h := hball n
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg (w n)]
  obtain ⟨v, _, f, hmono, hf⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hwball
  have hp (n : ℕ) : param (m n) (w n) = c n := by
    rw [param, hw, mul_neg, sub_neg_eq_add]
    exact (from_normalized (m n) (c n)).symm
  have hb (j : ℕ) : ‖shape ((2 : ℂ) ^ j * v)‖ ≤ 2 := by
    have hl := (scaling_limit (hm.comp hmono.tendsto_atTop) hf j).norm
    apply le_of_tendsto hl
    exact Eventually.of_forall fun n => by
      change ‖orbit (param (m (f n)) (w (f n))) _‖ ≤ 2
      rw [hp]
      exact (orbit_bound _).mp (hc _) _
  have hvr := shape_bounded_imaginary hb
  have hv : a = -(v ^ 2) := by
    apply tendsto_nhds_unique (ha.comp hmono.tendsto_atTop)
    apply (hf.pow 2).neg.congr'
    exact Eventually.of_forall fun n => by simp [Function.comp_def, hw]
  have hnorm : ‖a‖ ≤ 1 := le_of_tendsto ha.norm (Eventually.of_forall hball)
  have har := Complex.abs_re_le_norm a
  constructor
  · rw [hv, pow_two]
    simp [Complex.mul_im, hvr]
  constructor
  · rw [hv, pow_two]
    simp [Complex.mul_re, hvr, mul_self_nonneg]
  · linarith [le_abs_self a.re]

theorem normalized_in_ball (n : ℕ) {c : ℂ} (hc : c ∈ Metric.ball (-2 : ℂ) (radius n)) :
    ‖normalized n c‖ ≤ 1 := by
  rw [normalized_norm, div_le_iff₀ (radius_pos n), one_mul]
  exact (Metric.mem_ball.mp hc).le

theorem flattening (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c ∈ mandelbrotSet ∩ Metric.ball (-2 : ℂ) (radius n),
      |(normalized n c).im| < ε := by
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose m hm c hc hbad using h
  have hm' : Tendsto m atTop atTop :=
    tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k, fun n hn => hn.trans (hm n)⟩
  let v (n : ℕ) := normalized (m n) (c n)
  have hv (n : ℕ) : v n ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact normalized_in_ball _ (hc n).2
  obtain ⟨a, _, f, hf, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hv
  obtain ⟨ha, _, _⟩ := normalized_limit (hm'.comp hf.tendsto_atTop)
    (fun n => (hc (f n)).1) hlim (fun n => normalized_in_ball _ (hc (f n)).2)
  have hi := (Complex.continuous_im.continuousAt.tendsto.comp hlim).abs
  have hle : ε ≤ |a.im| := ge_of_tendsto hi (Eventually.of_forall fun n => hbad (f n))
  simp [ha] at hle
  linarith

theorem orbit_real (x : ℝ) (n : ℕ) : (orbit (x : ℂ) n).im = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [orbit_succ, pow_two, Complex.add_im, Complex.mul_im, ih]

theorem param_real (n : ℕ) (u : ℝ) :
    param n ((u : ℂ) * Complex.I) = ((-2 + radius n * u ^ 2 : ℝ) : ℂ) := by
  push_cast
  unfold param
  rw [mul_pow, Complex.I_sq]
  ring

theorem normalized_real (n : ℕ) (u : ℝ) :
    normalized n (param n ((u : ℂ) * Complex.I)) = ((u ^ 2 : ℝ) : ℂ) := by
  rw [normalized_param, mul_pow, Complex.I_sq, mul_neg_one, neg_neg, Complex.ofReal_pow]

theorem shape_real (k : ℕ) (u : ℝ) :
    shape ((2 : ℂ) ^ k * ((u : ℂ) * Complex.I)) =
      ((2 * Real.cos ((2 : ℝ) ^ k * u) : ℝ) : ℂ) := by
  have he : (2 : ℂ) ^ k * ((u : ℂ) * Complex.I) =
      ((((2 : ℝ) ^ k * u : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [he, shape, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

theorem cosine_sign_change {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ k : ℕ, ∃ A B : ℝ, a < A ∧ A < B ∧ B < b ∧
      Real.cos ((2 : ℝ) ^ k * A) = 1 ∧ Real.cos ((2 : ℝ) ^ k * B) = -1 := by
  have hs : Tendsto (fun k => (2 * Real.pi) * (1 / 2 : ℝ) ^ k)
      atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
        (2 * Real.pi)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hs.eventually
    (gt_mem_nhds (show 0 < (b - a) / 2 by linarith)))
  let s : ℝ := (2 * Real.pi) * (1 / 2 : ℝ) ^ k
  have hsp : 0 < s := by unfold s; positivity
  have hsl : s < (b - a) / 2 := hk k le_rfl
  let i : ℕ := ⌊a / s⌋₊ + 1
  have hi : a / s < (i : ℝ) := by
    dsimp [i]
    push_cast
    exact Nat.lt_floor_add_one _
  have hi' : (i : ℝ) ≤ a / s + 1 := by
    dsimp [i]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ a / s by positivity)]
  let A : ℝ := (i : ℝ) * s
  let B : ℝ := A + s / 2
  have hA : a < A := (div_lt_iff₀ hsp).mp hi
  have hA' : A ≤ a + s := by
    dsimp [A]
    have h := mul_le_mul_of_nonneg_right hi' hsp.le
    rw [add_mul, div_mul_cancel₀ _ hsp.ne', one_mul] at h
    exact h
  have hB : A < B := by dsimp [B]; linarith
  have hB' : B < b := by dsimp [B]; linarith
  have hs' : (2 : ℝ) ^ k * s = 2 * Real.pi := by
    unfold s
    rw [mul_left_comm, ← mul_pow]
    norm_num
  have hAeq : (2 : ℝ) ^ k * A = (i : ℝ) * (2 * Real.pi) := by
    dsimp only [A]
    rw [mul_left_comm, hs']
  have hBeq : (2 : ℝ) ^ k * B = (i : ℝ) * (2 * Real.pi) + Real.pi := by
    dsimp only [B]
    rw [mul_add, hAeq, show (2 : ℝ) ^ k * (s / 2) = (2 ^ k * s) / 2 by ring, hs']
    ring
  refine ⟨k, A, B, hA, hB, hB', ?_, ?_⟩
  · rw [hAeq, Real.cos_nat_mul_two_pi]
  · rw [hBeq, Real.cos_add_pi, Real.cos_nat_mul_two_pi]

theorem approx_centers (t ε : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ c ∈ interior mandelbrotSet,
      c ∈ Metric.ball (-2 : ℂ) (radius n) ∧ dist (normalized n c) (t : ℂ) < ε := by
  let r : ℝ := min ε 1 / 8
  let u := Real.sqrt t
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have husq : u ^ 2 = t := Real.sq_sqrt ht
  have hu1 : u ≤ 1 := by nlinarith
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hrε : r ≤ ε / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  let a := (1 - 2 * r) * u + r / 2
  let b := a + r
  have ha : 0 < a := by
    dsimp [a]
    have := mul_nonneg (show 0 ≤ 1 - 2 * r by linarith) hu0
    linarith
  have hab : a < b := by dsimp [b]; linarith
  have hb : b < 1 := by
    dsimp [b, a]
    have := mul_le_of_le_one_right (show 0 ≤ 1 - 2 * r by linarith) hu1
    linarith
  have hclose (x : ℝ) (hx : x ∈ Set.Icc a b) : |x ^ 2 - t| < ε := by
    have hu : 0 ≤ r * u := mul_nonneg hr0.le hu0
    have hu' : r * u ≤ r := mul_le_of_le_one_right hr0.le hu1
    have hx0 : 0 < x := ha.trans_le hx.1
    have hx1 : x < 1 := hx.2.trans_lt hb
    have hax : a ≤ x := hx.1
    have hbx : x ≤ b := hx.2
    have hdiff : |x - u| ≤ 3 * r / 2 := by
      apply abs_le.mpr
      dsimp [a, b] at hax hbx
      constructor <;> linarith
    have hsum : |x + u| ≤ 2 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [← husq, sq_sub_sq, abs_mul]
    have hh := mul_le_mul hdiff hsum (abs_nonneg _) (by positivity : 0 ≤ 3 * r / 2)
    linarith
  obtain ⟨k, A, B, hA, hAB, hB, hcosA, hcosB⟩ := cosine_sign_change ha hab
  have hxlim (x : ℝ) :
      Tendsto (fun n => (orbit (param n ((x : ℂ) * Complex.I)) (n + 2 + k)).re)
        atTop (nhds (2 * Real.cos ((2 : ℝ) ^ k * x))) := by
    have h := scaling_limit tendsto_id (u := fun _ => (x : ℂ) * Complex.I)
      tendsto_const_nhds k
    rw [shape_real] at h
    exact Complex.continuous_re.continuousAt.tendsto.comp h
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (orbit (param n ((A : ℂ) * Complex.I))
      (n + 2 + k)).re := by
    apply (hxlim A).eventually
    rw [hcosA]
    exact lt_mem_nhds (by norm_num)
  have hneg : ∀ᶠ n : ℕ in atTop, (orbit (param n ((B : ℂ) * Complex.I))
      (n + 2 + k)).re < 0 := by
    have h : ∀ᶠ x in nhds (2 * Real.cos ((2 : ℝ) ^ k * B)), x < 0 := by
      rw [hcosB]
      exact gt_mem_nhds (by norm_num)
    exact (hxlim B).eventually h
  filter_upwards [hpos, hneg] with n hnA hnB
  let f (x : ℝ) := (orbit (param n ((x : ℂ) * Complex.I)) (n + 2 + k)).re
  have hf : Continuous f := by
    unfold f
    apply Complex.continuous_re.comp ((continuous_orbit _).comp _)
    unfold param
    fun_prop
  obtain ⟨x, ⟨hxA, hxB⟩, hx⟩ := intermediate_value_Icc' hAB.le hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f B) (f A) from ⟨hnB.le, hnA.le⟩)
  let c := param n ((x : ℂ) * Complex.I)
  have hcx : orbit c (n + 2 + k) = 0 := by
    apply Complex.ext
    · exact hx
    · dsimp [c]
      rw [param_real]
      exact orbit_real _ _
  have hx' : x ∈ Set.Icc a b := ⟨hA.le.trans hxA, hxB.trans hB.le⟩
  have hnx : normalized n c = ((x ^ 2 : ℝ) : ℂ) := normalized_real _ _
  refine ⟨c, interior_of_orbit_eq_zero (by omega) hcx, ?_, ?_⟩
  · rw [Metric.mem_ball, ← div_lt_one (radius_pos n), ← normalized_norm, hnx,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hx0 : 0 < x := ha.trans_le hx'.1
    have hx1 : x < 1 := hx'.2.trans_lt hb
    nlinarith
  · rw [hnx, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
    exact hclose _ hx'

theorem interior_pullback {F : Set ℂ} {U V : Set ℂ} (s : ℂ ≃ᵈ ℂ)
    (hs : s '' (F ∩ U) = F ∩ V) {x : ℂ}
    (hi : s x ∈ interior F) (hv : V ∈ nhds (s x)) : x ∈ interior F := by
  have ht := Filter.inter_mem (mem_interior_iff_mem_nhds.mp hi) hv
  obtain ⟨e, he, h⟩ := Metric.mem_nhds_iff.mp ht
  let q : ℝ := Dilation.ratio s
  have hq : 0 < q := NNReal.coe_pos.mpr (Dilation.ratio_pos s)
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨e / q, div_pos he hq, ?_⟩
  intro u hu
  have hus : s u ∈ F ∩ V := h (by
    rw [Metric.mem_ball, Dilation.dist_eq]
    change q * dist u x < e
    rw [mul_comm]
    exact (lt_div_iff₀ hq).mp hu)
  rw [← hs] at hus
  obtain ⟨a, ha, heq⟩ := hus
  have heq' := s.injective heq
  subst a
  exact ha.1

theorem thin_triangle (a b c : ℂ) (e : ℝ)
    (ha : |a.im| < e) (hb : |b.im| < e) (hc : |c.im| < e) :
    dist a b + dist b c - dist a c < 4 * e ∨
      dist b a + dist a c - dist b c < 4 * e ∨
      dist a c + dist c b - dist a b < 4 * e := by
  have hdist (x y : ℂ) (hx : |x.im| < e) (hy : |y.im| < e) :
      dist x.re y.re ≤ dist x y ∧ dist x y < dist x.re y.re + 2 * e := by
    have h := Complex.norm_le_abs_re_add_abs_im (x - y)
    have h' := Complex.abs_re_le_norm (x - y)
    have h'' := norm_sub_le x.im y.im
    simp only [Real.norm_eq_abs] at h''
    rw [Complex.sub_re, Complex.sub_im] at h
    rw [Complex.sub_re] at h'
    rw [dist_eq_norm x y, Real.dist_eq]
    exact ⟨h', by linarith⟩
  obtain ⟨habl, habu⟩ := hdist a b ha hb
  obtain ⟨hbal, hbau⟩ := hdist b a hb ha
  obtain ⟨hbcl, hbcu⟩ := hdist b c hb hc
  obtain ⟨hacl, hacu⟩ := hdist a c ha hc
  obtain ⟨hcbl, hcbu⟩ := hdist c b hc hb
  rcases le_total a.re b.re with h1 | h1 <;>
    rcases le_total b.re c.re with h2 | h2 <;>
    rcases le_total a.re c.re with h3 | h3 <;>
    simp only [Real.dist_eq] at habl habu hbal hbau hbcl hbcu hacl hacu hcbl hcbu
  all_goals
    simp only [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr h1),
      abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonpos (sub_nonpos.mpr h2),
      abs_of_nonneg (sub_nonneg.mpr h3), abs_of_nonpos (sub_nonpos.mpr h3)] at habl habu hbal hbau hbcl hbcu hacl hacu hcbl hcbu
    first | (left; linarith) | (right; left; linarith) | (right; right; linarith)

theorem open_has_strict_triangle {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U) :
    ∃ b ∈ U, ∃ c ∈ U,
      0 < dist a b + dist b c - dist a c ∧
      0 < dist b a + dist a c - dist b c ∧
      0 < dist a c + dist c b - dist a b := by
  obtain ⟨e, he, hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
  let t : ℝ := e / 2
  have ht : 0 < t := by dsimp [t]; positivity
  let b := a + (t : ℂ)
  let c := a + (t : ℂ) * Complex.I
  have hba : dist b a = t := by
    dsimp only [b]
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hca : dist c a = t := by
    dsimp only [c]
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hbc : dist b c = t * Real.sqrt 2 := by
    dsimp only [b, c]
    rw [dist_eq_norm]
    rw [show a + (t : ℂ) - (a + (t : ℂ) * Complex.I) = (t : ℂ) * (1 - Complex.I) by ring]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_def]
    norm_num [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  have hroot0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hroot2 : Real.sqrt 2 < 2 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  have hab : dist a b = t := (dist_comm _ _).trans hba
  have hac : dist a c = t := (dist_comm _ _).trans hca
  have hcb : dist c b = t * Real.sqrt 2 := (dist_comm _ _).trans hbc
  refine ⟨b, hBall (by rw [Metric.mem_ball, hba]; dsimp [t]; linarith),
    c, hBall (by rw [Metric.mem_ball, hca]; dsimp [t]; linarith), ?_, ?_, ?_⟩
  · rw [hab, hbc, hac]
    linarith [mul_pos ht hroot0]
  · rw [hba, hac, hbc]
    have := mul_lt_mul_of_pos_left hroot2 ht
    linarith
  · rw [hac, hcb, hab]
    linarith [mul_pos ht hroot0]

end OMA.Mandelbrot315078

open OMA.S_mo_315078 OMA.Mandelbrot315078 Filter Topology

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315078.main) := by
  intro hw
  obtain ⟨δ, hδ, hPatch⟩ := hw (-2) neg_two_mem
  obtain ⟨N, hN⟩ := eventually_atTop.mp (radius_zero.eventually (gt_mem_nhds hδ))
  let m (n : ℕ) := N + n
  have hm : Tendsto m atTop atTop := by
    apply StrictMono.tendsto_atTop
    intro a b hab
    dsimp [m]
    omega
  choose y hy R hR s hs using fun n =>
    hPatch (radius (m n)) ⟨radius_pos _, (hN _ (by dsimp [m]; omega)).le⟩
  let g (n : ℕ) (u : ℂ) := normalized (m n) (s n u)
  let q (n : ℕ) : ℝ := (Dilation.ratio (s n) : ℝ) / radius (m n)
  have hdist (n : ℕ) (a b : ℂ) : dist (g n a) (g n b) = q n * dist a b := by
    dsimp only [g]
    rw [normalized_dist, Dilation.dist_eq]
    unfold q
    ring
  have hsource (n : ℕ) (u : ℂ) (hu : u ∈ mandelbrotSet ∩ Metric.ball (y n) (R n)) :
      s n u ∈ mandelbrotSet ∩ Metric.ball (-2 : ℂ) (radius (m n)) := by
    rw [← hs n]
    exact ⟨u, hu, rfl⟩
  have hySource (n : ℕ) : y n ∈ mandelbrotSet ∩ Metric.ball (y n) (R n) :=
    ⟨hy n, Metric.mem_ball_self (hδ.trans_le (hR n))⟩
  have hg (n : ℕ) : g n (y n) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact normalized_in_ball _ (hsource n _ (hySource n)).2
  have hbound (a b : ℂ) (ha : a ∈ mandelbrotSet) (hb : b ∈ mandelbrotSet) :
      dist a b ≤ 4 := by
    have h1 := (orbit_bound a).mp ha 1
    have h2 := (orbit_bound b).mp hb 1
    rw [orbit_one] at h1 h2
    rw [dist_eq_norm]
    linarith [norm_sub_le a b]
  have hq : ∀ᶠ n in atTop, (1 / 16 : ℝ) ≤ q n := by
    filter_upwards [hm.eventually (approx_centers (1 / 2) (1 / 4) (by norm_num)
      (by norm_num) (by norm_num))] with n hn
    obtain ⟨c, hc, hcb, hclose⟩ := hn
    have hc' : c ∈ (s n) '' (mandelbrotSet ∩ Metric.ball (y n) (R n)) := by
      rw [hs n]
      exact ⟨interior_subset hc, hcb⟩
    have h0 : (-2 : ℂ) ∈ (s n) '' (mandelbrotSet ∩ Metric.ball (y n) (R n)) := by
      rw [hs n]
      exact ⟨neg_two_mem, Metric.mem_ball_self (radius_pos _)⟩
    obtain ⟨a, ha, hsa⟩ := h0
    obtain ⟨b, hb, hsb⟩ := hc'
    have hdist' := hdist n b a
    dsimp [g] at hdist'
    rw [hsa, hsb, show normalized (m n) (-2) = 0 by simp [normalized],
      dist_zero_right] at hdist'
    have hq0 : 0 ≤ q n :=
      div_nonneg (NNReal.coe_nonneg _) (radius_pos _).le
    have h4 := mul_le_mul_of_nonneg_left (hbound b a hb.1 ha.1) hq0
    have htri := dist_triangle (1 / 2 : ℂ) (normalized (m n) c) 0
    rw [dist_zero_right, dist_comm (1 / 2 : ℂ), dist_zero_right] at htri
    norm_num [norm_div] at htri
    rw [show (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) by norm_num] at hclose
    linarith
  have hcomp : IsCompact (mandelbrotSet ×ˢ Metric.closedBall (0 : ℂ) 1) :=
    compact_mandelbrot.prod (isCompact_closedBall _ _)
  let pair (n : ℕ) := (y n, g n (y n))
  obtain ⟨p, hp, f, hf, hlim⟩ :=
    hcomp.tendsto_subseq (x := pair) (fun n => ⟨hy n, hg n⟩)
  have hY : Tendsto (fun n => y (f n)) atTop (nhds p.1) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hG : Tendsto (fun n => g (f n) (y (f n))) atTop (nhds p.2) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  have hf' := hf.tendsto_atTop
  have hmf := hm.comp hf'
  obtain ⟨hi, hRe, hRe'⟩ := normalized_limit hmf
    (fun n => (hsource (f n) _ (hySource (f n))).1) hG (fun n =>
      normalized_in_ball _ (hsource (f n) _ (hySource (f n))).2)
  have hp2 : (p.2.re : ℂ) = p.2 := Complex.ext (by simp) (by simp [hi])
  have hinter : ∃ a ∈ interior mandelbrotSet, a ∈ Metric.ball p.1 (δ / 2) := by
    have he : 0 < δ / 256 := by positivity
    have hcloseG : ∀ᶠ n in atTop, dist (g (f n) (y (f n))) p.2 < δ / 256 :=
      hG.eventually (Metric.ball_mem_nhds _ he)
    have hcloseY : ∀ᶠ n in atTop, dist (y (f n)) p.1 < δ / 4 :=
      hY.eventually (Metric.ball_mem_nhds _ (by positivity))
    have ev := (hmf.eventually (approx_centers _ _ hRe hRe' he)).and
      ((hf'.eventually hq).and (hcloseG.and hcloseY))
    obtain ⟨n, ⟨c, hc, hcb, hcd⟩, hqn, hGn, hYn⟩ := ev.exists
    have hcs : c ∈ (s (f n)) '' (mandelbrotSet ∩ Metric.ball (y (f n)) (R (f n))) := by
      rw [hs (f n)]
      exact ⟨interior_subset hc, hcb⟩
    obtain ⟨a, ha, hsa⟩ := hcs
    have hia : a ∈ interior mandelbrotSet := interior_pullback _ (hs (f n))
      (hsa.symm ▸ hc) (Metric.isOpen_ball.mem_nhds (hsa.symm ▸ hcb))
    have htri := dist_triangle (g (f n) a) p.2 (g (f n) (y (f n)))
    rw [hdist, dist_comm p.2] at htri
    have hca : dist (g (f n) a) p.2 < δ / 256 := by
      simpa only [g, hsa, hp2, Function.comp_def] using hcd
    have hh := mul_le_mul_of_nonneg_right hqn (dist_nonneg (x := a) (y := y (f n)))
    have hay : dist a (y (f n)) < δ / 4 := by linarith
    refine ⟨a, hia, ?_⟩
    rw [Metric.mem_ball]
    linarith [dist_triangle a (y (f n)) p.1]
  obtain ⟨a, ha, haB⟩ := hinter
  obtain ⟨b, hb, c, hc, h1, h2, h3⟩ := open_has_strict_triangle
    (isOpen_interior.inter Metric.isOpen_ball) (show a ∈ interior mandelbrotSet ∩
      Metric.ball p.1 (δ / 2) from ⟨ha, haB⟩)
  let L : ℝ := min (min (dist a b + dist b c - dist a c)
    (dist b a + dist a c - dist b c)) (dist a c + dist c b - dist a b)
  have hL : 0 < L := lt_min (lt_min h1 h2) h3
  have hL1 : L ≤ dist a b + dist b c - dist a c :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hL2 : L ≤ dist b a + dist a c - dist b c :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hL3 : L ≤ dist a c + dist c b - dist a b := min_le_right _ _
  have hevY : ∀ᶠ n in atTop, dist (y (f n)) p.1 < δ / 2 :=
    hY.eventually (Metric.ball_mem_nhds _ (by positivity))
  have ev := (hmf.eventually (flattening (L / 128) (by positivity : 0 < L / 128))).and
    ((hf'.eventually hq).and hevY)
  obtain ⟨n, hflat, hqn, hyn⟩ := ev.exists
  have hsmall (u : ℂ) (hu : u ∈ interior mandelbrotSet) (huB : u ∈ Metric.ball p.1 (δ / 2)) :
      |(g (f n) u).im| < L / 128 := by
    apply hflat
    apply hsource
    refine ⟨interior_subset hu, ?_⟩
    rw [Metric.mem_ball]
    have htri := dist_triangle u p.1 (y (f n))
    rw [dist_comm p.1] at htri
    have hh : dist u p.1 < δ / 2 := huB
    linarith [hR (f n)]
  have hsml := thin_triangle _ _ _ _ (hsmall a ha haB) (hsmall b hb.1 hb.2)
    (hsmall c hc.1 hc.2)
  have hqpos : 0 ≤ q (f n) := by linarith
  simp only [hdist, ← mul_add, ← mul_sub] at hsml
  have hlow := mul_le_mul_of_nonneg_right hqn hL.le
  rcases hsml with h | h | h
  · linarith [mul_le_mul_of_nonneg_left hL1 hqpos]
  · linarith [mul_le_mul_of_nonneg_left hL2 hqpos]
  · linarith [mul_le_mul_of_nonneg_left hL3 hqpos]
