import OMAStatements.S_arxiv_2004_06937

namespace OMA.ArXiv200406937
open Set Filter MeasureTheory Complex
open OMA.S_arxiv_2004_06937
open scoped Topology ComplexConjugate

lemma cos_lt_one_of_mem_period {t : ℝ} (ht : 0 < t) (hπ : t < 2 * Real.pi) :
    Real.cos t < 1 := by
  have hs : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    conv_lhs => rw [show t = t / 2 + t / 2 by ring, Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  rw [hc]
  nlinarith [sq_pos_of_pos hs]

lemma classical_incomplete : ¬ ClassicalComplete := by
  intro h
  let p : Path :=
    { x := fun t => t
      y := fun _ => 0
      z := fun t => -Real.sin t / (1 - Real.cos t)
      ξ := fun t => 1 / (1 - Real.cos t)
      η := fun _ => 0
      ζ := fun _ => -1 }
  have h01 : (0 : ℝ) < 1 := by norm_num
  have hp : Integrates p (Ioo 0 1) := by
    intro t ht
    have htπ : t < 2 * Real.pi := by
      have := Real.pi_gt_three
      exact ht.2.trans (by linarith)
    have hden : 1 - Real.cos t ≠ 0 :=
      ne_of_gt (sub_pos.mpr (cos_lt_one_of_mem_period ht.1 htπ))
    have hD : HasDerivAt (fun s : ℝ => 1 - Real.cos s) (Real.sin t) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)
      change HasDerivAt (fun s : ℝ => 1 - Real.cos s) (0 - -Real.sin t) t at h
      simpa using h
    refine ⟨?_, hasDerivAt_const t 0, ?_, ?_, ?_, hasDerivAt_const t (-1)⟩
    · have hval : 2 * coefficient t 0 * (1 / (1 - Real.cos t)) + (-1) = 1 := by
        rw [coefficient, Real.cos_zero, show 2 - Real.cos t - 1 = 1 - Real.cos t by ring]
        field_simp
        <;> ring
      change HasDerivAt id (2 * coefficient t 0 * (1 / (1 - Real.cos t)) + (-1)) t
      rw [hval]
      exact hasDerivAt_id t
    · change HasDerivAt (fun s : ℝ => -Real.sin s / (1 - Real.cos s)) (1 / (1 - Real.cos t)) t
      convert (Real.hasDerivAt_sin t).neg.div hD hden using 1 <;>
        first | rfl | (field_simp [hden] <;> simp only [Pi.neg_apply] <;>
          nlinarith [Real.sin_sq_add_cos_sq t])
    · change HasDerivAt (fun s : ℝ => 1 / (1 - Real.cos s))
        (-Real.sin t * (1 / (1 - Real.cos t)) ^ 2) t
      convert (hasDerivAt_const t (1 : ℝ)).div hD hden using 1 <;>
        first | rfl | (field_simp [hden] <;> ring)
    · simpa [p] using (hasDerivAt_const t (0 : ℝ))
  obtain ⟨q, hq, _, _, _, hξ, _, _⟩ := h 0 1 p h01 hp
  have hcont : Continuous q.ξ := continuous_iff_continuousAt.mpr fun t =>
    ((hq t (mem_univ t)).2.2.2.1).continuousAt
  have hC : IsClosed {t : ℝ | (1 - Real.cos t) * q.ξ t = 1} :=
    isClosed_eq ((continuous_const.sub Real.continuous_cos).mul hcont) continuous_const
  have hsub : Ioo (0 : ℝ) 1 ⊆ {t : ℝ | (1 - Real.cos t) * q.ξ t = 1} := by
    intro t ht
    have htπ : t < 2 * Real.pi := by
      have := Real.pi_gt_three
      exact ht.2.trans (by linarith)
    have hden : 1 - Real.cos t ≠ 0 :=
      ne_of_gt (sub_pos.mpr (cos_lt_one_of_mem_period ht.1 htπ))
    change (1 - Real.cos t) * q.ξ t = 1
    rw [← hξ ht]
    dsimp [p]
    field_simp
  have h0 := hC.closure_subset (closure_mono hsub (show (0 : ℝ) ∈ closure (Ioo 0 1) by
    rw [closure_Ioo h01.ne]
    exact ⟨le_rfl, h01.le⟩))
  change (1 - Real.cos 0) * q.ξ 0 = 1 at h0
  norm_num at h0

lemma weighted_decay (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hr₀ : ∀ n, 0 ≤ r n)
    (d : ℝ) (hd : 0 < d) (N : ℕ)
    (hstep : ∀ n, N ≤ n →
      (2 + d) * ((↑(n + 1) : ℝ) * r (n + 1)) ≤
        (n : ℝ) * r n + (↑(n + 2) : ℝ) * r (n + 2)) :
    Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop (𝓝 0) := by
  let s (n : ℕ) : ℝ := (n : ℝ) * r n
  change Tendsto s atTop (𝓝 0)
  change ∀ n, N ≤ n → (2 + d) * s (n + 1) ≤ s n + s (n + 2) at hstep
  have hs₀ (n : ℕ) : 0 ≤ s n := mul_nonneg (Nat.cast_nonneg n) (hr₀ n)
  have hdiff (n : ℕ) (hn : N ≤ n) : s (n + 1) - s n ≤ s (n + 2) - s (n + 1) := by
    linarith only [hstep n hn, mul_nonneg hd.le (hs₀ (n + 1))]
  -- A positive first difference would force at least linear growth of s.
  have hmono (n : ℕ) (hn : N ≤ n) : s (n + 1) ≤ s n := by
    by_contra! h
    let δ := s (n + 1) - s n
    have hδ : 0 < δ := sub_pos.mpr h
    have hsum (k : ℕ) : s n + (k : ℝ) * δ ≤ s (n + k) ∧
        δ ≤ s (n + k + 1) - s (n + k) := by
      induction k with
      | zero => simp [δ]
      | succ k ih =>
        rw [Nat.cast_succ]
        change s n + ((k : ℝ) + 1) * δ ≤ s (n + k + 1) ∧
          δ ≤ s (n + k + 2) - s (n + k + 1)
        exact ⟨by linarith only [ih.1, ih.2], ih.2.trans (hdiff (n + k) (by omega))⟩
    obtain ⟨B, hB⟩ := eventually_atTop.mp (hr.eventually (eventually_lt_nhds (half_pos hδ)))
    let k := max (max B n) 1
    have hkB : B ≤ k := (le_max_left B n).trans (le_max_left _ _)
    have hkn : n ≤ k := (le_max_right B n).trans (le_max_left _ _)
    have hk₁ : 1 ≤ k := le_max_right _ _
    have hkpos : (0 : ℝ) < ↑(n + k) := by exact_mod_cast (show 0 < n + k by omega)
    have hbound : (↑(n + k) : ℝ) ≤ 2 * (k : ℝ) := by
      exact_mod_cast (show n + k ≤ 2 * k by omega)
    have hlt : s (n + k) < (k : ℝ) * δ := calc
      s (n + k) < (↑(n + k) : ℝ) * (δ / 2) :=
        mul_lt_mul_of_pos_left (hB (n + k) (by omega)) hkpos
      _ ≤ (k : ℝ) * δ := by
        linarith only [mul_le_mul_of_nonneg_right hbound (half_pos hδ).le]
    exact (not_lt_of_ge (by linarith only [(hsum k).1, hs₀ n])) hlt
  let ρ : ℝ := (1 + d)⁻¹
  have hd₁ : 0 < 1 + d := by linarith
  have hρ₀ : 0 ≤ ρ := inv_nonneg.mpr hd₁.le
  have hρ₁ : ρ < 1 := by
    rw [show ρ = 1 / (1 + d) by simp [ρ]]
    exact (div_lt_iff₀ hd₁).mpr (by linarith)
  have hratio (n : ℕ) (hn : N ≤ n) : s (n + 1) ≤ ρ * s n := by
    change s (n + 1) ≤ (1 + d)⁻¹ * s n
    rw [inv_mul_eq_div]
    refine (le_div_iff₀ hd₁).mpr ?_
    linarith only [hstep n hn, hmono (n + 1) (by omega)]
  have hgeom (k : ℕ) : s (k + N) ≤ s N * ρ ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_add, pow_succ, ← mul_assoc, mul_comm (s N * ρ ^ k) ρ]
      exact (hratio (k + N) (by omega)).trans (mul_le_mul_of_nonneg_left ih hρ₀)
  refine (tendsto_add_atTop_iff_nat N).mp (squeeze_zero (fun k => hs₀ (k + N)) hgeom ?_)
  simpa only [mul_zero] using
    (tendsto_const_nhds (x := s N)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁)

lemma divide_recurrence (c m z k p u q : ℂ) (hk : k ≠ 0)
    (h : (c * k ^ 2 + k * m - z) * u = k * (k - 1) / 2 * p + k * (k + 1) / 2 * q) :
    (2 * c + 2 * m / k - 2 * z / k ^ 2) * (k * u) = (k - 1) * p + (k + 1) * q := by
  have he : (2 * c + 2 * m / k - 2 * z / k ^ 2) * k =
      (2 / k) * (c * k ^ 2 + k * m - z) := by
    field_simp [hk]
  rw [← mul_assoc, he, mul_assoc, h]
  field_simp [hk]

lemma flux_identity (a b : ℝ) (prev cur next : ℂ)
    (h : ((a : ℂ) - (b : ℂ) * I) * cur = prev + next) :
    (conj cur * next).im = (conj prev * cur).im - b * normSq cur := by
  have hi := congrArg (fun z : ℂ => (z * conj cur).im) h
  change ((((a : ℂ) - (b : ℂ) * I) * cur) * conj cur).im =
    ((prev + next) * conj cur).im at hi
  rw [mul_assoc, Complex.mul_conj, add_mul, Complex.add_im] at hi
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im] at hi ⊢
  ring_nf at hi ⊢
  linarith only [hi]

set_option maxHeartbeats 600000 in
lemma positive_modes_zero (ε y : ℝ) (u : ℤ → ℂ) (m : ℤ) (hε : ε ≠ 0)
    (hy : Real.cos y < 1)
    (hs : Summable (fun n : ℕ => ‖u (n : ℤ)‖ ^ 2))
    (heq : ∀ n : ℤ, FourierEquation ε y u m n) (n : ℕ) :
    u (↑(n + 1) : ℤ) = 0 := by
  let v (k : ℕ) : ℂ := (k : ℂ) * u (k : ℤ)
  let a (k : ℕ) : ℝ := 2 * (2 - Real.cos y) + 2 * (m : ℝ) / (k : ℝ)
  let b (k : ℕ) : ℝ := 2 * ε / (k : ℝ) ^ 2
  have hv (k : ℕ) : ((a (k + 1) : ℂ) - (b (k + 1) : ℂ) * I) * v (k + 1) =
      v k + v (k + 2) := by
    have H := heq (↑(k + 1) : ℤ)
    unfold FourierEquation at H
    have hprev : (↑(k + 1) : ℤ) - 1 = ↑k := by omega
    have hnext : (↑(k + 1) : ℤ) + 1 = ↑(k + 2) := by omega
    rw [hprev, hnext] at H
    have hk : (↑(k + 1) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [Int.cast_natCast] at H
    have hh := divide_recurrence (↑(2 - Real.cos y) : ℂ) (m : ℂ) ((ε : ℂ) * I)
      (↑(k + 1) : ℂ) (u (k : ℤ)) (u (↑(k + 1) : ℤ)) (u (↑(k + 2) : ℤ)) hk H
    have hminus : (↑(k + 1) : ℂ) - 1 = ↑k := by push_cast; ring
    have hplus : (↑(k + 1) : ℂ) + 1 = ↑(k + 2) := by push_cast; ring
    rw [hminus, hplus] at hh
    have hcoef : ((a (k + 1) : ℂ) - (b (k + 1) : ℂ) * I) =
        2 * (↑(2 - Real.cos y) : ℂ) + 2 * (m : ℂ) / (↑(k + 1) : ℂ) -
        2 * ((ε : ℂ) * I) / (↑(k + 1) : ℂ) ^ 2 := by
      dsimp only [a, b]
      push_cast
      ring
    rw [hcoef]
    exact hh
  have hr : Tendsto (fun k : ℕ => ‖u (k : ℤ)‖) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr ?_
    intro e he
    have hb : ∀ᶠ k : ℕ in atTop, ‖u (k : ℤ)‖ ^ 2 < e ^ 2 :=
      hs.tendsto_atTop_zero.eventually (eventually_lt_nhds (sq_pos_of_pos he))
    obtain ⟨B, hB⟩ := eventually_atTop.mp hb
    refine ⟨B, fun k hk => ?_⟩
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
    have h := hB k hk
    by_contra! hne
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hne)
      (add_nonneg (norm_nonneg (u (k : ℤ))) he.le)]
  let d := 1 - Real.cos y
  have hd : 0 < d := sub_pos.mpr hy
  obtain ⟨N, hN⟩ := exists_nat_ge ((-2 * (m : ℝ)) / d)
  have hstep (k : ℕ) (hk : N ≤ k) :
      (2 + d) * (↑(k + 1) * ‖u (↑(k + 1) : ℤ)‖) ≤
        (k : ℝ) * ‖u (k : ℤ)‖ + ↑(k + 2) * ‖u (↑(k + 2) : ℤ)‖ := by
    have hN' : (-2 * (m : ℝ)) / d ≤ (↑(k + 1) : ℝ) :=
      hN.trans (by exact_mod_cast (show N ≤ k + 1 by omega))
    have hmk : -d ≤ 2 * (m : ℝ) / (↑(k + 1) : ℝ) := by
      have hk₀ : (0 : ℝ) < ↑(k + 1) := by exact_mod_cast Nat.succ_pos k
      refine (le_div_iff₀ hk₀).mpr ?_
      linarith only [(div_le_iff₀ hd).mp hN']
    let A : ℂ := (a (k + 1) : ℂ) - (b (k + 1) : ℂ) * I
    have hA : 2 + d ≤ A.re := by
      simp only [A, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
      dsimp [a, d] at hmk ⊢
      linarith only [hmk]
    have hnorm : (2 + d) * ‖v (k + 1)‖ ≤ ‖v k‖ + ‖v (k + 2)‖ := calc
      _ ≤ ‖A‖ * ‖v (k + 1)‖ :=
        mul_le_mul_of_nonneg_right (hA.trans (Complex.re_le_norm A)) (norm_nonneg _)
      _ = ‖v k + v (k + 2)‖ := by
        rw [← norm_mul, show A * v (k + 1) = v k + v (k + 2) from hv k]
      _ ≤ _ := norm_add_le _ _
    simpa only [v, norm_mul, Complex.norm_natCast] using hnorm
  have hlim : Tendsto v atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [v, norm_mul, Complex.norm_natCast] using
      weighted_decay _ hr (fun k => norm_nonneg (u (k : ℤ))) d hd N hstep
  -- The imaginary part of the recurrence gives a monotone flux with zero endpoints.
  let F (k : ℕ) : ℝ := -ε * (conj (v k) * v (k + 1)).im
  have hflux (k : ℕ) : F (k + 1) - F k =
      ε * b (k + 1) * normSq (v (k + 1)) := by
    dsimp [F]
    rw [flux_identity _ _ _ _ _ (hv k)]
    ring
  have hεb (k : ℕ) : 0 < ε * b (k + 1) := by
    dsimp [b]
    rw [← mul_div_assoc, show ε * (2 * ε) = 2 * ε ^ 2 by ring]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hε)) (by positivity)
  have hF : Monotone F := monotone_nat_of_le_succ fun k => by
    have hh := mul_nonneg (hεb k).le (normSq_nonneg (v (k + 1)))
    linarith only [hflux k, hh]
  have hv₀ : v 0 = 0 := by simp [v]
  have hF₀ : F 0 = 0 := by simp [F, hv₀]
  have hFlim : Tendsto F atTop (𝓝 0) := by
    have hc := (Complex.continuous_conj.tendsto 0).comp hlim
    have hm := hc.mul (hlim.comp (tendsto_add_atTop_nat 1))
    have hi := (Complex.continuous_im.tendsto (conj (0 : ℂ) * 0)).comp hm
    simpa [F, Function.comp_def] using (tendsto_const_nhds (x := -ε)).mul hi
  have hFzero (k : ℕ) : F k = 0 := by
    have hl := hF (Nat.zero_le k)
    rw [hF₀] at hl
    exact le_antisymm (hF.ge_of_tendsto hFlim k) hl
  have hsquare := hflux n
  rw [hFzero, hFzero, sub_self] at hsquare
  have hvzero : v (n + 1) = 0 :=
    normSq_eq_zero.mp ((mul_eq_zero.mp hsquare.symm).resolve_left (hεb n).ne')
  exact (mul_eq_zero.mp hvzero).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

lemma fourier_kernel_zero (ε y : ℝ) (u : ℤ → ℂ) (m : ℤ) (hε : ε ≠ 0)
    (hy : Real.cos y < 1)
    (hs : Summable (fun n : ℤ => ‖u n‖ ^ 2))
    (heq : ∀ n : ℤ, FourierEquation ε y u m n) (n : ℤ) :
    u n = 0 := by
  have hp : Summable (fun k : ℕ => ‖u (k : ℤ)‖ ^ 2) :=
    hs.comp_injective (i := fun k : ℕ => (k : ℤ)) (by
      intro a b hab
      change (a : ℤ) = (b : ℤ) at hab
      exact_mod_cast hab)
  have hn : Summable (fun k : ℕ => ‖u (-(k : ℤ))‖ ^ 2) :=
    hs.comp_injective (i := fun k : ℕ => -(k : ℤ)) (by
      intro a b hab
      change -(a : ℤ) = -(b : ℤ) at hab
      omega)
  have hreflect (k : ℤ) : FourierEquation ε y (fun j => u (-j)) (-m) k := by
    have hh := heq (-k)
    unfold FourierEquation at hh ⊢
    dsimp
    push_cast at hh ⊢
    rw [show -(k - 1) = -k + 1 by omega, show -(k + 1) = -k - 1 by omega]
    linear_combination hh
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      have h := heq 0
      simpa [FourierEquation, hε, Complex.I_ne_zero] using h
    | succ k => exact positive_modes_zero ε y u m hε hy hp heq k
  | negSucc k =>
    change u (Int.negSucc k) = 0
    rw [show Int.negSucc k = -(↑(k + 1) : ℤ) by omega]
    exact positive_modes_zero ε y (fun j => u (-j)) (-m) hε hy hn hreflect k

lemma quantum_complete : QuantumComplete := by
  intro ε u hε hu heq
  have hε₀ : ε ≠ 0 := by rcases hε with h | h <;> norm_num [h]
  have hmem : ∀ᵐ y ∂transverseMeasure, y ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem, hu.2.1, heq] with y hy hs he
  funext m n
  have hmode : Summable (fun j : ℤ => ‖u y m j‖ ^ 2) :=
    hs.comp_injective (i := fun j : ℤ => (m, j)) (fun _ _ h => congrArg Prod.snd h)
  exact fourier_kernel_zero ε y (u y m) m hε₀
    (cos_lt_one_of_mem_period hy.1 hy.2) hmode (he m) n

end OMA.ArXiv200406937

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2004_06937.main) := by
  intro h
  exact OMA.ArXiv200406937.classical_incomplete (h.mp OMA.ArXiv200406937.quantum_complete)
