import OMAStatements.S_mo_331719

open Filter Set Function
open scoped Topology

namespace OMA.Mo331719Counterexample

abbrev BasinSpace := ℂ × ℂ

noncomputable def basinStep : BasinSpace ≃ BasinSpace where
  toFun p :=
    let u := p.1 / 2 + p.2 ^ 2
    (u, p.2 / 2 + u ^ 2)
  invFun p :=
    let y := 2 * (p.2 - p.1 ^ 2)
    (2 * (p.1 - y ^ 2), y)
  left_inv p := by
    rcases p with ⟨x, y⟩
    ext <;> dsimp <;> ring
  right_inv p := by
    rcases p with ⟨x, y⟩
    ext <;> dsimp <;> ring

lemma basinStep_diff : Differentiable ℂ basinStep := by
  change Differentiable ℂ (fun p : BasinSpace =>
    (p.1 / 2 + p.2 ^ 2, p.2 / 2 + (p.1 / 2 + p.2 ^ 2) ^ 2))
  fun_prop

lemma basinStep_symm_diff : Differentiable ℂ basinStep.symm := by
  change Differentiable ℂ (fun p : BasinSpace =>
    (2 * (p.1 - (2 * (p.2 - p.1 ^ 2)) ^ 2), 2 * (p.2 - p.1 ^ 2)))
  fun_prop

lemma basinStep_zero : basinStep 0 = 0 := by
  ext <;> norm_num [basinStep]

lemma basinStep_contract (p : BasinSpace) (hp : ‖p‖ ≤ 1 / 8) :
    ‖basinStep p‖ ≤ (5 / 8 : ℝ) * ‖p‖ := by
  have hx : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
  have hy : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
  have hdiv (z : ℂ) : ‖z / 2‖ = ‖z‖ / 2 := by norm_num [norm_div]
  have hquad (z : ℂ) (hz : ‖z‖ ≤ ‖p‖) : ‖z ^ 2‖ ≤ ‖p‖ / 8 := by
    rw [norm_pow]
    nlinarith [mul_le_mul hz (hz.trans hp) (norm_nonneg z) (norm_nonneg p)]
  have hu : ‖p.1 / 2 + p.2 ^ 2‖ ≤ (5 / 8 : ℝ) * ‖p‖ := by
    have := norm_add_le (p.1 / 2) (p.2 ^ 2)
    rw [hdiv] at this
    linarith [hquad _ hy]
  have hu' : ‖p.1 / 2 + p.2 ^ 2‖ ≤ ‖p‖ := by linarith [norm_nonneg p]
  change max ‖p.1 / 2 + p.2 ^ 2‖ ‖p.2 / 2 + (p.1 / 2 + p.2 ^ 2) ^ 2‖ ≤ _
  refine max_le hu ?_
  have := norm_add_le (p.2 / 2) ((p.1 / 2 + p.2 ^ 2) ^ 2)
  rw [hdiv] at this
  linarith [hquad _ hu']

-- This region is forward invariant under the polynomial automorphism.
def basinEscape (p : BasinSpace) : Prop :=
  3 ≤ ‖p.2‖ ∧ ‖p.1‖ ≤ 2 * ‖p.2‖

lemma basinStep_escape {p : BasinSpace} (hp : basinEscape p) :
    basinEscape (basinStep p) := by
  obtain ⟨hy, hx⟩ := hp
  let u := p.1 / 2 + p.2 ^ 2
  have hdiv (z : ℂ) : ‖z / 2‖ = ‖z‖ / 2 := by norm_num [norm_div]
  have hl (z w : ℂ) : ‖w‖ ≤ ‖z + w‖ + ‖z‖ := by
    simpa using norm_sub_le (z + w) z
  have hu : ‖p.2‖ ≤ ‖u‖ := by
    have h := hl (p.1 / 2) (p.2 ^ 2)
    change ‖p.2 ^ 2‖ ≤ ‖u‖ + ‖p.1 / 2‖ at h
    rw [hdiv, norm_pow] at h
    nlinarith [mul_nonneg (show 0 ≤ ‖p.2‖ - 3 by linarith) (norm_nonneg p.2)]
  have hv : ‖u‖ ≤ ‖p.2 / 2 + u ^ 2‖ := by
    have h := hl (p.2 / 2) (u ^ 2)
    rw [hdiv, norm_pow] at h
    nlinarith [mul_nonneg (show 0 ≤ ‖u‖ - 3 by linarith) (norm_nonneg u)]
  change 3 ≤ ‖p.2 / 2 + u ^ 2‖ ∧ ‖u‖ ≤ 2 * ‖p.2 / 2 + u ^ 2‖
  constructor <;> linarith [norm_nonneg u]

lemma basinStep_iter_escape {p : BasinSpace} (hp : basinEscape p) (k : ℕ) :
    basinEscape ((basinStep : BasinSpace → BasinSpace)^[k] p) := by
  induction k with
  | zero => exact hp
  | succ k ih => rw [Function.iterate_succ_apply']; exact basinStep_escape ih

lemma basinStep_iter_contract {p : BasinSpace} (hp : ‖p‖ ≤ 1 / 8) (k : ℕ) :
    ‖(basinStep : BasinSpace → BasinSpace)^[k] p‖ ≤ (5 / 8 : ℝ)^k * ‖p‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    have hk : (5 / 8 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsmall : ‖(basinStep : BasinSpace → BasinSpace)^[k] p‖ ≤ 1 / 8 :=
      ih.trans ((mul_le_of_le_one_left (norm_nonneg _) hk).trans hp)
    exact (basinStep_contract _ hsmall).trans (by rw [mul_assoc]; gcongr)

lemma basinStep_remainder (p : BasinSpace) (hp : ‖p‖ ≤ 1 / 8) :
    ‖basinStep p - (1 / 2 : ℂ) • p‖ ≤ ‖p‖ ^ 2 := by
  let u := p.1 / 2 + p.2 ^ 2
  have hu : ‖u‖ ≤ ‖p‖ := by
    have h := basinStep_contract p hp
    change max ‖u‖ ‖p.2 / 2 + u ^ 2‖ ≤ _ at h
    linarith [(le_max_left ‖u‖ ‖p.2 / 2 + u ^ 2‖).trans h, norm_nonneg p]
  have hv : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
  have he : basinStep p - (1 / 2 : ℂ) • p = (p.2 ^ 2, u ^ 2) := by
    ext <;> dsimp [basinStep, u] <;> ring
  rw [he, Prod.norm_def, max_le_iff, norm_pow, norm_pow]
  exact ⟨by gcongr, by gcongr⟩

noncomputable def basinApprox (k : ℕ) (p : BasinSpace) : BasinSpace :=
  (2 : ℂ)^k • (basinStep : BasinSpace → BasinSpace)^[k] p

lemma basinApprox_contDiff (k : ℕ) : ContDiff ℂ 1 (basinApprox k) := by
  have h : ContDiff ℂ 1 (basinStep : BasinSpace → BasinSpace) := by
    change ContDiff ℂ 1 (fun p : BasinSpace =>
      (p.1 / 2 + p.2 ^ 2, p.2 / 2 + (p.1 / 2 + p.2 ^ 2) ^ 2))
    fun_prop
  have hi (j : ℕ) : ContDiff ℂ 1 ((basinStep : BasinSpace → BasinSpace)^[j]) := by
    induction j with
    | zero => exact contDiff_id
    | succ j ih =>
      rw [Function.iterate_succ']
      exact h.comp ih
  exact (hi k).const_smul _

lemma basinApprox_step (k : ℕ) (p : BasinSpace) (hp : ‖p‖ ≤ 1 / 8) :
    ‖basinApprox (k + 1) p - basinApprox k p‖ ≤ (2 * ‖p‖^2) * (25 / 32 : ℝ)^k := by
  let u := (basinStep : BasinSpace → BasinSpace)^[k] p
  have hu : ‖u‖ ≤ (5 / 8 : ℝ)^k * ‖p‖ := basinStep_iter_contract hp k
  have hg : (5 / 8 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hu' : ‖u‖ ≤ 1 / 8 := hu.trans ((mul_le_of_le_one_left (norm_nonneg _) hg).trans hp)
  have hrewrite : basinApprox (k + 1) p - basinApprox k p =
      (2 : ℂ)^(k+1) • (basinStep u - (1 / 2 : ℂ) • u) := by
    rw [basinApprox, basinApprox, Function.iterate_succ_apply', smul_sub, smul_smul]
    change (2 : ℂ)^(k+1) • basinStep u - (2 : ℂ)^k • u =
      (2 : ℂ)^(k+1) • basinStep u - ((2 : ℂ)^(k+1) * (1 / 2)) • u
    rw [pow_succ (2 : ℂ) k]
    congr 2
    ring
  rw [hrewrite, norm_smul, norm_pow, Complex.norm_ofNat]
  calc
    _ ≤ (2 : ℝ)^(k+1) * ‖u‖^2 := by gcongr; exact basinStep_remainder u hu'
    _ ≤ (2 : ℝ)^(k+1) * ((5 / 8 : ℝ)^k * ‖p‖)^2 := by gcongr
    _ = _ := by
      rw [pow_succ (2 : ℝ) k, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      calc
        _ = 2 * ‖p‖^2 * ((2 : ℝ)^k * ((5/8 : ℝ)^2)^k) := by ring
        _ = _ := by rw [← mul_pow]; norm_num

lemma basinUniformLimit {X Y : Type*} [PseudoMetricSpace Y] [CompleteSpace Y] [Zero Y]
    {f : ℕ → X → Y} {s : Set X} {q C : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ k x, x ∈ s → dist (f k x) (f (k+1) x) ≤ C * q^k) :
    ∃ g, TendstoUniformlyOn f g atTop s := by
  classical
  have hex (x : s) : ∃ y, Tendsto (fun k => f k x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q C hq' fun k => h k x x.2)
  choose g hg using hex
  let G (x : X) := if hx : x ∈ s then g ⟨x, hx⟩ else 0
  refine ⟨G, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  have hzero : Tendsto (fun k : ℕ => C * q^k / (1 - q)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul C).div_const (1 - q)
  filter_upwards [hzero.eventually (gt_mem_nhds hε)] with k hk x hx
  rw [dist_comm]
  have ht : Tendsto (fun k => f k x) atTop (𝓝 (G x)) := by simpa [G, hx] using hg ⟨x, hx⟩
  exact (dist_le_of_le_geometric_of_tendsto q C hq' (fun k => h k x hx) ht k).trans_lt hk

lemma basinApprox_deriv_step (k : ℕ) (p : BasinSpace) (hp : ‖p‖ < 1 / 16) :
    ‖fderiv ℂ (basinApprox (k + 1)) p - fderiv ℂ (basinApprox k) p‖ ≤
      (25 / 32 : ℝ)^k := by
  let f := fun x => basinApprox (k+1) x - basinApprox k x
  have hdf (j : ℕ) := (basinApprox_contDiff j).differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hder : HasFDerivAt f (fderiv ℂ (basinApprox (k+1)) p -
      fderiv ℂ (basinApprox k) p) p :=
    ((hdf (k+1)).differentiableAt.hasFDerivAt).sub ((hdf k).differentiableAt.hasFDerivAt)
  have hb (x : BasinSpace) (hx : ‖x‖ ≤ 1 / 8) : ‖f x‖ ≤ (1 / 32 : ℝ) * (25 / 32 : ℝ)^k := by
    exact (basinApprox_step k x hx).trans (by
      have hsq : ‖x‖^2 ≤ (1/64 : ℝ) := by nlinarith [mul_le_mul hx hx (norm_nonneg x) (by norm_num : 0 ≤ (1 / 8 : ℝ))]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hmaps : MapsTo f (Metric.ball p (1/16)) (Metric.closedBall (f p) ((1/16 : ℝ) * (25/32)^k)) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hx' : ‖x‖ ≤ 1 / 8 := by
      have hh := norm_add_le (x - p) p
      rw [sub_add_cancel] at hh
      linarith
    have hp' : ‖p‖ ≤ 1 / 8 := by linarith
    linarith [norm_sub_le (f x) (f p), hb x hx', hb p hp']
  rw [← hder.fderiv]
  have hdf' : Differentiable ℂ f := (hdf (k+1)).sub (hdf k)
  calc
    _ ≤ _ := Complex.norm_fderiv_le_div_of_mapsTo_ball hdf'.differentiableOn hmaps (by norm_num)
    _ = _ := by ring

lemma basinStep_hasFDerivAt_zero :
    HasFDerivAt (basinStep : BasinSpace → BasinSpace)
      ((1/2 : ℂ) • ContinuousLinearMap.id ℂ BasinSpace) 0 := by
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hr : 0 < min (1/8 : ℝ) ε := lt_min (by norm_num) hε
  filter_upwards [Metric.ball_mem_nhds (0 : BasinSpace) hr] with p hp
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hp
  simp only [basinStep_zero, sub_zero, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply]
  exact (basinStep_remainder p hp.1.le).trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hp.2.le (norm_nonneg p))

lemma basinStep_iter_zero (k : ℕ) :
    (basinStep : BasinSpace → BasinSpace)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, basinStep_zero]

lemma basinApprox_hasFDerivAt_zero (k : ℕ) :
    HasFDerivAt (basinApprox k) (ContinuousLinearMap.id ℂ BasinSpace) 0 := by
  have hi (j : ℕ) : HasFDerivAt ((basinStep : BasinSpace → BasinSpace)^[j])
      ((1/2 : ℂ)^j • ContinuousLinearMap.id ℂ BasinSpace) 0 := by
    induction j with
    | zero => simpa using (ContinuousLinearMap.id ℂ BasinSpace).hasFDerivAt (x := 0)
    | succ j ih =>
      rw [Function.iterate_succ']
      have h := basinStep_hasFDerivAt_zero
      rw [← basinStep_iter_zero j] at h
      apply (h.comp 0 ih).congr_fderiv
      ext <;> simp [pow_succ', smul_smul, mul_comm]
  refine ((hi k).const_smul ((2 : ℂ)^k)).congr_fderiv ?_
  rw [smul_smul, ← mul_pow]
  norm_num

-- The scaled iterates and their derivatives converge uniformly on a small ball.
lemma basinLinearization : ∃ P : BasinSpace → BasinSpace,
    P 0 = 0 ∧ HasFDerivAt P (ContinuousLinearMap.id ℂ BasinSpace) 0 ∧
    ContDiffAt ℂ 1 P 0 ∧
    (∀ᶠ p in 𝓝 (0 : BasinSpace), P (basinStep p) = (1/2 : ℂ) • P p) := by
  let U := Metric.ball (0 : BasinSpace) (1/16)
  have hopen : IsOpen U := Metric.isOpen_ball
  have hn : U ∈ 𝓝 (0 : BasinSpace) := Metric.ball_mem_nhds _ (by norm_num)
  have h0 : (0 : BasinSpace) ∈ U := mem_of_mem_nhds hn
  have hs (p : BasinSpace) (hp : p ∈ U) : ‖p‖ < 1 / 16 := by
    simpa [U, Metric.mem_ball, dist_eq_norm] using hp
  have hs' (p : BasinSpace) (hp : p ∈ U) : ‖p‖ ≤ 1 / 8 := by linarith [hs p hp]
  have ho : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hd (j : ℕ) := (basinApprox_contDiff j).differentiable ho
  obtain ⟨P, hP⟩ := basinUniformLimit (s := U) (C := 1/32) (q := 25/32)
      (by norm_num) (by norm_num) (f := basinApprox) (by
        intro k p hp
        rw [dist_comm, dist_eq_norm]
        exact (basinApprox_step k p (hs' p hp)).trans
          (mul_le_mul_of_nonneg_right (by
            nlinarith [mul_le_mul (hs' p hp) (hs' p hp) (norm_nonneg p)
              (by norm_num : 0 ≤ (1/8 : ℝ))]) (by positivity)))
  obtain ⟨P', hP'⟩ := basinUniformLimit (s := U) (C := 1) (q := 25/32)
      (by norm_num) (by norm_num) (f := fun k => fderiv ℂ (basinApprox k)) (by
        intro k p hp
        rw [dist_comm, dist_eq_norm, one_mul]
        exact basinApprox_deriv_step k p (hs p hp))
  have hP_at (p : BasinSpace) (hp : p ∈ U) : HasFDerivAt P (P' p) p :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hopen hP'.tendstoLocallyUniformlyOn
      (fun j x _ => (hd j).differentiableAt.hasFDerivAt) (fun x hx => hP.tendsto_at hx) hp
  have hP'cont : ContinuousOn P' U := hP'.continuousOn
    (Frequently.of_forall fun k => ((basinApprox_contDiff k).continuous_fderiv ho).continuousOn)
  have hCont : ContDiffAt ℂ 1 P 0 := by
    apply ContDiffOn.contDiffAt _ hn
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn]
    refine ⟨fun p hp => (hP_at p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hP'cont.congr fun p hp => (hP_at p hp).hasFDerivWithinAt.fderivWithin (hopen.uniqueDiffOn p hp)
  have hP0 : P 0 = 0 := by
    have hh := hP.tendsto_at h0
    simp only [basinApprox, basinStep_iter_zero, smul_zero] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  have hd0 : P' 0 = ContinuousLinearMap.id ℂ BasinSpace := by
    have hh := hP'.tendsto_at h0
    simp only [(basinApprox_hasFDerivAt_zero _).fderiv] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  refine ⟨P, hP0, hd0 ▸ hP_at 0 h0, hCont, ?_⟩
  filter_upwards [hn] with p hp
  have hp' : basinStep p ∈ U := by
    change dist (basinStep p) 0 < _
    rw [dist_eq_norm, sub_zero]
    linarith [basinStep_contract p (hs' p hp), hs p hp, norm_nonneg p]
  have ht := ((hP.tendsto_at hp).comp (tendsto_add_atTop_nat 1)).const_smul (1/2 : ℂ)
  have he (k : ℕ) : (1/2 : ℂ) • basinApprox (k+1) p = basinApprox k (basinStep p) := by
    rw [basinApprox, basinApprox, Function.iterate_succ_apply, smul_smul, pow_succ']
    rw [← mul_assoc]
    norm_num
  simp only [Function.comp_apply, he] at ht
  exact tendsto_nhds_unique (hP.tendsto_at hp') ht

-- The local inverse gives compatible formulas on expanding balls.
lemma basinExtend {r : ℝ} (hr : 0 < r) (K : BasinSpace → BasinSpace)
    (hKi : InjOn K (Metric.ball 0 r))
    (hKd : ∀ x ∈ Metric.ball 0 r, DifferentiableAt ℂ K x)
    (hK0 : K 0 = 0)
    (hK' : HasFDerivAt K (ContinuousLinearMap.id ℂ BasinSpace) 0)
    (hKs : ∀ x ∈ Metric.ball 0 r, ‖K x‖ < 1 / 8)
    (hKc : ∀ x ∈ Metric.ball 0 r, K ((1/2 : ℂ) • x) = basinStep (K x)) :
    ∃ B : BasinSpace → BasinSpace, Function.Injective B ∧ Differentiable ℂ B ∧
      B 0 = 0 ∧ HasFDerivAt B (ContinuousLinearMap.id ℂ BasinSpace) 0 ∧
      ∀ p, ¬ basinEscape (B p) := by
  let U := Metric.ball (0 : BasinSpace) r
  let a (k : ℕ) (x : BasinSpace) : BasinSpace := (1/2 : ℂ)^k • x
  let f (k : ℕ) (x : BasinSpace) : BasinSpace :=
    (basinStep.symm : BasinSpace → BasinSpace)^[k] (K (a k x))
  have ha_norm (k : ℕ) (x : BasinSpace) : ‖a k x‖ = (1/2 : ℝ)^k * ‖x‖ := by
    simp [a, norm_smul, norm_pow]
  have ha_diff (k : ℕ) : Differentiable ℂ (a k) := by
    exact (differentiable_id : Differentiable ℂ (id : BasinSpace → BasinSpace)).const_smul
      ((1/2 : ℂ)^k)
  have ha_mem (x : BasinSpace) {n m : ℕ} (hm : n ≤ m) (hn : a n x ∈ U) :
      a m x ∈ U := by
    have ha : ‖a m x‖ ≤ ‖a n x‖ := by
      rw [ha_norm, ha_norm]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
        (norm_nonneg _)
    change dist (a n x) 0 < r at hn
    change dist (a m x) 0 < r
    simp only [dist_zero_right] at hn ⊢
    exact ha.trans_lt hn
  have hex (x : BasinSpace) : ∃ k, a k x ∈ U := by
    have ht : Tendsto (fun k => ‖a k x‖) atTop (𝓝 0) := by
      simpa only [ha_norm, zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
          (by norm_num : (1/2 : ℝ) < 1)).mul_const ‖x‖
    obtain ⟨k, hk⟩ := (eventually_atTop.1 (ht.eventually (gt_mem_nhds hr)))
    exact ⟨k, by simpa [U, Metric.mem_ball] using hk k le_rfl⟩
  have hf_succ {k : ℕ} {x : BasinSpace} (hk : a k x ∈ U) : f (k+1) x = f k x := by
    have ha : a (k+1) x = (1/2 : ℂ) • a k x := by
      change (1/2 : ℂ)^(k+1) • x = (1/2 : ℂ) • ((1/2 : ℂ)^k • x)
      rw [pow_succ', mul_smul]
    dsimp only [f]
    rw [ha, hKc _ hk, Function.iterate_succ_apply, Equiv.symm_apply_apply]
  have hf_eq {n m : ℕ} {x : BasinSpace} (hm : n ≤ m) (hn : a n x ∈ U) :
      f n x = f m x := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.add_succ, hf_succ (ha_mem x (Nat.le_add_right n j) hn)]
      exact ih
  classical
  let B (x : BasinSpace) := f (Nat.find (hex x)) x
  have hBf {k : ℕ} {x : BasinSpace} (hk : a k x ∈ U) : B x = f k x :=
    hf_eq (Nat.find_min' (hex x) hk) (Nat.find_spec (hex x))
  have hBloc {k : ℕ} {x : BasinSpace} (hk : a k x ∈ U) : B =ᶠ[𝓝 x] f k := by
    filter_upwards [(ha_diff k).continuous.continuousAt.eventually_mem
      (Metric.isOpen_ball.mem_nhds hk)] with y hy
    exact hBf hy
  have ha0 (x : BasinSpace) : a 0 x = x := by simp [a]
  have hf0 : f 0 = K := by funext x; simp [f, ha0]
  have hzero : (0 : BasinSpace) ∈ U := by simpa [U, Metric.mem_ball] using hr
  have hloc0 : B =ᶠ[𝓝 (0 : BasinSpace)] K := by
    rw [← hf0]
    exact hBloc (by rwa [ha0])
  refine ⟨B, ?_, ?_, hloc0.eq_of_nhds.trans hK0, hK'.congr_of_eventuallyEq hloc0, ?_⟩
  · intro x y heq
    obtain ⟨n, hn⟩ := hex x
    obtain ⟨m, hm⟩ := hex y
    let k := max n m
    have hx := ha_mem x (le_max_left n m) hn
    have hy := ha_mem y (le_max_right n m) hm
    have he : f k x = f k y := (hBf hx).symm.trans (heq.trans (hBf hy))
    have hi := basinStep.symm.injective.iterate k
    have hak : a k x = a k y := hKi hx hy (hi he)
    exact (smul_right_injective BasinSpace (pow_ne_zero k (by norm_num : (1/2 : ℂ) ≠ 0))) hak
  · intro x
    obtain ⟨k, hk⟩ := hex x
    have hfd : DifferentiableAt ℂ (f k) x :=
      ((basinStep_symm_diff.iterate k).differentiableAt.comp x
        ((hKd _ hk).comp x (ha_diff k).differentiableAt))
    exact hfd.congr_of_eventuallyEq (hBloc hk)
  · intro x he
    obtain ⟨k, hk⟩ := hex x
    have he' := basinStep_iter_escape he k
    rw [hBf hk] at he'
    have hleft : LeftInverse (basinStep : BasinSpace → BasinSpace) basinStep.symm :=
      basinStep.apply_symm_apply
    have hbad : basinEscape (K (a k x)) := by
      simpa only [f, hleft.iterate k (K (a k x))] using he'
    have hnorm : ‖(K (a k x)).2‖ ≤ ‖K (a k x)‖ := le_max_right _ _
    linarith [hbad.1, hKs _ hk]

lemma basinEmbedding :
    ∃ B : BasinSpace → BasinSpace, Function.Injective B ∧ Differentiable ℂ B ∧
      B 0 = 0 ∧ HasFDerivAt B (ContinuousLinearMap.id ℂ BasinSpace) 0 ∧
      ∀ p, ¬ basinEscape (B p) := by
  obtain ⟨P, hP0, hP', hPc, hcomm⟩ := basinLinearization
  have hn : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hP'₁ : HasFDerivAt P (ContinuousLinearEquiv.refl ℂ BasinSpace).toContinuousLinearMap 0 :=
    hP'
  have hPS := hPc.hasStrictFDerivAt' hP'₁ hn
  let K := HasStrictFDerivAt.localInverse P (ContinuousLinearEquiv.refl ℂ BasinSpace) 0 hPS
  have hK0 : K 0 = 0 := by
    have hh : K (P 0) = 0 := hPc.localInverse_apply_image hP'₁ hn
    rwa [hP0] at hh
  have hK' : HasFDerivAt K (ContinuousLinearMap.id ℂ BasinSpace) 0 := by
    have hh : HasFDerivAt K (ContinuousLinearMap.id ℂ BasinSpace) (P 0) :=
      hPS.to_localInverse.hasFDerivAt
    rwa [hP0] at hh
  have hKC : ContDiffAt ℂ 1 K 0 := by
    have hh : ContDiffAt ℂ 1 K (P 0) := hPc.to_localInverse hP'₁ hn
    rwa [hP0] at hh
  have hleft : ∀ᶠ p in 𝓝 (0 : BasinSpace), K (P p) = p :=
    hPS.eventually_left_inverse
  have hright : ∀ᶠ y in 𝓝 (0 : BasinSpace), P (K y) = y := by
    have hh : ∀ᶠ y in 𝓝 (P 0), P (K y) = y := hPS.eventually_right_inverse
    rwa [hP0] at hh
  have hKt : Tendsto K (𝓝 (0 : BasinSpace)) (𝓝 (0 : BasinSpace)) := by
    simpa only [hK0] using hK'.continuousAt.tendsto
  have hHt : Tendsto (basinStep : BasinSpace → BasinSpace)
      (𝓝 (0 : BasinSpace)) (𝓝 (0 : BasinSpace)) := by
    simpa only [basinStep_zero] using basinStep_diff.continuous.tendsto 0
  have hKHt : Tendsto ((basinStep : BasinSpace → BasinSpace) ∘ K)
      (𝓝 (0 : BasinSpace)) (𝓝 (0 : BasinSpace)) := hHt.comp hKt
  have hKc : ∀ᶠ y in 𝓝 (0 : BasinSpace), K ((1/2 : ℂ) • y) = basinStep (K y) := by
    filter_upwards [hKt.eventually hcomm, hKHt.eventually hleft, hright] with y hc hl hy
    change P (basinStep (K y)) = (1/2 : ℂ) • P (K y) at hc
    change K (P (basinStep (K y))) = basinStep (K y) at hl
    rwa [hc, hy] at hl
  have hgood : ∀ᶠ y in 𝓝 (0 : BasinSpace), P (K y) = y ∧
      DifferentiableAt ℂ K y ∧ ‖K y‖ < 1 / 8 ∧
        K ((1/2 : ℂ) • y) = basinStep (K y) := by
    filter_upwards [hright, hKC.eventually (by norm_num),
      hKt.eventually (Metric.ball_mem_nhds (0 : BasinSpace) (by norm_num : (0 : ℝ) < 1/8)),
      hKc] with y hy hd hy' hc
    exact ⟨hy, hd.differentiableAt hn, by simpa [Metric.mem_ball] using hy', hc⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hgood
  refine basinExtend hr K ?_ (fun y hy => (hball hy).2.1) hK0 hK'
    (fun y hy => (hball hy).2.2.1) (fun y hy => (hball hy).2.2.2)
  intro x hx y hy he
  rw [← (hball hx).1, he, (hball hy).1]

open OMA.S_mo_331719

noncomputable def basinCoordinates : ComplexEuclidean 2 ≃L[ℂ] BasinSpace :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ℂ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℂ ℂ)

lemma basinCoordinates_apply (x : ComplexEuclidean 2) :
    basinCoordinates x = (x.ofLp 0, x.ofLp 1) := by
  rfl

end OMA.Mo331719Counterexample

open OMA.Mo331719Counterexample OMA.S_mo_331719

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331719.main) := by
  intro hmain
  obtain ⟨B, hBi, hBd, hB0, hB', hEscape⟩ := basinEmbedding
  let E := ComplexEuclidean 2
  let e := basinCoordinates
  let F : E → E := fun x => e.symm (B (e x))
  have hFi : Function.Injective F := e.symm.injective.comp (hBi.comp e.injective)
  have hFd : Differentiable ℂ F := e.symm.differentiable.comp (hBd.comp e.differentiable)
  have hF0 : F 0 = 0 := by simp [F, hB0]
  have hF' : HasFDerivAt F (ContinuousLinearMap.id ℂ E) 0 := by
    have h₁ : HasFDerivAt (fun x : E => B (e x))
        ((ContinuousLinearMap.id ℂ BasinSpace).comp e.toContinuousLinearMap) 0 :=
      HasFDerivAt.comp 0 (by simpa only [map_zero] using hB') e.toContinuousLinearMap.hasFDerivAt
    have h₂ := e.symm.toContinuousLinearMap.hasFDerivAt (x := B (e 0))
    have hc := HasFDerivAt.comp (f := fun x : E => B (e x)) (0 : E) h₂ h₁
    change HasFDerivAt F _ 0 at hc
    refine hc.congr_fderiv ?_
    ext x
    simp
  obtain ⟨φ, hφ, hsup⟩ := hmain 2 (by decide) F ⟨hFi, hFd, hF0, hF'⟩ 4 1 (by norm_num)
  obtain ⟨hφd, _, hφ0, hφ'⟩ := hφ
  let G : E → E := F ∘ φ
  have hGd : Differentiable ℂ G := hFd.comp hφd
  have hG' : HasFDerivAt G (ContinuousLinearMap.id ℂ E) 0 := by
    simpa using HasFDerivAt.comp 0 (by simpa only [hφ0] using hF') hφ'
  have hbdd : BddAbove ((fun x : E => ‖G x‖) '' Metric.sphere (0 : E) 4) :=
    ((isCompact_sphere (0 : E) 4).image hGd.continuous.norm).bddAbove
  have hb (x : E) (hx : x ∈ Metric.sphere (0 : E) 4) : ‖G x‖ < 5 := by
    exact (le_csSup hbdd (mem_image_of_mem _ hx)).trans_lt (by norm_num at hsup ⊢; exact hsup)
  let v : E := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have hv : ‖v‖ = 1 := by
    change ‖PiLp.single (β := fun _ : Fin 2 => ℂ) 2 1 1‖ = 1
    rw [PiLp.norm_single]
    norm_num
  let S : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let L : E →L[ℂ] ℂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp e.toContinuousLinearMap
  have hS (z : ℂ) : S z = z • v := rfl
  have hL (x : E) : L x = x.ofLp 1 := by
    change (basinCoordinates x).2 = _
    rw [basinCoordinates_apply]
  let f : ℂ → ℂ := fun z => L (G (S z))
  have hfd : Differentiable ℂ f := L.differentiable.comp (hGd.comp S.differentiable)
  have hfd' : HasDerivAt f 1 0 := by
    have hd := HasFDerivAt.comp 0 (by simpa only [map_zero] using hG') S.hasFDerivAt
    have he := (L.hasFDerivAt (x := G (S 0))).comp 0 hd
    have h := he.hasDerivAt
    change HasDerivAt f _ 0 at h
    simpa [hS, hL, v] using h
  -- Cauchy’s estimate forces a large second coordinate on the slice circle.
  have hsome : ∃ z ∈ Metric.sphere (0 : ℂ) 4, 3 < ‖f z‖ := by
    by_contra! hnone
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0 : ℝ) < 4) hfd.diffContOnCl hnone
    rw [hfd'.deriv] at hc
    norm_num at hc
  obtain ⟨z, hz, hz'⟩ := hsome
  have hx : S z ∈ Metric.sphere (0 : E) 4 := by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero] at hz ⊢
    rw [hS, norm_smul, hv, mul_one, hz]
  have hy : 3 < ‖(e (G (S z))).2‖ := hz'
  have hx' : ‖(e (G (S z))).1‖ < 5 := by
    refine lt_of_le_of_lt ?_ (hb _ hx)
    change ‖(basinCoordinates (G (S z))).1‖ ≤ _
    rw [basinCoordinates_apply]
    exact PiLp.norm_apply_le (p := 2) (β := fun _ : Fin 2 => ℂ) (G (S z)) 0
  apply hEscape (e (φ (S z)))
  have he : e (G (S z)) = B (e (φ (S z))) := e.apply_symm_apply _
  rw [← he]
  exact ⟨hy.le, by linarith⟩
