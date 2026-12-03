import OMAStatements.S_mo_379467

open Filter Set Polynomial
open scoped Topology BigOperators

namespace Mo379467

noncomputable def scale (m : ℕ) : ℝ := 2 ^ m

lemma scale_pos (m : ℕ) : 0 < scale m := by unfold scale; positivity

lemma scale_mono : Monotone scale := fun _ _ h => pow_le_pow_right₀ (by norm_num) h

lemma scale_succ (m : ℕ) : scale (m + 1) = 2 * scale m := by
  simp [scale, pow_succ, mul_comm]

lemma scale_eventually (a : ℝ) : ∃ M, ∀ m ≥ M, a < scale m := by
  have hb : ∀ m : ℕ, (m : ℝ) + 1 ≤ scale m := by
    intro m
    induction m with
    | zero => norm_num [scale]
    | succ m ih =>
      rw [scale_succ, Nat.cast_succ]
      nlinarith
  obtain ⟨M, hM⟩ := exists_nat_gt a
  exact ⟨M, fun m hm => lt_of_lt_of_le hM
    ((Nat.cast_le.mpr hm).trans ((le_add_of_nonneg_right zero_le_one).trans (hb m)))⟩

noncomputable def cut (u : ℝ) : ℝ := Real.smoothTransition ((4 - u ^ 2) / 3)

lemma cut_small {u : ℝ} (h : |u| ≤ 1) : cut u = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hu : u ^ 2 ≤ 1 := by
    calc
      u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg u) h 2
      _ = 1 := one_pow 2
  linarith

lemma cut_large {u : ℝ} (h : 2 ≤ |u|) : cut u = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h 2
  rw [sq_abs] at this
  norm_num at this
  linarith

noncomputable def node (i : ℕ) : ℝ := 1 + ((i : ℝ) + 1)⁻¹

lemma node_pos (i : ℕ) : 0 < node i := by unfold node; positivity

lemma node_le (i : ℕ) : node i ≤ 2 := by
  unfold node
  have h : ((i : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
  linarith

lemma node_inj : Function.Injective node := by
  intro i l h
  have hh : ((i : ℝ) + 1)⁻¹ = ((l : ℝ) + 1)⁻¹ := add_left_cancel h
  exact Nat.cast_inj.mp (add_right_cancel (inv_injective hh))

-- The difference of the two cutoffs confines each interpolant to one dyadic annulus.
noncomputable def weight (n i : ℕ) (u : ℝ) : ℝ :=
  (cut u - cut (2 * u)) * (Lagrange.basis (Finset.range (n + 1)) node i).eval u

lemma smooth_nat_le (j : ℕ) : (j : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by
  change ((j : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
  exact WithTop.coe_le_coe.mpr le_top

lemma smooth_nat_lt (j : ℕ) : (j : WithTop ℕ∞) < ↑(⊤ : ℕ∞) := by
  change ((j : ℕ∞) : WithTop ℕ∞) < ↑(⊤ : ℕ∞)
  exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)

lemma weight_smooth (n i : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (weight n i) := by
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) cut := by
    have hu : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => (4 - x ^ 2) / 3) :=
      ((contDiff_const.sub (contDiff_id.pow 2)).div_const 3)
    exact (Real.smoothTransition.contDiff (n := ⊤)).comp hu
  have hc' : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => cut (2 * x)) :=
    hc.comp (contDiff_const.mul contDiff_id)
  let p := Lagrange.basis (Finset.range (n + 1)) node i
  have hp : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => p.eval x) := by
    have h := p.contDiff_aeval (𝕜 := ℝ) (↑(⊤ : ℕ∞))
    have he : (fun x : ℝ => Polynomial.aeval x p) = (fun x : ℝ => p.eval x) := by
      funext x
      rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
    rw [he] at h
    exact h
  exact (hc.sub hc').mul hp

lemma weight_deriv_zero (n i j : ℕ) {u : ℝ} (h : |u| < 1 / 2 ∨ 2 < |u|) :
    iteratedDeriv j (weight n i) u = 0 := by
  have he : weight n i =ᶠ[𝓝 u] (fun _ => 0) := by
    rcases h with hs | hl
    · filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hs] with y hy
      have hy' : |2 * y| ≤ 1 := by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith
      simp [weight, cut_small (show |y| ≤ 1 by linarith), cut_small hy']
    · filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt hl] with y hy
      have hy' : 2 ≤ |2 * y| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith
      simp [weight, cut_large (le_of_lt hy), cut_large hy']
  rw [he.iteratedDeriv_eq j]
  simp

lemma weight_reproduce {n k : ℕ} (hk : k ≤ n) (u : ℝ) :
    ∑ i ∈ Finset.range (n + 1), weight n i u * node i ^ k =
      (cut u - cut (2 * u)) * u ^ k := by
  have hpoly : (X ^ k : ℝ[X]) =
      Lagrange.interpolate (Finset.range (n + 1)) node (fun i => (node i) ^ k) := by
    convert Lagrange.eq_interpolate (f := (X ^ k : ℝ[X]))
      (s := Finset.range (n + 1)) node_inj.injOn ?_ using 1
    · simp
    · rw [Polynomial.degree_X_pow, Finset.card_range]
      exact_mod_cast Nat.lt_succ_of_le hk
  have he := congrArg (Polynomial.eval u) hpoly
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at he
  rw [he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold weight
  ring

lemma bound_exists (n : ℕ) :
    ∃ C : ℝ, ∀ j ≤ n, ∀ u ∈ Icc (-2 : ℝ) 2,
      (∑ i ∈ Finset.range (n + 1), |iteratedDeriv j (weight n i) u|) ≤ C := by
  let F : ℝ → ℝ := fun u => ∑ j ∈ Finset.range (n + 1),
    ∑ i ∈ Finset.range (n + 1), |iteratedDeriv j (weight n i) u|
  have hF : Continuous F := by
    apply continuous_finsetSum
    intro j hj
    apply continuous_finsetSum
    intro i hi
    exact ((weight_smooth n i).continuous_iteratedDeriv j (smooth_nat_le j)).abs
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨C, fun j hj u hu => le_trans ?_ ((le_abs_self (F u)).trans ?_)⟩
  · change _ ≤ ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
      |iteratedDeriv k (weight n i) u|
    exact Finset.single_le_sum (f := fun k => ∑ i ∈ Finset.range (n + 1),
      |iteratedDeriv k (weight n i) u|)
      (fun k _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_range_succ_iff.mpr hj)
  · simpa only [Real.norm_eq_abs] using hC u hu

noncomputable def bound (n : ℕ) := Classical.choose (bound_exists n)

-- Increase the degree only when the scale can absorb the bounds on its derivatives.
noncomputable def order (m : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun n => bound n ≤ scale m) m

lemma order_ge_of (m n : ℕ) (hn : n ≤ m) (hb : bound n ≤ scale m) : n ≤ order m := by
  classical
  exact Nat.le_findGreatest hn hb

lemma order_good (n : ℕ) : ∃ M, ∀ m ≥ M, n ≤ order m ∧ bound (order m) ≤ scale m := by
  classical
  obtain ⟨M, hM⟩ := scale_eventually (bound n)
  refine ⟨max n M, fun m hm => ?_⟩
  have hnm : n ≤ m := (le_max_left _ _).trans hm
  have hb : bound n ≤ scale m := (hM m ((le_max_right _ _).trans hm)).le
  exact ⟨order_ge_of m n hnm hb, Nat.findGreatest_spec (P := fun k => bound k ≤ scale m) hnm hb⟩


noncomputable def phi (m i : ℕ) (x : ℝ) : ℝ :=
  weight (order m) i (scale m * x)

lemma phi_smooth (m i : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (phi m i) :=
  (weight_smooth _ _).comp (contDiff_const.mul contDiff_id)

lemma phi_deriv (m i j : ℕ) (x : ℝ) :
    iteratedDeriv j (phi m i) x =
      scale m ^ j * iteratedDeriv j (weight (order m) i) (scale m * x) := by
  exact congrFun (iteratedDeriv_comp_const_mul ((weight_smooth _ _).of_le (smooth_nat_le j)) (scale m)) x

lemma phi_zero (m i j : ℕ) {x : ℝ} (h : |scale m * x| < 1 / 2 ∨ 2 < |scale m * x|) :
    iteratedDeriv j (phi m i) x = 0 := by
  rw [phi_deriv, weight_deriv_zero _ _ _ h, mul_zero]

lemma near_finite {x : ℝ} (hx : x ≠ 0) :
    ∃ M, ∀ᶠ y : ℝ in 𝓝 x, y ≠ 0 ∧ ∀ m ≥ M, 2 < |scale m * y| := by
  have hp := abs_pos.mpr hx
  obtain ⟨M, hM⟩ := scale_eventually (4 / |x|)
  refine ⟨M, ?_⟩
  filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt
    (show |x| / 2 < |x| by linarith)] with y hy
  have hpy : 0 < |y| := by linarith
  refine ⟨abs_pos.mp hpy, fun m hm => ?_⟩
  have h := (div_lt_iff₀ hp).mp (hM m hm)
  rw [abs_mul, abs_of_pos (scale_pos m)]
  nlinarith [mul_pos (scale_pos m) (sub_pos.mpr hy)]

lemma near_small (M : ℕ) :
    ∀ᶠ x : ℝ in 𝓝 0, |x| ≤ 1 ∧ ∀ m < M, |scale m * x| < 1 / 2 := by
  have hp := scale_pos M
  refine Metric.eventually_nhds_iff.mpr ⟨min 1 (1 / 2 / scale M), by positivity, ?_⟩
  intro x hx
  rw [Real.dist_eq, sub_zero, lt_min_iff] at hx
  refine ⟨hx.1.le, fun m hm => ?_⟩
  rw [abs_mul, abs_of_pos (scale_pos m)]
  exact (mul_le_mul_of_nonneg_right (scale_mono hm.le) (abs_nonneg x)).trans_lt
    (by simpa only [mul_comm] using (lt_div_iff₀ hp).mp hx.2)

variable {V : Type} [AddCommGroup V] [Module ℝ V]

noncomputable def localJet (g : ℝ → V) (j m : ℕ) (x : ℝ) : V :=
  ∑ i ∈ Finset.range (order m + 1), iteratedDeriv j (phi m i) x • g (node i / scale m)

noncomputable def raw (g : ℝ → V) (j : ℕ) (x : ℝ) : V :=
  ∑ᶠ m : ℕ, localJet g j m x

noncomputable def jet (g : ℝ → V) (v : ℕ → V) (j : ℕ) (x : ℝ) : V := by
  classical
  exact if x = 0 then v j else raw g j x

lemma localJet_zero (g : ℝ → V) (j m : ℕ) {x : ℝ}
    (h : |scale m * x| < 1 / 2 ∨ 2 < |scale m * x|) : localJet g j m x = 0 := by
  simp [localJet, phi_zero m _ j h]

lemma raw_eq_range (g : ℝ → V) (j M : ℕ) {x : ℝ}
    (h : ∀ m ≥ M, 2 < |scale m * x|) :
    raw g j x = ∑ m ∈ Finset.range M, localJet g j m x := by
  apply finsum_eq_sum_of_support_subset
  intro m hm
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hM
  exact hm (localJet_zero g j m (Or.inr (h m hM)))

noncomputable def taylor (v : ℕ → V) (N j : ℕ) (x : ℝ) : V :=
  ∑ k ∈ Finset.range (N + 1), iteratedDeriv j
    (fun u : ℝ => u ^ k / (Nat.factorial k : ℝ)) x • v k

lemma monomial_smooth (k : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u : ℝ => u ^ k / (Nat.factorial k : ℝ)) :=
  (contDiff_id.pow k).div_const _

lemma taylor_zero (v : ℕ → V) {N j : ℕ} (hj : j ≤ N) : taylor v N j 0 = v j := by
  unfold taylor
  have he (k : ℕ) :
      iteratedDeriv j (fun u : ℝ => u ^ k / (Nat.factorial k : ℝ)) 0 =
        (Nat.factorial k : ℝ)⁻¹ * ((k.descFactorial j : ℝ) * (0 : ℝ) ^ (k-j)) := by
    have := iteratedDeriv_const_mul (𝕜 := ℝ) (x := (0 : ℝ)) (n := j)
      (Nat.factorial k : ℝ)⁻¹ ((contDiff_id.pow k).contDiffAt :
        ContDiffAt ℝ (↑j) (fun u : ℝ => u ^ k) 0)
    simpa only [div_eq_inv_mul, id_eq, iteratedDeriv_pow] using this
  rw [Finset.sum_eq_single j]
  · rw [he, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, inv_mul_cancel₀, one_smul]
    exact_mod_cast Nat.factorial_ne_zero j
  · intro k hk hkj
    rw [he]
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · simp [zero_pow (show k - j ≠ 0 by omega)]
  · exact fun hn => False.elim (hn (Finset.mem_range_succ_iff.mpr hj))

lemma iter_slope {a : ℝ → ℝ} (ha : ContDiff ℝ (↑(⊤ : ℕ∞)) a) (j : ℕ) (x : ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ * (iteratedDeriv j a (x + h) - iteratedDeriv j a x))
      (𝓝[≠] (0 : ℝ)) (𝓝 (iteratedDeriv (j + 1) a x)) := by
  rw [iteratedDeriv_succ]
  exact ((ha.differentiable_iteratedDeriv j (smooth_nat_lt j) x).hasDerivAt).tendsto_slope_zero

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

lemma sumJet_cont {ι : Type*} (s : Finset ι) (a : ι → ℝ → ℝ)
    (ha : ∀ i ∈ s, ContDiff ℝ (↑(⊤ : ℕ∞)) (a i)) (c : ι → V) (j : ℕ) :
    Continuous (fun x => ∑ i ∈ s, iteratedDeriv j (a i) x • c i) := by
  exact continuous_finsetSum _ fun i hi =>
    ((ha i hi).continuous_iteratedDeriv j (smooth_nat_le j)).smul continuous_const

lemma sumJet_slope {ι : Type*} (s : Finset ι) (a : ι → ℝ → ℝ)
    (ha : ∀ i ∈ s, ContDiff ℝ (↑(⊤ : ℕ∞)) (a i)) (c : ι → V) (j : ℕ) (x : ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ • ((∑ i ∈ s, iteratedDeriv j (a i) (x + h) • c i) -
      ∑ i ∈ s, iteratedDeriv j (a i) x • c i))
      (𝓝[≠] (0 : ℝ)) (𝓝 (∑ i ∈ s, iteratedDeriv (j + 1) (a i) x • c i)) := by
  simpa only [mul_smul, sub_smul, Finset.smul_sum, ← Finset.sum_sub_distrib] using
    (tendsto_finsetSum s fun i hi => (iter_slope (ha i hi) j x).smul tendsto_const_nhds :
      Tendsto (fun h : ℝ => ∑ i ∈ s,
        (h⁻¹ * (iteratedDeriv j (a i) (x + h) - iteratedDeriv j (a i) x)) • c i)
      (𝓝[≠] (0 : ℝ)) (𝓝 (∑ i ∈ s, iteratedDeriv (j + 1) (a i) x • c i)))

lemma slope_congr {f g : ℝ → V} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    (fun t : ℝ => t⁻¹ • (f (x + t) - f x)) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun t : ℝ => t⁻¹ • (g (x + t) - g x)) := by
  have ht : Tendsto (fun t : ℝ => x + t) (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
    have hcont : ContinuousAt (fun t : ℝ => x + t) 0 :=
      continuousAt_const.add continuousAt_id
    have h' := hcont.tendsto
    rw [add_zero] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually h] with t he
  rw [he, h.eq_of_nhds]

lemma raw_cont (g : ℝ → V) (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (raw g j) x := by
  obtain ⟨M, hM⟩ := near_finite hx
  have he : raw g j =ᶠ[𝓝 x] fun y => ∑ m ∈ Finset.range M, localJet g j m y :=
    hM.mono fun y hy => raw_eq_range g j M hy.2
  have hc : Continuous (fun y => ∑ m ∈ Finset.range M, localJet g j m y) :=
    continuous_finsetSum _ fun m _ => sumJet_cont _ _ (fun i _ => phi_smooth m i) _ _
  exact hc.continuousAt.congr he.symm

lemma raw_slope (g : ℝ → V) (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun t : ℝ => t⁻¹ • (raw g j (x + t) - raw g j x))
      (𝓝[≠] (0 : ℝ)) (𝓝 (raw g (j + 1) x)) := by
  obtain ⟨M, hM⟩ := near_finite hx
  have he : ∀ k, raw g k =ᶠ[𝓝 x] fun y => ∑ m ∈ Finset.range M, localJet g k m y :=
    fun k => hM.mono fun y hy => raw_eq_range g k M hy.2
  rw [(he (j + 1)).eq_of_nhds]
  apply Tendsto.congr' (slope_congr (he j)).symm
  simpa only [← Finset.sum_sub_distrib, Finset.smul_sum] using
    (tendsto_finsetSum (Finset.range M) fun m _ =>
      sumJet_slope (Finset.range (order m + 1)) (phi m) (fun i _ => phi_smooth m i)
        (fun i => g (node i / scale m)) j x :
      Tendsto (fun t : ℝ => ∑ m ∈ Finset.range M,
        t⁻¹ • (localJet g j m (x + t) - localJet g j m x))
        (𝓝[≠] (0 : ℝ)) (𝓝 (∑ m ∈ Finset.range M, localJet g (j + 1) m x)))


lemma localJet_taylor (v : ℕ → V) {N m : ℕ} (hN : N ≤ order m) (x : ℝ) :
    localJet (taylor v N 0) 0 m x =
      (cut (scale m * x) - cut (scale (m + 1) * x)) • taylor v N 0 x := by
  simp only [localJet, taylor, iteratedDeriv_zero, phi, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_smul]
  congr 1
  simp only [div_pow, div_div, ← mul_div_assoc, ← Finset.sum_div]
  rw [weight_reproduce ((Finset.mem_range_succ_iff.mp hk).trans hN), scale_succ, mul_assoc]
  have hs : scale m ≠ 0 := (scale_pos m).ne'
  simp only [mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hs), mul_div_assoc]

lemma raw_taylor_base (v : ℕ → V) (N J : ℕ)
    (hJ : ∀ m ≥ J, N ≤ order m) {x : ℝ} (hx : x ≠ 0) (hx1 : |x| ≤ 1)
    (hxJ : ∀ m < J, |scale m * x| < 1 / 2) :
    raw (taylor v N 0) 0 x = taylor v N 0 x := by
  obtain ⟨M, hM⟩ := near_finite hx
  have hMx := hM.self_of_nhds
  rw [raw_eq_range _ _ M hMx.2]
  have he (m : ℕ) :
      localJet (taylor v N 0) 0 m x =
        (cut (scale m * x) - cut (scale (m + 1) * x)) • taylor v N 0 x := by
    by_cases hm : m < J
    · have hsmall := hxJ m hm
      rw [localJet_zero _ _ _ (Or.inl hsmall), scale_succ, mul_assoc,
        cut_small (show |scale m * x| ≤ 1 by linarith),
        cut_small (show |2 * (scale m * x)| ≤ 1 by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          linarith)]
      simp
    · exact localJet_taylor v (hJ m (le_of_not_gt hm)) x
  simp_rw [he]
  rw [← Finset.sum_smul, Finset.sum_range_sub', cut_large (hMx.2 M le_rfl).le]
  simp [scale, cut_small hx1]

variable [T2Space V]

lemma taylor_slope (v : ℕ → V) (N j : ℕ) (x : ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ • (taylor v N j (x + h) - taylor v N j x))
      (𝓝[≠] (0 : ℝ)) (𝓝 (taylor v N (j + 1) x)) :=
  sumJet_slope _ _ (fun k _ => monomial_smooth k) v j x

-- The annuli reproduce each fixed Taylor polynomial throughout a punctured neighborhood.
lemma raw_taylor (v : ℕ → V) (N : ℕ) :
    ∃ δ > 0, ∀ (j : ℕ) {x : ℝ}, x ≠ 0 → |x| < δ →
      raw (taylor v N 0) j x = taylor v N j x := by
  obtain ⟨J, hJ⟩ := order_good N
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (near_small J)
  refine ⟨δ, hδ, ?_⟩
  intro j
  induction j with
  | zero =>
    intro x hx hxδ
    have hh := h (y := x) (by rwa [Real.dist_eq, sub_zero])
    exact raw_taylor_base v N J (fun m hm => (hJ m hm).1) hx hh.1 hh.2
  | succ j ih =>
    intro x hx hxδ
    obtain ⟨M, hM⟩ := near_finite hx
    have he : raw (taylor v N 0) j =ᶠ[𝓝 x] taylor v N j := by
      filter_upwards [hM, continuous_abs.continuousAt.eventually_lt continuousAt_const hxδ]
        with y hy hyδ
      exact ih hy.1 hyδ
    exact tendsto_nhds_unique (raw_slope _ j hx)
      ((taylor_slope v N j x).congr' (slope_congr he).symm)

lemma raw_sub (g p : ℝ → V) (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    raw (fun t => g t - p t) j x = raw g j x - raw p j x := by
  obtain ⟨M, hM⟩ := near_finite hx
  have h := hM.self_of_nhds
  rw [raw_eq_range _ _ M h.2, raw_eq_range g _ M h.2, raw_eq_range p _ M h.2]
  simp only [localJet, smul_sub, Finset.sum_sub_distrib]


lemma seminorm_sum {ι : Type*} (p : Seminorm ℝ V) (s : Finset ι) (a : ι → V) :
    p (∑ i ∈ s, a i) ≤ ∑ i ∈ s, p (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add p _ _).trans (add_le_add_right ih _)

lemma local_estimate (p : Seminorm ℝ V) (e : ℝ → V) (j m : ℕ) {x δ : ℝ}
    (hj : j ≤ order m) (hm : bound (order m) ≤ scale m)
    (hδ : 4 * |x| < δ)
    (he : ∀ t : ℝ, 0 < t → t < δ → p (e t) ≤ t ^ (j + 4)) :
    p (localJet e j m x) ≤ 2 ^ (j + 6) * |x| ^ 2 * (scale m)⁻¹ := by
  have hs := scale_pos m
  by_cases hout : |scale m * x| < 1 / 2 ∨ 2 < |scale m * x|
  · rw [localJet_zero _ _ _ hout, map_zero]
    positivity
  push Not at hout
  have hx : (scale m)⁻¹ ≤ 2 * |x| := by
    rw [← one_div, div_le_iff₀ hs]
    rw [abs_mul, abs_of_pos hs] at hout
    nlinarith [hout.1]
  have hC := Classical.choose_spec (bound_exists (order m)) j hj (scale m * x)
    (abs_le.mp hout.2)
  change _ ≤ bound (order m) at hC
  have heach (i : ℕ) : p (e (node i / scale m)) ≤ (2 / scale m) ^ (j + 4) := by
    have hr : 0 < node i / scale m := div_pos (node_pos i) hs
    have hle : node i / scale m ≤ 2 / scale m :=
      div_le_div_of_nonneg_right (node_le i) hs.le
    have hd : node i / scale m < δ := by
      apply hle.trans_lt
      rw [div_eq_mul_inv]
      linarith
    exact (he _ hr hd).trans (pow_le_pow_left₀ hr.le hle _)
  let A : ℝ := scale m ^ j * (2 / scale m) ^ (j + 4)
  have hlo : p (localJet e j m x) ≤ A * bound (order m) := by
    unfold localJet
    refine (seminorm_sum _ _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (order m + 1),
          A * |iteratedDeriv j (weight (order m) i) (scale m * x)| := by
        apply Finset.sum_le_sum
        intro i hi
        rw [SeminormClass.map_smul_eq_mul, Real.norm_eq_abs, phi_deriv, abs_mul,
          abs_of_pos (pow_pos hs _)]
        dsimp [A]
        calc
          _ ≤ (scale m ^ j * |iteratedDeriv j (weight (order m) i) (scale m * x)|) *
              (2 / scale m) ^ (j + 4) :=
            mul_le_mul_of_nonneg_left (heach i) (by positivity)
          _ = _ := by ring
      _ ≤ A * bound (order m) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hC (by dsimp [A]; positivity)
  calc
    p (localJet e j m x) ≤ A * bound (order m) := hlo
    _ ≤ A * scale m := mul_le_mul_of_nonneg_left hm (by dsimp [A]; positivity)
    _ = 2 ^ (j + 4) * ((scale m)⁻¹ ^ 2) * (scale m)⁻¹ := by
      dsimp [A]
      rw [div_pow, pow_add (scale m) j 4]
      field_simp [hs.ne', pow_ne_zero j hs.ne']
    _ ≤ 2 ^ (j + 6) * |x| ^ 2 * (scale m)⁻¹ := by
      have hh := pow_le_pow_left₀ (inv_nonneg.mpr hs.le) hx 2
      have hb := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (j + 4)))
        (inv_nonneg.mpr hs.le)
      refine hb.trans_eq ?_
      rw [show j + 6 = (j + 4) + 2 by omega, pow_add]
      ring

lemma geom_bound (M : ℕ) : (∑ m ∈ Finset.range M, (scale m)⁻¹) ≤ 2 := by
  simp only [scale, ← inv_pow]
  rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
  norm_num
  have h : 0 ≤ ((1 / 2 : ℝ)) ^ M := by positivity
  linarith

-- Four extra Taylor orders leave a quadratic error and a summable dyadic factor.
lemma raw_estimate (p : Seminorm ℝ V) (e : ℝ → V) (j J : ℕ) {x δ : ℝ}
    (hx : x ≠ 0) (hsmall : ∀ m < J, |scale m * x| < 1 / 2)
    (hJ : ∀ m ≥ J, j ≤ order m ∧ bound (order m) ≤ scale m)
    (hδ : 4 * |x| < δ)
    (he : ∀ t : ℝ, 0 < t → t < δ → p (e t) ≤ t ^ (j + 4)) :
    p (raw e j x) ≤ 2 ^ (j + 7) * |x| ^ 2 := by
  obtain ⟨M, hM⟩ := near_finite hx
  have hh := hM.self_of_nhds
  rw [raw_eq_range e j M hh.2]
  refine (seminorm_sum _ _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ Finset.range M, 2 ^ (j + 6) * |x| ^ 2 * (scale m)⁻¹ := by
      apply Finset.sum_le_sum
      intro m _
      by_cases hm : m < J
      · rw [localJet_zero _ _ _ (Or.inl (hsmall m hm)), map_zero]
        exact mul_nonneg (by positivity) (inv_nonneg.mpr (scale_pos m).le)
      · obtain ⟨hj, hb⟩ := hJ m (le_of_not_gt hm)
        exact local_estimate p e j m hj hb hδ he
    _ = (2 ^ (j + 6) * |x| ^ 2) * ∑ m ∈ Finset.range M, (scale m)⁻¹ := by
      rw [Finset.mul_sum]
    _ ≤ (2 ^ (j + 6) * |x| ^ 2) * 2 :=
      mul_le_mul_of_nonneg_left (geom_bound M) (by positivity)
    _ = 2 ^ (j + 7) * |x| ^ 2 := by rw [show j + 7 = (j + 6) + 1 by omega, pow_succ]; ring


open OMA.S_mo_379467

lemma peano_residual {ι : Type*} {p : SeminormFamily ℝ V ι} (hp : WithSeminorms p)
    {g : ℝ → V} {v : ℕ → V} (hg : HasPeanoJet g v) (N : ℕ) (i : ι) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → p i (g t - taylor v N 0 t) ≤ t ^ N := by
  have ht : Tendsto (fun t : ℝ => (|t ^ N|)⁻¹ • (g t - taylor v N 0 t))
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : V)) := by
    simpa only [taylor, iteratedDeriv_zero] using hg N
  have h := (hp.tendsto_nhds _ _).mp ht i 1 zero_lt_one
  obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨δ, hδ, fun t ht0 htδ => ?_⟩
  have hh' := hh (y := t) (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht0])
    (show t ∈ ({0} : Set ℝ)ᶜ by simpa using ht0.ne')
  rw [sub_zero, SeminormClass.map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_abs,
    abs_of_pos (pow_pos ht0 N)] at hh'
  have H := mul_le_mul_of_nonneg_left hh'.le (pow_pos ht0 N).le
  rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht0.ne'), one_mul, mul_one] at H

lemma jet_error {ι : Type*} {p : SeminormFamily ℝ V ι} (hp : WithSeminorms p)
    {g : ℝ → V} {v : ℕ → V} (hg : HasPeanoJet g v) (j : ℕ) :
    Tendsto (fun x : ℝ => x⁻¹ • (jet g v j x - taylor v (j + 4) j x))
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : V)) := by
  obtain ⟨J, hJ⟩ := order_good j
  obtain ⟨η, hη, hAgrees⟩ := raw_taylor v (j + 4)
  apply (hp.tendsto_nhds _ _).mpr
  intro i ε hε
  obtain ⟨δ, hδ, he⟩ := peano_residual hp hg (j + 4) i
  have hnon : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), x ≠ 0 := eventually_mem_nhdsWithin
  have ha : Tendsto (fun x : ℝ => |x|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc : ContinuousAt (fun x : ℝ => |x|) 0 := continuous_abs.continuousAt
    have ht : Tendsto (fun x : ℝ => |x|) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [abs_zero] using hc.tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun x : ℝ => 4 * |x|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using ha.const_mul (4 : ℝ)
  let B : ℝ := 2 ^ (j + 7)
  have hB : Tendsto (fun x : ℝ => B * |x|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using ha.const_mul B
  filter_upwards [hnon, (near_small J).filter_mono nhdsWithin_le_nhds,
    ha.eventually (Iio_mem_nhds hη), h4.eventually (Iio_mem_nhds hδ),
    hB.eventually (Iio_mem_nhds hε)] with x hx hxsmall hxη hxδ hxε
  change |x| < η at hxη
  change 4 * |x| < δ at hxδ
  change B * |x| < ε at hxε
  have hest := raw_estimate (p i) (fun t => g t - taylor v (j + 4) 0 t) j J
    hx hxsmall.2 hJ hxδ he
  rw [raw_sub _ _ _ hx, hAgrees j hx hxη] at hest
  simp only [sub_zero, jet, if_neg hx, SeminormClass.map_smul_eq_mul, Real.norm_eq_abs, abs_inv]
  calc
    _ ≤ |x|⁻¹ * (B * |x| ^ 2) := mul_le_mul_of_nonneg_left hest (by positivity)
    _ = B * |x| := by
      have hh := (abs_pos.mpr hx).ne'
      field_simp
      <;> ring
    _ < ε := hxε

lemma jet_realizes {ι : Type*} {p : SeminormFamily ℝ V ι} (hp : WithSeminorms p)
    {g : ℝ → V} {v : ℕ → V} (hg : HasPeanoJet g v) :
    IsSuccessiveDerivativeFamily (jet g v 0) (jet g v) ∧ ∀ j, jet g v j 0 = v j := by
  have hv (j : ℕ) : jet g v j 0 = v j := by simp [jet]
  have hlocal (j : ℕ) {x : ℝ} (hx : x ≠ 0) : jet g v j =ᶠ[𝓝 x] raw g j := by
    obtain ⟨M, hM⟩ := near_finite hx
    exact hM.mono fun y hy => by simp [jet, hy.1]
  refine ⟨⟨rfl, ?_, ?_⟩, hv⟩
  · intro j
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      rw [continuousAt_iff_punctured_nhds, hv]
      have ht : Continuous (taylor v (j + 4) j) :=
        sumJet_cont _ _ (fun k _ => monomial_smooth k) v j
      have ht' : Tendsto (taylor v (j + 4) j) (𝓝[≠] (0 : ℝ)) (𝓝 (v j)) := by
        rw [← taylor_zero v (N := j + 4) (j := j) (by omega)]
        exact ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h := (continuousAt_id.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).smul (jet_error hp hg j)
      have hh := h.add ht'
      rw [smul_zero, zero_add] at hh
      apply hh.congr'
      filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0} : Set ℝ)ᶜ)]
        with x hx
      have hx' : x ≠ 0 := hx
      change x • (x⁻¹ • _) + _ = _
      rw [smul_smul, mul_inv_cancel₀ hx', one_smul, sub_add_cancel]
    · exact (raw_cont g j hx).congr (hlocal j hx).symm
  · intro j x
    by_cases hx : x = 0
    · subst x
      rw [hv j, hv (j + 1)]
      have ht := taylor_slope v (j + 4) j 0
      rw [taylor_zero v (N := j + 4) (j := j) (by omega),
        taylor_zero v (N := j + 4) (j := j + 1) (by omega)] at ht
      have hh := (jet_error hp hg j).add ht
      rw [zero_add] at hh
      apply hh.congr'
      apply Filter.Eventually.of_forall
      intro x
      simp only [zero_add, ← smul_add]
      congr 1
      abel
    · rw [(hlocal (j + 1) hx).eq_of_nhds]
      exact (raw_slope g j hx).congr' (slope_congr (hlocal j hx)).symm

end Mo379467

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379467.main) := by
  rintro ⟨S, h⟩
  letI := S.addCommGroup
  letI := S.realModule
  letI := S.topology
  letI := S.topologicalAddGroup
  letI := S.continuousSMul
  letI := S.locallyConvexSpace
  letI := S.hausdorff
  letI : PolynormableSpace ℝ S.carrier := LocallyConvexSpace.toPolynormableSpace
  obtain ⟨hP, hN⟩ := h
  apply hN
  intro v
  obtain ⟨g, hg⟩ := hP v
  exact ⟨_, _, Mo379467.jet_realizes (PolynormableSpace.withSeminorms ℝ S.carrier) hg⟩
