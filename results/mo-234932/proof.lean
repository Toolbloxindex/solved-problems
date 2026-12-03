import OMAStatements.S_mo_234932

namespace OMA.Mo234932
open OMA.S_mo_234932 Filter Topology
open scoped BigOperators

def pos (k t : ℕ) : ℕ := (2*k+1)*2^t - 1
def nxt (j : ℕ) : ℕ := 2*j+1

lemma pos_add_one (k t : ℕ) : pos k t + 1 = (2*k+1)*2^t := by
  have h : 0 < (2*k+1)*2^t := by positivity
  unfold pos
  omega

lemma pos_zero (k : ℕ) : pos k 0 = 2*k := by simp [pos]

lemma pos_succ (k t : ℕ) : pos k (t+1) = nxt (pos k t) := by
  have h := pos_add_one k t
  have h' := pos_add_one k (t+1)
  rw [pow_succ, ← mul_assoc, ← h] at h'
  unfold nxt
  omega

lemma pos_inj (k t k' t' : ℕ) (h : pos k t = pos k' t') : k = k' ∧ t = t' := by
  induction t generalizing t' with
  | zero =>
    cases t' with
    | zero => simp only [pos_zero] at h; omega
    | succ t' => rw [pos_zero, pos_succ] at h; unfold nxt at h; omega
  | succ t ih =>
    cases t' with
    | zero => rw [pos_zero, pos_succ] at h; unfold nxt at h; omega
    | succ t' =>
      rw [pos_succ, pos_succ] at h
      unfold nxt at h
      obtain ⟨rfl, rfl⟩ := ih t' (by omega)
      exact ⟨rfl, rfl⟩

def Active (j : ℕ) : Prop := ∃ k t, t < 2*k+2 ∧ pos k t = j

noncomputable instance (j : ℕ) : Decidable (Active j) := Classical.propDecidable _

lemma active_pos (k t : ℕ) : Active (pos k t) ↔ t < 2*k+2 := by
  constructor
  · rintro ⟨k', t', ht, he⟩
    obtain ⟨rfl, rfl⟩ := pos_inj k' t' k t he
    exact ht
  · exact fun h => ⟨k, t, h, rfl⟩

def w (j : ℕ) : ℝ := (j+1 : ℕ)

lemma w_pos (j : ℕ) : 0 < w j := by unfold w; positivity
lemma w_one (j : ℕ) : 1 ≤ w j := by unfold w; exact_mod_cast (show 1 ≤ j+1 by omega)
lemma w_nxt (j : ℕ) : w (nxt j) = 2 * w j := by simp [w, nxt, Nat.cast_add, Nat.cast_mul]; ring

noncomputable def F : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) := by
  exact LinearMap.pi fun j =>
    if j = nxt (j/2) ∧ Active (j/2) then LinearMap.proj (j/2) else 0

noncomputable def B : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) := by
  exact LinearMap.pi fun j => if Active j then LinearMap.proj (nxt j) else 0

lemma F_apply (x : ℕ → ℝ) (j : ℕ) :
    F x j = if j = nxt (j/2) ∧ Active (j/2) then x (j/2) else 0 := by
  simp only [F, LinearMap.pi_apply]
  by_cases h : j = nxt (j/2) ∧ Active (j/2)
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h]
    rfl

lemma B_apply (x : ℕ → ℝ) (j : ℕ) :
    B x j = if Active j then x (nxt j) else 0 := by
  by_cases h : Active j <;>
    simp only [B, LinearMap.pi_apply, h, if_true, if_false, LinearMap.proj_apply,
      LinearMap.zero_apply]

lemma nxt_div (j : ℕ) : nxt j / 2 = j := by unfold nxt; omega

lemma F_nxt (x : ℕ → ℝ) (j : ℕ) :
    F x (nxt j) = if Active j then x j else 0 := by
  simp [F_apply, nxt_div]

lemma W_e (n : ℕ) (x : rapidSequences ℝ) :
    Memℓp (fun j => w j ^ n * (x : ℕ → ℝ) j) ⊤ := by
  cases n with
  | zero =>
    have hx : Memℓp (x : ℕ → ℝ) ⊤ := x.property.1
    simpa using hx
  | succ n => exact (Submodule.mem_iInf _).mp x.property.2 n

noncomputable def W (n : ℕ) (x : rapidSequences ℝ) : lp (fun _ : ℕ => ℝ) ⊤ :=
  ⟨_, W_e n x⟩

lemma W_apply (n) (x : rapidSequences ℝ) (j) :
    W n x j = w j ^ n * (x : ℕ → ℝ) j := rfl

lemma weight_norm (n) (x : rapidSequences ℝ) (j) :
    w j ^ n * ‖(x : ℕ → ℝ) j‖ ≤ ‖W n x‖ := by
  simpa only [W_apply, norm_mul, norm_pow, Real.norm_of_nonneg (w_pos j).le] using
    lp.norm_apply_le_norm (by simp : (⊤ : ENNReal) ≠ 0) (W n x) j

lemma rapid_mem (x : ℕ → ℝ)
    (h : ∀ n : ℕ, ∃ C : ℝ, ∀ j, w j ^ n * ‖x j‖ ≤ C) :
    x ∈ rapidSequences ℝ := by
  have hm (n : ℕ) : Memℓp (fun j => w j ^ n * x j) ⊤ := by
    obtain ⟨C, hC⟩ := h n
    apply memℓp_infty
    refine ⟨C, ?_⟩
    rintro _ ⟨j, rfl⟩
    simpa only [norm_mul, norm_pow, Real.norm_of_nonneg (w_pos j).le] using hC j
  refine ⟨?_, (Submodule.mem_iInf _).mpr fun n => hm (n+1)⟩
  change Memℓp x ⊤
  simpa using hm 0

lemma F_weight (x : ℕ → ℝ) (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, w j ^ n * ‖x j‖ ≤ C) (j : ℕ) :
    w j ^ n * ‖F x j‖ ≤ 2^n * C := by
  rw [F_apply]
  split_ifs with hj
  · have he : w j = 2 * w (j/2) := (congrArg w hj.1).trans (w_nxt _)
    rw [he, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h _) (by positivity)
  · simp only [norm_zero, mul_zero]
    positivity

lemma B_weight (x : ℕ → ℝ) (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, w j ^ n * ‖x j‖ ≤ C) (j : ℕ) :
    w j ^ n * ‖B x j‖ ≤ C := by
  rw [B_apply]
  split_ifs with hj
  · refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (h (nxt j))
    apply pow_le_pow_left₀ (w_pos j).le
    rw [w_nxt]
    linarith [w_pos j]
  · simpa

noncomputable def Fs : rapidSequences ℝ →ₗ[ℝ] rapidSequences ℝ :=
  (F.comp (rapidSequences ℝ).subtype).codRestrict _ fun x =>
    rapid_mem _ fun n => ⟨2^n * ‖W n x‖, F_weight _ _ (norm_nonneg _) (weight_norm n x)⟩

noncomputable def Bs : rapidSequences ℝ →ₗ[ℝ] rapidSequences ℝ :=
  (B.comp (rapidSequences ℝ).subtype).codRestrict _ fun x =>
    rapid_mem _ fun n => ⟨‖W n x‖, B_weight _ _ (norm_nonneg _) (weight_norm n x)⟩

noncomputable local instance : TopologicalSpace (rapidSequences ℝ) := rapidTopology ℝ

lemma Fs_apply (x : rapidSequences ℝ) (j : ℕ) :
    (Fs x : ℕ → ℝ) j = F (x : ℕ → ℝ) j := rfl
lemma Bs_apply (x : rapidSequences ℝ) (j : ℕ) :
    (Bs x : ℕ → ℝ) j = B (x : ℕ → ℝ) j := rfl

lemma rapid_inducing : IsInducing (fun x : rapidSequences ℝ => fun n : ℕ => W (n+1) x) :=
  ⟨rfl⟩

lemma continuous_W (n : ℕ) : Continuous (W (n+1)) :=
  (continuous_apply n).comp rapid_inducing.continuous

lemma W_dist (n) (x y : rapidSequences ℝ) :
    dist (W n x) (W n y) = ‖W n (x-y)‖ := by
  rw [dist_eq_norm]
  congr 1
  apply Subtype.ext
  funext j
  change w j ^ n * (x : ℕ → ℝ) j - w j ^ n * (y : ℕ → ℝ) j =
    w j ^ n * ((x : ℕ → ℝ) j - (y : ℕ → ℝ) j)
  ring

lemma rapid_cont (L : rapidSequences ℝ →ₗ[ℝ] rapidSequences ℝ)
    (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n)
    (h : ∀ n x, ‖W (n+1) (L x)‖ ≤ C n * ‖W (n+1) x‖) : Continuous L := by
  apply rapid_inducing.continuous_iff.mpr
  apply continuous_pi
  intro n
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ha : 0 < C n + 1 := by linarith [hC n]
  filter_upwards [Metric.tendsto_nhds.mp ((continuous_W n).tendsto x) (ε / (C n + 1))
    (div_pos hε ha)] with y hy
  change dist (W (n+1) (L y)) (W (n+1) (L x)) < ε
  rw [W_dist, ← map_sub]
  rw [W_dist] at hy
  refine (h n (y-x)).trans_lt ?_
  have hb := (lt_div_iff₀ ha).mp hy
  nlinarith [norm_nonneg (W (n+1) (y-x))]

noncomputable def Fc : rapidSequences ℝ →L[ℝ] rapidSequences ℝ :=
  ⟨Fs, rapid_cont Fs (fun n => 2^(n+1)) (fun _ => by positivity) fun n x =>
    lp.norm_le_of_forall_le (by positivity) fun j => by
      simpa only [W_apply, Fs_apply, norm_mul, norm_pow, Real.norm_of_nonneg (w_pos j).le] using
        F_weight (x : ℕ → ℝ) (n+1) (norm_nonneg _) (weight_norm _ x) j⟩

noncomputable def Bc : rapidSequences ℝ →L[ℝ] rapidSequences ℝ :=
  ⟨Bs, rapid_cont Bs (fun _ => 1) (fun _ => by norm_num) fun n x => by
    rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg _) fun j => by
      simpa only [W_apply, Bs_apply, norm_mul, norm_pow, Real.norm_of_nonneg (w_pos j).le] using
        B_weight (x : ℕ → ℝ) (n+1) (norm_nonneg _) (weight_norm _ x) j⟩


lemma nxt_inj : Function.Injective nxt := by
  intro i j h
  unfold nxt at h
  omega

lemma F_off_range (x : ℕ → ℝ) (j : ℕ) (hj : j ∉ Set.range nxt) : F x j = 0 := by
  rw [F_apply, if_neg]
  exact fun h => hj ⟨j/2, h.1.symm⟩

lemma lp_two_summable (x : squareSummable ℝ) : Summable (fun j => ‖x j‖ ^ 2) := by
  have hx := (lp.memℓp x).summable (by simp : 0 < (2 : ENNReal).toReal)
  simpa only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2),
    Real.rpow_natCast] using hx

lemma F_two_summable (x : squareSummable ℝ) :
    Summable (fun j => ‖F (x : ℕ → ℝ) j‖ ^ 2) := by
  apply (nxt_inj.summable_iff (fun j hj => by simp [F_off_range _ _ hj])).mp
  refine Summable.of_nonneg_of_le (fun j => sq_nonneg ‖F (x : ℕ → ℝ) (nxt j)‖)
    (fun j => ?_) (lp_two_summable x)
  change ‖F (x : ℕ → ℝ) (nxt j)‖ ^ 2 ≤ ‖x j‖ ^ 2
  rw [F_nxt]
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using sq_nonneg ‖x j‖

noncomputable def F₂l : squareSummable ℝ →ₗ[ℝ] squareSummable ℝ where
  toFun x := ⟨F (x : ℕ → ℝ), by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2),
      Real.rpow_natCast] using F_two_summable x⟩
  map_add' x y := by
    apply Subtype.ext
    change F ((x+y : squareSummable ℝ) : ℕ → ℝ) = _
    rw [lp.coeFn_add, map_add]
    rfl
  map_smul' c x := by
    apply Subtype.ext
    change F ((c • x : squareSummable ℝ) : ℕ → ℝ) = _
    rw [lp.coeFn_smul, map_smul]
    rfl

lemma F₂l_apply (x : squareSummable ℝ) (j : ℕ) : F₂l x j = F (x : ℕ → ℝ) j := rfl

lemma F₂l_norm (x : squareSummable ℝ) : ‖F₂l x‖ ≤ ‖x‖ := by
  apply lp.norm_le_of_tsum_le (by simp : 0 < (2 : ENNReal).toReal) (norm_nonneg x)
  rw [lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ENNReal).toReal)]
  simp only [F₂l_apply, ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2),
    Real.rpow_natCast]
  rw [← nxt_inj.tsum_eq (f := fun j => ‖F (x : ℕ → ℝ) j‖ ^ 2)]
  · refine (F_two_summable x |>.comp_injective nxt_inj).tsum_le_tsum (fun j => ?_)
      (lp_two_summable x)
    change ‖F (x : ℕ → ℝ) (nxt j)‖ ^ 2 ≤ ‖x j‖ ^ 2
    rw [F_nxt]
    split_ifs
    · exact le_rfl
    · simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using sq_nonneg ‖x j‖
  · intro j hj
    by_contra hn
    exact hj (by simp [F_off_range _ _ hn])

noncomputable def F₂ : squareSummable ℝ →L[ℝ] squareSummable ℝ :=
  F₂l.mkContinuous 1 (by simpa only [one_mul] using F₂l_norm)

noncomputable def H₂unit : (squareSummable ℝ →L[ℝ] squareSummable ℝ)ˣ :=
  Units.oneSub ((1/2 : ℝ) • F₂) (by
    have h : ‖F₂‖ ≤ 1 :=
      F₂l.mkContinuous_norm_le zero_le_one (by simpa only [one_mul] using F₂l_norm)
    rw [norm_smul]
    norm_num
    linarith)

noncomputable def H₂ : squareSummable ℝ ≃L[ℝ] squareSummable ℝ :=
  let U := H₂unit
  { (U : squareSummable ℝ →L[ℝ] squareSummable ℝ).toLinearMap with
    invFun := (↑U⁻¹ : squareSummable ℝ →L[ℝ] squareSummable ℝ)
    left_inv := fun x => by
      change (↑U⁻¹ : squareSummable ℝ →L[ℝ] squareSummable ℝ) (U.val x) = x
      have h := congrArg (fun f : squareSummable ℝ →L[ℝ] squareSummable ℝ => f x) U.inv_mul
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
    right_inv := fun x => by
      change U.val ((↑U⁻¹ : squareSummable ℝ →L[ℝ] squareSummable ℝ) x) = x
      have h := congrArg (fun f : squareSummable ℝ →L[ℝ] squareSummable ℝ => f x) U.mul_inv
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
    continuous_toFun := U.val.continuous
    continuous_invFun := (↑U⁻¹ : squareSummable ℝ →L[ℝ] squareSummable ℝ).continuous }

noncomputable def perturb {E : Type*} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] E) :
    E →ₗ[ℝ] E := LinearMap.id - (1/2 : ℝ) • L

lemma perturb_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] E) (x : E) :
    perturb L x = x - (1/2 : ℝ) • L x := rfl

lemma H₂_apply (x : squareSummable ℝ) (j : ℕ) :
    H₂ x j = perturb F (x : ℕ → ℝ) j := by
  change (((1 : squareSummable ℝ →L[ℝ] squareSummable ℝ) - (1/2 : ℝ) • F₂) x) j = _
  simp only [sub_apply, smul_apply, one_apply_eq_self,
    lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, perturb_apply]
  rfl

lemma W_perturb (n : ℕ) (L : rapidSequences ℝ →ₗ[ℝ] rapidSequences ℝ)
    (x : rapidSequences ℝ) :
    W n (perturb L x) = W n x - (1/2 : ℝ) • W n (L x) := by
  apply Subtype.ext
  funext j
  change w j ^ n * ((x : ℕ → ℝ) j - (1/2 : ℝ) * (L x : ℕ → ℝ) j) =
    w j ^ n * (x : ℕ → ℝ) j - (1/2 : ℝ) * (w j ^ n * (L x : ℕ → ℝ) j)
  ring

noncomputable def perturbC (L : rapidSequences ℝ →L[ℝ] rapidSequences ℝ) :
    rapidSequences ℝ →L[ℝ] rapidSequences ℝ :=
  ⟨perturb L.toLinearMap, by
    apply rapid_inducing.continuous_iff.mpr
    apply continuous_pi
    intro n
    change Continuous (fun x => W (n+1) (perturb L.toLinearMap x))
    simp_rw [W_perturb]
    exact (continuous_W n).sub
      ((continuous_const (y := (1/2 : ℝ))).smul ((continuous_W n).comp L.continuous))⟩

noncomputable def Hs := perturbC Fc
noncomputable def Ht := perturbC Bc

lemma Hs_apply (x : rapidSequences ℝ) (j : ℕ) :
    (Hs x : ℕ → ℝ) j = perturb F (x : ℕ → ℝ) j := rfl

lemma Ht_apply (x : rapidSequences ℝ) (j : ℕ) :
    (Ht x : ℕ → ℝ) j = perturb B (x : ℕ → ℝ) j := rfl

lemma bounded_iff (x : ℕ → ℝ) :
    x ∈ boundedSequences ℝ ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖x j‖ ≤ C := by
  change Memℓp x ⊤ ↔ _
  rw [memℓp_infty_iff]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, (norm_nonneg (x 0)).trans (hC ⟨0, rfl⟩), fun j => hC ⟨j, rfl⟩⟩
  · rintro ⟨C, _, hC⟩
    exact ⟨C, by rintro _ ⟨j, rfl⟩; exact hC j⟩

lemma growth_stage (x : ℕ → ℝ) (n : ℕ) :
    x ∈ (boundedSequences ℝ).map (multiplyByWeight ℝ n) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖x j‖ ≤ C * w j ^ n := by
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨C, hC, hy⟩ := (bounded_iff y).mp hy
    refine ⟨C, hC, fun j => ?_⟩
    change ‖w j ^ n * y j‖ ≤ _
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (w_pos j).le, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hy j) (pow_nonneg (w_pos j).le _)
  · rintro ⟨C, hC, hx⟩
    refine ⟨fun j => x j / w j ^ n, (bounded_iff _).mpr ⟨C, hC, fun j => ?_⟩, ?_⟩
    · rw [norm_div, norm_pow, Real.norm_of_nonneg (w_pos j).le]
      exact (div_le_iff₀ (pow_pos (w_pos j) _)).mpr (hx j)
    · funext j
      change w j ^ n * (x j / w j ^ n) = x j
      field_simp [(w_pos j).ne']

lemma growth_mono {n m : ℕ} (h : n ≤ m) :
    (boundedSequences ℝ).map (multiplyByWeight ℝ n) ≤
      (boundedSequences ℝ).map (multiplyByWeight ℝ m) := by
  intro x hx
  obtain ⟨C, hC, hx⟩ := (growth_stage x n).mp hx
  exact (growth_stage x m).mpr ⟨C, hC, fun j =>
    (hx j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (w_one j) h) hC)⟩

lemma growth_iff (x : ℕ → ℝ) : x ∈ polynomialGrowthSequences ℝ ↔
    ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖x j‖ ≤ C * w j ^ (n+1) := by
  let S := fun n : ℕ => (boundedSequences ℝ).map (multiplyByWeight ℝ (n+1))
  have hs : Directed (· ≤ ·) S := fun a b => ⟨max a b,
    growth_mono (Nat.succ_le_succ (le_max_left a b)),
    growth_mono (Nat.succ_le_succ (le_max_right a b))⟩
  have hb : boundedSequences ℝ ≤ S 0 := by
    apply le_trans _ (growth_mono (show 0 ≤ 0+1 by omega))
    intro y hy
    obtain ⟨C, hC, hy⟩ := (bounded_iff y).mp hy
    exact (growth_stage y 0).mpr ⟨C, hC, by simpa using hy⟩
  change x ∈ boundedSequences ℝ ⊔ iSup S ↔ _
  rw [sup_eq_right.mpr (hb.trans (le_iSup S 0)), Submodule.mem_iSup_of_directed S hs]
  exact exists_congr fun n => growth_stage x (n+1)

noncomputable def Fd : polynomialGrowthSequences ℝ →ₗ[ℝ] polynomialGrowthSequences ℝ :=
  (F.comp (polynomialGrowthSequences ℝ).subtype).codRestrict _ fun x => by
    obtain ⟨n, C, hC, hx⟩ := (growth_iff _).mp x.property
    apply (growth_iff _).mpr
    refine ⟨n, C, hC, fun j => ?_⟩
    change ‖F (x : ℕ → ℝ) j‖ ≤ _
    rw [F_apply]
    split_ifs with h
    · refine (hx _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (w_pos _).le ?_ _) hC)
      rw [(congrArg w h.1).trans (w_nxt _)]
      linarith [w_pos (j/2)]
    · simpa only [norm_zero] using mul_nonneg hC (pow_nonneg (w_pos j).le (n+1))

noncomputable def Hd := perturb Fd

lemma Hd_apply (x : polynomialGrowthSequences ℝ) (j : ℕ) :
    (Hd x : ℕ → ℝ) j = perturb F (x : ℕ → ℝ) j := rfl

noncomputable local instance : TopologicalSpace (polynomialGrowthSequences ℝ) := dualTopology ℝ

lemma pair_summable (η : polynomialGrowthSequences ℝ) (ξ : rapidSequences ℝ) :
    Summable fun j => (η : ℕ → ℝ) j * (ξ : ℕ → ℝ) j := by
  obtain ⟨n, C, hC, hη⟩ := (growth_iff _).mp η.property
  have hsum : Summable (fun j => 1 / w j ^ 2) := by
    exact ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
      Nat.succ_injective)
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    (hsum.mul_left (C * ‖W (n+3) ξ‖))
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (hη j) (norm_nonneg _)).trans ?_
  have h := weight_norm (n+3) ξ j
  rw [show n+3 = (n+1)+2 by omega, pow_add] at h
  have hh : w j ^ (n+1) * ‖(ξ : ℕ → ℝ) j‖ ≤ ‖W (n+3) ξ‖ / w j ^ 2 := by
    apply (le_div_iff₀ (pow_pos (w_pos j) 2)).mpr
    calc
      _ = (w j ^ (n+1) * w j ^ 2) * ‖(ξ : ℕ → ℝ) j‖ := by ring
      _ ≤ _ := h
  calc
    _ = C * (w j ^ (n+1) * ‖(ξ : ℕ → ℝ) j‖) := mul_assoc _ _ _
    _ ≤ C * (‖W (n+3) ξ‖ / w j ^ 2) := mul_le_mul_of_nonneg_left hh hC
    _ = _ := by ring

noncomputable def pair (η : polynomialGrowthSequences ℝ) (ξ : rapidSequences ℝ) : ℝ :=
  ∑' j, (η : ℕ → ℝ) j * (ξ : ℕ → ℝ) j

lemma pair_shift (η : polynomialGrowthSequences ℝ) (ξ : rapidSequences ℝ) :
    pair (Fd η) ξ = pair η (Bs ξ) := by
  unfold pair
  rw [← nxt_inj.tsum_eq (f := fun j => (Fd η : ℕ → ℝ) j * (ξ : ℕ → ℝ) j)]
  · congr 1
    funext j
    change F (η : ℕ → ℝ) (nxt j) * (ξ : ℕ → ℝ) (nxt j) =
      (η : ℕ → ℝ) j * B (ξ : ℕ → ℝ) j
    rw [F_nxt, B_apply]
    split_ifs <;> simp
  · intro j hj
    by_contra hn
    apply hj
    change F (η : ℕ → ℝ) j * (ξ : ℕ → ℝ) j = 0
    rw [F_off_range _ _ hn, zero_mul]

lemma pair_H (η : polynomialGrowthSequences ℝ) (ξ : rapidSequences ℝ) :
    pair (Hd η) ξ = pair η (Ht ξ) := by
  have hl : pair (Hd η) ξ = pair η ξ - (1/2 : ℝ) * pair (Fd η) ξ := by
    unfold pair
    simp only [Hd, perturb_apply, Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc]
    rw [(pair_summable η ξ).tsum_sub ((pair_summable (Fd η) ξ).mul_left _),
      (pair_summable (Fd η) ξ).tsum_mul_left]
  have hr : pair η (Ht ξ) = pair η ξ - (1/2 : ℝ) * pair η (Bs ξ) := by
    unfold pair
    change (∑' j, ((η : ℕ → ℝ) j) *
      ((ξ : ℕ → ℝ) j - (1/2 : ℝ) * (Bs ξ : ℕ → ℝ) j)) = _
    simp only [mul_sub, mul_left_comm ((η : ℕ → ℝ) _) (1/2 : ℝ)]
    rw [(pair_summable η ξ).tsum_sub ((pair_summable η (Bs ξ)).mul_left _),
      (pair_summable η (Bs ξ)).tsum_mul_left]
  rw [hl, hr, pair_shift]

lemma Hd_continuous : Continuous Hd := by
  let sets : Set (Set (rapidSequences ℝ)) := {s | Bornology.IsVonNBounded ℝ s}
  let φ : polynomialGrowthSequences ℝ → UniformOnFun (rapidSequences ℝ) ℝ sets :=
    fun η => UniformOnFun.ofFun sets (pair η)
  have hφ : IsInducing φ := ⟨rfl⟩
  apply hφ.continuous_iff.mpr
  apply continuous_iff_continuousAt.mpr
  intro η
  have hn := UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp
    (hφ.continuous.tendsto η)
  apply UniformOnFun.tendsto_iff_tendstoUniformlyOn.mpr
  intro s hs
  have him : Ht '' s ∈ sets := Bornology.IsVonNBounded.image hs Ht
  have hu := Metric.tendstoUniformlyOn_iff.mp (hn (Ht '' s) him)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hu ε hε] with z hz ξ hξ
  change dist (pair (Hd η) ξ) (pair (Hd z) ξ) < ε
  rw [pair_H, pair_H]
  exact hz (Ht ξ) ⟨ξ, hξ, rfl⟩


noncomputable def er (i : ℕ) : rapidSequences ℝ :=
  ⟨Pi.single i 1, rapid_mem _ fun n => ⟨w i ^ n, fun j => by
    rw [Pi.single_apply]
    by_cases h : j = i
    · subst j
      simp
    · simp only [if_neg h, norm_zero, mul_zero]
      exact pow_nonneg (w_pos i).le _⟩⟩

lemma er_apply (i j : ℕ) : (er i : ℕ → ℝ) j = if j = i then 1 else 0 :=
  Pi.single_apply _ _ _

lemma F_single (i : ℕ) :
    F (Pi.single i 1) = if Active i then Pi.single (nxt i) 1 else 0 := by
  funext j
  by_cases hj : j ∈ Set.range nxt
  · obtain ⟨k, rfl⟩ := hj
    rw [F_nxt]
    by_cases hk : k = i
    · subst k
      split_ifs <;> simp
    · have hki : nxt k ≠ nxt i := fun e => hk (nxt_inj e)
      split_ifs <;> simp [hk, hki]
  · rw [F_off_range _ _ hj]
    have hne : j ≠ nxt i := fun e => hj ⟨i, e.symm⟩
    split_ifs <;> simp [hne]

lemma Hs_er_of_active (i : ℕ) (h : Active i) :
    Hs (er i) = er i - (1/2 : ℝ) • er (nxt i) := by
  apply Subtype.ext
  funext j
  rw [Hs_apply]
  change (Pi.single (M := fun _ : ℕ => ℝ) i 1) j - (1/2 : ℝ) * F (Pi.single i 1) j =
    (Pi.single (M := fun _ : ℕ => ℝ) i 1) j - (1/2 : ℝ) * (Pi.single (M := fun _ : ℕ => ℝ) (nxt i) 1) j
  rw [F_single, if_pos h]

lemma Hs_er_of_not_active (i : ℕ) (h : ¬Active i) : Hs (er i) = er i := by
  apply Subtype.ext
  funext j
  rw [Hs_apply]
  change (Pi.single (M := fun _ : ℕ => ℝ) i 1) j - (1/2 : ℝ) * F (Pi.single i 1) j = (Pi.single (M := fun _ : ℕ => ℝ) i 1) j
  rw [F_single, if_neg h]
  simp

noncomputable def imageSpan : Submodule ℝ (rapidSequences ℝ) :=
  Submodule.span ℝ (Set.range fun j => Hs (er j))

lemma Hs_er_mem (j : ℕ) : Hs (er j) ∈ imageSpan :=
  Submodule.subset_span (Set.mem_range_self j)

lemma er_mem (j : ℕ) : er j ∈ imageSpan := by
  have hoff (i : ℕ) (h : ¬Active i) : er i ∈ imageSpan := by
    rw [← Hs_er_of_not_active i h]
    exact Hs_er_mem i
  by_cases hj : Active j
  · obtain ⟨k, t, ht, rfl⟩ := hj
    have aux (r : ℕ) : ∀ t : ℕ, t+r = 2*k+2 → er (pos k t) ∈ imageSpan := by
      induction r with
      | zero =>
        intro t ht
        exact hoff _ fun h => by have := (active_pos k t).mp h; omega
      | succ r ih =>
        intro t ht
        have hn := ih (t+1) (by omega)
        rw [pos_succ] at hn
        have hmem := imageSpan.add_mem (Hs_er_mem (pos k t))
          (imageSpan.smul_mem (1/2 : ℝ) hn)
        rwa [Hs_er_of_active _ ((active_pos k t).mpr (by omega)), sub_add_cancel] at hmem
    exact aux (2*k+2-t) t (by omega)
  · exact hoff _ hj

noncomputable def ev (j : ℕ) : rapidSequences ℝ →ₗ[ℝ] ℝ :=
  (LinearMap.proj j).comp (rapidSequences ℝ).subtype

lemma ev_apply (j : ℕ) (x : rapidSequences ℝ) : ev j x = (x : ℕ → ℝ) j := rfl

noncomputable def evInf (j : ℕ) : lp (fun _ : ℕ => ℝ) ⊤ →L[ℝ] ℝ :=
  { toFun := fun x => x j
    map_add' := fun x y => by rw [lp.coeFn_add]; rfl
    map_smul' := fun c x => by rw [lp.coeFn_smul]; rfl : lp (fun _ : ℕ => ℝ) ⊤ →ₗ[ℝ] ℝ
  }.mkContinuous 1 fun x => by
    change ‖x j‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using lp.norm_apply_le_norm (by simp : (⊤ : ENNReal) ≠ 0) x j

lemma ev_continuous (j : ℕ) : Continuous (ev j) := by
  have h := ((evInf j).continuous.comp (continuous_W 0)).div_const (w j)
  convert h using 1
  funext x
  change (x : ℕ → ℝ) j = (w j ^ (0+1) * (x : ℕ → ℝ) j) / w j
  simp only [zero_add, pow_one]
  field_simp [(w_pos j).ne']

noncomputable def trunc (c : ℕ → ℝ) (m : ℕ) : rapidSequences ℝ :=
  ∑ j ∈ Finset.range m, c j • er j

lemma trunc_apply (c : ℕ → ℝ) (m j : ℕ) :
    (trunc c m : ℕ → ℝ) j = if j < m then c j else 0 := by
  change ev j (trunc c m) = _
  rw [trunc, map_sum]
  simp only [map_smul, ev_apply, er_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]

lemma trunc_Hs (c : ℕ → ℝ) (m : ℕ) :
    Hs (trunc c m) = ∑ j ∈ Finset.range m, c j • Hs (er j) := by
  rw [trunc, map_sum]
  simp only [map_smul]

noncomputable def g (j : ℕ) : ℝ := (1/2 : ℝ) ^ (j+1)

lemma g_nonneg (j : ℕ) : 0 ≤ g j := by unfold g; positivity

lemma g_summable (n : ℕ) : Summable (fun j => w j ^ n * g j) :=
  (summable_pow_mul_geometric_of_norm_lt_one n (r := (1/2 : ℝ)) (by norm_num)).comp_injective
    Nat.succ_injective

noncomputable def gvec : rapidSequences ℝ :=
  ⟨g, rapid_mem _ fun n => by
    obtain ⟨C, hC⟩ := (g_summable n).tendsto_atTop_zero.bddAbove_range
    exact ⟨C, fun j => by
      rw [Real.norm_of_nonneg (g_nonneg j)]
      exact hC ⟨j, rfl⟩⟩⟩

lemma gvec_apply (j : ℕ) : (gvec : ℕ → ℝ) j = g j := rfl

lemma gvec_mem : gvec ∈ closure (imageSpan : Set (rapidSequences ℝ)) := by
  apply mem_closure_of_tendsto (f := trunc g) (b := atTop) ?_
    (Eventually.of_forall fun m => imageSpan.sum_mem fun j _ => imageSpan.smul_mem _ (er_mem j))
  apply rapid_inducing.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro n
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (g_summable (n+1)).tendsto_atTop_zero (ε/2) (by positivity))
  filter_upwards [eventually_ge_atTop N] with m hm
  change dist (W (n+1) (trunc g m)) (W (n+1) gvec) < ε
  rw [W_dist]
  refine (lp.norm_le_of_forall_le (by positivity : 0 ≤ ε/2) (fun j => ?_)).trans_lt (by linarith)
  simp only [W_apply, Submodule.coe_sub, Pi.sub_apply, gvec_apply, trunc_apply]
  by_cases hj : j < m
  · rw [if_pos hj, sub_self, mul_zero, norm_zero]
    positivity
  · rw [if_neg hj, zero_sub, mul_neg, norm_neg]
    have h := hN j (by omega)
    rw [Real.dist_eq, sub_zero] at h
    exact h.le

lemma coeff_equation (c : ℕ → ℝ)
    (hc : Tendsto (fun m => Hs (trunc c m)) atTop (𝓝 gvec)) (j : ℕ) :
    c j - (1/2 : ℝ) * F c j = g j := by
  have hh := ((ev_continuous j).tendsto gvec).comp hc
  have he : (ev j ∘ fun m => Hs (trunc c m)) =ᶠ[atTop]
      (fun _ => c j - (1/2 : ℝ) * F c j) := by
    filter_upwards [eventually_ge_atTop (j+1)] with m hm
    simp only [Function.comp_apply, ev_apply, Hs_apply, perturb_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, F_apply, trunc_apply, if_pos (show j < m by omega),
      if_pos (show j/2 < m by omega)]
  exact tendsto_const_nhds_iff.mp (hh.congr' he)

lemma g_pos_zero (k : ℕ) : g (pos k 0) = (1/2 : ℝ) ^ (2*k+1) := by
  rw [g, pos_zero]

lemma coeff_lower (c : ℕ → ℝ)
    (hc : ∀ j, c j - (1/2 : ℝ) * F c j = g j) (k t : ℕ) (ht : t ≤ 2*k+2) :
    (1/2 : ℝ)^t * (1/2 : ℝ)^(2*k+1) ≤ c (pos k t) := by
  induction t with
  | zero =>
    have h := hc (pos k 0)
    have hnr : pos k 0 ∉ Set.range nxt := by
      rintro ⟨i, hi⟩
      rw [pos_zero] at hi
      unfold nxt at hi
      omega
    rw [F_off_range _ _ hnr, mul_zero, sub_zero, g_pos_zero] at h
    simpa only [pow_zero, one_mul] using h.ge
  | succ t ih =>
    have h := hc (pos k (t+1))
    have ha := (active_pos k t).mpr (by omega)
    rw [pos_succ, F_nxt, if_pos ha] at h
    rw [pos_succ, pow_succ]
    have hi := ih (by omega)
    nlinarith [g_nonneg (nxt (pos k t))]

lemma w_pos_chain (k t : ℕ) : (2 : ℝ)^t ≤ w (pos k t) := by
  have h : w (pos k t) = (2 * (k : ℝ) + 1) * 2^t := by
    unfold w
    rw [pos_add_one]
    push_cast
    ring
  rw [h]
  exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])

lemma bad_partial (c : ℕ → ℝ)
    (hc : ∀ j, c j - (1/2 : ℝ) * F c j = g j) (k : ℕ) :
    1 ≤ dist (W 2 (Hs (trunc c (pos k (2*k+2))))) (W 2 gvec) := by
  let t := 2*k+1
  let i := pos k t
  let j := nxt i
  have hj : pos k (2*k+2) = j := pos_succ k t
  have hi : i < j := by dsimp [j, nxt]; omega
  have ha : Active i := (active_pos k t).mpr (by dsimp [t]; omega)
  have hc' : (1/2 : ℝ)^t * (1/2 : ℝ)^t ≤ c i :=
    coeff_lower c hc k t (by dsimp [t]; omega)
  have hjv : (Hs (trunc c j) : ℕ → ℝ) j = -(1/2 : ℝ) * c i := by
    rw [Hs_apply]
    change (trunc c j : ℕ → ℝ) j - (1/2 : ℝ) * F (trunc c j : ℕ → ℝ) (nxt i) = _
    rw [F_nxt, if_pos ha, trunc_apply, if_neg (lt_irrefl j), trunc_apply, if_pos hi]
    ring
  have hw : (2 : ℝ)^t * 2 ≤ w j := by
    rw [← pow_succ, ← hj]
    exact w_pos_chain _ _
  have hp : (2 : ℝ)^t * (1/2 : ℝ)^t = 1 := by rw [← mul_pow]; norm_num
  have hcalc : 1 ≤ ((2 : ℝ)^t * 2)^2 * ((1/2 : ℝ) * ((1/2)^t * (1/2)^t)) := by
    calc
      1 ≤ (2 : ℝ) := by norm_num
      _ = 2 * (((2 : ℝ)^t * (1/2 : ℝ)^t)^2) := by rw [hp]; norm_num
      _ = _ := by ring
  rw [hj, W_dist]
  refine hcalc.trans ((mul_le_mul_of_nonneg (pow_le_pow_left₀ (by positivity) hw 2) ?_
    (by positivity) (norm_nonneg _)).trans (weight_norm 2 (Hs (trunc c j) - gvec) j))
  rw [Submodule.coe_sub, Pi.sub_apply, hjv, gvec_apply, Real.norm_eq_abs]
  calc
    _ ≤ (1/2 : ℝ) * c i := mul_le_mul_of_nonneg_left hc' (by norm_num)
    _ ≤ - (-(1/2 : ℝ) * c i - g j) := by linarith [g_nonneg j]
    _ ≤ _ := neg_le_abs _

lemma not_basic : ¬IsBasicSequence (fun j => Hs (er j)) := by
  intro h
  obtain ⟨c, hc, _⟩ := h gvec gvec_mem
  have hconv : Tendsto (fun m => Hs (trunc c m)) atTop (𝓝 gvec) := by
    simpa only [trunc_Hs] using hc
  have heq := coeff_equation c hconv
  have hw := (continuous_W 1).tendsto gvec |>.comp hconv
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hw 1 zero_lt_one)
  have hN' : N ≤ pos N (2*N+2) := by
    have hp := pos_add_one N (2*N+2)
    have hh : (2*N+1)*1 ≤ (2*N+1)*2^(2*N+2) :=
      Nat.mul_le_mul_left _ (Nat.two_pow_pos _)
    omega
  exact (not_lt_of_ge (bad_partial c heq N)) (hN _ hN')

lemma compatible_rapid (x : rapidSequences ℝ) :
    rapidToDual ℝ (Hs x) = Hd (rapidToDual ℝ x) := by
  apply Subtype.ext
  funext j
  exact (Hs_apply x j).trans (Hd_apply (rapidToDual ℝ x) j).symm

lemma compatible_two (x : squareSummable ℝ) :
    squareSummableToDual ℝ (H₂ x) = Hd (squareSummableToDual ℝ x) := by
  apply Subtype.ext
  funext j
  exact (H₂_apply x j).trans (Hd_apply (squareSummableToDual ℝ x) j).symm

lemma unit_inclusions (j : ℕ) :
    squareSummableToDual ℝ (lp.single 2 j 1) = rapidToDual ℝ (er j) := by
  apply Subtype.ext
  funext i
  exact lp.single_apply (E := fun _ : ℕ => ℝ) 2 j 1 i

end OMA.Mo234932

open OMA.S_mo_234932 OMA.Mo234932 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234932.main) := by
  intro h
  obtain ⟨u, hu, hb⟩ := h ℝ Hd ⟨Hs, compatible_rapid⟩ Hd_continuous ⟨H₂, compatible_two⟩
  have hu' : u = fun j => Hs (er j) := by
    funext j
    apply Subtype.ext
    have hh := hu j
    rw [unit_inclusions, ← compatible_rapid] at hh
    exact congrArg (fun y : polynomialGrowthSequences ℝ => (y : ℕ → ℝ)) hh
  exact not_basic (hu' ▸ hb)
