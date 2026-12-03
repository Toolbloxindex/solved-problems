import OMAStatements.S_mo_284613

open MeasureTheory Set Function
open scoped FourierTransform Convolution ENNReal NNReal BigOperators

namespace OMA.Mo284613

def shift (a : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := fun x => f (x - a)

def comb (d : ℕ) (c : ℕ → ℂ) (b : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => b
  | n + 1 => fun x => ∑ j ∈ Finset.range d, c j * shift ((j : ℝ) * 5 ^ n) (comb d c b n) x

lemma comb_support {d : ℕ} (hd : d ≤ 5) {b : ℝ → ℂ}
    (hb : ∀ x ∉ Ico (0 : ℝ) 1, b x = 0) (c : ℕ → ℂ) (n : ℕ) :
    ∀ x ∉ Ico (0 : ℝ) (5 ^ n), comb d c b n x = 0 := by
  induction n with
  | zero => simpa [comb] using hb
  | succ n ih =>
    intro x hx
    simp only [comb]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [shift, ih, mul_zero]
    intro h
    have hj₀ : (0 : ℝ) ≤ j := by positivity
    have hj₁ : (j : ℝ) + 1 ≤ 5 := by exact_mod_cast (show j + 1 ≤ 5 by omega)
    have hpow : (0 : ℝ) < 5 ^ n := by positivity
    apply hx
    rw [mem_Ico, pow_succ]
    constructor
    · nlinarith [h.1, mul_nonneg hj₀ hpow.le]
    · nlinarith [h.2, mul_le_mul_of_nonneg_right hj₁ hpow.le]

noncomputable def radius (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ ((n + 4) ^ 2)

def mask (r : ℝ) : ℕ → Set ℝ
  | 0 => Icc 0 r
  | n + 1 => mask r n ∪ (fun x => x - (5 : ℝ)^n) ⁻¹' mask r n

def block (n : ℕ) : Set ℝ := (fun x => x - (5 : ℝ)^n) ⁻¹' mask (radius n) n

def exampleSet : Set ℝ := ⋃ n : ℕ, block n

lemma measurable_mask (r : ℝ) (n : ℕ) : MeasurableSet (mask r n) := by
  induction n with
  | zero => exact measurableSet_Icc
  | succ n ih => exact ih.union (ih.preimage (by fun_prop))

lemma measurable_block (n : ℕ) : MeasurableSet (block n) :=
  (measurable_mask _ _).preimage (by fun_prop)

lemma measurable_exampleSet : MeasurableSet exampleSet :=
  MeasurableSet.iUnion measurable_block

lemma radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

lemma radius_lt_one (n : ℕ) : radius n < 1 := by
  unfold radius
  apply pow_lt_one₀ (by norm_num) (by norm_num)
  positivity

lemma mask_subset (r : ℝ) (hr : r < 1) (n : ℕ) :
    mask r n ⊆ Ico (0 : ℝ) (5 ^ n) := by
  induction n with
  | zero =>
    intro x hx
    exact ⟨hx.1, by simpa using hx.2.trans_lt hr⟩
  | succ n ih =>
    intro x hx
    have hp : (0 : ℝ) < 5 ^ n := by positivity
    rw [mask, mem_union] at hx
    rw [mem_Ico, pow_succ]
    rcases hx with hx | hx
    · have h := ih hx
      exact ⟨h.1, by linarith [h.2]⟩
    · have h := ih hx
      exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma block_subset (n : ℕ) :
    block n ⊆ Ico ((5 : ℝ) ^ n) (2 * 5 ^ n) := by
  intro x hx
  have h := mask_subset _ (radius_lt_one n) n hx
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma ranges_disjoint (m n : ℕ) (h : m ≠ n) :
    Disjoint (Ico ((5 : ℝ)^m) (2 * 5 ^ m)) (Ico (5 ^ n) (2 * 5 ^ n)) := by
  wlog hm : m < n generalizing m n
  · exact (this n m h.symm (by omega)).symm
  have hpow : (5 : ℝ) ^ (m + 1) ≤ 5 ^ n :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : (0 : ℝ) < 5 ^ m := by positivity
  rw [pow_succ] at hpow
  exact disjoint_left.mpr fun x hx hy => by linarith [hx.2, hy.1]

def translateME (a : ℝ) : ℝ ≃ᵐ ℝ where
  toFun := fun x => x - a
  invFun := fun x => x + a
  left_inv := by intro x; simp
  right_inv := by intro x; simp
  measurable_toFun := measurable_id.sub measurable_const
  measurable_invFun := measurable_id.add measurable_const

lemma translateME_apply (a x : ℝ) : translateME a x = x - a := rfl

lemma shift_preserving (a : ℝ) : MeasurePreserving (translateME a) volume volume :=
  measurePreserving_sub_right volume a

lemma shift_volume (a : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    volume ((fun x => x - a) ⁻¹' s) = volume s :=
  (shift_preserving a).measure_preimage hs.nullMeasurableSet

lemma integrable_comp_preserving {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {g : ℝ → ℝ} (hf : Integrable f) (hg : MeasurePreserving g volume volume) :
    Integrable (f ∘ g) :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving hg)

lemma mask_volume (r : ℝ) (n : ℕ) : volume (mask r n) ≤ 2 ^ n * ENNReal.ofReal r := by
  induction n with
  | zero => simp [mask, Real.volume_Icc]
  | succ n ih =>
    rw [mask]
    calc
      _ ≤ volume (mask r n) + volume ((fun x => x - (5 : ℝ)^n) ⁻¹' mask r n) :=
        measure_union_le _ _
      _ = volume (mask r n) + volume (mask r n) := by
        rw [shift_volume _ (measurable_mask r n)]
      _ ≤ _ := by
        rw [pow_succ, mul_assoc, two_mul, mul_add]
        exact add_le_add ih ih

lemma block_volume (n : ℕ) : volume (block n) ≤ ENNReal.ofReal ((5 : ℝ)^n * radius n) := by
  unfold block
  rw [shift_volume _ (measurable_mask _ _)]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 5)]
  rw [ENNReal.ofReal_ofNat]
  refine (mask_volume _ _).trans ?_
  gcongr
  norm_num

theorem finite_exampleSet : volume exampleSet < ⊤ := by
  have hb (n : ℕ) : (5 : ℝ)^n * radius n ≤ (1 / 2 : ℝ)^n := by
    have hn : 4 * n ≤ (n + 4)^2 := by nlinarith
    have h : (1 / 2 : ℝ) ^ ((n + 4)^2) ≤ (1 / 2 : ℝ) ^ (4*n) := by
      rw [← Nat.sub_add_cancel hn, pow_add]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    rw [pow_mul] at h
    unfold radius
    calc
      _ ≤ (5 : ℝ)^n * ((1 / 2 : ℝ)^4)^n := mul_le_mul_of_nonneg_left h (by positivity)
      _ = ((5 : ℝ) * (1 / 2)^4)^n := by rw [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _
  calc
    _ ≤ ∑' n, volume (block n) := measure_iUnion_le _
    _ ≤ ∑' n, (ENNReal.ofReal (1 / 2 : ℝ))^n := ENNReal.tsum_le_tsum (fun n =>
      (block_volume n).trans (by
        rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact ENNReal.ofReal_le_ofReal (hb n)))
    _ < ⊤ := by
      rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
      exact tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr (by norm_num))

def coeff (t : ℂ) (j : ℕ) : ℂ := if j = 0 then 1 else if j = 1 then 1 else t

def sqCoeff (t : ℂ) (j : ℕ) : ℂ :=
  if j = 0 then 1 else if j = 1 then 2 else if j = 2 then 1 + 2 * t
  else if j = 3 then 2 * t else t ^ 2

lemma comb_three (t : ℂ) (b : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    comb 3 (coeff t) b (n + 1) x =
      comb 3 (coeff t) b n x + comb 3 (coeff t) b n (x - 5 ^ n) +
      t * comb 3 (coeff t) b n (x - 2 * 5 ^ n) := by
  simp [comb, Finset.sum_range_succ, coeff, shift]

lemma comb_mask {r : ℝ} (hr : r < 1) {b : ℝ → ℂ}
    (hb : ∀ x ∉ Icc (0 : ℝ) r, b x = 0) (t : ℂ) (n : ℕ) :
    (mask r n).indicator (comb 3 (coeff t) b n) = comb 3 (coeff 0) b n := by
  have hb' : ∀ x ∉ Ico (0 : ℝ) 1, b x = 0 := by
    intro x hx
    apply hb
    intro hm
    exact hx ⟨hm.1, hm.2.trans_lt hr⟩
  induction n with
  | zero =>
    ext x
    by_cases h : x ∈ Icc (0 : ℝ) r
    · simp [comb, mask, h]
    · simp [comb, mask, h, hb _ h]
  | succ n ih =>
    ext x
    have hl := congrFun ih x
    have hh := congrFun ih (x - (5 : ℝ) ^ n)
    have hpow : (0 : ℝ) < 5 ^ n := by positivity
    have hz := comb_support (by decide : 3 ≤ 5) hb' (coeff t) n
    rw [mask, comb_three]
    by_cases h₀ : x ∈ mask r n
    · have hp := mask_subset r hr n h₀
      have h₁ : x - (5 : ℝ)^n ∉ mask r n := fun h =>
        (not_le_of_gt (by linarith [hp.2])) (mask_subset r hr n h).1
      have h₁' : x - (5 : ℝ)^n ∉ Ico (0 : ℝ) (5 ^ n) := fun h => by
        linarith [h.1, hp.2]
      have h₂' : x - 2 * (5 : ℝ)^n ∉ Ico (0 : ℝ) (5 ^ n) := fun h => by
        linarith [h.1, hp.2]
      simp only [indicator_of_mem h₀] at hl
      simp only [indicator_of_notMem h₁] at hh
      rw [indicator_of_mem (show x ∈ mask r n ∪ (fun y => y - (5 : ℝ)^n) ⁻¹' mask r n from Or.inl h₀), comb_three]
      simp [← hl, ← hh, hz _ h₁', hz _ h₂']
    · by_cases h₁ : x - (5 : ℝ)^n ∈ mask r n
      · have hp := mask_subset r hr n h₁
        have h₀' : x ∉ Ico (0 : ℝ) (5 ^ n) := fun h => by linarith [h.2, hp.1]
        have h₂' : x - 2 * (5 : ℝ)^n ∉ Ico (0 : ℝ) (5 ^ n) := fun h => by
          linarith [h.1, hp.2]
        simp only [indicator_of_notMem h₀] at hl
        simp only [indicator_of_mem h₁] at hh
        rw [indicator_of_mem (show x ∈ mask r n ∪ (fun y => y - (5 : ℝ)^n) ⁻¹' mask r n from Or.inr h₁), comb_three]
        simp [← hl, ← hh, hz _ h₀', hz _ h₂']
      · have hn : x ∉ mask r n ∪ (fun y => y - (5 : ℝ)^n) ⁻¹' mask r n :=
          not_or.mpr ⟨h₀, h₁⟩
        simp only [indicator_of_notMem h₀] at hl
        simp only [indicator_of_notMem h₁] at hh
        simp [indicator_of_notMem hn, ← hl, ← hh]

lemma exampleSet_indicator {f : ℝ → ℂ} {n : ℕ}
    (hf : ∀ x ∉ Ico (0 : ℝ) (5 ^ n), f x = 0) :
    exampleSet.indicator (shift ((5 : ℝ)^n) f) =
      shift ((5 : ℝ)^n) ((mask (radius n) n).indicator f) := by
  ext x
  by_cases hx : x ∈ Ico ((5 : ℝ)^n) (2 * 5 ^ n)
  · have hm : x ∈ exampleSet ↔ x ∈ block n := by
      constructor
      · intro h
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
        by_cases he : m = n
        · rwa [he] at hm
        · exact False.elim (disjoint_left.mp (ranges_disjoint m n he) (block_subset m hm) hx)
      · exact fun h => Set.mem_iUnion.mpr ⟨n, h⟩
    by_cases h : x ∈ block n
    · rw [indicator_of_mem (hm.mpr h)]
      exact (indicator_of_mem h _).symm
    · rw [indicator_of_notMem (fun a => h (hm.mp a))]
      exact (indicator_of_notMem h (shift ((5 : ℝ)^n) f)).symm
  · have hx' : x - (5 : ℝ)^n ∉ Ico (0 : ℝ) (5 ^ n) := by
      intro h
      exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
    by_cases he : x ∈ exampleSet <;>
      by_cases hm : x - (5 : ℝ)^n ∈ mask (radius n) n <;> simp [he, hm, shift, hf _ hx']

lemma shift_integrable {f : ℝ → ℂ} (hf : Integrable f) (a : ℝ) :
    Integrable (shift a f) :=
  integrable_comp_preserving hf (shift_preserving a)

lemma comb_integrable (d : ℕ) (c : ℕ → ℂ) {b : ℝ → ℂ} (hb : Integrable b) (n : ℕ) :
    Integrable (comb d c b n) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    change Integrable (fun x => ∑ j ∈ Finset.range d, c j * shift ((j : ℝ) * 5 ^ n)
      (comb d c b n) x)
    exact integrable_finsetSum _ (fun j _ => (shift_integrable ih _).const_mul _)

lemma comb_continuous (d : ℕ) (c : ℕ → ℂ) {b : ℝ → ℂ} (hb : Continuous b) (n : ℕ) :
    Continuous (comb d c b n) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    change Continuous (fun x => ∑ j ∈ Finset.range d, c j * comb d c b n (x - (j : ℝ) * 5 ^ n))
    fun_prop

lemma shifted_range {f : ℝ → ℂ} {P : ℝ}
    (hf : ∀ x ∉ Ico (0 : ℝ) P, f x = 0) {j : ℕ} {x : ℝ}
    (hx : shift ((j : ℝ) * P) f x ≠ 0) :
    x ∈ Ico ((j : ℝ) * P) (((j : ℝ) + 1) * P) := by
  have hh : x - (j : ℝ) * P ∈ Ico (0 : ℝ) P := by
    by_contra hn
    exact hx (hf _ hn)
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

lemma digit_ranges_disjoint (P : ℝ) (hP : 0 ≤ P) (j k : ℕ) (hjk : j ≠ k) :
    Disjoint (Ico ((j : ℝ) * P) (((j : ℝ) + 1) * P))
      (Ico ((k : ℝ) * P) (((k : ℝ) + 1) * P)) := by
  wlog h : j < k generalizing j k
  · exact (this k j hjk.symm (by omega)).symm
  have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast (show j + 1 ≤ k by omega)
  exact disjoint_left.mpr fun x hx hy =>
    (not_lt_of_ge ((mul_le_mul_of_nonneg_right h' hP).trans hy.1)) hx.2

lemma sum_disjoint_sq {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → f j = 0 ∨ f k = 0) :
    ‖∑ j ∈ s, f j‖ ^ 2 = ∑ j ∈ s, ‖f j‖ ^ 2 := by
  classical
  by_cases hn : ∃ j ∈ s, f j ≠ 0
  · obtain ⟨j, hj, hj'⟩ := hn
    have hz (k : ι) (hk : k ∈ s) (hkj : k ≠ j) : f k = 0 :=
      (h k hk j hj hkj).resolve_right hj'
    rw [Finset.sum_eq_single_of_mem j hj hz,
      Finset.sum_eq_single_of_mem j hj (fun k hk hkj => by simp [hz k hk hkj])]
  · have hz (j : ι) (hj : j ∈ s) : f j = 0 := by
      by_contra hz
      exact hn ⟨j, hj, hz⟩
    rw [Finset.sum_eq_zero hz, Finset.sum_eq_zero (fun j hj => by simp [hz j hj])]
    simp

lemma comb_energy {d : ℕ} (hd : d ≤ 5) (c : ℕ → ℂ) {b : ℝ → ℂ}
    (hb : ∀ x ∉ Ico (0 : ℝ) 1, b x = 0)
    (hi : Integrable (fun x => ‖b x‖ ^ 2)) (n : ℕ) :
    Integrable (fun x => ‖comb d c b n x‖ ^ 2) ∧
      (∫ x, ‖comb d c b n x‖ ^ 2) =
        (∑ j ∈ Finset.range d, ‖c j‖ ^ 2) ^ n * ∫ x, ‖b x‖ ^ 2 := by
  induction n with
  | zero => simpa [comb] using hi
  | succ n ih =>
    let P : ℝ := 5 ^ n
    let F (j : ℕ) (x : ℝ) : ℂ := c j * shift ((j : ℝ) * P) (comb d c b n) x
    have hs : ∀ x, ‖comb d c b (n + 1) x‖ ^ 2 =
        ∑ j ∈ Finset.range d, ‖F j x‖ ^ 2 := by
      intro x
      apply sum_disjoint_sq
      intro j hj k hk hjk
      by_contra h
      push Not at h
      have hh := comb_support hd hb c n
      exact (disjoint_left.mp (digit_ranges_disjoint P (by dsimp [P]; positivity) j k hjk))
        (shifted_range hh (right_ne_zero_of_mul h.1))
        (shifted_range hh (right_ne_zero_of_mul h.2))
    have hj (j : ℕ) : Integrable (fun x => ‖F j x‖ ^ 2) := by
      simpa only [F, shift, norm_mul, mul_pow, Function.comp_apply, translateME_apply] using
        (integrable_comp_preserving ih.1 (shift_preserving ((j : ℝ) * P))).const_mul (‖c j‖ ^ 2)
    simp_rw [hs]
    refine ⟨integrable_finsetSum _ (fun j _ => hj j), ?_⟩
    rw [integral_finsetSum _ (fun j _ => hj j)]
    simp only [F, shift, norm_mul, mul_pow, integral_const_mul]
    have hr (j : ℕ) : (∫ x, ‖comb d c b n (x - (j : ℝ) * P)‖ ^ 2) =
        ∫ x, ‖comb d c b n x‖ ^ 2 :=
      (shift_preserving ((j : ℝ) * P)).integral_comp' (fun x => ‖comb d c b n x‖ ^ 2)
    simp_rw [hr, ih.2]
    rw [← Finset.sum_mul, pow_succ]
    ring

abbrev Line := EuclideanSpace ℝ (Fin 1)

noncomputable def coord : Line ≃ᵐ ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)

lemma coord_preserving : MeasurePreserving coord volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

lemma pullback_volume :
    volume (coord ⁻¹' exampleSet) < ⊤ := by
  rw [coord_preserving.measure_preimage measurable_exampleSet.nullMeasurableSet]
  exact finite_exampleSet

lemma coord_apply (x : Line) : coord x = x 0 := rfl

lemma coord_sub (x y : Line) : coord (x - y) = coord x - coord y := rfl

lemma coord_inner (x y : Line) : inner ℝ x y = coord x * coord y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_one, coord_apply, mul_comm]

lemma fourier_coord (f : ℝ → ℂ) :
    𝓕 (f ∘ coord) = (𝓕 f) ∘ coord := by
  ext x
  rw [Function.comp_apply, Real.fourier_eq, Real.fourier_real_eq]
  simp_rw [coord_inner, Function.comp_apply]
  exact coord_preserving.integral_comp' (fun y : ℝ => 𝐞 (-(y * coord x)) • f y)

noncomputable abbrev cmul := ContinuousLinearMap.mul ℝ ℂ

lemma convolution_coord (f g : ℝ → ℂ) :
    ((f ∘ coord) ⋆[cmul, volume] (g ∘ coord)) = (f ⋆[cmul, volume] g) ∘ coord := by
  ext x
  simp only [Function.comp_apply, convolution_def, coord_sub]
  exact coord_preserving.integral_comp' (fun y : ℝ => cmul (f y) (g (coord x - y)))

noncomputable def phase (x ξ : ℝ) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * x * ξ) : ℂ) * Complex.I)

lemma phase_add (x y ξ : ℝ) : phase (x + y) ξ = phase x ξ * phase y ξ := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

lemma phase_zero (ξ : ℝ) : phase 0 ξ = 1 := by simp [phase]

lemma phase_norm (x ξ : ℝ) : ‖phase x ξ‖ = 1 := by simp [phase, Complex.norm_exp, Complex.mul_re]

lemma phase_nsmul (j : ℕ) (x ξ : ℝ) : phase ((j : ℝ) * x) ξ = phase x ξ ^ j := by
  induction j with
  | zero => simp [phase_zero]
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, phase_add, ih, pow_succ]

lemma fourier_integral (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ x, phase x ξ * f x := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  change Complex.exp ((↑(-2 * Real.pi * (ξ * x)) : ℂ) * Complex.I) * f x =
    phase x ξ * f x
  rw [phase, show -2 * Real.pi * (ξ * x) = -2 * Real.pi * x * ξ by ring]

lemma phase_integrable {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    Integrable (fun x => phase x ξ * f x) := by
  refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (show Continuous (fun x => phase x ξ) by unfold phase; fun_prop).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  · simp [norm_mul, phase_norm]

lemma fourier_shift (a : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (shift a f) ξ = phase a ξ * 𝓕 f ξ := by
  rw [fourier_integral, fourier_integral, ← integral_const_mul]
  rw [← (shift_preserving a).integral_comp' (fun y => phase a ξ * (phase y ξ * f y))]
  apply integral_congr_ae
  filter_upwards [] with x
  have he : a + (x - a) = x := by ring
  change phase x ξ * f (x - a) = phase a ξ * (phase (x - a) ξ * f (x - a))
  rw [← mul_assoc, ← phase_add, he]

lemma fourier_comb_succ (d : ℕ) (c : ℕ → ℂ) {b : ℝ → ℂ} (hb : Integrable b)
    (n : ℕ) (ξ : ℝ) :
    𝓕 (comb d c b (n + 1)) ξ =
      (∑ j ∈ Finset.range d, c j * phase ((j : ℝ) * 5 ^ n) ξ) * 𝓕 (comb d c b n) ξ := by
  rw [fourier_integral]
  change (∫ x, phase x ξ * ∑ j ∈ Finset.range d, c j * shift ((j : ℝ) * 5 ^ n)
    (comb d c b n) x) = _
  simp_rw [Finset.mul_sum, mul_left_comm (phase _ _) (c _)]
  rw [integral_finsetSum]
  · simp only [← mul_assoc, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    simp_rw [mul_assoc, integral_const_mul, ← fourier_integral, fourier_shift]
  · exact fun j _ =>
      ((phase_integrable (shift_integrable (comb_integrable d c hb n) _) ξ)).const_mul _

lemma fourier_comb_sq (t : ℂ) {b B : ℝ → ℂ} (hb : Integrable b) (hB : Integrable B)
    (h : ∀ ξ, 𝓕 B ξ = (𝓕 b ξ) ^ 2) (n : ℕ) (ξ : ℝ) :
    𝓕 (comb 5 (sqCoeff t) B n) ξ = (𝓕 (comb 3 (coeff t) b n) ξ) ^ 2 := by
  induction n with
  | zero => exact h ξ
  | succ n ih =>
    rw [fourier_comb_succ 5 (sqCoeff t) hB, fourier_comb_succ 3 (coeff t) hb, ih]
    simp_rw [phase_nsmul]
    simp [Finset.sum_range_succ, sqCoeff, coeff]
    ring

noncomputable def ind (s : Set ℝ) : ℝ → ℂ := s.indicator fun _ => 1

lemma phase_ind (s : Set ℝ) (ξ : ℝ) :
    (fun x => phase x ξ * ind s x) = s.indicator (fun x => phase x ξ) := by
  ext x
  by_cases hx : x ∈ s <;> simp [ind, hx]

lemma ind_integrable {s : Set ℝ} (hs : MeasurableSet s) (hv : volume s < ⊤) :
    Integrable (ind s) := by
  apply integrable_indicator_iff hs |>.mpr
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict s) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hv⟩
  exact integrable_const _

lemma norm_fourier_ind_mass {s : Set ℝ} (hs : MeasurableSet s) (ξ : ℝ) :
    ‖𝓕 (ind s) ξ‖ ≤ (volume s).toReal := by
  rw [fourier_integral]
  calc
    _ ≤ ∫ x, ‖phase x ξ * ind s x‖ := norm_integral_le_integral_norm _
    _ = _ := by
      simp only [norm_mul, phase_norm, one_mul, ind, norm_indicator_eq_indicator_norm,
        norm_one, integral_indicator hs, integral_const, smul_eq_mul, mul_one,
        Measure.restrict_apply_univ, measureReal_def]

lemma norm_fourier_interval_mass {r : ℝ} (hr : 0 ≤ r) (ξ : ℝ) :
    ‖𝓕 (ind (Icc 0 r)) ξ‖ ≤ r := by
  simpa [Real.volume_Icc, ENNReal.toReal_ofReal hr] using
    norm_fourier_ind_mass (measurableSet_Icc (a := (0 : ℝ)) (b := r)) ξ

lemma norm_fourier_interval_decay {r : ℝ} (hr : 0 ≤ r) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 (ind (Icc 0 r)) ξ‖ ≤ |ξ|⁻¹ := by
  let c : ℂ := (↑(-2 * Real.pi * ξ) : ℂ) * Complex.I
  have hc : ‖c‖ = 2 * Real.pi * |ξ| := by
    simp [c, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg Real.pi_pos.le]
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    have hp : 0 < 2 * Real.pi * |ξ| := by positivity
    linarith
  have he (x : ℝ) : phase x ξ = Complex.exp (c * (x : ℂ)) := by
    unfold phase c
    push_cast
    ring_nf
  have hd (x : ℝ) :
      HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x := by
    have h₀ : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x :=
      Complex.ofRealCLM.hasDerivAt
    simpa [hc0] using ((h₀.const_mul c).cexp.div_const c)
  have heq : 𝓕 (ind (Icc 0 r)) ξ = (phase r ξ - 1) / c := by
    rw [fourier_integral]
    rw [phase_ind]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hr]
    simp_rw [he]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)]
    · simp [sub_div]
    · exact (by fun_prop : Continuous (fun x : ℝ => Complex.exp (c * (x : ℂ)))).intervalIntegrable _ _
  rw [heq, norm_div, hc]
  calc
    _ ≤ (1 + 1) / (2 * Real.pi * |ξ|) := by
      gcongr
      simpa only [phase_norm, norm_one] using norm_sub_le (phase r ξ) (1 : ℂ)
    _ ≤ |ξ|⁻¹ := by
      have ha := abs_pos.mpr hξ
      rw [← one_div, div_le_div_iff₀ (by positivity) ha]
      nlinarith [mul_nonneg ha.le (show 0 ≤ Real.pi - 1 by linarith [Real.pi_gt_three])]

lemma mask_ind_shift (r : ℝ) (hr : r < 1) (n : ℕ) :
    ind (mask r (n+1)) = fun x =>
      ind (mask r n) x + shift ((5 : ℝ)^n) (ind (mask r n)) x := by
  ext x
  by_cases h₁ : x ∈ mask r n <;> by_cases h₂ : x - (5 : ℝ)^n ∈ mask r n
  · have a := (mask_subset r hr n h₁).2
    have b := (mask_subset r hr n h₂).1
    exfalso
    linarith
  all_goals simp [ind, mask, shift, h₁, h₂]

lemma norm_fourier_mask {r : ℝ} (hr : r < 1) (n : ℕ) (ξ : ℝ) :
    ‖𝓕 (ind (mask r n)) ξ‖ ≤ (2 : ℝ)^n * ‖𝓕 (ind (Icc 0 r)) ξ‖ := by
  induction n with
  | zero => simp [mask]
  | succ n ih =>
    have hi : Integrable (ind (mask r n)) :=
      ind_integrable (measurable_mask _ _) ((mask_volume r n).trans_lt (by finiteness))
    rw [mask_ind_shift r hr n, fourier_integral]
    simp_rw [mul_add]
    rw [integral_add (phase_integrable hi ξ) (phase_integrable (shift_integrable hi _) ξ),
      ← fourier_integral, ← fourier_integral, fourier_shift]
    calc
      _ ≤ ‖𝓕 (ind (mask r n)) ξ‖ + ‖phase ((5 : ℝ)^n) ξ * 𝓕 (ind (mask r n)) ξ‖ :=
        norm_add_le _ _
      _ ≤ _ := by
        simp only [norm_mul, phase_norm, one_mul, pow_succ]
        linarith

lemma fourier_inv_neg (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕⁻ f ξ = 𝓕 f (-ξ) := by
  rw [Real.fourierInv_eq, Real.fourier_eq]
  simp

lemma indicator_exampleSet_coord :
    (coord ⁻¹' exampleSet).indicator (fun _ => (1 : ℂ)) = ind exampleSet ∘ coord := by
  ext x
  by_cases hx : coord x ∈ exampleSet <;> simp [ind, hx]

noncomputable abbrev realBilin : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ

lemma realBilin_cont : Continuous (fun p : ℝ × ℝ => realBilin p.1 p.2) := by
  change Continuous (fun p : ℝ × ℝ => p.1 * p.2)
  fun_prop

lemma fourier_real_vector (f : ℝ → ℂ) :
    𝓕 f = VectorFourier.fourierIntegral 𝐞 volume realBilin f := by
  ext ξ
  rw [Real.fourier_real_eq, VectorFourier.fourierIntegral] <;> rfl

lemma fourier_real_vector_flip (f : ℝ → ℂ) :
    𝓕 f = VectorFourier.fourierIntegral 𝐞 volume realBilin.flip f := by
  ext ξ
  rw [Real.fourier_real_eq, VectorFourier.fourierIntegral]
  apply integral_congr_ae
  filter_upwards [] with x
  change 𝐞 (-(x * ξ)) • f x = 𝐞 (-(ξ * x)) • f x
  rw [mul_comm x ξ]

lemma fourier_real_continuous {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) := by
  rw [fourier_real_vector]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar realBilin_cont hf

lemma fourier_swap {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕 f x * g x) = ∫ x, f x * 𝓕 g x := by
  rw [fourier_real_vector f, fourier_real_vector_flip g]
  simpa only [smul_eq_mul] using
    VectorFourier.integral_fourierIntegral_smul_eq_flip
      Real.continuous_fourierChar realBilin_cont hf hg

def negME : ℝ ≃ᵐ ℝ where
  toFun := fun x => -x
  invFun := fun x => -x
  left_inv := neg_neg
  right_inv := neg_neg
  measurable_toFun := measurable_id.neg
  measurable_invFun := measurable_id.neg

noncomputable def negIso : ℝ ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := neg_neg
      right_inv := neg_neg
      map_add' := neg_add
      map_smul' := fun c x => smul_neg c x |>.symm }
  norm_map' := norm_neg

lemma neg_preserving : MeasurePreserving negME volume volume :=
  negIso.measurePreserving

lemma pointwise_fourier_projection {A : Set ℝ} (hA : MeasurableSet A)
    (hAv : volume A < ⊤) {f : ℝ → ℂ} (hfc : Continuous f)
    (hf : Integrable f) (hF : Integrable (𝓕 f)) :
    ((𝓕 f) ⋆[cmul, volume] (𝓕 (ind A))) = 𝓕 (A.indicator f) := by
  ext x
  let G : ℝ → ℂ := fun y => phase y x * ind A y
  have hG : Integrable G := phase_integrable (ind_integrable hA hAv) x
  have he (t : ℝ) : 𝓕 (ind A) (x - t) = 𝓕⁻ G t := by
    rw [fourier_inv_neg, fourier_integral, fourier_integral]
    apply integral_congr_ae
    filter_upwards [] with y
    have hh : phase y (x - t) = phase y (-t) * phase y x := by
      unfold phase
      rw [← Complex.exp_add]
      push_cast
      congr 1
      ring
    simp [G, hh, mul_assoc]
  simp only [convolution_def, ContinuousLinearMap.mul_apply', he]
  calc
    _ = ∫ t, 𝓕 G t * 𝓕 f (-t) := by
      rw [← neg_preserving.integral_comp' (fun t => 𝓕 f t * 𝓕⁻ G t)]
      apply integral_congr_ae
      filter_upwards [] with t
      change 𝓕 f (-t) * 𝓕⁻ G (-t) = _
      rw [fourier_inv_neg, neg_neg, mul_comm]
    _ = ∫ y, G y * 𝓕⁻ (𝓕 f) y := by
      rw [Real.fourierInv_eq_fourier_comp_neg]
      exact fourier_swap hG (integrable_comp_preserving hF neg_preserving)
    _ = _ := by
      rw [hfc.fourierInv_fourier_eq hf hF, fourier_integral]
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : y ∈ A <;> simp [G, ind, hy, mul_comm]

lemma block_pairwise : Pairwise (Disjoint on block) := by
  intro m n h
  exact (ranges_disjoint m n h).mono (block_subset m) (block_subset n)

lemma fourier_exampleSet_series (ξ : ℝ) :
    𝓕 (ind exampleSet) ξ = ∑' n, 𝓕 (ind (block n)) ξ := by
  simp_rw [fourier_integral, phase_ind]
  rw [integral_indicator measurable_exampleSet]
  simp_rw [integral_indicator (measurable_block _)]
  exact integral_iUnion measurable_block block_pairwise
    (by
      have h := phase_integrable (ind_integrable measurable_exampleSet finite_exampleSet) ξ
      apply (integrable_indicator_iff measurable_exampleSet).mp
      rwa [phase_ind] at h)

lemma norm_fourier_block {n : ℕ} (ξ : ℝ) :
    ‖𝓕 (ind (block n)) ξ‖ ≤ (2 : ℝ)^n * ‖𝓕 (ind (Icc 0 (radius n))) ξ‖ := by
  change ‖𝓕 (shift ((5 : ℝ)^n) (ind (mask (radius n) n))) ξ‖ ≤ _
  rw [fourier_shift, norm_mul, phase_norm, one_mul]
  exact norm_fourier_mask (radius_lt_one n) n ξ

lemma min_rpow_bound {a b v β : ℝ} (hv : 0 ≤ v) (ha : v ≤ a) (hb : v ≤ b)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) : v ≤ a ^ β * b ^ (1 - β) := by
  have ha₀ : 0 ≤ a := hv.trans ha
  have hb₀ : 0 ≤ b := hv.trans hb
  by_cases hn : v = 0
  · rw [hn]
    exact mul_nonneg (Real.rpow_nonneg ha₀ _) (Real.rpow_nonneg hb₀ _)
  have hp := lt_of_le_of_ne hv (Ne.symm hn)
  have he : v = v ^ β * v ^ (1 - β) := by
    rw [← Real.rpow_add hp, show β + (1 - β) = 1 by ring, Real.rpow_one]
  calc
    v = v ^ β * v ^ (1 - β) := he
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hv ha hβ)
      (Real.rpow_le_rpow hv hb (sub_nonneg.mpr hβ')) (Real.rpow_nonneg hv _) (Real.rpow_nonneg ha₀ _)

lemma summable_radii {β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℕ => (2 : ℝ)^n * radius n ^ β) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / β)
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun n =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (radius_pos _).le _)) (fun n => ?_)
    ((summable_nat_add_iff N).mpr (summable_geometric_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)))
  let m := n + N
  change (2 : ℝ)^m * radius m ^ β ≤ (1 / 2 : ℝ)^m
  have hm : 2 ≤ (m : ℝ) * β := by
    have hh := (div_lt_iff₀ hβ).mp hN
    exact hh.le.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show N ≤ m by dsimp [m]; omega)) hβ.le)
  have hcast : ((m : ℝ) + 4)^2 * β ≥ (2 : ℝ) * m := by
    calc
      2 * (m : ℝ) ≤ ((m : ℝ) * β) * m := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = (m : ℝ)^2 * β := by ring
      _ ≤ ((m : ℝ) + 4)^2 * β := by gcongr; linarith
  unfold radius
  have hrw : (1 / 2 : ℝ) ^ ((m + 4)^2 : ℕ) =
      (1 / 2 : ℝ) ^ (((m + 4)^2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
  rw [hrw, ← Real.rpow_mul (by norm_num)]
  push_cast
  calc
    _ ≤ (2 : ℝ)^m * (1 / 2 : ℝ) ^ ((2 : ℝ) * m) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hcast)
        (by positivity)
    _ = _ := by
      rw [show (2 : ℝ) * m = ((2*m : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_mul, ← mul_pow]
      norm_num

lemma norm_fourier_exampleSet_decay {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, ξ ≠ 0 →
      ‖𝓕 (ind exampleSet) ξ‖ ≤ C * (|ξ|⁻¹) ^ (1 - β) := by
  let a : ℕ → ℝ := fun n => 2^n * radius n ^ β
  have ha : Summable a := summable_radii hβ
  refine ⟨∑' n, a n, tsum_nonneg (fun n => mul_nonneg (by positivity) (Real.rpow_nonneg (radius_pos n).le _)), ?_⟩
  intro ξ hξ
  have hbound (n : ℕ) : ‖𝓕 (ind (block n)) ξ‖ ≤ a n * (|ξ|⁻¹) ^ (1 - β) := by
    refine (norm_fourier_block ξ).trans ?_
    dsimp [a]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (min_rpow_bound (norm_nonneg _)
      (norm_fourier_interval_mass (radius_pos n).le ξ)
      (norm_fourier_interval_decay (radius_pos n).le hξ) hβ.le hβ') (by positivity)
  have hs := ha.mul_right ((|ξ|⁻¹) ^ (1 - β))
  rw [fourier_exampleSet_series, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hs)).trans
    (Summable.tsum_le_tsum hbound (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hs) hs)

lemma fourier_comb_integrable (d : ℕ) (c : ℕ → ℂ) {b : ℝ → ℂ}
    (hb : Integrable b) (hF : Integrable (𝓕 b)) (n : ℕ) :
    Integrable (𝓕 (comb d c b n)) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    refine (ih.norm.const_mul (∑ j ∈ Finset.range d, ‖c j‖)).mono' ?_ ?_
    · exact (fourier_real_continuous (comb_integrable d c hb (n + 1))).aestronglyMeasurable
    · filter_upwards [] with x
      rw [fourier_comb_succ d c hb, norm_mul]
      gcongr
      calc
        _ ≤ ∑ j ∈ Finset.range d, ‖c j * phase ((j : ℝ) * 5 ^ n) x‖ :=
          norm_sum_le _ _
        _ = _ := by simp [norm_mul, phase_norm]

lemma compact_of_support {f : ℝ → ℂ} {a b : ℝ}
    (h : ∀ x ∉ Icc a b, f x = 0) : HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro x hx
  by_contra hn
  exact hx (h x hn)

lemma comb_smooth (d : ℕ) (c : ℕ → ℂ) {b : ℝ → ℂ}
    (hb : ContDiff ℝ (↑(⊤ : ℕ∞)) b) (n : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (comb d c b n) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ∑ j ∈ Finset.range d,
      c j * comb d c b n (x - (j : ℝ) * 5 ^ n))
    fun_prop

lemma fourier_parseval (f : ℝ → ℂ) (hs : HasCompactSupport f)
    (hd : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    (∫ x, ‖𝓕 f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  let F : SchwartzMap ℝ ℂ := hs.toSchwartzMap hd
  have he := SchwartzMap.integral_sesq_fourier_eq F (𝓕 F) (innerSL ℂ)
  have hinv : 𝓕⁻ (𝓕 F) = F := by simp
  rw [hinv] at he
  have hp (z : ℂ) : ((innerSL ℂ) z) z = ((‖z‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
    rw [innerSL_apply_apply, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  simp_rw [hp, integral_complex_ofReal] at he
  exact Complex.ofReal_injective he

lemma schwartz_square_integrable (F : SchwartzMap ℝ ℂ) :
    Integrable (fun x => ‖F x‖ ^ 2) :=
  (F.memLp (2 : ℝ≥0∞) volume).integrable_norm_pow (show (2 : ℕ) ≠ 0 by decide)

lemma exists_packet {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) :
    ∃ (b B : ℝ → ℂ), ContDiff ℝ (↑(⊤ : ℕ∞)) b ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) B ∧
      (∀ x ∉ Icc 0 r, b x = 0) ∧ (∀ x ∉ Ico 0 1, B x = 0) ∧
      (∀ ξ, 𝓕 B ξ = (𝓕 b ξ) ^ 2) ∧ 0 < ∫ x, ‖B x‖ ^ 2 := by
  let ψ : ContDiffBump (r / 2) :=
    ⟨r / 4, r / 2, by positivity, by linarith⟩
  let b : ℝ → ℂ := fun x => ψ x
  let B : ℝ → ℂ := b ⋆[cmul, volume] b
  have hb (x : ℝ) (hx : x ∉ Icc 0 r) : b x = 0 := by
    have hh : x ∉ Function.support (ψ : ℝ → ℝ) := by
      rw [ψ.support_eq]
      intro h
      rw [Metric.mem_ball, Real.dist_eq] at h
      change |x - r / 2| < r / 2 at h
      rw [abs_lt] at h
      exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
    have hh' : ψ x = 0 := by simpa [Function.mem_support] using hh
    simp [b, hh']
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) b := Complex.ofRealCLM.contDiff.comp ψ.contDiff
  have hbs := compact_of_support hb
  have hbi : Integrable b := hc.continuous.integrable_of_hasCompactSupport hbs
  have hB (x : ℝ) (hx : x ∉ Ico 0 1) : B x = 0 := by
    change (b ⋆[cmul, volume] b) x = 0
    rw [convolution_def]
    have hz : (fun y : ℝ => b y * b (x-y)) = 0 := by
      ext y
      by_cases hy : y ∈ Icc 0 r
      · have hy' : x - y ∉ Icc 0 r := by
          intro h
          apply hx
          exact ⟨by linarith [hy.1, h.1], by linarith [hy.2, h.2]⟩
        simp [hb _ hy']
      · simp [hb _ hy]
    change (∫ y, b y * b (x-y)) = 0
    rw [hz]
    change (∫ _ : ℝ, (0 : ℂ)) = 0
    simp
  have hBc : ContDiff ℝ (↑(⊤ : ℕ∞)) B :=
    hbs.contDiff_convolution_left cmul hc hbi.locallyIntegrable
  have hBF (ξ : ℝ) : 𝓕 B ξ = (𝓕 b ξ)^2 := by
    have he : B = b ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] b := by
      ext x
      simp only [B, convolution_def, ContinuousLinearMap.mul_apply']
    rw [he, Real.fourier_mul_convolution_eq hbi hbi, pow_two]
  refine ⟨b, B, hc, hBc, hb, hB, hBF, ?_⟩
  have hBs : HasCompactSupport B :=
    compact_of_support (fun x hx => hB x (fun h => hx ⟨h.1, h.2.le⟩))
  rw [← fourier_parseval B hBs hBc]
  have hBt : Continuous (𝓕 B) := fourier_real_continuous (hBc.continuous.integrable_of_hasCompactSupport hBs)
  have hpos : 0 < ∫ x, (ψ x : ℝ) := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := r / 2)
      ψ.continuous ψ.integrable (fun _ => ψ.nonneg)
    have hψ : ψ (r/2) = 1 := ψ.one_of_mem_closedBall (Metric.mem_closedBall_self (by
      change 0 ≤ r / 4
      positivity))
    rw [hψ]
    norm_num
  have hf0 : 𝓕 b 0 ≠ 0 := by
    rw [fourier_integral]
    simp only [phase, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    change (∫ x, ((ψ x : ℝ) : ℂ)) ≠ 0
    rw [integral_complex_ofReal]
    exact_mod_cast hpos.ne'
  apply integral_pos_of_integrable_nonneg_nonzero (x := 0) (hBt.norm.pow 2)
  · let BS : SchwartzMap ℝ ℂ := hBs.toSchwartzMap hBc
    exact schwartz_square_integrable (𝓕 BS)
  · exact fun _ => sq_nonneg _
  · simp [hBF, hf0]

lemma comb_fourth {b B : ℝ → ℂ} {r : ℝ} (hr : r < 1) (hc : ContDiff ℝ (↑(⊤ : ℕ∞)) b)
    (hBc : ContDiff ℝ (↑(⊤ : ℕ∞)) B) (hb : ∀ x ∉ Icc (0 : ℝ) r, b x = 0)
    (hB : ∀ x ∉ Ico (0 : ℝ) 1, B x = 0) (hBF : ∀ ξ, 𝓕 B ξ = (𝓕 b ξ)^2)
    (t : ℂ) (n : ℕ) :
    Integrable (fun x => ‖𝓕 (comb 3 (coeff t) b n) x‖^4) ∧
      (∫ x, ‖𝓕 (comb 3 (coeff t) b n) x‖^4) =
        (∑ j ∈ Finset.range 5, ‖sqCoeff t j‖^2)^n * ∫ x, ‖B x‖^2 := by
  let G := comb 5 (sqCoeff t) B n
  have hcs : HasCompactSupport B := compact_of_support
    (fun x hx => hB x (fun h => hx ⟨h.1, h.2.le⟩))
  have hGs : HasCompactSupport G := compact_of_support (fun x hx =>
    comb_support (by decide : 5 ≤ 5) hB (sqCoeff t) n x (fun h => hx ⟨h.1, h.2.le⟩))
  have hGd := comb_smooth 5 (sqCoeff t) hBc n
  have hbi : Integrable b := hc.continuous.integrable_of_hasCompactSupport (compact_of_support hb)
  have hBi : Integrable B := hBc.continuous.integrable_of_hasCompactSupport hcs
  have hform (x : ℝ) : ‖𝓕 (comb 3 (coeff t) b n) x‖^4 = ‖𝓕 G x‖^2 := by
    change ‖𝓕 (comb 3 (coeff t) b n) x‖^4 =
      ‖𝓕 (comb 5 (sqCoeff t) B n) x‖^2
    rw [fourier_comb_sq t hbi hBi hBF n x, norm_pow]
    ring
  simp_rw [hform]
  constructor
  · let GS : SchwartzMap ℝ ℂ := hGs.toSchwartzMap hGd
    exact schwartz_square_integrable (𝓕 GS)
  · rw [fourier_parseval G hGs hGd]
    exact (comb_energy (by decide) (sqCoeff t) hB
      (schwartz_square_integrable (hcs.toSchwartzMap hBc)) n).2

lemma lp_lintegral {f : ℝ → ℂ} {q : ℝ}
    (hq : 0 ≤ q) (hi : Integrable (fun x => ‖f x‖ ^ q)) :
    (∫⁻ x, ‖f x‖ₑ ^ q) = ENNReal.ofReal (∫ x, ‖f x‖ ^ q) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x =>
    Real.rpow_nonneg (norm_nonneg _) _)]
  congr 1
  funext x
  have hx : ENNReal.ofReal ‖f x‖ = ‖f x‖ₑ := by
    change ENNReal.ofReal (↑‖f x‖₊) = (↑‖f x‖₊ : ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq, hx]

lemma memLp_of_moment {f : ℝ → ℂ} {q : ℝ} (hq : 0 < q)
    (hm : AEStronglyMeasurable f volume) (hi : Integrable (fun x => ‖f x‖ ^ q)) :
    MemLp f (ENNReal.ofReal q) volume := by
  refine ⟨hm, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) (by simp),
    ENNReal.toReal_ofReal hq.le, lp_lintegral hq.le hi]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp)

lemma lp_moment {f : ℝ → ℂ} {q : ℝ} (hq : 0 < q)
    (hi : Integrable (fun x => ‖f x‖ ^ q)) :
    (eLpNorm f (ENNReal.ofReal q) volume).toReal ^ q = ∫ x, ‖f x‖ ^ q := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) (by simp),
    ENNReal.toReal_ofReal hq.le, lp_lintegral hq.le hi, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)),
    ← Real.rpow_mul (integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)),
    one_div_mul_cancel (ne_of_gt hq), Real.rpow_one]

lemma fourier_exampleSet_memLp (q : ℝ) (hq : 1 < q) :
    MemLp (𝓕 (ind exampleSet)) (ENNReal.ofReal q) volume := by
  let β := (q - 1) / (2 * q)
  have hq₀ : 0 < q := by linarith
  have hβ : 0 < β := by dsimp [β]; positivity
  have hα : 0 < 1 - β := by
    dsimp [β]
    exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).2 (by linarith))
  have hs : 1 < (1 - β) * q := by
    have hh : (1 - β) * q = (q + 1) / 2 := by
      dsimp [β]
      field_simp
      ring
    linarith
  obtain ⟨C, hC, hC'⟩ := norm_fourier_exampleSet_decay hβ (by linarith : β ≤ 1)
  let M := (volume exampleSet).toReal + C
  have hM : 0 ≤ M := add_nonneg ENNReal.toReal_nonneg hC
  have hbound (x : ℝ) : ‖𝓕 (ind exampleSet) x‖ ≤
      M * 2 ^ (1 - β) * (1 + |x|) ^ (-(1 - β)) := by
    have hm : (1 + |x| : ℝ) > 0 := by positivity
    rw [Real.rpow_neg hm.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hm _)]
    by_cases hx : |x| ≤ 1
    · calc
        _ ≤ (volume exampleSet).toReal * (1 + |x|) ^ (1 - β) := by
          gcongr
          exact norm_fourier_ind_mass measurable_exampleSet x
        _ ≤ _ := by
          gcongr
          · exact le_add_of_nonneg_right hC
          · linarith
    · have ha : 0 < |x| := by linarith
      have hn : x ≠ 0 := abs_pos.mp ha
      calc
        _ ≤ (C * |x|⁻¹ ^ (1 - β)) * (1 + |x|) ^ (1 - β) := by
          gcongr
          exact hC' x hn
        _ = C * ((1 + |x|) / |x|) ^ (1 - β) := by
          rw [Real.div_rpow hm.le ha.le, div_eq_mul_inv, Real.inv_rpow ha.le]
          ring
        _ ≤ _ := by
          gcongr
          · exact le_add_of_nonneg_left ENNReal.toReal_nonneg
          · apply (div_le_iff₀ ha).2
            linarith
  have hmbl : AEStronglyMeasurable (𝓕 (ind exampleSet)) volume :=
    (fourier_real_continuous (ind_integrable measurable_exampleSet finite_exampleSet)).aestronglyMeasurable
  have hdom : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-((1 - β) * q))) volume :=
    integrable_one_add_norm (by simpa using hs)
  have hi : Integrable (fun x => ‖𝓕 (ind exampleSet) x‖ ^ q) volume := by
    refine (hdom.const_mul ((M * 2 ^ (1 - β)) ^ q)).mono' ?_ ?_
    · exact ((fourier_real_continuous (ind_integrable measurable_exampleSet finite_exampleSet)).norm.rpow_const
        (fun _ => Or.inr hq₀.le)).aestronglyMeasurable
    · filter_upwards [] with x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
      calc
        _ ≤ (M * 2 ^ (1 - β) * (1 + |x|) ^ (-(1 - β))) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) (hbound x) hq₀.le
        _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
          ring_nf
  exact memLp_of_moment hq₀ hmbl hi

lemma mem_four {f : ℝ → ℂ} (hm : AEStronglyMeasurable f volume)
    (hi : Integrable (fun x => ‖f x‖^4) volume) : MemLp f 4 volume := by
  simpa only [Real.rpow_ofNat, ENNReal.ofReal_ofNat] using
    (memLp_of_moment (show (0 : ℝ) < 4 by norm_num) hm (by simpa using hi))

lemma fourth_eLpNorm {f : ℝ → ℂ} (hm : MemLp f 4 volume)
    (hi : Integrable (fun x => ‖f x‖^4) volume) :
    (eLpNorm f 4 volume).toReal ^ 4 = ∫ x, ‖f x‖^4 := by
  simpa only [Real.rpow_ofNat, ENNReal.ofReal_ofNat] using
    (lp_moment (show (0 : ℝ) < 4 by norm_num) (by simpa using hi : Integrable (fun x => ‖f x‖ ^ (4 : ℝ))))

lemma energy_coeff_zero : (∑ j ∈ Finset.range 5, ‖sqCoeff 0 j‖ ^ 2) = 6 := by
  norm_num [Finset.sum_range_succ, sqCoeff]

lemma energy_coeff_neg :
    (∑ j ∈ Finset.range 5, ‖sqCoeff (-(1 / 4)) j‖ ^ 2) = (1409 / 256 : ℝ) := by
  have hc : (-(1 / 4) : ℂ) = ((-(1 / 4) : ℝ) : ℂ) := by norm_num
  rw [hc]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sqCoeff]
  norm_num [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_pow, Complex.norm_real]

lemma radius_lt_half (n : ℕ) : radius n < 1 / 2 := by
  unfold radius
  have hn : 2 ≤ (n + 4)^2 := by
    rw [pow_two]
    have h : 4 ≤ n + 4 := by omega
    exact (by decide : 2 ≤ 4 * 4).trans (Nat.mul_le_mul h h)
  calc
    _ ≤ (1 / 2 : ℝ)^2 := by
      rw [← Nat.sub_add_cancel hn, pow_add]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    _ < _ := by norm_num

lemma unbounded_exampleSet :
    ¬ OMA.S_mo_284613.IsBoundedConvolution 4 ((𝓕 (ind exampleSet)) ∘ coord) := by
  rintro ⟨C, hC⟩
  let K : ℝ := (C : ℝ) ^ 4
  have hgrowth : ∃ n : ℕ, K < (6 / (1409 / 256) : ℝ)^n :=
    pow_unbounded_of_one_lt K (by norm_num)
  obtain ⟨n, hn⟩ := hgrowth
  obtain ⟨b, B, hbc, hBc, hb, hB, hBF, hE⟩ :=
    exists_packet (radius_pos n) (radius_lt_half n)
  let t : ℂ := -(1 / 4)
  let p := (5 : ℝ)^n
  let f := comb 3 (coeff t) b n
  let g := comb 3 (coeff 0) b n
  have hb' : ∀ x ∉ Ico (0 : ℝ) 1, b x = 0 := fun x hx =>
    hb x (fun h => hx ⟨h.1, h.2.trans_lt (radius_lt_one n)⟩)
  have hind : exampleSet.indicator (shift p f) = shift p g :=
    (exampleSet_indicator (comb_support (by decide : 3 ≤ 5) hb' (coeff t) n)).trans
      (congrArg (shift p) (comb_mask (radius_lt_one n) hb t n))
  have hbi : Integrable b := hbc.continuous.integrable_of_hasCompactSupport (compact_of_support hb)
  have hf := comb_integrable 3 (coeff t) hbi n
  have hfc := comb_continuous 3 (coeff t) hbc.continuous n
  have hFi := fourier_comb_integrable 3 (coeff t) hbi (by
    let BS : SchwartzMap ℝ ℂ := (compact_of_support hb).toSchwartzMap hbc
    exact (𝓕 BS).integrable) n
  have hshiftF : Integrable (𝓕 (shift p f)) := by
    refine hFi.norm.mono' ?_ ?_
    · exact (fourier_real_continuous (shift_integrable hf p)).aestronglyMeasurable
    · filter_upwards [] with x
      rw [fourier_shift, norm_mul, phase_norm, one_mul]
  have hproj := pointwise_fourier_projection measurable_exampleSet finite_exampleSet
    (hfc.comp (continuous_id.sub continuous_const)) (shift_integrable hf p) hshiftF
  change ((𝓕 (shift p f)) ⋆[cmul, volume] (𝓕 (ind exampleSet))) =
    𝓕 (exampleSet.indicator (shift p f)) at hproj
  rw [hind] at hproj
  have hIF := comb_fourth (radius_lt_one n) hbc hBc hb hB hBF t n
  have hIG := comb_fourth (radius_lt_one n) hbc hBc hb hB hBF 0 n
  have he (F : ℝ → ℂ) (x : ℝ) : ‖𝓕 (shift p F) x‖ = ‖𝓕 F x‖ := by
    rw [fourier_shift, norm_mul, phase_norm, one_mul]
  have hiF : Integrable (fun x => ‖𝓕 (shift p f) x‖^4) := by simpa only [he] using hIF.1
  have hiG : Integrable (fun x => ‖𝓕 (shift p g) x‖^4) := by simpa only [he] using hIG.1
  have hMF := mem_four (fourier_real_continuous (shift_integrable hf p)).aestronglyMeasurable hiF
  have hMG := mem_four (fourier_real_continuous
    (shift_integrable (comb_integrable 3 (coeff 0) hbi n) p)).aestronglyMeasurable hiG
  have hineq := (hC ((𝓕 (shift p f)) ∘ coord) (hMF.comp_measurePreserving coord_preserving)).2
  rw [convolution_coord, hproj, eLpNorm_comp_measurePreserving hMG.aestronglyMeasurable coord_preserving,
    eLpNorm_comp_measurePreserving hMF.aestronglyMeasurable coord_preserving] at hineq
  have htop : (C : ℝ≥0∞) * eLpNorm (𝓕 (shift p f)) 4 volume ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) hMF.eLpNorm_lt_top.ne
  have hreal := ENNReal.toReal_mono htop hineq
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hreal
  have hpow := pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 4
  rw [mul_pow, fourth_eLpNorm hMG hiG, fourth_eLpNorm hMF hiF] at hpow
  simp only [he] at hpow
  rw [hIG.2, hIF.2, energy_coeff_zero, show t = -(1 / 4) from rfl, energy_coeff_neg] at hpow
  have hle : (6 : ℝ)^n ≤ K * (1409 / 256 : ℝ)^n := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_right h hE
    have hle' : (6 : ℝ)^n * (∫ x, ‖B x‖^2) ≤
        (K * (1409 / 256 : ℝ)^n) * (∫ x, ‖B x‖^2) := by
      simpa [K, mul_assoc] using hpow
    exact (not_lt_of_ge hle') hh
  apply (not_lt_of_ge hle)
  exact (lt_div_iff₀ (by positivity : 0 < (1409 / 256 : ℝ)^n)).mp (by rwa [← div_pow])

end OMA.Mo284613

theorem OMA.solution : type_of% @OMA.S_mo_284613.main := by
  open OMA.Mo284613 in
  refine ⟨1, coord ⁻¹' exampleSet, ?_, ?_, ?_⟩
  · exact (measurable_exampleSet.preimage coord.measurable).nullMeasurableSet
  · exact pullback_volume
  · rw [indicator_exampleSet_coord, fourier_coord]
    constructor
    · intro q hq
      exact (fourier_exampleSet_memLp q hq).comp_measurePreserving coord_preserving
    · refine ⟨4, by norm_num, ?_⟩
      simpa using unbounded_exampleSet
