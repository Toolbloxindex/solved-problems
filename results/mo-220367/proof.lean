import OMAStatements.S_mo_220367

-- Problem: Constrained absolute orientation of 3D point sets
-- Upstream: formal-conjectures statements/mo-220367.lean:0 (declaration OMA.S_mo_220367.main)
-- Credit: @Toolbloxindex
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_220367

private lemma inner_coords (x y : E3) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_succ, RCLike.inner_apply, mul_comm, add_assoc]

private lemma rot_adjoint (θ : ℝ) (x y : E3) :
    inner ℝ (rotZ θ x) y = inner ℝ x (rotZ (-θ) y) := by
  rw [inner_coords, inner_coords]
  simp [rotZ, Real.cos_neg, Real.sin_neg]
  ring

private noncomputable def rotLinear (θ : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun := rotZ θ
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [rotZ] <;> ring
  map_smul' c x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [rotZ] <;> ring

private lemma rot_projection (W : Submodule ℝ E3)
    (hW : ∀ (θ : ℝ), ∀ w ∈ W, rotZ θ w ∈ W) (θ : ℝ) (x : E3) :
    W.starProjection (rotZ θ x) = rotZ θ (W.starProjection x) := by
  have hperp : rotZ θ (Wᗮ.starProjection x) ∈ Wᗮ := by
    apply (W.mem_orthogonal' _).mpr
    intro w hw
    rw [rot_adjoint]
    exact (W.mem_orthogonal' _).mp (Wᗮ.starProjection_apply_mem x) _ (hW (-θ) w hw)
  have hz : W.starProjection (rotZ θ (Wᗮ.starProjection x)) = 0 := by
    have := W.starProjection_add_starProjection_orthogonal (rotZ θ (Wᗮ.starProjection x))
    rw [Submodule.starProjection_eq_self_iff.mpr hperp] at this
    exact add_right_cancel (this.trans (zero_add _).symm)
  have hsum : rotZ θ (W.starProjection x) + rotZ θ (Wᗮ.starProjection x) = rotZ θ x := by
    change rotLinear θ (W.starProjection x) + rotLinear θ (Wᗮ.starProjection x) =
      rotLinear θ x
    rw [← map_add, W.starProjection_add_starProjection_orthogonal]
  rw [← hsum, map_add, hz, add_zero,
    Submodule.starProjection_eq_self_iff.mpr (hW θ _ (W.starProjection_apply_mem x))]

private lemma centroid_sum {n : ℕ} (hn : 1 ≤ n) (x : Fin n → E3) :
    (n : ℝ) • centroid x = ∑ i, x i := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [centroid, smul_smul, mul_inv_cancel₀ hn', one_smul]

private lemma centered_sum {n : ℕ} (hn : 1 ≤ n) (x : Fin n → E3) :
    (∑ i, (x i - centroid x)) = 0 := by
  rw [Finset.sum_sub_distrib]
  simp [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, centroid_sum hn]

private lemma norm_sum_centered {n : ℕ} (r : Fin n → E3) (hr : ∑ i, r i = 0) (t : E3) :
    (∑ i, ‖r i + t‖ ^ 2) = (∑ i, ‖r i‖ ^ 2) + (n : ℝ) * ‖t‖ ^ 2 := by
  simp only [norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner,
    hr, inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private lemma projection_split (W : Submodule ℝ E3) (x v : E3) (hv : v ∈ W) :
    ‖x - v‖ ^ 2 = ‖Wᗮ.starProjection x‖ ^ 2 + ‖W.starProjection x - v‖ ^ 2 := by
  have h : x - v = Wᗮ.starProjection x + (W.starProjection x - v) := by
    rw [← add_sub_assoc, add_comm (Wᗮ.starProjection x),
      W.starProjection_add_starProjection_orthogonal]
  have ho : inner ℝ (Wᗮ.starProjection x) (W.starProjection x - v) = 0 :=
    (W.mem_orthogonal' _).mp (Wᗮ.starProjection_apply_mem x) _
      (W.sub_mem (W.starProjection_apply_mem x) hv)
  rw [h, norm_add_sq_real, ho, mul_zero, add_zero]

private lemma cost_split {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3)
    (R : E3 →ₗ[ℝ] E3) (W : Submodule ℝ E3) (v : E3) (hv : v ∈ W) :
    cost p q R v = rotCost W p q R +
      (n : ℝ) * ‖W.starProjection (centroid q - R (centroid p)) - v‖ ^ 2 := by
  let r (i : Fin n) := (q i - centroid q) - R (p i - centroid p)
  let μ := centroid q - R (centroid p)
  have hr : ∑ i, r i = 0 := by
    simp only [r, Finset.sum_sub_distrib (f := fun i => q i - centroid q)
      (g := fun i => R (p i - centroid p)), ← map_sum, centered_sum hn, map_zero, sub_zero]
  have hres (i : Fin n) : q i - R (p i) - v = r i + (μ - v) := by
    dsimp [r, μ]
    rw [map_sub]
    abel
  simp only [cost, hres, norm_sum_centered r hr, projection_split W μ v hv,
    mul_add, ← add_assoc, rotCost, r, μ]

private lemma minimize_translation {ι : Type} (G : Set ι) (W : Submodule ℝ E3)
    (a : ℝ) (ha : 0 < a) (f : ι → E3 → ℝ) (b : ι → ℝ) (t : ι → E3)
    (ht : ∀ i, t i ∈ W)
    (hf : ∀ i v, v ∈ W → f i v = b i + a * ‖t i - v‖ ^ 2)
    (i : ι) (hi : i ∈ G) (v : E3) (hv : v ∈ W) :
    (∀ j ∈ G, ∀ w ∈ W, f i v ≤ f j w) ↔
      (v = t i ∧ ∀ j ∈ G, b i ≤ b j) := by
  have hb (j : ι) : f j (t j) = b j := by
    rw [hf j _ (ht j)]
    simp
  constructor
  · intro hm
    have hc := hm i hi (t i) (ht i)
    rw [hf i v hv, hb] at hc
    have hz : ‖t i - v‖ = 0 := by
      by_contra hne
      have hp : 0 < a * ‖t i - v‖ ^ 2 := mul_pos ha (sq_pos_of_ne_zero hne)
      linarith
    have he : v = t i := (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
    refine ⟨he, fun j hj => ?_⟩
    simpa only [he, hb] using hm j hj (t j) (ht j)
  · rintro ⟨rfl, hm⟩ j hj w hw
    rw [hb, hf j w hw]
    exact (hm j hj).trans (le_add_of_nonneg_right (by positivity))

private lemma rot_norm_sq (θ : ℝ) (x : E3) : ‖rotZ θ x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_coords]
  simp [rotZ]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ

private lemma rot_inner (θ : ℝ) (x y : E3) :
    inner ℝ y (rotZ θ x) =
      (x 0 * y 0 + x 1 * y 1) * Real.cos θ +
      (x 0 * y 1 - x 1 * y 0) * Real.sin θ + y 2 * x 2 := by
  rw [inner_coords]
  simp [rotZ]
  ring

private lemma rot_residual_sq (θ : ℝ) (x y : E3) :
    ‖y - rotZ θ x‖ ^ 2 =
      ‖y‖ ^ 2 + ‖x‖ ^ 2 - 2 * (y 2 * x 2) -
      2 * ((x 0 * y 0 + x 1 * y 1) * Real.cos θ +
        (x 0 * y 1 - x 1 * y 0) * Real.sin θ) := by
  simp only [sub_eq_add_neg y (rotZ θ x), norm_add_sq_real, inner_neg_right,
    norm_neg, rot_norm_sq, rot_inner]
  ring

private lemma shifted_cost {n : ℕ} (p q : Fin n → E3) (W : Submodule ℝ E3)
    (hW : ∀ (θ : ℝ), ∀ w ∈ W, rotZ θ w ∈ W) (θ : ℝ) :
    cost p q (rotZ θ) (W.starProjection (centroid q - rotZ θ (centroid p))) =
      (∑ i, (‖shifted W q i‖ ^ 2 + ‖shifted W p i‖ ^ 2 -
        2 * (shifted W q i 2 * shifted W p i 2))) -
      2 * (sumC W p q * Real.cos θ + sumS W p q * Real.sin θ) := by
  have he (i : Fin n) :
      q i - rotZ θ (p i) - W.starProjection (centroid q - rotZ θ (centroid p)) =
        shifted W q i - rotZ θ (shifted W p i) := by
    rw [map_sub, rot_projection W hW]
    unfold shifted
    have hmap : rotZ θ (p i - W.starProjection (centroid p)) =
        rotZ θ (p i) - rotZ θ (W.starProjection (centroid p)) :=
      (rotLinear θ).map_sub _ _
    rw [hmap]
    abel
  simp only [cost, he, rot_residual_sq, Finset.sum_sub_distrib (g := fun i =>
    2 * ((shifted W p i 0 * shifted W q i 0 + shifted W p i 1 * shifted W q i 1) * Real.cos θ +
      (shifted W p i 0 * shifted W q i 1 - shifted W p i 1 * shifted W q i 0) * Real.sin θ)),
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, sumC, sumS]

private lemma harmonic_maximizer (C S θ : ℝ) :
    (∀ φ : ℝ, C * Real.cos φ + S * Real.sin φ ≤ C * Real.cos θ + S * Real.sin θ) ↔
      ((C, S) ≠ (0, 0) → ∃ k : ℤ,
        θ = Complex.arg ((C : ℂ) + (S : ℂ) * Complex.I) + (k : ℝ) * (2 * Real.pi)) := by
  by_cases h : (C, S) = (0, 0)
  · injection h with hC hS
    simp [hC, hS]
  let z : ℂ := (C : ℂ) + (S : ℂ) * Complex.I
  have hre : z.re = C := by simp [z, Complex.add_re, Complex.mul_re]
  have him : z.im = S := by simp [z, Complex.add_im, Complex.mul_im]
  have hz : z ≠ 0 := by
    intro he
    have hC : C = 0 := by simpa [he] using hre.symm
    have hS : S = 0 := by simpa [he] using him.symm
    exact h (Prod.ext hC hS)
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hc : ‖z‖ * Real.cos z.arg = C := by
    rw [Complex.cos_arg hz, hre, mul_comm ‖z‖, div_mul_cancel₀ _ hp.ne']
  have hs : ‖z‖ * Real.sin z.arg = S := by
    rw [Complex.sin_arg, him, mul_comm ‖z‖, div_mul_cancel₀ _ hp.ne']
  have he (φ : ℝ) : C * Real.cos φ + S * Real.sin φ = ‖z‖ * Real.cos (φ - z.arg) := by
    rw [Real.cos_sub, ← hc, ← hs]
    ring
  change _ ↔ ((C, S) ≠ (0, 0) → ∃ k : ℤ, θ = z.arg + (k : ℝ) * (2 * Real.pi))
  simp only [he, mul_le_mul_iff_right₀ hp]
  constructor
  · intro hm
    have hmax := hm z.arg
    rw [sub_self, Real.cos_zero] at hmax
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp (le_antisymm (Real.cos_le_one _) hmax)
    exact fun _ => ⟨k, by linarith⟩
  · intro hm φ
    obtain ⟨k, hk⟩ := hm h
    have hmax : Real.cos (θ - z.arg) = 1 :=
      (Real.cos_eq_one_iff _).mpr ⟨k, by linarith⟩
    rw [hmax]
    exact Real.cos_le_one _

theorem OMA.solution : type_of% @OMA.S_mo_220367.main := by
  constructor
  · intro n hn p q G W R hR v hv
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact minimize_translation G W (n : ℝ) hn'
      (fun A w => cost p q A w) (rotCost W p q)
      (fun A => W.starProjection (centroid q - A (centroid p)))
      (fun A => W.starProjection_apply_mem _) (cost_split hn p q · W) R hR v hv
  · intro n hn p q W hW θ v hv
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    let t (φ : ℝ) := W.starProjection (centroid q - rotZ φ (centroid p))
    let b (φ : ℝ) := cost p q (rotZ φ) (t φ)
    have ht (φ : ℝ) : t φ ∈ W := W.starProjection_apply_mem _
    have hf (φ : ℝ) (w : E3) (hw : w ∈ W) :
        cost p q (rotZ φ) w = b φ + (n : ℝ) * ‖t φ - w‖ ^ 2 := by
      have hc := cost_split hn p q (rotLinear φ) W w hw
      have hc0 := cost_split hn p q (rotLinear φ) W (t φ) (ht φ)
      change b φ = rotCost W p q (rotLinear φ) + (n : ℝ) * ‖t φ - t φ‖ ^ 2 at hc0
      simp only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
        add_zero] at hc0
      rw [hc0]
      exact hc
    have hmin := minimize_translation (Set.univ : Set ℝ) W (n : ℝ) hn'
      (fun φ => cost p q (rotZ φ)) b t ht hf θ (Set.mem_univ θ) v hv
    simp only [Set.mem_univ, true_implies] at hmin
    change _ ↔ v = t θ ∧ _
    rw [hmin]
    apply and_congr_right
    intro _
    rw [← harmonic_maximizer]
    have hb (φ : ℝ) : b φ =
        (∑ i, (‖shifted W q i‖ ^ 2 + ‖shifted W p i‖ ^ 2 -
          2 * (shifted W q i 2 * shifted W p i 2))) -
        2 * (sumC W p q * Real.cos φ + sumS W p q * Real.sin φ) :=
      shifted_cost p q W hW φ
    simp only [hb]
    exact ⟨fun hm φ => by linarith only [hm φ], fun hm φ => by linarith only [hm φ]⟩
