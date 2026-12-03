import OMAStatements.S_mo_485384

noncomputable section

namespace Rotation485384

abbrev G := ℤ × ℤ

-- The irrational phase defines a twisted product of lattice monomials.
def phase (n : ℤ) : ℂ :=
  Complex.exp ((↑((n : ℝ) * (2 * Real.pi * Real.sqrt 2)) : ℂ) * Complex.I)

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (n m : ℤ) : phase (n + m) = phase n * phase m := by
  rw [phase, phase, phase, ← Complex.exp_add]
  simp only [Int.cast_add, Complex.ofReal_mul, Complex.ofReal_add]
  congr 1
  push_cast
  ring

@[simp] theorem norm_phase (n : ℤ) : ‖phase n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_ne_zero (n : ℤ) : phase n ≠ 0 := Complex.exp_ne_zero _

theorem phase_eq_one {n : ℤ} (h : phase n = 1) : n = 0 := by
  by_contra hn
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have he := congrArg Complex.im hm
  simp [Complex.mul_im] at he
  have hp := Real.pi_pos
  have he' : Real.sqrt 2 * (n : ℝ) = (m : ℝ) := by
    apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    linarith only [he]
  exact (irrational_sqrt_two.mul_intCast hn).ne_int m he'

abbrev Poly := G →₀ ℂ

instance : AddCommGroup Poly := inferInstanceAs (AddCommGroup (G →₀ ℂ))
instance : Module ℂ Poly := inferInstanceAs (Module ℂ (G →₀ ℂ))

def basis (i : G) : Poly := Finsupp.single i 1

def product : Poly →ₗ[ℂ] Poly →ₗ[ℂ] Poly :=
  Finsupp.linearCombination ℂ fun i =>
    Finsupp.linearCombination ℂ fun j => phase (i.2 * j.1) • basis (i + j)

instance : Mul Poly := ⟨fun f g => product f g⟩
instance : One Poly := ⟨basis 0⟩

theorem mul_single (i j : G) (a b : ℂ) :
    (Finsupp.single i a : Poly) * Finsupp.single j b =
      Finsupp.single (i+j) (a * b * phase (i.2*j.1)) := by
  change product (Finsupp.single i a) (Finsupp.single j b) = _
  simp only [product, Finsupp.linearCombination_single, LinearMap.smul_apply,
    basis, Finsupp.smul_single, smul_eq_mul, mul_one, mul_assoc]

theorem mul_add_poly (x y z : Poly) : x * (y+z) = x*y + x*z :=
  (product x).map_add y z

theorem add_mul_poly (x y z : Poly) : (x+y)*z = x*z + y*z :=
  congrArg (fun f : Poly →ₗ[ℂ] Poly => f z) (product.map_add x y)

theorem mul_zero_poly (x : Poly) : x * 0 = 0 := (product x).map_zero

theorem zero_mul_poly (x : Poly) : 0 * x = 0 :=
  congrArg (fun f : Poly →ₗ[ℂ] Poly => f x) product.map_zero

theorem one_mul_poly (x : Poly) : 1 * x = x := by
  have h : product (basis 0) = (LinearMap.id : Poly →ₗ[ℂ] Poly) := by
    apply Finsupp.lhom_ext
    intro i a
    change (Finsupp.single 0 1 : Poly) * Finsupp.single i a = Finsupp.single i a
    simp [mul_single]
  exact DFunLike.congr_fun h x

theorem mul_one_poly (x : Poly) : x * 1 = x := by
  have h : (product.flip (basis 0)) = (LinearMap.id : Poly →ₗ[ℂ] Poly) := by
    apply Finsupp.lhom_ext
    intro i a
    change (Finsupp.single i a : Poly) * Finsupp.single 0 1 = Finsupp.single i a
    simp [mul_single]
  exact DFunLike.congr_fun h x

theorem mul_assoc_poly (x y z : Poly) : x*y*z = x*(y*z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [zero_mul_poly]
  | add x x' h h' => simp [add_mul_poly, h, h']
  | single i a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [zero_mul_poly, mul_zero_poly]
    | add y y' h h' => simp [add_mul_poly, mul_add_poly, h, h']
    | single j b =>
      induction z using Finsupp.induction_linear with
      | zero => simp [mul_zero_poly]
      | add z z' h h' => simp [mul_add_poly, h, h']
      | single k c =>
        simp only [mul_single, add_assoc, Prod.snd_add, Prod.fst_add, add_mul, mul_add,
          phase_add]
        ring_nf

instance : Ring Poly where
  __ := (inferInstance : AddCommGroup Poly)
  mul_assoc := mul_assoc_poly
  one_mul := one_mul_poly
  mul_one := mul_one_poly
  left_distrib := mul_add_poly
  right_distrib := add_mul_poly
  zero_mul := zero_mul_poly
  mul_zero := mul_zero_poly

instance : Algebra ℂ Poly :=
  Algebra.ofModule
    (fun r x y => congrArg (fun f : Poly →ₗ[ℂ] Poly => f y) (product.map_smul r x))
    (fun r x y => (product x).map_smul r y)

-- The polynomial weight makes the coefficient supremum norm submultiplicative.
def length (i : G) : ℝ := 1 + |(i.1 : ℝ)| + |(i.2 : ℝ)|

def base (i : G) : ℝ := length i ^ 4

theorem length_pos (i : G) : 0 < length i := by
  unfold length
  positivity

theorem base_pos (i : G) : 0 < base i := pow_pos (length_pos i) _

theorem length_add (i j : G) : length (i+j) ≤ length i + length j := by
  simp only [length, Prod.fst_add, Prod.snd_add, Int.cast_add]
  linarith only [abs_add_le (i.1 : ℝ) (j.1 : ℝ), abs_add_le (i.2 : ℝ) (j.2 : ℝ)]

theorem base_add (i j : G) : base (i+j) ≤ 16 * (base i + base j) := by
  rcases le_total (length i) (length j) with h | h
  · have H : length (i+j) ≤ 2 * length j := by linarith only [length_add i j, h]
    calc
      base (i+j) ≤ (2 * length j)^4 := by unfold base; gcongr; exact (length_pos _).le
      _ = 16 * base j := by simp [base]; ring
      _ ≤ _ := by linarith only [(base_pos i).le]
  · have H : length (i+j) ≤ 2 * length i := by linarith only [length_add i j, h]
    calc
      base (i+j) ≤ (2 * length i)^4 := by unfold base; gcongr; exact (length_pos _).le
      _ = 16 * base i := by simp [base]; ring
      _ ≤ _ := by linarith only [(base_pos j).le]

def invBase (i : G) : ℝ := (base i)⁻¹

theorem invBase_nn (i : G) : 0 ≤ invBase i := (inv_pos.mpr (base_pos i)).le

def splitInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim Int.ofNat Int.negSucc
  invFun := fun n => match n with
    | .ofNat n => Sum.inl n
    | .negSucc n => Sum.inr n
  left_inv := by intro n; cases n <;> rfl
  right_inv := by intro n; cases n <;> rfl

theorem int_decay : Summable (fun n : ℤ => 1 / (1 + |(n : ℝ)|)^2) := by
  apply splitInt.summable_iff.mp
  have h : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have h₁ : Summable (fun n : ℕ => 1 / ((n : ℝ)+1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h
  have h₂ : Summable (fun n : ℕ => 1 / ((n : ℝ)+2)^2) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using (summable_nat_add_iff 2).2 h
  apply Summable.sum
  · simpa [Function.comp_def, splitInt, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), add_comm] using h₁
  · convert h₂ using 1
    ext n
    change 1 / (1 + |((Int.negSucc n : ℤ) : ℝ)|)^2 = _
    rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]
    congr 2
    push_cast
    ring

theorem invBase_summable : Summable invBase := by
  let d (n : ℤ) : ℝ := 1 / (1 + |(n : ℝ)|)^2
  have hd : Summable d := int_decay
  have hnn (n : ℤ) : 0 ≤ d n := by unfold d; positivity
  have hp : Summable (fun i : G => d i.1 * d i.2) := by
    apply (summable_prod_of_nonneg (fun i : G => mul_nonneg (hnn i.1) (hnn i.2))).2
    refine ⟨fun n => hd.mul_left (d n), ?_⟩
    simp only [tsum_mul_left]
    exact hd.mul_right _
  refine hp.of_nonneg_of_le invBase_nn (fun i => ?_)
  rw [show invBase i = 1 / length i ^ 4 by simp [invBase, base, one_div]]
  unfold d
  rw [← mul_div_mul_comm, one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  have h₁ : 1 + |(i.1 : ℝ)| ≤ length i := by unfold length; linarith [abs_nonneg (i.2 : ℝ)]
  have h₂ : 1 + |(i.2 : ℝ)| ≤ length i := by unfold length; linarith [abs_nonneg (i.1 : ℝ)]
  calc
    (1 + |(i.1 : ℝ)|)^2 * (1 + |(i.2 : ℝ)|)^2 ≤ (length i)^2 * (length i)^2 := by gcongr <;> positivity
    _ = _ := by ring

def scale : ℝ := 32 * (1 + ∑' i, invBase i)

theorem invBase_tsum_nn : 0 ≤ ∑' i, invBase i := tsum_nonneg invBase_nn

theorem scale_pos : 0 < scale := by unfold scale; linarith only [invBase_tsum_nn]

def weight (i : G) : ℝ := scale * base i

theorem weight_pos (i : G) : 0 < weight i := mul_pos scale_pos (base_pos i)

theorem weight_ratio (i j : G) :
    weight (i+j) / (weight i * weight j) ≤ (16 / scale) * (invBase i + invBase j) := by
  unfold weight invBase
  calc
    _ ≤ (scale * (16 * (base i + base j))) / (scale * base i * (scale * base j)) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (base_add i j) scale_pos.le)
        (mul_nonneg (weight_pos i).le (weight_pos j).le)
    _ = _ := by
      field_simp [scale_pos.ne', (base_pos i).ne', (base_pos j).ne']
      <;> ring

abbrev Coeffs := ↥(lp (fun _ : G => ℂ) ⊤)

def embed : Poly →ₗ[ℂ] Coeffs :=
  Finsupp.linearCombination ℂ fun i => lp.single ⊤ i (weight i : ℂ)

theorem embed_apply (f : Poly) (i : G) : (embed f : G → ℂ) i = (weight i : ℂ) * f i := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg, mul_add]
  | single j a =>
    by_cases h : i = j
    · subst j
      simp [embed, Finsupp.linearCombination_single, lp.single_apply, mul_comm]
    · simp [embed, Finsupp.linearCombination_single, lp.single_apply, Pi.single_apply,
        Finsupp.single_apply, Ne.symm h, h]

theorem embed_injective : Function.Injective embed := by
  intro f g h
  ext i
  have hi := congrArg (fun x : Coeffs => (x : G → ℂ) i) h
  simp only [embed_apply] at hi
  exact mul_left_cancel₀ (by exact_mod_cast (weight_pos i).ne') hi

instance : NormedAddCommGroup Poly := NormedAddCommGroup.induced Poly Coeffs embed embed_injective

instance : NormedSpace ℂ Poly := NormedSpace.induced ℂ Poly Coeffs embed

theorem norm_poly (f : Poly) : ‖f‖ = ‖embed f‖ := rfl

theorem norm_poly_coord (f : Poly) (i : G) :
    weight i * ‖f i‖ ≤ ‖f‖ := by
  simpa [norm_poly, embed_apply, norm_mul, Complex.norm_real, abs_of_pos (weight_pos i)] using
    lp.norm_apply_le_norm (by simp : (⊤ : ENNReal) ≠ 0) (embed f) i

theorem norm_poly_le {f : Poly} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, weight i * ‖f i‖ ≤ C) : ‖f‖ ≤ C := by
  rw [norm_poly]
  apply lp.norm_le_of_forall_le hC
  simpa [embed_apply, norm_mul, Complex.norm_real, abs_of_pos (weight_pos _)] using h

theorem mul_coord (f g : Poly) (k : G) :
    (f*g) k = f.sum (fun i a => a * g (k-i) * phase (i.2 * (k-i).1)) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [zero_mul_poly]
  | add f f' hf hf' =>
    rw [add_mul, Finsupp.add_apply, hf, hf', Finsupp.sum_add_index]
    · intro i hi; simp
    · intro i hi a b; ring
  | single i a =>
    rw [Finsupp.sum_single_index (by simp)]
    induction g using Finsupp.induction_linear with
    | zero => simp [mul_zero_poly]
    | add g g' hg hg' => simp [mul_add, hg, hg', add_mul]
    | single j b =>
      rw [mul_single]
      by_cases h : k = i+j
      · subst k
        simp
      · have hj : k-i ≠ j := by intro H; apply h; abel_nf at H ⊢; grind
        simp [Finsupp.single_apply, h, Ne.symm h, hj]

theorem norm_mul_poly (f g : Poly) : ‖f*g‖ ≤ ‖f‖ * ‖g‖ := by
  apply norm_poly_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro k
  rw [mul_coord, Finsupp.sum]
  calc
    weight k * ‖∑ i ∈ f.support, f i * g (k-i) * phase (i.2 * (k-i).1)‖
        ≤ ∑ i ∈ f.support, weight k * (‖f i‖ * ‖g (k-i)‖) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (weight_pos k).le
      simpa only [norm_mul, norm_phase, mul_one] using
        (norm_sum_le f.support (fun i => f i * g (k-i) * phase (i.2 * (k-i).1)))
    _ ≤ ∑ i ∈ f.support, (‖f‖ * ‖g‖) * ((16 / scale) * (invBase i + invBase (k-i))) := by
      apply Finset.sum_le_sum
      intro i hi
      have hk : i + (k-i) = k := by abel
      let r := weight k / (weight i * weight (k-i))
      have hr : 0 ≤ r := div_nonneg (weight_pos _).le (mul_nonneg (weight_pos _).le (weight_pos _).le)
      have hb : r ≤ (16 / scale) * (invBase i + invBase (k-i)) := by
        simpa only [hk] using weight_ratio i (k-i)
      calc
        _ = (weight i * ‖f i‖ * (weight (k-i) * ‖g (k-i)‖)) * r := by
          dsimp [r]
          field_simp [(weight_pos i).ne', (weight_pos (k-i)).ne'] <;> ring
        _ ≤ (‖f‖ * ‖g‖) * r :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (norm_poly_coord _ _) (norm_poly_coord _ _)
              (mul_nonneg (weight_pos _).le (norm_nonneg _)) (norm_nonneg _)) hr
        _ ≤ _ := by gcongr
    _ ≤ _ := by
      let S := ∑' i, invBase i
      have h₁ : ∑ i ∈ f.support, invBase i ≤ S :=
        invBase_summable.sum_le_tsum _ (fun i _ => invBase_nn i)
      have hs : Summable (fun i => invBase (k-i)) :=
        (Equiv.subLeft k).summable_iff.mpr invBase_summable
      have h₂ : ∑ i ∈ f.support, invBase (k-i) ≤ S := by
        have he : (∑' i, invBase (k-i)) = S := (Equiv.subLeft k).tsum_eq invBase
        rw [← he]
        exact hs.sum_le_tsum f.support (fun i _ => invBase_nn (k-i))
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
      have h₃ : (16 / scale) * ((∑ i ∈ f.support, invBase i) +
          ∑ i ∈ f.support, invBase (k-i)) ≤ 1 := by
        apply le_trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (div_nonneg (by norm_num) scale_pos.le))
        rw [div_mul_eq_mul_div, div_le_one (scale_pos)]
        unfold scale S
        linarith
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left h₃ (mul_nonneg (norm_nonneg f) (norm_nonneg g))

instance : NormedRing Poly :=
  { (inferInstance : Ring Poly), (inferInstance : NormedAddCommGroup Poly) with
    norm_mul_le := norm_mul_poly }

instance : NormedAlgebra ℂ Poly := ⟨fun c f => (norm_smul c f).le⟩

-- The completion embeds isometrically into the space of bounded coefficients.
open UniformSpace

abbrev A := Completion Poly

def includePoly : Poly →ₗᵢ[ℂ] A where
  toLinearMap :=
    { toFun := fun x => (x : A)
      map_add' := Completion.coe_add
      map_smul' := Completion.coe_smul }
  norm_map' := Completion.norm_coe

theorem include_dense : DenseRange includePoly := Completion.denseRange_coe

theorem include_mul (x y : Poly) : includePoly (x*y) = includePoly x * includePoly y :=
  Completion.coe_mul x y

theorem include_one : includePoly 1 = 1 := Completion.coe_one Poly

theorem left_smul_mul (r : ℂ) (x y : A) : (r • x) * y = r • (x*y) := by
  refine include_dense.induction_on₂ (p := fun x y : A => (r • x) * y = r • (x*y)) ?_ ?_ x y
  · have h : Continuous (fun z : A × A => r • z.1) := (continuous_const_smul r).comp continuous_fst
    exact isClosed_eq (h.mul continuous_snd) ((continuous_const_smul r).comp (continuous_fst.mul continuous_snd))
  · intro p q
    rw [← map_smul, ← include_mul, smul_mul_assoc, map_smul, include_mul]

theorem right_mul_smul (r : ℂ) (x y : A) : x * (r • y) = r • (x*y) := by
  refine include_dense.induction_on₂ (p := fun x y : A => x * (r • y) = r • (x*y)) ?_ ?_ x y
  · have h : Continuous (fun z : A × A => r • z.2) := (continuous_const_smul r).comp continuous_snd
    exact isClosed_eq (continuous_fst.mul h) ((continuous_const_smul r).comp (continuous_fst.mul continuous_snd))
  · intro p q
    rw [← map_smul, ← include_mul, mul_smul_comm, map_smul, include_mul]

instance : Algebra ℂ A := Algebra.ofModule left_smul_mul right_mul_smul

instance : NormedAlgebra ℂ A := ⟨fun c f => (norm_smul c f).le⟩

def fullEmbed : A →L[ℂ] Coeffs :=
  (embed.mkContinuous 1 (by intro x; simp [norm_poly])).extend includePoly.toContinuousLinearMap

theorem fullEmbed_poly (f : Poly) : fullEmbed (includePoly f) = embed f :=
  ContinuousLinearMap.extend_eq _ include_dense includePoly.isometry.isUniformInducing f

theorem fullEmbed_norm (x : A) : ‖fullEmbed x‖ = ‖x‖ := by
  refine include_dense.induction_on x (isClosed_eq fullEmbed.continuous.norm continuous_norm) ?_
  intro f
  rw [fullEmbed_poly, includePoly.norm_map, norm_poly]

def evalCoeffs (i : G) : Coeffs →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => (f : G → ℂ) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => by
      change ‖(f : G → ℂ) i‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact lp.norm_apply_le_norm (by simp : (⊤ : ENNReal) ≠ 0) f i)

def coord (i : G) : A →L[ℂ] ℂ := (evalCoeffs i).comp fullEmbed

theorem coord_apply (i : G) (x : A) : coord i x = (fullEmbed x : G → ℂ) i := rfl

theorem coord_poly (i : G) (f : Poly) :
    coord i (includePoly f) = (weight i : ℂ) * f i := by
  rw [coord_apply, fullEmbed_poly, embed_apply]

theorem norm_coord (i : G) (x : A) : ‖coord i x‖ ≤ ‖x‖ := by
  rw [← fullEmbed_norm x]
  exact lp.norm_apply_le_norm (by simp : (⊤ : ENNReal) ≠ 0) (fullEmbed x) i

theorem norm_le_coord {x : A} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖coord i x‖ ≤ C) : ‖x‖ ≤ C := by
  rw [← fullEmbed_norm]
  exact lp.norm_le_of_forall_le hC h

theorem eq_of_coord {x y : A} (h : ∀ i, coord i x = coord i y) : x = y := by
  have H := norm_le_coord (x := x-y) (C := 0) le_rfl (by simp [map_sub, h])
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))

def rawCoord (i : G) : A →L[ℂ] ℂ := (weight i : ℂ)⁻¹ • coord i

theorem rawCoord_poly (i : G) (f : Poly) : rawCoord i (includePoly f) = f i := by
  have hw : (weight i : ℂ) ≠ 0 := by exact_mod_cast (weight_pos i).ne'
  simp [rawCoord, coord_poly, ← mul_assoc, hw]

def unitVec (i : G) : A :=
  includePoly (Finsupp.single i ((weight i : ℂ)⁻¹))

theorem coord_unitVec (i j : G) : coord i (unitVec j) = if i = j then 1 else 0 := by
  have hw : (weight j : ℂ) ≠ 0 := by exact_mod_cast (weight_pos j).ne'
  by_cases h : i = j
  · subst j
    simp [unitVec, coord_poly, hw]
  · simp [unitVec, coord_poly, Finsupp.single_apply, h, Ne.symm h]

theorem norm_finite_vec (s : Finset G) (a : G → ℂ) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) :
    ‖∑ i ∈ s, a i • unitVec i‖ ≤ 1 := by
  apply norm_le_coord zero_le_one
  intro i
  classical
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, coord_unitVec, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]
  split_ifs with h
  · exact ha i h
  · simp

-- The values of a continuous functional on the normalized monomials are absolutely summable.
theorem dual_summable (f : StrongDual ℂ A) : Summable (fun i => ‖f (unitVec i)‖) := by
  apply summable_of_sum_le (fun i => norm_nonneg _) (c := ‖f‖)
  intro s
  let a (i : G) : ℂ := star (f (unitVec i)) / (‖f (unitVec i)‖ : ℂ)
  have ha (i : G) : ‖a i‖ ≤ 1 := by
    unfold a
    simp only [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact div_self_le_one (‖f (unitVec i)‖ : ℝ)
  have hab (i : G) : a i * f (unitVec i) = (‖f (unitVec i)‖ : ℂ) := by
    set z := f (unitVec i)
    change star z / (‖z‖ : ℂ) * z = (‖z‖ : ℂ)
    by_cases hz : z = 0
    · simp [hz]
    · have hnorm : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
      field_simp [hnorm]
      simpa [Complex.normSq_eq_norm_sq, pow_two] using ((mul_comm _ _).trans (Complex.mul_conj z))
  have he : f (∑ i ∈ s, a i • unitVec i) = ((∑ i ∈ s, ‖f (unitVec i)‖ : ℝ) : ℂ) := by
    simp [map_sum, map_smul, smul_eq_mul, hab]
  have hb := f.le_opNorm (∑ i ∈ s, a i • unitVec i)
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hb
  have hh := mul_le_mul_of_nonneg_left (norm_finite_vec s a (fun i _ => ha i)) (norm_nonneg f)
  exact hb.trans (by simpa only [mul_one] using hh)

theorem coord_expansion (p : Poly) :
    (∑ i ∈ p.support, coord i (includePoly p) • unitVec i) = includePoly p := by
  have h (i : G) :
      coord i (includePoly p) • Finsupp.single i ((weight i : ℂ)⁻¹) = Finsupp.single i (p i) := by
    rw [coord_poly, Finsupp.smul_single, smul_eq_mul]
    have hw : (weight i : ℂ) ≠ 0 := by exact_mod_cast (weight_pos i).ne'
    congr 1
    field_simp
  simpa only [unitVec, ← map_smul, ← map_sum, h, Finsupp.sum] using
    congrArg includePoly
      (Finsupp.sum_single p : p.sum (fun i a => Finsupp.single i a) = p)

theorem dual_approx (f : StrongDual ℂ A) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset G, ‖f - ∑ i ∈ s, f (unitVec i) • coord i‖ < ε := by
  classical
  let d (i : G) := ‖f (unitVec i)‖
  let S := ∑' i, d i
  have hd : Summable d := dual_summable f
  have hlim := hd.hasSum
  change Filter.Tendsto (fun s : Finset G => ∑ i ∈ s, d i) Filter.atTop (nhds S) at hlim
  obtain ⟨s, hs⟩ := (Filter.eventually_atTop.1
    ((tendsto_order.1 hlim).1 (S - ε/2) (by linarith)))
  refine ⟨s, lt_of_le_of_lt ?_ (by linarith : ε/2 < ε)⟩
  let g : StrongDual ℂ A := f - ∑ i ∈ s, f (unitVec i) • coord i
  change ‖g‖ ≤ ε/2
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  refine include_dense.induction_on x (isClosed_le g.continuous.norm
    (continuous_const.mul continuous_norm)) ?_
  intro p
  let q := includePoly p
  have ht : ∑ i ∈ p.support \ s, d i ≤ ε/2 := by
    have hu := hd.sum_le_tsum (s ∪ p.support) (fun i _ => norm_nonneg _)
    have hsplit : ∑ i ∈ s ∪ p.support, d i =
        (∑ i ∈ s, d i) + ∑ i ∈ p.support \ s, d i := by
      rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
    rw [hsplit] at hu
    linarith [hs s le_rfl]
  have hex : g q = ∑ i ∈ p.support \ s, coord i q * f (unitVec i) := by
    calc
      g q = g (∑ i ∈ p.support, coord i q • unitVec i) :=
        congrArg g (coord_expansion p).symm
      _ = ∑ i ∈ p.support, coord i q * g (unitVec i) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = _ := by
        have hg (i : G) : g (unitVec i) = if i ∈ s then 0 else f (unitVec i) := by
          simp only [g, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul, coord_unitVec, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq']
          by_cases h : i ∈ s <;> simp [h]
        rw [Finset.sdiff_eq_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : i ∈ s <;> simp [hg, h]
  change ‖g q‖ ≤ ε/2 * ‖q‖
  rw [hex]
  calc
    _ ≤ ∑ i ∈ p.support \ s, ‖coord i q‖ * d i := by
      simpa only [norm_mul, d] using norm_sum_le _ (fun i => coord i q * f (unitVec i))
    _ ≤ ∑ i ∈ p.support \ s, ‖q‖ * d i := by
      gcongr with i hi
      exact norm_coord i q
    _ ≤ _ := by rw [← Finset.mul_sum, mul_comm (ε/2)]; gcongr

-- The coefficient of the identity defines a trace and pairs opposite lattice indices.
def trace : StrongDual ℂ A := rawCoord 0

theorem trace_symmetric (x y : A) : trace (x*y) = trace (y*x) := by
  refine include_dense.induction_on₂
    (isClosed_eq (trace.continuous.comp (continuous_fst.mul continuous_snd))
      (trace.continuous.comp (continuous_snd.mul continuous_fst))) (fun p q => ?_) x y
  simp only [← include_mul, trace, rawCoord_poly]
  induction p using Finsupp.induction_linear with
  | zero => simp [zero_mul_poly, mul_zero_poly]
  | add p p' hp hp' => simp [add_mul_poly, mul_add_poly, hp, hp']
  | single i a =>
    induction q using Finsupp.induction_linear with
    | zero => simp [zero_mul_poly, mul_zero_poly]
    | add q q' hq hq' => simp [add_mul_poly, mul_add_poly, hq, hq']
    | single j b =>
      rw [mul_single, mul_single, add_comm j i]
      by_cases h : i+j=0
      · have hj : j = -i := eq_neg_of_add_eq_zero_right h
        subst j
        simp only [Finsupp.single_apply, add_neg_cancel, if_true, Prod.fst_neg, Prod.snd_neg]
        rw [mul_neg, neg_mul, mul_comm a b]
      · simp [Finsupp.single_apply, h, Ne.symm h]

theorem trace_basis (i : G) (x : A) :
    trace (includePoly (basis i) * x) =
      (phase (i.2 * (-i).1) * (weight (-i) : ℂ)⁻¹) * coord (-i) x := by
  refine include_dense.induction_on x
    (isClosed_eq (trace.continuous.comp (continuous_const.mul continuous_id))
      (continuous_const.mul (coord (-i)).continuous)) ?_
  intro f
  rw [← include_mul, trace, rawCoord_poly, mul_coord, basis,
    Finsupp.sum_single_index (by simp), coord_poly, zero_sub, one_mul]
  have hw : (weight (-i) : ℂ) ≠ 0 := by exact_mod_cast (weight_pos (-i)).ne'
  field_simp

def traceMap : A →L[ℂ] StrongDual ℂ A :=
  LinearMap.mkContinuous₂
    { toFun := fun a => trace.toLinearMap.comp (LinearMap.mul ℂ A a)
      map_add' := by intro x y; ext z; simp [add_mul]
      map_smul' := by intro c x; ext z; simp [smul_mul_assoc] }
    ‖trace‖ (fun x y => (trace.le_opNorm _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_mul_le x y) (norm_nonneg _)))

theorem traceMap_apply (x y : A) : traceMap x y = trace (x*y) := rfl

theorem traceMap_bound (x : A) : ‖traceMap x‖ ≤ ‖trace‖ * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound (traceMap x)
    (mul_nonneg (norm_nonneg trace) (norm_nonneg x)) (fun y => ?_)
  rw [traceMap_apply, mul_assoc]
  exact (trace.le_opNorm (x*y)).trans
    (mul_le_mul_of_nonneg_left (norm_mul_le x y) (norm_nonneg trace))

theorem traceMap_injective : Function.Injective traceMap := by
  intro x y h
  apply eq_of_coord
  intro i
  have he := DFunLike.congr_fun h (includePoly (basis (-i)))
  simp only [traceMap_apply] at he
  rw [trace_symmetric x, trace_symmetric y, trace_basis, trace_basis, neg_neg] at he
  exact mul_left_cancel₀ (mul_ne_zero (phase_ne_zero _) (inv_ne_zero
    (by exact_mod_cast (weight_pos i).ne'))) he

theorem coord_in_range (i : G) : coord i ∈ LinearMap.range traceMap.toLinearMap := by
  let c : ℂ := phase ((-i).2 * i.1) * (weight i : ℂ)⁻¹
  have hc : c ≠ 0 := mul_ne_zero (phase_ne_zero _) (inv_ne_zero
    (by exact_mod_cast (weight_pos i).ne'))
  refine ⟨c⁻¹ • includePoly (basis (-i)), ?_⟩
  ext x
  change traceMap (c⁻¹ • includePoly (basis (-i))) x = _
  rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, traceMap_apply, trace_basis,
    neg_neg]
  change c⁻¹ * (c * coord i x) = coord i x
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

theorem traceMap_dense : DenseRange traceMap := by
  refine (Metric.denseRange_iff (f := ⇑traceMap)).mpr (fun f ε hε => ?_)
  obtain ⟨s, hs⟩ := dual_approx f ε hε
  obtain ⟨x, hx⟩ := (show ∑ i ∈ s, f (unitVec i) • coord i ∈ LinearMap.range traceMap.toLinearMap from
    (LinearMap.range traceMap.toLinearMap).sum_mem
      (fun i _ => (LinearMap.range traceMap.toLinearMap).smul_mem _ (coord_in_range i)))
  refine ⟨x, ?_⟩
  change traceMap x = _ at hx
  calc
    dist f (traceMap x) = ‖f - traceMap x‖ := dist_eq_norm f (traceMap x)
    _ = ‖f - ∑ i ∈ s, f (unitVec i) • coord i‖ :=
      congrArg (fun y : StrongDual ℂ A => ‖f - y‖) hx
    _ < ε := hs

theorem traceMap_bimodule (a b x : A) :
    (traceMap b (x*a) = traceMap (a*b) x) ∧
      (traceMap (a*b) x = traceMap a (b*x)) := by
  constructor
  · simp only [traceMap_apply]
    rw [← mul_assoc b x a, trace_symmetric (b*x), mul_assoc]
  · simp only [traceMap_apply, mul_assoc]

-- Averages of conjugations contract every coefficient away from the identity.
def conjugate (v : G) (x : A) : A :=
  includePoly (basis v) * x * includePoly (basis (-v))

theorem conjugate_single (v j : G) (a : ℂ) (hv : v.2 * v.1 = 0) :
    basis v * Finsupp.single j a * basis (-v) =
      Finsupp.single j (a * phase (v.2*j.1 - j.2*v.1)) := by
  simp only [basis, mul_single, one_mul, mul_one, Prod.snd_add, Prod.fst_neg]
  rw [show v+j+-v=j by abel, mul_assoc, ← phase_add]
  congr 2
  rw [mul_neg, add_mul, hv, zero_add, sub_eq_add_neg]

theorem coord_conjugate (v : G) (hv : v.2*v.1 = 0) (i : G) (x : A) :
    coord i (conjugate v x) = phase (v.2*i.1-i.2*v.1) * coord i x := by
  refine include_dense.induction_on x (isClosed_eq ?_ ?_) ?_
  · exact (coord i).continuous.comp
      ((continuous_const.mul continuous_id).mul continuous_const)
  · exact continuous_const.mul (coord i).continuous
  intro p
  simp only [conjugate, ← include_mul, coord_poly]
  induction p using Finsupp.induction_linear with
  | zero => simp [mul_zero_poly, zero_mul_poly]
  | add p q hp hq =>
    simp only [mul_add_poly, add_mul_poly, Finsupp.add_apply, mul_add, hp, hq]
  | single j a =>
    rw [conjugate_single v j a hv]
    by_cases h : i = j
    · subst j
      simp only [Finsupp.single_eq_same]
      ring
    · simp [Finsupp.single_apply, h, Ne.symm h]

def avgPhase (n : ℤ) : ℂ := (1 + phase n) / 2

theorem norm_avgPhase (n : ℤ) : ‖avgPhase n‖ ≤ 1 := by
  have h := norm_add_le (1 : ℂ) (phase n)
  simp only [norm_one, norm_phase] at h
  simp [avgPhase, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  linarith

theorem norm_avgPhase_lt {n : ℤ} (hn : n ≠ 0) : ‖avgPhase n‖ < 1 := by
  have h₁ := Complex.normSq_add 1 (phase n)
  have h₂ := Complex.normSq_sub 1 (phase n)
  simp only [Complex.normSq_eq_norm_sq, norm_one, norm_phase] at h₁ h₂
  have h₃ : 0 < ‖(1 : ℂ) - phase n‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hn (phase_eq_one he.symm)))
  have h₄ : ‖(1 : ℂ) + phase n‖ < 2 := by
    nlinarith only [h₁, h₂, sq_pos_of_pos h₃, norm_nonneg ((1 : ℂ) + phase n)]
  simp [avgPhase, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  linarith

def average (v : G) (x : A) : A := (2 : ℂ)⁻¹ • (x + conjugate v x)

theorem coord_average (v : G) (hv : v.2*v.1 = 0) (i : G) (x : A) :
    coord i (average v x) = avgPhase (v.2*i.1-i.2*v.1) * coord i x := by
  simp only [average, map_smul, map_add, smul_eq_mul, coord_conjugate v hv, avgPhase]
  ring

def step (x : A) : A := average (1,0) (average (0,1) x)

def factor (i : G) : ℂ := avgPhase (-i.2) * avgPhase i.1

theorem coord_step (i : G) (x : A) : coord i (step x) = factor i * coord i x := by
  rw [step, coord_average (1,0) (by norm_num), coord_average (0,1) (by norm_num)]
  simp [factor, mul_assoc]

theorem factor_zero : factor 0 = 1 := by norm_num [factor, avgPhase]

theorem norm_factor (i : G) : ‖factor i‖ ≤ 1 := by
  rw [factor, norm_mul]
  exact mul_le_one₀ (norm_avgPhase _) (norm_nonneg _) (norm_avgPhase _)

theorem norm_factor_lt {i : G} (hi : i ≠ 0) : ‖factor i‖ < 1 := by
  rw [factor, norm_mul]
  by_cases h : i.1 = 0
  · have hn : -i.2 ≠ 0 := by
      intro hz
      apply hi
      exact Prod.ext h (neg_eq_zero.mp hz)
    calc
      _ ≤ ‖avgPhase (-i.2)‖ * 1 := mul_le_mul_of_nonneg_left (norm_avgPhase _) (norm_nonneg _)
      _ < 1 := by simpa only [mul_one] using norm_avgPhase_lt hn
  · calc
      _ ≤ 1 * ‖avgPhase i.1‖ := mul_le_mul_of_nonneg_right (norm_avgPhase _) (norm_nonneg _)
      _ < 1 := by simpa only [one_mul] using norm_avgPhase_lt h

theorem coord_iterate (i : G) (x : A) (n : ℕ) :
    coord i (step^[n] x) = factor i ^ n * coord i x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', coord_step, ih, pow_succ', mul_assoc]

def project (x : A) : A := coord 0 x • unitVec 0

theorem project_dist (x y : A) : dist (project x) (project y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  apply norm_le_coord (norm_nonneg _)
  intro i
  simp only [project, map_sub, map_smul, smul_eq_mul, coord_unitVec, mul_ite, mul_one, mul_zero]
  by_cases hi : i = 0
  · simpa only [hi, if_true, ← map_sub] using norm_coord 0 (x-y)
  · simp [hi]

theorem iterate_dist (x y : A) (n : ℕ) : dist (step^[n] x) (step^[n] y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  apply norm_le_coord (norm_nonneg _)
  intro i
  rw [map_sub, coord_iterate, coord_iterate, ← mul_sub, ← map_sub, norm_mul, norm_pow]
  calc
    _ ≤ 1 * ‖coord i (x-y)‖ := mul_le_mul_of_nonneg_right
      (pow_le_one₀ (norm_nonneg _) (norm_factor i)) (norm_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using norm_coord i (x-y)

theorem iterate_poly_limit (p : Poly) :
    Filter.Tendsto (fun n : ℕ => step^[n] (includePoly p)) Filter.atTop (nhds (project (includePoly p))) := by
  classical
  let x := includePoly p
  have he (n : ℕ) : step^[n] x = ∑ i ∈ p.support, (factor i ^ n * coord i x) • unitVec i := by
    apply eq_of_coord
    intro i
    rw [coord_iterate, map_sum]
    simp only [map_smul, smul_eq_mul, coord_unitVec, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq]
    by_cases hi : i ∈ p.support
    · simp [hi]
    · simp [hi, x, coord_poly, Finsupp.notMem_support_iff.mp hi]
  have hl (i : G) :
      Filter.Tendsto (fun n : ℕ => (factor i ^ n * coord i x) • unitVec i) Filter.atTop
        (nhds (if i = 0 then coord 0 x • unitVec 0 else 0)) := by
    by_cases hi : i = 0
    · subst i
      simpa only [factor_zero, one_pow, one_mul, if_true, project] using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => project x) Filter.atTop (nhds (project x)))
    · have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_factor_lt hi)).mul_const (coord i x)
      simpa only [zero_mul, zero_smul, if_neg hi] using h.smul_const (unitVec i)
  have hp := tendsto_finsetSum p.support (fun i _ => hl i)
  simp only [Finset.sum_ite_eq'] at hp
  have H : (if 0 ∈ p.support then coord 0 x • unitVec 0 else 0) = project x := by
    by_cases hz : (0 : G) ∈ p.support
    · simp [hz, project]
    · simp [hz, project, x, coord_poly, Finsupp.notMem_support_iff.mp hz]
  rw [H] at hp
  exact hp.congr (fun n => (he n).symm)

theorem project_closure (I : TwoSidedIdeal A) (x : A) (hx : x ∈ I) :
    project x ∈ closure (I : Set A) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p, hp⟩ := Metric.denseRange_iff.mp include_dense x (ε/3) (by positivity)
  have hm (n : ℕ) : step^[n] x ∈ I := by
    have hstep (y : A) (hy : y ∈ I) : step y ∈ I := by
      have havg (v : G) (z : A) (hz : z ∈ I) : average v z ∈ I := by
        unfold average conjugate
        rw [Algebra.smul_def]
        exact I.mul_mem_left _ _ (I.add_mem hz (I.mul_mem_right _ _
          (I.mul_mem_left _ _ hz)))
      exact havg _ _ (havg _ _ hy)
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  have hlim := Metric.tendsto_atTop.mp (iterate_poly_limit p) (ε/3) (by positivity)
  obtain ⟨n, hn⟩ := hlim
  refine ⟨step^[n] x, hm n, ?_⟩
  have h₁ := project_dist x (includePoly p)
  have h₂ := iterate_dist (includePoly p) x n
  have h₃ := hn n le_rfl
  rw [dist_comm (step^[n] (includePoly p))] at h₃
  rw [dist_comm (includePoly p) x] at h₂
  have h₄ := dist_triangle (project x) (project (includePoly p)) (step^[n] x)
  have h₅ := dist_triangle (project (includePoly p)) (step^[n] (includePoly p)) (step^[n] x)
  linarith

theorem project_unit (x : A) (hx : coord 0 x ≠ 0) : IsUnit (project x) := by
  have hw : (weight 0 : ℂ) ≠ 0 := by exact_mod_cast (weight_pos (0 : G)).ne'
  have hu : unitVec 0 = (weight 0 : ℂ)⁻¹ • (1 : A) := by
    rw [← include_one, ← map_smul]
    change includePoly (Finsupp.single 0 _) = includePoly (_ • basis 0)
    simp [basis, Finsupp.smul_single, smul_eq_mul]
  rw [project, hu, smul_smul, Algebra.smul_def, mul_one]
  exact (isUnit_iff_ne_zero.mpr (mul_ne_zero hx (inv_ne_zero hw))).map (algebraMap ℂ A)

theorem eq_bot_or_top (I : TwoSidedIdeal A) : I = ⊥ ∨ I = ⊤ := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ I, x ≠ (0 : A) := by
    by_contra! h
    apply hI
    exact le_antisymm (fun x hx => (TwoSidedIdeal.mem_bot A).mpr (h x hx)) bot_le
  obtain ⟨i, hi⟩ : ∃ i, coord i x ≠ 0 := by
    by_contra! h
    exact hx0 (eq_of_coord (fun i => by simp [h i]))
  let y := includePoly (basis (-i)) * x
  have hy : y ∈ I := I.mul_mem_left _ _ hx
  have hy0 : coord 0 y ≠ 0 := by
    intro hz
    have ht : trace y = 0 := by simp [trace, rawCoord, hz]
    have hn : trace y ≠ 0 := by
      rw [show y = includePoly (basis (-i)) * x from rfl, trace_basis, neg_neg]
      exact mul_ne_zero (mul_ne_zero (phase_ne_zero _) (inv_ne_zero
        (by exact_mod_cast (weight_pos i).ne'))) hi
    exact hn ht
  have hu := project_unit y hy0
  have hc := project_closure I y hy
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp Units.isOpen (project y) hu
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hc ε hε
  have hzu : IsUnit z := hb (by simpa only [Metric.mem_ball, dist_comm z] using hd)
  obtain ⟨u, rfl⟩ := hzu
  have ho : (1 : A) ∈ I := by simpa using I.mul_mem_left (↑u⁻¹) (↑u) hz
  exact top_unique (fun z _ => by simpa using I.mul_mem_left z 1 ho)

instance : Nontrivial A := includePoly.injective.nontrivial

instance : IsSimpleRing A := ⟨⟨eq_bot_or_top⟩⟩

theorem unitVec_independent : LinearIndependent ℂ unitVec := by
  classical
  rw [linearIndependent_iff']
  intro s f h i hi
  have he := congrArg (coord i) h
  simpa only [map_sum, map_smul, smul_eq_mul, coord_unitVec, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, hi, if_true, map_zero] using he

-- Lift the scalar field and algebra to the universes quantified by the target.
universe u v

abbrev LC := ULift.{u} ℂ

instance liftNormedField : NormedField LC.{u} :=
  ⟨fun x y => dist_eq_norm_neg_add x.down y.down, fun x y => norm_mul x.down y.down⟩

instance liftDenseField : DenselyNormedField LC.{u} where
  lt_norm_lt x y hx hxy := by
    obtain ⟨z, hz, hz'⟩ := DenselyNormedField.lt_norm_lt (α := ℂ) x y hx hxy
    exact ⟨ULift.up z, hz, hz'⟩

instance liftStar : StarRing LC.{u} where
  star x := ULift.up (star x.down)
  star_involutive x := ULift.down_injective (star_star x.down)
  star_mul x y := ULift.down_injective (star_mul x.down y.down)
  star_add x y := ULift.down_injective (star_add x.down y.down)

def liftRe : LC.{u} →+ ℝ :=
  ⟨⟨fun x => x.down.re, Complex.zero_re⟩, fun x y => Complex.add_re x.down y.down⟩

def liftIm : LC.{u} →+ ℝ :=
  ⟨⟨fun x => x.down.im, Complex.zero_im⟩, fun x y => Complex.add_im x.down y.down⟩

instance liftOrder : PartialOrder LC.{u} :=
  letI : PartialOrder ℂ := RCLike.toPartialOrder (K := ℂ)
  PartialOrder.lift (fun x : LC.{u} => x.down) ULift.down_injective

instance liftRCLike : RCLike LC.{u} := by
  classical
  refine RCLike.mk liftRe liftIm (ULift.up Complex.I) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Complex.I_re
  · exact Or.inr (ULift.down_injective Complex.I_mul_I)
  · intro z
    exact ULift.down_injective (Complex.re_add_im z.down)
  · exact Complex.ofReal_re
  · exact Complex.ofReal_im
  · intro z w
    exact Complex.mul_re z.down w.down
  · intro z w
    exact Complex.mul_im z.down w.down
  · intro z
    exact Complex.conj_re z.down
  · intro z
    exact Complex.conj_im z.down
  · exact ULift.down_injective Complex.conj_I
  · intro z
    exact (Complex.normSq_eq_norm_sq z.down).symm.trans (Complex.normSq_apply z.down)
  · intro z
    change z.down.im * Complex.I.im = z.down.im
    rw [Complex.I_im, mul_one]
  · intro z w
    letI : PartialOrder ℂ := RCLike.toPartialOrder (K := ℂ)
    change z.down ≤ w.down ↔ z.down.re ≤ w.down.re ∧ z.down.im = w.down.im
    exact RCLike.le_iff_re_im

theorem up_continuous {E : Type*} [NormedAddCommGroup E] :
    Continuous (ULift.up : E → ULift.{u} E) := by
  have h : Isometry (ULift.up : E → ULift.{u} E) := Isometry.of_dist_eq fun _ _ => rfl
  exact h.continuous

theorem down_continuous {E : Type*} [NormedAddCommGroup E] :
    Continuous (ULift.down : ULift.{u} E → E) := by
  have h : Isometry (ULift.down : ULift.{u} E → E) := Isometry.of_dist_eq fun _ _ => rfl
  exact h.continuous
abbrev LA := ULift.{v} A

instance liftAlgebra : Algebra LC.{u} LA.{v} where
  smul c x := ULift.up (c.down • x.down)
  algebraMap := ULift.ringEquiv.symm.toRingHom.comp
    ((algebraMap ℂ A).comp ULift.ringEquiv.toRingHom)
  commutes' c x := by
    apply ULift.down_injective
    change algebraMap ℂ A c.down * x.down = x.down * algebraMap ℂ A c.down
    exact Algebra.commutes c.down x.down
  smul_def' c x := by
    apply ULift.down_injective
    change c.down • x.down = algebraMap ℂ A c.down * x.down
    exact Algebra.smul_def c.down x.down

instance liftNormedAlgebra : NormedAlgebra LC.{u} LA.{v} :=
  ⟨fun c x => (norm_smul c.down x.down).le⟩

instance liftSimple : IsSimpleRing LA.{v} := by
  constructor
  constructor
  intro I
  let J := TwoSidedIdeal.comap (ULift.ringEquiv.symm : A ≃+* LA.{v}).toRingHom I
  rcases eq_bot_or_top J with h | h
  · left
    apply le_antisymm _ bot_le
    intro x hx
    have han : x.down ∈ J := hx
    rw [h] at han
    exact (TwoSidedIdeal.mem_bot _).mpr (ULift.down_injective ((TwoSidedIdeal.mem_bot _).mp han))
  · right
    apply top_unique
    intro x hx
    have han : x.down ∈ J := by rw [h]; trivial
    exact han

def liftDual (f : StrongDual ℂ A) : StrongDual LC.{u} LA.{v} where
  toLinearMap :=
    { toFun := fun x => ULift.up (f x.down)
      map_add' := fun x y => congrArg ULift.up (map_add f x.down y.down)
      map_smul' := fun c x => congrArg ULift.up (map_smul f c.down x.down) }
  cont := up_continuous.comp (f.continuous.comp down_continuous)

def lowerDual (f : StrongDual LC.{u} LA.{v}) : StrongDual ℂ A where
  toLinearMap :=
    { toFun := fun x => (f (ULift.up x)).down
      map_add' := fun x y => congrArg ULift.down (map_add f (ULift.up x) (ULift.up y))
      map_smul' := fun c x => congrArg ULift.down (map_smul f (ULift.up c) (ULift.up x)) }
  cont := down_continuous.comp (f.continuous.comp up_continuous)

theorem liftDual_estimate (f : StrongDual ℂ A) (g : StrongDual LC.{u} LA.{v}) :
    ‖liftDual f - g‖ ≤ ‖f - lowerDual g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound (liftDual f - g)
    (norm_nonneg (f - lowerDual g)) (fun x => ?_)
  exact (f - lowerDual g).le_opNorm x.down

theorem liftDual_norm (f : StrongDual ℂ A) :
    ‖(liftDual f : StrongDual LC.{u} LA.{v})‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound (liftDual f : StrongDual LC.{u} LA.{v})
    (norm_nonneg f) (fun x => ?_)
  exact f.le_opNorm x.down

def liftTraceLinear : LA.{v} →ₗ[LC.{u}] StrongDual LC.{u} LA.{v} where
  toFun x := liftDual (traceMap x.down)
  map_add' x y := by
    apply ContinuousLinearMap.ext
    intro z
    apply ULift.down_injective
    change traceMap (x.down + y.down) z.down =
      traceMap x.down z.down + traceMap y.down z.down
    exact DFunLike.congr_fun (map_add traceMap x.down y.down) z.down
  map_smul' c x := by
    apply ContinuousLinearMap.ext
    intro z
    apply ULift.down_injective
    change traceMap (c.down • x.down) z.down = c.down * traceMap x.down z.down
    exact DFunLike.congr_fun (map_smul traceMap c.down x.down) z.down

set_option maxHeartbeats 1000000 in
def liftTraceMap : LA.{v} →L[LC.{u}] StrongDual LC.{u} LA.{v} := by
  refine LinearMap.mkContinuous (𝕜 := LC.{u}) (𝕜₂ := LC.{u})
    (E := LA.{v}) (F := StrongDual LC.{u} LA.{v})
    (σ := RingHom.id LC.{u}) liftTraceLinear ‖trace‖ ?_
  intro x
  change ‖(liftDual (traceMap x.down) : StrongDual LC.{u} LA.{v})‖ ≤ ‖trace‖ * ‖x.down‖
  exact le_trans (liftDual_norm _) (traceMap_bound _)

theorem liftTraceMap_apply (x y : LA.{v}) :
    ((liftTraceMap x : StrongDual LC.{u} LA.{v}) y).down = traceMap x.down y.down := rfl

theorem liftTraceMap_injective : Function.Injective (liftTraceMap : LA.{v} →L[LC.{u}] StrongDual LC.{u} LA.{v}) := by
  intro x y h
  apply ULift.down_injective
  apply traceMap_injective
  apply ContinuousLinearMap.ext
  intro z
  have hh := congrArg (fun a : LC.{u} => a.down) (DFunLike.congr_fun h (ULift.up z))
  simpa only [liftTraceMap_apply] using hh

theorem liftTraceMap_dense : DenseRange (liftTraceMap : LA.{v} →L[LC.{u}] StrongDual LC.{u} LA.{v}) := by
  refine (Metric.denseRange_iff
    (f := ⇑(liftTraceMap : LA.{v} →L[LC.{u}] StrongDual LC.{u} LA.{v}))).mpr
    (fun f ε hε => ?_)
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp traceMap_dense (lowerDual f) ε hε
  refine ⟨ULift.up x, ?_⟩
  have hnorm : ‖traceMap x - lowerDual f‖ < ε := calc
    ‖traceMap x - lowerDual f‖ = ‖lowerDual f - traceMap x‖ :=
      norm_sub_rev (traceMap x) (lowerDual f)
    _ = dist (lowerDual f) (traceMap x) := (dist_eq_norm (lowerDual f) (traceMap x)).symm
    _ < ε := hx
  have hh : ‖liftDual (traceMap x) - f‖ < ε :=
    (liftDual_estimate (traceMap x) f).trans_lt hnorm
  change dist f (liftDual (traceMap x)) < ε
  calc
    dist f (liftDual (traceMap x)) = ‖f - liftDual (traceMap x)‖ := dist_eq_norm f (liftDual (traceMap x))
    _ = ‖liftDual (traceMap x) - f‖ := norm_sub_rev f (liftDual (traceMap x))
    _ < ε := hh

theorem liftTraceMap_bimodule (a b x : LA.{v}) :
    let D : LA.{v} →L[LC.{u}] StrongDual LC.{u} LA.{v} := liftTraceMap
    (D b (x*a) = D (a*b) x) ∧ (D (a*b) x = D a (b*x)) := by
  have h := traceMap_bimodule a.down b.down x.down
  dsimp only
  constructor
  · apply ULift.down_injective
    rw [liftTraceMap_apply, liftTraceMap_apply]
    exact h.1
  · apply ULift.down_injective
    rw [liftTraceMap_apply, liftTraceMap_apply]
    exact h.2

theorem liftInfiniteDimensional : ¬FiniteDimensional LC.{u} LA.{v} := by
  intro h
  let f (i : G) : LA.{v} := ULift.up (unitVec i)
  have hf : LinearIndependent LC.{u} f := by
    classical
    rw [linearIndependent_iff']
    intro s g he i hi
    apply ULift.down_injective
    have hh := congrArg (ULift.ringEquiv : LA.{v} ≃+* A) he
    have hz : (∑ j ∈ s, (g j).down • unitVec j) = 0 := by
      rw [map_sum, map_zero] at hh
      change (∑ j ∈ s, (g j).down • unitVec j) = 0 at hh
      exact hh
    exact (linearIndependent_iff'.mp unitVec_independent) s (fun j => (g j).down) hz i hi
  letI : Finite G := hf.finite
  exact not_finite G

end Rotation485384

open Rotation485384 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485384.main) := by
  intro target
  exact liftInfiniteDimensional (target LC LA
    ⟨liftTraceMap, liftTraceMap_injective, liftTraceMap_dense, liftTraceMap_bimodule⟩)
