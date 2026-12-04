import OMAStatements.S_mo_294597

-- Credit: @Toolbloxindex

open scoped CStarAlgebra ComplexOrder Matrix

open OMA.S_mo_294597

private lemma mo294597_eq_zero_of_star_mul_self {B : Type*} [CStarAlgebra B]
    {x : B} (h : star x * x = 0) : x = 0 := by
  apply norm_eq_zero.mp
  have hnorm := CStarRing.norm_star_mul_self (x := x)
  rw [h, norm_zero] at hnorm
  exact (mul_eq_zero.mp hnorm.symm).elim id id

private lemma mo294597_row {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {u v : B} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u * v = 0) :
    ∃ R : Matrix (Fin 1) (Fin 2) B, R * Rᴴ = !![u + v] ∧ Rᴴ * R = !![u, 0; 0, v] := by
  let x := CFC.sqrt u
  let y := CFC.sqrt v
  have hx : star x = x := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg u)).star_eq
  have hy : star y = y := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg v)).star_eq
  have hvstar : star v = v := (IsSelfAdjoint.of_nonneg hv).star_eq
  have hxx : x * x = u := CFC.sqrt_mul_sqrt_self u hu
  have hyy : y * y = v := CFC.sqrt_mul_sqrt_self v hv
  have hxv : x * v = 0 := by
    apply mo294597_eq_zero_of_star_mul_self
    calc
      star (x * v) * (x * v) = v * ((x * x) * v) := by
        rw [star_mul, hx, hvstar]
        simp only [mul_assoc]
      _ = 0 := by rw [hxx, huv, mul_zero]
  have hyx : y * x = 0 := by
    apply mo294597_eq_zero_of_star_mul_self
    calc
      star (y * x) * (y * x) = x * ((y * y) * x) := by
        rw [star_mul, hx, hy]
        simp only [mul_assoc]
      _ = 0 := by rw [hyy, ← mul_assoc, hxv, zero_mul]
  have hxy : x * y = 0 := by
    simpa only [star_mul, hx, hy, star_zero] using congrArg star hyx
  refine ⟨!![x, y], ?_, ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change x * star x + y * star y = u + v
    rw [hx, hy, hxx, hyy]
  · ext i j
    fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_one]
    · change star x * x = u
      rw [hx, hxx]
    · change star x * y = 0
      rw [hx, hxy]
    · change star y * x = 0
      rw [hy, hyx]
    · change star y * y = v
      rw [hy, hyy]

private lemma mo294597_starAlgHom_map_nonneg {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B]
    {n : ℕ} (f : A →⋆ₐ[ℂ] B) {M : CStarMatrix (Fin n) (Fin n) A} (hM : 0 ≤ M) :
    0 ≤ M.map f := by
  exact map_nonneg (CStarMatrix.mapₙₐ f.toNonUnitalStarAlgHom) hM

private noncomputable def mo294597_average : (ℂ × ℂ) →CP ℂ := by
  let f : (ℂ × ℂ) →ₗ[ℂ] ℂ :=
    (1 / 2 : ℂ) • (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ)
  refine ⟨f, ?_⟩
  intro n M hM
  let p := StarAlgHom.fst ℂ ℂ ℂ
  let q := StarAlgHom.snd ℂ ℂ ℂ
  have hmap : M.map f = (1 / 2 : ℝ) • (M.map p + M.map q) := by
    apply CStarMatrix.ext
    intro i j
    simp only [CStarMatrix.map_apply, CStarMatrix.smul_apply, CStarMatrix.add_apply]
    change (1 / 2 : ℂ) • ((M i j).1 + (M i j).2) =
      (1 / 2 : ℝ) • ((M i j).1 + (M i j).2)
    rw [← Complex.coe_smul]
    norm_num
  rw [hmap]
  exact smul_nonneg (by norm_num)
    (add_nonneg (mo294597_starAlgHom_map_nonneg p hM) (mo294597_starAlgHom_map_nonneg q hM))

theorem OMA.solution : type_of% @OMA.S_mo_294597.main := by
  constructor
  · intro A B _ _ _ _ _ _ φ
    constructor
    · intro m n X Y
      ext i j
      cases i <;> cases j <;>
        simp only [Matrix.map_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, map_zero]
    · intro hφ a b ha hb hab
      rw [map_add]
      exact mo294597_row (map_nonneg φ ha) (map_nonneg φ hb) (hφ a b ha hb hab)
  · refine ⟨mo294597_average, ?_, ?_⟩
    · intro z
      change ‖(1 / 2 : ℂ) • (z.1 + z.2)‖ ≤ max ‖z.1‖ ‖z.2‖
      have hscale : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
        norm_num [Real.norm_eq_abs]
      rw [norm_smul, hscale]
      linarith [norm_add_le z.1 z.2, le_max_left ‖z.1‖ ‖z.2‖, le_max_right ‖z.1‖ ‖z.2‖]
    · intro h
      have he := h (1, 0) (0, 1) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ (by simp)
      change ((1 / 2 : ℂ) * (1 + 0)) * ((1 / 2 : ℂ) * (0 + 1)) = 0 at he
      norm_num at he
