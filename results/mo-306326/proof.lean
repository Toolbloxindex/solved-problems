import OMAStatements.S_mo_306326

namespace OMA.S_mo_306326

open MvPolynomial
open scoped BigOperators

noncomputable def equatorPolynomial : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ 2 + X 1 ^ 2 - C 2 * X 2 ^ 2

lemma equatorPolynomial_deriv_zero :
    pderiv 0 equatorPolynomial = C 2 * X 0 := by
  simp only [equatorPolynomial, map_sub, map_add, pderiv_C_mul, pderiv_pow, pderiv_X,
    Pi.single_apply]
  norm_num [Fin.ext_iff, map_ofNat] <;> ring

lemma equatorPolynomial_deriv_one :
    pderiv 1 equatorPolynomial = C 2 * X 1 := by
  simp only [equatorPolynomial, map_sub, map_add, pderiv_C_mul, pderiv_pow, pderiv_X,
    Pi.single_apply]
  norm_num [Fin.ext_iff, map_ofNat] <;> ring

lemma equatorPolynomial_deriv_two :
    pderiv 2 equatorPolynomial = C (-4) * X 2 := by
  simp only [equatorPolynomial, map_sub, map_add, pderiv_C_mul, pderiv_pow, pderiv_X,
    Pi.single_apply]
  norm_num [Fin.ext_iff, map_ofNat] <;> ring

lemma equatorPolynomial_harmonic :
    IsSphericalHarmonicPolynomial 2 equatorPolynomial := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have he := congrArg (eval (![1, 0, 0] : Fin 3 → ℝ)) h
    simp only [equatorPolynomial, map_add, map_sub, map_mul, map_pow, eval_X, eval_C,
      map_zero] at he
    change (1 : ℝ) ^ 2 + 0 ^ 2 - 2 * 0 ^ 2 = 0 at he
    norm_num at he
  · have h (i : Fin 3) : (X i : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 :=
      isHomogeneous_X ℝ i
    exact (((h 0).pow 2).add ((h 1).pow 2)).sub (((h 2).pow 2).C_mul 2)
  · rw [Fin.sum_univ_three, equatorPolynomial_deriv_zero, equatorPolynomial_deriv_one,
      equatorPolynomial_deriv_two]
    simp only [pderiv_C_mul, pderiv_X_self, mul_one]
    norm_num [map_ofNat]

noncomputable def equatorVector (t : ℝ) : Ambient :=
  WithLp.toLp 2 ![Real.cos t, Real.sin t, 0]

lemma equatorVector_norm (t : ℝ) : ‖equatorVector t‖ = 1 := by
  have hs : ‖equatorVector t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    change ‖Real.cos t‖ ^ 2 + ‖Real.sin t‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, norm_zero, zero_pow (by decide),
      add_zero, add_comm, Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (equatorVector t)]

noncomputable def equatorPoint (t : ℝ) : UnitSphere :=
  ⟨equatorVector t, by
    rw [Metric.mem_sphere, dist_zero_right, equatorVector_norm]⟩

lemma equatorPoint_critical (t : ℝ) : IsCriticalPoint equatorPolynomial (equatorPoint t) := by
  refine ⟨2, fun i => ?_⟩
  fin_cases i
  · simp [equatorPolynomial_deriv_zero]
  · simp [equatorPolynomial_deriv_one]
  · simp [equatorPolynomial_deriv_two, equatorPoint, equatorVector]

lemma equatorPoint_angle (t : ℝ) (ht₀ : 0 ≤ t) (htπ : t ≤ Real.pi) :
    InnerProductGeometry.angle (equatorPoint t : Ambient) (equatorPoint 0 : Ambient) = t := by
  change InnerProductGeometry.angle (equatorVector t) (equatorVector 0) = t
  rw [InnerProductGeometry.angle, equatorVector_norm, equatorVector_norm, mul_one, div_one]
  have hi : inner ℝ (equatorVector t) (equatorVector 0) = Real.cos t := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change Real.cos 0 * Real.cos t + Real.sin 0 * Real.sin t + (0 : ℝ) * 0 = Real.cos t
    simp
  rw [hi, Real.arccos_cos ht₀ htπ]

lemma equatorPoint_interval_infinite :
    {x : UnitSphere | InnerProductGeometry.angle (x : Ambient) (equatorPoint 0 : Ambient) <
      1 / (2 : ℝ) ^ 2 ∧ IsCriticalPoint equatorPolynomial x}.Infinite := by
  let : Infinite (Set.Ioo (0 : ℝ) (1 / 4)) :=
    (Set.Ioo_infinite (show (0 : ℝ) < 1 / 4 by norm_num)).to_subtype
  have hangle (t : Set.Ioo (0 : ℝ) (1 / 4)) :
      InnerProductGeometry.angle (equatorPoint (t : ℝ) : Ambient) (equatorPoint 0 : Ambient) =
        (t : ℝ) :=
    equatorPoint_angle t t.property.1.le (by linarith [t.property.2, Real.pi_gt_three])
  apply Set.infinite_of_injective_forall_mem
    (f := fun t : Set.Ioo (0 : ℝ) (1 / 4) => equatorPoint t)
  · intro s t h
    apply Subtype.ext
    have ha := congrArg
      (fun x : UnitSphere => InnerProductGeometry.angle (x : Ambient) (equatorPoint 0 : Ambient)) h
    exact (hangle s).symm.trans (ha.trans (hangle t))
  · intro t
    exact ⟨by rw [hangle t]; norm_num; exact t.property.2, equatorPoint_critical t⟩

end OMA.S_mo_306326

open OMA.S_mo_306326

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306326.main) := by
  rintro ⟨bound, hbound⟩
  have h := hbound 2 (by decide) equatorPolynomial equatorPolynomial_harmonic (equatorPoint 0)
  simp only [Nat.cast_ofNat, equatorPoint_interval_infinite.encard_eq] at h
  exact (not_le_of_gt (ENat.coe_lt_top bound)) h
