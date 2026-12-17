module

public import RefinedBMV.Basic

/-!
# Bidegree (3, 3) in Every Finite Dimension (Proposition 3.1)

Formalizes Proposition 3.1 and Lemma 9.1 (case `n = 3`):
- Explicit three-line Cauchy kernel `K33` (Equation 3.1)
- Exact polynomial cyclic splitting `D_{3,3}(x,y,z) = K_x(y,z) + K_y(z,x) + K_z(x,y)`
- PSDness of `K33 x` on `(0, ∞)` and strict positive definiteness on distinct nodes in `[0, z)`
- Full trace inequality `Tr((A B)^3) <= A_{3,3}(A, B)` for all `A, B >= 0` in every dimension
-/

@[expose] public section

namespace RefinedBMV

open Matrix Finset BigOperators
open scoped MatrixOrder ComplexOrder

noncomputable section

/-- Explicit expansion of `h_3(x, y, z)` into its 10 monomials. -/
lemma homSym_three_three (x y z : ℝ) :
    homSym 3 3 ![x, y, z] =
      x ^ 3 + y ^ 3 + z ^ 3 + x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z +
        z ^ 2 * x + z ^ 2 * y + x * y * z := by
  rw [homSym_three]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.add_sub_cancel_left]
  ring

/-- Explicit expansion of `D_{3,3}(x, y, z) = h_3(x, y, z) - 10 x y z`. -/
lemma defectD_three_three (x y z : ℝ) :
    defectD 3 3 ![x, y, z] =
      x ^ 3 + y ^ 3 + z ^ 3 + x ^ 2 * y + x ^ 2 * z + y ^ 2 * x + y ^ 2 * z +
        z ^ 2 * x + z ^ 2 * y - 9 * x * y * z := by
  unfold defectD
  rw [homSym_three_three, compCount_33, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_ofNat]
  have hdiv : (3 : ℝ) / (3 : ℝ) = 1 := by norm_num
  rw [hdiv, Real.rpow_one]
  ring

/-- Three-line Cauchy kernel `K_x(y, z)` of Equation (3.1).
Note that with division by zero returning `0`, this expression already agrees with the
continuous extension to `[0, x)^2` at `y = 0` or `z = 0`. -/
def K33 (x y z : ℝ) : ℝ :=
  ((x - y) * (x - z)) / ((x + y) * (x + z)) *
    (x * (x + 3 * y) * (x + 3 * z) + 8 * y ^ 2 * z ^ 2 / (y + z))

lemma K33_eq_congr_sum (x y z : ℝ) :
    K33 x y z =
      ((x - y) / (x + y)) * ((x - z) / (x + z)) *
        (x * ((x + 3 * y) * (x + 3 * z)) + 8 * ((y ^ 2 * z ^ 2) * (1 / (y + z)))) := by
  unfold K33
  rw [div_mul_div_comm]
  ring

/-- PSDness of `K33 x` on `(0, ∞)` for every `x > 0`. -/
lemma K33_isPSDKernel {x : ℝ} (hx : 0 < x) :
    IsPSDKernel (Set.Ioi (0 : ℝ)) (K33 x) := by
  have h1 : IsPSDKernel (Set.Ioi (0 : ℝ)) (fun y z => x * ((x + 3 * y) * (x + 3 * z))) :=
    isPSDKernel_smul hx.le (isPSDKernel_rankOne _ fun y => x + 3 * y)
  have h2 : IsPSDKernel (Set.Ioi (0 : ℝ)) (fun y z => 8 * ((y ^ 2 * z ^ 2) * (1 / (y + z)))) :=
    isPSDKernel_smul (by norm_num) (isPSDKernel_congr (fun y => y ^ 2) isPSDKernel_cauchy)
  have h3 := isPSDKernel_congr (fun y => (x - y) / (x + y)) (isPSDKernel_add h1 h2)
  have hEq : K33 x = fun y z =>
      ((x - y) / (x + y)) * ((x - z) / (x + z)) *
        (x * ((x + 3 * y) * (x + 3 * z)) + 8 * ((y ^ 2 * z ^ 2) * (1 / (y + z)))) := by
    funext y z; exact K33_eq_congr_sum x y z
  rwa [hEq]

/-- Exact cyclic splitting identity `D_{3,3}(x, y, z) = K_x(y, z) + K_y(z, x) + K_z(x, y)`. -/
lemma K33_cyclic_split {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    defectD 3 3 ![x, y, z] = K33 x y z + K33 y z x + K33 z x y := by
  rw [defectD_three_three]
  unfold K33
  have hxy : x + y ≠ 0 := by linarith
  have hyz : y + z ≠ 0 := by linarith
  have hzx : z + x ≠ 0 := by linarith
  field_simp [hxy, hyz, hzx]
  ring

/-- Proposition 3.1: `Tr((A B)^3) <= A_{3,3}(A, B)` for all `A >= 0` and `B >= 0`
in every finite complex dimension. -/
theorem bmv_33 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((A * B) ^ 3).trace.re ≤ (wordAvg 3 3 A B).re := by
  have halt : altTrace 3 3 A B = ((A * B) ^ 3).trace := by
    unfold altTrace
    have hdiv : ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 1 := by norm_num
    rw [hdiv, matRpow_one hA]
  rw [← halt]
  exact three_letter_anchor_kernel_criterion (n := 3) (by omega)
    (fun x hx => K33_isPSDKernel hx)
    (fun x hx y hy z hz => K33_cyclic_split hx hy hz)
    hA hB

/-- Linear independence of distinct decaying exponentials `u ↦ exp (-x_i u)` on `(0, ∞)`. -/
lemma exp_decay_linear_independent {r : ℕ} {x : Fin r → ℝ} (hinj : Function.Injective x)
    {w : Fin r → ℝ} (hzero : ∀ u > 0, ∑ i : Fin r, w i * Real.exp (-(x i) * u) = 0) :
    ∀ i : Fin r, w i = 0 := by
  suffices hsup : ∀ (s : Finset (Fin r)), (∀ u > 0, ∑ i ∈ s, w i * Real.exp (-(x i) * u) = 0) →
      ∀ i ∈ s, w i = 0 by
    exact fun i => hsup Finset.univ hzero i (Finset.mem_univ i)
  intro s
  induction hs : s.card using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    intro hsum
    by_cases hne : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := s.exists_min_image x hne
      have hwm : w m = 0 := by
        -- Multiply by `exp (x m * u)` and let `u → +∞`!
        have htend : Filter.Tendsto
            (fun u : ℝ => ∑ i ∈ s, w i * Real.exp (-(x i - x m) * u))
            Filter.atTop (nhds (w m)) := by
          simp_rw [← Finset.add_sum_erase _ _ hm]
          have hrest : Filter.Tendsto
              (fun u : ℝ => ∑ i ∈ s.erase m, w i * Real.exp (-(x i - x m) * u))
              Filter.atTop (nhds 0) := by
            have h0 : (0 : ℝ) = ∑ _i ∈ s.erase m, (0 : ℝ) := by simp
            rw [h0]
            refine tendsto_finsetSum _ fun i hi => ?_
            have hne_im : i ≠ m := (Finset.mem_erase.mp hi).1
            have hlt : x m < x i :=
              lt_of_le_of_ne (hmin i (Finset.mem_erase.mp hi).2) (fun h => hne_im (hinj h.symm))
            have hneg : -(x i - x m) < 0 := by linarith
            have hexp : Filter.Tendsto (fun u : ℝ => Real.exp (-(x i - x m) * u))
                Filter.atTop (nhds 0) :=
              Real.tendsto_exp_atBot.comp
                (Filter.Tendsto.const_mul_atTop_of_neg hneg Filter.tendsto_id)
            simpa using hexp.const_mul (w i)
          have hself : (fun u : ℝ => w m * Real.exp (-(x m - x m) * u)) = fun _ => w m := by
            funext u; simp
          have hadd := (tendsto_const_nhds (x := w m)).add hrest
          simpa [hself] using hadd
        have hev : ∀ᶠ u : ℝ in Filter.atTop,
            ∑ i ∈ s, w i * Real.exp (-(x i - x m) * u) = 0 := by
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
          have hmul := congrArg (· * Real.exp (x m * u)) (hsum u hu)
          simp only [zero_mul, Finset.sum_mul] at hmul
          rw [← hmul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring
        exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      have hsum' : ∀ u > 0, ∑ i ∈ s.erase m, w i * Real.exp (-(x i) * u) = 0 := by
        intro u hu
        have h1 := hsum u hu
        rw [← Finset.add_sum_erase _ _ hm, hwm, zero_mul, zero_add] at h1
        exact h1
      have hcard : (s.erase m).card < k := by
        rw [Finset.card_erase_of_mem hm, hs]
        have := Finset.card_pos.mpr hne
        omega
      intro i hi
      by_cases him : i = m
      · exact him ▸ hwm
      · exact ih _ hcard (s.erase m) rfl hsum' i (Finset.mem_erase.mpr ⟨him, hi⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne; intro i hi; simp at hi

/-- Lemma 9.1 (case `n = 3`): For any anchor `z > 0`, `K33 z` is continuous on `[0, z)^2`
and its sample matrix on any finite set of distinct nodes in `[0, z)` is strictly positive definite. -/
theorem K33_lower_posDef {z : ℝ} (hz : 0 < z) {r : ℕ} {x : Fin r → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i < z) (hinj : Function.Injective x) :
    (Matrix.of fun i j : Fin r => K33 z (x i) (x j)).PosDef := by
  have hsym : (Matrix.of fun i j : Fin r => K33 z (x i) (x j)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, K33]
    ring
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun c hc => ?_⟩
  let d : Fin r → ℝ := fun i => c i * ((z - x i) / (z + x i))
  let posIdx : Finset (Fin r) := Finset.univ.filter fun i => 0 < x i
  have hpos_int : ∀ i ∈ posIdx, ∀ j ∈ posIdx,
      MeasureTheory.IntegrableOn (fun u : ℝ => d i * (x i) ^ 2 * (d j * (x j) ^ 2) *
          Real.exp (-(x i + x j) * u)) (Set.Ioi 0) MeasureTheory.volume ∧
      ∫ u in Set.Ioi (0 : ℝ), d i * (x i) ^ 2 * (d j * (x j) ^ 2) *
          Real.exp (-(x i + x j) * u) =
        d i * d j * ((x i) ^ 2 * (x j) ^ 2 / (x i + x j)) := by
    intro i hi j hj
    have hxi : 0 < x i := (Finset.mem_filter.mp hi).2
    have hxj : 0 < x j := (Finset.mem_filter.mp hj).2
    have hsum : 0 < x i + x j := add_pos hxi hxj
    refine ⟨(integrableOn_exp_mul_Ioi (by linarith : -(x i + x j) < 0) 0).const_mul _, ?_⟩
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith : -(x i + x j) < 0) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hsum.ne']
  have hquad : star c ⬝ᵥ ((Matrix.of fun i j => K33 z (x i) (x j)) *ᵥ c) =
      z * (∑ i : Fin r, d i * (z + 3 * x i)) ^ 2 +
        8 * ∫ u in Set.Ioi (0 : ℝ),
          (∑ i ∈ posIdx, d i * (x i) ^ 2 * Real.exp (-(x i) * u)) ^ 2 := by
    have h1 : star c ⬝ᵥ ((Matrix.of fun i j => K33 z (x i) (x j)) *ᵥ c) =
        z * (∑ i : Fin r, d i * (z + 3 * x i)) ^ 2 +
          8 * ∑ i : Fin r, ∑ j : Fin r, d i * d j * ((x i) ^ 2 * (x j) ^ 2 / (x i + x j)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum]
      have hterm : ∀ i j : Fin r,
          c i * (K33 z (x i) (x j) * c j) =
            z * ((d i * (z + 3 * x i)) * (d j * (z + 3 * x j))) +
              8 * (d i * d j * ((x i) ^ 2 * (x j) ^ 2 / (x i + x j))) := by
        intro i j
        rw [K33_eq_congr_sum]
        simp only [d]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      congr 1
      rw [sq, Finset.sum_mul]
    have h2 : ∑ i : Fin r, ∑ j : Fin r, d i * d j * ((x i) ^ 2 * (x j) ^ 2 / (x i + x j)) =
        ∑ i ∈ posIdx, ∑ j ∈ posIdx, d i * d j * ((x i) ^ 2 * (x j) ^ 2 / (x i + x j)) := by
      rw [← Finset.sum_subset (Finset.subset_univ posIdx)]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_subset (Finset.subset_univ posIdx)]
        intro j _ hj
        have hxj0 : x j = 0 := le_antisymm (not_lt.mp (by simpa [posIdx] using hj)) (hx j).1
        simp [hxj0]
      · intro i _ hi
        have hxi0 : x i = 0 := le_antisymm (not_lt.mp (by simpa [posIdx] using hi)) (hx i).1
        simp [hxi0]
    have h3 : ∑ i ∈ posIdx, ∑ j ∈ posIdx, d i * d j * ((x i) ^ 2 * (x j) ^ 2 / (x i + x j)) =
        ∫ u in Set.Ioi (0 : ℝ), (∑ i ∈ posIdx, d i * (x i) ^ 2 * Real.exp (-(x i) * u)) ^ 2 := by
      have hfun : (fun u : ℝ => (∑ i ∈ posIdx, d i * (x i) ^ 2 * Real.exp (-(x i) * u)) ^ 2) =
          fun u => ∑ i ∈ posIdx, ∑ j ∈ posIdx,
            d i * (x i) ^ 2 * (d j * (x j) ^ 2) * Real.exp (-(x i + x j) * u) := by
        ext u
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hexp : Real.exp (-(x i) * u) * Real.exp (-(x j) * u) = Real.exp (-(x i + x j) * u) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          d i * x i ^ 2 * Real.exp (-(x i) * u) * (d j * x j ^ 2 * Real.exp (-(x j) * u))
            = d i * x i ^ 2 * (d j * x j ^ 2) *
                (Real.exp (-(x i) * u) * Real.exp (-(x j) * u)) := by ring
          _ = d i * x i ^ 2 * (d j * x j ^ 2) * Real.exp (-(x i + x j) * u) := by rw [hexp]
      rw [hfun, MeasureTheory.integral_finsetSum _ fun i hi =>
        MeasureTheory.integrable_finsetSum _ fun j hj => (hpos_int i hi j hj).1]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [MeasureTheory.integral_finsetSum _ fun j hj => (hpos_int i hi j hj).1]
      refine Finset.sum_congr rfl fun j hj => (hpos_int i hi j hj).2.symm
    rw [h1, h2, h3]
  rw [hquad]
  have ht1 : 0 ≤ z * (∑ i : Fin r, d i * (z + 3 * x i)) ^ 2 :=
    mul_nonneg hz.le (sq_nonneg _)
  have ht2 : 0 ≤ 8 * ∫ u in Set.Ioi (0 : ℝ),
      (∑ i ∈ posIdx, d i * (x i) ^ 2 * Real.exp (-(x i) * u)) ^ 2 :=
    mul_nonneg (by norm_num) (MeasureTheory.integral_nonneg fun u => sq_nonneg _)
  have hge : 0 ≤ z * (∑ i : Fin r, d i * (z + 3 * x i)) ^ 2 +
      8 * ∫ u in Set.Ioi (0 : ℝ),
        (∑ i ∈ posIdx, d i * (x i) ^ 2 * Real.exp (-(x i) * u)) ^ 2 := add_nonneg ht1 ht2
  rcases lt_or_eq_of_le hge with hlt | heq
  · exact hlt
  · exfalso
    have h1_zero : z * (∑ i : Fin r, d i * (z + 3 * x i)) ^ 2 = 0 := by linarith
    have h2_zero : ∫ u in Set.Ioi (0 : ℝ),
        (∑ i ∈ posIdx, d i * (x i) ^ 2 * Real.exp (-(x i) * u)) ^ 2 = 0 := by linarith
    -- Continuity + nonnegativity + zero integral on `Ioi 0` implies integrand vanishes everywhere on `Ioi 0`
    have hint_all : MeasureTheory.IntegrableOn
        (fun u : ℝ => (∑ i ∈ posIdx, d i * (x i) ^ 2 * Real.exp (-(x i) * u)) ^ 2)
        (Set.Ioi 0) MeasureTheory.volume := by
      have hfun : (fun u : ℝ => (∑ i ∈ posIdx, d i * (x i) ^ 2 * Real.exp (-(x i) * u)) ^ 2) =
          fun u => ∑ i ∈ posIdx, ∑ j ∈ posIdx,
            d i * (x i) ^ 2 * (d j * (x j) ^ 2) * Real.exp (-(x i + x j) * u) := by
        ext u
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hexp : Real.exp (-(x i) * u) * Real.exp (-(x j) * u) = Real.exp (-(x i + x j) * u) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          d i * x i ^ 2 * Real.exp (-(x i) * u) * (d j * x j ^ 2 * Real.exp (-(x j) * u))
            = d i * x i ^ 2 * (d j * x j ^ 2) *
                (Real.exp (-(x i) * u) * Real.exp (-(x j) * u)) := by ring
          _ = d i * x i ^ 2 * (d j * x j ^ 2) * Real.exp (-(x i + x j) * u) := by rw [hexp]
      rw [hfun]
      exact MeasureTheory.integrable_finsetSum _ fun i hi =>
        MeasureTheory.integrable_finsetSum _ fun j hj => (hpos_int i hi j hj).1
    have hcont : ContinuousOn
        (fun u : ℝ => (∑ i ∈ posIdx, d i * (x i) ^ 2 * Real.exp (-(x i) * u)) ^ 2)
        (Set.Ioi 0) := by
      refine (continuous_finsetSum posIdx fun i _ => ?_).continuousOn.pow 2
      exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hae : (fun u : ℝ => (∑ i ∈ posIdx, d i * (x i) ^ 2 * Real.exp (-(x i) * u)) ^ 2) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun u => sq_nonneg _) hint_all).mp h2_zero
    have hzero_on : ∀ u > 0, ∑ i ∈ posIdx, d i * (x i) ^ 2 * Real.exp (-(x i) * u) = 0 := by
      intro u hu
      have hsq0 : (∑ i ∈ posIdx, d i * (x i) ^ 2 * Real.exp (-(x i) * u)) ^ 2 = 0 := by
        have h0 : Set.EqOn
            (fun u : ℝ => (∑ i ∈ posIdx, d i * (x i) ^ 2 * Real.exp (-(x i) * u)) ^ 2)
            (fun _ => 0) (Set.Ioi 0) :=
          MeasureTheory.Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hcont continuousOn_const
        exact h0 hu
      exact sq_eq_zero_iff.mp hsq0
    -- Extend to full `Fin r` with `w i = if i ∈ posIdx then d i * x i ^ 2 else 0`
    let w : Fin r → ℝ := fun i => if i ∈ posIdx then d i * (x i) ^ 2 else 0
    have hw_sum : ∀ u > 0, ∑ i : Fin r, w i * Real.exp (-(x i) * u) = 0 := by
      intro u hu
      have hEq : ∑ i : Fin r, w i * Real.exp (-(x i) * u) =
          ∑ i ∈ posIdx, d i * (x i) ^ 2 * Real.exp (-(x i) * u) := by
        rw [← Finset.sum_subset (Finset.subset_univ posIdx)]
        · refine Finset.sum_congr rfl fun i hi => by simp [w, hi]
        · intro i _ hi; simp [w, hi]
      rw [hEq, hzero_on u hu]
    have hw0 := exp_decay_linear_independent hinj hw_sum
    have hd_pos : ∀ i : Fin r, 0 < x i → d i = 0 := by
      intro i hi
      have hmem : i ∈ posIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hwi := hw0 i
      simp only [w, hmem, ↓reduceIte] at hwi
      exact (mul_eq_zero.mp hwi).resolve_right (pow_ne_zero 2 hi.ne')
    -- Now use `h1_zero` to kill the (at most one) zero node!
    have hsum_d : ∑ i : Fin r, d i * (z + 3 * x i) = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp h1_zero).resolve_left hz.ne')
    have hd_all : ∀ i : Fin r, d i = 0 := by
      intro i
      rcases lt_or_eq_of_le (hx i).1 with hpos | hzero_xi
      · exact hd_pos i hpos
      · -- `x i = 0`, and by injectivity every other `j ≠ i` has `x j > 0`, so `d j = 0`!
        have hother : ∀ j ∈ Finset.univ.erase i, d j * (z + 3 * x j) = 0 := by
          intro j hj
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          have hxj_pos : 0 < x j := lt_of_le_of_ne (hx j).1
            (fun h => hne (hinj (h.symm.trans hzero_xi)))
          rw [hd_pos j hxj_pos, zero_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          Finset.sum_eq_zero hother, add_zero, ← hzero_xi] at hsum_d
        have hnz : z + 3 * 0 ≠ 0 := by linarith
        exact (mul_eq_zero.mp hsum_d).resolve_right hnz
    apply hc
    funext i
    have hdi := hd_all i
    have hfrac : (z - x i) / (z + x i) ≠ 0 :=
      div_ne_zero (by linarith [(hx i).2]) (by linarith [(hx i).1])
    exact (mul_eq_zero.mp hdi).resolve_right hfrac

end
end RefinedBMV
