module

public import JacobiSourceSeries
public import JacobiNegativeGap
public import Mathlib.Tactic.Ring

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

open scoped PowerSeries
open Polynomial JacobiDiagonalControls JacobiProjective

namespace JacobiNegativeGap

private theorem denominator_coefficients (N : ℕ) :
    let A : ℝ⟦X⟧ := (1-PowerSeries.X)^N
    PowerSeries.coeff 0 A = 1 ∧
      PowerSeries.coeff 1 A = -(N : ℝ) ∧
      PowerSeries.coeff 2 A = (N : ℝ)*((N : ℝ)-1)/2 := by
  have hx (f : ℝ⟦X⟧) (j : ℕ) :
      PowerSeries.coeff j (PowerSeries.X*f) =
        if 1 ≤ j then PowerSeries.coeff (j-1) f else 0 := by
    simpa only [pow_one] using PowerSeries.coeff_X_pow_mul' f 1 j
  induction N with
  | zero => norm_num [PowerSeries.coeff_one]
  | succ N ih =>
    dsimp only at ih ⊢
    rw [pow_succ', sub_mul, one_mul]
    norm_num [map_sub, hx, ih.1, ih.2.1, ih.2.2, Nat.cast_succ]
    constructor <;> ring

/-- The first three coefficients of the reduced numerator at source rank `m+1`. -/
theorem source_reduced_coefficients (u : ℝ) (m : ℕ) :
    let p := inverse (2*m+1) (projective u m)
    let N : ℕ := 3*(m+1)+1
    let a := diagonal u (m+1) 1
    let b := diagonal u (m+1) 2
    let c := diagonal u (m+1) 3
    p.coeff 0 = a ∧ p.coeff 1 = b-(N : ℝ)*a ∧
      p.coeff 2 = c-(N : ℝ)*b+((N : ℝ)*((N : ℝ)-1)/2)*a := by
  let p := inverse (2*m+1) (projective u m)
  let N := 3*(m+1)+1
  let A : ℝ⟦X⟧ := (1-PowerSeries.X)^N
  let G := diagonalSeries u m
  have hA := denominator_coefficients N
  change PowerSeries.coeff 0 A = 1 ∧ PowerSeries.coeff 1 A = -(N : ℝ) ∧
    PowerSeries.coeff 2 A = (N : ℝ)*((N : ℝ)-1)/2 at hA
  have hG (j : ℕ) : PowerSeries.coeff j G = diagonal u (m+1) j := by
    simp [G, diagonalSeries]
  have hzero : PowerSeries.coeff 0 G = 0 := by rw [hG]; rfl
  have hconv (j : ℕ) : p.coeff j = PowerSeries.coeff (j+1) (A*G) := by
    calc
      _ = (sourceNumerator u m).coeff (j+1) := (coeff_X_mul p j).symm
      _ = _ := by rw [← Polynomial.coeff_coe, sourceNumerator_series]
  have hmul (j : ℕ) : PowerSeries.coeff j (A*G) =
      ∑ i ∈ Finset.range (j+1), PowerSeries.coeff i A * PowerSeries.coeff (j-i) G :=
    (PowerSeries.coeff_mul j A G).trans
      (Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
        (fun v => PowerSeries.coeff v.1 A * PowerSeries.coeff v.2 G) j)
  refine ⟨?_, ?_, ?_⟩
  · rw [hconv 0, hmul]
    norm_num [Finset.sum_range_succ, hA.1, hzero, hG 1]
  · rw [hconv 1, hmul]
    norm_num [Finset.sum_range_succ, hA.1, hA.2.1, hzero, hG 1, hG 2, N]
    ring
  · rw [hconv 2, hmul]
    norm_num [Finset.sum_range_succ, hA.1, hA.2.1, hA.2.2, hzero, hG 1, hG 2, hG 3, N]
    ring

private theorem factor_product_coefficients {ι : Type*} (I : Finset ι) (s : ι → ℝ)
    (hs : ∀ i ∈ I, 0 ≤ s i) :
    let P : ℝ[X] := ∏ i ∈ I, (1+C (s i)*X)
    let S := ∑ i ∈ I, s i
    P.coeff 0 = 1 ∧ P.coeff 1 = S ∧ P.coeff 2 ≤ S^2 := by
  classical
  induction I using Finset.induction_on with
  | empty => norm_num [coeff_one]
  | insert a I ha ih =>
    let P : ℝ[X] := ∏ i ∈ I, (1+C (s i)*X)
    let S := ∑ i ∈ I, s i
    have hsa := hs a (Finset.mem_insert_self a I)
    have hsi (i : ι) (hi : i ∈ I) := hs i (Finset.mem_insert_of_mem hi)
    have hS : 0 ≤ S := Finset.sum_nonneg hsi
    obtain ⟨h0, h1, h2⟩ := ih hsi
    change P.coeff 0 = 1 at h0
    change P.coeff 1 = S at h1
    change P.coeff 2 ≤ S^2 at h2
    dsimp only
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    change ((1+C (s a)*X)*P).coeff 0 = 1 ∧
      ((1+C (s a)*X)*P).coeff 1 = s a+S ∧ ((1+C (s a)*X)*P).coeff 2 ≤ (s a+S)^2
    rw [show (1+C (s a)*X)*P = P+C (s a)*(X*P) by ring]
    refine ⟨?_, ?_, ?_⟩
    · simp [h0]
    · simpa [coeff_C_mul, coeff_X_mul, h0, h1] using add_comm S (s a)
    · simp only [coeff_add, coeff_C_mul, coeff_X_mul P 1, h1]
      nlinarith [mul_nonneg hsa hS, sq_nonneg (s a)]

/-- The literal source numerator supplies all three numerical hypotheses for
the odd-to-even gap, provided with its negative-root factors and one other factor. -/
theorem literal_odd_factored_bounds {ι : Type*} (I : Finset ι) (s : ι → ℝ)
    (m : ℕ) (e a L : ℝ) (hm : 3 ≤ m+1) (ho : Odd (m+1))
    (he : 0 < e) (he' : e ≤ 21/100) (hs : ∀ i ∈ I, 0 ≤ s i)
    (hf : inverse (2*m+1) (projective (-1-e) m) =
      C a * (1-C L*X) * ∏ i ∈ I, (1+C (s i)*X)) :
    let g := diagonal (-1-e) (m+1) 2 / e^(m+1)
    let M : ℝ := 3*((m+1 : ℕ) : ℝ)+1
    let S := ∑ i ∈ I, s i
    a < 0 ∧ 0 < g ∧ L-S = g+M ∧ S/g ≤ 1/5 ∧ M/g < 1/30 := by
  let p := inverse (2*m+1) (projective (-1-e) m)
  let r := m+1
  let E := e^r
  let b := diagonal (-1-e) r 2
  let c := diagonal (-1-e) r 3
  let g := b/E
  let M : ℝ := 3*(r : ℝ)+1
  let S := ∑ i ∈ I, s i
  let P : ℝ[X] := ∏ i ∈ I, (1+C (s i)*X)
  have hE : 0 < E := pow_pos he _
  have hM : 1 ≤ M := by
    have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    dsimp [M]
    linarith
  have hS : 0 ≤ S := Finset.sum_nonneg hs
  obtain ⟨hg, hMg, hcg⟩ := literal_column_bounds e r he he' hm
  change 0 < g at hg
  change M/g < 1/30 at hMg
  change c/E/g^2 < 1/5 at hcg
  obtain ⟨h0, h1, h2⟩ := source_reduced_coefficients (-1-e) m
  have hdiag : diagonal (-1-e) r 1 = -E := by
    rw [literal_column_one]
    exact ho.neg_pow e
  simp only [show (m+1) = r from rfl, hdiag, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat] at h0 h1 h2
  change p.coeff 0 = -E at h0
  change p.coeff 1 = b-M*(-E) at h1
  change p.coeff 2 = c-M*b+(M*(M-1)/2)*(-E) at h2
  obtain ⟨hP0, hP1, hP2⟩ := factor_product_coefficients I s hs
  change P.coeff 0 = 1 at hP0
  change P.coeff 1 = S at hP1
  change P.coeff 2 ≤ S^2 at hP2
  have hp : p = C a * (P-C L*(X*P)) := by
    calc
      _ = C a*(1-C L*X)*P := hf
      _ = _ := by ring
  have ha : a = -E := by
    have hh := congrArg (fun f : ℝ[X] => f.coeff 0) hp
    simpa [coeff_C_mul, coeff_X_mul_zero, hP0, h0] using hh.symm
  have hp1 : p.coeff 1 = -E*(S-L) := by
    rw [hp, ha]
    norm_num [coeff_C_mul, coeff_sub, coeff_X_mul, hP0, hP1]
  have hp2 : p.coeff 2 = -E*(P.coeff 2-L*S) := by
    rw [hp, ha]
    norm_num [coeff_C_mul, coeff_sub, coeff_X_mul, hP1]
  have hgE : E*g = b := by dsimp [g]; field_simp [hE.ne']
  have hL : L-S = g+M := by
    apply mul_left_cancel₀ hE.ne'
    rw [mul_add, hgE]
    linear_combination h1 - hp1
  have hb : 0 ≤ b := hgE ▸ mul_nonneg hE.le hg.le
  have hbudget : g*S ≤ L*S-P.coeff 2 := by
    have hj : L*S-S^2 = (g+M)*S := by linear_combination S*hL
    have hmS := mul_nonneg (by linarith : 0 ≤ M) hS
    linarith
  have hCS : E*(L*S-P.coeff 2) ≤ c := by
    have hm1 : 0 ≤ M := by linarith
    have hm2 : 0 ≤ M-1 := by linarith
    have hd := mul_nonneg hm1 hb
    have hq : 0 ≤ (M*(M-1)/2)*E := by positivity
    linarith
  have hdiv : g*S ≤ c/E := (le_div_iff₀ hE).2 (by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hbudget hE.le).trans hCS)
  have hrat : S/g ≤ c/E/g^2 := by
    have hmul := (div_le_div_iff_of_pos_right (pow_pos hg 2)).2 hdiv
    have hid : g*S/g^2 = S/g := by field_simp [hg.ne']
    rwa [hid] at hmul
  exact ⟨ha.symm ▸ neg_lt_zero.mpr hE, hg, hL, (hrat.trans_lt hcg).le, hMg⟩

/-- The inner operator on the literal reduced numerator is negative at the test
point, which is to the right of each of the indexed negative roots. -/
theorem literal_odd_inner_sign {ι : Type*} (I : Finset ι) (s : ι → ℝ)
    (m : ℕ) (e a L : ℝ) (hm : 3 ≤ m+1) (ho : Odd (m+1))
    (he : 0 < e) (he' : e ≤ 21/100) (hs : ∀ i ∈ I, 0 ≤ s i)
    (hf : inverse (2*m+1) (projective (-1-e) m) =
      C a * (1-C L*X) * ∏ i ∈ I, (1+C (s i)*X)) :
    let p := inverse (2*m+1) (projective (-1-e) m)
    let g := diagonal (-1-e) (m+1) 2 / e^(m+1)
    let M : ℝ := 3*((m+1 : ℕ) : ℝ)+1
    let t := 3*e/g
    (∀ i ∈ I, t*s i < 1) ∧
      (X*(1-X)*p.derivative+(C (-e)+C (M+e)*X)*p).eval (-t) < 0 := by
  obtain ⟨ha, hg, hL, hS, hMg⟩ := literal_odd_factored_bounds I s m e a L hm ho he he' hs hf
  exact source_factored_sign I s _ a e _ L _ ha he hg (by linarith) (by positivity) hMg hs hS hL hf

end JacobiNegativeGap
