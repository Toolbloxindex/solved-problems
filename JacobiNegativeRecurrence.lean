module

public import JacobiNegativeInterlacing

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace JacobiNegativeGap

open Polynomial JacobiProjective

private theorem X_mul_derivative_pow (i : ℕ) :
    (X : ℝ[X]) * (X^i : ℝ[X]).derivative = C (i : ℝ) * X^i := by
  cases i with
  | zero => simp
  | succ i =>
    rw [derivative_pow_succ, derivative_X, mul_one, pow_succ, Nat.cast_succ]
    ring

private theorem one_sub_X_mul_derivative_pow (j : ℕ) :
    (1-X : ℝ[X]) * ((1-X)^j : ℝ[X]).derivative = -(C (j : ℝ) * (1-X)^j) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [derivative_pow_succ, show ((1-X : ℝ[X])).derivative = -1 by simp,
      pow_succ, Nat.cast_succ]
    ring

private theorem projective_step_monomial (a b c : ℝ) (i : ℕ) :
    step a b (monomial i c) = monomial i ((a+i)*c) + monomial (i+1) ((b+i)*c) := by
  simp only [step, ← C_mul_X_pow_eq_monomial, derivative_mul, derivative_C, zero_mul, zero_add]
  calc
    _ = C c*(1+X)*(X*(X^i : ℝ[X]).derivative) + (C a+C b*X)*(C c*X^i) := by ring
    _ = _ := by
      rw [X_mul_derivative_pow, pow_succ]
      simp only [map_mul, map_add]
      ring

private theorem ordinary_step_basis (a b c : ℝ) (i j : ℕ) :
    ordinaryStep a b (C c*X^i*(1-X)^j) = C c*X^i*(1-X)^j*(C (a+i)+C (b-i-j)*X) := by
  simp only [ordinaryStep, derivative_mul, derivative_C, zero_mul, zero_add]
  calc
    _ = C c*(1-X)^j*(1-X)*(X*(X^i : ℝ[X]).derivative) +
          C c*X^i*X*((1-X)*((1-X)^j : ℝ[X]).derivative) +
            (C a+C b*X)*(C c*X^i*(1-X)^j) := by ring
    _ = _ := by
      rw [X_mul_derivative_pow, one_sub_X_mul_derivative_pow]
      simp only [map_add, map_sub]
      ring

private theorem ordinary_step_monomial (a b c : ℝ) (i : ℕ) :
    ordinaryStep a b (monomial i c) = monomial i ((a+i)*c) + monomial (i+1) ((b-i)*c) := by
  have h := ordinary_step_basis a b c i 0
  simp only [pow_zero, mul_one, Nat.cast_zero, sub_zero] at h
  simp only [← C_mul_X_pow_eq_monomial]
  rw [h, pow_succ]
  simp only [map_mul, map_add, map_sub]
  ring

private theorem inverse_add (d : ℕ) (p q : ℝ[X]) :
    inverse d (p+q) = inverse d p + inverse d q := by
  simp [inverse, homogenize_add]

private theorem inverse_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (d : ℕ) :
    inverse d (∑ i ∈ s, p i) = ∑ i ∈ s, inverse d (p i) := by
  simp only [inverse, homogenize_finsetSum, map_sum]

private theorem projective_step_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (a b : ℝ) :
    step a b (∑ i ∈ s, p i) = ∑ i ∈ s, step a b (p i) := by
  simp only [step, derivative_sum, Finset.mul_sum, Finset.sum_add_distrib]

private theorem ordinary_step_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (a b : ℝ) :
    ordinaryStep a b (∑ i ∈ s, p i) = ∑ i ∈ s, ordinaryStep a b (p i) := by
  simp only [ordinaryStep, derivative_sum, Finset.mul_sum, Finset.sum_add_distrib]

private theorem sum_supported_monomials (p : ℝ[X]) :
    (∑ i ∈ p.support, monomial i (p.coeff i)) = p := p.sum_monomial_eq

private theorem inverse_step_monomial (a b c : ℝ) {i d : ℕ} (hi : i ≤ d) :
    inverse (d+1) (step a b (monomial i c)) =
      ordinaryStep a (b+d-a) (inverse d (monomial i c)) := by
  rw [projective_step_monomial, inverse_add, inverse_monomial (by omega : i ≤ d+1),
    inverse_monomial (by omega : i+1 ≤ d+1), inverse_monomial hi, ordinary_step_basis]
  rw [show d+1-i = (d-i)+1 by omega, show d+1-(i+1) = d-i by omega,
    pow_succ (1-X), pow_succ X]
  have hcast : ((d-i : ℕ) : ℝ) = (d : ℝ)-i := Nat.cast_sub hi
  rw [hcast]
  simp only [map_mul, map_add, map_sub]
  ring

/-- Homogeneous inverse substitution raises the degree bound by one and
changes the projective slope `b` to the ordinary slope `b + d - a`. -/
theorem inverse_step (a b : ℝ) {p : ℝ[X]} {d : ℕ} (hd : p.natDegree ≤ d) :
    inverse (d+1) (step a b p) = ordinaryStep a (b+d-a) (inverse d p) := by
  classical
  calc
    _ = inverse (d+1) (step a b (∑ i ∈ p.support, monomial i (p.coeff i))) :=
      congrArg (fun q => inverse (d+1) (step a b q)) (sum_supported_monomials p).symm
    _ = ∑ i ∈ p.support, inverse (d+1) (step a b (monomial i (p.coeff i))) := by
      rw [projective_step_sum, inverse_sum]
    _ = ∑ i ∈ p.support, ordinaryStep a (b+d-a) (inverse d (monomial i (p.coeff i))) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact inverse_step_monomial a b _ ((le_natDegree_of_mem_supp i hi).trans hd)
    _ = _ := by rw [← ordinary_step_sum, ← inverse_sum, sum_supported_monomials]

private theorem projective_step_degree_bound (a b : ℝ) {p : ℝ[X]} {d : ℕ}
    (hd : p.natDegree ≤ d) : (step a b p).natDegree ≤ d+1 := by
  classical
  conv_lhs => rw [← sum_supported_monomials p, projective_step_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hid := (le_natDegree_of_mem_supp i hi).trans hd
  rw [projective_step_monomial]
  exact natDegree_add_le_of_degree_le ((natDegree_monomial_le _).trans (by omega))
    ((natDegree_monomial_le _).trans (by omega))

/-- The ordinary-coordinate recurrence for the reduced literal numerator. -/
theorem source_reduced_succ (u : ℝ) (m : ℕ) :
    inverse (2*(m+1)+1) (projective u (m+1)) =
      ordinaryStep 1 (3*((m+1 : ℕ) : ℝ)+1)
        (ordinaryStep (1+u) (3*((m+1 : ℕ) : ℝ)-u) (inverse (2*m+1) (projective u m))) := by
  let d := 2*m+1
  let b : ℝ := (m : ℝ)+3
  let p := projective u m
  have hd : p.natDegree ≤ d := projective_degree_le u m
  have hmid := projective_step_degree_bound (1+u) b hd
  have h₁ : b+(d : ℝ)-(1+u) = 3*((m+1 : ℕ) : ℝ)-u := by
    dsimp [b,d]
    push_cast
    ring
  have h₂ : b+((d+1 : ℕ) : ℝ)-1 = 3*((m+1 : ℕ) : ℝ)+1 := by
    dsimp [b,d]
    push_cast
    ring
  rw [show 2*(m+1)+1 = (d+1)+1 by dsimp [d]; omega]
  change inverse ((d+1)+1) (step 1 b (step (1+u) b p)) = _
  rw [inverse_step 1 b hmid, inverse_step (1+u) b hd, h₂, h₁]

theorem source_reduced_one (u : ℝ) :
    inverse 1 (projective u 0) = C (1+u)+C (1-u)*X := by
  change inverse 1 (monomial 0 (1+u)+monomial 1 2) = _
  rw [inverse_add, inverse_monomial (by decide : 0 ≤ 1), inverse_monomial le_rfl]
  norm_num [map_add, map_sub]
  have htwo : C (2 : ℝ) = (2 : ℝ[X]) := map_natCast C 2
  rw [htwo]
  ring

private theorem ordinary_step_degree_bound (a b : ℝ) (p : ℝ[X]) :
    (ordinaryStep a b p).natDegree ≤ p.natDegree+1 := by
  classical
  conv_lhs => rw [← sum_supported_monomials p, ordinary_step_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hid := le_natDegree_of_mem_supp i hi
  rw [ordinary_step_monomial]
  exact natDegree_add_le_of_degree_le ((natDegree_monomial_le _).trans (by omega))
    ((natDegree_monomial_le _).trans (by omega))

private theorem ordinary_step_top_coefficient (a b : ℝ) {p : ℝ[X]} (hp : p ≠ 0) :
    (ordinaryStep a b p).coeff (p.natDegree+1) = (b-p.natDegree)*p.leadingCoeff := by
  classical
  let n := p.natDegree
  have hn : n ∈ p.support := natDegree_mem_support_of_ne_zero hp
  have hp' : p = ∑ i ∈ p.support, monomial i (p.coeff i) := (sum_supported_monomials p).symm
  calc
    _ = (ordinaryStep a b (∑ i ∈ p.support, monomial i (p.coeff i))).coeff (n+1) :=
      congrArg (fun q => (ordinaryStep a b q).coeff (n+1)) hp'
    _ = ∑ i ∈ p.support, (ordinaryStep a b (monomial i (p.coeff i))).coeff (n+1) := by
      rw [ordinary_step_sum, finsetSum_coeff]
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem n hn]
      · rw [ordinary_step_monomial, coeff_add, coeff_monomial_apply, coeff_monomial_apply]
        rw [ite_eq_right (show n ≠ n+1 by omega), ite_eq_left rfl, zero_add]
        simp only [n, coeff_natDegree]
      · intro i hi hin
        have hil := le_natDegree_of_mem_supp i hi
        have h₁ : i ≠ n+1 := by dsimp [n]; omega
        have h₂ : i+1 ≠ n+1 := by omega
        rw [ordinary_step_monomial, coeff_add, coeff_monomial_apply, coeff_monomial_apply]
        rw [ite_eq_right h₁, ite_eq_right h₂, add_zero]

/-- Away from leading-term cancellation, the ordinary operator raises
degree by one and multiplies the leading coefficient by `b - degree p`. -/
theorem ordinaryStep_degree_and_lead (a b : ℝ) {p : ℝ[X]} (hp : p ≠ 0)
    (hb : b ≠ p.natDegree) :
    (ordinaryStep a b p).natDegree = p.natDegree+1 ∧
      (ordinaryStep a b p).leadingCoeff = (b-p.natDegree)*p.leadingCoeff := by
  have ht := ordinary_step_top_coefficient a b hp
  have hne : (ordinaryStep a b p).coeff (p.natDegree+1) ≠ 0 := by
    rw [ht]
    exact mul_ne_zero (sub_ne_zero.mpr hb) (leadingCoeff_ne_zero.mpr hp)
  have hdeg := le_antisymm (ordinary_step_degree_bound a b p) (le_natDegree_of_ne_zero hne)
  exact ⟨hdeg, by rw [leadingCoeff, hdeg, ht]⟩

theorem ordinaryStep_eval_one (a b : ℝ) (p : ℝ[X]) :
    (ordinaryStep a b p).eval 1 = (a+b)*p.eval 1 := by
  simp [ordinaryStep]

theorem source_reduced_eval_one_pos (u : ℝ) (m : ℕ) :
    0 < (inverse (2*m+1) (projective u m)).eval 1 := by
  induction m with
  | zero => rw [source_reduced_one]; simp
  | succ m ih =>
    rw [source_reduced_succ, ordinaryStep_eval_one, ordinaryStep_eval_one]
    have h : 1+u+(3*((m+1 : ℕ) : ℝ)-u) = 3*((m+1 : ℕ) : ℝ)+1 := by ring
    rw [h]
    positivity

/-- On the entire parameter flank `u = -1 - e`, both steps increase degree
and preserve the sign of the leading coefficient. -/
theorem negative_source_degree_and_lead (e : ℝ) (he : 0 < e) (m : ℕ) :
    let p := inverse (2*m+1) (projective (-1-e) m)
    p.natDegree = 2*m+1 ∧ 0 < p.leadingCoeff := by
  induction m with
  | zero =>
    dsimp only
    rw [show 2*0+1 = 1 by decide, source_reduced_one]
    let p : ℝ[X] := C (1+(-1-e)) + C (1-(-1-e))*X
    change p.natDegree = 1 ∧ 0 < p.leadingCoeff
    have ht : 0 < p.coeff 1 := by simp [p]; linarith
    have hbound : p.natDegree ≤ 1 := by
      apply natDegree_add_le_of_degree_le (by simp)
      simpa only [pow_one] using natDegree_C_mul_X_pow_le (1-(-1-e)) 1
    have hdeg := le_antisymm hbound (le_natDegree_of_ne_zero ht.ne')
    exact ⟨hdeg, by rw [leadingCoeff, hdeg]; exact ht⟩
  | succ m ih =>
    dsimp only at ih ⊢
    let p := inverse (2*m+1) (projective (-1-e) m)
    let M : ℝ := 3*((m+1 : ℕ) : ℝ)+1
    let q := ordinaryStep (-e) (M+e) p
    change p.natDegree = 2*m+1 ∧ 0 < p.leadingCoeff at ih
    have hp : p ≠ 0 := leadingCoeff_ne_zero.mp ih.2.ne'
    have hinner : (p.natDegree : ℝ) < M+e := by
      rw [ih.1]
      dsimp [M]
      push_cast
      linarith [show 0 ≤ (m : ℝ) by positivity]
    have hq := ordinaryStep_degree_and_lead (-e) (M+e) hp hinner.ne'
    have hqlead : 0 < q.leadingCoeff := by
      rw [show q.leadingCoeff = _ from hq.2]
      exact mul_pos (sub_pos.mpr hinner) ih.2
    have houter : (q.natDegree : ℝ) < M := by
      rw [show q.natDegree = _ from hq.1, ih.1]
      dsimp [M]
      push_cast
      linarith [show 0 ≤ (m : ℝ) by positivity]
    have hout := ordinaryStep_degree_and_lead 1 M (leadingCoeff_ne_zero.mp hqlead.ne') houter.ne'
    have hstep : inverse (2*(m+1)+1) (projective (-1-e) (m+1)) = ordinaryStep 1 M q := by
      rw [source_reduced_succ]
      change ordinaryStep 1 M (ordinaryStep (1+(-1-e)) (3*((m+1 : ℕ) : ℝ)-(-1-e)) p) = _
      rw [show 1+(-1-e) = -e by ring,
        show 3*((m+1 : ℕ) : ℝ)-(-1-e) = M+e by dsimp [M]; ring]
    rw [hstep]
    refine ⟨?_, ?_⟩
    · rw [hout.1, show q.natDegree = _ from hq.1, ih.1]
      omega
    · rw [hout.2]
      exact mul_pos (sub_pos.mpr houter) hqlead

end JacobiNegativeGap
