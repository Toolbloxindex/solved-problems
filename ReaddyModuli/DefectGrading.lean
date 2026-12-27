module

public import ReaddyModuli.ImplicitCurve
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic

@[expose] public section

namespace ReaddyModuli

open Finset PowerSeries MvPolynomial

/-! ## Section 1: Stirling-Type Prefactor Polynomials `p_b(t)` (Lemma 2) -/

/-- Auxiliary discrete antiderivative recursion on `ℚ[t]` for degree `< n`. -/
noncomputable def discreteAntiderivAux : ℕ → Polynomial ℚ → Polynomial ℚ
  | 0, _ => 0
  | n + 1, q =>
    let c := q.coeff n / ((n + 1 : ℕ) : ℚ)
    let term := Polynomial.monomial (n + 1) c
    term + discreteAntiderivAux n (q - (term.comp (Polynomial.X + 1) - term))

private theorem coeff_X_add_one_pow_sub_top (n : ℕ) (c : ℚ) :
    ((Polynomial.monomial (n + 1) c).comp (Polynomial.X + 1) - Polynomial.monomial (n + 1) c).coeff n =
      c * ((n + 1 : ℕ) : ℚ) ∧
    ∀ k > n,
      ((Polynomial.monomial (n + 1) c).comp (Polynomial.X + 1) - Polynomial.monomial (n + 1) c).coeff k = 0 := by
  have hcomp : (Polynomial.monomial (n + 1) c).comp (Polynomial.X + 1) =
      Polynomial.C c * (Polynomial.X + 1) ^ (n + 1) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
  have hpow : (Polynomial.X + 1 : Polynomial ℚ) ^ (n + 1) =
      ∑ r ∈ range (n + 2), Polynomial.C ((Nat.choose (n + 1) r : ℚ)) * Polynomial.X ^ r := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [one_pow, mul_one, Polynomial.C_eq_natCast]
    ring
  rw [hcomp, hpow, Finset.mul_sum]
  constructor
  · rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
      ite_eq_right (by omega)]
    rw [sub_zero, Finset.sum_eq_single n]
    · rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      rw [Nat.choose_succ_self_right]
    · intro r _ hne
      rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_right hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · intro k hk
    rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    by_cases hk1 : k = n + 1
    · subst hk1
      rw [ite_eq_left rfl, Finset.sum_eq_single (n + 1)]
      · rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl,
          Nat.choose_self, Nat.cast_one, mul_one, sub_self]
      · intro r _ hne
        rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_right hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right (Ne.symm hk1), sub_zero]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

private theorem discreteAntiderivAux_spec :
    ∀ (n : ℕ) (q : Polynomial ℚ), (∀ k ≥ n, q.coeff k = 0) →
      (discreteAntiderivAux n q).comp (Polynomial.X + 1) - discreteAntiderivAux n q = q ∧
      (∀ k > n, (discreteAntiderivAux n q).coeff k = 0) ∧
      (n ≥ 1 → (discreteAntiderivAux n q).coeff n = q.coeff (n - 1) / (n : ℚ))
  | 0, q, hq => by
    have hq0 : q = 0 := by
      apply poly_ext; intro k; exact hq k (Nat.zero_le k)
    subst hq0
    simp [discreteAntiderivAux]
  | n + 1, q, hq => by
    set c := q.coeff n / ((n + 1 : ℕ) : ℚ)
    set term := Polynomial.monomial (n + 1) c
    set q' := q - (term.comp (Polynomial.X + 1) - term)
    have htop := coeff_X_add_one_pow_sub_top n c
    have hq' : ∀ k ≥ n, q'.coeff k = 0 := by
      intro k hk
      rw [Polynomial.coeff_sub]
      by_cases hkn : k = n
      · subst hkn
        rw [htop.1]
        have hn : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        dsimp only [c]
        rw [div_mul_cancel₀ _ hn, sub_self]
      · have hgt : k > n := by omega
        rw [hq k (by omega), htop.2 k hgt, sub_self]
    obtain ⟨ih_diff, ih_deg, _⟩ := discreteAntiderivAux_spec n q' hq'
    refine ⟨?_, ?_, ?_⟩
    · simp only [discreteAntiderivAux, Polynomial.add_comp]
      change (term.comp (Polynomial.X + 1) + (discreteAntiderivAux n q').comp (Polynomial.X + 1)) -
          (term + discreteAntiderivAux n q') = q
      have hsub : (term.comp (Polynomial.X + 1) + (discreteAntiderivAux n q').comp (Polynomial.X + 1)) -
          (term + discreteAntiderivAux n q') =
          (term.comp (Polynomial.X + 1) - term) +
            ((discreteAntiderivAux n q').comp (Polynomial.X + 1) - discreteAntiderivAux n q') := by
        ring
      rw [hsub, ih_diff]
      dsimp only [q']
      ring
    · intro k hk
      simp only [discreteAntiderivAux, Polynomial.coeff_add]
      change term.coeff k + (discreteAntiderivAux n q').coeff k = 0
      rw [Polynomial.coeff_monomial_apply, ite_eq_right (by omega), ih_deg k (by omega), add_zero]
    · intro _
      simp only [discreteAntiderivAux, Polynomial.coeff_add, Nat.add_sub_cancel]
      change term.coeff (n + 1) + (discreteAntiderivAux n q').coeff (n + 1) = c
      rw [Polynomial.coeff_monomial_apply, ite_eq_left rfl, ih_deg (n + 1) (Nat.lt_succ_self n), add_zero]

/-- Discrete antiderivative of `q ∈ ℚ[t]` vanishing at `t = 2`:
    `(discreteAntideriv q)(t + 1) - (discreteAntideriv q)(t) = q(t)` and `(discreteAntideriv q)(2) = 0`. -/
noncomputable def discreteAntideriv (q : Polynomial ℚ) : Polynomial ℚ :=
  let F := discreteAntiderivAux (q.natDegree + 1) q
  F - Polynomial.C (F.eval 2)

theorem discreteAntideriv_diff (q : Polynomial ℚ) :
    (discreteAntideriv q).comp (Polynomial.X + 1) - discreteAntideriv q = q := by
  unfold discreteAntideriv
  have hspec := (discreteAntiderivAux_spec (q.natDegree + 1) q
    (fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))).1
  rw [Polynomial.sub_comp, Polynomial.C_comp]
  linear_combination hspec

theorem discreteAntideriv_eval_two (q : Polynomial ℚ) :
    (discreteAntideriv q).eval 2 = 0 := by
  simp [discreteAntideriv]

theorem discreteAntideriv_natDegree_and_lead {q : Polynomial ℚ} (hq : q ≠ 0) :
    (discreteAntideriv q).natDegree = q.natDegree + 1 ∧
    (discreteAntideriv q).leadingCoeff = q.leadingCoeff / ((q.natDegree + 1 : ℕ) : ℚ) := by
  have hspec := discreteAntiderivAux_spec (q.natDegree + 1) q
    (fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  set F := discreteAntiderivAux (q.natDegree + 1) q
  have htop : (discreteAntideriv q).coeff (q.natDegree + 1) =
      q.leadingCoeff / ((q.natDegree + 1 : ℕ) : ℚ) := by
    unfold discreteAntideriv
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right (Nat.succ_ne_zero _), sub_zero]
    have h1 := hspec.2.2 (by omega)
    rw [Nat.add_sub_cancel] at h1
    exact h1
  have hgt : ∀ k > q.natDegree + 1, (discreteAntideriv q).coeff k = 0 := by
    intro k hk
    unfold discreteAntideriv
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right (by omega), sub_zero]
    exact hspec.2.1 k hk
  have hnz : (discreteAntideriv q).coeff (q.natDegree + 1) ≠ 0 := by
    rw [htop]
    have hq_lead : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    have hden : ((q.natDegree + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact div_ne_zero hq_lead hden
  have hdeg : (discreteAntideriv q).natDegree = q.natDegree + 1 := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => hgt k hk)
    · exact Polynomial.le_natDegree_of_ne_zero hnz
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, htop]⟩

/-- Stirling-type prefactor polynomials `p_b(t) ∈ ℚ[t]` (Lemma 2 of the paper). -/
noncomputable def pPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | b + 1 => discreteAntideriv ((Polynomial.X - 1) * pPoly b)

@[simp]
theorem pPoly_zero : pPoly 0 = 1 := rfl

theorem pPoly_diff (b : ℕ) :
    (pPoly (b + 1)).comp (Polynomial.X + 1) - pPoly (b + 1) = (Polynomial.X - 1) * pPoly b :=
  discreteAntideriv_diff _

theorem pPoly_eval_two (b : ℕ) : (pPoly (b + 1)).eval 2 = 0 :=
  discreteAntideriv_eval_two _

theorem pPoly_eval_one (b : ℕ) : (pPoly (b + 1)).eval 1 = 0 := by
  have h := congrArg (Polynomial.eval (1 : ℚ)) (pPoly_diff b)
  simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_mul, sub_self, zero_mul] at h
  have h2 : (1 : ℚ) + 1 = 2 := by norm_num
  rw [h2, pPoly_eval_two b, zero_sub, neg_eq_zero] at h
  exact h

theorem pPoly_natDegree_and_lead (b : ℕ) :
    (pPoly b).natDegree = 2 * b ∧
    (pPoly b).leadingCoeff = 1 / ((2 : ℚ) ^ b * (b.factorial : ℚ)) := by
  induction b with
  | zero =>
    simp [pPoly]
  | succ b ih =>
    have hp_nz : pPoly b ≠ 0 := by
      intro h0
      have hl := ih.2
      rw [h0, Polynomial.leadingCoeff_zero] at hl
      have hpos : (0 : ℚ) < 1 / ((2 : ℚ) ^ b * (b.factorial : ℚ)) := by positivity
      linarith
    have hx1_nz : (Polynomial.X - 1 : Polynomial ℚ) ≠ 0 := by
      intro h0
      have := congrArg (fun P => P.coeff 1) h0
      simp [Polynomial.coeff_one] at this
    have hmul_nz : (Polynomial.X - 1) * pPoly b ≠ 0 := mul_ne_zero hx1_nz hp_nz
    have hmul_deg : ((Polynomial.X - 1) * pPoly b).natDegree = 2 * b + 1 := by
      rw [Polynomial.natDegree_mul hx1_nz hp_nz,
        show (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C 1 by simp,
        Polynomial.natDegree_X_sub_C, ih.1]
      omega
    have hmul_lead : ((Polynomial.X - 1) * pPoly b).leadingCoeff =
        1 / ((2 : ℚ) ^ b * (b.factorial : ℚ)) := by
      rw [Polynomial.leadingCoeff_mul,
        show (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C 1 by simp,
        Polynomial.leadingCoeff_X_sub_C, one_mul, ih.2]
    obtain ⟨hd, hl⟩ := discreteAntideriv_natDegree_and_lead hmul_nz
    rw [hmul_deg] at hd hl
    rw [hmul_lead] at hl
    refine ⟨by change (discreteAntideriv _).natDegree = _; omega, ?_⟩
    change (discreteAntideriv _).leadingCoeff = _
    rw [hl, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have h2 : (2 : ℚ) ^ b ≠ 0 := by positivity
    have hf : (b.factorial : ℚ) ≠ 0 := by positivity
    have hb : ((b : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Unscaled elementary-symmetric product `∏_{r=1}^{t-2} (1 - r u)`. -/
noncomputable def psiProd (t : ℕ) : Polynomial ℚ :=
  ∏ r ∈ Finset.Ico 1 (t - 1), (1 - Polynomial.C (r : ℚ) * Polynomial.X)

private theorem coeff_PhiPoly_eq_psiProd (t b : ℕ) (_ht : 1 ≤ t) :
    (PhiPoly t).coeff b = (psiProd t).coeff b / ((t : ℚ) ^ b) := by
  have hPhi : PhiPoly t = (psiProd t).comp (Polynomial.C ((t : ℚ)⁻¹) * Polynomial.X) := by
    unfold PhiPoly psiProd
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp, ← mul_assoc, ← map_mul, div_eq_mul_inv]
  rw [hPhi]
  have hcomp_coeff : ∀ P : Polynomial ℚ, ∀ c : ℚ, ∀ k : ℕ,
      (P.comp (Polynomial.C c * Polynomial.X)).coeff k = P.coeff k * c ^ k := by
    intro P c k
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp [Polynomial.add_comp, hp, hq, add_mul]
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · subst h; ring
      · simp
  rw [hcomp_coeff, inv_pow, div_eq_mul_inv]

private theorem coeff_psiProd_eq_pPoly (b : ℕ) :
    ∀ t : ℕ, 1 ≤ t → (psiProd t).coeff b = (-1 : ℚ) ^ b * (pPoly b).eval (t : ℚ) := by
  induction b with
  | zero =>
    intro t _
    unfold psiProd
    have h0 : ∀ s : Finset ℕ, (∏ r ∈ s, (1 - Polynomial.C (r : ℚ) * Polynomial.X)).coeff 0 = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Polynomial.mul_coeff_zero, ih, Polynomial.coeff_sub,
          AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
          sub_zero, one_mul]
    rw [h0]; simp [pPoly]
  | succ b ih =>
    intro t ht
    induction t with
    | zero => omega
    | succ t iht =>
      cases t with
      | zero =>
        -- t + 1 = 1
        simp [psiProd, pPoly_eval_one, Polynomial.coeff_one]
      | succ m =>
        cases m with
        | zero =>
          -- t + 1 = 2
          simp [psiProd, pPoly_eval_two, Polynomial.coeff_one]
        | succ k =>
          -- Step from `k + 2` to `k + 3`: `psiProd (k + 3) = psiProd (k + 2) * (1 - C (k + 1) * X)`
          have hstep : psiProd (k + 3) =
              psiProd (k + 2) * (1 - Polynomial.C ((k + 1 : ℕ) : ℚ) * Polynomial.X) := by
            unfold psiProd
            have hIco : Finset.Ico 1 (k + 3 - 1) = insert (k + 1) (Finset.Ico 1 (k + 2 - 1)) := by
              ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            have hnot : k + 1 ∉ Finset.Ico 1 (k + 2 - 1) := by simp
            rw [hIco, Finset.prod_insert hnot, mul_comm]
          rw [hstep, mul_sub, mul_one, Polynomial.coeff_sub, ← mul_assoc, mul_comm _ (Polynomial.C _),
            mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
          rw [iht (by omega), ih (k + 2) (by omega)]
          have hdiff := congrArg (Polynomial.eval ((k + 2 : ℕ) : ℚ)) (pPoly_diff b)
          simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_one, Polynomial.eval_mul] at hdiff
          have hcast1 : ((k + 2 : ℕ) : ℚ) + 1 = ((k + 3 : ℕ) : ℚ) := by push_cast; ring
          have hcast2 : ((k + 2 : ℕ) : ℚ) - 1 = ((k + 1 : ℕ) : ℚ) := by push_cast; ring
          rw [hcast1, hcast2] at hdiff
          change (-1 : ℚ) ^ (b + 1) * (pPoly (b + 1)).eval ((k + 2 : ℕ) : ℚ) -
              ((k + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ b * (pPoly b).eval ((k + 2 : ℕ) : ℚ)) =
            (-1 : ℚ) ^ (b + 1) * (pPoly (b + 1)).eval ((k + 3 : ℕ) : ℚ)
          rw [pow_succ]
          linear_combination ((-1 : ℚ) ^ b) * hdiff

/-- Lemma 2 identity: `[u^b] Φ_t(u) = (-1)^b p_b(t) / t^b` for every integer `t ≥ 1`. -/
theorem coeff_PhiPoly (t b : ℕ) (ht : 1 ≤ t) :
    (PhiPoly t).coeff b = (-1 : ℚ) ^ b * (pPoly b).eval (t : ℚ) / ((t : ℚ) ^ b) := by
  rw [coeff_PhiPoly_eq_psiProd t b ht, coeff_psiProd_eq_pPoly b t ht]

/-! ## Section 2: Defect Structure of `Ẽ_t(x, u)` (Lemma 3) -/

theorem coeff_ellPoly_zero_of_gt (m d : ℕ) (h : m < d) : (ellPoly m).coeff d = 0 := by
  unfold ellPoly
  split_ifs with hm
  · simp
  · rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_one,
      ite_eq_right (by omega), sub_zero]
    have hdeg : ((1 + Polynomial.X : Polynomial ℚ) ^ m).natDegree ≤ m := by
      calc
        ((1 + Polynomial.X : Polynomial ℚ) ^ m).natDegree
          ≤ m * (1 + Polynomial.X : Polynomial ℚ).natDegree := Polynomial.natDegree_pow_le
        _ ≤ m * 1 := by
          have h1 : (1 + Polynomial.X : Polynomial ℚ).natDegree = 1 := by
            rw [add_comm]; exact Polynomial.natDegree_X_add_C 1
          rw [h1]
        _ = m := mul_one m
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), smul_zero, smul_zero]

theorem ellPoly_two : ellPoly 2 = -(1 / 2 : ℚ) • Polynomial.X ^ 2 - Polynomial.X - 1 := by
  unfold ellPoly
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, pow_one, neg_smul, one_smul]
  apply poly_ext; intro n
  have hexp : (1 + Polynomial.X : Polynomial ℚ) ^ 2 = 1 + 2 * Polynomial.X + Polynomial.X ^ 2 := by ring
  rw [hexp]
  match n with
  | 0 => simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]; norm_num
  | 1 => simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  | 2 => simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  | k + 3 =>
    have h1 : (Polynomial.X ^ 2 : Polynomial ℚ).coeff (k + 3) = 0 := by
      rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)]
    have h2 : (Polynomial.X : Polynomial ℚ).coeff (k + 3) = 0 := by
      rw [Polynomial.coeff_X, ite_eq_right (by omega)]
    have h3 : (1 : Polynomial ℚ).coeff (k + 3) = 0 := by
      rw [Polynomial.coeff_one, ite_eq_right (by omega)]
    simp [h1, h2, h3]

theorem coeff_ellPoly_top (m : ℕ) (hm : 1 ≤ m) :
    (ellPoly m).coeff m = (-1 : ℚ) ^ (m - 1) / (m : ℚ) := by
  unfold ellPoly
  rw [ite_eq_right (Nat.ne_of_gt hm), AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_one, ite_eq_right (Nat.ne_of_gt hm), sub_zero]
  have h1 : ((1 + Polynomial.X : Polynomial ℚ) ^ m).coeff m = 1 := by
    rw [add_comm, add_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · simp [Polynomial.coeff_X_pow]
    · intro r _ hne
      simp [Polynomial.coeff_X_pow, hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
  rw [h1]
  simp [div_eq_mul_inv, mul_comm]

/-- Coefficient `ε_{m, d}(t) ∈ ℚ[t]` of `x^d u^m` in `Ẽ_t(x, u) = E_t(x, u) + (t/2) x^2 u`. -/
noncomputable def epsPoly (m d : ℕ) : Polynomial ℚ :=
  if m = 0 ∨ (m = 1 ∧ d = 2) then 0
  else
    Polynomial.X * Polynomial.C ((ellPoly (m + 1)).coeff d) -
      (Polynomial.X - 1) * Polynomial.C ((ellPoly m).coeff d)

/-- Defect-shifted polynomial `t^{m - d} ε_{m, d}(t) ∈ ℚ[t]` (zero negative powers of `t`). -/
noncomputable def epsShift (m d : ℕ) : Polynomial ℚ :=
  if d ≤ m then Polynomial.X ^ (m - d) * epsPoly m d
  else if d = m + 1 then
    if m ≤ 1 then 0 else Polynomial.C ((ellPoly (m + 1)).coeff (m + 1))
  else 0

theorem epsPoly_eq_zero_of_gt (m d : ℕ) (h : m + 1 < d) : epsPoly m d = 0 := by
  unfold epsPoly
  split_ifs
  · rfl
  · rw [coeff_ellPoly_zero_of_gt (m + 1) d h, coeff_ellPoly_zero_of_gt m d (by omega)]
    simp

theorem epsShift_eval (m d : ℕ) (t : ℚ) (ht : t ≠ 0) :
    (epsShift m d).eval t = t ^ ((m : ℤ) - d) * (epsPoly m d).eval t := by
  unfold epsShift
  split_ifs with h1 h2 h3
  · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hexp : ((m : ℤ) - d) = ((m - d : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
  · have h0 : epsPoly m d = 0 := by
      unfold epsPoly
      have : m = 0 ∨ (m = 1 ∧ d = 2) := by omega
      rw [ite_eq_left this]
    rw [h0, Polynomial.eval_zero, mul_zero]
  · subst h2
    have hgt1 : 1 < m := by omega
    have hnot : ¬ (m = 0 ∨ (m = 1 ∧ m + 1 = 2)) := by omega
    have hcoeff0 : (ellPoly m).coeff (m + 1) = 0 := coeff_ellPoly_zero_of_gt m (m + 1) (by omega)
    have heps : (epsPoly m (m + 1)).eval t = t * (ellPoly (m + 1)).coeff (m + 1) := by
      unfold epsPoly
      rw [ite_eq_right hnot, hcoeff0]
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        map_zero, mul_zero, sub_zero]
    rw [heps, Polynomial.eval_C]
    have hexp : ((m : ℤ) - ((m + 1 : ℕ) : ℤ)) = -1 := by omega
    rw [hexp, zpow_neg_one, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  · have hgt : m + 1 < d := by omega
    rw [epsPoly_eq_zero_of_gt m d hgt, Polynomial.eval_zero, mul_zero]

theorem epsShift_natDegree_add_le (m δ : ℕ) (_hm : 1 ≤ m) (_hδ : 1 ≤ δ) (h2m : δ ≤ 2 * m) :
    epsShift m (2 * m - δ) = 0 ∨ (epsShift m (2 * m - δ)).natDegree + m ≤ δ + 1 := by
  set d := 2 * m - δ
  by_cases hdm : d ≤ m
  · right
    unfold epsShift
    rw [ite_eq_left hdm]
    have heps_deg : (epsPoly m d).natDegree ≤ 1 := by
      unfold epsPoly
      split_ifs
      · simp
      · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · exact le_trans Polynomial.natDegree_mul_le (by simp)
        · refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, add_zero,
            show (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C 1 by simp,
            Polynomial.natDegree_X_sub_C]
    have hmul_deg : (Polynomial.X ^ (m - d) * epsPoly m d).natDegree ≤ (m - d) + 1 := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_X_pow]
      omega
    omega
  · by_cases hdm1 : d = m + 1
    · by_cases hm1 : m ≤ 1
      · left; unfold epsShift; rw [ite_eq_right hdm, ite_eq_left hdm1, ite_eq_left hm1]
      · right
        unfold epsShift
        rw [ite_eq_right hdm, ite_eq_left hdm1, ite_eq_right hm1, Polynomial.natDegree_C]
        omega
    · left; unfold epsShift; rw [ite_eq_right hdm, ite_eq_right hdm1]

theorem epsShift_one_one : epsShift 1 1 = -(2 * Polynomial.X - 1) := by
  have h1 : (ellPoly 2).coeff 1 = -1 := by
    rw [ellPoly_two]; simp [Polynomial.coeff_one]
  have h2 : (ellPoly 1).coeff 1 = 1 := by
    rw [ellPoly_one]; simp
  unfold epsShift epsPoly
  simp [h1, h2]
  ring

theorem epsShift_one_zero : epsShift 1 0 = -(Polynomial.X ^ 2) := by
  have h1 : (ellPoly 2).coeff 0 = -1 := by
    rw [ellPoly_two]; simp
  have h2 : (ellPoly 1).coeff 0 = 0 := by
    rw [ellPoly_one]; simp
  unfold epsShift epsPoly
  simp [h1, h2]
  ring

theorem epsShift_two_three : epsShift 2 3 = Polynomial.C (1 / 3 : ℚ) := by
  unfold epsShift
  have htop := coeff_ellPoly_top 3 (by omega)
  norm_num at htop
  simp [htop]

/-! ## Section 3: Defect-Graded Master Series `FHat ∈ ((ℚ[t])[u])[[w]]` -/

/-- Coefficient ring `(ℚ[t])[u]` for defect-graded formal power series in `w`. -/
abbrev DefectCoeff := Polynomial (Polynomial ℚ)

/-- Defect-graded prefactor series `PhiHat(w, u, t) = ∑_{b ≥ 0} (-1)^b p_b(t) u^b w^{2b}`. -/
noncomputable def PhiHat : PowerSeries DefectCoeff :=
  PowerSeries.mk fun δ =>
    if δ % 2 = 0 then
      Polynomial.monomial (δ / 2) (((-1 : ℚ) ^ (δ / 2)) • pPoly (δ / 2))
    else 0

/-- Defect-graded exponent series `EHat(w, u, t) = ∑_{δ ≥ 1} ∑_{m} epsShift(m, 2m - δ)(t) u^m w^δ`. -/
noncomputable def EHat : PowerSeries DefectCoeff :=
  PowerSeries.mk fun δ =>
    if δ = 0 then 0
    else
      ∑ m ∈ Finset.Icc 1 (δ + 1),
        if δ ≤ 2 * m then Polynomial.monomial m (epsShift m (2 * m - δ)) else 0

@[simp]
theorem constantCoeff_EHat : PowerSeries.constantCoeff EHat = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [EHat]

/-- Master defect-graded generating series `FHat = PhiHat * exp(EHat) ∈ ((ℚ[t])[u])[[w]]`. -/
noncomputable def FHat : PowerSeries DefectCoeff :=
  PhiHat * (PowerSeries.exp DefectCoeff).subst EHat

/-- Defect-shifted polynomial coefficient `cHat a δ (t) = t^{δ - a} c_{a, δ}(t) ∈ ℚ[t]`. -/
noncomputable def cHat (a δ : ℕ) : Polynomial ℚ :=
  (PowerSeries.coeff δ FHat).coeff a

/-- Support invariant: every nonzero monomial `u^a w^δ` in `FHat` satisfies `δ ≤ 2a` and `a ≤ 2δ`. -/
def InCone (S : PowerSeries DefectCoeff) : Prop :=
  ∀ δ a : ℕ, (2 * a < δ ∨ 2 * δ < a) → (PowerSeries.coeff δ S).coeff a = 0

theorem inCone_add {S₁ S₂ : PowerSeries DefectCoeff} (h₁ : InCone S₁) (h₂ : InCone S₂) :
    InCone (S₁ + S₂) := by
  intro δ a h
  rw [map_add, Polynomial.coeff_add, h₁ δ a h, h₂ δ a h, add_zero]

theorem inCone_smul {S : PowerSeries DefectCoeff} (c : ℚ) (h : InCone S) :
    InCone (c • S) := by
  intro δ a ha
  rw [PowerSeries.coeff_smul, AddMonoidAlgebra.coeff_smul_apply, h δ a ha, smul_zero]

theorem inCone_one : InCone (1 : PowerSeries DefectCoeff) := by
  intro δ a h
  rw [PowerSeries.coeff_one]
  split_ifs with hδ
  · subst hδ
    rw [Polynomial.coeff_one]
    split_ifs with ha
    · subst ha; omega
    · rfl
  · simp

theorem inCone_mul {S₁ S₂ : PowerSeries DefectCoeff} (h₁ : InCone S₁) (h₂ : InCone S₂) :
    InCone (S₁ * S₂) := by
  intro δ a h
  rw [PowerSeries.coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun δp hδp => ?_
  have hδsum : δp.1 + δp.2 = δ := Finset.HasAntidiagonal.mem_antidiagonal.mp hδp
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ap hap => ?_
  have hasum : ap.1 + ap.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hap
  rcases h with hlt | hgt
  · by_cases h1 : 2 * ap.1 < δp.1
    · rw [h₁ δp.1 ap.1 (Or.inl h1), zero_mul]
    · rw [h₂ δp.2 ap.2 (Or.inl (by omega)), mul_zero]
  · by_cases h1 : 2 * δp.1 < ap.1
    · rw [h₁ δp.1 ap.1 (Or.inr h1), zero_mul]
    · rw [h₂ δp.2 ap.2 (Or.inr (by omega)), mul_zero]

theorem inCone_pow {S : PowerSeries DefectCoeff} (h : InCone S) (r : ℕ) :
    InCone (S ^ r) := by
  induction r with
  | zero => exact inCone_one
  | succ r ih => rw [pow_succ]; exact inCone_mul ih h

theorem inCone_PhiHat : InCone PhiHat := by
  intro δ a h
  simp only [PhiHat, PowerSeries.coeff_mk]
  split_ifs with hmod
  · rw [Polynomial.coeff_monomial_apply]
    split_ifs with ha
    · subst ha; omega
    · rfl
  · simp

theorem inCone_EHat : InCone EHat := by
  intro δ a h
  simp only [EHat, PowerSeries.coeff_mk]
  split_ifs with hδ
  · simp
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    split_ifs with h2m
    · rw [Polynomial.coeff_monomial_apply]
      split_ifs with ha
      · subst ha; omega
      · rfl
    · simp

theorem inCone_FHat : InCone FHat := by
  unfold FHat
  apply inCone_mul inCone_PhiHat
  intro δ a h
  have hhs : PowerSeries.HasSubst EHat := PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_EHat
  rw [PowerSeries.coeff_subst' hhs]
  rw [finsum_eq_sum_of_support_subset _ (s := range (δ + 1))]
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Algebra.smul_def, PowerSeries.coeff_exp]
    have hC : algebraMap ℚ DefectCoeff (1 / (r.factorial : ℚ)) =
        Polynomial.C (Polynomial.C (1 / (r.factorial : ℚ))) := by rfl
    rw [hC, Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coeff_C_mul,
      inCone_pow inCone_EHat r δ a h, mul_zero]
  · intro r hr
    rw [Function.mem_support] at hr
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hge; push Not at hge
    exact hr (by rw [coeff_pow_eq_zero_of_lt constantCoeff_EHat (by omega), smul_zero])

theorem cHat_eq_zero_of_two_mul_lt (a δ : ℕ) (h : 2 * δ < a) : cHat a δ = 0 :=
  inCone_FHat δ a (Or.inr h)

theorem cHat_eq_zero_of_lt_half (a δ : ℕ) (h : 2 * a < δ) : cHat a δ = 0 :=
  inCone_FHat δ a (Or.inl h)

/-! ## Section 4: Exact Bridge Between `FHat` and `Ft_polyU` via `LaurentPolynomial (Polynomial ℚ)` -/

/-- `Ẽ_t(x, u) = E_t(x, u) + (t/2) x^2 u` in `(ℚ[x])[[u]]`. -/
noncomputable def Etilde_polyU (t : ℕ) : PowerSeries (Polynomial ℚ) :=
  Et_polyU t + PowerSeries.C (((t : ℚ) / 2) • Polynomial.X ^ 2) * PowerSeries.X

@[simp]
theorem constantCoeff_Etilde_polyU (t : ℕ) : PowerSeries.constantCoeff (Etilde_polyU t) = 0 := by
  simp [Etilde_polyU]

/-- `F_t(x, u) = Φ_t(u) exp(Ẽ_t(x, u))` in `(ℚ[x])[[u]]` (Eq. (21)). -/
noncomputable def Ft_polyU (t : ℕ) : PowerSeries (Polynomial ℚ) :=
  liftU (PhiPoly t) * (PowerSeries.exp (Polynomial ℚ)).subst (Etilde_polyU t)

theorem coeff_Etilde_polyU (t m d : ℕ) (ht : 1 ≤ t) :
    (PowerSeries.coeff m (Etilde_polyU t)).coeff d = (epsPoly m d).eval (t : ℚ) := by
  unfold Etilde_polyU
  rw [map_add, Polynomial.coeff_add, PowerSeries.coeff_C_mul]
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_Et_polyU,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_X, mul_zero]
    simp [epsPoly]
  | succ k =>
    rw [coeff_Et_polyU t (k + 1) (by omega), PowerSeries.coeff_X]
    cases k with
    | zero =>
      simp only [zero_add, ↓reduceIte, mul_one, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow]
      by_cases hd : d = 2
      · subst hd
        rw [ite_eq_left rfl]
        have h1 : (ellPoly 2).coeff 2 = -(1 / 2 : ℚ) := by
          rw [ellPoly_two]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
        have h2 : (ellPoly 1).coeff 2 = 0 := coeff_ellPoly_zero_of_gt 1 2 (by omega)
        simp only [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, h1, h2, epsPoly,
          true_and, or_true, ↓reduceIte, Polynomial.eval_zero]
        ring
      · rw [ite_eq_right hd, smul_zero, add_zero]
        have hnot : ¬ ((1 : ℕ) = 0 ∨ (1 = 1 ∧ d = 2)) := by omega
        unfold epsPoly
        rw [ite_eq_right hnot]
        simp only [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
          smul_eq_mul, Nat.cast_sub ht, Nat.cast_one]
    | succ r =>
      have hne1 : r + 1 + 1 ≠ 1 := by omega
      rw [ite_eq_right hne1, mul_zero, Polynomial.coeff_zero, add_zero]
      have hnot : ¬ (r + 1 + 1 = 0 ∨ (r + 1 + 1 = 1 ∧ d = 2)) := by omega
      unfold epsPoly
      rw [ite_eq_right hnot]
      simp only [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
        smul_eq_mul, Nat.cast_sub ht, Nat.cast_one]

/-- Target ring `(ℚ[u])[x, x⁻¹]` for equating truncated `F_t(x, u)` and `FHat(w, u, t)`. -/
abbrev LaurU := LaurentPolynomial (Polynomial ℚ)

/-- Hom 1: maps `(ℚ[x])[u]` into `(ℚ[u])[x, x⁻¹]` via `x ↦ t⁻¹ T_1`, `u ↦ (t u) T_0`. -/
noncomputable def homXU (t : ℚ) : Polynomial (Polynomial ℚ) →+* LaurU :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom
      (LaurentPolynomial.C.comp Polynomial.C)
      (LaurentPolynomial.C (Polynomial.C t⁻¹) * LaurentPolynomial.T 1))
    (LaurentPolynomial.C (Polynomial.C t * Polynomial.X))

/-- Hom 2: maps `(ℚ[u])[w]` into `(ℚ[u])[x, x⁻¹]` via `u ↦ u T_2`, `w ↦ T_{-1}`. -/
noncomputable def homUW : Polynomial (Polynomial ℚ) →+* LaurU :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom
      (LaurentPolynomial.C.comp Polynomial.C)
      (LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T 2))
    (LaurentPolynomial.T (-1))

private theorem homXU_monomial (t : ℚ) (ht : t ≠ 0) (m d : ℕ) (c : ℚ) :
    homXU t (Polynomial.monomial m (Polynomial.monomial d c)) =
      LaurentPolynomial.C (Polynomial.monomial m (t ^ ((m : ℤ) - d) * c)) *
        LaurentPolynomial.T (d : ℤ) := by
  simp only [homXU, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, RingHom.comp_apply,
    mul_pow, ← map_pow, LaurentPolynomial.T_pow, mul_one]
  have h1 :
      LaurentPolynomial.C (Polynomial.C c) *
          (LaurentPolynomial.C (Polynomial.C (t⁻¹ ^ d)) * LaurentPolynomial.T (d : ℤ)) *
          LaurentPolynomial.C (Polynomial.C (t ^ m) * Polynomial.X ^ m) =
        LaurentPolynomial.C (Polynomial.C (t ^ m * t⁻¹ ^ d * c) * Polynomial.X ^ m) *
          LaurentPolynomial.T (d : ℤ) := by
    simp only [map_mul]
    ring
  rw [h1, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 2
  have hexp : t ^ m * t⁻¹ ^ d = t ^ ((m : ℤ) - d) := by
    rw [sub_eq_add_neg, zpow_add₀ ht, zpow_natCast, zpow_neg, zpow_natCast, inv_pow]
  rw [hexp]

private theorem homUW_monomial (δ m : ℕ) (c : ℚ) :
    homUW (Polynomial.monomial δ (Polynomial.monomial m c)) =
      LaurentPolynomial.C (Polynomial.monomial m c) *
        LaurentPolynomial.T (2 * (m : ℤ) - (δ : ℤ)) := by
  simp only [homUW, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, RingHom.comp_apply,
    mul_pow, ← map_pow, LaurentPolynomial.T_pow]
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  calc
    LaurentPolynomial.C (Polynomial.C c) *
        (LaurentPolynomial.C (Polynomial.X ^ m) * LaurentPolynomial.T ((m : ℤ) * 2)) *
        LaurentPolynomial.T ((δ : ℤ) * -1)
      = (LaurentPolynomial.C (Polynomial.C c) * LaurentPolynomial.C (Polynomial.X ^ m)) *
          (LaurentPolynomial.T ((m : ℤ) * 2) * LaurentPolynomial.T ((δ : ℤ) * -1)) := by ring
    _ = LaurentPolynomial.C (Polynomial.C c * Polynomial.X ^ m) *
          LaurentPolynomial.T (2 * (m : ℤ) - (δ : ℤ)) := by
        rw [← map_mul, ← LaurentPolynomial.T_add]
        congr 2; ring

private theorem coeff_homXU (t : ℚ) (ht : t ≠ 0) (P : Polynomial (Polynomial ℚ)) (d m : ℕ) :
    ((homXU t P).coeff (d : ℤ)).coeff m = t ^ ((m : ℤ) - d) * (P.coeff m).coeff d := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, AddMonoidAlgebra.coeff_add, hp, hq, mul_add]
  | monomial m' Q =>
    induction Q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      rw [map_add (Polynomial.monomial m'), map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Polynomial.coeff_add, hq₁, hq₂, Polynomial.coeff_add, Polynomial.coeff_add, mul_add]
    | monomial d' c =>
      rw [homXU_monomial t ht m' d' c, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Polynomial.coeff_monomial_apply]
      split_ifs with hd hm hm
      · have hd' : d' = d := by omega
        subst hd' hm
        simp
      · simp [hm]
      · simp [show d' ≠ d by omega]
      · simp

private theorem coeff_homUW (Q : Polynomial (Polynomial ℚ)) (d : ℤ) (m : ℕ) :
    ((homUW Q).coeff d).coeff m =
      if 0 ≤ 2 * (m : ℤ) - d then (Q.coeff (2 * (m : ℤ) - d).toNat).coeff m else 0 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial δ P =>
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add (Polynomial.monomial δ), map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Polynomial.coeff_add, hp₁, hp₂]
      split_ifs with h
      · simp
      · simp
    | monomial m' c =>
      rw [homUW_monomial δ m' c, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · rw [Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
        by_cases hm : m' = m
        · subst hm
          have hδ : (2 * (m' : ℤ) - d).toNat = δ := by omega
          rw [ite_eq_left rfl, ite_eq_left hδ.symm, Polynomial.coeff_monomial_apply, ite_eq_left rfl]
        · rw [ite_eq_right hm]
          split_ifs <;> simp [hm]
      · by_cases hm : m' = m
        · subst hm; omega
        · rw [Polynomial.coeff_monomial_apply, ite_eq_right hm]
      · rw [Polynomial.coeff_zero, Polynomial.coeff_monomial_apply]
        by_cases hδ : δ = (2 * (m : ℤ) - d).toNat
        · rw [ite_eq_left hδ, Polynomial.coeff_monomial_apply]
          by_cases hm : m' = m
          · subst hm; omega
          · rw [ite_eq_right hm]
        · rw [ite_eq_right hδ, Polynomial.coeff_zero]
      · simp

/-- Truncated exponential polynomial of degree `N` in `(ℚ[x])[u]`. -/
noncomputable def expPolyTrunc (N : ℕ) (E : Polynomial (Polynomial ℚ)) :
    Polynomial (Polynomial ℚ) :=
  ∑ r ∈ range (N + 1), Polynomial.C (Polynomial.C (1 / (r.factorial : ℚ))) * E ^ r

private theorem homXU_C_C (t : ℚ) (c : ℚ) :
    homXU t (Polynomial.C (Polynomial.C c)) = LaurentPolynomial.C (Polynomial.C c) := by
  simp [homXU]

private theorem homUW_C_C (c : ℚ) :
    homUW (Polynomial.C (Polynomial.C c)) = LaurentPolynomial.C (Polynomial.C c) := by
  simp [homUW]

private theorem hom_expPolyTrunc (t : ℚ) (N : ℕ) {E₁ E₂ : Polynomial (Polynomial ℚ)}
    (hE : homXU t E₁ = homUW E₂) :
    homXU t (expPolyTrunc N E₁) = homUW (expPolyTrunc N E₂) := by
  unfold expPolyTrunc
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, homXU_C_C, homUW_C_C, hE]

private theorem ps_congr_mul (A₁ A₂ B₁ B₂ : PowerSeries (Polynomial ℚ)) (K : ℕ)
    (hA : ∀ k ≤ K, PowerSeries.coeff k A₁ = PowerSeries.coeff k A₂)
    (hB : ∀ k ≤ K, PowerSeries.coeff k B₁ = PowerSeries.coeff k B₂) :
    ∀ k ≤ K, PowerSeries.coeff k (A₁ * B₁) = PowerSeries.coeff k (A₂ * B₂) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun xy hxy => ?_
  have hx : xy.1 ≤ K := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy; omega
  have hy : xy.2 ≤ K := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy; omega
  rw [hA xy.1 hx, hB xy.2 hy]

private theorem ps_congr_pow (A₁ A₂ : PowerSeries (Polynomial ℚ)) (K r : ℕ)
    (hA : ∀ k ≤ K, PowerSeries.coeff k A₁ = PowerSeries.coeff k A₂) :
    ∀ k ≤ K, PowerSeries.coeff k (A₁ ^ r) = PowerSeries.coeff k (A₂ ^ r) := by
  induction r with
  | zero => intro k _; rfl
  | succ r ih =>
    intro k hk
    rw [pow_succ, pow_succ]
    exact ps_congr_mul _ _ _ _ K ih hA k hk

/-- Main defect-bridge theorem: exact evaluation of `[x^d u^a] F_t(x, u)` via `cHat a δ (t)`. -/
theorem coeff_Ft_polyU_eq_cHat (t a d : ℕ) (ht : 1 ≤ t) :
    (PowerSeries.coeff a (Ft_polyU t)).coeff d =
      if d ≤ 2 * a then
        ((t : ℚ) ^ ((a : ℤ) - (2 * a - d : ℕ))) * (cHat a (2 * a - d)).eval (t : ℚ)
      else 0 := by
  have ht0 : (t : ℚ) ≠ 0 := by positivity
  set N := max (2 * a) d + 2
  let Phi1 : Polynomial (Polynomial ℚ) :=
    ∑ b ∈ range (a + 1), Polynomial.monomial b (Polynomial.C ((PhiPoly t).coeff b))
  let Phi2 : Polynomial (Polynomial ℚ) :=
    ∑ b ∈ range (a + 1),
      Polynomial.monomial (2 * b) (Polynomial.monomial b (((-1 : ℚ) ^ b) * (pPoly b).eval (t : ℚ)))
  have hPhi_hom : homXU (t : ℚ) Phi1 = homUW Phi2 := by
    dsimp only [Phi1, Phi2]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 : Polynomial.C ((PhiPoly t).coeff b) = Polynomial.monomial 0 ((PhiPoly t).coeff b) := by
      simp
    rw [h1, homXU_monomial (t : ℚ) ht0 b 0, homUW_monomial (2 * b) b]
    rw [coeff_PhiPoly t b ht]
    have h0 : (2 * (b : ℤ) - ((2 * b : ℕ) : ℤ)) = 0 := by push_cast; ring
    have hzb : ((b : ℤ) - (0 : ℕ)) = (b : ℤ) := by omega
    rw [h0, hzb, zpow_natCast]
    congr 2
    have htb : (t : ℚ) ^ b ≠ 0 := by positivity
    field_simp [htb]
  let E1 : Polynomial (Polynomial ℚ) :=
    ∑ m ∈ Finset.Icc 1 N, ∑ d' ∈ range (m + 2),
      Polynomial.monomial m (Polynomial.monomial d' ((epsPoly m d').eval (t : ℚ)))
  let E2 : Polynomial (Polynomial ℚ) :=
    ∑ m ∈ Finset.Icc 1 N, ∑ d' ∈ range (m + 2),
      Polynomial.monomial (2 * m - d') (Polynomial.monomial m ((epsShift m d').eval (t : ℚ)))
  have hE_hom : homXU (t : ℚ) E1 = homUW E2 := by
    dsimp only [E1, E2]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun d' hd' => ?_
    rw [Finset.mem_range] at hd'
    rw [homXU_monomial (t : ℚ) ht0 m d', homUW_monomial (2 * m - d') m,
      epsShift_eval m d' (t : ℚ) ht0]
    have h2m : (2 * (m : ℤ) - ((2 * m - d' : ℕ) : ℤ)) = (d' : ℤ) := by omega
    rw [h2m]
  let F1 : Polynomial (Polynomial ℚ) := Phi1 * expPolyTrunc N E1
  let F2 : Polynomial (Polynomial ℚ) := Phi2 * expPolyTrunc N E2
  have hF_hom : homXU (t : ℚ) F1 = homUW F2 := by
    dsimp only [F1, F2]
    rw [map_mul, map_mul, hPhi_hom, hom_expPolyTrunc (t : ℚ) N hE_hom]
  -- Step 1: Compare `F1` with `Ft_polyU t` at `[u^a][x^d]` (note `a ≤ N`!)
  have hF1_eq : (F1.coeff a).coeff d = (PowerSeries.coeff a (Ft_polyU t)).coeff d := by
    have hPhi1_ps : ∀ k ≤ a,
        PowerSeries.coeff k (Phi1 : PowerSeries (Polynomial ℚ)) =
        PowerSeries.coeff k (liftU (PhiPoly t)) := by
      intro k hk
      rw [Polynomial.coeff_coe, liftU, PowerSeries.coeff_mk]
      dsimp only [Phi1]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
      · simp
      · intro b _ hne; rw [Polynomial.coeff_monomial_apply, ite_eq_right hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hE1_ps : ∀ k ≤ a,
        PowerSeries.coeff k (E1 : PowerSeries (Polynomial ℚ)) =
        PowerSeries.coeff k (Etilde_polyU t) := by
      intro k hk
      rw [Polynomial.coeff_coe]
      apply poly_ext; intro d'
      rw [coeff_Etilde_polyU t k d' ht]
      dsimp only [E1]
      rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      cases k with
      | zero =>
        simp only [epsPoly, true_or, ↓reduceIte, Polynomial.eval_zero]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun d'' _ => ?_
        rw [Polynomial.coeff_monomial_apply, ite_eq_right (by omega), Polynomial.coeff_zero]
      | succ m0 =>
        have hmem : m0 + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [Finset.sum_eq_single (m0 + 1)]
        · rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
          by_cases hd' : d' < m0 + 1 + 2
          · rw [Finset.sum_eq_single d']
            · simp
            · intro d'' _ hne; rw [Polynomial.coeff_monomial_apply, ite_eq_left rfl, Polynomial.coeff_monomial_apply, ite_eq_right hne]
            · intro hnot; exact absurd (Finset.mem_range.mpr hd') hnot
          · rw [epsPoly_eq_zero_of_gt (m0 + 1) d' (by omega), Polynomial.eval_zero]
            refine Finset.sum_eq_zero fun d'' hd'' => ?_
            rw [Finset.mem_range] at hd''
            rw [Polynomial.coeff_monomial_apply, ite_eq_left rfl, Polynomial.coeff_monomial_apply, ite_eq_right (by omega)]
        · intro m _ hne
          rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun d'' _ => ?_
          rw [Polynomial.coeff_monomial_apply, ite_eq_right hne, Polynomial.coeff_zero]
        · intro hnot; exact absurd hmem hnot
    have hExp1_ps : ∀ k ≤ a,
        PowerSeries.coeff k ((expPolyTrunc N E1 : Polynomial (Polynomial ℚ)) :
            PowerSeries (Polynomial ℚ)) =
        PowerSeries.coeff k ((PowerSeries.exp (Polynomial ℚ)).subst (Etilde_polyU t)) := by
      intro k hk
      have hhs : PowerSeries.HasSubst (Etilde_polyU t) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_Etilde_polyU t)
      rw [PowerSeries.coeff_subst' hhs, finsum_eq_sum_of_support_subset _ (s := range (N + 1))]
      · unfold expPolyTrunc
        rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Polynomial.coeff_C_mul, ← Polynomial.coeff_coe, Polynomial.coe_pow,
          PowerSeries.coeff_exp, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply,
          ps_congr_pow (E1 : PowerSeries (Polynomial ℚ)) (Etilde_polyU t) a r hE1_ps k hk]
        rfl
      · intro r hr
        rw [Function.mem_support] at hr
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hge; push Not at hge
        exact hr (by rw [coeff_pow_eq_zero_of_lt (constantCoeff_Etilde_polyU t) (by omega), smul_zero])
    have hF1_ps : PowerSeries.coeff a (F1 : PowerSeries (Polynomial ℚ)) =
        PowerSeries.coeff a (Ft_polyU t) := by
      dsimp only [F1, Ft_polyU]
      push_cast
      exact ps_congr_mul _ _ _ _ a hPhi1_ps hExp1_ps a le_rfl
    rw [← Polynomial.coeff_coe F1 a, hF1_ps]
  -- Step 2: Compare `F2` with `FHat` evaluated at `t` for `δ ≤ 2 * a`!
  have hF2_eq : ∀ δ ≤ 2 * a,
      (F2.coeff δ).coeff a = (cHat a δ).eval (t : ℚ) := by
    intro δ hδ
    let evT : DefectCoeff →+* Polynomial ℚ := Polynomial.mapRingHom (Polynomial.evalRingHom (t : ℚ))
    let FHat_t : PowerSeries (Polynomial ℚ) := PowerSeries.map evT FHat
    have hPhi2_ps : ∀ k ≤ 2 * a,
        PowerSeries.coeff k (Phi2 : PowerSeries (Polynomial ℚ)) =
        PowerSeries.coeff k (PowerSeries.map evT PhiHat) := by
      intro k hk
      rw [Polynomial.coeff_coe, PowerSeries.coeff_map]
      dsimp only [Phi2, PhiHat, evT]
      rw [PowerSeries.coeff_mk, Polynomial.finsetSum_coeff]
      by_cases hmod : k % 2 = 0
      · rw [ite_eq_left hmod, Finset.sum_eq_single (k / 2)]
        · rw [Polynomial.coeff_monomial_apply, ite_eq_left (by omega)]
          simp [Polynomial.map_monomial, Polynomial.smul_eq_C_mul]
        · intro b _ hne
          rw [Polynomial.coeff_monomial_apply, ite_eq_right (by omega)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right hmod, map_zero]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [Polynomial.coeff_monomial_apply, ite_eq_right (by omega)]
    have hE2_ps : ∀ k ≤ 2 * a,
        PowerSeries.coeff k (E2 : PowerSeries (Polynomial ℚ)) =
        PowerSeries.coeff k (PowerSeries.map evT EHat) := by
      intro k hk
      rw [Polynomial.coeff_coe, PowerSeries.coeff_map]
      dsimp only [E2, EHat, evT]
      rw [PowerSeries.coeff_mk, Polynomial.finsetSum_coeff]
      by_cases hk0 : k = 0
      · subst hk0
        rw [ite_eq_left rfl, map_zero]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun d' hd' => ?_
        rw [Finset.mem_range] at hd'
        rw [Polynomial.coeff_monomial_apply]
        split_ifs with h0
        · have hd'_eq : d' = 2 * m := by omega
          have hm1 : m = 1 ∧ d' = 2 := by omega
          have heps0 : epsShift m d' = 0 := by
            rw [hm1.1, hm1.2]
            unfold epsShift
            simp
          rw [heps0, Polynomial.eval_zero, Polynomial.monomial_zero_right]
        · rfl
      · rw [ite_eq_right hk0, map_sum]
        apply poly_ext; intro m0
        rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        by_cases hm0 : m0 ∈ Finset.Icc 1 (k + 1)
        · have hm0_N : m0 ∈ Finset.Icc 1 N := by
            rw [Finset.mem_Icc] at hm0 ⊢; omega
          have hR_single :
              ∑ m ∈ Finset.Icc 1 (k + 1),
                (evT (if k ≤ 2 * m then Polynomial.monomial m (epsShift m (2 * m - k)) else 0)).coeff m0 =
              (evT (if k ≤ 2 * m0 then Polynomial.monomial m0 (epsShift m0 (2 * m0 - k)) else 0)).coeff m0 := by
            rw [Finset.sum_eq_single m0]
            · intro m _ hne
              split_ifs
              · change (Polynomial.map (Polynomial.evalRingHom (t : ℚ))
                  (Polynomial.monomial m (epsShift m (2 * m - k)))).coeff m0 = 0
                rw [Polynomial.map_monomial, Polynomial.coeff_monomial_apply, ite_eq_right hne]
              · simp
            · intro hnot; exact absurd hm0 hnot
          rw [hR_single, Finset.sum_eq_single m0]
          · rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
            by_cases h2m : k ≤ 2 * m0
            · rw [ite_eq_left h2m]
              change ∑ d' ∈ range (m0 + 2),
                  (((Polynomial.monomial (2 * m0 - d'))
                    (Polynomial.monomial m0 ((epsShift m0 d').eval (t : ℚ)))).coeff k).coeff m0 =
                (Polynomial.map (Polynomial.evalRingHom (t : ℚ))
                  (Polynomial.monomial m0 (epsShift m0 (2 * m0 - k)))).coeff m0
              rw [Polynomial.map_monomial, Polynomial.coeff_monomial_apply, ite_eq_left rfl]
              have hd_lt : 2 * m0 - k < m0 + 2 := by
                rw [Finset.mem_Icc] at hm0; omega
              rw [Finset.sum_eq_single (2 * m0 - k)]
              · rw [Polynomial.coeff_monomial_apply, ite_eq_left (by omega), Polynomial.coeff_monomial_apply,
                  ite_eq_left rfl]
                rfl
              · intro d' hd' hne
                rw [Finset.mem_range] at hd'
                rw [Polynomial.coeff_monomial_apply]
                split_ifs with h0
                · omega
                · simp
              · intro hnot; exact absurd (Finset.mem_range.mpr hd_lt) hnot
            · rw [ite_eq_right h2m, map_zero, Polynomial.coeff_zero]
              refine Finset.sum_eq_zero fun d' _ => ?_
              rw [Polynomial.coeff_monomial_apply, ite_eq_right (by omega), Polynomial.coeff_zero]
          · intro m _ hne
            rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero fun d' _ => ?_
            rw [Polynomial.coeff_monomial_apply]
            split_ifs
            · rw [Polynomial.coeff_monomial_apply, ite_eq_right hne]
            · simp
          · intro hnot; exact absurd hm0_N hnot
        · have hR0 : ∑ m ∈ Finset.Icc 1 (k + 1),
              (evT (if k ≤ 2 * m then Polynomial.monomial m (epsShift m (2 * m - k)) else 0)).coeff m0 = 0 := by
            refine Finset.sum_eq_zero fun m hm => ?_
            have hne : m ≠ m0 := fun h => hm0 (h ▸ hm)
            split_ifs
            · change (Polynomial.map (Polynomial.evalRingHom (t : ℚ))
                (Polynomial.monomial m (epsShift m (2 * m - k)))).coeff m0 = 0
              rw [Polynomial.map_monomial, Polynomial.coeff_monomial_apply, ite_eq_right hne]
            · simp
          rw [hR0]
          refine Finset.sum_eq_zero fun m hm => ?_
          rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun d' hd' => ?_
          rw [Finset.mem_range] at hd'
          rw [Polynomial.coeff_monomial_apply]
          split_ifs with hkd
          · rw [Polynomial.coeff_monomial_apply]
            split_ifs with hmeq
            · subst hmeq
              rw [Finset.mem_Icc] at hm
              have : m ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
              exact absurd this hm0
            · rfl
          · simp
    have hExp2_ps : ∀ k ≤ 2 * a,
        PowerSeries.coeff k ((expPolyTrunc N E2 : Polynomial (Polynomial ℚ)) :
            PowerSeries (Polynomial ℚ)) =
        PowerSeries.coeff k (PowerSeries.map evT ((PowerSeries.exp DefectCoeff).subst EHat)) := by
      intro k hk
      have hhs : PowerSeries.HasSubst EHat := PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_EHat
      rw [PowerSeries.coeff_map, PowerSeries.coeff_subst' hhs,
        finsum_eq_sum_of_support_subset _ (s := range (N + 1))]
      · unfold expPolyTrunc
        rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Polynomial.coeff_C_mul, ← Polynomial.coeff_coe, Polynomial.coe_pow,
          PowerSeries.coeff_exp, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply,
          map_mul, ps_congr_pow (E2 : PowerSeries (Polynomial ℚ)) (PowerSeries.map evT EHat) (2 * a) r hE2_ps k hk]
        have hpow_map : PowerSeries.coeff k (PowerSeries.map evT EHat ^ r) =
            evT (PowerSeries.coeff k (EHat ^ r)) := by
          rw [← map_pow, PowerSeries.coeff_map]
        rw [hpow_map]
        congr 1
        dsimp only [evT]
        change Polynomial.C (1 / (r.factorial : ℚ)) =
          Polynomial.map (Polynomial.evalRingHom (t : ℚ)) (Polynomial.C (Polynomial.C (1 / (r.factorial : ℚ))))
        simp
      · intro r hr
        rw [Function.mem_support] at hr
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hge; push Not at hge
        exact hr (by rw [coeff_pow_eq_zero_of_lt constantCoeff_EHat (by omega), smul_zero])
    have hF2_ps : PowerSeries.coeff δ (F2 : PowerSeries (Polynomial ℚ)) =
        PowerSeries.coeff δ FHat_t := by
      dsimp only [F2, FHat_t, FHat]
      rw [map_mul]
      push_cast
      exact ps_congr_mul _ _ _ _ (2 * a) hPhi2_ps hExp2_ps δ hδ
    rw [← Polynomial.coeff_coe F2 δ, hF2_ps]
    dsimp only [FHat_t, evT, cHat]
    rw [PowerSeries.coeff_map]
    change (Polynomial.map (Polynomial.evalRingHom (t : ℚ)) (PowerSeries.coeff δ FHat)).coeff a = _
    rw [Polynomial.coeff_map]
    rfl
  -- Step 3: Extract `[T d][u^a]` from `hF_hom : homXU t F1 = homUW F2`!
  have hextr := congrArg (fun L : LaurU => (L.coeff (d : ℤ)).coeff a) hF_hom
  rw [coeff_homXU (t : ℚ) ht0 F1 d a, coeff_homUW F2 (d : ℤ) a, hF1_eq] at hextr
  split_ifs with hle
  · have hnonneg : (0 : ℤ) ≤ 2 * (a : ℤ) - (d : ℤ) := by omega
    rw [ite_eq_left hnonneg] at hextr
    have htoNat : (2 * (a : ℤ) - (d : ℤ)).toNat = 2 * a - d := by omega
    rw [htoNat, hF2_eq (2 * a - d) (by omega)] at hextr
    have hinv : ((t : ℚ) ^ ((a : ℤ) - (2 * a - d : ℕ))) * ((t : ℚ) ^ ((a : ℤ) - (d : ℕ))) = 1 := by
      rw [← zpow_add₀ ht0]
      have hexp : ((a : ℤ) - ((2 * a - d : ℕ) : ℤ)) + ((a : ℤ) - (d : ℕ)) = 0 := by omega
      rw [hexp, zpow_zero]
    calc
      (PowerSeries.coeff a (Ft_polyU t)).coeff d
        = 1 * (PowerSeries.coeff a (Ft_polyU t)).coeff d := (one_mul _).symm
      _ = (((t : ℚ) ^ ((a : ℤ) - (2 * a - d : ℕ))) * ((t : ℚ) ^ ((a : ℤ) - (d : ℕ)))) *
            (PowerSeries.coeff a (Ft_polyU t)).coeff d := by rw [hinv]
      _ = ((t : ℚ) ^ ((a : ℤ) - (2 * a - d : ℕ))) *
            (((t : ℚ) ^ ((a : ℤ) - (d : ℕ))) * (PowerSeries.coeff a (Ft_polyU t)).coeff d) := by
            rw [mul_assoc]
      _ = ((t : ℚ) ^ ((a : ℤ) - (2 * a - d : ℕ))) * (cHat a (2 * a - d)).eval (t : ℚ) := by
            rw [hextr]
  · have hneg : ¬ ((0 : ℤ) ≤ 2 * (a : ℤ) - (d : ℤ)) := by omega
    rw [ite_eq_right hneg] at hextr
    have hzpow_ne : (t : ℚ) ^ ((a : ℤ) - (d : ℕ)) ≠ 0 := zpow_ne_zero _ ht0
    exact (mul_eq_zero.mp hextr).resolve_left hzpow_ne

/-! ## Section 5: Multivariate Definitions, `R_poly k`, and Exact Coefficient Identity -/

/-- Falling factorial polynomial `X(X-1)...(X-m+1)` in `ℚ[s, t]` applied to variable `v`. -/
noncomputable def fallingMv (v : Fin 2) (m : ℕ) : MvPolynomial (Fin 2) ℚ :=
  Polynomial.aeval (MvPolynomial.X v) (descPochhammer ℚ m)

/-- Falling factorial applied to an arbitrary `P ∈ ℚ[s, t]`. -/
noncomputable def fallingMvAt (P : MvPolynomial (Fin 2) ℚ) (m : ℕ) : MvPolynomial (Fin 2) ℚ :=
  Polynomial.aeval P (descPochhammer ℚ m)

/-- Binomial polynomial `P(P-1)...(P-m+1) / m!` in `ℚ[s, t]`. -/
noncomputable def chooseMvAt (P : MvPolynomial (Fin 2) ℚ) (m : ℕ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.C ((m.factorial : ℚ)⁻¹) * fallingMvAt P m

/-- Bivariate evaluation of `P ∈ ℚ[s, t]` at `(s, t) ∈ ℕ × ℕ`. -/
noncomputable def evalNat (P : MvPolynomial (Fin 2) ℚ) (s t : ℕ) : ℚ :=
  MvPolynomial.eval ![((s : ℚ)), ((t : ℚ))] P

@[simp]
theorem evalNat_C (c : ℚ) (s t : ℕ) : evalNat (MvPolynomial.C c) s t = c := by
  simp [evalNat]

@[simp]
theorem evalNat_X0 (s t : ℕ) : evalNat (MvPolynomial.X 0) s t = (s : ℚ) := by
  simp [evalNat]

@[simp]
theorem evalNat_X1 (s t : ℕ) : evalNat (MvPolynomial.X 1) s t = (t : ℚ) := by
  simp [evalNat]

theorem evalNat_fallingMvAt (P : MvPolynomial (Fin 2) ℚ) (m s t : ℕ) :
    evalNat (fallingMvAt P m) s t = (descPochhammer ℚ m).eval (evalNat P s t) := by
  unfold evalNat fallingMvAt
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, map_mul, map_sub, Polynomial.aeval_X, map_natCast,
      map_mul, map_sub, map_natCast, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast]
    simpa using congrArg (· * (MvPolynomial.eval ![((s : ℚ)), ((t : ℚ))] P - (m : ℚ))) ih

theorem evalNat_fallingMv (v : Fin 2) (m s t : ℕ) :
    evalNat (fallingMv v m) s t =
      (descPochhammer ℚ m).eval (if v = 0 then (s : ℚ) else (t : ℚ)) := by
  have h := evalNat_fallingMvAt (MvPolynomial.X v) m s t
  fin_cases v <;> simpa [fallingMv, fallingMvAt] using h

/-- Index domain `Λ_k = {(s, t) ∈ ℕ^2 : s ≥ k, t ≥ max k 1}` for Readdy's Conjecture 4.1. -/
def Lambda (k : ℕ) : Set (ℕ × ℕ) :=
  { p | k ≤ p.1 ∧ max k 1 ≤ p.2 }

/-- Exact Readdy normalization factor in Conjecture 4.1 (Eq. 6). -/
noncomputable def readdyScale (k s t : ℕ) : ℚ :=
  ((-1 : ℚ) ^ s) * ((t : ℚ) ^ ((2 * s + 2 * t : ℤ) - 2 * k - 2)) /
    (((2 : ℚ) ^ (s - k)) * ((s - k).factorial : ℚ) * ((t - k).factorial : ℚ))

/-- Exact unshifted normalization factor for the Positive Replacement Theorem (Eq. 7). -/
noncomputable def unshiftedScale (k s t : ℕ) : ℚ :=
  ((-1 : ℚ) ^ s) * ((t : ℚ) ^ ((2 * s + 2 * t : ℤ) - 2 * k - 2)) /
    (((2 : ℚ) ^ s) * (s.factorial : ℚ) * (t.factorial : ℚ))

/-- Readdy's Conjecture 4.1 at level `k` (verbatim). -/
def ReaddyConjectureAt (k : ℕ) : Prop :=
  ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ k ∧
    ∀ s t : ℕ, (s, t) ∈ Lambda k →
      HasExpPolyCoeff (fSeries (s + t - 1)) (2 * s - k) t
        (readdyScale k s t * evalNat Q s t)

/-- Strengthened (unbounded-degree) polynomiality hypothesis falsified for all `k ≥ 2`. -/
def ReaddyConjectureAnyDeg (k : ℕ) : Prop :=
  ∃ Q : MvPolynomial (Fin 2) ℚ,
    ∀ s t : ℕ, (s, t) ∈ Lambda k →
      HasExpPolyCoeff (fSeries (s + t - 1)) (2 * s - k) t
        (readdyScale k s t * evalNat Q s t)

/-- Master bivariate polynomial `R_k(s, t) ∈ ℚ[s, t]` constructed by defect grading (Eq. (22)). -/
noncomputable def R_poly (k : ℕ) : MvPolynomial (Fin 2) ℚ :=
  ∑ δ ∈ range (k + 1),
    chooseMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ) *
      fallingMvAt (2 * MvPolynomial.X 0 - MvPolynomial.C (δ : ℚ)) (k - δ) *
      ∑ a ∈ range (2 * δ + 1),
        MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
          Polynomial.aeval (MvPolynomial.X 1) (cHat a δ)

/-- Exact coefficient identity for `[x^{2s-k} e^{tx}] f_{s+t-1}(x)` via `R_poly k` (Eq. (7)). -/
theorem R_poly_hasExpPolyCoeff (k s t : ℕ) (ht : 1 ≤ t) (hs : k ≤ 2 * s) :
    HasExpPolyCoeff (fSeries (s + t - 1)) (2 * s - k) t
      (unshiftedScale k s t * evalNat (R_poly k) s t) := by
  refine ⟨f_cand_exp (s + t - 1), expPolyToPS_f_cand_exp (s + t - 1), ?_⟩
  unfold expPolyCoeff
  rw [coeff_f_cand_exp s t ht]
  -- Split `exp(Et_polyU t) = exp(-(t/2) x^2 u) * exp(Etilde_polyU t)`
  have hsplit_exp :
      liftU (PhiPoly t) * (PowerSeries.exp (Polynomial ℚ)).subst (Et_polyU t) =
        (PowerSeries.exp (Polynomial ℚ)).subst
            (PowerSeries.C (-((t : ℚ) / 2) • Polynomial.X ^ 2) * PowerSeries.X) *
          Ft_polyU t := by
    unfold Ft_polyU
    have hE : Et_polyU t =
        PowerSeries.C (-((t : ℚ) / 2) • Polynomial.X ^ 2) * PowerSeries.X + Etilde_polyU t := by
      unfold Etilde_polyU
      rw [neg_smul, map_neg, neg_mul]
      abel
    have hq0 : PowerSeries.constantCoeff
        (PowerSeries.C (-((t : ℚ) / 2) • Polynomial.X ^ 2) * PowerSeries.X :
          PowerSeries (Polynomial ℚ)) = 0 := by simp
    rw [hE, exp_subst_add hq0 (constantCoeff_Etilde_polyU t)]
    ring
  -- Compute `[x^m]` of `g_block := (t^{t-1}/t!) • [u^s] (liftU (PhiPoly t) * exp(Et_polyU t))`
  set Gblock : Polynomial ℚ :=
    ((t : ℚ) ^ (t - 1) / (t.factorial : ℚ)) •
      PowerSeries.coeff s
        (liftU (PhiPoly t) * (PowerSeries.exp (Polynomial ℚ)).subst (Et_polyU t))
  have hGblock_coeff : ∀ m : ℕ,
      Gblock.coeff m =
        if m ≤ 2 * s then
          ((t : ℚ) ^ (t - 1) / (t.factorial : ℚ)) *
            ∑ a ∈ range (2 * (2 * s - m) + 1),
              ((-((t : ℚ) / 2)) ^ (s - a) / ((s - a).factorial : ℚ)) *
                (if a ≤ s then ((t : ℚ) ^ ((a : ℤ) - (2 * s - m : ℕ))) * (cHat a (2 * s - m)).eval (t : ℚ) else 0)
        else 0 := by
    intro m
    dsimp only [Gblock]
    rw [hsplit_exp, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Polynomial.finsetSum_coeff]
    -- Compute `coeff (s - a) (exp(-(t/2) x^2 u))`
    have hexp_quad : ∀ r : ℕ,
        PowerSeries.coeff r ((PowerSeries.exp (Polynomial ℚ)).subst
          (PowerSeries.C (-((t : ℚ) / 2) • Polynomial.X ^ 2) * PowerSeries.X :
            PowerSeries (Polynomial ℚ))) =
        (((-((t : ℚ) / 2)) ^ r / (r.factorial : ℚ))) • Polynomial.X ^ (2 * r) := by
      intro r
      have hq0 : PowerSeries.constantCoeff
          (PowerSeries.C (-((t : ℚ) / 2) • Polynomial.X ^ 2) * PowerSeries.X :
            PowerSeries (Polynomial ℚ)) = 0 := by simp
      have hhs : PowerSeries.HasSubst
          (PowerSeries.C (-((t : ℚ) / 2) • Polynomial.X ^ 2) * PowerSeries.X :
            PowerSeries (Polynomial ℚ)) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' hq0
      rw [PowerSeries.coeff_subst' hhs, finsum_eq_single _ r]
      · rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl, PowerSeries.coeff_exp,
          smul_pow, ← pow_mul, mul_comm 2 r, Algebra.smul_def, Polynomial.smul_eq_C_mul,
          Polynomial.smul_eq_C_mul]
        have hC : algebraMap ℚ (Polynomial ℚ) (1 / (r.factorial : ℚ)) =
            Polynomial.C (1 / (r.factorial : ℚ)) := rfl
        rw [hC, Algebra.algebraMap_self, RingHom.id_apply, ← mul_assoc, ← map_mul]
        congr 2; ring
      · intro r' hr'
        rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow, ite_eq_right hr'.symm, smul_zero]
    -- Reindex `(r, s - r)` to `a = s - r` using `sum_range_reflect`
    have hsum_a :
        ∑ r ∈ range (s + 1),
          (PowerSeries.coeff r
              ((PowerSeries.exp (Polynomial ℚ)).subst
                (PowerSeries.C (-((t : ℚ) / 2) • Polynomial.X ^ 2) * PowerSeries.X)) *
            PowerSeries.coeff (s - r) (Ft_polyU t)).coeff m =
        ∑ a ∈ range (s + 1),
          ((-((t : ℚ) / 2)) ^ (s - a) / ((s - a).factorial : ℚ)) *
            (if 2 * (s - a) ≤ m then (PowerSeries.coeff a (Ft_polyU t)).coeff (m - 2 * (s - a)) else 0) := by
      rw [← Finset.sum_range_reflect (fun a =>
        ((-((t : ℚ) / 2)) ^ (s - a) / ((s - a).factorial : ℚ)) *
          (if 2 * (s - a) ≤ m then (PowerSeries.coeff a (Ft_polyU t)).coeff (m - 2 * (s - a)) else 0)) (s + 1)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsub1 : s + 1 - 1 - r = s - r := by omega
      have hsub2 : s - (s - r) = r := by omega
      rw [hsub1, hsub2, hexp_quad r, smul_mul_assoc, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      congr 1
      rw [Polynomial.coeff_X_pow_mul']
    dsimp only
    rw [hsum_a]
    split_ifs with hm
    · congr 1
      set δ := 2 * s - m
      -- Both sums agree because any term with `a > 2 * δ` or `a > s` or `2 * (s - a) > m` vanishes!
      have hsum_eq :
          ∑ a ∈ range (s + 1),
            ((-((t : ℚ) / 2)) ^ (s - a) / ((s - a).factorial : ℚ)) *
              (if 2 * (s - a) ≤ m then (PowerSeries.coeff a (Ft_polyU t)).coeff (m - 2 * (s - a)) else 0) =
          ∑ a ∈ range (2 * δ + 1),
            ((-((t : ℚ) / 2)) ^ (s - a) / ((s - a).factorial : ℚ)) *
              (if a ≤ s then ((t : ℚ) ^ ((a : ℤ) - (δ : ℕ))) * (cHat a δ).eval (t : ℚ) else 0) := by
        let f (a : ℕ) : ℚ :=
          ((-((t : ℚ) / 2)) ^ (s - a) / ((s - a).factorial : ℚ)) *
            (if a ≤ s then ((t : ℚ) ^ ((a : ℤ) - (δ : ℕ))) * (cHat a δ).eval (t : ℚ) else 0)
        have hLHS_f : ∀ a ∈ range (s + 1),
            ((-((t : ℚ) / 2)) ^ (s - a) / ((s - a).factorial : ℚ)) *
              (if 2 * (s - a) ≤ m then (PowerSeries.coeff a (Ft_polyU t)).coeff (m - 2 * (s - a)) else 0) = f a := by
          intro a ha
          have has : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          dsimp only [f]
          rw [ite_eq_left has]
          congr 1
          by_cases h2sa : 2 * (s - a) ≤ m
          · rw [ite_eq_left h2sa, coeff_Ft_polyU_eq_cHat t a (m - 2 * (s - a)) ht]
            have hle_2a : m - 2 * (s - a) ≤ 2 * a := by omega
            have hδ_eq : 2 * a - (m - 2 * (s - a)) = δ := by omega
            rw [ite_eq_left hle_2a, hδ_eq]
          · rw [ite_eq_right h2sa]
            have hlt_half : 2 * a < δ := by omega
            rw [cHat_eq_zero_of_lt_half a δ hlt_half, Polynomial.eval_zero, mul_zero]
        rw [Finset.sum_congr rfl hLHS_f]
        have hf0 : ∀ a, (s < a ∨ 2 * δ < a) → f a = 0 := by
          intro a h
          dsimp only [f]
          rcases h with h1 | h2
          · rw [ite_eq_right (by omega), mul_zero]
          · rw [cHat_eq_zero_of_two_mul_lt a δ h2, Polynomial.eval_zero, mul_zero]
            split_ifs <;> simp
        -- Both ranges contain `range (min s (2 * δ) + 1)` and vanish outside it!
        have h1 : ∑ a ∈ range (s + 1), f a = ∑ a ∈ range (min s (2 * δ) + 1), f a := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun a _ hnot => ?_
          rw [Finset.mem_range, not_lt] at hnot
          exact hf0 a (by omega)
        have h2 : ∑ a ∈ range (2 * δ + 1), f a = ∑ a ∈ range (min s (2 * δ) + 1), f a := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun a _ hnot => ?_
          rw [Finset.mem_range, not_lt] at hnot
          exact hf0 a (by omega)
        rw [h1, h2]
      exact hsum_eq
    · -- `m > 2 * s`: every term vanishes because `m - 2 * (s - a) > 2 * a`!
      have hzero :
          ∑ a ∈ range (s + 1),
            ((-((t : ℚ) / 2)) ^ (s - a) / ((s - a).factorial : ℚ)) *
              (if 2 * (s - a) ≤ m then (PowerSeries.coeff a (Ft_polyU t)).coeff (m - 2 * (s - a)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have has : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        split_ifs with h2sa
        · rw [coeff_Ft_polyU_eq_cHat t a (m - 2 * (s - a)) ht, ite_eq_right (by omega), mul_zero]
        · rw [mul_zero]
      rw [hzero, mul_zero]
  -- Now apply `(shiftDeriv t)^[s + t - 1]` and extract `[x^{2s - k}]`
  rw [iterate_shiftDeriv_eq_sum (t : ℚ) (s + t - 1) Gblock, Polynomial.finsetSum_coeff]
  simp_rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_iterate_derivative_poly]
  -- Restrict `d ∈ range (s + t)` to `d ≤ k` (since `2s - k + d ≤ 2s ↔ d ≤ k`), then reindex `δ = k - d`!
  have hsum_d :
      ∑ d ∈ range (s + t - 1 + 1),
        (Nat.choose (s + t - 1) d : ℚ) * (t : ℚ) ^ (s + t - 1 - d) *
          ((Nat.descFactorial (2 * s - k + d) d : ℚ) * Gblock.coeff (2 * s - k + d)) =
      ∑ δ ∈ range (k + 1),
        (Nat.choose (s + t - 1) (k - δ) : ℚ) * (t : ℚ) ^ (s + t - 1 - (k - δ)) *
          ((Nat.descFactorial (2 * s - δ) (k - δ) : ℚ) * Gblock.coeff (2 * s - δ)) := by
    let term (d : ℕ) : ℚ :=
      (Nat.choose (s + t - 1) d : ℚ) * (t : ℚ) ^ (s + t - 1 - d) *
        ((Nat.descFactorial (2 * s - k + d) d : ℚ) * Gblock.coeff (2 * s - k + d))
    have hvan : ∀ d, (k < d ∨ s + t - 1 < d) → term d = 0 := by
      intro d h
      dsimp only [term]
      rcases h with h1 | h2
      · rw [hGblock_coeff (2 * s - k + d), ite_eq_right (by omega), mul_zero, mul_zero]
      · rw [Nat.choose_eq_zero_of_lt h2, Nat.cast_zero, zero_mul, zero_mul]
    have h1 : ∑ d ∈ range (s + t - 1 + 1), term d = ∑ d ∈ range (min (s + t - 1) k + 1), term d := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hnot => ?_
      rw [Finset.mem_range, not_lt] at hnot
      exact hvan d (by omega)
    have h2 : ∑ d ∈ range (k + 1), term d = ∑ d ∈ range (min (s + t - 1) k + 1), term d := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hnot => ?_
      rw [Finset.mem_range, not_lt] at hnot
      exact hvan d (by omega)
    rw [h1, ← h2, ← Finset.sum_range_reflect term (k + 1)]
    refine Finset.sum_congr rfl fun δ hδ => ?_
    have hδ' : δ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hδ)
    have hsub1 : k + 1 - 1 - δ = k - δ := by omega
    have hsub2 : 2 * s - k + (k - δ) = 2 * s - δ := by omega
    dsimp only [term]
    rw [hsub1, hsub2]
  rw [hsum_d]
  -- Expand RHS `unshiftedScale k s t * evalNat (R_poly k) s t` and match term-by-term!
  unfold R_poly evalNat
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  have hδ' : δ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hδ)
  rw [hGblock_coeff (2 * s - δ), ite_eq_left (by omega)]
  have h2sδ : 2 * s - (2 * s - δ) = δ := by omega
  rw [h2sδ]
  simp only [map_mul, map_sum, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  -- Match `chooseMvAt (s + t - 1) (k - δ)` and `fallingMvAt (2s - δ) (k - δ)`
  have hchoose :
      MvPolynomial.eval ![((s : ℚ)), ((t : ℚ))]
        (chooseMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ)) =
      (Nat.choose (s + t - 1) (k - δ) : ℚ) := by
    unfold chooseMvAt
    rw [map_mul, MvPolynomial.eval_C]
    have hfe := evalNat_fallingMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ) s t
    unfold evalNat at hfe
    rw [hfe]
    have hval : MvPolynomial.eval ![((s : ℚ)), ((t : ℚ))] (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) =
        ((s + t - 1 : ℕ) : ℚ) := by
      simp only [map_sub, map_add, MvPolynomial.eval_X, map_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have : 1 ≤ s + t := by omega
      rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
    rw [hval, descPochhammer_eval_eq_descFactorial, Nat.cast_choose_eq_descPochhammer_div,
      descPochhammer_eval_eq_descFactorial]
    ring
  have hfall :
      MvPolynomial.eval ![((s : ℚ)), ((t : ℚ))]
        (fallingMvAt (2 * MvPolynomial.X 0 - MvPolynomial.C (δ : ℚ)) (k - δ)) =
      (Nat.descFactorial (2 * s - δ) (k - δ) : ℚ) := by
    have hfe := evalNat_fallingMvAt (2 * MvPolynomial.X 0 - MvPolynomial.C (δ : ℚ)) (k - δ) s t
    unfold evalNat at hfe
    rw [hfe]
    have hval : MvPolynomial.eval ![((s : ℚ)), ((t : ℚ))]
        (2 * MvPolynomial.X 0 - MvPolynomial.C (δ : ℚ)) = ((2 * s - δ : ℕ) : ℚ) := by
      simp only [map_sub, map_mul, map_ofNat, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Matrix.cons_val_zero]
      have : δ ≤ 2 * s := by omega
      rw [Nat.cast_sub this, Nat.cast_mul, Nat.cast_ofNat]
    rw [hval, descPochhammer_eval_eq_descFactorial]
  rw [hchoose, hfall]
  -- Now match the inner `a`-sum!
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hfall_a : MvPolynomial.eval ![((s : ℚ)), ((t : ℚ))] (fallingMv 0 a) =
      (Nat.descFactorial s a : ℚ) := by
    have h := evalNat_fallingMv 0 a s t
    unfold evalNat at h
    rw [h, ite_eq_left rfl, descPochhammer_eval_eq_descFactorial]
  have haeval_cHat : MvPolynomial.eval ![((s : ℚ)), ((t : ℚ))]
      (Polynomial.aeval (MvPolynomial.X 1) (cHat a δ)) = (cHat a δ).eval (t : ℚ) := by
    induction (cHat a δ) using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial m c => simp
  rw [hfall_a, haeval_cHat]
  by_cases has : a ≤ s
  · rw [ite_eq_left has]
    by_cases hchoose0 : k - δ ≤ s + t - 1
    · -- All integer powers of `t` and factorials match cleanly!
      have ht0 : (t : ℚ) ≠ 0 := by positivity
      have h2s : (2 : ℚ) ^ s ≠ 0 := by positivity
      have hsf : (s.factorial : ℚ) ≠ 0 := by positivity
      have htf : (t.factorial : ℚ) ≠ 0 := by positivity
      have hsaf : ((s - a).factorial : ℚ) ≠ 0 := by positivity
      have hdesc : (Nat.descFactorial s a : ℚ) * ((s - a).factorial : ℚ) = (s.factorial : ℚ) := by
        have hnat : Nat.descFactorial s a * (s - a).factorial = s.factorial := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm a.factorial,
            Nat.choose_mul_factorial_mul_factorial has]
        exact_mod_cast hnat
      have hdesc_nz : (Nat.descFactorial s a : ℚ) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hdesc
        exact hsf hdesc.symm
      have hsign : (-((t : ℚ) / 2)) ^ (s - a) =
          ((-1 : ℚ) ^ (s - a)) * ((t : ℚ) ^ (s - a)) / ((2 : ℚ) ^ (s - a)) := by
        rw [← neg_div, div_pow, neg_eq_neg_one_mul, mul_pow]
      have hsign2 : (-1 : ℚ) ^ s * (-2 : ℚ) ^ a = (-1 : ℚ) ^ (s - a) * (2 : ℚ) ^ a := by
        have h1 : (-2 : ℚ) ^ a = (-1 : ℚ) ^ a * (2 : ℚ) ^ a := by
          rw [← mul_pow]; ring
        have h2 : (-1 : ℚ) ^ s * (-1 : ℚ) ^ a = (-1 : ℚ) ^ (s - a) := by
          have hs' : s = (s - a) + a := by omega
          calc
            (-1 : ℚ) ^ s * (-1 : ℚ) ^ a
              = ((-1 : ℚ) ^ (s - a) * (-1 : ℚ) ^ a) * (-1 : ℚ) ^ a := by
                  conv_lhs => rw [hs', pow_add]
            _ = (-1 : ℚ) ^ (s - a) * ((-1 : ℚ) * (-1 : ℚ)) ^ a := by rw [mul_assoc, ← mul_pow]
            _ = (-1 : ℚ) ^ (s - a) := by norm_num
        rw [h1, ← mul_assoc, h2]
      have h2pow : (2 : ℚ) ^ s = (2 : ℚ) ^ (s - a) * (2 : ℚ) ^ a := by
        rw [← pow_add, Nat.sub_add_cancel has]
      have htpow :
          (t : ℚ) ^ (s + t - 1 - (k - δ)) * (t : ℚ) ^ (t - 1) * (t : ℚ) ^ (s - a) *
            (t : ℚ) ^ ((a : ℤ) - (δ : ℕ)) =
          (t : ℚ) ^ ((2 * s + 2 * t : ℤ) - 2 * k - 2) * (t : ℚ) ^ k := by
        rw [← zpow_natCast (t : ℚ) (s + t - 1 - (k - δ)),
          ← zpow_natCast (t : ℚ) (t - 1), ← zpow_natCast (t : ℚ) (s - a),
          ← zpow_natCast (t : ℚ) k, ← zpow_add₀ ht0, ← zpow_add₀ ht0, ← zpow_add₀ ht0,
          ← zpow_add₀ ht0]
        congr 1
        omega
      unfold unshiftedScale
      rw [hsign]
      have hmul_eq :
          (t : ℚ) ^ (s + t - 1 - (k - δ)) * ((t : ℚ) ^ (t - 1) / (t.factorial : ℚ)) *
            (((-1 : ℚ) ^ (s - a) * (t : ℚ) ^ (s - a) / (2 : ℚ) ^ (s - a) / ((s - a).factorial : ℚ)) *
              ((t : ℚ) ^ ((a : ℤ) - (δ : ℕ)))) =
          ((-1 : ℚ) ^ s * (t : ℚ) ^ ((2 * s + 2 * t : ℤ) - 2 * k - 2) /
            ((2 : ℚ) ^ s * (s.factorial : ℚ) * (t.factorial : ℚ))) *
            ((-2 : ℚ) ^ a * (Nat.descFactorial s a : ℚ) * (t : ℚ) ^ k) := by
        rw [h2pow, ← hdesc]
        have h2a : (2 : ℚ) ^ a ≠ 0 := by positivity
        have h2sa : (2 : ℚ) ^ (s - a) ≠ 0 := by positivity
        field_simp [htf, h2a, h2sa, hsaf, hdesc_nz]
        calc
          (t : ℚ) ^ (s + t - 1 - (k - δ)) * (t : ℚ) ^ (t - 1) * (-1 : ℚ) ^ (s - a) *
              (t : ℚ) ^ (s - a) * (t : ℚ) ^ ((a : ℤ) - (δ : ℕ)) * (2 : ℚ) ^ a
            = ((-1 : ℚ) ^ (s - a) * (2 : ℚ) ^ a) *
                ((t : ℚ) ^ (s + t - 1 - (k - δ)) * (t : ℚ) ^ (t - 1) * (t : ℚ) ^ (s - a) *
                  (t : ℚ) ^ ((a : ℤ) - (δ : ℕ))) := by ring
          _ = ((-1 : ℚ) ^ s * (-2 : ℚ) ^ a) *
                ((t : ℚ) ^ ((2 * s + 2 * t : ℤ) - 2 * k - 2) * (t : ℚ) ^ k) := by
                rw [← hsign2, htpow]
          _ = _ := by ring
      calc
        ((Nat.choose (s + t - 1) (k - δ) : ℚ) * (t : ℚ) ^ (s + t - 1 - (k - δ)) *
            ((Nat.descFactorial (2 * s - δ) (k - δ) : ℚ) *
              (((t : ℚ) ^ (t - 1) / (t.factorial : ℚ)) *
                (((-1 : ℚ) ^ (s - a) * (t : ℚ) ^ (s - a) / (2 : ℚ) ^ (s - a) / ((s - a).factorial : ℚ)) *
                  ((t : ℚ) ^ ((a : ℤ) - (δ : ℕ)) * (cHat a δ).eval (t : ℚ))))))
          = (Nat.choose (s + t - 1) (k - δ) : ℚ) * (Nat.descFactorial (2 * s - δ) (k - δ) : ℚ) *
              (cHat a δ).eval (t : ℚ) *
              ((t : ℚ) ^ (s + t - 1 - (k - δ)) * ((t : ℚ) ^ (t - 1) / (t.factorial : ℚ)) *
                (((-1 : ℚ) ^ (s - a) * (t : ℚ) ^ (s - a) / (2 : ℚ) ^ (s - a) / ((s - a).factorial : ℚ)) *
                  ((t : ℚ) ^ ((a : ℤ) - (δ : ℕ))))) := by ring
        _ = (Nat.choose (s + t - 1) (k - δ) : ℚ) * (Nat.descFactorial (2 * s - δ) (k - δ) : ℚ) *
              (cHat a δ).eval (t : ℚ) *
              (((-1 : ℚ) ^ s * (t : ℚ) ^ ((2 * s + 2 * t : ℤ) - 2 * k - 2) /
                ((2 : ℚ) ^ s * (s.factorial : ℚ) * (t.factorial : ℚ))) *
                ((-2 : ℚ) ^ a * (Nat.descFactorial s a : ℚ) * (t : ℚ) ^ k)) := by rw [hmul_eq]
        _ = _ := by ring
    · -- `s + t - 1 < k - δ`: `Nat.choose (s + t - 1) (k - δ) = 0` kills both sides!
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      ring
  · -- `s < a`: `Nat.descFactorial s a = 0` kills RHS and `ite_eq_right has` kills LHS!
    have hda0 : Nat.descFactorial s a = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [ite_eq_right has, hda0, Nat.cast_zero]
    ring

end ReaddyModuli
