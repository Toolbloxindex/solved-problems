module

public import ReaddyModuli.DefectGrading
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic

@[expose] public section

namespace ReaddyModuli

open Finset PowerSeries MvPolynomial

/-! ## Section 1: Explicit Univariate Extractors and Bivariate Grid-Vanishing Lemma -/

/-- Explicit univariate coefficient extractor `[s^n] P(s, t) ∈ ℚ[t]`. -/
noncomputable def coeffS (n : ℕ) (P : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ :=
  ∑ d ∈ P.support, if d 0 = n then Polynomial.monomial (d 1) (P.coeff d) else 0

/-- Explicit univariate coefficient extractor `[t^n] P(s, t) ∈ ℚ[s]`. -/
noncomputable def coeffT (n : ℕ) (P : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ :=
  ∑ d ∈ P.support, if d 1 = n then Polynomial.monomial (d 0) (P.coeff d) else 0

theorem coeff_coeffS (n m : ℕ) (P : MvPolynomial (Fin 2) ℚ) :
    (coeffS n P).coeff m = P.coeff (Finsupp.single 0 n + Finsupp.single 1 m) := by
  unfold coeffS
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ d : Fin 2 →₀ ℕ,
      (if d 0 = n then Polynomial.monomial (d 1) (P.coeff d) else 0).coeff m =
      if d = Finsupp.single 0 n + Finsupp.single 1 m then P.coeff d else 0 := by
    intro d
    split_ifs with h1 h2 h2
    · subst h2; simp
    · rw [Polynomial.coeff_monomial_apply]
      have hne : d 1 ≠ m := by
        intro hm
        apply h2
        ext i; fin_cases i
        · simpa using h1
        · simpa using hm
      rw [ite_eq_right hne]
    · subst h2; simp at h1
    · simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hmem).symm

theorem coeff_coeffT (n m : ℕ) (P : MvPolynomial (Fin 2) ℚ) :
    (coeffT n P).coeff m = P.coeff (Finsupp.single 0 m + Finsupp.single 1 n) := by
  unfold coeffT
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ d : Fin 2 →₀ ℕ,
      (if d 1 = n then Polynomial.monomial (d 0) (P.coeff d) else 0).coeff m =
      if d = Finsupp.single 0 m + Finsupp.single 1 n then P.coeff d else 0 := by
    intro d
    split_ifs with h1 h2 h2
    · subst h2; simp
    · rw [Polynomial.coeff_monomial_apply]
      have hne : d 0 ≠ m := by
        intro hm
        apply h2
        ext i; fin_cases i
        · simpa using hm
        · simpa using h1
      rw [ite_eq_right hne]
    · subst h2; simp at h1
    · simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hmem).symm

theorem coeffS_add (n : ℕ) (P Q : MvPolynomial (Fin 2) ℚ) :
    coeffS n (P + Q) = coeffS n P + coeffS n Q := by
  apply poly_ext; intro m
  simp [coeff_coeffS]

theorem coeffS_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → MvPolynomial (Fin 2) ℚ) :
    coeffS n (∑ i ∈ s, f i) = ∑ i ∈ s, coeffS n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => apply poly_ext; intro m; simp [coeff_coeffS]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeffS_add, ih]

theorem coeffT_add (n : ℕ) (P Q : MvPolynomial (Fin 2) ℚ) :
    coeffT n (P + Q) = coeffT n P + coeffT n Q := by
  apply poly_ext; intro m
  simp [coeff_coeffT]

theorem coeffT_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → MvPolynomial (Fin 2) ℚ) :
    coeffT n (∑ i ∈ s, f i) = ∑ i ∈ s, coeffT n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => apply poly_ext; intro m; simp [coeff_coeffT]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeffT_add, ih]

/-- Specialization homomorphism `X 0 ↦ a, X 1 ↦ X` from `ℚ[s, t]` to `ℚ[t]`. -/
noncomputable def evalS (a : ℚ) : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C a, Polynomial.X]

/-- Specialization homomorphism `X 0 ↦ X, X 1 ↦ b` from `ℚ[s, t]` to `ℚ[s]`. -/
noncomputable def evalT (b : ℚ) : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C b]

theorem eval_evalS (a b : ℚ) (P : MvPolynomial (Fin 2) ℚ) :
    (evalS a P).eval b = MvPolynomial.eval ![a, b] P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [evalS]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hp]
    fin_cases i <;> simp [evalS]

theorem eval_evalT (a b : ℚ) (P : MvPolynomial (Fin 2) ℚ) :
    (evalT b P).eval a = MvPolynomial.eval ![a, b] P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [evalT]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hp]
    fin_cases i <;> simp [evalT]

theorem coeff_evalS_eq_eval_coeffT (a : ℚ) (n : ℕ) (P : MvPolynomial (Fin 2) ℚ) :
    (evalS a P).coeff n = (coeffT n P).eval a := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have hmon : evalS a (MvPolynomial.monomial d c) =
        Polynomial.C (c * a ^ (d 0)) * Polynomial.X ^ (d 1) := by
      unfold evalS
      rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp [map_mul, map_pow]
      ring
    have hct : coeffT n (MvPolynomial.monomial d c) =
        if d 1 = n then Polynomial.monomial (d 0) c else 0 := by
      apply poly_ext; intro m
      rw [coeff_coeffT, MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 h2
      · rw [Polynomial.coeff_monomial_apply, ite_eq_left (by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h1; simpa using this)]
      · have : d 1 = n := by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h1; simpa using this
        exact absurd this h2
      · rw [Polynomial.coeff_monomial_apply, ite_eq_right]
        intro hm; apply h1
        ext i; fin_cases i <;> simp [hm, h2]
      · simp
    rw [hmon, Polynomial.coeff_C_mul_X_pow, hct]
    split_ifs with h1 h2 h2
    · simp
    · omega
    · omega
    · simp
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, coeffT_add, Polynomial.eval_add, hp, hq]

theorem coeff_evalT_eq_eval_coeffS (b : ℕ) (n : ℕ) (P : MvPolynomial (Fin 2) ℚ) :
    (evalT (b : ℚ) P).coeff n = (coeffS n P).eval (b : ℚ) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have hmon : evalT (b : ℚ) (MvPolynomial.monomial d c) =
        Polynomial.C (c * (b : ℚ) ^ (d 1)) * Polynomial.X ^ (d 0) := by
      unfold evalT
      rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp [map_mul, map_pow]
      ring
    have hcs : coeffS n (MvPolynomial.monomial d c) =
        if d 0 = n then Polynomial.monomial (d 1) c else 0 := by
      apply poly_ext; intro m
      rw [coeff_coeffS, MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 h2
      · rw [Polynomial.coeff_monomial_apply, ite_eq_left (by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h1; simpa using this)]
      · have : d 0 = n := by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h1; simpa using this
        exact absurd this h2
      · rw [Polynomial.coeff_monomial_apply, ite_eq_right]
        intro hm; apply h1
        ext i; fin_cases i <;> simp [hm, h2]
      · simp
    rw [hmon, Polynomial.coeff_C_mul_X_pow, hcs]
    split_ifs with h1 h2 h2
    · simp
    · omega
    · omega
    · simp
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, coeffS_add, Polynomial.eval_add, hp, hq]

/-- A univariate rational polynomial vanishing on all natural numbers `n ≥ n0` is zero. -/
theorem poly_eq_zero_of_eval_nat_ge {p : Polynomial ℚ} {n0 : ℕ}
    (h : ∀ n : ℕ, n0 ≤ n → p.eval (n : ℚ) = 0) : p = 0 := by
  by_contra hp
  set S : Finset ℚ := (Finset.Icc n0 (n0 + p.natDegree)).image (Nat.cast : ℕ → ℚ)
  have hcard : S.card = p.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    omega
  have hsub : S.val ⊆ p.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    rcases hx with ⟨n, hn, rfl⟩
    rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    exact h n (Finset.mem_Icc.mp hn).1
  have hle : S.card ≤ p.roots.card := by
    have hnd : S.val.Nodup := S.nodup
    exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hsub)
  have hdeg := Polynomial.card_roots' p
  omega

/-- Bivariate grid-vanishing lemma: any `P ∈ ℚ[s, t]` vanishing on `{s ≥ s0} × {t ≥ t0}` is zero. -/
theorem mvPoly_eq_zero_of_vanish_grid {P : MvPolynomial (Fin 2) ℚ} (s0 t0 : ℕ)
    (h : ∀ s t : ℕ, s0 ≤ s → t0 ≤ t → evalNat P s t = 0) : P = 0 := by
  have hevalS0 : ∀ s : ℕ, s0 ≤ s → evalS (s : ℚ) P = 0 := by
    intro s hs
    apply poly_eq_zero_of_eval_nat_ge (n0 := t0)
    intro t ht
    rw [eval_evalS]
    exact h s t hs ht
  have hcoeffT0 : ∀ n : ℕ, coeffT n P = 0 := by
    intro n
    apply poly_eq_zero_of_eval_nat_ge (n0 := s0)
    intro s hs
    rw [← coeff_evalS_eq_eval_coeffT, hevalS0 s hs, Polynomial.coeff_zero]
  apply MvPolynomial.ext; intro d
  have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
    ext i; fin_cases i <;> simp
  rw [hd, ← coeff_coeffT (d 1) (d 0) P, hcoeffT0 (d 1), Polynomial.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

/-- Theorem 1 (main identity and uniqueness). -/
theorem positive_replacement_exists_unique (k : ℕ) :
    ∃! R : MvPolynomial (Fin 2) ℚ,
      ∀ s t : ℕ, 1 ≤ t → k ≤ 2 * s →
        HasExpPolyCoeff (fSeries (s + t - 1)) (2 * s - k) t
          (unshiftedScale k s t * evalNat R s t) := by
  refine ⟨R_poly k, fun s t ht hs => R_poly_hasExpPolyCoeff k s t ht hs, ?_⟩
  intro R' hR'
  suffices h0 : R' - R_poly k = 0 from sub_eq_zero.mp h0
  apply mvPoly_eq_zero_of_vanish_grid k 1
  intro s t hs ht
  have h2s : k ≤ 2 * s := by omega
  have heq := (hR' s t ht h2s).unique (R_poly_hasExpPolyCoeff k s t ht h2s)
  have hscale : unshiftedScale k s t ≠ 0 := by
    unfold unshiftedScale
    have ht0 : (t : ℚ) ≠ 0 := by positivity
    have hnum : ((-1 : ℚ) ^ s) * ((t : ℚ) ^ ((2 * s + 2 * t : ℤ) - 2 * k - 2)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero s (by norm_num)) (zpow_ne_zero _ ht0)
    have hden : ((2 : ℚ) ^ s) * (s.factorial : ℚ) * (t.factorial : ℚ) ≠ 0 := by positivity
    exact div_ne_zero hnum hden
  have hval : evalNat R' s t = evalNat (R_poly k) s t := mul_left_cancel₀ hscale heq
  unfold evalNat at hval ⊢
  rw [map_sub, hval, sub_self]

/-! ## Section 2: Exact Divisibility (`Theorem 1(b)`) -/

private theorem coeff_aeval_X0_mul_X1_pow (q : Polynomial ℚ) (n : ℕ) (d : Fin 2 →₀ ℕ) :
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) q *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ n).coeff d =
    if d 1 = n then q.coeff (d 0) else 0 := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hp₁, hp₂]
    split_ifs <;> simp
  | monomial k c =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    have hmon : MvPolynomial.C c * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ k *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ n =
        MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 n) c := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
        Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
      ring
    rw [hmon, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial_apply]
    by_cases h2 : d 1 = n
    · rw [ite_eq_left h2]
      by_cases h3 : k = d 0
      · have h1 : Finsupp.single 0 k + Finsupp.single 1 n = d := by
          ext i; fin_cases i <;> simp [h2, h3]
        rw [ite_eq_left h1, ite_eq_left h3]
      · have h1 : Finsupp.single 0 k + Finsupp.single 1 n ≠ d := by
          intro heq
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          simp at this
          exact h3 this
        rw [ite_eq_right h1, ite_eq_right h3]
    · rw [ite_eq_right h2]
      have h1 : Finsupp.single 0 k + Finsupp.single 1 n ≠ d := by
        intro heq
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp at this
        exact h2 this.symm
      rw [ite_eq_right h1]

/-- Factor theorem in `ℚ[s, t]`: if `evalS a P = 0`, then `(X 0 - C a) ∣ P`. -/
private theorem X0_sub_C_dvd_of_evalS_eq_zero {P : MvPolynomial (Fin 2) ℚ} {a : ℚ}
    (h : evalS a P = 0) : (MvPolynomial.X 0 - MvPolynomial.C a) ∣ P := by
  have hdvd_coeff : ∀ n : ℕ, (Polynomial.X - Polynomial.C a) ∣ coeffT n P := by
    intro n
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, ← coeff_evalS_eq_eval_coeffT, h,
      Polynomial.coeff_zero]
  let N := P.totalDegree
  let Q : MvPolynomial (Fin 2) ℚ :=
    ∑ n ∈ range (N + 1),
      Polynomial.aeval (MvPolynomial.X 0) (coeffT n P / (Polynomial.X - Polynomial.C a)) *
        (MvPolynomial.X 1) ^ n
  refine ⟨Q, ?_⟩
  have hsum_P : P = ∑ n ∈ range (N + 1),
      Polynomial.aeval (MvPolynomial.X 0) (coeffT n P) * (MvPolynomial.X 1) ^ n := by
    apply MvPolynomial.ext; intro d
    conv_rhs => rw [← MvPolynomial.lcoeff_apply (R := ℚ), map_sum]
    simp_rw [MvPolynomial.lcoeff_apply, coeff_aeval_X0_mul_X1_pow]
    by_cases hd1 : d 1 < N + 1
    · rw [Finset.sum_eq_single (d 1)]
      · rw [ite_eq_left rfl, coeff_coeffT]
        congr 1; ext i; fin_cases i <;> simp
      · intro n _ hne; rw [ite_eq_right hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hd1) hnot
    · have hP0 : P.coeff d = 0 := by
        by_contra hnz
        have hmem : d ∈ P.support := MvPolynomial.mem_support_iff.mpr hnz
        have hle : d 1 ≤ P.totalDegree := by
          calc
            d 1 ≤ d 0 + d 1 := Nat.le_add_left _ _
            _ = d.sum fun _ e => e := by
              rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
            _ ≤ P.totalDegree := Finset.le_sup (f := fun s => s.sum fun _ e => e) hmem
        omega
      rw [hP0]
      symm
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [Finset.mem_range] at hn
      rw [ite_eq_right (by omega)]
  rw [hsum_P]
  dsimp only [Q]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_assoc]
  congr 1
  have hmul : (Polynomial.X - Polynomial.C a) * (coeffT n P / (Polynomial.X - Polynomial.C a)) =
      coeffT n P := EuclideanDomain.mul_div_cancel' (Polynomial.X_sub_C_ne_zero a) (hdvd_coeff n)
  have haeval := congrArg (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)) hmul
  simpa [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq] using
    haeval.symm

private theorem evalS_fallingMvAt_const (a : ℚ) (L : MvPolynomial (Fin 2) ℚ) (c : ℚ)
    (hL : evalS a L = Polynomial.C c) (m : ℕ) :
    evalS a (fallingMvAt L m) = Polynomial.C ((descPochhammer ℚ m).eval c) := by
  unfold fallingMvAt
  induction m with
  | zero => simp [evalS]
  | succ r ihr =>
    rw [descPochhammer_succ_right, map_mul, map_sub, Polynomial.aeval_X, map_natCast,
      map_mul, map_sub, map_natCast, ihr, hL,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
      ← Polynomial.C_eq_natCast, ← map_sub, ← map_mul]

/-- Inductively lift vanishing at `s = 0, 1, ..., m - 1` to divisibility by `fallingMv 0 m`. -/
private theorem fallingMv_dvd_of_evalS_zero {P : MvPolynomial (Fin 2) ℚ} (m : ℕ)
    (h : ∀ s0 < m, evalS (s0 : ℚ) P = 0) : fallingMv 0 m ∣ P := by
  induction m with
  | zero =>
    simp [fallingMv]
  | succ m ih =>
    obtain ⟨Q, hQ⟩ := ih (fun s0 hs0 => h s0 (Nat.lt_succ_of_lt hs0))
    have hQm : evalS (m : ℚ) Q = 0 := by
      have hm := h m (Nat.lt_succ_self m)
      rw [hQ, map_mul] at hm
      have hfm : evalS (m : ℚ) (fallingMv 0 m) = Polynomial.C ((m.factorial : ℚ)) := by
        have h1 := evalS_fallingMvAt_const (m : ℚ) (MvPolynomial.X 0) (m : ℚ) (by simp [evalS]) m
        change evalS (m : ℚ) (fallingMv 0 m) = _ at h1
        rw [h1, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]
      rw [hfm] at hm
      have hCnz : Polynomial.C (m.factorial : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr (by positivity)
      exact (mul_eq_zero.mp hm).resolve_left hCnz
    obtain ⟨R, hR⟩ := X0_sub_C_dvd_of_evalS_eq_zero hQm
    refine ⟨R, ?_⟩
    rw [hQ, hR, ← mul_assoc]
    congr 1
    unfold fallingMv
    rw [descPochhammer_succ_right, map_mul, map_sub, Polynomial.aeval_X, map_natCast]
    simp

/-- Theorem 1(b): exact divisibility `s^{\underline{⌈k/2⌉}} ∣ R_poly k` and `t^k ∣ R_poly k`. -/
theorem R_poly_dvd (k : ℕ) :
    fallingMv 0 ((k + 1) / 2) ∣ R_poly k ∧ (MvPolynomial.X 1) ^ k ∣ R_poly k := by
  constructor
  · apply fallingMv_dvd_of_evalS_zero
    intro s0 hs0
    have h2s0 : 2 * s0 < k := by omega
    unfold R_poly
    rw [map_sum]
    refine Finset.sum_eq_zero fun δ hδ => ?_
    have hδ' : δ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hδ)
    rw [map_mul, map_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_mul, map_mul, map_mul]
    by_cases ha : s0 < a
    · have hf0 : evalS (s0 : ℚ) (fallingMv 0 a) = 0 := by
        have h1 := evalS_fallingMvAt_const (s0 : ℚ) (MvPolynomial.X 0) (s0 : ℚ) (by simp [evalS]) a
        change evalS (s0 : ℚ) (fallingMv 0 a) = _ at h1
        rw [h1, descPochhammer_eval_natCast_of_lt ha, map_zero]
      rw [hf0]
      ring
    · by_cases h2a : 2 * a < δ
      · rw [cHat_eq_zero_of_lt_half a δ h2a, map_zero, map_zero]
        ring
      · have hδ_le : δ ≤ 2 * s0 := by omega
        have hlt : 2 * s0 - δ < k - δ := by omega
        have hf0 : evalS (s0 : ℚ)
            (fallingMvAt (2 * MvPolynomial.X 0 - MvPolynomial.C (δ : ℚ)) (k - δ)) = 0 := by
          have hval : evalS (s0 : ℚ) (2 * MvPolynomial.X 0 - MvPolynomial.C (δ : ℚ)) =
              Polynomial.C ((2 * s0 - δ : ℕ) : ℚ) := by
            simp only [evalS, map_sub, map_mul, map_ofNat, MvPolynomial.eval₂Hom_X',
              MvPolynomial.eval₂Hom_C, Matrix.cons_val_zero]
            rw [Nat.cast_sub hδ_le, Nat.cast_mul, Nat.cast_ofNat, map_sub, map_mul, map_ofNat]
          rw [evalS_fallingMvAt_const (s0 : ℚ) _ _ hval (k - δ),
            descPochhammer_eval_natCast_of_lt hlt, map_zero]
        rw [hf0]
        ring
  · -- `(X 1)^k ∣ R_poly k` directly by factoring `(X 1)^k` out of the master sum!
    refine ⟨∑ δ ∈ range (k + 1),
      chooseMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ) *
        fallingMvAt (2 * MvPolynomial.X 0 - MvPolynomial.C (δ : ℚ)) (k - δ) *
        ∑ a ∈ range (2 * δ + 1),
          MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a *
            Polynomial.aeval (MvPolynomial.X 1) (cHat a δ), ?_⟩
    unfold R_poly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring

/-! ## Section 3: Three Multiplicative Projections on `FHat` -/

/-- Projection 1: Top total-degree bound `a + r ≤ 2δ` on `PowerSeries DefectCoeff`. -/
def TopBounded (S : PowerSeries DefectCoeff) : Prop :=
  ∀ δ a r : ℕ, 2 * δ < a + r → ((PowerSeries.coeff δ S).coeff a).coeff r = 0

/-- Top total-degree projection `((ℚ[t])[u])[[w]] → (ℚ[u])[[w]]` picking `[t^{2δ - a}]`. -/
noncomputable def topProj (S : PowerSeries DefectCoeff) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun δ =>
    ∑ a ∈ range (2 * δ + 1),
      Polynomial.monomial a (((PowerSeries.coeff δ S).coeff a).coeff (2 * δ - a))

private theorem coeff_topProj (S : PowerSeries DefectCoeff) (δ a : ℕ) :
    (PowerSeries.coeff δ (topProj S)).coeff a =
      if a ≤ 2 * δ then ((PowerSeries.coeff δ S).coeff a).coeff (2 * δ - a) else 0 := by
  simp only [topProj, PowerSeries.coeff_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    simp [show b ≠ a by omega]

private theorem topBounded_one : TopBounded (1 : PowerSeries DefectCoeff) := by
  intro δ a r h
  rw [PowerSeries.coeff_one]
  split_ifs with hδ
  · subst hδ
    rw [Polynomial.coeff_one]
    split_ifs with ha
    · subst ha
      rw [Polynomial.coeff_one]
      split_ifs with hr
      · subst hr; omega
      · rfl
    · simp
  · simp

private theorem topProj_one : topProj (1 : PowerSeries DefectCoeff) = 1 := by
  apply PowerSeries.ext; intro δ
  apply poly_ext; intro a
  rw [coeff_topProj, PowerSeries.coeff_one, PowerSeries.coeff_one]
  split_ifs with h1 h2 h2
  · subst h2; simp [show a = 0 by omega]
  · simp
  · subst h2; rw [Polynomial.coeff_one, ite_eq_right (by omega)]
  · simp

private theorem topBounded_mul {S₁ S₂ : PowerSeries DefectCoeff}
    (h₁ : TopBounded S₁) (h₂ : TopBounded S₂) :
    TopBounded (S₁ * S₂) ∧ topProj (S₁ * S₂) = topProj S₁ * topProj S₂ := by
  constructor
  · intro δ a r h
    rw [PowerSeries.coeff_mul, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun δp hδp => ?_
    have hδ : δp.1 + δp.2 = δ := Finset.HasAntidiagonal.mem_antidiagonal.mp hδp
    rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun ap hap => ?_
    have ha : ap.1 + ap.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hap
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun rp hrp => ?_
    have hr : rp.1 + rp.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hrp
    by_cases hlt : 2 * δp.1 < ap.1 + rp.1
    · rw [h₁ δp.1 ap.1 rp.1 hlt, zero_mul]
    · rw [h₂ δp.2 ap.2 rp.2 (by omega), mul_zero]
  · apply PowerSeries.ext; intro δ
    apply poly_ext; intro a
    rw [coeff_topProj, PowerSeries.coeff_mul, Polynomial.finsetSum_coeff]
    by_cases ha : a ≤ 2 * δ
    · rw [ite_eq_left ha, PowerSeries.coeff_mul, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun δp hδp => ?_
      have hδ : δp.1 + δp.2 = δ := Finset.HasAntidiagonal.mem_antidiagonal.mp hδp
      rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun ap hap => ?_
      have ha_sum : ap.1 + ap.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hap
      rw [coeff_topProj, coeff_topProj, Polynomial.coeff_mul]
      by_cases h1 : ap.1 ≤ 2 * δp.1
      · by_cases h2 : ap.2 ≤ 2 * δp.2
        · rw [ite_eq_left h1, ite_eq_left h2]
          rw [Finset.sum_eq_single (2 * δp.1 - ap.1, 2 * δp.2 - ap.2)]
          · intro rp hrp hne
            have hr : rp.1 + rp.2 = 2 * δ - a := Finset.HasAntidiagonal.mem_antidiagonal.mp hrp
            by_cases hr1 : 2 * δp.1 < ap.1 + rp.1
            · rw [h₁ δp.1 ap.1 rp.1 hr1, zero_mul]
            · by_cases hr2 : 2 * δp.2 < ap.2 + rp.2
              · rw [h₂ δp.2 ap.2 rp.2 hr2, mul_zero]
              · exfalso; apply hne; ext <;> omega
          · intro hnot
            exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot
        · rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
          refine Finset.sum_eq_zero fun rp _ => ?_
          rw [h₂ δp.2 ap.2 rp.2 (by omega), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
        refine Finset.sum_eq_zero fun rp _ => ?_
        rw [h₁ δp.1 ap.1 rp.1 (by omega), zero_mul]
    · rw [ite_eq_right ha]
      symm
      rw [PowerSeries.coeff_mul, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun δp hδp => ?_
      have hδ : δp.1 + δp.2 = δ := Finset.HasAntidiagonal.mem_antidiagonal.mp hδp
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ap hap => ?_
      have ha_sum : ap.1 + ap.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hap
      rw [coeff_topProj, coeff_topProj]
      by_cases h1 : ap.1 ≤ 2 * δp.1
      · rw [ite_eq_left h1, ite_eq_right (by omega), mul_zero]
      · rw [ite_eq_right h1, zero_mul]

private theorem topBounded_pow {S : PowerSeries DefectCoeff} (h : TopBounded S) (r : ℕ) :
    TopBounded (S ^ r) ∧ topProj (S ^ r) = (topProj S) ^ r := by
  induction r with
  | zero => exact ⟨topBounded_one, topProj_one⟩
  | succ r ih =>
    rw [pow_succ, pow_succ]
    obtain ⟨h1, h2⟩ := topBounded_mul ih.1 h
    exact ⟨h1, by rw [h2, ih.2]⟩

private theorem topBounded_PhiHat : TopBounded PhiHat ∧ topProj PhiHat = 1 := by
  constructor
  · intro δ a r h
    simp only [PhiHat, PowerSeries.coeff_mk]
    split_ifs with hmod
    · rw [Polynomial.coeff_monomial_apply]
      split_ifs with ha
      · subst ha
        rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        have hdeg : (pPoly (δ / 2)).natDegree = 2 * (δ / 2) := (pPoly_natDegree_and_lead (δ / 2)).1
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      · simp
    · simp
  · apply PowerSeries.ext; intro δ
    apply poly_ext; intro a
    rw [coeff_topProj, PowerSeries.coeff_one]
    simp only [PhiHat, PowerSeries.coeff_mk]
    cases δ with
    | zero =>
      simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, pPoly_zero, pow_zero, one_smul, mul_zero,
        Nat.zero_sub]
      split_ifs with ha
      · have ha0 : a = 0 := by omega
        subst ha0; simp
      · rw [Polynomial.coeff_one, ite_eq_right (by omega)]
    | succ d =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Polynomial.coeff_zero]
      split_ifs with ha hmod
      · rw [Polynomial.coeff_monomial_apply]
        split_ifs with heq
        · subst heq
          rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
          have hdeg : (pPoly ((d + 1) / 2)).natDegree = 2 * ((d + 1) / 2) :=
            (pPoly_natDegree_and_lead _).1
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        · simp
      · simp
      · rfl

private theorem topBounded_EHat :
    TopBounded EHat ∧
    topProj EHat = PowerSeries.C (-2 * Polynomial.X + Polynomial.C (1 / 3 : ℚ) * Polynomial.X ^ 2) *
      PowerSeries.X := by
  constructor
  · intro δ a r h
    simp only [EHat, PowerSeries.coeff_mk]
    split_ifs with hδ
    · simp
    · rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      split_ifs with h2m
      · rw [Polynomial.coeff_monomial_apply]
        split_ifs with ha
        · subst ha
          rcases epsShift_natDegree_add_le m δ hm.1 (by omega) h2m with h0 | hdeg
          · rw [h0, Polynomial.coeff_zero]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        · simp
      · simp
  · apply PowerSeries.ext; intro δ
    apply poly_ext; intro a
    rw [coeff_topProj, PowerSeries.coeff_C_mul]
    simp only [EHat, PowerSeries.coeff_mk]
    cases δ with
    | zero =>
      simp [PowerSeries.coeff_X]
    | succ d =>
      cases d with
      | zero =>
        -- δ = 1
        simp only [zero_add, Nat.one_ne_zero, ↓reduceIte, PowerSeries.coeff_X, mul_one]
        have hIcc : Finset.Icc 1 (1 + 1) = {1, 2} := by decide
        rw [hIcc, Finset.sum_pair (by decide)]
        simp only [show (1 : ℕ) ≤ 2 * 1 by omega, show (1 : ℕ) ≤ 2 * 2 by omega, ↓reduceIte,
          show 2 * 1 - 1 = 1 by omega, show 2 * 2 - 1 = 3 by omega,
          epsShift_one_one, epsShift_two_three]
        match a with
        | 0 => simp
        | 1 => simp [Polynomial.coeff_one, Polynomial.coeff_X]
        | 2 => simp [Polynomial.coeff_X]
        | k + 3 =>
          have h1 : ¬ (k + 3 ≤ 2 * 1) := by omega
          have hneg : (-2 * Polynomial.X : Polynomial ℚ) = Polynomial.C (-2) * Polynomial.X ^ 1 := by
            rw [pow_one, map_neg, map_ofNat]
          rw [ite_eq_right h1, Polynomial.coeff_add, hneg, Polynomial.coeff_C_mul_X_pow,
            ite_eq_right (by omega), zero_add, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
      | succ d' =>
        -- δ = d' + 2 ≥ 2: `a + r ≤ δ + 1 < 2δ`, so topProj vanishes!
        have hne0 : d' + 1 + 1 ≠ 0 := by omega
        have hne1 : d' + 1 + 1 ≠ 1 := by omega
        rw [PowerSeries.coeff_X, ite_eq_right hne1, mul_zero, Polynomial.coeff_zero, ite_eq_right hne0]
        split_ifs with ha
        · rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          split_ifs with h2m
          · rw [Polynomial.coeff_monomial_apply]
            split_ifs with hma
            · subst hma
              rcases epsShift_natDegree_add_le m (d' + 1 + 1) hm.1 (by omega) h2m with h0 | hdeg
              · rw [h0, Polynomial.coeff_zero]
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            · simp
          · simp
        · rfl

theorem cHat_top_bound_and_lead (δ a : ℕ) :
    (∀ r : ℕ, 2 * δ < a + r → (cHat a δ).coeff r = 0) ∧
    (a ≤ 2 * δ →
      (cHat a δ).coeff (2 * δ - a) =
        ((δ.factorial : ℚ)⁻¹) *
          ((-2 * Polynomial.X + Polynomial.C (1 / 3 : ℚ) * Polynomial.X ^ 2) ^ δ).coeff a) := by
  have hEexp : TopBounded ((PowerSeries.exp DefectCoeff).subst EHat) ∧
      topProj ((PowerSeries.exp DefectCoeff).subst EHat) =
        (PowerSeries.exp (Polynomial ℚ)).subst (topProj EHat) := by
    have hhs : PowerSeries.HasSubst EHat := PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_EHat
    have ht0 : PowerSeries.constantCoeff (topProj EHat) = 0 := by
      rw [topBounded_EHat.2]; simp
    have hhs2 : PowerSeries.HasSubst (topProj EHat) := PowerSeries.HasSubst.of_constantCoeff_zero' ht0
    constructor
    · intro δ' a' r' h'
      rw [PowerSeries.coeff_subst' hhs, finsum_eq_sum_of_support_subset _ (s := range (δ' + 1))]
      · rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Algebra.smul_def, PowerSeries.coeff_exp]
        have hC : algebraMap ℚ DefectCoeff (1 / (k.factorial : ℚ)) =
            Polynomial.C (Polynomial.C (1 / (k.factorial : ℚ))) := rfl
        rw [hC, Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul, (topBounded_pow topBounded_EHat.1 k).1 δ' a' r' h', mul_zero]
      · intro k hk
        rw [Function.mem_support] at hk
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hge; push Not at hge
        exact hk (by rw [coeff_pow_eq_zero_of_lt constantCoeff_EHat (by omega), smul_zero])
    · apply PowerSeries.ext; intro δ'
      apply poly_ext; intro a'
      rw [coeff_topProj, PowerSeries.coeff_subst' hhs, PowerSeries.coeff_subst' hhs2]
      rw [finsum_eq_sum_of_support_subset _ (s := range (δ' + 1)),
        finsum_eq_sum_of_support_subset _ (s := range (δ' + 1))]
      · rw [Polynomial.finsetSum_coeff]
        by_cases ha' : a' ≤ 2 * δ'
        · rw [ite_eq_left ha', Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Algebra.smul_def, Algebra.smul_def, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
          have hC1 : algebraMap ℚ DefectCoeff (1 / (k.factorial : ℚ)) =
              Polynomial.C (Polynomial.C (1 / (k.factorial : ℚ))) := rfl
          have hC2 : algebraMap ℚ (Polynomial ℚ) (1 / (k.factorial : ℚ)) =
              Polynomial.C (1 / (k.factorial : ℚ)) := rfl
          rw [hC1, hC2, Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_self,
            RingHom.id_apply, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_C_mul]
          congr 1
          rw [← (topBounded_pow topBounded_EHat.1 k).2, coeff_topProj, ite_eq_left ha']
        · rw [ite_eq_right ha']
          symm
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [Algebra.smul_def, PowerSeries.coeff_exp]
          have hC2 : algebraMap ℚ (Polynomial ℚ) (1 / (k.factorial : ℚ)) =
              Polynomial.C (1 / (k.factorial : ℚ)) := rfl
          rw [hC2, Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coeff_C_mul,
            ← (topBounded_pow topBounded_EHat.1 k).2, coeff_topProj, ite_eq_right ha', mul_zero]
      · intro k hk
        rw [Function.mem_support] at hk
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hge; push Not at hge
        exact hk (by rw [coeff_pow_eq_zero_of_lt ht0 (by omega), smul_zero])
      · intro k hk
        rw [Function.mem_support] at hk
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hge; push Not at hge
        exact hk (by rw [coeff_pow_eq_zero_of_lt constantCoeff_EHat (by omega), smul_zero])
  obtain ⟨hF_bnd, hF_proj⟩ := topBounded_mul topBounded_PhiHat.1 hEexp.1
  rw [topBounded_PhiHat.2, one_mul, hEexp.2, topBounded_EHat.2] at hF_proj
  refine ⟨fun r hr => hF_bnd δ a r hr, fun ha => ?_⟩
  have h1 := congrArg (fun S => (PowerSeries.coeff δ S).coeff a) hF_proj
  rw [coeff_topProj, ite_eq_left ha] at h1
  unfold cHat FHat
  rw [h1]
  have hq0 : PowerSeries.constantCoeff
      (PowerSeries.C (-2 * Polynomial.X + Polynomial.C (1 / 3 : ℚ) * Polynomial.X ^ 2) *
        PowerSeries.X : PowerSeries (Polynomial ℚ)) = 0 := by simp
  have hhs : PowerSeries.HasSubst
      (PowerSeries.C (-2 * Polynomial.X + Polynomial.C (1 / 3 : ℚ) * Polynomial.X ^ 2) *
        PowerSeries.X : PowerSeries (Polynomial ℚ)) := PowerSeries.HasSubst.of_constantCoeff_zero' hq0
  rw [PowerSeries.coeff_subst' hhs, finsum_eq_single _ δ]
  · rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl, PowerSeries.coeff_exp,
      Algebra.smul_def]
    have hC : algebraMap ℚ (Polynomial ℚ) (1 / (δ.factorial : ℚ)) =
        Polynomial.C ((δ.factorial : ℚ)⁻¹) := by simp [one_div]
    rw [hC, Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coeff_C_mul]
  · intro r hr
    rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow, ite_eq_right hr.symm, smul_zero]

/-! ## Section 4: Proof of Theorem 1(a) (`R_poly_topHom` and `R_poly_totalDegree`) -/

private theorem totalDegree_mul_topHom {p q : MvPolynomial (Fin 2) ℚ} {m n : ℕ}
    (hp : p.totalDegree ≤ m) (hq : q.totalDegree ≤ n) :
    (p * q).totalDegree ≤ m + n ∧
    MvPolynomial.homogeneousComponent (m + n) (p * q) =
      MvPolynomial.homogeneousComponent m p * MvPolynomial.homogeneousComponent n q := by
  have hdeg : (p * q).totalDegree ≤ m + n := le_trans (MvPolynomial.totalDegree_mul p q) (add_le_add hp hq)
  refine ⟨hdeg, ?_⟩
  apply MvPolynomial.ext; intro d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hd_sum : ab.1.degree + ab.2.degree = d.degree := by rw [← hsum, map_add]
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    by_cases h1 : ab.1.degree = m
    · by_cases h2 : ab.2.degree = n
      · rw [ite_eq_left h1, ite_eq_left h2]
      · omega
    · by_cases hlt1 : ab.1.degree > m
      · have hp0 : p.coeff ab.1 = 0 := by
          by_contra hnz
          have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hnz)
          change ab.1.degree ≤ p.totalDegree at this
          omega
        rw [hp0, ite_eq_right h1, zero_mul, zero_mul]
      · have hgt2 : ab.2.degree > n := by omega
        have hq0 : q.coeff ab.2 = 0 := by
          by_contra hnz
          have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hnz)
          change ab.2.degree ≤ q.totalDegree at this
          omega
        rw [hq0, ite_eq_right h1, mul_zero, zero_mul]
  · symm
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hd_sum : ab.1.degree + ab.2.degree = d.degree := by rw [← hsum, map_add]
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso; omega
    · simp
    · simp
    · simp

private theorem fallingMvAt_linear_topHom (L : MvPolynomial (Fin 2) ℚ) (c : ℚ) (m : ℕ)
    (hL_hom : MvPolynomial.IsHomogeneous L 1) :
    (fallingMvAt (L + MvPolynomial.C c) m).totalDegree ≤ m ∧
    MvPolynomial.homogeneousComponent m (fallingMvAt (L + MvPolynomial.C c) m) = L ^ m := by
  have hL_deg : L.totalDegree ≤ 1 := hL_hom.totalDegree_le
  have hC_deg : (MvPolynomial.C c : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 0 := by simp
  induction m with
  | zero =>
    simp [fallingMvAt, MvPolynomial.homogeneousComponent_zero]
  | succ m ih =>
    unfold fallingMvAt
    rw [descPochhammer_succ_right, map_mul, map_sub, Polynomial.aeval_X, map_natCast]
    have hlin_eq : L + MvPolynomial.C c - (m : MvPolynomial (Fin 2) ℚ) =
        L + MvPolynomial.C (c - (m : ℚ)) := by
      rw [map_sub, map_natCast]; ring
    have hlin_deg : (L + MvPolynomial.C c - (m : MvPolynomial (Fin 2) ℚ)).totalDegree ≤ 1 := by
      rw [hlin_eq]
      exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le hL_deg (by rw [MvPolynomial.totalDegree_C]; omega))
    have hlin_top : MvPolynomial.homogeneousComponent 1
        (L + MvPolynomial.C c - (m : MvPolynomial (Fin 2) ℚ)) = L := by
      rw [hlin_eq, map_add, MvPolynomial.homogeneousComponent_eq_self hL_hom,
        MvPolynomial.homogeneousComponent_eq_zero 1 _ (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_lt_one),
        add_zero]
    obtain ⟨hd, ht⟩ := totalDegree_mul_topHom ih.1 hlin_deg
    refine ⟨hd, ?_⟩
    change MvPolynomial.homogeneousComponent (m + 1)
        (fallingMvAt (L + MvPolynomial.C c) m * (L + MvPolynomial.C c - (m : MvPolynomial (Fin 2) ℚ))) =
      L ^ (m + 1)
    rw [ht, ih.2, hlin_top, pow_succ]

private theorem aeval_X1_topHom (p : Polynomial ℚ) (d : ℕ)
    (hp : ∀ r > d, p.coeff r = 0) :
    (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) p).totalDegree ≤ d ∧
    MvPolynomial.homogeneousComponent d
        (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) p) =
      MvPolynomial.C (p.coeff d) * (MvPolynomial.X 1) ^ d := by
  have hsum : Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) p =
      ∑ r ∈ range (d + 1), MvPolynomial.C (p.coeff r) * (MvPolynomial.X 1) ^ r := by
    have hp_sum : p = ∑ r ∈ range (d + 1), Polynomial.monomial r (p.coeff r) := by
      apply poly_ext; intro n
      rw [Polynomial.finsetSum_coeff]
      by_cases hn : n < d + 1
      · rw [Finset.sum_eq_single n]
        · simp
        · intro r _ hne; rw [Polynomial.coeff_monomial_apply, ite_eq_right hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
      · rw [hp n (by omega)]
        symm
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.mem_range] at hr
        rw [Polynomial.coeff_monomial_apply, ite_eq_right (by omega)]
    conv_lhs => rw [hp_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  constructor
  · rw [hsum]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_le_iff]
    intro r hr
    rw [Finset.mem_range] at hr
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp; omega)
  · rw [hsum, map_sum, Finset.sum_eq_single d]
    · have hhom : MvPolynomial.IsHomogeneous
          (MvPolynomial.C (p.coeff d) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ d) d := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (p.coeff d)).mul
          ((MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow d)
      exact MvPolynomial.homogeneousComponent_eq_self hhom
    · intro r hr hne
      rw [Finset.mem_range] at hr
      apply MvPolynomial.homogeneousComponent_eq_zero
      refine lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _) ?_
      simp only [MvPolynomial.totalDegree_C, zero_add]
      exact lt_of_le_of_lt (MvPolynomial.totalDegree_pow _ _) (by simp; omega)
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot

/-- Theorem 1(a) part 1: exact closed-form top homogeneous component of degree `3k`. -/
theorem R_poly_topHom (k : ℕ) :
    MvPolynomial.homogeneousComponent (3 * k) (R_poly k) =
      MvPolynomial.C ((2 : ℚ) ^ k / ((3 : ℚ) ^ k * (k.factorial : ℚ))) *
        (MvPolynomial.X 0) ^ k * (MvPolynomial.X 1) ^ k *
        (5 * MvPolynomial.X 0 + 9 * MvPolynomial.X 1) ^ k := by
  have hX0_hom : MvPolynomial.IsHomogeneous (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) 1 :=
    MvPolynomial.isHomogeneous_X ℚ 0
  have hX1_hom : MvPolynomial.IsHomogeneous (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) 1 :=
    MvPolynomial.isHomogeneous_X ℚ 1
  have hX01_hom : MvPolynomial.IsHomogeneous
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) 1 :=
    hX0_hom.add hX1_hom
  have h2X0_hom : MvPolynomial.IsHomogeneous
      (2 * MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) 1 := by
    rw [show (2 : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 0 =
        MvPolynomial.C 2 * MvPolynomial.X 0 by rw [map_ofNat]]
    simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (2 : ℚ)).mul hX0_hom
  unfold R_poly
  rw [map_sum]
  have hterm :
      ∑ δ ∈ range (k + 1),
        MvPolynomial.homogeneousComponent (3 * k)
          (chooseMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ) *
            fallingMvAt (2 * MvPolynomial.X 0 - MvPolynomial.C (δ : ℚ)) (k - δ) *
            ∑ a ∈ range (2 * δ + 1),
              MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
                Polynomial.aeval (MvPolynomial.X 1) (cHat a δ)) =
      (MvPolynomial.X 1) ^ k *
        ∑ δ ∈ range (k + 1),
          MvPolynomial.C (((k - δ).factorial : ℚ)⁻¹ * (δ.factorial : ℚ)⁻¹) *
            (2 * MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.X 1)) ^ (k - δ) *
            (4 * MvPolynomial.X 0 * MvPolynomial.X 1 +
              MvPolynomial.C (4 / 3 : ℚ) * (MvPolynomial.X 0) ^ 2) ^ δ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ hδ => ?_
    have hδ' : δ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hδ)
    have hch_eq : MvPolynomial.X 0 + MvPolynomial.X 1 - (1 : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C (-1 : ℚ) := by
      rw [map_neg, map_one, sub_eq_add_neg]
    have hch : (fallingMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ)).totalDegree ≤ k - δ ∧
        MvPolynomial.homogeneousComponent (k - δ)
          (fallingMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ)) =
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (k - δ) := by
      rw [hch_eq]
      exact fallingMvAt_linear_topHom (MvPolynomial.X 0 + MvPolynomial.X 1) (-1) (k - δ) hX01_hom
    have h2f_eq : (2 * MvPolynomial.X 0 - MvPolynomial.C (δ : ℚ) : MvPolynomial (Fin 2) ℚ) =
        2 * MvPolynomial.X 0 + MvPolynomial.C (-(δ : ℚ)) := by
      rw [map_neg, sub_eq_add_neg]
    have h2f : (fallingMvAt (2 * MvPolynomial.X 0 - MvPolynomial.C (δ : ℚ)) (k - δ)).totalDegree ≤ k - δ ∧
        MvPolynomial.homogeneousComponent (k - δ)
          (fallingMvAt (2 * MvPolynomial.X 0 - MvPolynomial.C (δ : ℚ)) (k - δ)) =
        (2 * MvPolynomial.X 0) ^ (k - δ) := by
      rw [h2f_eq]
      exact fallingMvAt_linear_topHom (2 * MvPolynomial.X 0) (-(δ : ℚ)) (k - δ) h2X0_hom
    have hch_mv : (chooseMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ)).totalDegree ≤ k - δ ∧
        MvPolynomial.homogeneousComponent (k - δ)
          (chooseMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ)) =
        MvPolynomial.C (((k - δ).factorial : ℚ)⁻¹) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (k - δ) := by
      unfold chooseMvAt
      refine ⟨le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [hch.1]), ?_⟩
      rw [MvPolynomial.homogeneousComponent_C_mul, hch.2]
    have hinner :
        (∑ a ∈ range (2 * δ + 1),
          MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
            Polynomial.aeval (MvPolynomial.X 1) (cHat a δ)).totalDegree ≤ k + 2 * δ ∧
        MvPolynomial.homogeneousComponent (k + 2 * δ)
          (∑ a ∈ range (2 * δ + 1),
            MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
              Polynomial.aeval (MvPolynomial.X 1) (cHat a δ)) =
        MvPolynomial.C ((δ.factorial : ℚ)⁻¹) * (MvPolynomial.X 1) ^ k *
          (4 * MvPolynomial.X 0 * MvPolynomial.X 1 +
            MvPolynomial.C (4 / 3 : ℚ) * (MvPolynomial.X 0) ^ 2) ^ δ := by
      have ha_each : ∀ a ∈ range (2 * δ + 1),
          (MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
            Polynomial.aeval (MvPolynomial.X 1) (cHat a δ)).totalDegree ≤ k + 2 * δ ∧
          MvPolynomial.homogeneousComponent (k + 2 * δ)
            (MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
              Polynomial.aeval (MvPolynomial.X 1) (cHat a δ)) =
          MvPolynomial.C ((-2 : ℚ) ^ a * (cHat a δ).coeff (2 * δ - a)) *
            (MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ k * (MvPolynomial.X 1) ^ (2 * δ - a) := by
        intro a ha
        have ha' : a ≤ 2 * δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hfa := fallingMvAt_linear_topHom (MvPolynomial.X 0) 0 a hX0_hom
        have hfa_eq : fallingMvAt (MvPolynomial.X 0 + MvPolynomial.C (0 : ℚ)) a = fallingMv 0 a := by
          simp [fallingMv, fallingMvAt]
        rw [hfa_eq] at hfa
        have hc_top := aeval_X1_topHom (cHat a δ) (2 * δ - a)
          (fun r hr => (cHat_top_bound_and_lead δ a).1 r (by omega))
        have hXk : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ k).totalDegree ≤ k ∧
            MvPolynomial.homogeneousComponent k ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ k) =
            (MvPolynomial.X 1) ^ k :=
          ⟨le_trans (MvPolynomial.totalDegree_pow _ _) (by simp),
            MvPolynomial.homogeneousComponent_eq_self (by simpa using hX1_hom.pow k)⟩
        obtain ⟨hd1, ht1⟩ := totalDegree_mul_topHom hfa.1 hXk.1
        obtain ⟨hd2, ht2⟩ := totalDegree_mul_topHom hd1 hc_top.1
        have hsum_deg : a + k + (2 * δ - a) = k + 2 * δ := by omega
        rw [hsum_deg] at hd2 ht2
        have hrearr :
            MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
              Polynomial.aeval (MvPolynomial.X 1) (cHat a δ) =
            MvPolynomial.C ((-2 : ℚ) ^ a) *
              ((fallingMv 0 a * (MvPolynomial.X 1) ^ k) *
                Polynomial.aeval (MvPolynomial.X 1) (cHat a δ)) := by ring
        rw [hrearr]
        refine ⟨le_trans (MvPolynomial.totalDegree_mul _ _)
          (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hd2), ?_⟩
        rw [MvPolynomial.homogeneousComponent_C_mul, ht2, ht1, hfa.2, hXk.2, hc_top.2, map_mul]
        ring
      constructor
      · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
        rw [Finset.sup_le_iff]
        exact fun a ha => (ha_each a ha).1
      · rw [map_sum]
        have hsum1 :
            ∑ a ∈ range (2 * δ + 1),
              MvPolynomial.homogeneousComponent (k + 2 * δ)
                (MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
                  Polynomial.aeval (MvPolynomial.X 1) (cHat a δ)) =
            MvPolynomial.C ((δ.factorial : ℚ)⁻¹) * (MvPolynomial.X 1) ^ k *
              ∑ a ∈ range (2 * δ + 1),
                MvPolynomial.C (((-2 * Polynomial.X + Polynomial.C (1 / 3 : ℚ) * Polynomial.X ^ 2) ^ δ).coeff a) *
                  (-2 * MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ (2 * δ - a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha' : a ≤ 2 * δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          rw [(ha_each a ha).2, (cHat_top_bound_and_lead δ a).2 ha']
          have hpow : (-2 * MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ a =
              MvPolynomial.C ((-2 : ℚ) ^ a) * (MvPolynomial.X 0) ^ a := by
            rw [mul_pow, map_pow, map_neg, map_ofNat]
          rw [hpow, map_mul, map_mul]
          ring
        rw [hsum1]
        congr 1
        -- Homogenize `((-2 u + (1/3) u^2)^δ)` at `u = (-2 X 0) / X 1` multiplied by `(X 1)^(2δ)`!
        have hhom_eval : ∀ (n : ℕ),
            ∑ a ∈ range (2 * n + 1),
              MvPolynomial.C (((-2 * Polynomial.X + Polynomial.C (1 / 3 : ℚ) * Polynomial.X ^ 2) ^ n).coeff a) *
                (-2 * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)) ^ a * (MvPolynomial.X 1) ^ (2 * n - a) =
            (4 * MvPolynomial.X 0 * MvPolynomial.X 1 +
              MvPolynomial.C (4 / 3 : ℚ) * (MvPolynomial.X 0) ^ 2) ^ n := by
          intro n
          have hbin : (-2 * Polynomial.X + Polynomial.C (1 / 3 : ℚ) * Polynomial.X ^ 2 : Polynomial ℚ) ^ n =
              ∑ r ∈ range (n + 1),
                Polynomial.monomial (n + r)
                  ((Nat.choose n r : ℚ) * (-2 : ℚ) ^ (n - r) * (1 / 3 : ℚ) ^ r) := by
            rw [add_comm, add_pow]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr' : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, mul_pow, ← pow_mul, ← map_pow]
            have h1 : (-2 : Polynomial ℚ) = Polynomial.C (-2) := by rw [map_neg, map_ofNat]
            rw [h1, ← map_pow, map_mul, map_mul, Polynomial.C_eq_natCast]
            have hexp : n + r = 2 * r + (n - r) := by omega
            rw [hexp, pow_add]
            ring
          have hbin_mv : (4 * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 1 +
              MvPolynomial.C (4 / 3 : ℚ) * (MvPolynomial.X 0) ^ 2) ^ n =
              ∑ r ∈ range (n + 1),
                MvPolynomial.C ((Nat.choose n r : ℚ) * (-2 : ℚ) ^ (n - r) * (1 / 3 : ℚ) ^ r) *
                  (-2 * MvPolynomial.X 0) ^ (n + r) * (MvPolynomial.X 1) ^ (n - r) := by
            rw [add_comm, add_pow]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr' : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hpow1 : (-2 * MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (n + r) =
                MvPolynomial.C ((-2 : ℚ) ^ (n - r) * (-2 : ℚ) ^ (2 * r)) *
                  (MvPolynomial.X 0) ^ (n - r) * (MvPolynomial.X 0) ^ (2 * r) := by
              have hexp : n + r = (n - r) + 2 * r := by omega
              rw [hexp, pow_add, mul_pow, mul_pow, map_mul, map_pow, map_pow]
              simp only [map_neg, map_ofNat]
              ring
            rw [hpow1, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm 2 r, map_mul, map_mul]
            have h4 : (4 : MvPolynomial (Fin 2) ℚ) ^ (n - r) =
                MvPolynomial.C ((-2 : ℚ) ^ (n - r) * (-2 : ℚ) ^ (n - r)) := by
              rw [show (4 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 4 by rw [map_ofNat],
                ← map_pow, ← mul_pow]
              congr 1; norm_num
            have h43 : (MvPolynomial.C (4 / 3 : ℚ) : MvPolynomial (Fin 2) ℚ) ^ r =
                MvPolynomial.C ((1 / 3 : ℚ) ^ r * (-2 : ℚ) ^ (2 * r)) := by
              rw [← map_pow, pow_mul, ← mul_pow]
              congr 1; norm_num
            rw [h4, h43, map_mul, map_mul, map_mul,
              ← map_natCast (MvPolynomial.C (σ := Fin 2) (R := ℚ)), mul_comm 2 r]
            ring
          rw [hbin, hbin_mv]
          simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
          have hsub : Finset.Icc n (2 * n) ⊆ range (2 * n + 1) := by
            intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_bij (fun a _ => a - n) ?_ ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
            · intro a₁ ha₁ a₂ ha₂ heq; rw [Finset.mem_Icc] at ha₁ ha₂; omega
            · intro r hr; rw [Finset.mem_range] at hr; exact ⟨n + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro a ha
              rw [Finset.mem_Icc] at ha
              rw [Finset.sum_eq_single (a - n)]
              · have h1 : n + (a - n) = a := by omega
                have h2 : 2 * n - a = n - (a - n) := by omega
                rw [ite_eq_left h1, h1, h2]
              · intro r _ hne; rw [ite_eq_right (by omega)]
              · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · intro a ha hnot
            rw [Finset.mem_range] at ha
            rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
            have hsum0 : ∑ r ∈ range (n + 1),
                (if n + r = a then (Nat.choose n r : ℚ) * (-2 : ℚ) ^ (n - r) * (1 / 3 : ℚ) ^ r else 0) = 0 := by
              refine Finset.sum_eq_zero fun r hr => ?_
              rw [Finset.mem_range] at hr
              rw [ite_eq_right (by omega)]
            rw [hsum0, map_zero, zero_mul, zero_mul]
        exact hhom_eval δ
    obtain ⟨hd1, ht1⟩ := totalDegree_mul_topHom hch_mv.1 h2f.1
    obtain ⟨hd2, ht2⟩ := totalDegree_mul_topHom hd1 hinner.1
    have hdeg3k : (k - δ) + (k - δ) + (k + 2 * δ) = 3 * k := by omega
    rw [hdeg3k] at ht2
    rw [ht2, ht1, hch_mv.2, h2f.2, hinner.2]
    rw [map_mul, mul_pow, mul_pow]
    ring
  rw [hterm]
  -- Apply the binomial theorem `add_pow` to combine `δ = 0..k`!
  have hbinom :
      ∑ δ ∈ range (k + 1),
        MvPolynomial.C (((k - δ).factorial : ℚ)⁻¹ * (δ.factorial : ℚ)⁻¹) *
          (2 * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) * (MvPolynomial.X 0 + MvPolynomial.X 1)) ^ (k - δ) *
          (4 * MvPolynomial.X 0 * MvPolynomial.X 1 +
            MvPolynomial.C (4 / 3 : ℚ) * (MvPolynomial.X 0) ^ 2) ^ δ =
      MvPolynomial.C ((k.factorial : ℚ)⁻¹) *
        (2 * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) * (MvPolynomial.X 0 + MvPolynomial.X 1) +
          (4 * MvPolynomial.X 0 * MvPolynomial.X 1 +
            MvPolynomial.C (4 / 3 : ℚ) * (MvPolynomial.X 0) ^ 2)) ^ k := by
    conv_rhs => rw [add_pow, Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun δ hδ => ?_
    have hδ' : δ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hδ)
    have hsub : k + 1 - 1 - δ = k - δ := by omega
    have hsub2 : k - (k - δ) = δ := by omega
    rw [hsub, hsub2]
    have hch_fac : ((Nat.choose k (k - δ) : ℚ) / (k.factorial : ℚ)) =
        ((k - δ).factorial : ℚ)⁻¹ * (δ.factorial : ℚ)⁻¹ := by
      have h1 : (Nat.choose k (k - δ) : ℚ) * ((k - δ).factorial : ℚ) * (δ.factorial : ℚ) =
          (k.factorial : ℚ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (show k - δ ≤ k by omega)
        rw [hsub2] at hnat
        exact_mod_cast hnat
      have hf1 : ((k - δ).factorial : ℚ) ≠ 0 := by positivity
      have hf2 : (δ.factorial : ℚ) ≠ 0 := by positivity
      have hfk : (k.factorial : ℚ) ≠ 0 := by positivity
      field_simp [hf1, hf2, hfk]
      linarith
    have hC : MvPolynomial.C ((k.factorial : ℚ)⁻¹) * ((Nat.choose k (k - δ) : MvPolynomial (Fin 2) ℚ)) =
        MvPolynomial.C (((k - δ).factorial : ℚ)⁻¹ * (δ.factorial : ℚ)⁻¹) := by
      rw [← map_natCast (MvPolynomial.C (σ := Fin 2) (R := ℚ)), ← map_mul, ← hch_fac, div_eq_inv_mul]
    rw [← hC]
    ring
  rw [hbinom]
  have hcombine :
      2 * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) * (MvPolynomial.X 0 + MvPolynomial.X 1) +
        (4 * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C (4 / 3 : ℚ) * (MvPolynomial.X 0) ^ 2) =
      MvPolynomial.C (2 / 3 : ℚ) * MvPolynomial.X 0 * (5 * MvPolynomial.X 0 + 9 * MvPolynomial.X 1) := by
    have hC43 : (MvPolynomial.C (4 / 3 : ℚ) : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.C (2 / 3 : ℚ) * 2 := by
      rw [show (2 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 2 by rw [map_ofNat], ← map_mul]
      congr 1; norm_num
    have hC2 : (2 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C (2 / 3 : ℚ) * 3 := by
      rw [show (2 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 2 by rw [map_ofNat],
        show (3 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 3 by rw [map_ofNat], ← map_mul]
      congr 1; norm_num
    have hC4 : (4 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C (2 / 3 : ℚ) * 6 := by
      rw [show (4 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 4 by rw [map_ofNat],
        show (6 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 6 by rw [map_ofNat], ← map_mul]
      congr 1; norm_num
    rw [hC2, hC4, hC43]
    ring
  rw [hcombine, mul_pow, mul_pow, ← map_pow]
  have hscalar :
      (MvPolynomial.C ((k.factorial : ℚ)⁻¹) : MvPolynomial (Fin 2) ℚ) *
          MvPolynomial.C ((2 / 3 : ℚ) ^ k) =
        MvPolynomial.C ((2 : ℚ) ^ k / ((3 : ℚ) ^ k * (k.factorial : ℚ))) := by
    rw [← map_mul]; congr 1; rw [div_pow]; field_simp
  rw [← hscalar]
  ring

/-- Theorem 1(a) part 2: exact total degree `(R_poly k).totalDegree = 3 * k`. -/
theorem R_poly_totalDegree (k : ℕ) : (R_poly k).totalDegree = 3 * k := by
  have hle : (R_poly k).totalDegree ≤ 3 * k := by
    unfold R_poly
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_le_iff]
    intro δ hδ
    have hδ' : δ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hδ)
    have hX0_hom : MvPolynomial.IsHomogeneous (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) 1 :=
      MvPolynomial.isHomogeneous_X ℚ 0
    have hX1_hom : MvPolynomial.IsHomogeneous (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) 1 :=
      MvPolynomial.isHomogeneous_X ℚ 1
    have hch := (fallingMvAt_linear_topHom (MvPolynomial.X 0 + MvPolynomial.X 1) (-1) (k - δ)
      (hX0_hom.add hX1_hom)).1
    have h2f := (fallingMvAt_linear_topHom (2 * MvPolynomial.X 0) (-(δ : ℚ)) (k - δ) (by
      rw [show (2 : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 0 = MvPolynomial.C 2 * MvPolynomial.X 0
        by rw [map_ofNat]]
      simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (2 : ℚ)).mul hX0_hom)).1
    have hch_deg : (chooseMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ)).totalDegree ≤ k - δ := by
      unfold chooseMvAt
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      simp only [MvPolynomial.totalDegree_C, zero_add]
      simpa [sub_eq_add_neg] using hch
    have h2f_deg : (fallingMvAt (2 * MvPolynomial.X 0 - MvPolynomial.C (δ : ℚ)) (k - δ)).totalDegree ≤ k - δ := by
      simpa [sub_eq_add_neg] using h2f
    have hinner_deg : (∑ a ∈ range (2 * δ + 1),
        MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
          Polynomial.aeval (MvPolynomial.X 1) (cHat a δ)).totalDegree ≤ k + 2 * δ := by
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
      rw [Finset.sup_le_iff]
      intro a ha
      have ha' : a ≤ 2 * δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hfa := (fallingMvAt_linear_topHom (MvPolynomial.X 0) 0 a hX0_hom).1
      have hfa' : (fallingMv 0 a).totalDegree ≤ a := by simpa [fallingMv, fallingMvAt] using hfa
      have hc := (aeval_X1_topHom (cHat a δ) (2 * δ - a)
        (fun r hr => (cHat_top_bound_and_lead δ a).1 r (by omega))).1
      have hXk : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ k).totalDegree ≤ k :=
        le_trans (MvPolynomial.totalDegree_pow _ _) (by simp)
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      refine le_trans (add_le_add (MvPolynomial.totalDegree_mul _ _) hc) ?_
      refine le_trans (add_le_add (add_le_add (MvPolynomial.totalDegree_mul _ _) hXk) le_rfl) ?_
      simp only [MvPolynomial.totalDegree_C, zero_add]
      omega
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    refine le_trans (add_le_add (MvPolynomial.totalDegree_mul _ _) hinner_deg) ?_
    omega
  apply le_antisymm hle
  by_contra hlt
  push Not at hlt
  have hzero : MvPolynomial.homogeneousComponent (3 * k) (R_poly k) = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero (3 * k) (R_poly k) hlt
  rw [R_poly_topHom k] at hzero
  have hev := congrArg (fun P => evalNat P 1 1) hzero
  simp only [evalNat, map_mul, map_pow, map_add, map_ofNat, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_one, one_pow, mul_one, map_zero] at hev
  have hpos : (0 : ℚ) < ((2 : ℚ) ^ k / ((3 : ℚ) ^ k * (k.factorial : ℚ))) * (5 + 9) ^ k := by
    positivity
  linarith

/-! ## Section 5: Leading Coefficients in `s` and `t` (`Theorem 1(c)`) -/

/-- Projection 2: `s`-edge projection picking `[u^{2δ}]` on `InCone` series. -/
noncomputable def sEdgeProj (S : PowerSeries DefectCoeff) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun δ => (PowerSeries.coeff δ S).coeff (2 * δ)

private theorem sEdgeProj_one : sEdgeProj (1 : PowerSeries DefectCoeff) = 1 := by
  apply PowerSeries.ext; intro δ
  simp only [sEdgeProj, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

private theorem sEdgeProj_mul {S₁ S₂ : PowerSeries DefectCoeff}
    (h₁ : InCone S₁) (h₂ : InCone S₂) :
    sEdgeProj (S₁ * S₂) = sEdgeProj S₁ * sEdgeProj S₂ := by
  apply PowerSeries.ext; intro δ
  simp only [sEdgeProj, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun δp hδp => ?_
  have hδ : δp.1 + δp.2 = δ := Finset.HasAntidiagonal.mem_antidiagonal.mp hδp
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (2 * δp.1, 2 * δp.2)]
  · intro ap hap hne
    have ha : ap.1 + ap.2 = 2 * δ := Finset.HasAntidiagonal.mem_antidiagonal.mp hap
    by_cases hgt1 : 2 * δp.1 < ap.1
    · rw [h₁ δp.1 ap.1 (Or.inr hgt1), zero_mul]
    · by_cases hgt2 : 2 * δp.2 < ap.2
      · rw [h₂ δp.2 ap.2 (Or.inr hgt2), mul_zero]
      · exfalso; apply hne; ext <;> omega
  · intro hnot
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot

private theorem sEdgeProj_pow {S : PowerSeries DefectCoeff} (h : InCone S) (r : ℕ) :
    sEdgeProj (S ^ r) = (sEdgeProj S) ^ r := by
  induction r with
  | zero => exact sEdgeProj_one
  | succ r ih =>
    rw [pow_succ, pow_succ, sEdgeProj_mul (inCone_pow h r) h, ih]

private theorem sEdgeProj_PhiHat : sEdgeProj PhiHat = 1 := by
  apply PowerSeries.ext; intro δ
  simp only [sEdgeProj, PhiHat, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases δ with
  | zero => simp
  | succ d =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    split_ifs with hmod
    · rw [Polynomial.coeff_monomial_apply, ite_eq_right (by omega)]
    · simp

private theorem sEdgeProj_EHat :
    sEdgeProj EHat = PowerSeries.C (Polynomial.C (1 / 3 : ℚ)) * PowerSeries.X := by
  apply PowerSeries.ext; intro δ
  simp only [sEdgeProj, EHat, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
  cases δ with
  | zero => simp [PowerSeries.coeff_X]
  | succ d =>
    cases d with
    | zero =>
      simp only [zero_add, Nat.one_ne_zero, ↓reduceIte, PowerSeries.coeff_X, mul_one]
      have hIcc : Finset.Icc 1 (1 + 1) = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      simp [epsShift_two_three]
    | succ d' =>
      have hne1 : d' + 1 + 1 ≠ 1 := by omega
      have hne0 : d' + 1 + 1 ≠ 0 := by omega
      rw [PowerSeries.coeff_X, ite_eq_right hne1, mul_zero, ite_eq_right hne0,
        Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      split_ifs
      · rw [Polynomial.coeff_monomial_apply, ite_eq_right (by omega)]
      · simp

theorem cHat_s_edge (δ : ℕ) :
    cHat (2 * δ) δ = Polynomial.C ((1 / 3 : ℚ) ^ δ / (δ.factorial : ℚ)) := by
  have hcoeff_sEdge : ∀ (S : PowerSeries DefectCoeff) (d : ℕ),
      PowerSeries.coeff d (sEdgeProj S) = (PowerSeries.coeff d S).coeff (2 * d) := by
    intro S d; simp [sEdgeProj]
  have hEexp : sEdgeProj ((PowerSeries.exp DefectCoeff).subst EHat) =
      (PowerSeries.exp (Polynomial ℚ)).subst (sEdgeProj EHat) := by
    have hhs : PowerSeries.HasSubst EHat := PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_EHat
    have hs0 : PowerSeries.constantCoeff (sEdgeProj EHat) = 0 := by rw [sEdgeProj_EHat]; simp
    have hhs2 : PowerSeries.HasSubst (sEdgeProj EHat) := PowerSeries.HasSubst.of_constantCoeff_zero' hs0
    apply PowerSeries.ext; intro d
    rw [hcoeff_sEdge, PowerSeries.coeff_subst' hhs, PowerSeries.coeff_subst' hhs2]
    rw [finsum_eq_sum_of_support_subset _ (s := range (d + 1)),
      finsum_eq_sum_of_support_subset _ (s := range (d + 1))]
    · rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
      have hC1 : algebraMap ℚ DefectCoeff (1 / (r.factorial : ℚ)) =
          Polynomial.C (Polynomial.C (1 / (r.factorial : ℚ))) := rfl
      have hC2 : algebraMap ℚ (Polynomial ℚ) (1 / (r.factorial : ℚ)) =
          Polynomial.C (1 / (r.factorial : ℚ)) := rfl
      rw [hC1, hC2, Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_self,
        RingHom.id_apply, Polynomial.coeff_C_mul]
      congr 1
      have hpow := congrArg (PowerSeries.coeff d) (sEdgeProj_pow inCone_EHat r)
      simpa [sEdgeProj] using hpow
    · intro r hr
      rw [Function.mem_support] at hr; rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge; push Not at hge
      exact hr (by rw [coeff_pow_eq_zero_of_lt hs0 (by omega), smul_zero])
    · intro r hr
      rw [Function.mem_support] at hr; rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge; push Not at hge
      exact hr (by rw [coeff_pow_eq_zero_of_lt constantCoeff_EHat (by omega), smul_zero])
  have hF_edge : sEdgeProj FHat =
      (PowerSeries.exp (Polynomial ℚ)).subst (PowerSeries.C (Polynomial.C (1 / 3 : ℚ)) * PowerSeries.X) := by
    unfold FHat
    rw [sEdgeProj_mul inCone_PhiHat, sEdgeProj_PhiHat, one_mul, hEexp, sEdgeProj_EHat]
    -- Show `InCone ((exp DefectCoeff).subst EHat)`
    intro d' a' h'
    have hhs : PowerSeries.HasSubst EHat := PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_EHat
    rw [PowerSeries.coeff_subst' hhs, finsum_eq_sum_of_support_subset _ (s := range (d' + 1))]
    · rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Algebra.smul_def, PowerSeries.coeff_exp]
      have hC : algebraMap ℚ DefectCoeff (1 / (r.factorial : ℚ)) =
          Polynomial.C (Polynomial.C (1 / (r.factorial : ℚ))) := rfl
      rw [hC, Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coeff_C_mul,
        inCone_pow inCone_EHat r d' a' h', mul_zero]
    · intro r hr
      rw [Function.mem_support] at hr; rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge; push Not at hge
      exact hr (by rw [coeff_pow_eq_zero_of_lt constantCoeff_EHat (by omega), smul_zero])
  have h1 := congrArg (PowerSeries.coeff δ) hF_edge
  simp only [sEdgeProj, PowerSeries.coeff_mk] at h1
  unfold cHat
  rw [h1]
  have hs0 : PowerSeries.constantCoeff
      (PowerSeries.C (Polynomial.C (1 / 3 : ℚ)) * PowerSeries.X : PowerSeries (Polynomial ℚ)) = 0 := by simp
  have hhs : PowerSeries.HasSubst
      (PowerSeries.C (Polynomial.C (1 / 3 : ℚ)) * PowerSeries.X : PowerSeries (Polynomial ℚ)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hs0
  rw [PowerSeries.coeff_subst' hhs, finsum_eq_single _ δ]
  · rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl, PowerSeries.coeff_exp,
      Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
    have hC : algebraMap ℚ (Polynomial ℚ) (1 / (δ.factorial : ℚ)) =
        Polynomial.C (1 / (δ.factorial : ℚ)) := rfl
    rw [hC, ← map_pow, ← map_mul]
    congr 1; ring
  · intro r hr
    rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow, ite_eq_right hr.symm, smul_zero]

/-- Helper for `coeffS` on products with known `s`-degree upper bounds. -/
private theorem coeffS_mul_of_deg_le {p q : MvPolynomial (Fin 2) ℚ} {m n : ℕ}
    (hp : ∀ i > m, coeffS i p = 0) (hq : ∀ j > n, coeffS j q = 0) :
    (∀ k > m + n, coeffS k (p * q) = 0) ∧
    coeffS (m + n) (p * q) = coeffS m p * coeffS n q := by
  have hcoeff_mul_S : ∀ k : ℕ, coeffS k (p * q) =
      ∑ ab ∈ antidiagonal k, coeffS ab.1 p * coeffS ab.2 q := by
    intro k
    apply poly_ext; intro r
    rw [coeff_coeffS, MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_mul, coeff_coeffS]
    -- Reindex pairs `(d₁, d₂)` with `d₁ + d₂ = (k, r)` via `(ab, cd)` with `ab = (d₁ 0, d₂ 0)` and `cd = (d₁ 1, d₂ 1)`
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun d _ => ⟨(d.1 0, d.2 0), (d.1 1, d.2 1)⟩) ?_ ?_ ?_ ?_
    · intro d hd
      have hsum : d.1 + d.2 = Finsupp.single 0 k + Finsupp.single 1 r :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp hd
      have h0 : d.1 0 + d.2 0 = k := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hsum; simpa using this
      have h1 : d.1 1 + d.2 1 = r := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hsum; simpa using this
      rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨h0, h1⟩
    · intro d₁ _ d₂ _ heq
      have h1 := congrArg Sigma.fst heq
      have h2 := congrArg Sigma.snd heq
      rcases Prod.mk.inj h1 with ⟨ha, hb⟩
      rcases Prod.mk.inj h2 with ⟨hc, hd⟩
      ext i
      · fin_cases i <;> assumption
      · fin_cases i <;> assumption
    · intro x hx
      rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.HasAntidiagonal.mem_antidiagonal] at hx
      refine ⟨(Finsupp.single 0 x.1.1 + Finsupp.single 1 x.2.1,
        Finsupp.single 0 x.1.2 + Finsupp.single 1 x.2.2), ?_, ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal]
        ext i; fin_cases i <;> simp [hx.1, hx.2]
      · refine Sigma.ext (Prod.ext (by simp) (by simp)) (by simp)
    · intro d _
      have hd1 : d.1 = Finsupp.single 0 (d.1 0) + Finsupp.single 1 (d.1 1) := by
        ext i; fin_cases i <;> simp
      have hd2 : d.2 = Finsupp.single 0 (d.2 0) + Finsupp.single 1 (d.2 1) := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [hd1, hd2]
  constructor
  · intro k hk
    rw [hcoeff_mul_S]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases h1 : m < ab.1
    · rw [hp ab.1 h1, zero_mul]
    · rw [hq ab.2 (by omega), mul_zero]
  · rw [hcoeff_mul_S, Finset.sum_eq_single (m, n)]
    · intro ab hab hne
      have hsum : ab.1 + ab.2 = m + n := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases h1 : m < ab.1
      · rw [hp ab.1 h1, zero_mul]
      · by_cases h2 : n < ab.2
        · rw [hq ab.2 h2, mul_zero]
        · exfalso; apply hne; ext <;> omega
    · intro hnot
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : (m, n).1 + (m, n).2 = m + n)) hnot

private theorem coeffS_polyT (p : Polynomial ℚ) :
    (∀ i > 0, coeffS i (Polynomial.aeval (MvPolynomial.X 1) p) = 0) ∧
    coeffS 0 (Polynomial.aeval (MvPolynomial.X 1) p) = p := by
  have h1 : ∀ i, coeffS i (Polynomial.aeval (MvPolynomial.X 1) p) = if i = 0 then p else 0 := by
    intro i
    apply poly_ext; intro m
    rw [coeff_coeffS]
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add (Polynomial.aeval _), AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp₁, hp₂]
      split_ifs <;> simp
    | monomial k c =>
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      have hmon : MvPolynomial.C c * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ k =
          MvPolynomial.monomial (Finsupp.single 1 k) c := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp)]
      rw [hmon, MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 h2
      · subst h2
        have hk : k = m := by have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h1; simpa using this
        subst hk; simp
      · have hi0 : i = 0 := by have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h1; simpa using this.symm
        exact absurd hi0 h2
      · subst h2; rw [Polynomial.coeff_monomial_apply]
        have hne : k ≠ m := by
          intro hkm; subst hkm; apply h1; simp
        rw [ite_eq_right hne]
      · simp
  exact ⟨fun i hi => by rw [h1 i, ite_eq_right (by omega)], by rw [h1 0, ite_eq_left rfl]⟩

private theorem coeffS_fallingMvAt_linear (a : ℚ) (b : Polynomial ℚ) (m : ℕ) :
    (∀ i > m, coeffS i (fallingMvAt (MvPolynomial.C a * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) +
        Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) b) m) = 0) ∧
    coeffS m (fallingMvAt (MvPolynomial.C a * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) +
        Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) b) m) = Polynomial.C (a ^ m) := by
  set L : MvPolynomial (Fin 2) ℚ := MvPolynomial.C a * MvPolynomial.X 0 + Polynomial.aeval (MvPolynomial.X 1) b
  have hL_coeff : (∀ i > 1, coeffS i L = 0) ∧ coeffS 1 L = Polynomial.C a := by
    have hX0 : ∀ i, coeffS i (MvPolynomial.C a * MvPolynomial.X 0) = if i = 1 then Polynomial.C a else 0 := by
      intro i
      apply poly_ext; intro r
      rw [coeff_coeffS]
      have hmon : MvPolynomial.C a * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) =
          MvPolynomial.monomial (Finsupp.single 0 1) a := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp), pow_one]
      rw [hmon, MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 h2
      · subst h2
        have hr0 : r = 0 := by have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h1; simpa using this.symm
        subst hr0; simp
      · have hi1 : i = 1 := by have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h1; simpa using this.symm
        exact absurd hi1 h2
      · subst h2
        have hr : r ≠ 0 := by intro hr0; subst hr0; apply h1; simp
        rw [Polynomial.coeff_C, ite_eq_right hr]
      · simp
    refine ⟨fun i hi => by rw [coeffS_add, hX0 i, ite_eq_right (by omega), (coeffS_polyT b).1 i (by omega), add_zero],
      by rw [coeffS_add, hX0 1, ite_eq_left rfl, (coeffS_polyT b).1 1 (by omega), add_zero]⟩
  induction m with
  | zero =>
    have h1 : fallingMvAt L 0 =
        Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) (1 : Polynomial ℚ) := by
      simp [fallingMvAt]
    rw [h1]
    exact ⟨(coeffS_polyT 1).1, by rw [(coeffS_polyT 1).2, pow_zero, map_one]⟩
  | succ m ih =>
    unfold fallingMvAt
    rw [descPochhammer_succ_right, map_mul, map_sub, Polynomial.aeval_X, map_natCast]
    have hfac_coeff : (∀ i > 1, coeffS i (L - (m : MvPolynomial (Fin 2) ℚ)) = 0) ∧
        coeffS 1 (L - (m : MvPolynomial (Fin 2) ℚ)) = Polynomial.C a := by
      have hC : ∀ i > 0, coeffS i (-(m : MvPolynomial (Fin 2) ℚ)) = 0 := by
        intro i hi
        have : -(m : MvPolynomial (Fin 2) ℚ) =
            Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) (Polynomial.C (-(m : ℚ))) := by
          simp
        rw [this]; exact (coeffS_polyT _).1 i hi
      refine ⟨fun i hi => by rw [sub_eq_add_neg, coeffS_add, hL_coeff.1 i hi, hC i (by omega), add_zero],
        by rw [sub_eq_add_neg, coeffS_add, hL_coeff.2, hC 1 (by omega), add_zero]⟩
    obtain ⟨hd, hl⟩ := coeffS_mul_of_deg_le ih.1 hfac_coeff.1
    refine ⟨hd, ?_⟩
    change coeffS (m + 1) (fallingMvAt L m * (L - (m : MvPolynomial (Fin 2) ℚ))) = Polynomial.C (a ^ (m + 1))
    rw [hl, ih.2, hfac_coeff.2, ← map_mul, ← pow_succ]

/-- Theorem 1(c) part 1: exact `[s^{2k}] R_poly k = (10^k / (3^k k!)) t^k`. -/
theorem R_poly_coeffS_2k (k : ℕ) :
    coeffS (2 * k) (R_poly k) =
      Polynomial.monomial k ((10 : ℚ) ^ k / ((3 : ℚ) ^ k * (k.factorial : ℚ))) := by
  unfold R_poly
  rw [coeffS_sum]
  have hterm : ∀ δ ∈ range (k + 1),
      coeffS (2 * k)
        (chooseMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ) *
          fallingMvAt (2 * MvPolynomial.X 0 - MvPolynomial.C (δ : ℚ)) (k - δ) *
          ∑ a ∈ range (2 * δ + 1),
            MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
              Polynomial.aeval (MvPolynomial.X 1) (cHat a δ)) =
      Polynomial.monomial k
        (((k - δ).factorial : ℚ)⁻¹ * (2 : ℚ) ^ (k - δ) * (4 / 3 : ℚ) ^ δ * (δ.factorial : ℚ)⁻¹) := by
    intro δ hδ
    have hδ' : δ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hδ)
    have hch := coeffS_fallingMvAt_linear 1 (Polynomial.X - 1 : Polynomial ℚ) (k - δ)
    have hch_eq : MvPolynomial.C (1 : ℚ) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) +
        Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) (Polynomial.X - 1 : Polynomial ℚ) =
        MvPolynomial.X 0 + MvPolynomial.X 1 - 1 := by simp; ring
    rw [hch_eq] at hch
    have hch_mv : (∀ i > k - δ, coeffS i (chooseMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ)) = 0) ∧
        coeffS (k - δ) (chooseMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ)) =
          Polynomial.C (((k - δ).factorial : ℚ)⁻¹) := by
      unfold chooseMvAt
      have hC := coeffS_polyT (Polynomial.C (((k - δ).factorial : ℚ)⁻¹))
      have hC_eq : Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)
          (Polynomial.C (((k - δ).factorial : ℚ)⁻¹)) =
          MvPolynomial.C (((k - δ).factorial : ℚ)⁻¹) := by simp
      rw [hC_eq] at hC
      obtain ⟨hd, hl⟩ := coeffS_mul_of_deg_le hC.1 hch.1
      rw [zero_add] at hd hl
      exact ⟨hd, by rw [hl, hC.2, hch.2, one_pow, map_one, mul_one]⟩
    have h2f := coeffS_fallingMvAt_linear 2 (Polynomial.C (-(δ : ℚ))) (k - δ)
    have h2f_eq : MvPolynomial.C (2 : ℚ) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) +
        Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) (Polynomial.C (-(δ : ℚ))) =
        2 * MvPolynomial.X 0 - MvPolynomial.C (δ : ℚ) := by
      simp [sub_eq_add_neg, map_ofNat]
    rw [h2f_eq] at h2f
    have hinner :
        (∀ i > 2 * δ, coeffS i
          (∑ a ∈ range (2 * δ + 1),
            MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
              Polynomial.aeval (MvPolynomial.X 1) (cHat a δ)) = 0) ∧
        coeffS (2 * δ)
          (∑ a ∈ range (2 * δ + 1),
            MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
              Polynomial.aeval (MvPolynomial.X 1) (cHat a δ)) =
        Polynomial.monomial k ((4 / 3 : ℚ) ^ δ * (δ.factorial : ℚ)⁻¹) := by
      have ha_each : ∀ a ∈ range (2 * δ + 1),
          (∀ i > a, coeffS i (MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
            Polynomial.aeval (MvPolynomial.X 1) (cHat a δ)) = 0) ∧
          coeffS a (MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
            Polynomial.aeval (MvPolynomial.X 1) (cHat a δ)) =
          Polynomial.C ((-2 : ℚ) ^ a) * Polynomial.X ^ k * cHat a δ := by
        intro a _
        have hfa := coeffS_fallingMvAt_linear 1 0 a
        have hfa_eq : MvPolynomial.C (1 : ℚ) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) +
            Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) (0 : Polynomial ℚ) =
            MvPolynomial.X 0 := by simp
        rw [hfa_eq] at hfa
        have hfa' : fallingMvAt (MvPolynomial.X 0) a = fallingMv 0 a := rfl
        rw [hfa'] at hfa
        have hT := coeffS_polyT (Polynomial.C ((-2 : ℚ) ^ a) * Polynomial.X ^ k * cHat a δ)
        have hrearr :
            MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
              Polynomial.aeval (MvPolynomial.X 1) (cHat a δ) =
            fallingMv 0 a * Polynomial.aeval (MvPolynomial.X 1)
              (Polynomial.C ((-2 : ℚ) ^ a) * Polynomial.X ^ k * cHat a δ) := by
          simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, MvPolynomial.algebraMap_eq]
          ring
        rw [hrearr]
        obtain ⟨hd, hl⟩ := coeffS_mul_of_deg_le hfa.1 hT.1
        rw [add_zero] at hd hl
        exact ⟨hd, by rw [hl, hfa.2, one_pow, map_one, one_mul, hT.2]⟩
      constructor
      · intro i hi
        rw [coeffS_sum]
        refine Finset.sum_eq_zero fun a ha => ?_
        have ha' : a ≤ 2 * δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        exact (ha_each a ha).1 i (by omega)
      · rw [coeffS_sum, Finset.sum_eq_single (2 * δ)]
        · rw [(ha_each (2 * δ) (Finset.mem_range.mpr (Nat.lt_succ_self _))).2, cHat_s_edge δ]
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          have hpow : (-2 : ℚ) ^ (2 * δ) = (4 : ℚ) ^ δ := by rw [pow_mul]; norm_num
          rw [hpow, mul_comm (Polynomial.C ((4 : ℚ) ^ δ)) (Polynomial.X ^ k), mul_assoc,
            ← map_mul, mul_comm (Polynomial.X ^ k)]
          congr 2
          rw [div_pow, div_pow, one_pow]
          field_simp
        · intro a ha hne
          have ha' : a < 2 * δ := by
            have := Finset.mem_range.mp ha; omega
          exact (ha_each a ha).1 (2 * δ) ha'
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    obtain ⟨hd1, hl1⟩ := coeffS_mul_of_deg_le hch_mv.1 h2f.1
    obtain ⟨hd2, hl2⟩ := coeffS_mul_of_deg_le hd1 hinner.1
    have hsum_deg : (k - δ) + (k - δ) + 2 * δ = 2 * k := by omega
    rw [hsum_deg] at hl2
    rw [hl2, hl1, hch_mv.2, h2f.2, hinner.2, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsum_mono :
      ∑ δ ∈ range (k + 1),
        Polynomial.monomial k
          (((k - δ).factorial : ℚ)⁻¹ * (2 : ℚ) ^ (k - δ) * (4 / 3 : ℚ) ^ δ * (δ.factorial : ℚ)⁻¹) =
      Polynomial.monomial k
        (∑ δ ∈ range (k + 1),
          ((k - δ).factorial : ℚ)⁻¹ * (2 : ℚ) ^ (k - δ) * (4 / 3 : ℚ) ^ δ * (δ.factorial : ℚ)⁻¹) := by
    rw [← map_sum]
  rw [hsum_mono]
  congr 1
  have hbinom :
      ∑ δ ∈ range (k + 1),
        ((k - δ).factorial : ℚ)⁻¹ * (2 : ℚ) ^ (k - δ) * (4 / 3 : ℚ) ^ δ * (δ.factorial : ℚ)⁻¹ =
      (k.factorial : ℚ)⁻¹ * (2 + 4 / 3 : ℚ) ^ k := by
    conv_rhs => rw [add_pow, Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun δ hδ => ?_
    have hδ' : δ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hδ)
    have hsub : k + 1 - 1 - δ = k - δ := by omega
    have hsub2 : k - (k - δ) = δ := by omega
    rw [hsub, hsub2]
    have hnat := Nat.choose_mul_factorial_mul_factorial (show k - δ ≤ k by omega)
    rw [hsub2] at hnat
    have hq : (Nat.choose k (k - δ) : ℚ) * ((k - δ).factorial : ℚ) * (δ.factorial : ℚ) =
        (k.factorial : ℚ) := by exact_mod_cast hnat
    have hf1 : ((k - δ).factorial : ℚ) ≠ 0 := by positivity
    have hf2 : (δ.factorial : ℚ) ≠ 0 := by positivity
    have hfk : (k.factorial : ℚ) ≠ 0 := by positivity
    field_simp [hf1, hf2, hfk]
    rw [← hq]
    ring
  rw [hbinom]
  have h10 : (2 + 4 / 3 : ℚ) = 10 / 3 := by norm_num
  rw [h10, div_pow]
  field_simp

/-! ### Projection 3: Top `t`-Degree (`≤ 2k`) and Positivity (`R_poly_coeffT_2k_pos`) -/

def TBounded (S : PowerSeries DefectCoeff) : Prop :=
  ∀ δ a r : ℕ, δ < r → ((PowerSeries.coeff δ S).coeff a).coeff r = 0

noncomputable def tLeadProj (S : PowerSeries DefectCoeff) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun δ =>
    (PowerSeries.coeff δ S).sum fun a P => Polynomial.monomial a (P.coeff δ)

private theorem coeff_tLeadProj (S : PowerSeries DefectCoeff) (δ a : ℕ) :
    (PowerSeries.coeff δ (tLeadProj S)).coeff a = ((PowerSeries.coeff δ S).coeff a).coeff δ := by
  simp only [tLeadProj, PowerSeries.coeff_mk, Polynomial.sum_def, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, Polynomial.coeff_zero]

private theorem tBounded_one : TBounded (1 : PowerSeries DefectCoeff) := by
  intro δ a r h
  rw [PowerSeries.coeff_one]
  split_ifs with hδ
  · subst hδ
    rw [Polynomial.coeff_one]
    split_ifs with ha
    · subst ha; rw [Polynomial.coeff_one, ite_eq_right (by omega)]
    · simp
  · simp

private theorem tLeadProj_one : tLeadProj (1 : PowerSeries DefectCoeff) = 1 := by
  apply PowerSeries.ext; intro δ
  apply poly_ext; intro a
  rw [coeff_tLeadProj, PowerSeries.coeff_one, PowerSeries.coeff_one]
  split_ifs with hδ
  · subst hδ; rw [Polynomial.coeff_one, Polynomial.coeff_one]; split_ifs <;> simp
  · simp

private theorem tBounded_mul {S₁ S₂ : PowerSeries DefectCoeff}
    (h₁ : TBounded S₁) (h₂ : TBounded S₂) :
    TBounded (S₁ * S₂) ∧ tLeadProj (S₁ * S₂) = tLeadProj S₁ * tLeadProj S₂ := by
  constructor
  · intro δ a r h
    rw [PowerSeries.coeff_mul, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun δp hδp => ?_
    have hδ : δp.1 + δp.2 = δ := Finset.HasAntidiagonal.mem_antidiagonal.mp hδp
    rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun ap _ => ?_
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun rp hrp => ?_
    have hr : rp.1 + rp.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hrp
    by_cases hlt : δp.1 < rp.1
    · rw [h₁ δp.1 ap.1 rp.1 hlt, zero_mul]
    · rw [h₂ δp.2 ap.2 rp.2 (by omega), mul_zero]
  · apply PowerSeries.ext; intro δ
    apply poly_ext; intro a
    rw [coeff_tLeadProj, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun δp hδp => ?_
    have hδ : δp.1 + δp.2 = δ := Finset.HasAntidiagonal.mem_antidiagonal.mp hδp
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun ap _ => ?_
    rw [coeff_tLeadProj, coeff_tLeadProj, Polynomial.coeff_mul,
      Finset.sum_eq_single (δp.1, δp.2)]
    · intro rp hrp hne
      have hr : rp.1 + rp.2 = δ := Finset.HasAntidiagonal.mem_antidiagonal.mp hrp
      by_cases h1 : δp.1 < rp.1
      · rw [h₁ δp.1 ap.1 rp.1 h1, zero_mul]
      · by_cases h2 : δp.2 < rp.2
        · rw [h₂ δp.2 ap.2 rp.2 h2, mul_zero]
        · exfalso; apply hne; ext <;> omega
    · intro hnot
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr hδ) hnot

private theorem tBounded_pow {S : PowerSeries DefectCoeff} (h : TBounded S) (r : ℕ) :
    TBounded (S ^ r) ∧ tLeadProj (S ^ r) = (tLeadProj S) ^ r := by
  induction r with
  | zero => exact ⟨tBounded_one, tLeadProj_one⟩
  | succ r ih =>
    rw [pow_succ, pow_succ]
    obtain ⟨h1, h2⟩ := tBounded_mul ih.1 h
    exact ⟨h1, by rw [h2, ih.2]⟩

private theorem tBounded_PhiHat :
    TBounded PhiHat ∧
    tLeadProj PhiHat =
      (PowerSeries.exp (Polynomial ℚ)).subst
        (PowerSeries.C (-(1 / 2 : ℚ) • Polynomial.X) * PowerSeries.X ^ 2) := by
  constructor
  · intro δ a r h
    simp only [PhiHat, PowerSeries.coeff_mk]
    split_ifs with hmod
    · rw [Polynomial.coeff_monomial_apply]
      split_ifs with ha
      · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        have hdeg : (pPoly (δ / 2)).natDegree = 2 * (δ / 2) := (pPoly_natDegree_and_lead _).1
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      · simp
    · simp
  · apply PowerSeries.ext; intro δ
    apply poly_ext; intro a
    rw [coeff_tLeadProj]
    have hq0 : PowerSeries.constantCoeff
        (PowerSeries.C (-(1 / 2 : ℚ) • Polynomial.X) * PowerSeries.X ^ 2 :
          PowerSeries (Polynomial ℚ)) = 0 := by simp
    have hhs : PowerSeries.HasSubst
        (PowerSeries.C (-(1 / 2 : ℚ) • Polynomial.X) * PowerSeries.X ^ 2 :
          PowerSeries (Polynomial ℚ)) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' hq0
    rw [PowerSeries.coeff_subst' hhs]
    simp only [PhiHat, PowerSeries.coeff_mk]
    by_cases hmod : δ % 2 = 0
    · rw [ite_eq_left hmod, finsum_eq_single _ (δ / 2)]
      · rw [mul_pow, ← map_pow, ← pow_mul, PowerSeries.coeff_C_mul_X_pow,
          ite_eq_left (by omega), PowerSeries.coeff_exp, smul_eq_mul]
        have hC : algebraMap ℚ (Polynomial ℚ) (1 / ((δ / 2).factorial : ℚ)) =
            Polynomial.C (1 / ((δ / 2).factorial : ℚ)) := rfl
        rw [hC, Polynomial.coeff_C_mul, smul_pow, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_monomial_apply]
        by_cases ha : a = δ / 2
        · subst ha
          rw [ite_eq_left rfl, ite_eq_left rfl, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
          obtain ⟨hd, hl⟩ := pPoly_natDegree_and_lead (δ / 2)
          have hδeq : δ = (pPoly (δ / 2)).natDegree := by omega
          have hlc : (pPoly (δ / 2)).coeff (pPoly (δ / 2)).natDegree =
              1 / ((2 : ℚ) ^ (δ / 2) * ((δ / 2).factorial : ℚ)) := hl
          rw [← hδeq] at hlc
          rw [hlc, neg_eq_neg_one_mul (1 / 2 : ℚ), mul_pow, div_pow, one_pow]
          field_simp
        · rw [ite_eq_right ha, ite_eq_right (Ne.symm ha)]
          simp
      · intro r hr
        rw [mul_pow, ← map_pow, ← pow_mul, PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega),
          smul_zero]
    · rw [ite_eq_right hmod, Polynomial.coeff_zero, Polynomial.coeff_zero]
      symm
      rw [finsum_eq_zero_of_forall_eq_zero]
      · simp
      · intro r
        rw [mul_pow, ← map_pow, ← pow_mul, PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega),
          smul_zero]

private theorem tBounded_EHat :
    TBounded EHat ∧
    tLeadProj EHat =
      PowerSeries.C (-2 * Polynomial.X) * PowerSeries.X +
        PowerSeries.C (-Polynomial.X) * PowerSeries.X ^ 2 := by
  constructor
  · intro δ a r h
    simp only [EHat, PowerSeries.coeff_mk]
    split_ifs with hδ
    · simp
    · rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      split_ifs with h2m
      · rw [Polynomial.coeff_monomial_apply]
        split_ifs with ha
        · rcases epsShift_natDegree_add_le m δ hm.1 (by omega) h2m with h0 | hdeg
          · rw [h0, Polynomial.coeff_zero]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        · simp
      · simp
  · apply PowerSeries.ext; intro δ
    apply poly_ext; intro a
    rw [coeff_tLeadProj, map_add, Polynomial.coeff_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul]
    simp only [EHat, PowerSeries.coeff_mk]
    match δ with
    | 0 => simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    | 1 =>
      simp only [Nat.one_ne_zero, ↓reduceIte, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
        OfNat.one_ne_ofNat, mul_one, mul_zero, Polynomial.coeff_zero, add_zero]
      have hIcc : Finset.Icc 1 (1 + 1) = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      simp only [show (1 : ℕ) ≤ 2 * 1 by omega, show (1 : ℕ) ≤ 2 * 2 by omega, ↓reduceIte,
        show 2 * 1 - 1 = 1 by omega, show 2 * 2 - 1 = 3 by omega,
        epsShift_one_one, epsShift_two_three]
      match a with
      | 0 => simp
      | 1 => simp [Polynomial.coeff_one, Polynomial.coeff_X]
      | k + 2 =>
        have h1 : (-2 * Polynomial.X : Polynomial ℚ) = Polynomial.C (-2) * Polynomial.X ^ 1 := by
          rw [pow_one, map_neg, map_ofNat]
        rw [h1, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
        simp [Finsupp.single_apply]
        split_ifs <;> simp
    | 2 =>
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
        OfNat.ofNat_ne_one, mul_zero, mul_one, Polynomial.coeff_zero, zero_add]
      have hIcc : Finset.Icc 1 (2 + 1) = {1, 2, 3} := by decide
      rw [hIcc]
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
      simp only [show (2 : ℕ) ≤ 2 * 1 by omega, show (2 : ℕ) ≤ 2 * 2 by omega,
        show (2 : ℕ) ≤ 2 * 3 by omega, ↓reduceIte, show 2 * 1 - 2 = 0 by omega, epsShift_one_zero]
      have h2_deg : (epsShift 2 (2 * 2 - 2)).coeff 2 = 0 := by
        rcases epsShift_natDegree_add_le 2 2 (by omega) (by omega) (by omega) with h0 | hdeg
        · rw [h0, Polynomial.coeff_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h3_deg : (epsShift 3 (2 * 3 - 2)).coeff 2 = 0 := by
        rcases epsShift_natDegree_add_le 3 2 (by omega) (by omega) (by omega) with h0 | hdeg
        · rw [h0, Polynomial.coeff_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
      match a with
      | 0 => simp
      | 1 => simp
      | k + 2 =>
        have h1 : (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1) * Polynomial.X ^ 1 := by
          rw [pow_one, map_neg, map_one, neg_one_mul]
        rw [h1, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
        simp
        split_ifs <;> simp [h2_deg, h3_deg]
    | d' + 3 =>
      have hne0 : d' + 3 ≠ 0 := by omega
      have hne1 : d' + 3 ≠ 1 := by omega
      have hne2 : d' + 3 ≠ 2 := by omega
      rw [PowerSeries.coeff_X, PowerSeries.coeff_X_pow, ite_eq_right hne1, ite_eq_right hne2,
        mul_zero, mul_zero, Polynomial.coeff_zero, add_zero, ite_eq_right hne0,
        Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      split_ifs with h2m
      · have hm2 : 2 ≤ m := by omega
        rw [Polynomial.coeff_monomial_apply]
        split_ifs
        · rcases epsShift_natDegree_add_le m (d' + 3) hm.1 (by omega) h2m with h0 | hdeg
          · rw [h0, Polynomial.coeff_zero]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        · simp
      · simp

private theorem tBounded_exp_EHat :
    TBounded ((PowerSeries.exp DefectCoeff).subst EHat) ∧
    tLeadProj ((PowerSeries.exp DefectCoeff).subst EHat) =
      (PowerSeries.exp (Polynomial ℚ)).subst (tLeadProj EHat) := by
  have hhs : PowerSeries.HasSubst EHat := PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_EHat
  have ht0 : PowerSeries.constantCoeff (tLeadProj EHat) = 0 := by rw [tBounded_EHat.2]; simp
  have hhs2 : PowerSeries.HasSubst (tLeadProj EHat) := PowerSeries.HasSubst.of_constantCoeff_zero' ht0
  constructor
  · intro δ' a' r' h'
    rw [PowerSeries.coeff_subst' hhs, finsum_eq_sum_of_support_subset _ (s := range (δ' + 1))]
    · rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Algebra.smul_def, PowerSeries.coeff_exp]
      have hC : algebraMap ℚ DefectCoeff (1 / (k.factorial : ℚ)) =
          Polynomial.C (Polynomial.C (1 / (k.factorial : ℚ))) := rfl
      rw [hC, Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, (tBounded_pow tBounded_EHat.1 k).1 δ' a' r' h', mul_zero]
    · intro k hk
      rw [Function.mem_support] at hk; rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge; push Not at hge
      exact hk (by rw [coeff_pow_eq_zero_of_lt constantCoeff_EHat (by omega), smul_zero])
  · apply PowerSeries.ext; intro δ'
    apply poly_ext; intro a'
    rw [coeff_tLeadProj, PowerSeries.coeff_subst' hhs, PowerSeries.coeff_subst' hhs2]
    rw [finsum_eq_sum_of_support_subset _ (s := range (δ' + 1)),
      finsum_eq_sum_of_support_subset _ (s := range (δ' + 1))]
    · rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
      have hC1 : algebraMap ℚ DefectCoeff (1 / (k.factorial : ℚ)) =
          Polynomial.C (Polynomial.C (1 / (k.factorial : ℚ))) := rfl
      have hC2 : algebraMap ℚ (Polynomial ℚ) (1 / (k.factorial : ℚ)) =
          Polynomial.C (1 / (k.factorial : ℚ)) := rfl
      rw [hC1, hC2, Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_self,
        RingHom.id_apply, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul]
      congr 1
      rw [← (tBounded_pow tBounded_EHat.1 k).2, coeff_tLeadProj]
    · intro k hk
      rw [Function.mem_support] at hk; rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge; push Not at hge
      exact hk (by rw [coeff_pow_eq_zero_of_lt ht0 (by omega), smul_zero])
    · intro k hk
      rw [Function.mem_support] at hk; rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge; push Not at hge
      exact hk (by rw [coeff_pow_eq_zero_of_lt constantCoeff_EHat (by omega), smul_zero])

private theorem coeff_exp_pos_quad_nonneg (δ a : ℕ) :
    (0 : ℚ) ≤ (PowerSeries.coeff δ ((PowerSeries.exp (Polynomial ℚ)).subst
      (PowerSeries.C (4 * Polynomial.X) * PowerSeries.X +
        PowerSeries.C (3 * Polynomial.X) * PowerSeries.X ^ 2 : PowerSeries (Polynomial ℚ)))).coeff a := by
  set E₂ : PowerSeries (Polynomial ℚ) :=
    PowerSeries.C (4 * Polynomial.X) * PowerSeries.X +
      PowerSeries.C (3 * Polynomial.X) * PowerSeries.X ^ 2
  have hE20 : PowerSeries.constantCoeff E₂ = 0 := by simp [E₂]
  have hhs2 : PowerSeries.HasSubst E₂ := PowerSeries.HasSubst.of_constantCoeff_zero' hE20
  have hE2_nn : ∀ n m, (0 : ℚ) ≤ (PowerSeries.coeff n E₂).coeff m := by
    intro n m
    dsimp only [E₂]
    rw [map_add, Polynomial.coeff_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    split_ifs <;> simp <;>
      (rw [Polynomial.coeff_X]; split_ifs <;> norm_num)
  have hpow_nn : ∀ r n m, (0 : ℚ) ≤ (PowerSeries.coeff n (E₂ ^ r)).coeff m := by
    intro r
    induction r with
    | zero =>
      intro n m
      rw [pow_zero, PowerSeries.coeff_one]
      split_ifs
      · rw [Polynomial.coeff_one]; split_ifs <;> norm_num
      · simp
    | succ r ih =>
      intro n m
      rw [pow_succ, PowerSeries.coeff_mul, Polynomial.finsetSum_coeff]
      refine Finset.sum_nonneg fun xy _ => ?_
      rw [Polynomial.coeff_mul]
      exact Finset.sum_nonneg fun ab _ => mul_nonneg (ih xy.1 ab.1) (hE2_nn xy.2 ab.2)
  rw [PowerSeries.coeff_subst' hhs2, finsum_eq_sum_of_support_subset _ (s := range (δ + 1))]
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_nonneg fun r _ => ?_
    rw [PowerSeries.coeff_exp, smul_eq_mul]
    have hC : algebraMap ℚ (Polynomial ℚ) (1 / (r.factorial : ℚ)) =
        Polynomial.C (1 / (r.factorial : ℚ)) := rfl
    rw [hC, Polynomial.coeff_C_mul]
    exact mul_nonneg (by positivity) (hpow_nn r δ a)
  · intro r hr
    rw [Function.mem_support] at hr; rw [Finset.coe_range, Set.mem_Iio]
    by_contra hge; push Not at hge
    exact hr (by rw [coeff_pow_eq_zero_of_lt hE20 (by omega), smul_zero])

/-- Nonnegativity of `(-2)^a * [t^δ] cHat a δ` for ALL `a, δ`, and exact value `1` at `a = δ = 0`. -/
theorem cHat_t_lead_nonneg :
    (∀ δ a r : ℕ, δ < r → (cHat a δ).coeff r = 0) ∧
    (∀ δ a : ℕ, 0 ≤ (-2 : ℚ) ^ a * (cHat a δ).coeff δ) ∧
    (cHat 0 0).coeff 0 = 1 := by
  have hEexp := tBounded_exp_EHat
  obtain ⟨hF_bnd, hF_proj⟩ := tBounded_mul tBounded_PhiHat.1 hEexp.1
  rw [tBounded_PhiHat.2, hEexp.2, tBounded_EHat.2] at hF_proj
  have hcomb :
      tLeadProj FHat =
        (PowerSeries.exp (Polynomial ℚ)).subst
          (PowerSeries.C (-2 * Polynomial.X) * PowerSeries.X +
            PowerSeries.C (-(3 / 2 : ℚ) • Polynomial.X) * PowerSeries.X ^ 2) := by
    unfold FHat
    rw [hF_proj, ← exp_subst_add (by simp) (by simp)]
    apply congrArg ((PowerSeries.exp (Polynomial ℚ)).subst)
    have hcoeff : -(1 / 2 : ℚ) • (Polynomial.X : Polynomial ℚ) + -Polynomial.X =
        -(3 / 2 : ℚ) • Polynomial.X := by
      simp only [Polynomial.smul_eq_C_mul]
      rw [show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1) * Polynomial.X by simp,
        ← add_mul, ← map_add]
      congr 1; norm_num
    rw [add_left_comm, ← add_mul, ← map_add, hcoeff]
  -- Rescale `u ↦ -2 * u` via `Polynomial.eval₂RingHom`!
  let resc : Polynomial ℚ →+* Polynomial ℚ :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (-2 : ℚ) * Polynomial.X)
  have hresc_coeff : ∀ P : Polynomial ℚ, ∀ a : ℕ, (resc P).coeff a = (-2 : ℚ) ^ a * P.coeff a := by
    intro P a
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq, mul_add]
    | monomial m c =>
      simp only [resc, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, mul_pow, ← map_pow,
        ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial_apply]
      split_ifs with h1 h2
      · subst h1; ring
      · omega
      · omega
      · simp
  have hmap_exp : PowerSeries.map resc (tLeadProj FHat) =
      (PowerSeries.exp (Polynomial ℚ)).subst
        (PowerSeries.C (4 * Polynomial.X) * PowerSeries.X +
          PowerSeries.C (3 * Polynomial.X) * PowerSeries.X ^ 2) := by
    rw [hcomb]
    set E₁ : PowerSeries (Polynomial ℚ) :=
      PowerSeries.C (-2 * Polynomial.X) * PowerSeries.X +
        PowerSeries.C (-(3 / 2 : ℚ) • Polynomial.X) * PowerSeries.X ^ 2
    set E₂ : PowerSeries (Polynomial ℚ) :=
      PowerSeries.C (4 * Polynomial.X) * PowerSeries.X +
        PowerSeries.C (3 * Polynomial.X) * PowerSeries.X ^ 2
    have hE10 : PowerSeries.constantCoeff E₁ = 0 := by simp [E₁]
    have hE20 : PowerSeries.constantCoeff E₂ = 0 := by simp [E₂]
    have hmapE : PowerSeries.map resc E₁ = E₂ := by
      have hr1 : resc (-2 * Polynomial.X) = 4 * Polynomial.X := by
        apply poly_ext; intro n
        rw [hresc_coeff,
          show (-2 * Polynomial.X : Polynomial ℚ) = Polynomial.C (-2) * Polynomial.X ^ 1 by
            rw [pow_one, map_neg, map_ofNat],
          show (4 * Polynomial.X : Polynomial ℚ) = Polynomial.C 4 * Polynomial.X ^ 1 by
            rw [pow_one, map_ofNat],
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · subst h; norm_num
        · simp
      have hr2 : resc (-(3 / 2 : ℚ) • Polynomial.X) = 3 * Polynomial.X := by
        apply poly_ext; intro n
        rw [hresc_coeff, Polynomial.smul_eq_C_mul,
          show (Polynomial.X : Polynomial ℚ) = Polynomial.X ^ 1 by rw [pow_one],
          show (3 * Polynomial.X ^ 1 : Polynomial ℚ) = Polynomial.C 3 * Polynomial.X ^ 1 by
            rw [map_ofNat],
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · subst h; norm_num
        · simp
      apply PowerSeries.ext; intro n
      dsimp only [E₁, E₂]
      rw [PowerSeries.coeff_map, map_add, map_add, map_add, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      match n with
      | 0 => simp
      | 1 => simp only [↓reduceIte, OfNat.one_ne_ofNat, mul_one, mul_zero, map_zero, add_zero, hr1]
      | 2 => simp only [OfNat.ofNat_ne_one, ↓reduceIte, mul_zero, mul_one, map_zero, zero_add, hr2]
      | k + 3 =>
        have h1 : k + 3 ≠ 1 := by omega
        have h2 : k + 3 ≠ 2 := by omega
        simp [h1, h2]
    have hhs1 : PowerSeries.HasSubst E₁ := PowerSeries.HasSubst.of_constantCoeff_zero' hE10
    have hhs2 : PowerSeries.HasSubst E₂ := PowerSeries.HasSubst.of_constantCoeff_zero' hE20
    apply PowerSeries.ext; intro n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_subst' hhs1, PowerSeries.coeff_subst' hhs2]
    rw [finsum_eq_sum_of_support_subset _ (s := range (n + 1)),
      finsum_eq_sum_of_support_subset _ (s := range (n + 1))]
    · rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [PowerSeries.coeff_exp, smul_eq_mul, smul_eq_mul, map_mul,
        RingHom.map_rat_algebraMap, ← PowerSeries.coeff_map, map_pow, hmapE]
    · intro r hr
      rw [Function.mem_support] at hr; rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge; push Not at hge
      exact hr (by rw [coeff_pow_eq_zero_of_lt hE20 (by omega), smul_zero])
    · intro r hr
      rw [Function.mem_support] at hr; rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge; push Not at hge
      exact hr (by rw [coeff_pow_eq_zero_of_lt hE10 (by omega), smul_zero])
  refine ⟨hF_bnd, ?_, ?_⟩
  · intro δ a
    have h1 := congrArg (fun S => (PowerSeries.coeff δ S).coeff a) hmap_exp
    rw [PowerSeries.coeff_map, hresc_coeff, coeff_tLeadProj] at h1
    unfold cHat
    rw [h1]
    exact coeff_exp_pos_quad_nonneg δ a
  · have h0 := congrArg (fun S => (PowerSeries.coeff 0 S).coeff 0) hcomb
    rw [coeff_tLeadProj] at h0
    unfold cHat
    rw [h0]
    have hE1_0 : PowerSeries.constantCoeff
        (PowerSeries.C (-2 * Polynomial.X) * PowerSeries.X +
          PowerSeries.C (-(3 / 2 : ℚ) • Polynomial.X) * PowerSeries.X ^ 2 :
          PowerSeries (Polynomial ℚ)) = 0 := by simp
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_exp_subst hE1_0,
      AddMonoidAlgebra.coeff_one_zero]

/-- Theorem 1(c) part 2: positivity and exact lower bound of `[t^{2k}] R_poly k` at `s0 ≥ ⌈k/2⌉`. -/
theorem R_poly_coeffT_2k_pos (k s0 : ℕ) (hs : (k + 1) / 2 ≤ s0) :
    ((Nat.descFactorial (2 * s0) k : ℚ) / (k.factorial : ℚ)) ≤
      (coeffT (2 * k) (R_poly k)).eval (s0 : ℚ) ∧
    0 < (coeffT (2 * k) (R_poly k)).eval (s0 : ℚ) := by
  have h2s0 : k ≤ 2 * s0 := by omega
  -- Evaluate via `coeff_evalS_eq_eval_coeffT`: `(coeffT (2k) (R_poly k)).eval s0 = (evalS s0 (R_poly k)).coeff (2k)`!
  rw [← coeff_evalS_eq_eval_coeffT]
  unfold R_poly
  rw [map_sum, Polynomial.finsetSum_coeff]
  -- Evaluate `evalS s0` on every `(δ, a)` term!
  have hterm : ∀ δ ∈ range (k + 1),
      (evalS (s0 : ℚ)
        (chooseMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ) *
          fallingMvAt (2 * MvPolynomial.X 0 - MvPolynomial.C (δ : ℚ)) (k - δ) *
          ∑ a ∈ range (2 * δ + 1),
            MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
              Polynomial.aeval (MvPolynomial.X 1) (cHat a δ))).coeff (2 * k) =
      ((Nat.descFactorial (2 * s0 - δ) (k - δ) : ℚ) / ((k - δ).factorial : ℚ)) *
        ∑ a ∈ range (2 * δ + 1),
          (Nat.descFactorial s0 a : ℚ) * ((-2 : ℚ) ^ a * (cHat a δ).coeff δ) := by
    intro δ hδ
    have hδ' : δ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hδ)
    have h1_ch : evalS (s0 : ℚ) (chooseMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ)) =
        Polynomial.C (((k - δ).factorial : ℚ)⁻¹) *
          (descPochhammer ℚ (k - δ)).comp (Polynomial.X + Polynomial.C ((s0 : ℚ) - 1)) := by
      unfold chooseMvAt fallingMvAt
      rw [map_mul]
      have hC : evalS (s0 : ℚ) (MvPolynomial.C (((k - δ).factorial : ℚ)⁻¹)) =
          Polynomial.C (((k - δ).factorial : ℚ)⁻¹) := by simp [evalS]
      rw [hC]
      congr 1
      have hP : evalS (s0 : ℚ) (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) =
          Polynomial.X + Polynomial.C ((s0 : ℚ) - 1) := by
        simp [evalS]; ring
      induction (k - δ) with
      | zero => simp
      | succ r ihr =>
        rw [descPochhammer_succ_right, map_mul, map_sub, Polynomial.aeval_X, map_natCast,
          map_mul, map_sub, map_natCast, Polynomial.mul_comp, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.natCast_comp, ihr, hP]
    have h1_ch_deg :
        (evalS (s0 : ℚ) (chooseMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ))).natDegree ≤ k - δ ∧
        (evalS (s0 : ℚ) (chooseMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ))).coeff (k - δ) =
          ((k - δ).factorial : ℚ)⁻¹ := by
      rw [h1_ch]
      have hmon : ((descPochhammer ℚ (k - δ)).comp (Polynomial.X + Polynomial.C ((s0 : ℚ) - 1))).Monic := by
        have h1 : (Polynomial.X + Polynomial.C ((s0 : ℚ) - 1) : Polynomial ℚ).Monic :=
          Polynomial.monic_X_add_C _
        exact (monic_descPochhammer ℚ (k - δ)).comp h1
          (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
      have hdeg : ((descPochhammer ℚ (k - δ)).comp (Polynomial.X + Polynomial.C ((s0 : ℚ) - 1))).natDegree =
          k - δ := by
        rw [Polynomial.natDegree_comp, descPochhammer_natDegree, Polynomial.natDegree_X_add_C, mul_one]
      refine ⟨le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq hdeg), ?_⟩
      have hlc : ((descPochhammer ℚ (k - δ)).comp (Polynomial.X + Polynomial.C ((s0 : ℚ) - 1))).coeff (k - δ) = 1 := by
        conv_lhs => arg 2; rw [← hdeg]
        exact hmon.leadingCoeff
      rw [Polynomial.coeff_C_mul, hlc, mul_one]
    have h2_fall : evalS (s0 : ℚ)
        (fallingMvAt (2 * MvPolynomial.X 0 - MvPolynomial.C (δ : ℚ)) (k - δ)) =
        Polynomial.C ((Nat.descFactorial (2 * s0 - δ) (k - δ) : ℚ)) := by
      have hval : evalS (s0 : ℚ) (2 * MvPolynomial.X 0 - MvPolynomial.C (δ : ℚ)) =
          Polynomial.C ((2 * s0 - δ : ℕ) : ℚ) := by
        simp only [evalS, map_sub, map_mul, map_ofNat, MvPolynomial.eval₂Hom_X',
          MvPolynomial.eval₂Hom_C, Matrix.cons_val_zero]
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, map_sub, map_mul, map_ofNat]
      rw [evalS_fallingMvAt_const (s0 : ℚ) _ _ hval (k - δ), descPochhammer_eval_eq_descFactorial]
    have h3_inner : ∀ a : ℕ,
        evalS (s0 : ℚ) (MvPolynomial.C ((-2 : ℚ) ^ a) * fallingMv 0 a * (MvPolynomial.X 1) ^ k *
          Polynomial.aeval (MvPolynomial.X 1) (cHat a δ)) =
        Polynomial.C ((-2 : ℚ) ^ a * (Nat.descFactorial s0 a : ℚ)) * Polynomial.X ^ k * cHat a δ := by
      intro a
      have hf : evalS (s0 : ℚ) (fallingMv 0 a) = Polynomial.C ((Nat.descFactorial s0 a : ℚ)) := by
        have h1 := evalS_fallingMvAt_const (s0 : ℚ) (MvPolynomial.X 0) (s0 : ℚ) (by simp [evalS]) a
        change evalS (s0 : ℚ) (fallingMv 0 a) = _ at h1
        rw [h1, descPochhammer_eval_eq_descFactorial]
      have hca : evalS (s0 : ℚ) (Polynomial.aeval (MvPolynomial.X 1) (cHat a δ)) = cHat a δ := by
        induction (cHat a δ) using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial m c => simp [evalS, ← Polynomial.C_mul_X_pow_eq_monomial]
      rw [map_mul, map_mul, map_mul, hf, hca]
      have hC : evalS (s0 : ℚ) (MvPolynomial.C ((-2 : ℚ) ^ a)) = Polynomial.C ((-2 : ℚ) ^ a) := by
        simp [evalS]
      have hX1k : evalS (s0 : ℚ) ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ k) =
          Polynomial.X ^ k := by
        rw [map_pow]; simp [evalS]
      rw [hC, hX1k, ← map_mul]
    rw [map_mul (evalS _), map_mul (evalS _), map_sum (evalS _), h2_fall]
    simp_rw [h3_inner]
    set P1 := evalS (s0 : ℚ) (chooseMvAt (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) (k - δ))
    set P2 := ∑ a ∈ range (2 * δ + 1),
        Polynomial.C ((-2 : ℚ) ^ a * (Nat.descFactorial s0 a : ℚ)) * Polynomial.X ^ k * cHat a δ
    have hP2_gt : ∀ r > k + δ, P2.coeff r = 0 := by
      intro r hr
      dsimp only [P2]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs with hrk
      · rw [cHat_t_lead_nonneg.1 δ a (r - k) (by omega), mul_zero]
      · simp
    have hP2_top : P2.coeff (k + δ) =
        ∑ a ∈ range (2 * δ + 1),
          (Nat.descFactorial s0 a : ℚ) * ((-2 : ℚ) ^ a * (cHat a δ).coeff δ) := by
      dsimp only [P2]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_left (by omega),
        show k + δ - k = δ by omega]
      ring
    have hrearr : P1 * Polynomial.C (Nat.descFactorial (2 * s0 - δ) (k - δ) : ℚ) * P2 =
        Polynomial.C (Nat.descFactorial (2 * s0 - δ) (k - δ) : ℚ) * (P1 * P2) := by ring
    rw [hrearr, Polynomial.coeff_C_mul, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (k - δ, k + δ)]
    · rw [h1_ch_deg.2, hP2_top]
      ring
    · intro ab hab hne
      have hsum : ab.1 + ab.2 = 2 * k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases h1 : k - δ < ab.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1_ch_deg.1 h1), zero_mul]
      · by_cases h2 : k + δ < ab.2
        · rw [hP2_gt ab.2 h2, mul_zero]
        · exfalso; apply hne; ext <;> omega
    · intro hnot
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot
  rw [Finset.sum_congr rfl hterm]
  have hge :
      ((Nat.descFactorial (2 * s0) k : ℚ) / (k.factorial : ℚ)) ≤
        ∑ δ ∈ range (k + 1),
          ((Nat.descFactorial (2 * s0 - δ) (k - δ) : ℚ) / ((k - δ).factorial : ℚ)) *
            ∑ a ∈ range (2 * δ + 1),
              (Nat.descFactorial s0 a : ℚ) * ((-2 : ℚ) ^ a * (cHat a δ).coeff δ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, mul_zero, zero_add, Finset.sum_range_one, Nat.descFactorial_zero,
      Nat.cast_one, pow_zero, cHat_t_lead_nonneg.2.2, mul_one]
    have hrest : 0 ≤ ∑ δ ∈ range k,
        ((Nat.descFactorial (2 * s0 - (δ + 1)) (k - (δ + 1)) : ℚ) / ((k - (δ + 1)).factorial : ℚ)) *
          ∑ a ∈ range (2 * (δ + 1) + 1),
            (Nat.descFactorial s0 a : ℚ) * ((-2 : ℚ) ^ a * (cHat a (δ + 1)).coeff (δ + 1)) := by
      refine Finset.sum_nonneg fun δ _ => mul_nonneg (by positivity) ?_
      refine Finset.sum_nonneg fun a _ =>
        mul_nonneg (Nat.cast_nonneg _) (cHat_t_lead_nonneg.2.1 (δ + 1) a)
    linarith
  have hpos : (0 : ℚ) < (Nat.descFactorial (2 * s0) k : ℚ) / (k.factorial : ℚ) := by
    have hdf : 0 < Nat.descFactorial (2 * s0) k := Nat.descFactorial_pos.mpr h2s0
    positivity
  exact ⟨hge, lt_of_lt_of_le hpos hge⟩

end ReaddyModuli
