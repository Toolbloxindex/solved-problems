module

public import ConradiErk.RatioReduction

/-!
# MainTheorem: Master 2m+1 Bound, Conjecture 6.2 (Theorem 1), and Theorem 2 Positive Bounds

This module proves:

1. **Master Polynomial-Ratio Counting Theorem (`erk_ratio_system_upper_bound`):**
   For any polynomials `D, A, B, C : Polynomial ℝ` strictly positive on `[0, ∞)` with
   `deg A ≤ m`, `deg B = m`, `deg C = m + 1`, positive leading coefficients for `B, C`,
   and any conserved totals `S, E, F > 0`, the enzyme-ratio system (1) has at most
   `2 * m + 1` distinct positive solutions `(s, r, z) ∈ ℝ_{>0}^3`, covering both the regular
   case `Q(E/F) ≠ 0` (forced inadmissible positive root via IVT) and the exceptional fiber
   `Q(E/F) = 0` (multiplicity-2 factor cancellation plus strict monotonicity along `r = E/F`).
2. **Theorem 1 (Conjecture 6.2 of Conradi, Obatake, Shiu, and Tang 2021):**
   - `conradi_erk_conj_6_2_upper_bound`: every stoichiometric compatibility class of the
     minimally bistable ERK subnetwork has at most 3 distinct positive steady states.
   - `conradi_erk_no_four_steady_states`: clean 4-point exclusion corollary.
   - `conradi_erk_conj_6_2_attained`: exact rational witness `(46, 13, 13)` attaining
     `S.Finite ∧ S.ncard = 3` on the literal 12-species mass-action ODEs.
3. **Theorem 2 (Obatake, Shiu, Tang, and Torres 2019, Conjecture 5.10 positive counts):**
   - `full_erk_at_most_five`: full 18-rate ERK network has at most 5 distinct positive
     steady states in every compatibility class (improving the mixed-volume bound `7 -> 5`).
   - `full_erk_no_lon_at_most_three` & `full_erk_no_kon_at_most_three`: full ERK network
     with `l_on = 0` or `k_on = 0` has at most 3 distinct positive steady states in every class.
   - `full_erk_no_kon_attained`: concrete 17-positive-rate witness attaining exact `ncard = 3`
     for the full ERK network with `k_on = 0`.
-/

@[expose] public section


namespace ConradiErk

open Polynomial

/-! ## 1. Eliminant Polynomials `Q, H, P` and Algebraic Identities (RESULT.md Section 3) -/

/-- Auxiliary polynomial `Q(r) = A(r) - r B(r)`. -/
noncomputable def elimQ (A B : Polynomial ℝ) : Polynomial ℝ :=
  A - X * B

/-- Auxiliary polynomial `H(r) = F A(r) - E B(r)`. -/
noncomputable def elimH (A B : Polynomial ℝ) (E F : ℝ) : Polynomial ℝ :=
  C F * A - C E * B

/-- Eliminant polynomial `P(r) = (E - r F) C(r) Q(r) - (r + 1) r H(r)^2 - Δ r H(r) Q(r)`
where `Δ = S - E - F` (`RESULT.md` eq. (2)). -/
noncomputable def elimP (A B C_p : Polynomial ℝ) (S E F : ℝ) : Polynomial ℝ :=
  let Q := elimQ A B
  let H := elimH A B E F
  let Δ := S - E - F
  (C E - C F * X) * C_p * Q - (X + 1) * X * H ^ 2 - C Δ * X * H * Q

lemma eval_elimQ (A B : Polynomial ℝ) (r : ℝ) :
    (elimQ A B).eval r = A.eval r - r * B.eval r := by
  simp [elimQ]

lemma eval_elimH (A B : Polynomial ℝ) (E F r : ℝ) :
    (elimH A B E F).eval r = F * A.eval r - E * B.eval r := by
  simp [elimH]

lemma eval_elimP (A B C_p : Polynomial ℝ) (S E F r : ℝ) :
    (elimP A B C_p S E F).eval r =
      (E - F * r) * C_p.eval r * (elimQ A B).eval r -
        (r + 1) * r * ((elimH A B E F).eval r) ^ 2 -
        (S - E - F) * r * (elimH A B E F).eval r * (elimQ A B).eval r := by
  simp [elimP, elimQ, elimH]

/-- Key algebraic relation `F * Q = H + (E - F * X) * B`. -/
lemma C_mul_elimQ_eq (A B : Polynomial ℝ) (E F : ℝ) :
    C F * elimQ A B = elimH A B E F + (C E - C F * X) * B := by
  simp only [elimQ, elimH]
  ring

lemma elimH_eval_ratio (A B : Polynomial ℝ) {E F : ℝ} (hF : F ≠ 0) :
    (elimH A B E F).eval (E / F) = F * (elimQ A B).eval (E / F) := by
  simp only [eval_elimH, eval_elimQ]
  field_simp

lemma elimP_eval_zero (A B C_p : Polynomial ℝ) (S E F : ℝ) :
    (elimP A B C_p S E F).eval 0 = E * C_p.eval 0 * A.eval 0 := by
  simp [eval_elimP, eval_elimQ]

lemma elimP_eval_ratio (A B C_p : Polynomial ℝ) (S E : ℝ) {F : ℝ} (hF : F ≠ 0) :
    (elimP A B C_p S E F).eval (E / F) =
      -(E / F) * F * S * ((elimQ A B).eval (E / F)) ^ 2 := by
  rw [eval_elimP, elimH_eval_ratio A B hF]
  field_simp
  ring

lemma elimP_eval_of_elimH_zero (A B C_p : Polynomial ℝ) (S E F r : ℝ)
    (hF : F ≠ 0) (hH : (elimH A B E F).eval r = 0) :
    (elimP A B C_p S E F).eval r = F * (E / F - r) ^ 2 * C_p.eval r * B.eval r := by
  have hQ : F * (elimQ A B).eval r = (E - F * r) * B.eval r := by
    have h := congr_arg (Polynomial.eval r) (C_mul_elimQ_eq A B E F)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X] at h
    linarith
  rw [eval_elimP, hH]
  have hQ' : (elimQ A B).eval r = (E - F * r) * B.eval r / F := eq_div_of_mul_eq hF (by linarith)
  rw [hQ']
  field_simp
  ring

/-- Degree, leading coefficient, and constant-term sign of `elimP`. -/
lemma elimP_degree_and_signs {m : ℕ} {A B C_p : Polynomial ℝ} {S E F : ℝ}
    (hE : 0 < E) (hF : 0 < F)
    (hA0 : 0 < A.eval 0) (hC0 : 0 < C_p.eval 0)
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree = m) (hC_deg : C_p.natDegree = m + 1)
    (hB_lead : 0 < B.leadingCoeff) (hC_lead : 0 < C_p.leadingCoeff) :
    (elimP A B C_p S E F).natDegree = 2 * m + 3 ∧
    (elimP A B C_p S E F).leadingCoeff = F * C_p.leadingCoeff * B.leadingCoeff ∧
    0 < (elimP A B C_p S E F).leadingCoeff ∧
    0 < (elimP A B C_p S E F).eval 0 := by
  have hB_ne : B ≠ 0 := by intro h; simp [h] at hB_lead
  have hC_ne : C_p ≠ 0 := by intro h; simp [h] at hC_lead
  have hXB_deg : (X * B).natDegree = m + 1 := by
    rw [Polynomial.natDegree_X_mul hB_ne, hB_deg]
  have hXB_lead : (X * B).leadingCoeff = B.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul]
  have hQ_deg : (elimQ A B).natDegree = m + 1 := by
    have hlt : A.natDegree < (-(X * B)).natDegree := by
      rw [Polynomial.natDegree_neg, hXB_deg]; omega
    rw [show elimQ A B = A + -(X * B) by simp [elimQ, sub_eq_add_neg],
      Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_neg, hXB_deg]
  have hQ_lead : (elimQ A B).leadingCoeff = -B.leadingCoeff := by
    have hlt : A.natDegree < (-(X * B)).natDegree := by
      rw [Polynomial.natDegree_neg, hXB_deg]; omega
    rw [show elimQ A B = A + -(X * B) by simp [elimQ, sub_eq_add_neg],
      Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlt),
      Polynomial.leadingCoeff_neg, hXB_lead]
  have hQ_ne : elimQ A B ≠ 0 := by
    intro h; rw [h, Polynomial.leadingCoeff_zero] at hQ_lead; linarith
  have hEF_deg : (C E - C F * X).natDegree = 1 := by
    have hlt : (C E).natDegree < (-(C F * X)).natDegree := by
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ hF.ne']
      exact Nat.zero_lt_one
    rw [show C E - C F * X = C E + -(C F * X) from sub_eq_add_neg _ _,
      Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_neg,
      Polynomial.natDegree_C_mul_X _ hF.ne']
  have hEF_lead : (C E - C F * X).leadingCoeff = -F := by
    rw [Polynomial.leadingCoeff, hEF_deg]
    simp [Polynomial.coeff_C]
  have hEF_ne : C E - C F * X ≠ 0 := by
    intro h; rw [h, Polynomial.leadingCoeff_zero] at hEF_lead; linarith
  -- Term 1: `T1 = (C E - C F * X) * C_p * Q`.
  set T1 : Polynomial ℝ := (C E - C F * X) * C_p * elimQ A B
  have hT1_deg : T1.natDegree = 2 * m + 3 := by
    have hne1 : (C E - C F * X) * C_p ≠ 0 := mul_ne_zero hEF_ne hC_ne
    rw [show T1 = (C E - C F * X) * C_p * elimQ A B from rfl,
      Polynomial.natDegree_mul hne1 hQ_ne,
      Polynomial.natDegree_mul hEF_ne hC_ne,
      hEF_deg, hC_deg, hQ_deg]
    omega
  have hT1_lead : T1.leadingCoeff = F * C_p.leadingCoeff * B.leadingCoeff := by
    rw [show T1 = (C E - C F * X) * C_p * elimQ A B from rfl,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, hEF_lead, hQ_lead]
    ring
  -- Term 2 + Term 3: degree ≤ 2 * m + 2 < 2 * m + 3.
  have hH_deg : (elimH A B E F).natDegree ≤ m := by
    calc (elimH A B E F).natDegree
        ≤ max (C F * A).natDegree (C E * B).natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ m := max_le
          ((Polynomial.natDegree_C_mul_le F A).trans hA_deg)
          ((Polynomial.natDegree_C_mul_le E B).trans hB_deg.le)
  set T2 : Polynomial ℝ := (X + 1) * X * (elimH A B E F) ^ 2
  set T3 : Polynomial ℝ := C (S - E - F) * X * elimH A B E F * elimQ A B
  have hT2_deg : T2.natDegree ≤ 2 * m + 2 := by
    have hX1 : ((X : Polynomial ℝ) + 1).natDegree ≤ 1 := by
      calc ((X : Polynomial ℝ) + 1).natDegree
          ≤ max (X : Polynomial ℝ).natDegree (1 : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ 1 := by simp
    calc T2.natDegree
        ≤ ((X + 1) * X).natDegree + ((elimH A B E F) ^ 2).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ ((X + 1).natDegree + X.natDegree) + 2 * (elimH A B E F).natDegree :=
          Nat.add_le_add Polynomial.natDegree_mul_le (Polynomial.natDegree_pow_le)
      _ ≤ (1 + 1) + 2 * m := by
          rw [Polynomial.natDegree_X]; omega
      _ = 2 * m + 2 := by omega
  have hT3_deg : T3.natDegree ≤ 2 * m + 2 := by
    calc T3.natDegree
        ≤ (C (S - E - F) * X * elimH A B E F).natDegree + (elimQ A B).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ ((C (S - E - F) * X).natDegree + (elimH A B E F).natDegree) + (m + 1) := by
          rw [hQ_deg]; exact Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ ((1 : ℕ) + m) + (m + 1) := by
          have hCX : (C (S - E - F) * X).natDegree ≤ 1 :=
            (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          omega
      _ = 2 * m + 2 := by omega
  have hRem_deg : (-(T2 + T3)).natDegree < T1.natDegree := by
    rw [Polynomial.natDegree_neg, hT1_deg]
    calc (T2 + T3).natDegree ≤ max T2.natDegree T3.natDegree := Polynomial.natDegree_add_le _ _
      _ ≤ 2 * m + 2 := max_le hT2_deg hT3_deg
      _ < 2 * m + 3 := by omega
  have hP_eq : elimP A B C_p S E F = T1 + -(T2 + T3) := by
    simp only [elimP, T1, T2, T3]; ring
  have hP_deg : (elimP A B C_p S E F).natDegree = 2 * m + 3 := by
    rw [hP_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hRem_deg, hT1_deg]
  have hP_lead : (elimP A B C_p S E F).leadingCoeff = F * C_p.leadingCoeff * B.leadingCoeff := by
    rw [hP_eq, add_comm,
      Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hRem_deg), hT1_lead]
  refine ⟨hP_deg, hP_lead, ?_, ?_⟩
  · rw [hP_lead]; positivity
  · rw [elimP_eval_zero]; positivity

/-- When `Q(E/F) = 0`, `(X - C (E / F)) ^ 2` divides `elimP` (uniformly whether `H = 0` or `H ≠ 0`). -/
lemma sq_X_sub_dvd_elimP_of_elimQ_zero {A B C_p : Polynomial ℝ} {S E F : ℝ}
    (hF : F ≠ 0) (hQe : (elimQ A B).eval (E / F) = 0) :
    (X - C (E / F)) ^ 2 ∣ elimP A B C_p S E F := by
  set e := E / F
  have hQ_dvd : (X - C e) ∣ elimQ A B := Polynomial.dvd_iff_isRoot.mpr hQe
  have hHe : (elimH A B E F).eval e = 0 := by
    rw [elimH_eval_ratio A B hF, hQe, mul_zero]
  have hH_dvd : (X - C e) ∣ elimH A B E F := Polynomial.dvd_iff_isRoot.mpr hHe
  have hEF_dvd : (X - C e) ∣ (C E - C F * X) := by
    refine ⟨-C F, ?_⟩
    have hE_eq : E = F * e := (mul_div_cancel₀ E hF).symm
    rw [hE_eq, map_mul]
    ring
  have h1 : (X - C e) ^ 2 ∣ (C E - C F * X) * C_p * elimQ A B := by
    rw [sq, show (C E - C F * X) * C_p * elimQ A B = (C E - C F * X) * elimQ A B * C_p by ring]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hEF_dvd hQ_dvd) C_p
  have h2 : (X - C e) ^ 2 ∣ (X + 1) * X * (elimH A B E F) ^ 2 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hH_dvd 2) _
  have h3 : (X - C e) ^ 2 ∣ C (S - E - F) * X * elimH A B E F * elimQ A B := by
    rw [sq, show C (S - E - F) * X * elimH A B E F * elimQ A B =
      C (S - E - F) * X * (elimH A B E F * elimQ A B) by ring]
    exact dvd_mul_of_dvd_right (mul_dvd_mul hH_dvd hQ_dvd) _
  exact dvd_sub (dvd_sub h1 h2) h3

/-! ## 2. Regular Reconstruction and Master `2m + 1` Counting Theorem -/

/-- Any positive solution `(s, r, z)` of `RatioSystem` with `r ≠ E / F` has nonvanishing
`Q(r), H(r)`, unique reconstruction `z = H(r)/Q(r)` and `s = (E - r F) D(r) / (r H(r))`,
and satisfies `P(r) = 0`. -/
lemma ratioSystem_regular_props {D A B C_p : Polynomial ℝ} {S E F : ℝ}
    {s r z : ℝ} (hsol : (s, r, z) ∈ RatioSystem D A B C_p S E F)
    (hD : 0 < D.eval r) (hF : 0 < F) (hne : r ≠ E / F) :
    (elimQ A B).eval r ≠ 0 ∧
    (elimH A B E F).eval r ≠ 0 ∧
    z = (elimH A B E F).eval r / (elimQ A B).eval r ∧
    s = (E - r * F) * D.eval r / (r * (elimH A B E F).eval r) ∧
    (elimP A B C_p S E F).IsRoot r := by
  rcases hsol with ⟨hs, hr, hz, hE, hF_eq, hDelta⟩
  have hD_ne : D.eval r ≠ 0 := hD.ne'
  have hr_ne : r ≠ 0 := hr.ne'
  have hEF_ne : E - r * F ≠ 0 := by
    intro h
    apply hne
    have : r * F = E := by linarith
    exact (eq_div_iff hF.ne').mpr this
  have hlin1 : E - r * F = r * z * s / D.eval r * (elimQ A B).eval r := by
    rw [eval_elimQ, hE, hF_eq]
    field_simp; ring
  have hQ_ne : (elimQ A B).eval r ≠ 0 := by
    intro hQ
    rw [hQ, mul_zero] at hlin1
    exact hEF_ne hlin1
  have hlin2 : (elimH A B E F).eval r = z * (elimQ A B).eval r := by
    rw [eval_elimH, eval_elimQ, hE, hF_eq]
    field_simp; ring
  have hH_ne : (elimH A B E F).eval r ≠ 0 := by
    rw [hlin2]; exact mul_ne_zero hz.ne' hQ_ne
  have hz_eq : z = (elimH A B E F).eval r / (elimQ A B).eval r := by
    rw [hlin2]; field_simp
  have hs_eq : s = (E - r * F) * D.eval r / (r * (elimH A B E F).eval r) := by
    rw [hlin1, hlin2]
    field_simp [hQ_ne, hD_ne, hr_ne, hz.ne']
  have hP_zero : (elimP A B C_p S E F).IsRoot r := by
    rw [Polynomial.IsRoot, eval_elimP]
    have hD_eq : (S - E - F) * D.eval r = s * C_p.eval r - (r + 1) * z * D.eval r := by
      rw [hDelta]; field_simp
    have h1 : s * (r * (elimH A B E F).eval r) = (E - r * F) * D.eval r := by
      rw [hs_eq]; field_simp [hr_ne, hH_ne]
    have h2 : z * (elimQ A B).eval r = (elimH A B E F).eval r := hlin2.symm
    have hmul : D.eval r * ((E - F * r) * C_p.eval r * (elimQ A B).eval r -
        (r + 1) * r * ((elimH A B E F).eval r) ^ 2 -
        (S - E - F) * r * (elimH A B E F).eval r * (elimQ A B).eval r) = 0 := by
      have hcomb := congr_arg (fun y => r * (elimH A B E F).eval r * (elimQ A B).eval r * y) hD_eq
      have hcomb1 := congr_arg (fun y => C_p.eval r * (elimQ A B).eval r * y) h1
      have hcomb2 := congr_arg (fun y => (r + 1) * r * D.eval r * (elimH A B E F).eval r * y) h2
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hD_ne
  exact ⟨hQ_ne, hH_ne, hz_eq, hs_eq, hP_zero⟩

/-- Conversely, any `r > 0` with `P(r) = 0`, `Q(r) ≠ 0`, `H(r) ≠ 0`, and positive reconstructed
`s, z` yields a positive solution of `RatioSystem`. -/
lemma ratioSystem_of_elimP_root {D A B C_p : Polynomial ℝ} {S E F r : ℝ}
    (hr : 0 < r) (hD : 0 < D.eval r)
    (hQ : (elimQ A B).eval r ≠ 0) (hH : (elimH A B E F).eval r ≠ 0)
    (hP : (elimP A B C_p S E F).IsRoot r)
    (hz_pos : 0 < (elimH A B E F).eval r / (elimQ A B).eval r)
    (hs_pos : 0 < (E - r * F) * D.eval r / (r * (elimH A B E F).eval r)) :
    ((E - r * F) * D.eval r / (r * (elimH A B E F).eval r), r,
      (elimH A B E F).eval r / (elimQ A B).eval r) ∈ RatioSystem D A B C_p S E F := by
  have hD_ne : D.eval r ≠ 0 := hD.ne'
  have hr_ne : r ≠ 0 := hr.ne'
  refine ⟨hs_pos, hr, hz_pos, ?_, ?_, ?_⟩
  · dsimp only
    have hQev := eval_elimQ A B r
    have hHev := eval_elimH A B E F r
    field_simp [hQ, hH, hD_ne, hr_ne]
    rw [hQev, hHev]
    ring
  · dsimp only
    have hQev := eval_elimQ A B r
    have hHev := eval_elimH A B E F r
    field_simp [hQ, hH, hD_ne, hr_ne]
    rw [hQev, hHev]
    ring
  · dsimp only
    rw [Polynomial.IsRoot, eval_elimP] at hP
    field_simp [hQ, hH, hD_ne, hr_ne]
    linarith

/-- No solution of `RatioSystem` can lie at `r = E / F` when `Q(E / F) ≠ 0`. -/
lemma ratioSystem_ne_ratio_of_elimQ_ne_zero {D A B C_p : Polynomial ℝ} {S E F : ℝ}
    (hE : 0 < E) (hF : 0 < F) (hD : 0 < D.eval (E / F))
    (hQe : (elimQ A B).eval (E / F) ≠ 0)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ RatioSystem D A B C_p S E F) :
    p.2.1 ≠ E / F := by
  intro hr_eq
  rcases p with ⟨s, r, z⟩
  dsimp only at hr_eq
  rcases hp with ⟨hs, _, hz, hE_eq, hF_eq, _⟩
  dsimp only at hs hz hE_eq hF_eq
  rw [hr_eq] at hE_eq hF_eq
  set e := E / F
  have h0 : E - e * F = e * z * s / D.eval e * (elimQ A B).eval e := by
    calc E - e * F
        = e * z * (1 + s * A.eval e / D.eval e) -
            e * (z * (1 + e * s * B.eval e / D.eval e)) := by rw [hE_eq, hF_eq]
      _ = e * z * s / D.eval e * (A.eval e - e * B.eval e) := by field_simp [hD.ne']; ring
      _ = e * z * s / D.eval e * (elimQ A B).eval e := by rw [eval_elimQ]
  have hlhs : E - e * F = 0 := by
    simp only [e]; field_simp [hF.ne']; ring
  rw [hlhs] at h0
  have he_pos : 0 < e := div_pos hE hF
  have hfac : 0 < e * z * s / D.eval e := by positivity
  exact hQe ((mul_eq_zero.mp h0.symm).resolve_left hfac.ne')

/-- Along the exceptional fiber `r = E / F` (when `Q(E / F) = 0`), there is at most 1 positive
solution of `RatioSystem`, by strict monotonicity of the substrate balance in `s`. -/
lemma ratioSystem_exceptional_fiber_ncard_le_one {D A B C_p : Polynomial ℝ} {S E F : ℝ}
    (hE : 0 < E) (hF : 0 < F)
    (hDe : 0 < D.eval (E / F)) (hBe : 0 < B.eval (E / F)) (hCe : 0 < C_p.eval (E / F)) :
    let T_exc := {p ∈ RatioSystem D A B C_p S E F | p.2.1 = E / F}
    T_exc.Finite ∧ T_exc.ncard ≤ 1 := by
  intro T_exc
  set e := E / F
  have he : 0 < e := div_pos hE hF
  let g : ℝ → ℝ := fun s =>
    s * C_p.eval e / D.eval e + (e + 1) * F * (1 - 1 / (1 + e * s * B.eval e / D.eval e))
  have hg_mono : StrictMonoOn g (Set.Ioi 0) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    have hs₁_pos : 0 < s₁ := hs₁
    have hterm1 : s₁ * C_p.eval e / D.eval e < s₂ * C_p.eval e / D.eval e :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hCe) hDe
    have hden1 : 0 < 1 + e * s₁ * B.eval e / D.eval e := by positivity
    have hden_lt : 1 + e * s₁ * B.eval e / D.eval e < 1 + e * s₂ * B.eval e / D.eval e := by
      have h1 : e * s₁ * B.eval e < e * s₂ * B.eval e :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt he) hBe
      linarith [div_lt_div_of_pos_right h1 hDe]
    have hinv_lt : 1 / (1 + e * s₂ * B.eval e / D.eval e) <
        1 / (1 + e * s₁ * B.eval e / D.eval e) :=
      one_div_lt_one_div_of_lt hden1 hden_lt
    have hterm2 : (e + 1) * F * (1 - 1 / (1 + e * s₁ * B.eval e / D.eval e)) <
        (e + 1) * F * (1 - 1 / (1 + e * s₂ * B.eval e / D.eval e)) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    dsimp only [g]
    linarith
  have h1 := finite_and_ncard_le_one_of_strictMonoOn_eq hg_mono S
  refine finite_and_ncard_le_of_injOn (f := Prod.fst) ?_ ?_ h1.1 h1.2
  · rintro ⟨s₁, r₁, z₁⟩ ⟨⟨hs₁, _, _, _, hF₁, _⟩, hr₁⟩
      ⟨s₂, r₂, z₂⟩ ⟨⟨hs₂, _, _, _, hF₂, _⟩, hr₂⟩ hs_eq
    dsimp only at hr₁ hr₂ hs_eq
    subst hr₁; subst hr₂; subst hs_eq
    have hden : 0 < 1 + e * s₁ * B.eval e / D.eval e := by positivity
    have hz_eq : z₁ = z₂ := by
      have : z₁ * (1 + e * s₁ * B.eval e / D.eval e) =
          z₂ * (1 + e * s₁ * B.eval e / D.eval e) := by linarith
      exact mul_right_cancel₀ hden.ne' this
    rw [hz_eq]
  · rintro ⟨s, r, z⟩ ⟨⟨hs, _, _, _, hF_eq, hDelta⟩, hr⟩
    dsimp only at hr ⊢
    rw [hr] at hF_eq hDelta
    have hden : 0 < 1 + e * s * B.eval e / D.eval e := by positivity
    have hz_eq : z = F / (1 + e * s * B.eval e / D.eval e) := by
      rw [eq_div_iff hden.ne']; linarith
    refine ⟨hs, ?_⟩
    dsimp only [g]
    have hE_eq : E = e * F := (div_mul_cancel₀ E hF.ne').symm
    have hSub : S = s * C_p.eval e / D.eval e + (e + 1) * F - (e + 1) * z := by linarith
    rw [hSub, hz_eq]
    field_simp [hden.ne']
    ring

/-- **Master Polynomial-Ratio Counting Theorem (`RESULT.md` Section 3):**
For any polynomials `D, A, B, C` strictly positive on `[0, ∞)` with `deg A ≤ m`, `deg B = m`,
`deg C = m + 1`, positive leading coefficients for `B, C`, and any conserved totals `S, E, F > 0`,
the enzyme-ratio system (1) has at most `2 * m + 1` distinct positive solutions `(s, r, z)`. -/
theorem erk_ratio_system_upper_bound
    (m : ℕ) (D A B C_p : Polynomial ℝ) (S E F : ℝ)
    (hS : 0 < S) (hE : 0 < E) (hF : 0 < F)
    (hD_pos : ∀ r ≥ 0, 0 < D.eval r)
    (hA_pos : ∀ r ≥ 0, 0 < A.eval r)
    (hB_pos : ∀ r ≥ 0, 0 < B.eval r)
    (hC_pos : ∀ r ≥ 0, 0 < C_p.eval r)
    (hA_deg : A.natDegree ≤ m)
    (hB_deg : B.natDegree = m)
    (hC_deg : C_p.natDegree = m + 1)
    (hB_lead : 0 < B.leadingCoeff)
    (hC_lead : 0 < C_p.leadingCoeff) :
    let T := RatioSystem D A B C_p S E F
    T.Finite ∧ T.ncard ≤ 2 * m + 1 := by
  intro T
  set e := E / F
  have he : 0 < e := div_pos hE hF
  set Q := elimQ A B
  set H := elimH A B E F
  set P := elimP A B C_p S E F
  have hP_props := elimP_degree_and_signs (S := S) hE hF
    (hA_pos 0 le_rfl) (hC_pos 0 le_rfl) hA_deg hB_deg hC_deg hB_lead hC_lead
  -- Projection `(s, r, z) ↦ r` is injective on regular solutions (`r ≠ e`).
  have hinj_reg : Set.InjOn (fun p : ℝ × ℝ × ℝ => p.2.1) {p ∈ T | p.2.1 ≠ e} := by
    rintro ⟨s₁, r₁, z₁⟩ ⟨h1, hne1⟩ ⟨s₂, r₂, z₂⟩ ⟨h2, hne2⟩ hr_eq
    dsimp only at hne1 hne2 hr_eq
    subst hr_eq
    have hp1 := ratioSystem_regular_props h1 (hD_pos r₁ h1.2.1.le) hF hne1
    have hp2 := ratioSystem_regular_props h2 (hD_pos r₁ h2.2.1.le) hF hne2
    have hz : z₁ = z₂ := hp1.2.2.1.trans hp2.2.2.1.symm
    have hs : s₁ = s₂ := hp1.2.2.2.1.trans hp2.2.2.2.1.symm
    rw [hs, hz]
  by_cases hQe : Q.eval e = 0
  · -- Exceptional case `Q(e) = 0`: split into `r ≠ e` (`≤ 2m` via `(X - C e)^2 ∣ P`) and `r = e` (`≤ 1`).
    have hdvd : (X - C e) ^ 2 ∣ P := sq_X_sub_dvd_elimP_of_elimQ_zero hF.ne' hQe
    obtain ⟨_, _, _, _, _, hfin_ne, hcard_ne⟩ :=
      quotient_of_sq_dvd he hP_props.1 hP_props.2.2.2 hP_props.2.2.1 hdvd
    have hreg_maps : Set.MapsTo (fun p : ℝ × ℝ × ℝ => p.2.1) {p ∈ T | p.2.1 ≠ e}
        {r : ℝ | 0 < r ∧ r ≠ e ∧ P.IsRoot r} := by
      rintro ⟨s, r, z⟩ ⟨hsol, hne⟩
      have hreg := ratioSystem_regular_props hsol (hD_pos r hsol.2.1.le) hF hne
      exact ⟨hsol.2.1, hne, hreg.2.2.2.2⟩
    have hreg_bound : {p ∈ T | p.2.1 ≠ e}.Finite ∧ {p ∈ T | p.2.1 ≠ e}.ncard ≤ 2 * m :=
      finite_and_ncard_le_of_injOn hinj_reg hreg_maps hfin_ne hcard_ne
    have hexc_bound : {p ∈ T | p.2.1 = e}.Finite ∧ {p ∈ T | p.2.1 = e}.ncard ≤ 1 :=
      ratioSystem_exceptional_fiber_ncard_le_one hE hF
        (hD_pos e he.le) (hB_pos e he.le) (hC_pos e he.le)
    have hsplit := finite_and_ncard_le_of_split (S := T) (fun p => p.2.1 ≠ e) hreg_bound
      (by simpa [not_ne_iff] using hexc_bound)
    exact hsplit
  · -- Regular case `Q(e) ≠ 0`: no solution at `r = e`, plus one forced inadmissible root of `P`.
    have hT_eq : T = {p ∈ T | p.2.1 ≠ e} := by
      ext p
      simp only [Set.mem_ofPred_eq, iff_self_and]
      intro hp
      exact ratioSystem_ne_ratio_of_elimQ_ne_zero hE hF (hD_pos e he.le) hQe hp
    have hPe : P.eval e < 0 := by
      rw [show P = elimP A B C_p S E F from rfl, elimP_eval_ratio A B C_p S E hF.ne']
      have hQ2 : 0 < (Q.eval e) ^ 2 := sq_pos_of_ne_zero hQe
      nlinarith [mul_pos (mul_pos he hF) hS]
    have hHe_ne : H.eval e ≠ 0 := by
      rw [show H = elimH A B E F from rfl, elimH_eval_ratio A B hF.ne']
      exact mul_ne_zero hF.ne' hQe
    -- Define admissible positive roots of `P`.
    let R_all : Set ℝ := {r : ℝ | 0 < r ∧ P.IsRoot r}
    let R_adm : Set ℝ :=
      {r : ℝ | 0 < r ∧ P.IsRoot r ∧ r ≠ e ∧ H.eval r ≠ 0 ∧ 0 < (E - r * F) * D.eval r / (r * H.eval r)}
    have hsub_adm : R_adm ⊆ R_all := fun r hr => ⟨hr.1, hr.2.1⟩
    have hodd : Odd P.natDegree := ⟨m + 1, by rw [hP_props.1]; omega⟩
    have hAll_bound := posRoots_ncard_le_of_odd_deg hodd hP_props.2.2.2 hP_props.2.2.1
    have hAll_card : R_all.ncard ≤ 2 * m + 2 := by
      have hle : R_all.ncard ≤ P.natDegree - 1 := hAll_bound.2
      rw [hP_props.1] at hle
      omega
    -- Produce a forced inadmissible root `r_bad ∈ R_all \ R_adm`.
    have hex_bad : ∃ r_bad : ℝ, r_bad ∈ R_all ∧ r_bad ∉ R_adm := by
      rcases lt_or_gt_of_ne hHe_ne with hHe_neg | hHe_pos
      · have hPH : ∀ h, 0 < h → h < e → H.IsRoot h → 0 < P.eval h := by
          intro h hh0 hhe hhroot
          rw [show P = elimP A B C_p S E F from rfl,
            elimP_eval_of_elimH_zero A B C_p S E F h hF.ne' hhroot]
          have hsq : 0 < (e - h) ^ 2 := sq_pos_of_pos (by linarith)
          have hCh : 0 < C_p.eval h := hC_pos h hh0.le
          have hBh : 0 < B.eval h := hB_pos h hh0.le
          positivity
        obtain ⟨a, ha0, _, hH_neg, r_bad, hr_Ioo, hr_root⟩ :=
          exists_inadmissible_interval_left he hHe_neg hP_props.2.2.2 hPe hPH
        have hr_pos : 0 < r_bad := lt_of_le_of_lt ha0 hr_Ioo.1
        refine ⟨r_bad, ⟨hr_pos, hr_root⟩, fun hadm => ?_⟩
        have hH_b : H.eval r_bad < 0 := hH_neg r_bad hr_Ioo
        have hEF_b : 0 < E - r_bad * F := by
          have : r_bad * F < E := (lt_div_iff₀ hF).mp hr_Ioo.2
          linarith
        have hnum : 0 < (E - r_bad * F) * D.eval r_bad := mul_pos hEF_b (hD_pos r_bad hr_pos.le)
        have hden : r_bad * H.eval r_bad < 0 := mul_neg_of_pos_of_neg hr_pos hH_b
        have hneg : (E - r_bad * F) * D.eval r_bad / (r_bad * H.eval r_bad) < 0 :=
          div_neg_of_pos_of_neg hnum hden
        linarith [hadm.2.2.2.2]
      · have hPH : ∀ h > e, H.IsRoot h → 0 < P.eval h := by
          intro h hhe hhroot
          have hh0 : 0 < h := lt_trans he hhe
          rw [show P = elimP A B C_p S E F from rfl,
            elimP_eval_of_elimH_zero A B C_p S E F h hF.ne' hhroot]
          have hsq : 0 < (e - h) ^ 2 := sq_pos_of_ne_zero (by linarith)
          have hCh : 0 < C_p.eval h := hC_pos h hh0.le
          have hBh : 0 < B.eval h := hB_pos h hh0.le
          positivity
        obtain ⟨b, _, hH_pos, r_bad, hr_Ioo, hr_root⟩ :=
          exists_inadmissible_interval_right hHe_pos hPe hP_props.2.2.1 hPH
        have hr_pos : 0 < r_bad := lt_trans he hr_Ioo.1
        refine ⟨r_bad, ⟨hr_pos, hr_root⟩, fun hadm => ?_⟩
        have hH_b : 0 < H.eval r_bad := hH_pos r_bad hr_Ioo
        have hEF_b : E - r_bad * F < 0 := by
          have : E < r_bad * F := (div_lt_iff₀ hF).mp hr_Ioo.1
          linarith
        have hnum : (E - r_bad * F) * D.eval r_bad < 0 :=
          mul_neg_of_neg_of_pos hEF_b (hD_pos r_bad hr_pos.le)
        have hden : 0 < r_bad * H.eval r_bad := mul_pos hr_pos hH_b
        have hneg : (E - r_bad * F) * D.eval r_bad / (r_bad * H.eval r_bad) < 0 :=
          div_neg_of_neg_of_pos hnum hden
        linarith [hadm.2.2.2.2]
    rcases hex_bad with ⟨r_bad, hbad_mem, hbad_not⟩
    have hadm_bound := finite_and_ncard_le_sub_one_of_inadmissible hsub_adm hAll_bound.1 hAll_card
      hbad_mem hbad_not
    have hmaps : Set.MapsTo (fun p : ℝ × ℝ × ℝ => p.2.1) T R_adm := by
      rintro ⟨s, r, z⟩ hsol
      have hne : r ≠ e := ratioSystem_ne_ratio_of_elimQ_ne_zero hE hF (hD_pos e he.le) hQe hsol
      have hreg := ratioSystem_regular_props hsol (hD_pos r hsol.2.1.le) hF hne
      exact ⟨hsol.2.1, hreg.2.2.2.2, hne, hreg.2.1, hreg.2.2.2.1 ▸ hsol.1⟩
    have hinj_T : Set.InjOn (fun p : ℝ × ℝ × ℝ => p.2.1) T := by
      rwa [hT_eq]
    exact finite_and_ncard_le_of_injOn hinj_T hmaps hadm_bound.1
      (by have := hadm_bound.2; omega)

/-! ## 3. Universal Upper Bounds for Minimally Bistable, Full, and `k_on = 0` ERK Networks -/

/-- General upper bound for any `IsCorePos` ERK network with `l_on = 0` (`m = 1` -> at most 3). -/
theorem erk_core_no_lon_at_most_three {R : ErkRates} (h : R.IsCorePos) (hlon : R.lon = 0)
    (S E F : ℝ) :
    let X := erkPosSteadyStates R S E F
    X.Finite ∧ X.ncard ≤ 3 := by
  intro X
  by_cases htot : 0 < S ∧ 0 < E ∧ 0 < F
  · rcases htot with ⟨hS, hE, hF⟩
    let a := R.toEffParams h
    have ha6 : a.a6 = 0 := by simp [a, ErkRates.toEffParams, hlon]
    have hprops := ratioPolys_props_m1 a ha6
    have hbound := erk_ratio_system_upper_bound 1 (ratioD a) (ratioA a) (ratioB a) (ratioC a)
      S E F hS hE hF hprops.1 hprops.2.1 hprops.2.2.1 hprops.2.2.2.1
      hprops.2.2.2.2.1 hprops.2.2.2.2.2.1 hprops.2.2.2.2.2.2.1
      hprops.2.2.2.2.2.2.2.1 hprops.2.2.2.2.2.2.2.2
    have hbij := erk_ratio_bijOn h S E F
    exact finite_and_ncard_le_of_injOn hbij.injOn hbij.mapsTo hbound.1 hbound.2
  · have hempty : X = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      exact htot (totals_pos_of_mem_erkPosSteadyStates hx)
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩

/-- **Theorem 1 (Upper Bound, Conjecture 6.2 of Conradi, Obatake, Shiu, and Tang 2021):**
Every stoichiometric compatibility class `(S, E, F)` of the minimally bistable ERK subnetwork
has at most 3 distinct positive steady states. -/
theorem conradi_erk_conj_6_2_upper_bound {R : ErkRates} (h : R.IsMinimal) (S E F : ℝ) :
    let X := erkPosSteadyStates R S E F
    X.Finite ∧ X.ncard ≤ 3 :=
  erk_core_no_lon_at_most_three h.toIsCorePos h.hlon_zero S E F

/-- Clean 4-point exclusion corollary of Theorem 1: no stoichiometric compatibility class of
the minimally bistable ERK subnetwork admits 4 pairwise distinct positive steady states. -/
theorem conradi_erk_no_four_steady_states {R : ErkRates} (h : R.IsMinimal) (S E F : ℝ)
    {x₁ x₂ x₃ x₄ : Fin 12 → ℝ}
    (h1 : IsErkPosSteadyState R S E F x₁) (h2 : IsErkPosSteadyState R S E F x₂)
    (h3 : IsErkPosSteadyState R S E F x₃) (h4 : IsErkPosSteadyState R S E F x₄)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) : False := by
  have hub := conradi_erk_conj_6_2_upper_bound h S E F
  exact no_four_distinct_of_ncard_le_three hub.1 hub.2 h1 h2 h3 h4 h12 h13 h14 h23 h24 h34

/-- **Theorem 2 (Full ERK Network Upper Bound `7 -> 5`):**
Every stoichiometric compatibility class `(S, E, F)` of the full 18-rate ERK network has at
most 5 distinct positive steady states. -/
theorem full_erk_at_most_five {R : ErkRates} (h : R.IsFull) (S E F : ℝ) :
    let X := erkPosSteadyStates R S E F
    X.Finite ∧ X.ncard ≤ 5 := by
  intro X
  by_cases htot : 0 < S ∧ 0 < E ∧ 0 < F
  · rcases htot with ⟨hS, hE, hF⟩
    let a := R.toEffParams h.toCorePos
    have ha6 : 0 < a.a6 := div_pos h.hlon h.hm3
    have hprops := ratioPolys_props_m2 a ha6
    have hbound := erk_ratio_system_upper_bound 2 (ratioD a) (ratioA a) (ratioB a) (ratioC a)
      S E F hS hE hF hprops.1 hprops.2.1 hprops.2.2.1 hprops.2.2.2.1
      hprops.2.2.2.2.1 hprops.2.2.2.2.2.1 hprops.2.2.2.2.2.2.1
      hprops.2.2.2.2.2.2.2.1 hprops.2.2.2.2.2.2.2.2
    have hbij := erk_ratio_bijOn h.toCorePos S E F
    exact finite_and_ncard_le_of_injOn hbij.injOn hbij.mapsTo hbound.1 hbound.2
  · have hempty : X = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      exact htot (totals_pos_of_mem_erkPosSteadyStates hx)
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩

/-- **Theorem 2 (`l_on = 0` Full ERK Network):**
Every stoichiometric compatibility class `(S, E, F)` of the full ERK network with `l_on = 0`
has at most 3 distinct positive steady states. -/
theorem full_erk_no_lon_at_most_three {R : ErkRates} (h : R.IsFullNoLon) (S E F : ℝ) :
    let X := erkPosSteadyStates R S E F
    X.Finite ∧ X.ncard ≤ 3 :=
  erk_core_no_lon_at_most_three h.toCorePos h.hlon_zero S E F

/-- **Theorem 2 (`k_on = 0` Full ERK Network, Conjecture 5.10 Positive Steady-State Bound):**
Every stoichiometric compatibility class `(S, E, F)` of the full ERK network with `k_on = 0`
has at most 3 distinct positive steady states. -/
theorem full_erk_no_kon_at_most_three {R : ErkRates} (h : R.IsFullNoKon) (S E F : ℝ) :
    let X := erkPosSteadyStates R S E F
    X.Finite ∧ X.ncard ≤ 3 := by
  have hswap := full_erk_no_lon_at_most_three (swapRates_isFullNoLon_of_isFullNoKon h) S F E
  have hbij := erkPosSteadyStates_swap_bijOn R S E F
  exact finite_and_ncard_le_of_injOn hbij.injOn hbij.mapsTo hswap.1 hswap.2

/-! ## 4. Exact Rational Attainment Certificates (RESULT.md Section 5) -/

/-- Exact rational rates from `RESULT.md` §5 (OSTT eq. (28)) for the minimally bistable
ERK subnetwork attaining 3 distinct positive steady states at `(S, E, F) = (46, 13, 13)`. -/
noncomputable def minimalWitnessRates : ErkRates where
  k1 := 2; k2 := 0; k3 := 11 / 10; kc := 1; kon := 5; koff := 15
  l1 := 2; l2 := 0; l3 := 11 / 10; lc := 1; lon := 0; loff := 10
  m1 := 0; m2 := 20; m3 := 10; n1 := 20; n2 := 0; n3 := 10

lemma minimalWitnessRates_isMinimal : minimalWitnessRates.IsMinimal where
  hk1 := by norm_num [minimalWitnessRates]
  hk2 := by norm_num [minimalWitnessRates]
  hk3 := by norm_num [minimalWitnessRates]
  hkc := by norm_num [minimalWitnessRates]
  hkon := by norm_num [minimalWitnessRates]
  hkoff := by norm_num [minimalWitnessRates]
  hl1 := by norm_num [minimalWitnessRates]
  hl2 := by norm_num [minimalWitnessRates]
  hl3 := by norm_num [minimalWitnessRates]
  hlc := by norm_num [minimalWitnessRates]
  hlon := by norm_num [minimalWitnessRates]
  hloff := by norm_num [minimalWitnessRates]
  hm1 := by norm_num [minimalWitnessRates]
  hm2 := by norm_num [minimalWitnessRates]
  hm3 := by norm_num [minimalWitnessRates]
  hn1 := by norm_num [minimalWitnessRates]
  hn2 := by norm_num [minimalWitnessRates]
  hn3 := by norm_num [minimalWitnessRates]
  hk2_zero := rfl
  hl2_zero := rfl
  hlon_zero := rfl
  hm1_zero := rfl
  hn2_zero := rfl

/-- Exact closed-form evaluation of the witness polynomials `D, Q, H, P` from `RESULT.md` §5. -/
lemma minimalWitness_polys_eval (r : ℝ) :
    let a := minimalWitnessRates.toEffParams minimalWitnessRates_isMinimal.toIsCorePos
    (ratioD a).eval r = 32 + (1 / 2) * r ∧
    (elimQ (ratioA a) (ratioB a)).eval r = (728 - 518 * r - 121 * r ^ 2) / 11 ∧
    (elimH (ratioA a) (ratioB a) 13 13).eval r = (2314 - 1157 * r) / 11 ∧
    (elimP (ratioA a) (ratioB a) (ratioC a) 46 13 13).eval r =
      (7079072 - 84795568 * r + 77378236 * r ^ 2 - 2572648 * r ^ 3 -
        6752941 * r ^ 4 + 190333 * r ^ 5) / 242 := by
  intro a
  have ha6 : a.a6 = 0 := by simp [a, ErkRates.toEffParams, minimalWitnessRates]
  have hD : (ratioD a).eval r = 32 + (1 / 2) * r := by
    simp [a, ErkRates.toEffParams, minimalWitnessRates, ratioD, ratioD0, ratioU]
    ring
  have hA : (ratioA a).eval r = 728 / 11 + (32 / 11) * r := by
    simp [a, ErkRates.toEffParams, minimalWitnessRates, ratioA, ratioN, ratioD0, ratioU, ratioT]
    ring
  have hB : (ratioB a).eval r = 50 + 11 * r := by
    simp [a, ErkRates.toEffParams, minimalWitnessRates, ratioB, ratioN, ratioV, ratioU, ratioT]
    ring
  have hC : (ratioC a).eval r = 34 + 26 * r + (11 / 2) * r ^ 2 := by
    simp [a, ErkRates.toEffParams, minimalWitnessRates, ratioC, ratioD0, ratioN, ratioV,
      ratioU, ratioT, ratioW]
    ring
  have hQ : (elimQ (ratioA a) (ratioB a)).eval r = (728 - 518 * r - 121 * r ^ 2) / 11 := by
    rw [eval_elimQ, hA, hB]; ring
  have hH : (elimH (ratioA a) (ratioB a) 13 13).eval r = (2314 - 1157 * r) / 11 := by
    rw [eval_elimH, hA, hB]; ring
  have hP : (elimP (ratioA a) (ratioB a) (ratioC a) 46 13 13).eval r =
      (7079072 - 84795568 * r + 77378236 * r ^ 2 - 2572648 * r ^ 3 -
        6752941 * r ^ 4 + 190333 * r ^ 5) / 242 := by
    rw [eval_elimP, hC, hQ, hH]; ring
  exact ⟨hD, hQ, hH, hP⟩

/-- Helper to extract an admissible ratio solution from a sign-change interval of `P` on `[u, v]`
where `(E - r F)`, `Q`, `H` have uniform sign. -/
lemma witness_root_in_interval {u v : ℝ} (huv : u < v) (hu0 : 0 < u)
    (hsign : ((elimP (ratioA (minimalWitnessRates.toEffParams minimalWitnessRates_isMinimal.toIsCorePos))
      (ratioB (minimalWitnessRates.toEffParams minimalWitnessRates_isMinimal.toIsCorePos))
      (ratioC (minimalWitnessRates.toEffParams minimalWitnessRates_isMinimal.toIsCorePos))
      46 13 13).eval u > 0 ∧
      (elimP (ratioA (minimalWitnessRates.toEffParams minimalWitnessRates_isMinimal.toIsCorePos))
      (ratioB (minimalWitnessRates.toEffParams minimalWitnessRates_isMinimal.toIsCorePos))
      (ratioC (minimalWitnessRates.toEffParams minimalWitnessRates_isMinimal.toIsCorePos))
      46 13 13).eval v < 0) ∨
      ((elimP (ratioA (minimalWitnessRates.toEffParams minimalWitnessRates_isMinimal.toIsCorePos))
      (ratioB (minimalWitnessRates.toEffParams minimalWitnessRates_isMinimal.toIsCorePos))
      (ratioC (minimalWitnessRates.toEffParams minimalWitnessRates_isMinimal.toIsCorePos))
      46 13 13).eval u < 0 ∧
      (elimP (ratioA (minimalWitnessRates.toEffParams minimalWitnessRates_isMinimal.toIsCorePos))
      (ratioB (minimalWitnessRates.toEffParams minimalWitnessRates_isMinimal.toIsCorePos))
      (ratioC (minimalWitnessRates.toEffParams minimalWitnessRates_isMinimal.toIsCorePos))
      46 13 13).eval v > 0))
    (hadm : ∀ r ∈ Set.Icc u v,
      (0 < 13 - r * 13 ∧ 0 < (728 - 518 * r - 121 * r ^ 2) / 11 ∧ 0 < (2314 - 1157 * r) / 11) ∨
      (13 - r * 13 < 0 ∧ (728 - 518 * r - 121 * r ^ 2) / 11 < 0 ∧ (2314 - 1157 * r) / 11 < 0)) :
    let a := minimalWitnessRates.toEffParams minimalWitnessRates_isMinimal.toIsCorePos
    ∃ s r z : ℝ, r ∈ Set.Icc u v ∧
      (s, r, z) ∈ RatioSystem (ratioD a) (ratioA a) (ratioB a) (ratioC a) 46 13 13 := by
  intro a
  set P := elimP (ratioA a) (ratioB a) (ratioC a) 46 13 13
  have hcont : ContinuousOn (fun x => P.eval x) (Set.Icc u v) := P.continuous.continuousOn
  have hex : ∃ r ∈ Set.Icc u v, P.IsRoot r := by
    rcases hsign with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
    · exact intermediate_value_Icc' huv.le hcont ⟨hneg.le, hpos.le⟩
    · exact intermediate_value_Icc huv.le hcont ⟨hneg.le, hpos.le⟩
  rcases hex with ⟨r, hr_Icc, hr_root⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hu0 hr_Icc.1
  have hev := minimalWitness_polys_eval r
  have hD_pos : 0 < (ratioD a).eval r := by rw [hev.1]; linarith
  rcases hadm r hr_Icc with ⟨hEF, hQ, hH⟩ | ⟨hEF, hQ, hH⟩
  · have hQ_pos : 0 < (elimQ (ratioA a) (ratioB a)).eval r := by rw [hev.2.1]; exact hQ
    have hH_pos : 0 < (elimH (ratioA a) (ratioB a) 13 13).eval r := by rw [hev.2.2.1]; exact hH
    have hz_pos : 0 < (elimH (ratioA a) (ratioB a) 13 13).eval r /
        (elimQ (ratioA a) (ratioB a)).eval r := div_pos hH_pos hQ_pos
    have hs_pos : 0 < (13 - r * 13) * (ratioD a).eval r /
        (r * (elimH (ratioA a) (ratioB a) 13 13).eval r) :=
      div_pos (mul_pos hEF hD_pos) (mul_pos hr_pos hH_pos)
    exact ⟨_, r, _, hr_Icc,
      ratioSystem_of_elimP_root hr_pos hD_pos hQ_pos.ne' hH_pos.ne' hr_root hz_pos hs_pos⟩
  · have hQ_neg : (elimQ (ratioA a) (ratioB a)).eval r < 0 := by rw [hev.2.1]; exact hQ
    have hH_neg : (elimH (ratioA a) (ratioB a) 13 13).eval r < 0 := by rw [hev.2.2.1]; exact hH
    have hz_pos : 0 < (elimH (ratioA a) (ratioB a) 13 13).eval r /
        (elimQ (ratioA a) (ratioB a)).eval r := div_pos_of_neg_of_neg hH_neg hQ_neg
    have hs_pos : 0 < (13 - r * 13) * (ratioD a).eval r /
        (r * (elimH (ratioA a) (ratioB a) 13 13).eval r) :=
      div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hEF hD_pos) (mul_neg_of_pos_of_neg hr_pos hH_neg)
    exact ⟨_, r, _, hr_Icc,
      ratioSystem_of_elimP_root hr_pos hD_pos hQ_neg.ne hH_neg.ne hr_root hz_pos hs_pos⟩

/-- **Theorem 1 (Attainment, Conjecture 6.2 Sharpness):**
The minimally bistable ERK subnetwork with exact rational rates `minimalWitnessRates` and
totals `(S, E, F) = (46, 13, 13)` admits 3 pairwise distinct positive steady states, and
its positive steady-state set has exact cardinality `3`. -/
theorem conradi_erk_conj_6_2_attained :
    let X := erkPosSteadyStates minimalWitnessRates 46 13 13
    (∃ x₁ x₂ x₃ : Fin 12 → ℝ, x₁ ∈ X ∧ x₂ ∈ X ∧ x₃ ∈ X ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
    X.Finite ∧ X.ncard = 3 := by
  intro X
  let a := minimalWitnessRates.toEffParams minimalWitnessRates_isMinimal.toIsCorePos
  -- Interval 1: `[9/100, 1/10]`
  obtain ⟨s₁, r₁, z₁, hr₁, hsol₁⟩ := witness_root_in_interval (u := 9 / 100) (v := 1 / 10)
    (by norm_num) (by norm_num)
    (Or.inl ⟨by rw [(minimalWitness_polys_eval (9 / 100)).2.2.2]; norm_num,
      by rw [(minimalWitness_polys_eval (1 / 10)).2.2.2]; norm_num⟩)
    (fun r hr => Or.inl ⟨by linarith [hr.2], by nlinarith [hr.1, hr.2], by linarith [hr.2]⟩)
  -- Interval 2: `[21/10, 3]`
  obtain ⟨s₂, r₂, z₂, hr₂, hsol₂⟩ := witness_root_in_interval (u := 21 / 10) (v := 3)
    (by norm_num) (by norm_num)
    (Or.inl ⟨by rw [(minimalWitness_polys_eval (21 / 10)).2.2.2]; norm_num,
      by rw [(minimalWitness_polys_eval 3).2.2.2]; norm_num⟩)
    (fun r hr => Or.inr ⟨by linarith [hr.1], by nlinarith [hr.1, hr.2], by linarith [hr.1]⟩)
  -- Interval 3: `[35, 36]`
  obtain ⟨s₃, r₃, z₃, hr₃, hsol₃⟩ := witness_root_in_interval (u := 35) (v := 36)
    (by norm_num) (by norm_num)
    (Or.inr ⟨by rw [(minimalWitness_polys_eval 35).2.2.2]; norm_num,
      by rw [(minimalWitness_polys_eval 36).2.2.2]; norm_num⟩)
    (fun r hr => Or.inr ⟨by linarith [hr.1], by nlinarith [hr.1, hr.2], by linarith [hr.1]⟩)
  have hbij := erk_ratio_bijOn minimalWitnessRates_isMinimal.toIsCorePos 46 13 13
  obtain ⟨x₁, hx₁, hmap₁⟩ := hbij.surjOn hsol₁
  obtain ⟨x₂, hx₂, hmap₂⟩ := hbij.surjOn hsol₂
  obtain ⟨x₃, hx₃, hmap₃⟩ := hbij.surjOn hsol₃
  have hr12 : r₁ ≠ r₂ := by linarith [hr₁.2, hr₂.1]
  have hr13 : r₁ ≠ r₃ := by linarith [hr₁.2, hr₃.1]
  have hr23 : r₂ ≠ r₃ := by linarith [hr₂.2, hr₃.1]
  have hx12 : x₁ ≠ x₂ := fun h => hr12 (by
    have := congr_arg (fun p : ℝ × ℝ × ℝ => p.2.1) (hmap₁.symm.trans (h ▸ hmap₂)); exact this)
  have hx13 : x₁ ≠ x₃ := fun h => hr13 (by
    have := congr_arg (fun p : ℝ × ℝ × ℝ => p.2.1) (hmap₁.symm.trans (h ▸ hmap₃)); exact this)
  have hx23 : x₂ ≠ x₃ := fun h => hr23 (by
    have := congr_arg (fun p : ℝ × ℝ × ℝ => p.2.1) (hmap₂.symm.trans (h ▸ hmap₃)); exact this)
  have hub := conradi_erk_conj_6_2_upper_bound minimalWitnessRates_isMinimal 46 13 13
  have hcard : X.ncard = 3 := ncard_eq_three_of_three_distinct hub.1 hub.2 hx₁ hx₂ hx₃ hx12 hx13 hx23
  exact ⟨⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, hx12, hx13, hx23⟩, hub.1, hcard⟩

/-- Exact 17-positive-rate witness for the full ERK network with `l_on = 0`:
doubling `(k1, l1, m2, n1)` and setting `(k2, l2, m1, n2) = (k3, l3, m3, n3)` keeps all 13
effective parameters literally identical to `minimalWitnessRates`. -/
noncomputable def fullNoLonWitnessRates : ErkRates where
  k1 := 4; k2 := 11 / 10; k3 := 11 / 10; kc := 1; kon := 5; koff := 15
  l1 := 4; l2 := 11 / 10; l3 := 11 / 10; lc := 1; lon := 0; loff := 10
  m1 := 10; m2 := 40; m3 := 10; n1 := 40; n2 := 10; n3 := 10

lemma fullNoLonWitnessRates_isFullNoLon : fullNoLonWitnessRates.IsFullNoLon where
  hk1 := by norm_num [fullNoLonWitnessRates]
  hk2 := by norm_num [fullNoLonWitnessRates]
  hk3 := by norm_num [fullNoLonWitnessRates]
  hkc := by norm_num [fullNoLonWitnessRates]
  hkon := by norm_num [fullNoLonWitnessRates]
  hkoff := by norm_num [fullNoLonWitnessRates]
  hl1 := by norm_num [fullNoLonWitnessRates]
  hl2 := by norm_num [fullNoLonWitnessRates]
  hl3 := by norm_num [fullNoLonWitnessRates]
  hlc := by norm_num [fullNoLonWitnessRates]
  hlon_zero := rfl
  hloff := by norm_num [fullNoLonWitnessRates]
  hm1 := by norm_num [fullNoLonWitnessRates]
  hm2 := by norm_num [fullNoLonWitnessRates]
  hm3 := by norm_num [fullNoLonWitnessRates]
  hn1 := by norm_num [fullNoLonWitnessRates]
  hn2 := by norm_num [fullNoLonWitnessRates]
  hn3 := by norm_num [fullNoLonWitnessRates]

/-- Exact 17-positive-rate witness for the full ERK network with `k_on = 0` (obtained by the
kinase-phosphatase involution from `fullNoLonWitnessRates`). -/
noncomputable def fullNoKonWitnessRates : ErkRates :=
  swapRates fullNoLonWitnessRates

lemma fullNoKonWitnessRates_isFullNoKon : fullNoKonWitnessRates.IsFullNoKon :=
  swapRates_isFullNoKon_of_isFullNoLon fullNoLonWitnessRates_isFullNoLon

/-- **Theorem 2 (`k_on = 0` Attainment, Conjecture 5.10 Sharpness):**
The full ERK network with `k_on = 0` and all 17 remaining rates strictly positive
(`fullNoKonWitnessRates`) attains exact cardinality `3` at `(S, E, F) = (46, 13, 13)`. -/
theorem full_erk_no_kon_attained :
    let X := erkPosSteadyStates fullNoKonWitnessRates 46 13 13
    (∃ x₁ x₂ x₃ : Fin 12 → ℝ, x₁ ∈ X ∧ x₂ ∈ X ∧ x₃ ∈ X ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃) ∧
    X.Finite ∧ X.ncard = 3 := by
  intro X
  have heff_eq : fullNoLonWitnessRates.toEffParams fullNoLonWitnessRates_isFullNoLon.toCorePos =
      minimalWitnessRates.toEffParams minimalWitnessRates_isMinimal.toIsCorePos := by
    cases h1 : fullNoLonWitnessRates.toEffParams fullNoLonWitnessRates_isFullNoLon.toCorePos
    cases h2 : minimalWitnessRates.toEffParams minimalWitnessRates_isMinimal.toIsCorePos
    simp only [ErkRates.toEffParams, fullNoLonWitnessRates, minimalWitnessRates,
      EffParams.mk.injEq] at h1 h2 ⊢
    rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  have hEq : erkPosSteadyStates fullNoLonWitnessRates 46 13 13 =
      erkPosSteadyStates minimalWitnessRates 46 13 13 :=
    erkPosSteadyStates_eq_of_toEffParams_eq
      fullNoLonWitnessRates_isFullNoLon.toCorePos
      minimalWitnessRates_isMinimal.toIsCorePos heff_eq 46 13 13
  obtain ⟨⟨x₁, x₂, x₃, h1, h2, h3, h12, h13, h23⟩, hfin, hcard⟩ := conradi_erk_conj_6_2_attained
  rw [← hEq] at h1 h2 h3 hfin hcard
  have hbij := erkPosSteadyStates_swap_bijOn fullNoLonWitnessRates 46 13 13
  have hfin_card := finite_and_ncard_eq_of_bijOn hbij hfin hcard
  refine ⟨⟨swapSpecies x₁, swapSpecies x₂, swapSpecies x₃,
    hbij.mapsTo h1, hbij.mapsTo h2, hbij.mapsTo h3,
    fun h => h12 (swapSpecies_involutive.injective h),
    fun h => h13 (swapSpecies_involutive.injective h),
    fun h => h23 (swapSpecies_involutive.injective h)⟩, hfin_card.1, hfin_card.2⟩

end ConradiErk
