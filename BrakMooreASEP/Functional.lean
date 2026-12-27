module

public import BrakMooreASEP.Operators

/-!
# ASEP Linear Functional Realization, Division-Free Recurrences, and Uniqueness

This file constructs the explicit linear functional `L_tilde w = (evalOp w e_0) 0` on
`Alg K = K⟨d, e⟩`, proves that it satisfies `IsASEPFunctional` under `NonDeg`, derives
the division-free bimoment recurrences (Proposition 4.1(a), avoiding division by `ac`
and `bd`), and proves uniqueness of `L` on all of `Alg K` via word inversions
(Proposition 4.1(b)).
-/

@[expose] public section

namespace BrakMooreASEP

variable {K : Type*} [Field K]

/-- Explicit matrix-product realization `L_tilde (w(d, e)) = e_0^T w(sd, se) e_0`. -/
noncomputable def L_tilde (q a b c d : K) : Alg K →ₗ[K] K where
  toFun w := (evalOp q a b c d w (Finsupp.single 0 1)) 0
  map_add' x y := by simp
  map_smul' r x := by simp

/-- Existence of the ASEP functional: `L_tilde` satisfies Definition 1 under `NonDeg`. -/
theorem isASEPFunctional_L_tilde {q a b c d : K} (hnd : NonDeg q a b c d) :
    IsASEPFunctional q a b c d (L_tilde q a b c d) where
  map_one := by
    simp [L_tilde]
  bulk u v := by
    change (evalOp q a b c d
        (u * (genD K * genE K - q • (genE K * genD K) - (1 - q) • (1 : Alg K)) * v)
        (Finsupp.single 0 1)) 0 = 0
    have hrel :
        evalOp q a b c d (genD K * genE K - q • (genE K * genD K) - (1 - q) • (1 : Alg K)) = 0 := by
      simp only [map_sub, map_mul, map_smul, map_one, evalOp_genD, evalOp_genE]
      rw [sd_se_comm hnd, sub_self]
    rw [map_mul, map_mul, hrel, mul_zero, zero_mul]
    simp
  right_bdry u := by
    change (evalOp q a b c d
        (u * (genD K + (b * d) • genE K - (b + d) • (1 : Alg K)))
        (Finsupp.single 0 1)) 0 = 0
    rw [map_mul, mul_apply_eq_comp]
    have hrel :
        evalOp q a b c d (genD K + (b * d) • genE K - (b + d) • (1 : Alg K))
          (Finsupp.single 0 1) = 0 := by
      simp only [map_sub, map_add, map_smul, map_one, evalOp_genD, evalOp_genE]
      exact right_bdry_op hnd
    rw [hrel]
    simp
  left_bdry v := by
    change (evalOp q a b c d
        ((genE K + (a * c) • genD K - (a + c) • (1 : Alg K)) * v)
        (Finsupp.single 0 1)) 0 = 0
    rw [map_mul, mul_apply_eq_comp]
    have hrel :
        eval0 K ∘ₗ evalOp q a b c d (genE K + (a * c) • genD K - (a + c) • (1 : Alg K)) = 0 := by
      simp only [map_sub, map_add, map_smul, map_one, evalOp_genD, evalOp_genE]
      exact left_bdry_op hnd
    have happ := LinearMap.congr_fun hrel (evalOp q a b c d v (Finsupp.single 0 1))
    simpa [eval0] using happ

section HomogeneousRelations

/-- Homogeneous form of the ASEP relations (same bulk and boundary equations, without
prescribing `F 1`). Used both for any `IsASEPFunctional` and for the difference `L1 - L2`. -/
structure IsHomASEP {K : Type*} [Field K] (q a b c d : K) (F : Alg K →ₗ[K] K) : Prop where
  bulk : ∀ u v : Alg K,
    F (u * (genD K * genE K - q • (genE K * genD K) - (1 - q) • (1 : Alg K)) * v) = 0
  right_bdry : ∀ u : Alg K,
    F (u * (genD K + (b * d) • genE K - (b + d) • (1 : Alg K))) = 0
  left_bdry : ∀ v : Alg K,
    F ((genE K + (a * c) • genD K - (a + c) • (1 : Alg K)) * v) = 0

lemma IsASEPFunctional.toHom {q a b c d : K} {L : Alg K →ₗ[K] K}
    (hL : IsASEPFunctional q a b c d L) : IsHomASEP q a b c d L where
  bulk := hL.bulk
  right_bdry := hL.right_bdry
  left_bdry := hL.left_bdry

lemma isHomASEP_sub {q a b c d : K} {L1 L2 : Alg K →ₗ[K] K}
    (h1 : IsASEPFunctional q a b c d L1) (h2 : IsASEPFunctional q a b c d L2) :
    IsHomASEP q a b c d (L1 - L2) where
  bulk u v := by simp [h1.bulk u v, h2.bulk u v]
  right_bdry u := by simp [h1.right_bdry u, h2.right_bdry u]
  left_bdry v := by simp [h1.left_bdry v, h2.left_bdry v]

lemma IsHomASEP.bulk_eq {q a b c d : K} {F : Alg K →ₗ[K] K}
    (hF : IsHomASEP q a b c d F) (u v : Alg K) :
    F (u * (genD K * genE K) * v) =
      q * F (u * (genE K * genD K) * v) + (1 - q) * F (u * v) := by
  have h := hF.bulk u v
  have hexp :
      u * (genD K * genE K - q • (genE K * genD K) - (1 - q) • (1 : Alg K)) * v =
      u * (genD K * genE K) * v - q • (u * (genE K * genD K) * v) - (1 - q) • (u * v) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
  rw [hexp, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  linear_combination h

lemma IsHomASEP.left_bdry_eq {q a b c d : K} {F : Alg K →ₗ[K] K}
    (hF : IsHomASEP q a b c d F) (v : Alg K) :
    F (genE K * v) = (a + c) * F v - a * c * F (genD K * v) := by
  have h := hF.left_bdry v
  have hexp :
      (genE K + (a * c) • genD K - (a + c) • (1 : Alg K)) * v =
      genE K * v + (a * c) • (genD K * v) - (a + c) • v := by
    simp only [sub_mul, add_mul, smul_mul_assoc, one_mul]
  rw [hexp, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  linear_combination h

lemma IsHomASEP.right_bdry_eq {q a b c d : K} {F : Alg K →ₗ[K] K}
    (hF : IsHomASEP q a b c d F) (u : Alg K) :
    F (u * genD K) = (b + d) * F u - b * d * F (u * genE K) := by
  have h := hF.right_bdry u
  have hexp :
      u * (genD K + (b * d) • genE K - (b + d) • (1 : Alg K)) =
      u * genD K + (b * d) • (u * genE K) - (b + d) • u := by
    simp only [mul_sub, mul_add, mul_smul_comm, mul_one]
  rw [hexp, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  linear_combination h

/-- `q`-Weyl commutation formula for `d^(n+1) e` inside any homogeneous ASEP functional. -/
lemma IsHomASEP.pow_d_e {q a b c d : K} {F : Alg K →ₗ[K] K}
    (hF : IsHomASEP q a b c d F) :
    ∀ (n : ℕ) (u v : Alg K),
      F (u * (genD K ^ (n + 1) * genE K) * v) =
        (1 - q ^ (n + 1)) * F (u * genD K ^ n * v)
          + q ^ (n + 1) * F (u * (genE K * genD K ^ (n + 1)) * v)
  | 0, u, v => by
      simpa [pow_one, pow_zero, mul_one, add_comm] using hF.bulk_eq u v
  | n + 1, u, v => by
      have h1 : u * (genD K ^ (n + 2) * genE K) * v =
          (u * genD K) * (genD K ^ (n + 1) * genE K) * v := by
        rw [pow_succ']
        simp only [mul_assoc]
      rw [h1, hF.pow_d_e n (u * genD K) v]
      have h2 : (u * genD K) * genD K ^ n * v = u * genD K ^ (n + 1) * v := by
        rw [pow_succ']
        simp only [mul_assoc]
      have h3 : (u * genD K) * (genE K * genD K ^ (n + 1)) * v =
          u * (genD K * genE K) * (genD K ^ (n + 1) * v) := by
        simp only [mul_assoc]
      rw [h2, h3, hF.bulk_eq u (genD K ^ (n + 1) * v)]
      have h4 : u * (genE K * genD K) * (genD K ^ (n + 1) * v) =
          u * (genE K * genD K ^ (n + 2)) * v := by
        rw [pow_succ' (genD K) (n + 1)]
        simp only [mul_assoc]
      have h5 : u * (genD K ^ (n + 1) * v) = u * genD K ^ (n + 1) * v := by
        simp only [mul_assoc]
      rw [h4, h5, pow_succ]
      ring

/-- `q`-Weyl commutation formula for `d e^(m+1)` inside any homogeneous ASEP functional. -/
lemma IsHomASEP.d_pow_e {q a b c d : K} {F : Alg K →ₗ[K] K}
    (hF : IsHomASEP q a b c d F) :
    ∀ (m : ℕ) (u v : Alg K),
      F (u * (genD K * genE K ^ (m + 1)) * v) =
        (1 - q ^ (m + 1)) * F (u * genE K ^ m * v)
          + q ^ (m + 1) * F (u * (genE K ^ (m + 1) * genD K) * v)
  | 0, u, v => by
      simpa [pow_one, pow_zero, mul_one, add_comm] using hF.bulk_eq u v
  | m + 1, u, v => by
      have h1 : u * (genD K * genE K ^ (m + 2)) * v =
          u * (genD K * genE K ^ (m + 1)) * (genE K * v) := by
        rw [pow_succ]
        simp only [mul_assoc]
      rw [h1, hF.d_pow_e m u (genE K * v)]
      have h2 : u * genE K ^ m * (genE K * v) = u * genE K ^ (m + 1) * v := by
        rw [pow_succ]
        simp only [mul_assoc]
      have h3 : u * (genE K ^ (m + 1) * genD K) * (genE K * v) =
          (u * genE K ^ (m + 1)) * (genD K * genE K) * v := by
        simp only [mul_assoc]
      rw [h2, h3, hF.bulk_eq (u * genE K ^ (m + 1)) v]
      have h4 : (u * genE K ^ (m + 1)) * (genE K * genD K) * v =
          u * (genE K ^ (m + 2) * genD K) * v := by
        rw [pow_succ (genE K) (m + 1)]
        simp only [mul_assoc]
      rw [h4, pow_succ]
      ring

/-- Division-free bulk bimoment recurrence (Brak-Moore Theorem 2, Eq. (3.3a) / Paper Eq. (4.1a)). -/
theorem IsHomASEP.bimoment_rec_left {q a b c d : K} {F : Alg K →ₗ[K] K}
    (hF : IsHomASEP q a b c d F) (i j : ℕ) :
    F (genD K ^ (i + 1) * genE K ^ (j + 1)) =
      (1 - q ^ (i + 1)) * F (genD K ^ i * genE K ^ j)
        + (a + c) * q ^ (i + 1) * F (genD K ^ (i + 1) * genE K ^ j)
        - a * c * q ^ (i + 1) * F (genD K ^ (i + 2) * genE K ^ j) := by
  have h1 : genD K ^ (i + 1) * genE K ^ (j + 1) =
      1 * (genD K ^ (i + 1) * genE K) * genE K ^ j := by
    rw [one_mul, pow_succ' (genE K) j]
    simp only [mul_assoc]
  rw [h1, hF.pow_d_e i 1 (genE K ^ j)]
  simp only [one_mul, mul_assoc]
  rw [hF.left_bdry_eq (genD K ^ (i + 1) * genE K ^ j)]
  have h2 : genD K * (genD K ^ (i + 1) * genE K ^ j) = genD K ^ (i + 2) * genE K ^ j := by
    rw [pow_succ' (genD K) (i + 1)]
    simp only [mul_assoc]
  rw [h2]
  ring

/-- Division-free bulk bimoment recurrence (Brak-Moore Theorem 2, Eq. (3.3b) / Paper Eq. (4.1b)). -/
theorem IsHomASEP.bimoment_rec_right {q a b c d : K} {F : Alg K →ₗ[K] K}
    (hF : IsHomASEP q a b c d F) (i j : ℕ) :
    F (genD K ^ (i + 1) * genE K ^ (j + 1)) =
      (1 - q ^ (j + 1)) * F (genD K ^ i * genE K ^ j)
        + (b + d) * q ^ (j + 1) * F (genD K ^ i * genE K ^ (j + 1))
        - b * d * q ^ (j + 1) * F (genD K ^ i * genE K ^ (j + 2)) := by
  have h1 : genD K ^ (i + 1) * genE K ^ (j + 1) =
      genD K ^ i * (genD K * genE K ^ (j + 1)) * 1 := by
    rw [mul_one, pow_succ (genD K) i]
    simp only [mul_assoc]
  rw [h1, hF.d_pow_e j (genD K ^ i) 1]
  simp only [mul_one, ← mul_assoc]
  rw [hF.right_bdry_eq (genD K ^ i * genE K ^ (j + 1))]
  have h2 : genD K ^ i * genE K ^ (j + 1) * genE K = genD K ^ i * genE K ^ (j + 2) := by
    rw [pow_succ (genE K) (j + 1)]
    simp only [mul_assoc]
  rw [h2]
  ring

/-- Cleared-denominator column-0 boundary recurrence at `i = 1` (Paper Eq. (4.2a) at `i = 1`),
derived without dividing by `bd`. -/
lemma IsHomASEP.bdry_col0_one {q a b c d : K} {F : Alg K →ₗ[K] K}
    (hF : IsHomASEP q a b c d F) :
    (1 - P a b c d) * F (genD K) = ((b + d) - b * d * (a + c)) * F 1 := by
  have hr := hF.right_bdry_eq 1
  have hl := hF.left_bdry_eq 1
  simp only [one_mul, mul_one] at hr hl
  unfold P
  linear_combination hr - b * d * hl

/-- Cleared-denominator column-0 boundary recurrence for `i + 2` (Paper Eq. (4.2a) for `i ≥ 2`),
derived without dividing by `bd`. -/
lemma IsHomASEP.bdry_col0_succ {q a b c d : K} {F : Alg K →ₗ[K] K}
    (hF : IsHomASEP q a b c d F) (i : ℕ) :
    (1 - P a b c d * q ^ (i + 1)) * F (genD K ^ (i + 2)) =
      ((b + d) - b * d * (a + c) * q ^ (i + 1)) * F (genD K ^ (i + 1))
        - b * d * (1 - q ^ (i + 1)) * F (genD K ^ i) := by
  have hr := hF.right_bdry_eq (genD K ^ (i + 1))
  have hpow : genD K ^ (i + 1) * genD K = genD K ^ (i + 2) := (pow_succ (genD K) (i + 1)).symm
  rw [hpow] at hr
  have hl := hF.bimoment_rec_left i 0
  simp only [zero_add, pow_zero, pow_one, mul_one] at hl
  unfold P
  linear_combination hr - b * d * hl

/-- Cleared-denominator row-0 boundary recurrence at `j = 1` (Paper Eq. (4.2b) at `j = 1`),
derived without dividing by `ac`. -/
lemma IsHomASEP.bdry_row0_one {q a b c d : K} {F : Alg K →ₗ[K] K}
    (hF : IsHomASEP q a b c d F) :
    (1 - P a b c d) * F (genE K) = ((a + c) - a * c * (b + d)) * F 1 := by
  have hl := hF.left_bdry_eq 1
  have hr := hF.right_bdry_eq 1
  simp only [one_mul, mul_one] at hl hr
  unfold P
  linear_combination hl - a * c * hr

/-- Cleared-denominator row-0 boundary recurrence for `j + 2` (Paper Eq. (4.2b) for `j ≥ 2`),
derived without dividing by `ac`. -/
lemma IsHomASEP.bdry_row0_succ {q a b c d : K} {F : Alg K →ₗ[K] K}
    (hF : IsHomASEP q a b c d F) (j : ℕ) :
    (1 - P a b c d * q ^ (j + 1)) * F (genE K ^ (j + 2)) =
      ((a + c) - a * c * (b + d) * q ^ (j + 1)) * F (genE K ^ (j + 1))
        - a * c * (1 - q ^ (j + 1)) * F (genE K ^ j) := by
  have hl := hF.left_bdry_eq (genE K ^ (j + 1))
  have hpow : genE K * genE K ^ (j + 1) = genE K ^ (j + 2) := (pow_succ' (genE K) (j + 1)).symm
  rw [hpow] at hl
  have hr := hF.bimoment_rec_right 0 j
  simp only [zero_add, pow_zero, pow_one, one_mul] at hr
  unfold P
  linear_combination hl - a * c * hr

/-- Any homogeneous ASEP functional with `F 1 = 0` vanishes on every normal-ordered
monomial `d^i e^j`. -/
lemma IsHomASEP.bimoment_eq_zero {q a b c d : K} (hnd : NonDeg q a b c d)
    {F : Alg K →ₗ[K] K} (hF : IsHomASEP q a b c d F) (h1 : F 1 = 0) :
    ∀ j i : ℕ, F (genD K ^ i * genE K ^ j) = 0 := by
  have hcol0 : ∀ i : ℕ, F (genD K ^ i) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind n ih =>
        match n with
        | 0 => simpa using h1
        | 1 =>
            have h0 := hF.bdry_col0_one
            rw [h1, mul_zero] at h0
            have hd : 1 - P a b c d ≠ 0 := by
              simpa [P] using hnd.denom_ne_zero 0 (by omega)
            simpa [pow_one] using (mul_eq_zero.mp h0).resolve_left hd
        | m + 2 =>
            have hrec := hF.bdry_col0_succ m
            rw [ih (m + 1) (by omega), ih m (by omega)] at hrec
            simp only [mul_zero, sub_zero] at hrec
            have hd : 1 - P a b c d * q ^ (m + 1) ≠ 0 := by
              have h := hnd.denom_ne_zero ((m + 1 : ℕ) : ℤ) (by omega)
              rw [zpow_natCast] at h
              exact h
            exact (mul_eq_zero.mp hrec).resolve_left hd
  intro j
  induction j with
  | zero =>
      intro i
      simpa using hcol0 i
  | succ j ih =>
      intro i
      cases i with
      | zero =>
          have hl := hF.left_bdry_eq (genE K ^ j)
          have hpow : genE K * genE K ^ j = genD K ^ 0 * genE K ^ (j + 1) := by
            rw [pow_zero, one_mul, pow_succ']
          rw [hpow] at hl
          have h0 : F (genE K ^ j) = 0 := by simpa using ih 0
          have h1' : F (genD K * genE K ^ j) = 0 := by simpa using ih 1
          rw [h0, h1'] at hl
          simpa using hl
      | succ i' =>
          have hrec := hF.bimoment_rec_left i' j
          rw [ih i', ih (i' + 1), ih (i' + 2)] at hrec
          simpa using hrec

end HomogeneousRelations

section WordsAndUniqueness

/-- Evaluate a word over `{Gen.d, Gen.e}` in the free algebra `Alg K`. -/
noncomputable def evalWord (K : Type*) [Field K] : List Gen → Alg K
  | [] => 1
  | Gen.d :: rest => genD K * evalWord K rest
  | Gen.e :: rest => genE K * evalWord K rest

lemma evalWord_append (u v : List Gen) :
    evalWord K (u ++ v) = evalWord K u * evalWord K v := by
  induction u with
  | nil => simp [evalWord]
  | cons g rest ih =>
      cases g <;> simp [evalWord, ih, mul_assoc]

lemma evalWord_replicate_d (i : ℕ) :
    evalWord K (List.replicate i Gen.d) = genD K ^ i := by
  induction i with
  | zero => simp [evalWord]
  | succ i ih => simp [List.replicate_succ, evalWord, ih, pow_succ']

lemma evalWord_replicate_e (j : ℕ) :
    evalWord K (List.replicate j Gen.e) = genE K ^ j := by
  induction j with
  | zero => simp [evalWord]
  | succ j ih => simp [List.replicate_succ, evalWord, ih, pow_succ']

/-- Number of `(e, d)` inversions in a word over `{Gen.d, Gen.e}`. -/
def inversions : List Gen → ℕ
  | [] => 0
  | Gen.d :: rest => inversions rest
  | Gen.e :: rest => rest.count Gen.d + inversions rest

private lemma eq_replicate_e_of_count_d_zero :
    ∀ w : List Gen, w.count Gen.d = 0 → w = List.replicate w.length Gen.e
  | [], _ => rfl
  | Gen.d :: rest, h => by
      simp at h
  | Gen.e :: rest, h => by
      have hrest : rest.count Gen.d = 0 := by
        simpa [List.count_cons] using h
      have ih := eq_replicate_e_of_count_d_zero rest hrest
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (List.cons Gen.e) ih

private lemma normal_form_of_inversions_zero :
    ∀ w : List Gen, inversions w = 0 →
      ∃ i j : ℕ, w = List.replicate i Gen.d ++ List.replicate j Gen.e
  | [], _ => ⟨0, 0, rfl⟩
  | Gen.d :: rest, h => by
      have hrest : inversions rest = 0 := h
      obtain ⟨i, j, hw⟩ := normal_form_of_inversions_zero rest hrest
      refine ⟨i + 1, j, ?_⟩
      simp [List.replicate_succ, hw]
  | Gen.e :: rest, h => by
      have hc : rest.count Gen.d = 0 := by
        simp [inversions] at h
        exact h.1
      refine ⟨0, rest.length + 1, ?_⟩
      have hrep := eq_replicate_e_of_count_d_zero rest hc
      rw [List.replicate_zero, List.nil_append, List.replicate_succ]
      exact congrArg (List.cons Gen.e) hrep

private lemma exists_adjacent_ed_of_inversions_pos :
    ∀ w : List Gen, 0 < inversions w →
      ∃ u v : List Gen, w = u ++ [Gen.e, Gen.d] ++ v
  | [], h => by simp [inversions] at h
  | Gen.d :: rest, h => by
      obtain ⟨u, v, hw⟩ := exists_adjacent_ed_of_inversions_pos rest h
      exact ⟨Gen.d :: u, v, by simp [hw]⟩
  | Gen.e :: [], h => by
      simp [inversions] at h
  | Gen.e :: Gen.d :: tail, _ =>
      ⟨[], tail, rfl⟩
  | Gen.e :: Gen.e :: tail, h => by
      have hpos : 0 < inversions (Gen.e :: tail) := by
        simp [inversions] at h ⊢
        omega
      obtain ⟨u, v, hw⟩ := exists_adjacent_ed_of_inversions_pos (Gen.e :: tail) hpos
      exact ⟨Gen.e :: u, v, by simp [hw]⟩

private lemma inversions_swap_ed (u v : List Gen) :
    inversions (u ++ [Gen.d, Gen.e] ++ v) + 1 = inversions (u ++ [Gen.e, Gen.d] ++ v) := by
  induction u with
  | nil =>
      simp only [List.nil_append, List.cons_append, inversions, List.count_cons, beq_self_eq_true,
        ↓reduceIte]
      omega
  | cons g rest ih =>
      cases g with
      | d =>
          simpa [inversions] using ih
      | e =>
          simp only [List.cons_append, inversions]
          have hcnt :
              (rest ++ [Gen.d, Gen.e] ++ v).count Gen.d =
              (rest ++ [Gen.e, Gen.d] ++ v).count Gen.d := by
            simp [List.count_append]
          omega

private lemma evalWord_vanish {q a b c d : K} (hnd : NonDeg q a b c d)
    {F : Alg K →ₗ[K] K} (hF : IsHomASEP q a b c d F) (h1 : F 1 = 0) :
    ∀ (n : ℕ) (w : List Gen), w.length ≤ n → F (evalWord K w) = 0 := by
  intro n
  induction n with
  | zero =>
      intro w hw
      cases w with
      | nil => simpa [evalWord] using h1
      | cons _ _ => simp at hw
  | succ n ihLen =>
      suffices hInv : ∀ (k : ℕ) (w : List Gen), w.length ≤ n + 1 → inversions w = k →
          F (evalWord K w) = 0 by
        intro w hw
        exact hInv (inversions w) w hw rfl
      intro k
      induction k with
      | zero =>
          intro w _ hinv
          obtain ⟨i, j, rfl⟩ := normal_form_of_inversions_zero w hinv
          rw [evalWord_append, evalWord_replicate_d, evalWord_replicate_e]
          exact hF.bimoment_eq_zero hnd h1 j i
      | succ k ihInv =>
          intro w hw hinv
          obtain ⟨u, v, rfl⟩ := exists_adjacent_ed_of_inversions_pos w (by omega)
          let w' := u ++ [Gen.d, Gen.e] ++ v
          have hlen_w' : w'.length ≤ n + 1 := by
            simp only [w', List.length_append, List.length_cons, List.length_nil] at hw ⊢
            omega
          have hinv_w' : inversions w' = k := by
            have hsw := inversions_swap_ed u v
            dsimp only [w']
            omega
          have hlen_uv : (u ++ v).length ≤ n := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hw ⊢
            omega
          have hw'_zero : F (evalWord K w') = 0 := ihInv w' hlen_w' hinv_w'
          have huv_zero : F (evalWord K (u ++ v)) = 0 := ihLen (u ++ v) hlen_uv
          have hbulk := hF.bulk_eq (evalWord K u) (evalWord K v)
          have heq1 : evalWord K u * (genD K * genE K) * evalWord K v = evalWord K w' := by
            simp [w', evalWord_append, evalWord, mul_assoc]
          have heq2 : evalWord K u * (genE K * genD K) * evalWord K v =
              evalWord K (u ++ [Gen.e, Gen.d] ++ v) := by
            simp [evalWord_append, evalWord, mul_assoc]
          have heq3 : evalWord K u * evalWord K v = evalWord K (u ++ v) := by
            rw [evalWord_append]
          rw [heq1, heq2, heq3, hw'_zero, huv_zero] at hbulk
          have hqmul : q * F (evalWord K (u ++ [Gen.e, Gen.d] ++ v)) = 0 := by
            linear_combination -hbulk
          exact (mul_eq_zero.mp hqmul).resolve_left hnd.q_ne_zero

private lemma mem_span_evalWord (x : Alg K) :
    x ∈ Submodule.span K (Set.range (evalWord K)) := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
      have hr : algebraMap K (Alg K) r = r • evalWord K [] := by
        simp [evalWord, Algebra.algebraMap_eq_smul_one]
      rw [hr]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], rfl⟩)
  | grade1 g =>
      have hg : FreeAlgebra.ι K g = evalWord K [g] := by
        cases g <;> simp [evalWord, genD, genE]
      rw [hg]
      exact Submodule.subset_span ⟨[g], rfl⟩
  | add a b ha hb =>
      exact Submodule.add_mem _ ha hb
  | mul a b ha hb =>
      refine Submodule.span_induction (p := fun y _ => y * b ∈ Submodule.span K (Set.range (evalWord K)))
        ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨u, rfl⟩
        refine Submodule.span_induction
          (p := fun z _ => evalWord K u * z ∈ Submodule.span K (Set.range (evalWord K)))
          ?_ ?_ ?_ ?_ hb
        · rintro _ ⟨v, rfl⟩
          rw [← evalWord_append]
          exact Submodule.subset_span ⟨u ++ v, rfl⟩
        · simp
        · intro x y _ _ hx hy
          rw [mul_add]
          exact Submodule.add_mem _ hx hy
        · intro r x _ hx
          rw [mul_smul_comm]
          exact Submodule.smul_mem _ r hx
      · simp
      · intro x y _ _ hx hy
        rw [add_mul]
        exact Submodule.add_mem _ hx hy
      · intro r x _ hx
        rw [smul_mul_assoc]
        exact Submodule.smul_mem _ r hx

/-- Proposition 4.1(b): Division-free uniqueness of the five-parameter ASEP functional
on the entire free algebra `Alg K = K⟨d, e⟩`. -/
theorem isASEPFunctional_unique {q a b c d : K} (hnd : NonDeg q a b c d)
    {L1 L2 : Alg K →ₗ[K] K}
    (h1 : IsASEPFunctional q a b c d L1) (h2 : IsASEPFunctional q a b c d L2) :
    L1 = L2 := by
  have hhom : IsHomASEP q a b c d (L1 - L2) := isHomASEP_sub h1 h2
  have hmap1 : (L1 - L2) 1 = 0 := by simp [h1.map_one, h2.map_one]
  ext x
  have hzero : (L1 - L2) x = 0 := by
    refine Submodule.span_induction (p := fun y _ => (L1 - L2) y = 0)
      ?_ ?_ ?_ ?_ (mem_span_evalWord (K := K) x)
    · rintro _ ⟨w, rfl⟩
      exact evalWord_vanish hnd hhom hmap1 w.length w le_rfl
    · simp
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro r a _ ha
      rw [map_smul, ha, smul_zero]
  exact sub_eq_zero.mp hzero

/-- Combined existence and uniqueness of `L` on `Alg K` (Theorem 1(i)). -/
theorem existsUnique_isASEPFunctional {q a b c d : K} (hnd : NonDeg q a b c d) :
    ∃! L : Alg K →ₗ[K] K, IsASEPFunctional q a b c d L :=
  ⟨L_tilde q a b c d, isASEPFunctional_L_tilde hnd,
    fun _ hL => isASEPFunctional_unique hnd hL (isASEPFunctional_L_tilde hnd)⟩

end WordsAndUniqueness

end BrakMooreASEP
