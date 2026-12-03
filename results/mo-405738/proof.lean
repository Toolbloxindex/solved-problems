import OMAStatements.S_mo_405738

open OMA.S_mo_405738 Matrix
open scoped BigOperators

namespace OMA.Mo405738

variable {n : ℕ}

abbrev V (n : ℕ) := Fin n → ℝ

noncomputable def e (i : Fin n) : V n := Pi.single i 1

noncomputable def row (M : CoxeterMatrix (Fin n)) (i : Fin n) : V n →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (Matrix.toLin' (coxeterGram M))

lemma row_apply (M : CoxeterMatrix (Fin n)) (i : Fin n) (x : V n) :
    row M i x = (coxeterGram M).mulVec x i := rfl

@[simp] lemma row_e (M : CoxeterMatrix (Fin n)) (i j : Fin n) :
    row M i (e j) = coxeterGram M i j := by
  simp [row_apply, e, Matrix.mulVec_single, Matrix.col]

@[simp] lemma gram_diag (M : CoxeterMatrix (Fin n)) (i : Fin n) :
    coxeterGram M i i = 1 := by
  simp [coxeterGram, show M i i = 1 from M.diagonal i]

noncomputable def c (m : ℕ) : ℝ := if m = 0 then 1 else Real.cos (Real.pi / m)

lemma gram_off (M : CoxeterMatrix (Fin n)) {i j : Fin n} (h : i ≠ j) :
    coxeterGram M i j = -c (M i j) := by
  simp only [coxeterGram, c]
  split_ifs <;> rfl

lemma eq_label (M : CoxeterMatrix (Fin n)) (i j : Fin n) : M i j = M j i :=
  M.symmetric i j

noncomputable def reflLin (M : CoxeterMatrix (Fin n)) (i : Fin n) : V n →ₗ[ℝ] V n :=
  LinearMap.id - (row M i).smulRight ((2 : ℝ) • e i)

lemma reflLin_apply (M : CoxeterMatrix (Fin n)) (i : Fin n) (x : V n) :
    reflLin M i x = x - (2 * row M i x) • e i := by
  simp only [reflLin, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, smul_smul, mul_comm]

lemma reflLin_inv (M : CoxeterMatrix (Fin n)) (i : Fin n) :
    Function.Involutive (reflLin M i) := by
  intro x
  simp only [reflLin_apply, map_sub, map_smul, row_e, gram_diag, smul_eq_mul, mul_one]
  module

noncomputable def refl (M : CoxeterMatrix (Fin n)) (i : Fin n) : V n ≃ₗ[ℝ] V n :=
  LinearEquiv.ofInvolutive (reflLin M i) (reflLin_inv M i)

lemma refl_apply (M : CoxeterMatrix (Fin n)) (i : Fin n) (x : V n) :
    refl M i x = x - (2 * row M i x) • e i :=
  reflLin_apply M i x

@[simp] lemma refl_sq (M : CoxeterMatrix (Fin n)) (i : Fin n) :
    refl M i * refl M i = 1 := by
  ext x : 1
  exact reflLin_inv M i x

@[simp] lemma refl_self (M : CoxeterMatrix (Fin n)) (i : Fin n) :
    refl M i (e i) = -e i := by
  rw [refl_apply, row_e, gram_diag]
  module

lemma refl_other (M : CoxeterMatrix (Fin n)) {i j : Fin n} (h : i ≠ j) :
    refl M j (e i) = e i + (2 * c (M i j)) • e j := by
  rw [refl_apply, row_e, gram_off M h.symm, eq_label M j i]
  module

-- The alternating rank-two roots are governed by a sine recurrence.
noncomputable def q (m k : ℕ) : ℝ :=
  if m = 0 then k else Real.sin (k * (Real.pi / m)) / Real.sin (Real.pi / m)

lemma angle_bounds {m : ℕ} (hm : 2 ≤ m) :
    0 < Real.pi / (m : ℝ) ∧ Real.pi / (m : ℝ) ≤ Real.pi / 2 := by
  have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  constructor
  · positivity
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm'

lemma angle_sin {m : ℕ} (hm : 2 ≤ m) : 0 < Real.sin (Real.pi / (m : ℝ)) := by
  have h := angle_bounds hm
  exact Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [Real.pi_pos])

@[simp] lemma q_zero (m : ℕ) : q m 0 = 0 := by simp [q]

lemma q_one {m : ℕ} (hm : m = 0 ∨ 2 ≤ m) : q m 1 = 1 := by
  rcases hm with rfl | hm
  · norm_num [q]
  · have hn : m ≠ 0 := by omega
    simp [q, hn, (angle_sin hm).ne']

lemma q_rec (m k : ℕ) : q m (k + 2) = 2 * c m * q m (k + 1) - q m k := by
  by_cases hm : m = 0
  · simp [q, c, hm] <;> ring
  · simp only [q, c, if_neg hm, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    let a := Real.pi / (m : ℝ)
    change Real.sin ((↑k + 2) * a) / Real.sin a =
      2 * Real.cos a * (Real.sin ((↑k + 1) * a) / Real.sin a) -
        Real.sin (↑k * a) / Real.sin a
    have hs := Real.sin_add_sin ((↑k + 2) * a) (↑k * a)
    rw [show (((k : ℝ) + 2) * a + ↑k * a) / 2 = (↑k + 1) * a by ring,
      show (((k : ℝ) + 2) * a - ↑k * a) / 2 = a by ring] at hs
    have he : Real.sin ((↑k + 2) * a) =
        2 * Real.cos a * Real.sin ((↑k + 1) * a) - Real.sin (↑k * a) := by
      linarith only [hs]
    rw [he, sub_div, mul_div_assoc]

lemma q_nonneg {m k : ℕ} (hm : m = 0 ∨ (2 ≤ m ∧ k ≤ m)) : 0 ≤ q m k := by
  rcases hm with rfl | ⟨hm, hk⟩
  · simp [q]
  · have hne : m ≠ 0 := by omega
    rw [q, if_neg hne]
    apply div_nonneg _ (angle_sin hm).le
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
      rw [← mul_div_assoc, div_le_iff₀ hp]
      simpa only [mul_comm Real.pi (m : ℝ)] using
        mul_le_mul_of_nonneg_right hk' Real.pi_pos.le

lemma label_cases (M : CoxeterMatrix (Fin n)) {i j : Fin n} (h : i ≠ j) :
    M i j = 0 ∨ 2 ≤ M i j := by
  have := M.off_diagonal i j h
  change M i j ≠ 1 at this
  omega

def alt {G : Type*} [Monoid G] (a b : G) : ℕ → G
  | 0 => 1
  | k + 1 => alt b a k * b

lemma alt_even {G : Type*} [Monoid G] (a b : G) (k : ℕ) :
    alt a b (2 * k) = (a * b) ^ k := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]
    simp only [alt, ih, pow_succ, mul_assoc]

lemma alt_root (M : CoxeterMatrix (Fin n)) (k : ℕ) {i j : Fin n} (h : i ≠ j) :
    alt (refl M i) (refl M j) k (e i) =
      q (M i j) (k + 1) • e (if Even k then i else j) +
      q (M i j) k • e (if Even k then j else i) := by
  induction k using Nat.twoStepInduction generalizing i j with
  | zero => simp [alt, q_one (label_cases M h)]
  | one =>
    rw [alt, alt, one_mul, refl_other M h]
    simp only [Nat.not_even_one, if_false, q_rec, q_zero, sub_zero, q_one (label_cases M h),
      mul_one, one_smul]
    abel
  | more k ih ih' =>
    have step : alt (refl M i) (refl M j) (k + 2) (e i) =
        (2 * c (M i j)) • alt (refl M j) (refl M i) (k + 1) (e j) -
        alt (refl M i) (refl M j) k (e i) := by
      conv_lhs => rw [alt, LinearEquiv.mul_apply, refl_other M h, map_add, map_smul]
      rw [show alt (refl M j) (refl M i) (k + 1) (e i) =
          -alt (refl M i) (refl M j) k (e i) by
        rw [alt, LinearEquiv.mul_apply, refl_self, map_neg]]
      abel
    rw [step, ih' h.symm, ih h, eq_label M j i]
    simp only [Nat.even_add_one, not_not, ite_not, smul_add, smul_smul]
    rw [q_rec (M i j) (k + 1), q_rec (M i j) k]
    simp only [sub_smul]
    abel

lemma q_period {m : ℕ} (hm : 2 ≤ m) :
    q m (2 * m) = 0 ∧ q m (2 * m + 1) = 1 := by
  have hn : m ≠ 0 := by omega
  have hr : (m : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [q, if_neg hn, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [show 2 * (m : ℝ) * (Real.pi / ↑m) = 2 * Real.pi by field_simp,
    show (2 * (m : ℝ) + 1) * (Real.pi / ↑m) =
      Real.pi / ↑m + 2 * Real.pi by field_simp <;> ring]
  simp [Real.sin_add_two_pi, (angle_sin hm).ne']

lemma rels (M : CoxeterMatrix (Fin n)) : M.IsLiftable (refl M) := by
  intro i j
  change (refl M i * refl M j) ^ M i j = 1
  by_cases hij : i = j
  · subst j
    rw [refl_sq, one_pow]
  by_cases hm : M i j = 0
  · rw [hm, pow_zero]
  let m := M i j
  have hm2 : 2 ≤ m := (label_cases M hij).resolve_left hm
  have h1 (a b : Fin n) (hab : a ≠ b) (heq : M a b = m) :
      ((refl M a * refl M b) ^ m) (e a) = e a := by
    rw [← alt_even, alt_root M _ hab, heq, (q_period hm2).1, (q_period hm2).2]
    have hp : Even (2 * m) := ⟨m, by omega⟩
    simp [hp]
  have hi := h1 i j hij rfl
  have hinv (a : Fin n) : (refl M a)⁻¹ = refl M a :=
    inv_eq_of_mul_eq_one_right (refl_sq M a)
  have hj : ((refl M i * refl M j) ^ m) (e j) = e j := by
    have h := h1 j i (Ne.symm hij) (eq_label M j i)
    have hh : ((refl M i * refl M j) ^ m)⁻¹ (e j) = e j := by
      rw [← inv_pow, _root_.mul_inv_rev, hinv, hinv]
      exact h
    have hh' := (congrArg (fun x => ((refl M i * refl M j) ^ m) x) hh).symm
    change ((refl M i * refl M j) ^ m) (e j) =
      ((refl M i * refl M j) ^ m) (((refl M i * refl M j) ^ m).symm (e j)) at hh'
    simpa only [LinearEquiv.apply_symm_apply] using hh'
  have hc : 0 ≤ c m ∧ c m < 1 := by
    rw [c, if_neg hm]
    have ha := angle_bounds hm2
    refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ha.2⟩, ?_⟩
    have hp := sq_pos_of_pos (angle_sin hm2)
    have he := Real.sin_sq_add_cos_sq (Real.pi / (m : ℝ))
    by_contra! h
    nlinarith [sq_nonneg (Real.cos (Real.pi / (m : ℝ)) - 1)]
  have hd : 1 - c m ^ 2 ≠ 0 := by nlinarith [hc.1, hc.2, mul_pos (sub_pos.mpr hc.2) (show 0 < 1 + c m by linarith [hc.1])]
  ext x : 1
  change ((refl M i * refl M j) ^ m) x = x
  let a := (row M i x + c m * row M j x) / (1 - c m ^ 2)
  let b := (row M j x + c m * row M i x) / (1 - c m ^ 2)
  let y := x - a • e i - b • e j
  have hyi : row M i y = 0 := by
    simp only [y, map_sub, map_smul, row_e, gram_diag, smul_eq_mul, mul_one, gram_off M hij]
    change row M i x - a - b * -c m = 0
    dsimp [a, b]
    field_simp
    <;> ring
  have hyj : row M j y = 0 := by
    simp only [y, map_sub, map_smul, row_e, gram_diag, smul_eq_mul, mul_one,
      gram_off M (Ne.symm hij), eq_label M j i]
    change row M j x - a * -c m - b = 0
    dsimp [a, b]
    field_simp
    <;> ring
  have hy : (refl M i * refl M j) y = y := by
    simp [LinearEquiv.mul_apply, refl_apply, hyi, hyj]
  have hyp (k : ℕ) : ((refl M i * refl M j) ^ k) y = y := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, LinearEquiv.mul_apply, hy, ih]
  have hx : x = y + a • e i + b • e j := by dsimp [y]; abel
  conv_lhs => rw [hx, map_add, map_add, map_smul, map_smul, hyp, hi, hj]
  exact hx.symm

variable {W : Type*} [Group W] {M : CoxeterMatrix (Fin n)}

noncomputable def rep (cs : CoxeterSystem M W) : W →* (V n ≃ₗ[ℝ] V n) :=
  cs.lift ⟨refl M, rels M⟩

@[simp] lemma rep_simple (cs : CoxeterSystem M W) (i : Fin n) :
    rep cs (cs.simple i) = refl M i :=
  cs.lift_apply_simple (rels M) i

lemma alt_word (cs : CoxeterSystem M W) (i j : Fin n) (k : ℕ) :
    alt (cs.simple i) (cs.simple j) k =
      cs.wordProd (CoxeterSystem.alternatingWord i j k) := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih => rw [alt, CoxeterSystem.alternatingWord_succ, cs.wordProd_concat, ih]

lemma alt_front (cs : CoxeterSystem M W) (i j : Fin n) (k : ℕ) :
    alt (cs.simple i) (cs.simple j) (k + 1) =
      cs.simple (if Even k then j else i) * alt (cs.simple i) (cs.simple j) k := by
  rw [alt_word, CoxeterSystem.alternatingWord_succ', cs.wordProd_cons, alt_word]

lemma alt_len (cs : CoxeterSystem M W) (i j : Fin n) (k : ℕ) :
    cs.length (alt (cs.simple i) (cs.simple j) k) ≤ k := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    rw [alt_front]
    have h := cs.length_mul_le (cs.simple (if Even k then j else i))
      (alt (cs.simple i) (cs.simple j) k)
    rw [cs.length_simple] at h
    omega

lemma alt_braid (cs : CoxeterSystem M W) (i j : Fin n) :
    alt (cs.simple i) (cs.simple j) (M i j) =
      alt (cs.simple j) (cs.simple i) (M i j) := by
  rw [alt_word, alt_word]
  have h := cs.wordProd_braidWord_eq i j
  change cs.wordProd (CoxeterSystem.alternatingWord i j (M i j)) =
    cs.wordProd (CoxeterSystem.alternatingWord j i (M j i)) at h
  rwa [eq_label M j i] at h

lemma rep_alt (cs : CoxeterSystem M W) (i j : Fin n) (k : ℕ) :
    rep cs (alt (cs.simple i) (cs.simple j) k) = alt (refl M i) (refl M j) k := by
  induction k generalizing i j with
  | zero => simp [alt]
  | succ k ih => simp only [alt, map_mul, rep_simple, ih]

-- A maximal alternating suffix reduces the sign calculation to shorter words.
set_option maxHeartbeats 600000 in
lemma positive_root (cs : CoxeterSystem M W) (w : W) (i : Fin n)
    (hi : cs.length w < cs.length (w * cs.simple i)) :
    ∀ l, 0 ≤ rep cs w (e i) l := by
  classical
  generalize he : cs.length w = d
  induction d using Nat.strong_induction_on generalizing w i with
  | h d ih =>
    by_cases hw : w = 1
    · subst w
      intro l
      rw [map_one]
      change 0 ≤ e i l
      rw [e, Pi.single_apply]
      split_ifs <;> norm_num
    have hd : 0 < d := by
      by_contra! h
      exact hw (cs.length_eq_zero_iff.mp (by omega))
    obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw
    have hjlen := (cs.isRightDescent_iff).mp hj
    have hij : i ≠ j := by
      rintro rfl
      omega
    let A := alt (cs.simple i) (cs.simple j)
    let m := M i j
    let P (k : ℕ) := (m = 0 ∨ k ≤ m) ∧
      ∃ u : W, w = u * A k ∧ cs.length u + k = d
    have hP : P 1 := by
      refine ⟨(label_cases M hij).imp id (by omega), w * cs.simple j, ?_, by omega⟩
      simp [A, alt, mul_assoc, cs.simple_mul_simple_self]
    let k := Nat.findGreatest P d
    have hk : 1 ≤ k := Nat.le_findGreatest (by omega) hP
    obtain ⟨hkm, u, hu, hul⟩ : P k := Nat.findGreatest_spec (by omega) hP
    have hlt : m = 0 ∨ k < m := by
      rcases hkm with hm | hkm
      · exact Or.inl hm
      refine Or.inr (lt_of_le_of_ne hkm ?_)
      intro h
      have hw' : w * cs.simple i =
          u * alt (cs.simple i) (cs.simple j) (k - 1) := by
        have hbr : A k = alt (cs.simple j) (cs.simple i) k := by
          exact h.symm ▸ alt_braid cs i j
        rw [hu, hbr]
        conv_lhs =>
          arg 1
          arg 2
          rw [show k = k - 1 + 1 by omega, alt]
        simp [mul_assoc, cs.simple_mul_simple_self]
      have hlen := cs.length_mul_le u (alt (cs.simple i) (cs.simple j) (k - 1))
      have hA := alt_len cs i j (k - 1)
      rw [hw'] at hi
      omega
    let a := if Even k then j else i
    let b := if Even k then i else j
    have ha : cs.length u < cs.length (u * cs.simple a) := by
      rcases cs.length_mul_simple u a with h | h
      · omega
      have hP' : P (k + 1) := by
        refine ⟨hlt.imp id (by omega), u * cs.simple a, ?_, by omega⟩
        rw [hu]
        change u * A k = (u * cs.simple a) * A (k + 1)
        simp only [A, alt_front, ← mul_assoc, mul_assoc u, a,
          cs.simple_mul_simple_self, one_mul]
      have := Nat.le_findGreatest (show k + 1 ≤ d by omega) hP'
      change k + 1 ≤ k at this
      omega
    have hb : cs.length u < cs.length (u * cs.simple b) := by
      rcases cs.length_mul_simple u b with h | h
      · omega
      have hfront : A k = cs.simple b * A (k - 1) := by
        have hstep := alt_front cs i j (k - 1)
        rw [show k - 1 + 1 = k by omega] at hstep
        have hp : Even (k - 1) ↔ ¬Even k := by
          have h := @Nat.even_add_one (k - 1)
          rw [show k - 1 + 1 = k by omega] at h
          tauto
        simpa only [A, b, hp, ite_not] using hstep
      have hw' : w = (u * cs.simple b) * A (k - 1) := by
        rw [hu, hfront, mul_assoc]
      have hle := cs.length_mul_le (u * cs.simple b) (A (k - 1))
      have hA := alt_len cs i j (k - 1)
      change cs.length (A (k - 1)) ≤ k - 1 at hA
      rw [← hw'] at hle
      omega
    have hn (l : ℕ) (hl : l ≤ k + 1) : 0 ≤ q m l := by
      apply q_nonneg
      rcases hlt with hm | hm
      · exact Or.inl hm
      exact Or.inr ⟨(label_cases M hij).resolve_left (by omega), by omega⟩
    have hda := ih (cs.length u) (by omega) u a ha rfl
    have hdb := ih (cs.length u) (by omega) u b hb rfl
    intro l
    rw [hu, map_mul, LinearEquiv.mul_apply, show rep cs (A k) =
      alt (refl M i) (refl M j) k from rep_alt cs i j k, alt_root M k hij]
    change 0 ≤ rep cs u (q m (k + 1) • e b + q m k • e a) l
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (hn _ le_rfl) (hdb l))
      (mul_nonneg (hn _ (by omega)) (hda l))

lemma negative_root (cs : CoxeterSystem M W) {w : W} (hw : w ≠ 1) :
    ∃ i, ∀ l, rep cs w (e i) l ≤ 0 := by
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw
  change cs.length (w * cs.simple i) < cs.length w at hi
  have he : w * cs.simple i * cs.simple i = w := by
    simp [mul_assoc, cs.simple_mul_simple_self]
  have hp := positive_root cs (w * cs.simple i) i (by rw [he]; exact hi)
  simp only [map_mul, LinearEquiv.mul_apply, rep_simple, refl_self, map_neg, Pi.neg_apply,
    neg_nonneg] at hp
  exact ⟨i, hp⟩

lemma gram_symm (M : CoxeterMatrix (Fin n)) (i j : Fin n) :
    coxeterGram M i j = coxeterGram M j i := by
  simp only [coxeterGram, eq_label M i j]

lemma gram_nonpos (M : CoxeterMatrix (Fin n)) {i j : Fin n} (h : i ≠ j) :
    coxeterGram M i j ≤ 0 := by
  rw [gram_off M h, neg_nonpos]
  rcases label_cases M h with hm | hm
  · simp [c, hm]
  · have hb := angle_bounds hm
    rw [c, if_neg (by omega)]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hb.2⟩

lemma gram_neg (M : CoxeterMatrix (Fin n)) {i j : Fin n}
    (h : (coxeterGraph M).Adj i j) : coxeterGram M i j < 0 := by
  have hh := (SimpleGraph.fromRel_adj (fun i j => M i j ≠ 2) i j).mp h
  have hn : M i j ≠ 2 := hh.2.elim id (by rw [eq_label M i j]; exact id)
  rw [gram_off M hh.1, neg_lt_zero]
  rcases label_cases M hh.1 with h0 | h2
  · simp [c, h0]
  have hm : (2 : ℝ) < M i j := by
    exact_mod_cast (show 2 < M i j by omega)
  have ha := angle_bounds h2
  rw [c, if_neg (by omega)]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) hm⟩

-- Taking absolute values lowers the Gram quadratic form.
lemma abs_kernel (M : CoxeterMatrix (Fin n)) (hM : (coxeterGram M).PosSemidef)
    {x : V n} (hx : (coxeterGram M).mulVec x = 0) :
    (coxeterGram M).mulVec (fun i => |x i|) = 0 := by
  let y : V n := fun i => |x i|
  have hle : y ⬝ᵥ (coxeterGram M).mulVec y ≤ x ⬝ᵥ (coxeterGram M).mulVec x := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases h : i = j
    · subst j
      simp only [gram_diag, one_mul, y]
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    · have hxy : x i * x j ≤ y i * y j := by
        dsimp [y]
        rw [← abs_mul]
        exact le_abs_self _
      simpa only [mul_left_comm] using mul_le_mul_of_nonpos_left hxy (gram_nonpos M h)
  rw [hx, dotProduct_zero] at hle
  have hnon := hM.dotProduct_mulVec_nonneg y
  have hy : star y = y := by ext i; simp
  rw [hy] at hnon
  apply (hM.dotProduct_mulVec_zero_iff y).mp
  rw [hy]
  exact le_antisymm hle hnon

lemma kernel_pos (M : CoxeterMatrix (Fin n)) (hc : (coxeterGraph M).Connected)
    {x : V n} (hx : (coxeterGram M).mulVec x = 0) (hn : ∀ i, 0 ≤ x i)
    (hx0 : x ≠ 0) : ∀ i, 0 < x i := by
  intro i
  by_contra! hi
  have hzero : x i = 0 := le_antisymm hi (hn i)
  have edge {i j : Fin n} (hij : (coxeterGraph M).Adj i j) (hz : x i = 0) : x j = 0 := by
    have hs : ∑ k, coxeterGram M i k * x k = 0 := congrFun hx i
    have hnon (k : Fin n) (_ : k ∈ Finset.univ) : coxeterGram M i k * x k ≤ 0 := by
      by_cases he : i = k
      · subst k
        simp [hz]
      · exact mul_nonpos_of_nonpos_of_nonneg (gram_nonpos M he) (hn k)
    have hz' := (Finset.sum_eq_zero_iff_of_nonpos hnon).mp hs j (Finset.mem_univ _)
    exact (mul_eq_zero.mp hz').resolve_left (gram_neg M hij).ne
  apply hx0
  funext j
  obtain ⟨p⟩ := hc.preconnected i j
  have walk {a b : Fin n} (q : (coxeterGraph M).Walk a b) : x a = 0 → x b = 0 := by
    induction q with
    | nil => exact id
    | cons h _ ih => exact fun hz => ih (edge h hz)
  exact walk p hzero

lemma exists_radical (M : CoxeterMatrix (Fin n)) (hc : (coxeterGraph M).Connected)
    (hM : (coxeterGram M).PosSemidef) (hd : (coxeterGram M).det = 0) :
    ∃ δ : V n, (coxeterGram M).mulVec δ = 0 ∧ ∀ i, 0 < δ i := by
  obtain ⟨x, hn, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  refine ⟨fun i => |x i|, abs_kernel M hM hx, ?_⟩
  apply kernel_pos M hc (abs_kernel M hM hx) (fun i => abs_nonneg _)
  intro h
  apply hn
  funext i
  exact abs_eq_zero.mp (congrFun h i)

lemma scalar_radical (M : CoxeterMatrix (Fin n)) (hc : (coxeterGraph M).Connected)
    (hM : (coxeterGram M).PosSemidef) (i : Fin n) {δ : V n}
    (hδ : (coxeterGram M).mulVec δ = 0) (hpos : ∀ j, 0 < δ j)
    {x : V n} (hx : (coxeterGram M).mulVec x = 0) :
    x = (x i / δ i) • δ := by
  let y := x - (x i / δ i) • δ
  have hy : (coxeterGram M).mulVec y = 0 := by
    change Matrix.toLin' (coxeterGram M) y = 0
    rw [show y = x - (x i / δ i) • δ from rfl, map_sub, map_smul]
    change (coxeterGram M).mulVec x - (x i / δ i) • (coxeterGram M).mulVec δ = 0
    simp [hx, hδ]
  have hzero : y i = 0 := by
    simp [y, div_mul_cancel₀ _ (hpos i).ne']
  have hz : (fun j => |y j|) = (0 : V n) := by
    by_contra h
    have hh := kernel_pos M hc (abs_kernel M hM hy) (fun j => abs_nonneg (y j)) h i
    simpa [hzero] using hh
  have hy' : y = 0 := by
    funext j
    exact abs_eq_zero.mp (congrFun hz j)
  exact sub_eq_zero.mp hy'

noncomputable def B (M : CoxeterMatrix (Fin n)) : LinearMap.BilinForm ℝ (V n) :=
  Matrix.toBilin' (coxeterGram M)

lemma B_symm (M : CoxeterMatrix (Fin n)) (x y : V n) : B M x y = B M y x := by
  simp only [B, Matrix.toBilin'_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [gram_symm M j i]
  ring

@[simp] lemma B_e_left (M : CoxeterMatrix (Fin n)) (i : Fin n) (x : V n) :
    B M (e i) x = row M i x := by
  simp [B, Matrix.toBilin'_apply', e, single_dotProduct, row_apply]

@[simp] lemma B_e_right (M : CoxeterMatrix (Fin n)) (i : Fin n) (x : V n) :
    B M x (e i) = row M i x := by
  rw [B_symm, B_e_left]

lemma B_refl (M : CoxeterMatrix (Fin n)) (i : Fin n) (x y : V n) :
    B M (refl M i x) (refl M i y) = B M x y := by
  rw [refl_apply M i x, LinearMap.map_sub₂, LinearMap.map_smul₂, B_e_left]
  simp only [refl_apply, map_sub, map_smul, smul_eq_mul, B_e_right, row_e, gram_diag]
  ring

lemma rep_B (cs : CoxeterSystem M W) (w : W) (x y : V n) :
    B M (rep cs w x) (rep cs w y) = B M x y := by
  obtain ⟨a, rfl⟩ := cs.wordProd_surjective w
  induction a generalizing x y with
  | nil => simp
  | cons i a ih =>
    rw [cs.wordProd_cons, map_mul, rep_simple, LinearEquiv.mul_apply,
      LinearEquiv.mul_apply, B_refl, ih]

lemma rep_radical (cs : CoxeterSystem M W) {δ : V n}
    (hδ : (coxeterGram M).mulVec δ = 0) (w : W) : rep cs w δ = δ := by
  obtain ⟨a, rfl⟩ := cs.wordProd_surjective w
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [cs.wordProd_cons, map_mul, rep_simple, LinearEquiv.mul_apply, ih, refl_apply]
    have h : row M i δ = 0 := congrFun hδ i
    simp [h]

lemma finite_separated {A X : Type*} [MetricSpace X] [ProperSpace X]
    (p : A → X) (x₀ : X) (R ε : ℝ) (hε : 0 < ε)
    (hB : ∀ a, p a ∈ Metric.closedBall x₀ R)
    (hD : ∀ a b, a ≠ b → ε ≤ dist (p a) (p b)) : Finite A := by
  classical
  obtain ⟨s, hs, hc⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall x₀ R).totallyBounded (ε / 2) (by positivity)
  have hc' (a : A) : ∃ z : s, dist (p a) z < ε / 2 := by
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hc (hB a))
    obtain ⟨h, hd⟩ := Set.mem_iUnion.mp hz
    exact ⟨⟨z, h⟩, hd⟩
  letI : Finite s := hs
  choose f hf using hc'
  apply Finite.of_injective f
  intro a b hab
  by_contra h
  have ha := hf a
  have hb := hf b
  rw [hab] at ha
  have ht := dist_triangle (p a) (f b : X) (p b)
  rw [dist_comm (f b : X) (p b)] at ht
  linarith [hD a b h]

-- The sign test uniformly separates the images of the basis tuple.
lemma finite_normed_action {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (ρ : W →* (E ≃ₗ[ℝ] E)) (H : Subgroup W)
    (v : Fin n → E) (L : E →ₗ[ℝ] ℝ)
    (hunit : ∀ i, L (v i) = 1)
    (hneg : ∀ {w}, w ≠ 1 → ∃ i, L (ρ w (v i)) ≤ 0)
    (hn : ∀ g ∈ H, ∀ x, ‖ρ g x‖ = ‖x‖) : Finite H := by
  classical
  let Lc : E →L[ℝ] ℝ := L.toContinuousLinearMap
  letI : ProperSpace (Fin n → E) := FiniteDimensional.proper ℝ (Fin n → E)
  let p : H → Fin n → E := fun h i => ρ h (v i)
  apply finite_separated p 0 ‖fun i : Fin n => v i‖ (1 / (‖Lc‖ + 1)) (by positivity)
  · intro h
    rw [Metric.mem_closedBall, dist_zero_right, Pi.norm_def, Pi.norm_def]
    apply le_of_eq
    congr 2
    funext j
    apply NNReal.eq
    exact hn h h.property (v j)
  intro a b hab
  have hab' : (a : W)⁻¹ * (b : W) ≠ 1 := by
    intro he
    apply hab
    apply Subtype.ext
    have he' := congrArg (fun z : W => (a : W) * z) he
    simpa [← mul_assoc] using he'.symm
  obtain ⟨i, hi⟩ := hneg hab'
  let x := ρ ((a : W)⁻¹ * (b : W)) (v i) - v i
  have hval : Lc x ≤ -1 := by
    have h₁ : Lc (ρ ((a : W)⁻¹ * (b : W)) (v i)) ≤ 0 := by
      change L (ρ ((a : W)⁻¹ * (b : W)) (v i)) ≤ 0
      exact hi
    have h₂ : Lc (v i) = 1 := by
      change L (v i) = 1
      exact hunit i
    rw [show x = _ - _ from rfl, map_sub, h₂]
    linarith only [h₁]
  have hx : x = ρ (a : W)⁻¹ (p b i - p a i) := by
    change ρ ((a : W)⁻¹ * (b : W)) (v i) - v i =
      ρ (a : W)⁻¹ (ρ b (v i) - ρ a (v i))
    rw [map_sub, map_mul, LinearEquiv.mul_apply]
    congr 1
    rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hd : ‖x‖ ≤ dist (p a) (p b) := by
    rw [hx, hn _ (H.inv_mem a.property), dist_comm, dist_eq_norm]
    have hn' := norm_le_pi_norm (p b - p a) i
    exact hn'
  have hb : 1 ≤ ‖Lc‖ * dist (p a) (p b) :=
    calc
      1 ≤ ‖Lc x‖ := by
        rw [Real.norm_eq_abs, abs_of_nonpos (by linarith only [hval])]
        linarith only [hval]
      _ ≤ ‖Lc‖ * ‖x‖ := Lc.le_opNorm x
      _ ≤ ‖Lc‖ * dist (p a) (p b) := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
  apply (div_le_iff₀ (by positivity : 0 < ‖Lc‖ + 1)).mpr
  rw [mul_comm]
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

set_option maxHeartbeats 600000 in
lemma finite_fixing (cs : CoxeterSystem M W) (hc : (coxeterGraph M).Connected)
    (hM : (coxeterGram M).PosSemidef) (i₀ : Fin n) {δ : V n}
    (hδ : (coxeterGram M).mulVec δ = 0) (hpos : ∀ i, 0 < δ i)
    (f : V n →ₗ[ℝ] ℝ) (hf : f δ ≠ 0) (H : Subgroup W)
    (hH : ∀ g ∈ H, ∀ x, f (rep cs g x) = f x) : Finite H := by
  classical
  have hnon (x : V n) : 0 ≤ B M x x := by
    have h := hM.dotProduct_mulVec_nonneg x
    have hx : star x = x := by ext i; simp
    rw [hx] at h
    simpa only [B, Matrix.toBilin'_apply'] using h
  -- Adding the square of the fixed functional makes the form positive definite.
  let core : InnerProductSpace.Core ℝ (V n) :=
    { inner := fun x y => B M x y + f x * f y
      conj_inner_symm := by
        intro x y
        change B M y x + f y * f x = B M x y + f x * f y
        rw [B_symm M y x, mul_comm (f y)]
      re_inner_nonneg := by
        intro x
        change 0 ≤ B M x x + f x * f x
        nlinarith only [hnon x, sq_nonneg (f x)]
      add_left := by
        intro x y z
        change B M (x + y) z + f (x + y) * f z =
          B M x z + f x * f z + (B M y z + f y * f z)
        simp only [map_add, LinearMap.add_apply]
        ring
      smul_left := by
        intro x y r
        change B M (r • x) y + f (r • x) * f y = r * (B M x y + f x * f y)
        rw [LinearMap.map_smul₂, map_smul]
        simp only [smul_eq_mul]
        ring
      definite := by
        intro x hx
        change B M x x + f x * f x = 0 at hx
        have hB : B M x x = 0 := by nlinarith only [hnon x, sq_nonneg (f x), hx]
        have hfx : f x = 0 := by
          have hz : f x * f x = 0 := by linarith only [hx, hB]
          exact (mul_eq_zero.mp hz).elim id id
        have hx0 : (coxeterGram M).mulVec x = 0 := by
          apply (hM.dotProduct_mulVec_zero_iff x).mp
          have hh : star x = x := by ext i; simp
          rw [hh]
          simpa only [B, Matrix.toBilin'_apply'] using hB
        have he := scalar_radical M hc hM i₀ hδ hpos hx0
        have hcoef : x i₀ / δ i₀ = 0 := by
          rw [he, map_smul, smul_eq_mul] at hfx
          exact (mul_eq_zero.mp hfx).resolve_right hf
        rw [he, hcoef, zero_smul] }
  let ng : NormedAddCommGroup (V n) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (V n) _ _ _ core
  let ip : @InnerProductSpace ℝ (V n) _ ng.toSeminormedAddCommGroup :=
    InnerProductSpace.ofCore core.toCore
  let ns : @NormedSpace ℝ (V n) _ ng.toSeminormedAddCommGroup := ip.toNormedSpace
  let L : V n →ₗ[ℝ] ℝ := ∑ i : Fin n, LinearMap.proj i
  have hL (x : V n) : L x = ∑ i, x i := by
    simp [L, LinearMap.sum_apply]
  refine @finite_normed_action n W _ (V n) ng ns _ (rep cs) H e L ?_ ?_ ?_
  · intro i
    simp [hL, e, Pi.single_apply]
  · intro g hg
    obtain ⟨i, hi⟩ := negative_root cs hg
    exact ⟨i, by rw [hL]; exact Finset.sum_nonpos (fun j _ => hi j)⟩
  · intro g hg x
    change Real.sqrt (B M (rep cs g x) (rep cs g x) + f (rep cs g x) * f (rep cs g x)) =
      Real.sqrt (B M x x + f x * f x)
    rw [rep_B cs, hH g hg]

lemma reflection_vector (cs : CoxeterSystem M W) {t : W} (ht : cs.IsReflection t) :
    ∃ a : V n, rep cs t a = -a ∧ ∀ x, ∃ d : ℝ, rep cs t x - x = d • a := by
  obtain ⟨w, i, rfl⟩ := ht
  let a := rep cs w (e i)
  have hc (x : V n) : rep cs w (rep cs w⁻¹ x) = x := by
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hc' (x : V n) : rep cs w⁻¹ (rep cs w x) = x := by
    rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  refine ⟨a, ?_, ?_⟩
  · rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, rep_simple]
    rw [show rep cs w⁻¹ a = e i from hc' (e i), refl_self, map_neg]
  · intro x
    let d := 2 * row M i (rep cs w⁻¹ x)
    refine ⟨-d, ?_⟩
    rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, rep_simple,
      refl_apply, map_sub, map_smul, hc]
    change x - d • a - x = (-d) • a
    module

lemma root_span (cs : CoxeterSystem M W) (t : Fin n → W) (a : Fin n → V n)
    (ht : ∀ i x, ∃ d : ℝ, rep cs (t i) x - x = d • a i)
    (hgen : Subgroup.closure (Set.range t) = ⊤) :
    ⊤ ≤ Submodule.span ℝ (Set.range a) := by
  let U := Submodule.span ℝ (Set.range a)
  have hU (i : Fin n) : a i ∈ U := Submodule.subset_span (Set.mem_range_self i)
  let K : Subgroup W :=
    { carrier := {g | ∀ x, rep cs g x - x ∈ U}
      one_mem' := by
        intro x
        rw [map_one]
        change x - x ∈ U
        simp
      mul_mem' := by
        intro g h hg hh x
        change ∀ y, rep cs g y - y ∈ U at hg
        change ∀ y, rep cs h y - y ∈ U at hh
        change rep cs (g * h) x - x ∈ U
        rw [map_mul, LinearEquiv.mul_apply]
        have he : rep cs g (rep cs h x) - x =
            (rep cs g (rep cs h x) - rep cs h x) + (rep cs h x - x) := by abel
        rw [he]
        exact U.add_mem (hg _) (hh _)
      inv_mem' := by
        intro g hg x
        change ∀ y, rep cs g y - y ∈ U at hg
        change rep cs g⁻¹ x - x ∈ U
        have h := U.neg_mem (hg (rep cs g⁻¹ x))
        rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h
        change -(x - rep cs g⁻¹ x) ∈ U at h
        simpa only [neg_sub] using h }
  have hle : Subgroup.closure (Set.range t) ≤ K := by
    apply (Subgroup.closure_le K).mpr
    rintro g ⟨i, rfl⟩ x
    obtain ⟨d, hd⟩ := ht i x
    rw [hd]
    exact U.smul_mem d (hU i)
  rw [hgen] at hle
  have hb (i : Fin n) : e i ∈ U := by
    have h : cs.simple i ∈ K := hle (Subgroup.mem_top _)
    change ∀ x, rep cs (cs.simple i) x - x ∈ U at h
    specialize h (e i)
    rw [rep_simple, refl_self] at h
    have h' : (-2 : ℝ) • e i ∈ U := by
      convert h using 1
      module
    have h'' := U.smul_mem ((-2 : ℝ)⁻¹) h'
    simpa [smul_smul] using h''
  have he : ⇑(Pi.basisFun ℝ (Fin n)) = e := by
    funext i
    exact Pi.basisFun_apply _ _ i
  rw [← he] at hb
  calc
    ⊤ = Submodule.span ℝ (Set.range (Pi.basisFun ℝ (Fin n))) :=
      (Pi.basisFun ℝ (Fin n)).span_eq.symm
    _ ≤ U := Submodule.span_le.mpr (by rintro x ⟨i, rfl⟩; exact hb i)

def functionalStabilizer (cs : CoxeterSystem M W) (f : V n →ₗ[ℝ] ℝ) : Subgroup W :=
  { carrier := {g | ∀ x, f (rep cs g x) = f x}
    one_mem' := by
      intro x
      rw [map_one]
      rfl
    mul_mem' := by
      intro g h hg hh x
      change ∀ y, f (rep cs g y) = f y at hg
      change ∀ y, f (rep cs h y) = f y at hh
      change f (rep cs (g * h) x) = f x
      rw [map_mul, LinearEquiv.mul_apply, hg, hh]
    inv_mem' := by
      intro g hg x
      change ∀ y, f (rep cs g y) = f y at hg
      have h := hg (rep cs g⁻¹ x)
      rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h
      exact h.symm }

noncomputable def averageFunctional (cs : CoxeterSystem M W) (H : Subgroup W)
    [Fintype H] (f : V n →ₗ[ℝ] ℝ) : V n →ₗ[ℝ] ℝ :=
  ∑ g : H, f.comp (rep cs g).toLinearMap

lemma average_apply (cs : CoxeterSystem M W) (H : Subgroup W) [Fintype H]
    (f : V n →ₗ[ℝ] ℝ) (x : V n) :
    averageFunctional cs H f x = ∑ g : H, f (rep cs g x) := by
  simp [averageFunctional, LinearMap.sum_apply]

lemma average_invariant (cs : CoxeterSystem M W) (H : Subgroup W) [Fintype H]
    (f : V n →ₗ[ℝ] ℝ) (h : H) (x : V n) :
    averageFunctional cs H f (rep cs h x) = averageFunctional cs H f x := by
  rw [average_apply, average_apply]
  simp only [← LinearEquiv.mul_apply, ← map_mul]
  exact Equiv.sum_comp (Equiv.mulRight h) (fun g : H => f (rep cs g x))

end OMA.Mo405738

open OMA.Mo405738

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_405738.main := by
  classical
  intro n hn W _ M cs hc ha t ht hgen hfin
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨δ, hδ, hpos⟩ := exists_radical M hc ha.1 ha.2
  choose a ha₁ ha₂ using fun i => reflection_vector cs (ht i)
  have hsp := root_span cs t a ha₂ hgen
  let b := basisOfTopLeSpanOfCardEqFinrank a hsp (Module.finrank_pi ℝ).symm
  have hb : ∀ i, b i = a i := congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _)
  let H := Subgroup.closure (t '' {i | (i : ℕ) + 2 < n})
  letI : Finite H := hfin
  letI : Fintype H := Fintype.ofFinite H
  let f := averageFunctional cs H (LinearMap.proj i₀)
  have hfδ : 0 < f δ := by
    rw [show f = averageFunctional cs H (LinearMap.proj i₀) from rfl, average_apply]
    apply Finset.sum_pos
    · intro g _
      rw [rep_radical cs hδ]
      exact hpos i₀
    · exact ⟨1, Finset.mem_univ _⟩
  have hf (i : Fin n) (hi : (i : ℕ) + 2 < n) : f (a i) = 0 := by
    have hm : t i ∈ H := Subgroup.subset_closure ⟨i, hi, rfl⟩
    have h := average_invariant cs H (LinearMap.proj i₀) ⟨t i, hm⟩ (a i)
    change f (rep cs (t i) (a i)) = f (a i) at h
    rw [ha₁ i, map_neg] at h
    linarith
  -- The averaged functional vanishes on the first roots and is positive on the radical.
  obtain ⟨k, hk, hk'⟩ : ∃ k : Fin n, n ≤ (k : ℕ) + 2 ∧ b.repr δ k ≠ 0 := by
    by_contra! h
    have he : f δ = ∑ i, b.repr δ i * f (a i) := by
      conv_lhs => rw [← b.sum_repr δ, map_sum]
      simp only [map_smul, smul_eq_mul, hb]
    have hz : f δ = 0 := by
      rw [he]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : (i : ℕ) + 2 < n
      · rw [hf i hi, mul_zero]
      · rw [h i (by omega), zero_mul]
    exact hfδ.ne' hz
  let l : Fin n := if (k : ℕ) = n - 1 then ⟨n - 2, by omega⟩ else ⟨n - 1, by omega⟩
  have hlast : n ≤ (l : ℕ) + 2 := by
    dsimp [l]
    split_ifs <;> dsimp <;> omega
  have hkl : k ≠ l := by
    intro he
    have hv := congrArg Fin.val he
    dsimp [l] at hv
    split_ifs at hv <;> dsimp at hv <;> omega
  let F := b.coord k
  have hF : F δ ≠ 0 := hk'
  have hzero (i : Fin n) (hi : i ≠ k) : F (a i) = 0 := by
    rw [← hb i]
    simp [F, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, hi, Ne.symm hi]
  refine ⟨t l, ht l, Subgroup.subset_closure ⟨l, hlast, rfl⟩, ?_⟩
  let J := Subgroup.closure (insert (t l) (t '' {i | (i : ℕ) + 2 < n}))
  have hJ : J ≤ functionalStabilizer cs F := by
    apply (Subgroup.closure_le _).mpr
    have hmem (i : Fin n) (hi : i ≠ k) : t i ∈ functionalStabilizer cs F := by
      intro x
      change F (rep cs (t i) x) = F x
      obtain ⟨d, hd⟩ := ha₂ i x
      have h := congrArg F hd
      simp only [map_sub, map_smul, hzero i hi, smul_zero] at h
      exact sub_eq_zero.mp h
    intro g hg
    rcases hg with hg | hg
    · subst g
      exact hmem l hkl.symm
    · obtain ⟨i, hi, rfl⟩ := hg
      refine hmem i (fun h => ?_)
      subst i
      change (k : ℕ) + 2 < n at hi
      omega
  exact finite_fixing cs hc ha.1 i₀ hδ hpos F hF J (fun g hg => hJ hg)
