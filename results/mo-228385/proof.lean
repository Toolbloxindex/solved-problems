import OMAStatements.S_mo_228385
import Mathlib.Order.Interval.Finset.Fin

open Finset
open OMA.S_mo_228385

-- A downward-closed set contains rank j exactly when it has at least j + 1 elements.
private lemma rankCutoff {n : ℕ} (j : Fin n) (Q : Fin n → Prop) [DecidablePred Q]
    (hQ : ∀ a b, a ≤ b → Q b → Q a) :
    j.val + 1 ≤ ∑ k, (if Q k then 1 else 0 : ℕ) ↔ Q j := by
  rw [← Finset.card_filter]
  constructor
  · intro hc
    apply Decidable.byContradiction
    intro hj
    have hs : (univ.filter Q) ⊆ Iio j := by
      intro k hk
      rw [mem_Iio]
      exact lt_of_not_ge (fun hjk => hj (hQ j k hjk (mem_filter.mp hk).2))
    have hb := card_le_card hs
    rw [Fin.card_Iio] at hb
    exact Nat.not_succ_le_self _ (hc.trans hb)
  · intro hj
    have hs : Iic j ⊆ univ.filter Q := by
      intro k hk
      exact mem_filter.mpr ⟨mem_univ _, hQ k j (mem_Iic.mp hk) hj⟩
    have hb := card_le_card hs
    simpa only [Fin.card_Iic] using hb

private lemma visits_rankCutoff {m n : ℕ} (w : Fin n → Fin m) (j : Fin n)
    (Q : Fin m → Prop) [DecidablePred Q] (hQ : ∀ a b, a ≤ b → Q b → Q a) :
    j.val + 1 ≤ visits (fun x => decide (Q x)) w ↔ Q (kth w j) := by
  unfold visits
  simp only [decide_eq_true_eq]
  rw [← Equiv.sum_comp (Tuple.sort w) (fun k => if Q (w k) then (1 : ℕ) else 0)]
  exact rankCutoff j (fun k => Q (kth w k))
    (fun a b hab => hQ _ _ (Tuple.monotone_sort w hab))

private lemma sum_cons_paths {m n : ℕ} (f : (Fin (n + 1) → Fin m) → ℝ) :
    (∑ w, f w) = ∑ x : Fin m, ∑ v : Fin n → Fin m, f (Fin.cons x v) := by
  calc
    (∑ w, f w) =
        ∑ a : Fin m × (Fin n → Fin m), f (Fin.cons a.1 a.2) :=
      (Equiv.sum_comp (Fin.consEquiv (fun _ => Fin m)) f).symm
    _ = _ := Fintype.sum_prod_type _

-- Split according to the first observation and count the remaining required visits.
private lemma threshold_is_pathProb {m : ℕ} (P : Fin m → Fin m → ℝ)
    (C : Fin m → Bool) (n : ℕ) (p : Fin m → ℝ) (B : Fin n → Fin m → Bool) (r : ℕ) :
    threshold P C n p B r =
      pathProb p P (fun w => (∀ s, B s (w s) = true) ∧ r ≤ visits C w) := by
  induction n generalizing p r with
  | zero =>
    simp [threshold, pathProb, weight, visits]
  | succ n ih =>
    rw [threshold, pathProb, sum_cons_paths]
    apply sum_congr rfl
    intro x _
    have hsplit (v : Fin n → Fin m) :
        ((∀ s, B s (Fin.cons (α := fun _ => Fin m) x v s) = true) ∧ r ≤ visits C (Fin.cons x v)) ↔
          B 0 x = true ∧
          ((∀ s, Fin.tail B s (v s) = true) ∧
            r - (if C x then 1 else 0) ≤ visits C v) := by
      simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, visits,
        Fin.sum_univ_succ, Fin.tail, Nat.sub_le_iff_le_add, Nat.add_comm, and_assoc]
    simp only [hsplit, weight, Fin.cons_zero, Fin.tail_cons, ih, pathProb]
    by_cases hx : B 0 x = true
    · simp only [hx, if_true, true_and, mul_sum]
      apply sum_congr rfl
      intro v _
      split <;> simp_all
    · simp [hx]

private lemma rankMass_is_pathProb {m n : ℕ} (p : Fin m → ℝ) (P : Fin m → Fin m → ℝ)
    (B : Fin n → Fin m → Bool) (j : Fin n) (i : Fin m) :
    rankMass p P B j i =
      pathProb p P (fun w => (∀ s, B s (w s) = true) ∧ kth w j = i) := by
  simp only [rankMass, threshold_is_pathProb, pathProb, ← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  simp only [visits_rankCutoff w j (fun x => x ≤ i) (fun _ _ => le_trans),
    visits_rankCutoff w j (fun x => x < i) (fun _ _ => lt_of_le_of_lt)]
  by_cases hb : ∀ s, B s (w s) = true
  · rcases lt_trichotomy (kth w j) i with hlt | heq | hgt
    · simp [hb, hlt, hlt.le, hlt.ne]
    · simp [hb, heq]
    · simp [hb, hgt.not_ge, hgt.not_gt, hgt.ne']
  · simp [hb]

private lemma weight_nonnegative {m : ℕ} (P : Fin m → Fin m → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (n : ℕ) (p : Fin m → ℝ)
    (hp : ∀ x, 0 ≤ p x) (w : Fin n → Fin m) :
    0 ≤ weight P n p w := by
  induction n generalizing p with
  | zero => simp [weight]
  | succ n ih =>
    exact mul_nonneg (hp _) (ih _ (hP _) _)

private lemma sum_weight_eq_one {m : ℕ} (P : Fin m → Fin m → ℝ)
    (hP : ∀ x, ∑ y, P x y = 1) (n : ℕ) (p : Fin m → ℝ)
    (hp : ∑ x, p x = 1) : (∑ w : Fin n → Fin m, weight P n p w) = 1 := by
  induction n generalizing p with
  | zero => simp [weight]
  | succ n ih =>
    rw [sum_cons_paths]
    simp only [weight, Fin.cons_zero, Fin.tail_cons, ← mul_sum, ih _ (hP _), mul_one]
    exact hp

private lemma atState_iff {m n : ℕ} (t : Fin n) (i : Fin m) (w : Fin n → Fin m) :
    (∀ s, atState t i s (w s) = true) ↔ w t = i := by
  constructor
  · intro h
    simpa [atState] using h t
  · intro h s
    by_cases hs : s = t
    · subst s
      simp [atState, h]
    · simp [atState, hs]

theorem OMA.solution : type_of% @OMA.S_mo_228385.main := by
  intro m n p P hp hp1 hP hP1 j t
  refine ⟨weight_nonnegative P hP n p hp, sum_weight_eq_one P hP1 n p hp1, ?_, ?_⟩
  · intro i
    simp [rankMass_is_pathProb, pathProb]
  · simp only [rankMass_is_pathProb, pathProb, atState_iff]
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    rw [sum_eq_single (w t)]
    · simp [eq_comm]
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
