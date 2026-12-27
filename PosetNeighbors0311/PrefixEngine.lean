module

public import PosetNeighbors0311.PrefixCore
public import PosetNeighbors0311.Displacement

@[expose] public section

namespace PosetNeighbors0311

open scoped BigOperators

/-!
# Soundness of the Multivariate Binomial-Orthant Prefix Engine

This module proves full mathematical soundness of `checkRowCert` from `PrefixCore.lean`:
1. Bitmask, ideal-list, and unboxed sparse-vector (`SVec` vs `Vec := ℕ → ℤ × ℤ`) equivalence,
   including the lockstep single-pass nilpotent operator `svecAdvanceNLockstep` and closed-form
   final-step expansion `lastStepSVec`/`expandLastStep`.
2. Linearity of `KOp`, `NOp = KOp - Id`, and the finite-nilpotency binomial identity
   `KOp^[z] v = ∑_{k < fuel} C(z, k) • NOp^[k] v`.
3. Soundness of `PolyTree`/`PolyList`, `checkPosTree`, `expandCheckStatePoly`, and `checkOrderTreeAux`.
4. Exact fiber-sum identity conditioning on any nonempty exterior linear extension `e_ext`:
   `∑_{f |_B = e_ext} S(f) = (applySteps masks zs v_0 (fullMask a)).2`.
5. Real-valued expectation consequences for all 5 row modes (`x`, `m`, `h`, `b`, `d`) under
   `N(P, σ) ≤ 311/1000` (using `prop_disp_lt_975`, `prop_gap_spacing`, and `consec_probLt_and_strict_of_le_third`).
-/

section BitmaskAndSVec

/-! ## 1. Pure-Kernel Primitives & Bitmask/Ideal Helpers -/

lemma intIsZero_iff (x : ℤ) : intIsZero x = true ↔ x = 0 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k => exact ⟨fun h => (by cases h), fun h => by cases h⟩
  | negSucc _ => simp [intIsZero]

lemma intNonneg_iff (x : ℤ) : intNonneg x = true ↔ 0 ≤ x := by
  cases x <;> simp [intNonneg]

lemma intPos_iff (x : ℤ) : intPos x = true ↔ 0 < x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact ⟨fun h => (by cases h), fun h => False.elim (lt_irrefl (0 : ℤ) h)⟩
    | succ k => exact ⟨fun _ => Int.ofNat_lt.mpr (Nat.succ_pos k), fun _ => rfl⟩
  | negSucc _ => simp [intPos]

lemma natBeq_eq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

lemma natBle_eq_false_iff {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq, not_le]

lemma int_add_eq (a b : ℤ) : Int.add a b = a + b := rfl
lemma int_mul_eq (a b : ℤ) : Int.mul a b = a * b := rfl

lemma intLtNat_iff (r : ℤ) (m : ℕ) : intLtNat r m = true ↔ r < (m : ℤ) := by
  cases r with
  | ofNat a =>
    simp only [intLtNat, Int.ofNat_eq_natCast, Nat.cast_lt]
    rw [Nat.ble_eq]; omega
  | negSucc a =>
    simp only [intLtNat, true_iff]
    omega

lemma hasBit_eq_testBit (m i : ℕ) : hasBit m i = m.testBit i := by
  induction i generalizing m with
  | zero =>
    unfold hasBit
    rw [Nat.testBit_zero]
    change Nat.beq (m / 1 % 2) 1 = decide (m % 2 = 1)
    rw [Nat.div_one]
    have hlt : m % 2 < 2 := Nat.mod_lt _ (by omega)
    interval_cases (m % 2) <;> rfl
  | succ i ih =>
    rw [← Nat.testBit_div_two, ← ih (m / 2)]
    unfold hasBit
    change Nat.beq (m / 2 ^ (i + 1) % 2) 1 = Nat.beq (m / 2 / 2 ^ i % 2) 1
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']

lemma hasBit_zero (i : ℕ) : hasBit 0 i = false := by
  rw [hasBit_eq_testBit]; simp

lemma hasBit_fullMask {a i : ℕ} : hasBit (fullMask a) i = decide (i < a) := by
  unfold fullMask
  rw [hasBit_eq_testBit, Nat.testBit_two_pow_sub_one]

private lemma mod_two_and (a b : ℕ) : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
  have h1 : (a &&& b) % 2 < 2 := Nat.mod_lt _ (by omega)
  have h2 : a % 2 < 2 := Nat.mod_lt _ (by omega)
  have h3 : b % 2 < 2 := Nat.mod_lt _ (by omega)
  have ht := Nat.testBit_and a b 0
  simp only [Nat.testBit_zero] at ht
  interval_cases hab : (a &&& b) % 2 <;> interval_cases ha : a % 2 <;> interval_cases hb : b % 2 <;>
    simp_all

private lemma mod_two_or (a b : ℕ) : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
  have h1 : (a ||| b) % 2 < 2 := Nat.mod_lt _ (by omega)
  have h2 : a % 2 < 2 := Nat.mod_lt _ (by omega)
  have h3 : b % 2 < 2 := Nat.mod_lt _ (by omega)
  have ht := Nat.testBit_or a b 0
  simp only [Nat.testBit_zero] at ht
  interval_cases hab : (a ||| b) % 2 <;> interval_cases ha : a % 2 <;> interval_cases hb : b % 2 <;>
    simp_all

private lemma add_eq_or_of_and_eq_zero : ∀ (a b : ℕ), a &&& b = 0 → a + b = a ||| b := by
  intro a b
  induction b using Nat.div2Induction generalizing a with
  | ind b ih =>
    intro h
    by_cases hb0 : b = 0
    · subst hb0; simp
    · have hdiv : (a / 2) &&& (b / 2) = 0 := by
        rw [← Nat.and_div_two, h]
      have hmod : (a % 2) &&& (b % 2) = 0 := by
        rw [← mod_two_and, h]
      have hih := ih (by omega) (a / 2) hdiv
      have ha2 : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
      have hb2 : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
      have hor2 : a ||| b = 2 * ((a ||| b) / 2) + (a ||| b) % 2 := (Nat.div_add_mod (a ||| b) 2).symm
      rw [Nat.or_div_two, mod_two_or] at hor2
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        simp [ha, hb] at hmod hor2 ⊢ <;> omega

lemma add_two_pow_eq_or {j i : ℕ} (hnot : hasBit j i = false) : j + 2 ^ i = j ||| 2 ^ i := by
  have hdisj : j &&& 2 ^ i = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hk : i = k
    · subst hk; rw [← hasBit_eq_testBit, hnot]; simp
    · simp [hk]
  exact add_eq_or_of_and_eq_zero j (2 ^ i) hdisj

lemma hasBit_add_two_pow {j i k : ℕ} (hnot : hasBit j i = false) :
    hasBit (j + 2 ^ i) k = (hasBit j k || decide (k = i)) := by
  rw [add_two_pow_eq_or hnot, hasBit_eq_testBit, Nat.testBit_or, ← hasBit_eq_testBit,
    Nat.testBit_two_pow]
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk, Ne.symm hk]

lemma submask_iff (w a b : ℕ) :
    submask w a b = true ↔ ∀ i : ℕ, i < w → hasBit a i = true → hasBit b i = true := by
  induction w generalizing a b with
  | zero => simp [submask]
  | succ k ih =>
    unfold submask
    by_cases ha : a = 0
    · subst ha
      simp [hasBit_zero]
    · have hne : Nat.beq a 0 = false := natBeq_eq_false_iff.mpr ha
      simp only [hne]
      have hstep : ∀ x i, hasBit (x / 2) i = hasBit x (i + 1) := by
        intro x i
        rw [hasBit_eq_testBit, hasBit_eq_testBit, Nat.testBit_div_two]
      have hmod_a : a % 2 < 2 := Nat.mod_lt _ (by omega)
      have hmod_b : b % 2 < 2 := Nat.mod_lt _ (by omega)
      change (match Nat.beq (a % 2) 0 with
        | true => submask k (a / 2) (b / 2)
        | false => match Nat.beq (b % 2) 1 with
          | true => submask k (a / 2) (b / 2)
          | false => false) = true ↔ _
      interval_cases ha0 : a % 2
      · change submask k (a / 2) (b / 2) = true ↔ _
        rw [ih]
        constructor
        · intro h i hi hbi
          cases i with
          | zero =>
            rw [hasBit_eq_testBit, Nat.testBit_zero] at hbi
            simp [ha0] at hbi
          | succ j =>
            rw [← hstep b j]
            exact h j (by omega) (by rwa [hstep a j])
        · intro h j hj hbj
          rw [hstep b j]
          exact h (j + 1) (by omega) (by rwa [← hstep a j])
      · interval_cases hb0 : b % 2
        · change false = true ↔ _
          simp only [Bool.false_eq_true, false_iff, not_forall]
          refine ⟨0, by omega, ?_, ?_⟩
          · rw [hasBit_eq_testBit, Nat.testBit_zero]; simp [ha0]
          · rw [hasBit_eq_testBit, Nat.testBit_zero]; simp [hb0]
        · change submask k (a / 2) (b / 2) = true ↔ _
          rw [ih]
          constructor
          · intro h i hi hbi
            cases i with
            | zero =>
              rw [hasBit_eq_testBit, Nat.testBit_zero]; simp [hb0]
            | succ j =>
              rw [← hstep b j]
              exact h j (by omega) (by rwa [hstep a j])
          · intro h j hj hbj
            rw [hstep b j]
            exact h (j + 1) (by omega) (by rwa [← hstep a j])

lemma submask_refl (w a : ℕ) : submask w a a = true := by
  rw [submask_iff]; intro _ _ h; exact h

lemma submask_trans {w a b c : ℕ} (h1 : submask w a b = true) (h2 : submask w b c = true) :
    submask w a c = true := by
  rw [submask_iff] at h1 h2 ⊢
  intro i hi hbi; exact h2 i hi (h1 i hi hbi)

lemma le_of_submask {w a b : ℕ} (h : submask w a b = true)
    (hbound : ∀ i : ℕ, hasBit a i = true → i < w) : a ≤ b := by
  have hand : a &&& b = a := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases ha : a.testBit i
    · simp
    · have hba : hasBit a i = true := by rwa [hasBit_eq_testBit]
      have hbb : hasBit b i = true := (submask_iff w a b).mp h i (hbound i hba) hba
      rw [hasBit_eq_testBit] at hbb
      simp [hbb]
  rw [← hand]
  exact Nat.and_le_right

lemma popcount_eq_card (a mask : ℕ) :
    popcount a mask = ((Finset.univ : Finset (Fin a)).filter (fun i => hasBit mask i.val = true)).card := by
  have haux : ∀ k : ℕ, ∀ acc : ℕ,
      (List.range k).foldl (fun acc i => match hasBit mask i with | true => acc + 1 | false => acc) acc =
        acc + ((Finset.range k).filter (fun i => hasBit mask i = true)).card := by
    intro k
    induction k with
    | zero => intro acc; simp
    | succ k ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Finset.range_add_one, Finset.filter_insert]
      cases h : hasBit mask k
      · simp
      · simp only [↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp)]
        omega
  have hpop : popcount a mask = ((Finset.range a).filter (fun i => hasBit mask i = true)).card := by
    change (List.range a).foldl (fun acc i => match hasBit mask i with | true => acc + 1 | false => acc) 0 = _
    rw [haux a 0, Nat.zero_add]
  rw [hpop]
  refine Finset.card_bij (fun i hi => ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun i hi => ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩, rfl⟩)

lemma popcount_add_two_pow {a mask i : ℕ} (hia : i < a) (hnot : hasBit mask i = false) :
    popcount a (mask + 2 ^ i) = popcount a mask + 1 := by
  rw [popcount_eq_card, popcount_eq_card]
  have hset : (Finset.univ : Finset (Fin a)).filter (fun k => hasBit (mask + 2 ^ i) k.val = true) =
      insert ⟨i, hia⟩ ((Finset.univ : Finset (Fin a)).filter (fun k => hasBit mask k.val = true)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      hasBit_add_two_pow hnot, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
    tauto
  rw [hset, Finset.card_insert_of_notMem]
  simp [hnot]

lemma mem_insertSortedNat {x y : ℕ} : ∀ {xs : List ℕ},
    x ∈ insertSortedNat y xs ↔ x = y ∨ x ∈ xs
  | [] => by simp [insertSortedNat]
  | z :: zs => by
    unfold insertSortedNat
    cases h1 : Nat.ble (Nat.succ y) z
    · cases h2 : Nat.beq y z
      · simp only [List.mem_cons, mem_insertSortedNat]; tauto
      · have hyz : y = z := Nat.beq_eq.mp h2
        subst hyz; simp only [List.mem_cons]; tauto
    · simp only [List.mem_cons]

lemma insertSortedNat_pairwise (y : ℕ) : ∀ {xs : List ℕ},
    xs.Pairwise (· < ·) → (insertSortedNat y xs).Pairwise (· < ·)
  | [], _ => by simp [insertSortedNat]
  | z :: zs, hxs => by
    have hs := List.pairwise_cons.mp hxs
    unfold insertSortedNat
    cases h1 : Nat.ble (Nat.succ y) z
    · cases h2 : Nat.beq y z
      · have hnotlt : ¬ y < z := by
          have := natBle_eq_false_iff.mp h1; omega
        have hne : y ≠ z := natBeq_eq_false_iff.mp h2
        have hzy : z < y := by omega
        refine List.pairwise_cons.mpr ⟨fun a ha => ?_, insertSortedNat_pairwise y hs.2⟩
        rw [mem_insertSortedNat] at ha
        rcases ha with rfl | ha'
        · exact hzy
        · exact hs.1 a ha'
      · exact hxs
    · have hyz : y < z := by have := Nat.ble_eq.mp h1; omega
      refine List.pairwise_cons.mpr ⟨fun a ha => ?_, hxs⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hyz
      · exact lt_trans hyz (hs.1 a ha')

lemma mem_mergeSortedNat {x : ℕ} (xs ys : List ℕ) :
    x ∈ mergeSortedNat xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  unfold mergeSortedNat
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, mem_insertSortedNat, List.mem_cons]
    tauto

lemma mergeSortedNat_pairwise {xs ys : List ℕ} (hxs : xs.Pairwise (· < ·)) :
    (mergeSortedNat xs ys).Pairwise (· < ·) := by
  unfold mergeSortedNat
  induction ys generalizing xs with
  | nil => exact hxs
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact ih (insertSortedNat_pairwise y hxs)

/-- Predicate: `j` is a valid bitmask ideal of prefix word `p` (supported on `< p.length` and closed
    under `p[i]`). -/
def IsMaskIdeal (p : List ℕ) (j : ℕ) : Prop :=
  (∀ i : ℕ, hasBit j i = true → i < p.length) ∧
  (∀ i : ℕ, i < p.length → hasBit j i = true → submask p.length (getNat p i) j = true)

lemma isMaskIdeal_add_validMove {p : List ℕ} {j i : ℕ}
    (hj : IsMaskIdeal p j) (hi : i ∈ validMoves p j) :
    IsMaskIdeal p (j + 2 ^ i) := by
  unfold validMoves at hi
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hi
  rcases hi with ⟨hilen, hnot, hsub⟩
  have hj_sub : submask p.length j (j + 2 ^ i) = true := by
    rw [submask_iff]; intro k _ hk; rw [hasBit_add_two_pow hnot, hk]; rfl
  refine ⟨fun k hk => ?_, fun k hklen hbk => ?_⟩
  · rw [hasBit_add_two_pow hnot, Bool.or_eq_true, decide_eq_true_eq] at hk
    rcases hk with hk | rfl
    · exact hj.1 k hk
    · exact hilen
  · rw [hasBit_add_two_pow hnot, Bool.or_eq_true, decide_eq_true_eq] at hbk
    rcases hbk with hbk | rfl
    · exact submask_trans (hj.2 k hklen hbk) hj_sub
    · exact submask_trans hsub hj_sub

lemma ideals_pairwise_and_mem {p : List ℕ}
    (hvalid : ∀ i : ℕ, i < p.length → ∀ k : ℕ, hasBit (getNat p i) k = true → k < i) :
    (ideals p).Pairwise (· < ·) ∧ ∀ j : ℕ, j ∈ ideals p ↔ IsMaskIdeal p j := by
  let w := p.length
  have haux : ∀ (rest : List ℕ) (i : ℕ) (acc : List ℕ),
      i + rest.length ≤ w →
      acc.Pairwise (· < ·) →
      (∀ j ∈ acc, ∀ k, hasBit j k = true → k < i) →
      (∀ j, j ∈ acc ↔ (∀ k, hasBit j k = true → k < i) ∧
          (∀ k, k < i → hasBit j k = true → submask w (getNat p k) j = true)) →
      (∀ idx, idx < rest.length → rest.getD idx 0 = getNat p (i + idx)) →
      (∀ idx, idx < rest.length → ∀ k, hasBit (getNat p (i + idx)) k = true → k < i + idx) →
      (idealsAux w i rest acc).Pairwise (· < ·) ∧
      ∀ j, j ∈ idealsAux w i rest acc ↔
        (∀ k, hasBit j k = true → k < i + rest.length) ∧
        (∀ k, k < i + rest.length → hasBit j k = true → submask w (getNat p k) j = true) := by
    intro rest
    induction rest with
    | nil =>
      intro i acc _ hpw _ hmem _ _
      simpa [idealsAux] using ⟨hpw, hmem⟩
    | cons m ms ih =>
      intro i acc hlen hpw hlt_i hmem hdrop hlt_m
      have hm_eq : m = getNat p i := by simpa using hdrop 0 (by simp)
      have hm_lt : ∀ k, hasBit m k = true → k < i := by
        rw [hm_eq]; simpa using hlt_m 0 (by simp)
      let acc' := mergeSortedNat acc ((acc.filter fun j => submask w m j).map fun j => j + 2 ^ i)
      have hacc'_pw : acc'.Pairwise (· < ·) := mergeSortedNat_pairwise hpw
      have hnot_i : ∀ j ∈ acc, hasBit j i = false := fun j hj => by
        cases h : hasBit j i
        · rfl
        · exfalso; have := hlt_i j hj i h; omega
      have hacc'_lt : ∀ j ∈ acc', ∀ k, hasBit j k = true → k < i + 1 := by
        intro j hj k hk
        rw [mem_mergeSortedNat] at hj
        rcases hj with hj | hj
        · have := hlt_i j hj k hk; omega
        · obtain ⟨j₀, hj₀, rfl⟩ := List.mem_map.mp hj
          have hj₀_acc : j₀ ∈ acc := List.mem_of_mem_filter hj₀
          rw [hasBit_add_two_pow (hnot_i j₀ hj₀_acc), Bool.or_eq_true, decide_eq_true_eq] at hk
          rcases hk with hk | rfl
          · have := hlt_i j₀ hj₀_acc k hk; omega
          · omega
      have hacc'_mem : ∀ j, j ∈ acc' ↔
          (∀ k, hasBit j k = true → k < i + 1) ∧
          (∀ k, k < i + 1 → hasBit j k = true → submask w (getNat p k) j = true) := by
        intro j
        rw [mem_mergeSortedNat, List.mem_map]
        constructor
        · rintro (hj | ⟨j₀, hj₀, rfl⟩)
          · have h1 := (hmem j).mp hj
            refine ⟨fun k hk => by have := h1.1 k hk; omega, fun k hk hbk => ?_⟩
            exact h1.2 k (h1.1 k hbk) hbk
          · have hj₀_acc : j₀ ∈ acc := (List.mem_filter.mp hj₀).1
            have hj₀_sub : submask w m j₀ = true := (List.mem_filter.mp hj₀).2
            have h1 := (hmem j₀).mp hj₀_acc
            have hj₀_le : submask w j₀ (j₀ + 2 ^ i) = true := by
              rw [submask_iff]; intro k _ hk
              rw [hasBit_add_two_pow (hnot_i j₀ hj₀_acc), hk]; rfl
            refine ⟨fun k hk => ?_, fun k hk hbk => ?_⟩
            · rw [hasBit_add_two_pow (hnot_i j₀ hj₀_acc), Bool.or_eq_true, decide_eq_true_eq] at hk
              rcases hk with hk | rfl
              · have := h1.1 k hk; omega
              · omega
            · by_cases hki : k = i
              · subst hki; rw [← hm_eq]; exact submask_trans hj₀_sub hj₀_le
              · have hlt : k < i := by omega
                rw [hasBit_add_two_pow (hnot_i j₀ hj₀_acc), Bool.or_eq_true, decide_eq_true_eq] at hbk
                have hbk0 : hasBit j₀ k = true := hbk.resolve_right hki
                exact submask_trans (h1.2 k hlt hbk0) hj₀_le
        · rintro ⟨h1, h2⟩
          by_cases hbi : hasBit j i = true
          · right
            let j₀ := j &&& (fullMask i)
            have hj₀_bits : ∀ k, hasBit j₀ k = (hasBit j k && decide (k < i)) := by
              intro k
              dsimp only [j₀]
              rw [hasBit_eq_testBit, Nat.testBit_and, ← hasBit_eq_testBit, ← hasBit_eq_testBit,
                hasBit_fullMask]
            have hj₀_not : hasBit j₀ i = false := by simp [hj₀_bits]
            have hj_eq : j₀ + 2 ^ i = j := by
              apply Nat.eq_of_testBit_eq; intro k
              rw [← hasBit_eq_testBit, ← hasBit_eq_testBit, hasBit_add_two_pow hj₀_not, hj₀_bits]
              by_cases hki : k = i
              · subst hki; simp [hbi]
              · by_cases hlt : k < i
                · simp [hki, hlt]
                · have hbf : hasBit j k = false := by
                    cases hb : hasBit j k
                    · rfl
                    · exfalso; have := h1 k hb; omega
                  simp [hki, hlt, hbf]
            have hj₀_mem : j₀ ∈ acc := by
              rw [hmem]
              refine ⟨fun k hk => by rw [hj₀_bits, Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.2,
                fun k hki hbk => ?_⟩
              rw [hj₀_bits, Bool.and_eq_true, decide_eq_true_eq] at hbk
              have hsub := h2 k (by omega) hbk.1
              rw [submask_iff] at hsub ⊢
              intro r hr hbr
              have hri : r < i := by
                have hklen : k < p.length := by simp at hlen; omega
                have := hvalid k hklen r hbr
                omega
              rw [hj₀_bits, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hsub r hr hbr, hri⟩
            refine ⟨j₀, List.mem_filter.mpr ⟨hj₀_mem, ?_⟩, hj_eq⟩
            have hsub := h2 i (by omega) hbi
            rw [← hm_eq] at hsub
            rw [submask_iff] at hsub ⊢
            intro r hr hbr
            rw [hj₀_bits, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hsub r hr hbr, hm_lt r hbr⟩
          · left
            rw [hmem]
            have hbi_f : hasBit j i = false := Bool.eq_false_iff.mpr hbi
            refine ⟨fun k hk => ?_, fun k hki hbk => h2 k (by omega) hbk⟩
            have h1' := h1 k hk
            have hne : k ≠ i := fun h => by subst h; simp [hbi_f] at hk
            omega
      have hres := ih (i + 1) acc' (by simp at hlen ⊢; omega) hacc'_pw hacc'_lt hacc'_mem
        (fun idx hidx => by
          have := hdrop (idx + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 idx] using this)
        (fun idx hidx => by
          have := hlt_m (idx + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 idx] using this)
      simpa [idealsAux, acc', Nat.add_assoc, Nat.add_comm 1 ms.length] using hres
  have h0 := haux p 0 [0] (by simp [w]) (by simp)
    (fun j hj k hk => by simp at hj; subst hj; simp [hasBit_zero] at hk)
    (fun j => by
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨fun k hk => by simp [hasBit_zero] at hk, fun k hk => by omega⟩
      · rintro ⟨h1, _⟩
        apply Nat.eq_of_testBit_eq; intro k
        rw [← hasBit_eq_testBit, Nat.zero_testBit]
        cases hb : hasBit j k
        · rfl
        · exfalso; have := h1 k hb; omega)
    (fun idx hidx => by
      have hget : ∀ (l : List ℕ) (k : ℕ), l.getD k 0 = getNat l k := by
        intro l
        induction l with
        | nil => intro k; cases k <;> rfl
        | cons x xs ih =>
          intro k
          cases k with
          | zero => rfl
          | succ k => exact ih k
      simpa using hget p idx)
    (fun idx hidx k hk => by simpa using hvalid idx hidx k (by simpa using hk))
  simpa [ideals, w, IsMaskIdeal] using h0

/-! ## 2. Abstract `Vec := ℕ → ℤ × ℤ` and Unboxed `SVec` / Lockstep `TransList` Equivalence -/

/-- Abstract dense state vector mapping bitmasks `j` to `(count, scoreSum)`. -/
abbrev Vec := ℕ → ℤ × ℤ

def vecZero : Vec := fun _ => (0, 0)
def vecAdd (u v : Vec) : Vec := fun j => ((u j).1 + (v j).1, (u j).2 + (v j).2)
def vecSub (u v : Vec) : Vec := fun j => ((u j).1 - (v j).1, (u j).2 - (v j).2)
def vecSmul (c : ℤ) (v : Vec) : Vec := fun j => (c * (v j).1, c * (v j).2)
def vecAddAt (k : ℕ) (c b : ℤ) (v : Vec) : Vec :=
  fun j => if j = k then ((v j).1 + c, (v j).2 + b) else v j
def vecFilter (w req : ℕ) (v : Vec) : Vec :=
  fun j => if submask w req j then v j else (0, 0)
def vecShift (spec : ScoreSpec) (v : Vec) : Vec :=
  fun j => ((v j).1, (v j).2 + (v j).1 * remainingRank spec j)

def vecPlaceOne (spec : ScoreSpec) (first : Bool) (j : ℕ) (v : Vec) : Vec :=
  let (c, b) := v j
  (validMoves spec.p j).foldl
    (fun acc i => vecAddAt (j + 2 ^ i) c (b + c * moveWeight spec first j i) acc)
    v

def vecPlace (spec : ScoreSpec) (first : Bool) (its : List ℕ) (v : Vec) : Vec :=
  its.foldl (fun acc j => vecPlaceOne spec first j acc) v

def KOp (spec : ScoreSpec) (its : List ℕ) (v : Vec) : Vec :=
  vecPlace spec false its (vecShift spec v)

def NOp (spec : ScoreSpec) (its : List ℕ) (v : Vec) : Vec :=
  vecSub (KOp spec its v) v

def SVec.keys : SVec → List ℕ
  | .nil => []
  | .cons j _ _ tl => j :: tl.keys

def SVecSorted (v : SVec) : Prop :=
  v.keys.Pairwise (· < ·)

def SVecSupport (its : List ℕ) (v : SVec) : Prop :=
  ∀ j ∈ v.keys, j ∈ its

def svecEval (v : SVec) : Vec :=
  fun k => svecLookup k v

lemma svecEval_nil : svecEval .nil = vecZero := rfl

lemma svecIsEmpty_iff (v : SVec) : svecIsEmpty v = true ↔ v = .nil := by
  cases v <;> simp [svecIsEmpty]

lemma svecLookup_eq_zero_of_lt {k j : ℕ} {c b : ℤ} {rest : SVec} (hlt : k < j) :
    svecLookup k (.cons j c b rest) = (0, 0) := by
  unfold svecLookup
  have hne : Nat.beq j k = false := natBeq_eq_false_iff.mpr (by omega)
  have hble : Nat.ble (Nat.succ k) j = true := Nat.ble_eq.mpr hlt
  simp [hne, hble]

lemma svecLookup_eq_zero_of_all_gt {k : ℕ} : ∀ {v : SVec},
    (∀ j ∈ v.keys, k < j) → svecLookup k v = (0, 0)
  | .nil, _ => rfl
  | .cons j c b rest, hall => svecLookup_eq_zero_of_lt (hall j (by simp [SVec.keys]))

lemma svecEval_cons_eq_vecAddAt {j : ℕ} {c b : ℤ} {rest : SVec}
    (hsort : SVecSorted (.cons j c b rest)) :
    svecEval (.cons j c b rest) = vecAddAt j c b (svecEval rest) := by
  have hs := List.pairwise_cons.mp hsort
  funext m
  have hstep : svecLookup m (.cons j c b rest) =
      if m = j then ((svecLookup m rest).1 + c, (svecLookup m rest).2 + b) else svecLookup m rest := by
    change (match Nat.beq j m with
      | true => (c, b)
      | false => match Nat.ble (Nat.succ m) j with | true => (0, 0) | false => svecLookup m rest) = _
    by_cases hmj : m = j
    · subst hmj
      have h0 : svecLookup m rest = (0, 0) := svecLookup_eq_zero_of_all_gt hs.1
      simp [Nat.beq_refl, h0]
    · have hne : Nat.beq j m = false := natBeq_eq_false_iff.mpr (Ne.symm hmj)
      by_cases hlt : m < j
      · have hble : Nat.ble (Nat.succ m) j = true := Nat.ble_eq.mpr hlt
        have h0 : svecLookup m rest = (0, 0) :=
          svecLookup_eq_zero_of_all_gt fun x hx => lt_trans hlt (hs.1 x hx)
        simp [hne, hble, hmj, h0]
      · have hble : Nat.ble (Nat.succ m) j = false := natBle_eq_false_iff.mpr (by omega)
        simp [hne, hble, hmj]
  exact hstep

lemma mem_svecAddAt_keys (k : ℕ) (c b : ℤ) : ∀ {v : SVec} {m : ℕ},
    m ∈ (svecAddAt k c b v).keys → m = k ∨ m ∈ v.keys
  | .nil, m, hm => by
    unfold svecAddAt at hm
    cases hc : intIsZero c <;> simp only [hc] at hm
    · simp [SVec.keys] at hm; left; exact hm
    · cases hb : intIsZero b <;> simp only [hb, SVec.keys, List.mem_cons, List.not_mem_nil, or_false] at hm
      left; exact hm
  | .cons j c0 b0 rest, m, hm => by
    unfold svecAddAt at hm
    cases hlt : Nat.ble (Nat.succ k) j <;> simp only [hlt] at hm
    · cases heq : Nat.beq k j <;> simp only [heq] at hm
      · simp only [SVec.keys, List.mem_cons] at hm ⊢
        rcases hm with rfl | hm'
        · right; left; rfl
        · rcases mem_svecAddAt_keys k c b hm' with h | h
          · left; exact h
          · right; right; exact h
      · cases hc1 : intIsZero (Int.add c0 c) <;> simp only [hc1] at hm
        · simp only [SVec.keys, List.mem_cons] at hm ⊢; right; exact hm
        · cases hb1 : intIsZero (Int.add b0 b) <;> simp only [hb1] at hm
          · simp only [SVec.keys, List.mem_cons] at hm ⊢; right; exact hm
          · simp only [SVec.keys, List.mem_cons]; right; right; exact hm
    · cases hc : intIsZero c <;> simp only [hc] at hm
      · simp only [SVec.keys, List.mem_cons] at hm ⊢; exact hm
      · cases hb : intIsZero b <;> simp only [hb] at hm
        · simp only [SVec.keys, List.mem_cons] at hm ⊢; exact hm
        · right; exact hm

lemma svecAddAt_support {its : List ℕ} {k : ℕ} (hk : k ∈ its) (c b : ℤ) {v : SVec}
    (hsup : SVecSupport its v) : SVecSupport its (svecAddAt k c b v) := by
  intro m hm
  rcases mem_svecAddAt_keys k c b hm with rfl | hm'
  · exact hk
  · exact hsup m hm'

lemma svecAddAt_sorted (k : ℕ) (c b : ℤ) : ∀ {v : SVec},
    SVecSorted v → SVecSorted (svecAddAt k c b v)
  | .nil, _ => by
    unfold svecAddAt
    cases intIsZero c
    · simp [SVecSorted, SVec.keys]
    · cases intIsZero b <;> simp [SVecSorted, SVec.keys]
  | .cons j c0 b0 rest, hsort => by
    have hs := List.pairwise_cons.mp hsort
    unfold svecAddAt
    cases hlt : Nat.ble (Nat.succ k) j
    · cases heq : Nat.beq k j
      · have hgt : j < k := by
          have h1 := natBle_eq_false_iff.mp hlt
          have h2 := natBeq_eq_false_iff.mp heq
          omega
        refine List.pairwise_cons.mpr ⟨fun m hm => ?_, svecAddAt_sorted k c b hs.2⟩
        rcases mem_svecAddAt_keys k c b hm with rfl | hm'
        · exact hgt
        · exact hs.1 m hm'
      · dsimp only
        cases h1 : intIsZero (Int.add c0 c)
        · simpa [SVecSorted, SVec.keys] using hsort
        · cases h2 : intIsZero (Int.add b0 b)
          · simpa [SVecSorted, SVec.keys] using hsort
          · exact hs.2
    · have hkj : k < j := by have := Nat.ble_eq.mp hlt; omega
      have hcons : SVecSorted (.cons k c b (.cons j c0 b0 rest)) :=
        List.pairwise_cons.mpr ⟨fun m hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hkj
          · exact lt_trans hkj (hs.1 m hm'), hsort⟩
      cases intIsZero c
      · exact hcons
      · cases intIsZero b
        · exact hcons
        · exact hsort

lemma svecEval_svecAddAt (k : ℕ) (c b : ℤ) : ∀ {v : SVec},
    SVecSorted v → svecEval (svecAddAt k c b v) = vecAddAt k c b (svecEval v)
  | .nil, _ => by
    unfold svecAddAt
    cases hc : intIsZero c
    · exact svecEval_cons_eq_vecAddAt (by simp [SVecSorted, SVec.keys])
    · cases hb : intIsZero b
      · exact svecEval_cons_eq_vecAddAt (by simp [SVecSorted, SVec.keys])
      · have hc0 := (intIsZero_iff c).mp hc
        have hb0 := (intIsZero_iff b).mp hb
        subst hc0; subst hb0
        ext m <;> (unfold svecEval vecAddAt svecLookup; split_ifs <;> simp)
  | .cons j c0 b0 rest, hsort => by
    have hs := List.pairwise_cons.mp hsort
    unfold svecAddAt
    cases hlt : Nat.ble (Nat.succ k) j
    · cases heq : Nat.beq k j
      · have hgt : j < k := by
          have h1 := natBle_eq_false_iff.mp hlt
          have h2 := natBeq_eq_false_iff.mp heq
          omega
        have hsort_new : SVecSorted (.cons j c0 b0 (svecAddAt k c b rest)) := by
          refine List.pairwise_cons.mpr ⟨fun m hm => ?_, svecAddAt_sorted k c b hs.2⟩
          rcases mem_svecAddAt_keys k c b hm with rfl | hm'
          · exact hgt
          · exact hs.1 m hm'
        rw [svecEval_cons_eq_vecAddAt hsort_new, svecEval_cons_eq_vecAddAt hsort,
          svecEval_svecAddAt k c b hs.2]
        ext m <;> (unfold vecAddAt; split_ifs <;> first | rfl | omega)
      · have hkj : k = j := Nat.beq_eq.mp heq
        subst hkj
        rw [svecEval_cons_eq_vecAddAt hsort]
        have hmerge : vecAddAt k c b (vecAddAt k c0 b0 (svecEval rest)) =
            vecAddAt k (Int.add c0 c) (Int.add b0 b) (svecEval rest) := by
          ext m <;> (unfold vecAddAt; split_ifs <;> first | rfl | (simp only [int_add_eq]; ring))
        rw [hmerge]
        dsimp only
        cases hc1 : intIsZero (Int.add c0 c)
        · exact svecEval_cons_eq_vecAddAt (by simpa [SVecSorted, SVec.keys] using hsort)
        · cases hb1 : intIsZero (Int.add b0 b)
          · exact svecEval_cons_eq_vecAddAt (by simpa [SVecSorted, SVec.keys] using hsort)
          · have hc0 := (intIsZero_iff _).mp hc1
            have hb0 := (intIsZero_iff _).mp hb1
            rw [hc0, hb0]
            ext m <;> (unfold vecAddAt; split_ifs <;> simp only [add_zero])
    · have hkj : k < j := by have := Nat.ble_eq.mp hlt; omega
      have hcons : SVecSorted (.cons k c b (.cons j c0 b0 rest)) :=
        List.pairwise_cons.mpr ⟨fun m hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hkj
          · exact lt_trans hkj (hs.1 m hm'), hsort⟩
      cases hc : intIsZero c
      · exact svecEval_cons_eq_vecAddAt hcons
      · cases hb : intIsZero b
        · exact svecEval_cons_eq_vecAddAt hcons
        · have hc0 := (intIsZero_iff c).mp hc
          have hb0 := (intIsZero_iff b).mp hb
          subst hc0; subst hb0
          ext m <;> (unfold vecAddAt; split_ifs <;> simp)

lemma svecFilter_keys (w req : ℕ) : ∀ v : SVec,
    (svecFilter w req v).keys = v.keys.filter (fun j => submask w req j)
  | .nil => rfl
  | .cons j c b rest => by
    cases h : submask w req j <;> simp [svecFilter, SVec.keys, svecFilter_keys w req rest, h]

lemma svecFilter_sorted (w req : ℕ) {v : SVec} (hsort : SVecSorted v) :
    SVecSorted (svecFilter w req v) := by
  unfold SVecSorted; rw [svecFilter_keys]; exact hsort.filter _

lemma svecFilter_support {its : List ℕ} (w req : ℕ) {v : SVec} (hsup : SVecSupport its v) :
    SVecSupport (its.filter fun j => submask w req j) (svecFilter w req v) := by
  intro j hj
  rw [svecFilter_keys, List.mem_filter] at hj
  exact List.mem_filter.mpr ⟨hsup j hj.1, hj.2⟩

lemma svecEval_svecFilter (w req : ℕ) : ∀ {v : SVec},
    SVecSorted v → svecEval (svecFilter w req v) = vecFilter w req (svecEval v)
  | .nil, _ => by ext m <;> simp [svecEval, svecFilter, vecFilter, svecLookup]
  | .cons j c b rest, hsort => by
    have hs := List.pairwise_cons.mp hsort
    have ih := svecEval_svecFilter w req hs.2
    rw [svecEval_cons_eq_vecAddAt hsort]
    unfold svecFilter
    cases hsub : submask w req j
    · dsimp only; rw [ih]
      ext m <;> (unfold vecFilter vecAddAt; split_ifs <;> simp_all)
    · dsimp only
      have hsort' : SVecSorted (.cons j c b (svecFilter w req rest)) := by
        refine List.pairwise_cons.mpr ⟨fun m hm => ?_, svecFilter_sorted w req hs.2⟩
        rw [svecFilter_keys, List.mem_filter] at hm
        exact hs.1 m hm.1
      rw [svecEval_cons_eq_vecAddAt hsort', ih]
      ext m <;> (unfold vecFilter vecAddAt; split_ifs <;> simp_all)

lemma svecGetScore_eq (target : ℕ) : ∀ v : SVec,
    svecGetScore target v = (svecEval v target).2
  | .nil => rfl
  | .cons j c b rest => by
    unfold svecGetScore svecEval svecLookup
    cases Nat.beq j target
    · cases Nat.ble (Nat.succ target) j
      · exact svecGetScore_eq target rest
      · rfl
    · rfl

lemma applyMoves_buildMoves (spec : ScoreSpec) (first : Bool) (j : ℕ) (c b : ℤ)
    (ms : List ℕ) : ∀ {acc : SVec},
      SVecSorted acc →
      SVecSorted (applyMoves c b (buildMoves spec first j ms) acc) ∧
      (∀ its, (∀ i ∈ ms, j + 2 ^ i ∈ its) → SVecSupport its acc →
        SVecSupport its (applyMoves c b (buildMoves spec first j ms) acc)) ∧
      svecEval (applyMoves c b (buildMoves spec first j ms) acc) =
        ms.foldl (fun a i => vecAddAt (j + 2 ^ i) c (b + c * moveWeight spec first j i) a) (svecEval acc) := by
  induction ms with
  | nil =>
    intro acc hs
    exact ⟨hs, fun _ _ hsup => hsup, rfl⟩
  | cons i is ih =>
    intro acc hs
    have happ_eq : applyMoves c b (buildMoves spec first j (i :: is)) acc =
        applyMoves c b (buildMoves spec first j is)
          (svecAddAt (j + 2 ^ i) c (b + c * moveWeight spec first j i) acc) := by
      conv_lhs => unfold buildMoves applyMoves
      dsimp only
      cases hz : intIsZero (moveWeight spec first j i)
      · rfl
      · rw [(intIsZero_iff _).mp hz]; simp
    rw [happ_eq]
    have hstep_s : SVecSorted (svecAddAt (j + 2 ^ i) c (b + c * moveWeight spec first j i) acc) :=
      svecAddAt_sorted _ _ _ hs
    have hr := ih hstep_s
    refine ⟨hr.1, fun its hms hsup =>
        hr.2.1 its (fun x hx => hms x (by simp [hx]))
          (svecAddAt_support (hms i (by simp)) _ _ hsup), ?_⟩
    rw [hr.2.2, svecEval_svecAddAt _ _ _ hs]
    rfl

lemma svecPlaceInit_sound (spec : ScoreSpec)
    (hvalid : ∀ i : ℕ, i < spec.p.length → ∀ k : ℕ, hasBit (getNat spec.p i) k = true → k < i) :
    ∀ (sub : List ℕ) {acc : SVec},
      (∀ j ∈ sub, j ∈ ideals spec.p) →
      SVecSorted acc → SVecSupport (ideals spec.p) acc →
      SVecSorted (svecPlaceInit spec sub acc) ∧
      SVecSupport (ideals spec.p) (svecPlaceInit spec sub acc) ∧
      svecEval (svecPlaceInit spec sub acc) = vecPlace spec true sub (svecEval acc) := by
  intro sub
  induction sub with
  | nil => intro acc _ hs hsup; exact ⟨hs, hsup, rfl⟩
  | cons j rest ih =>
    intro acc hsub hs hsup
    unfold svecPlaceInit vecPlace
    simp only [List.foldl_cons]
    have hj_id : IsMaskIdeal spec.p j :=
      ((ideals_pairwise_and_mem hvalid).2 j).mp (hsub j (by simp))
    have hms_mem : ∀ i ∈ validMoves spec.p j, j + 2 ^ i ∈ ideals spec.p := fun i hi =>
      ((ideals_pairwise_and_mem hvalid).2 _).mpr (isMaskIdeal_add_validMove hj_id hi)
    have hnoop : ∀ (ms : List ℕ) (v : Vec),
        ms.foldl (fun a i => vecAddAt (j + 2 ^ i) 0 (0 + 0 * moveWeight spec true j i) a) v = v := by
      intro ms; induction ms with
      | nil => intro _; rfl
      | cons i is ihi =>
        intro v; rw [List.foldl_cons]
        have h0 : vecAddAt (j + 2 ^ i) 0 (0 + 0 * moveWeight spec true j i) v = v := by
          ext m <;> (unfold vecAddAt; split_ifs <;> simp)
        rw [h0]; exact ihi v
    have hstep := applyMoves_buildMoves spec true j (svecLookup j acc).1 (svecLookup j acc).2
      (validMoves spec.p j) hs
    cases hc : intIsZero (svecLookup j acc).1
    · have hr := ih (fun x hx => hsub x (by simp [hx])) hstep.1
        (hstep.2.1 (ideals spec.p) hms_mem hsup)
      refine ⟨hr.1, hr.2.1, ?_⟩
      rw [hr.2.2, hstep.2.2]; rfl
    · cases hb : intIsZero (svecLookup j acc).2
      · have hr := ih (fun x hx => hsub x (by simp [hx])) hstep.1
          (hstep.2.1 (ideals spec.p) hms_mem hsup)
        refine ⟨hr.1, hr.2.1, ?_⟩
        rw [hr.2.2, hstep.2.2]; rfl
      · have hc0 := (intIsZero_iff _).mp hc
        have hb0 := (intIsZero_iff _).mp hb
        have hr := ih (fun x hx => hsub x (by simp [hx])) hs hsup
        refine ⟨hr.1, hr.2.1, ?_⟩
        rw [hr.2.2]
        congr 1
        unfold vecPlaceOne svecEval
        change svecEval acc = (validMoves spec.p j).foldl
          (fun a i => vecAddAt (j + 2 ^ i) (svecLookup j acc).1
            ((svecLookup j acc).2 + (svecLookup j acc).1 * moveWeight spec true j i) a) (svecEval acc)
        rw [hc0, hb0, hnoop]

lemma filterTrans_buildTrans (spec : ScoreSpec) (w req : ℕ) :
    ∀ its : List ℕ, filterTrans w req (buildTrans spec its) =
      buildTrans spec (its.filter fun j => submask w req j)
  | [] => rfl
  | j :: js => by
    cases h : submask w req j <;> simp [buildTrans, filterTrans, filterTrans_buildTrans spec w req js, h]

/-- Helper: `vecPlaceOne` at `j` only modifies coordinates `> j`, so `vecPlace` over a list `rest`
    whose elements are all `> j` leaves coordinate `j` completely unchanged. -/
lemma vecPlace_eq_of_lt (spec : ScoreSpec) (first : Bool) :
    ∀ (sub : List ℕ) (v : Vec) {k : ℕ}, (∀ j ∈ sub, k < j) →
      vecPlace spec first sub v k = v k
  | [], _, _, _ => rfl
  | j :: rest, v, k, hlt => by
    change vecPlace spec first rest (vecPlaceOne spec first j v) k = v k
    have hk_j : k < j := hlt j (by simp)
    rw [vecPlace_eq_of_lt spec first rest _ (fun x hx => hlt x (by simp [hx]))]
    unfold vecPlaceOne
    have hfold : ∀ (ms : List ℕ) (acc : Vec),
        (ms.foldl (fun a i => vecAddAt (j + 2 ^ i) (v j).1 ((v j).2 + (v j).1 * moveWeight spec first j i) a) acc) k = acc k := by
      intro ms; induction ms with
      | nil => intro _; rfl
      | cons i is ihi =>
        intro acc; simp only [List.foldl_cons, ihi]
        unfold vecAddAt
        have hne : k ≠ j + 2 ^ i := by have := Nat.two_pow_pos i; omega
        simp [hne]
    exact hfold _ v

/-- Helper: `vecPlace` over a list `sub` leaves any coordinate untouched if we add an entry at `j`
    where `j` is strictly less than every element in `sub` (because `vecPlace` only reads keys in `sub`). -/
lemma vecPlace_vecAddAt_lt (spec : ScoreSpec) (first : Bool) :
    ∀ (sub : List ℕ) (v : Vec) {j : ℕ} (c b : ℤ), (∀ x ∈ sub, j < x) →
      vecPlace spec first sub (vecAddAt j c b v) = vecAddAt j c b (vecPlace spec first sub v)
  | [], _, _, _, _, _ => rfl
  | x :: rest, v, j, c, b, hlt => by
    unfold vecPlace
    simp only [List.foldl_cons]
    have hjx : j < x := hlt x (by simp)
    have hstep : vecPlaceOne spec first x (vecAddAt j c b v) =
        vecAddAt j c b (vecPlaceOne spec first x v) := by
      unfold vecPlaceOne
      have hvx : vecAddAt j c b v x = v x := by
        unfold vecAddAt; have : x ≠ j := by omega
        simp [this]
      rw [hvx]
      have hfold : ∀ (ms : List ℕ) (acc : Vec),
          ms.foldl (fun a i => vecAddAt (x + 2 ^ i) (v x).1 ((v x).2 + (v x).1 * moveWeight spec first x i) a)
            (vecAddAt j c b acc) =
          vecAddAt j c b (ms.foldl (fun a i => vecAddAt (x + 2 ^ i) (v x).1 ((v x).2 + (v x).1 * moveWeight spec first x i) a) acc) := by
        intro ms; induction ms with
        | nil => intro _; rfl
        | cons i is ihi =>
          intro acc; simp only [List.foldl_cons]
          have hcomm : vecAddAt (x + 2 ^ i) (v x).1 ((v x).2 + (v x).1 * moveWeight spec first x i) (vecAddAt j c b acc) =
              vecAddAt j c b (vecAddAt (x + 2 ^ i) (v x).1 ((v x).2 + (v x).1 * moveWeight spec first x i) acc) := by
            have hne : j ≠ x + 2 ^ i := by have := Nat.two_pow_pos i; omega
            ext m <;> (unfold vecAddAt; split_ifs <;> first | rfl | omega)
          rw [hcomm, ihi]
      exact hfold _ v
    change vecPlace spec first rest (vecPlaceOne spec first x (vecAddAt j c b v)) =
      vecAddAt j c b (vecPlace spec first rest (vecPlaceOne spec first x v))
    rw [hstep, vecPlace_vecAddAt_lt spec first rest _ c b (fun y hy => hlt y (by simp [hy]))]

/-- **Core lockstep soundness theorem**: for any strictly increasing, move-closed ideal list `sub`,
    `svecAdvanceNLockstep (buildTrans spec sub) orig cur` is sorted, supported in `sub`, and equals
    `vecPlace spec false sub (vecShift spec orig + cur) - orig`! -/
theorem svecAdvanceNLockstep_sound (spec : ScoreSpec) :
    ∀ (sub : List ℕ) {orig cur : SVec},
      sub.Pairwise (· < ·) →
      (∀ j ∈ sub, ∀ i ∈ validMoves spec.p j, j + 2 ^ i ∈ sub) →
      SVecSorted orig → SVecSupport sub orig →
      SVecSorted cur → SVecSupport sub cur →
      SVecSorted (svecAdvanceNLockstep (buildTrans spec sub) orig cur) ∧
      SVecSupport sub (svecAdvanceNLockstep (buildTrans spec sub) orig cur) ∧
      svecEval (svecAdvanceNLockstep (buildTrans spec sub) orig cur) =
        vecSub (vecPlace spec false sub (vecAdd (vecShift spec (svecEval orig)) (svecEval cur)))
          (svecEval orig) := by
  intro sub
  induction sub with
  | nil =>
    intro orig cur _ _ _ ho_sup _ hc_sup
    have ho : orig = .nil := by
      cases orig with
      | nil => rfl
      | cons j _ _ _ => exact False.elim (by simpa using ho_sup j (by simp [SVec.keys]))
    have hc : cur = .nil := by
      cases cur with
      | nil => rfl
      | cons j _ _ _ => exact False.elim (by simpa using hc_sup j (by simp [SVec.keys]))
    subst ho; subst hc
    exact ⟨by simp [svecAdvanceNLockstep, buildTrans, SVecSorted, SVec.keys],
           fun _ h => by simp [svecAdvanceNLockstep, buildTrans, SVec.keys] at h,
           by ext m <;> simp [svecAdvanceNLockstep, buildTrans, svecEval, svecLookup, vecSub, vecPlace, vecAdd, vecShift]⟩
  | cons j rest ih =>
    intro orig cur hpw hclosed ho_s ho_sup hc_s hc_sup
    have hps := List.pairwise_cons.mp hpw
    -- Peel head `j` from `orig` and `cur`:
    have hpeel : ∀ (v : SVec), SVecSorted v → SVecSupport (j :: rest) v →
        let r := match v with
          | .cons jo c b tl => match Nat.beq jo j with | true => (c, b, tl) | false => (0, 0, v)
          | .nil => (0, 0, .nil)
        SVecSorted r.2.2 ∧ SVecSupport rest r.2.2 ∧
        svecEval v = vecAddAt j r.1 r.2.1 (svecEval r.2.2) ∧
        svecEval r.2.2 j = (0, 0) := by
      intro v hvs hvsup
      cases v with
      | nil =>
        refine ⟨by simp [SVecSorted, SVec.keys], fun _ h => by simp [SVec.keys] at h, ?_, rfl⟩
        ext m <;> (unfold svecEval vecAddAt svecLookup; split_ifs <;> simp)
      | cons jv c b tl =>
        have hvs' := List.pairwise_cons.mp hvs
        cases heq : Nat.beq jv j
        · dsimp only; rw [heq]; dsimp only
          have hne : jv ≠ j := natBeq_eq_false_iff.mp heq
          have hvsup' : SVecSupport rest (.cons jv c b tl) := by
            intro m hm
            rcases List.mem_cons.mp (hvsup m hm) with hmj | hm'
            · subst hmj
              rcases List.mem_cons.mp hm with h1 | htl
              · exact (hne h1.symm).elim
              · have hlt_jv : jv < m := hvs'.1 m htl
                have hjv_mem := hvsup jv (by simp [SVec.keys])
                rcases List.mem_cons.mp hjv_mem with h2 | hjv'
                · exact (hne h2).elim
                · exact absurd (hps.1 jv hjv') (by omega)
            · exact hm'
          have h0 : svecLookup j (.cons jv c b tl) = (0, 0) :=
            svecLookup_eq_zero_of_all_gt fun m hm => hps.1 m (hvsup' m hm)
          refine ⟨hvs, hvsup', ?_, h0⟩
          ext m <;> (unfold vecAddAt; split_ifs <;> simp)
        · dsimp only; rw [heq]; dsimp only
          have hjj : jv = j := Nat.beq_eq.mp heq
          subst hjj
          have htl_sup : SVecSupport rest tl := by
            intro m hm
            rcases List.mem_cons.mp (hvsup m (by simp [SVec.keys, hm])) with hmj | hm'
            · subst hmj; exact absurd (hvs'.1 m hm) (lt_irrefl _)
            · exact hm'
          have h0 : svecLookup jv tl = (0, 0) := svecLookup_eq_zero_of_all_gt hvs'.1
          exact ⟨hvs'.2, htl_sup, svecEval_cons_eq_vecAddAt hvs, h0⟩
    have hpo := hpeel orig ho_s ho_sup
    have hpc := hpeel cur hc_s hc_sup
    -- Define the peeled pieces:
    set ro := match orig with
      | .cons jo c b r => match Nat.beq jo j with | true => (c, b, r) | false => (0, 0, orig)
      | .nil => (0, 0, .nil)
    set rc := match cur with
      | .cons jc c b r => match Nat.beq jc j with | true => (c, b, r) | false => (0, 0, cur)
      | .nil => (0, 0, .nil)
    have hshiftB : (match intIsZero ro.1 with
        | true => (0 : ℤ)
        | false => match intIsZero (remainingRank spec j) with
          | true => 0 | false => Int.mul ro.1 (remainingRank spec j)) =
        ro.1 * remainingRank spec j := by
      cases h1 : intIsZero ro.1
      · cases h2 : intIsZero (remainingRank spec j)
        · rfl
        · rw [(intIsZero_iff _).mp h2]; simp
      · rw [(intIsZero_iff _).mp h1]; simp
    set inC : ℤ := Int.add ro.1 rc.1
    set outB : ℤ := Int.add (ro.1 * remainingRank spec j) rc.2.1
    set inB : ℤ := Int.add ro.2.1 outB
    -- Moves out of `j` all land in `rest` (since `j + 2^i > j`):
    have hmoves_rest : ∀ i ∈ validMoves spec.p j, j + 2 ^ i ∈ rest := by
      intro i hi
      have hmem := hclosed j (by simp) i hi
      rcases List.mem_cons.mp hmem with heq | hmem'
      · have := Nat.two_pow_pos i; omega
      · exact hmem'
    have hclosed_rest : ∀ x ∈ rest, ∀ i ∈ validMoves spec.p x, x + 2 ^ i ∈ rest := by
      intro x hx i hi
      have hmem := hclosed x (by simp [hx]) i hi
      rcases List.mem_cons.mp hmem with heq | hmem'
      · have := hps.1 x hx; have := Nat.two_pow_pos i; omega
      · exact hmem'
    -- `cur''` properties:
    have hmoves_app := applyMoves_buildMoves spec false j inC inB (validMoves spec.p j) hpc.1
    set cur'' := match intIsZero inC with
      | true => match intIsZero inB with
        | true => rc.2.2
        | false => applyMoves inC inB (buildMoves spec false j (validMoves spec.p j)) rc.2.2
      | false => applyMoves inC inB (buildMoves spec false j (validMoves spec.p j)) rc.2.2
    have hcur''_props : SVecSorted cur'' ∧ SVecSupport rest cur'' ∧
        svecEval cur'' = (validMoves spec.p j).foldl
          (fun a i => vecAddAt (j + 2 ^ i) inC (inB + inC * moveWeight spec false j i) a)
          (svecEval rc.2.2) := by
      have hnoop : ∀ (ms : List ℕ) (v : Vec),
          ms.foldl (fun a i => vecAddAt (j + 2 ^ i) 0 (0 + 0 * moveWeight spec false j i) a) v = v := by
        intro ms; induction ms with
        | nil => intro _; rfl
        | cons i is ihi =>
          intro v; rw [List.foldl_cons]
          have h0 : vecAddAt (j + 2 ^ i) 0 (0 + 0 * moveWeight spec false j i) v = v := by
            ext m <;> (unfold vecAddAt; split_ifs <;> simp)
          rw [h0]; exact ihi v
      dsimp only [cur'']
      cases hc1 : intIsZero inC
      · exact ⟨hmoves_app.1, hmoves_app.2.1 rest hmoves_rest hpc.2.1, hmoves_app.2.2⟩
      · cases hb1 : intIsZero inB
        · exact ⟨hmoves_app.1, hmoves_app.2.1 rest hmoves_rest hpc.2.1, hmoves_app.2.2⟩
        · have hc0 := (intIsZero_iff _).mp hc1
          have hb0 := (intIsZero_iff _).mp hb1
          refine ⟨hpc.1, hpc.2.1, ?_⟩
          rw [hc0, hb0, hnoop]
    -- Apply induction hypothesis to `rest`, `ro.2.2`, `cur''`:
    have htail := ih hps.2 hclosed_rest hpo.1 hpo.2.1 hcur''_props.1 hcur''_props.2.1
    set tail := svecAdvanceNLockstep (buildTrans spec rest) ro.2.2 cur''
    -- Relate `vecPlace (j :: rest) (vecShift orig + cur)` to `vecPlace rest (vecShift ro.2.2 + cur'')`:
    have hV_eq : vecAdd (vecShift spec (svecEval orig)) (svecEval cur) =
        vecAddAt j inC inB (vecAdd (vecShift spec (svecEval ro.2.2)) (svecEval rc.2.2)) := by
      rw [hpo.2.2.1, hpc.2.2.1]
      funext m
      apply Prod.ext
      · unfold vecAdd vecShift vecAddAt
        by_cases hm : m = j
        · simp only [hm, ↓reduceIte, inC, int_add_eq]; ring
        · simp only [hm, ↓reduceIte]
      · unfold vecAdd vecShift vecAddAt
        by_cases hm : m = j
        · simp only [hm, ↓reduceIte, inB, outB, int_add_eq]; ring
        · simp only [hm, ↓reduceIte]
    have hV_j : (vecAdd (vecShift spec (svecEval orig)) (svecEval cur)) j = (inC, inB) := by
      rw [hV_eq]; unfold vecAddAt vecAdd vecShift
      rw [hpo.2.2.2, hpc.2.2.2]; simp
    have hplace_one : vecPlaceOne spec false j (vecAdd (vecShift spec (svecEval orig)) (svecEval cur)) =
        vecAddAt j inC inB (vecAdd (vecShift spec (svecEval ro.2.2)) (svecEval cur'')) := by
      unfold vecPlaceOne
      rw [hV_j, hV_eq, hcur''_props.2.2]
      have hfold : ∀ (ms : List ℕ) (v1 v2 : Vec),
          ms.foldl (fun a i => vecAddAt (j + 2 ^ i) inC (inB + inC * moveWeight spec false j i) a)
            (vecAddAt j inC inB (vecAdd v1 v2)) =
          vecAddAt j inC inB (vecAdd v1
            (ms.foldl (fun a i => vecAddAt (j + 2 ^ i) inC (inB + inC * moveWeight spec false j i) a) v2)) := by
        intro ms; induction ms with
        | nil => intro _ _; rfl
        | cons i is ihi =>
          intro v1 v2; simp only [List.foldl_cons]
          have hstep : vecAddAt (j + 2 ^ i) inC (inB + inC * moveWeight spec false j i)
              (vecAddAt j inC inB (vecAdd v1 v2)) =
              vecAddAt j inC inB (vecAdd v1 (vecAddAt (j + 2 ^ i) inC (inB + inC * moveWeight spec false j i) v2)) := by
            have hne : j ≠ j + 2 ^ i := by have := Nat.two_pow_pos i; omega
            funext m; apply Prod.ext
            · unfold vecAddAt vecAdd
              by_cases h1 : m = j + 2 ^ i <;> by_cases h2 : m = j <;> simp [h1, h2] <;> omega
            · unfold vecAddAt vecAdd
              by_cases h1 : m = j + 2 ^ i <;> by_cases h2 : m = j <;> simp [h1, h2] <;> omega
          rw [hstep, ihi]
      exact hfold _ _ _
    have hfinal_vec : vecSub (vecPlace spec false (j :: rest) (vecAdd (vecShift spec (svecEval orig)) (svecEval cur)))
        (svecEval orig) = vecAddAt j rc.1 outB (svecEval tail) := by
      change vecSub (vecPlace spec false rest (vecPlaceOne spec false j (vecAdd (vecShift spec (svecEval orig)) (svecEval cur))))
        (svecEval orig) = _
      rw [hplace_one, vecPlace_vecAddAt_lt spec false rest _ inC inB hps.1, htail.2.2, hpo.2.2.1]
      funext m
      apply Prod.ext
      · unfold vecSub vecAddAt
        by_cases hm : m = j
        · simp only [hm, ↓reduceIte, inC, int_add_eq]; ring
        · simp only [hm, ↓reduceIte]
      · unfold vecSub vecAddAt
        by_cases hm : m = j
        · simp only [hm, ↓reduceIte, inB, outB, int_add_eq]; ring
        · simp only [hm, ↓reduceIte]
    -- Now unfold `svecAdvanceNLockstep` at `.cons j ...`:
    have hgoal_eq : svecAdvanceNLockstep (buildTrans spec (j :: rest)) orig cur =
        match intIsZero rc.1 with
        | true => match intIsZero outB with | true => tail | false => .cons j rc.1 outB tail
        | false => .cons j rc.1 outB tail := by
      have hs : ∀ (sh : ℤ), sh = ro.1 * remainingRank spec j →
          (match intIsZero rc.1 with
          | true => match intIsZero (Int.add sh rc.2.1) with
            | true => svecAdvanceNLockstep (buildTrans spec rest) ro.2.2
                (match intIsZero (Int.add ro.1 rc.1) with
                | true => match intIsZero (Int.add ro.2.1 (Int.add sh rc.2.1)) with
                  | true => rc.2.2
                  | false => applyMoves (Int.add ro.1 rc.1) (Int.add ro.2.1 (Int.add sh rc.2.1))
                      (buildMoves spec false j (validMoves spec.p j)) rc.2.2
                | false => applyMoves (Int.add ro.1 rc.1) (Int.add ro.2.1 (Int.add sh rc.2.1))
                    (buildMoves spec false j (validMoves spec.p j)) rc.2.2)
            | false => .cons j rc.1 (Int.add sh rc.2.1)
                (svecAdvanceNLockstep (buildTrans spec rest) ro.2.2
                  (match intIsZero (Int.add ro.1 rc.1) with
                  | true => match intIsZero (Int.add ro.2.1 (Int.add sh rc.2.1)) with
                    | true => rc.2.2
                    | false => applyMoves (Int.add ro.1 rc.1) (Int.add ro.2.1 (Int.add sh rc.2.1))
                        (buildMoves spec false j (validMoves spec.p j)) rc.2.2
                  | false => applyMoves (Int.add ro.1 rc.1) (Int.add ro.2.1 (Int.add sh rc.2.1))
                      (buildMoves spec false j (validMoves spec.p j)) rc.2.2))
          | false => .cons j rc.1 (Int.add sh rc.2.1)
              (svecAdvanceNLockstep (buildTrans spec rest) ro.2.2
                (match intIsZero (Int.add ro.1 rc.1) with
                | true => match intIsZero (Int.add ro.2.1 (Int.add sh rc.2.1)) with
                  | true => rc.2.2
                  | false => applyMoves (Int.add ro.1 rc.1) (Int.add ro.2.1 (Int.add sh rc.2.1))
                      (buildMoves spec false j (validMoves spec.p j)) rc.2.2
                | false => applyMoves (Int.add ro.1 rc.1) (Int.add ro.2.1 (Int.add sh rc.2.1))
                    (buildMoves spec false j (validMoves spec.p j)) rc.2.2))) =
          match intIsZero rc.1 with
          | true => match intIsZero outB with | true => tail | false => .cons j rc.1 outB tail
          | false => .cons j rc.1 outB tail := by
        intro sh hsh; subst hsh; rfl
      exact hs _ hshiftB
    rw [hgoal_eq, hfinal_vec]
    have hcons_sort : SVecSorted (.cons j rc.1 outB tail) :=
      List.pairwise_cons.mpr ⟨fun m hm => hps.1 m (htail.2.1 m hm), htail.1⟩
    have hcons_sup : SVecSupport (j :: rest) (.cons j rc.1 outB tail) := by
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp
      · exact List.mem_cons_of_mem j (htail.2.1 m hm')
    cases hc0 : intIsZero rc.1
    · exact ⟨hcons_sort, hcons_sup, svecEval_cons_eq_vecAddAt hcons_sort⟩
    · cases hb0 : intIsZero outB
      · exact ⟨hcons_sort, hcons_sup, svecEval_cons_eq_vecAddAt hcons_sort⟩
      · refine ⟨htail.1, fun m hm => List.mem_cons_of_mem j (htail.2.1 m hm), ?_⟩
        rw [(intIsZero_iff _).mp hc0, (intIsZero_iff _).mp hb0]
        ext m <;> (unfold vecAddAt; split_ifs <;> simp)

/-- Filtering `ideals p` by `submask p.length req` does not change `vecPlace` on vectors supported
    on `submask p.length req`. -/
lemma vecPlace_filter_eq (spec : ScoreSpec) (first : Bool) (req : ℕ) :
    ∀ (its : List ℕ) (v : Vec),
      (∀ k, v k ≠ (0, 0) → submask spec.p.length req k = true) →
      vecPlace spec first (its.filter fun j => submask spec.p.length req j) v =
        vecPlace spec first its v := by
  intro its
  induction its with
  | nil => intro _ _; rfl
  | cons j rest ih =>
    intro v hsup
    have hpres : ∀ (w : Vec), (∀ k, w k ≠ (0, 0) → submask spec.p.length req k = true) →
        submask spec.p.length req j = true →
        ∀ k, vecPlaceOne spec first j w k ≠ (0, 0) → submask spec.p.length req k = true := by
      intro w hw hsubj k hk
      unfold vecPlaceOne at hk
      have hfold : ∀ (ms : List ℕ) (acc : Vec),
          (∀ i ∈ ms, hasBit j i = false) →
          (∀ m, acc m ≠ (0, 0) → submask spec.p.length req m = true) →
          ∀ m, (ms.foldl (fun a i => vecAddAt (j + 2 ^ i) (w j).1 ((w j).2 + (w j).1 * moveWeight spec first j i) a) acc) m ≠ (0, 0) →
            submask spec.p.length req m = true := by
        intro ms; induction ms with
        | nil => intro acc _ ha; exact ha
        | cons i is ihi =>
          intro acc hms ha m hm
          simp only [List.foldl_cons] at hm
          refine ihi _ (fun x hx => hms x (by simp [hx])) (fun m' hm' => ?_) m hm
          unfold vecAddAt at hm'
          by_cases hmeq : m' = j + 2 ^ i
          · subst hmeq
            have hnot : hasBit j i = false := hms i (by simp)
            refine submask_trans hsubj ?_
            rw [submask_iff]; intro r _ hr; rw [hasBit_add_two_pow hnot, hr]; rfl
          · simp only [hmeq, ↓reduceIte] at hm'; exact ha m' hm'
      refine hfold (validMoves spec.p j) w (fun i hi => ?_) hw k hk
      unfold validMoves at hi
      simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hi
      exact hi.2.1
    cases hsub : submask spec.p.length req j
    · have hvj : v j = (0, 0) := by
        by_contra hne; have := hsup j hne; rw [hsub] at this; simp at this
      have hnoop : vecPlaceOne spec first j v = v := by
        unfold vecPlaceOne
        rw [hvj]
        have hf : ∀ (ms : List ℕ) (acc : Vec),
            ms.foldl (fun a i => vecAddAt (j + 2 ^ i) 0 (0 + 0 * moveWeight spec first j i) a) acc = acc := by
          intro ms; induction ms with
          | nil => intro _; rfl
          | cons i is ihi =>
            intro acc; rw [List.foldl_cons]
            have h0 : vecAddAt (j + 2 ^ i) 0 (0 + 0 * moveWeight spec first j i) acc = acc := by
              ext m <;> (unfold vecAddAt; split_ifs <;> simp)
            rw [h0]; exact ihi acc
        exact hf _ v
      simp only [List.filter_cons, hsub, Bool.false_eq_true, ↓reduceIte]
      change vecPlace spec first (rest.filter fun j => submask spec.p.length req j) v =
        vecPlace spec first rest (vecPlaceOne spec first j v)
      rw [hnoop]
      exact ih v hsup
    · simp only [List.filter_cons, hsub, ↓reduceIte]
      change vecPlace spec first (rest.filter fun j => submask spec.p.length req j) (vecPlaceOne spec first j v) =
        vecPlace spec first rest (vecPlaceOne spec first j v)
      exact ih (vecPlaceOne spec first j v) (hpres v hsup hsub)

lemma svecAdvanceNLockstep_filter_eq (spec : ScoreSpec)
    (hvalid : ∀ i : ℕ, i < spec.p.length → ∀ k : ℕ, hasBit (getNat spec.p i) k = true → k < i)
    (req : ℕ) {v : SVec}
    (hs : SVecSorted v)
    (hsup : SVecSupport ((ideals spec.p).filter fun j => submask spec.p.length req j) v) :
    let sub := (ideals spec.p).filter fun j => submask spec.p.length req j
    SVecSorted (svecAdvanceNLockstep (buildTrans spec sub) v .nil) ∧
    SVecSupport sub (svecAdvanceNLockstep (buildTrans spec sub) v .nil) ∧
    svecEval (svecAdvanceNLockstep (buildTrans spec sub) v .nil) =
      NOp spec (ideals spec.p) (svecEval v) := by
  let sub := (ideals spec.p).filter fun j => submask spec.p.length req j
  have hpw := ((ideals_pairwise_and_mem hvalid).1).filter (fun j => submask spec.p.length req j)
  have hclosed : ∀ j ∈ sub, ∀ i ∈ validMoves spec.p j, j + 2 ^ i ∈ sub := by
    intro j hj i hi
    rw [List.mem_filter] at hj ⊢
    have hj_id := ((ideals_pairwise_and_mem hvalid).2 j).mp hj.1
    have hnot : hasBit j i = false := by
      unfold validMoves at hi
      simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hi
      exact hi.2.1
    refine ⟨((ideals_pairwise_and_mem hvalid).2 _).mpr (isMaskIdeal_add_validMove hj_id hi),
      submask_trans hj.2 ?_⟩
    rw [submask_iff]; intro r _ hr; rw [hasBit_add_two_pow hnot, hr]; rfl
  have hres := svecAdvanceNLockstep_sound spec sub (cur := .nil) hpw hclosed hs hsup
    (by simp [SVecSorted, SVec.keys]) (fun _ h => by simp [SVec.keys] at h)
  refine ⟨hres.1, hres.2.1, ?_⟩
  rw [hres.2.2]
  have hadd0 : vecAdd (vecShift spec (svecEval v)) (svecEval .nil) = vecShift spec (svecEval v) := by
    ext m <;> simp [vecAdd, svecEval, svecLookup]
  rw [hadd0]
  have hsh_sup : ∀ k, vecShift spec (svecEval v) k ≠ (0, 0) → submask spec.p.length req k = true := by
    intro k hk
    have hvk : svecEval v k ≠ (0, 0) := by
      intro h0; apply hk; unfold vecShift; rw [h0]; simp
    have hmem : k ∈ v.keys := by
      by_contra hnot
      have h0 : ∀ w : SVec, k ∉ w.keys → svecLookup k w = (0, 0) := by
        intro w; induction w with
        | nil => intro _; rfl
        | cons j c b tl ihw =>
          intro hnw
          simp only [SVec.keys, List.mem_cons, not_or] at hnw
          unfold svecLookup
          have hne : Nat.beq j k = false := natBeq_eq_false_iff.mpr (Ne.symm hnw.1)
          simp only [hne]
          cases Nat.ble (Nat.succ k) j
          · exact ihw hnw.2
          · rfl
      exact hvk (h0 v hnot)
    exact (List.mem_filter.mp (hsup k hmem)).2
  rw [vecPlace_filter_eq spec false req (ideals spec.p) _ hsh_sup]
  rfl

/-! ## 3. Linearity of `KOp`, `NOp`, Finite-Nilpotency Binomial Identity, and Closed-Form Final Step -/

lemma vecAdd_zero_left (v : Vec) : vecAdd vecZero v = v := by ext j <;> simp [vecAdd, vecZero]
lemma vecAdd_zero_right (v : Vec) : vecAdd v vecZero = v := by ext j <;> simp [vecAdd, vecZero]
lemma vecSmul_zero (v : Vec) : vecSmul 0 v = vecZero := by ext j <;> simp [vecSmul, vecZero]
lemma vecSmul_vecZero (c : ℤ) : vecSmul c vecZero = vecZero := by ext j <;> simp [vecSmul, vecZero]
lemma vecSmul_one (v : Vec) : vecSmul 1 v = v := by ext j <;> simp [vecSmul]
lemma vecSmul_add (c : ℤ) (u v : Vec) : vecSmul c (vecAdd u v) = vecAdd (vecSmul c u) (vecSmul c v) := by
  ext j <;> simp [vecSmul, vecAdd, mul_add]
lemma vecAdd_smul (a b : ℤ) (v : Vec) : vecSmul (a + b) v = vecAdd (vecSmul a v) (vecSmul b v) := by
  ext j <;> simp [vecSmul, vecAdd, add_mul]

/-- A `Vec → Vec` operator is `ℤ`-linear. -/
def VecLinear (T : Vec → Vec) : Prop :=
  (∀ u v, T (vecAdd u v) = vecAdd (T u) (T v)) ∧
  (∀ c v, T (vecSmul c v) = vecSmul c (T v))

lemma VecLinear.map_zero {T : Vec → Vec} (hT : VecLinear T) : T vecZero = vecZero := by
  have := hT.2 0 vecZero; simpa [vecSmul_zero] using this

lemma VecLinear.comp {S T : Vec → Vec} (hS : VecLinear S) (hT : VecLinear T) :
    VecLinear (fun v => S (T v)) :=
  ⟨fun u v => by dsimp only; rw [hT.1, hS.1], fun c v => by dsimp only; rw [hT.2, hS.2]⟩

lemma VecLinear.iterate {T : Vec → Vec} (hT : VecLinear T) : ∀ n : ℕ, VecLinear (T^[n])
  | 0 => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | n + 1 => by
    have ih := hT.iterate n
    refine ⟨fun u v => ?_, fun c v => ?_⟩
    · simp only [Function.iterate_succ_apply']; rw [ih.1, hT.1]
    · simp only [Function.iterate_succ_apply']; rw [ih.2, hT.2]

lemma vecFilter_linear (w req : ℕ) : VecLinear (vecFilter w req) := by
  refine ⟨fun u v => ?_, fun c v => ?_⟩
  · funext j; apply Prod.ext <;> (unfold vecFilter vecAdd; by_cases h : submask w req j = true <;> simp [h])
  · funext j; apply Prod.ext <;> (unfold vecFilter vecSmul; by_cases h : submask w req j = true <;> simp [h])

lemma vecShift_linear (spec : ScoreSpec) : VecLinear (vecShift spec) := by
  refine ⟨fun u v => ?_, fun c v => ?_⟩
  · funext j; apply Prod.ext
    · rfl
    · dsimp [vecShift, vecAdd]; ring
  · funext j; apply Prod.ext
    · rfl
    · dsimp [vecShift, vecSmul]; ring

lemma vecPlaceOne_linear (spec : ScoreSpec) (first : Bool) (j : ℕ) :
    VecLinear (vecPlaceOne spec first j) := by
  have hfold : ∀ (ms : List ℕ) (w : ℤ → ℕ → ℤ)
      (hw_add : ∀ a b i, w (a + b) i = w a i + w b i)
      (hw_smul : ∀ c a i, w (c * a) i = c * w a i),
      (∀ u v : Vec, ∀ cu cv bu bv : ℤ,
        ms.foldl (fun acc i => vecAddAt (j + 2 ^ i) (cu + cv) ((bu + bv) + w (cu + cv) i) acc)
          (vecAdd u v) =
        vecAdd
          (ms.foldl (fun acc i => vecAddAt (j + 2 ^ i) cu (bu + w cu i) acc) u)
          (ms.foldl (fun acc i => vecAddAt (j + 2 ^ i) cv (bv + w cv i) acc) v)) ∧
      (∀ (c : ℤ) (v : Vec) (cv bv : ℤ),
        ms.foldl (fun acc i => vecAddAt (j + 2 ^ i) (c * cv) (c * bv + w (c * cv) i) acc)
          (vecSmul c v) =
        vecSmul c (ms.foldl (fun acc i => vecAddAt (j + 2 ^ i) cv (bv + w cv i) acc) v)) := by
    intro ms w hw_add hw_smul
    induction ms with
    | nil => exact ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    | cons i is ih =>
      constructor
      · intro u v cu cv bu bv
        simp only [List.foldl_cons]
        have hstep : vecAddAt (j + 2 ^ i) (cu + cv) ((bu + bv) + w (cu + cv) i) (vecAdd u v) =
            vecAdd (vecAddAt (j + 2 ^ i) cu (bu + w cu i) u)
              (vecAddAt (j + 2 ^ i) cv (bv + w cv i) v) := by
          funext m; apply Prod.ext
          · unfold vecAddAt vecAdd; by_cases hm : m = j + 2 ^ i
            · simp only [hm, ↓reduceIte]; ring
            · simp only [hm, ↓reduceIte]
          · unfold vecAddAt vecAdd; by_cases hm : m = j + 2 ^ i
            · simp only [hm, ↓reduceIte, hw_add]; ring
            · simp only [hm, ↓reduceIte]
        rw [hstep]; exact ih.1 _ _ cu cv bu bv
      · intro c v cv bv
        simp only [List.foldl_cons]
        have hstep : vecAddAt (j + 2 ^ i) (c * cv) (c * bv + w (c * cv) i) (vecSmul c v) =
            vecSmul c (vecAddAt (j + 2 ^ i) cv (bv + w cv i) v) := by
          funext m; apply Prod.ext
          · unfold vecAddAt vecSmul; by_cases hm : m = j + 2 ^ i
            · simp only [hm, ↓reduceIte]; ring
            · simp only [hm, ↓reduceIte]
          · unfold vecAddAt vecSmul; by_cases hm : m = j + 2 ^ i
            · simp only [hm, ↓reduceIte, hw_smul]; ring
            · simp only [hm, ↓reduceIte]
        rw [hstep]; exact ih.2 c _ cv bv
  have hspec := hfold (validMoves spec.p j) (fun a i => a * moveWeight spec first j i)
    (fun a b i => add_mul a b _) (fun c a i => mul_assoc c a _)
  refine ⟨fun u v => hspec.1 u v (u j).1 (v j).1 (u j).2 (v j).2,
    fun c v => hspec.2 c v (v j).1 (v j).2⟩

lemma vecPlace_linear (spec : ScoreSpec) (first : Bool) :
    ∀ its : List ℕ, VecLinear (vecPlace spec first its)
  | [] => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | j :: its => (vecPlace_linear spec first its).comp (vecPlaceOne_linear spec first j)

lemma KOp_linear (spec : ScoreSpec) (its : List ℕ) : VecLinear (KOp spec its) :=
  (vecPlace_linear spec false its).comp (vecShift_linear spec)

lemma NOp_linear (spec : ScoreSpec) (its : List ℕ) : VecLinear (NOp spec its) := by
  have hK := KOp_linear spec its
  refine ⟨fun u v => ?_, fun c v => ?_⟩
  · ext j <;> simp only [NOp, vecSub, hK.1, vecAdd] <;> ring
  · ext j <;> simp only [NOp, vecSub, hK.2, vecSmul] <;> ring

lemma KOp_eq_add_NOp (spec : ScoreSpec) (its : List ℕ) (v : Vec) :
    KOp spec its v = vecAdd v (NOp spec its v) := by
  ext j <;> simp [NOp, vecAdd, vecSub]

/-- Weighted binomial sum of a list of vectors: `∑_{i < vs.length} C(z, k + i) • vs[i]`. -/
def vecBinomSum : ℕ → List Vec → ℕ → Vec
  | _, [], _ => vecZero
  | k, v :: vs, z => vecAdd (vecSmul (Nat.choose z k : ℤ) v) (vecBinomSum (k + 1) vs z)

lemma vecBinomSum_pascal (spec : ScoreSpec) (its : List ℕ) :
    ∀ (k : ℕ) (v : Vec) (n : ℕ) (z : ℕ),
      (NOp spec its)^[n] v = vecZero →
      vecBinomSum k ((List.range n).map fun i => (NOp spec its)^[i] v) (z + 1) =
        vecAdd
          (if k = 0 then vecZero else vecSmul (Nat.choose z (k - 1) : ℤ) v)
          (KOp spec its (vecBinomSum k ((List.range n).map fun i => (NOp spec its)^[i] v) z)) := by
  intro k v n
  induction n generalizing k v with
  | zero =>
    intro z hnilp
    simp only [List.range_zero, List.map_nil, vecBinomSum]
    rw [(KOp_linear spec its).map_zero, vecAdd_zero_right]
    split_ifs with hk
    · rfl
    · have hv0 : v = vecZero := by simpa using hnilp
      rw [hv0]; ext j <;> simp [vecSmul, vecZero]
  | succ n ih =>
    intro z hnilp
    have hrange : (List.range (n + 1)).map (fun i => (NOp spec its)^[i] v) =
        v :: (List.range n).map (fun i => (NOp spec its)^[i] (NOp spec its v)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
    rw [hrange, vecBinomSum, vecBinomSum]
    have hnilp' : (NOp spec its)^[n] (NOp spec its v) = vecZero := by
      rwa [← Function.iterate_succ_apply]
    have ih' := ih (k + 1) (NOp spec its v) z hnilp'
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at ih'
    rw [ih', (KOp_linear spec its).1, (KOp_linear spec its).2, KOp_eq_add_NOp spec its v, vecSmul_add]
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, vecSmul_one, vecAdd_zero_left]
      ext j <;> simp only [vecAdd] <;> ring
    · have hk1 : k = (k - 1) + 1 := by omega
      have hch : (Nat.choose (z + 1) k : ℤ) = (Nat.choose z (k - 1) : ℤ) + (Nat.choose z k : ℤ) := by
        conv_lhs => rw [hk1, Nat.choose_succ_succ]
        rw [Nat.succ_eq_add_one, ← hk1]; push_cast; ring
      simp only [hk, ↓reduceIte, hch, vecAdd_smul]
      ext j <;> simp only [vecAdd, vecSmul] <;> ring

/-- **Finite-nilpotency binomial identity**: if `NOp^[n] v = 0`, then for every `z : ℕ`,
    `KOp^[z] v = ∑_{i < n} C(z, i) • NOp^[i] v`. -/
theorem KOp_iterate_eq_vecBinomSum (spec : ScoreSpec) (its : List ℕ)
    {n : ℕ} {v : Vec} (hnilp : (NOp spec its)^[n] v = vecZero) :
    ∀ z : ℕ, (KOp spec its)^[z] v =
      vecBinomSum 0 ((List.range n).map fun i => (NOp spec its)^[i] v) z := by
  intro z
  induction z with
  | zero =>
    cases n with
    | zero => simpa [vecBinomSum] using hnilp
    | succ n =>
      rw [List.range_succ_eq_map, List.map_cons, vecBinomSum]
      have htail : ∀ (k : ℕ) (vs : List Vec), 1 ≤ k → vecBinomSum k vs 0 = vecZero := by
        intro k vs
        induction vs generalizing k with
        | nil => intro _; rfl
        | cons w ws ihw =>
          intro hk
          unfold vecBinomSum
          have hch : Nat.choose 0 k = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [hch, Nat.cast_zero, vecSmul_zero, vecAdd_zero_left]
          exact ihw (k + 1) (by omega)
      rw [htail 1 _ le_rfl, vecAdd_zero_right]
      simp [vecSmul_one]
  | succ z ih =>
    rw [Function.iterate_succ_apply', ih]
    have hpas := vecBinomSum_pascal spec its 0 v n z hnilp
    simpa [vecAdd_zero_left] using hpas.symm

lemma iterAdvanceNChecked_sound (spec : ScoreSpec)
    (hvalid : ∀ i : ℕ, i < spec.p.length → ∀ k : ℕ, hasBit (getNat spec.p i) k = true → k < i)
    (req : ℕ) :
    let sub := (ideals spec.p).filter fun j => submask spec.p.length req j
    ∀ (fuel : ℕ) {v : SVec} {vs : List SVec},
      SVecSorted v → SVecSupport sub v →
      iterAdvanceNChecked (buildTrans spec sub) fuel v = some vs →
      (∀ w ∈ vs, SVecSorted w ∧ SVecSupport sub w) ∧
      (NOp spec (ideals spec.p))^[fuel] (svecEval v) = vecZero ∧
      ∀ (k z : ℕ), vecBinomSum k (vs.map svecEval) z =
        vecBinomSum k ((List.range fuel).map fun i => (NOp spec (ideals spec.p))^[i] (svecEval v)) z := by
  intro sub
  have hzr : ∀ (r k z : ℕ),
      vecBinomSum k ((List.range r).map fun i => (NOp spec (ideals spec.p))^[i] vecZero) z = vecZero := by
    intro r
    induction r with
    | zero => intro _ _; rfl
    | succ r ihr =>
      intro k z
      rw [List.range_succ_eq_map, List.map_cons, vecBinomSum,
        Function.iterate_zero_apply, vecSmul_vecZero, vecAdd_zero_left]
      have hmap : ((List.range r).map fun i => (NOp spec (ideals spec.p))^[i + 1] vecZero) =
          (List.range r).map fun i => (NOp spec (ideals spec.p))^[i] vecZero := by
        refine List.map_congr_left fun i _ => ?_
        rw [Function.iterate_succ_apply, (NOp_linear spec (ideals spec.p)).map_zero]
      rw [List.map_map]
      change vecBinomSum (k + 1) ((List.range r).map fun i => (NOp spec (ideals spec.p))^[i + 1] vecZero) z = vecZero
      rw [hmap]; exact ihr (k + 1) z
  intro fuel
  induction fuel with
  | zero =>
    intro v vs _ _ hchk
    unfold iterAdvanceNChecked at hchk
    cases hemp : svecIsEmpty v <;> simp only [hemp] at hchk
    · simp at hchk
    · simp only [Option.some.injEq] at hchk; subst hchk
      have hv : v = .nil := (svecIsEmpty_iff v).mp hemp
      subst hv
      exact ⟨fun _ h => by simp at h, rfl, fun _ _ => rfl⟩
  | succ fuel ih =>
    intro v vs hs hsup hchk
    unfold iterAdvanceNChecked at hchk
    cases hemp : svecIsEmpty v <;> simp only [hemp] at hchk
    · cases hnext : iterAdvanceNChecked (buildTrans spec sub) fuel
          (svecAdvanceNLockstep (buildTrans spec sub) v .nil) with
      | none => rw [hnext] at hchk; simp at hchk
      | some rest =>
        rw [hnext] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
        have hadv := svecAdvanceNLockstep_filter_eq spec hvalid req hs hsup
        have hsub := ih hadv.1 hadv.2.1 hnext
        have hnilp : (NOp spec (ideals spec.p))^[fuel + 1] (svecEval v) = vecZero := by
          rw [Function.iterate_succ_apply, ← hadv.2.2]; exact hsub.2.1
        refine ⟨fun w hw => ?_, hnilp, fun k z => ?_⟩
        · rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨hs, hsup⟩
          · exact hsub.1 w hw'
        · simp only [List.map_cons, vecBinomSum]
          rw [List.range_succ_eq_map, List.map_cons, vecBinomSum, Function.iterate_zero_apply]
          congr 1
          rw [hsub.2.2 (k + 1) z, hadv.2.2, List.map_map]
          congr 1
    · simp only [Option.some.injEq] at hchk; subst hchk
      have hv : v = .nil := (svecIsEmpty_iff v).mp hemp
      subst hv
      refine ⟨fun _ h => by simp at h, ((NOp_linear spec (ideals spec.p)).iterate (fuel + 1)).map_zero,
        fun k z => (hzr (fuel + 1) k z).symm⟩

/-! ## 4. Soundness of `PolyTree`/`PolyList`, `checkPosTree`, `expandLastStep`, and `checkOrderTreeAux` -/

/-- Membership in a `PolyList α`. -/
inductive PolyList.Mem {α : Type} (x : PolyTree α) : PolyList α → Prop where
  | head (tl : PolyList α) : PolyList.Mem x (.cons x tl)
  | tail {hd : PolyTree α} {tl : PolyList α} (h : PolyList.Mem x tl) : PolyList.Mem x (.cons hd tl)

/-- Membership in an `OrderList`. -/
inductive OrderList.Mem (x : OrderTree) : OrderList → Prop where
  | head (tl : OrderList) : OrderList.Mem x (.cons x tl)
  | tail {hd : OrderTree} {tl : OrderList} (h : OrderList.Mem x tl) : OrderList.Mem x (.cons hd tl)

/-- Uniform depth invariant for `PolyTree α` / `PolyList α`. -/
inductive PolyTreeDepth {α : Type} : ℕ → PolyTree α → Prop where
  | leaf (v : α) : PolyTreeDepth 0 (.leaf v)
  | node {d : ℕ} {cs : PolyList α} (h : ∀ c, PolyList.Mem c cs → PolyTreeDepth d c) :
      PolyTreeDepth (d + 1) (.node cs)

/-- Every leaf in a `StatePoly` is a sorted `SVec`. -/
inductive StatePolySorted : StatePoly → Prop where
  | leaf {v : SVec} (h : SVecSorted v) : StatePolySorted (.leaf v)
  | node {cs : StatePolyL} (h : ∀ c, PolyList.Mem c cs → StatePolySorted c) :
      StatePolySorted (.node cs)

/-- Every leaf in a `StatePoly` is supported on `its`. -/
inductive StatePolySupport (its : List ℕ) : StatePoly → Prop where
  | leaf {v : SVec} (h : SVecSupport its v) : StatePolySupport its (.leaf v)
  | node {cs : StatePolyL} (h : ∀ c, PolyList.Mem c cs → StatePolySupport its c) :
      StatePolySupport its (.node cs)

/-- Structural list-induction principle for `PolyList α` (since `PolyList` is mutually inductive). -/
lemma PolyList.ind {α : Type} {P : PolyList α → Prop}
    (nil : P .nil)
    (cons : ∀ (hd : PolyTree α) (tl : PolyList α), P tl → P (.cons hd tl)) :
    ∀ xs : PolyList α, P xs
  | .nil => nil
  | .cons hd tl => cons hd tl (PolyList.ind nil cons tl)

-- Evaluate a `Poly` at a list of nonnegative integer variables `zs`.
mutual
  def evalPoly : Poly → List ℕ → ℤ
    | .leaf v, _ => v
    | .node cs, [] => evalPolyList 0 cs 0 []
    | .node cs, z :: zs => evalPolyList 0 cs z zs

  def evalPolyList (k : ℕ) : PolyL → ℕ → List ℕ → ℤ
    | .nil, _, _ => 0
    | .cons c cs, z, zs => (Nat.choose z k : ℤ) * evalPoly c zs + evalPolyList (k + 1) cs z zs
end

-- Evaluate a `StatePoly` at a list of nonnegative integer variables `zs`.
mutual
  def evalStatePoly : StatePoly → List ℕ → Vec
    | .leaf v, _ => svecEval v
    | .node cs, [] => evalStatePolyList 0 cs 0 []
    | .node cs, z :: zs => evalStatePolyList 0 cs z zs

  def evalStatePolyList (k : ℕ) : StatePolyL → ℕ → List ℕ → Vec
    | .nil, _, _ => vecZero
    | .cons c cs, z, zs =>
      vecAdd (vecSmul (Nat.choose z k : ℤ) (evalStatePoly c zs)) (evalStatePolyList (k + 1) cs z zs)
end

lemma PolyList.mem_map {α β : Type} {f : α → β} {c : PolyTree β} :
    ∀ {cs : PolyList α}, PolyList.Mem c (PolyList.map f cs) →
      ∃ c₀, PolyList.Mem c₀ cs ∧ c = c₀.map f
  | .nil, h => by cases h
  | .cons a as, h => by
    unfold PolyList.map at h
    cases h with
    | head => exact ⟨a, .head _, rfl⟩
    | tail h' =>
      obtain ⟨c₀, hc₀, rfl⟩ := PolyList.mem_map h'
      exact ⟨c₀, .tail hc₀, rfl⟩

lemma PolyList.mem_ofLeafList {α : Type} {c : PolyTree α} :
    ∀ {xs : List α}, PolyList.Mem c (PolyList.ofLeafList xs) →
      ∃ x ∈ xs, c = .leaf x
  | [], h => by cases h
  | a :: as, h => by
    unfold PolyList.ofLeafList at h
    cases h with
    | head => exact ⟨a, by simp, rfl⟩
    | tail h' =>
      obtain ⟨x, hx, rfl⟩ := PolyList.mem_ofLeafList h'
      exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

lemma PolyTreeDepth.map {α β : Type} (f : α → β) {d : ℕ} {t : PolyTree α}
    (h : PolyTreeDepth d t) : PolyTreeDepth d (t.map f) := by
  induction h with
  | leaf v => exact PolyTreeDepth.leaf (f v)
  | node _ ih =>
    refine PolyTreeDepth.node fun c hc => ?_
    obtain ⟨c₀, hc₀, rfl⟩ := PolyList.mem_map hc
    exact ih c₀ hc₀

lemma addPoly_depth_and_eval :
    ∀ {d : ℕ} {p q : Poly}, PolyTreeDepth d p → PolyTreeDepth d q →
      PolyTreeDepth d (addPoly p q) ∧
      ∀ zs : List ℕ, evalPoly (addPoly p q) zs = evalPoly p zs + evalPoly q zs := by
  intro d
  induction d with
  | zero =>
    intro p q hp hq
    cases hp; cases hq
    exact ⟨PolyTreeDepth.leaf _, fun _ => rfl⟩
  | succ d ih =>
    intro p q hp hq
    cases hp with | node hps =>
    cases hq with | node hqs =>
    have hlist : ∀ (xs ys : PolyL),
        (∀ x, PolyList.Mem x xs → PolyTreeDepth d x) →
        (∀ y, PolyList.Mem y ys → PolyTreeDepth d y) →
        (∀ c, PolyList.Mem c (addPolyList xs ys) → PolyTreeDepth d c) ∧
        ∀ (k z : ℕ) (zs : List ℕ),
          evalPolyList k (addPolyList xs ys) z zs =
            evalPolyList k xs z zs + evalPolyList k ys z zs := by
      intro xs
      induction xs using PolyList.ind with
      | nil =>
        intro ys _ hys
        exact ⟨hys, fun _ _ _ => by simp [addPolyList, evalPolyList]⟩
      | cons x xs ihx =>
        intro ys hxs hys
        cases ys with
        | nil => exact ⟨hxs, fun _ _ _ => by simp [addPolyList, evalPolyList]⟩
        | cons y ys =>
          have hxy := ih (hxs x (.head _)) (hys y (.head _))
          have htl := ihx ys (fun c hc => hxs c (.tail hc)) (fun c hc => hys c (.tail hc))
          refine ⟨fun c hc => ?_, fun k z zs => ?_⟩
          · unfold addPolyList at hc
            cases hc with
            | head => exact hxy.1
            | tail hc' => exact htl.1 c hc'
          · simp only [addPolyList, evalPolyList, hxy.2 zs, htl.2 (k + 1) z zs]; ring
    have hr := hlist _ _ hps hqs
    refine ⟨PolyTreeDepth.node hr.1, fun zs => ?_⟩
    cases zs with
    | nil => exact hr.2 0 0 []
    | cons z zs => exact hr.2 0 z zs

lemma pascalShiftList_depth_and_eval {d : ℕ} :
    ∀ {cs : PolyL}, (∀ c, PolyList.Mem c cs → PolyTreeDepth d c) →
      (∀ c, PolyList.Mem c (pascalShiftList cs) → PolyTreeDepth d c) ∧
      ∀ (k z : ℕ) (zs : List ℕ),
        evalPolyList k (pascalShiftList cs) z zs =
          evalPolyList k cs (z + 1) zs -
            if k = 0 then 0 else (Nat.choose z (k - 1) : ℤ) * (match cs with | .nil => 0 | .cons c _ => evalPoly c zs) := by
  intro cs
  induction cs using PolyList.ind with
  | nil => intro _; exact ⟨fun _ h => (by cases h), fun _ _ _ => by simp [pascalShiftList, evalPolyList]⟩
  | cons x rest ih =>
    intro hcs
    cases rest with
    | nil =>
      refine ⟨hcs, fun k z zs => ?_⟩
      simp only [pascalShiftList, evalPolyList, add_zero]
      by_cases hk : k = 0
      · subst hk; simp
      · have hk1 : k = (k - 1) + 1 := by omega
        have hch : (Nat.choose (z + 1) k : ℤ) = (Nat.choose z (k - 1) : ℤ) + (Nat.choose z k : ℤ) := by
          conv_lhs => rw [hk1, Nat.choose_succ_succ]
          rw [Nat.succ_eq_add_one, ← hk1]; push_cast; ring
        simp only [hk, ↓reduceIte, hch]; ring
    | cons y rest =>
      have hxy := addPoly_depth_and_eval (hcs x (.head _)) (hcs y (.tail (.head _)))
      have htl := ih (fun c hc => hcs c (.tail hc))
      refine ⟨fun c hc => ?_, fun k z zs => ?_⟩
      · unfold pascalShiftList at hc
        cases hc with
        | head => exact hxy.1
        | tail hc' => exact htl.1 c hc'
      · simp only [pascalShiftList, evalPolyList, hxy.2 zs, htl.2 (k + 1) z zs,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        by_cases hk : k = 0
        · subst hk; simp
        · have hk1 : k = (k - 1) + 1 := by omega
          have hch : (Nat.choose (z + 1) k : ℤ) = (Nat.choose z (k - 1) : ℤ) + (Nat.choose z k : ℤ) := by
            conv_lhs => rw [hk1, Nat.choose_succ_succ]
            rw [Nat.succ_eq_add_one, ← hk1]; push_cast; ring
          simp only [hk, ↓reduceIte, hch]; ring

lemma pascalLow_depth_and_eval :
    ∀ {d dim : ℕ} {p : Poly}, PolyTreeDepth d p →
      PolyTreeDepth d (pascalLow dim p) ∧
      ∀ zs : List ℕ, zs.length = d → zs.getD dim 0 = 0 →
        evalPoly (pascalLow dim p) zs = evalPoly p zs := by
  intro d
  induction d with
  | zero =>
    intro dim p hp; cases hp
    exact ⟨PolyTreeDepth.leaf _, fun _ _ _ => rfl⟩
  | succ d ih =>
    intro dim p hp
    cases hp with | @node _ cs hcs =>
    cases dim with
    | zero =>
      cases cs with
      | nil => exact ⟨PolyTreeDepth.node (fun _ h => by cases h), fun _ _ _ => rfl⟩
      | cons c cs =>
        refine ⟨PolyTreeDepth.node (fun x hx => by
            cases hx with
            | head => exact hcs c (.head _)
            | tail h => cases h),
          fun zs hlen hz0 => ?_⟩
        cases zs with
        | nil => simp at hlen
        | cons z zs =>
          have hz : z = 0 := by simpa using hz0
          subst hz
          have htail0 : ∀ (k : ℕ) (xs : PolyL), 1 ≤ k → evalPolyList k xs 0 zs = 0 := by
            intro k xs
            induction xs using PolyList.ind generalizing k with
            | nil => intro _; rfl
            | cons a as iha =>
              intro hk
              simp only [evalPolyList, Nat.choose_eq_zero_of_lt (by omega : 0 < k),
                Nat.cast_zero, zero_mul, zero_add]
              exact iha (k + 1) (by omega)
          simp only [pascalLow, evalPoly, evalPolyList, htail0 1 _ le_rfl, add_zero]
    | succ dim =>
      have hlist : ∀ (xs : PolyL), (∀ x, PolyList.Mem x xs → PolyTreeDepth d x) →
          (∀ c, PolyList.Mem c (pascalLowList dim xs) → PolyTreeDepth d c) ∧
          ∀ (k z : ℕ) (zs : List ℕ), zs.length = d → zs.getD dim 0 = 0 →
            evalPolyList k (pascalLowList dim xs) z zs = evalPolyList k xs z zs := by
        intro xs
        induction xs using PolyList.ind with
        | nil => intro _; exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ => rfl⟩
        | cons a as iha =>
          intro hxs
          have ha := ih (dim := dim) (hxs a (.head _))
          have has := iha (fun x hx => hxs x (.tail hx))
          refine ⟨fun c hc => ?_, fun k z zs hlen' hz0' => ?_⟩
          · unfold pascalLowList at hc
            cases hc with
            | head => exact ha.1
            | tail hc' => exact has.1 c hc'
          · simp only [pascalLowList, evalPolyList, ha.2 zs hlen' hz0', has.2 (k + 1) z zs hlen' hz0']
      have hr := hlist cs hcs
      have hp_eq : pascalLow (dim + 1) (.node cs) = .node (pascalLowList dim cs) := by
        cases cs <;> rfl
      refine ⟨by rw [hp_eq]; exact PolyTreeDepth.node hr.1, fun zs hlen hz0 => ?_⟩
      cases zs with
      | nil => simp at hlen
      | cons z zs =>
        rw [hp_eq]
        exact hr.2 0 z zs (by simpa using hlen) (by simpa using hz0)

lemma pascalHigh_depth_and_eval :
    ∀ {d dim : ℕ} {p : Poly}, PolyTreeDepth d p →
      PolyTreeDepth d (pascalHigh dim p) ∧
      ∀ zs : List ℕ, zs.length = d →
        evalPoly (pascalHigh dim p) zs = evalPoly p (zs.set dim (zs.getD dim 0 + 1)) := by
  intro d
  induction d with
  | zero =>
    intro dim p hp; cases hp
    exact ⟨PolyTreeDepth.leaf _, fun _ _ => rfl⟩
  | succ d ih =>
    intro dim p hp
    cases hp with | node hcs =>
    cases dim with
    | zero =>
      have hsh := pascalShiftList_depth_and_eval hcs
      refine ⟨PolyTreeDepth.node hsh.1, fun zs hlen => ?_⟩
      cases zs with
      | nil => simp at hlen
      | cons z zs =>
        simp only [pascalHigh, List.set_cons_zero, List.getD_cons_zero, evalPoly]
        simpa using hsh.2 0 z zs
    | succ dim =>
      have hlist : ∀ (xs : PolyL), (∀ x, PolyList.Mem x xs → PolyTreeDepth d x) →
          (∀ c, PolyList.Mem c (pascalHighList dim xs) → PolyTreeDepth d c) ∧
          ∀ (k z : ℕ) (zs : List ℕ), zs.length = d →
            evalPolyList k (pascalHighList dim xs) z zs =
              evalPolyList k xs z (zs.set dim (zs.getD dim 0 + 1)) := by
        intro xs
        induction xs using PolyList.ind with
        | nil => intro _; exact ⟨fun _ h => (by cases h), fun _ _ _ _ => rfl⟩
        | cons a as iha =>
          intro hxs
          have ha := ih (dim := dim) (hxs a (.head _))
          have has := iha (fun x hx => hxs x (.tail hx))
          refine ⟨fun c hc => ?_, fun k z zs hlen' => ?_⟩
          · unfold pascalHighList at hc
            cases hc with
            | head => exact ha.1
            | tail hc' => exact has.1 c hc'
          · simp only [pascalHighList, evalPolyList, ha.2 zs hlen', has.2 (k + 1) z zs hlen']
      have hr := hlist _ hcs
      refine ⟨by change PolyTreeDepth (d + 1) (.node (pascalHighList dim _)); exact PolyTreeDepth.node hr.1,
        fun zs hlen => ?_⟩
      cases zs with
      | nil => simp at hlen
      | cons z zs =>
        simp only [pascalHigh, List.set_cons_succ, List.getD_cons_succ, evalPoly]
        exact hr.2 0 z zs (by simpa using hlen)

lemma polyAllNonnegList_iff : ∀ {xs : PolyL},
    polyAllNonnegList xs = true ↔ ∀ x, PolyList.Mem x xs → polyAllNonneg x = true
  | .nil => ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | .cons a as => by
    unfold polyAllNonnegList
    constructor
    · intro h x hx
      cases ha : polyAllNonneg a
      · simp [ha] at h
      · simp only [ha] at h
        cases hx with
        | head => exact ha
        | tail hx' => exact (polyAllNonnegList_iff.mp h) x hx'
    · intro h
      have ha : polyAllNonneg a = true := h a (.head _)
      simp only [ha]
      exact polyAllNonnegList_iff.mpr fun x hx => h x (.tail hx)

lemma polyAllNonneg_eval :
    ∀ {d : ℕ} {p : Poly}, PolyTreeDepth d p → polyAllNonneg p = true →
      ∀ zs : List ℕ, 0 ≤ evalPoly p zs := by
  intro d
  induction d with
  | zero =>
    intro p hp hnn _
    cases hp
    exact (intNonneg_iff _).mp hnn
  | succ d ih =>
    intro p hp hnn zs
    cases hp with | node hcs =>
    have hnn' := polyAllNonnegList_iff.mp hnn
    have hlist : ∀ (k : ℕ) (xs : PolyL) (z : ℕ) (zs' : List ℕ),
        (∀ x, PolyList.Mem x xs → PolyTreeDepth d x) →
        (∀ x, PolyList.Mem x xs → polyAllNonneg x = true) →
        0 ≤ evalPolyList k xs z zs' := by
      intro k xs z zs'
      induction xs using PolyList.ind generalizing k with
      | nil => intro _ _; simp [evalPolyList]
      | cons a as iha =>
        intro hxs hnnxs
        simp only [evalPolyList]
        exact add_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (ih (hxs a (.head _)) (hnnxs a (.head _)) zs'))
          (iha (k + 1) (fun x hx => hxs x (.tail hx)) (fun x hx => hnnxs x (.tail hx)))
    cases zs with
    | nil => exact hlist 0 _ 0 [] hcs hnn'
    | cons z zs => exact hlist 0 _ z zs hcs hnn'

lemma polyConst_le_eval :
    ∀ {d : ℕ} {p : Poly}, PolyTreeDepth d p → polyAllNonneg p = true →
      ∀ zs : List ℕ, polyConst p ≤ evalPoly p zs := by
  intro d
  induction d with
  | zero =>
    intro p hp _ _
    cases hp; exact le_rfl
  | succ d ih =>
    intro p hp hnn zs
    cases hp with | node hcs =>
    have hnn' := polyAllNonnegList_iff.mp hnn
    cases ‹PolyL› with
    | nil =>
      cases zs <;> simp [polyConst, evalPoly, evalPolyList]
    | cons c cs =>
      have hlist_nn : ∀ (k : ℕ) (xs : PolyL) (z : ℕ) (zs' : List ℕ),
          (∀ x, PolyList.Mem x xs → PolyTreeDepth d x) →
          (∀ x, PolyList.Mem x xs → polyAllNonneg x = true) →
          0 ≤ evalPolyList k xs z zs' := by
        intro k xs z zs'
        induction xs using PolyList.ind generalizing k with
        | nil => intro _ _; simp [evalPolyList]
        | cons a as iha =>
          intro hxs hnnxs
          simp only [evalPolyList]
          exact add_nonneg
            (mul_nonneg (Nat.cast_nonneg _) (polyAllNonneg_eval (hxs a (.head _)) (hnnxs a (.head _)) zs'))
            (iha (k + 1) (fun x hx => hxs x (.tail hx)) (fun x hx => hnnxs x (.tail hx)))
      cases zs with
      | nil =>
        simp only [polyConst, evalPoly, evalPolyList, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.zero_add]
        have h1 := ih (hcs c (.head _)) (hnn' c (.head _)) []
        have h2 := hlist_nn 1 cs 0 [] (fun x hx => hcs x (.tail hx)) (fun x hx => hnn' x (.tail hx))
        omega
      | cons z zs =>
        simp only [polyConst, evalPoly, evalPolyList, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.zero_add]
        have h1 := ih (hcs c (.head _)) (hnn' c (.head _)) zs
        have h2 := hlist_nn 1 cs z zs (fun x hx => hcs x (.tail hx)) (fun x hx => hnn' x (.tail hx))
        omega

/-- **Soundness of `checkPosTree`**: if `checkPosTree t p = true`, then `0 < evalPoly p zs`
    for EVERY `zs : List ℕ` of length `d`! -/
theorem checkPosTree_sound :
    ∀ (t : PosTree) {d : ℕ} {p : Poly}, PolyTreeDepth d p →
      checkPosTree t p = true → ∀ zs : List ℕ, zs.length = d → 0 < evalPoly p zs
  | .leaf, d, p, hd, hchk, zs, _ => by
    unfold checkPosTree at hchk
    cases hpos : intPos (polyConst p)
    · simp [hpos] at hchk
    · simp only [hpos] at hchk
      exact lt_of_lt_of_le ((intPos_iff _).mp hpos) (polyConst_le_eval hd hchk zs)
  | .split dim low high, d, p, hd, hchk, zs, hlen => by
    unfold checkPosTree at hchk
    cases h1 : checkPosTree low (pascalLow dim p)
    · simp [h1] at hchk
    · simp only [h1] at hchk
      have haux : ∀ m : ℕ, ∀ zs' : List ℕ, zs'.length = d → zs'.getD dim 0 = m → 0 < evalPoly p zs' := by
        intro m
        induction m with
        | zero =>
          intro zs' hlen' hz0
          have hlo := pascalLow_depth_and_eval (dim := dim) hd
          rw [← hlo.2 zs' hlen' hz0]
          exact checkPosTree_sound low hlo.1 h1 zs' hlen'
        | succ m _ =>
          intro zs' hlen' hzm
          have hhi := pascalHigh_depth_and_eval (dim := dim) hd
          by_cases hdim : dim < d
          · let zs_prev := zs'.set dim m
            have hlen_prev : zs_prev.length = d := by simp [zs_prev, hlen']
            have hget_prev : zs_prev.getD dim 0 = m := by
              simp [zs_prev, List.getD_eq_getElem?_getD, hlen', hdim]
            have hset_eq : zs_prev.set dim (zs_prev.getD dim 0 + 1) = zs' := by
              rw [hget_prev]
              apply List.ext_getElem
              · simp [zs_prev, hlen']
              · intro i hi1 hi2
                by_cases hid : i = dim
                · subst hid
                  have hget : zs'[i] = m + 1 := by
                    have := hzm
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] at this
                    simpa using this
                  simp [zs_prev, hget]
                · simp [zs_prev, List.getElem_set_ne (Ne.symm hid)]
            have hpos := checkPosTree_sound high hhi.1 hchk zs_prev hlen_prev
            rwa [hhi.2 zs_prev hlen_prev, hset_eq] at hpos
          · have hz0 : zs'.getD dim 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            omega
      exact haux (zs.getD dim 0) zs hlen rfl

lemma expandCheckStatePoly_sound (spec : ScoreSpec)
    (hvalid : ∀ i : ℕ, i < spec.p.length → ∀ k : ℕ, hasBit (getNat spec.p i) k = true → k < i)
    (req fuel : ℕ) :
    let sub := (ideals spec.p).filter fun j => submask spec.p.length req j
    ∀ {d : ℕ} {st st' : StatePoly},
      PolyTreeDepth d st → StatePolySorted st → StatePolySupport sub st →
      expandCheckStatePoly (buildTrans spec sub) fuel st = some st' →
      PolyTreeDepth (d + 1) st' ∧
      StatePolySorted st' ∧
      StatePolySupport sub st' ∧
      ∀ (zs : List ℕ) (z : ℕ), zs.length = d →
        evalStatePoly st' (zs ++ [z]) =
          (KOp spec (ideals spec.p))^[z] (evalStatePoly st zs) := by
  intro sub d
  induction d with
  | zero =>
    intro st st' hd hsort hsup hexp
    cases hd; cases hsort with | leaf hs => cases hsup with | leaf hsp =>
    unfold expandCheckStatePoly at hexp
    cases hit : iterAdvanceNChecked (buildTrans spec sub) fuel _ with
    | none => rw [hit] at hexp; simp at hexp
    | some vs =>
      rw [hit] at hexp; simp only [Option.some.injEq] at hexp; subst hexp
      have hres := iterAdvanceNChecked_sound spec hvalid req fuel hs hsp hit
      refine ⟨PolyTreeDepth.node fun c hc => ?_,
              StatePolySorted.node fun c hc => ?_,
              StatePolySupport.node fun c hc => ?_,
              fun zs z hlen => ?_⟩
      · obtain ⟨w, _, rfl⟩ := PolyList.mem_ofLeafList hc; exact PolyTreeDepth.leaf w
      · obtain ⟨w, hw, rfl⟩ := PolyList.mem_ofLeafList hc; exact StatePolySorted.leaf (hres.1 w hw).1
      · obtain ⟨w, hw, rfl⟩ := PolyList.mem_ofLeafList hc; exact StatePolySupport.leaf (hres.1 w hw).2
      · cases zs with
        | cons _ _ => simp at hlen
        | nil =>
          simp only [List.nil_append, evalStatePoly]
          have hlist_eq : ∀ (k : ℕ) (ws : List SVec),
              evalStatePolyList k (PolyList.ofLeafList ws) z [] = vecBinomSum k (ws.map svecEval) z := by
            intro k ws
            induction ws generalizing k with
            | nil => rfl
            | cons w ws ihw =>
              simp only [PolyList.ofLeafList, List.map_cons, evalStatePolyList, vecBinomSum,
                evalStatePoly, ihw (k + 1)]
          rw [hlist_eq 0, hres.2.2 0 z, ← KOp_iterate_eq_vecBinomSum spec (ideals spec.p) hres.2.1 z]
  | succ d ih =>
    intro st st' hd hsort hsup hexp
    cases hd with | node hcs =>
    cases hsort with | node hs_cs =>
    cases hsup with | node hsp_cs =>
    unfold expandCheckStatePoly at hexp
    cases hlist_res : expandCheckStatePolyList (buildTrans spec sub) fuel _ with
    | none => rw [hlist_res] at hexp; simp at hexp
    | some cs' =>
      rw [hlist_res] at hexp; simp only [Option.some.injEq] at hexp; subst hexp
      have hlist : ∀ (xs xs' : StatePolyL),
          (∀ x, PolyList.Mem x xs → PolyTreeDepth d x) →
          (∀ x, PolyList.Mem x xs → StatePolySorted x) →
          (∀ x, PolyList.Mem x xs → StatePolySupport sub x) →
          expandCheckStatePolyList (buildTrans spec sub) fuel xs = some xs' →
          (∀ c, PolyList.Mem c xs' → PolyTreeDepth (d + 1) c) ∧
          (∀ c, PolyList.Mem c xs' → StatePolySorted c) ∧
          (∀ c, PolyList.Mem c xs' → StatePolySupport sub c) ∧
          ∀ (k z0 z : ℕ) (zs : List ℕ), zs.length = d →
            evalStatePolyList k xs' z0 (zs ++ [z]) =
              (KOp spec (ideals spec.p))^[z] (evalStatePolyList k xs z0 zs) := by
        intro xs
        induction xs using PolyList.ind with
        | nil =>
          intro xs' _ _ _ h
          simp only [expandCheckStatePolyList, Option.some.injEq] at h; subst h
          exact ⟨fun _ hx => (by cases hx), fun _ hx => (by cases hx), fun _ hx => (by cases hx),
            fun _ _ z _ _ => ((KOp_linear spec (ideals spec.p)).iterate z).map_zero.symm⟩
        | cons a as iha =>
          intro xs' h1 h2 h3 h
          unfold expandCheckStatePolyList at h
          cases ha' : expandCheckStatePoly (buildTrans spec sub) fuel a with
          | none => rw [ha'] at h; simp at h
          | some a' =>
            rw [ha'] at h
            cases has' : expandCheckStatePolyList (buildTrans spec sub) fuel as with
            | none => rw [has'] at h; simp at h
            | some as' =>
              rw [has'] at h; simp only [Option.some.injEq] at h; subst h
              have hA := ih (h1 a (.head _)) (h2 a (.head _)) (h3 a (.head _)) ha'
              have hAs := iha as' (fun x hx => h1 x (.tail hx))
                (fun x hx => h2 x (.tail hx)) (fun x hx => h3 x (.tail hx)) has'
              refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun k z0 z zs hlen => ?_⟩
              · cases hc with
                | head => exact hA.1
                | tail hc' => exact hAs.1 c hc'
              · cases hc with
                | head => exact hA.2.1
                | tail hc' => exact hAs.2.1 c hc'
              · cases hc with
                | head => exact hA.2.2.1
                | tail hc' => exact hAs.2.2.1 c hc'
              · simp only [evalStatePolyList]
                rw [((KOp_linear spec (ideals spec.p)).iterate z).1,
                  ((KOp_linear spec (ideals spec.p)).iterate z).2,
                  hA.2.2.2 zs z hlen, hAs.2.2.2 (k + 1) z0 z zs hlen]
      have hr := hlist _ cs' hcs hs_cs hsp_cs hlist_res
      refine ⟨PolyTreeDepth.node hr.1, StatePolySorted.node hr.2.1,
        StatePolySupport.node hr.2.2.1, fun zs z hlen => ?_⟩
      cases zs with
      | nil => simp at hlen
      | cons z0 zs =>
        simp only [List.cons_append, evalStatePoly]
        exact hr.2.2.2 0 z0 z zs (by simpa using hlen)

lemma evalStatePoly_map_filter (its : List ℕ) (w req : ℕ) :
    ∀ {d : ℕ} {st : StatePoly},
      PolyTreeDepth d st → StatePolySorted st → StatePolySupport its st →
      StatePolySorted (st.map (svecFilter w req)) ∧
      StatePolySupport (its.filter fun j => submask w req j) (st.map (svecFilter w req)) ∧
      ∀ zs : List ℕ, evalStatePoly (st.map (svecFilter w req)) zs =
        vecFilter w req (evalStatePoly st zs) := by
  intro d
  induction d with
  | zero =>
    intro st hd hsort hsup
    cases hd; cases hsort with | leaf hs => cases hsup with | leaf hsp =>
    exact ⟨StatePolySorted.leaf (svecFilter_sorted w req hs),
           StatePolySupport.leaf (svecFilter_support w req hsp),
           fun _ => svecEval_svecFilter w req hs⟩
  | succ d ih =>
    intro st hd hsort hsup
    cases hd with | @node _ cs hcs =>
    cases hsort with | node hs_cs =>
    cases hsup with | node hsp_cs =>
    have hss : StatePolySorted (.node (PolyList.map (svecFilter w req) cs)) := by
      refine StatePolySorted.node fun c hc => ?_
      obtain ⟨c₀, hc₀, rfl⟩ := PolyList.mem_map hc
      exact (ih (hcs c₀ hc₀) (hs_cs c₀ hc₀) (hsp_cs c₀ hc₀)).1
    have hsp' : StatePolySupport (its.filter fun j => submask w req j)
        (.node (PolyList.map (svecFilter w req) cs)) := by
      refine StatePolySupport.node fun c hc => ?_
      obtain ⟨c₀, hc₀, rfl⟩ := PolyList.mem_map hc
      exact (ih (hcs c₀ hc₀) (hs_cs c₀ hc₀) (hsp_cs c₀ hc₀)).2.1
    refine ⟨hss, hsp', fun zs => ?_⟩
    have hlist : ∀ (k : ℕ) (xs : StatePolyL) (z0 : ℕ) (zs' : List ℕ),
        (∀ x, PolyList.Mem x xs → PolyTreeDepth d x) →
        (∀ x, PolyList.Mem x xs → StatePolySorted x) →
        (∀ x, PolyList.Mem x xs → StatePolySupport its x) →
        evalStatePolyList k (PolyList.map (svecFilter w req) xs) z0 zs' =
          vecFilter w req (evalStatePolyList k xs z0 zs') := by
      intro k xs z0 zs'
      induction xs using PolyList.ind generalizing k with
      | nil => intro _ _ _; exact (vecFilter_linear w req).map_zero.symm
      | cons a as iha =>
        intro h1 h2 h3
        simp only [PolyList.map, evalStatePolyList]
        rw [(vecFilter_linear w req).1, (vecFilter_linear w req).2,
          (ih (h1 a (.head _)) (h2 a (.head _)) (h3 a (.head _))).2.2 zs',
          iha (k + 1) (fun x hx => h1 x (.tail hx)) (fun x hx => h2 x (.tail hx))
            (fun x hx => h3 x (.tail hx))]
    cases zs with
    | nil => exact hlist 0 _ 0 [] hcs hs_cs hsp_cs
    | cons z0 zs => exact hlist 0 _ z0 zs hcs hs_cs hsp_cs

lemma evalPoly_map_getScore (target : ℕ) :
    ∀ {d : ℕ} {st : StatePoly}, PolyTreeDepth d st →
      ∀ zs : List ℕ, evalPoly (st.map (svecGetScore target)) zs =
        (evalStatePoly st zs target).2 := by
  intro d
  induction d with
  | zero =>
    intro st hd _; cases hd
    exact svecGetScore_eq target _
  | succ d ih =>
    intro st hd zs
    cases hd with | node hcs =>
    have hlist : ∀ (k : ℕ) (xs : StatePolyL) (z0 : ℕ) (zs' : List ℕ),
        (∀ x, PolyList.Mem x xs → PolyTreeDepth d x) →
        evalPolyList k (PolyList.map (svecGetScore target) xs) z0 zs' =
          (evalStatePolyList k xs z0 zs' target).2 := by
      intro k xs z0 zs'
      induction xs using PolyList.ind generalizing k with
      | nil => intro _; rfl
      | cons a as iha =>
        intro hxs
        simp only [PolyList.map, evalPolyList, evalStatePolyList, vecAdd, vecSmul]
        rw [ih (hxs a (.head _)) zs', iha (k + 1) (fun x hx => hxs x (.tail hx))]
    cases zs with
    | nil => exact hlist 0 _ 0 [] hcs
    | cons z0 zs => exact hlist 0 _ z0 zs hcs

/-- **Soundness of closed-form `lastStepSVec`**: when the filtered transition table at `mask` is
    literally `[(mask, rem, [(fMask, wMove)]), (fMask, 0, [])]`, `lastStepSVec` computes the exact
    degree-≤2 polynomial of `((KOp^[z] v) fMask).2`! -/
lemma lastStepSVec_sound (spec : ScoreSpec)
    (hvalid : ∀ i : ℕ, i < spec.p.length → ∀ k : ℕ, hasBit (getNat spec.p i) k = true → k < i)
    {mask : ℕ} {rem wMove : ℤ}
    (hts : buildTrans spec ((ideals spec.p).filter fun j => submask spec.p.length mask j) =
      .cons mask rem (.cons (fullMask spec.p.length) wMove .nil)
        (.cons (fullMask spec.p.length) 0 .nil .nil))
    {v : SVec} (hs : SVecSorted v)
    (hsup : SVecSupport ((ideals spec.p).filter fun j => submask spec.p.length mask j) v) :
    PolyTreeDepth 1 (lastStepSVec mask (fullMask spec.p.length) rem wMove v) ∧
    ∀ z : ℕ, evalPoly (lastStepSVec mask (fullMask spec.p.length) rem wMove v) [z] =
      ((KOp spec (ideals spec.p))^[z] (svecEval v) (fullMask spec.p.length)).2 := by
  let fMask := fullMask spec.p.length
  let sub := (ideals spec.p).filter fun j => submask spec.p.length mask j
  have hts_sub : buildTrans spec sub =
      .cons mask rem (.cons fMask wMove .nil) (.cons fMask 0 .nil .nil) := hts
  have hsub_eq : sub = [mask, fMask] := by
    cases h1 : sub with
    | nil => rw [h1] at hts_sub; simp [buildTrans] at hts_sub
    | cons j1 r1 =>
      cases r1 with
      | nil => rw [h1] at hts_sub; simp [buildTrans] at hts_sub
      | cons j2 r2 =>
        cases r2 with
        | nil =>
          rw [h1] at hts_sub; unfold buildTrans at hts_sub
          injection hts_sub with hj1 _ _ hts2
          injection hts2 with hj2 _ _ _
          subst hj1; subst hj2; rfl
        | cons _ _ => rw [h1] at hts_sub; simp [buildTrans] at hts_sub
  have hlt_mf : mask < fMask := by
    have hpw : sub.Pairwise (· < ·) :=
      ((ideals_pairwise_and_mem hvalid).1).filter _
    rw [hsub_eq] at hpw
    exact (List.pairwise_cons.mp hpw).1 fMask (by simp)
  -- Peel `v`: supported on `[mask, fMask]`, sorted!
  set r := match v with
    | .cons j c0 b0 tl => match Nat.beq j mask with | true => (c0, b0, tl) | false => (0, 0, v)
    | .nil => (0, 0, .nil)
  let p0 : ℤ := svecGetScore fMask r.2.2
  let p1 : ℤ := Int.add r.2.1 (Int.mul r.1 (Int.add rem wMove))
  let p2 : ℤ := Int.mul r.1 rem
  -- Show `lastStepSVec` has depth 1 and evaluates to `p0 + z * p1 + C(z, 2) * p2`:
  have hdepth : PolyTreeDepth 1 (lastStepSVec mask fMask rem wMove v) := by
    unfold lastStepSVec
    change PolyTreeDepth 1 (match intIsZero p2 with
      | false => .node (.cons (.leaf p0) (.cons (.leaf p1) (.cons (.leaf p2) .nil)))
      | true => match intIsZero p1 with
        | false => .node (.cons (.leaf p0) (.cons (.leaf p1) .nil))
        | true => match intIsZero p0 with
          | false => .node (.cons (.leaf p0) .nil)
          | true => .node .nil)
    cases intIsZero p2
    · refine PolyTreeDepth.node fun c hc => ?_
      cases hc with | head => exact .leaf _ | tail hc => cases hc with | head => exact .leaf _ | tail hc => cases hc with | head => exact .leaf _ | tail hc => cases hc
    · cases intIsZero p1
      · refine PolyTreeDepth.node fun c hc => ?_
        cases hc with | head => exact .leaf _ | tail hc => cases hc with | head => exact .leaf _ | tail hc => cases hc
      · cases intIsZero p0
        · refine PolyTreeDepth.node fun c hc => ?_
          cases hc with | head => exact .leaf _ | tail hc => cases hc
        · exact PolyTreeDepth.node fun _ hc => by cases hc
  have heval_p : ∀ z : ℕ, evalPoly (lastStepSVec mask fMask rem wMove v) [z] =
      (Nat.choose z 0 : ℤ) * p0 + (Nat.choose z 1 : ℤ) * p1 + (Nat.choose z 2 : ℤ) * p2 := by
    intro z
    unfold lastStepSVec
    change evalPoly (match intIsZero p2 with
      | false => .node (.cons (.leaf p0) (.cons (.leaf p1) (.cons (.leaf p2) .nil)))
      | true => match intIsZero p1 with
        | false => .node (.cons (.leaf p0) (.cons (.leaf p1) .nil))
        | true => match intIsZero p0 with
          | false => .node (.cons (.leaf p0) .nil)
          | true => .node .nil) [z] = _
    cases hp2 : intIsZero p2
    · simp only [evalPoly, evalPolyList]; ring
    · rw [(intIsZero_iff p2).mp hp2]
      cases hp1 : intIsZero p1
      · simp only [evalPoly, evalPolyList]; ring
      · rw [(intIsZero_iff p1).mp hp1]
        cases hp0 : intIsZero p0
        · simp only [evalPoly, evalPolyList]; ring
        · rw [(intIsZero_iff p0).mp hp0]
          simp [evalPoly, evalPolyList]
  -- Now prove `NOp^0, NOp^1, NOp^2, NOp^3 = 0` directly via `svecAdvanceNLockstep`!
  have hv_form : ∃ (c' : ℤ),
      svecEval v mask = (r.1, r.2.1) ∧
      svecEval v fMask = (c', p0) ∧
      ∀ k, k ≠ mask → k ≠ fMask → svecEval v k = (0, 0) := by
    have hsup' : SVecSupport [mask, fMask] v := by rwa [← hsub_eq]
    cases v with
    | nil =>
      refine ⟨0, rfl, rfl, fun _ _ _ => rfl⟩
    | cons j1 c1 b1 tl1 =>
      have h1 := List.pairwise_cons.mp hs
      cases heq1 : Nat.beq j1 mask
      · have hne1 : j1 ≠ mask := natBeq_eq_false_iff.mp heq1
        have hj1_f : j1 = fMask := by
          rcases List.mem_cons.mp (hsup' j1 (by simp [SVec.keys])) with h | h
          · exact (hne1 h).elim
          · exact List.mem_singleton.mp h
        subst j1
        have htl1 : tl1 = .nil := by
          cases tl1 with
          | nil => rfl
          | cons j2 _ _ _ =>
            have hlt2 : fMask < j2 := h1.1 j2 (by simp [SVec.keys])
            have hj2_m := hsup' j2 (by simp [SVec.keys])
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj2_m
            omega
        subst htl1
        have hr_eq : r = (0, 0, .cons fMask c1 b1 .nil) := by simp [r, heq1]
        have hp0_eq : p0 = b1 := by simp [p0, hr_eq, svecGetScore, Nat.beq_refl]
        refine ⟨c1, ?_, ?_, ?_⟩
        · simp [hr_eq, svecEval, svecLookup_eq_zero_of_lt hlt_mf]
        · simp [hp0_eq, svecEval, svecLookup, Nat.beq_refl]
        · intro k _ hkf
          unfold svecEval svecLookup
          have hne : Nat.beq fMask k = false := natBeq_eq_false_iff.mpr (Ne.symm hkf)
          by_cases hlt : k < fMask
          · have hb : Nat.ble (Nat.succ k) fMask = true := Nat.ble_eq.mpr hlt
            simp [hne, hb]
          · have hb : Nat.ble (Nat.succ k) fMask = false := natBle_eq_false_iff.mpr (by omega)
            simp [hne, hb, svecLookup]
      · have hj1_m : j1 = mask := Nat.beq_eq.mp heq1
        subst j1
        have hr_eq : r = (c1, b1, tl1) := by simp [r, Nat.beq_refl]
        have hp0_eq : p0 = (svecEval tl1 fMask).2 := by
          simp only [p0, hr_eq, svecGetScore_eq]
        have htl_sup : ∀ m ∈ tl1.keys, m = fMask := by
          intro m hm
          have hgt := h1.1 m hm
          have hmem := hsup' m (by simp [SVec.keys, hm])
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          omega
        refine ⟨(svecEval tl1 fMask).1, ?_, ?_, ?_⟩
        · simp [hr_eq, svecEval, svecLookup, Nat.beq_refl]
        · rw [svecEval_cons_eq_vecAddAt hs, hp0_eq]
          unfold vecAddAt
          have : fMask ≠ mask := by omega
          simp [this]
        · intro k hkm hkf
          rw [svecEval_cons_eq_vecAddAt hs]
          unfold vecAddAt
          simp only [hkm, ↓reduceIte]
          cases tl1 with
          | nil => rfl
          | cons j2 c2 b2 tl2 =>
            have hj2 : j2 = fMask := htl_sup j2 (by simp [SVec.keys])
            subst j2
            have h2 := List.pairwise_cons.mp h1.2
            have htl2 : tl2 = .nil := by
              cases tl2 with
              | nil => rfl
              | cons j3 _ _ _ =>
                have := h2.1 j3 (by simp [SVec.keys])
                have := htl_sup j3 (by simp [SVec.keys])
                omega
            subst htl2
            unfold svecEval svecLookup
            have hne : Nat.beq fMask k = false := natBeq_eq_false_iff.mpr (Ne.symm hkf)
            by_cases hlt : k < fMask
            · have hb : Nat.ble (Nat.succ k) fMask = true := Nat.ble_eq.mpr hlt
              simp [hne, hb]
            · have hb : Nat.ble (Nat.succ k) fMask = false := natBle_eq_false_iff.mpr (by omega)
              simp [hne, hb, svecLookup]
  -- Now compute `NOp` explicitly via `svecAdvanceNLockstep_filter_eq`:
  have hn1 := svecAdvanceNLockstep_filter_eq spec hvalid mask hs hsup
  let v1 := svecAdvanceNLockstep (buildTrans spec sub) v .nil
  have hn2 := svecAdvanceNLockstep_filter_eq spec hvalid mask hn1.1 hn1.2.1
  let v2 := svecAdvanceNLockstep (buildTrans spec sub) v1 .nil
  have hn3 := svecAdvanceNLockstep_filter_eq spec hvalid mask hn2.1 hn2.2.1
  let v3 := svecAdvanceNLockstep (buildTrans spec sub) v2 .nil
  -- Compute `svecEval v1`, `svecEval v2`, `svecEval v3`:
  have hstep_eval : ∀ (u : SVec), SVecSorted u → SVecSupport sub u →
      (svecEval (svecAdvanceNLockstep (buildTrans spec sub) u .nil) mask = (0, (svecEval u mask).1 * rem)) ∧
      (svecEval (svecAdvanceNLockstep (buildTrans spec sub) u .nil) fMask =
        ((svecEval u mask).1, (svecEval u mask).2 + (svecEval u mask).1 * (rem + wMove))) ∧
      (∀ k, k ≠ mask → k ≠ fMask →
        svecEval (svecAdvanceNLockstep (buildTrans spec sub) u .nil) k = (0, 0)) := by
    intro u hus husup
    have hlock := svecAdvanceNLockstep_sound spec sub (cur := .nil)
      (((ideals_pairwise_and_mem hvalid).1).filter _)
      (by
        intro j hj i hi
        rw [List.mem_filter] at hj ⊢
        have hj_id := ((ideals_pairwise_and_mem hvalid).2 j).mp hj.1
        have hnot : hasBit j i = false := by
          unfold validMoves at hi
          simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hi; exact hi.2.1
        refine ⟨((ideals_pairwise_and_mem hvalid).2 _).mpr (isMaskIdeal_add_validMove hj_id hi),
          submask_trans hj.2 ?_⟩
        rw [submask_iff]; intro x _ hx; rw [hasBit_add_two_pow hnot, hx]; rfl)
      hus husup (by simp [SVecSorted, SVec.keys]) (fun _ h => by simp [SVec.keys] at h)
    -- Extract exact `remainingRank` and `validMoves` from `hts`:
    have hts' : buildTrans spec [mask, fMask] =
        .cons mask rem (.cons fMask wMove .nil) (.cons fMask 0 .nil .nil) := by
      rwa [← hsub_eq]
    unfold buildTrans at hts'
    injection hts' with _ hrem_m hmoves_m hts2
    injection hts2 with _ hrem_f hmoves_f _
    have hvalid_f : validMoves spec.p fMask = [] := by
      cases hv : validMoves spec.p fMask with
      | nil => rfl
      | cons _ _ => rw [hv] at hmoves_f; simp [buildMoves] at hmoves_f
    obtain ⟨i_m, hvalid_m, hadd_m, hw_m⟩ : ∃ i_m, validMoves spec.p mask = [i_m] ∧
        mask + 2 ^ i_m = fMask ∧ moveWeight spec false mask i_m = wMove := by
      cases hv : validMoves spec.p mask with
      | nil => rw [hv] at hmoves_m; simp [buildMoves] at hmoves_m
      | cons i1 r1 =>
        cases r1 with
        | nil =>
          rw [hv] at hmoves_m; unfold buildMoves at hmoves_m
          injection hmoves_m with ha hw _
          exact ⟨i1, rfl, ha, hw⟩
        | cons _ _ => rw [hv] at hmoves_m; simp [buildMoves] at hmoves_m
    -- Now evaluate `hlock.2.2` at `mask`, `fMask`, and `k ∉ {mask, fMask}`!
    have hadd0 : vecAdd (vecShift spec (svecEval u)) (svecEval .nil) = vecShift spec (svecEval u) := by
      ext m <;> simp [vecAdd, svecEval, svecLookup]
    have hplace_eval : vecSub (vecPlace spec false sub (vecShift spec (svecEval u))) (svecEval u) =
        fun k =>
          if k = mask then (0, (svecEval u mask).1 * rem)
          else if k = fMask then ((svecEval u mask).1, (svecEval u mask).2 + (svecEval u mask).1 * (rem + wMove))
          else (0, 0) := by
      rw [hsub_eq]
      unfold vecPlace vecPlaceOne
      simp only [List.foldl_cons, List.foldl_nil, hvalid_m, hvalid_f, hadd_m, hw_m]
      ext k
      · unfold vecSub vecAddAt vecShift
        by_cases hkm : k = mask
        · subst k; have hne : mask ≠ fMask := by omega
          simp [hne]
        · by_cases hkf : k = fMask
          · subst k; simp [hkm]
          · simp [hkm, hkf]
      · unfold vecSub vecAddAt vecShift
        by_cases hkm : k = mask
        · subst k; have hne : mask ≠ fMask := by omega
          simp [hne, hrem_m]
        · by_cases hkf : k = fMask
          · subst k; simp [hkm, hrem_m, hrem_f]; ring
          · have hu0 : svecEval u k = (0, 0) := by
              by_contra hne
              have hmem : k ∈ u.keys := by
                by_contra hnot
                have h0 : ∀ w : SVec, k ∉ w.keys → svecLookup k w = (0, 0) := by
                  intro w; induction w with
                  | nil => intro _; rfl
                  | cons j c b tl ihw =>
                    intro hnw; simp only [SVec.keys, List.mem_cons, not_or] at hnw
                    unfold svecLookup
                    have hne' : Nat.beq j k = false := natBeq_eq_false_iff.mpr (Ne.symm hnw.1)
                    simp only [hne']
                    cases Nat.ble (Nat.succ k) j
                    · exact ihw hnw.2
                    · rfl
                exact hne (h0 u hnot)
              have hksub := husup k hmem
              rw [hsub_eq] at hksub
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hksub
              rcases hksub with h1 | h2
              · exact hkm h1
              · exact hkf h2
            simp [hkm, hkf, hu0]
    have hneq_mf : fMask ≠ mask := by omega
    rw [hlock.2.2, hadd0, hplace_eval]
    exact ⟨by simp, by simp [hneq_mf], fun k hkm hkf => by simp [hkm, hkf]⟩
  obtain ⟨c', hvm, hvf, _⟩ := hv_form
  have hs1 := hstep_eval v hs hsup
  have hs2 := hstep_eval v1 hn1.1 hn1.2.1
  have hs3 := hstep_eval v2 hn2.1 hn2.2.1
  have hnilp3 : (NOp spec (ideals spec.p))^[3] (svecEval v) = vecZero := by
    have h3 : (NOp spec (ideals spec.p))^[3] (svecEval v) = svecEval v3 := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [← hn1.2.2, ← hn2.2.2, ← hn3.2.2]
    rw [h3]
    ext k
    · by_cases hkm : k = mask
      · subst k; rw [hs3.1, hs2.1]; simp [vecZero]
      · by_cases hkf : k = fMask
        · subst k; rw [hs3.2.1, hs2.1]; simp [vecZero]
        · rw [hs3.2.2 k hkm hkf]; rfl
    · by_cases hkm : k = mask
      · subst k; rw [hs3.1, hs2.1]; simp [vecZero]
      · by_cases hkf : k = fMask
        · subst k; rw [hs3.2.1, hs2.1, hs1.1]; simp [vecZero]
        · rw [hs3.2.2 k hkm hkf]; rfl
  refine ⟨hdepth, fun z => ?_⟩
  rw [heval_p z, KOp_iterate_eq_vecBinomSum spec (ideals spec.p) hnilp3 z]
  have hlist3 : (List.range 3).map (fun i => (NOp spec (ideals spec.p))^[i] (svecEval v)) =
      [svecEval v, svecEval v1, svecEval v2] := by
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil, Function.iterate_zero_apply, Function.iterate_succ_apply']
    rw [hn2.2.2, hn1.2.2]
  rw [hlist3]
  simp only [vecBinomSum, vecAdd, vecSmul, vecZero, add_zero]
  rw [hvf, hs1.2.1, hs2.2.1, hs1.1, hvm]
  simp only [p1, p2, int_add_eq, int_mul_eq]
  ring

lemma expandLastStep_sound (spec : ScoreSpec)
    (hvalid : ∀ i : ℕ, i < spec.p.length → ∀ k : ℕ, hasBit (getNat spec.p i) k = true → k < i)
    {mask : ℕ} {rem wMove : ℤ}
    (hts : buildTrans spec ((ideals spec.p).filter fun j => submask spec.p.length mask j) =
      .cons mask rem (.cons (fullMask spec.p.length) wMove .nil)
        (.cons (fullMask spec.p.length) 0 .nil .nil)) :
    let sub := (ideals spec.p).filter fun j => submask spec.p.length mask j
    ∀ {d : ℕ} {st : StatePoly},
      PolyTreeDepth d st → StatePolySorted st → StatePolySupport sub st →
      PolyTreeDepth (d + 1) (expandLastStep mask (fullMask spec.p.length) rem wMove st) ∧
      ∀ (zs : List ℕ) (z : ℕ), zs.length = d →
        evalPoly (expandLastStep mask (fullMask spec.p.length) rem wMove st) (zs ++ [z]) =
          ((KOp spec (ideals spec.p))^[z] (evalStatePoly st zs) (fullMask spec.p.length)).2 := by
  intro sub d
  induction d with
  | zero =>
    intro st hd hsort hsup
    cases hd; cases hsort with | leaf hs => cases hsup with | leaf hsp =>
    have h1 := lastStepSVec_sound spec hvalid hts hs hsp
    refine ⟨h1.1, fun zs z hlen => ?_⟩
    cases zs with
    | cons _ _ => simp at hlen
    | nil => exact h1.2 z
  | succ d ih =>
    intro st hd hsort hsup
    cases hd with | node hcs =>
    cases hsort with | node hs_cs =>
    cases hsup with | node hsp_cs =>
    have hlist : ∀ (xs : StatePolyL),
        (∀ x, PolyList.Mem x xs → PolyTreeDepth d x) →
        (∀ x, PolyList.Mem x xs → StatePolySorted x) →
        (∀ x, PolyList.Mem x xs → StatePolySupport sub x) →
        (∀ c, PolyList.Mem c (expandLastStepList mask (fullMask spec.p.length) rem wMove xs) →
          PolyTreeDepth (d + 1) c) ∧
        ∀ (k z0 z : ℕ) (zs : List ℕ), zs.length = d →
          evalPolyList k (expandLastStepList mask (fullMask spec.p.length) rem wMove xs) z0 (zs ++ [z]) =
            ((KOp spec (ideals spec.p))^[z] (evalStatePolyList k xs z0 zs) (fullMask spec.p.length)).2 := by
      intro xs
      induction xs using PolyList.ind with
      | nil =>
        intro _ _ _
        refine ⟨fun _ h => (by cases h), fun _ _ z _ _ => ?_⟩
        simp only [expandLastStepList, evalPolyList, evalStatePolyList,
          ((KOp_linear spec (ideals spec.p)).iterate z).map_zero]; rfl
      | cons a as iha =>
        intro h1 h2 h3
        have hA := ih (h1 a (.head _)) (h2 a (.head _)) (h3 a (.head _))
        have hAs := iha (fun x hx => h1 x (.tail hx))
          (fun x hx => h2 x (.tail hx)) (fun x hx => h3 x (.tail hx))
        refine ⟨fun c hc => ?_, fun k z0 z zs hlen => ?_⟩
        · unfold expandLastStepList at hc
          cases hc with
          | head => exact hA.1
          | tail hc' => exact hAs.1 c hc'
        · simp only [expandLastStepList, evalPolyList, evalStatePolyList]
          rw [((KOp_linear spec (ideals spec.p)).iterate z).1,
            ((KOp_linear spec (ideals spec.p)).iterate z).2]
          simp only [vecAdd, vecSmul, hA.2 zs z hlen, hAs.2 (k + 1) z0 z zs hlen]
    have hr := hlist _ hcs hs_cs hsp_cs
    refine ⟨PolyTreeDepth.node hr.1, fun zs z hlen => ?_⟩
    cases zs with
    | nil => simp at hlen
    | cons z0 zs =>
      simp only [List.cons_append, expandLastStep, evalPoly]
      exact hr.2 0 z0 z zs (by simpa using hlen)

/-- Apply a sequence of `(nextMask, z)` deadline steps to a state vector `v`. -/
def applySteps (spec : ScoreSpec) (its : List ℕ) : List (ℕ × ℕ) → Vec → Vec
  | [], v => v
  | (aMask, z) :: rest, v =>
    applySteps spec its rest (vecFilter spec.p.length aMask ((KOp spec its)^[z] v))

/-- Valid deadline-order step sequence from `cur` to `fullMask p.length` respecting restriction `r`. -/
def ValidDeadlinePath (p : List ℕ) (r : ℤ) : ℕ → List (ℕ × ℕ) → Prop
  | cur, [] => cur = fullMask p.length
  | cur, (aMask, z) :: rest =>
    cur ≠ fullMask p.length ∧
    aMask ∈ nextMasks p cur ∧
    ((cur : ℤ) ≤ r → z = 0) ∧
    ValidDeadlinePath p r aMask rest

/-- Soundness of `checkOrderTreeAux`: for any valid deadline-step sequence from `mask` to `fullMask`
    respecting restriction `r`, `checkOrderTreeAux = true` certifies strict positivity of the final
    `(fullMask, score)` entry! -/
theorem checkOrderTreeAux_sound (spec : ScoreSpec)
    (hvalid : ∀ i : ℕ, i < spec.p.length → ∀ k : ℕ, hasBit (getNat spec.p i) k = true → k < i)
    (r : ℤ) (fuel : ℕ) :
    ∀ (tree : OrderTree) {d mask : ℕ} {st : StatePoly},
      PolyTreeDepth d st → StatePolySorted st →
      StatePolySupport ((ideals spec.p).filter fun j => submask spec.p.length mask j) st →
      checkOrderTreeAux spec.p spec.p.length (fullMask spec.p.length)
        (buildTrans spec ((ideals spec.p).filter fun j => submask spec.p.length mask j))
        r fuel mask st tree = true →
      ∀ (zs_prev : List ℕ) (steps : List (ℕ × ℕ)),
        zs_prev.length = d →
        ValidDeadlinePath spec.p r mask steps →
        0 < (applySteps spec (ideals spec.p) steps (evalStatePoly st zs_prev) (fullMask spec.p.length)).2 := by
  let w := spec.p.length
  let fMask := fullMask w
  let its := ideals spec.p
  have hmain : ∀ (tree : OrderTree),
      (∀ {d mask : ℕ} {st : StatePoly},
        PolyTreeDepth d st → StatePolySorted st →
        StatePolySupport (its.filter fun j => submask w mask j) st →
        checkOrderTreeAux spec.p w fMask
          (buildTrans spec (its.filter fun j => submask w mask j))
          r fuel mask st tree = true →
        ∀ (zs_prev : List ℕ) (steps : List (ℕ × ℕ)),
          zs_prev.length = d →
          ValidDeadlinePath spec.p r mask steps →
          0 < (applySteps spec its steps (evalStatePoly st zs_prev) fMask).2) := by
    intro tree
    refine OrderTree.rec
      (motive_1 := fun t =>
        ∀ {d mask : ℕ} {st : StatePoly},
          PolyTreeDepth d st → StatePolySorted st →
          StatePolySupport (its.filter fun j => submask w mask j) st →
          checkOrderTreeAux spec.p w fMask
            (buildTrans spec (its.filter fun j => submask w mask j))
            r fuel mask st t = true →
          ∀ (zs_prev : List ℕ) (steps : List (ℕ × ℕ)),
            zs_prev.length = d →
            ValidDeadlinePath spec.p r mask steps →
            0 < (applySteps spec its steps (evalStatePoly st zs_prev) fMask).2)
      (motive_2 := fun cs =>
        ∀ (c : OrderTree), OrderList.Mem c cs →
          ∀ {d mask : ℕ} {st : StatePoly},
            PolyTreeDepth d st → StatePolySorted st →
            StatePolySupport (its.filter fun j => submask w mask j) st →
            checkOrderTreeAux spec.p w fMask
              (buildTrans spec (its.filter fun j => submask w mask j))
              r fuel mask st c = true →
            ∀ (zs_prev : List ℕ) (steps : List (ℕ × ℕ)),
              zs_prev.length = d →
              ValidDeadlinePath spec.p r mask steps →
              0 < (applySteps spec its steps (evalStatePoly st zs_prev) fMask).2)
      ?_ ?_ ?_ ?_ tree
    · -- `.done pt`:
      intro pt d mask st hd _ _ hchk zs_prev steps hlen hpath
      unfold checkOrderTreeAux at hchk
      cases hfull : Nat.beq mask fMask
      · simp [hfull] at hchk
      · simp only [hfull] at hchk
        have hmeq : mask = fMask := Nat.beq_eq.mp hfull
        cases steps with
        | nil =>
          have hpos := checkPosTree_sound pt (hd.map (svecGetScore mask)) hchk zs_prev hlen
          rw [evalPoly_map_getScore mask hd zs_prev, hmeq] at hpos
          exact hpos
        | cons step rest => exact (hpath.1 hmeq).elim
    · -- `.branch children`:
      intro children ih d mask st hd hs hsp hchk zs_prev steps hlen hpath
      unfold checkOrderTreeAux at hchk
      cases hfull : Nat.beq mask fMask
      · simp only [hfull] at hchk
        cases steps with
        | nil =>
          have : mask = fMask := hpath
          exact absurd (Nat.beq_eq.mpr this) (by rw [hfull]; decide)
        | cons step rest =>
          rcases step with ⟨aMask, z⟩
          rcases hpath with ⟨_, ha_mem, hz_restr, hpath_rest⟩
          -- Helper for the general branch case (`checkOrderTreeList`):
          have hgeneral :
              (match Nat.beq children.length (nextMasks spec.p mask).length with
              | false => false
              | true =>
                match intLtNat r mask with
                | true =>
                  match expandCheckStatePoly (buildTrans spec (its.filter fun j => submask w mask j)) fuel st with
                  | none => false
                  | some st' => checkOrderTreeList spec.p w fMask
                      (buildTrans spec (its.filter fun j => submask w mask j)) r fuel st'
                      (nextMasks spec.p mask) children
                | false => checkOrderTreeList spec.p w fMask
                    (buildTrans spec (its.filter fun j => submask w mask j)) r fuel st
                    (nextMasks spec.p mask) children) = true →
              0 < (applySteps spec its ((aMask, z) :: rest) (evalStatePoly st zs_prev) fMask).2 := by
            intro hchk_gen
            have hex_child : ∀ (st' : StatePoly) (ns : List ℕ) (cs : OrderList),
                checkOrderTreeList spec.p w fMask
                  (buildTrans spec (its.filter fun j => submask w mask j)) r fuel st' ns cs = true →
                aMask ∈ ns →
                ∃ c, OrderList.Mem c cs ∧
                  checkOrderTreeAux spec.p w fMask
                    (filterTrans w aMask (buildTrans spec (its.filter fun j => submask w mask j)))
                    r fuel aMask (st'.map (svecFilter w aMask)) c = true := by
              intro st' ns
              induction ns with
              | nil => intro _ _ h; simp at h
              | cons n ns ihn =>
                intro cs hc hmem
                cases cs with
                | nil => simp [checkOrderTreeList] at hc
                | cons c cs =>
                  unfold checkOrderTreeList at hc
                  cases h1 : checkOrderTreeAux spec.p w fMask
                      (filterTrans w n (buildTrans spec (its.filter fun j => submask w mask j)))
                      r fuel n (st'.map (svecFilter w n)) c
                  · simp [h1] at hc
                  · simp only [h1] at hc
                    rcases List.mem_cons.mp hmem with rfl | hmem'
                    · exact ⟨c, .head _, h1⟩
                    · obtain ⟨c', hc', hok'⟩ := ihn cs hc hmem'
                      exact ⟨c', .tail hc', hok'⟩
            -- `submask w mask aMask` holds since `aMask ∈ nextMasks spec.p mask`:
            have hma_sub : submask w mask aMask = true := by
              unfold nextMasks validMoves at ha_mem
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha_mem
              simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hi
              rw [submask_iff]; intro k _ hk; rw [hasBit_add_two_pow hi.2.1, hk]; rfl
            have hfilter_eq : (its.filter fun j => submask w mask j).filter (fun j => submask w aMask j) =
                its.filter (fun j => submask w aMask j) := by
              rw [List.filter_filter]
              refine List.filter_congr fun j _ => ?_
              cases ha : submask w aMask j
              · simp
              · simp [submask_trans hma_sub ha]
            cases hlen_ok : Nat.beq children.length (nextMasks spec.p mask).length
            · simp [hlen_ok] at hchk_gen
            · simp only [hlen_ok] at hchk_gen
              cases hfree : intLtNat r mask
              · simp only [hfree] at hchk_gen
                obtain ⟨child, hchild_mem, hchild_chk⟩ := hex_child st _ _ hchk_gen ha_mem
                rw [filterTrans_buildTrans, hfilter_eq] at hchild_chk
                have hnotlt : ¬ r < (mask : ℤ) := fun h => by
                  have := (intLtNat_iff r mask).mpr h; rw [hfree] at this; simp at this
                have hz0 : z = 0 := hz_restr (not_lt.mp hnotlt)
                rw [hz0]
                have hfil := evalStatePoly_map_filter (its.filter fun j => submask w mask j) w aMask hd hs hsp
                rw [hfilter_eq] at hfil
                have hchild_res := ih child hchild_mem (hd.map (svecFilter w aMask))
                  hfil.1 hfil.2.1 hchild_chk zs_prev rest hlen hpath_rest
                rw [hfil.2.2 zs_prev] at hchild_res
                simpa [applySteps] using hchild_res
              · simp only [hfree] at hchk_gen
                cases hexp_res : expandCheckStatePoly
                    (buildTrans spec (its.filter fun j => submask w mask j)) fuel st with
                | none => rw [hexp_res] at hchk_gen; simp at hchk_gen
                | some st' =>
                  rw [hexp_res] at hchk_gen
                  obtain ⟨child, hchild_mem, hchild_chk⟩ := hex_child st' _ _ hchk_gen ha_mem
                  rw [filterTrans_buildTrans, hfilter_eq] at hchild_chk
                  have hexp := expandCheckStatePoly_sound spec hvalid mask fuel hd hs hsp hexp_res
                  have hfil := evalStatePoly_map_filter (its.filter fun j => submask w mask j) w aMask
                    hexp.1 hexp.2.1 hexp.2.2.1
                  rw [hfilter_eq] at hfil
                  have hchild_res := ih child hchild_mem (hexp.1.map (svecFilter w aMask))
                    hfil.1 hfil.2.1 hchild_chk (zs_prev ++ [z]) rest (by simp [hlen]) hpath_rest
                  rw [hfil.2.2 (zs_prev ++ [z]), hexp.2.2.2 zs_prev z hlen] at hchild_res
                  exact hchild_res
          -- Split on whether `checkOrderTreeAux` took the closed-form penultimate shortcut!
          cases hnexts : nextMasks spec.p mask with
          | nil => rw [hnexts] at ha_mem; simp at ha_mem
          | cons a1 as1 =>
            cases as1 with
            | cons a2 as2 =>
              rw [hnexts] at hchk; dsimp only at hchk
              exact hgeneral (by rw [hnexts]; exact hchk)
            | nil =>
              cases children with
              | nil =>
                rw [hnexts] at hchk; dsimp only at hchk
                exact hgeneral (by rw [hnexts]; exact hchk)
              | cons c1 cs1 =>
                cases c1 with
                | branch _ =>
                  rw [hnexts] at hchk; dsimp only at hchk
                  exact hgeneral (by rw [hnexts]; exact hchk)
                | done pt =>
                  cases cs1 with
                  | cons _ _ =>
                    rw [hnexts] at hchk; dsimp only at hchk
                    exact hgeneral (by rw [hnexts]; exact hchk)
                  | nil =>
                    -- Penultimate closed-form shortcut! `nextMasks = [a1]`, `children = [done pt]`:
                    rw [hnexts] at hchk ha_mem; dsimp only at hchk
                    have ha_eq : aMask = a1 := List.mem_singleton.mp ha_mem
                    subst ha_eq
                    cases ha_full : Nat.beq aMask fMask
                    · simp [ha_full] at hchk
                    · simp only [ha_full] at hchk
                      have haf : aMask = fMask := Nat.beq_eq.mp ha_full
                      subst haf
                      cases rest with
                      | cons _ _ => exact (hpath_rest.1 rfl).elim
                      | nil =>
                        have hfil_f : ∀ v : Vec, (vecFilter spec.p.length fMask v fMask).2 = (v fMask).2 := fun v => by
                          simp [vecFilter, submask_refl]
                        simp only [applySteps, hfil_f]
                        cases hfree : intLtNat r mask
                        · simp only [hfree] at hchk
                          have hnotlt : ¬ r < (mask : ℤ) := fun h => by
                            have := (intLtNat_iff r mask).mpr h; rw [hfree] at this; simp at this
                          have hz0 : z = 0 := hz_restr (not_lt.mp hnotlt)
                          rw [hz0, Function.iterate_zero_apply]
                          have hpos := checkPosTree_sound pt (hd.map (svecGetScore fMask)) hchk zs_prev hlen
                          rwa [evalPoly_map_getScore fMask hd zs_prev] at hpos
                        · simp only [hfree] at hchk
                          -- Check whether `buildTrans` matched the 2-ideal closed form or fallback:
                          have hfallback :
                              (match expandCheckStatePoly (buildTrans spec (its.filter fun j => submask w mask j)) fuel st with
                              | none => false
                              | some st' => checkPosTree pt (st'.map (svecGetScore fMask))) = true →
                              0 < ((KOp spec its)^[z] (evalStatePoly st zs_prev) fMask).2 := by
                            intro hfb
                            cases hexp_res : expandCheckStatePoly
                                (buildTrans spec (its.filter fun j => submask w mask j)) fuel st with
                            | none => rw [hexp_res] at hfb; simp at hfb
                            | some st' =>
                              rw [hexp_res] at hfb
                              have hexp := expandCheckStatePoly_sound spec hvalid mask fuel hd hs hsp hexp_res
                              have hpos := checkPosTree_sound pt (hexp.1.map (svecGetScore fMask)) hfb
                                (zs_prev ++ [z]) (by simp [hlen])
                              rwa [evalPoly_map_getScore fMask hexp.1, hexp.2.2.2 zs_prev z hlen] at hpos
                          cases hts_eq : buildTrans spec (its.filter fun j => submask w mask j) with
                          | nil =>
                            rw [hts_eq] at hchk; dsimp only at hchk
                            exact hfallback (by rw [hts_eq]; exact hchk)
                          | cons jm rem ms ts2 =>
                            cases ms with
                            | nil =>
                              rw [hts_eq] at hchk; dsimp only at hchk
                              exact hfallback (by rw [hts_eq]; exact hchk)
                            | cons jf wMove ms2 =>
                              cases ms2 with
                              | cons _ _ _ =>
                                rw [hts_eq] at hchk; dsimp only at hchk
                                exact hfallback (by rw [hts_eq]; exact hchk)
                              | nil =>
                                cases ts2 with
                                | nil =>
                                  rw [hts_eq] at hchk; dsimp only at hchk
                                  exact hfallback (by rw [hts_eq]; exact hchk)
                                | cons jf2 rem2 ms3 ts3 =>
                                  cases rem2 with
                                  | negSucc _ =>
                                    rw [hts_eq] at hchk
                                    exact hfallback (by rw [hts_eq]; exact hchk)
                                  | ofNat n2 =>
                                    cases n2 with
                                    | succ _ =>
                                      rw [hts_eq] at hchk
                                      exact hfallback (by rw [hts_eq]; exact hchk)
                                    | zero =>
                                      cases ms3 with
                                      | cons _ _ _ =>
                                        rw [hts_eq] at hchk
                                        exact hfallback (by rw [hts_eq]; exact hchk)
                                      | nil =>
                                        cases ts3 with
                                        | cons _ _ _ _ =>
                                          rw [hts_eq] at hchk
                                          exact hfallback (by rw [hts_eq]; exact hchk)
                                        | nil =>
                                          change buildTrans spec (its.filter fun j => submask w mask j) =
                                            .cons jm rem (.cons jf wMove .nil) (.cons jf2 0 .nil .nil) at hts_eq
                                          rw [hts_eq] at hchk
                                          cases h1 : Nat.beq jm mask
                                          · simp [h1] at hchk
                                          · cases h2 : Nat.beq jf fMask
                                            · simp [h1, h2] at hchk
                                            · cases h3 : Nat.beq jf2 fMask
                                              · simp [h1, h2, h3] at hchk
                                              · have hjm : jm = mask := Nat.beq_eq.mp h1
                                                have hjf : jf = fMask := Nat.beq_eq.mp h2
                                                have hjf2 : jf2 = fMask := Nat.beq_eq.mp h3
                                                subst hjm; subst hjf; subst hjf2
                                                have hchk' : checkPosTree pt (expandLastStep jm fMask rem wMove st) = true := by
                                                  simpa [Nat.beq_refl] using hchk
                                                have hls := expandLastStep_sound spec hvalid hts_eq hd hs hsp
                                                have hpos := checkPosTree_sound pt hls.1 hchk' (zs_prev ++ [z]) (by simp [hlen])
                                                rwa [hls.2 zs_prev z hlen] at hpos
      · simp [hfull] at hchk
    · -- `OrderList.nil`:
      intro c hc; cases hc
    · -- `OrderList.cons hd tl`:
      intro hd tl ihhd ihtl c hc
      cases hc with
      | head => exact ihhd
      | tail hc' => exact ihtl c hc'
  exact hmain

/-- Corollary: `checkRowCert p mode r z tree = true` implies strict positivity of
    `applySteps` from `svecInit` for every valid deadline-order step sequence! -/
theorem checkRowCert_applySteps_pos {p : List ℕ} {mode : RowMode} {r : ℤ} {z : List ℕ}
    {tree : OrderTree}
    (hvalid : ∀ i : ℕ, i < p.length → ∀ k : ℕ, hasBit (getNat p i) k = true → k < i)
    (hcert : checkRowCert p mode r z tree = true)
    {steps : List (ℕ × ℕ)} (hpath : ValidDeadlinePath p r 0 steps) :
    0 < (applySteps (formSpec p mode z) (ideals p) steps
      (svecEval (svecInit (formSpec p mode z) (ideals p))) (fullMask p.length)).2 := by
  let spec := formSpec p mode z
  have hspec_p : spec.p = p := by cases mode <;> rfl
  have hvalid' : ∀ i : ℕ, i < spec.p.length → ∀ k : ℕ, hasBit (getNat spec.p i) k = true → k < i := by
    simpa [hspec_p] using hvalid
  have h0_mem : 0 ∈ ideals spec.p :=
    ((ideals_pairwise_and_mem hvalid').2 0).mpr
      ⟨fun k hk => by simp [hasBit_zero] at hk, fun k _ hk => by simp [hasBit_zero] at hk⟩
  have hinit_all := svecPlaceInit_sound spec hvalid' (ideals spec.p)
    (acc := .cons 0 1 spec.base .nil) (fun _ h => h)
    (by simp [SVecSorted, SVec.keys])
    (fun j hj => by simp [SVec.keys] at hj; subst hj; exact h0_mem)
  have hfilter0 : (ideals spec.p).filter (fun j => submask spec.p.length 0 j) = ideals spec.p := by
    refine List.filter_eq_self.mpr fun j _ => ?_
    rw [submask_iff]; intro i _ hi; simp [hasBit_zero] at hi
  have hchk : checkOrderTreeAux spec.p spec.p.length (fullMask spec.p.length)
      (buildTrans spec ((ideals spec.p).filter fun j => submask spec.p.length 0 j))
      r (spec.p.length + 2) 0 (PolyTree.leaf (svecInit spec (ideals spec.p))) tree = true := by
    rw [hfilter0]
    simpa [checkRowCert, spec, hspec_p] using hcert
  have hpath' : ValidDeadlinePath spec.p r 0 steps := by simpa [hspec_p] using hpath
  have hres := checkOrderTreeAux_sound spec hvalid' r (spec.p.length + 2) tree
    (PolyTreeDepth.leaf _) (StatePolySorted.leaf hinit_all.1)
    (StatePolySupport.leaf (by rw [hfilter0]; exact hinit_all.2.1))
    hchk [] steps rfl hpath'
  simpa [spec, hspec_p, evalStatePoly, svecInit] using hres

end BitmaskAndSVec

end PosetNeighbors0311
