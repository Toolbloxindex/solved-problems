import Lean

/-! Standalone kernel replay of the exponent-43 and exponent-45 rays.
Uses only Lean's bundled libraries. Written with AI assistance, machine-reviewed only. -/
namespace SevenRays

structure Mat where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

namespace Mat

def mul (X Y : Mat) : Mat :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩
def one : Mat := ⟨1, 0, 0, 1⟩
def tr (X : Mat) : Mat := ⟨X.a, X.c, X.b, X.d⟩
def digit (x : Nat) : Mat := ⟨x, 1, 1, 0⟩

theorem assoc (X Y Z : Mat) : mul (mul X Y) Z = mul X (mul Y Z) := by
  cases X; cases Y; cases Z
  simp only [mul]
  congr 1 <;> grind
@[simp] theorem one_mul (X : Mat) : mul one X = X := by cases X; simp [mul, one]
@[simp] theorem mul_one (X : Mat) : mul X one = X := by cases X; simp [mul, one]
@[simp] theorem tr_one : tr one = one := rfl
@[simp] theorem tr_digit (x : Nat) : tr (digit x) = digit x := rfl
theorem tr_mul (X Y : Mat) : tr (mul X Y) = mul (tr Y) (tr X) := by
  cases X; cases Y
  simp only [mul, tr]
  congr 1 <;> grind

-- The (1,1)-entry of the folded matrix; x+1 is the old final digit.
theorem seam (U : Mat) (x : Nat) :
    (mul (mul (mul U (digit (x+2))) (digit x)) (tr U)).a =
      (mul U (digit (x+1))).a ^ 2 := by
  cases U
  simp only [mul, digit, tr, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  grind
end Mat

def word : List Nat → Mat
  | [] => Mat.one
  | a :: w => Mat.mul (Mat.digit a) (word w)

theorem word_append (u v : List Nat) : word (u ++ v) = Mat.mul (word u) (word v) := by
  induction u with
  | nil => simp [word]
  | cons d u ih => simp only [List.cons_append, word, ih, Mat.assoc]

@[simp] theorem word_one (x : Nat) : word [x] = Mat.digit x := by simp [word]

theorem word_reverse (w : List Nat) : word w.reverse = (word w).tr := by
  induction w with
  | nil => rfl
  | cons d u ih => simp [List.reverse_cons, word_append, ih, word, Mat.tr_mul]

abbrev den (w : List Nat) := (word w).a
abbrev num (w : List Nat) := (word w).c

@[simp] theorem den_cons (d : Nat) (w : List Nat) : den (d :: w) = d * den w + num w := by
  change (Mat.mul (Mat.digit d) (word w)).a = _
  simp [Mat.mul, Mat.digit]
@[simp] theorem num_cons (d : Nat) (w : List Nat) : num (d :: w) = den w := by
  change (Mat.mul (Mat.digit d) (word w)).c = _
  simp [Mat.mul, Mat.digit]

def Digits (w : List Nat) : Prop := ∀ d ∈ w, 1 ≤ d ∧ d ≤ 5

theorem digits_cons {a : Nat} {w : List Nat} : Digits (a :: w) ↔ (1 ≤ a ∧ a ≤ 5) ∧ Digits w := by
  simp [Digits]

theorem digits_append {u v : List Nat} : Digits (u ++ v) ↔ Digits u ∧ Digits v := by
  constructor
  · intro h
    exact ⟨fun d hd => h d (List.mem_append_left _ hd),
      fun d hd => h d (List.mem_append_right _ hd)⟩
  · rintro ⟨hu, hv⟩ d hd
    rcases List.mem_append.mp hd with h | h
    · exact hu _ h
    · exact hv _ h

theorem den_pos (w : List Nat) (h : Digits w) : 0 < den w := by
  induction w with
  | nil => decide
  | cons d u ih =>
    obtain ⟨hd, hu⟩ := digits_cons.mp h
    have hmul := Nat.mul_pos (show d > 0 by omega) (ih hu)
    simp only [den_cons]
    omega

theorem num_lt_den (v : List Nat) (x : Nat) (hx : 2 ≤ x) (h : Digits (v ++ [x])) :
    num (v ++ [x]) < den (v ++ [x]) := by
  cases v with
  | nil => simp only [List.nil_append]; change 1 < x * 1 + 0; omega
  | cons d u =>
    simp only [List.cons_append, den_cons, num_cons]
    have ⟨hd, ht⟩ := digits_cons.mp h
    have hmul : den (u ++ [x]) ≤ d * den (u ++ [x]) := by
      simpa using Nat.mul_le_mul_right (den (u ++ [x])) hd.1
    have hnum : 0 < num (u ++ [x]) := by
      cases u with
      | nil => change 0 < 1; decide
      | cons e us =>
        simp only [List.cons_append, num_cons]
        exact den_pos _ (digits_cons.mp ht).2
    omega

theorem gcd_word (w : List Nat) : (num w).gcd (den w) = 1 := by
  induction w with
  | nil => decide
  | cons d u ih =>
    simp only [den_cons, num_cons]
    rw [Nat.gcd_rec (den u), Nat.mul_comm d, Nat.mul_add_mod,
      ← Nat.gcd_rec (den u), Nat.gcd_comm (den u) (num u)]
    exact ih

-- Quotient/remainder Euclid, in the ordinary canonical convention.
def euclid (q a : Nat) : List Nat :=
  if _ha : a = 0 then [] else q / a :: euclid a (q % a)
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _ha)

theorem euclid_word (v : List Nat) (x : Nat) (hx : 2 ≤ x) (h : Digits (v ++ [x])) :
    euclid (den (v ++ [x])) (num (v ++ [x])) = v ++ [x] := by
  induction v with
  | nil =>
    change euclid (x * 1 + 0) 1 = [x]
    simp only [Nat.mul_one, Nat.add_zero]
    rw [euclid, dite_eq_right (by decide : (1 : Nat) ≠ 0), Nat.div_one, Nat.mod_one, euclid]
    rfl
  | cons d v ih =>
    have ht : Digits (v ++ [x]) := (digits_cons.mp h).2
    have hq : 0 < den (v ++ [x]) := den_pos _ ht
    have hlt := num_lt_den v x hx ht
    simp only [List.cons_append, den_cons, num_cons]
    -- Unfold Euclid only at the outermost call.
    rw [euclid, dite_eq_right (Nat.ne_of_gt hq), Nat.mul_comm d,
      Nat.mul_add_div hq, Nat.div_eq_of_lt hlt, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, ih ht]

-- The two endpoints are explicit in this presentation of the word, so it
-- has length at least two. In particular the final digit is canonical.
def S1 (w : List Nat) : Prop :=
  ∃ f x : Nat, ∃ m : List Nat,
    w = f :: (m ++ [x]) ∧ 2 ≤ f ∧ f ≤ 4 ∧ 2 ≤ x ∧ x ≤ 4 ∧ Digits m

-- Direct interface to length, membership, and endpoints (fidelity check).
theorem s1_spec {w : List Nat} (h : S1 w) :
    2 ≤ w.length ∧ Digits w ∧
      ∃ f x : Nat, w.head? = some f ∧ w.getLast? = some x ∧
        2 ≤ f ∧ f ≤ 4 ∧ 2 ≤ x ∧ x ≤ 4 := by
  obtain ⟨f, x, m, rfl, hf, hf', hx, hx', hm⟩ := h
  refine ⟨by simp, ?_, f, x, rfl, List.getLast?_concat (l := f :: m), hf, hf', hx, hx'⟩
  exact digits_cons.mpr ⟨by omega, digits_append.mpr ⟨hm, by simp [Digits]; omega⟩⟩

theorem s1_square {w : List Nat} (h : S1 w) : ∃ v, S1 v ∧ den v = den w ^ 2 := by
  obtain ⟨f, x, m, rfl, hf, hf', hx, hx', hm⟩ := h
  let u := f :: m
  let v := u ++ [x+1, x-1] ++ u.reverse
  refine ⟨v, ?_, ?_⟩
  · refine ⟨f, f, m ++ [x+1, x-1] ++ m.reverse, ?_, hf, hf', hf, hf', ?_⟩
    · simp [v, u, List.reverse_cons, List.append_assoc]
    · have hre : Digits m.reverse := by simpa [Digits] using hm
      have hseam : Digits [x+1,x-1] := by simp [Digits]; omega
      exact digits_append.mpr ⟨digits_append.mpr ⟨hm, hseam⟩, hre⟩
  · have hplus : x + 1 = (x - 1) + 2 := by omega
    have hlast : x = (x - 1) + 1 := by omega
    change den v = den (u ++ [x]) ^ 2
    change (word ((u ++ [x+1,x-1]) ++ u.reverse)).a = (word (u ++ [x])).a ^ 2
    rw [word_append, word_append, word_reverse, hplus]
    have hp : word [x - 1 + 2, x - 1] =
        Mat.mul (Mat.digit (x - 1 + 2)) (Mat.digit (x - 1)) := by simp [word]
    rw [hp, ← Mat.assoc, word_append, word_one]
    rw [congrArg Mat.digit hlast]
    exact Mat.seam (word u) (x-1)

theorem as_fraction {w : List Nat} (h : S1 w) :
    0 < num w ∧ num w < den w ∧ (num w).gcd (den w) = 1 ∧ S1 (euclid (den w) (num w)) := by
  obtain ⟨f, x, m, rfl, hf, hf', hx, hx', hm⟩ := h
  have ht : Digits (m ++ [x]) := digits_append.mpr ⟨hm, by simp [Digits]; omega⟩
  have hw : Digits ((f :: m) ++ [x]) := digits_cons.mpr ⟨by omega, ht⟩
  refine ⟨by simpa only [num_cons] using den_pos _ ht, num_lt_den (f::m) x hx hw, gcd_word _, ?_⟩
  rw [show f :: (m ++ [x]) = (f :: m) ++ [x] from rfl, euclid_word (f::m) x hx hw]
  exact ⟨f, x, m, rfl, hf, hf', hx, hx', hm⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def seed43 : List Nat :=
  [3, 5, 1, 1, 2, 1, 1, 2, 4, 4, 2, 1, 1, 1, 1, 1, 1, 5, 2, 1, 1, 3,
   1, 1, 3, 1, 3, 1, 1, 2, 1, 2, 5, 1, 5, 1, 1, 1, 4, 5, 2, 5, 1, 2,
   4, 5, 1, 1, 1, 4, 2, 4, 3, 1, 1, 1, 4, 1, 1, 2, 1, 1, 1, 4, 1, 5,
   2, 2, 4, 1, 1, 2, 1, 1, 1, 2, 4, 1, 2, 2, 2, 2, 1, 1, 4, 2, 5, 1,
   1, 3, 3, 3, 4, 1, 1, 1, 1, 3, 4, 3]

theorem seed43_s1 : S1 seed43 := by
  let m := [5, 1, 1, 2, 1, 1, 2, 4, 4, 2, 1, 1, 1, 1, 1, 1, 5, 2, 1, 1, 3, 1,
    1, 3, 1, 3, 1, 1, 2, 1, 2, 5, 1, 5, 1, 1, 1, 4, 5, 2, 5, 1, 2, 4,
    5, 1, 1, 1, 4, 2, 4, 3, 1, 1, 1, 4, 1, 1, 2, 1, 1, 1, 4, 1, 5, 2,
    2, 4, 1, 1, 2, 1, 1, 1, 2, 4, 1, 2, 2, 2, 2, 1, 1, 4, 2, 5, 1, 1,
    3, 3, 3, 4, 1, 1, 1, 1, 3, 4]
  refine ⟨3, 3, m, rfl, by decide, by decide, by decide, by decide, ?_⟩
  have hall : m.all (fun d => decide (1 ≤ d ∧ d ≤ 5)) = true := rfl
  intro d hd
  exact of_decide_eq_true (List.all_eq_true.mp hall d hd)

theorem seed43_den : den seed43 = 7 ^ 43 := by decide +kernel
theorem seed43_num : num seed43 = 686910449675497095171700293519969190 := by decide +kernel

def seed45 : List Nat :=
  [4, 1, 3, 2, 2, 1, 1, 3, 1, 2, 1, 1, 2, 1, 1, 5, 3, 1, 1, 2, 2, 4,
   2, 2, 2, 1, 1, 3, 5, 1, 1, 2, 1, 1, 2, 1, 3, 1, 1, 2, 2, 3, 1, 4,
   1, 4, 4, 1, 4, 4, 2, 1, 2, 1, 5, 5, 1, 1, 1, 2, 2, 1, 5, 1, 1, 2,
   2, 1, 2, 2, 1, 2, 1, 1, 1, 1, 3, 3, 1, 4, 3, 2, 1, 2, 3, 5, 1, 1,
   2, 1, 1, 1, 5, 4, 1, 1, 1, 3, 1, 5, 1, 2, 1, 3, 1, 1, 1, 1, 3]

theorem seed45_s1 : S1 seed45 := by
  let m := [1, 3, 2, 2, 1, 1, 3, 1, 2, 1, 1, 2, 1, 1, 5, 3, 1, 1, 2, 2, 4, 2,
    2, 2, 1, 1, 3, 5, 1, 1, 2, 1, 1, 2, 1, 3, 1, 1, 2, 2, 3, 1, 4, 1,
    4, 4, 1, 4, 4, 2, 1, 2, 1, 5, 5, 1, 1, 1, 2, 2, 1, 5, 1, 1, 2, 2,
    1, 2, 2, 1, 2, 1, 1, 1, 1, 3, 3, 1, 4, 3, 2, 1, 2, 3, 5, 1, 1, 2,
    1, 1, 1, 5, 4, 1, 1, 1, 3, 1, 5, 1, 2, 1, 3, 1, 1, 1, 1]
  refine ⟨4, 3, m, rfl, by decide, by decide, by decide, by decide, ?_⟩
  have hall : m.all (fun d => decide (1 ≤ d ∧ d ≤ 5)) = true := rfl
  intro d hd
  exact of_decide_eq_true (List.all_eq_true.mp hall d hd)

theorem seed45_den : den seed45 = 7 ^ 45 := by decide +kernel
theorem seed45_num : num seed45 = 22416077890849759739015837091772759830 := by decide +kernel

-- Induction on j, with no bound on exponent or length.
theorem rayWord (c : Nat) {s : List Nat} (hs : S1 s) (hd : den s = 7 ^ c) (j : Nat) :
    ∃ w, S1 w ∧ den w = 7 ^ (c * 2 ^ j) := by
  induction j with
  | zero => exact ⟨s, hs, by simpa using hd⟩
  | succ j ih =>
    obtain ⟨w, hw, hdw⟩ := ih
    obtain ⟨v, hv, hdv⟩ := s1_square hw
    refine ⟨v, hv, ?_⟩
    rw [hdv, hdw, Nat.pow_succ 2, ← Nat.mul_assoc]
    exact (Nat.pow_mul 7 (c * 2 ^ j) 2).symm

def Witness (q : Nat) : Prop := ∃ a : Nat, 0 < a ∧ a < q ∧ a.gcd q = 1 ∧ S1 (euclid q a)

theorem ray43 (j : Nat) : Witness (7 ^ (43 * 2 ^ j)) := by
  obtain ⟨w, hw, hd⟩ := rayWord 43 seed43_s1 seed43_den j
  rw [← hd]
  exact ⟨num w, as_fraction hw⟩

theorem ray45 (j : Nat) : Witness (7 ^ (45 * 2 ^ j)) := by
  obtain ⟨w, hw, hd⟩ := rayWord 45 seed45_s1 seed45_den j
  rw [← hd]
  exact ⟨num w, as_fraction hw⟩

-- Certify that the literal numerators have the same canonical words.
theorem seed43_euclid : euclid (7 ^ 43) 686910449675497095171700293519969190 = seed43 := by
  rw [← seed43_den, ← seed43_num]
  obtain ⟨f, x, m, he, _, _, hx, hx', hm⟩ := seed43_s1
  rw [he]
  exact euclid_word (f :: m) x hx (digits_cons.mpr ⟨by omega, digits_append.mpr ⟨hm, by simp [Digits]; omega⟩⟩)

theorem seed45_euclid : euclid (7 ^ 45) 22416077890849759739015837091772759830 = seed45 := by
  rw [← seed45_den, ← seed45_num]
  obtain ⟨f, x, m, he, _, _, hx, hx', hm⟩ := seed45_s1
  rw [he]
  exact euclid_word (f :: m) x hx (digits_cons.mpr ⟨by omega, digits_append.mpr ⟨hm, by simp [Digits]; omega⟩⟩)

theorem seed43_valid :
    let a := 686910449675497095171700293519969190
    0 < a ∧ a < 7 ^ 43 ∧ a.gcd (7 ^ 43) = 1 ∧ S1 (euclid (7 ^ 43) a) := by
  dsimp only
  rw [← seed43_den, ← seed43_num]
  exact as_fraction seed43_s1

theorem seed45_valid :
    let a := 22416077890849759739015837091772759830
    0 < a ∧ a < 7 ^ 45 ∧ a.gcd (7 ^ 45) = 1 ∧ S1 (euclid (7 ^ 45) a) := by
  dsimp only
  rw [← seed45_den, ← seed45_num]
  exact as_fraction seed45_s1

#print axioms s1_spec
#print axioms seed43_valid
#print axioms seed45_valid
#print axioms ray43
#print axioms ray45
#print axioms seed43_euclid
#print axioms seed45_euclid

end SevenRays
