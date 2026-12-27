module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity

/-!
# Local Angular Word Certificate (Section 3, Table 1, and Lemma 3.1)

This module defines the binary-word combinatorics (`flipWord`, `revWord`, `birch`,
`pointGain`, `crossingJump`, `crossingGain`), the 24 seed entries of Table 1,
their symmetry closure `(potP, potQ)`, and proves Lemma 3.1 (the exhaustive
960-case local certificate) together with the exact histograms and the
floor-rounding exclusion (Eq. 3.3) purely inside the Lean 4 kernel using `decide`.
-/

@[expose] public section

namespace SierksmaTv42

/-- Bitwise complement of a binary word (`0` is `false`, `1` is `true`). -/
def flipWord (w : List Bool) : List Bool :=
  w.map (!·)

/-- Reversal of a binary word. -/
def revWord (w : List Bool) : List Bool :=
  w.reverse

@[simp] theorem flipWord_length (w : List Bool) : (flipWord w).length = w.length := by
  simp [flipWord]

@[simp] theorem revWord_length (w : List Bool) : (revWord w).length = w.length := by
  simp [revWord]

@[simp] theorem flipWord_flipWord (w : List Bool) : flipWord (flipWord w) = w := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    change (!(!b)) :: flipWord (flipWord t) = b :: t
    rw [Bool.not_not, ih]

@[simp] theorem revWord_revWord (w : List Bool) : revWord (revWord w) = w := by
  simp [revWord]

theorem flipWord_append (a b : List Bool) :
    flipWord (a ++ b) = flipWord a ++ flipWord b := by
  simp [flipWord]

theorem revWord_flipWord (w : List Bool) :
    revWord (flipWord w) = flipWord (revWord w) := by
  simp [revWord, flipWord, List.map_reverse]

/-- Binary-tree universal quantifier over all `2^n` binary words of length `n`
(recursion depth `n`, avoiding long list recursion in kernel reduction). -/
def forallWords : ℕ → (List Bool → Bool) → Bool
  | 0, P => P []
  | n + 1, P => forallWords n (fun w => P (false :: w)) && forallWords n (fun w => P (true :: w))

/-- Binary-tree counter over all `2^n` binary words of length `n`. -/
def countWords : ℕ → (List Bool → Bool) → ℕ
  | 0, P => if P [] then 1 else 0
  | n + 1, P => countWords n (fun w => P (false :: w)) + countWords n (fun w => P (true :: w))

/-- Binary-tree sum over all `2^n` binary words of length `n`. -/
def sumWords : ℕ → (List Bool → ℕ) → ℕ
  | 0, f => f []
  | n + 1, f => sumWords n (fun w => f (false :: w)) + sumWords n (fun w => f (true :: w))

theorem forallWords_eq_true_iff {n : ℕ} {P : List Bool → Bool} :
    forallWords n P = true ↔ ∀ w : List Bool, w.length = n → P w = true := by
  induction n generalizing P with
  | zero =>
    constructor
    · intro h w hw
      cases w with
      | nil => exact h
      | cons _ _ => simp at hw
    · intro h
      exact h [] rfl
  | succ n ih =>
    simp only [forallWords, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hf, ht⟩ w hw
      cases w with
      | nil => simp at hw
      | cons b t =>
        have htlen : t.length = n := by simpa using hw
        cases b
        · exact hf t htlen
        · exact ht t htlen
    · intro h
      exact ⟨fun t ht => h (false :: t) (by simp [ht]),
             fun t ht => h (true :: t) (by simp [ht])⟩

/-- Helper to parse a string of `'0'` and `'1'` characters into a binary word. -/
def bitsOf (s : String) : List Bool :=
  s.toList.map (· == '1')

/-- The 24 seed entries of Table 1 defining the integer potentials `P` and `Q`. -/
def seedRows : List (List Bool × ℤ × ℤ) :=
  [ (bitsOf "00001111",  0, -34),
    (bitsOf "00010111",  0, -34),
    (bitsOf "00011011",  0, -34),
    (bitsOf "00011100",  0, -51),
    (bitsOf "00011101",  0, -34),
    (bitsOf "00011110",  0, -34),
    (bitsOf "00101010",  0,   9),
    (bitsOf "00101011",  0, -34),
    (bitsOf "00101100", -4, -25),
    (bitsOf "00101101",  0, -34),
    (bitsOf "00101110",  0, -34),
    (bitsOf "00110010",  2,   2),
    (bitsOf "00110011",  0, -34),
    (bitsOf "00110101",  0, -34),
    (bitsOf "00110110",  0, -34),
    (bitsOf "00111001",  0, -17),
    (bitsOf "00111010",  0, -51),
    (bitsOf "01001010",  0,   5),
    (bitsOf "01001101",  0, -34),
    (bitsOf "01001110",  0, -34),
    (bitsOf "01010101",  0, -12),
    (bitsOf "01010110",  0,  -9),
    (bitsOf "01011001",  2,  -4),
    (bitsOf "01101001",  4,  14) ]

/-- Full symmetry orbit expansion of Table 1 under Eq. (3.1):
`F(s^R) = F(flip s) = -F(s)` and `F(flip (s^R)) = F(s)`. -/
def seedOrbits : List (List Bool × ℤ × ℤ) :=
  seedRows.flatMap fun (s, p, q) =>
    [ (s, p, q),
      (revWord s, -p, -q),
      (flipWord s, -p, -q),
      (flipWord (revWord s), p, q) ]

/-- Fast 8-bit decision-tree lookup for the pair `(P(s), Q(s))`. -/
def potPair8 : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℤ × ℤ
  | false, false, false, false, true, true, true, true => (0, -34)
  | false, false, false, true, false, true, true, true => (0, -34)
  | false, false, false, true, true, false, true, true => (0, -34)
  | false, false, false, true, true, true, false, false => (0, -51)
  | false, false, false, true, true, true, false, true => (0, -34)
  | false, false, false, true, true, true, true, false => (0, -34)
  | false, false, true, false, false, true, true, true => (0, -34)
  | false, false, true, false, true, false, true, false => (0, 9)
  | false, false, true, false, true, false, true, true => (0, -34)
  | false, false, true, false, true, true, false, false => (-4, -25)
  | false, false, true, false, true, true, false, true => (0, -34)
  | false, false, true, false, true, true, true, false => (0, -34)
  | false, false, true, true, false, false, true, false => (2, 2)
  | false, false, true, true, false, false, true, true => (0, -34)
  | false, false, true, true, false, true, false, false => (4, 25)
  | false, false, true, true, false, true, false, true => (0, -34)
  | false, false, true, true, false, true, true, false => (0, -34)
  | false, false, true, true, true, false, false, false => (0, 51)
  | false, false, true, true, true, false, false, true => (0, -17)
  | false, false, true, true, true, false, true, false => (0, -51)
  | false, true, false, false, false, true, true, true => (0, -34)
  | false, true, false, false, true, false, true, false => (0, 5)
  | false, true, false, false, true, false, true, true => (0, -34)
  | false, true, false, false, true, true, false, false => (-2, -2)
  | false, true, false, false, true, true, false, true => (0, -34)
  | false, true, false, false, true, true, true, false => (0, -34)
  | false, true, false, true, false, false, true, false => (0, -5)
  | false, true, false, true, false, false, true, true => (0, -34)
  | false, true, false, true, false, true, false, false => (0, -9)
  | false, true, false, true, false, true, false, true => (0, -12)
  | false, true, false, true, false, true, true, false => (0, -9)
  | false, true, false, true, true, false, false, true => (2, -4)
  | false, true, false, true, true, true, false, false => (0, 51)
  | false, true, true, false, false, false, true, true => (0, -17)
  | false, true, true, false, false, true, false, true => (2, -4)
  | false, true, true, false, true, false, false, true => (4, 14)
  | false, true, true, false, true, false, true, false => (0, 9)
  | false, true, true, false, true, true, false, false => (0, 34)
  | false, true, true, true, false, false, true, false => (0, 34)
  | false, true, true, true, false, true, false, false => (0, 34)
  | false, true, true, true, true, false, false, false => (0, 34)
  | true, false, false, false, false, true, true, true => (0, -34)
  | true, false, false, false, true, false, true, true => (0, -34)
  | true, false, false, false, true, true, false, true => (0, -34)
  | true, false, false, true, false, false, true, true => (0, -34)
  | true, false, false, true, false, true, false, true => (0, -9)
  | true, false, false, true, false, true, true, false => (-4, -14)
  | true, false, false, true, true, false, true, false => (-2, 4)
  | true, false, false, true, true, true, false, false => (0, 17)
  | true, false, true, false, false, false, true, true => (0, -51)
  | true, false, true, false, false, true, true, false => (-2, 4)
  | true, false, true, false, true, false, false, true => (0, 9)
  | true, false, true, false, true, false, true, false => (0, 12)
  | true, false, true, false, true, false, true, true => (0, 9)
  | true, false, true, false, true, true, false, false => (0, 34)
  | true, false, true, false, true, true, false, true => (0, 5)
  | true, false, true, true, false, false, false, true => (0, 34)
  | true, false, true, true, false, false, true, false => (0, 34)
  | true, false, true, true, false, false, true, true => (2, 2)
  | true, false, true, true, false, true, false, false => (0, 34)
  | true, false, true, true, false, true, false, true => (0, -5)
  | true, false, true, true, true, false, false, false => (0, 34)
  | true, true, false, false, false, true, false, true => (0, 51)
  | true, true, false, false, false, true, true, false => (0, 17)
  | true, true, false, false, false, true, true, true => (0, -51)
  | true, true, false, false, true, false, false, true => (0, 34)
  | true, true, false, false, true, false, true, false => (0, 34)
  | true, true, false, false, true, false, true, true => (-4, -25)
  | true, true, false, false, true, true, false, false => (0, 34)
  | true, true, false, false, true, true, false, true => (-2, -2)
  | true, true, false, true, false, false, false, true => (0, 34)
  | true, true, false, true, false, false, true, false => (0, 34)
  | true, true, false, true, false, false, true, true => (4, 25)
  | true, true, false, true, false, true, false, false => (0, 34)
  | true, true, false, true, false, true, false, true => (0, -9)
  | true, true, false, true, true, false, false, false => (0, 34)
  | true, true, true, false, false, false, false, true => (0, 34)
  | true, true, true, false, false, false, true, false => (0, 34)
  | true, true, true, false, false, false, true, true => (0, 51)
  | true, true, true, false, false, true, false, false => (0, 34)
  | true, true, true, false, true, false, false, false => (0, 34)
  | true, true, true, true, false, false, false, false => (0, 34)
  | _, _, _, _, _, _, _, _ => (0, 0)

/-- The pair of integer potentials `(P(w), Q(w))` on binary words (zero outside length 8). -/
def potPair : List Bool → ℤ × ℤ
  | [b0, b1, b2, b3, b4, b5, b6, b7] => potPair8 b0 b1 b2 b3 b4 b5 b6 b7
  | _ => (0, 0)

/-- The first integer potential `P : {0, 1}^8 → ℤ`. -/
def potP (w : List Bool) : ℤ := (potPair w).1

/-- The second integer potential `Q : {0, 1}^8 → ℤ`. -/
def potQ (w : List Bool) : ℤ := (potPair w).2

/-- Table 1 orbit consistency: every overlap in `seedOrbits` assigns the same `(P, Q)` value. -/
theorem seedOrbits_consistent :
    seedOrbits.all (fun e1 =>
      seedOrbits.all (fun e2 =>
        if e1.1 == e2.1 then e1.2 == e2.2 else true)) = true := by
  decide

/-- `potPair` agrees with every entry in the symmetry closure of Table 1. -/
theorem potPair_agrees_seedOrbits :
    seedOrbits.all (fun e => potPair e.1 == e.2) = true := by
  decide

/-- `potPair` vanishes on every 8-bit word outside the symmetry orbit of Table 1. -/
theorem potPair_zero_outside_seedOrbits :
    forallWords 8 (fun w =>
      if seedOrbits.any (fun e => e.1 == w) then true else potPair w == (0, 0)) = true := by
  decide

/-- Exact nonzero counts of `P` (14) and `Q` (82) from Lemma 3.1. -/
theorem potP_nonzero_count :
    countWords 8 (fun w => potP w != 0) = 14 := by
  decide

theorem potQ_nonzero_count :
    countWords 8 (fun w => potQ w != 0) = 82 := by
  decide

/-- Symmetry relations Eq. (3.1) for `P` and `Q` on all 8-bit words. -/
theorem potPair_sym_all :
    forallWords 8 (fun w =>
      let pq := potPair w
      potPair (flipWord w) == (-pq.1, -pq.2) &&
      potPair (revWord w) == (-pq.1, -pq.2) &&
      potPair (flipWord (revWord w)) == pq) = true := by
  decide

theorem potP_flip (w : List Bool) (hw : w.length = 8) :
    potP (flipWord w) = -potP w := by
  have hall := forallWords_eq_true_iff.mp potPair_sym_all w hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  have h1 := congrArg Prod.fst hall.1.1
  simpa [potP] using h1

theorem potQ_flip (w : List Bool) (hw : w.length = 8) :
    potQ (flipWord w) = -potQ w := by
  have hall := forallWords_eq_true_iff.mp potPair_sym_all w hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  have h1 := congrArg Prod.snd hall.1.1
  simpa [potQ] using h1

theorem potP_rev (w : List Bool) (hw : w.length = 8) :
    potP (revWord w) = -potP w := by
  have hall := forallWords_eq_true_iff.mp potPair_sym_all w hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  have h1 := congrArg Prod.fst hall.1.2
  simpa [potP] using h1

theorem potQ_rev (w : List Bool) (hw : w.length = 8) :
    potQ (revWord w) = -potQ w := by
  have hall := forallWords_eq_true_iff.mp potPair_sym_all w hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  have h1 := congrArg Prod.snd hall.1.2
  simpa [potQ] using h1

/-- Structural-recursion helper for Birch's triangle partition recursion Eq. (2.2):
picks the third index `j > i` with `w_j = b`. -/
def birchPickJ (recFn : List Bool → ℕ) (b : Bool) (pre mid : List Bool) : List Bool → ℕ
  | [] => 0
  | c :: suf =>
    let here := if b == c then recFn (pre.reverse ++ mid.reverse ++ suf) else 0
    here + birchPickJ recFn b pre (c :: mid) suf

/-- Structural-recursion helper picking the second index `i > 0` with `w_i ≠ b`. -/
def birchPickI (recFn : List Bool → ℕ) (b : Bool) (pre : List Bool) : List Bool → ℕ
  | [] => 0
  | c :: rest =>
    let here := if b != c then birchPickJ recFn b pre [] rest else 0
    here + birchPickI recFn b (c :: pre) rest

/-- Structurally recursive Birch count for `k` triangles (word length `3 * k`). -/
def birchTri : ℕ → List Bool → ℕ
  | 0, [] => 1
  | 0, _ :: _ => 0
  | _ + 1, [] => 0
  | k + 1, b :: rest => birchPickI (birchTri k) b [] rest

/-- Local unordered triangle-partition count `B(w)` from Eq. (2.2). -/
def birch (w : List Bool) : ℕ :=
  if w.length % 3 = 0 then birchTri (w.length / 3) w else 0

/-- Outgoing 8-bit word `s(A, t, B')` at an input point from Eq. (2.3). -/
def outgoingWord (a : List Bool) (t : Bool) (b : List Bool) : List Bool :=
  let base := b ++ flipWord a
  if t then base else flipWord base

/-- Point gain `G_F(w)` from Eq. (2.3) summing over all factorizations `w = A ++ [t] ++ B'`. -/
def pointGainAux (F : List Bool → ℤ) (pre : List Bool) : List Bool → ℤ
  | [] => 0
  | t :: suf =>
    F (outgoingWord pre.reverse t suf) + pointGainAux F (t :: pre) suf

def pointGain (F : List Bool → ℤ) (w : List Bool) : ℤ :=
  pointGainAux F [] w

/-- Crossing jump `J_F(A, B') = F(A 01 B') - F(A 10 B')` from Eq. (2.4). -/
def crossingJump (F : List Bool → ℤ) (a b : List Bool) : ℤ :=
  F (a ++ [false, true] ++ b) - F (a ++ [true, false] ++ b)

/-- Crossing gain `G_F(A, B') = J_F(A, B') + J_F(B', flip A)` from Eq. (2.4). -/
def crossingGain (F : List Bool → ℤ) (a b : List Bool) : ℤ :=
  crossingJump F a b + crossingJump F b (flipWord a)

/-- Local quantities `(X, Y, Z)` at a point (`w` of length 9, `ε = 1`) from Eq. (3.2). -/
def pointX (w : List Bool) : ℤ :=
  (birch w : ℤ) + pointGain potP w

def pointY (w : List Bool) : ℤ :=
  9 * (birch w : ℤ) + pointGain potQ w

def pointZ (w : List Bool) : ℤ :=
  pointY w + 16 * (pointX w / 12) - 34

/-- Local quantities `(X, Y, Z)` at a crossing cut `(A, B')` (`|A| + |B'| = 6`, `ε = 0`). -/
def crossingX (a b : List Bool) : ℤ :=
  (birch (a ++ b) : ℤ) + crossingGain potP a b

def crossingY (a b : List Bool) : ℤ :=
  9 * (birch (a ++ b) : ℤ) + crossingGain potQ a b

def crossingZ (a b : List Bool) : ℤ :=
  crossingY a b + 16 * (crossingX a b / 12)

/-- **Lemma 3.1 (Point cases, 512 words)**:
For every 9-bit word `w`, `B(w)` is even, `X ≥ 0`, and `Z ≥ 0`. -/
theorem local_cert_points_bool :
    forallWords 9 (fun w =>
      (birch w % 2 == 0) &&
      decide (0 ≤ pointX w) &&
      decide (0 ≤ pointZ w)) = true := by
  decide

/-- **Lemma 3.1 (Crossing cases, 448 cut words)**:
For every 6-bit word `w` and every cut `0 ≤ i ≤ 6`, `B(w)` is even, `X ≥ 0`, and `Z ≥ 0`. -/
theorem local_cert_crossings_bool :
    forallWords 6 (fun w =>
      (List.range 7).all (fun i =>
        let a := w.take i
        let b := w.drop i
        (birch (a ++ b) % 2 == 0) &&
        decide (0 ≤ crossingX a b) &&
        decide (0 ≤ crossingZ a b))) = true := by
  decide

/-- Propositional statement of Lemma 3.1 for all 512 point words. -/
theorem lemma_local_point (w : List Bool) (hw : w.length = 9) :
    Even (birch w) ∧ 0 ≤ pointX w ∧ 0 ≤ pointZ w := by
  have h := forallWords_eq_true_iff.mp local_cert_points_bool w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨Nat.even_iff.mpr h.1.1, h.1.2, h.2⟩

/-- Propositional statement of Lemma 3.1 for all 448 crossing cut words. -/
theorem lemma_local_crossing (a b : List Bool) (hab : a.length + b.length = 6) :
    Even (birch (a ++ b)) ∧ 0 ≤ crossingX a b ∧ 0 ≤ crossingZ a b := by
  have hwlen : (a ++ b).length = 6 := by simp [hab]
  have hall := forallWords_eq_true_iff.mp local_cert_crossings_bool (a ++ b) hwlen
  have hi : a.length ∈ List.range 7 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hall a.length hi
  simp only [List.take_left, List.drop_left, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  exact ⟨Nat.even_iff.mpr h.1.1, h.1.2, h.2⟩

/-- Exact histograms reported in the proof of Lemma 3.1. -/
def pointHist (f : List Bool → ℤ) (vals : List ℤ) : List (ℤ × ℕ) :=
  vals.map fun v => (v, countWords 9 (fun w => f w == v))

def crossingHist (f : List Bool → List Bool → ℤ) (vals : List ℤ) : List (ℤ × ℕ) :=
  vals.map fun v =>
    (v, sumWords 6 (fun w => (List.range 7).countP (fun i => f (w.take i) (w.drop i) == v)))

theorem point_B_histogram :
    pointHist (fun w => (birch w : ℤ)) [0, 6, 8, 12, 16, 20, 22, 24, 36] =
      [(0, 360), (6, 18), (8, 18), (12, 54), (16, 18), (20, 18), (22, 2), (24, 18), (36, 6)] := by
  decide

theorem point_X_histogram :
    pointHist pointX [0, 6, 8, 12, 16, 20, 22, 24, 36] =
      [(0, 360), (6, 18), (8, 18), (12, 54), (16, 18), (20, 18), (22, 2), (24, 18), (36, 6)] := by
  decide

theorem point_Z_histogram :
    pointHist pointZ [0, 12, 14, 28, 32, 46, 68, 72] =
      [(0, 360), (12, 18), (14, 18), (28, 18), (32, 60), (46, 18), (68, 18), (72, 2)] := by
  decide

theorem crossing_B_histogram :
    crossingHist (fun a b => (birch (a ++ b) : ℤ)) [0, 2, 4] =
      [(0, 336), (2, 84), (4, 28)] := by
  decide

theorem crossing_X_histogram :
    crossingHist crossingX [0, 2, 4, 6, 8, 12] =
      [(0, 372), (2, 44), (4, 8), (6, 8), (8, 12), (12, 4)] := by
  decide

theorem crossing_Z_histogram :
    crossingHist crossingZ [0, 1, 4, 6, 8, 12, 14, 19, 28, 32] =
      [(0, 388), (1, 16), (4, 8), (6, 4), (8, 4), (12, 4), (14, 8), (19, 8), (28, 4), (32, 4)] := by
  decide

/-- The floor-term illustration in the proof of Lemma 3.1: `A = 00`, `B' = 1100`. -/
theorem lemma_local_illustration :
    birch (bitsOf "00" ++ bitsOf "1100") = 4 ∧
    crossingGain potP (bitsOf "00") (bitsOf "1100") = 8 ∧
    crossingGain potQ (bitsOf "00") (bitsOf "1100") = -52 ∧
    crossingX (bitsOf "00") (bitsOf "1100") = 12 ∧
    crossingY (bitsOf "00") (bitsOf "1100") = -16 ∧
    crossingZ (bitsOf "00") (bitsOf "1100") = 0 := by
  decide

/-- Superadditivity of integer division by 12 (`⌊x/12⌋`) over any `Finset`. -/
theorem sum_ediv_twelve_le {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    ∑ i ∈ s, (f i / 12) ≤ (∑ i ∈ s, f i) / 12 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hstep : f a / 12 + (∑ i ∈ s, f i) / 12 ≤ (f a + ∑ i ∈ s, f i) / 12 := by omega
    omega

/-- **Floor-rounding exclusion (Eq. 3.3)**:
Every even integer `T` satisfying `340 ≤ 9 * T + 16 * (T / 12)` must satisfy `36 ≤ T`. -/
theorem rounding_exclusion {T : ℕ} (heven : Even T)
    (hineq : (340 : ℤ) ≤ 9 * (T : ℤ) + 16 * ((T : ℤ) / 12)) : 36 ≤ T := by
  rcases heven with ⟨k, rfl⟩
  omega

end SierksmaTv42
