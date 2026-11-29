import MixedRadixStatement

namespace Erdos881MixedRadix

def encode (base ds : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => ds start + base start * encode base ds (start + 1) len

@[simp] theorem digit_zero_index (base : Nat → Nat) (start n : Nat) :
    digit base start n 0 = n % base start := rfl

theorem digit_succ_index (base : Nat → Nat) (start n i : Nat) :
    digit base start n (i + 1) = digit base (start + 1) (n / base start) i := by
  simp [digit, quotient, Nat.add_right_comm, Nat.add_assoc]

@[simp] theorem digit_zero_value (base : Nat → Nat) (start i : Nat) :
    digit base start 0 i = 0 := by
  induction i generalizing start with
  | zero => simp
  | succ i ih => simp [digit_succ_index, ih]

theorem digit_lt_base (base : Nat → Nat) (start n i : Nat)
    (positive : ∀ j, 0 < base j) : digit base start n i < base (start + i) :=
  Nat.mod_lt _ (positive _)

theorem digit_encode (base ds : Nat → Nat) (start len i : Nat)
    (positive : ∀ j, 0 < base j)
    (bounded : ∀ j < len, ds (start + j) < base (start + j)) :
    digit base start (encode base ds start len) i =
      if i < len then ds (start + i) else 0 := by
  induction len generalizing start i with
  | zero => simp [encode]
  | succ len ih =>
    have hd : ds start < base start := bounded 0 (by omega)
    have htail : ∀ j < len, ds (start + 1 + j) < base (start + 1 + j) := by
      intro j hj
      simpa only [Nat.add_right_comm, Nat.add_assoc] using bounded (j + 1) (by omega)
    cases i with
    | zero => simp [encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    | succ i =>
      rw [digit_succ_index]
      simp only [encode, Nat.add_mul_div_left _ _ (positive start), Nat.div_eq_of_lt hd,
        Nat.zero_add]
      rw [ih (start + 1) i htail]
      simp only [Nat.succ_lt_succ_iff, Nat.add_right_comm, Nat.add_assoc]

theorem quotient_eq_zero_of_le_width (base : Nat → Nat)
    (start n len : Nat) (large : ∀ j, 1 < base j) (leWidth : n ≤ len) :
    quotient base start n len = 0 := by
  induction len generalizing start n with
  | zero => simp [quotient, Nat.eq_zero_of_le_zero leWidth]
  | succ len ih =>
    rw [quotient]
    apply ih
    by_cases hz : n = 0
    · simp [hz]
    · have := Nat.div_lt_self (Nat.pos_of_ne_zero hz) (large start)
      omega

theorem encode_eq_of_zero_quotient (base : Nat → Nat) (start n len : Nat)
    (ds : Nat → Nat)
    (positive : ∀ j, 0 < base j)
    (matchDigits : ∀ i < len, ds (start + i) = digit base start n i) :
    encode base ds start len = n ↔ quotient base start n len = 0 := by
  induction len generalizing start n with
  | zero => simp [encode, quotient, eq_comm]
  | succ len ih =>
    have hhead := matchDigits 0 (by omega)
    have htail : ∀ i < len, ds (start + 1 + i) = digit base (start + 1) (n / base start) i := by
      intro i hi
      simpa only [Nat.add_right_comm, Nat.add_assoc, digit_succ_index] using matchDigits (i + 1) (by omega)
    have hhead' : ds start = n % base start := hhead
    simp only [encode, quotient, hhead']
    have hsplit := Nat.mod_add_div n (base start)
    constructor
    · intro heq
      exact (ih (start + 1) (n / base start) htail).mp
        (Nat.eq_of_mul_eq_mul_left (positive start) (Nat.add_left_cancel (heq.trans hsplit.symm)))
    · intro hz
      rw [(ih (start + 1) (n / base start) htail).mpr hz]
      exact hsplit

theorem digits_injective (base : Nat → Nat) (start x y : Nat)
    (large : ∀ j, 1 < base j)
    (agree : ∀ i, digit base start x i = digit base start y i) : x = y := by
  let len := max x y
  let ds := fun j => digit base start x (j - start)
  have hpos : ∀ j, 0 < base j := fun j => Nat.zero_lt_of_lt (large j)
  have hx := (encode_eq_of_zero_quotient base start x len ds hpos
    (fun i _ => by simp [ds])).mpr (quotient_eq_zero_of_le_width base start x len large
      (Nat.le_max_left _ _))
  have hy := (encode_eq_of_zero_quotient base start y len ds hpos
    (fun i _ => by simpa [ds] using agree i)).mpr
      (quotient_eq_zero_of_le_width base start y len large (Nat.le_max_right _ _))
  exact hx.symm.trans hy

theorem digit_eq_zero_of_le_width (base : Nat → Nat) (start n i : Nat)
    (large : ∀ j, 1 < base j) (small : n ≤ i) :
    digit base start n i = 0 := by
  simp [digit, quotient_eq_zero_of_le_width base start n i large small]

def place (base : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 1
  | len + 1 => base start * place base (start + 1) len

theorem encode_lt_place (base ds : Nat → Nat) (start len : Nat)
    (bounded : ∀ j < len, ds (start + j) < base (start + j)) :
    encode base ds start len < place base start len := by
  induction len generalizing start with
  | zero => simp [encode, place]
  | succ len ih =>
    have hhead : ds start < base start := bounded 0 (by omega)
    have htail := ih (start + 1) (by
      intro j hj
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using bounded (j + 1) (by omega))
    have hmul := Nat.mul_le_mul_left (base start) (Nat.succ_le_of_lt htail)
    rw [Nat.mul_succ] at hmul
    simp only [encode, place]
    omega

theorem exists_nonzero_digit_after (base : Nat → Nat) (n len : Nat)
    (large : ∀ j, 1 < base j) (above : place base 0 len ≤ n) :
    ∃ i ≥ len, digit base 0 n i ≠ 0 := by
  classical
  by_cases h : ∃ i ≥ len, digit base 0 n i ≠ 0
  · exact h
  · have hz (i : Nat) (hi : len ≤ i) : digit base 0 n i = 0 :=
      Classical.byContradiction (fun hn => h ⟨i, hi, hn⟩)
    let ds := digit base 0 n
    have hpos : ∀ j, 0 < base j := fun j => Nat.zero_lt_of_lt (large j)
    have hbound : ∀ i < len, ds (0 + i) < base (0 + i) := fun i _ =>
      by simpa [ds] using digit_lt_base base 0 n i hpos
    have heq : encode base ds 0 len = n := by
      apply digits_injective base 0 _ _ large
      intro i
      rw [digit_encode base ds 0 len i hpos hbound]
      by_cases hi : i < len
      · simp [hi, ds]
      · simp [hi, hz i (by omega)]
    have hlt := encode_lt_place base ds 0 len hbound
    omega

end Erdos881MixedRadix
