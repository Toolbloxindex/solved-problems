import Std

namespace Erdos881MixedRadix

structure Column where
  bound : Nat
  raw : Nat
  target : Nat

def value (h : Nat) (digit : Column → Nat) (suffix : Nat) : List Column → Nat
  | [] => suffix
  | c :: cs => digit c + (h * c.bound + 1) * value h digit suffix cs

theorem raw_eq_target_of_high_remainder (h d raw target : Nat)
    (high : d ≤ target)
    (rawBound : raw ≤ (h + 1) * d)
    (remainder : raw % (h * d + 1) = target) : raw = target := by
  have hdecomp := Nat.mod_add_div raw (h * d + 1)
  rw [remainder] at hdecomp
  rw [Nat.add_mul, Nat.one_mul] at rawBound
  by_cases hq : raw / (h * d + 1) = 0
  · simpa [hq, eq_comm] using hdecomp
  · have hpos := Nat.pos_of_ne_zero hq
    have hlower := Nat.mul_le_mul_left (h * d + 1) hpos
    rw [Nat.mul_one] at hlower
    omega

theorem high_prefix_column_totals (h : Nat) (columns : List Column)
    (rawSuffix targetSuffix : Nat)
    (bounds : ∀ c ∈ columns, c.bound ≤ c.target ∧
        c.target ≤ h * c.bound ∧ c.raw ≤ (h + 1) * c.bound)
    (sameValue : value h Column.raw rawSuffix columns =
        value h Column.target targetSuffix columns) :
    ∀ c ∈ columns, c.raw = c.target := by
  induction columns with
  | nil => simp
  | cons c cs ih =>
    have hc := bounds c (by simp)
    have hmod := congrArg (fun n => n % (h * c.bound + 1)) sameValue
    simp only [value, Nat.add_mul_mod_self_left] at hmod
    rw [Nat.mod_eq_of_lt (by omega : c.target < h * c.bound + 1)] at hmod
    have heq := raw_eq_target_of_high_remainder h c.bound c.raw c.target
      hc.1 hc.2.2 hmod
    have htail : value h Column.raw rawSuffix cs =
        value h Column.target targetSuffix cs := by
      simp only [value, heq] at sameValue
      have hmul := Nat.add_left_cancel sameValue
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact heq
    · exact ih (fun y hy => bounds y (List.mem_cons_of_mem c hy)) htail x hx

#print axioms high_prefix_column_totals

end Erdos881MixedRadix
