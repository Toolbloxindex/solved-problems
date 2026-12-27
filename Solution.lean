module

public import SevenRays

/-!
# Bound-Five Continued Fractions on the Exponent-43 and Exponent-45 Powers-of-Seven Rays

Complete proofs of the seven exported results from Zenodo DOI 10.5281/zenodo.24867026,
delegating to the `SevenRays` library.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open SevenRays

/-- For every `j : Nat`, there is a reduced fraction in `(0, 1)` with denominator
`7 ^ (43 * 2 ^ j)` whose canonical simple continued fraction has shape S1. -/
theorem zaremba_seven_ray43 (j : Nat) : Witness (7 ^ (43 * 2 ^ j)) :=
  SevenRays.ray43 j

/-- For every `j : Nat`, there is a reduced fraction in `(0, 1)` with denominator
`7 ^ (45 * 2 ^ j)` whose canonical simple continued fraction has shape S1. -/
theorem zaremba_seven_ray45 (j : Nat) : Witness (7 ^ (45 * 2 ^ j)) :=
  SevenRays.ray45 j

/-- Shape S1 implies length at least 2, all partial quotients in `[1, 5]`, and both
endpoints in `[2, 4]`. -/
theorem zaremba_seven_s1_spec {w : List Nat} (h : S1 w) :
    2 ≤ w.length ∧ Digits w ∧
      ∃ f x : Nat, w.head? = some f ∧ w.getLast? = some x ∧
        2 ≤ f ∧ f ≤ 4 ∧ 2 ≤ x ∧ x ≤ 4 :=
  SevenRays.s1_spec h

/-- Direct reduced-fraction and S1 validity of the explicit exponent-43 seed numerator. -/
theorem zaremba_seven_seed43_valid :
    let a := 686910449675497095171700293519969190
    0 < a ∧ a < 7 ^ 43 ∧ a.gcd (7 ^ 43) = 1 ∧ S1 (euclid (7 ^ 43) a) :=
  SevenRays.seed43_valid

/-- Direct reduced-fraction and S1 validity of the explicit exponent-45 seed numerator. -/
theorem zaremba_seven_seed45_valid :
    let a := 22416077890849759739015837091772759830
    0 < a ∧ a < 7 ^ 45 ∧ a.gcd (7 ^ 45) = 1 ∧ S1 (euclid (7 ^ 45) a) :=
  SevenRays.seed45_valid

/-- Exact canonical Euclidean continued-fraction expansion of the exponent-43 seed. -/
theorem zaremba_seven_seed43_euclid :
    euclid (7 ^ 43) 686910449675497095171700293519969190 = seed43 :=
  SevenRays.seed43_euclid

/-- Exact canonical Euclidean continued-fraction expansion of the exponent-45 seed. -/
theorem zaremba_seven_seed45_euclid :
    euclid (7 ^ 45) 22416077890849759739015837091772759830 = seed45 :=
  SevenRays.seed45_euclid

#print axioms zaremba_seven_ray43
#print axioms zaremba_seven_ray45
#print axioms zaremba_seven_s1_spec
#print axioms zaremba_seven_seed43_valid
#print axioms zaremba_seven_seed45_valid
#print axioms zaremba_seven_seed43_euclid
#print axioms zaremba_seven_seed45_euclid
